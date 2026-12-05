module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.GeneralAlgorithm
public import Papers.arxiv_2604_24237.SubadditiveCase
public import Papers.arxiv_2604_24237.SuperadditiveCase
public import Papers.arxiv_2604_24237.PairwiseIntersecting
public import Papers.arxiv_2604_24237.LowerBound
public import Papers.arxiv_2604_24237.NPHardness
public import Papers.arxiv_2604_24237.ParameterizedAlpha
public import Papers.arxiv_2604_24237.ParameterizedSubintervals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate (`|ℐ| = 3`, overlapping and nested, as well as
agreeable pairwise-intersecting) instances verifying joint satisfiability of every main theorem
and structural hypothesis in Pawlowski and Froese (`arXiv:2604.24237`).
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Complexity (NPHard)

/-! ### Concrete non-degenerate 3-interval instances -/

/-- First interval `[0, 6)` of the nested-and-overlapping 3-interval witness. -/
def witnessI1 : RealInterval := ⟨0, 6, by norm_num⟩
/-- Second interval `[2, 4)` (proper subinterval of `witnessI1`) of the 3-interval witness. -/
def witnessI2 : RealInterval := ⟨2, 4, by norm_num⟩
/-- Third interval `[5, 9)` (overlapping `witnessI1`) of the 3-interval witness. -/
def witnessI3 : RealInterval := ⟨5, 9, by norm_num⟩

/-- List representation of the 3-interval nested/overlapping witness. -/
def witnessList : List RealInterval := [witnessI1, witnessI2, witnessI3]

/-- Finset representation of the 3-interval nested/overlapping witness. -/
noncomputable def witnessFinset : Finset RealInterval := by
  classical
  exact {witnessI1, witnessI2, witnessI3}

private theorem witnessI1_ne_I2 : witnessI1 ≠ witnessI2 := by
  intro h; have := congrArg RealInterval.startPt h; norm_num [witnessI1, witnessI2] at this

private theorem witnessI1_ne_I3 : witnessI1 ≠ witnessI3 := by
  intro h; have := congrArg RealInterval.startPt h; norm_num [witnessI1, witnessI3] at this

private theorem witnessI2_ne_I3 : witnessI2 ≠ witnessI3 := by
  intro h; have := congrArg RealInterval.startPt h; norm_num [witnessI2, witnessI3] at this

theorem witnessList_nodup : witnessList.Nodup := by
  simp [witnessList, witnessI1_ne_I2, witnessI1_ne_I3, witnessI2_ne_I3]

theorem witnessList_mem_iff (I : RealInterval) : I ∈ witnessList ↔ I ∈ witnessFinset := by
  classical
  simp [witnessList, witnessFinset]

theorem witnessFinset_card : witnessFinset.card = 3 := by
  classical
  have hto : witnessList.toFinset = witnessFinset := by
    ext I; simp [witnessList_mem_iff]
  rw [← hto, List.toFinset_card_of_nodup witnessList_nodup]
  rfl

/-- First interval `[0, 4)` of the agreeable pairwise-intersecting 3-interval witness. -/
def agreeableI1 : RealInterval := ⟨0, 4, by norm_num⟩
/-- Second interval `[1, 5)` of the agreeable pairwise-intersecting 3-interval witness. -/
def agreeableI2 : RealInterval := ⟨1, 5, by norm_num⟩
/-- Third interval `[2, 6)` of the agreeable pairwise-intersecting 3-interval witness. -/
def agreeableI3 : RealInterval := ⟨2, 6, by norm_num⟩

/-- List representation of the 3-interval agreeable pairwise-intersecting witness. -/
def agreeableList : List RealInterval := [agreeableI1, agreeableI2, agreeableI3]

/-- Finset representation of the 3-interval agreeable pairwise-intersecting witness. -/
noncomputable def agreeableFinset : Finset RealInterval := by
  classical
  exact {agreeableI1, agreeableI2, agreeableI3}

private theorem agreeableI1_ne_I2 : agreeableI1 ≠ agreeableI2 := by
  intro h; have := congrArg RealInterval.startPt h; norm_num [agreeableI1, agreeableI2] at this

private theorem agreeableI1_ne_I3 : agreeableI1 ≠ agreeableI3 := by
  intro h; have := congrArg RealInterval.startPt h; norm_num [agreeableI1, agreeableI3] at this

private theorem agreeableI2_ne_I3 : agreeableI2 ≠ agreeableI3 := by
  intro h; have := congrArg RealInterval.startPt h; norm_num [agreeableI2, agreeableI3] at this

theorem agreeableList_nodup : agreeableList.Nodup := by
  simp [agreeableList, agreeableI1_ne_I2, agreeableI1_ne_I3, agreeableI2_ne_I3]

theorem agreeableList_mem_iff (I : RealInterval) : I ∈ agreeableList ↔ I ∈ agreeableFinset := by
  classical
  simp [agreeableList, agreeableFinset]

theorem agreeableFinset_card : agreeableFinset.card = 3 := by
  classical
  have hto : agreeableList.toFinset = agreeableFinset := by
    ext I; simp [agreeableList_mem_iff]
  rw [← hto, List.toFinset_card_of_nodup agreeableList_nodup]
  rfl

theorem agreeableFinset_isAgreeable : IsAgreeable agreeableFinset := by
  classical
  refine (isAgreeable_iff agreeableFinset).mpr fun I hI J hJ hsub => ?_
  have hlen := hsub.length_lt
  simp only [agreeableFinset, Finset.mem_insert, Finset.mem_singleton] at hI hJ
  rcases hI with rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl <;>
    (simp only [RealInterval.length_eq] at hlen
     norm_num [agreeableI1, agreeableI2, agreeableI3] at hlen)

theorem agreeableFinset_pairwise_intersecting :
    ∀ I ∈ agreeableFinset, ∀ J ∈ agreeableFinset, I.intersectsOrTouches J := by
  classical
  intro I hI J hJ
  simp only [agreeableFinset, Finset.mem_insert, Finset.mem_singleton] at hI hJ
  rcases hI with rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl <;>
    exact (RealInterval.intersectsOrTouches_iff _ _).mpr
      (by norm_num [agreeableI1, agreeableI2, agreeableI3])

/-! ### Non-triviality of parameters `α_ℐ ≥ 2` and `s_ℐ ≥ 1` on `witnessFinset` -/

theorem one_le_subintervalParam_witness : 1 ≤ subintervalParam witnessFinset := by
  classical
  have hI1 : witnessI1 ∈ witnessFinset := by simp [witnessFinset]
  have hI2 : witnessI2 ∈ witnessFinset := by simp [witnessFinset]
  have hsub : IsProperSubinterval witnessI2 witnessI1 :=
    (RealInterval.isProperSubinterval_iff _ _).mpr
      (by norm_num [witnessI1, witnessI2])
  have hmem : witnessI2 ∈ properSubintervals witnessFinset witnessI1 :=
    mem_properSubintervals.mpr ⟨hI2, hsub⟩
  exact le_trans (Finset.card_pos.mpr ⟨witnessI2, hmem⟩)
    (card_properSubintervals_le_subintervalParam hI1)

theorem two_le_alphaParam_witness : 2 ≤ alphaParam witnessFinset := by
  classical
  let E : Set ℝ := witnessI1.toSet \ coveredArea ({witnessI2} : Finset RealInterval)
  have hI1 : witnessI1 ∈ witnessFinset := by simp [witnessFinset]
  have hP : ({witnessI2} : Finset RealInterval) ⊆ witnessFinset := by
    intro K hK; rw [Finset.mem_singleton.mp hK]; simp [witnessFinset]
  have hnot : witnessI1 ∉ ({witnessI2} : Finset RealInterval) := by
    simp [witnessI1_ne_I2]
  have hne : E.Nonempty := by
    refine ⟨1, ?_, ?_⟩
    · rw [RealInterval.mem_toSet_iff]; norm_num [witnessI1]
    · simp only [mem_coveredArea, Finset.mem_singleton, exists_eq_left, RealInterval.mem_toSet_iff]
      norm_num [witnessI2]
  have hE : E ∈ exposedParts witnessFinset :=
    mem_exposedParts_iff.mpr ⟨hne, witnessI1, hI1, {witnessI2}, hP, hnot, rfl⟩
  let c1 : RealInterval := ⟨0, 2, by norm_num⟩
  let c2 : RealInterval := ⟨4, 6, by norm_num⟩
  have hdec : IsIntervalDecomposition E [c1, c2] := by
    refine isIntervalDecomposition_iff.mpr ⟨?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      norm_num [c1, c2]
    · ext x
      simp only [E, Set.mem_sdiff, mem_coveredArea, Finset.mem_singleton, exists_eq_left,
        Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
      constructor
      · rintro ⟨hx1, hx2⟩
        simp only [RealInterval.mem_toSet_iff, witnessI1, witnessI2] at hx1 hx2
        by_cases hlt : x < 2
        · refine ⟨c1, Or.inl rfl, ?_⟩
          simp only [RealInterval.mem_toSet_iff, c1]; exact ⟨hx1.1, hlt⟩
        · refine ⟨c2, Or.inr rfl, ?_⟩
          simp only [RealInterval.mem_toSet_iff, c2]
          exact ⟨by by_contra h; push Not at h; exact hx2 ⟨by linarith, h⟩, hx1.2⟩
      · rintro ⟨C, rfl | rfl, hxC⟩
        · simp only [RealInterval.mem_toSet_iff, witnessI1, witnessI2, c1] at hxC ⊢
          exact ⟨⟨hxC.1, by linarith⟩, fun h => by linarith⟩
        · simp only [RealInterval.mem_toSet_iff, witnessI1, witnessI2, c2] at hxC ⊢
          exact ⟨⟨by linarith, hxC.2⟩, fun h => by linarith⟩
  have hlen : (intervalComponents E).length = 2 := by
    rw [intervalComponents_eq hdec]; rfl
  exact hlen ▸ length_intervalComponents_le_alphaParam hE

/-! ### Joint-hypothesis witnesses for all headline theorems -/

/-- `f(x) = √x` satisfies `ShiftedSubadditive` (genuine non-linear subadditive cost). -/
theorem shiftedSubadditive_sqrt : ShiftedSubadditive Real.sqrt := by
  refine (shiftedSubadditive_iff Real.sqrt).mpr fun a b ha hb => ?_
  rw [Real.sqrt_zero, add_zero]
  have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hprod : 0 ≤ Real.sqrt a * Real.sqrt b :=
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    linarith
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Joint non-degenerate witness for **Theorem 1 (`thm:general-time`)** on `|ℐ| = 3`. -/
theorem witness_theorem1 :
    (solveGeneralM witnessList (fun x => x ^ 2)).ret =
      some (optCost (fun x => x ^ 2) witnessFinset) ∧
    (solveGeneralM witnessList (fun x => x ^ 2)).time ≤ 600 * 4 ^ 3 * 2 ^ 3 := by
  simpa [witnessFinset_card] using
    solveGeneralM_correct_and_time witnessList_nodup witnessList_mem_iff (fun x => x ^ 2)

/-- Joint non-degenerate witness for **Lemma 5**, **Theorem 2**, and **Corollary 1** (`f = √x`). -/
theorem witness_subadditive :
    (solveIntervalExposedM witnessList Real.sqrt).ret =
      some (optCost Real.sqrt witnessFinset) ∧
    (solveIntervalExposedM witnessList Real.sqrt).time ≤ 100 * 4 ^ 5 := by
  simpa [witnessFinset_card] using
    solveSubadditiveM_correct_and_time witnessList_nodup witnessList_mem_iff
      shiftedSubadditive_sqrt

/-- Joint non-degenerate witness for **Lemma 7** and **Theorem 3** (`f(x) = 2^x`). -/
theorem witness_superadditive :
    (solveSuperadditiveM witnessList (fun x : ℝ => (2 : ℝ) ^ x)).ret =
      some (optCost (fun x : ℝ => (2 : ℝ) ^ x) witnessFinset) ∧
    (solveSuperadditiveM witnessList (fun x : ℝ => (2 : ℝ) ^ x)).time ≤ 100 * 4 ^ 5 := by
  simpa [witnessFinset_card] using
    solveSuperadditiveM_correct_and_time witnessList_nodup witnessList_mem_iff
      shiftedSuperadditive_two_rpow

/-- Joint non-degenerate witness for **Theorem 4 (`thm:pairwise-intersecting`)** on `|ℐ| = 3`. -/
theorem witness_pairwise_intersecting :
    (solveSingleIntervalCoveredM agreeableList (fun x => x ^ 2)).ret =
      some (optCost (fun x => x ^ 2) agreeableFinset) ∧
    (solveSingleIntervalCoveredM agreeableList (fun x => x ^ 2)).time ≤ 100 * 4 ^ 6 := by
  simpa [agreeableFinset_card] using
    solvePairwiseIntersectingM_correct_and_time agreeableList_nodup agreeableList_mem_iff
      (fun x => x ^ 2) agreeableFinset_pairwise_intersecting

/-- Joint non-degenerate witness for **Lemma 9 (`lem:lower-bound`)** at `n = 3`. -/
theorem witness_lower_bound_n3 :
    ∃ ℐ : Finset RealInterval, ℐ.card = 3 ∧ 4 ≤ (exposedLengthsFinset ℐ).card ∧
      ∀ E ∈ exposedParts ℐ, ∃ σ : Ordering ℐ, ∀ k : Fin ℐ.card,
        intervalSetLength (exposedPart σ k) ≠ intervalSetLength E :=
  ⟨lowerBoundInstance 3, by simpa using exists_lower_bound_instance (n := 3) (by omega)⟩

/-- Joint non-degenerate witness for **Theorem 6** and **Corollaries 2–3** (`Partition` + NP-hard
cost families). -/
theorem witness_np_hardness :
    Continuous hardIncCost ∧ StrictMono hardIncCost ∧
    Continuous hardDecCost ∧ StrictAnti hardDecCost ∧
    SubadditiveOnNonneg hardSubaddCost ∧ SuperadditiveOnNonneg hardSuperaddCost ∧
    NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardIncCost) ∧
    NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardDecCost) ∧
    NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardSubaddCost) ∧
    NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardSuperaddCost) :=
  ⟨hardIncCost_continuous_strictMono_npHard.1,
   hardIncCost_continuous_strictMono_npHard.2.1,
   hardDecCost_continuous_strictAnti_npHard.1,
   hardDecCost_continuous_strictAnti_npHard.2.1,
   hardSubaddCost_subadditive_npHard.1,
   hardSuperaddCost_superadditive_npHard.1,
   hardIncCost_continuous_strictMono_npHard.2.2,
   hardDecCost_continuous_strictAnti_npHard.2.2,
   hardSubaddCost_subadditive_npHard.2,
   hardSuperaddCost_superadditive_npHard.2⟩

/-- Joint non-degenerate witness for **Theorem 7 (`thm:parameter-alpha`)** on `witnessFinset`
(`|ℐ| = 3`, `α_ℐ ≥ 2`). -/
theorem witness_parameter_alpha :
    2 ≤ alphaParam witnessFinset ∧
    (solveByAlphaM witnessList (fun x => x ^ 2)).ret =
      some (optCost (fun x => x ^ 2) witnessFinset) ∧
    (solveByAlphaM witnessList (fun x => x ^ 2)).time ≤
      64 * (2 * witnessFinset.card + 2) ^ (2 * alphaParam witnessFinset + 4) :=
  ⟨two_le_alphaParam_witness,
   solveByAlphaM_correct_and_time witnessList_nodup witnessList_mem_iff (fun x => x ^ 2)⟩

/-- Joint non-degenerate witnesses for **Theorem 8 (`thm:fpt-subintervals`)** on both nested
(`s_ℐ ≥ 1`) and agreeable (`s_ℐ = 0`) 3-interval instances. -/
theorem witness_parameter_subintervals :
    1 ≤ subintervalParam witnessFinset ∧
    (solveBySubintervalsM witnessList (fun x => x ^ 2)).ret =
      some (optCost (fun x => x ^ 2) witnessFinset) ∧
    (solveBySubintervalsM witnessList (fun x => x ^ 2)).time ≤
      128 * (witnessFinset.card + 1) ^ 5 * 2 ^ subintervalParam witnessFinset ∧
    subintervalParam agreeableFinset = 0 ∧
    (solveBySubintervalsM agreeableList (fun x => x ^ 2)).ret =
      some (optCost (fun x => x ^ 2) agreeableFinset) ∧
    (solveBySubintervalsM agreeableList (fun x => x ^ 2)).time ≤ 128 * 4 ^ 5 := by
  obtain ⟨h1, h2⟩ := solveBySubintervalsM_correct_and_time witnessList_nodup witnessList_mem_iff
    (fun x => x ^ 2)
  obtain ⟨h3, h4⟩ := solveBySubintervalsM_agreeable_poly agreeableList_nodup agreeableList_mem_iff
    agreeableFinset_isAgreeable (fun x => x ^ 2)
  rw [agreeableFinset_card] at h4
  exact ⟨one_le_subintervalParam_witness, h1, h2,
    (subintervalParam_eq_zero_iff_isAgreeable agreeableFinset).mpr agreeableFinset_isAgreeable,
    h3, h4⟩

end Papers.arxiv_2604_24237
