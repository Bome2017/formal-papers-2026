module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Frommann, "Rule-Induced Behavior of
   Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making",
   arXiv:2607.20731, https://arxiv.org/abs/2607.20731v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzyNumber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fuzzy Scalar Objective Formulation, Rule Plateaus, and Candidate Selection Definitions

This module formalizes the fuzzy scalar objective formulation, implicit and explicit rule
aggregation, rule-activation plateaus, candidate minimization with tie-breaking, and shared
diagnostic behavior-classification data types from Olaf Frommann, *"Rule-Induced Behavior of Fuzzy
Scalar Objective Functions for Reliable Multi-Criteria Decision Making"* (`arXiv:2607.20731`), in
standard Lean axioms:

1. **Output evaluation sets, Lebesgue area centroids, and Sugeno scalarization**:
   `OutputClass`, `outputTriangularSet`, admissibility on `[0, 1]`, exact Lebesgue area centroids
   `1/6`, `1/2`, `5/6` (`classCentroid`), scaled scores `0`, `1/2`, `1` (`scaledClassScore`), and
   `totalStrength`, `fuzzyCentroidValue`, and `fuzzyObjective` with unit-interval bounds, boundary
   characterizations, scale invariance, and strict preference monotonicity.
2. **Implicit vs. explicit rule bases, configurations, and parabolic memberships**:
   `FuzzyRule`, `MembershipPlacement`, `FuzzyConfig` (`configC1`–`configC4`), `implicitStrength`,
   `explicitStrength`, `accumulatedStrength`, and parabolic criterion memberships on `[0, 1]`.
3. **Rule-activation plateaus**:
   `IsSingleConsequentActive`, collapse of `fuzzyCentroidValue` and `fuzzyObjective` to
   `classCentroid k` and `scaledClassScore k`, region constancy, single-consequent explicit-rule
   plateau formation, and competing-consequent plateau breaking.
4. **Candidate minimization, tie fraction, tie-breaking, and behavior types**:
   `validCandidates`, `validityFraction`, `minFuzzyObjective`, `tieTol`, `tiedMinimizers`,
   `tieFraction`, `refDistSq`, `IsTieBrokenOptimum`, `meanOver`, plateau vs. strict-minimum tie
   fractions, tie-broken reference selection, and shared classification types (`FrontBehaviorClass`,
   `FrontMetrics`, `DominatedBehaviorClass`, `DominatedMetrics`).

## Main declarations

- `Papers.arxiv_2607_20731.OutputClass`, `Papers.arxiv_2607_20731.outputTriangularSet`,
  `Papers.arxiv_2607_20731.isAdmissibleFuzzySet_outputTriangularSet`,
  `Papers.arxiv_2607_20731.classCentroid`, `Papers.arxiv_2607_20731.area_outputTriangularSet`,
  `Papers.arxiv_2607_20731.firstMoment_outputTriangularSet`,
  `Papers.arxiv_2607_20731.areaCentroid_outputTriangularSet`,
  `Papers.arxiv_2607_20731.scaledClassScore`.
- `Papers.arxiv_2607_20731.totalStrength`, `Papers.arxiv_2607_20731.fuzzyCentroidValue`,
  `Papers.arxiv_2607_20731.fuzzyObjective`, `Papers.arxiv_2607_20731.fuzzyObjective_eq_affine`,
  `Papers.arxiv_2607_20731.fuzzyObjective_eq_weighted_scaledClassScore`,
  `Papers.arxiv_2607_20731.fuzzyObjective_eq_half_tolerable_add_undesirable`,
  `Papers.arxiv_2607_20731.fuzzyObjective_strictAnti_desirable`,
  `Papers.arxiv_2607_20731.fuzzyObjective_strictMono_undesirable`.
- `Papers.arxiv_2607_20731.FuzzyRule`, `Papers.arxiv_2607_20731.MembershipPlacement`,
  `Papers.arxiv_2607_20731.FuzzyConfig`, `Papers.arxiv_2607_20731.configC1`–`configC4`,
  `Papers.arxiv_2607_20731.implicitStrength`, `Papers.arxiv_2607_20731.explicitStrength`,
  `Papers.arxiv_2607_20731.accumulatedStrength`,
  `Papers.arxiv_2607_20731.IsSingleConsequentActive`.
- `Papers.arxiv_2607_20731.validCandidates`, `Papers.arxiv_2607_20731.validityFraction`,
  `Papers.arxiv_2607_20731.minFuzzyObjective`, `Papers.arxiv_2607_20731.tieTol`,
  `Papers.arxiv_2607_20731.tiedMinimizers`, `Papers.arxiv_2607_20731.tieFraction`,
  `Papers.arxiv_2607_20731.refDistSq`, `Papers.arxiv_2607_20731.IsTieBrokenOptimum`,
  `Papers.arxiv_2607_20731.meanOver`, `Papers.arxiv_2607_20731.FrontBehaviorClass`,
  `Papers.arxiv_2607_20731.FrontMetrics`, `Papers.arxiv_2607_20731.DominatedBehaviorClass`,
  `Papers.arxiv_2607_20731.DominatedMetrics`.

## Source correspondence

All anchors refer to `manuscript.tex`:

- `\label{sec:fuzzy_formulation}`, `\label{eq:fuzzy_objective}`:
  `OutputClass`, `outputTriangularSet`, `isAdmissibleFuzzySet_outputTriangularSet`,
  `classCentroid`, `area_outputTriangularSet`, `firstMoment_outputTriangularSet`,
  `areaCentroid_outputTriangularSet`, `scaledClassScore`, `totalStrength`, `fuzzyCentroidValue`,
  `fuzzyObjective`, `fuzzyObjective_eq_affine`, `fuzzyObjective_eq_weighted_scaledClassScore`,
  `fuzzyObjective_eq_half_tolerable_add_undesirable`, `parabolicGlobalDesirable`,
  `parabolicGlobalUndesirable`, `parabolicRefDesirable`, `parabolicRefTolerable`,
  `parabolicRefUndesirable`.
- `\label{sec:implicit_explicit_rules}`, `\label{sec:configs_rules}`:
  `FuzzyRule`, `MembershipPlacement`, `FuzzyConfig`, `configC1`–`configC4`, `implicitStrength`,
  `implicitStrength_fin_two`, `explicitStrength`, `accumulatedStrength`.
- `\label{sec:rule_activation_plateaus}`,
  `\label{eq:single_consequent_scaled_plateau}`:
  `IsSingleConsequentActive`, `IsSingleConsequentActive.fuzzyCentroidValue_eq`,
  `IsSingleConsequentActive.fuzzyObjective_eq`,
  `fuzzyObjective_const_on_of_isSingleConsequentActive`,
  `isSingleConsequentActive_accumulatedStrength_false`,
  `fuzzyObjective_ne_of_undesirable_ratio_ne`, `fuzzyObjective_ne_of_tolerable_ratio_ne`.
- `\label{sec:metrics}`,
  `\label{tab:dominated_class_rules}`:
  `validCandidates`, `validityFraction`, `minFuzzyObjective`, `tieTol`, `tiedMinimizers`,
  `tieFraction`, `refDistSq`, `IsTieBrokenOptimum`, `meanOver`,
  `tieFraction_eq_one_of_singleConsequent`, `tieFraction_eq_inv_card_of_strict_min`,
  `exists_isTieBrokenOptimum`, `IsTieBrokenOptimum.criteria_eq_of_mem`,
  `IsTieBrokenOptimum.eq_of_injOn`, `FrontBehaviorClass`, `FrontMetrics`,
  `DominatedBehaviorClass`, `DominatedMetrics`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20731

/-! ### 1. Output classes, triangular evaluation sets, centroids, and scaled scores -/

/-- The three linguistic output evaluation classes: desirable, tolerable, and undesirable. -/
inductive OutputClass where
  | desirable | tolerable | undesirable
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of the three output classes. -/
instance instFintypeOutputClass : Fintype OutputClass where
  elems := {.desirable, .tolerable, .undesirable}
  complete := by rintro (_ | _ | _) <;> simp

/-- There are exactly three output evaluation classes. -/
@[simp, grind =] theorem card_outputClass : Fintype.card OutputClass = 3 := rfl

/-- Summation over `OutputClass` expands to the desirable, tolerable, and undesirable terms. -/
@[simp] theorem sum_outputClass {M : Type*} [AddCommMonoid M] (f : OutputClass → M) :
    ∑ k : OutputClass, f k = f .desirable + f .tolerable + f .undesirable := by
  change ({.desirable, .tolerable, .undesirable} : Finset OutputClass).sum f = _
  simp [add_assoc]

/-- Symmetric triangular fuzzy output evaluation sets on `[0, 1]` for the desirable (`[0, 1/3]`,
mode `1/6`), tolerable (`[1/3, 2/3]`, mode `1/2`), and undesirable (`[2/3, 1]`, mode `5/6`)
classes. -/
noncomputable def outputTriangularSet : OutputClass → ℝ → ℝ
  | .desirable => FuzzySet.triangularMembership 0 (1 / 6) (1 / 3)
  | .tolerable => FuzzySet.triangularMembership (1 / 3) (1 / 2) (2 / 3)
  | .undesirable => FuzzySet.triangularMembership (2 / 3) (5 / 6) 1
/-- Evaluation of `outputTriangularSet` on `.desirable`. -/
@[simp, grind =] theorem outputTriangularSet_desirable :
    outputTriangularSet .desirable = FuzzySet.triangularMembership 0 (1 / 6) (1 / 3) := rfl
/-- Evaluation of `outputTriangularSet` on `.tolerable`. -/
@[simp, grind =] theorem outputTriangularSet_tolerable :
    outputTriangularSet .tolerable = FuzzySet.triangularMembership (1 / 3) (1 / 2) (2 / 3) := rfl
/-- Evaluation of `outputTriangularSet` on `.undesirable`. -/
@[simp, grind =] theorem outputTriangularSet_undesirable :
    outputTriangularSet .undesirable = FuzzySet.triangularMembership (2 / 3) (5 / 6) 1 := rfl

/-- Continuity of each triangular output evaluation set on `ℝ`. -/
theorem continuous_outputTriangularSet (k : OutputClass) : Continuous (outputTriangularSet k) := by
  cases k <;> exact FuzzySet.continuous_triangularMembership _ _ _

private lemma isAdmissibleFuzzySet_triangular_unitInterval {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1) :
    FuzzySet.IsAdmissibleFuzzySet (FuzzySet.triangularMembership a b c) (Set.Icc 0 1) := by
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < c - b := sub_pos.mpr hbc
  refine
    { mem_Icc := fun z _ ↦ ?_
      domain_nonempty := Set.nonempty_Icc.mpr zero_le_one
      domain_isClosed := isClosed_Icc
      domain_isCompact := isCompact_Icc
      domain_convex := convex_Icc 0 1
      isClosed_superlevel := fun _ _ ↦
        (FuzzySet.continuous_triangularMembership a b c).continuousOn.preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      convex_fuzzy := ?_
      exists_eq_one := ⟨b, ⟨ha.trans hab.le, hbc.le.trans hc⟩, ?_⟩ }
  · rw [FuzzySet.triangularMembership_apply]; refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
    by_cases hzb : z ≤ b
    · exact (min_le_left _ _).trans ((div_le_one h1).mpr (by linarith))
    · exact (min_le_right _ _).trans ((div_le_one h2).mpr (by linarith))
  · rw [FuzzySet.isConvexFuzzySet_iff_forall_convex_superlevel (convex_Icc 0 1)]; intro α
    by_cases hα : 0 < α
    · have h_eq : {z : ℝ | z ∈ Set.Icc 0 1 ∧ α ≤ FuzzySet.triangularMembership a b c z} =
          Set.Icc 0 1 ∩ Set.Icc (a + α * (b - a)) (c - α * (c - b)) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, FuzzySet.triangularMembership_apply,
          le_max_iff, or_iff_right (not_le.mpr hα), le_min_iff, le_div_iff₀ h1, le_div_iff₀ h2,
          Set.mem_Icc]
        exact ⟨fun ⟨hz, hL, hR⟩ ↦ ⟨hz, by linarith, by linarith⟩,
          fun ⟨hz, hL, hR⟩ ↦ ⟨hz, by linarith, by linarith⟩⟩
      rw [h_eq]; exact (convex_Icc 0 1).inter (convex_Icc _ _)
    · have h_eq : {z : ℝ | z ∈ Set.Icc 0 1 ∧ α ≤ FuzzySet.triangularMembership a b c z} =
          Set.Icc 0 1 := by
        ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp,
          FuzzySet.triangularMembership_apply]
        exact fun _ ↦ (not_lt.mp hα).trans (le_max_left 0 _)
      rw [h_eq]; exact convex_Icc 0 1
  · rw [FuzzySet.triangularMembership_apply, div_self h1.ne', div_self h2.ne', min_self,
      max_eq_right zero_le_one]

/-- Each triangular output evaluation set defines an admissible fuzzy set on `[0, 1]`. -/
theorem isAdmissibleFuzzySet_outputTriangularSet (k : OutputClass) :
    FuzzySet.IsAdmissibleFuzzySet (outputTriangularSet k) (Set.Icc 0 1) := by
  cases k <;> exact isAdmissibleFuzzySet_triangular_unitInterval
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every `y ∈ [0, 1]` has unit-interval membership grade `outputTriangularSet k y ∈ [0, 1]`. -/
theorem outputTriangularSet_mem_Icc (k : OutputClass) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    outputTriangularSet k y ∈ Set.Icc 0 1 :=
  (isAdmissibleFuzzySet_outputTriangularSet k).mem_Icc hy

/-- Area centroid `s_k` of the triangular output evaluation set for class `k` on `[0, 1]`. -/
noncomputable def classCentroid : OutputClass → ℝ
  | .desirable => 1 / 6 | .tolerable => 1 / 2 | .undesirable => 5 / 6
/-- Area centroid of `.desirable` (`1 / 6`). -/
@[simp, grind =] theorem classCentroid_desirable : classCentroid .desirable = 1 / 6 := rfl
/-- Area centroid of `.tolerable` (`1 / 2`). -/
@[simp, grind =] theorem classCentroid_tolerable : classCentroid .tolerable = 1 / 2 := rfl
/-- Area centroid of `.undesirable` (`5 / 6`). -/
@[simp, grind =] theorem classCentroid_undesirable : classCentroid .undesirable = 5 / 6 := rfl

/-- Every output class centroid lies in `[1 / 6, 5 / 6]`. -/
theorem classCentroid_mem_Icc (k : OutputClass) : classCentroid k ∈ Set.Icc (1 / 6) (5 / 6) := by
  cases k <;> norm_num [classCentroid]

private lemma triangularMembership_eq_zero_of_le {a b c y : ℝ} (hab : a < b) (hy : y ≤ a) :
    FuzzySet.triangularMembership a b c y = 0 := by
  rw [FuzzySet.triangularMembership_apply]
  exact max_eq_left ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

private lemma triangularMembership_eq_zero_of_ge {a b c y : ℝ} (hbc : b < c) (hy : c ≤ y) :
    FuzzySet.triangularMembership a b c y = 0 := by
  rw [FuzzySet.triangularMembership_apply]
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

private lemma triangularMembership_eq_left_of_mem_Icc {a b c y : ℝ} (hab : a < b) (hbc : b < c)
    (hy : y ∈ Set.Icc a b) : FuzzySet.triangularMembership a b c y = (y - a) / (b - a) := by
  rcases hy with ⟨hya, hyb⟩
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < c - b := sub_pos.mpr hbc
  rw [FuzzySet.triangularMembership_apply,
    min_eq_left (((div_le_one h1).mpr (by linarith)).trans ((one_le_div h2).mpr (by linarith))),
    max_eq_right (div_nonneg (by linarith) h1.le)]

private lemma triangularMembership_eq_right_of_mem_Icc {a b c y : ℝ} (hab : a < b) (hbc : b < c)
    (hy : y ∈ Set.Icc b c) : FuzzySet.triangularMembership a b c y = (c - y) / (c - b) := by
  rcases hy with ⟨hyb, hyc⟩
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < c - b := sub_pos.mpr hbc
  rw [FuzzySet.triangularMembership_apply,
    min_eq_right (((div_le_one h2).mpr (by linarith)).trans ((one_le_div h1).mpr (by linarith))),
    max_eq_right (div_nonneg (by linarith) h2.le)]

private lemma split_unit_interval_integral {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    ∫ y in (0 : ℝ)..1, f y = (∫ y in (0 : ℝ)..a, f y) + (∫ y in a..b, f y) +
      (∫ y in b..c, f y) + (∫ y in c..1, f y) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
        (hf.intervalIntegrable a 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
        (hf.intervalIntegrable b 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable b c)
        (hf.intervalIntegrable c 1)]; ring

private lemma hasDerivAt_of_eq {F G : ℝ → ℝ} {f' g' y : ℝ} (h : HasDerivAt F f' y)
    (hFG : F = G) (hfg : f' = g') : HasDerivAt G g' y := hFG ▸ hfg ▸ h

private lemma area_triangular_unitInterval {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ 1) : ∫ y in (0 : ℝ)..1, FuzzySet.triangularMembership a b c y = (c - a) / 2 := by
  rw [split_unit_interval_integral (FuzzySet.continuous_triangularMembership a b c) a b c]
  have h0a : ∫ y in (0 : ℝ)..a, FuzzySet.triangularMembership a b c y = 0 := by
    have heq : Set.EqOn (FuzzySet.triangularMembership a b c) (fun _ ↦ (0 : ℝ))
        (Set.uIcc 0 a) := fun y hy ↦ by
      rw [Set.uIcc_of_le ha] at hy; exact triangularMembership_eq_zero_of_le hab hy.2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hc1 : ∫ y in c..1, FuzzySet.triangularMembership a b c y = 0 := by
    have heq : Set.EqOn (FuzzySet.triangularMembership a b c) (fun _ ↦ (0 : ℝ))
        (Set.uIcc c 1) := fun y hy ↦ by
      rw [Set.uIcc_of_le hc] at hy; exact triangularMembership_eq_zero_of_ge hbc hy.1
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hab_int : ∫ y in a..b, FuzzySet.triangularMembership a b c y = (b - a) / 2 := by
    have heq : Set.EqOn (FuzzySet.triangularMembership a b c) (fun y ↦ (y - a) / (b - a))
        (Set.uIcc a b) := fun y hy ↦ by
      rw [Set.uIcc_of_le hab.le] at hy; exact triangularMembership_eq_left_of_mem_Icc hab hbc hy
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ ((t - a) ^ 2 / 2) / (b - a)) ((y - a) / (b - a)) y := fun y _ ↦
      hasDerivAt_of_eq (((hasDerivAt_id y).sub_const a).pow 2 |>.div_const 2 |>.div_const (b - a))
        (by ext t; simp) (by simp only [id_eq]; push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.sub continuous_const).div_const (b - a)).intervalIntegrable a b)]
    have : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp; ring
  have hbc_int : ∫ y in b..c, FuzzySet.triangularMembership a b c y = (c - b) / 2 := by
    have heq : Set.EqOn (FuzzySet.triangularMembership a b c) (fun y ↦ (c - y) / (c - b))
        (Set.uIcc b c) := fun y hy ↦ by
      rw [Set.uIcc_of_le hbc.le] at hy; exact triangularMembership_eq_right_of_mem_Icc hab hbc hy
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc b c,
        HasDerivAt (fun t ↦ -(((c - t) ^ 2 / 2) / (c - b))) ((c - y) / (c - b)) y := fun y _ ↦
      hasDerivAt_of_eq
        ((((hasDerivAt_const y c).sub (hasDerivAt_id y)).pow 2
          |>.div_const 2 |>.div_const (c - b)).neg)
        (by ext t; simp) (by simp only [Pi.sub_apply, id_eq]; push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).div_const (c - b)).intervalIntegrable b c)]
    have : c - b ≠ 0 := sub_ne_zero.mpr hbc.ne'; field_simp; ring
  rw [h0a, hab_int, hbc_int, hc1]; ring

private lemma firstMoment_triangular_unitInterval {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ 1) :
    ∫ y in (0 : ℝ)..1, y * FuzzySet.triangularMembership a b c y =
      (c - a) * (a + b + c) / 6 := by
  have hcont : Continuous fun y ↦ y * FuzzySet.triangularMembership a b c y :=
    continuous_id.mul (FuzzySet.continuous_triangularMembership a b c)
  rw [split_unit_interval_integral hcont a b c]
  have h0a : ∫ y in (0 : ℝ)..a, y * FuzzySet.triangularMembership a b c y = 0 := by
    have heq : Set.EqOn (fun y ↦ y * FuzzySet.triangularMembership a b c y) (fun _ ↦ (0 : ℝ))
        (Set.uIcc 0 a) := fun y hy ↦ by
      rw [Set.uIcc_of_le ha] at hy; change y * FuzzySet.triangularMembership a b c y = 0
      rw [triangularMembership_eq_zero_of_le hab hy.2, mul_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hc1 : ∫ y in c..1, y * FuzzySet.triangularMembership a b c y = 0 := by
    have heq : Set.EqOn (fun y ↦ y * FuzzySet.triangularMembership a b c y) (fun _ ↦ (0 : ℝ))
        (Set.uIcc c 1) := fun y hy ↦ by
      rw [Set.uIcc_of_le hc] at hy; change y * FuzzySet.triangularMembership a b c y = 0
      rw [triangularMembership_eq_zero_of_ge hbc hy.1, mul_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hab_int : ∫ y in a..b, y * FuzzySet.triangularMembership a b c y =
      (b - a) * (2 * b + a) / 6 := by
    have heq : Set.EqOn (fun y ↦ y * FuzzySet.triangularMembership a b c y)
        (fun y ↦ y * ((y - a) / (b - a))) (Set.uIcc a b) := fun y hy ↦ by
      rw [Set.uIcc_of_le hab.le] at hy
      change y * FuzzySet.triangularMembership a b c y = y * ((y - a) / (b - a))
      rw [triangularMembership_eq_left_of_mem_Icc hab hbc hy]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ (t ^ 3 / 3 - a * (t ^ 2 / 2)) / (b - a))
          (y * ((y - a) / (b - a))) y := fun y _ ↦
      hasDerivAt_of_eq
        (((((hasDerivAt_id y).pow 3).div_const 3).sub
          ((((hasDerivAt_id y).pow 2).div_const 2).const_mul a)).div_const (b - a))
        (by ext t; simp) (by simp only [id_eq]; push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul ((continuous_id.sub continuous_const).div_const
        (b - a))).intervalIntegrable a b)]
    have : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp; ring
  have hbc_int : ∫ y in b..c, y * FuzzySet.triangularMembership a b c y =
      (c - b) * (c + 2 * b) / 6 := by
    have heq : Set.EqOn (fun y ↦ y * FuzzySet.triangularMembership a b c y)
        (fun y ↦ y * ((c - y) / (c - b))) (Set.uIcc b c) := fun y hy ↦ by
      rw [Set.uIcc_of_le hbc.le] at hy
      change y * FuzzySet.triangularMembership a b c y = y * ((c - y) / (c - b))
      rw [triangularMembership_eq_right_of_mem_Icc hab hbc hy]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc b c,
        HasDerivAt (fun t ↦ (c * (t ^ 2 / 2) - t ^ 3 / 3) / (c - b))
          (y * ((c - y) / (c - b))) y := fun y _ ↦
      hasDerivAt_of_eq
        ((((((hasDerivAt_id y).pow 2).div_const 2).const_mul c).sub
          (((hasDerivAt_id y).pow 3).div_const 3)).div_const (c - b))
        (by ext t; simp) (by simp only [id_eq]; push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul ((continuous_const.sub continuous_id).div_const
        (c - b))).intervalIntegrable b c)]
    have : c - b ≠ 0 := sub_ne_zero.mpr hbc.ne'; field_simp; ring
  rw [h0a, hab_int, hbc_int, hc1]; ring

/-- Each triangular output evaluation set on `[0, 1]` has Lebesgue area `1 / 6`. -/
theorem area_outputTriangularSet (k : OutputClass) :
    ∫ y in (0 : ℝ)..1, outputTriangularSet k y = 1 / 6 := by
  cases k <;>
    · simp only [outputTriangularSet_desirable, outputTriangularSet_tolerable,
        outputTriangularSet_undesirable]
      rw [area_triangular_unitInterval (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num

/-- Each triangular output evaluation set on `[0, 1]` has first Lebesgue moment
`classCentroid k / 6`. -/
theorem firstMoment_outputTriangularSet (k : OutputClass) :
    ∫ y in (0 : ℝ)..1, y * outputTriangularSet k y = classCentroid k / 6 := by
  cases k <;>
    · simp only [outputTriangularSet_desirable, outputTriangularSet_tolerable,
        outputTriangularSet_undesirable, classCentroid_desirable, classCentroid_tolerable,
        classCentroid_undesirable]
      rw [firstMoment_triangular_unitInterval
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num

/-- Lebesgue area-centroid theorem: the area centroid of `outputTriangularSet k` over `[0, 1]`
equals `classCentroid k` (`1/6`, `1/2`, and `5/6` for desirable, tolerable, and undesirable). -/
theorem areaCentroid_outputTriangularSet (k : OutputClass) :
    (∫ y in (0 : ℝ)..1, y * outputTriangularSet k y) /
      (∫ y in (0 : ℝ)..1, outputTriangularSet k y) = classCentroid k := by
  rw [firstMoment_outputTriangularSet, area_outputTriangularSet]; ring

/-- Unit-interval-scaled class score `q_k` (`0`, `1/2`, `1`) corresponding to output class `k`. -/
noncomputable def scaledClassScore : OutputClass → ℝ
  | .desirable => 0 | .tolerable => 1 / 2 | .undesirable => 1
/-- Scaled class score of `.desirable` (`0`). -/
@[simp, grind =] theorem scaledClassScore_desirable : scaledClassScore .desirable = 0 := rfl
/-- Scaled class score of `.tolerable` (`1 / 2`). -/
@[simp, grind =] theorem scaledClassScore_tolerable : scaledClassScore .tolerable = 1 / 2 := rfl
/-- Scaled class score of `.undesirable` (`1`). -/
@[simp, grind =] theorem scaledClassScore_undesirable : scaledClassScore .undesirable = 1 := rfl

/-- Linear scaling from `[s_d, s_u]` to `[0, 1]` maps `classCentroid k` to `scaledClassScore k`. -/
theorem scaledClassScore_eq_affine_classCentroid (k : OutputClass) :
    (classCentroid k - classCentroid .desirable) /
      (classCentroid .undesirable - classCentroid .desirable) = scaledClassScore k := by
  cases k <;> norm_num [classCentroid, scaledClassScore]

/-- Every scaled class score lies in `[0, 1]`. -/
theorem scaledClassScore_mem_Icc (k : OutputClass) : scaledClassScore k ∈ Set.Icc 0 1 := by
  cases k <;> norm_num [scaledClassScore]

/-- Total accumulated rule strength `R_d + R_t + R_u` across the three output classes. -/
def totalStrength (R : OutputClass → ℝ) : ℝ := R .desirable + R .tolerable + R .undesirable
/-- Definitional unfolding of `totalStrength`. -/
lemma totalStrength_def (R : OutputClass → ℝ) :
    totalStrength R = R .desirable + R .tolerable + R .undesirable := rfl
/-- Evaluation formula for `totalStrength`. -/
@[simp, grind =] lemma totalStrength_apply (R : OutputClass → ℝ) :
    totalStrength R = R .desirable + R .tolerable + R .undesirable := rfl

/-- `totalStrength` equals the `Fintype` sum over `OutputClass`. -/
theorem totalStrength_eq_sum (R : OutputClass → ℝ) : totalStrength R = ∑ k : OutputClass, R k := by
  rw [sum_outputClass, totalStrength_def]

/-- Nonnegativity of `totalStrength` when each output class strength is nonnegative. -/
theorem totalStrength_nonneg {R : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k) : 0 ≤ totalStrength R := by
  have := hR .desirable; have := hR .tolerable; have := hR .undesirable
  rw [totalStrength_def]; linarith

/-- Unscaled centroid-based fuzzy value `(s_d R_d + s_t R_t + s_u R_u) / (R_d + R_t + R_u)`. -/
noncomputable def fuzzyCentroidValue (R : OutputClass → ℝ) : ℝ :=
  (classCentroid .desirable * R .desirable + classCentroid .tolerable * R .tolerable +
    classCentroid .undesirable * R .undesirable) / totalStrength R
/-- Definitional unfolding of `fuzzyCentroidValue`. -/
lemma fuzzyCentroidValue_def (R : OutputClass → ℝ) :
    fuzzyCentroidValue R =
      (classCentroid .desirable * R .desirable + classCentroid .tolerable * R .tolerable +
        classCentroid .undesirable * R .undesirable) / totalStrength R := rfl

/-- `fuzzyCentroidValue` expressed via summation over `OutputClass`. -/
theorem fuzzyCentroidValue_eq_sum (R : OutputClass → ℝ) :
    fuzzyCentroidValue R = (∑ k : OutputClass, classCentroid k * R k) / totalStrength R := by
  rw [sum_outputClass, fuzzyCentroidValue_def]

/-- Minimized unit-interval-scaled fuzzy scalar objective `(F_c - s_d) / (s_u - s_d)`. -/
noncomputable def fuzzyObjective (R : OutputClass → ℝ) : ℝ :=
  (fuzzyCentroidValue R - classCentroid .desirable) /
    (classCentroid .undesirable - classCentroid .desirable)
/-- Definitional unfolding of `fuzzyObjective`. -/
lemma fuzzyObjective_def (R : OutputClass → ℝ) :
    fuzzyObjective R =
      (fuzzyCentroidValue R - classCentroid .desirable) /
        (classCentroid .undesirable - classCentroid .desirable) := rfl

/-- Explicit affine centroid representation `(3/2) * F_c - 1/4` of `fuzzyObjective`. -/
theorem fuzzyObjective_eq_affine (R : OutputClass → ℝ) :
    fuzzyObjective R =
      (3 / 2) * ((classCentroid .desirable * R .desirable +
        classCentroid .tolerable * R .tolerable +
        classCentroid .undesirable * R .undesirable) / totalStrength R) - 1 / 4 := by
  rw [fuzzyObjective_def, fuzzyCentroidValue_def, classCentroid_desirable,
    classCentroid_undesirable]; ring

/-- Zero-order Sugeno representation of `fuzzyObjective` as the normalized weighted mean of
`scaledClassScore` whenever `totalStrength R ≠ 0`. -/
theorem fuzzyObjective_eq_weighted_scaledClassScore {R : OutputClass → ℝ}
    (hpos : totalStrength R ≠ 0) :
    fuzzyObjective R =
      (scaledClassScore .desirable * R .desirable +
        scaledClassScore .tolerable * R .tolerable +
        scaledClassScore .undesirable * R .undesirable) / totalStrength R := by
  rw [fuzzyObjective_eq_affine]
  simp only [classCentroid_desirable, classCentroid_tolerable, classCentroid_undesirable,
    scaledClassScore_desirable, scaledClassScore_tolerable, scaledClassScore_undesirable]
  rw [totalStrength_def] at hpos ⊢; field_simp; ring

/-- Simplified Sugeno quotient `((1 / 2) * R_t + R_u) / totalStrength R` for `fuzzyObjective`
whenever `totalStrength R ≠ 0`. -/
theorem fuzzyObjective_eq_half_tolerable_add_undesirable {R : OutputClass → ℝ}
    (hpos : totalStrength R ≠ 0) :
    fuzzyObjective R = ((1 / 2) * R .tolerable + R .undesirable) / totalStrength R := by
  rw [fuzzyObjective_eq_weighted_scaledClassScore hpos]
  simp only [scaledClassScore_desirable, scaledClassScore_tolerable, scaledClassScore_undesirable]
  ring

/-- Whenever class strengths are nonnegative and `0 < totalStrength R`, `fuzzyCentroidValue R`
lies in `[1 / 6, 5 / 6]`. -/
theorem fuzzyCentroidValue_mem_Icc {R : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k)
    (hpos : 0 < totalStrength R) : fuzzyCentroidValue R ∈ Set.Icc (1 / 6) (5 / 6) := by
  have := hR .desirable; have := hR .tolerable; have := hR .undesirable
  rw [fuzzyCentroidValue_def, classCentroid_desirable, classCentroid_tolerable,
    classCentroid_undesirable, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  rw [totalStrength_def] at hpos ⊢; exact ⟨by linarith, by linarith⟩

/-- Whenever class strengths are nonnegative and `0 < totalStrength R`, `fuzzyObjective R` lies in
`[0, 1]`. -/
theorem fuzzyObjective_mem_Icc {R : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k)
    (hpos : 0 < totalStrength R) : fuzzyObjective R ∈ Set.Icc 0 1 := by
  have := hR .desirable; have := hR .tolerable; have := hR .undesirable
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable hpos.ne', Set.mem_Icc,
    le_div_iff₀ hpos, div_le_iff₀ hpos]
  rw [totalStrength_def] at hpos ⊢; exact ⟨by linarith, by linarith⟩

/-- Boundary characterization at `0`: for nonnegative strengths with positive total strength,
`fuzzyObjective R = 0` iff both tolerable and undesirable strengths vanish. -/
theorem fuzzyObjective_eq_zero_iff {R : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k)
    (hpos : 0 < totalStrength R) :
    fuzzyObjective R = 0 ↔ R .tolerable = 0 ∧ R .undesirable = 0 := by
  have := hR .tolerable; have := hR .undesirable
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable hpos.ne', div_eq_zero_iff,
    or_iff_left hpos.ne']
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ht0, hu0⟩ ↦ by rw [ht0, hu0]; ring⟩

/-- Boundary characterization at `1`: for nonnegative strengths with positive total strength,
`fuzzyObjective R = 1` iff both desirable and tolerable strengths vanish. -/
theorem fuzzyObjective_eq_one_iff {R : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k)
    (hpos : 0 < totalStrength R) :
    fuzzyObjective R = 1 ↔ R .desirable = 0 ∧ R .tolerable = 0 := by
  have := hR .desirable; have := hR .tolerable
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable hpos.ne', div_eq_iff hpos.ne',
    totalStrength_def]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨hd0, ht0⟩ ↦ by rw [hd0, ht0]; ring⟩

/-- Scale invariance (zero-degree homogeneity) of `fuzzyCentroidValue` for `c ≠ 0`. -/
theorem fuzzyCentroidValue_smul {c : ℝ} (hc : c ≠ 0) (R : OutputClass → ℝ) :
    fuzzyCentroidValue (fun k ↦ c * R k) = fuzzyCentroidValue R := by
  rw [fuzzyCentroidValue_def, fuzzyCentroidValue_def, totalStrength_def, totalStrength_def]
  have hnum : classCentroid .desirable * (c * R .desirable) +
      classCentroid .tolerable * (c * R .tolerable) +
      classCentroid .undesirable * (c * R .undesirable) =
    c * (classCentroid .desirable * R .desirable +
      classCentroid .tolerable * R .tolerable +
      classCentroid .undesirable * R .undesirable) := by ring
  have hden : c * R .desirable + c * R .tolerable + c * R .undesirable =
      c * (R .desirable + R .tolerable + R .undesirable) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Scale invariance (zero-degree homogeneity) of `fuzzyObjective` for `c ≠ 0`. -/
theorem fuzzyObjective_smul {c : ℝ} (hc : c ≠ 0) (R : OutputClass → ℝ) :
    fuzzyObjective (fun k ↦ c * R k) = fuzzyObjective R := by
  rw [fuzzyObjective_def, fuzzyObjective_def, fuzzyCentroidValue_smul hc]

/-- Strict preference monotonicity in the desirable strength: increasing `R .desirable` while
holding tolerable and undesirable strengths fixed with `0 < R .tolerable + R .undesirable`
strictly decreases `fuzzyObjective`. -/
theorem fuzzyObjective_strictAnti_desirable {R R' : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k)
    (htu : 0 < R .tolerable + R .undesirable) (hd : R .desirable < R' .desirable)
    (ht : R' .tolerable = R .tolerable) (hu : R' .undesirable = R .undesirable) :
    fuzzyObjective R' < fuzzyObjective R := by
  have := hR .desirable; have := hR .tolerable; have := hR .undesirable
  have htot : 0 < totalStrength R := by rw [totalStrength_def]; linarith
  have htot' : 0 < totalStrength R' := by rw [totalStrength_def, ht, hu]; linarith
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot'.ne',
    fuzzyObjective_eq_half_tolerable_add_undesirable htot.ne', ht, hu]
  refine div_lt_div_of_pos_left (by linarith) htot ?_
  rw [totalStrength_def, totalStrength_def, ht, hu]; linarith

/-- Strict preference monotonicity in the undesirable strength: increasing `R .undesirable` while
holding desirable and tolerable strengths fixed with `0 < R .desirable + R .tolerable` strictly
increases `fuzzyObjective`. -/
theorem fuzzyObjective_strictMono_undesirable {R R' : OutputClass → ℝ} (hR : ∀ k, 0 ≤ R k)
    (hdt : 0 < R .desirable + R .tolerable) (hu : R .undesirable < R' .undesirable)
    (hd : R' .desirable = R .desirable) (ht : R' .tolerable = R .tolerable) :
    fuzzyObjective R < fuzzyObjective R' := by
  have := hR .desirable; have := hR .tolerable; have := hR .undesirable
  have htot : 0 < totalStrength R := by rw [totalStrength_def]; linarith
  have htot' : 0 < totalStrength R' := by rw [totalStrength_def, hd, ht]; linarith
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot.ne',
    fuzzyObjective_eq_half_tolerable_add_undesirable htot'.ne',
    div_lt_div_iff₀ htot htot', totalStrength_def, totalStrength_def, hd, ht]; nlinarith

/-! ### 2. Implicit vs. explicit rule bases, configurations, and parabolic memberships -/

/-- Explicit multi-criterion fuzzy rule over `n` normalized criteria. -/
@[ext] structure FuzzyRule (n : ℕ) where
  /-- Output consequent class (`desirable`, `tolerable`, or `undesirable`). -/
  consequent : OutputClass
  /-- Activation strength of the rule premise at criterion vector `c : Fin n → ℝ`. -/
  activation : (Fin n → ℝ) → ℝ

/-- Placement policy for desirable and undesirable criterion membership functions. -/
inductive MembershipPlacement where
  | global | referenceBased
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of `MembershipPlacement`. -/
instance instFintypeMembershipPlacement : Fintype MembershipPlacement where
  elems := {.global, .referenceBased}
  complete := by rintro (_ | _) <;> simp

/-- Ablation configuration combining desirable/undesirable membership placement with the implicit
single-criterion baseline-rule policy. -/
@[ext] structure FuzzyConfig where
  /-- Placement policy (`global` vs. `referenceBased`) for desirable/undesirable memberships. -/
  placement : MembershipPlacement
  /-- Whether implicit single-criterion baseline rules are enabled. -/
  useImplicit : Bool
  deriving DecidableEq, Repr

/-- Configuration C1: global desirable/undesirable memberships with implicit baseline rules. -/
def configC1 : FuzzyConfig := { placement := .global, useImplicit := true }
/-- Configuration C2: global desirable/undesirable memberships with explicit rules only. -/
def configC2 : FuzzyConfig := { placement := .global, useImplicit := false }
/-- Configuration C3: reference-based desirable/undesirable memberships with implicit rules. -/
def configC3 : FuzzyConfig := { placement := .referenceBased, useImplicit := true }
/-- Configuration C4: reference-based desirable/undesirable memberships with explicit rules only.
-/
def configC4 : FuzzyConfig := { placement := .referenceBased, useImplicit := false }
/-- Placement field of `configC1`. -/
@[simp, grind =] theorem configC1_placement : configC1.placement = .global := rfl
/-- Implicit-rule flag of `configC1`. -/
@[simp, grind =] theorem configC1_useImplicit : configC1.useImplicit = true := rfl
/-- Placement field of `configC2`. -/
@[simp, grind =] theorem configC2_placement : configC2.placement = .global := rfl
/-- Implicit-rule flag of `configC2`. -/
@[simp, grind =] theorem configC2_useImplicit : configC2.useImplicit = false := rfl
/-- Placement field of `configC3`. -/
@[simp, grind =] theorem configC3_placement : configC3.placement = .referenceBased := rfl
/-- Implicit-rule flag of `configC3`. -/
@[simp, grind =] theorem configC3_useImplicit : configC3.useImplicit = true := rfl
/-- Placement field of `configC4`. -/
@[simp, grind =] theorem configC4_placement : configC4.placement = .referenceBased := rfl
/-- Implicit-rule flag of `configC4`. -/
@[simp, grind =] theorem configC4_useImplicit : configC4.useImplicit = false := rfl

/-- Implicit single-criterion baseline strength `∑ i, m c i k` contributed directly to class `k`.
-/
def implicitStrength {n : ℕ} (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ)
    (c : Fin n → ℝ) (k : OutputClass) : ℝ := ∑ i : Fin n, m c i k
/-- Definitional unfolding of `implicitStrength`. -/
lemma implicitStrength_def {n : ℕ} (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ)
    (c : Fin n → ℝ) (k : OutputClass) : implicitStrength m c k = ∑ i : Fin n, m c i k := rfl

/-- Bi-criteria expansion of `implicitStrength` (`n = 2`) into `m c 0 k + m c 1 k`. -/
theorem implicitStrength_fin_two (m : (Fin 2 → ℝ) → Fin 2 → OutputClass → ℝ)
    (c : Fin 2 → ℝ) (k : OutputClass) : implicitStrength m c k = m c 0 k + m c 1 k :=
  Fin.sum_univ_two fun i ↦ m c i k

/-- Accumulated strength of all explicit rules in `rules` whose consequent equals `k`. -/
def explicitStrength {n : ℕ} (rules : List (FuzzyRule n)) (c : Fin n → ℝ) (k : OutputClass) : ℝ :=
  ((rules.filter fun r ↦ r.consequent == k).map fun r ↦ r.activation c).sum
/-- Definitional unfolding of `explicitStrength`. -/
lemma explicitStrength_def {n : ℕ} (rules : List (FuzzyRule n)) (c : Fin n → ℝ)
    (k : OutputClass) : explicitStrength rules c k =
      ((rules.filter fun r ↦ r.consequent == k).map fun r ↦ r.activation c).sum := rfl
/-- Explicit rule strength of the empty rule list vanishes. -/
@[simp, grind =] theorem explicitStrength_nil {n : ℕ} (c : Fin n → ℝ) (k : OutputClass) :
    explicitStrength ([] : List (FuzzyRule n)) c k = 0 := rfl

/-- Recursive evaluation of `explicitStrength` on `r :: rules`. -/
@[simp] theorem explicitStrength_cons {n : ℕ} (r : FuzzyRule n) (rules : List (FuzzyRule n))
    (c : Fin n → ℝ) (k : OutputClass) :
    explicitStrength (r :: rules) c k =
      (if r.consequent = k then r.activation c else 0) + explicitStrength rules c k := by
  rw [explicitStrength_def, explicitStrength_def, List.filter_cons]
  by_cases h : r.consequent = k <;> simp [h]

/-- Total accumulated strength of `explicitStrength rules c` across all three output classes equals
the sum of all rule activations in `rules`. -/
theorem totalStrength_explicitStrength {n : ℕ} (rules : List (FuzzyRule n)) (c : Fin n → ℝ) :
    totalStrength (explicitStrength rules c) = (rules.map fun r ↦ r.activation c).sum := by
  induction rules with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [totalStrength_def, explicitStrength_cons]; cases h : r.consequent <;> simp <;> ring

/-- Combined accumulated output class strength under implicit-rule policy `useImplicit`. -/
def accumulatedStrength {n : ℕ} (useImplicit : Bool)
    (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ) (rules : List (FuzzyRule n))
    (c : Fin n → ℝ) (k : OutputClass) : ℝ :=
  if useImplicit then implicitStrength m c k + explicitStrength rules c k
  else explicitStrength rules c k
/-- Definitional unfolding of `accumulatedStrength`. -/
lemma accumulatedStrength_def {n : ℕ} (useImplicit : Bool)
    (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ) (rules : List (FuzzyRule n))
    (c : Fin n → ℝ) (k : OutputClass) :
    accumulatedStrength useImplicit m rules c k =
      if useImplicit then implicitStrength m c k + explicitStrength rules c k
      else explicitStrength rules c k := rfl
/-- Evaluation of `accumulatedStrength` when `useImplicit = true`. -/
@[simp, grind =] theorem accumulatedStrength_true {n : ℕ}
    (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ) (rules : List (FuzzyRule n))
    (c : Fin n → ℝ) (k : OutputClass) :
    accumulatedStrength true m rules c k =
      implicitStrength m c k + explicitStrength rules c k := rfl
/-- Evaluation of `accumulatedStrength` when `useImplicit = false`. -/
@[simp, grind =] theorem accumulatedStrength_false {n : ℕ}
    (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ) (rules : List (FuzzyRule n))
    (c : Fin n → ℝ) (k : OutputClass) :
    accumulatedStrength false m rules c k = explicitStrength rules c k := rfl

/-- Nonnegativity of `implicitStrength` when criterion memberships are nonnegative. -/
theorem implicitStrength_nonneg {n : ℕ} {m : (Fin n → ℝ) → Fin n → OutputClass → ℝ}
    {c : Fin n → ℝ} {k : OutputClass} (hm : ∀ i, 0 ≤ m c i k) : 0 ≤ implicitStrength m c k :=
  Finset.sum_nonneg fun i _ ↦ hm i

/-- Nonnegativity of `explicitStrength` when rule activations are nonnegative at `c`. -/
theorem explicitStrength_nonneg {n : ℕ} {rules : List (FuzzyRule n)} {c : Fin n → ℝ}
    (hr : ∀ r ∈ rules, 0 ≤ r.activation c) (k : OutputClass) : 0 ≤ explicitStrength rules c k := by
  induction rules with
  | nil => simp
  | cons r rs ih =>
    rw [explicitStrength_cons]
    have hr0 : 0 ≤ r.activation c := hr r List.mem_cons_self
    have hrs : 0 ≤ explicitStrength rs c k := ih fun r' hr' ↦ hr r' (List.mem_cons_of_mem r hr')
    split_ifs <;> linarith

/-- Nonnegativity of `accumulatedStrength` when memberships and rule activations are nonnegative.
-/
theorem accumulatedStrength_nonneg {n : ℕ} {useImplicit : Bool}
    {m : (Fin n → ℝ) → Fin n → OutputClass → ℝ} {rules : List (FuzzyRule n)} {c : Fin n → ℝ}
    {k : OutputClass} (hm : ∀ i, 0 ≤ m c i k) (hr : ∀ r ∈ rules, 0 ≤ r.activation c) :
    0 ≤ accumulatedStrength useImplicit m rules c k := by
  cases useImplicit
  · exact explicitStrength_nonneg hr k
  · exact add_nonneg (implicitStrength_nonneg hm) (explicitStrength_nonneg hr k)

/-- Under explicit-rules-only inference (`useImplicit = false`) with nonnegative rule activations
at `c`, `0 < totalStrength` holds iff some explicit rule has positive activation at `c`. -/
theorem totalStrength_accumulatedStrength_false_pos_iff {n : ℕ}
    (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ) {rules : List (FuzzyRule n)} {c : Fin n → ℝ}
    (hr : ∀ r ∈ rules, 0 ≤ r.activation c) :
    0 < totalStrength (accumulatedStrength false m rules c) ↔
      ∃ r ∈ rules, 0 < r.activation c := by
  change 0 < totalStrength (explicitStrength rules c) ↔ _; rw [totalStrength_explicitStrength]
  induction rules with
  | nil => simp
  | cons r rs ih =>
    have hr0 : 0 ≤ r.activation c := hr r List.mem_cons_self
    have hrs_nonneg : ∀ r' ∈ rs, 0 ≤ r'.activation c :=
      fun r' hr' ↦ hr r' (List.mem_cons_of_mem r hr')
    have hrs_sum : 0 ≤ (rs.map fun r' ↦ r'.activation c).sum := by
      rw [← totalStrength_explicitStrength]
      exact totalStrength_nonneg fun k ↦ explicitStrength_nonneg hrs_nonneg k
    rw [List.map_cons, List.sum_cons]
    simp only [List.mem_cons, exists_eq_or_imp, ← ih hrs_nonneg]
    refine ⟨fun hpos ↦ ?_, fun h ↦ ?_⟩
    · by_cases hr_pos : 0 < r.activation c
      · exact Or.inl hr_pos
      · exact Or.inr (by linarith)
    · rcases h with hr_pos | hrs_pos <;> linarith

/-- Under implicit baseline rules (`useImplicit = true`) with nonnegative memberships and rule
activations, a single positive membership value `0 < m c i k` guarantees positive total strength.
-/
theorem totalStrength_accumulatedStrength_true_pos {n : ℕ}
    {m : (Fin n → ℝ) → Fin n → OutputClass → ℝ} {rules : List (FuzzyRule n)} {c : Fin n → ℝ}
    (hm : ∀ j l, 0 ≤ m c j l) (hr : ∀ r ∈ rules, 0 ≤ r.activation c)
    {i : Fin n} {k : OutputClass} (hpos : 0 < m c i k) :
    0 < totalStrength (accumulatedStrength true m rules c) := by
  have hik : m c i k ≤ implicitStrength m c k :=
    Finset.single_le_sum (fun j _ ↦ hm j k) (Finset.mem_univ i)
  have h_acc_pos : 0 < accumulatedStrength true m rules c k := by
    rw [accumulatedStrength_true]; linarith [explicitStrength_nonneg hr k]
  have hd0 := accumulatedStrength_nonneg (useImplicit := true) (fun j ↦ hm j .desirable) hr
  have ht0 := accumulatedStrength_nonneg (useImplicit := true) (fun j ↦ hm j .tolerable) hr
  have hu0 := accumulatedStrength_nonneg (useImplicit := true) (fun j ↦ hm j .undesirable) hr
  rw [totalStrength_def]; cases k <;> linarith

/-- Even with `rules = []`, implicit baseline rules yield positive total strength whenever some
criterion membership `m c i k` is positive. -/
theorem totalStrength_accumulatedStrength_true_nil_pos {n : ℕ}
    {m : (Fin n → ℝ) → Fin n → OutputClass → ℝ} {c : Fin n → ℝ}
    (hm : ∀ j l, 0 ≤ m c j l) {i : Fin n} {k : OutputClass} (hpos : 0 < m c i k) :
    0 < totalStrength (accumulatedStrength true m [] c) :=
  totalStrength_accumulatedStrength_true_pos hm (by simp) hpos

/-- Global parabolic desirable membership `(1 - x) ^ 2` on `[0, 1]`. -/
def parabolicGlobalDesirable (x : ℝ) : ℝ := (1 - x) ^ 2
/-- Evaluation of `parabolicGlobalDesirable`. -/
@[simp, grind =] lemma parabolicGlobalDesirable_apply (x : ℝ) :
    parabolicGlobalDesirable x = (1 - x) ^ 2 := rfl

/-- Global parabolic undesirable membership `x ^ 2` on `[0, 1]`. -/
def parabolicGlobalUndesirable (x : ℝ) : ℝ := x ^ 2
/-- Evaluation of `parabolicGlobalUndesirable`. -/
@[simp, grind =] lemma parabolicGlobalUndesirable_apply (x : ℝ) :
    parabolicGlobalUndesirable x = x ^ 2 := rfl

/-- Reference-based parabolic desirable membership: `((ref - x) / ref) ^ 2` for `x < ref`, else
`0`. -/
noncomputable def parabolicRefDesirable (ref x : ℝ) : ℝ :=
  if x < ref then ((ref - x) / ref) ^ 2 else 0
/-- Definitional unfolding of `parabolicRefDesirable`. -/
lemma parabolicRefDesirable_def (ref x : ℝ) :
    parabolicRefDesirable ref x = if x < ref then ((ref - x) / ref) ^ 2 else 0 := rfl

/-- Reference-based parabolic tolerable membership `1 - ((x - ref) / 2) ^ 2`. -/
noncomputable def parabolicRefTolerable (ref x : ℝ) : ℝ := 1 - ((x - ref) / 2) ^ 2
/-- Evaluation of `parabolicRefTolerable`. -/
@[simp, grind =] lemma parabolicRefTolerable_apply (ref x : ℝ) :
    parabolicRefTolerable ref x = 1 - ((x - ref) / 2) ^ 2 := rfl

/-- Reference-based parabolic undesirable membership: `((x - ref) / (1 - ref)) ^ 2` for `ref < x`,
else `0`. -/
noncomputable def parabolicRefUndesirable (ref x : ℝ) : ℝ :=
  if ref < x then ((x - ref) / (1 - ref)) ^ 2 else 0
/-- Definitional unfolding of `parabolicRefUndesirable`. -/
lemma parabolicRefUndesirable_def (ref x : ℝ) :
    parabolicRefUndesirable ref x = if ref < x then ((x - ref) / (1 - ref)) ^ 2 else 0 := rfl

/-- Unit-interval range bound for `parabolicGlobalDesirable` on `[0, 1]`. -/
theorem parabolicGlobalDesirable_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    parabolicGlobalDesirable x ∈ Set.Icc 0 1 := by
  rcases hx with ⟨hx0, hx1⟩; rw [parabolicGlobalDesirable_apply, Set.mem_Icc]
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- Unit-interval range bound for `parabolicGlobalUndesirable` on `[0, 1]`. -/
theorem parabolicGlobalUndesirable_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    parabolicGlobalUndesirable x ∈ Set.Icc 0 1 := by
  rcases hx with ⟨hx0, hx1⟩; rw [parabolicGlobalUndesirable_apply, Set.mem_Icc]
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- `parabolicRefDesirable` is everywhere nonnegative. -/
theorem parabolicRefDesirable_nonneg (ref x : ℝ) : 0 ≤ parabolicRefDesirable ref x := by
  rw [parabolicRefDesirable_def]; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Unit-interval range bound for `parabolicRefDesirable` when `ref ∈ (0, 1)` and `x ∈ [0, 1]`. -/
theorem parabolicRefDesirable_mem_Icc {ref x : ℝ} (href : ref ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc 0 1) : parabolicRefDesirable ref x ∈ Set.Icc 0 1 := by
  rcases href with ⟨href0, _⟩; rcases hx with ⟨hx0, _⟩
  rw [parabolicRefDesirable_def, Set.mem_Icc]; split_ifs with hlt
  · have hq0 : 0 ≤ (ref - x) / ref := div_nonneg (by linarith) href0.le
    have hq1 : (ref - x) / ref ≤ 1 := (div_le_one href0).mpr (by linarith)
    exact ⟨sq_nonneg _, by nlinarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `parabolicRefUndesirable` is everywhere nonnegative. -/
theorem parabolicRefUndesirable_nonneg (ref x : ℝ) : 0 ≤ parabolicRefUndesirable ref x := by
  rw [parabolicRefUndesirable_def]; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Unit-interval range bound for `parabolicRefUndesirable` when `ref ∈ (0, 1)` and `x ∈ [0, 1]`.
-/
theorem parabolicRefUndesirable_mem_Icc {ref x : ℝ} (href : ref ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc 0 1) : parabolicRefUndesirable ref x ∈ Set.Icc 0 1 := by
  rcases href with ⟨_, href1⟩; rcases hx with ⟨_, hx1⟩
  have h1ref : 0 < 1 - ref := sub_pos.mpr href1
  rw [parabolicRefUndesirable_def, Set.mem_Icc]; split_ifs with hlt
  · have hq0 : 0 ≤ (x - ref) / (1 - ref) := div_nonneg (by linarith) h1ref.le
    have hq1 : (x - ref) / (1 - ref) ≤ 1 := (div_le_one h1ref).mpr (by linarith)
    exact ⟨sq_nonneg _, by nlinarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Sharp `[3 / 4, 1]` range bound for `parabolicRefTolerable` over all `ref, x ∈ [0, 1]`. -/
theorem parabolicRefTolerable_mem_Icc_three_fourths {ref x : ℝ} (href : ref ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc 0 1) : parabolicRefTolerable ref x ∈ Set.Icc (3 / 4) 1 := by
  rcases href with ⟨href0, href1⟩; rcases hx with ⟨hx0, hx1⟩
  rw [parabolicRefTolerable_apply, Set.mem_Icc]
  exact ⟨by nlinarith, by linarith [sq_nonneg ((x - ref) / 2)]⟩

/-- Unit-interval range bound for `parabolicRefTolerable` over all `ref, x ∈ [0, 1]`. -/
theorem parabolicRefTolerable_mem_Icc {ref x : ℝ} (href : ref ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc 0 1) : parabolicRefTolerable ref x ∈ Set.Icc 0 1 := by
  have h := parabolicRefTolerable_mem_Icc_three_fourths href hx; exact ⟨by linarith [h.1], h.2⟩

/-- `parabolicRefTolerable` attains its peak value `1` at `x = ref`. -/
theorem parabolicRefTolerable_self (ref : ℝ) : parabolicRefTolerable ref ref = 1 := by
  rw [parabolicRefTolerable_apply]; ring

/-- `parabolicRefTolerable` never exceeds `1`. -/
theorem parabolicRefTolerable_le_one (ref x : ℝ) : parabolicRefTolerable ref x ≤ 1 := by
  rw [parabolicRefTolerable_apply]; linarith [sq_nonneg ((x - ref) / 2)]

/-- `parabolicRefTolerable ref x = 1` uniquely at `x = ref`. -/
theorem parabolicRefTolerable_eq_one_iff (ref x : ℝ) :
    parabolicRefTolerable ref x = 1 ↔ x = ref := by
  rw [parabolicRefTolerable_apply]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have hsq : ((x - ref) / 2) ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.mp hsq]

/-- Strict peak inequality: `parabolicRefTolerable ref x < 1` whenever `x ≠ ref`. -/
theorem parabolicRefTolerable_lt_one_of_ne {ref x : ℝ} (hne : x ≠ ref) :
    parabolicRefTolerable ref x < 1 :=
  lt_of_le_of_ne (parabolicRefTolerable_le_one ref x)
    (mt (parabolicRefTolerable_eq_one_iff ref x).mp hne)

/-! ### 3. Rule-activation plateaus -/

/-- Only the single output consequent class `k` receives a positive accumulated strength, while
all other output classes have zero strength. -/
def IsSingleConsequentActive (k : OutputClass) (R : OutputClass → ℝ) : Prop :=
  0 < R k ∧ ∀ l, l ≠ k → R l = 0
/-- Definitional unfolding of `IsSingleConsequentActive`. -/
lemma isSingleConsequentActive_def (k : OutputClass) (R : OutputClass → ℝ) :
    IsSingleConsequentActive k R = (0 < R k ∧ ∀ l, l ≠ k → R l = 0) := rfl
/-- Characterization of `IsSingleConsequentActive`. -/
@[simp, grind =] lemma isSingleConsequentActive_iff {k : OutputClass} {R : OutputClass → ℝ} :
    IsSingleConsequentActive k R ↔ 0 < R k ∧ ∀ l, l ≠ k → R l = 0 := Iff.rfl

/-- Under `IsSingleConsequentActive k R`, `totalStrength R` reduces to `R k`. -/
theorem IsSingleConsequentActive.totalStrength_eq {k : OutputClass} {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive k R) : totalStrength R = R k := by
  rw [totalStrength_def]; rcases k with _ | _ | _
  · rw [h.2 .tolerable (by decide), h.2 .undesirable (by decide)]; ring
  · rw [h.2 .desirable (by decide), h.2 .undesirable (by decide)]; ring
  · rw [h.2 .desirable (by decide), h.2 .tolerable (by decide)]; ring

/-- Under `IsSingleConsequentActive k R`, `totalStrength R` is strictly positive. -/
theorem IsSingleConsequentActive.totalStrength_pos {k : OutputClass} {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive k R) : 0 < totalStrength R := h.totalStrength_eq ▸ h.1

/-- Single-consequent centroid plateau: when only output class `k` has positive strength,
`fuzzyCentroidValue R` collapses to `classCentroid k` independent of activation magnitude. -/
theorem IsSingleConsequentActive.fuzzyCentroidValue_eq {k : OutputClass} {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive k R) : fuzzyCentroidValue R = classCentroid k := by
  rw [fuzzyCentroidValue_def, h.totalStrength_eq]; have hne : R k ≠ 0 := h.1.ne'
  rcases k with _ | _ | _
  · rw [h.2 .tolerable (by decide), h.2 .undesirable (by decide)]; field_simp; ring
  · rw [h.2 .desirable (by decide), h.2 .undesirable (by decide)]; field_simp; ring
  · rw [h.2 .desirable (by decide), h.2 .tolerable (by decide)]; field_simp; ring

/-- Single-consequent scaled objective plateau: when only output class `k` has positive strength,
`fuzzyObjective R` collapses to `scaledClassScore k` independent of activation magnitude. -/
theorem IsSingleConsequentActive.fuzzyObjective_eq {k : OutputClass} {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive k R) : fuzzyObjective R = scaledClassScore k := by
  rw [fuzzyObjective_def, h.fuzzyCentroidValue_eq, scaledClassScore_eq_affine_classCentroid]

/-- Desirable-only activation plateau gives `fuzzyCentroidValue R = 1 / 6`. -/
theorem IsSingleConsequentActive.fuzzyCentroidValue_desirable {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive .desirable R) : fuzzyCentroidValue R = 1 / 6 := by
  rw [h.fuzzyCentroidValue_eq, classCentroid_desirable]
/-- Desirable-only activation plateau gives `fuzzyObjective R = 0`. -/
theorem IsSingleConsequentActive.fuzzyObjective_desirable {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive .desirable R) : fuzzyObjective R = 0 := by
  rw [h.fuzzyObjective_eq, scaledClassScore_desirable]
/-- Tolerable-only activation plateau gives `fuzzyCentroidValue R = 1 / 2`. -/
theorem IsSingleConsequentActive.fuzzyCentroidValue_tolerable {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive .tolerable R) : fuzzyCentroidValue R = 1 / 2 := by
  rw [h.fuzzyCentroidValue_eq, classCentroid_tolerable]
/-- Tolerable-only activation plateau gives `fuzzyObjective R = 1 / 2`. -/
theorem IsSingleConsequentActive.fuzzyObjective_tolerable {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive .tolerable R) : fuzzyObjective R = 1 / 2 := by
  rw [h.fuzzyObjective_eq, scaledClassScore_tolerable]
/-- Undesirable-only activation plateau gives `fuzzyCentroidValue R = 5 / 6`. -/
theorem IsSingleConsequentActive.fuzzyCentroidValue_undesirable {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive .undesirable R) : fuzzyCentroidValue R = 5 / 6 := by
  rw [h.fuzzyCentroidValue_eq, classCentroid_undesirable]
/-- Undesirable-only activation plateau gives `fuzzyObjective R = 1`. -/
theorem IsSingleConsequentActive.fuzzyObjective_undesirable {R : OutputClass → ℝ}
    (h : IsSingleConsequentActive .undesirable R) : fuzzyObjective R = 1 := by
  rw [h.fuzzyObjective_eq, scaledClassScore_undesirable]

/-- Region constancy on a single-consequent plateau: if every candidate in `U` activates only
class `k`, then `fuzzyObjective` is constant across `U`. -/
theorem fuzzyObjective_const_on_of_isSingleConsequentActive {α : Type*} {U : Set α}
    {k : OutputClass} {R : α → OutputClass → ℝ}
    (hU : ∀ z ∈ U, IsSingleConsequentActive k (R z)) {z₁ : α} (hz₁ : z₁ ∈ U) {z₂ : α}
    (hz₂ : z₂ ∈ U) : fuzzyObjective (R z₁) = fuzzyObjective (R z₂) := by
  rw [(hU z₁ hz₁).fuzzyObjective_eq, (hU z₂ hz₂).fuzzyObjective_eq]

/-- If no explicit rule in `rules` has consequent `l`, then `explicitStrength rules c l = 0`. -/
theorem explicitStrength_eq_zero_of_forall_consequent_ne {n : ℕ} {rules : List (FuzzyRule n)}
    (c : Fin n → ℝ) {l : OutputClass} (hne : ∀ r ∈ rules, r.consequent ≠ l) :
    explicitStrength rules c l = 0 := by
  induction rules with
  | nil => simp
  | cons r rs ih =>
    rw [explicitStrength_cons]; have hr : r.consequent ≠ l := hne r List.mem_cons_self
    have hrs : explicitStrength rs c l = 0 := ih fun r' hr' ↦ hne r' (List.mem_cons_of_mem r hr')
    split_ifs with h
    · exact absurd h hr
    · linarith

/-- Explicit-rules-only single-consequent plateau theorem: if every rule in `rules` has consequent
`k`, then any candidate `c` with positive total strength satisfies `IsSingleConsequentActive k`. -/
theorem isSingleConsequentActive_accumulatedStrength_false {n : ℕ} {k : OutputClass}
    {m : (Fin n → ℝ) → Fin n → OutputClass → ℝ} {rules : List (FuzzyRule n)} {c : Fin n → ℝ}
    (hcons : ∀ r ∈ rules, r.consequent = k)
    (hpos : 0 < totalStrength (accumulatedStrength false m rules c)) :
    IsSingleConsequentActive k (accumulatedStrength false m rules c) := by
  have hzero : ∀ l, l ≠ k → accumulatedStrength false m rules c l = 0 := fun l hlk ↦ by
    rw [accumulatedStrength_false]
    exact explicitStrength_eq_zero_of_forall_consequent_ne c fun r hr ↦ by
      rw [hcons r hr]; exact hlk.symm
  refine ⟨?_, hzero⟩; rw [totalStrength_def] at hpos; rcases k with _ | _ | _
  · rw [hzero .tolerable (by decide), hzero .undesirable (by decide)] at hpos; linarith
  · rw [hzero .desirable (by decide), hzero .undesirable (by decide)] at hpos; linarith
  · rw [hzero .desirable (by decide), hzero .tolerable (by decide)] at hpos; linarith

/-- Under explicit-rules-only inference with nonnegative rule activations at `c` and a single rule
consequent `k`, any positively activated rule yields `IsSingleConsequentActive k`. -/
theorem isSingleConsequentActive_of_exists_pos_activation {n : ℕ} {k : OutputClass}
    (m : (Fin n → ℝ) → Fin n → OutputClass → ℝ) {rules : List (FuzzyRule n)} {c : Fin n → ℝ}
    (hcons : ∀ r ∈ rules, r.consequent = k) (hr : ∀ r ∈ rules, 0 ≤ r.activation c)
    (hex : ∃ r ∈ rules, 0 < r.activation c) :
    IsSingleConsequentActive k (accumulatedStrength false m rules c) :=
  isSingleConsequentActive_accumulatedStrength_false hcons
    ((totalStrength_accumulatedStrength_false_pos_iff m hr).mpr hex)

/-- Competing-consequent plateau breaking (desirable vs. undesirable): when tolerable strength is
zero, positive desirable strengths and distinct undesirable-to-desirable ratios yield distinct
`fuzzyObjective` values. -/
theorem fuzzyObjective_ne_of_undesirable_ratio_ne {R₁ R₂ : OutputClass → ℝ}
    (hd₁ : 0 < R₁ .desirable) (hd₂ : 0 < R₂ .desirable)
    (hu₁ : 0 ≤ R₁ .undesirable) (hu₂ : 0 ≤ R₂ .undesirable)
    (ht₁ : R₁ .tolerable = 0) (ht₂ : R₂ .tolerable = 0)
    (hratio : R₁ .undesirable / R₁ .desirable ≠ R₂ .undesirable / R₂ .desirable) :
    fuzzyObjective R₁ ≠ fuzzyObjective R₂ := by
  have htot₁ : 0 < totalStrength R₁ := by rw [totalStrength_def, ht₁]; linarith
  have htot₂ : 0 < totalStrength R₂ := by rw [totalStrength_def, ht₂]; linarith
  intro heq
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot₁.ne',
    fuzzyObjective_eq_half_tolerable_add_undesirable htot₂.ne', ht₁, ht₂,
    div_eq_div_iff htot₁.ne' htot₂.ne', totalStrength_def, totalStrength_def, ht₁, ht₂] at heq
  exact hratio ((div_eq_div_iff hd₁.ne' hd₂.ne').mpr (by linarith))

/-- Competing-consequent plateau breaking (desirable vs. tolerable): when undesirable strength is
zero, positive desirable strengths and distinct tolerable-to-desirable ratios yield distinct
`fuzzyObjective` values. -/
theorem fuzzyObjective_ne_of_tolerable_ratio_ne {R₁ R₂ : OutputClass → ℝ}
    (hd₁ : 0 < R₁ .desirable) (hd₂ : 0 < R₂ .desirable)
    (ht₁ : 0 ≤ R₁ .tolerable) (ht₂ : 0 ≤ R₂ .tolerable)
    (hu₁ : R₁ .undesirable = 0) (hu₂ : R₂ .undesirable = 0)
    (hratio : R₁ .tolerable / R₁ .desirable ≠ R₂ .tolerable / R₂ .desirable) :
    fuzzyObjective R₁ ≠ fuzzyObjective R₂ := by
  have htot₁ : 0 < totalStrength R₁ := by rw [totalStrength_def, hu₁]; linarith
  have htot₂ : 0 < totalStrength R₂ := by rw [totalStrength_def, hu₂]; linarith
  intro heq
  rw [fuzzyObjective_eq_half_tolerable_add_undesirable htot₁.ne',
    fuzzyObjective_eq_half_tolerable_add_undesirable htot₂.ne', hu₁, hu₂,
    div_eq_div_iff htot₁.ne' htot₂.ne', totalStrength_def, totalStrength_def, hu₁, hu₂] at heq
  exact hratio ((div_eq_div_iff hd₁.ne' hd₂.ne').mpr (by linarith))

/-! ### 4. Candidate minimization, tie fraction, tie-breaking, and behavior types -/

/-- Valid candidate subset `A_val` of sampled candidates in `A` at which `0 < totalStrength (R z)`.
-/
noncomputable def validCandidates {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ) :
    Finset Z :=
  let _ := Classical.decPred fun z : Z ↦ 0 < totalStrength (R z)
  A.filter fun z ↦ 0 < totalStrength (R z)
/-- Membership in `validCandidates A R` holds iff `z ∈ A` and `0 < totalStrength (R z)`. -/
@[simp, grind =] theorem mem_validCandidates_iff {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} {z : Z} :
    z ∈ validCandidates A R ↔ z ∈ A ∧ 0 < totalStrength (R z) := by
  unfold validCandidates; exact Finset.mem_filter
/-- `validCandidates A R` is a subset of `A`. -/
theorem validCandidates_subset {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ) :
    validCandidates A R ⊆ A := fun _ hz ↦ (mem_validCandidates_iff.mp hz).1
/-- Card bound `|validCandidates A R| ≤ |A|`. -/
theorem card_validCandidates_le {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ) :
    (validCandidates A R).card ≤ A.card := Finset.card_le_card (validCandidates_subset A R)

/-- Relative size `|A_val| / |A|` of the valid candidate set within `A`. -/
noncomputable def validityFraction {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ) : ℝ :=
  ((validCandidates A R).card : ℝ) / (A.card : ℝ)
/-- Definitional unfolding of `validityFraction`. -/
lemma validityFraction_def {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ) :
    validityFraction A R = ((validCandidates A R).card : ℝ) / (A.card : ℝ) := rfl
/-- `validityFraction` is always nonnegative. -/
theorem validityFraction_nonneg {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ) :
    0 ≤ validityFraction A R := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For a nonempty candidate set `A`, `validityFraction A R ∈ [0, 1]`. -/
theorem validityFraction_mem_Icc {Z : Type*} {A : Finset Z} (hA : A.Nonempty)
    (R : Z → OutputClass → ℝ) : validityFraction A R ∈ Set.Icc 0 1 := by
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  exact ⟨validityFraction_nonneg A R,
    (validityFraction_def A R).symm ▸ (div_le_one hcard).mpr
      (Nat.cast_le.mpr (card_validCandidates_le A R))⟩

/-- Minimum fuzzy objective value over `validCandidates A R`. -/
noncomputable def minFuzzyObjective {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) : ℝ :=
  (validCandidates A R).inf' hval fun z ↦ fuzzyObjective (R z)
/-- Definitional unfolding of `minFuzzyObjective`. -/
lemma minFuzzyObjective_def {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) :
    minFuzzyObjective A R hval =
      (validCandidates A R).inf' hval fun z ↦ fuzzyObjective (R z) := rfl
/-- `minFuzzyObjective` bounds `fuzzyObjective (R z)` below for every valid candidate `z`. -/
theorem minFuzzyObjective_le {Z : Type*} {A : Finset Z} {R : Z → OutputClass → ℝ}
    (hval : (validCandidates A R).Nonempty) {z : Z} (hz : z ∈ validCandidates A R) :
    minFuzzyObjective A R hval ≤ fuzzyObjective (R z) :=
  Finset.inf'_le (fun w ↦ fuzzyObjective (R w)) hz

/-- Attainment of `minFuzzyObjective` on `validCandidates A R`. -/
theorem exists_mem_validCandidates_eq_minFuzzyObjective {Z : Type*} (A : Finset Z)
    (R : Z → OutputClass → ℝ) (hval : (validCandidates A R).Nonempty) :
    ∃ z ∈ validCandidates A R, fuzzyObjective (R z) = minFuzzyObjective A R hval := by
  obtain ⟨z, hz, hmin⟩ := Finset.exists_mem_eq_inf' hval fun w ↦ fuzzyObjective (R w)
  exact ⟨z, hz, hmin.symm⟩

/-- Numerical tie-detection tolerance `10⁻¹²`. -/
noncomputable def tieTol : ℝ := (10 : ℝ)⁻¹ ^ 12
/-- Definitional unfolding of `tieTol`. -/
lemma tieTol_def : tieTol = (10 : ℝ)⁻¹ ^ 12 := rfl
/-- Strict positivity of `tieTol`. -/
theorem tieTol_pos : 0 < tieTol := by rw [tieTol_def]; positivity
/-- Nonnegativity of `tieTol`. -/
theorem tieTol_nonneg : 0 ≤ tieTol := tieTol_pos.le

/-- Set of tied minimizers within tolerance `ε_f` of `minFuzzyObjective A R hval`. -/
noncomputable def tiedMinimizers {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) (ε_f : ℝ) : Finset Z :=
  let _ := Classical.decPred fun z : Z ↦
    |fuzzyObjective (R z) - minFuzzyObjective A R hval| ≤ ε_f
  (validCandidates A R).filter fun z ↦
    |fuzzyObjective (R z) - minFuzzyObjective A R hval| ≤ ε_f
/-- Membership characterization for `tiedMinimizers`. -/
@[simp, grind =] theorem mem_tiedMinimizers_iff {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} {hval : (validCandidates A R).Nonempty} {ε_f : ℝ} {z : Z} :
    z ∈ tiedMinimizers A R hval ε_f ↔
      z ∈ validCandidates A R ∧
        |fuzzyObjective (R z) - minFuzzyObjective A R hval| ≤ ε_f := by
  unfold tiedMinimizers; exact Finset.mem_filter

/-- One-sided inequality characterization of `tiedMinimizers` using `minFuzzyObjective_le`. -/
theorem mem_tiedMinimizers_iff_le {Z : Type*} {A : Finset Z} {R : Z → OutputClass → ℝ}
    {hval : (validCandidates A R).Nonempty} {ε_f : ℝ} {z : Z} :
    z ∈ tiedMinimizers A R hval ε_f ↔
      z ∈ validCandidates A R ∧ fuzzyObjective (R z) ≤ minFuzzyObjective A R hval + ε_f := by
  rw [mem_tiedMinimizers_iff]
  refine ⟨fun ⟨hz, habs⟩ ↦ ⟨hz, by linarith [(abs_le.mp habs).2]⟩, fun ⟨hz, hle⟩ ↦ ⟨hz, ?_⟩⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (minFuzzyObjective_le hval hz))]; linarith

/-- Every tied minimizer is a valid candidate. -/
theorem tiedMinimizers_subset_validCandidates {Z : Type*} (A : Finset Z)
    (R : Z → OutputClass → ℝ) (hval : (validCandidates A R).Nonempty) (ε_f : ℝ) :
    tiedMinimizers A R hval ε_f ⊆ validCandidates A R := fun _ hz ↦ (mem_tiedMinimizers_iff.mp hz).1

/-- Tie fraction `|M| / |A_val|` of valid candidates tied at the minimum within tolerance `ε_f`. -/
noncomputable def tieFraction {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) (ε_f : ℝ) : ℝ :=
  ((tiedMinimizers A R hval ε_f).card : ℝ) / ((validCandidates A R).card : ℝ)
/-- Definitional unfolding of `tieFraction`. -/
lemma tieFraction_def {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) (ε_f : ℝ) :
    tieFraction A R hval ε_f =
      ((tiedMinimizers A R hval ε_f).card : ℝ) / ((validCandidates A R).card : ℝ) := rfl

/-- Squared Euclidean distance `(c_1(z) - c_1^*)^2 + (c_2(z) - c_2^*)^2` to `cStar`. -/
def refDistSq {Z : Type*} (c : Z → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) (z : Z) : ℝ :=
  (c z 0 - cStar 0) ^ 2 + (c z 1 - cStar 1) ^ 2
/-- Definitional unfolding of `refDistSq`. -/
lemma refDistSq_def {Z : Type*} (c : Z → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) (z : Z) :
    refDistSq c cStar z = (c z 0 - cStar 0) ^ 2 + (c z 1 - cStar 1) ^ 2 := rfl
/-- `refDistSq` is nonnegative. -/
theorem refDistSq_nonneg {Z : Type*} (c : Z → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) (z : Z) :
    0 ≤ refDistSq c cStar z := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `refDistSq c cStar z = 0` iff `c z = cStar`. -/
theorem refDistSq_eq_zero_iff {Z : Type*} {c : Z → Fin 2 → ℝ} {cStar : Fin 2 → ℝ} {z : Z} :
    refDistSq c cStar z = 0 ↔ c z = cStar := by
  rw [refDistSq_def]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have hs0 := sq_nonneg (c z 0 - cStar 0); have hs1 := sq_nonneg (c z 1 - cStar 1)
  have h0 : c z 0 = cStar 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have h1 : c z 1 = cStar 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact funext fun i ↦ i.cases h0 fun j ↦ j.cases h1 fun k ↦ k.elim0

/-- A candidate `zOpt` is a tie-broken optimum if it belongs to `tiedMinimizers` and minimizes
`refDistSq c cStar` among all tied minimizers. -/
def IsTieBrokenOptimum {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) (ε_f : ℝ)
    (c : Z → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) (zOpt : Z) : Prop :=
  zOpt ∈ tiedMinimizers A R hval ε_f ∧
    ∀ z ∈ tiedMinimizers A R hval ε_f, refDistSq c cStar zOpt ≤ refDistSq c cStar z
/-- Definitional unfolding of `IsTieBrokenOptimum`. -/
lemma isTieBrokenOptimum_def {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) (ε_f : ℝ)
    (c : Z → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) (zOpt : Z) :
    IsTieBrokenOptimum A R hval ε_f c cStar zOpt =
      (zOpt ∈ tiedMinimizers A R hval ε_f ∧
        ∀ z ∈ tiedMinimizers A R hval ε_f, refDistSq c cStar zOpt ≤ refDistSq c cStar z) := rfl
/-- Characterization of `IsTieBrokenOptimum`. -/
@[simp, grind =] lemma isTieBrokenOptimum_iff {Z : Type*} {A : Finset Z} {R : Z → OutputClass → ℝ}
    {hval : (validCandidates A R).Nonempty} {ε_f : ℝ}
    {c : Z → Fin 2 → ℝ} {cStar : Fin 2 → ℝ} {zOpt : Z} :
    IsTieBrokenOptimum A R hval ε_f c cStar zOpt ↔
      zOpt ∈ tiedMinimizers A R hval ε_f ∧
        ∀ z ∈ tiedMinimizers A R hval ε_f, refDistSq c cStar zOpt ≤ refDistSq c cStar z := Iff.rfl

/-- Arithmetic mean `(∑ x ∈ S, f x) / |S|` of `f` over a finite set `S`. -/
noncomputable def meanOver {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)
/-- Definitional unfolding of `meanOver`. -/
lemma meanOver_def {α : Type*} (S : Finset α) (f : α → ℝ) :
    meanOver S f = (∑ x ∈ S, f x) / (S.card : ℝ) := rfl
/-- Mean of a constant function over a nonempty finite set `S`. -/
theorem meanOver_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (a : ℝ) :
    meanOver S (fun _ ↦ a) = a := by
  rw [meanOver_def, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ a (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
/-- Nonnegativity of `meanOver` when `f` is nonnegative on `S`. -/
theorem meanOver_nonneg {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ meanOver S f := div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

/-- Upper bound on `meanOver S f` from a pointwise upper bound on a nonempty finite set `S`. -/
theorem meanOver_le_of_forall_le {α : Type*} {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {b : ℝ}
    (hb : ∀ x ∈ S, f x ≤ b) : meanOver S f ≤ b := by
  rw [meanOver_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
  calc ∑ x ∈ S, f x ≤ ∑ _ ∈ S, b := Finset.sum_le_sum hb
    _ = b * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Lower bound on `meanOver S f` from a pointwise lower bound on a nonempty finite set `S`. -/
theorem le_meanOver_of_forall_ge {α : Type*} {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {a : ℝ}
    (ha : ∀ x ∈ S, a ≤ f x) : a ≤ meanOver S f := by
  rw [meanOver_def, le_div_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
  calc a * (S.card : ℝ) = ∑ _ ∈ S, a := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum ha

/-- For nonnegative tolerance `0 ≤ ε_f`, `tiedMinimizers A R hval ε_f` is nonempty. -/
theorem tiedMinimizers_nonempty {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    (tiedMinimizers A R hval ε_f).Nonempty := by
  obtain ⟨z₀, hz₀, hmin⟩ := exists_mem_validCandidates_eq_minFuzzyObjective A R hval
  exact ⟨z₀, mem_tiedMinimizers_iff.mpr ⟨hz₀, by rw [hmin, sub_self, abs_zero]; exact hε⟩⟩

/-- Lower bound `1 / |A_val| ≤ tieFraction` for any nonnegative tolerance `0 ≤ ε_f`. -/
theorem inv_card_le_tieFraction {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) {ε_f : ℝ} (hε : 0 ≤ ε_f) :
    1 / ((validCandidates A R).card : ℝ) ≤ tieFraction A R hval ε_f := by
  have h1 : (1 : ℝ) ≤ ((tiedMinimizers A R hval ε_f).card : ℝ) := by
    exact_mod_cast (tiedMinimizers_nonempty A R hval hε).card_pos
  rw [tieFraction_def]
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

/-- Upper bound `tieFraction ≤ 1`. -/
theorem tieFraction_le_one {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) (ε_f : ℝ) : tieFraction A R hval ε_f ≤ 1 := by
  rw [tieFraction_def, div_le_one (Nat.cast_pos.mpr hval.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_le_card (tiedMinimizers_subset_validCandidates A R hval ε_f))

/-- Single-consequent plateau tie theorem: if every valid candidate activates only class `k` and
`0 ≤ ε_f`, then every valid candidate is a tied minimizer. -/
theorem tiedMinimizers_eq_validCandidates_of_singleConsequent {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} (hval : (validCandidates A R).Nonempty) {k : OutputClass}
    (hsingle : ∀ z ∈ validCandidates A R, IsSingleConsequentActive k (R z))
    {ε_f : ℝ} (hε : 0 ≤ ε_f) : tiedMinimizers A R hval ε_f = validCandidates A R := by
  obtain ⟨z₀, hz₀, hmin⟩ := exists_mem_validCandidates_eq_minFuzzyObjective A R hval
  have hmin_eq : minFuzzyObjective A R hval = scaledClassScore k := by
    rw [← hmin, (hsingle z₀ hz₀).fuzzyObjective_eq]
  ext z; rw [mem_tiedMinimizers_iff, and_iff_left_iff_imp]; intro hz
  rw [(hsingle z hz).fuzzyObjective_eq, hmin_eq, sub_self, abs_zero]; exact hε

/-- Single-consequent plateau tie-fraction theorem: if every valid candidate activates only class
`k` and `0 ≤ ε_f`, then `tieFraction A R hval ε_f = 1`. -/
theorem tieFraction_eq_one_of_singleConsequent {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} (hval : (validCandidates A R).Nonempty) {k : OutputClass}
    (hsingle : ∀ z ∈ validCandidates A R, IsSingleConsequentActive k (R z))
    {ε_f : ℝ} (hε : 0 ≤ ε_f) : tieFraction A R hval ε_f = 1 := by
  rw [tieFraction_def, tiedMinimizers_eq_validCandidates_of_singleConsequent hval hsingle hε,
    div_self (Nat.cast_ne_zero.mpr hval.card_pos.ne')]

/-- Strict-minimum singleton theorem: if `zStar` is a valid candidate separated by more than `ε_f`
(`0 ≤ ε_f`) from every other valid candidate, then `tiedMinimizers A R hval ε_f = {zStar}`. -/
theorem tiedMinimizers_eq_singleton_of_strict_min {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} (hval : (validCandidates A R).Nonempty) {zStar : Z}
    (hzStar : zStar ∈ validCandidates A R) {ε_f : ℝ} (hε : 0 ≤ ε_f)
    (hstrict : ∀ z ∈ validCandidates A R, z ≠ zStar →
      fuzzyObjective (R zStar) + ε_f < fuzzyObjective (R z)) :
    tiedMinimizers A R hval ε_f = {zStar} := by
  classical
  have hmin_eq : minFuzzyObjective A R hval = fuzzyObjective (R zStar) := by
    refine le_antisymm (minFuzzyObjective_le hval hzStar) ?_
    rw [minFuzzyObjective_def, Finset.le_inf'_iff]; intro z hz
    by_cases hne : z = zStar
    · rw [hne]
    · linarith [hstrict z hz hne]
  ext z; rw [mem_tiedMinimizers_iff_le, Finset.mem_singleton, hmin_eq]
  refine ⟨fun ⟨hz, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne; linarith [hstrict z hz hne]
  · rw [h]; exact ⟨hzStar, by linarith⟩

/-- Strict-minimum tie-fraction theorem: if `zStar` is separated by more than `ε_f` (`0 ≤ ε_f`)
from every other valid candidate, then `tieFraction A R hval ε_f = 1 / |validCandidates A R|`. -/
theorem tieFraction_eq_inv_card_of_strict_min {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} (hval : (validCandidates A R).Nonempty) {zStar : Z}
    (hzStar : zStar ∈ validCandidates A R) {ε_f : ℝ} (hε : 0 ≤ ε_f)
    (hstrict : ∀ z ∈ validCandidates A R, z ≠ zStar →
      fuzzyObjective (R zStar) + ε_f < fuzzyObjective (R z)) :
    tieFraction A R hval ε_f = 1 / ((validCandidates A R).card : ℝ) := by
  rw [tieFraction_def, tiedMinimizers_eq_singleton_of_strict_min hval hzStar hε hstrict,
    Finset.card_singleton, Nat.cast_one]

/-- Existence of a tie-broken optimum whenever `0 ≤ ε_f`. -/
theorem exists_isTieBrokenOptimum {Z : Type*} (A : Finset Z) (R : Z → OutputClass → ℝ)
    (hval : (validCandidates A R).Nonempty) {ε_f : ℝ} (hε : 0 ≤ ε_f)
    (c : Z → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) :
    ∃ zOpt, IsTieBrokenOptimum A R hval ε_f c cStar zOpt :=
  Finset.exists_min_image (tiedMinimizers A R hval ε_f) (refDistSq c cStar)
    (tiedMinimizers_nonempty A R hval hε)

/-- Reference-matching criterion equality under tie-breaking: if `zRef ∈ tiedMinimizers` has
`c zRef = cStar`, then every tie-broken optimum `zOpt` also satisfies `c zOpt = cStar`. -/
theorem IsTieBrokenOptimum.criteria_eq_of_mem {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} {hval : (validCandidates A R).Nonempty} {ε_f : ℝ}
    {c : Z → Fin 2 → ℝ} {cStar : Fin 2 → ℝ} {zOpt zRef : Z}
    (hOpt : IsTieBrokenOptimum A R hval ε_f c cStar zOpt)
    (hzRef : zRef ∈ tiedMinimizers A R hval ε_f) (hcRef : c zRef = cStar) : c zOpt = cStar := by
  exact refDistSq_eq_zero_iff.mp (le_antisymm
    ((hOpt.2 zRef hzRef).trans_eq (refDistSq_eq_zero_iff.mpr hcRef))
    (refDistSq_nonneg c cStar zOpt))

/-- Unique reference selection under injective criteria: if `zRef ∈ tiedMinimizers` has
`c zRef = cStar` and `c` is injective on `validCandidates A R`, then `zOpt = zRef`. -/
theorem IsTieBrokenOptimum.eq_of_injOn {Z : Type*} {A : Finset Z}
    {R : Z → OutputClass → ℝ} {hval : (validCandidates A R).Nonempty} {ε_f : ℝ}
    {c : Z → Fin 2 → ℝ} {cStar : Fin 2 → ℝ} {zOpt zRef : Z}
    (hOpt : IsTieBrokenOptimum A R hval ε_f c cStar zOpt)
    (hzRef : zRef ∈ tiedMinimizers A R hval ε_f) (hcRef : c zRef = cStar)
    (hinj : Set.InjOn c ↑(validCandidates A R)) : zOpt = zRef :=
  hinj (tiedMinimizers_subset_validCandidates A R hval ε_f hOpt.1)
    (tiedMinimizers_subset_validCandidates A R hval ε_f hzRef)
    ((hOpt.criteria_eq_of_mem hzRef hcRef).trans hcRef.symm)

/-! ### 5. Shared behavior-classification data types -/

/-- Behavior classes in the Pareto-front-only diagnostic study. -/
inductive FrontBehaviorClass where
  | epc | bpc | pc | arp | grf | bd | mix
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of `FrontBehaviorClass`. -/
instance instFintypeFrontBehaviorClass : Fintype FrontBehaviorClass where
  elems := {.epc, .bpc, .pc, .arp, .grf, .bd, .mix}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp
/-- There are seven front-only behavior classes. -/
@[simp, grind =] theorem card_frontBehaviorClass : Fintype.card FrontBehaviorClass = 7 := rfl

/-- Aggregated diagnostic metrics for classifying behavior in the Pareto-front-only study. -/
@[ext] structure FrontMetrics where
  /-- Fraction of valid reference cases selecting near the front endpoints. -/
  endpointFrac : ℝ
  /-- Normalized selection Shannon entropy `H_norm`. -/
  hNorm : ℝ
  /-- Dominant histogram-bin selection fraction `p_max`. -/
  pMax : ℝ
  /-- Mean balanced-point error `ē_bal`. -/
  meanBalErr : ℝ
  /-- Mean reference-tracking error `ē_ref`. -/
  meanRefErr : ℝ
  /-- Mean tie fraction `τ̄`. -/
  meanTie : ℝ

/-- Behavior classes in the two-dimensional dominated-reference study. -/
inductive DominatedBehaviorClass where
  | rsp | rl | pri | wri | gpt | ext | mix
  deriving DecidableEq, Repr

/-- Explicit finite enumeration of `DominatedBehaviorClass`. -/
instance instFintypeDominatedBehaviorClass : Fintype DominatedBehaviorClass where
  elems := {.rsp, .rl, .pri, .wri, .gpt, .ext, .mix}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp
/-- There are seven dominated-reference behavior classes. -/
@[simp, grind =]
theorem card_dominatedBehaviorClass : Fintype.card DominatedBehaviorClass = 7 := rfl

/-- Aggregated diagnostic metrics for classifying behavior in the dominated-reference study. -/
@[ext] structure DominatedMetrics where
  /-- Mean tie fraction `τ̄`. -/
  meanTie : ℝ
  /-- Pareto-recovery fraction `r_P`. -/
  paretoRate : ℝ
  /-- Reference-stagnation fraction `r_S`. -/
  stagnationRate : ℝ
  /-- Reference-dominance rate `r_D`. -/
  dominanceRate : ℝ
  /-- Endpoint selection fraction `r_E`. -/
  endpointRate : ℝ
  /-- Mean reference violation `V̄`. -/
  meanViolation : ℝ
  /-- Mean reference improvement `Ī`. -/
  meanImprovement : ℝ

end Papers.arxiv_2607_20731
