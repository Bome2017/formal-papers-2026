module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import Papers.arxiv_2608_04924.Genericity
public import Papers.arxiv_2608_04924.Balancing
public import Papers.arxiv_2608_04924.MainTheorem
public import Papers.arxiv_2608_04924.TwoByTwoClassification
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked `2 × 2` Examples and Two-Type Classification

Formalizes all `2 × 2` worked examples from Sections 2 and 3 of Jan Draisma, Linda Hoyer, and Irem
Portakal, *"On the dimensions of correlated equilibrium polytopes of generic games"*
(`arXiv:2608.04924`, CC BY 4.0), together with the generic `2 × 2` dichotomy (every generic `2 × 2`
game has a correlated equilibrium polytope that is either full-dimensional of dimension `3` or a
singleton).

## Main declarations

- `Papers.arxiv_2608_04924.bachStravinskyPayoff`, `Papers.arxiv_2608_04924.hawkOrDovePayoff`,
  `Papers.arxiv_2608_04924.sameSignPattern_bachStravinsky_hawkOrDove`,
  `Papers.arxiv_2608_04924.isFullDimCorrelatedPolytope_bachStravinsky`,
  `Papers.arxiv_2608_04924.isFullDimCorrelatedPolytope_hawkOrDove`:
  full-dimensional `2 × 2` bipyramid examples with identical oriented-matroid sign pattern.
- `Papers.arxiv_2608_04924.correlatedPolytope_prisonersDilemma_eq_singleton`,
  `Papers.arxiv_2608_04924.correlatedPolytope_matchingPennies_eq_singleton`:
  generic `2 × 2` singleton correlated equilibrium polytope examples.
- `Papers.arxiv_2608_04924.isFullDim_or_subsingleton_of_isGeneric_fin_two`:
  every generic `2 × 2` game has a correlated equilibrium polytope that is either full-dimensional
  or a singleton.
- `Papers.arxiv_2608_04924.bosUnbalancedPoint`, `Papers.arxiv_2608_04924.bosPerturbedPayoff`,
  `Papers.arxiv_2608_04924.bosUnbalancedPoint_mem_extremePoints`,
  `Papers.arxiv_2608_04924.bosUnbalancedPoint_sliceCond_mem_bestResponseRegion`,
  `Papers.arxiv_2608_04924.isBalanced_bosPerturbed_bosUnbalancedPoint`,
  `Papers.arxiv_2608_04924.combinatoriallyEquivalent_bachStravinsky_bosPerturbed`:
  balancing perturbation for Bach or Stravinsky preserving the oriented-matroid sign pattern and
  face poset.

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (`Example 2.5`: Generic `2 × 2` games, lines 203–227):
  `bachStravinskyPayoff`, `hawkOrDovePayoff`, `isGeneric_bachStravinsky`, `isGeneric_hawkOrDove`,
  `sameSignPattern_bachStravinsky_hawkOrDove`, `isFullDimCorrelatedPolytope_bachStravinsky`,
  `isFullDimCorrelatedPolytope_hawkOrDove`, `isGeneric_prisonersDilemma`,
  `isGeneric_matchingPennies`, `correlatedPolytope_prisonersDilemma_eq_singleton`,
  `correlatedPolytope_matchingPennies_eq_singleton`,
  `isFullDim_or_subsingleton_of_isGeneric_fin_two`.
- Section 3 (`Example 3.6`: Bach or Stravinsky balancing, lines 413–439):
  `bosUnbalancedPoint`, `bosPerturbedPayoff`, `bosUnbalancedPoint_mem_correlatedPolytope`,
  `bosUnbalancedPoint_mem_extremePoints`, `bosUnbalancedPoint_sliceCond_mem_bestResponseRegion`,
  `not_isBalanced_bachStravinsky_bosUnbalancedPoint`,
  `sameSignPattern_bachStravinsky_bosPerturbed`,
  `bosUnbalancedPoint_mem_correlatedPolytope_bosPerturbed`,
  `isBalanced_bosPerturbed_bosUnbalancedPoint`,
  `combinatoriallyEquivalent_bachStravinsky_bosPerturbed`.

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for the sign-pattern region
  connectedness remark in Section 2 (`isPathConnected_setOf_sameSignPattern_fin_two` in
  `TwoByTwoClassification.lean`).
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section TwoByTwoHelpers

private def otherFinEquiv2 (i : Fin 2) :
    Fin 2 ≃ OtherStrategies (fun _ : Fin 2 ↦ Fin 2) i where
  toFun c _ := c
  invFun a := if hi : i = 0 then a ⟨1, by simp [hi]⟩ else a ⟨0, fun h ↦ hi h.symm⟩
  left_inv c := by split_ifs <;> rfl
  right_inv a := by
    ext ⟨j, hj⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
    · exact absurd rfl hj

private lemma combineAction_otherFinEquiv2 (k c : Fin 2) :
    combineAction (0 : Fin 2) k (otherFinEquiv2 0 c) = ![k, c] ∧
      combineAction (1 : Fin 2) k (otherFinEquiv2 1 c) = ![c, k] := by
  constructor <;> ext j <;> fin_cases j <;> simp [otherFinEquiv2]

private lemma sum_otherStrategies_fin2 (i : Fin 2)
    (f : OtherStrategies (fun _ : Fin 2 ↦ Fin 2) i → ℝ) :
    ∑ a, f a = ∑ c : Fin 2, f (otherFinEquiv2 i c) :=
  (Fintype.sum_equiv (otherFinEquiv2 i) _ f (fun _ ↦ rfl)).symm

private lemma sum_fin2_2 (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a : Fin 2 → Fin 2, f a = ∑ i : Fin 2, ∑ j : Fin 2, f ![i, j] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun a ↦ (a 0, a 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun a ↦ by ext j; fin_cases j <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl), Fintype.sum_prod_type]

private lemma incentiveForm_fin2_zero (X : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    (p : (Fin 2 → Fin 2) → ℝ) (k l : Fin 2) :
    incentiveForm X 0 k l (tensorSlice p 0 k) =
      ∑ c : Fin 2, (X 0 ![k, c] - X 0 ![l, c]) * p ![k, c] := by
  rw [incentiveForm_apply, sum_otherStrategies_fin2]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [tensorSlice_apply, (combineAction_otherFinEquiv2 k c).1, (combineAction_otherFinEquiv2 l c).1]

private lemma incentiveForm_fin2_one (X : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    (p : (Fin 2 → Fin 2) → ℝ) (k l : Fin 2) :
    incentiveForm X 1 k l (tensorSlice p 1 k) =
      ∑ c : Fin 2, (X 1 ![c, k] - X 1 ![c, l]) * p ![c, k] := by
  rw [incentiveForm_apply, sum_otherStrategies_fin2]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [tensorSlice_apply, (combineAction_otherFinEquiv2 k c).2, (combineAction_otherFinEquiv2 l c).2]

private lemma tensorSlice_fin2_apply (p : (Fin 2 → Fin 2) → ℝ) (k c : Fin 2) :
    tensorSlice p 0 k (otherFinEquiv2 0 c) = p ![k, c] ∧
      tensorSlice p 1 k (otherFinEquiv2 1 c) = p ![c, k] := by
  rw [tensorSlice_apply, tensorSlice_apply, (combineAction_otherFinEquiv2 k c).1,
    (combineAction_otherFinEquiv2 k c).2]
  exact ⟨rfl, rfl⟩

private lemma sliceCond_fin2_eval (p : (Fin 2 → Fin 2) → ℝ) (i : Fin 2) (k c : Fin 2) :
    sliceCond p i k (otherFinEquiv2 i c) =
      if (∑ b : Fin 2, tensorSlice p i k (otherFinEquiv2 i b)) = 0 then 0
      else tensorSlice p i k (otherFinEquiv2 i c) /
        ∑ b : Fin 2, tensorSlice p i k (otherFinEquiv2 i b) := by
  rw [sliceCond_apply, sum_otherStrategies_fin2]

private lemma forall_fin2_2 {P : Fin 2 → Fin 2 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1) (i j : Fin 2) : P i j := by
  fin_cases i <;> fin_cases j <;> assumption

private lemma forall_fin2_3 {P : Fin 2 → Fin 2 → Fin 2 → Prop}
    (h000 : P 0 0 0) (h001 : P 0 0 1) (h010 : P 0 1 0) (h011 : P 0 1 1)
    (h100 : P 1 0 0) (h101 : P 1 0 1) (h110 : P 1 1 0) (h111 : P 1 1 1)
    (i j k : Fin 2) : P i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> assumption

private lemma forall_fin2_vec {P : (Fin 2 → Fin 2) → Prop}
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1])
    (a : Fin 2 → Fin 2) : P a := by
  have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
  rw [ha]
  exact forall_fin2_2 (P := fun x y ↦ P ![x, y]) h00 h01 h10 h11 (a 0) (a 1)

end TwoByTwoHelpers

/-! ### 1. Generic `2 × 2` Examples and Two-Type Dichotomy -/

section Example25

/-- Bach or Stravinsky `2 × 2` payoff tensor `((3, 2), (0, 0); (0, 0), (2, 3))`. -/
def bachStravinskyPayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ
  | 0, a => ![![3, 0], ![0, 2]] (a 0) (a 1)
  | 1, a => ![![2, 0], ![0, 3]] (a 0) (a 1)

/-- Hawk or Dove `2 × 2` payoff tensor `((4, 0), (-1, -1); (2, 2), (0, 4))`. -/
def hawkOrDovePayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ
  | 0, a => ![![4, -1], ![2, 0]] (a 0) (a 1)
  | 1, a => ![![0, -1], ![2, 4]] (a 0) (a 1)

/-- Bach or Stravinsky is generic. -/
theorem isGeneric_bachStravinsky : IsGeneric bachStravinskyPayoff := by
  rw [isGeneric_fin_two_iff]
  simp only [twoByTwoDiff₁_eq, twoByTwoDiff₂_eq, twoByTwoDiff₃_eq, twoByTwoDiff₄_eq,
    bachStravinskyPayoff]
  norm_num

/-- Hawk or Dove is generic. -/
theorem isGeneric_hawkOrDove : IsGeneric hawkOrDovePayoff := by
  rw [isGeneric_fin_two_iff]
  simp only [twoByTwoDiff₁_eq, twoByTwoDiff₂_eq, twoByTwoDiff₃_eq, twoByTwoDiff₄_eq,
    hawkOrDovePayoff]
  norm_num

/-- Bach or Stravinsky and Hawk or Dove share the exact same oriented-matroid sign pattern. -/
theorem sameSignPattern_bachStravinsky_hawkOrDove :
    SameSignPattern bachStravinskyPayoff hawkOrDovePayoff := by
  rw [sameSignPattern_fin_two_iff]
  simp only [twoByTwoDiff₁_eq, twoByTwoDiff₂_eq, twoByTwoDiff₃_eq, twoByTwoDiff₄_eq,
    bachStravinskyPayoff, hawkOrDovePayoff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sign_pos (by norm_num), sign_pos (by norm_num)]
  · rw [sign_neg (by norm_num), sign_neg (by norm_num)]
  · rw [sign_pos (by norm_num), sign_pos (by norm_num)]
  · rw [sign_neg (by norm_num), sign_neg (by norm_num)]

/-- Strict interior correlated equilibrium `(1/6) * [[2, 1], [1, 2]]` for Bach or Stravinsky. -/
noncomputable def bachStravinskyStrictInterior : (Fin 2 → Fin 2) → ℝ :=
  fun a ↦ ![![2 / 6, 1 / 6], ![1 / 6, 2 / 6]] (a 0) (a 1)

/-- The correlated equilibrium polytope of Bach or Stravinsky is full-dimensional (`dim = 3`). -/
theorem isFullDimCorrelatedPolytope_bachStravinsky :
    IsFullDimCorrelatedPolytope bachStravinskyPayoff := by
  refine isFullDim_of_strict_interior (p := bachStravinskyStrictInterior) ?_ ?_ ?_
  · rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
    refine ⟨⟨forall_fin2_vec ?_ ?_ ?_ ?_, ?_⟩, ?_⟩
    · simp only [bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · rw [sum_fin2_2]
      simp [bachStravinskyStrictInterior, Fin.sum_univ_two]; norm_num
    · refine forall_fin2_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two, bachStravinskyPayoff,
            bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
        | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two, bachStravinskyPayoff,
            bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  · refine forall_fin2_vec ?_ ?_ ?_ ?_ <;>
      simp only [bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  · refine forall_fin2_3 (fun h ↦ absurd rfl h) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun h ↦ absurd rfl h)
      (fun h ↦ absurd rfl h) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun h ↦ absurd rfl h)
    all_goals first
      | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two, bachStravinskyPayoff,
          bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
      | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two, bachStravinskyPayoff,
          bachStravinskyStrictInterior, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

/-- The correlated equilibrium polytope of Hawk or Dove is full-dimensional (`dim = 3`). -/
theorem isFullDimCorrelatedPolytope_hawkOrDove :
    IsFullDimCorrelatedPolytope hawkOrDovePayoff := by
  rw [isFullDimCorrelatedPolytope_def,
    ← (remarkGenericness_one sameSignPattern_bachStravinsky_hawkOrDove).2,
    ← isFullDimCorrelatedPolytope_def]
  exact isFullDimCorrelatedPolytope_bachStravinsky

/-- Prisoner's Dilemma is generic. -/
theorem isGeneric_prisonersDilemma : IsGeneric GameTheory.prisonersDilemmaPayoff := by
  rw [isGeneric_fin_two_iff]
  simp only [twoByTwoDiff₁_eq, twoByTwoDiff₂_eq, twoByTwoDiff₃_eq, twoByTwoDiff₄_eq,
    GameTheory.prisonersDilemmaPayoff_zero, GameTheory.prisonersDilemmaPayoff_one]
  norm_num

/-- Matching Pennies is generic. -/
theorem isGeneric_matchingPennies : IsGeneric GameTheory.matchingPenniesPayoff := by
  rw [isGeneric_fin_two_iff]
  simp only [twoByTwoDiff₁_eq, twoByTwoDiff₂_eq, twoByTwoDiff₃_eq, twoByTwoDiff₄_eq,
    GameTheory.matchingPenniesPayoff_zero, GameTheory.matchingPenniesPayoff_one]
  norm_num

/-- The correlated equilibrium polytope of Prisoner's Dilemma is the singleton `{![1, 1]}`. -/
theorem correlatedPolytope_prisonersDilemma_eq_singleton :
    correlatedPolytope GameTheory.prisonersDilemmaPayoff =
      {fun a : Fin 2 → Fin 2 ↦ if a = (fun _ ↦ 1) then (1 : ℝ) else 0} := by
  have h00 : (![0, 0] : Fin 2 → Fin 2) ≠ (fun _ ↦ 1) := fun h ↦ by
    have := congrFun h 0; simp at this
  have h01 : (![0, 1] : Fin 2 → Fin 2) ≠ (fun _ ↦ 1) := fun h ↦ by
    have := congrFun h 0; simp at this
  have h10 : (![1, 0] : Fin 2 → Fin 2) ≠ (fun _ ↦ 1) := fun h ↦ by
    have := congrFun h 1; simp at this
  have h11 : (![1, 1] : Fin 2 → Fin 2) = (fun _ ↦ 1) := by ext j; fin_cases j <;> rfl
  ext p
  rw [Set.mem_singleton_iff, mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  constructor
  · rintro ⟨⟨hnn, hsum⟩, hic⟩
    rw [sum_fin2_2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    have h0a := hic 0 0 1
    have h1a := hic 1 0 1
    rw [incentiveForm_fin2_zero] at h0a
    rw [incentiveForm_fin2_one] at h1a
    simp only [Fin.sum_univ_two, GameTheory.prisonersDilemmaPayoff_zero] at h0a
    simp only [Fin.sum_univ_two, GameTheory.prisonersDilemmaPayoff_one] at h1a
    norm_num at h0a h1a
    have hp00 : p ![0, 0] = 0 := by linarith [hnn ![0, 0], hnn ![0, 1], hnn ![1, 0]]
    have hp01 : p ![0, 1] = 0 := by linarith [hnn ![0, 0], hnn ![0, 1]]
    have hp10 : p ![1, 0] = 0 := by linarith [hnn ![0, 0], hnn ![1, 0]]
    have hp11 : p ![1, 1] = 1 := by linarith
    refine funext (forall_fin2_vec ?_ ?_ ?_ ?_)
    · simp only [h00, ↓reduceIte, hp00]
    · simp only [h01, ↓reduceIte, hp01]
    · simp only [h10, ↓reduceIte, hp10]
    · simp only [← h11, ↓reduceIte, hp11]
  · rintro rfl
    refine ⟨⟨fun a ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩, ?_⟩
    · rw [sum_fin2_2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [h00, h01, h10, h11, ↓reduceIte]; norm_num
    · refine forall_fin2_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two,
            GameTheory.prisonersDilemmaPayoff_zero, h00, h01, h10, h11, ↓reduceIte]; norm_num)
        | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two,
            GameTheory.prisonersDilemmaPayoff_one, h00, h01, h10, h11, ↓reduceIte]; norm_num)

/-- The correlated equilibrium polytope of Prisoner's Dilemma has affine dimension `0`. -/
theorem affineDim_correlatedPolytope_prisonersDilemma :
    Convex.affineDim (correlatedPolytope GameTheory.prisonersDilemmaPayoff) = 0 := by
  rw [correlatedPolytope_prisonersDilemma_eq_singleton, Convex.affineDim_singleton]

/-- The correlated equilibrium polytope of Matching Pennies is the singleton `{1/4}`. -/
theorem correlatedPolytope_matchingPennies_eq_singleton :
    correlatedPolytope GameTheory.matchingPenniesPayoff = {fun _ : Fin 2 → Fin 2 ↦ 1 / 4} := by
  ext p
  rw [Set.mem_singleton_iff, mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  constructor
  · rintro ⟨⟨_, hsum⟩, hic⟩
    rw [sum_fin2_2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    have h0a := hic 0 0 1
    have h0b := hic 0 1 0
    have h1a := hic 1 0 1
    have h1b := hic 1 1 0
    rw [incentiveForm_fin2_zero] at h0a h0b
    rw [incentiveForm_fin2_one] at h1a h1b
    simp only [Fin.sum_univ_two, GameTheory.matchingPenniesPayoff_zero] at h0a h0b
    simp only [Fin.sum_univ_two, GameTheory.matchingPenniesPayoff_one] at h1a h1b
    norm_num at h0a h0b h1a h1b
    exact funext (forall_fin2_vec (by linarith) (by linarith) (by linarith) (by linarith))
  · rintro rfl
    refine ⟨⟨fun _ ↦ by norm_num, ?_⟩, ?_⟩
    · norm_num
    · refine forall_fin2_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two,
            GameTheory.matchingPenniesPayoff_zero]; norm_num)
        | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two,
            GameTheory.matchingPenniesPayoff_one]; norm_num)

/-- The correlated equilibrium polytope of Matching Pennies has affine dimension `0`. -/
theorem affineDim_correlatedPolytope_matchingPennies :
    Convex.affineDim (correlatedPolytope GameTheory.matchingPenniesPayoff) = 0 := by
  rw [correlatedPolytope_matchingPennies_eq_singleton, Convex.affineDim_singleton]

private lemma subsingleton_subgame_card_one_left {X : Fin 2 → (Fin 2 → Fin 2) → ℝ}
    (hX : IsGeneric X) (T : Fin 2 → Finset (Fin 2)) (hT1 : (T 1).Nonempty)
    (hc0 : (T 0).card = 1) :
    (correlatedPolytope (subgamePayoff T X)).Subsingleton := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hc0
  have hk₀_mem : k₀ ∈ T 0 := hk₀ ▸ Finset.mem_singleton_self k₀
  have ht0_eq : ∀ x : ↥(T 0), x.1 = k₀ := fun x ↦ Finset.mem_singleton.mp (hk₀ ▸ x.2)
  by_cases h1 : (T 1).card = 1
  · obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp h1
    have hl₀_mem : l₀ ∈ T 1 := hl₀ ▸ Finset.mem_singleton_self l₀
    let a₀ : ∀ j : Fin 2, ↥(T j) := fun j ↦ match j with
      | 0 => ⟨k₀, hk₀_mem⟩
      | 1 => ⟨l₀, hl₀_mem⟩
    have ha_eq : ∀ a : ∀ j, ↥(T j), a = a₀ := fun a ↦ funext fun j ↦ Subtype.ext <| by
      fin_cases j
      · exact ht0_eq _
      · exact Finset.mem_singleton.mp (hl₀ ▸ (a 1).2)
    intro q₁ hq₁ q₂ hq₂
    have hs₁ := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq₁).1).2
    have hs₂ := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hq₂).1).2
    have heq1 : ∑ a, q₁ a = q₁ a₀ := Finset.sum_eq_single a₀
      (fun b _ hb ↦ absurd (ha_eq b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)
    have heq2 : ∑ a, q₂ a = q₂ a₀ := Finset.sum_eq_single a₀
      (fun b _ hb ↦ absurd (ha_eq b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [heq1] at hs₁; rw [heq2] at hs₂
    ext a
    rw [ha_eq a, hs₁, hs₂]
  · have hc1_le : (T 1).card ≤ 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T 1)
    have hc1_pos : 0 < (T 1).card := Finset.card_pos.mpr hT1
    have hT1_univ : T 1 = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    let l₀ : ↥(T 1) := ⟨0, hT1_univ ▸ Finset.mem_univ 0⟩
    let l₁ : ↥(T 1) := ⟨1, hT1_univ ▸ Finset.mem_univ 1⟩
    let b₀ : OtherStrategies (fun j ↦ ↥(T j)) 1 := fun r ↦
      ⟨k₀, by rcases r with ⟨r, hr⟩; fin_cases r <;> [exact hk₀_mem; exact absurd rfl hr]⟩
    have hb_eq : ∀ b : OtherStrategies (fun j ↦ ↥(T j)) 1, b = b₀ := fun b ↦
      funext fun ⟨r, hr⟩ ↦ Subtype.ext <| by
        fin_cases r
        · exact ht0_eq (b ⟨0, hr⟩)
        · exact absurd rfl hr
    have hsum_other (f : OtherStrategies (fun j ↦ ↥(T j)) 1 → ℝ) :
        ∑ b, f b = f b₀ := Finset.sum_eq_single b₀
      (fun b _ hb ↦ absurd (hb_eq b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hcomb (l : ↥(T 1)) :
        (fun j : Fin 2 ↦ (combineAction (1 : Fin 2) l b₀ j).1) = ![k₀, l.1] := by
      funext j
      rcases j with ⟨n, hn⟩
      interval_cases n
      · exact (congrArg Subtype.val (combineAction_ne (S := fun j ↦ ↥(T j)) (1 : Fin 2) l b₀
          (by simp))).trans (ht0_eq _)
      · exact congrArg Subtype.val (combineAction_self (S := fun j ↦ ↥(T j)) (1 : Fin 2) l b₀)
    let d : ℝ := X 1 ![k₀, 0] - X 1 ![k₀, 1]
    have hd_ne : d ≠ 0 := by
      have hgen := (isGeneric_fin_two_iff X).mp hX
      fin_cases k₀
      · simpa [d, twoByTwoDiff₃_eq] using hgen.2.2.1
      · simpa [d, twoByTwoDiff₄_eq] using hgen.2.2.2
    have hval (q : (∀ j, ↥(T j)) → ℝ) (hq : q ∈ correlatedPolytope (subgamePayoff T X)) :
        (if 0 < d then q (combineAction 1 l₀ b₀) = 1 ∧ q (combineAction 1 l₁ b₀) = 0
         else q (combineAction 1 l₀ b₀) = 0 ∧ q (combineAction 1 l₁ b₀) = 1) := by
      obtain ⟨hsim, hic⟩ := mem_correlatedPolytope_iff.mp hq
      obtain ⟨hnn, hsum⟩ := mem_simplexWeights_iff.mp hsim
      have hsum2 : q (combineAction 1 l₀ b₀) + q (combineAction 1 l₁ b₀) = 1 := by
        rw [← sum_univ_sum_tensorSlice q 1] at hsum
        have hsum_k (k : ↥(T 1)) : ∑ b, tensorSlice q 1 k b = q (combineAction 1 k b₀) := by
          rw [hsum_other, tensorSlice_apply]
        simp_rw [hsum_k] at hsum
        let e1 : Fin 2 ≃ ↥(T 1) :=
          { toFun := fun r ↦ ⟨r, hT1_univ ▸ Finset.mem_univ r⟩
            invFun := fun r ↦ r.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.sum_equiv e1 (fun r ↦ q (combineAction 1 (e1 r) b₀))
            (fun k : ↥(T 1) ↦ q (combineAction 1 k b₀)) (fun _ ↦ rfl),
          Fin.sum_univ_two] at hsum
        exact hsum
      have hi01 : 0 ≤ d * q (combineAction 1 l₀ b₀) := by
        have h := hic 1 l₀ l₁
        rwa [incentiveForm_apply, hsum_other, subgamePayoff_apply, subgamePayoff_apply,
          tensorSlice_apply, hcomb l₀, hcomb l₁] at h
      have hi10 : 0 ≤ (-d) * q (combineAction 1 l₁ b₀) := by
        have h := hic 1 l₁ l₀
        rw [incentiveForm_apply, hsum_other, subgamePayoff_apply, subgamePayoff_apply,
          tensorSlice_apply, hcomb l₁, hcomb l₀] at h
        simpa [d] using h
      have hnn0 : 0 ≤ q (combineAction 1 l₀ b₀) := hnn _
      have hnn1 : 0 ≤ q (combineAction 1 l₁ b₀) := hnn _
      split_ifs with hd_pos
      · have hq1 : q (combineAction 1 l₁ b₀) = 0 := by nlinarith
        exact ⟨by linarith, hq1⟩
      · have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd_ne
        have hq0 : q (combineAction 1 l₀ b₀) = 0 := by nlinarith
        exact ⟨hq0, by linarith⟩
    intro q₁ hq₁ q₂ hq₂
    ext a
    have ha_eq : a = combineAction (1 : Fin 2) (a 1) b₀ := funext fun j ↦ Subtype.ext <| by
      fin_cases j
      · dsimp only
        rw [combineAction_ne (S := fun j ↦ ↥(T j)) _ _ _ (by decide)]
        exact (ht0_eq _).trans (ht0_eq _).symm
      · simp
    rw [ha_eq]
    have hv1 := hval q₁ hq₁
    have hv2 := hval q₂ hq₂
    have ha1 : a 1 = l₀ ∨ a 1 = l₁ := by
      rcases a 1 with ⟨x, hx⟩
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha1 with h | h <;> rw [h] <;> split_ifs at hv1 hv2
    · exact hv1.1.trans hv2.1.symm
    · exact hv1.1.trans hv2.1.symm
    · exact hv1.2.trans hv2.2.symm
    · exact hv1.2.trans hv2.2.symm

private lemma subsingleton_subgame_card_one_right {X : Fin 2 → (Fin 2 → Fin 2) → ℝ}
    (hX : IsGeneric X) (T : Fin 2 → Finset (Fin 2)) (hT0 : (T 0).Nonempty)
    (hc1 : (T 1).card = 1) :
    (correlatedPolytope (subgamePayoff T X)).Subsingleton := by
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hc1
  have hl₀_mem : l₀ ∈ T 1 := hl₀ ▸ Finset.mem_singleton_self l₀
  have ht1_eq : ∀ x : ↥(T 1), x.1 = l₀ := fun x ↦ Finset.mem_singleton.mp (hl₀ ▸ x.2)
  by_cases h0 : (T 0).card = 1
  · exact subsingleton_subgame_card_one_left hX T ⟨l₀, hl₀_mem⟩ h0
  · have hc0_le : (T 0).card ≤ 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T 0)
    have hc0_pos : 0 < (T 0).card := Finset.card_pos.mpr hT0
    have hT0_univ : T 0 = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    let k₀ : ↥(T 0) := ⟨0, hT0_univ ▸ Finset.mem_univ 0⟩
    let k₁ : ↥(T 0) := ⟨1, hT0_univ ▸ Finset.mem_univ 1⟩
    let b₀ : OtherStrategies (fun j ↦ ↥(T j)) 0 := fun r ↦
      ⟨l₀, by rcases r with ⟨r, hr⟩; fin_cases r <;> [exact absurd rfl hr; exact hl₀_mem]⟩
    have hb_eq : ∀ b : OtherStrategies (fun j ↦ ↥(T j)) 0, b = b₀ := fun b ↦
      funext fun ⟨r, hr⟩ ↦ Subtype.ext <| by
        fin_cases r
        · exact absurd rfl hr
        · exact ht1_eq (b ⟨1, hr⟩)
    have hsum_other (f : OtherStrategies (fun j ↦ ↥(T j)) 0 → ℝ) :
        ∑ b, f b = f b₀ := Finset.sum_eq_single b₀
      (fun b _ hb ↦ absurd (hb_eq b) hb) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hcomb (k : ↥(T 0)) :
        (fun j : Fin 2 ↦ (combineAction (0 : Fin 2) k b₀ j).1) = ![k.1, l₀] := by
      funext j
      rcases j with ⟨n, hn⟩
      interval_cases n
      · exact congrArg Subtype.val (combineAction_self (S := fun j ↦ ↥(T j)) (0 : Fin 2) k b₀)
      · exact (congrArg Subtype.val (combineAction_ne (S := fun j ↦ ↥(T j)) (0 : Fin 2) k b₀
          (by simp))).trans (ht1_eq _)
    let d : ℝ := X 0 ![0, l₀] - X 0 ![1, l₀]
    have hd_ne : d ≠ 0 := by
      have hgen := (isGeneric_fin_two_iff X).mp hX
      fin_cases l₀
      · simpa [d, twoByTwoDiff₁_eq] using hgen.1
      · simpa [d, twoByTwoDiff₂_eq] using hgen.2.1
    have hval (q : (∀ j, ↥(T j)) → ℝ) (hq : q ∈ correlatedPolytope (subgamePayoff T X)) :
        (if 0 < d then q (combineAction 0 k₀ b₀) = 1 ∧ q (combineAction 0 k₁ b₀) = 0
         else q (combineAction 0 k₀ b₀) = 0 ∧ q (combineAction 0 k₁ b₀) = 1) := by
      obtain ⟨hsim, hic⟩ := mem_correlatedPolytope_iff.mp hq
      obtain ⟨hnn, hsum⟩ := mem_simplexWeights_iff.mp hsim
      have hsum2 : q (combineAction 0 k₀ b₀) + q (combineAction 0 k₁ b₀) = 1 := by
        rw [← sum_univ_sum_tensorSlice q 0] at hsum
        have hsum_k (k : ↥(T 0)) : ∑ b, tensorSlice q 0 k b = q (combineAction 0 k b₀) := by
          rw [hsum_other, tensorSlice_apply]
        simp_rw [hsum_k] at hsum
        let e0 : Fin 2 ≃ ↥(T 0) :=
          { toFun := fun r ↦ ⟨r, hT0_univ ▸ Finset.mem_univ r⟩
            invFun := fun r ↦ r.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.sum_equiv e0 (fun r ↦ q (combineAction 0 (e0 r) b₀))
            (fun k : ↥(T 0) ↦ q (combineAction 0 k b₀)) (fun _ ↦ rfl),
          Fin.sum_univ_two] at hsum
        exact hsum
      have hi01 : 0 ≤ d * q (combineAction 0 k₀ b₀) := by
        have h := hic 0 k₀ k₁
        rwa [incentiveForm_apply, hsum_other, subgamePayoff_apply, subgamePayoff_apply,
          tensorSlice_apply, hcomb k₀, hcomb k₁] at h
      have hi10 : 0 ≤ (-d) * q (combineAction 0 k₁ b₀) := by
        have h := hic 0 k₁ k₀
        rw [incentiveForm_apply, hsum_other, subgamePayoff_apply, subgamePayoff_apply,
          tensorSlice_apply, hcomb k₁, hcomb k₀] at h
        simpa [d] using h
      have hnn0 : 0 ≤ q (combineAction 0 k₀ b₀) := hnn _
      have hnn1 : 0 ≤ q (combineAction 0 k₁ b₀) := hnn _
      split_ifs with hd_pos
      · have hq1 : q (combineAction 0 k₁ b₀) = 0 := by nlinarith
        exact ⟨by linarith, hq1⟩
      · have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd_ne
        have hq0 : q (combineAction 0 k₀ b₀) = 0 := by nlinarith
        exact ⟨hq0, by linarith⟩
    intro q₁ hq₁ q₂ hq₂
    ext a
    have ha_eq : a = combineAction (0 : Fin 2) (a 0) b₀ := funext fun j ↦ Subtype.ext <| by
      fin_cases j
      · simp
      · dsimp only
        rw [combineAction_ne (S := fun j ↦ ↥(T j)) _ _ _ (by decide)]
        exact (ht1_eq _).trans (ht1_eq _).symm
    rw [ha_eq]
    have hv1 := hval q₁ hq₁
    have hv2 := hval q₂ hq₂
    have ha0 : a 0 = k₀ ∨ a 0 = k₁ := by
      rcases a 0 with ⟨x, hx⟩
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha0 with h | h <;> rw [h] <;> split_ifs at hv1 hv2
    · exact hv1.1.trans hv2.1.symm
    · exact hv1.1.trans hv2.1.symm
    · exact hv1.2.trans hv2.2.symm
    · exact hv1.2.trans hv2.2.symm

/-- Every generic `2 × 2` game has a correlated equilibrium polytope that is either
full-dimensional (`dim = 3`) or a singleton. -/
theorem isFullDim_or_subsingleton_of_isGeneric_fin_two
    {X : Fin 2 → (Fin 2 → Fin 2) → ℝ} (hX : IsGeneric X) :
    IsFullDimCorrelatedPolytope X ∨ (correlatedPolytope X).Subsingleton := by
  let T := activeStrategies X
  obtain ⟨hiso, hfull_or_sub⟩ := thm_MainTheorem2 hX
  have hsub_of (hsub : (correlatedPolytope (subgamePayoff T X)).Subsingleton) :
      (correlatedPolytope X).Subsingleton :=
    (subsingleton_iff_affineDim_eq_zero _).mpr
      (hiso.affineDim_eq.trans ((subsingleton_iff_affineDim_eq_zero _).mp hsub))
  rcases hfull_or_sub with hfull | hsub
  · have hT_ne (i : Fin 2) : (T i).Nonempty := by
      obtain ⟨p₀, hp₀⟩ := nonempty_correlatedPolytope X
      have hsum := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp₀).1).2
      have hex : ∃ a, p₀ a ≠ 0 := by
        by_contra hall; push Not at hall; simp [hall] at hsum
      obtain ⟨a, ha⟩ := hex
      refine ⟨a i, mem_activeStrategies_iff.mpr ⟨p₀, hp₀, fun h0 ↦ ha ?_⟩⟩
      have hev := congr_fun h0 (fun j ↦ a j.1)
      have hcomb : combineAction i (a i) (fun j ↦ a j.1) = a := funext fun r ↦ by
        by_cases hr : r = i
        · rcases hr with rfl; simp
        · simp [combineAction_ne, hr]
      rwa [tensorSlice_apply, hcomb] at hev
    have h0_pos : 1 ≤ (T 0).card := Finset.card_pos.mpr (hT_ne 0)
    have h1_pos : 1 ≤ (T 1).card := Finset.card_pos.mpr (hT_ne 1)
    have h0_le : (T 0).card ≤ 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T 0)
    have h1_le : (T 1).card ≤ 2 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (T 1)
    by_cases hboth : (T 0).card = 2 ∧ (T 1).card = 2
    · left
      have hT_univ (i : Fin 2) : T i = Finset.univ := Finset.eq_univ_of_card _ (by
        fin_cases i <;> [exact hboth.1; exact hboth.2])
      have hcard_eq : Fintype.card (∀ j, ↥(T j)) = Fintype.card (Fin 2 → Fin 2) := by
        simp only [Fintype.card_pi, Fintype.card_coe]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [hT_univ j, Finset.card_univ]
      have hfull' := isFullDimCorrelatedPolytope_def (subgamePayoff T X) ▸ hfull
      rw [isFullDimCorrelatedPolytope_def, hiso.affineDim_eq, hfull', hcard_eq]
    · have h1 : (T 0).card = 1 ∨ (T 1).card = 1 := by omega
      rcases h1 with hc0 | hc1
      · exact Or.inr (hsub_of (subsingleton_subgame_card_one_left hX T (hT_ne 1) hc0))
      · exact Or.inr (hsub_of (subsingleton_subgame_card_one_right hX T (hT_ne 0) hc1))
  · exact Or.inr (hsub_of hsub)

end Example25

/-! ### 2. `Example 3.6`: Balancing Perturbation for Bach or Stravinsky -/

section Example36

/-- Vertex `(2/7, 3/7; 0, 2/7)` of the Bach or Stravinsky correlated equilibrium polytope. -/
noncomputable def bosUnbalancedPoint : (Fin 2 → Fin 2) → ℝ :=
  fun a ↦ ![![2 / 7, 3 / 7], ![0, 2 / 7]] (a 0) (a 1)

/-- Perturbed Bach or Stravinsky payoff tensor `((5, 3), (-1, 0); (0, -2), (2, 3))`. -/
def bosPerturbedPayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ
  | 0, a => ![![5, -1], ![0, 2]] (a 0) (a 1)
  | 1, a => ![![3, 0], ![-2, 3]] (a 0) (a 1)

private lemma bosUnbalancedPoint_nonneg : ∀ a, 0 ≤ bosUnbalancedPoint a := by
  refine forall_fin2_vec ?_ ?_ ?_ ?_ <;>
    (simp only [bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

/-- `bosUnbalancedPoint` belongs to `correlatedPolytope bachStravinskyPayoff`. -/
theorem bosUnbalancedPoint_mem_correlatedPolytope :
    bosUnbalancedPoint ∈ correlatedPolytope bachStravinskyPayoff := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨bosUnbalancedPoint_nonneg, ?_⟩, ?_⟩
  · rw [sum_fin2_2]; simp [bosUnbalancedPoint, Fin.sum_univ_two]; norm_num
  · refine forall_fin2_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two, bachStravinskyPayoff,
          bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
      | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two, bachStravinskyPayoff,
          bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

/-- `bosUnbalancedPoint` is a vertex (extreme point) of
`correlatedPolytope bachStravinskyPayoff`. -/
theorem bosUnbalancedPoint_mem_extremePoints :
    bosUnbalancedPoint ∈ (correlatedPolytope bachStravinskyPayoff).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨bosUnbalancedPoint_mem_correlatedPolytope, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, _, hxy⟩
  have hx' := mem_correlatedPolytope_iff.mp hx
  have hy' := mem_correlatedPolytope_iff.mp hy
  have hxnn : 0 ≤ x ![1, 0] := (mem_simplexWeights_iff.mp hx'.1).1 ![1, 0]
  have hynn : 0 ≤ y ![1, 0] := (mem_simplexWeights_iff.mp hy'.1).1 ![1, 0]
  have hsumx : x ![0, 0] + x ![0, 1] + x ![1, 0] + x ![1, 1] = 1 := by
    have hs := (mem_simplexWeights_iff.mp hx'.1).2
    rw [sum_fin2_2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hs
    linarith
  have hx001 : 0 ≤ 3 * x ![0, 0] - 2 * x ![0, 1] := by
    have h := hx'.2 0 0 1
    rw [incentiveForm_fin2_zero] at h
    simp only [Fin.sum_univ_two, bachStravinskyPayoff, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linarith
  have hy001 : 0 ≤ 3 * y ![0, 0] - 2 * y ![0, 1] := by
    have h := hy'.2 0 0 1
    rw [incentiveForm_fin2_zero] at h
    simp only [Fin.sum_univ_two, bachStravinskyPayoff, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linarith
  have hx110 : 0 ≤ -2 * x ![0, 1] + 3 * x ![1, 1] := by
    have h := hx'.2 1 1 0
    rw [incentiveForm_fin2_one] at h
    simp only [Fin.sum_univ_two, bachStravinskyPayoff, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linarith
  have hy110 : 0 ≤ -2 * y ![0, 1] + 3 * y ![1, 1] := by
    have h := hy'.2 1 1 0
    rw [incentiveForm_fin2_one] at h
    simp only [Fin.sum_univ_two, bachStravinskyPayoff, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linarith
  have hev00 : a * x ![0, 0] + b * y ![0, 0] = 2 / 7 := by
    have h := congr_fun hxy ![0, 0]; simpa [bosUnbalancedPoint] using h
  have hev01 : a * x ![0, 1] + b * y ![0, 1] = 3 / 7 := by
    have h := congr_fun hxy ![0, 1]; simpa [bosUnbalancedPoint] using h
  have hev10 : a * x ![1, 0] + b * y ![1, 0] = 0 := by
    have h := congr_fun hxy ![1, 0]; simpa [bosUnbalancedPoint] using h
  have hev11 : a * x ![1, 1] + b * y ![1, 1] = 2 / 7 := by
    have h := congr_fun hxy ![1, 1]; simpa [bosUnbalancedPoint] using h
  have hx10 : x ![1, 0] = 0 := by nlinarith
  have hx001_eq : 3 * x ![0, 0] - 2 * x ![0, 1] = 0 := by
    have hcomb : a * (3 * x ![0, 0] - 2 * x ![0, 1]) +
        b * (3 * y ![0, 0] - 2 * y ![0, 1]) = 0 := by linarith
    nlinarith
  have hx110_eq : -2 * x ![0, 1] + 3 * x ![1, 1] = 0 := by
    have hcomb : a * (-2 * x ![0, 1] + 3 * x ![1, 1]) +
        b * (-2 * y ![0, 1] + 3 * y ![1, 1]) = 0 := by linarith
    nlinarith
  refine funext (forall_fin2_vec ?_ ?_ ?_ ?_) <;>
    simp only [bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

/-- For `bachStravinskyPayoff`, the conditional slice `sliceCond bosUnbalancedPoint 0 0` lies in
`bestResponseRegion bachStravinskyPayoff 0 1`, witnessing non-balancedness. -/
theorem bosUnbalancedPoint_sliceCond_mem_bestResponseRegion :
    sliceCond bosUnbalancedPoint 0 0 ∈ bestResponseRegion bachStravinskyPayoff 0 1 := by
  have hne0 : tensorSlice bosUnbalancedPoint 0 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (otherFinEquiv2 0 0)
    rw [(tensorSlice_fin2_apply _ 0 0).1] at h0
    simp [bosUnbalancedPoint] at h0
  rw [mem_bestResponseRegion_iff]
  refine ⟨sliceCond_mem_simplexWeights bosUnbalancedPoint_nonneg hne0, fun l ↦ ?_⟩
  fin_cases l
  · rw [incentiveForm_apply, sum_otherStrategies_fin2, Fin.sum_univ_two]
    simp only [sliceCond_fin2_eval, Fin.sum_univ_two, (tensorSlice_fin2_apply _ _ _).1,
      (combineAction_otherFinEquiv2 _ _).1, bachStravinskyPayoff, bosUnbalancedPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp

/-- `bosUnbalancedPoint` is not balanced for `bachStravinskyPayoff`. -/
theorem not_isBalanced_bachStravinsky_bosUnbalancedPoint :
    ¬ IsBalanced bachStravinskyPayoff bosUnbalancedPoint := by
  rw [isBalanced_iff_incentive_pos bosUnbalancedPoint_mem_correlatedPolytope]
  push Not
  have hne0 : tensorSlice bosUnbalancedPoint 0 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (otherFinEquiv2 0 0)
    rw [(tensorSlice_fin2_apply _ 0 0).1] at h0
    simp [bosUnbalancedPoint] at h0
  have hcond : sliceCond bosUnbalancedPoint 0 0 ≠ sliceCond bosUnbalancedPoint 0 1 := fun h ↦ by
    have h0 := congr_fun h (otherFinEquiv2 0 0)
    simp only [sliceCond_fin2_eval, Fin.sum_univ_two, (tensorSlice_fin2_apply _ _ _).1,
      bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  refine ⟨0, 0, 1, hne0, hcond, ?_⟩
  rw [incentiveForm_fin2_zero]
  simp only [Fin.sum_univ_two, bachStravinskyPayoff, bosUnbalancedPoint, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- `bosPerturbedPayoff` has the same oriented-matroid sign pattern as `bachStravinskyPayoff`. -/
theorem sameSignPattern_bachStravinsky_bosPerturbed :
    SameSignPattern bachStravinskyPayoff bosPerturbedPayoff := by
  rw [sameSignPattern_fin_two_iff]
  simp only [twoByTwoDiff₁_eq, twoByTwoDiff₂_eq, twoByTwoDiff₃_eq, twoByTwoDiff₄_eq,
    bachStravinskyPayoff, bosPerturbedPayoff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sign_pos (by norm_num), sign_pos (by norm_num)]
  · rw [sign_neg (by norm_num), sign_neg (by norm_num)]
  · rw [sign_pos (by norm_num), sign_pos (by norm_num)]
  · rw [sign_neg (by norm_num), sign_neg (by norm_num)]

/-- `bosUnbalancedPoint` belongs to `correlatedPolytope bosPerturbedPayoff`. -/
theorem bosUnbalancedPoint_mem_correlatedPolytope_bosPerturbed :
    bosUnbalancedPoint ∈ correlatedPolytope bosPerturbedPayoff := by
  rw [mem_correlatedPolytope_iff, mem_simplexWeights_iff]
  refine ⟨⟨bosUnbalancedPoint_nonneg, ?_⟩, ?_⟩
  · rw [sum_fin2_2]; simp [bosUnbalancedPoint, Fin.sum_univ_two]; norm_num
  · refine forall_fin2_3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two, bosPerturbedPayoff,
          bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
      | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two, bosPerturbedPayoff,
          bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

/-- `bosUnbalancedPoint` is balanced for the perturbed game `bosPerturbedPayoff`. -/
theorem isBalanced_bosPerturbed_bosUnbalancedPoint :
    IsBalanced bosPerturbedPayoff bosUnbalancedPoint := by
  rw [isBalanced_iff_incentive_pos bosUnbalancedPoint_mem_correlatedPolytope_bosPerturbed]
  refine forall_fin2_3 (fun _ h ↦ absurd rfl h) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
    (fun _ h ↦ absurd rfl h) (fun _ h ↦ absurd rfl h) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
    (fun _ h ↦ absurd rfl h)
  all_goals first
    | (rw [incentiveForm_fin2_zero]; simp only [Fin.sum_univ_two, bosPerturbedPayoff,
        bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    | (rw [incentiveForm_fin2_one]; simp only [Fin.sum_univ_two, bosPerturbedPayoff,
        bosUnbalancedPoint, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

/-- `correlatedPolytope bachStravinskyPayoff` and `correlatedPolytope bosPerturbedPayoff` have
isomorphic face posets (`CombinatoriallyEquivalent`). -/
theorem combinatoriallyEquivalent_bachStravinsky_bosPerturbed :
    Convex.CombinatoriallyEquivalent (correlatedPolytope bachStravinskyPayoff)
      (correlatedPolytope bosPerturbedPayoff) :=
  (remarkGenericness_one sameSignPattern_bachStravinsky_bosPerturbed).1

end Example36

end Papers.arxiv_2608_04924

end
