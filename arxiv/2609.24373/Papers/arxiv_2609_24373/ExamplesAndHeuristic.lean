module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Binięda, Michał Dębski, Grzegorz
   Gutowski, Mateusz Milewski, "How to Construct High Barrycades", arXiv:2609.24373,
   https://arxiv.org/abs/2609.24373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Barrycade.Balanced
public import Papers.arxiv_2609_24373.BarrycadeConstruction
public import Papers.arxiv_2609_24373.CorralConstruction

import Mathlib.Tactic.IntervalCases

/-!
# Concrete Examples, Construction Witnesses, and Simulated Annealing Framework

Explicit concrete witnesses and simulated annealing search infrastructure accompanying
Jakub Binięda, Michał Dębski, Grzegorz Gutowski, and Mateusz Milewski,
*How to Construct High Barrycades* (`main.tex`, arXiv:2609.24373):

1. Small concrete breakfree barrycade (`h = 3, n = 4`) and breakfree corral (`h = 3, n = 6`)
   examples with complete partial-sum range characterizations.
2. Concrete evaluations and property witnesses for the `8`-mono fence of height `7`, the
   order-`8` height-`4` corral construction `corralOrderFence 4`, and the order-`9` height-`3`
   barrycade construction `barrycadeFinalFence 3 9`.
3. Formalization of the simulated annealing state objectives (pair-collision counts and balance
   deficits), fixed corral shifts `saCorralShifts`, and permutation-preserving local moves
   (`swapBrickMove`, `reverseSegmentEquiv`, `reverseSegmentMove`), together with the height-`3`
   corral balanced-objective obstruction and final-remarks order summary.

## Main declarations

- `Papers.arxiv_2609_24373.exampleBarrycadeFour`,
  `Papers.arxiv_2609_24373.isBreakfreeBarrycade_exampleBarrycadeFour`,
  `Papers.arxiv_2609_24373.exampleBarrycadeFour_partialSums_surj`,
  `Papers.arxiv_2609_24373.hasBreakfreeBarrycade_three_four`,
  `Papers.arxiv_2609_24373.not_isBalancedBarrycade_exampleBarrycadeFour`:
  computable `h = 3, n = 4` breakfree barrycade witness generating all partial sums `1..9`.
- `Papers.arxiv_2609_24373.exampleCorralSix`,
  `Papers.arxiv_2609_24373.exampleCorralSixShifts`,
  `Papers.arxiv_2609_24373.isBreakfreeCorral_exampleCorralSix`,
  `Papers.arxiv_2609_24373.exampleCorralSix_partialSums_range`,
  `Papers.arxiv_2609_24373.hasBreakfreeCorral_three_six`:
  computable `h = 3, n = 6` breakfree corral witness covering `ZMod 21 \ {4, 11, 18}`.
- `Papers.arxiv_2609_24373.isBreakfree_monoFence_seven_eight`,
  `Papers.arxiv_2609_24373.isSkewed_monoFence_seven_eight`,
  `Papers.arxiv_2609_24373.corralOrderFence_four_bricks`,
  `Papers.arxiv_2609_24373.isBreakfree_corralOrderFence_four`,
  `Papers.arxiv_2609_24373.isProperFence_corralOrderFence_four`,
  `Papers.arxiv_2609_24373.barrycadeFinalFence_three_nine_bricks`,
  `Papers.arxiv_2609_24373.isProperFence_barrycadeFinalFence_three_nine`:
  explicit brick lists and structural witnesses for the illustrated constructions.
- `Papers.arxiv_2609_24373.saCorralShifts`,
  `Papers.arxiv_2609_24373.barrycadeCollisions`,
  `Papers.arxiv_2609_24373.barrycadeCollisions_eq_zero_iff`,
  `Papers.arxiv_2609_24373.corralCollisions`,
  `Papers.arxiv_2609_24373.corralCollisions_eq_zero_iff`,
  `Papers.arxiv_2609_24373.barrycadeBalanceDeficit`,
  `Papers.arxiv_2609_24373.barrycadeBalanceDeficit_eq_zero_iff`,
  `Papers.arxiv_2609_24373.barrycadeBalancedObjective_eq_zero_iff`,
  `Papers.arxiv_2609_24373.corralBalanceDeficit`,
  `Papers.arxiv_2609_24373.corralBalanceDeficit_eq_zero_iff`,
  `Papers.arxiv_2609_24373.corralBalancedObjective_eq_zero_iff`,
  `Papers.arxiv_2609_24373.corralBalancedObjective_three_pos`:
  simulated annealing shift schedule and collision/balance objective functions.
- `Papers.arxiv_2609_24373.swapBrickMove`,
  `Papers.arxiv_2609_24373.reverseSegmentEquiv`,
  `Papers.arxiv_2609_24373.reverseSegmentMove`:
  involutive and bijective row-permutation moves for simulated annealing.
- `Papers.arxiv_2609_24373.hasBreakfreeCorral_two_mul`,
  `Papers.arxiv_2609_24373.hasBreakfreeBarrycade_two_mul_add_three`,
  `Papers.arxiv_2609_24373.hasBreakfreeCorral_optimal_le_three`,
  `Papers.arxiv_2609_24373.hasBreakfreeBarrycade_optimal_le_three`:
  final-remarks existence bounds and small optimal-order summary.

## Source correspondence

`main.tex` (arXiv:2609.24373):
- `\label{fig:barrycade}`: `exampleBarrycadeFour`,
  `isBreakfreeBarrycade_exampleBarrycadeFour`, `exampleBarrycadeFour_partialSums_surj`,
  `hasBreakfreeBarrycade_three_four`.
- `\label{fig:corral}`: `exampleCorralSix`, `exampleCorralSixShifts`,
  `isBreakfreeCorral_exampleCorralSix`, `exampleCorralSix_partialSums_range`,
  `hasBreakfreeCorral_three_six`.
- `\label{fig:mono_fence}`: `isBreakfree_monoFence_seven_eight`,
  `isSkewed_monoFence_seven_eight`.
- `\label{fig:corral_final}`: `corralOrderFence_four_bricks`,
  `isBreakfree_corralOrderFence_four`, `isProperFence_corralOrderFence_four`.
- `\label{fig:barrycade_final}`: `barrycadeFinalFence_three_nine_bricks`,
  `isProperFence_barrycadeFinalFence_three_nine`.
- `\label{sec:sa}`: `saCorralShifts`, `barrycadeCollisions`,
  `barrycadeCollisions_eq_zero_iff`, `corralCollisions`, `corralCollisions_eq_zero_iff`,
  `barrycadeBalanceDeficit`, `barrycadeBalanceDeficit_eq_zero_iff`,
  `barrycadeBalancedObjective_eq_zero_iff`, `corralBalanceDeficit`,
  `corralBalanceDeficit_eq_zero_iff`, `corralBalancedObjective_eq_zero_iff`,
  `corralBalancedObjective_three_pos`, `swapBrickMove`, `reverseSegmentEquiv`,
  `reverseSegmentMove`.
- `\label{sec:final}`: `hasBreakfreeCorral_two_mul`,
  `hasBreakfreeBarrycade_two_mul_add_three`, `hasBreakfreeCorral_optimal_le_three`,
  `hasBreakfreeBarrycade_optimal_le_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24373

open PaperLib.Combinatorics

/-! ### 1. Small Concrete Examples -/

section ConcreteExamples

private lemma prefixSum_one {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 1 f = f ⟨0, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, TauCeti.prefixSum_zero, zero_add]

private lemma prefixSum_two {n : ℕ} (hn : 1 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 2 f = f ⟨0, by omega⟩ + f ⟨1, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_one (by omega)]

private lemma prefixSum_three {n : ℕ} (hn : 2 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_two (by omega)]

private lemma prefixSum_four {n : ℕ} (hn : 3 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 4 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_three (by omega)]

private lemma prefixSum_five {n : ℕ} (hn : 4 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 5 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_four (by omega)]

private lemma prefixSum_six {n : ℕ} (hn : 5 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 6 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
        f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_five (by omega)]

/-- Breakfree barrycade of height `3` and order `4` given by the rows `(1, 3, 2, 4)`,
`(2, 3, 4, 1)`, and `(3, 4, 1, 2)` (in 0-based `Fin 4` coordinates). -/
def exampleBarrycadeFour : Fin 3 → Equiv.Perm (Fin 4) :=
  let p0 : Equiv.Perm (Fin 4) :=
    Equiv.mk
      (fun x ↦ match x.1 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3)
      (fun x ↦ match x.1 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3)
      (by decide) (by decide)
  let p1 : Equiv.Perm (Fin 4) :=
    Equiv.mk
      (fun x ↦ match x.1 with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0)
      (fun x ↦ match x.1 with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2)
      (by decide) (by decide)
  let p2 : Equiv.Perm (Fin 4) :=
    Equiv.mk
      (fun x ↦ match x.1 with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1)
      (fun x ↦ match x.1 with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1)
      (by decide) (by decide)
  fun i ↦ match i.1 with | 0 => p0 | 1 => p1 | _ => p2

private def barrycadeFourValTab : Fin 3 × Fin 3 → Fin 9 := fun p ↦
  match p.1.1, p.2.1 with
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 5
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 8
  | 2, 0 => 2 | 2, 1 => 6 | _, _ => 7

private def barrycadeFourInvTab : Fin 9 → Fin 3 × Fin 3 := fun z ↦
  match z.1 with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0)
  | 3 => (0, 1) | 4 => (1, 1) | 5 => (0, 2)
  | 6 => (2, 1) | 7 => (2, 2) | _ => (1, 2)

private lemma barrycadePartialSum_exampleBarrycadeFour (i j : Fin 3) :
    barrycadePartialSum exampleBarrycadeFour i j = (barrycadeFourValTab (i, j)).1 + 1 := by
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [barrycadePartialSum_def, prefixSum_one (by omega)]; rfl)
    | (rw [barrycadePartialSum_def, prefixSum_two (by omega)]; rfl)
    | (rw [barrycadePartialSum_def, prefixSum_three (by omega)]; rfl)

private lemma barrycadeFour_leftInverse :
    Function.LeftInverse barrycadeFourInvTab barrycadeFourValTab := by
  intro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

private lemma barrycadeFour_rightInverse :
    Function.RightInverse barrycadeFourInvTab barrycadeFourValTab := by
  intro z
  fin_cases z <;> rfl

/-- The height-`3`, order-`4` barrycade `exampleBarrycadeFour` is breakfree. -/
theorem isBreakfreeBarrycade_exampleBarrycadeFour :
    IsBreakfreeBarrycade exampleBarrycadeFour := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  rw [barrycadePartialSum_exampleBarrycadeFour, barrycadePartialSum_exampleBarrycadeFour] at heq
  exact barrycadeFour_leftInverse.injective (Fin.ext (by omega))

/-- The proper partial sums of `exampleBarrycadeFour` hit every integer `m` with `1 ≤ m ≤ 9`. -/
theorem exampleBarrycadeFour_partialSums_surj :
    ∀ m : ℕ, 1 ≤ m → m ≤ 9 → ∃ i j, barrycadePartialSum exampleBarrycadeFour i j = m := by
  intro m hm1 hm9
  let z : Fin 9 := ⟨m - 1, by omega⟩
  refine ⟨(barrycadeFourInvTab z).1, (barrycadeFourInvTab z).2, ?_⟩
  rw [barrycadePartialSum_exampleBarrycadeFour, barrycadeFour_rightInverse z]
  dsimp only [z]
  omega

/-- Existence of a breakfree barrycade of height `3` and order `4`. -/
theorem hasBreakfreeBarrycade_three_four : HasBreakfreeBarrycade 3 4 :=
  ⟨exampleBarrycadeFour, isBreakfreeBarrycade_exampleBarrycadeFour⟩

/-- Although breakfree, `exampleBarrycadeFour` is not balanced (row `0` has proper partial sums
`1, 4, 6`, missing the third section `{7, 8, 9}`). -/
theorem not_isBalancedBarrycade_exampleBarrycadeFour :
    ¬ IsBalancedBarrycade exampleBarrycadeFour := by
  rw [isBalancedBarrycade_iff_forall_mem (by omega)]
  intro hbal
  have hmem := hbal 0 2
  rw [barrycadePartialSum_exampleBarrycadeFour, mem_barrycadeSection_iff] at hmem
  have hv : (barrycadeFourValTab (0, 2)).1 + 1 = 6 := rfl
  have hj : (2 : Fin (4 - 1)).1 = 2 := rfl
  rw [hv, hj] at hmem
  omega

/-- Breakfree corral permutations of height `3` and order `6`: `(5, 1, 3, 6, 2, 4)`,
`(2, 4, 5, 1, 3, 6)`, and `(6, 2, 4, 5, 1, 3)` (in 0-based `Fin 6` coordinates). -/
def exampleCorralSix : Fin 3 → Equiv.Perm (Fin 6) :=
  let p0 : Equiv.Perm (Fin 6) :=
    Equiv.mk
      (fun x ↦ match x.1 with | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 5 | 4 => 1 | _ => 3)
      (fun x ↦ match x.1 with | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 5 | 4 => 0 | _ => 3)
      (by decide) (by decide)
  let p1 : Equiv.Perm (Fin 6) :=
    Equiv.mk
      (fun x ↦ match x.1 with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 2 | _ => 5)
      (fun x ↦ match x.1 with | 0 => 3 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 2 | _ => 5)
      (by decide) (by decide)
  let p2 : Equiv.Perm (Fin 6) :=
    Equiv.mk
      (fun x ↦ match x.1 with | 0 => 5 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 0 | _ => 2)
      (fun x ↦ match x.1 with | 0 => 4 | 1 => 1 | 2 => 5 | 3 => 2 | 4 => 3 | _ => 0)
      (by decide) (by decide)
  fun i ↦ match i.1 with | 0 => p0 | 1 => p1 | _ => p2

/-- Shifts `![0, 1, 2]` for the height-`3`, order-`6` corral `exampleCorralSix`. -/
def exampleCorralSixShifts : Fin 3 → ℤ := ![0, 1, 2]

lemma exampleCorralSixShifts_def : exampleCorralSixShifts = ![0, 1, 2] := rfl

private def corralSixValTab : Fin 3 × Fin 6 → ZMod (barrycadeWidth 6) := fun p ↦
  match p.1.1, p.2.1 with
  | 0, 0 => 5 | 0, 1 => 6 | 0, 2 => 9 | 0, 3 => 15 | 0, 4 => 17 | 0, 5 => 0
  | 1, 0 => 3 | 1, 1 => 7 | 1, 2 => 12 | 1, 3 => 13 | 1, 4 => 16 | 1, 5 => 1
  | 2, 0 => 8 | 2, 1 => 10 | 2, 2 => 14 | 2, 3 => 19 | 2, 4 => 20 | _, _ => 2

private def corralSixInvTab : ZMod (barrycadeWidth 6) → Fin 3 × Fin 6 := fun z ↦
  match z.val with
  | 0 => (0, 5) | 1 => (1, 5) | 2 => (2, 5) | 3 => (1, 0) | 4 => (0, 0)
  | 5 => (0, 0) | 6 => (0, 1) | 7 => (1, 1) | 8 => (2, 0) | 9 => (0, 2)
  | 10 => (2, 1) | 11 => (0, 0) | 12 => (1, 2) | 13 => (1, 3) | 14 => (2, 2)
  | 15 => (0, 3) | 16 => (1, 4) | 17 => (0, 4) | 18 => (0, 0) | 19 => (2, 3)
  | _ => (2, 4)

private lemma corralPartialSum_exampleCorralSix (i : Fin 3) (j : Fin 6) :
    corralPartialSum exampleCorralSix exampleCorralSixShifts i j = corralSixValTab (i, j) := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [corralPartialSum_def, exampleCorralSix, exampleCorralSixShifts,
      corralSixValTab] <;>
    first
    | (rw [prefixSum_one (by omega)]; decide)
    | (rw [prefixSum_two (by omega)]; decide)
    | (rw [prefixSum_three (by omega)]; decide)
    | (rw [prefixSum_four (by omega)]; decide)
    | (rw [prefixSum_five (by omega)]; decide)
    | (rw [prefixSum_six (by omega)]; decide)

private lemma corralSix_leftInverse :
    Function.LeftInverse corralSixInvTab corralSixValTab := by
  intro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

private lemma corralSixValTab_ne :
    ∀ p : Fin 3 × Fin 6,
      corralSixValTab p ≠ 4 ∧ corralSixValTab p ≠ 11 ∧ corralSixValTab p ≠ 18 := by
  decide

private lemma corralSix_rightInverse_of_ne :
    ∀ x : ZMod (barrycadeWidth 6),
      x ≠ 4 → x ≠ 11 → x ≠ 18 → corralSixValTab (corralSixInvTab x) = x := by
  decide

/-- The height-`3`, order-`6` corral `(exampleCorralSix, exampleCorralSixShifts)` is breakfree. -/
theorem isBreakfreeCorral_exampleCorralSix :
    IsBreakfreeCorral exampleCorralSix exampleCorralSixShifts := by
  intro p₁ p₂ heq
  dsimp only at heq
  rw [corralPartialSum_exampleCorralSix, corralPartialSum_exampleCorralSix] at heq
  exact corralSix_leftInverse.injective heq

/-- The cyclic partial sums of `(exampleCorralSix, exampleCorralSixShifts)` cover every element
of `ZMod (barrycadeWidth 6)` except `4`, `11`, and `18`. -/
theorem exampleCorralSix_partialSums_range :
    ∀ x : ZMod (barrycadeWidth 6),
      (∃ i j, corralPartialSum exampleCorralSix exampleCorralSixShifts i j = x) ↔
        x ≠ 4 ∧ x ≠ 11 ∧ x ≠ 18 := by
  intro x
  constructor
  · rintro ⟨i, j, rfl⟩
    rw [corralPartialSum_exampleCorralSix]
    exact corralSixValTab_ne (i, j)
  · rintro ⟨hx4, hx11, hx18⟩
    refine ⟨(corralSixInvTab x).1, (corralSixInvTab x).2, ?_⟩
    rw [corralPartialSum_exampleCorralSix]
    exact corralSix_rightInverse_of_ne x hx4 hx11 hx18

/-- Existence of a breakfree corral of height `3` and order `6`. -/
theorem hasBreakfreeCorral_three_six : HasBreakfreeCorral 3 6 :=
  ⟨exampleCorralSix, exampleCorralSixShifts, isBreakfreeCorral_exampleCorralSix⟩

end ConcreteExamples

/-! ### 2. Concrete Construction Witnesses -/

section ConstructionWitnesses

/-- The `8`-mono fence of height `7` is breakfree. -/
theorem isBreakfree_monoFence_seven_eight : (BrickFence.monoFence 7 8).IsBreakfree :=
  BrickFence.isBreakfree_monoFence (by omega)

/-- The `8`-mono fence of height `7` is skewed. -/
theorem isSkewed_monoFence_seven_eight : (BrickFence.monoFence 7 8).IsSkewed :=
  BrickFence.isSkewed_monoFence 7 8

/-- Explicit brick widths in the four rows of `corralOrderFence 4` (order `8`, height `4`). -/
theorem corralOrderFence_four_bricks :
    (corralOrderFence 4).bricks 0 = [8, 4, 1, 7, 3, 5, 6, 2] ∧
    (corralOrderFence 4).bricks 1 = [6, 2, 8, 4, 1, 7, 3, 5] ∧
    (corralOrderFence 4).bricks 2 = [3, 5, 6, 2, 8, 4, 1, 7] ∧
    (corralOrderFence 4).bricks 3 = [1, 7, 3, 5, 6, 2, 8, 4] := by
  decide

/-- `corralOrderFence 4` is breakfree. -/
theorem isBreakfree_corralOrderFence_four : (corralOrderFence 4).IsBreakfree :=
  isBreakfree_corralOrderFence 4

/-- `corralOrderFence 4` is a proper brick fence of order `8`. -/
theorem isProperFence_corralOrderFence_four : (corralOrderFence 4).IsProperFence 8 :=
  isProperFence_corralOrderFence 4

/-- Explicit brick widths in the three rows of `barrycadeFinalFence 3 9` (order `9`,
height `3`). -/
theorem barrycadeFinalFence_three_nine_bricks :
    (barrycadeFinalFence 3 9).bricks 0 = [8, 1, 3, 2, 7, 4, 5, 6, 9] ∧
    (barrycadeFinalFence 3 9).bricks 1 = [1, 4, 5, 9, 3, 2, 7, 6, 8] ∧
    (barrycadeFinalFence 3 9).bricks 2 = [2, 9, 4, 5, 8, 1, 3, 6, 7] := by
  decide

/-- `barrycadeFinalFence 3 9` is a proper brick fence of order `9`. -/
theorem isProperFence_barrycadeFinalFence_three_nine :
    (barrycadeFinalFence 3 9).IsProperFence 9 :=
  isProperFence_barrycadeFinalFence (by omega : 2 ≤ 3) (by omega : 2 * 3 + 3 ≤ 9)

end ConstructionWitnesses

/-! ### 3. Simulated Annealing Objectives and Moves -/

section SimulatedAnnealing

/-- Fixed row shifts `i ↦ i.1` (1-based `τ_i = i - 1`) used throughout simulated annealing
for corrals. -/
def saCorralShifts (h : ℕ) (i : Fin h) : ℤ := (i.1 : ℤ)

lemma saCorralShifts_def (h : ℕ) : saCorralShifts h = fun i : Fin h ↦ (i.1 : ℤ) := rfl

@[simp, grind =]
lemma saCorralShifts_apply (h : ℕ) (i : Fin h) : saCorralShifts h i = (i.1 : ℤ) := rfl

private lemma prod_idx_inj {a b : ℕ} :
    Function.Injective (fun p : Fin a × Fin b ↦ p.1.1 * b + p.2.1) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only at heq
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : i₁.1 * b + j₁.1 < (i₁.1 + 1) * b := by
        rw [add_mul, one_mul]
        exact Nat.add_lt_add_left j₁.isLt _
      have h2 : (i₁.1 + 1) * b ≤ i₂.1 * b := Nat.mul_le_mul_right b hlt
      omega
    · have h1 : i₂.1 * b + j₂.1 < (i₂.1 + 1) * b := by
        rw [add_mul, one_mul]
        exact Nat.add_lt_add_left j₂.isLt _
      have h2 : (i₂.1 + 1) * b ≤ i₁.1 * b := Nat.mul_le_mul_right b hlt
      omega
  have hj : j₁.1 = j₂.1 := by rw [hi] at heq; omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private lemma card_filter_eq_one_iff {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = 1 ↔ ∃! x : α, P x := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, fun y hy ↦ ?_⟩
    · have hmem : a ∈ Finset.univ.filter P := ha ▸ Finset.mem_singleton_self a
      exact (Finset.mem_filter.mp hmem).2
    · have hmem : y ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [ha, Finset.mem_singleton] at hmem
      exact hmem
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ ha⟩

/-- Number of unordered pairs of distinct proper partial-sum positions `(i₁, j₁)` and `(i₂, j₂)`
with equal proper partial sums in `ρ`. -/
def barrycadeCollisions {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun x : (Fin h × Fin (n - 1)) × (Fin h × Fin (n - 1)) ↦
    x.1.1.1 * (n - 1) + x.1.2.1 < x.2.1.1 * (n - 1) + x.2.2.1 ∧
      barrycadePartialSum ρ x.1.1 x.1.2 = barrycadePartialSum ρ x.2.1 x.2.2).card

lemma barrycadeCollisions_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    barrycadeCollisions ρ =
      (Finset.univ.filter fun x : (Fin h × Fin (n - 1)) × (Fin h × Fin (n - 1)) ↦
        x.1.1.1 * (n - 1) + x.1.2.1 < x.2.1.1 * (n - 1) + x.2.2.1 ∧
          barrycadePartialSum ρ x.1.1 x.1.2 = barrycadePartialSum ρ x.2.1 x.2.2).card := rfl

/-- A barrycade has zero collisions if and only if it is breakfree. -/
@[simp, grind =]
theorem barrycadeCollisions_eq_zero_iff {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    barrycadeCollisions ρ = 0 ↔ IsBreakfreeBarrycade ρ := by
  rw [barrycadeCollisions_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hzero p₁ p₂ heq
    by_contra hne
    have hidx : p₁.1.1 * (n - 1) + p₁.2.1 ≠ p₂.1.1 * (n - 1) + p₂.2.1 :=
      fun heq' ↦ hne (prod_idx_inj heq')
    rcases lt_or_gt_of_ne hidx with hlt | hlt
    · exact hzero (Finset.mem_univ (p₁, p₂)) ⟨hlt, heq⟩
    · exact hzero (Finset.mem_univ (p₂, p₁)) ⟨hlt, heq.symm⟩
  · intro hbf ⟨p₁, p₂⟩ _ ⟨hlt, heq⟩
    have hp : p₁ = p₂ := hbf heq
    subst hp
    exact Nat.lt_irrefl _ hlt

/-- Number of unordered pairs of distinct cyclic partial-sum positions `(i₁, j₁)` and `(i₂, j₂)`
with equal cyclic partial sums in `(ρ, τ)`. -/
def corralCollisions {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) : ℕ :=
  (Finset.univ.filter fun x : (Fin h × Fin n) × (Fin h × Fin n) ↦
    x.1.1.1 * n + x.1.2.1 < x.2.1.1 * n + x.2.2.1 ∧
      corralPartialSum ρ τ x.1.1 x.1.2 = corralPartialSum ρ τ x.2.1 x.2.2).card

lemma corralCollisions_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) :
    corralCollisions ρ τ =
      (Finset.univ.filter fun x : (Fin h × Fin n) × (Fin h × Fin n) ↦
        x.1.1.1 * n + x.1.2.1 < x.2.1.1 * n + x.2.2.1 ∧
          corralPartialSum ρ τ x.1.1 x.1.2 = corralPartialSum ρ τ x.2.1 x.2.2).card := rfl

/-- A corral has zero collisions if and only if it is breakfree. -/
@[simp, grind =]
theorem corralCollisions_eq_zero_iff {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (τ : Fin h → ℤ) :
    corralCollisions ρ τ = 0 ↔ IsBreakfreeCorral ρ τ := by
  rw [corralCollisions_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hzero p₁ p₂ heq
    by_contra hne
    have hidx : p₁.1.1 * n + p₁.2.1 ≠ p₂.1.1 * n + p₂.2.1 :=
      fun heq' ↦ hne (prod_idx_inj heq')
    rcases lt_or_gt_of_ne hidx with hlt | hlt
    · exact hzero (Finset.mem_univ (p₁, p₂)) ⟨hlt, heq⟩
    · exact hzero (Finset.mem_univ (p₂, p₁)) ⟨hlt, heq.symm⟩
  · intro hbf ⟨p₁, p₂⟩ _ ⟨hlt, heq⟩
    have hp : p₁ = p₂ := hbf heq
    subst hp
    exact Nat.lt_irrefl _ hlt

/-- Number of pairs `(i, j) : Fin h × Fin (n - 1)` for which row `i` fails to place a unique
proper partial sum inside `barrycadeSection h j.1`. -/
def barrycadeBalanceDeficit {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin h × Fin (n - 1) ↦
    (Finset.univ.filter fun k : Fin (n - 1) ↦
      p.2.1 * h + 1 ≤ barrycadePartialSum ρ p.1 k ∧
        barrycadePartialSum ρ p.1 k ≤ (p.2.1 + 1) * h).card ≠ 1).card

lemma barrycadeBalanceDeficit_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    barrycadeBalanceDeficit ρ =
      (Finset.univ.filter fun p : Fin h × Fin (n - 1) ↦
        (Finset.univ.filter fun k : Fin (n - 1) ↦
          p.2.1 * h + 1 ≤ barrycadePartialSum ρ p.1 k ∧
            barrycadePartialSum ρ p.1 k ≤ (p.2.1 + 1) * h).card ≠ 1).card := rfl

/-- The barrycade balance deficit vanishes if and only if the barrycade is balanced. -/
@[simp, grind =]
theorem barrycadeBalanceDeficit_eq_zero_iff {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    barrycadeBalanceDeficit ρ = 0 ↔ IsBalancedBarrycade ρ := by
  rw [barrycadeBalanceDeficit_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    isBalancedBarrycade_iff]
  simp only [Finset.mem_univ, not_not, forall_true_left, Prod.forall, isBalancedPerm_iff,
    ← barrycadePartialSum_def]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have huniq := (card_filter_eq_one_iff _).mp (h i j)
    simpa only [mem_barrycadeSection_iff] using huniq
  · exact (card_filter_eq_one_iff _).mpr (by simpa only [mem_barrycadeSection_iff] using h i j)

/-- The combined collision-and-balance barrycade objective vanishes if and only if `ρ` is a
balanced breakfree barrycade. -/
theorem barrycadeBalancedObjective_eq_zero_iff {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    barrycadeCollisions ρ + barrycadeBalanceDeficit ρ = 0 ↔
      IsBreakfreeBarrycade ρ ∧ IsBalancedBarrycade ρ := by
  rw [Nat.add_eq_zero_iff, barrycadeCollisions_eq_zero_iff, barrycadeBalanceDeficit_eq_zero_iff]

/-- Number of pairs `(i, k) : Fin h × Fin (2 * h - 1)` for which row `i` fails to place a unique
cyclic partial sum inside the zero-anchored cyclic block `corralBlock h (2 * h - 1) 0 k`. -/
def corralBalanceDeficit {h : ℕ} (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1)))
    (τ : Fin h → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin h × Fin (2 * h - 1) ↦
    (Finset.univ.filter fun j : Fin (2 * h - 1) ↦
      (corralPartialSum ρ τ p.1 j).val / h = p.2.1).card ≠ 1).card

lemma corralBalanceDeficit_def {h : ℕ} (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1)))
    (τ : Fin h → ℤ) :
    corralBalanceDeficit ρ τ =
      (Finset.univ.filter fun p : Fin h × Fin (2 * h - 1) ↦
        (Finset.univ.filter fun j : Fin (2 * h - 1) ↦
          (corralPartialSum ρ τ p.1 j).val / h = p.2.1).card ≠ 1).card := rfl

/-- The corral balance deficit vanishes if and only if `(ρ, τ)` is well-dispersed at anchor `0`. -/
@[simp, grind =]
theorem corralBalanceDeficit_eq_zero_iff {h : ℕ} (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1)))
    (τ : Fin h → ℤ) :
    corralBalanceDeficit ρ τ = 0 ↔ IsWellDispersedCorralAt 0 ρ τ := by
  rw [corralBalanceDeficit_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    isWellDispersedCorralAt_iff]
  simp only [Finset.mem_univ, not_not, forall_true_left, Prod.forall]
  refine ⟨fun h i k ↦ ?_, fun h i k ↦ ?_⟩
  · have huniq := (card_filter_eq_one_iff _).mp (h i k)
    simpa only [mem_corralBlock_iff, sub_zero] using huniq
  · exact (card_filter_eq_one_iff _).mpr (by simpa only [mem_corralBlock_iff, sub_zero] using h i k)

/-- The combined collision-and-balance corral objective vanishes if and only if `(ρ, τ)` is a
breakfree corral well-dispersed at anchor `0`. -/
theorem corralBalancedObjective_eq_zero_iff {h : ℕ}
    (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1))) (τ : Fin h → ℤ) :
    corralCollisions ρ τ + corralBalanceDeficit ρ τ = 0 ↔
      IsBreakfreeCorral ρ τ ∧ IsWellDispersedCorralAt 0 ρ τ := by
  rw [Nat.add_eq_zero_iff, corralCollisions_eq_zero_iff, corralBalanceDeficit_eq_zero_iff]

/-- At height `h = 3` and optimal order `5`, the balanced corral objective is strictly positive
for every state `(ρ, τ)`, reflecting the nonexistence of a balanced breakfree corral of height
`3`. -/
theorem corralBalancedObjective_three_pos (ρ : Fin 3 → Equiv.Perm (Fin 5)) (τ : Fin 3 → ℤ) :
    0 < corralCollisions ρ τ + corralBalanceDeficit ρ τ := by
  by_contra hle
  have hzero : corralCollisions ρ τ + corralBalanceDeficit ρ τ = 0 := by omega
  obtain ⟨hbf, h0⟩ := (corralBalancedObjective_eq_zero_iff ρ τ).mp hzero
  exact not_hasBalancedBreakfreeCorral_three
    ((hasBalancedBreakfreeCorral_iff_zero_offset 3).mpr ⟨ρ, τ, hbf, h0⟩)

/-- Simulated annealing move exchanging the bricks at positions `a` and `b` within row `i`. -/
def swapBrickMove {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (a b : Fin n) : Fin h → Equiv.Perm (Fin n) :=
  Function.update ρ i (ρ i * Equiv.swap a b)

lemma swapBrickMove_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (a b : Fin n) :
    swapBrickMove ρ i a b = Function.update ρ i (ρ i * Equiv.swap a b) := rfl

@[simp, grind =]
lemma swapBrickMove_apply_self {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (a b : Fin n) :
    swapBrickMove ρ i a b i = ρ i * Equiv.swap a b := by
  rw [swapBrickMove_def, Function.update_self]

@[simp, grind =]
lemma swapBrickMove_apply_ne {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (a b : Fin n) {i' : Fin h} (hii' : i' ≠ i) :
    swapBrickMove ρ i a b i' = ρ i' := by
  rw [swapBrickMove_def, Function.update_of_ne hii']

/-- Swapping the same two brick positions in row `i` twice restores the state. -/
theorem swapBrickMove_involutive {h n : ℕ} (i : Fin h) (a b : Fin n) :
    Function.Involutive (fun ρ : Fin h → Equiv.Perm (Fin n) ↦ swapBrickMove ρ i a b) := by
  intro ρ
  funext r
  by_cases hr : r = i
  · subst hr
    simp [mul_assoc]
  · simp [hr]

/-- Swapping two brick positions in row `i` defines a bijection on simulated annealing states. -/
theorem swapBrickMove_bijective {h n : ℕ} (i : Fin h) (a b : Fin n) :
    Function.Bijective (fun ρ : Fin h → Equiv.Perm (Fin n) ↦ swapBrickMove ρ i a b) :=
  (swapBrickMove_involutive i a b).bijective

/-- Permutation of `Fin n` reversing the contiguous index segment `[l, r]` when `l ≤ r < n` and
fixing all other indices. -/
def reverseSegmentEquiv (n l r : ℕ) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun k ↦
    if h : l ≤ r ∧ r < n ∧ l ≤ k.1 ∧ k.1 ≤ r then ⟨l + r - k.1, by omega⟩ else k
  have hf : ∀ k, f (f k) = k := by
    intro k
    dsimp only [f]
    split_ifs with h₁ h₂
    · exact Fin.ext (by dsimp only; omega)
    · exfalso
      dsimp only at h₂
      exact h₂ ⟨h₁.1, h₁.2.1, by omega, by omega⟩
    · rfl
  ⟨f, f, fun k ↦ hf k, fun k ↦ hf k⟩

/-- Reversing the same segment `[l, r]` twice is the identity permutation. -/
theorem reverseSegmentEquiv_involutive (n l r : ℕ) :
    Function.Involutive (reverseSegmentEquiv n l r) :=
  fun k ↦ (reverseSegmentEquiv n l r).left_inv k

/-- Within a valid segment `l ≤ r < n`, `reverseSegmentEquiv` maps `k ∈ [l, r]` to
`l + r - k`. -/
theorem reverseSegmentEquiv_apply_mem {n l r : ℕ} (hlr : l ≤ r) (hrn : r < n) {k : Fin n}
    (hk : k.1 ∈ Set.Icc l r) :
    reverseSegmentEquiv n l r k = ⟨l + r - k.1, by have := hk.1; have := hk.2; omega⟩ := by
  dsimp only [reverseSegmentEquiv]
  rw [Equiv.coe_fn_mk]
  split_ifs with h
  · rfl
  · exact absurd ⟨hlr, hrn, hk.1, hk.2⟩ h

/-- Any index `k` outside `[l, r]` is fixed by `reverseSegmentEquiv n l r`. -/
theorem reverseSegmentEquiv_apply_notMem {n l r : ℕ} {k : Fin n} (hk : k.1 ∉ Set.Icc l r) :
    reverseSegmentEquiv n l r k = k := by
  dsimp only [reverseSegmentEquiv]
  rw [Equiv.coe_fn_mk]
  split_ifs with h
  · exact absurd ⟨h.2.2.1, h.2.2.2⟩ hk
  · rfl

private lemma reverseSegmentEquiv_mul_self (n l r : ℕ) :
    reverseSegmentEquiv n l r * reverseSegmentEquiv n l r = 1 :=
  Equiv.ext fun k ↦ reverseSegmentEquiv_involutive n l r k

/-- Simulated annealing move reversing the contiguous brick segment `[l, r]` of row `i`'s
permutation (when `l ≤ r < n`, and acting trivially otherwise). -/
def reverseSegmentMove {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (l r : ℕ) : Fin h → Equiv.Perm (Fin n) :=
  Function.update ρ i (ρ i * reverseSegmentEquiv n l r)

lemma reverseSegmentMove_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (l r : ℕ) :
    reverseSegmentMove ρ i l r = Function.update ρ i (ρ i * reverseSegmentEquiv n l r) := rfl

@[simp, grind =]
lemma reverseSegmentMove_apply_self {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (l r : ℕ) :
    reverseSegmentMove ρ i l r i = ρ i * reverseSegmentEquiv n l r := by
  rw [reverseSegmentMove_def, Function.update_self]

@[simp, grind =]
lemma reverseSegmentMove_apply_ne {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (i : Fin h)
    (l r : ℕ) {i' : Fin h} (hii' : i' ≠ i) :
    reverseSegmentMove ρ i l r i' = ρ i' := by
  rw [reverseSegmentMove_def, Function.update_of_ne hii']

/-- Reversing the same segment `[l, r]` in row `i` twice restores the state. -/
theorem reverseSegmentMove_involutive {h n : ℕ} (i : Fin h) (l r : ℕ) :
    Function.Involutive (fun ρ : Fin h → Equiv.Perm (Fin n) ↦ reverseSegmentMove ρ i l r) := by
  intro ρ
  funext r'
  by_cases hr : r' = i
  · subst hr
    simp [mul_assoc, reverseSegmentEquiv_mul_self]
  · simp [hr]

/-- Reversing a segment in row `i` defines a bijection on simulated annealing states. -/
theorem reverseSegmentMove_bijective {h n : ℕ} (i : Fin h) (l r : ℕ) :
    Function.Bijective (fun ρ : Fin h → Equiv.Perm (Fin n) ↦ reverseSegmentMove ρ i l r) :=
  (reverseSegmentMove_involutive i l r).bijective

/-- Positive benchmark showing `barrycadeCollisions` vanishes on `exampleBarrycadeFour`. -/
theorem barrycadeCollisions_exampleBarrycadeFour :
    barrycadeCollisions exampleBarrycadeFour = 0 :=
  (barrycadeCollisions_eq_zero_iff exampleBarrycadeFour).mpr
    isBreakfreeBarrycade_exampleBarrycadeFour

/-- Negative benchmark showing `barrycadeBalanceDeficit` is strictly positive on the unbalanced
barrycade `exampleBarrycadeFour`. -/
theorem barrycadeBalanceDeficit_exampleBarrycadeFour_pos :
    0 < barrycadeBalanceDeficit exampleBarrycadeFour := by
  by_contra hle
  have hzero : barrycadeBalanceDeficit exampleBarrycadeFour = 0 := by omega
  exact not_isBalancedBarrycade_exampleBarrycadeFour
    ((barrycadeBalanceDeficit_eq_zero_iff exampleBarrycadeFour).mp hzero)

/-- Positive benchmark showing `corralCollisions` vanishes on `exampleCorralSix`. -/
theorem corralCollisions_exampleCorralSix :
    corralCollisions exampleCorralSix exampleCorralSixShifts = 0 :=
  (corralCollisions_eq_zero_iff exampleCorralSix exampleCorralSixShifts).mpr
    isBreakfreeCorral_exampleCorralSix

end SimulatedAnnealing

/-! ### 4. Final Remarks Summary -/

section FinalRemarks

/-- For every positive integer `h`, there exists a breakfree corral of height `h` and order
`2 * h`. -/
theorem hasBreakfreeCorral_two_mul {h : ℕ} (hh : 1 ≤ h) : HasBreakfreeCorral h (2 * h) :=
  thm_corral hh le_rfl

/-- For every positive integer `h`, there exists a breakfree barrycade of height `h` and order
`2 * h + 3`. -/
theorem hasBreakfreeBarrycade_two_mul_add_three {h : ℕ} (hh : 1 ≤ h) :
    HasBreakfreeBarrycade h (2 * h + 3) :=
  thm_barrycade hh le_rfl

/-- Breakfree corrals of conjectured optimal order `2 * h - 1` exist for all `1 ≤ h ≤ 3`. -/
theorem hasBreakfreeCorral_optimal_le_three {h : ℕ} (hh : 1 ≤ h) (hh3 : h ≤ 3) :
    HasBreakfreeCorral h (2 * h - 1) := by
  interval_cases h
  · exact hasBreakfreeCorral_one 1
  · exact hasBreakfreeCorral_two_three
  · exact hasBreakfreeCorral_three_five

/-- Breakfree barrycades of conjectured optimal order `2 * h - 2` exist for `h = 2` and
`h = 3`. -/
theorem hasBreakfreeBarrycade_optimal_le_three {h : ℕ} (hh : 2 ≤ h) (hh3 : h ≤ 3) :
    HasBreakfreeBarrycade h (2 * h - 2) := by
  interval_cases h
  · exact hasBreakfreeBarrycade_two_two
  · exact hasBreakfreeBarrycade_three_four

end FinalRemarks

end Papers.arxiv_2609_24373
