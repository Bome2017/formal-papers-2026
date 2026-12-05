module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Thiago A. de Queiroz,
   Rafael C. S. Schouery, "Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A
   new state-of-the-art solver", arXiv:2604.05232, https://arxiv.org/abs/2604.05232. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Knapsack Problem Definitions and Core DP Structures

Core mathematical definitions and semantic API for the formalization of
*Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art
solver* (`arXiv:2604.05232`, `main.tex`).

## Main definitions

* `Papers.arxiv_2604_05232.BKPInstance`: an instance of the Bounded Knapsack Problem (BKP)
  with `n` items, integer profits, positive integer weights, availabilities, and capacity.
* `Papers.arxiv_2604_05232.BKPInstance.IsFeasible`, `IsImproved`, `IsFracFeasible`: integer
  feasibility, improving-solution predicate, and fractional LP relaxation (FBKP) feasibility.
* `Papers.arxiv_2604_05232.BKPInstance.IsBreakItem`, `breakWeight`, `breakProfit`,
  `modProfit`, `modWeight`: break item, break solution, and signed left/right item shifts.
* `Papers.arxiv_2604_05232.BKPInstance.ValidUnfixed`, `weakUpperBound`, `singleCopyLoss`:
  unfixed availability vectors and the Dembo–Hammer weak upper bound `WB(i, e)`.
* `Papers.arxiv_2604_05232.DPState`, `stateLPBoundOpt`, `PruningSpec`, `isEliminated`,
  `isNewState`, `dpExtend`: core-based DP states, dominance, state-based LP bound `B(s)`,
  and non-dominated unpruned state-set extension.
-/

public section

namespace Papers.arxiv_2604_05232

/-- An instance of the Bounded Knapsack Problem (BKP) with `n` items (`main.tex:83,218-224`).
Each item `i : Fin n` has profit `profit i`, positive weight `weight i`, and availability
`avail i`, with knapsack capacity `capacity`. -/
@[ext]
structure BKPInstance (n : ℕ) where
  /-- Item profits `p_i`. -/
  profit : Fin n → ℕ
  /-- Item weights `w_i`. -/
  weight : Fin n → ℕ
  /-- Item availabilities `d_i`. -/
  avail : Fin n → ℕ
  /-- Knapsack capacity `W`. -/
  capacity : ℕ
  /-- Every item has strictly positive weight (`w_i > 0`). -/
  weight_pos : ∀ i, 0 < weight i

namespace BKPInstance

variable {n : ℕ}

/-- Real efficiency `e_i = p_i / w_i` of item `i` (`main.tex:83,124`). -/
@[expose]
noncomputable def efficiency (inst : BKPInstance n) (i : Fin n) : ℝ :=
  (inst.profit i : ℝ) / (inst.weight i : ℝ)

/-- Ratio formula for item efficiency `e_i = p_i / w_i`. -/
theorem efficiency_eq_div (inst : BKPInstance n) (i : Fin n) :
    inst.efficiency i = (inst.profit i : ℝ) / (inst.weight i : ℝ) :=
  rfl

/-- Every item has strictly positive real weight. -/
theorem weight_pos_real (inst : BKPInstance n) (i : Fin n) : (0 : ℝ) < inst.weight i :=
  Nat.cast_pos.mpr (inst.weight_pos i)

/-- Every item has nonnegative efficiency `e_i ≥ 0`. -/
theorem efficiency_nonneg (inst : BKPInstance n) (i : Fin n) : 0 ≤ inst.efficiency i :=
  div_nonneg (Nat.cast_nonneg _) (le_of_lt (inst.weight_pos_real i))

/-- Clearing the denominator in `e_i * w_i = p_i`. -/
theorem efficiency_mul_weight (inst : BKPInstance n) (i : Fin n) :
    inst.efficiency i * (inst.weight i : ℝ) = (inst.profit i : ℝ) :=
  div_mul_cancel₀ _ (ne_of_gt (inst.weight_pos_real i))

/-- Clearing the denominator in `w_i * e_i = p_i`. -/
theorem weight_mul_efficiency (inst : BKPInstance n) (i : Fin n) :
    (inst.weight i : ℝ) * inst.efficiency i = (inst.profit i : ℝ) := by
  rw [mul_comm, inst.efficiency_mul_weight]

/-- Items are sorted in non-increasing order of efficiency (`main.tex:124`). -/
@[expose]
def IsSortedByEfficiency (inst : BKPInstance n) : Prop :=
  ∀ i j : Fin n, i ≤ j → inst.efficiency j ≤ inst.efficiency i

/-- Efficiency comparison is equivalent to the cross-multiplied inequality `p_j w_i ≤ p_i w_j`. -/
theorem efficiency_le_iff (inst : BKPInstance n) (i j : Fin n) :
    inst.efficiency j ≤ inst.efficiency i ↔
      (inst.profit j : ℝ) * (inst.weight i : ℝ) ≤ (inst.profit i : ℝ) * (inst.weight j : ℝ) :=
  div_le_div_iff₀ (inst.weight_pos_real j) (inst.weight_pos_real i)

/-- Total weight `∑_i w_i x_i` of an integer solution `x` (`main.tex:221`). -/
@[expose]
def totalWeight (inst : BKPInstance n) (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, inst.weight i * x i

/-- Sum formula for `totalWeight`. -/
theorem totalWeight_eq_sum (inst : BKPInstance n) (x : Fin n → ℕ) :
    inst.totalWeight x = ∑ i : Fin n, inst.weight i * x i :=
  rfl

/-- Total profit `∑_i p_i x_i` of an integer solution `x` (`main.tex:220`). -/
@[expose]
def totalProfit (inst : BKPInstance n) (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, inst.profit i * x i

/-- Sum formula for `totalProfit`. -/
theorem totalProfit_eq_sum (inst : BKPInstance n) (x : Fin n → ℕ) :
    inst.totalProfit x = ∑ i : Fin n, inst.profit i * x i :=
  rfl

/-- Feasibility of an integer solution `x : Fin n → ℕ` for the BKP (`main.tex:220-224`). -/
@[expose]
def IsFeasible (inst : BKPInstance n) (x : Fin n → ℕ) : Prop :=
  (∀ i, x i ≤ inst.avail i) ∧ inst.totalWeight x ≤ inst.capacity

/-- An integer solution `x` is an improved solution relative to incumbent value `z` if it is
feasible and has profit at least `z + 1` (`main.tex:233`). -/
@[expose]
def IsImproved (inst : BKPInstance n) (z : ℕ) (x : Fin n → ℕ) : Prop :=
  inst.IsFeasible x ∧ z + 1 ≤ inst.totalProfit x

/-- The zero vector is always feasible for any BKP instance. -/
theorem isFeasible_zero (inst : BKPInstance n) : inst.IsFeasible (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ Nat.zero_le _, ?_⟩
  simp [totalWeight]

/-- Total fractional weight `∑_i w_i x_i` of a real vector `x` (`main.tex:225`). -/
@[expose]
def fracWeight (inst : BKPInstance n) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (inst.weight i : ℝ) * x i

/-- Sum formula for `fracWeight`. -/
theorem fracWeight_eq_sum (inst : BKPInstance n) (x : Fin n → ℝ) :
    inst.fracWeight x = ∑ i : Fin n, (inst.weight i : ℝ) * x i :=
  rfl

/-- Total fractional profit `∑_i p_i x_i` of a real vector `x` (`main.tex:225`). -/
@[expose]
def fracProfit (inst : BKPInstance n) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (inst.profit i : ℝ) * x i

/-- Sum formula for `fracProfit`. -/
theorem fracProfit_eq_sum (inst : BKPInstance n) (x : Fin n → ℝ) :
    inst.fracProfit x = ∑ i : Fin n, (inst.profit i : ℝ) * x i :=
  rfl

/-- Feasibility of a real vector `x` for the Fractional Bounded Knapsack Problem (FBKP)
(`main.tex:225`). -/
@[expose]
def IsFracFeasible (inst : BKPInstance n) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ inst.avail i) ∧ inst.fracWeight x ≤ inst.capacity

/-- Fractional weight of a cast integer solution equals its cast integer total weight. -/
theorem fracWeight_natCast (inst : BKPInstance n) (x : Fin n → ℕ) :
    inst.fracWeight (fun i ↦ (x i : ℝ)) = (inst.totalWeight x : ℝ) := by
  unfold fracWeight totalWeight
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Nat.cast_add, Nat.cast_mul, ih]

/-- Fractional profit of a cast integer solution equals its cast integer total profit. -/
theorem fracProfit_natCast (inst : BKPInstance n) (x : Fin n → ℕ) :
    inst.fracProfit (fun i ↦ (x i : ℝ)) = (inst.totalProfit x : ℝ) := by
  unfold fracProfit totalProfit
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Nat.cast_add, Nat.cast_mul, ih]

/-- Every integer-feasible BKP solution is feasible for the FBKP relaxation. -/
theorem IsFeasible.toFracFeasible {inst : BKPInstance n} {x : Fin n → ℕ}
    (hx : inst.IsFeasible x) : inst.IsFracFeasible (fun i ↦ (x i : ℝ)) := by
  refine ⟨fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hx.1 i)⟩, ?_⟩
  rw [inst.fracWeight_natCast]
  exact Nat.cast_le.mpr hx.2

/-- Subset of left items `I_left = {i | i < b}` (`main.tex:127,308`). -/
@[expose]
def leftItems (b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (· < b)

/-- Filter formula for `leftItems`. -/
theorem leftItems_eq_filter (b : Fin n) : leftItems b = Finset.univ.filter (· < b) :=
  rfl

/-- Membership characterization for `leftItems`. -/
@[simp]
theorem mem_leftItems {b i : Fin n} : i ∈ leftItems b ↔ i < b := by
  simp [leftItems]

/-- Subset of residual items `I_res = {i | u_i > 0}` (`main.tex:308`). -/
@[expose]
def residualItems (u : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ 0 < u i)

/-- Filter formula for `residualItems`. -/
theorem residualItems_eq_filter (u : Fin n → ℕ) :
    residualItems u = Finset.univ.filter (fun i ↦ 0 < u i) :=
  rfl

/-- Membership characterization for `residualItems`. -/
@[simp]
theorem mem_residualItems {u : Fin n → ℕ} {i : Fin n} : i ∈ residualItems u ↔ 0 < u i := by
  simp [residualItems]

/-- Subset `I^1_left = {i < b | u_i = 1}` of left items with unfixed availability `1`
(`main.tex:318`). -/
@[expose]
def leftOneItems (b : Fin n) (u : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i < b ∧ u i = 1)

/-- Membership characterization for `leftOneItems`. -/
theorem mem_leftOneItems {b : Fin n} {u : Fin n → ℕ} {i : Fin n} :
    i ∈ leftOneItems b u ↔ i < b ∧ u i = 1 := by
  simp [leftOneItems]

/-- Weight `ŵ = ∑_{i < b} d_i w_i` of the break solution (`main.tex:125`). -/
@[expose]
def breakWeight (inst : BKPInstance n) (b : Fin n) : ℕ :=
  ∑ i ∈ leftItems b, inst.avail i * inst.weight i

/-- Sum formula for `breakWeight`. -/
theorem breakWeight_eq_sum (inst : BKPInstance n) (b : Fin n) :
    inst.breakWeight b = ∑ i ∈ leftItems b, inst.avail i * inst.weight i :=
  rfl

/-- Profit `p̂ = ∑_{i < b} d_i p_i` of the break solution (`main.tex:125`). -/
@[expose]
def breakProfit (inst : BKPInstance n) (b : Fin n) : ℕ :=
  ∑ i ∈ leftItems b, inst.avail i * inst.profit i

/-- Sum formula for `breakProfit`. -/
theorem breakProfit_eq_sum (inst : BKPInstance n) (b : Fin n) :
    inst.breakProfit b = ∑ i ∈ leftItems b, inst.avail i * inst.profit i :=
  rfl

/-- `b` is the break item when `∑_{i < b} d_i w_i ≤ W < ∑_{i ≤ b} d_i w_i` (`main.tex:125`). -/
@[expose]
def IsBreakItem (inst : BKPInstance n) (b : Fin n) : Prop :=
  inst.breakWeight b ≤ inst.capacity ∧
    inst.capacity < inst.breakWeight b + inst.avail b * inst.weight b

/-- Modified signed profit `p̄_i = -p_i` for `i < b` and `p_i` for `i ≥ b` (`main.tex:125`). -/
@[expose]
def modProfit (inst : BKPInstance n) (b i : Fin n) : ℤ :=
  if i < b then -(inst.profit i : ℤ) else (inst.profit i : ℤ)

/-- Modified signed weight `w̄_i = -w_i` for `i < b` and `w_i` for `i ≥ b` (`main.tex:125`). -/
@[expose]
def modWeight (inst : BKPInstance n) (b i : Fin n) : ℤ :=
  if i < b then -(inst.weight i : ℤ) else (inst.weight i : ℤ)

/-- `modProfit` on a left item `i < b`. -/
@[simp]
theorem modProfit_of_lt (inst : BKPInstance n) {b i : Fin n} (h : i < b) :
    inst.modProfit b i = -(inst.profit i : ℤ) := by
  simp [modProfit, h]

/-- `modProfit` on a right item `b ≤ i`. -/
@[simp]
theorem modProfit_of_ge (inst : BKPInstance n) {b i : Fin n} (h : b ≤ i) :
    inst.modProfit b i = (inst.profit i : ℤ) := by
  simp [modProfit, not_lt.mpr h]

/-- `modWeight` on a left item `i < b`. -/
@[simp]
theorem modWeight_of_lt (inst : BKPInstance n) {b i : Fin n} (h : i < b) :
    inst.modWeight b i = -(inst.weight i : ℤ) := by
  simp [modWeight, h]

/-- `modWeight` on a right item `b ≤ i`. -/
@[simp]
theorem modWeight_of_ge (inst : BKPInstance n) {b i : Fin n} (h : b ≤ i) :
    inst.modWeight b i = (inst.weight i : ℤ) := by
  simp [modWeight, not_lt.mpr h]

/-- Optimal fractional break solution `x^LP` from eq. (5) (`main.tex:226-231`). -/
@[expose]
noncomputable def lpBreakSol (inst : BKPInstance n) (b i : Fin n) : ℝ :=
  if i < b then (inst.avail i : ℝ)
  else if i = b then ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) / (inst.weight b : ℝ)
  else 0

/-- Value of `lpBreakSol` on a left item `i < b`. -/
@[simp]
theorem lpBreakSol_of_lt (inst : BKPInstance n) {b i : Fin n} (h : i < b) :
    inst.lpBreakSol b i = (inst.avail i : ℝ) := by
  simp [lpBreakSol, h]

/-- Value of `lpBreakSol` on the break item `b`. -/
@[simp]
theorem lpBreakSol_self (inst : BKPInstance n) (b : Fin n) :
    inst.lpBreakSol b b =
      ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) / (inst.weight b : ℝ) := by
  simp [lpBreakSol]

/-- Value of `lpBreakSol` on a strictly right item `b < i`. -/
@[simp]
theorem lpBreakSol_of_gt (inst : BKPInstance n) {b i : Fin n} (h : b < i) :
    inst.lpBreakSol b i = 0 := by
  have h1 : ¬ i < b := not_lt.mpr (le_of_lt h)
  have h2 : i ≠ b := ne_of_gt h
  simp [lpBreakSol, h1, h2]

/-- Optimal FBKP value `U = p̂ + (W - ŵ) * (p_b / w_b)` (`main.tex:226-231,939`). -/
@[expose]
noncomputable def lpOptValue (inst : BKPInstance n) (b : Fin n) : ℝ :=
  (inst.breakProfit b : ℝ) + ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) * inst.efficiency b

/-- Explicit formula for `lpOptValue`. -/
theorem lpOptValue_eq (inst : BKPInstance n) (b : Fin n) :
    inst.lpOptValue b =
      (inst.breakProfit b : ℝ) +
        ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) * inst.efficiency b :=
  rfl

/-- Validity of an unfixed availability vector `u` for incumbent value `z` (`main.tex:233`):
`u_i ≤ d_i`, every improved solution includes at least `d_i - u_i` copies of every left item
`i < b`, and at most `u_i` copies of every right item `i ≥ b`. -/
@[expose]
def ValidUnfixed (inst : BKPInstance n) (b : Fin n) (z : ℕ) (u : Fin n → ℕ) : Prop :=
  (∀ i, u i ≤ inst.avail i) ∧
    ∀ x, inst.IsImproved z x →
      (∀ i, i < b → inst.avail i - u i ≤ x i) ∧ (∀ i, b ≤ i → x i ≤ u i)

/-- The full availability vector `d` is always a valid unfixed availability vector. -/
theorem validUnfixed_avail (inst : BKPInstance n) (b : Fin n) (z : ℕ) :
    inst.ValidUnfixed b z inst.avail := by
  refine ⟨fun _ ↦ le_rfl, fun x hx ↦ ⟨fun i _ ↦ ?_, fun i _ ↦ hx.1.1 i⟩⟩
  simp

/-- Dembo–Hammer weak upper bound `WB(i, e)` (`main.tex:238`):
`p̂ + e p̄_i + (W - ŵ - e w̄_i) * (p_b / w_b)`. -/
@[expose]
noncomputable def weakUpperBound (inst : BKPInstance n) (b i : Fin n) (e : ℝ) : ℝ :=
  (inst.breakProfit b : ℝ) + e * (inst.modProfit b i : ℝ) +
    ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ) - e * (inst.modWeight b i : ℝ)) *
      inst.efficiency b

/-- Explicit formula for `weakUpperBound`. -/
theorem weakUpperBound_eq (inst : BKPInstance n) (b i : Fin n) (e : ℝ) :
    inst.weakUpperBound b i e =
      (inst.breakProfit b : ℝ) + e * (inst.modProfit b i : ℝ) +
        ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ) - e * (inst.modWeight b i : ℝ)) *
          inst.efficiency b :=
  rfl

/-- Single-copy loss `δ(i) = U - WB(i, 1)` (`main.tex:941`). -/
@[expose]
noncomputable def singleCopyLoss (inst : BKPInstance n) (b i : Fin n) : ℝ :=
  inst.lpOptValue b - inst.weakUpperBound b i 1

/-- Explicit formula for `singleCopyLoss` in terms of `modProfit`, `modWeight`, and `e_b`. -/
theorem singleCopyLoss_eq (inst : BKPInstance n) (b i : Fin n) :
    inst.singleCopyLoss b i =
      (inst.modWeight b i : ℝ) * inst.efficiency b - (inst.modProfit b i : ℝ) := by
  simp only [singleCopyLoss, lpOptValue, weakUpperBound]
  ring

/-- `WB(i, e)` decomposes linearly as `U - e * δ(i)`. -/
theorem weakUpperBound_eq_lpOptValue_sub (inst : BKPInstance n) (b i : Fin n) (e : ℝ) :
    inst.weakUpperBound b i e = inst.lpOptValue b - e * inst.singleCopyLoss b i := by
  rw [inst.singleCopyLoss_eq]
  simp only [weakUpperBound, lpOptValue]
  ring

/-- On a sorted instance, `δ(i) ≥ 0` for every item `i`. -/
theorem singleCopyLoss_nonneg {inst : BKPInstance n} (hsort : inst.IsSortedByEfficiency)
    (b i : Fin n) : 0 ≤ inst.singleCopyLoss b i := by
  rw [inst.singleCopyLoss_eq]
  by_cases hi : i < b
  · rw [inst.modWeight_of_lt hi, inst.modProfit_of_lt hi]
    push_cast
    have he : inst.efficiency b ≤ inst.efficiency i := hsort i b (le_of_lt hi)
    have hmul : (inst.weight i : ℝ) * inst.efficiency b ≤ (inst.profit i : ℝ) := by
      calc (inst.weight i : ℝ) * inst.efficiency b
          ≤ (inst.weight i : ℝ) * inst.efficiency i :=
            mul_le_mul_of_nonneg_left he (le_of_lt (inst.weight_pos_real i))
        _ = (inst.profit i : ℝ) := inst.weight_mul_efficiency i
    linarith
  · have hge : b ≤ i := not_lt.mp hi
    rw [inst.modWeight_of_ge hge, inst.modProfit_of_ge hge]
    push_cast
    have he : inst.efficiency i ≤ inst.efficiency b := hsort b i hge
    have hmul : (inst.profit i : ℝ) ≤ (inst.weight i : ℝ) * inst.efficiency b := by
      calc (inst.profit i : ℝ) = (inst.weight i : ℝ) * inst.efficiency i :=
            (inst.weight_mul_efficiency i).symm
        _ ≤ (inst.weight i : ℝ) * inst.efficiency b :=
            mul_le_mul_of_nonneg_left he (le_of_lt (inst.weight_pos_real i))
    linarith

/-- Standard 2x2 determinant `a₁ a₄ - a₂ a₃` used in the Pisinger/Dembo–Hammer reduction
formula (`main.tex:240-246`; corrects the `a₁ a₃ - a₂ a₄` typographical swap at `main.tex:240`). -/
@[expose]
def det2 (a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  a₁ * a₄ - a₂ * a₃

/-- Explicit formula for `det2`. -/
theorem det2_eq (a₁ a₂ a₃ a₄ : ℤ) : det2 a₁ a₂ a₃ a₄ = a₁ * a₄ - a₂ * a₃ :=
  rfl

/-- The literal expression `a₁ a₃ - a₂ a₄` printed at `main.tex:240` (used to exhibit the
formalization-note counterexample). -/
@[expose]
def paperDet2 (a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  a₁ * a₃ - a₂ * a₄

/-- Explicit formula for `paperDet2`. -/
theorem paperDet2_eq (a₁ a₂ a₃ a₄ : ℤ) : paperDet2 a₁ a₂ a₃ a₄ = a₁ * a₃ - a₂ * a₄ :=
  rfl

end BKPInstance

/-- A state `(s_p, s_w)` in the core-based dynamic programming algorithm (`main.tex:141`). -/
@[ext]
structure DPState where
  /-- Accumulated profit `s_p`. -/
  profit : ℤ
  /-- Accumulated weight `s_w`. -/
  weight : ℤ
  deriving DecidableEq

namespace DPState

/-- State `s'` dominates state `s` iff `s'_p ≥ s_p` and `s'_w ≤ s_w` (`main.tex:143`). -/
@[expose]
def dominates (s' s : DPState) : Prop :=
  s.profit ≤ s'.profit ∧ s'.weight ≤ s.weight

/-- Decidability of `DPState.dominates`. -/
instance instDecidableRelDominates : DecidableRel DPState.dominates := fun s' s ↦
  inferInstanceAs (Decidable (s.profit ≤ s'.profit ∧ s'.weight ≤ s.weight))

/-- Dominance is reflexive. -/
theorem dominates_refl (s : DPState) : s.dominates s :=
  ⟨le_rfl, le_rfl⟩

/-- Dominance is transitive. -/
theorem dominates_trans {a b c : DPState} (hab : a.dominates b) (hbc : b.dominates c) :
    a.dominates c :=
  ⟨le_trans hbc.1 hab.1, le_trans hab.2 hbc.2⟩

/-- Dominance is antisymmetric. -/
theorem dominates_antisymm {a b : DPState} (hab : a.dominates b) (hba : b.dominates a) :
    a = b := by
  ext
  · exact le_antisymm hba.1 hab.1
  · exact le_antisymm hab.2 hba.2

/-- Shifting a state by `(dp, dw)`. -/
@[expose]
def shift (s : DPState) (dp dw : ℤ) : DPState :=
  ⟨s.profit + dp, s.weight + dw⟩

/-- Profit of a shifted state. -/
@[simp]
theorem shift_profit (s : DPState) (dp dw : ℤ) : (s.shift dp dw).profit = s.profit + dp :=
  rfl

/-- Weight of a shifted state. -/
@[simp]
theorem shift_weight (s : DPState) (dp dw : ℤ) : (s.shift dp dw).weight = s.weight + dw :=
  rfl

/-- Shifting by `(0, 0)` is the identity. -/
@[simp]
theorem shift_zero (s : DPState) : s.shift 0 0 = s := by
  ext <;> simp

/-- Iterated shifts add componentwise. -/
theorem shift_shift (s : DPState) (dp₁ dw₁ dp₂ dw₂ : ℤ) :
    (s.shift dp₁ dw₁).shift dp₂ dw₂ = s.shift (dp₁ + dp₂) (dw₁ + dw₂) := by
  ext <;> simp [add_assoc]

/-- Shifting both states by the same vector preserves dominance. -/
theorem dominates_shift {a b : DPState} (h : a.dominates b) (dp dw : ℤ) :
    (a.shift dp dw).dominates (b.shift dp dw) :=
  ⟨Int.add_le_add_right h.1 dp, Int.add_le_add_right h.2 dw⟩

/-- Extending a state by `k` copies of item `i` (adding if `i ≥ b`, removing if `i < b`). -/
@[expose]
def addCopies {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (k : ℕ) (s : DPState) : DPState :=
  s.shift ((k : ℤ) * inst.modProfit b i) ((k : ℤ) * inst.modWeight b i)

/-- Profit of `addCopies`. -/
@[simp]
theorem addCopies_profit {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (k : ℕ) (s : DPState) :
    (s.addCopies inst b i k).profit = s.profit + (k : ℤ) * inst.modProfit b i :=
  rfl

/-- Weight of `addCopies`. -/
@[simp]
theorem addCopies_weight {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (k : ℕ) (s : DPState) :
    (s.addCopies inst b i k).weight = s.weight + (k : ℤ) * inst.modWeight b i :=
  rfl

/-- Adding `0` copies leaves the state unchanged. -/
@[simp]
theorem addCopies_zero {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (s : DPState) :
    s.addCopies inst b i 0 = s := by
  ext <;> simp

/-- Adding `k₁` copies then `k₂` copies equals adding `k₁ + k₂` copies. -/
theorem addCopies_add {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (k₁ k₂ : ℕ) (s : DPState) :
    (s.addCopies inst b i k₁).addCopies inst b i k₂ = s.addCopies inst b i (k₁ + k₂) := by
  ext <;> simp [add_mul, add_assoc]

/-- Adding `k` copies of an item preserves dominance. -/
theorem dominates_addCopies {n : ℕ} (inst : BKPInstance n) (b i : Fin n) (k : ℕ)
    {a c : DPState} (h : a.dominates c) :
    (a.addCopies inst b i k).dominates (c.addCopies inst b i k) :=
  DPState.dominates_shift h _ _

end DPState

/-- State-based LP upper bound `B(s)` with finite left/right bounding efficiencies `eL` and `eR`
(`main.tex:258-263`). -/
@[expose]
noncomputable def stateLPBound (W : ℕ) (eL eR : ℝ) (s : DPState) : ℝ :=
  if s.weight ≤ (W : ℤ) then
    (s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * eR
  else
    (s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * eL

/-- Concave piecewise-linear characterization of `stateLPBound` when `eR ≤ eL`:
`B(s) = min(s_p + (W - s_w) e_R, s_p + (W - s_w) e_L)`. -/
theorem stateLPBound_eq_min {W : ℕ} {eL eR : ℝ} (he : eR ≤ eL) (s : DPState) :
    stateLPBound W eL eR s =
      min ((s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * eR)
          ((s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * eL) := by
  unfold stateLPBound
  split_ifs with hw
  · have hw' : (s.weight : ℝ) ≤ (W : ℝ) := by exact_mod_cast hw
    have hdiff : 0 ≤ (W : ℝ) - (s.weight : ℝ) := sub_nonneg.mpr hw'
    have hmul : ((W : ℝ) - (s.weight : ℝ)) * eR ≤ ((W : ℝ) - (s.weight : ℝ)) * eL :=
      mul_le_mul_of_nonneg_left he hdiff
    exact (min_eq_left (by linarith)).symm
  · have hw' : (W : ℝ) < (s.weight : ℝ) := by exact_mod_cast (not_le.mp hw)
    have hdiff : (W : ℝ) - (s.weight : ℝ) ≤ 0 := le_of_lt (sub_neg.mpr hw')
    have hmul : ((W : ℝ) - (s.weight : ℝ)) * eL ≤ ((W : ℝ) - (s.weight : ℝ)) * eR :=
      mul_le_mul_of_nonpos_left he hdiff
    exact (min_eq_right (by linarith)).symm

/-- State-based LP upper bound `B(s) : WithBot ℝ` allowing `eL = none` when no left item
remains, in which case `s_w > W` yields `B(s) = -∞ = ⊥` (`main.tex:253,266`). -/
@[expose]
noncomputable def stateLPBoundOpt (W : ℕ) (eL : Option ℝ) (eR : ℝ) (s : DPState) : WithBot ℝ :=
  if s.weight ≤ (W : ℤ) then
    (((s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * eR : ℝ) : WithBot ℝ)
  else
    match eL with
    | some e => (((s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * e : ℝ) : WithBot ℝ)
    | none => ⊥

/-- When `eL = some e`, `stateLPBoundOpt` coincides with `stateLPBound`. -/
theorem stateLPBoundOpt_some (W : ℕ) (e eR : ℝ) (s : DPState) :
    stateLPBoundOpt W (some e) eR s = (stateLPBound W e eR s : WithBot ℝ) := by
  unfold stateLPBoundOpt stateLPBound
  split_ifs <;> rfl

/-- When `s.weight ≤ W`, `stateLPBoundOpt` uses the right efficiency `eR`. -/
theorem stateLPBoundOpt_of_le {W : ℕ} (eL : Option ℝ) (eR : ℝ) {s : DPState}
    (hw : s.weight ≤ (W : ℤ)) :
    stateLPBoundOpt W eL eR s =
      (((s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * eR : ℝ) : WithBot ℝ) := by
  unfold stateLPBoundOpt
  simp only [hw, ↓reduceIte]

/-- When `s.weight > W` and `eL = none`, `stateLPBoundOpt` equals `⊥ = -∞`. -/
theorem stateLPBoundOpt_none_of_gt {W : ℕ} (eR : ℝ) {s : DPState}
    (hw : (W : ℤ) < s.weight) :
    stateLPBoundOpt W none eR s = ⊥ := by
  unfold stateLPBoundOpt
  have hnot : ¬ s.weight ≤ (W : ℤ) := not_le.mpr hw
  simp only [hnot, ↓reduceIte]

/-- When `s.weight > W` and `eL = some e`, `stateLPBoundOpt` uses `e`. -/
theorem stateLPBoundOpt_some_of_gt {W : ℕ} (e eR : ℝ) {s : DPState}
    (hw : (W : ℤ) < s.weight) :
    stateLPBoundOpt W (some e) eR s =
      (((s.profit : ℝ) + ((W : ℝ) - (s.weight : ℝ)) * e : ℝ) : WithBot ℝ) := by
  unfold stateLPBoundOpt
  have hnot : ¬ s.weight ≤ (W : ℤ) := not_le.mpr hw
  simp only [hnot, ↓reduceIte]

/-- Monotonicity of `stateLPBoundOpt` under dominance when `0 ≤ eR` and `eR ≤ eL`. -/
theorem stateLPBoundOpt_mono_dominates {W : ℕ} {eL : Option ℝ} {eR : ℝ}
    (heR : 0 ≤ eR) (heLR : ∀ e, eL = some e → eR ≤ e)
    {a b : DPState} (hab : a.dominates b) :
    stateLPBoundOpt W eL eR b ≤ stateLPBoundOpt W eL eR a := by
  have hp : (b.profit : ℝ) ≤ (a.profit : ℝ) := by exact_mod_cast hab.1
  have hw : (a.weight : ℝ) ≤ (b.weight : ℝ) := by exact_mod_cast hab.2
  cases eL with
  | none =>
    unfold stateLPBoundOpt
    split_ifs with hbw haw
    · exact WithBot.coe_le_coe.mpr (by nlinarith)
    · exfalso; exact haw (le_trans hab.2 hbw)
    · exact bot_le
    · exact bot_le
  | some e =>
    rw [stateLPBoundOpt_some, stateLPBoundOpt_some, WithBot.coe_le_coe]
    have hle : eR ≤ e := heLR e rfl
    have he0 : 0 ≤ e := le_trans heR hle
    rw [stateLPBound_eq_min hle, stateLPBound_eq_min hle]
    exact min_le_min (by nlinarith) (by nlinarith)

/-- Tightening the bounding efficiencies (`eR' ≤ eR` and `eL ≤ eL'`, with `none` representing `+∞`)
only lowers `stateLPBoundOpt`. -/
theorem stateLPBoundOpt_mono_bounds {W : ℕ} {eL eL' : Option ℝ} {eR eR' : ℝ}
    (heR : eR' ≤ eR)
    (heL : ∀ e', eL' = some e' → ∃ e, eL = some e ∧ e ≤ e') (s : DPState) :
    stateLPBoundOpt W eL' eR' s ≤ stateLPBoundOpt W eL eR s := by
  unfold stateLPBoundOpt
  split_ifs with hw
  · have hw' : (s.weight : ℝ) ≤ (W : ℝ) := by exact_mod_cast hw
    have hdiff : 0 ≤ (W : ℝ) - (s.weight : ℝ) := sub_nonneg.mpr hw'
    have hmul : ((W : ℝ) - (s.weight : ℝ)) * eR' ≤ ((W : ℝ) - (s.weight : ℝ)) * eR :=
      mul_le_mul_of_nonneg_left heR hdiff
    exact WithBot.coe_le_coe.mpr (by linarith)
  · cases hL' : eL' with
    | none => exact bot_le
    | some e' =>
      rcases heL e' hL' with ⟨e, hL, hee'⟩
      rw [hL]
      have hw' : (W : ℝ) < (s.weight : ℝ) := by exact_mod_cast (not_le.mp hw)
      have hdiff : (W : ℝ) - (s.weight : ℝ) ≤ 0 := le_of_lt (sub_neg.mpr hw')
      have hmul : ((W : ℝ) - (s.weight : ℝ)) * e' ≤ ((W : ℝ) - (s.weight : ℝ)) * e :=
        mul_le_mul_of_nonpos_left hee' hdiff
      exact WithBot.coe_le_coe.mpr (by linarith)

/-- Concrete pruning specification at a DP iteration (`main.tex:149,258-266,295,391`). -/
@[ext]
structure PruningSpec where
  /-- Knapsack capacity `W`. -/
  capacity : ℕ
  /-- Upper limit `W_max` on maintained state weights (`main.tex:149,295`). -/
  maxWeight : ℕ
  /-- Current incumbent value `z` (`main.tex:266`). -/
  incumbent : ℕ
  /-- Next-left bounding efficiency `e_{nl}` (`none` if no left item remains). -/
  eL : Option ℝ
  /-- Next-right bounding efficiency `e_{nr}` (`0` if no right item remains). -/
  eR : ℝ
  /-- Right efficiency is nonnegative. -/
  eR_nonneg : 0 ≤ eR
  /-- Left efficiency is at least right efficiency when a left item exists. -/
  eR_le_eL : ∀ e, eL = some e → eR ≤ e

namespace PruningSpec

/-- A state is pruned if its weight is outside `[0, W_max]` or its state-based LP bound is
strictly below `z + 1` (`main.tex:149,266,295,391`). -/
@[expose]
def isPruned (spec : PruningSpec) (s : DPState) : Prop :=
  s.weight < 0 ∨ (spec.maxWeight : ℤ) < s.weight ∨
    stateLPBoundOpt spec.capacity spec.eL spec.eR s < ((spec.incumbent + 1 : ℕ) : WithBot ℝ)

/-- Characterization of `isPruned`. -/
theorem isPruned_iff (spec : PruningSpec) (s : DPState) :
    spec.isPruned s ↔
      s.weight < 0 ∨ (spec.maxWeight : ℤ) < s.weight ∨
        stateLPBoundOpt spec.capacity spec.eL spec.eR s < ((spec.incumbent + 1 : ℕ) : WithBot ℝ) :=
  Iff.rfl

/-- Characterization of `¬ isPruned`. -/
theorem not_isPruned_iff (spec : PruningSpec) (s : DPState) :
    ¬ spec.isPruned s ↔
      0 ≤ s.weight ∧ s.weight ≤ (spec.maxWeight : ℤ) ∧
        ((spec.incumbent + 1 : ℕ) : WithBot ℝ) ≤
          stateLPBoundOpt spec.capacity spec.eL spec.eR s := by
  unfold isPruned
  push Not
  rfl

/-- Pruning is downward-closed under dominance among nonnegative-weight states: if `a` dominates
`b`, `0 ≤ a.weight`, and `a` is pruned, then `b` is also pruned. -/
theorem isPruned_of_dominates {spec : PruningSpec} {a b : DPState}
    (hab : a.dominates b) (ha0 : 0 ≤ a.weight) (hpa : spec.isPruned a) : spec.isPruned b := by
  rcases hpa with hneg | hmax | hlp
  · exact absurd hneg (not_lt.mpr ha0)
  · exact Or.inr (Or.inl (lt_of_lt_of_le hmax hab.2))
  · exact Or.inr (Or.inr (lt_of_le_of_lt
      (stateLPBoundOpt_mono_dominates spec.eR_nonneg spec.eR_le_eL hab) hlp))

/-- One pruning specification `spec'` is tighter than `spec` if it has a smaller or equal weight
cap, larger or equal incumbent, smaller or equal `eR`, and larger or equal `eL`. -/
@[expose]
def Tighter (spec' spec : PruningSpec) : Prop :=
  spec'.capacity = spec.capacity ∧
  spec'.maxWeight ≤ spec.maxWeight ∧
  spec.incumbent ≤ spec'.incumbent ∧
  spec'.eR ≤ spec.eR ∧
  (∀ e', spec'.eL = some e' → ∃ e, spec.eL = some e ∧ e ≤ e')

/-- Tightening a pruning specification preserves pruning. -/
theorem isPruned_of_tighter {spec' spec : PruningSpec} (ht : Tighter spec' spec) {s : DPState}
    (hp : spec.isPruned s) : spec'.isPruned s := by
  rcases ht with ⟨hcap, hmax, hinc, heR, heL⟩
  rcases hp with hneg | hgt | hlp
  · exact Or.inl hneg
  · exact Or.inr (Or.inl (lt_of_le_of_lt (Int.ofNat_le.mpr hmax) hgt))
  · refine Or.inr (Or.inr ?_)
    have hbound : stateLPBoundOpt spec'.capacity spec'.eL spec'.eR s ≤
        stateLPBoundOpt spec.capacity spec.eL spec.eR s := by
      rw [hcap]
      exact stateLPBoundOpt_mono_bounds heR heL s
    have hinc' : ((spec.incumbent + 1 : ℕ) : WithBot ℝ) ≤
        ((spec'.incumbent + 1 : ℕ) : WithBot ℝ) :=
      WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.add_le_add_right hinc 1)
    exact lt_of_le_of_lt hbound (lt_of_lt_of_le hlp hinc')

/-- A state `s` is eliminated relative to `(spec, S)` if it is either dominated by some state in
`S` or pruned by `spec` (`main.tex:394`). -/
@[expose]
def isEliminated (spec : PruningSpec) (S : Set DPState) (s : DPState) : Prop :=
  (∃ t ∈ S, t.dominates s) ∨ spec.isPruned s

/-- Characterization of `isEliminated`. -/
theorem isEliminated_iff (spec : PruningSpec) (S : Set DPState) (s : DPState) :
    spec.isEliminated S s ↔ (∃ t ∈ S, t.dominates s) ∨ spec.isPruned s :=
  Iff.rfl

/-- A state `s` is a new state relative to `(spec, S)` if it is neither dominated by `S` nor
pruned by `spec` (`main.tex:394,420`). -/
@[expose]
def isNewState (spec : PruningSpec) (S : Set DPState) (s : DPState) : Prop :=
  ¬ spec.isEliminated S s

/-- Characterization of `isNewState` as non-dominance and non-pruning. -/
theorem isNewState_iff (spec : PruningSpec) (S : Set DPState) (s : DPState) :
    spec.isNewState S s ↔ (∀ t ∈ S, ¬ t.dominates s) ∧ ¬ spec.isPruned s := by
  unfold isNewState isEliminated
  push Not
  rfl

/-- Maximal (non-dominated) elements of a finite set of DP states (`main.tex:143`). -/
def keepNonDominated (C : Finset DPState) : Finset DPState :=
  C.filter (fun s ↦ ∀ t ∈ C, t.dominates s → t = s)

/-- `keepNonDominated C` is a subset of `C`. -/
theorem keepNonDominated_subset (C : Finset DPState) : keepNonDominated C ⊆ C :=
  Finset.filter_subset _ _

/-- Every element of a finite set `C` of DP states is dominated by some element of
`keepNonDominated C`. -/
theorem exists_mem_keepNonDominated_dominates {C : Finset DPState} {s : DPState} (hs : s ∈ C) :
    ∃ t ∈ keepNonDominated C, t.dominates s := by
  classical
  let D := C.filter (fun t ↦ t.dominates s)
  have hDne : D.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, DPState.dominates_refl s⟩⟩
  let f : DPState → ℤ := fun t ↦ t.profit - t.weight
  obtain ⟨m, hmD, hmMax⟩ := Finset.exists_max_image D f hDne
  have hmC : m ∈ C := (Finset.mem_filter.mp hmD).1
  have hms : m.dominates s := (Finset.mem_filter.mp hmD).2
  refine ⟨m, Finset.mem_filter.mpr ⟨hmC, fun t htC htm ↦ ?_⟩, hms⟩
  have htD : t ∈ D := Finset.mem_filter.mpr ⟨htC, DPState.dominates_trans htm hms⟩
  have hfm : f t ≤ f m := hmMax t htD
  have hp : m.profit ≤ t.profit := htm.1
  have hw : t.weight ≤ m.weight := htm.2
  have hpeq : t.profit = m.profit := by dsimp [f] at hfm; omega
  have hweq : t.weight = m.weight := by dsimp [f] at hfm; omega
  exact DPState.ext hpeq hweq

/-- One bucket extension step of the state-based DP: form `S ∪ (S + (dp, dw))`, discard pruned
states, and retain only non-dominated states (`main.tex:149`). -/
noncomputable def dpExtend (spec : PruningSpec) (dp dw : ℤ) (S : Finset DPState) :
    Finset DPState := by
  classical
  exact keepNonDominated ((S ∪ S.image (fun s ↦ s.shift dp dw)).filter (fun s ↦ ¬ spec.isPruned s))

/-- Every state in `dpExtend` is unpruned and comes either from `S` or from shifting a state in
`S`. -/
theorem mem_dpExtend_imp {spec : PruningSpec} {dp dw : ℤ} {S : Finset DPState} {s : DPState}
    (hs : s ∈ spec.dpExtend dp dw S) :
    ¬ spec.isPruned s ∧ (s ∈ S ∨ ∃ t ∈ S, s = t.shift dp dw) := by
  classical
  unfold dpExtend keepNonDominated at hs
  have hmem := (Finset.mem_filter.mp hs).1
  have h1 := (Finset.mem_filter.mp hmem).1
  have h2 := (Finset.mem_filter.mp hmem).2
  refine ⟨h2, ?_⟩
  rcases Finset.mem_union.mp h1 with hS | hImg
  · exact Or.inl hS
  · rcases Finset.mem_image.mp hImg with ⟨t, htS, rfl⟩
    exact Or.inr ⟨t, htS, rfl⟩

/-- Every state in `dpExtend` has nonnegative weight and weight at most `spec.maxWeight`. -/
theorem weight_bounds_of_mem_dpExtend {spec : PruningSpec} {dp dw : ℤ} {S : Finset DPState}
    {s : DPState} (hs : s ∈ spec.dpExtend dp dw S) :
    0 ≤ s.weight ∧ s.weight ≤ (spec.maxWeight : ℤ) := by
  have hnp := (mem_dpExtend_imp hs).1
  unfold isPruned at hnp
  push Not at hnp
  exact ⟨hnp.1, hnp.2.1⟩

/-- Every state of `S` is eliminated relative to `(spec, dpExtend spec dp dw S)`. -/
theorem mem_eliminated_dpExtend {spec : PruningSpec} {dp dw : ℤ} {S : Finset DPState}
    {s : DPState} (hs : s ∈ S) : spec.isEliminated (spec.dpExtend dp dw S : Set DPState) s := by
  classical
  by_cases hp : spec.isPruned s
  · exact Or.inr hp
  · left
    have hmem : s ∈ (S ∪ S.image (fun t ↦ t.shift dp dw)).filter (fun t ↦ ¬ spec.isPruned t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl hs), hp⟩
    obtain ⟨t, ht, hdom⟩ := exists_mem_keepNonDominated_dominates hmem
    exact ⟨t, ht, hdom⟩

/-- Every shifted state `s.shift dp dw` (`s ∈ S`) is eliminated relative to
`(spec, dpExtend spec dp dw S)`. -/
theorem shift_eliminated_dpExtend {spec : PruningSpec} {dp dw : ℤ} {S : Finset DPState}
    {s : DPState} (hs : s ∈ S) :
    spec.isEliminated (spec.dpExtend dp dw S : Set DPState) (s.shift dp dw) := by
  classical
  by_cases hp : spec.isPruned (s.shift dp dw)
  · exact Or.inr hp
  · left
    have hmem : s.shift dp dw ∈
        (S ∪ S.image (fun t ↦ t.shift dp dw)).filter (fun t ↦ ¬ spec.isPruned t) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)), hp⟩
    obtain ⟨t, ht, hdom⟩ := exists_mem_keepNonDominated_dominates hmem
    exact ⟨t, ht, hdom⟩

/-- If all states in `S` have nonnegative weight and every shifted state `s.shift dp dw` (`s ∈ S`)
is already eliminated by `(spec, S)`, then `dpExtend` produces no state outside `S`. -/
theorem dpExtend_subset_of_no_new_state {spec : PruningSpec} {dp dw : ℤ} {S : Finset DPState}
    (hS0 : ∀ t ∈ S, 0 ≤ t.weight)
    (hno : ∀ s ∈ S, spec.isEliminated (S : Set DPState) (s.shift dp dw)) :
    spec.dpExtend dp dw S ⊆ S := by
  classical
  intro x hx
  unfold dpExtend keepNonDominated at hx
  have hmem := (Finset.mem_filter.mp hx).1
  have hmax := (Finset.mem_filter.mp hx).2
  have hunion := (Finset.mem_filter.mp hmem).1
  have hnp := (Finset.mem_filter.mp hmem).2
  rcases Finset.mem_union.mp hunion with hS | hImg
  · exact hS
  · rcases Finset.mem_image.mp hImg with ⟨s, hsS, rfl⟩
    rcases hno s hsS with ⟨t, htS, hdom⟩ | hpr
    · by_cases hpt : spec.isPruned t
      · exact absurd (isPruned_of_dominates hdom (hS0 t htS) hpt) hnp
      · have htC : t ∈ (S ∪ S.image (fun u ↦ u.shift dp dw)).filter (fun u ↦ ¬ spec.isPruned u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl htS), hpt⟩
        have hteq : t = s.shift dp dw := hmax t htC hdom
        rw [← hteq]
        exact htS
    · exact absurd hpr hnp

end PruningSpec

end Papers.arxiv_2604_05232
