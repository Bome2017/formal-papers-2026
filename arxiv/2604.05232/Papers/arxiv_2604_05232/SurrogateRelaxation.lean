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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2604_05232.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surrogate Relaxation with Cardinality Constraints

Formalizes the mathematical properties of Surrogate Relaxation (SBKP / SFBKP) with cardinality
constraints from Section 3.4 and Appendix D of
*Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art
solver* (`arXiv:2604.05232`, `main.tex`).

## Main definitions

* `Papers.arxiv_2604_05232.BKPInstance.totalCard`, `fracCard`: total item multiplicity
  `∑_i x_i` of integer and fractional solutions (`main.tex:279,1068-1069`).
* `Papers.arxiv_2604_05232.BKPInstance.IsSurrogateFeasible`, `IsFracSurrogateFeasible`:
  Surrogate Bounded Knapsack Problem (SBKP) and fractional relaxation (SFBKP) feasibility
  under multiplier `μ` and cardinality bound `C` (`main.tex:1087-1094,1103-1104`).

## Main results

* `Papers.arxiv_2604_05232.BKPInstance.surrogate_max_valid_relaxation` and
  `surrogate_min_valid_relaxation`: validity of SBKP and SFBKP as relaxations of
  maximum-cardinality (`μ ≥ 0`) and minimum-cardinality (`μ ≤ 0`) BKP (`main.tex:1087-1104`).
* `Papers.arxiv_2604_05232.BKPInstance.surrogate_max_eq_card_optimal` and
  `surrogate_min_eq_card_optimal`: optimality guarantee when an optimal SBKP solution achieves
  cardinality equality (`main.tex:1096`).
* `Papers.arxiv_2604_05232.BKPInstance.surrogate_split_bound`: validity of the split
  cardinality bound `max(UB_K, UB_L)` for `K = ⌊Γ⌋` and `L = ⌈Γ⌉` (`main.tex:277-283`).
* `Papers.arxiv_2604_05232.BKPInstance.surrogate_nonpos_eff_weight_full`: any item with
  non-positive effective weight `w_i + μ ≤ 0` can be taken at full availability `d_i` without
  losing surrogate feasibility or profit (`main.tex:1110`).
-/

public section

namespace Papers.arxiv_2604_05232

namespace BKPInstance

variable {n : ℕ}

/-- Total cardinality `∑_i x_i` of an integer solution `x` (`main.tex:1068-1069`). -/
@[expose]
def totalCard (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, x i

/-- Total fractional cardinality `∑_i x_i` of a real solution `x` (`main.tex:279`). -/
@[expose]
def fracCard (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i

/-- Fractional cardinality of a cast integer solution equals its cast integer cardinality. -/
theorem fracCard_natCast (x : Fin n → ℕ) :
    fracCard (fun i ↦ (x i : ℝ)) = (totalCard x : ℝ) := by
  unfold fracCard totalCard
  push_cast
  rfl

/-- Surrogate Bounded Knapsack Problem (SBKP) feasibility with cardinality target `C` and
multiplier `μ` (`main.tex:1089-1093`, eq. (10)-(13)):
`∑_i w_i x_i + μ ∑_i x_i ≤ W + C μ` and `x_i ≤ d_i`. -/
@[expose]
def IsSurrogateFeasible (inst : BKPInstance n) (C : ℕ) (μ : ℝ) (x : Fin n → ℕ) : Prop :=
  (∀ i, x i ≤ inst.avail i) ∧
    (inst.totalWeight x : ℝ) + μ * (totalCard x : ℝ) ≤ (inst.capacity : ℝ) + (C : ℝ) * μ

/-- Surrogate Fractional Bounded Knapsack Problem (SFBKP) feasibility (`main.tex:1094`):
`∑_i w_i x_i + μ ∑_i x_i ≤ W + C μ` and `0 ≤ x_i ≤ d_i`. -/
@[expose]
def IsFracSurrogateFeasible (inst : BKPInstance n) (C : ℕ) (μ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ inst.avail i) ∧
    inst.fracWeight x + μ * fracCard x ≤ (inst.capacity : ℝ) + (C : ℝ) * μ

/-- Every SBKP-feasible integer solution is SFBKP-feasible. -/
theorem IsSurrogateFeasible.toFrac {inst : BKPInstance n} {C : ℕ} {μ : ℝ} {x : Fin n → ℕ}
    (hx : inst.IsSurrogateFeasible C μ x) :
    inst.IsFracSurrogateFeasible C μ (fun i ↦ (x i : ℝ)) := by
  refine ⟨fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hx.1 i)⟩, ?_⟩
  rw [inst.fracWeight_natCast, fracCard_natCast]
  exact hx.2

/-- Maximum-cardinality surrogate relaxation (`main.tex:1087-1093`): for any `μ ≥ 0`, every
feasible BKP solution satisfying `∑ x_i ≤ K` is SBKP-feasible. -/
theorem surrogate_max_valid_relaxation {inst : BKPInstance n} {K : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {x : Fin n → ℕ} (hx : inst.IsFeasible x) (hcard : totalCard x ≤ K) :
    inst.IsSurrogateFeasible K μ x := by
  refine ⟨hx.1, ?_⟩
  have hw : (inst.totalWeight x : ℝ) ≤ (inst.capacity : ℝ) := Nat.cast_le.mpr hx.2
  have hc : (totalCard x : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hcard
  have hmul : μ * (totalCard x : ℝ) ≤ (K : ℝ) * μ := by
    rw [mul_comm (K : ℝ) μ]
    exact mul_le_mul_of_nonneg_left hc hμ
  linarith

/-- Minimum-cardinality surrogate relaxation (`main.tex:1103-1104`): for any `μ ≤ 0`, every
feasible BKP solution satisfying `L ≤ ∑ x_i` is SBKP-feasible. -/
theorem surrogate_min_valid_relaxation {inst : BKPInstance n} {L : ℕ} {μ : ℝ} (hμ : μ ≤ 0)
    {x : Fin n → ℕ} (hx : inst.IsFeasible x) (hcard : L ≤ totalCard x) :
    inst.IsSurrogateFeasible L μ x := by
  refine ⟨hx.1, ?_⟩
  have hw : (inst.totalWeight x : ℝ) ≤ (inst.capacity : ℝ) := Nat.cast_le.mpr hx.2
  have hc : (L : ℝ) ≤ (totalCard x : ℝ) := Nat.cast_le.mpr hcard
  have hmul : μ * (totalCard x : ℝ) ≤ (L : ℝ) * μ := by
    rw [mul_comm (L : ℝ) μ]
    exact mul_le_mul_of_nonpos_left hc hμ
  linarith

/-- Optimality guarantee for maximum-cardinality SBKP (`main.tex:1096`): if an optimal SBKP
solution `x*` (with `μ ≥ 0`) satisfies the cardinality constraint with equality (`∑ x*_i = K`),
then `x*` is feasible for the original BKP and optimal among all BKP solutions with
`∑ x_i ≤ K`. -/
theorem surrogate_max_eq_card_optimal {inst : BKPInstance n} {K : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {xStar : Fin n → ℕ} (hfeas : inst.IsSurrogateFeasible K μ xStar)
    (heq : totalCard xStar = K)
    (hopt : ∀ x : Fin n → ℕ, inst.IsSurrogateFeasible K μ x →
      inst.totalProfit x ≤ inst.totalProfit xStar) :
    inst.IsFeasible xStar ∧
      ∀ x : Fin n → ℕ, inst.IsFeasible x → totalCard x ≤ K →
        inst.totalProfit x ≤ inst.totalProfit xStar := by
  refine ⟨⟨hfeas.1, ?_⟩, fun x hx hcard ↦ hopt x (surrogate_max_valid_relaxation hμ hx hcard)⟩
  have hw_r : (inst.totalWeight xStar : ℝ) ≤ (inst.capacity : ℝ) := by
    have h2 := hfeas.2
    rw [heq] at h2
    linarith
  exact_mod_cast hw_r

/-- Optimality guarantee for minimum-cardinality SBKP (`main.tex:1096,1103`): if an optimal SBKP
solution `x*` (with `μ ≤ 0`) satisfies `∑ x*_i = L`, then `x*` is feasible for the original BKP
and optimal among all BKP solutions with `L ≤ ∑ x_i`. -/
theorem surrogate_min_eq_card_optimal {inst : BKPInstance n} {L : ℕ} {μ : ℝ} (hμ : μ ≤ 0)
    {xStar : Fin n → ℕ} (hfeas : inst.IsSurrogateFeasible L μ xStar)
    (heq : totalCard xStar = L)
    (hopt : ∀ x : Fin n → ℕ, inst.IsSurrogateFeasible L μ x →
      inst.totalProfit x ≤ inst.totalProfit xStar) :
    inst.IsFeasible xStar ∧
      ∀ x : Fin n → ℕ, inst.IsFeasible x → L ≤ totalCard x →
        inst.totalProfit x ≤ inst.totalProfit xStar := by
  refine ⟨⟨hfeas.1, ?_⟩, fun x hx hcard ↦ hopt x (surrogate_min_valid_relaxation hμ hx hcard)⟩
  have hw_r : (inst.totalWeight xStar : ℝ) ≤ (inst.capacity : ℝ) := by
    have h2 := hfeas.2
    rw [heq] at h2
    linarith
  exact_mod_cast hw_r

/-- Split-cardinality upper bound (`main.tex:277-283`): for any real threshold `Γ` (such as
`Γ^LP = ∑ x^LP_i`), every integer solution satisfies either `∑ x_i ≤ ⌊Γ⌋` or `⌈Γ⌉ ≤ ∑ x_i`.
Hence `max UB_K UB_L` bounds every feasible BKP solution whenever `UB_K` and `UB_L` bound the
two branches respectively. -/
theorem surrogate_split_bound {inst : BKPInstance n} (Γ UB_K UB_L : ℝ)
    (hK : ∀ x : Fin n → ℕ, inst.IsFeasible x → (totalCard x : ℤ) ≤ ⌊Γ⌋ →
      (inst.totalProfit x : ℝ) ≤ UB_K)
    (hL : ∀ x : Fin n → ℕ, inst.IsFeasible x → ⌈Γ⌉ ≤ (totalCard x : ℤ) →
      (inst.totalProfit x : ℝ) ≤ UB_L)
    {x : Fin n → ℕ} (hx : inst.IsFeasible x) :
    (inst.totalProfit x : ℝ) ≤ max UB_K UB_L := by
  rcases le_or_gt ((totalCard x : ℤ) : ℝ) Γ with hle | hgt
  · have hfl : (totalCard x : ℤ) ≤ ⌊Γ⌋ := Int.le_floor.mpr hle
    exact le_trans (hK x hx hfl) (le_max_left _ _)
  · have hcl : ⌈Γ⌉ ≤ (totalCard x : ℤ) := Int.ceil_le.mpr (le_of_lt hgt)
    exact le_trans (hL x hx hcl) (le_max_right _ _)

/-- Non-positive effective weight dominance (`main.tex:1110`): if item `i` has non-positive
effective weight `w_i + μ ≤ 0`, then setting `x'_i = d_i` (keeping all other items unchanged)
preserves SBKP feasibility and does not decrease total profit. -/
theorem surrogate_nonpos_eff_weight_full {inst : BKPInstance n} {C : ℕ} {μ : ℝ} {i : Fin n}
    (heff : (inst.weight i : ℝ) + μ ≤ 0) {x : Fin n → ℕ}
    (hx : inst.IsSurrogateFeasible C μ x) :
    let x' : Fin n → ℕ := fun j ↦ if j = i then inst.avail i else x j
    inst.IsSurrogateFeasible C μ x' ∧ inst.totalProfit x ≤ inst.totalProfit x' := by
  intro x'
  have hxi_le : x i ≤ inst.avail i := hx.1 i
  have hdelta_nonneg : (0 : ℝ) ≤ (inst.avail i : ℝ) - (x i : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hxi_le)
  have hweight_diff : (inst.totalWeight x' : ℝ) =
      (inst.totalWeight x : ℝ) + (inst.weight i : ℝ) * ((inst.avail i : ℝ) - (x i : ℝ)) := by
    rw [inst.totalWeight_eq_sum, inst.totalWeight_eq_sum]
    push_cast
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (inst.weight j : ℝ) * (x j : ℝ))
        (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (inst.weight j : ℝ) * (x' j : ℝ) =
        ∑ j ∈ Finset.univ.erase i, (inst.weight j : ℝ) * (x j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      dsimp [x']
      simp only [hne, ↓reduceIte]
    rw [hrest]
    dsimp [x']
    simp only [↓reduceIte]
    ring
  have hcard_diff : (totalCard x' : ℝ) =
      (totalCard x : ℝ) + ((inst.avail i : ℝ) - (x i : ℝ)) := by
    unfold totalCard
    push_cast
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (x j : ℝ)) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (x' j : ℝ) =
        ∑ j ∈ Finset.univ.erase i, (x j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      dsimp [x']
      simp only [hne, ↓reduceIte]
    rw [hrest]
    dsimp [x']
    simp only [↓reduceIte]
    ring
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · dsimp [x']
    split_ifs with hji
    · rw [hji]
    · exact hx.1 j
  · rw [hweight_diff, hcard_diff]
    have hstep : ((inst.weight i : ℝ) + μ) * ((inst.avail i : ℝ) - (x i : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg heff hdelta_nonneg
    have h2 := hx.2
    linarith
  · rw [inst.totalProfit_eq_sum, inst.totalProfit_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp [x']
    split_ifs with hji
    · rw [hji]; exact Nat.mul_le_mul_left _ hxi_le
    · exact le_rfl

/-- Cardinality bounds `N_min` and `N_max` (`main.tex:1073-1082`): any lower bound `N_min` on
the cardinality of profit-improving solutions and any upper bound `N_max` on the cardinality of
feasible solutions constrain every improved BKP solution to `[N_min, N_max]`. -/
theorem surrogate_card_bounds_sound {inst : BKPInstance n} {z Nmin Nmax : ℕ}
    (hNmin : ∀ x : Fin n → ℕ, (∀ i, x i ≤ inst.avail i) → z + 1 ≤ inst.totalProfit x →
      Nmin ≤ totalCard x)
    (hNmax : ∀ x : Fin n → ℕ, inst.IsFeasible x → totalCard x ≤ Nmax)
    {x : Fin n → ℕ} (hx : inst.IsImproved z x) :
    Nmin ≤ totalCard x ∧ totalCard x ≤ Nmax :=
  ⟨hNmin x hx.1.1 hx.2, hNmax x hx.1⟩

end BKPInstance

end Papers.arxiv_2604_05232
