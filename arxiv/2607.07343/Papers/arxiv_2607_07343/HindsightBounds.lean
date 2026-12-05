module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswin Chandrasekaran, "Latency-Aware Bid
   Acceptance under Operational Feasibility: A Public Benchmark with Hindsight Ceilings",
   arXiv:2607.07343 (v1), https://arxiv.org/abs/2607.07343v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2607_07343.Formulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relaxed Full-Horizon Hindsight Upper Bound and Looseness Decomposition

This module formalizes the relaxed full-horizon hindsight upper bound `U^R(ξ)`, its validity
proposition (`prop:bound`, `𝔼_ξ[U^R(ξ)] ≥ V^⋆`), and the four-component looseness decomposition
(`Remark 1`) from Section 5.2 of `arXiv:2607.07343v1`.

## Main declarations

- `freshProfit`, `posProfitOperatingBound`: fresh-truck profit and positive-profit relaxation.
- `IsFracKnapsackFeasible`, `fracKnapsackValue`, `intKnapsackValue`: fractional and integer
  truck-hour knapsack relaxations.
- `maxMarketValue`, `terminalUpperBound`, `relaxedBound`: terminal ceiling and combined relaxed
  upper bound `U^R(ξ)`.
- `standardBusyLB`, `IsWellFormedLoad`, `IsWellFormedFleet`: operational truck-hour load and
  horizon compatibility conditions.
- `scenarioValue_le_posProfit_add_terminal`, `scenarioValue_le_relaxedBound`,
  `prop_bound_relaxed_validity`: Proposition 2 (`prop:bound`) under standard Lean axioms.
- `offlineOptimalValue`, `seqRelaxedValue`, `fracRelaxedOperatingValue`,
  `looseness_decomposition`, `looseness_terms_nonneg`: Remark 1 four-way gap decomposition.

## Source correspondence

- Section 5.2 (`sec:hindsight`, `prop:bound`): `freshProfit`, `posProfitOperatingBound`,
  `fracKnapsackValue`, `terminalUpperBound`, `relaxedBound`, `scenarioValue_le_relaxedBound`,
  `prop_bound_relaxed_validity`.
- Section 5.2 (Remark 1): `offlineOptimalValue`, `seqRelaxedValue`,
  `fracRelaxedOperatingValue`, `looseness_decomposition`, `looseness_terms_nonneg`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_07343

open MeasureTheory

public section

/-! ### Section 5.2.1: Fresh-Truck Profit and Positive-Profit Relaxation -/

/-- Fresh-truck operating profit `p - c_lin - c_Y (Y^p + Y^d)` ignoring deadhead cost,
fleet positioning, sequencing, and capacity. -/
noncomputable def freshProfit {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market) : ℝ :=
  ℓ.price - ℓ.linehaulCost - params.yardCostPerHour * (ℓ.pickupYardDelay + ℓ.deliveryYardDelay)

lemma freshProfit_def {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market) :
    freshProfit params ℓ =
      ℓ.price - ℓ.linehaulCost -
        params.yardCostPerHour * (ℓ.pickupYardDelay + ℓ.deliveryYardDelay) := by
  unfold freshProfit; rfl

/-- Any feasible single-step acceptance earns at most `freshProfit` when deadhead costs are
non-negative. -/
lemma stepReward_le_freshProfit_of_ok {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K)
    (hDhCost : 0 ≤ params.deadheadCostPerMile)
    (hDhMiles : 0 ≤ params.deadheadMiles s.load.origin)
    (hOk : (feasibilityMap params s.fleet s.load).ok = true) :
    stepReward params s true ≤ freshProfit params s.load := by
  rw [stepReward_true_of_ok params s hOk, freshProfit_def]
  linarith [mul_nonneg hDhCost hDhMiles]

/-- Every single-step reward is bounded above by `max (freshProfit params s.load) 0` under
non-negative costs and penalty. -/
lemma stepReward_le_max_freshProfit_zero {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) (a : Bool)
    (hDhCost : 0 ≤ params.deadheadCostPerMile)
    (hDhMiles : 0 ≤ params.deadheadMiles s.load.origin)
    (hPen : 0 ≤ params.failurePenalty) :
    stepReward params s a ≤ max (freshProfit params s.load) 0 := by
  cases a
  · simp only [stepReward_false]; exact le_max_right _ _
  · cases hOk : (feasibilityMap params s.fleet s.load).ok
    · rw [stepReward_true_of_infeasible params s hOk]
      exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (stepReward_le_freshProfit_of_ok params s hDhCost hDhMiles hOk)
        (le_max_left _ _)

/-- Positive-profit operating upper bound summing `max (freshProfit params ℓ) 0` over all
realized tenders in scenario `ξ`. -/
noncomputable def posProfitOperatingBound {Market : Type*} {K : ℕ}
    (params : FleetParams Market) (ξ : Scenario Market K) : ℝ :=
  (ξ.tenders.map fun p ↦ max (freshProfit params p.1) 0).sum

lemma posProfitOperatingBound_def {Market : Type*} {K : ℕ}
    (params : FleetParams Market) (ξ : Scenario Market K) :
    posProfitOperatingBound params ξ =
      (ξ.tenders.map fun p ↦ max (freshProfit params p.1) 0).sum := by
  unfold posProfitOperatingBound; rfl

lemma zero_le_posProfitOperatingBound {Market : Type*} {K : ℕ}
    (params : FleetParams Market) (ξ : Scenario Market K) :
    0 ≤ posProfitOperatingBound params ξ := by
  rw [posProfitOperatingBound_def]
  refine List.sum_nonneg fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
  exact le_max_right _ _

/-! ### Section 5.2.2: Fractional and Integer Truck-Hour Knapsack Relaxations -/

/-- Fractional truck-hour knapsack feasibility: `x_i ∈ [0, 1]` and total lower-bound truck-hours
`∑_i busyLB(ℓ_i) x_i ≤ cap`. -/
def IsFracKnapsackFeasible {Market : Type*}
    (busyLB : LoadTender Market → ℝ) (cap : ℝ) (loads : List (LoadTender Market))
    (x : Fin loads.length → ℝ) : Prop :=
  (∀ i : Fin loads.length, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∑ i : Fin loads.length, busyLB loads[i] * x i ≤ cap

lemma isFracKnapsackFeasible_iff {Market : Type*}
    (busyLB : LoadTender Market → ℝ) (cap : ℝ) (loads : List (LoadTender Market))
    (x : Fin loads.length → ℝ) :
    IsFracKnapsackFeasible busyLB cap loads x ↔
      (∀ i : Fin loads.length, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∑ i : Fin loads.length, busyLB loads[i] * x i ≤ cap := by
  unfold IsFracKnapsackFeasible; rfl

/-- Optimal objective value of the fractional truck-hour knapsack relaxation. -/
noncomputable def fracKnapsackValue {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market)) : ℝ :=
  sSup { v : ℝ | ∃ x : Fin loads.length → ℝ,
    IsFracKnapsackFeasible busyLB cap loads x ∧
      v = ∑ i : Fin loads.length, freshProfit params loads[i] * x i }

lemma fracKnapsackValue_def {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market)) :
    fracKnapsackValue params busyLB cap loads =
      sSup { v : ℝ | ∃ x : Fin loads.length → ℝ,
        IsFracKnapsackFeasible busyLB cap loads x ∧
          v = ∑ i : Fin loads.length, freshProfit params loads[i] * x i } := by
  unfold fracKnapsackValue; rfl

/-- Optimal objective value of the integer binary truck-hour knapsack relaxation (ignoring
spatial location, sequencing, and HOS constraints). -/
noncomputable def intKnapsackValue {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market)) : ℝ :=
  sSup { v : ℝ | ∃ a : Fin loads.length → Bool,
    (∑ i : Fin loads.length, if a i then busyLB loads[i] else 0) ≤ cap ∧
      v = ∑ i : Fin loads.length, if a i then freshProfit params loads[i] else 0 }

lemma intKnapsackValue_def {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market)) :
    intKnapsackValue params busyLB cap loads =
      sSup { v : ℝ | ∃ a : Fin loads.length → Bool,
        (∑ i : Fin loads.length, if a i then busyLB loads[i] else 0) ≤ cap ∧
          v = ∑ i : Fin loads.length, if a i then freshProfit params loads[i] else 0 } := by
  unfold intKnapsackValue; rfl

private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, ih]

private lemma fracKnapsackObjSet_bddAbove {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market)) :
    BddAbove { v : ℝ | ∃ x : Fin loads.length → ℝ,
      IsFracKnapsackFeasible busyLB cap loads x ∧
        v = ∑ i : Fin loads.length, freshProfit params loads[i] * x i } := by
  refine ⟨∑ i : Fin loads.length, max (freshProfit params loads[i]) 0, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hB := ((isFracKnapsackFeasible_iff busyLB cap loads x).mp hx).1 i
  nlinarith [le_max_left (freshProfit params loads[i]) 0,
    le_max_right (freshProfit params loads[i]) 0]

private lemma zero_mem_fracKnapsackObjSet {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {cap : ℝ} (hCap : 0 ≤ cap) (loads : List (LoadTender Market)) :
    (0 : ℝ) ∈ { v : ℝ | ∃ x : Fin loads.length → ℝ,
      IsFracKnapsackFeasible busyLB cap loads x ∧
        v = ∑ i : Fin loads.length, freshProfit params loads[i] * x i } :=
  ⟨fun _ ↦ 0, (isFracKnapsackFeasible_iff busyLB cap loads _).mpr
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hCap⟩, by simp⟩

lemma zero_le_fracKnapsackValue {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {cap : ℝ} (hCap : 0 ≤ cap) (loads : List (LoadTender Market)) :
    0 ≤ fracKnapsackValue params busyLB cap loads := by
  rw [fracKnapsackValue_def]
  exact le_csSup (fracKnapsackObjSet_bddAbove params busyLB cap loads)
    (zero_mem_fracKnapsackObjSet params busyLB hCap loads)

lemma sum_le_fracKnapsackValue {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market))
    (x : Fin loads.length → ℝ) (hx : IsFracKnapsackFeasible busyLB cap loads x) :
    ∑ i : Fin loads.length, freshProfit params loads[i] * x i ≤
      fracKnapsackValue params busyLB cap loads := by
  rw [fracKnapsackValue_def]
  exact le_csSup (fracKnapsackObjSet_bddAbove params busyLB cap loads) ⟨x, hx, rfl⟩

lemma binary_sum_le_fracKnapsackValue {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    (cap : ℝ) (loads : List (LoadTender Market))
    (a : Fin loads.length → Bool)
    (hCap : (∑ i : Fin loads.length, if a i then busyLB loads[i] else 0) ≤ cap) :
    (∑ i : Fin loads.length, if a i then freshProfit params loads[i] else 0) ≤
      fracKnapsackValue params busyLB cap loads := by
  let x : Fin loads.length → ℝ := fun i ↦ if a i then 1 else 0
  have hxFeas : IsFracKnapsackFeasible busyLB cap loads x := by
    rw [isFracKnapsackFeasible_iff]
    refine ⟨fun i ↦ by dsimp [x]; split_ifs <;> norm_num, ?_⟩
    have hEq : (∑ i : Fin loads.length, busyLB loads[i] * x i) =
        ∑ i : Fin loads.length, if a i then busyLB loads[i] else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [x]; cases a i <;> simp
    rw [hEq]; exact hCap
  have hObj : (∑ i : Fin loads.length, if a i then freshProfit params loads[i] else 0) =
      ∑ i : Fin loads.length, freshProfit params loads[i] * x i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [x]; cases a i <;> simp
  rw [hObj]; exact sum_le_fracKnapsackValue params busyLB cap loads x hxFeas

/-- The integer knapsack relaxation is bounded above by the fractional knapsack relaxation. -/
lemma intKnapsackValue_le_fracKnapsackValue {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {cap : ℝ} (hCap : 0 ≤ cap) (loads : List (LoadTender Market)) :
    intKnapsackValue params busyLB cap loads ≤ fracKnapsackValue params busyLB cap loads := by
  rw [intKnapsackValue_def]
  have hNe : { v : ℝ | ∃ a : Fin loads.length → Bool,
      (∑ i : Fin loads.length, if a i then busyLB loads[i] else 0) ≤ cap ∧
        v = ∑ i : Fin loads.length, if a i then freshProfit params loads[i] else 0 }.Nonempty :=
    ⟨0, ⟨fun _ ↦ false, by simpa using hCap, by simp⟩⟩
  apply csSup_le hNe
  rintro v ⟨a, ha, rfl⟩; exact binary_sum_le_fracKnapsackValue params busyLB cap loads a ha

/-- The fractional knapsack relaxation is bounded above by the positive-profit operating bound. -/
lemma fracKnapsackValue_le_posProfit {Market : Type*} {K : ℕ}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {cap : ℝ} (hCap : 0 ≤ cap) (ξ : Scenario Market K) :
    fracKnapsackValue params busyLB cap (ξ.tenders.map Prod.fst) ≤
      posProfitOperatingBound params ξ := by
  rw [fracKnapsackValue_def]
  apply csSup_le ⟨0, zero_mem_fracKnapsackObjSet params busyLB hCap (ξ.tenders.map Prod.fst)⟩
  rintro v ⟨x, hx, rfl⟩
  have hUpper : (∑ i : Fin (ξ.tenders.map Prod.fst).length,
      max (freshProfit params (ξ.tenders.map Prod.fst)[i]) 0) =
      posProfitOperatingBound params ξ := by
    have hMap := list_map_sum_eq_fin_sum (ξ.tenders.map Prod.fst)
      (fun ℓ ↦ max (freshProfit params ℓ) 0)
    rw [← hMap, List.map_map, posProfitOperatingBound_def]; rfl
  rw [← hUpper]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hB := ((isFracKnapsackFeasible_iff busyLB cap (ξ.tenders.map Prod.fst) x).mp hx).1 i
  nlinarith [le_max_left (freshProfit params (ξ.tenders.map Prod.fst)[i]) 0,
    le_max_right (freshProfit params (ξ.tenders.map Prod.fst)[i]) 0]

lemma fracKnapsackValue_mono_cap {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {cap₁ cap₂ : ℝ} (hCap₁ : 0 ≤ cap₁) (hLe : cap₁ ≤ cap₂)
    (loads : List (LoadTender Market)) :
    fracKnapsackValue params busyLB cap₁ loads ≤ fracKnapsackValue params busyLB cap₂ loads := by
  rw [fracKnapsackValue_def, fracKnapsackValue_def]
  apply csSup_le_csSup (fracKnapsackObjSet_bddAbove params busyLB cap₂ loads)
    ⟨0, zero_mem_fracKnapsackObjSet params busyLB hCap₁ loads⟩
  rintro v ⟨x, hx, rfl⟩
  rw [isFracKnapsackFeasible_iff] at hx
  exact ⟨x, (isFracKnapsackFeasible_iff busyLB cap₂ loads x).mpr
    ⟨hx.1, le_trans hx.2 hLe⟩, rfl⟩

private lemma fracKnapsackValue_le_cons {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {remCap : ℝ} (hRem0 : 0 ≤ remCap)
    (ℓ : LoadTender Market) (rest : List (LoadTender Market)) :
    fracKnapsackValue params busyLB remCap rest ≤
      fracKnapsackValue params busyLB remCap (ℓ :: rest) := by
  rw [fracKnapsackValue_def, fracKnapsackValue_def]
  apply csSup_le ⟨0, zero_mem_fracKnapsackObjSet params busyLB hRem0 rest⟩
  rintro v ⟨x', hx', rfl⟩
  let x : Fin (ℓ :: rest).length → ℝ := Fin.cons 0 x'
  have hxFeas : IsFracKnapsackFeasible busyLB remCap (ℓ :: rest) x := by
    rw [isFracKnapsackFeasible_iff] at hx' ⊢
    refine ⟨Fin.cases ⟨le_rfl, zero_le_one⟩ hx'.1, ?_⟩
    dsimp only [x]; simpa [Fin.sum_univ_succ] using hx'.2
  have hVal : (∑ i : Fin (ℓ :: rest).length, freshProfit params (ℓ :: rest)[i] * x i) =
      ∑ i : Fin rest.length, freshProfit params rest[i] * x' i := by
    dsimp only [x]; simp [Fin.sum_univ_succ]
  rw [← hVal]
  exact le_csSup (fracKnapsackObjSet_bddAbove params busyLB remCap (ℓ :: rest)) ⟨x, hxFeas, rfl⟩

private lemma convex_comb_le_fracKnapsackValue_cons {Market : Type*}
    (params : FleetParams Market) (busyLB : LoadTender Market → ℝ)
    {remCap q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hRem0 : 0 ≤ remCap)
    (ℓ : LoadTender Market) (rest : List (LoadTender Market))
    (hSub : q = 0 ∨ 0 ≤ remCap - busyLB ℓ) :
    q * (freshProfit params ℓ +
        fracKnapsackValue params busyLB (remCap - busyLB ℓ) rest) +
      (1 - q) * fracKnapsackValue params busyLB remCap rest ≤
      fracKnapsackValue params busyLB remCap (ℓ :: rest) := by
  have h1q : 0 ≤ 1 - q := by linarith
  by_cases hqZero : q = 0
  · subst hqZero; simp only [zero_mul, sub_zero, one_mul, zero_add]
    exact fracKnapsackValue_le_cons params busyLB hRem0 ℓ rest
  · have hRemSub : 0 ≤ remCap - busyLB ℓ := hSub.resolve_left hqZero
    have hqPos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqZero)
    have hBddAll := fracKnapsackObjSet_bddAbove params busyLB remCap (ℓ :: rest)
    have hPair : ∀ {x₁ x₀ : Fin rest.length → ℝ},
        IsFracKnapsackFeasible busyLB (remCap - busyLB ℓ) rest x₁ →
        IsFracKnapsackFeasible busyLB remCap rest x₀ →
        q * (freshProfit params ℓ +
          ∑ j : Fin rest.length, freshProfit params rest[j] * x₁ j) +
          (1 - q) * (∑ j : Fin rest.length, freshProfit params rest[j] * x₀ j) ≤
          fracKnapsackValue params busyLB remCap (ℓ :: rest) := by
      intro x₁ x₀ hx₁ hx₀
      let x : Fin (ℓ :: rest).length → ℝ := Fin.cons q (fun i ↦ q * x₁ i + (1 - q) * x₀ i)
      have hxFeas : IsFracKnapsackFeasible busyLB remCap (ℓ :: rest) x := by
        rw [isFracKnapsackFeasible_iff] at hx₁ hx₀ ⊢
        refine ⟨fun i ↦ Fin.cases (motive := fun i ↦ 0 ≤ x i ∧ x i ≤ 1)
            ⟨hq0, hq1⟩ (fun j ↦ ⟨?_, ?_⟩) i, ?_⟩
        · exact add_nonneg (mul_nonneg hq0 (hx₁.1 j).1) (mul_nonneg h1q (hx₀.1 j).1)
        · dsimp only [x]; rw [Fin.cons_succ]; nlinarith [(hx₁.1 j).2, (hx₀.1 j).2]
        · dsimp only [x]
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ, Fin.cons_zero, Fin.cons_succ]
          have hSplit : (∑ j : Fin rest.length,
              busyLB rest[j] * (q * x₁ j + (1 - q) * x₀ j)) =
              q * (∑ j : Fin rest.length, busyLB rest[j] * x₁ j) +
                (1 - q) * (∑ j : Fin rest.length, busyLB rest[j] * x₀ j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [Fin.getElem_fin] at hSplit hx₁ hx₀
          rw [hSplit]; nlinarith [hx₁.2, hx₀.2]
      have hVal : (∑ i : Fin (ℓ :: rest).length, freshProfit params (ℓ :: rest)[i] * x i) =
          q * (freshProfit params ℓ +
            ∑ j : Fin rest.length, freshProfit params rest[j] * x₁ j) +
            (1 - q) * (∑ j : Fin rest.length, freshProfit params rest[j] * x₀ j) := by
        dsimp only [x]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ, Fin.cons_zero, Fin.cons_succ]
        have hTail : (∑ j : Fin rest.length,
            freshProfit params rest[j] * (q * x₁ j + (1 - q) * x₀ j)) =
            q * (∑ j : Fin rest.length, freshProfit params rest[j] * x₁ j) +
              (1 - q) * (∑ j : Fin rest.length, freshProfit params rest[j] * x₀ j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp only [Fin.getElem_fin] at hTail
        rw [hTail]; ring
      rw [← hVal]; exact le_csSup hBddAll ⟨x, hxFeas, rfl⟩
    by_cases h1qZero : 1 - q = 0
    · rw [h1qZero, zero_mul, add_zero, ← le_div_iff₀' hqPos, ← le_sub_iff_add_le',
        fracKnapsackValue_def]
      apply csSup_le ⟨0, zero_mem_fracKnapsackObjSet params busyLB hRemSub rest⟩
      rintro v₁ ⟨x₁, hx₁, rfl⟩
      rw [le_sub_iff_add_le', le_div_iff₀' hqPos]
      have h0 := hPair hx₁ ((isFracKnapsackFeasible_iff busyLB remCap rest _).mpr
        ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hRem0⟩)
      simp only [h1qZero, zero_mul, add_zero] at h0; exact h0
    · have h1qPos : 0 < 1 - q := lt_of_le_of_ne h1q (Ne.symm h1qZero)
      have hStep1 : ∀ v₁ ∈ { v : ℝ | ∃ x₁ : Fin rest.length → ℝ,
          IsFracKnapsackFeasible busyLB (remCap - busyLB ℓ) rest x₁ ∧
            v = ∑ i : Fin rest.length, freshProfit params rest[i] * x₁ i },
          q * (freshProfit params ℓ + v₁) +
            (1 - q) * fracKnapsackValue params busyLB remCap rest ≤
            fracKnapsackValue params busyLB remCap (ℓ :: rest) := by
        rintro v₁ ⟨x₁, hx₁, rfl⟩
        rw [← le_sub_iff_add_le', ← le_div_iff₀' h1qPos, fracKnapsackValue_def]
        apply csSup_le ⟨0, zero_mem_fracKnapsackObjSet params busyLB hRem0 rest⟩
        rintro v₀ ⟨x₀, hx₀, rfl⟩
        rw [le_div_iff₀' h1qPos, le_sub_iff_add_le']; exact hPair hx₁ hx₀
      rw [← le_sub_iff_add_le, ← le_div_iff₀' hqPos, ← le_sub_iff_add_le', fracKnapsackValue_def]
      apply csSup_le ⟨0, zero_mem_fracKnapsackObjSet params busyLB hRemSub rest⟩
      rintro v₁ hv₁
      rw [le_sub_iff_add_le', le_div_iff₀' hqPos, le_sub_iff_add_le]; linarith [hStep1 v₁ hv₁]

/-! ### Section 5.2.3: Terminal Upper Bound and Relaxed Full-Horizon Bound `U^R(ξ)` -/

/-- Best-case single-truck terminal market value `max_{m ∈ Market} V(m)`. -/
noncomputable def maxMarketValue {Market : Type*} [Fintype Market] [Nonempty Market]
    (valFn : Market → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty valFn

lemma maxMarketValue_def {Market : Type*} [Fintype Market] [Nonempty Market]
    (valFn : Market → ℝ) :
    maxMarketValue valFn = Finset.univ.sup' Finset.univ_nonempty valFn := by
  unfold maxMarketValue; rfl

lemma le_maxMarketValue {Market : Type*} [Fintype Market] [Nonempty Market]
    (valFn : Market → ℝ) (m : Market) :
    valFn m ≤ maxMarketValue valFn := by
  rw [maxMarketValue_def]; exact Finset.le_sup' valFn (Finset.mem_univ m)

/-- Terminal fleet value upper bound `Φ^{max} = ω K max_{m} V(m)`. -/
noncomputable def terminalUpperBound {Market : Type*} [Fintype Market] [Nonempty Market]
    (omega : ℝ) (valFn : Market → ℝ) (K : ℕ) : ℝ :=
  omega * (K : ℝ) * maxMarketValue valFn

lemma terminalUpperBound_def {Market : Type*} [Fintype Market] [Nonempty Market]
    (omega : ℝ) (valFn : Market → ℝ) (K : ℕ) :
    terminalUpperBound omega valFn K = omega * (K : ℝ) * maxMarketValue valFn := by
  unfold terminalUpperBound; rfl

/-- Realized terminal reward `Φ(F_T)` is bounded above by `terminalUpperBound` when `ω ≥ 0`. -/
lemma terminalReward_le_terminalUpperBound {Market : Type*} [Fintype Market] [Nonempty Market]
    {K : ℕ} (omega : ℝ) (valFn : Market → ℝ) (F : FleetState Market K)
    (hOmega : 0 ≤ omega) :
    terminalReward omega valFn F ≤ terminalUpperBound omega valFn K := by
  rw [terminalReward_def, terminalUpperBound_def]
  have hSum : (∑ k : Fin K, valFn (F k).market) ≤ (K : ℝ) * maxMarketValue valFn := by
    calc (∑ k : Fin K, valFn (F k).market)
      _ ≤ ∑ _k : Fin K, maxMarketValue valFn :=
          Finset.sum_le_sum fun k _ ↦ le_maxMarketValue valFn (F k).market
      _ = (K : ℝ) * maxMarketValue valFn := by simp
  nlinarith

/-- Relaxed full-horizon upper bound `U^R(ξ)` (Section 5.2). -/
noncomputable def relaxedBound {Market : Type*} [Fintype Market] [Nonempty Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (busyLB : LoadTender Market → ℝ) (cap : ℝ) (ξ : Scenario Market K) : ℝ :=
  min (posProfitOperatingBound params ξ)
    (fracKnapsackValue params busyLB cap (ξ.tenders.map Prod.fst)) +
    terminalUpperBound params.terminalWeight valFn K

lemma relaxedBound_def {Market : Type*} [Fintype Market] [Nonempty Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (busyLB : LoadTender Market → ℝ) (cap : ℝ) (ξ : Scenario Market K) :
    relaxedBound params valFn busyLB cap ξ =
      min (posProfitOperatingBound params ξ)
        (fracKnapsackValue params busyLB cap (ξ.tenders.map Prod.fst)) +
        terminalUpperBound params.terminalWeight valFn K := by
  unfold relaxedBound; rfl

/-! ### Section 5.2.4: Proposition 2 (`prop:bound`, Validity of the Relaxed Bound) -/

/-- Minimum physical truck-hours required to execute load `ℓ`. -/
noncomputable def standardBusyLB {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market) : ℝ :=
  driveHours params.speed (params.deadheadMiles ℓ.origin) + ℓ.pickupYardDelay +
    driveHours params.speed ℓ.mileage + ℓ.deliveryYardDelay

lemma standardBusyLB_def {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market) :
    standardBusyLB params ℓ =
      driveHours params.speed (params.deadheadMiles ℓ.origin) + ℓ.pickupYardDelay +
        driveHours params.speed ℓ.mileage + ℓ.deliveryYardDelay := by
  unfold standardBusyLB; rfl

/-- Horizon and appointment-window regularity of a candidate load tender `ℓ`. -/
def IsWellFormedLoad {Market : Type*} (horizon : ℝ) (ℓ : LoadTender Market) : Prop :=
  0 ≤ ℓ.mileage ∧ 0 ≤ ℓ.pickupYardDelay ∧ 0 ≤ ℓ.deliveryYardDelay ∧
    ℓ.pickupEarliest ≤ ℓ.pickupLatest ∧ ℓ.deliveryEarliest ≤ ℓ.deliveryLatest ∧
    ℓ.deliveryLatest + ℓ.deliveryYardDelay ≤ horizon

/-- Horizon regularity of a fleet state `F`: every truck's next-available time lies in
`[0, horizon]`. -/
def IsWellFormedFleet {Market : Type*} {K : ℕ} (horizon : ℝ) (F : FleetState Market K) : Prop :=
  ∀ k : Fin K, 0 ≤ (F k).availTime ∧ (F k).availTime ≤ horizon

lemma standardBusyLB_nonneg {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market)
    (hSpeed : 0 < params.speed) (hDh : 0 ≤ params.deadheadMiles ℓ.origin)
    (hMile : 0 ≤ ℓ.mileage) (hYp : 0 ≤ ℓ.pickupYardDelay) (hYd : 0 ≤ ℓ.deliveryYardDelay) :
    0 ≤ standardBusyLB params ℓ := by
  rw [standardBusyLB_def, driveHours_def, driveHours_def]
  linarith [div_nonneg hDh (le_of_lt hSpeed), div_nonneg hMile (le_of_lt hSpeed)]

private lemma sum_availTime_le_horizon {Market : Type*} {K : ℕ} {horizon : ℝ}
    {F : FleetState Market K} (hWf : IsWellFormedFleet horizon F) :
    (∑ k : Fin K, (F k).availTime) ≤ (K : ℝ) * horizon := by
  calc (∑ k : Fin K, (F k).availTime)
    _ ≤ ∑ _k : Fin K, horizon := Finset.sum_le_sum fun k _ ↦ (hWf k).2
    _ = (K : ℝ) * horizon := by simp

private lemma evalCandidateTruck_availTime_spec {Market : Type*} [DecidableEq Market]
    {params : FleetParams Market} {u u' : TruckState Market} {ℓ : LoadTender Market}
    {tPickupArr : ℝ} {horizon : ℝ}
    (hRest : 0 ≤ params.restDuration) (hWf : IsWellFormedLoad horizon ℓ)
    (hEval : evalCandidateTruck params u ℓ = some (tPickupArr, u')) :
    u.availTime + standardBusyLB params ℓ ≤ u'.availTime ∧ u'.availTime ≤ horizon := by
  rcases hWf with ⟨_, _, _, _, hDelivWin, hHorizon⟩
  rw [evalCandidateTruck_def] at hEval
  split_ifs at hEval with h1
  dsimp only at hEval
  split_ifs at hEval with h2 h3 h4
  cases hEval; dsimp only; push Not at h2 h3
  set dhDrive := driveHours params.speed (params.deadheadMiles ℓ.origin)
  set st1 := advanceHosLeg params.maxDrive params.maxDuty params.restDuration
    u.availTime u.driveBudget u.dutyBudget dhDrive
  set tPickupStart := max st1.1 ℓ.pickupEarliest
  set tPickupDone := tPickupStart + ℓ.pickupYardDelay
  set lineDrive := driveHours params.speed ℓ.mileage
  set st2 := advanceHosLeg params.maxDrive params.maxDuty params.restDuration
    tPickupDone st1.2.1 (st1.2.2 - (tPickupStart - st1.1 + ℓ.pickupYardDelay)) lineDrive
  have hSt1 : u.availTime + dhDrive ≤ st1.1 := by
    dsimp only [st1]; rw [advanceHosLeg_def]; split_ifs <;> linarith
  have hSt2 : tPickupDone + lineDrive ≤ st2.1 := by
    dsimp only [st2]; rw [advanceHosLeg_def]; split_ifs <;> linarith
  have hPickStart : st1.1 ≤ tPickupStart := le_max_left _ _
  have hDelivStartGe : st2.1 ≤ max st2.1 ℓ.deliveryEarliest := le_max_left _ _
  have hDelivStartLe : max st2.1 ℓ.deliveryEarliest ≤ ℓ.deliveryLatest := max_le h3 hDelivWin
  rw [standardBusyLB_def]; constructor <;> linarith

private lemma feasibilityMap_ok_fleet_progress {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market)
    {horizon : ℝ}
    (hSpeed : 0 < params.speed) (hRest : 0 ≤ params.restDuration)
    (hDh : 0 ≤ params.deadheadMiles ℓ.origin)
    (hWfF : IsWellFormedFleet horizon F) (hWfL : IsWellFormedLoad horizon ℓ)
    (hOk : (feasibilityMap params F ℓ).ok = true) :
    IsWellFormedFleet horizon (feasibilityMap params F ℓ).nextFleet ∧
      (∑ k : Fin K, (F k).availTime) + standardBusyLB params ℓ ≤
        ∑ k : Fin K, ((feasibilityMap params F ℓ).nextFleet k).availTime := by
  rcases feasibilityMap_ok_spec params F ℓ hOk with ⟨kStar, uNew, tP, _, hNext, hEval, _⟩
  have hTime := evalCandidateTruck_availTime_spec hRest hWfL hEval
  have hBusy0 := standardBusyLB_nonneg params ℓ hSpeed hDh hWfL.1 hWfL.2.1 hWfL.2.2.1
  rw [hNext]
  refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k = kStar
    · subst hk; simp only [Function.update_self]
      exact ⟨by linarith [(hWfF k).1, hTime.1], hTime.2⟩
    · simp only [Function.update_of_ne hk]; exact hWfF k
  · have hSplitF := Finset.add_sum_erase Finset.univ (fun k ↦ (F k).availTime)
      (Finset.mem_univ kStar)
    have hSplitU := Finset.add_sum_erase Finset.univ
      (fun k ↦ (Function.update F kStar uNew k).availTime) (Finset.mem_univ kStar)
    have hRestEq : ∑ k ∈ Finset.univ.erase kStar, (Function.update F kStar uNew k).availTime =
        ∑ k ∈ Finset.univ.erase kStar, (F k).availTime :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    simp only [Function.update_self] at hSplitU
    linarith [hTime.1]

private lemma streamValue_le_posProfit_aux {Market : Type*}
    [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hPen : 0 ≤ params.failurePenalty) (hOmega : 0 ≤ params.terminalWeight) :
    ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K),
      streamValue params valFn π F stream ≤
        (stream.map fun p ↦ max (freshProfit params p.1) 0).sum +
          terminalUpperBound params.terminalWeight valFn K
  | [], F => by
    rw [streamValue_nil, List.map_nil, List.sum_nil, zero_add]
    exact terminalReward_le_terminalUpperBound params.terminalWeight valFn F hOmega
  | (ℓ, t) :: rest, F => by
    rw [streamValue_cons]; dsimp only
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    set q := π.acceptProb s
    have hq0 : 0 ≤ q := π.nonneg s
    have h1q : 0 ≤ 1 - q := by linarith [π.le_one s]
    have hRewT := stepReward_le_max_freshProfit_zero params s true hDhCost (hDhMiles ℓ.origin) hPen
    have hRewF := stepReward_le_max_freshProfit_zero params s false hDhCost (hDhMiles ℓ.origin) hPen
    have ihT := streamValue_le_posProfit_aux params valFn π hDhCost hDhMiles hPen hOmega
      rest (stepFleet params s true)
    have ihF := streamValue_le_posProfit_aux params valFn π hDhCost hDhMiles hPen hOmega
      rest (stepFleet params s false)
    simp only [List.map_cons, List.sum_cons]; nlinarith

/-- Any closed-loop policy earns at most the positive-profit operating bound plus the terminal
upper bound on every scenario `ξ`. -/
theorem scenarioValue_le_posProfit_add_terminal {Market : Type*}
    [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (ξ : Scenario Market K)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hPen : 0 ≤ params.failurePenalty) (hOmega : 0 ≤ params.terminalWeight) :
    scenarioValue params valFn π ξ ≤
      posProfitOperatingBound params ξ + terminalUpperBound params.terminalWeight valFn K := by
  rw [scenarioValue_def, posProfitOperatingBound_def]
  exact streamValue_le_posProfit_aux params valFn π hDhCost hDhMiles hPen hOmega
    ξ.tenders ξ.initFleet

private lemma expInfeasibleAccepts_nonneg {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K) (ξ : Scenario Market K) :
    0 ≤ expInfeasibleAccepts params π ξ := by
  rw [expInfeasibleAccepts_def]
  suffices h : ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K),
      0 ≤ streamInfeasibleAccepts params π F stream from h ξ.tenders ξ.initFleet
  intro stream
  induction stream with
  | nil => intro F; rw [streamInfeasibleAccepts_nil]
  | cons hd rest ih =>
    intro F; rcases hd with ⟨ℓ, t⟩
    rw [streamInfeasibleAccepts_cons]; dsimp only
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    have hFlag : 0 ≤ (if (feasibilityMap params F ℓ).ok then (0 : ℝ) else 1) := by
      split_ifs <;> norm_num
    nlinarith [π.nonneg s, π.le_one s, ih (stepFleet params s true), ih (stepFleet params s false)]

private lemma streamValue_feasibilityAware_le_frac {Market : Type*}
    [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    {horizon : ℝ}
    (hSpeed : 0 < params.speed) (hRest : 0 ≤ params.restDuration)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hOmega : 0 ≤ params.terminalWeight) :
    ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K),
      IsWellFormedFleet horizon F →
      (∀ p ∈ stream, IsWellFormedLoad horizon p.1) →
      streamValue params valFn (feasibilityAwarePolicy params π) F stream ≤
        fracKnapsackValue params (standardBusyLB params)
          ((K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime) (stream.map Prod.fst) +
          terminalUpperBound params.terminalWeight valFn K
  | [], F, hWfF, _ => by
    rw [streamValue_nil, List.map_nil]
    have hRem0 : 0 ≤ (K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime := by
      linarith [sum_availTime_le_horizon hWfF]
    linarith [zero_le_fracKnapsackValue params (standardBusyLB params) hRem0 [],
      terminalReward_le_terminalUpperBound params.terminalWeight valFn F hOmega]
  | (ℓ, t) :: rest, F, hWfF, hWfStream => by
    have hWfL : IsWellFormedLoad horizon ℓ := hWfStream (ℓ, t) List.mem_cons_self
    have hWfRest : ∀ p ∈ rest, IsWellFormedLoad horizon p.1 :=
      fun p hp ↦ hWfStream p (List.mem_cons_of_mem _ hp)
    have hRem0 : 0 ≤ (K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime := by
      linarith [sum_availTime_le_horizon hWfF]
    rw [streamValue_cons]; dsimp only
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    set π' := feasibilityAwarePolicy params π
    set q := π'.acceptProb s
    have hq0 : 0 ≤ q := π'.nonneg s
    have hq1 : q ≤ 1 := π'.le_one s
    cases hOk : (feasibilityMap params F ℓ).ok
    · have hqZero : q = 0 := by
        simp only [q, π', feasibilityAwarePolicy_acceptProb, s, hOk, Bool.false_eq_true, ↓reduceIte]
      have hFleetF : stepFleet params s false = F := stepFleet_false params s
      rw [hqZero, zero_mul, sub_zero, one_mul, zero_add, stepReward_false, zero_add, hFleetF]
      have ihF := streamValue_feasibilityAware_le_frac params valFn π
        hSpeed hRest hDhCost hDhMiles hOmega rest F hWfF hWfRest
      have hExt := convex_comb_le_fracKnapsackValue_cons params (standardBusyLB params)
        (le_rfl : (0 : ℝ) ≤ 0) zero_le_one hRem0 ℓ (rest.map Prod.fst) (Or.inl rfl)
      simp only [zero_mul, sub_zero, one_mul, zero_add, List.map_cons] at hExt ⊢
      linarith
    · have hProg := feasibilityMap_ok_fleet_progress params F ℓ hSpeed hRest (hDhMiles ℓ.origin)
        hWfF hWfL hOk
      have hFleetT : stepFleet params s true = (feasibilityMap params F ℓ).nextFleet := by
        rw [stepFleet_def]; rfl
      have hFleetF : stepFleet params s false = F := stepFleet_false params s
      have hRemT0 :
          0 ≤ (K : ℝ) * horizon - ∑ k : Fin K, ((stepFleet params s true) k).availTime := by
        rw [hFleetT]; linarith [sum_availTime_le_horizon hProg.1]
      have hRemTLe : (K : ℝ) * horizon - ∑ k : Fin K, ((stepFleet params s true) k).availTime ≤
          ((K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime) - standardBusyLB params ℓ := by
        rw [hFleetT]; linarith [hProg.2]
      have hFracMono := fracKnapsackValue_mono_cap params (standardBusyLB params) hRemT0 hRemTLe
        (rest.map Prod.fst)
      have ihT := streamValue_feasibilityAware_le_frac params valFn π
        hSpeed hRest hDhCost hDhMiles hOmega rest (stepFleet params s true)
        (by rw [hFleetT]; exact hProg.1) hWfRest
      have ihF := streamValue_feasibilityAware_le_frac params valFn π
        hSpeed hRest hDhCost hDhMiles hOmega rest (stepFleet params s false)
        (by rw [hFleetF]; exact hWfF) hWfRest
      rw [hFleetF] at ihF
      have hRewT : stepReward params s true ≤ freshProfit params ℓ :=
        stepReward_le_freshProfit_of_ok params s hDhCost (hDhMiles ℓ.origin) hOk
      have hExt := convex_comb_le_fracKnapsackValue_cons params (standardBusyLB params)
        hq0 hq1 hRem0 ℓ (rest.map Prod.fst) (Or.inr (le_trans hRemT0 hRemTLe))
      simp only [List.map_cons, stepReward_false, zero_add] at hExt ⊢
      have h1 : q * (stepReward params s true +
          streamValue params valFn π' (stepFleet params s true) rest) ≤
          q * (freshProfit params ℓ +
            fracKnapsackValue params (standardBusyLB params)
              (((K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime) - standardBusyLB params ℓ)
              (rest.map Prod.fst) +
            terminalUpperBound params.terminalWeight valFn K) :=
        mul_le_mul_of_nonneg_left (by dsimp only [π']; linarith) hq0
      have h2 : (1 - q) * streamValue params valFn π' (stepFleet params s false) rest ≤
          (1 - q) * (fracKnapsackValue params (standardBusyLB params)
            ((K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime) (rest.map Prod.fst) +
            terminalUpperBound params.terminalWeight valFn K) :=
        mul_le_mul_of_nonneg_left (by dsimp only [π']; rw [hFleetF]; exact ihF) (by linarith)
      linarith

/-- Pathwise validity of the relaxed full-horizon upper bound `U^R(ξ)`: every closed-loop policy
`π` satisfies `J(π, ξ) ≤ U^R(ξ)` on any horizon-regular scenario `ξ`. -/
theorem scenarioValue_le_relaxedBound {Market : Type*}
    [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (ξ : Scenario Market K) {horizon : ℝ}
    (hSpeed : 0 < params.speed) (hRest : 0 ≤ params.restDuration)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hPen : 0 ≤ params.failurePenalty) (hOmega : 0 ≤ params.terminalWeight)
    (hWfF : IsWellFormedFleet horizon ξ.initFleet)
    (hWfTenders : ∀ p ∈ ξ.tenders, IsWellFormedLoad horizon p.1) :
    scenarioValue params valFn π ξ ≤
      relaxedBound params valFn (standardBusyLB params) ((K : ℝ) * horizon) ξ := by
  rw [relaxedBound_def, min_add]
  refine le_min (scenarioValue_le_posProfit_add_terminal params valFn π ξ
    hDhCost hDhMiles hPen hOmega) ?_
  have hL1 := scenarioValue_feasibilityAware_sub params valFn π ξ
  have hPenNonneg : 0 ≤ params.failurePenalty * expInfeasibleAccepts params π ξ :=
    mul_nonneg hPen (expInfeasibleAccepts_nonneg params π ξ)
  have hAware := streamValue_feasibilityAware_le_frac params valFn π
    hSpeed hRest hDhCost hDhMiles hOmega ξ.tenders ξ.initFleet hWfF hWfTenders
  rw [← scenarioValue_def] at hAware
  have hRemInit0 : 0 ≤ (K : ℝ) * horizon - ∑ k : Fin K, (ξ.initFleet k).availTime := by
    linarith [sum_availTime_le_horizon hWfF]
  have hRemInitLe : (K : ℝ) * horizon - ∑ k : Fin K, (ξ.initFleet k).availTime ≤
      (K : ℝ) * horizon := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦ (hWfF k).1]
  have hFracCap := fracKnapsackValue_mono_cap params (standardBusyLB params)
    hRemInit0 hRemInitLe (ξ.tenders.map Prod.fst)
  linarith

/-- Proposition 2 (`prop:bound`, Validity of the relaxed bound): `V^⋆ ≤ 𝔼_ξ[U^R(ξ)]`. -/
theorem prop_bound_relaxed_validity {Ω Market : Type*}
    [MeasurableSpace Ω] [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) {horizon : ℝ}
    (hSpeed : 0 < params.speed) (hRest : 0 ≤ params.restDuration)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hPen : 0 ≤ params.failurePenalty) (hOmega : 0 ≤ params.terminalWeight)
    (hWf : ∀ ω, IsWellFormedFleet horizon (scenarioOf ω).initFleet ∧
      ∀ p ∈ (scenarioOf ω).tenders, IsWellFormedLoad horizon p.1)
    (hIntPol : ∀ π : Policy Market K,
      Integrable (fun ω ↦ scenarioValue params valFn π (scenarioOf ω)) ℙ)
    (hIntBound : Integrable (fun ω ↦
      relaxedBound params valFn (standardBusyLB params) ((K : ℝ) * horizon) (scenarioOf ω)) ℙ) :
    optimalValue ℙ scenarioOf params valFn ≤
      ∫ ω, relaxedBound params valFn (standardBusyLB params) ((K : ℝ) * horizon)
        (scenarioOf ω) ∂ℙ := by
  have : Nonempty (Policy Market K) := ⟨DetPolicy.toPolicy (fun _ ↦ false)⟩
  rw [optimalValue_def]
  apply ciSup_le
  intro π
  rw [expectedValue_def]
  exact integral_mono (hIntPol π) hIntBound fun ω ↦
    scenarioValue_le_relaxedBound params valFn π (scenarioOf ω)
      hSpeed hRest hDhCost hDhMiles hPen hOmega (hWf ω).1 (hWf ω).2

/-! ### Section 5.2.5: Remark 1 (Decomposition of Looseness) -/

/-- Realized cumulative reward of a deterministic binary action list `acts` starting from `F`. -/
noncomputable def evalActionStream {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (F : FleetState Market K) : List (LoadTender Market × ℝ) → List Bool → ℝ
  | [], _ => terminalReward params.terminalWeight valFn F
  | _, [] => terminalReward params.terminalWeight valFn F
  | (ℓ, t) :: rest, a :: acts =>
    let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    stepReward params s a + evalActionStream params valFn (stepFleet params s a) rest acts

/-- Realized cumulative operating reward (excluding terminal fleet value) of `acts`. -/
noncomputable def evalActionOperating {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market)
    (F : FleetState Market K) : List (LoadTender Market × ℝ) → List Bool → ℝ
  | [], _ => 0
  | _, [] => 0
  | (ℓ, t) :: rest, a :: acts =>
    let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    stepReward params s a + evalActionOperating params (stepFleet params s a) rest acts

/-- Terminal fleet state reached after executing binary action list `acts` from `F`. -/
noncomputable def runActionFleet {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market)
    (F : FleetState Market K) : List (LoadTender Market × ℝ) → List Bool → FleetState Market K
  | [], _ => F
  | _, [] => F
  | (ℓ, t) :: rest, a :: acts =>
    let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    runActionFleet params (stepFleet params s a) rest acts

private lemma evalActionStream_eq_operating_add_terminal {Market : Type*} [DecidableEq Market]
    {K : ℕ} (params : FleetParams Market) (valFn : Market → ℝ) :
    ∀ (F : FleetState Market K) (stream : List (LoadTender Market × ℝ)) (acts : List Bool),
      evalActionStream params valFn F stream acts =
        evalActionOperating params F stream acts +
          terminalReward params.terminalWeight valFn (runActionFleet params F stream acts)
  | F, [], _ => by simp [evalActionStream, evalActionOperating, runActionFleet]
  | F, _ :: _, [] => by simp [evalActionStream, evalActionOperating, runActionFleet]
  | F, (ℓ, t) :: rest, a :: acts => by
    simp only [evalActionStream, evalActionOperating, runActionFleet]
    rw [evalActionStream_eq_operating_add_terminal params valFn _ rest acts]; ring

private lemma exists_max_action_list :
    ∀ (n : ℕ) (f : List Bool → ℝ),
      ∃ acts : List Bool, acts.length = n ∧ ∀ acts' : List Bool, acts'.length = n → f acts' ≤ f acts
  | 0, f => ⟨[], rfl, fun acts' hLen ↦ by cases acts' <;> simp_all⟩
  | n + 1, f => by
    rcases exists_max_action_list n (fun t ↦ f (true :: t)) with ⟨actsT, hLenT, hMaxT⟩
    rcases exists_max_action_list n (fun t ↦ f (false :: t)) with ⟨actsF, hLenF, hMaxF⟩
    by_cases hCmp : f (false :: actsF) ≤ f (true :: actsT)
    · refine ⟨true :: actsT, by simp [hLenT], fun acts' hLen' ↦ ?_⟩
      rcases acts' with _ | ⟨b, rest⟩
      · simp at hLen'
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen'
        cases b <;> [exact le_trans (hMaxF rest hLen') hCmp; exact hMaxT rest hLen']
    · refine ⟨false :: actsF, by simp [hLenF], fun acts' hLen' ↦ ?_⟩
      rcases acts' with _ | ⟨b, rest⟩
      · simp at hLen'
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen'
        cases b <;> [exact hMaxF rest hLen'; exact le_trans (hMaxT rest hLen') (le_of_not_ge hCmp)]

/-- Optimal offline hindsight value `H^{offline}(ξ)` when the full tender sequence `ξ` is known
in advance. -/
noncomputable def offlineOptimalValue {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (ξ : Scenario Market K) : ℝ :=
  sSup { v : ℝ | ∃ acts : List Bool,
    acts.length = ξ.tenders.length ∧
      v = evalActionStream params valFn ξ.initFleet ξ.tenders acts }

lemma offlineOptimalValue_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (ξ : Scenario Market K) :
    offlineOptimalValue params valFn ξ =
      sSup { v : ℝ | ∃ acts : List Bool,
        acts.length = ξ.tenders.length ∧
          v = evalActionStream params valFn ξ.initFleet ξ.tenders acts } := by
  unfold offlineOptimalValue; rfl

/-- An optimal offline deterministic action schedule attaining `offlineOptimalValue`. -/
noncomputable def optimalOfflineActions {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (ξ : Scenario Market K) : List Bool :=
  Classical.choose (exists_max_action_list ξ.tenders.length
    (evalActionStream params valFn ξ.initFleet ξ.tenders))

private lemma optimalOfflineActions_spec {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (ξ : Scenario Market K) :
    (optimalOfflineActions params valFn ξ).length = ξ.tenders.length ∧
      offlineOptimalValue params valFn ξ =
        evalActionStream params valFn ξ.initFleet ξ.tenders
          (optimalOfflineActions params valFn ξ) := by
  have hSpec := Classical.choose_spec (exists_max_action_list ξ.tenders.length
    (evalActionStream params valFn ξ.initFleet ξ.tenders))
  refine ⟨hSpec.1, ?_⟩
  rw [offlineOptimalValue_def]
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨_, hSpec.1, rfl⟩⟩ fun v ⟨a, ha, hv⟩ ↦ hv ▸ hSpec.2 a ha
  · exact le_csSup ⟨_, fun v ⟨a, ha, hv⟩ ↦ hv ▸ hSpec.2 a ha⟩ ⟨_, hSpec.1, rfl⟩

/-- Operating reward component of `offlineOptimalValue` on `ξ`. -/
noncomputable def offlineOperatingValue {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (ξ : Scenario Market K) : ℝ :=
  evalActionOperating params ξ.initFleet ξ.tenders (optimalOfflineActions params valFn ξ)

/-- Terminal fleet reward component `Φ(F^⋆_T)` of `offlineOptimalValue` on `ξ`. -/
noncomputable def offlineTerminalValue {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (ξ : Scenario Market K) : ℝ :=
  terminalReward params.terminalWeight valFn
    (runActionFleet params ξ.initFleet ξ.tenders (optimalOfflineActions params valFn ξ))

/-- Sequence-relaxed hindsight value `H^{seq-relax}(ξ)`: replaces location, sequencing, and HOS
constraints with the integer truck-hour knapsack relaxation while keeping realized terminal
reward. -/
noncomputable def seqRelaxedValue {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (busyLB : LoadTender Market → ℝ) (cap : ℝ) (ξ : Scenario Market K) : ℝ :=
  intKnapsackValue params busyLB cap (ξ.tenders.map Prod.fst) +
    offlineTerminalValue params valFn ξ

/-- Fractional-knapsack operating relaxation `H^{frac}(ξ)`. -/
noncomputable def fracRelaxedOperatingValue {Market : Type*} {K : ℕ}
    (params : FleetParams Market)
    (busyLB : LoadTender Market → ℝ) (cap : ℝ) (ξ : Scenario Market K) : ℝ :=
  min (posProfitOperatingBound params ξ)
    (fracKnapsackValue params busyLB cap (ξ.tenders.map Prod.fst))

/-- Remark 1 (`looseness_decomposition`): exact four-component telescoping decomposition of the
expected looseness `𝔼_ξ[U^R(ξ)] - V^⋆` into information gain, sequencing loss, integrality loss,
and terminal optimism. -/
theorem looseness_decomposition {Ω Market : Type*}
    [MeasurableSpace Ω] [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ)
    (busyLB : LoadTender Market → ℝ) (cap : ℝ)
    (hIntOff : Integrable (fun ω ↦
      offlineOptimalValue params valFn (scenarioOf ω)) ℙ)
    (hIntSeq : Integrable (fun ω ↦
      seqRelaxedValue params valFn busyLB cap (scenarioOf ω)) ℙ)
    (hIntFrac : Integrable (fun ω ↦
      fracRelaxedOperatingValue params busyLB cap (scenarioOf ω)) ℙ)
    (hIntTerm : Integrable (fun ω ↦
      offlineTerminalValue params valFn (scenarioOf ω)) ℙ) :
    (∫ ω, relaxedBound params valFn busyLB cap (scenarioOf ω) ∂ℙ) -
        optimalValue ℙ scenarioOf params valFn =
      ((∫ ω, offlineOptimalValue params valFn (scenarioOf ω) ∂ℙ) -
          optimalValue ℙ scenarioOf params valFn) +
        (∫ ω, (seqRelaxedValue params valFn busyLB cap (scenarioOf ω) -
          offlineOptimalValue params valFn (scenarioOf ω)) ∂ℙ) +
        (∫ ω, ((fracRelaxedOperatingValue params busyLB cap (scenarioOf ω) +
          offlineTerminalValue params valFn (scenarioOf ω)) -
          seqRelaxedValue params valFn busyLB cap (scenarioOf ω)) ∂ℙ) +
        (terminalUpperBound params.terminalWeight valFn K -
          ∫ ω, offlineTerminalValue params valFn (scenarioOf ω) ∂ℙ) := by
  have hIntFracTot : Integrable (fun ω ↦
      fracRelaxedOperatingValue params busyLB cap (scenarioOf ω) +
        offlineTerminalValue params valFn (scenarioOf ω)) ℙ := hIntFrac.add hIntTerm
  rw [integral_sub hIntSeq hIntOff, integral_sub hIntFracTot hIntSeq,
    integral_add hIntFrac hIntTerm]
  have hUR : (∫ ω, relaxedBound params valFn busyLB cap (scenarioOf ω) ∂ℙ) =
      (∫ ω, fracRelaxedOperatingValue params busyLB cap (scenarioOf ω) ∂ℙ) +
        terminalUpperBound params.terminalWeight valFn K := by
    have hEq : (fun ω ↦ relaxedBound params valFn busyLB cap (scenarioOf ω)) =
        (fun ω ↦ fracRelaxedOperatingValue params busyLB cap (scenarioOf ω) +
          terminalUpperBound params.terminalWeight valFn K) := by
      ext ω; rw [relaxedBound_def, fracRelaxedOperatingValue]
    rw [hEq, integral_add hIntFrac (integrable_const _)]; simp
  rw [hUR]; ring

private lemma streamValue_le_offline_aux {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K) :
    ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K),
      streamValue params valFn π F stream ≤
        sSup { v : ℝ | ∃ acts : List Bool,
          acts.length = stream.length ∧
            v = evalActionStream params valFn F stream acts }
  | [], F => by
    rw [streamValue_nil]
    refine le_csSup ⟨terminalReward params.terminalWeight valFn F, fun v ⟨_, _, hv⟩ ↦ ?_⟩
      ⟨[], rfl, by simp [evalActionStream]⟩
    subst hv; simp [evalActionStream]
  | (ℓ, t) :: rest, F => by
    rw [streamValue_cons]; dsimp only
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    set q := π.acceptProb s
    rcases exists_max_action_list rest.length
      (evalActionStream params valFn (stepFleet params s true) rest) with
      ⟨actsT, hLenT, hMaxT⟩
    rcases exists_max_action_list rest.length
      (evalActionStream params valFn (stepFleet params s false) rest) with
      ⟨actsF, hLenF, hMaxF⟩
    have hSupT : sSup { v : ℝ | ∃ acts : List Bool,
        acts.length = rest.length ∧
          v = evalActionStream params valFn (stepFleet params s true) rest acts } ≤
        evalActionStream params valFn (stepFleet params s true) rest actsT :=
      csSup_le ⟨_, ⟨actsT, hLenT, rfl⟩⟩ fun v ⟨a, ha, hv⟩ ↦ hv ▸ hMaxT a ha
    have hSupF : sSup { v : ℝ | ∃ acts : List Bool,
        acts.length = rest.length ∧
          v = evalActionStream params valFn (stepFleet params s false) rest acts } ≤
        evalActionStream params valFn (stepFleet params s false) rest actsF :=
      csSup_le ⟨_, ⟨actsF, hLenF, rfl⟩⟩ fun v ⟨a, ha, hv⟩ ↦ hv ▸ hMaxF a ha
    rcases exists_max_action_list ((ℓ, t) :: rest).length
      (evalActionStream params valFn F ((ℓ, t) :: rest)) with ⟨actsAll, _, hMaxAll⟩
    have hBddAll : BddAbove { v : ℝ | ∃ acts : List Bool,
        acts.length = ((ℓ, t) :: rest).length ∧
          v = evalActionStream params valFn F ((ℓ, t) :: rest) acts } :=
      ⟨_, fun v ⟨a, ha, hv⟩ ↦ hv ▸ hMaxAll a ha⟩
    have hBranchT : stepReward params s true +
        streamValue params valFn π (stepFleet params s true) rest ≤
        sSup { v : ℝ | ∃ acts : List Bool,
          acts.length = ((ℓ, t) :: rest).length ∧
            v = evalActionStream params valFn F ((ℓ, t) :: rest) acts } := by
      have hMem : stepReward params s true +
          evalActionStream params valFn (stepFleet params s true) rest actsT ∈
          { v : ℝ | ∃ acts : List Bool,
            acts.length = ((ℓ, t) :: rest).length ∧
              v = evalActionStream params valFn F ((ℓ, t) :: rest) acts } :=
        ⟨true :: actsT, by simp [hLenT], by dsimp only [s]; simp [evalActionStream]⟩
      have hStep := add_le_add_right
        (le_trans (streamValue_le_offline_aux params valFn π rest (stepFleet params s true)) hSupT)
        (stepReward params s true)
      exact le_trans hStep (le_csSup hBddAll hMem)
    have hBranchF : stepReward params s false +
        streamValue params valFn π (stepFleet params s false) rest ≤
        sSup { v : ℝ | ∃ acts : List Bool,
          acts.length = ((ℓ, t) :: rest).length ∧
            v = evalActionStream params valFn F ((ℓ, t) :: rest) acts } := by
      have hMem : stepReward params s false +
          evalActionStream params valFn (stepFleet params s false) rest actsF ∈
          { v : ℝ | ∃ acts : List Bool,
            acts.length = ((ℓ, t) :: rest).length ∧
              v = evalActionStream params valFn F ((ℓ, t) :: rest) acts } :=
        ⟨false :: actsF, by simp [hLenF], by dsimp only [s]; simp [evalActionStream]⟩
      have hStep := add_le_add_right
        (le_trans (streamValue_le_offline_aux params valFn π rest (stepFleet params s false)) hSupF)
        (stepReward params s false)
      exact le_trans hStep (le_csSup hBddAll hMem)
    nlinarith [π.nonneg s, π.le_one s]

private lemma fin_sum_cons {α : Type*} (hd : α) (tl : List α) (b₀ : Bool)
    (bRest : Fin tl.length → Bool) (f : α → ℝ) :
    (∑ i : Fin (hd :: tl).length,
      if Fin.cons (α := fun _ ↦ Bool) b₀ bRest i = true then f (hd :: tl)[i] else 0) =
      (if b₀ = true then f hd else 0) +
        ∑ i : Fin tl.length, if bRest i = true then f tl[i] else 0 := by
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]; simp

private lemma exists_fin_map_fst {α β : Type*} (l : List (α × β)) (b : Fin l.length → Bool) :
    ∃ b' : Fin (l.map Prod.fst).length → Bool,
      ∀ (g : α → ℝ),
        (∑ i : Fin (l.map Prod.fst).length,
          if b' i = true then g (l.map Prod.fst)[i] else 0) =
          ∑ i : Fin l.length, if b i = true then g l[i].1 else 0 := by
  induction l with
  | nil => exact ⟨fun i ↦ Fin.elim0 i, fun g ↦ by simp⟩
  | cons hd tl ih =>
    rcases ih (fun i ↦ b i.succ) with ⟨bRest, hRest⟩
    refine ⟨Fin.cons (b 0) bRest, fun g ↦ ?_⟩
    change (∑ x : Fin ((tl.map Prod.fst).length + 1),
      if Fin.cons (α := fun _ ↦ Bool) (b 0) bRest x = true then
        g (hd.1 :: tl.map Prod.fst)[x] else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simpa using hRest g

private lemma actionOperating_le_intKnapsack_aux {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) {horizon : ℝ}
    (hSpeed : 0 < params.speed) (hRest : 0 ≤ params.restDuration)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hPen : 0 ≤ params.failurePenalty) :
    ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K) (acts : List Bool),
      IsWellFormedFleet horizon F →
      (∀ p ∈ stream, IsWellFormedLoad horizon p.1) →
      acts.length = stream.length →
      ∃ b : Fin stream.length → Bool,
        (∑ i : Fin stream.length, if b i then standardBusyLB params stream[i].1 else 0) ≤
          (K : ℝ) * horizon - ∑ k : Fin K, (F k).availTime ∧
        evalActionOperating params F stream acts ≤
          ∑ i : Fin stream.length, if b i then freshProfit params stream[i].1 else 0
  | [], F, acts, hWfF, _, _ => by
    refine ⟨fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
      linarith [sum_availTime_le_horizon hWfF]
    · cases acts <;> simp [evalActionOperating]
  | (ℓ, t) :: rest, F, [], _, _, hLen => by simp at hLen
  | (ℓ, t) :: rest, F, a :: acts, hWfF, hWfStream, hLen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    have hWfL : IsWellFormedLoad horizon ℓ := hWfStream (ℓ, t) List.mem_cons_self
    have hWfRest : ∀ p ∈ rest, IsWellFormedLoad horizon p.1 :=
      fun p hp ↦ hWfStream p (List.mem_cons_of_mem _ hp)
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    cases a
    · rcases actionOperating_le_intKnapsack_aux params hSpeed hRest hDhCost hDhMiles hPen
        rest F acts hWfF hWfRest hLen with ⟨bRest, hCapRest, hObjRest⟩
      refine ⟨Fin.cons false bRest, ?_, ?_⟩
      · rw [fin_sum_cons (f := fun p : LoadTender Market × ℝ ↦ standardBusyLB params p.1)]
        simpa using hCapRest
      · rw [fin_sum_cons (f := fun p : LoadTender Market × ℝ ↦ freshProfit params p.1)]
        simp only [evalActionOperating, stepReward_false, stepFleet_false, zero_add,
          Bool.false_eq_true, ↓reduceIte]
        exact hObjRest
    · cases hOk : (feasibilityMap params F ℓ).ok
      · rcases actionOperating_le_intKnapsack_aux params hSpeed hRest hDhCost hDhMiles hPen
          rest F acts hWfF hWfRest hLen with ⟨bRest, hCapRest, hObjRest⟩
        refine ⟨Fin.cons false bRest, ?_, ?_⟩
        · rw [fin_sum_cons (f := fun p : LoadTender Market × ℝ ↦ standardBusyLB params p.1)]
          simpa using hCapRest
        · have hFleetT : stepFleet params s true = F :=
            stepFleet_eq_of_infeasible params s hOk true
          have hRewT : stepReward params s true = -params.failurePenalty :=
            stepReward_true_of_infeasible params s hOk
          rw [fin_sum_cons (f := fun p : LoadTender Market × ℝ ↦ freshProfit params p.1)]
          simp only [evalActionOperating, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [hRewT, hFleetT]
          linarith
      · have hProg := feasibilityMap_ok_fleet_progress params F ℓ hSpeed hRest (hDhMiles ℓ.origin)
          hWfF hWfL hOk
        have hFleetT : stepFleet params s true = (feasibilityMap params F ℓ).nextFleet := by
          rw [stepFleet_def]; rfl
        rcases actionOperating_le_intKnapsack_aux params hSpeed hRest hDhCost hDhMiles hPen
          rest (stepFleet params s true) acts (by rw [hFleetT]; exact hProg.1) hWfRest hLen with
          ⟨bRest, hCapRest, hObjRest⟩
        refine ⟨Fin.cons true bRest, ?_, ?_⟩
        · rw [fin_sum_cons (f := fun p : LoadTender Market × ℝ ↦ standardBusyLB params p.1)]
          simp only [↓reduceIte]; rw [hFleetT] at hCapRest; linarith [hProg.2]
        · have hRewT := stepReward_le_freshProfit_of_ok params s hDhCost (hDhMiles ℓ.origin) hOk
          rw [fin_sum_cons (f := fun p : LoadTender Market × ℝ ↦ freshProfit params p.1)]
          simp only [evalActionOperating, ↓reduceIte]; linarith

/-- Non-negativity of all four looseness components in Remark 1:
(1) information gain `𝔼[H^{offline}] - V^⋆ ≥ 0`,
(2) sequencing loss `𝔼[H^{seq-relax} - H^{offline}] ≥ 0`,
(3) integrality loss `𝔼[(H^{frac} + Φ(F^⋆_T)) - H^{seq-relax}] ≥ 0`, and
(4) terminal optimism `Φ^{max} - 𝔼[Φ(F^⋆_T)] ≥ 0`. -/
theorem looseness_terms_nonneg {Ω Market : Type*}
    [MeasurableSpace Ω] [Fintype Market] [Nonempty Market] [DecidableEq Market] {K : ℕ}
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) {horizon : ℝ}
    (hHorizon : 0 ≤ horizon)
    (hSpeed : 0 < params.speed) (hRest : 0 ≤ params.restDuration)
    (hDhCost : 0 ≤ params.deadheadCostPerMile) (hDhMiles : ∀ m, 0 ≤ params.deadheadMiles m)
    (hPen : 0 ≤ params.failurePenalty) (hOmega : 0 ≤ params.terminalWeight)
    (hWf : ∀ ω, IsWellFormedFleet horizon (scenarioOf ω).initFleet ∧
      ∀ p ∈ (scenarioOf ω).tenders, IsWellFormedLoad horizon p.1)
    (hIntPol : ∀ π : Policy Market K,
      Integrable (fun ω ↦ scenarioValue params valFn π (scenarioOf ω)) ℙ)
    (hIntOff : Integrable (fun ω ↦
      offlineOptimalValue params valFn (scenarioOf ω)) ℙ)
    (hIntTerm : Integrable (fun ω ↦
      offlineTerminalValue params valFn (scenarioOf ω)) ℙ) :
    0 ≤ (∫ ω, offlineOptimalValue params valFn (scenarioOf ω) ∂ℙ) -
          optimalValue ℙ scenarioOf params valFn ∧
      0 ≤ (∫ ω, (seqRelaxedValue params valFn (standardBusyLB params) ((K : ℝ) * horizon)
          (scenarioOf ω) - offlineOptimalValue params valFn (scenarioOf ω)) ∂ℙ) ∧
      0 ≤ (∫ ω, ((fracRelaxedOperatingValue params (standardBusyLB params) ((K : ℝ) * horizon)
          (scenarioOf ω) + offlineTerminalValue params valFn (scenarioOf ω)) -
          seqRelaxedValue params valFn (standardBusyLB params) ((K : ℝ) * horizon)
            (scenarioOf ω)) ∂ℙ) ∧
      0 ≤ terminalUpperBound params.terminalWeight valFn K -
            ∫ ω, offlineTerminalValue params valFn (scenarioOf ω) ∂ℙ := by
  have : Nonempty (Policy Market K) := ⟨DetPolicy.toPolicy (fun _ ↦ false)⟩
  have hCap0 : 0 ≤ (K : ℝ) * horizon := mul_nonneg (Nat.cast_nonneg K) hHorizon
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices hLe : optimalValue ℙ scenarioOf params valFn ≤
        ∫ ω, offlineOptimalValue params valFn (scenarioOf ω) ∂ℙ by linarith
    rw [optimalValue_def]
    apply ciSup_le
    intro π
    rw [expectedValue_def]
    apply integral_mono (hIntPol π) hIntOff
    intro ω; dsimp only; rw [scenarioValue_def, offlineOptimalValue_def]
    exact streamValue_le_offline_aux params valFn π (scenarioOf ω).tenders (scenarioOf ω).initFleet
  · apply integral_nonneg; intro ω; simp only [Pi.zero_apply]
    have hActSpec := optimalOfflineActions_spec params valFn (scenarioOf ω)
    have hDecomp : offlineOptimalValue params valFn (scenarioOf ω) =
        offlineOperatingValue params valFn (scenarioOf ω) +
          offlineTerminalValue params valFn (scenarioOf ω) := by
      rw [hActSpec.2, evalActionStream_eq_operating_add_terminal, offlineOperatingValue,
        offlineTerminalValue]
    rcases actionOperating_le_intKnapsack_aux params hSpeed hRest hDhCost hDhMiles hPen
      (scenarioOf ω).tenders (scenarioOf ω).initFleet
      (optimalOfflineActions params valFn (scenarioOf ω))
      (hWf ω).1 (hWf ω).2 hActSpec.1 with ⟨b, hCapB, hObjB⟩
    have hRemLe : (K : ℝ) * horizon - ∑ k : Fin K, ((scenarioOf ω).initFleet k).availTime ≤
        (K : ℝ) * horizon := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
        ((hWf ω).1 k).1]
    have hIntLe : offlineOperatingValue params valFn (scenarioOf ω) ≤
        intKnapsackValue params (standardBusyLB params) ((K : ℝ) * horizon)
          ((scenarioOf ω).tenders.map Prod.fst) := by
      rw [offlineOperatingValue, intKnapsackValue_def]
      rcases exists_fin_map_fst (scenarioOf ω).tenders b with ⟨bMap, hbMap⟩
      refine le_trans hObjB (le_csSup ?_ ⟨bMap, ?_, ?_⟩)
      · refine ⟨∑ i : Fin ((scenarioOf ω).tenders.map Prod.fst).length,
            max (freshProfit params ((scenarioOf ω).tenders.map Prod.fst)[i]) 0, ?_⟩
        rintro v ⟨a, _, rfl⟩
        exact Finset.sum_le_sum fun i _ ↦ by
          split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      · rw [hbMap (standardBusyLB params)]; exact le_trans hCapB hRemLe
      · rw [hbMap (freshProfit params)]
    dsimp only [seqRelaxedValue]; linarith
  · apply integral_nonneg; intro ω; simp only [Pi.zero_apply]
    have hIntFrac := intKnapsackValue_le_fracKnapsackValue params (standardBusyLB params) hCap0
      ((scenarioOf ω).tenders.map Prod.fst)
    have hIntPos := le_trans hIntFrac
      (fracKnapsackValue_le_posProfit params (standardBusyLB params) hCap0 (scenarioOf ω))
    dsimp only [seqRelaxedValue, fracRelaxedOperatingValue]; linarith [le_min hIntPos hIntFrac]
  · have hLe : (∫ ω, offlineTerminalValue params valFn (scenarioOf ω) ∂ℙ) ≤
        terminalUpperBound params.terminalWeight valFn K := by
      calc (∫ ω, offlineTerminalValue params valFn (scenarioOf ω) ∂ℙ)
        _ ≤ ∫ _ : Ω, terminalUpperBound params.terminalWeight valFn K ∂ℙ :=
            integral_mono hIntTerm (integrable_const _) fun ω ↦
              terminalReward_le_terminalUpperBound params.terminalWeight valFn _ hOmega
        _ = terminalUpperBound params.terminalWeight valFn K := by simp
    linarith

/-! ### Non-Vacuity Check -/

/-- Concrete 2-market, 2-truck scenario witness verifying `scenarioValue ≤ relaxedBound` and
strictly positive terminal looseness. -/
theorem hindsightBounds_nonvacuity_witness :
    let params : FleetParams (Fin 2) :=
      { deadheadMiles := fun _ ↦ 0
        speed := 50
        maxDrive := 11
        maxDuty := 14
        restDuration := 10
        deadheadCostPerMile := 1.5
        yardCostPerHour := 25
        failurePenalty := 10
        terminalWeight := 0.25
        terminalScale := 100 }
    let valFn : Fin 2 → ℝ := fun m ↦ if m = 0 then 40 else 100
    let F0 : FleetState (Fin 2) 2 :=
      fun k ↦ if k = 0 then ⟨0, 0, 11, 14⟩ else ⟨1, 0, 11, 14⟩
    let load1 : LoadTender (Fin 2) :=
      { origin := 0, dest := 1, price := 500, linehaulCost := 200, mileage := 100,
        pickupEarliest := 0, pickupLatest := 2, deliveryEarliest := 1, deliveryLatest := 9,
        pickupYardDelay := 0.5, deliveryYardDelay := 0.5 }
    let load2 : LoadTender (Fin 2) :=
      { origin := 0, dest := 1, price := 400, linehaulCost := 150, mileage := 100,
        pickupEarliest := 0, pickupLatest := 1, deliveryEarliest := 1, deliveryLatest := 9,
        pickupYardDelay := 0.5, deliveryYardDelay := 0.5 }
    let ξ : Scenario (Fin 2) 2 := { initFleet := F0, tenders := [(load1, 0), (load2, 0.5)] }
    let rejectAll : DetPolicy (Fin 2) 2 := fun _ ↦ false
    scenarioValue params valFn rejectAll.toPolicy ξ ≤
      relaxedBound params valFn (standardBusyLB params) ((2 : ℝ) * 10) ξ ∧
      terminalReward params.terminalWeight valFn F0 <
        terminalUpperBound params.terminalWeight valFn 2 := by
  intro params valFn F0 load1 load2 ξ rejectAll
  have hWfF : IsWellFormedFleet 10 F0 := by
    intro k; fin_cases k <;> simp [F0]
  have hWfTenders : ∀ p ∈ ξ.tenders, IsWellFormedLoad 10 p.1 := by
    intro p hp
    simp only [ξ, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hBound := scenarioValue_le_relaxedBound params valFn rejectAll.toPolicy ξ (horizon := 10)
    (by norm_num [params]) (by norm_num [params]) (by norm_num [params])
    (fun _ ↦ by norm_num [params]) (by norm_num [params]) (by norm_num [params])
    hWfF hWfTenders
  refine ⟨hBound, ?_⟩
  rw [terminalReward_def, terminalUpperBound_def, maxMarketValue_def]
  have hMaxGe : (100 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty valFn :=
    Finset.le_sup' valFn (Finset.mem_univ (1 : Fin 2))
  simp only [Fin.sum_univ_two, F0, valFn, params]
  norm_num
  linarith

end

end Papers.arxiv_2607_07343
