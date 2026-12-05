module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron da Silva Bezerra, Francisco Márcio
   Barboza, "Hybridizing 0/1 Knapsack and Priority-Aware TSP for Vehicle Routing: an Applied
   Variant of the TSP with Profits", arXiv:2610.36526 (v1), https://arxiv.org/abs/2610.36526v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Priority-Weighted 0/1 Knapsack, Exact Dynamic Programming, and Exponent Sensitivity

This module formalizes the customer model, priority-weighted 0/1 Knapsack formulation, exact
descending-sweep dynamic programming solver with backtracking, greedy density-ordering baselines,
and priority-exponent sensitivity analysis from `arXiv:2610.36526v1` under standard Lean axioms:

- **Priority levels and planar customer model**: discrete priority carrier `PriorityLevel` taking
  values in `{1, 2, 3}`, planar positions in `EuclideanSpace ℝ (Fin 2)` with Euclidean metric
  `planeDist`, and customer records `Customer` with positive order weights and values.
- **Priority-weighted 0/1 Knapsack**: item priority valuation `v_i * p_i ^ q`, quadratic (`9 : 1`)
  and linear (`3 : 1`) amplification ratios, monotonicity in `q`, subset and `{0, 1}` binary-vector
  formulations with a bundled equivalence preserving weight, revenue, and objective, and existence
  of optimal selections.
- **Exact dynamic programming with descending sweep and backtracking**: capacity-descending Bellman
  updates (`knapsackDPTable`), boolean decision table (`knapsackDPKeep`), and descending-index
  backtracking (`knapsackDPSelect`), together with unconditional proofs of capacity feasibility,
  exact objective agreement with `dp[C]`, and global optimality over all capacity-feasible subsets.
- **Greedy baselines and exponent sensitivity**: nonincreasing score-to-weight greedy selection
  (`greedyKnapsackByScore`, `greedyKnapsackClassical`, `greedyKnapsackPriority`), feasibility and
  upper bound by exact DP, strict suboptimality witness, and concrete Euclidean customer witnesses
  exhibiting the `q = 1`, `q = 2`, and `q = 3` selection regimes.

## Main declarations

- `Papers.arxiv_2610_36526.PriorityLevel`, `Papers.arxiv_2610_36526.PlanePos`,
  `Papers.arxiv_2610_36526.planePoint`, `Papers.arxiv_2610_36526.planeDist`,
  `Papers.arxiv_2610_36526.Customer`: priority levels, Euclidean plane coordinates, and customer
  records.
- `Papers.arxiv_2610_36526.itemPriorityValue`,
  `Papers.arxiv_2610_36526.itemPriorityValue_ratio_sq`,
  `Papers.arxiv_2610_36526.itemPriorityValue_ratio_linear`,
  `Papers.arxiv_2610_36526.knapsackTotalWeight`, `Papers.arxiv_2610_36526.knapsackRevenue`,
  `Papers.arxiv_2610_36526.knapsackObjective`, `Papers.arxiv_2610_36526.IsKnapsackFeasible`,
  `Papers.arxiv_2610_36526.IsKnapsackOptimal`, `Papers.arxiv_2610_36526.knapsackBinaryEquiv`,
  `Papers.arxiv_2610_36526.exists_isKnapsackOptimal`: priority-weighted 0/1 Knapsack problem and
  subset/binary-vector equivalence.
- `Papers.arxiv_2610_36526.knapsackDPTable`, `Papers.arxiv_2610_36526.knapsackDPKeep`,
  `Papers.arxiv_2610_36526.knapsackDPSelect`,
  `Papers.arxiv_2610_36526.knapsackDPSelect_weight_le`,
  `Papers.arxiv_2610_36526.knapsackDPSelect_sum_eq`,
  `Papers.arxiv_2610_36526.sum_le_knapsackDPTable`,
  `Papers.arxiv_2610_36526.customerKnapsackDP`,
  `Papers.arxiv_2610_36526.customerKnapsackDP_isKnapsackOptimal`: exact descending-sweep DP and
  backtracking optimality theorems.
- `Papers.arxiv_2610_36526.greedyKnapsackByScore`,
  `Papers.arxiv_2610_36526.greedyKnapsackClassical`,
  `Papers.arxiv_2610_36526.greedyKnapsackPriority`,
  `Papers.arxiv_2610_36526.knapsackObjective_greedy_le_dp`,
  `Papers.arxiv_2610_36526.exists_greedy_strictly_suboptimal`,
  `Papers.arxiv_2610_36526.exists_exponent_sensitivity_linear_vs_quadratic`,
  `Papers.arxiv_2610_36526.exists_exponent_sensitivity_cubic_revenue_loss`: greedy baselines and
  priority-exponent sensitivity witnesses.

## Source correspondence

- Notation and customer carrier: `templateArxiv.tex`, Section 3.1.
- Priority-weighted 0/1 Knapsack: `templateArxiv.tex`, Section 3.2.
- Dynamic programming recurrence and algorithm: `templateArxiv.tex`, Section 3.3
  and Section 4.1.
- Greedy baseline protocol: `templateArxiv.tex`, Section 5.2.
- Priority exponent sensitivity: `templateArxiv.tex`, Section 6.2.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

namespace Papers.arxiv_2610_36526

/-! ### Priority levels and planar customer carrier -/

section CustomerCarrier

/-- Service priority tier of an order: `low` (`1`), `medium` (`2`), or `high` (`3`). -/
inductive PriorityLevel : Type
  | low : PriorityLevel
  | medium : PriorityLevel
  | high : PriorityLevel
  deriving DecidableEq, Repr, Inhabited

/-- Enumeration of all three priority levels as a `Fintype`. -/
instance instFintypePriorityLevel : Fintype PriorityLevel where
  elems := {.low, .medium, .high}
  complete p := by cases p <;> simp

/-- Integer encoding `p_i ∈ {1, 2, 3}` of a `PriorityLevel`. -/
def PriorityLevel.val : PriorityLevel → ℕ
  | .low => 1
  | .medium => 2
  | .high => 3

/-- Definitional unfolding of `PriorityLevel.val`. -/
theorem PriorityLevel.val_def (p : PriorityLevel) :
    p.val = match p with | .low => 1 | .medium => 2 | .high => 3 := rfl

@[simp, grind =] theorem PriorityLevel.val_low : PriorityLevel.low.val = 1 := rfl
@[simp, grind =] theorem PriorityLevel.val_medium : PriorityLevel.medium.val = 2 := rfl
@[simp, grind =] theorem PriorityLevel.val_high : PriorityLevel.high.val = 3 := rfl

/-- Distinct priority levels have distinct integer encodings. -/
theorem PriorityLevel.val_injective : Function.Injective PriorityLevel.val := by
  intro p₁ p₂ h; cases p₁ <;> cases p₂ <;> simp_all

@[simp] theorem PriorityLevel.val_pos (p : PriorityLevel) : 0 < p.val := by cases p <;> decide
@[simp] theorem PriorityLevel.one_le_val (p : PriorityLevel) : 1 ≤ p.val := by cases p <;> decide
@[simp] theorem PriorityLevel.val_le_three (p : PriorityLevel) : p.val ≤ 3 := by cases p <;> decide

/-- Every priority level encodes into `{1, 2, 3}`. -/
theorem PriorityLevel.mem_prioritySet (p : PriorityLevel) :
    p.val ∈ ({1, 2, 3} : Finset ℕ) := by cases p <;> decide

/-- Characterization of `{1, 2, 3}` as the exact image of `PriorityLevel.val`. -/
theorem PriorityLevel.mem_prioritySet_iff (k : ℕ) :
    k ∈ ({1, 2, 3} : Finset ℕ) ↔ ∃ p : PriorityLevel, p.val = k := by
  constructor
  · intro hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨.low, rfl⟩
    · exact ⟨.medium, rfl⟩
    · exact ⟨.high, rfl⟩
  · rintro ⟨p, rfl⟩; exact p.mem_prioritySet

/-- Real-valued priority encoding `(p.val : ℝ)` used in real exponentiation `p_i ^ q`. -/
def PriorityLevel.toReal (p : PriorityLevel) : ℝ := (p.val : ℝ)

/-- Definitional unfolding of `PriorityLevel.toReal`. -/
theorem PriorityLevel.toReal_def (p : PriorityLevel) : p.toReal = (p.val : ℝ) := rfl

@[simp, grind =]
theorem PriorityLevel.toReal_low : PriorityLevel.low.toReal = 1 := by simp [PriorityLevel.toReal]

@[simp, grind =]
theorem PriorityLevel.toReal_medium : PriorityLevel.medium.toReal = 2 := by
  simp [PriorityLevel.toReal]

@[simp, grind =]
theorem PriorityLevel.toReal_high : PriorityLevel.high.toReal = 3 := by simp [PriorityLevel.toReal]

@[simp]
theorem PriorityLevel.toReal_pos (p : PriorityLevel) : 0 < p.toReal := by
  cases p <;> norm_num [PriorityLevel.toReal]

theorem PriorityLevel.toReal_nonneg (p : PriorityLevel) : 0 ≤ p.toReal := p.toReal_pos.le

@[simp]
theorem PriorityLevel.one_le_toReal (p : PriorityLevel) : 1 ≤ p.toReal := by
  cases p <;> norm_num [PriorityLevel.toReal]

@[simp]
theorem PriorityLevel.toReal_le_three (p : PriorityLevel) : p.toReal ≤ 3 := by
  cases p <;> norm_num [PriorityLevel.toReal]

/-- A priority level has `1 < p.toReal` if and only if it is strictly above `low`. -/
@[simp]
theorem PriorityLevel.one_lt_toReal_iff (p : PriorityLevel) : 1 < p.toReal ↔ p ≠ .low := by
  cases p <;> norm_num [PriorityLevel.toReal]

/-- Geographic position carrier in the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev PlanePos : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePoint (x y : ℝ) : PlanePos := !₂[x, y]

/-- Definitional unfolding of `planePoint`. -/
theorem planePoint_def (x y : ℝ) : planePoint x y = !₂[x, y] := rfl

@[simp, grind =] theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp, grind =] theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

/-- Coordinate constructor `planePoint` is injective in both coordinates. -/
theorem planePoint_injective {x₁ y₁ x₂ y₂ : ℝ}
    (h : planePoint x₁ y₁ = planePoint x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by simpa using congrArg (fun p : PlanePos ↦ p 0) h,
   by simpa using congrArg (fun p : PlanePos ↦ p 1) h⟩

/-- Euclidean distance between two planar points in `PlanePos`. -/
noncomputable def planeDist (u v : PlanePos) : ℝ := dist u v

/-- Definitional unfolding of `planeDist` as the `EuclideanSpace ℝ (Fin 2)` metric `dist`. -/
theorem planeDist_def (u v : PlanePos) : planeDist u v = dist u v := rfl

/-- Simplification bridge from `planeDist` to `dist` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem planeDist_eq_dist (u v : PlanePos) : planeDist u v = dist u v := rfl

theorem planeDist_self (u : PlanePos) : planeDist u u = 0 := dist_self u
theorem planeDist_comm (u v : PlanePos) : planeDist u v = planeDist v u := dist_comm u v
theorem planeDist_nonneg (u v : PlanePos) : 0 ≤ planeDist u v := dist_nonneg

theorem planeDist_triangle (u v w : PlanePos) :
    planeDist u w ≤ planeDist u v + planeDist v w :=
  dist_triangle u v w

/-- Explicit coordinate formula `√((u₀ - v₀)² + (u₁ - v₁)²)` for `planeDist`. -/
theorem planeDist_eq_sqrt (u v : PlanePos) :
    planeDist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [planeDist_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Explicit coordinate formula for `planeDist` between two `planePoint` pairs. -/
theorem planeDist_planePoint (x₁ y₁ x₂ y₂ : ℝ) :
    planeDist (planePoint x₁ y₁) (planePoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [planeDist_eq_sqrt]
  simp

/-- A candidate customer order with planar position, priority tier, and order weight and value. -/
@[ext]
structure Customer : Type where
  /-- Geographic coordinates `(x_i, y_i)` in `EuclideanSpace ℝ (Fin 2)`. -/
  pos : PlanePos
  /-- Service priority `p_i ∈ {1, 2, 3}`. -/
  priority : PriorityLevel
  /-- Order weight `w_i` (in kg). -/
  weight : ℝ
  /-- Order monetary value `v_i`. -/
  value : ℝ

/-- Standing positivity predicate (`w_i > 0` and `v_i > 0`) for a customer order. -/
def Customer.IsPositive (c : Customer) : Prop :=
  0 < c.weight ∧ 0 < c.value

@[simp, grind =]
theorem Customer.isPositive_iff {c : Customer} :
    c.IsPositive ↔ 0 < c.weight ∧ 0 < c.value := Iff.rfl

theorem Customer.IsPositive.weight_pos {c : Customer} (hc : c.IsPositive) : 0 < c.weight := hc.1
theorem Customer.IsPositive.value_pos {c : Customer} (hc : c.IsPositive) : 0 < c.value := hc.2

theorem Customer.IsPositive.weight_nonneg {c : Customer} (hc : c.IsPositive) : 0 ≤ c.weight :=
  hc.1.le

theorem Customer.IsPositive.value_nonneg {c : Customer} (hc : c.IsPositive) : 0 ≤ c.value :=
  hc.2.le

theorem Customer.IsPositive.weight_ne_zero {c : Customer} (hc : c.IsPositive) : c.weight ≠ 0 :=
  hc.1.ne'

theorem Customer.IsPositive.value_ne_zero {c : Customer} (hc : c.IsPositive) : c.value ≠ 0 :=
  hc.2.ne'

/-- Constructs a `Customer` from planar coordinates `(x, y)`, priority, weight, and value. -/
noncomputable def mkCustomer (x y : ℝ) (p : PriorityLevel) (w v : ℝ) : Customer where
  pos := planePoint x y
  priority := p
  weight := w
  value := v

@[simp]
theorem mkCustomer_pos (x y : ℝ) (p : PriorityLevel) (w v : ℝ) :
    (mkCustomer x y p w v).pos = planePoint x y := rfl

@[simp]
theorem mkCustomer_priority (x y : ℝ) (p : PriorityLevel) (w v : ℝ) :
    (mkCustomer x y p w v).priority = p := rfl

@[simp]
theorem mkCustomer_weight (x y : ℝ) (p : PriorityLevel) (w v : ℝ) :
    (mkCustomer x y p w v).weight = w := rfl

@[simp]
theorem mkCustomer_value (x y : ℝ) (p : PriorityLevel) (w v : ℝ) :
    (mkCustomer x y p w v).value = v := rfl

theorem mkCustomer_isPositive (x y : ℝ) (p : PriorityLevel) {w v : ℝ}
    (hw : 0 < w) (hv : 0 < v) : (mkCustomer x y p w v).IsPositive :=
  ⟨hw, hv⟩

end CustomerCarrier

/-! ### Priority-weighted 0/1 Knapsack formulation -/

section PriorityKnapsack

/-- Priority-weighted item contribution `v_i * p_i ^ q` for a customer `c` and exponent `q`. -/
noncomputable def itemPriorityValue (c : Customer) (q : ℝ) : ℝ :=
  c.value * c.priority.toReal ^ q

/-- Definitional unfolding of `itemPriorityValue`. -/
theorem itemPriorityValue_def (c : Customer) (q : ℝ) :
    itemPriorityValue c q = c.value * c.priority.toReal ^ q := rfl

/-- Every positive-value customer has strictly positive priority-weighted value. -/
theorem itemPriorityValue_pos {c : Customer} (hv : 0 < c.value) (q : ℝ) :
    0 < itemPriorityValue c q :=
  mul_pos hv (Real.rpow_pos_of_pos c.priority.toReal_pos q)

theorem itemPriorityValue_nonneg {c : Customer} (hv : 0 ≤ c.value) (q : ℝ) :
    0 ≤ itemPriorityValue c q :=
  mul_nonneg hv (Real.rpow_nonneg c.priority.toReal_nonneg q)

@[simp, grind =]
theorem itemPriorityValue_zero (c : Customer) : itemPriorityValue c 0 = c.value := by
  simp [itemPriorityValue]

@[simp, grind =]
theorem itemPriorityValue_one (c : Customer) :
    itemPriorityValue c 1 = c.value * c.priority.toReal := by
  simp [itemPriorityValue]

@[simp, grind =]
theorem itemPriorityValue_two (c : Customer) :
    itemPriorityValue c 2 = c.value * c.priority.toReal ^ 2 := by
  rw [itemPriorityValue_def, Real.rpow_two]

@[simp, grind =]
theorem itemPriorityValue_three (c : Customer) :
    itemPriorityValue c 3 = c.value * c.priority.toReal ^ 3 := by
  rw [itemPriorityValue_def]; norm_cast

/-- Low-priority customers (`p = 1`) contribute `v_i` regardless of the exponent `q`. -/
@[simp]
theorem itemPriorityValue_of_low {c : Customer} (hp : c.priority = .low) (q : ℝ) :
    itemPriorityValue c q = c.value := by simp [itemPriorityValue, hp]

/-- Medium-priority customers (`p = 2`) contribute `v_i * 2 ^ q`. -/
theorem itemPriorityValue_of_medium {c : Customer} (hp : c.priority = .medium) (q : ℝ) :
    itemPriorityValue c q = c.value * (2 : ℝ) ^ q := by simp [itemPriorityValue, hp]

/-- High-priority customers (`p = 3`) contribute `v_i * 3 ^ q`. -/
theorem itemPriorityValue_of_high {c : Customer} (hp : c.priority = .high) (q : ℝ) :
    itemPriorityValue c q = c.value * (3 : ℝ) ^ q := by simp [itemPriorityValue, hp]

/-- Under quadratic weighting (`q = 2`), a high-priority customer (`p = 3`) contributes
`9 * v_i`. -/
theorem itemPriorityValue_high_sq {c : Customer} (hp : c.priority = .high) :
    itemPriorityValue c 2 = 9 * c.value := by
  rw [itemPriorityValue_two, hp, PriorityLevel.toReal_high]; ring

/-- Under quadratic weighting (`q = 2`), a medium-priority customer (`p = 2`) contributes
`4 * v_i`. -/
theorem itemPriorityValue_medium_sq {c : Customer} (hp : c.priority = .medium) :
    itemPriorityValue c 2 = 4 * c.value := by
  rw [itemPriorityValue_two, hp, PriorityLevel.toReal_medium]; ring

/-- Under linear weighting (`q = 1`), a high-priority customer (`p = 3`) contributes `3 * v_i`. -/
theorem itemPriorityValue_high_one {c : Customer} (hp : c.priority = .high) :
    itemPriorityValue c 1 = 3 * c.value := by
  rw [itemPriorityValue_one, hp, PriorityLevel.toReal_high]; ring

/-- Under cubic weighting (`q = 3`), a high-priority customer (`p = 3`) contributes `27 * v_i`. -/
theorem itemPriorityValue_high_three {c : Customer} (hp : c.priority = .high) :
    itemPriorityValue c 3 = 27 * c.value := by
  rw [itemPriorityValue_three, hp, PriorityLevel.toReal_high]; ring

/-- Quadratic amplification identity (`9 : 1` ratio): for equal nonzero base value `v`, a
high-priority customer contributes `9` times as much as a low-priority customer at `q = 2`. -/
theorem itemPriorityValue_ratio_sq {cHigh cLow : Customer}
    (hHigh : cHigh.priority = .high) (hLow : cLow.priority = .low)
    (hv : cHigh.value = cLow.value) (hne : cLow.value ≠ 0) :
    itemPriorityValue cHigh 2 / itemPriorityValue cLow 2 = 9 := by
  rw [itemPriorityValue_high_sq hHigh, itemPriorityValue_of_low hLow 2, hv]
  exact mul_div_cancel_right₀ 9 hne

/-- Linear amplification identity (`3 : 1` ratio): for equal nonzero base value `v`, a
high-priority customer contributes `3` times as much as a low-priority customer at `q = 1`. -/
theorem itemPriorityValue_ratio_linear {cHigh cLow : Customer}
    (hHigh : cHigh.priority = .high) (hLow : cLow.priority = .low)
    (hv : cHigh.value = cLow.value) (hne : cLow.value ≠ 0) :
    itemPriorityValue cHigh 1 / itemPriorityValue cLow 1 = 3 := by
  rw [itemPriorityValue_high_one hHigh, itemPriorityValue_of_low hLow 1, hv]
  exact mul_div_cancel_right₀ 3 hne

/-- General priority amplification ratio `3 ^ q` between high-priority and low-priority customers
of equal nonzero base value. -/
theorem itemPriorityValue_ratio_rpow {cHigh cLow : Customer}
    (hHigh : cHigh.priority = .high) (hLow : cLow.priority = .low)
    (hv : cHigh.value = cLow.value) (hne : cLow.value ≠ 0) (q : ℝ) :
    itemPriorityValue cHigh q / itemPriorityValue cLow q = (3 : ℝ) ^ q := by
  rw [itemPriorityValue_of_high hHigh q, itemPriorityValue_of_low hLow q, hv,
    mul_div_cancel_left₀ _ hne]

/-- Monotonicity of `itemPriorityValue` in the exponent `q` when `0 ≤ c.value`. -/
theorem itemPriorityValue_mono {c : Customer} (hv : 0 ≤ c.value) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    itemPriorityValue c q₁ ≤ itemPriorityValue c q₂ :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le c.priority.one_le_toReal hq) hv

/-- Strict monotonicity of `itemPriorityValue` in `q` for medium- and high-priority customers
with `0 < c.value`. -/
theorem itemPriorityValue_strictMono_of_ne_low {c : Customer} (hv : 0 < c.value)
    (hp : c.priority ≠ .low) {q₁ q₂ : ℝ} (hq : q₁ < q₂) :
    itemPriorityValue c q₁ < itemPriorityValue c q₂ :=
  mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (c.priority.one_lt_toReal_iff.mpr hp) hq) hv

/-- Total load weight `∑ i ∈ S, w_i` of a selected customer subset `S`. -/
def knapsackTotalWeight {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, (cust i).weight

theorem knapsackTotalWeight_def {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n)) :
    knapsackTotalWeight cust S = ∑ i ∈ S, (cust i).weight := rfl

@[simp, grind =]
theorem knapsackTotalWeight_empty {n : ℕ} (cust : Fin n → Customer) :
    knapsackTotalWeight cust ∅ = 0 := by simp [knapsackTotalWeight]

@[simp]
theorem knapsackTotalWeight_singleton {n : ℕ} (cust : Fin n → Customer) (i : Fin n) :
    knapsackTotalWeight cust {i} = (cust i).weight := by simp [knapsackTotalWeight]

theorem knapsackTotalWeight_nonneg {n : ℕ} {cust : Fin n → Customer}
    (hw : ∀ i : Fin n, 0 ≤ (cust i).weight) (S : Finset (Fin n)) :
    0 ≤ knapsackTotalWeight cust S :=
  Finset.sum_nonneg fun i _ ↦ hw i

/-- Total raw monetary revenue `∑ i ∈ S, v_i` of a selected customer subset `S`. -/
def knapsackRevenue {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, (cust i).value

theorem knapsackRevenue_def {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n)) :
    knapsackRevenue cust S = ∑ i ∈ S, (cust i).value := rfl

@[simp, grind =]
theorem knapsackRevenue_empty {n : ℕ} (cust : Fin n → Customer) :
    knapsackRevenue cust ∅ = 0 := by simp [knapsackRevenue]

@[simp]
theorem knapsackRevenue_singleton {n : ℕ} (cust : Fin n → Customer) (i : Fin n) :
    knapsackRevenue cust {i} = (cust i).value := by simp [knapsackRevenue]

theorem knapsackRevenue_nonneg {n : ℕ} {cust : Fin n → Customer}
    (hv : ∀ i : Fin n, 0 ≤ (cust i).value) (S : Finset (Fin n)) :
    0 ≤ knapsackRevenue cust S :=
  Finset.sum_nonneg fun i _ ↦ hv i

/-- Priority-weighted 0/1 Knapsack objective `∑ i ∈ S, v_i * p_i ^ q`. -/
noncomputable def knapsackObjective {n : ℕ} (cust : Fin n → Customer) (q : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, itemPriorityValue (cust i) q

theorem knapsackObjective_def {n : ℕ} (cust : Fin n → Customer) (q : ℝ)
    (S : Finset (Fin n)) :
    knapsackObjective cust q S = ∑ i ∈ S, itemPriorityValue (cust i) q := rfl

@[simp, grind =]
theorem knapsackObjective_empty {n : ℕ} (cust : Fin n → Customer) (q : ℝ) :
    knapsackObjective cust q ∅ = 0 := by simp [knapsackObjective]

@[simp]
theorem knapsackObjective_singleton {n : ℕ} (cust : Fin n → Customer) (q : ℝ) (i : Fin n) :
    knapsackObjective cust q {i} = itemPriorityValue (cust i) q := by simp [knapsackObjective]

/-- At `q = 0`, the priority-weighted Knapsack objective reduces to raw revenue `∑ i ∈ S, v_i`. -/
@[simp]
theorem knapsackObjective_zero {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n)) :
    knapsackObjective cust 0 S = knapsackRevenue cust S := by
  simp [knapsackObjective, knapsackRevenue]

theorem knapsackObjective_nonneg {n : ℕ} {cust : Fin n → Customer}
    (hv : ∀ i : Fin n, 0 ≤ (cust i).value) (q : ℝ) (S : Finset (Fin n)) :
    0 ≤ knapsackObjective cust q S :=
  Finset.sum_nonneg fun i _ ↦ itemPriorityValue_nonneg (hv i) q

/-- Count of selected customers in `S` having priority tier `p`. -/
def countByPriority {n : ℕ} (cust : Fin n → Customer) (p : PriorityLevel)
    (S : Finset (Fin n)) : ℕ :=
  (S.filter fun i ↦ (cust i).priority = p).card

theorem countByPriority_def {n : ℕ} (cust : Fin n → Customer) (p : PriorityLevel)
    (S : Finset (Fin n)) :
    countByPriority cust p S = (S.filter fun i ↦ (cust i).priority = p).card := rfl

@[simp, grind =]
theorem countByPriority_empty {n : ℕ} (cust : Fin n → Customer) (p : PriorityLevel) :
    countByPriority cust p ∅ = 0 := by simp [countByPriority]

/-- Partition of `S.card` into low-, medium-, and high-priority customer counts. -/
theorem countByPriority_sum_eq_card {n : ℕ} (cust : Fin n → Customer) (S : Finset (Fin n)) :
    countByPriority cust .low S + countByPriority cust .medium S +
      countByPriority cust .high S = S.card := by
  have hpart : ∀ p : PriorityLevel,
      (S.filter fun i ↦ (cust i).priority = p).card = countByPriority cust p S := fun _ ↦ rfl
  have hcard : S.card = ∑ p : PriorityLevel, (S.filter fun i ↦ (cust i).priority = p).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ hp₁ hp₂ ↦ hne (hp₁.symm.trans hp₂)
  have huniv : (Finset.univ : Finset PriorityLevel) = {.low, .medium, .high} := rfl
  rw [hcard, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, hpart]
  omega

/-- Capacity feasibility of a customer subset `S ⊆ Fin n`: total load weight does not exceed `C`. -/
def IsKnapsackFeasible {n : ℕ} (cust : Fin n → Customer) (C : ℝ) (S : Finset (Fin n)) : Prop :=
  knapsackTotalWeight cust S ≤ C

@[simp, grind =]
theorem isKnapsackFeasible_iff {n : ℕ} {cust : Fin n → Customer} {C : ℝ} {S : Finset (Fin n)} :
    IsKnapsackFeasible cust C S ↔ knapsackTotalWeight cust S ≤ C := Iff.rfl

/-- The empty customer subset is capacity-feasible if and only if capacity `C` is nonnegative. -/
theorem isKnapsackFeasible_empty_iff {n : ℕ} {cust : Fin n → Customer} {C : ℝ} :
    IsKnapsackFeasible cust C ∅ ↔ 0 ≤ C := by simp [IsKnapsackFeasible]

theorem IsKnapsackFeasible.subset {n : ℕ} {cust : Fin n → Customer} {C : ℝ}
    (hw : ∀ i : Fin n, 0 ≤ (cust i).weight) {S T : Finset (Fin n)}
    (hT : IsKnapsackFeasible cust C T) (hST : S ⊆ T) :
    IsKnapsackFeasible cust C S :=
  (Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hw i).trans hT

/-- Global optimality of `S` for the priority-weighted 0/1 Knapsack problem at exponent `q` and
capacity `C`. -/
def IsKnapsackOptimal {n : ℕ} (cust : Fin n → Customer) (C q : ℝ) (S : Finset (Fin n)) : Prop :=
  IsKnapsackFeasible cust C S ∧
    ∀ T : Finset (Fin n), IsKnapsackFeasible cust C T →
      knapsackObjective cust q T ≤ knapsackObjective cust q S

@[simp, grind =]
theorem isKnapsackOptimal_iff {n : ℕ} {cust : Fin n → Customer} {C q : ℝ}
    {S : Finset (Fin n)} :
    IsKnapsackOptimal cust C q S ↔
      IsKnapsackFeasible cust C S ∧
        ∀ T : Finset (Fin n), IsKnapsackFeasible cust C T →
          knapsackObjective cust q T ≤ knapsackObjective cust q S := Iff.rfl

/-- Every priority-weighted 0/1 Knapsack instance with nonnegative capacity `0 ≤ C` admits an
optimal subset `S : Finset (Fin n)`. -/
theorem exists_isKnapsackOptimal {n : ℕ} (cust : Fin n → Customer) {C : ℝ} (hC : 0 ≤ C)
    (q : ℝ) :
    ∃ S : Finset (Fin n), IsKnapsackOptimal cust C q S := by
  classical
  let feas : Finset (Finset (Fin n)) := Finset.univ.filter fun T ↦ IsKnapsackFeasible cust C T
  have hne : feas.Nonempty := ⟨∅, by simp [feas, hC]⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image feas (knapsackObjective cust q) hne
  exact ⟨S, (Finset.mem_filter.mp hSmem).2,
    fun T hT ↦ hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)⟩

/-- Feasibility of a `{0, 1}`-valued decision vector `z : Fin n → ℝ` for the priority-weighted
0/1 Knapsack problem (`z_i ∈ {0, 1}` and `∑ i, w_i * z_i ≤ C`). -/
def IsKnapsackBinaryFeasible {n : ℕ} (cust : Fin n → Customer) (C : ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, z i = 0 ∨ z i = 1) ∧ ∑ i : Fin n, (cust i).weight * z i ≤ C

@[simp, grind =]
theorem isKnapsackBinaryFeasible_iff {n : ℕ} {cust : Fin n → Customer} {C : ℝ}
    {z : Fin n → ℝ} :
    IsKnapsackBinaryFeasible cust C z ↔
      (∀ i : Fin n, z i = 0 ∨ z i = 1) ∧ ∑ i : Fin n, (cust i).weight * z i ≤ C := Iff.rfl

/-- Total weight `∑ i, w_i * z_i` of a binary decision vector `z`. -/
def knapsackBinaryWeight {n : ℕ} (cust : Fin n → Customer) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (cust i).weight * z i

/-- Raw revenue `∑ i, v_i * z_i` of a binary decision vector `z`. -/
def knapsackBinaryRevenue {n : ℕ} (cust : Fin n → Customer) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (cust i).value * z i

/-- Priority-weighted objective `∑ i, v_i * p_i ^ q * z_i` of a binary decision vector `z`. -/
noncomputable def knapsackBinaryObjective {n : ℕ} (cust : Fin n → Customer) (q : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, itemPriorityValue (cust i) q * z i

/-- Indicator vector `z_S : Fin n → ℝ` (`1` on `S`, `0` outside `S`) of a subset `S`. -/
def subsetToBinaryVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

theorem subsetToBinaryVec_def {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    subsetToBinaryVec S i = if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
theorem subsetToBinaryVec_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    subsetToBinaryVec S i = 1 :=
  ite_eq_left hi

@[simp, grind =]
theorem subsetToBinaryVec_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    subsetToBinaryVec S i = 0 :=
  ite_eq_right hi

theorem subsetToBinaryVec_zero_or_one {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    subsetToBinaryVec S i = 0 ∨ subsetToBinaryVec S i = 1 := by
  by_cases hi : i ∈ S <;> simp [subsetToBinaryVec, hi]

/-- Support subset `{i | z i = 1}` associated with a real vector `z : Fin n → ℝ`. -/
noncomputable def binaryVecToSubset {n : ℕ} (z : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ @decide (z i = 1) (Classical.propDecidable _)

@[simp]
theorem mem_binaryVecToSubset {n : ℕ} {z : Fin n → ℝ} {i : Fin n} :
    i ∈ binaryVecToSubset z ↔ z i = 1 := by simp [binaryVecToSubset]

@[simp]
theorem binaryVecToSubset_subsetToBinaryVec {n : ℕ} (S : Finset (Fin n)) :
    binaryVecToSubset (subsetToBinaryVec S) = S := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

theorem subsetToBinaryVec_binaryVecToSubset {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, z i = 0 ∨ z i = 1) :
    subsetToBinaryVec (binaryVecToSubset z) = z := by
  funext i; rcases hz i with h0 | h1 <;> simp [subsetToBinaryVec, *]

private lemma sum_mul_subsetToBinaryVec {n : ℕ} (g : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i : Fin n, g i * subsetToBinaryVec S i) = ∑ i ∈ S, g i := by
  simp [subsetToBinaryVec, mul_ite]

@[simp]
theorem knapsackBinaryWeight_subsetToBinaryVec {n : ℕ} (cust : Fin n → Customer)
    (S : Finset (Fin n)) :
    knapsackBinaryWeight cust (subsetToBinaryVec S) = knapsackTotalWeight cust S :=
  sum_mul_subsetToBinaryVec (fun i ↦ (cust i).weight) S

@[simp]
theorem knapsackBinaryRevenue_subsetToBinaryVec {n : ℕ} (cust : Fin n → Customer)
    (S : Finset (Fin n)) :
    knapsackBinaryRevenue cust (subsetToBinaryVec S) = knapsackRevenue cust S :=
  sum_mul_subsetToBinaryVec (fun i ↦ (cust i).value) S

@[simp]
theorem knapsackBinaryObjective_subsetToBinaryVec {n : ℕ} (cust : Fin n → Customer) (q : ℝ)
    (S : Finset (Fin n)) :
    knapsackBinaryObjective cust q (subsetToBinaryVec S) = knapsackObjective cust q S :=
  sum_mul_subsetToBinaryVec (fun i ↦ itemPriorityValue (cust i) q) S

/-- Bundled bijection between capacity-feasible subsets `S : Finset (Fin n)` and capacity-feasible
`{0, 1}` binary vectors `z : Fin n → ℝ`. -/
noncomputable def knapsackBinaryEquiv {n : ℕ} (cust : Fin n → Customer) (C : ℝ) :
    {S : Finset (Fin n) // IsKnapsackFeasible cust C S} ≃
      {z : Fin n → ℝ // IsKnapsackBinaryFeasible cust C z} where
  toFun S := ⟨subsetToBinaryVec S.1, subsetToBinaryVec_zero_or_one S.1, by
    simpa [knapsackBinaryWeight] using
      (knapsackBinaryWeight_subsetToBinaryVec cust S.1).le.trans S.2⟩
  invFun z := ⟨binaryVecToSubset z.1, by
    have hz := subsetToBinaryVec_binaryVecToSubset z.2.1
    have hw := knapsackBinaryWeight_subsetToBinaryVec cust (binaryVecToSubset z.1)
    rw [hz] at hw
    exact hw.symm.le.trans z.2.2⟩
  left_inv S := Subtype.ext (binaryVecToSubset_subsetToBinaryVec S.1)
  right_inv z := Subtype.ext (subsetToBinaryVec_binaryVecToSubset z.2.1)

@[simp]
theorem knapsackBinaryEquiv_apply {n : ℕ} (cust : Fin n → Customer) (C : ℝ)
    (S : {S : Finset (Fin n) // IsKnapsackFeasible cust C S}) :
    (knapsackBinaryEquiv cust C S).1 = subsetToBinaryVec S.1 := rfl

@[simp]
theorem knapsackBinaryEquiv_symm_apply {n : ℕ} (cust : Fin n → Customer) (C : ℝ)
    (z : {z : Fin n → ℝ // IsKnapsackBinaryFeasible cust C z}) :
    ((knapsackBinaryEquiv cust C).symm z).1 = binaryVecToSubset z.1 := rfl

/-- The subset-to-binary equivalence preserves the priority-weighted Knapsack objective. -/
theorem knapsackBinaryObjective_equiv {n : ℕ} (cust : Fin n → Customer) (C q : ℝ)
    (S : {S : Finset (Fin n) // IsKnapsackFeasible cust C S}) :
    knapsackBinaryObjective cust q (knapsackBinaryEquiv cust C S).1 =
      knapsackObjective cust q S.1 :=
  knapsackBinaryObjective_subsetToBinaryVec cust q S.1

/-- The subset-to-binary equivalence preserves raw monetary revenue. -/
theorem knapsackBinaryRevenue_equiv {n : ℕ} (cust : Fin n → Customer) (C : ℝ)
    (S : {S : Finset (Fin n) // IsKnapsackFeasible cust C S}) :
    knapsackBinaryRevenue cust (knapsackBinaryEquiv cust C S).1 =
      knapsackRevenue cust S.1 :=
  knapsackBinaryRevenue_subsetToBinaryVec cust S.1

end PriorityKnapsack

/-! ### Exact dynamic programming solver with descending sweep and backtracking -/

section DynamicProgramming

/-- Single capacity update in the inner loop of the 0/1 Knapsack DP: at capacity `cap ≥ wi`,
replaces `dp cap` with `dp (cap - wi) + fi` strictly when `cand > dp cap`. -/
noncomputable def dpCapStep (wi : ℕ) (fi : ℝ) (dp : ℕ → ℝ) (cap : ℕ) : ℕ → ℝ :=
  if wi ≤ cap then
    let cand := dp (cap - wi) + fi
    @ite (ℕ → ℝ) (dp cap < cand) (Classical.propDecidable _)
      (Function.update dp cap cand) dp
  else dp

theorem dpCapStep_def (wi : ℕ) (fi : ℝ) (dp : ℕ → ℝ) (cap : ℕ) :
    dpCapStep wi fi dp cap =
      if wi ≤ cap then
        let cand := dp (cap - wi) + fi
        @ite (ℕ → ℝ) (dp cap < cand) (Classical.propDecidable _)
          (Function.update dp cap cand) dp
      else dp := rfl

private lemma dpCapStep_apply_self {wi : ℕ} {fi : ℝ} {dp : ℕ → ℝ} {cap : ℕ} (h : wi ≤ cap) :
    dpCapStep wi fi dp cap cap = max (dp cap) (dp (cap - wi) + fi) := by
  classical
  rw [dpCapStep_def, ite_eq_left h]
  by_cases hlt : dp cap < dp (cap - wi) + fi
  · simp [hlt, le_of_lt hlt]
  · simp [hlt, le_of_not_gt hlt]

private lemma dpCapStep_apply_ne (wi : ℕ) (fi : ℝ) (dp : ℕ → ℝ) {cap u : ℕ} (hne : u ≠ cap) :
    dpCapStep wi fi dp cap u = dp u := by
  classical
  rw [dpCapStep_def]
  by_cases hle : wi ≤ cap
  · rw [ite_eq_left hle]
    by_cases hlt : dp cap < dp (cap - wi) + fi
    · simp [hlt, hne]
    · simp [hlt]
  · rw [ite_eq_right hle]

/-- Descending capacity sweep `for cap = B downto wi` updating `dp` in place. -/
noncomputable def dpDescendingSweep (wi : ℕ) (fi : ℝ) (B : ℕ) (dp : ℕ → ℝ) : ℕ → ℝ :=
  ((List.range (B + 1)).reverse.filter (fun cap ↦ decide (wi ≤ cap))).foldl
    (dpCapStep wi fi) dp

theorem dpDescendingSweep_def (wi : ℕ) (fi : ℝ) (B : ℕ) (dp : ℕ → ℝ) :
    dpDescendingSweep wi fi B dp =
      ((List.range (B + 1)).reverse.filter (fun cap ↦ decide (wi ≤ cap))).foldl
        (dpCapStep wi fi) dp := rfl

/-- Pure Bellman transition corresponding to one 0/1 item `(wi, fi)` up to capacity `B`. -/
noncomputable def bellmanStep (wi : ℕ) (fi : ℝ) (B : ℕ) (dp : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u ≤ B ∧ wi ≤ u then max (dp u) (dp (u - wi) + fi) else dp u

private lemma foldl_dpCapStep_preserves_of_notMem (wi : ℕ) (fi : ℝ) :
    ∀ (L : List ℕ) (dp : ℕ → ℝ) {u : ℕ}, u ∉ L →
      (L.foldl (dpCapStep wi fi) dp) u = dp u
  | [], _, _, _ => rfl
  | c :: cs, dp, u, hu => by
    have hne : u ≠ c := fun h ↦ hu (h ▸ List.mem_cons_self)
    have hnot : u ∉ cs := fun h ↦ hu (List.mem_cons_of_mem c h)
    rw [List.foldl_cons, foldl_dpCapStep_preserves_of_notMem wi fi cs _ hnot,
      dpCapStep_apply_ne wi fi dp hne]

private lemma foldl_dpCapStep_descending (wi : ℕ) (fi : ℝ) :
    ∀ (L : List ℕ) (dp : ℕ → ℝ),
      L.Pairwise (· > ·) → (∀ c ∈ L, wi ≤ c) →
      ∀ u : ℕ, (L.foldl (dpCapStep wi fi) dp) u =
        if u ∈ L then max (dp u) (dp (u - wi) + fi) else dp u
  | [], dp, _, _, u => by simp
  | c :: cs, dp, hpair, hge, u => by
    obtain ⟨hgt_cs, hpair_cs⟩ := List.pairwise_cons.mp hpair
    have hwc : wi ≤ c := hge c List.mem_cons_self
    have hge_cs : ∀ x ∈ cs, wi ≤ x := fun x hx ↦ hge x (List.mem_cons_of_mem c hx)
    have hc_not_cs : c ∉ cs := fun hc ↦ (lt_irrefl c) (hgt_cs c hc)
    rw [List.foldl_cons]
    by_cases huc : u = c
    · subst huc
      rw [foldl_dpCapStep_preserves_of_notMem wi fi cs _ hc_not_cs,
        dpCapStep_apply_self hwc, ite_eq_left List.mem_cons_self]
    · have ih_eq := foldl_dpCapStep_descending wi fi cs (dpCapStep wi fi dp c) hpair_cs hge_cs u
      rw [ih_eq]
      by_cases hucs : u ∈ cs
      · have hlt : u < c := hgt_cs u hucs
        have hsub_ne : u - wi ≠ c := by omega
        have hmem_cons : u ∈ c :: cs := List.mem_cons_of_mem c hucs
        rw [ite_eq_left hucs, ite_eq_left hmem_cons, dpCapStep_apply_ne wi fi dp huc,
          dpCapStep_apply_ne wi fi dp hsub_ne]
      · have hnot_cons : u ∉ c :: cs := by simp [huc, hucs]
        rw [ite_eq_right hucs, ite_eq_right hnot_cons, dpCapStep_apply_ne wi fi dp huc]

/-- Key in-place 0/1 exactness identity: the descending capacity sweep `for cap = B downto wi`
computes the pure 0/1 Bellman transition simultaneously at every capacity `u` (even if `wi = 0`),
never reusing an item twice. -/
theorem dpDescendingSweep_eq_bellmanStep (wi : ℕ) (fi : ℝ) (B : ℕ) (dp : ℕ → ℝ) :
    dpDescendingSweep wi fi B dp = bellmanStep wi fi B dp := by
  funext u
  let L := ((List.range (B + 1)).reverse.filter (fun cap ↦ decide (wi ≤ cap)))
  have hpair_range : (List.range (B + 1)).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]; exact List.pairwise_lt_range
  have hpair : L.Pairwise (· > ·) := hpair_range.filter _
  have hge : ∀ c ∈ L, wi ≤ c := fun c hc ↦ by simpa [L] using (List.mem_filter.mp hc).2
  have hmem : u ∈ L ↔ u ≤ B ∧ wi ≤ u := by simp [L]
  change (L.foldl (dpCapStep wi fi) dp) u = bellmanStep wi fi B dp u
  rw [foldl_dpCapStep_descending wi fi L dp hpair hge u, bellmanStep]
  by_cases hu : u ∈ L
  · rw [ite_eq_left hu, ite_eq_left (hmem.mp hu)]
  · rw [ite_eq_right hu, ite_eq_right (fun h ↦ hu (hmem.mpr h))]

/-- Prefix list `[⟨0, _⟩, ..., ⟨k - 1, _⟩]` of the first `k` indices in `Fin n`. -/
private def finPrefix (n : ℕ) : (k : ℕ) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => finPrefix n k (Nat.le_of_succ_le hk) ++ [⟨k, hk⟩]

private lemma length_finPrefix (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n), (finPrefix n k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [finPrefix, length_finPrefix n k (Nat.le_of_succ_le hk)]

private lemma getElem_finPrefix (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n) (j : ℕ)
    (hj : j < (finPrefix n k hk).length),
    (finPrefix n k hk)[j] = ⟨j, lt_of_lt_of_le (by simpa [length_finPrefix] using hj) hk⟩
  | 0, _, j, hj => by simp [finPrefix] at hj
  | k + 1, hk, j, hj => by
    have hk' := Nat.le_of_succ_le hk
    simp only [finPrefix] at hj ⊢
    rw [List.getElem_append]
    split_ifs with hlt
    · exact getElem_finPrefix n k hk' j hlt
    · have hlen : (finPrefix n k hk').length = k := length_finPrefix n k hk'
      have hj_lt : j < k + 1 := by simpa [finPrefix, hlen] using hj
      have hjk : j = k := by omega
      subst hjk; simp [hlen]

private lemma finPrefix_full (n : ℕ) : finPrefix n n le_rfl = List.finRange n := by
  refine List.ext_getElem (by simp [length_finPrefix]) fun j hj₁ hj₂ ↦ ?_
  rw [getElem_finPrefix, List.getElem_finRange]
  rfl

/-- Prefix DP table after processing the first `k ≤ n` items with descending capacity sweeps. -/
noncomputable def knapsackDPPrefix {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    (k : ℕ) → k ≤ n → ℕ → ℝ
  | 0, _ => fun _ ↦ 0
  | k + 1, hk =>
    dpDescendingSweep (w ⟨k, hk⟩) (f ⟨k, hk⟩) C
      (knapsackDPPrefix w f C k (Nat.le_of_succ_le hk))

/-- Complete 0/1 Knapsack DP table `dp : ℕ → ℝ` produced by running the outer item loop
`i = 0 .. n - 1` and inner descending capacity sweep `cap = C downto w_i`. -/
noncomputable def knapsackDPTable {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) : ℕ → ℝ :=
  (List.finRange n).foldl (fun dp i ↦ dpDescendingSweep (w i) (f i) C dp) (fun _ ↦ 0)

theorem knapsackDPTable_def {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    knapsackDPTable w f C =
      (List.finRange n).foldl (fun dp i ↦ dpDescendingSweep (w i) (f i) C dp) (fun _ ↦ 0) := rfl

private lemma foldl_finPrefix_eq_knapsackDPPrefix {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ)
    (C : ℕ) : ∀ (k : ℕ) (hk : k ≤ n),
    (finPrefix n k hk).foldl (fun dp i ↦ dpDescendingSweep (w i) (f i) C dp) (fun _ ↦ 0) =
      knapsackDPPrefix w f C k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp [finPrefix, knapsackDPPrefix,
      foldl_finPrefix_eq_knapsackDPPrefix w f C k (Nat.le_of_succ_le hk)]

theorem knapsackDPTable_eq_prefix {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    knapsackDPTable w f C = knapsackDPPrefix w f C n le_rfl := by
  rw [knapsackDPTable_def, ← finPrefix_full n, foldl_finPrefix_eq_knapsackDPPrefix]

@[simp]
theorem knapsackDPTable_zero_items (w : Fin 0 → ℕ) (f : Fin 0 → ℝ) (C cap : ℕ) :
    knapsackDPTable w f C cap = 0 := rfl

/-- Boolean decision table `keep[i][cap]` set to `true` when `w i ≤ cap ≤ C` and taking item `i`
strictly improves the prior prefix table (`cand > dp_prev[cap]`). -/
noncomputable def knapsackDPKeep {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    (i : Fin n) (cap : ℕ) : Bool :=
  let prev := knapsackDPPrefix w f C i.1 (Nat.le_of_lt i.2)
  decide (cap ≤ C ∧ w i ≤ cap) &&
    @decide (prev cap < prev (cap - w i) + f i) (Classical.propDecidable _)

theorem knapsackDPKeep_def {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    (i : Fin n) (cap : ℕ) :
    knapsackDPKeep w f C i cap =
      (decide (cap ≤ C ∧ w i ≤ cap) &&
        @decide (knapsackDPPrefix w f C i.1 (Nat.le_of_lt i.2) cap <
          knapsackDPPrefix w f C i.1 (Nat.le_of_lt i.2) (cap - w i) + f i)
          (Classical.propDecidable _)) := rfl

/-- Backtracking step for a single item `i` on `(S, remCap)`. -/
noncomputable def knapsackBacktrackStep {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    (st : Finset (Fin n) × ℕ) (i : Fin n) : Finset (Fin n) × ℕ :=
  if knapsackDPKeep w f C i st.2 then (insert i st.1, st.2 - w i) else st

/-- Descending-index backtracking pass (`for i = n - 1 downto 0`) returning `(S, remCap)`. -/
noncomputable def knapsackDPBacktrack {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    Finset (Fin n) × ℕ :=
  (List.finRange n).reverse.foldl (knapsackBacktrackStep w f C) (∅, C)

/-- Optimal subset `S : Finset (Fin n)` reconstructed by the 0/1 Knapsack DP backtracking pass. -/
noncomputable def knapsackDPSelect {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    Finset (Fin n) :=
  (knapsackDPBacktrack w f C).1

theorem knapsackDPSelect_def {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    knapsackDPSelect w f C = (knapsackDPBacktrack w f C).1 := rfl

@[simp]
theorem knapsackDPSelect_zero_items (w : Fin 0 → ℕ) (f : Fin 0 → ℝ) (C : ℕ) :
    knapsackDPSelect w f C = ∅ := rfl

private lemma foldl_knapsackBacktrackStep_shift {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ)
    (C : ℕ) : ∀ (L : List (Fin n)) (S₀ : Finset (Fin n)) (cap : ℕ),
    L.foldl (knapsackBacktrackStep w f C) (S₀, cap) =
      let res := L.foldl (knapsackBacktrackStep w f C) (∅, cap)
      (S₀ ∪ res.1, res.2)
  | [], S₀, cap => by simp
  | i :: is, S₀, cap => by
    simp only [List.foldl_cons, knapsackBacktrackStep]
    by_cases hk : knapsackDPKeep w f C i cap = true
    · rw [ite_eq_left hk, ite_eq_left hk, foldl_knapsackBacktrackStep_shift w f C is (insert i S₀),
        foldl_knapsackBacktrackStep_shift w f C is (insert i ∅)]
      ext x <;> simp
    · rw [ite_eq_right hk, ite_eq_right hk, foldl_knapsackBacktrackStep_shift w f C is S₀]

private noncomputable def backtrackPrefix {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    (k : ℕ) (hk : k ≤ n) (cap : ℕ) : Finset (Fin n) × ℕ :=
  (finPrefix n k hk).reverse.foldl (knapsackBacktrackStep w f C) (∅, cap)

private lemma backtrackPrefix_zero {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    (h0 : 0 ≤ n) (cap : ℕ) :
    backtrackPrefix w f C 0 h0 cap = (∅, cap) := rfl

private lemma backtrackPrefix_succ {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    (k : ℕ) (hk : k + 1 ≤ n) (cap : ℕ) :
    backtrackPrefix w f C (k + 1) hk cap =
      if knapsackDPKeep w f C ⟨k, hk⟩ cap then
        let sub := backtrackPrefix w f C k (Nat.le_of_succ_le hk) (cap - w ⟨k, hk⟩)
        (insert ⟨k, hk⟩ sub.1, sub.2)
      else
        backtrackPrefix w f C k (Nat.le_of_succ_le hk) cap := by
  unfold backtrackPrefix
  simp only [finPrefix, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.foldl_cons, knapsackBacktrackStep]
  by_cases hkeep : knapsackDPKeep w f C ⟨k, hk⟩ cap = true
  · rw [ite_eq_left hkeep, ite_eq_left hkeep, foldl_knapsackBacktrackStep_shift]
    ext x <;> simp
  · rw [ite_eq_right hkeep, ite_eq_right hkeep]

private lemma backtrackPrefix_spec {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (cap : ℕ), cap ≤ C →
      let res := backtrackPrefix w f C k hk cap
      (∀ i ∈ res.1, i.1 < k) ∧
      (∑ i ∈ res.1, w i) + res.2 = cap ∧
      (∑ i ∈ res.1, f i) = knapsackDPPrefix w f C k hk cap
  | 0, hk, cap, _ => by simp [backtrackPrefix_zero, knapsackDPPrefix]
  | k + 1, hk, cap, hcap => by
    have hk' := Nat.le_of_succ_le hk
    let idx : Fin n := ⟨k, hk⟩
    let prev := knapsackDPPrefix w f C k hk'
    have hstep_dp : knapsackDPPrefix w f C (k + 1) hk cap =
        bellmanStep (w idx) (f idx) C prev cap := by
      simp [knapsackDPPrefix, dpDescendingSweep_eq_bellmanStep, idx, prev]
    rw [backtrackPrefix_succ]
    by_cases hkeep : knapsackDPKeep w f C idx cap = true
    · rw [ite_eq_left hkeep]
      have hkeep_iff : (cap ≤ C ∧ w idx ≤ cap) ∧ prev cap < prev (cap - w idx) + f idx := by
        simpa [knapsackDPKeep_def, Bool.and_eq_true, decide_eq_true_eq, idx, prev] using hkeep
      have hw_le : w idx ≤ cap := hkeep_iff.1.2
      have hlt_cand : prev cap < prev (cap - w idx) + f idx := hkeep_iff.2
      have hsub_le : cap - w idx ≤ C := Nat.le_trans (Nat.sub_le cap (w idx)) hcap
      obtain ⟨hbound, hw_sum, hf_sum⟩ := backtrackPrefix_spec w f C k hk' (cap - w idx) hsub_le
      set sub := backtrackPrefix w f C k hk' (cap - w idx)
      have hnotMem : idx ∉ sub.1 := fun hmem ↦ (lt_irrefl k) (hbound idx hmem)
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hbound j hj')
      · rw [Finset.sum_insert hnotMem]
        omega
      · rw [Finset.sum_insert hnotMem, hf_sum, hstep_dp, bellmanStep,
          ite_eq_left ⟨hcap, hw_le⟩, max_eq_right (le_of_lt hlt_cand)]
        ring
    · rw [ite_eq_right hkeep]
      obtain ⟨hbound, hw_sum, hf_sum⟩ := backtrackPrefix_spec w f C k hk' cap hcap
      refine ⟨fun j hj ↦ Nat.lt_succ_of_lt (hbound j hj), hw_sum, ?_⟩
      rw [hf_sum, hstep_dp, bellmanStep]
      by_cases hw_le : w idx ≤ cap
      · rw [ite_eq_left ⟨hcap, hw_le⟩]
        have hnot_lt : ¬ (prev cap < prev (cap - w idx) + f idx) := by
          intro hlt
          apply hkeep
          simp [knapsackDPKeep_def, hcap, hw_le, hlt, idx, prev]
        rw [max_eq_left (le_of_not_gt hnot_lt)]
      · rw [ite_eq_right (fun h ↦ hw_le h.2)]

/-- Exact weight-plus-slack conservation of `knapsackDPBacktrack`: the selected item weights plus
the terminal residual capacity equal `C`. -/
theorem knapsackDPBacktrack_weight_add_rem {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    (∑ i ∈ (knapsackDPBacktrack w f C).1, w i) + (knapsackDPBacktrack w f C).2 = C := by
  have heq : knapsackDPBacktrack w f C = backtrackPrefix w f C n le_rfl C := by
    simp [knapsackDPBacktrack, backtrackPrefix, finPrefix_full]
  rw [heq]
  exact (backtrackPrefix_spec w f C n le_rfl C le_rfl).2.1

/-- Feasibility of the 0/1 Knapsack DP backtracking solution: total selected weight is `≤ C`. -/
theorem knapsackDPSelect_weight_le {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    ∑ i ∈ knapsackDPSelect w f C, w i ≤ C := by
  have h := knapsackDPBacktrack_weight_add_rem w f C
  rw [knapsackDPSelect_def]; omega

/-- Exact value agreement: the sum of item profits over `knapsackDPSelect w f C` equals the DP
table entry `knapsackDPTable w f C C`. -/
theorem knapsackDPSelect_sum_eq {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    ∑ i ∈ knapsackDPSelect w f C, f i = knapsackDPTable w f C C := by
  have heq : knapsackDPSelect w f C = (backtrackPrefix w f C n le_rfl C).1 := by
    simp [knapsackDPSelect, knapsackDPBacktrack, backtrackPrefix, finPrefix_full]
  rw [heq, knapsackDPTable_eq_prefix]
  exact (backtrackPrefix_spec w f C n le_rfl C le_rfl).2.2

private lemma sum_le_knapsackDPPrefix {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (cap : ℕ), cap ≤ C →
      ∀ T : Finset (Fin n), (∀ i ∈ T, i.1 < k) → (∑ i ∈ T, w i ≤ cap) →
        ∑ i ∈ T, f i ≤ knapsackDPPrefix w f C k hk cap
  | 0, hk, _, _, T, hT_lt, _ => by
    have hT_empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      Nat.not_lt_zero i.1 (hT_lt i hi)
    subst hT_empty; simp [knapsackDPPrefix]
  | k + 1, hk, cap, hcap, T, hT_lt, hT_w => by
    have hk' := Nat.le_of_succ_le hk
    let idx : Fin n := ⟨k, hk⟩
    let prev := knapsackDPPrefix w f C k hk'
    have hstep_dp : knapsackDPPrefix w f C (k + 1) hk cap =
        bellmanStep (w idx) (f idx) C prev cap := by
      simp [knapsackDPPrefix, dpDescendingSweep_eq_bellmanStep, idx, prev]
    rw [hstep_dp]
    by_cases hmem : idx ∈ T
    · let T' := T.erase idx
      have hT'_lt : ∀ i ∈ T', i.1 < k := by
        intro i hi
        obtain ⟨hne, hiT⟩ := Finset.mem_erase.mp hi
        have hlt_succ : i.1 < k + 1 := hT_lt i hiT
        have hne_val : i.1 ≠ k := fun heq ↦ hne (Fin.ext heq)
        omega
      have hw_split : w idx + ∑ i ∈ T', w i = ∑ i ∈ T, w i := Finset.add_sum_erase T w hmem
      have hw_idx : w idx ≤ cap := by omega
      have hT'_w : ∑ i ∈ T', w i ≤ cap - w idx := by omega
      have hsub_le : cap - w idx ≤ C := Nat.le_trans (Nat.sub_le cap (w idx)) hcap
      have ih := sum_le_knapsackDPPrefix w f C k hk' (cap - w idx) hsub_le T' hT'_lt hT'_w
      have hf_split : ∑ i ∈ T, f i = ∑ i ∈ T', f i + f idx := by
        rw [← Finset.add_sum_erase T f hmem]; ring
      rw [hf_split, bellmanStep, ite_eq_left ⟨hcap, hw_idx⟩]
      exact le_trans (by linarith) (le_max_right _ _)
    · have hT_lt' : ∀ i ∈ T, i.1 < k := by
        intro i hi
        have hlt_succ : i.1 < k + 1 := hT_lt i hi
        have hne_val : i.1 ≠ k := fun heq ↦ hmem ((Fin.ext heq : i = idx) ▸ hi)
        omega
      have ih := sum_le_knapsackDPPrefix w f C k hk' cap hcap T hT_lt' hT_w
      rw [bellmanStep]
      split_ifs
      · exact le_trans ih (le_max_left _ _)
      · exact ih

/-- Global optimality bound of the 0/1 Knapsack DP table: every subset `T` with total weight
`≤ cap` (for `cap ≤ C`) has objective sum at most `knapsackDPTable w f C cap`. -/
theorem sum_le_knapsackDPTable_at {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) {C cap : ℕ}
    (hcap : cap ≤ C) {T : Finset (Fin n)} (hT : ∑ i ∈ T, w i ≤ cap) :
    ∑ i ∈ T, f i ≤ knapsackDPTable w f C cap := by
  rw [knapsackDPTable_eq_prefix]
  exact sum_le_knapsackDPPrefix w f C n le_rfl cap hcap T (fun i _ ↦ i.2) hT

/-- Every subset `T` with total weight `≤ C` achieves total profit at most `dp[C]`. -/
theorem sum_le_knapsackDPTable {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    {T : Finset (Fin n)} (hT : ∑ i ∈ T, w i ≤ C) :
    ∑ i ∈ T, f i ≤ knapsackDPTable w f C C :=
  sum_le_knapsackDPTable_at w f le_rfl hT

/-- Nonnegativity of every DP table entry `dp[cap]` for `cap ≤ C` (since `∅` has weight `0`). -/
theorem knapsackDPTable_nonneg {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) {C cap : ℕ}
    (hcap : cap ≤ C) :
    0 ≤ knapsackDPTable w f C cap := by
  simpa using sum_le_knapsackDPTable_at w f hcap (T := ∅) (by simp)

/-- Global optimality of `knapsackDPSelect` over all integer-weight capacity-feasible subsets. -/
theorem sum_le_knapsackDPSelect {n : ℕ} (w : Fin n → ℕ) (f : Fin n → ℝ) (C : ℕ)
    {T : Finset (Fin n)} (hT : ∑ i ∈ T, w i ≤ C) :
    ∑ i ∈ T, f i ≤ ∑ i ∈ knapsackDPSelect w f C, f i := by
  rw [knapsackDPSelect_sum_eq]
  exact sum_le_knapsackDPTable w f C hT

/-- Priority-weighted 0/1 Knapsack DP solver specialized to a `Customer` family with integer order
weights `w : Fin n → ℕ` and integer truck capacity `C : ℕ`. -/
noncomputable def customerKnapsackDP {n : ℕ} (cust : Fin n → Customer) (w : Fin n → ℕ)
    (C : ℕ) (q : ℝ) : Finset (Fin n) :=
  knapsackDPSelect w (fun i ↦ itemPriorityValue (cust i) q) C

theorem customerKnapsackDP_def {n : ℕ} (cust : Fin n → Customer) (w : Fin n → ℕ)
    (C : ℕ) (q : ℝ) :
    customerKnapsackDP cust w C q =
      knapsackDPSelect w (fun i ↦ itemPriorityValue (cust i) q) C := rfl

/-- When customer weights match `(w i : ℝ)`, `customerKnapsackDP` returns a capacity-feasible
customer selection for `(C : ℝ)`. -/
theorem customerKnapsackDP_feasible {n : ℕ} {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C : ℕ) (q : ℝ) :
    IsKnapsackFeasible cust (C : ℝ) (customerKnapsackDP cust w C q) := by
  rw [isKnapsackFeasible_iff, knapsackTotalWeight_def, customerKnapsackDP_def]
  have hsum : (∑ i ∈ knapsackDPSelect w (fun j ↦ itemPriorityValue (cust j) q) C,
      (cust i).weight) =
      ((∑ i ∈ knapsackDPSelect w (fun j ↦ itemPriorityValue (cust j) q) C, w i : ℕ) : ℝ) := by
    simp [hw]
  rw [hsum]
  exact_mod_cast knapsackDPSelect_weight_le w (fun j ↦ itemPriorityValue (cust j) q) C

/-- Objective value of `customerKnapsackDP` equals `knapsackDPTable` at capacity `C`. -/
theorem customerKnapsackDP_objective_eq {n : ℕ} (cust : Fin n → Customer) (w : Fin n → ℕ)
    (C : ℕ) (q : ℝ) :
    knapsackObjective cust q (customerKnapsackDP cust w C q) =
      knapsackDPTable w (fun i ↦ itemPriorityValue (cust i) q) C C :=
  knapsackDPSelect_sum_eq w (fun i ↦ itemPriorityValue (cust i) q) C

/-- Global optimality of `customerKnapsackDP` for `IsKnapsackOptimal` on integer-weight customer
instances. -/
theorem customerKnapsackDP_isKnapsackOptimal {n : ℕ} {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (C : ℕ) (q : ℝ) :
    IsKnapsackOptimal cust (C : ℝ) q (customerKnapsackDP cust w C q) := by
  refine ⟨customerKnapsackDP_feasible hw C q, fun T hT ↦ ?_⟩
  rw [isKnapsackFeasible_iff, knapsackTotalWeight_def] at hT
  have hT_nat : ∑ i ∈ T, w i ≤ C := by
    have hcast : ((∑ i ∈ T, w i : ℕ) : ℝ) ≤ (C : ℝ) := by simpa [hw] using hT
    exact_mod_cast hcast
  exact sum_le_knapsackDPSelect w (fun i ↦ itemPriorityValue (cust i) q) C hT_nat

end DynamicProgramming

/-! ### Greedy density-ordering baselines and strict suboptimality -/

section GreedyBaseline

/-- Sequential 0/1 greedy selection scan along an ordered candidate list `L`, accumulating each
customer whose weight fits in the remaining truck capacity. -/
noncomputable def greedySelectList {n : ℕ} (cust : Fin n → Customer) :
    List (Fin n) → ℝ → Finset (Fin n)
  | [], _ => ∅
  | i :: rest, rem =>
    @ite (Finset (Fin n)) ((cust i).weight ≤ rem) (Classical.propDecidable _)
      (insert i (greedySelectList cust rest (rem - (cust i).weight)))
      (greedySelectList cust rest rem)

@[simp]
theorem greedySelectList_nil {n : ℕ} (cust : Fin n → Customer) (rem : ℝ) :
    greedySelectList cust [] rem = ∅ := rfl

private lemma mem_greedySelectList_subset {n : ℕ} (cust : Fin n → Customer) :
    ∀ (L : List (Fin n)) (rem : ℝ) {x : Fin n},
      x ∈ greedySelectList cust L rem → x ∈ L
  | [], _, _, hx => by simp at hx
  | i :: rest, rem, x, hx => by
    classical
    simp only [greedySelectList] at hx
    split_ifs at hx with hle
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem i (mem_greedySelectList_subset cust rest _ hx')
    · exact List.mem_cons_of_mem i (mem_greedySelectList_subset cust rest _ hx)

private lemma greedySelectList_weight_le {n : ℕ} (cust : Fin n → Customer) :
    ∀ (L : List (Fin n)) {rem : ℝ}, L.Nodup → 0 ≤ rem →
      knapsackTotalWeight cust (greedySelectList cust L rem) ≤ rem
  | [], rem, _, hrem => by simp [hrem]
  | i :: rest, rem, hnodup, hrem => by
    classical
    obtain ⟨hi_not, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    simp only [greedySelectList]
    split_ifs with hle
    · have hi_not_sel : i ∉ greedySelectList cust rest (rem - (cust i).weight) :=
        fun hmem ↦ hi_not (mem_greedySelectList_subset cust rest _ hmem)
      have ih := greedySelectList_weight_le cust rest hrest_nodup (sub_nonneg.mpr hle)
      rw [knapsackTotalWeight_def, Finset.sum_insert hi_not_sel]
      rw [knapsackTotalWeight_def] at ih
      linarith
    · exact greedySelectList_weight_le cust rest hrest_nodup hrem

/-- Candidate customer list sorted by nonincreasing score-to-weight density
`score i / (cust i).weight`. -/
noncomputable def greedySortedCandidates {n : ℕ} (cust : Fin n → Customer)
    (score : Fin n → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort fun a b ↦
    @decide (score b / (cust b).weight ≤ score a / (cust a).weight)
      (Classical.propDecidable _)

theorem greedySortedCandidates_perm {n : ℕ} (cust : Fin n → Customer) (score : Fin n → ℝ) :
    (greedySortedCandidates cust score).Perm (List.finRange n) :=
  List.mergeSort_perm _ _

theorem greedySortedCandidates_nodup {n : ℕ} (cust : Fin n → Customer) (score : Fin n → ℝ) :
    (greedySortedCandidates cust score).Nodup :=
  (greedySortedCandidates_perm cust score).nodup_iff.mpr (List.nodup_finRange n)

theorem pairwise_greedySortedCandidates {n : ℕ} (cust : Fin n → Customer) (score : Fin n → ℝ) :
    (greedySortedCandidates cust score).Pairwise
      (fun a b ↦ score b / (cust b).weight ≤ score a / (cust a).weight) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun a b ↦ @decide (score b / (cust b).weight ≤ score a / (cust a).weight)
      (Classical.propDecidable _))
    (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (score b / (cust b).weight) (score a / (cust a).weight))
    (List.finRange n)
  exact h.imp fun {a b} hab ↦ by simpa [decide_eq_true_eq] using hab

/-- Greedy 0/1 Knapsack heuristic sorting customers by nonincreasing `score i / w_i` and packing
sequentially up to capacity `C`. -/
noncomputable def greedyKnapsackByScore {n : ℕ} (cust : Fin n → Customer)
    (score : Fin n → ℝ) (C : ℝ) : Finset (Fin n) :=
  greedySelectList cust (greedySortedCandidates cust score) C

theorem greedyKnapsackByScore_def {n : ℕ} (cust : Fin n → Customer)
    (score : Fin n → ℝ) (C : ℝ) :
    greedyKnapsackByScore cust score C =
      greedySelectList cust (greedySortedCandidates cust score) C := rfl

/-- Classical greedy 0/1 Knapsack baseline sorting customers by `v_i / w_i`. -/
noncomputable def greedyKnapsackClassical {n : ℕ} (cust : Fin n → Customer) (C : ℝ) :
    Finset (Fin n) :=
  greedyKnapsackByScore cust (fun i ↦ (cust i).value) C

theorem greedyKnapsackClassical_def {n : ℕ} (cust : Fin n → Customer) (C : ℝ) :
    greedyKnapsackClassical cust C =
      greedyKnapsackByScore cust (fun i ↦ (cust i).value) C := rfl

/-- Priority-weighted greedy 0/1 Knapsack baseline sorting customers by `(v_i * p_i ^ q) / w_i`. -/
noncomputable def greedyKnapsackPriority {n : ℕ} (cust : Fin n → Customer) (q C : ℝ) :
    Finset (Fin n) :=
  greedyKnapsackByScore cust (fun i ↦ itemPriorityValue (cust i) q) C

theorem greedyKnapsackPriority_def {n : ℕ} (cust : Fin n → Customer) (q C : ℝ) :
    greedyKnapsackPriority cust q C =
      greedyKnapsackByScore cust (fun i ↦ itemPriorityValue (cust i) q) C := rfl

/-- For every nonnegative capacity `0 ≤ C` and score function, `greedyKnapsackByScore` returns a
capacity-feasible customer subset. -/
theorem greedyKnapsackByScore_feasible {n : ℕ} (cust : Fin n → Customer)
    (score : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    IsKnapsackFeasible cust C (greedyKnapsackByScore cust score C) :=
  greedySelectList_weight_le cust _ (greedySortedCandidates_nodup cust score) hC

theorem greedyKnapsackClassical_feasible {n : ℕ} (cust : Fin n → Customer) {C : ℝ}
    (hC : 0 ≤ C) :
    IsKnapsackFeasible cust C (greedyKnapsackClassical cust C) :=
  greedyKnapsackByScore_feasible cust _ hC

theorem greedyKnapsackPriority_feasible {n : ℕ} (cust : Fin n → Customer) (q : ℝ) {C : ℝ}
    (hC : 0 ≤ C) :
    IsKnapsackFeasible cust C (greedyKnapsackPriority cust q C) :=
  greedyKnapsackByScore_feasible cust _ hC

/-- Because `greedyKnapsackByScore` is capacity-feasible, its priority-weighted objective never
exceeds the exact 0/1 Knapsack DP objective on integer-weight instances. -/
theorem knapsackObjective_greedy_le_dp {n : ℕ} {cust : Fin n → Customer} {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, (cust i).weight = (w i : ℝ)) (score : Fin n → ℝ) (C : ℕ) (q : ℝ) :
    knapsackObjective cust q (greedyKnapsackByScore cust score (C : ℝ)) ≤
      knapsackObjective cust q (customerKnapsackDP cust w C q) :=
  (customerKnapsackDP_isKnapsackOptimal hw C q).2 _
    (greedyKnapsackByScore_feasible cust score (Nat.cast_nonneg C))

private lemma greedySortedCandidates_two_of_gt {cust : Fin 2 → Customer} {score : Fin 2 → ℝ}
    (hgt : score 1 / (cust 1).weight < score 0 / (cust 0).weight) :
    greedySortedCandidates cust score = [0, 1] := by
  have hperm := greedySortedCandidates_perm cust score
  have hfin2 : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  rw [hfin2] at hperm
  have hpair := pairwise_greedySortedCandidates cust score
  have hlen : (greedySortedCandidates cust score).length = 2 := by simpa using hperm.length_eq
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [hab] at hperm hpair
  have hnodup : [a, b].Nodup := hperm.nodup_iff.mpr (by decide)
  have hne : a ≠ b := fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self)
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact hab
  · have hle : score 0 / (cust 0).weight ≤ score 1 / (cust 1).weight :=
      (List.pairwise_cons.mp hpair).1 0 List.mem_cons_self
    exact absurd hgt (not_lt.mpr hle)
  · exact absurd rfl hne

/-- Strict suboptimality of both the classical (`v_i / w_i`) and priority-weighted
(`v_i p_i^q / w_i`) greedy heuristics relative to exact 0/1 Knapsack DP on a concrete positive
2-customer Euclidean instance at `q = 2`. -/
theorem exists_greedy_strictly_suboptimal :
    ∃ (cust : Fin 2 → Customer) (w : Fin 2 → ℕ) (C : ℕ),
      (∀ i : Fin 2, (cust i).IsPositive) ∧
      (∀ i : Fin 2, (cust i).weight = (w i : ℝ)) ∧
      knapsackObjective cust 2 (greedyKnapsackClassical cust (C : ℝ)) <
        knapsackObjective cust 2 (customerKnapsackDP cust w C 2) ∧
      knapsackObjective cust 2 (greedyKnapsackPriority cust 2 (C : ℝ)) <
        knapsackObjective cust 2 (customerKnapsackDP cust w C 2) := by
  classical
  let cust : Fin 2 → Customer := ![mkCustomer 10 20 .high 2 30, mkCustomer 40 60 .high 10 100]
  let w : Fin 2 → ℕ := ![2, 10]
  have hpos : ∀ i : Fin 2, (cust i).IsPositive := fun i ↦ by
    fin_cases i <;> exact mkCustomer_isPositive _ _ _ (by norm_num) (by norm_num)
  have hhw : ∀ i : Fin 2, (cust i).weight = (w i : ℝ) := fun i ↦ by fin_cases i <;> simp [cust, w]
  have hfeas1 : IsKnapsackFeasible cust ((10 : ℕ) : ℝ) {1} := by
    norm_num [IsKnapsackFeasible, knapsackTotalWeight, cust]
  have hle_dp : knapsackObjective cust 2 {1} ≤
      knapsackObjective cust 2 (customerKnapsackDP cust w 10 2) :=
    (customerKnapsackDP_isKnapsackOptimal hhw 10 2).2 {1} hfeas1
  have hlt_obj : knapsackObjective cust 2 {0} < knapsackObjective cust 2 {1} := by
    norm_num [knapsackObjective, itemPriorityValue_two, cust]
  have hsel : greedySelectList cust [0, 1] ((10 : ℕ) : ℝ) = {0} := by
    simp only [greedySelectList]
    norm_num [cust]
  refine ⟨cust, w, 10, hpos, hhw, ?_, ?_⟩
  · have hsort_c : greedySortedCandidates cust (fun i ↦ (cust i).value) = [0, 1] :=
      greedySortedCandidates_two_of_gt (by norm_num [cust])
    rw [greedyKnapsackClassical_def, greedyKnapsackByScore_def, hsort_c, hsel]
    exact lt_of_lt_of_le hlt_obj hle_dp
  · have hsort_p : greedySortedCandidates cust (fun i ↦ itemPriorityValue (cust i) 2) = [0, 1] :=
      greedySortedCandidates_two_of_gt (by norm_num [cust, itemPriorityValue_two])
    rw [greedyKnapsackPriority_def, greedyKnapsackByScore_def, hsort_p, hsel]
    exact lt_of_lt_of_le hlt_obj hle_dp

end GreedyBaseline

/-! ### Priority-exponent sensitivity (`q = 1`, `q = 2`, `q = 3`) -/

section ExponentSensitivity

private lemma subset_fin2_cases (T : Finset (Fin 2)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

private lemma subset_fin3_cases (T : Finset (Fin 3)) :
    T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨
      T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} ∨ T = {0, 1, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ T <;>
    by_cases h1 : (1 : Fin 3) ∈ T <;>
    by_cases h2 : (2 : Fin 3) ∈ T
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr <| Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr <| Or.inr <| Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])

/-- Exponent sensitivity between `q = 1` (linear) and `q = 2` (quadratic): there exists a positive
Euclidean customer instance and capacity `C > 0` such that
1. at `q = 1`, the unique optimal 0/1 Knapsack selection includes a low-priority customer and
   excludes a high-priority customer;
2. at `q = 2`, the unique optimal 0/1 Knapsack selection includes every high-priority customer and
   excludes every low-priority customer. -/
theorem exists_exponent_sensitivity_linear_vs_quadratic :
    ∃ (cust : Fin 2 → Customer) (C : ℝ),
      (∀ i : Fin 2, (cust i).IsPositive) ∧ 0 < C ∧
      (∃! S₁ : Finset (Fin 2), IsKnapsackOptimal cust C 1 S₁) ∧
      (∀ S₁ : Finset (Fin 2), IsKnapsackOptimal cust C 1 S₁ →
        0 < countByPriority cust .low S₁ ∧ countByPriority cust .high S₁ = 0) ∧
      (∃! S₂ : Finset (Fin 2), IsKnapsackOptimal cust C 2 S₂) ∧
      (∀ S₂ : Finset (Fin 2), IsKnapsackOptimal cust C 2 S₂ →
        countByPriority cust .high S₂ = countByPriority cust .high Finset.univ ∧
        countByPriority cust .low S₂ = 0) := by
  let cust : Fin 2 → Customer := ![mkCustomer 15 25 .high 10 20, mkCustomer 75 35 .low 10 100]
  have hpos : ∀ i : Fin 2, (cust i).IsPositive := fun i ↦ by
    fin_cases i <;> exact mkCustomer_isPositive _ _ _ (by norm_num) (by norm_num)
  have hnot_both : ¬ IsKnapsackFeasible cust 10 {0, 1} := by
    norm_num [IsKnapsackFeasible, knapsackTotalWeight, cust]
  have hopt1_uniq : ∀ T : Finset (Fin 2), IsKnapsackOptimal cust 10 1 T ↔ T = {1} := by
    intro T; constructor
    · rintro ⟨hfeas, hmax⟩
      have hge := hmax {1} (by norm_num [IsKnapsackFeasible, knapsackTotalWeight, cust])
      rcases subset_fin2_cases T with rfl | rfl | rfl | rfl
      · norm_num [knapsackObjective, cust] at hge
      · norm_num [knapsackObjective, cust] at hge
      · rfl
      · exact absurd hfeas hnot_both
    · rintro rfl
      refine ⟨by norm_num [IsKnapsackFeasible, knapsackTotalWeight, cust], fun T hT ↦ ?_⟩
      rcases subset_fin2_cases T with rfl | rfl | rfl | rfl
      · norm_num [knapsackObjective, cust]
      · norm_num [knapsackObjective, cust]
      · exact le_rfl
      · exact absurd hT hnot_both
  have hopt2_uniq : ∀ T : Finset (Fin 2), IsKnapsackOptimal cust 10 2 T ↔ T = {0} := by
    intro T; constructor
    · rintro ⟨hfeas, hmax⟩
      have hge := hmax {0} (by norm_num [IsKnapsackFeasible, knapsackTotalWeight, cust])
      rcases subset_fin2_cases T with rfl | rfl | rfl | rfl
      · norm_num [knapsackObjective, itemPriorityValue_two, cust] at hge
      · rfl
      · norm_num [knapsackObjective, itemPriorityValue_two, cust] at hge
      · exact absurd hfeas hnot_both
    · rintro rfl
      refine ⟨by norm_num [IsKnapsackFeasible, knapsackTotalWeight, cust], fun T hT ↦ ?_⟩
      rcases subset_fin2_cases T with rfl | rfl | rfl | rfl
      · norm_num [knapsackObjective, itemPriorityValue_two, cust]
      · exact le_rfl
      · norm_num [knapsackObjective, itemPriorityValue_two, cust]
      · exact absurd hT hnot_both
  refine ⟨cust, 10, hpos, by norm_num,
    ⟨{1}, (hopt1_uniq {1}).mpr rfl, fun T hT ↦ (hopt1_uniq T).mp hT⟩, ?_,
    ⟨{0}, (hopt2_uniq {0}).mpr rfl, fun T hT ↦ (hopt2_uniq T).mp hT⟩, ?_⟩
  · intro S₁ hS₁; rw [(hopt1_uniq S₁).mp hS₁]; decide
  · intro S₂ hS₂; rw [(hopt2_uniq S₂).mp hS₂]; decide

/-- Exponent sensitivity between `q = 2` (quadratic) and `q = 3` (cubic): there exists a positive
Euclidean customer instance and capacity `C > 0` with unique optimal selections `S₂` (at `q = 2`)
and `S₃` (at `q = 3`) such that cubic weighting strictly decreases raw monetary revenue
(`knapsackRevenue cust S₃ < knapsackRevenue cust S₂`) without serving any additional high-priority
customers (`countByPriority cust .high S₃ = countByPriority cust .high S₂`). -/
theorem exists_exponent_sensitivity_cubic_revenue_loss :
    ∃ (cust : Fin 3 → Customer) (C : ℝ) (S₂ S₃ : Finset (Fin 3)),
      (∀ i : Fin 3, (cust i).IsPositive) ∧ 0 < C ∧
      IsKnapsackOptimal cust C 2 S₂ ∧
      (∀ T : Finset (Fin 3), IsKnapsackOptimal cust C 2 T → T = S₂) ∧
      IsKnapsackOptimal cust C 3 S₃ ∧
      (∀ T : Finset (Fin 3), IsKnapsackOptimal cust C 3 T → T = S₃) ∧
      countByPriority cust .high S₃ = countByPriority cust .high S₂ ∧
      knapsackRevenue cust S₃ < knapsackRevenue cust S₂ := by
  let cust : Fin 3 → Customer :=
    ![mkCustomer 20 30 .high 5 100, mkCustomer 50 70 .medium 5 15, mkCustomer 80 40 .low 5 100]
  have hpos : ∀ i : Fin 3, (cust i).IsPositive := fun i ↦ by
    fin_cases i <;> exact mkCustomer_isPositive _ _ _ (by norm_num) (by norm_num)
  have hnot_all : ¬ IsKnapsackFeasible cust 10 {0, 1, 2} := by
    simp [IsKnapsackFeasible, knapsackTotalWeight, Finset.sum_insert, cust]; norm_num
  have hfeas02 : IsKnapsackFeasible cust 10 {0, 2} := by
    simp [IsKnapsackFeasible, knapsackTotalWeight, cust]; norm_num
  have hfeas01 : IsKnapsackFeasible cust 10 {0, 1} := by
    simp [IsKnapsackFeasible, knapsackTotalWeight, cust]; norm_num
  have hlt2 : ∀ T : Finset (Fin 3), IsKnapsackFeasible cust 10 T → T ≠ {0, 2} →
      knapsackObjective cust 2 T < knapsackObjective cust 2 {0, 2} := by
    intro T hT hne
    rcases subset_fin3_cases T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [knapsackObjective, itemPriorityValue_two, cust]
    · norm_num [knapsackObjective, itemPriorityValue_two, cust]
    · norm_num [knapsackObjective, itemPriorityValue_two, cust]
    · norm_num [knapsackObjective, itemPriorityValue_two, cust]
    · norm_num [knapsackObjective, itemPriorityValue_two, cust]
    · exact absurd rfl hne
    · norm_num [knapsackObjective, itemPriorityValue_two, cust]
    · exact absurd hT hnot_all
  have hlt3 : ∀ T : Finset (Fin 3), IsKnapsackFeasible cust 10 T → T ≠ {0, 1} →
      knapsackObjective cust 3 T < knapsackObjective cust 3 {0, 1} := by
    intro T hT hne
    rcases subset_fin3_cases T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [knapsackObjective, itemPriorityValue_three, cust]
    · norm_num [knapsackObjective, itemPriorityValue_three, cust]
    · norm_num [knapsackObjective, itemPriorityValue_three, cust]
    · norm_num [knapsackObjective, itemPriorityValue_three, cust]
    · exact absurd rfl hne
    · norm_num [knapsackObjective, itemPriorityValue_three, cust]
    · norm_num [knapsackObjective, itemPriorityValue_three, cust]
    · exact absurd hT hnot_all
  have hopt2 : IsKnapsackOptimal cust 10 2 {0, 2} :=
    ⟨hfeas02, fun T hT ↦ if h : T = {0, 2} then h ▸ le_rfl else (hlt2 T hT h).le⟩
  have hopt2_uniq : ∀ T : Finset (Fin 3), IsKnapsackOptimal cust 10 2 T → T = {0, 2} := by
    rintro T ⟨hfeas, hmax⟩
    by_contra hne
    exact not_lt_of_ge (hmax {0, 2} hfeas02) (hlt2 T hfeas hne)
  have hopt3 : IsKnapsackOptimal cust 10 3 {0, 1} :=
    ⟨hfeas01, fun T hT ↦ if h : T = {0, 1} then h ▸ le_rfl else (hlt3 T hT h).le⟩
  have hopt3_uniq : ∀ T : Finset (Fin 3), IsKnapsackOptimal cust 10 3 T → T = {0, 1} := by
    rintro T ⟨hfeas, hmax⟩
    by_contra hne
    exact not_lt_of_ge (hmax {0, 1} hfeas01) (hlt3 T hfeas hne)
  refine ⟨cust, 10, {0, 2}, {0, 1}, hpos, by norm_num, hopt2, hopt2_uniq, hopt3, hopt3_uniq,
    by decide, ?_⟩
  norm_num [knapsackRevenue, cust]

end ExponentSensitivity

end Papers.arxiv_2610_36526
