module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Kang, "Learning Structural Hardness
   for Combinatorial Auctions: Instance-Dependent Algorithm Selection via Graph Neural
   Networks", arXiv:2602.14772v1, https://arxiv.org/abs/2602.14772v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.SingleMinded

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Winner Determination Problem: Core Definitions and Greedy-by-Value Allocation

Core mathematical definitions from Section 2 (`main.tex:98-124`), Section 3.1 (`main.tex:136`),
and Appendix D (`main.tex:693-700`) of Sungwoo Kang,
*Learning Structural Hardness for Combinatorial Auctions: Instance-Dependent Algorithm Selection
via Graph Neural Networks* (`arXiv:2602.14772v1`).

## Main definitions

- `WDPInstance`: a capacitated Winner Determination Problem (WDP) instance `(E, B, v, c, C)`
  with strictly positive item capacities `C_e > 0`, bid bundles `E_b ⊆ E`, strictly positive
  bid values `v_b > 0`, and strictly positive bid capacity demands `c_b > 0` (`eq:wdp`).
- `WDPInstance.itemLoad`, `WDPInstance.remainingCap`, `WDPInstance.IsFeasible`,
  `WDPInstance.welfare`, `WDPInstance.IsOptimalWDP`, `WDPInstance.optWDP`: capacity constraints,
  binary-vector equivalence (`eq:wdp`), social welfare objective, and optimal WDP welfare.
- `WDPInstance.HasUnitCapacities`, `WDPInstance.HasUnitDemands`, `WDPInstance.IsUnitInstance`,
  `WDPInstance.IsSingleOccupancy`: unit-capacity, unit-demand, and exact single-occupancy regimes.
- `WDPInstance.conflictGraph`: bid conflict graph `G_I` (`main.tex:695`), with bridge to
  `Cslib.GameTheory.CombinatorialAuction.SingleMinded.IsCompatible`.
- `WDPInstance.greedyStep`, `WDPInstance.greedySelect`, `WDPInstance.IsDecreasingValueOrder`,
  `WDPInstance.canonicalOrder`, `WDPInstance.greedyWDP`, `WDPInstance.greedyRatio`,
  `WDPInstance.greedyOptGap`: the standard greedy-by-value heuristic (Section 2.2) and its
  competitive ratio and optimality gap.
- `WDPInstance.bidDensity`: per-item bid density `d(e) = |{b ∈ B : e ∈ E_b}|` (`main.tex:136`).
- `vertexWeight`, `IsMaxWeightIndepSet`, `indepFinsets`, `optMWIS`,
  `optMWIS_const_one_eq_indepNum`: Maximum-Weight Independent Set (MWIS) objective on Mathlib's
  canonical `SimpleGraph` carrier (`main.tex:695-699`, `main.tex:751-757`).
- `WhaleFishBid`, `WhaleFishPartition`: bid index set `{b_W, b_{F_1}, ..., b_{F_k}}` and item
  partitions for $k$-star / whale-fish trap instances (`main.tex:210-219`).
-/

public section

namespace Papers.arxiv_2602_14772

open Cslib.GameTheory.CombinatorialAuction

/-- A capacitated Winner Determination Problem (WDP) instance over item set `E` and bid set `B`
(Section 2.1, `eq:wdp` in `main.tex:101-110`): each item `e : E` has capacity `cap e > 0`, and
each bid `b : B` has required item bundle `items b ⊆ E`, value `value b > 0`, and capacity demand
`demand b > 0`. -/
@[ext]
structure WDPInstance (E B : Type*) where
  /-- Item capacity $C_e$ for each item $e \in E$. -/
  cap : E → ℝ
  /-- Positivity of item capacities ($C_e > 0$). -/
  cap_pos : ∀ e : E, 0 < cap e
  /-- Required item bundle $E_b \subseteq E$ for each bid $b \in \mathcal{B}$. -/
  items : B → Finset E
  /-- Bid value $v_b$ for each bid $b \in \mathcal{B}$. -/
  value : B → ℝ
  /-- Positivity of bid values ($v_b > 0$). -/
  value_pos : ∀ b : B, 0 < value b
  /-- Capacity demand $c_b$ for each bid $b \in \mathcal{B}$. -/
  demand : B → ℝ
  /-- Positivity of bid capacity demands ($c_b > 0$). -/
  demand_pos : ∀ b : B, 0 < demand b

namespace WDPInstance

variable {E B : Type*}

/-! ### Capacity Load, Feasibility, and Social Welfare (`eq:wdp`) -/

/-- Total capacity demand $\sum_{b \in S : e \in E_b} c_b$ placed on item `e` by the selected
bid set `S`. -/
noncomputable def itemLoad (I : WDPInstance E B) (S : Finset B) (e : E) : ℝ := by
  classical
  exact ∑ b ∈ S with e ∈ I.items b, I.demand b

/-- Compute `itemLoad` as a filtered `Finset.sum` under any `DecidableEq E` instance. -/
theorem itemLoad_eq_sum_filter [DecidableEq E] (I : WDPInstance E B) (S : Finset B) (e : E) :
    I.itemLoad S e = ∑ b ∈ S with e ∈ I.items b, I.demand b := by
  classical
  unfold itemLoad
  exact Finset.sum_congr
    (Finset.filter_congr_decidable (p := fun b : B ↦ e ∈ I.items b) _ _) fun _ _ ↦ rfl

/-- `itemLoad` written as a sum with an indicator function over `S`. -/
theorem itemLoad_eq_sum_ite [DecidableEq E] (I : WDPInstance E B) (S : Finset B) (e : E) :
    I.itemLoad S e = ∑ b ∈ S, if e ∈ I.items b then I.demand b else 0 := by
  rw [I.itemLoad_eq_sum_filter, Finset.sum_filter]

@[simp]
theorem itemLoad_empty (I : WDPInstance E B) (e : E) : I.itemLoad ∅ e = 0 := by
  classical
  simp [I.itemLoad_eq_sum_filter]

theorem itemLoad_singleton [DecidableEq E] (I : WDPInstance E B) (b : B) (e : E) :
    I.itemLoad {b} e = if e ∈ I.items b then I.demand b else 0 := by
  have h := I.itemLoad_eq_sum_ite {b} e
  simpa using h

theorem itemLoad_singleton_of_mem (I : WDPInstance E B) {b : B} {e : E} (he : e ∈ I.items b) :
    I.itemLoad {b} e = I.demand b := by
  classical
  simp [I.itemLoad_singleton, he]

theorem itemLoad_singleton_of_notMem (I : WDPInstance E B) {b : B} {e : E} (he : e ∉ I.items b) :
    I.itemLoad {b} e = 0 := by
  classical
  simp [I.itemLoad_singleton, he]

theorem itemLoad_insert_of_notMem [DecidableEq E] [DecidableEq B] (I : WDPInstance E B) {b : B}
    {S : Finset B} (hb : b ∉ S) (e : E) :
    I.itemLoad (insert b S) e = (if e ∈ I.items b then I.demand b else 0) + I.itemLoad S e := by
  simp only [I.itemLoad_eq_sum_ite, Finset.sum_insert hb]

theorem itemLoad_insert_of_mem_items [DecidableEq B] (I : WDPInstance E B) {b : B} {S : Finset B}
    (hb : b ∉ S) {e : E} (he : e ∈ I.items b) :
    I.itemLoad (insert b S) e = I.demand b + I.itemLoad S e := by
  classical
  simp [itemLoad_insert_of_notMem I hb e, he]

theorem itemLoad_insert_of_notMem_items [DecidableEq B] (I : WDPInstance E B) {b : B} {S : Finset B}
    (hb : b ∉ S) {e : E} (he : e ∉ I.items b) :
    I.itemLoad (insert b S) e = I.itemLoad S e := by
  classical
  simp [itemLoad_insert_of_notMem I hb e, he]

theorem itemLoad_pair_of_ne [DecidableEq E] [DecidableEq B] (I : WDPInstance E B) {b₁ b₂ : B}
    (hne : b₁ ≠ b₂) (e : E) :
    I.itemLoad ({b₁, b₂} : Finset B) e =
      (if e ∈ I.items b₁ then I.demand b₁ else 0) +
        (if e ∈ I.items b₂ then I.demand b₂ else 0) := by
  rw [itemLoad_insert_of_notMem I (by simp [hne]), itemLoad_singleton]

theorem itemLoad_nonneg (I : WDPInstance E B) (S : Finset B) (e : E) : 0 ≤ I.itemLoad S e := by
  classical
  rw [itemLoad_eq_sum_filter]
  exact Finset.sum_nonneg fun b _ ↦ le_of_lt (I.demand_pos b)

/-- Capacity load on item `e` is monotone in the selected bid set `S`. -/
@[gcongr]
theorem itemLoad_mono (I : WDPInstance E B) {S T : Finset B} (hST : S ⊆ T) (e : E) :
    I.itemLoad S e ≤ I.itemLoad T e := by
  classical
  rw [itemLoad_eq_sum_filter, itemLoad_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hST)
    fun b _ _ ↦ le_of_lt (I.demand_pos b)

/-- Remaining capacity $C_e - \sum_{b \in S : e \in E_b} c_b$ on item `e` after accepting `S`. -/
noncomputable def remainingCap (I : WDPInstance E B) (S : Finset B) (e : E) : ℝ :=
  I.cap e - I.itemLoad S e

/-- A bid subset `S : Finset B` is a **feasible WDP allocation** (`eq:wdp`, `main.tex:108`) if
total demand on every item `e : E` does not exceed its capacity `I.cap e`. -/
def IsFeasible (I : WDPInstance E B) (S : Finset B) : Prop :=
  ∀ e : E, I.itemLoad S e ≤ I.cap e

theorem isFeasible_iff (I : WDPInstance E B) (S : Finset B) :
    I.IsFeasible S ↔ ∀ e : E, I.itemLoad S e ≤ I.cap e := by rfl

theorem IsFeasible.load_le {I : WDPInstance E B} {S : Finset B} (h : I.IsFeasible S) (e : E) :
    I.itemLoad S e ≤ I.cap e :=
  h e

@[simp]
theorem isFeasible_empty (I : WDPInstance E B) : I.IsFeasible ∅ := fun e ↦ by
  rw [itemLoad_empty]
  exact le_of_lt (I.cap_pos e)

/-- Any subset of a feasible WDP allocation is feasible. -/
theorem IsFeasible.subset {I : WDPInstance E B} {S T : Finset B} (hT : I.IsFeasible T)
    (hST : S ⊆ T) : I.IsFeasible S :=
  fun e ↦ (I.itemLoad_mono hST e).trans (hT e)

/-- A singleton allocation `{b}` is feasible iff `I.demand b ≤ I.cap e` for every requested item
`e ∈ I.items b`. -/
theorem isFeasible_singleton_iff (I : WDPInstance E B) (b : B) :
    I.IsFeasible {b} ↔ ∀ e ∈ I.items b, I.demand b ≤ I.cap e := by
  classical
  constructor
  · intro h e he
    have := h e
    rwa [itemLoad_singleton_of_mem I he] at this
  · intro h e
    by_cases he : e ∈ I.items b
    · rw [itemLoad_singleton_of_mem I he]
      exact h e he
    · rw [itemLoad_singleton_of_notMem I he]
      exact le_of_lt (I.cap_pos e)

/-- Extending a feasible allocation `S` by a new bid `b ∉ S` preserves feasibility iff every item
requested by `b` has remaining capacity at least `I.demand b` (`main.tex:115`). -/
theorem isFeasible_insert_iff_le_remainingCap [DecidableEq B] {I : WDPInstance E B}
    {S : Finset B} (hS : I.IsFeasible S) {b : B} (hb : b ∉ S) :
    I.IsFeasible (insert b S) ↔ ∀ e ∈ I.items b, I.demand b ≤ I.remainingCap S e := by
  constructor
  · intro h e he
    have hle := h e
    rw [itemLoad_insert_of_mem_items I hb he] at hle
    unfold remainingCap
    linarith
  · intro h e
    by_cases he : e ∈ I.items b
    · rw [itemLoad_insert_of_mem_items I hb he]
      have hrem := h e he
      unfold remainingCap at hrem
      linarith
    · rw [itemLoad_insert_of_notMem_items I hb he]
      exact hS e

/-- Social welfare $\sum_{b \in S} v_b$ of a bid subset `S` (`eq:wdp`, `main.tex:108`). -/
def welfare (I : WDPInstance E B) (S : Finset B) : ℝ :=
  ∑ b ∈ S, I.value b

theorem welfare_eq_sum (I : WDPInstance E B) (S : Finset B) :
    I.welfare S = ∑ b ∈ S, I.value b := by rfl

@[simp]
theorem welfare_empty (I : WDPInstance E B) : I.welfare ∅ = 0 := by
  simp [I.welfare_eq_sum]

@[simp]
theorem welfare_singleton (I : WDPInstance E B) (b : B) : I.welfare {b} = I.value b := by
  simp [I.welfare_eq_sum]

@[simp]
theorem welfare_insert [DecidableEq B] (I : WDPInstance E B) {b : B} {S : Finset B}
    (hb : b ∉ S) : I.welfare (insert b S) = I.value b + I.welfare S := by
  simp [I.welfare_eq_sum, Finset.sum_insert hb]

theorem welfare_nonneg (I : WDPInstance E B) (S : Finset B) : 0 ≤ I.welfare S :=
  Finset.sum_nonneg fun b _ ↦ le_of_lt (I.value_pos b)

/-- Social welfare is monotone in the selected bid set `S`. -/
@[gcongr]
theorem welfare_mono (I : WDPInstance E B) {S T : Finset B} (hST : S ⊆ T) :
    I.welfare S ≤ I.welfare T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun b _ _ ↦ le_of_lt (I.value_pos b)

/-- Equivalence with the binary-vector formulation `x ∈ {0, 1}^B` of `eq:wdp` (`main.tex:108`):
a binary vector `x` satisfies the capacity constraints iff its support `S = {b | x b = 1}` is
feasible, with identical social welfare `∑ b, v_b x_b = welfare S`. -/
theorem binaryVector_equiv [Fintype B] [DecidableEq E] (I : WDPInstance E B) (x : B → ℝ)
    (hx : ∀ b : B, x b = 0 ∨ x b = 1) :
    (∀ e : E, (∑ b : B with e ∈ I.items b, I.demand b * x b) ≤ I.cap e) ↔
      I.IsFeasible (by classical exact Finset.univ.filter fun b ↦ x b = 1) := by
  classical
  refine forall_congr' fun e ↦ ?_
  have hsum :
      (∑ b : B with e ∈ I.items b, I.demand b * x b) =
        I.itemLoad (Finset.univ.filter fun b ↦ x b = 1) e := by
    rw [itemLoad_eq_sum_filter, Finset.sum_filter, Finset.sum_filter]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases hx b with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum]

/-- Binary-vector welfare matches `I.welfare` on the support `{b | x b = 1}` (`eq:wdp`). -/
theorem binaryVector_welfare_eq [Fintype B] (I : WDPInstance E B) (x : B → ℝ)
    (hx : ∀ b : B, x b = 0 ∨ x b = 1) :
    (∑ b : B, I.value b * x b) =
      I.welfare (by classical exact Finset.univ.filter fun b ↦ x b = 1) := by
  classical
  rw [I.welfare_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases hx b with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### Optimal WDP Allocations and Optimal Welfare -/

/-- A bid subset `S` is an **optimal WDP allocation** for `I` if `S` is feasible and achieves
maximum social welfare over all feasible allocations. -/
@[mk_iff]
structure IsOptimalWDP (I : WDPInstance E B) (S : Finset B) : Prop where
  /-- `S` satisfies every item capacity constraint. -/
  feasible : I.IsFeasible S
  /-- No feasible allocation achieves strictly greater welfare than `S`. -/
  maximum : ∀ T : Finset B, I.IsFeasible T → I.welfare T ≤ I.welfare S

/-- The finite set of all feasible WDP allocations of `I`. -/
noncomputable def feasibleFinsets [Fintype B] (I : WDPInstance E B) : Finset (Finset B) := by
  classical
  exact Finset.univ.filter I.IsFeasible

theorem mem_feasibleFinsets [Fintype B] (I : WDPInstance E B) (S : Finset B) :
    S ∈ I.feasibleFinsets ↔ I.IsFeasible S := by
  classical
  simp [feasibleFinsets, I.isFeasible_iff]

theorem empty_mem_feasibleFinsets [Fintype B] (I : WDPInstance E B) : ∅ ∈ I.feasibleFinsets :=
  (I.mem_feasibleFinsets ∅).mpr I.isFeasible_empty

/-- The optimal WDP social welfare $\mathrm{OPT}_{\mathrm{WDP}}(\mathcal{I})$ (`eq:wdp`,
`main.tex:108`, `main.tex:698`). -/
noncomputable def optWDP [Fintype B] (I : WDPInstance E B) : ℝ :=
  I.feasibleFinsets.sup' ⟨∅, I.empty_mem_feasibleFinsets⟩ I.welfare

/-- Every feasible allocation has welfare at most `I.optWDP`. -/
theorem welfare_le_optWDP [Fintype B] {I : WDPInstance E B} {S : Finset B} (hS : I.IsFeasible S) :
    I.welfare S ≤ I.optWDP :=
  Finset.le_sup' I.welfare ((I.mem_feasibleFinsets S).mpr hS)

/-- Every finite WDP instance admits an optimal feasible allocation attaining `I.optWDP`. -/
theorem exists_isOptimalWDP [Fintype B] (I : WDPInstance E B) :
    ∃ S : Finset B, I.IsOptimalWDP S ∧ I.welfare S = I.optWDP := by
  obtain ⟨S, hSmem, hmax⟩ :=
    I.feasibleFinsets.exists_mem_eq_sup' ⟨∅, I.empty_mem_feasibleFinsets⟩ I.welfare
  have hSfeas : I.IsFeasible S := (I.mem_feasibleFinsets S).mp hSmem
  refine ⟨S, ⟨hSfeas, fun T hT ↦ ?_⟩, hmax.symm⟩
  exact (I.welfare_le_optWDP hT).trans_eq hmax

/-- Every optimal WDP allocation attains `I.optWDP`. -/
theorem IsOptimalWDP.welfare_eq_optWDP [Fintype B] {I : WDPInstance E B} {S : Finset B}
    (hS : I.IsOptimalWDP S) : I.welfare S = I.optWDP := by
  obtain ⟨T, hT, hTeq⟩ := I.exists_isOptimalWDP
  exact le_antisymm (I.welfare_le_optWDP hS.feasible) (hTeq ▸ hS.maximum T hT.feasible)

/-- Characterization of optimal WDP allocations in terms of `I.optWDP`. -/
theorem isOptimalWDP_iff_isFeasible_and_welfare_eq [Fintype B] (I : WDPInstance E B)
    (S : Finset B) : I.IsOptimalWDP S ↔ I.IsFeasible S ∧ I.welfare S = I.optWDP :=
  ⟨fun hS ↦ ⟨hS.feasible, hS.welfare_eq_optWDP⟩,
    fun ⟨hS, heq⟩ ↦ ⟨hS, fun _ hT ↦ (I.welfare_le_optWDP hT).trans_eq heq.symm⟩⟩

theorem optWDP_nonneg [Fintype B] (I : WDPInstance E B) : 0 ≤ I.optWDP := by
  simpa using I.welfare_le_optWDP (S := ∅) I.isFeasible_empty

theorem optWDP_pos_of_feasible_singleton [Fintype B] {I : WDPInstance E B} {b : B}
    (hb : I.IsFeasible {b}) : 0 < I.optWDP :=
  (I.value_pos b).trans_le (by simpa using I.welfare_le_optWDP hb)

/-! ### Unit Capacities, Unit Demands, Single-Occupancy, and Conflict Graph -/

/-- Every item has unit capacity ($C_e = 1$). -/
def HasUnitCapacities (I : WDPInstance E B) : Prop :=
  ∀ e : E, I.cap e = 1

theorem hasUnitCapacities_iff (I : WDPInstance E B) :
    I.HasUnitCapacities ↔ ∀ e : E, I.cap e = 1 := by rfl

/-- Every bid has unit capacity demand ($c_b = 1$). -/
def HasUnitDemands (I : WDPInstance E B) : Prop :=
  ∀ b : B, I.demand b = 1

theorem hasUnitDemands_iff (I : WDPInstance E B) :
    I.HasUnitDemands ↔ ∀ b : B, I.demand b = 1 := by rfl

/-- Unit-capacity, unit-demand WDP instance ($C_e = 1$ for all $e$, $c_b = 1$ for all $b$). -/
@[mk_iff]
structure IsUnitInstance (I : WDPInstance E B) : Prop where
  /-- Every item has unit capacity $C_e = 1$. -/
  unit_cap : I.HasUnitCapacities
  /-- Every bid has unit demand $c_b = 1$. -/
  unit_demand : I.HasUnitDemands

/-- Exact single-occupancy condition characterizing when WDP feasibility coincides with
independence in the bid conflict graph: every single bid is individually feasible, and any two
distinct bids sharing an item exceed capacity on at least one shared item. -/
@[mk_iff]
structure IsSingleOccupancy (I : WDPInstance E B) : Prop where
  /-- Every single bid is individually feasible on each item it requests. -/
  single_feasible : ∀ b : B, ∀ e ∈ I.items b, I.demand b ≤ I.cap e
  /-- Any two distinct bids sharing an item exceed capacity on some shared item. -/
  pair_exceeds :
    ∀ b₁ b₂ : B, b₁ ≠ b₂ → (∃ e : E, e ∈ I.items b₁ ∧ e ∈ I.items b₂) →
      ∃ e : E, e ∈ I.items b₁ ∧ e ∈ I.items b₂ ∧ I.cap e < I.demand b₁ + I.demand b₂

/-- Every unit-capacity, unit-demand WDP instance satisfies `IsSingleOccupancy`. -/
theorem IsUnitInstance.isSingleOccupancy {I : WDPInstance E B} (h : I.IsUnitInstance) :
    I.IsSingleOccupancy := by
  refine ⟨fun b e _ ↦ by rw [h.unit_cap e, h.unit_demand b], fun b₁ b₂ _ ⟨e, he₁, he₂⟩ ↦ ?_⟩
  refine ⟨e, he₁, he₂, ?_⟩
  rw [h.unit_cap e, h.unit_demand b₁, h.unit_demand b₂]
  norm_num

/-- The bid conflict graph $G_\mathcal{I} = (\mathcal{B}, E_c)$ (`main.tex:695`): two distinct
bids $b_1 \neq b_2$ are adjacent iff they share at least one required item
($\mathrm{items}(b_1) \cap \mathrm{items}(b_2) \neq \emptyset$). -/
def conflictGraph (I : WDPInstance E B) : SimpleGraph B where
  Adj b₁ b₂ := b₁ ≠ b₂ ∧ ∃ e : E, e ∈ I.items b₁ ∧ e ∈ I.items b₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.2, he.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem conflictGraph_adj_iff (I : WDPInstance E B) (b₁ b₂ : B) :
    I.conflictGraph.Adj b₁ b₂ ↔ b₁ ≠ b₂ ∧ ∃ e : E, e ∈ I.items b₁ ∧ e ∈ I.items b₂ := by rfl

theorem conflictGraph_adj_iff_not_disjoint (I : WDPInstance E B) (b₁ b₂ : B) :
    I.conflictGraph.Adj b₁ b₂ ↔ b₁ ≠ b₂ ∧ ¬ Disjoint (I.items b₁) (I.items b₂) := by
  simp only [I.conflictGraph_adj_iff, Finset.not_disjoint_iff]

/-- Independent sets of `I.conflictGraph` are precisely bid sets with pairwise disjoint item
bundles. -/
theorem isIndepSet_conflictGraph_iff_pairwiseDisjoint (I : WDPInstance E B) (S : Set B) :
    I.conflictGraph.IsIndepSet S ↔ S.PairwiseDisjoint I.items := by
  constructor
  · intro hInd b₁ hb₁ b₂ hb₂ hne
    by_contra hnd
    exact hInd hb₁ hb₂ hne ((I.conflictGraph_adj_iff_not_disjoint b₁ b₂).mpr ⟨hne, hnd⟩)
  · intro hDisj b₁ hb₁ b₂ hb₂ hne hadj
    exact ((I.conflictGraph_adj_iff_not_disjoint b₁ b₂).mp hadj).2 (hDisj hb₁ hb₂ hne)

/-- Convert a WDP instance into a `CslibFrontier` single-minded bid profile
(`Cslib.GameTheory.CombinatorialAuction.SingleMinded.SingleMindedBid`). -/
def toSingleMindedProfile (I : WDPInstance E B) : B → SingleMinded.SingleMindedBid E :=
  fun b ↦ ⟨I.items b, I.value b⟩

/-- Independent sets in the bid conflict graph coincide with compatible winner sets in
`CslibFrontier`'s single-minded combinatorial auction formulation. -/
theorem isIndepSet_conflictGraph_iff_isCompatible (I : WDPInstance E B) (S : Finset B) :
    I.conflictGraph.IsIndepSet (S : Set B) ↔
      SingleMinded.IsCompatible I.toSingleMindedProfile S := by
  rw [I.isIndepSet_conflictGraph_iff_pairwiseDisjoint]
  rfl

/-! ### Greedy-by-Value Heuristic (Section 2.2, `main.tex:113-117`) -/

/-- One step of the greedy-by-value heuristic: accept bid `b` into `acc` iff `insert b acc`
remains feasible (equivalently, sufficient capacity remains on all items in `I.items b`). -/
noncomputable def greedyStep (I : WDPInstance E B) (acc : Finset B) (b : B) : Finset B := by
  classical
  exact if I.IsFeasible (insert b acc) then insert b acc else acc

/-- Execute greedy selection along a bid ordering `order : List B`, starting from `∅`. -/
noncomputable def greedySelect (I : WDPInstance E B) (order : List B) : Finset B :=
  order.foldl I.greedyStep ∅

theorem greedySelect_cons (I : WDPInstance E B) (b : B) (rest : List B) :
    I.greedySelect (b :: rest) = rest.foldl I.greedyStep (I.greedyStep ∅ b) := by rfl

theorem greedyStep_of_feasible [DecidableEq B] (I : WDPInstance E B) {acc : Finset B} {b : B}
    (h : I.IsFeasible (insert b acc)) : I.greedyStep acc b = insert b acc := by
  unfold greedyStep
  split_ifs with h'
  · ext x; simp
  · exact absurd (h : I.IsFeasible (insert b acc)) (by convert h')

theorem greedyStep_of_infeasible [DecidableEq B] (I : WDPInstance E B) {acc : Finset B} {b : B}
    (h : ¬ I.IsFeasible (insert b acc)) : I.greedyStep acc b = acc := by
  unfold greedyStep
  split_ifs with h'
  · exact absurd (by convert h' : I.IsFeasible (insert b acc)) h
  · rfl

theorem isFeasible_greedyStep (I : WDPInstance E B) {acc : Finset B} (hacc : I.IsFeasible acc)
    (b : B) : I.IsFeasible (I.greedyStep acc b) := by
  classical
  by_cases h : I.IsFeasible (insert b acc)
  · rwa [greedyStep_of_feasible I h]
  · rwa [greedyStep_of_infeasible I h]

private theorem isFeasible_foldl_greedyStep (I : WDPInstance E B) (l : List B) {acc : Finset B}
    (hacc : I.IsFeasible acc) : I.IsFeasible (l.foldl I.greedyStep acc) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons b _ ih => exact ih (I.isFeasible_greedyStep hacc b)

/-- Greedy selection always outputs a feasible WDP allocation. -/
theorem isFeasible_greedySelect (I : WDPInstance E B) (order : List B) :
    I.IsFeasible (I.greedySelect order) :=
  I.isFeasible_foldl_greedyStep order I.isFeasible_empty

/-- If no bid in `rest` can be feasibly added to `acc`, `foldl greedyStep` fixes `acc`. -/
theorem foldl_greedyStep_eq_of_forall_infeasible [DecidableEq B] (I : WDPInstance E B)
    (rest : List B) (acc : Finset B)
    (h : ∀ b ∈ rest, ¬ I.IsFeasible (insert b acc)) :
    rest.foldl I.greedyStep acc = acc := by
  induction rest with
  | nil => rfl
  | cons b _ ih =>
    simp only [List.foldl_cons]
    rw [I.greedyStep_of_infeasible (h b List.mem_cons_self)]
    exact ih fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb')

/-- A list `order : List B` is a valid **decreasing-value bid ordering** for `I` if it lists
every bid in `B` once in non-increasing order of bid value `I.value`. -/
@[mk_iff]
structure IsDecreasingValueOrder [Fintype B] (I : WDPInstance E B) (order : List B) : Prop where
  /-- Every bid appears at most once. -/
  nodup : order.Nodup
  /-- Every bid in `B` appears in the list. -/
  complete : ∀ b : B, b ∈ order
  /-- Bid values are non-increasing along the list. -/
  sorted : order.Pairwise fun b₁ b₂ ↦ I.value b₂ ≤ I.value b₁

/-- If a unique bid `b₀` strictly maximizes `I.value` over all other bids, then every valid
decreasing-value ordering starts with `b₀`. -/
theorem IsDecreasingValueOrder.head_eq_of_strict_max [Fintype B] {I : WDPInstance E B}
    {order : List B} (hord : I.IsDecreasingValueOrder order) {b₀ : B}
    (hmax : ∀ b : B, b ≠ b₀ → I.value b < I.value b₀) :
    ∃ rest : List B, order = b₀ :: rest ∧ b₀ ∉ rest ∧ ∀ b ∈ rest, b ≠ b₀ := by
  cases order with
  | nil =>
    exact absurd (hord.complete b₀) List.not_mem_nil
  | cons a rest =>
    have ha : a = b₀ := by
      by_contra hne
      have hb₀mem : b₀ ∈ rest := by
        rcases List.mem_cons.mp (hord.complete b₀) with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
      have hle : I.value b₀ ≤ I.value a := (List.pairwise_cons.mp hord.sorted).1 b₀ hb₀mem
      linarith [hmax a hne]
    subst ha
    have hnd := List.nodup_cons.mp hord.nodup
    exact ⟨rest, rfl, hnd.1, fun b hb hEq ↦ hnd.1 (hEq ▸ hb)⟩

/-- Total preorder comparing bids by decreasing value, breaking ties by a `LinearOrder` on `B`. -/
private def canonicalOrderRel [LinearOrder B] (I : WDPInstance E B) (b₁ b₂ : B) : Prop :=
  I.value b₂ < I.value b₁ ∨ (I.value b₁ = I.value b₂ ∧ b₁ ≤ b₂)

private theorem canonicalOrderRel_trans [LinearOrder B] (I : WDPInstance E B) :
    ∀ a b c : B, I.canonicalOrderRel a b → I.canonicalOrderRel b c → I.canonicalOrderRel a c := by
  rintro a b c (h₁ | ⟨he₁, hle₁⟩) (h₂ | ⟨he₂, hle₂⟩)
  · exact Or.inl (h₂.trans h₁)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₁.symm ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂, hle₁.trans hle₂⟩

private theorem canonicalOrderRel_antisymm [LinearOrder B] (I : WDPInstance E B) :
    ∀ a b : B, I.canonicalOrderRel a b → I.canonicalOrderRel b a → a = b := by
  rintro a b (h₁ | ⟨he₁, hle₁⟩) (h₂ | ⟨he₂, hle₂⟩)
  · exact absurd (h₁.trans h₂) (lt_irrefl _)
  · exact absurd (he₂ ▸ h₁) (lt_irrefl _)
  · exact absurd (he₁ ▸ h₂) (lt_irrefl _)
  · exact le_antisymm hle₁ hle₂

private theorem canonicalOrderRel_total [LinearOrder B] (I : WDPInstance E B) :
    ∀ a b : B, I.canonicalOrderRel a b ∨ I.canonicalOrderRel b a := by
  intro a b
  rcases lt_trichotomy (I.value a) (I.value b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total a b with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inl (Or.inl hgt)

/-- Canonical decreasing-value ordering of all bids in `B` (ties broken by `[LinearOrder B]`). -/
noncomputable def canonicalOrder [Fintype B] [LinearOrder B] (I : WDPInstance E B) : List B := by
  classical
  let _ : IsTrans B I.canonicalOrderRel := ⟨I.canonicalOrderRel_trans⟩
  let _ : Std.Antisymm I.canonicalOrderRel := ⟨I.canonicalOrderRel_antisymm⟩
  let _ : Std.Total I.canonicalOrderRel := ⟨I.canonicalOrderRel_total⟩
  exact Finset.univ.sort I.canonicalOrderRel

/-- `I.canonicalOrder` is a valid decreasing-value ordering. -/
theorem isDecreasingValueOrder_canonicalOrder [Fintype B] [LinearOrder B] (I : WDPInstance E B) :
    I.IsDecreasingValueOrder I.canonicalOrder := by
  classical
  let _ : IsTrans B I.canonicalOrderRel := ⟨I.canonicalOrderRel_trans⟩
  let _ : Std.Antisymm I.canonicalOrderRel := ⟨I.canonicalOrderRel_antisymm⟩
  let _ : Std.Total I.canonicalOrderRel := ⟨I.canonicalOrderRel_total⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [canonicalOrder]
  · intro b
    simp [canonicalOrder]
  · have hpair : I.canonicalOrder.Pairwise I.canonicalOrderRel := by
      simp [canonicalOrder]
    exact hpair.imp fun {b₁ b₂} h ↦ by
      rcases h with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq.symm

/-- Canonical greedy-by-value allocation on `I` using `I.canonicalOrder`. -/
noncomputable def greedyWDP [Fintype B] [LinearOrder B] (I : WDPInstance E B) : Finset B :=
  I.greedySelect I.canonicalOrder

theorem isFeasible_greedyWDP [Fintype B] [LinearOrder B] (I : WDPInstance E B) :
    I.IsFeasible I.greedyWDP :=
  I.isFeasible_greedySelect I.canonicalOrder

/-- Greedy competitive ratio $\rho_{\mathrm{greedy}}(\mathcal{I}) =
\mathrm{welfare}(\text{greedy}) / \mathrm{OPT}_{\mathrm{WDP}}(\mathcal{I})$ (`main.tex:215`). -/
noncomputable def greedyRatio [Fintype B] (I : WDPInstance E B) (order : List B) : ℝ :=
  I.welfare (I.greedySelect order) / I.optWDP

theorem greedyRatio_eq_div [Fintype B] (I : WDPInstance E B) (order : List B) :
    I.greedyRatio order = I.welfare (I.greedySelect order) / I.optWDP := by rfl

/-- Greedy optimality gap $1 - \rho_{\mathrm{greedy}}(\mathcal{I})$ (`main.tex:122`). -/
noncomputable def greedyOptGap [Fintype B] (I : WDPInstance E B) (order : List B) : ℝ :=
  1 - I.greedyRatio order

theorem greedyOptGap_eq_sub [Fintype B] (I : WDPInstance E B) (order : List B) :
    I.greedyOptGap order = 1 - I.greedyRatio order := by rfl

theorem welfare_greedySelect_le_optWDP [Fintype B] (I : WDPInstance E B) (order : List B) :
    I.welfare (I.greedySelect order) ≤ I.optWDP :=
  I.welfare_le_optWDP (I.isFeasible_greedySelect order)

theorem greedyRatio_nonneg [Fintype B] (I : WDPInstance E B) (order : List B) :
    0 ≤ I.greedyRatio order :=
  div_nonneg (I.welfare_nonneg _) I.optWDP_nonneg

theorem greedyRatio_le_one [Fintype B] (I : WDPInstance E B) (order : List B) :
    I.greedyRatio order ≤ 1 := by
  unfold greedyRatio
  by_cases hopt : I.optWDP = 0
  · simp [hopt]
  · have hpos : 0 < I.optWDP := lt_of_le_of_ne I.optWDP_nonneg (Ne.symm hopt)
    exact (div_le_one hpos).mpr (I.welfare_greedySelect_le_optWDP order)

theorem greedyOptGap_nonneg [Fintype B] (I : WDPInstance E B) (order : List B) :
    0 ≤ I.greedyOptGap order := by
  unfold greedyOptGap
  linarith [I.greedyRatio_le_one order]

theorem greedyOptGap_le_one [Fintype B] (I : WDPInstance E B) (order : List B) :
    I.greedyOptGap order ≤ 1 := by
  unfold greedyOptGap
  linarith [I.greedyRatio_nonneg order]

/-! ### Structural Features: Bid Density (Section 3.1, `main.tex:136`) -/

/-- Per-item bid density $d(e) = |\{b \in \mathcal{B} : e \in E_b\}|$ counting bids competing for
item `e` (`main.tex:136`). -/
noncomputable def bidDensity [Fintype B] (I : WDPInstance E B) (e : E) : ℕ := by
  classical
  exact (Finset.univ.filter fun b : B ↦ e ∈ I.items b).card

theorem bidDensity_eq_card_filter [Fintype B] [DecidableEq E] (I : WDPInstance E B) (e : E) :
    I.bidDensity e = (Finset.univ.filter fun b : B ↦ e ∈ I.items b).card := by
  classical
  unfold bidDensity
  congr 1
  exact Finset.filter_congr_decidable (p := fun b : B ↦ e ∈ I.items b) _ _

end WDPInstance

/-! ### Maximum-Weight Independent Set (MWIS) on `SimpleGraph` (`main.tex:695-699`) -/

section MWIS

variable {V : Type*}

/-- Total vertex weight $\sum_{v \in S} w(v)$ of a finite vertex subset `S`. -/
def vertexWeight (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

theorem vertexWeight_eq_sum (w : V → ℝ) (S : Finset V) :
    vertexWeight w S = ∑ v ∈ S, w v := by
  rfl

@[simp]
theorem vertexWeight_empty (w : V → ℝ) : vertexWeight w ∅ = 0 := by
  simp [vertexWeight]

@[simp]
theorem vertexWeight_singleton (w : V → ℝ) (v : V) : vertexWeight w {v} = w v := by
  simp [vertexWeight]

@[simp]
theorem vertexWeight_insert [DecidableEq V] (w : V → ℝ) {v : V} {S : Finset V} (hv : v ∉ S) :
    vertexWeight w (insert v S) = w v + vertexWeight w S := by
  simp [vertexWeight, Finset.sum_insert hv]

theorem vertexWeight_const_one (S : Finset V) :
    vertexWeight (fun _ : V ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [vertexWeight]

theorem WDPInstance.welfare_eq_vertexWeight {E B : Type*} (I : WDPInstance E B) (S : Finset B) :
    I.welfare S = vertexWeight I.value S := by rfl

/-- A vertex finset `S` is a **maximum-weight independent set** (MWIS) of `(G, w)` if `S` is
independent in `G` and achieves maximum weight among all independent finsets of `G`. -/
@[mk_iff]
structure IsMaxWeightIndepSet (G : SimpleGraph V) (w : V → ℝ) (S : Finset V) : Prop where
  /-- `S` is an independent set in `G`. -/
  isIndepSet : G.IsIndepSet (S : Set V)
  /-- Every independent finset of `G` has weight at most that of `S`. -/
  maximum : ∀ T : Finset V, G.IsIndepSet (T : Set V) → vertexWeight w T ≤ vertexWeight w S

/-- The finite set of all independent vertex finsets of `G`. -/
noncomputable def indepFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)

theorem mem_indepFinsets [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ indepFinsets G ↔ G.IsIndepSet (S : Set V) := by
  classical
  simp [indepFinsets]

theorem empty_mem_indepFinsets [Fintype V] (G : SimpleGraph V) : ∅ ∈ indepFinsets G :=
  (mem_indepFinsets G ∅).mpr (by simp [SimpleGraph.IsIndepSet])

/-- The optimal Maximum-Weight Independent Set objective $\mathrm{OPT}_{\mathrm{MWIS}}(G, w)$
(`main.tex:698`). -/
noncomputable def optMWIS [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  (indepFinsets G).sup' ⟨∅, empty_mem_indepFinsets G⟩ (vertexWeight w)

/-- Every independent finset of `G` has weight at most `optMWIS G w`. -/
theorem vertexWeight_le_optMWIS [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : vertexWeight w S ≤ optMWIS G w :=
  Finset.le_sup' (vertexWeight w) ((mem_indepFinsets G S).mpr hS)

/-- Every finite graph admits a maximum-weight independent set attaining `optMWIS G w`. -/
theorem exists_isMaxWeightIndepSet [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    ∃ S : Finset V, IsMaxWeightIndepSet G w S ∧ vertexWeight w S = optMWIS G w := by
  obtain ⟨S, hSmem, hmax⟩ :=
    (indepFinsets G).exists_mem_eq_sup' ⟨∅, empty_mem_indepFinsets G⟩ (vertexWeight w)
  have hSind : G.IsIndepSet (S : Set V) := (mem_indepFinsets G S).mp hSmem
  refine ⟨S, ⟨hSind, fun T hT ↦ ?_⟩, hmax.symm⟩
  exact (vertexWeight_le_optMWIS hT).trans_eq hmax

/-- Any maximum-weight independent set achieves `optMWIS G w`. -/
theorem IsMaxWeightIndepSet.vertexWeight_eq_optMWIS [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    {S : Finset V} (hS : IsMaxWeightIndepSet G w S) : vertexWeight w S = optMWIS G w := by
  obtain ⟨T, hT, hTeq⟩ := exists_isMaxWeightIndepSet G w
  exact le_antisymm (vertexWeight_le_optMWIS hS.isIndepSet) (hTeq ▸ hS.maximum T hT.isIndepSet)

/-- Characterization of maximum-weight independent sets via `optMWIS`. -/
theorem isMaxWeightIndepSet_iff_isIndepSet_and_vertexWeight_eq [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (S : Finset V) :
    IsMaxWeightIndepSet G w S ↔ G.IsIndepSet (S : Set V) ∧ vertexWeight w S = optMWIS G w :=
  ⟨fun hS ↦ ⟨hS.isIndepSet, hS.vertexWeight_eq_optMWIS⟩,
    fun ⟨hS, heq⟩ ↦ ⟨hS, fun _ hT ↦ (vertexWeight_le_optMWIS hT).trans_eq heq.symm⟩⟩

theorem optMWIS_nonneg [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : 0 ≤ optMWIS G w := by
  simpa using vertexWeight_le_optMWIS (G := G) (w := w) (S := ∅) (by simp [SimpleGraph.IsIndepSet])

/-- Under unit weights `w ≡ 1`, `optMWIS G (fun _ ↦ 1)` equals Mathlib's `G.indepNum` cast to `ℝ`
(unweighted Maximum Independent Set, Appendix F, `main.tex:751-757`). -/
theorem optMWIS_const_one_eq_indepNum [Fintype V] (G : SimpleGraph V) :
    optMWIS G (fun _ ↦ (1 : ℝ)) = (G.indepNum : ℝ) := by
  apply le_antisymm
  · obtain ⟨S, hS, hSeq⟩ := exists_isMaxWeightIndepSet G (fun _ ↦ (1 : ℝ))
    rw [← hSeq, vertexWeight_const_one]
    exact_mod_cast hS.isIndepSet.card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    have hle := vertexWeight_le_optMWIS (G := G) (w := fun _ ↦ (1 : ℝ)) hS.isIndepSet
    rw [vertexWeight_const_one, hS.card_eq] at hle
    exact hle

end MWIS

/-! ### Whale-Fish Trap Bids and Item Partitions (Section 4.1, `main.tex:210-219`) -/

/-- The `(k + 1)` bids `{b_W, b_{F_1}, ..., b_{F_k}}` of a `k`-fish whale-fish trap
(`main.tex:212`). -/
inductive WhaleFishBid (k : ℕ) : Type
  /-- The single whale bid `b_W` requesting all items. -/
  | whale : WhaleFishBid k
  /-- The `i`-th fish bid `b_{F_i}` requesting the `i`-th disjoint item bundle. -/
  | fish : Fin k → WhaleFishBid k

namespace WhaleFishBid

/-- Bijection identifying `WhaleFishBid k` with `Fin (k + 1)` (`whale ↦ 0`, `fish i ↦ i.succ`). -/
def toFin (k : ℕ) : WhaleFishBid k ≃ Fin (k + 1) where
  toFun
    | .whale => 0
    | .fish i => i.succ
  invFun j := Fin.cases .whale .fish j
  left_inv b := by
    cases b with
    | whale => rfl
    | fish i => simp
  right_inv j := by
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i; simp

instance instFintypeWhaleFishBid (k : ℕ) : Fintype (WhaleFishBid k) :=
  Fintype.ofEquiv (Fin (k + 1)) (toFin k).symm

instance instLinearOrderWhaleFishBid (k : ℕ) : LinearOrder (WhaleFishBid k) :=
  LinearOrder.lift' (toFin k) (toFin k).injective

theorem whale_ne_fish {k : ℕ} (i : Fin k) : (whale : WhaleFishBid k) ≠ fish i := by
  intro h
  cases h

theorem fish_injective (k : ℕ) : Function.Injective (fish : Fin k → WhaleFishBid k) := by
  intro i j h
  cases h
  rfl

/-- The finset `{b_{F_1}, ..., b_{F_k}}` of all `k` fish bids. -/
def allFish (k : ℕ) : Finset (WhaleFishBid k) :=
  Finset.univ.image fish

@[simp]
theorem mem_allFish_iff {k : ℕ} {b : WhaleFishBid k} :
    b ∈ allFish k ↔ ∃ i : Fin k, b = fish i := by
  simp [allFish, eq_comm]

theorem whale_notMem_allFish (k : ℕ) : (whale : WhaleFishBid k) ∉ allFish k := by
  simp [allFish]

theorem fish_mem_allFish {k : ℕ} (i : Fin k) : fish i ∈ allFish k := by
  simp [allFish]

theorem card_allFish (k : ℕ) : (allFish k).card = k := by
  rw [allFish, Finset.card_image_of_injective _ (fish_injective k), Finset.card_fin]

theorem subset_allFish_iff_whale_notMem {k : ℕ} {S : Finset (WhaleFishBid k)} :
    S ⊆ allFish k ↔ whale ∉ S := by
  constructor
  · intro hsub hmem
    exact whale_notMem_allFish k (hsub hmem)
  · intro hnot b hb
    cases b with
    | whale => exact absurd hb hnot
    | fish i => exact fish_mem_allFish i

end WhaleFishBid

/-- A partition of a finite item set `E` into `k` nonempty, pairwise-disjoint fish bundles
covering `E` (`main.tex:212`). -/
@[ext]
structure WhaleFishPartition (E : Type*) [Fintype E] (k : ℕ) where
  /-- Required item bundle $\mathrm{items}(b_{F_i}) \subseteq E$ for each fish $i$. -/
  fishItems : Fin k → Finset E
  /-- Every fish bid requests at least one item. -/
  nonempty : ∀ i : Fin k, (fishItems i).Nonempty
  /-- Distinct fish bids request pairwise disjoint item bundles. -/
  pairwiseDisjoint : Pairwise fun i j : Fin k ↦ Disjoint (fishItems i) (fishItems j)
  /-- Every item in `E` belongs to some fish bundle ($\bigcup_i \mathrm{items}(b_{F_i}) = E$). -/
  cover : ∀ e : E, ∃ i : Fin k, e ∈ fishItems i

namespace WhaleFishPartition

variable {E : Type*} [Fintype E] {k : ℕ}

/-- The union of all fish bundles equals `Finset.univ` (`⋃_i items(b_{F_i}) = E`). -/
theorem biUnion_fishItems [DecidableEq E] (P : WhaleFishPartition E k) :
    Finset.univ.biUnion P.fishItems = Finset.univ := by
  ext e
  simp [P.cover e]

/-- Every item `e : E` belongs to a unique fish bundle `P.fishItems i`. -/
theorem existsUnique_fish_of_item (P : WhaleFishPartition E k) (e : E) :
    ∃! i : Fin k, e ∈ P.fishItems i := by
  obtain ⟨i, hi⟩ := P.cover e
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hj hi

/-- Canonical `k`-item partition on `Fin k` assigning singleton `{i}` to fish `i`. -/
def finSingletonPartition (k : ℕ) : WhaleFishPartition (Fin k) k where
  fishItems i := {i}
  nonempty i := Finset.singleton_nonempty i
  pairwiseDisjoint _ _ hne := Finset.disjoint_singleton.mpr hne
  cover e := ⟨e, Finset.mem_singleton_self e⟩

end WhaleFishPartition

end Papers.arxiv_2602_14772
