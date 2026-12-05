module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos Dúcz, Anna Gujgiczer, "Domination
   and packing in graphs", arXiv:2602.18402, https://arxiv.org/abs/2602.18402. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Fractional
public import PaperLib.Combinatorics.Domination.Packing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.Domination.Greedy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Domination, Packing, Fractional Relaxations, Degree Bounds, and Second Neighborhoods

Formalization of Section 1 of Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs*
(`arXiv:2602.18402`), verified under standard Lean axioms.

## Main declarations

- **Integer program formulations and LP relaxation chain**:
  - `IsBinaryDominationVector`, `IsBinaryPackingVector`: `{0, 1}`-valued feasible vectors of the
    primal/dual integer programs and their exact correspondence with `SimpleGraph.IsDominatingSet`,
    `SimpleGraph.IsTwoPacking`, `SimpleGraph.dominationNumber`, and `SimpleGraph.packingNumber`.
  - `packingNumber_le_fracPackingNumber` and `domination_packing_lp_chain`:
    `ρ(G) ≤ ρ_f(G) = γ_f(G) ≤ γ(G)` on every finite simple graph `G`.
- **Lovász fractional-to-integral domination ratio**:
  - `lovasz_unshifted_log_counterexample_cycleGraph_five` and
    `lovasz_unshifted_logb_two_counterexample_cycleGraph_five`: genuine-carrier counterexamples on
    the connected `2`-regular cycle `cycleGraph 5` (`γ = 2`, `γ_f = 5 / 3`, `Δ = 2`) refuting the
    unshifted display `γ(G) / γ_f(G) ≤ log(Δ(G))` under both natural and base-`2` logarithms.
  - `dominationNumber_le_one_add_log_mul_fracDominationNumber` and
    `dominationNumber_div_fracDominationNumber_le`: sharp repaired Lovász bound
    `γ(G) / γ_f(G) ≤ 1 + ln(1 + Δ(G))` for every finite nonempty simple graph.
- **Maximum-degree domination–packing bound**:
  - `isDominatingSet_setNeighborSet_of_card_eq_packingNumber` and
    `dominationNumber_le_maxDegree_mul_packingNumber`: union of open neighborhoods of a maximum
    `2`-packing dominates every graph without isolated vertices, yielding `γ(G) ≤ Δ(G) ρ(G)`.
  - `dominationNumber_le_max_one_maxDegree_mul_packingNumber`: unconditional bound
    `γ(G) ≤ max 1 Δ(G) * ρ(G)` allowing isolated vertices.
- **Neighborhood and second-neighborhood API**:
  - `secondOpenNeighborSet`, `secondClosedNeighborSet`, and metric characterizations matching the
    paper's distance-`1` and distance-`2` neighborhood conventions.

## Source correspondence

- `main.tex` (Section 1, lines 66–120):
  - Definitions 1–2 (`main.tex:73-79`) & `\label{eq:LP-relax}` (`main.tex:85-98`):
    `IsBinaryDominationVector`, `IsBinaryPackingVector`, `packingNumber_le_fracPackingNumber`,
    `domination_packing_lp_chain`, `card_le_card_of_isTwoPacking_of_isDominatingSet`.
  - Lovász bound (`main.tex:102-104`): `lovasz_unshifted_log_counterexample_cycleGraph_five`,
    `lovasz_unshifted_logb_two_counterexample_cycleGraph_five`,
    `dominationNumber_le_one_add_log_mul_fracDominationNumber`,
    `dominationNumber_div_fracDominationNumber_le`.
  - Degree bound (`main.tex:107`): `dominationNumber_le_maxDegree_mul_packingNumber`,
    `dominationNumber_le_maxDegree_mul_packingNumber_of_connected`,
    `dominationNumber_le_max_one_maxDegree_mul_packingNumber`.
  - Neighborhood notation (`main.tex:111-118`): `secondOpenNeighborSet`,
    `secondClosedNeighborSet`.

## Formalization Notes

- Unshifted logarithm in the quoted Lovász bound (`main.tex:102-104`): refuted on `cycleGraph 5`
  and repaired with `+ 1` terms (`README.md#formalization-notes` §1). The degree bound at
  `main.tex:107` includes the standard non-isolated-vertex condition (`∀ v, 1 ≤ G.degree v`)
  alongside an unconditional `max 1 G.maxDegree` bound.
-/

public section

namespace Papers.arxiv_2602_18402

open SimpleGraph

/-! ### 1. Integer Program Formulations and LP Relaxation Chain -/

section IntegerProgramsAndLP

variable {V : Type*} [Fintype V]

/-- A binary `{0, 1}`-valued vector `x : V → ℝ` satisfying the closed-neighborhood covering
constraints `∑_{u ∈ N[v]} x_u ≥ 1` for every vertex `v`. -/
def IsBinaryDominationVector (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ v, x v = 0 ∨ x v = 1) ∧ ∀ v, 1 ≤ G.closedNeighborSum x v

theorem isBinaryDominationVector_def (G : SimpleGraph V) (x : V → ℝ) :
    IsBinaryDominationVector G x =
      ((∀ v, x v = 0 ∨ x v = 1) ∧ ∀ v, 1 ≤ G.closedNeighborSum x v) := by
  rfl

@[simp, grind =]
theorem isBinaryDominationVector_iff {G : SimpleGraph V} {x : V → ℝ} :
    IsBinaryDominationVector G x ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧ ∀ v, 1 ≤ G.closedNeighborSum x v := by
  rfl

/-- A binary `{0, 1}`-valued vector `y : V → ℝ` satisfying the closed-neighborhood packing
constraints `∑_{u ∈ N[v]} y_u ≤ 1` for every vertex `v`. -/
def IsBinaryPackingVector (G : SimpleGraph V) (y : V → ℝ) : Prop :=
  (∀ v, y v = 0 ∨ y v = 1) ∧ ∀ v, G.closedNeighborSum y v ≤ 1

theorem isBinaryPackingVector_def (G : SimpleGraph V) (y : V → ℝ) :
    IsBinaryPackingVector G y =
      ((∀ v, y v = 0 ∨ y v = 1) ∧ ∀ v, G.closedNeighborSum y v ≤ 1) := by
  rfl

@[simp, grind =]
theorem isBinaryPackingVector_iff {G : SimpleGraph V} {y : V → ℝ} :
    IsBinaryPackingVector G y ↔
      (∀ v, y v = 0 ∨ y v = 1) ∧ ∀ v, G.closedNeighborSum y v ≤ 1 := by
  rfl

/-- Every feasible `{0, 1}` domination vector is feasible for the fractional domination LP. -/
theorem IsBinaryDominationVector.isFracDomination {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsBinaryDominationVector G x) : G.IsFracDomination x := by
  rw [isFracDomination_iff, isBinaryDominationVector_iff] at *
  refine ⟨fun v ↦ ?_, hx.2⟩
  rcases hx.1 v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every feasible `{0, 1}` packing vector is feasible for the fractional packing LP. -/
theorem IsBinaryPackingVector.isFracPacking {G : SimpleGraph V} {y : V → ℝ}
    (hy : IsBinaryPackingVector G y) : G.IsFracPacking y := by
  rw [isFracPacking_iff, isBinaryPackingVector_iff] at *
  refine ⟨fun v ↦ ?_, hy.2⟩
  rcases hy.1 v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The `{0, 1}` indicator vector of a vertex finset `D` satisfies `IsBinaryDominationVector` if
and only if `D` is a dominating set of `G`. -/
theorem isBinaryDominationVector_indicator_iff [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) :
    IsBinaryDominationVector G (fun v ↦ if v ∈ D then (1 : ℝ) else 0) ↔
      G.IsDominatingSet (D : Set V) := by
  rw [← G.isFracDomination_indicator_iff D, isFracDomination_iff, isBinaryDominationVector_iff]
  refine and_congr_left fun _ ↦ ⟨fun _ v ↦ ?_, fun _ v ↦ ?_⟩
  · by_cases hv : v ∈ D <;> simp [hv]
  · by_cases hv : v ∈ D <;> simp [hv]

/-- The `{0, 1}` indicator vector of a vertex finset `P` satisfies `IsBinaryPackingVector` if and
only if `P` is a `2`-packing of `G`. -/
theorem isBinaryPackingVector_indicator_iff [DecidableEq V] (G : SimpleGraph V)
    (P : Finset V) :
    IsBinaryPackingVector G (fun v ↦ if v ∈ P then (1 : ℝ) else 0) ↔
      G.IsTwoPacking (P : Set V) := by
  rw [isBinaryPackingVector_iff, isTwoPacking_iff]
  refine ⟨fun ⟨_, hsum⟩ u hu v hv hne ↦ ?_, fun hP ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · change Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v)
    rw [Set.disjoint_left]
    intro w hwu hwv
    have hmem_u : u ∈ G.closedNeighborFinset w := by
      rw [mem_closedNeighborFinset]
      exact (G.mem_closedNeighborSet u w).mp hwu |>.imp Eq.symm Adj.symm
    have hmem_v : v ∈ G.closedNeighborFinset w := by
      rw [mem_closedNeighborFinset]
      exact (G.mem_closedNeighborSet v w).mp hwv |>.imp Eq.symm Adj.symm
    have hpair : ({u, v} : Finset V) ⊆ G.closedNeighborFinset w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hmem_u
      · rw [Finset.mem_singleton.mp hz']
        exact hmem_v
    have htwo : (2 : ℝ) ≤ G.closedNeighborSum (fun z ↦ if z ∈ P then (1 : ℝ) else 0) w := by
      rw [G.closedNeighborSum_eq_sum_closedNeighborFinset]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun z ↦ if z ∈ P then (1 : ℝ) else 0) hpair fun z _ _ ↦ by split_ifs <;> norm_num
      have hp : ∑ z ∈ ({u, v} : Finset V), (if z ∈ P then (1 : ℝ) else 0) = 2 := by
        rw [Finset.sum_pair hne]
        simp [Finset.mem_coe.mp hu, Finset.mem_coe.mp hv]
        norm_num
      linarith
    linarith [hsum w]
  · by_cases hv : v ∈ P <;> simp [hv]
  · rw [G.closedNeighborSum_eq_sum_closedNeighborFinset]
    have hsub : (G.closedNeighborFinset v ∩ P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      rw [Finset.mem_inter, mem_closedNeighborFinset] at hu₁ hu₂
      by_contra hne
      have hdisj := hP (Finset.mem_coe.mpr hu₁.2) (Finset.mem_coe.mpr hu₂.2) hne
      exact Set.disjoint_left.mp hdisj
        ((G.mem_closedNeighborSet u₁ v).mpr (hu₁.1.imp Eq.symm Adj.symm))
        ((G.mem_closedNeighborSet u₂ v).mpr (hu₂.1.imp Eq.symm Adj.symm))
    simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hsub

/-- Every feasible `{0, 1}` domination vector has support `{v | x v = 1}` forming a dominating set
whose cardinality equals `∑ v, x v`. -/
theorem isDominatingSet_support_of_isBinaryDominationVector {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsBinaryDominationVector G x) : G.IsDominatingSet {v | x v = 1} := by
  classical
  rw [isBinaryDominationVector_iff] at hx
  let D : Finset V := Finset.univ.filter fun v ↦ x v = 1
  have hxeq : x = fun v ↦ if v ∈ D then (1 : ℝ) else 0 := by
    ext v
    rcases hx.1 v with h0 | h1
    · simp [D, h0]
    · simp [D, h1]
  have hD : G.IsDominatingSet (D : Set V) := by
    rw [← isBinaryDominationVector_indicator_iff, ← hxeq, isBinaryDominationVector_iff]
    exact hx
  convert hD using 1
  ext v
  simp [D]

/-- Every feasible `{0, 1}` packing vector has support `{v | y v = 1}` forming a `2`-packing whose
cardinality equals `∑ v, y v`. -/
theorem isTwoPacking_support_of_isBinaryPackingVector {G : SimpleGraph V} {y : V → ℝ}
    (hy : IsBinaryPackingVector G y) : G.IsTwoPacking {v | y v = 1} := by
  classical
  rw [isBinaryPackingVector_iff] at hy
  let P : Finset V := Finset.univ.filter fun v ↦ y v = 1
  have hyeq : y = fun v ↦ if v ∈ P then (1 : ℝ) else 0 := by
    ext v
    rcases hy.1 v with h0 | h1
    · simp [P, h0]
    · simp [P, h1]
  have hP : G.IsTwoPacking (P : Set V) := by
    rw [← isBinaryPackingVector_indicator_iff, ← hyeq, isBinaryPackingVector_iff]
    exact hy
  convert hP using 1
  ext v
  simp [P]

/-- The domination number lower-bounds the objective value of every feasible `{0, 1}` domination
vector. -/
theorem dominationNumber_le_sum_of_isBinaryDominationVector {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsBinaryDominationVector G x) : (G.dominationNumber : ℝ) ≤ ∑ v : V, x v := by
  classical
  let D : Finset V := Finset.univ.filter fun v ↦ x v = 1
  have hD : G.IsDominatingSet (D : Set V) := by
    convert isDominatingSet_support_of_isBinaryDominationVector hx using 1
    ext v; simp [D]
  rw [isBinaryDominationVector_iff] at hx
  have hsum : ∑ v : V, x v = (D.card : ℝ) := by
    have hxeq : ∀ v, x v = if v ∈ D then (1 : ℝ) else 0 := fun v ↦ by
      rcases hx.1 v with h0 | h1
      · simp [D, h0]
      · simp [D, h1]
    simp [hxeq, Finset.sum_ite_mem]
  rw [hsum]
  exact_mod_cast G.dominationNumber_le_of_isDominatingSet hD

/-- Every finite simple graph admits an optimal `{0, 1}` domination vector attaining
`G.dominationNumber`. -/
theorem exists_isBinaryDominationVector_sum_eq_dominationNumber (G : SimpleGraph V) :
    ∃ x : V → ℝ, IsBinaryDominationVector G x ∧ ∑ v : V, x v = G.dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  refine ⟨fun v ↦ if v ∈ D then (1 : ℝ) else 0,
    (isBinaryDominationVector_indicator_iff G D).mpr hD, ?_⟩
  simp [Finset.sum_ite_mem, hcard]

/-- The packing number upper-bounds the objective value of every feasible `{0, 1}` packing
vector. -/
theorem sum_le_packingNumber_of_isBinaryPackingVector {G : SimpleGraph V} {y : V → ℝ}
    (hy : IsBinaryPackingVector G y) : ∑ v : V, y v ≤ (G.packingNumber : ℝ) := by
  classical
  let P : Finset V := Finset.univ.filter fun v ↦ y v = 1
  have hP : G.IsTwoPacking (P : Set V) := by
    convert isTwoPacking_support_of_isBinaryPackingVector hy using 1
    ext v; simp [P]
  rw [isBinaryPackingVector_iff] at hy
  have hsum : ∑ v : V, y v = (P.card : ℝ) := by
    have hyeq : ∀ v, y v = if v ∈ P then (1 : ℝ) else 0 := fun v ↦ by
      rcases hy.1 v with h0 | h1
      · simp [P, h0]
      · simp [P, h1]
    simp [hyeq, Finset.sum_ite_mem]
  rw [hsum]
  exact_mod_cast G.le_packingNumber_of_isTwoPacking hP

/-- Every finite simple graph admits an optimal `{0, 1}` packing vector attaining
`G.packingNumber`. -/
theorem exists_isBinaryPackingVector_sum_eq_packingNumber (G : SimpleGraph V) :
    ∃ y : V → ℝ, IsBinaryPackingVector G y ∧ ∑ v : V, y v = G.packingNumber := by
  classical
  obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  refine ⟨fun v ↦ if v ∈ P then (1 : ℝ) else 0,
    (isBinaryPackingVector_indicator_iff G P).mpr hP, ?_⟩
  simp [Finset.sum_ite_mem, hcard]

/-- Integral packing relaxes to fractional packing: `ρ(G) ≤ ρ_f(G)` on every finite simple
graph. -/
theorem packingNumber_le_fracPackingNumber (G : SimpleGraph V) :
    (G.packingNumber : ℝ) ≤ G.fracPackingNumber := by
  obtain ⟨y, hy, hsum⟩ := exists_isBinaryPackingVector_sum_eq_packingNumber G
  rw [← hsum]
  exact G.le_fracPackingNumber_of_isFracPacking hy.isFracPacking

/-- Weak-duality and LP-duality chain relating the integral and fractional packing and domination
numbers: `ρ(G) ≤ ρ_f(G) = γ_f(G) ≤ γ(G)`. -/
theorem domination_packing_lp_chain (G : SimpleGraph V) :
    (G.packingNumber : ℝ) ≤ G.fracPackingNumber ∧
      G.fracPackingNumber = G.fracDominationNumber ∧
      G.fracDominationNumber ≤ (G.dominationNumber : ℝ) :=
  ⟨packingNumber_le_fracPackingNumber G, G.fracPackingNumber_eq_fracDominationNumber,
    G.fracDominationNumber_le_dominationNumber⟩

omit [Fintype V] in
/-- Direct combinatorial bound `ρ(G) ≤ γ(G)`: no two distinct vertices in a `2`-packing can lie in
the closed neighborhood of the same vertex of a dominating set. -/
theorem card_le_card_of_isTwoPacking_of_isDominatingSet {G : SimpleGraph V} {P D : Finset V}
    (hP : G.IsTwoPacking (P : Set V)) (hD : G.IsDominatingSet (D : Set V)) :
    P.card ≤ D.card :=
  G.card_le_card_of_isSubsetTwoPacking_of_isSubsetDominatingSet
    ((G.isSubsetTwoPacking_univ_iff (P : Set V)).mpr hP)
    ((G.isSubsetDominatingSet_univ_iff (D : Set V)).mpr hD)

end IntegerProgramsAndLP

/-! ### 2. Lovász Fractional-to-Integral Bound and Counterexample to Unshifted Logarithm -/

section LovaszBound

private lemma maxDegree_cycleGraph_five : (cycleGraph 5).maxDegree = 2 := by
  decide

/-- The `5`-cycle `cycleGraph 5` is a connected `2`-regular graph with maximum degree `2`. -/
theorem connected_and_regular_cycleGraph_five :
    (cycleGraph 5).Connected ∧ (cycleGraph 5).IsRegularOfDegree 2 ∧
      (cycleGraph 5).maxDegree = 2 := by
  refine ⟨?_, fun v ↦ by fin_cases v <;> decide, maxDegree_cycleGraph_five⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (v := (1 : Fin 5)) (by decide)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (v := (4 : Fin 5)) (by decide)).trans (Adj.reachable (by decide))
  · exact Adj.reachable (by decide)

/-- Genuine-carrier counterexample on `cycleGraph 5` refuting the unshifted natural-logarithm
inequality `γ(G) / γ_f(G) ≤ ln(Δ(G))`: on `C_5`, `ln(Δ(C_5)) = ln 2 < 6 / 5 = γ(C_5) / γ_f(C_5)`. -/
theorem lovasz_unshifted_log_counterexample_cycleGraph_five :
    Real.log ((cycleGraph 5).maxDegree : ℝ) <
      ((cycleGraph 5).dominationNumber : ℝ) / (cycleGraph 5).fracDominationNumber := by
  rw [maxDegree_cycleGraph_five, dominationNumber_cycleGraph_five,
    fracDominationNumber_cycleGraph_five]
  norm_num
  linarith [Real.log_two_lt_d9]

/-- Genuine-carrier counterexample on `cycleGraph 5` refuting the unshifted base-`2` logarithm
inequality `γ(G) / γ_f(G) ≤ log_2(Δ(G))`: on `C_5`,
`log_2(Δ(C_5)) = 1 < 6 / 5 = γ(C_5) / γ_f(C_5)`. -/
theorem lovasz_unshifted_logb_two_counterexample_cycleGraph_five :
    Real.logb 2 ((cycleGraph 5).maxDegree : ℝ) <
      ((cycleGraph 5).dominationNumber : ℝ) / (cycleGraph 5).fracDominationNumber := by
  rw [maxDegree_cycleGraph_five, dominationNumber_cycleGraph_five,
    fracDominationNumber_cycleGraph_five]
  norm_num

/-- Sharp repaired Lovász multiplicative domination bound: on every finite simple graph `G`,
`γ(G) ≤ (1 + ln(1 + Δ(G))) γ_f(G)`. -/
theorem dominationNumber_le_one_add_log_mul_fracDominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.dominationNumber : ℝ) ≤
      (1 + Real.log (1 + (G.maxDegree : ℝ))) * G.fracDominationNumber := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact (Nat.cast_le.mpr G.dominationNumber_le_greedyDominationNumber).trans
    G.greedyDominationNumber_le_one_add_log_mul_fracDominationNumber

/-- Sharp repaired Lovász ratio bound: on every finite nonempty simple graph `G`,
`γ(G) / γ_f(G) ≤ 1 + ln(1 + Δ(G))`. -/
theorem dominationNumber_div_fracDominationNumber_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.dominationNumber : ℝ) / G.fracDominationNumber ≤
      1 + Real.log (1 + (G.maxDegree : ℝ)) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hpos : 0 < G.fracDominationNumber :=
    lt_of_lt_of_le zero_lt_one G.one_le_fracDominationNumber_of_nonempty
  have hle : (G.dominationNumber : ℝ) ≤ (G.greedyDominationNumber : ℝ) :=
    Nat.cast_le.mpr G.dominationNumber_le_greedyDominationNumber
  exact (div_le_div_of_nonneg_right hle hpos.le).trans
    G.greedyDominationNumber_div_fracDominationNumber_le

end LovaszBound

/-! ### 3. General Maximum-Degree Domination–Packing Bound -/

section MaxDegreePackingBound

variable {V : Type*} [Fintype V]

/-- For any maximum-cardinality `2`-packing `P` in `G` whose vertices all have positive degree,
the union of open neighborhoods `⋃_{p ∈ P} N_G(p)` dominates `G`. -/
theorem isDominatingSet_setNeighborSet_of_card_eq_packingNumber (G : SimpleGraph V)
    [DecidableRel G.Adj] {P : Finset V} (hP : G.IsTwoPacking (P : Set V))
    (hcard : P.card = G.packingNumber) (hdeg : ∀ p ∈ P, 1 ≤ G.degree p) :
    G.IsDominatingSet (G.setNeighborSet (P : Set V)) := by
  classical
  rw [isDominatingSet_iff]
  intro w hw
  by_cases hwP : w ∈ P
  · have hne : (G.neighborFinset w).Nonempty := Finset.card_pos.mp (hdeg w hwP)
    obtain ⟨u, hu⟩ := hne
    have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu
    exact ⟨u, (G.mem_setNeighborSet (P : Set V) u).mpr ⟨w, hwP, hadj⟩, hadj⟩
  · have hnot : ¬ G.IsTwoPacking ((insert w P : Finset V) : Set V) := by
      intro hP'
      have hle := G.le_packingNumber_of_isTwoPacking hP'
      rw [Finset.card_insert_of_notMem hwP, hcard] at hle
      omega
    have hex : ∃ p ∈ P, ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet p) := by
      by_contra! hall
      apply hnot
      rw [Finset.coe_insert, isTwoPacking_iff]
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxP
      · rcases Set.mem_insert_iff.mp hy with rfl | hyP
        · exact absurd rfl hxy
        · exact hall y hyP
      · rcases Set.mem_insert_iff.mp hy with rfl | hyP
        · exact (hall x hxP).symm
        · exact (isTwoPacking_iff G (P : Set V)).mp hP hxP hyP hxy
    obtain ⟨p, hpP, hndisj⟩ := hex
    obtain ⟨u, huw, hup⟩ := Set.not_disjoint_iff.mp hndisj
    have hnot_adj_pw : ¬ G.Adj p w := fun hadj ↦
      hw ((G.mem_setNeighborSet (P : Set V) w).mpr ⟨p, hpP, hadj⟩)
    rcases (G.mem_closedNeighborSet w u).mp huw with huw_eq | hadj_wu
    · rw [huw_eq] at hup
      rcases (G.mem_closedNeighborSet p w).mp hup with hwp_eq | hadj_pw
      · exact absurd (hwp_eq ▸ hpP) hwP
      · exact absurd hadj_pw hnot_adj_pw
    · rcases (G.mem_closedNeighborSet p u).mp hup with hup_eq | hadj_pu
      · rw [hup_eq] at hadj_wu
        exact absurd hadj_wu.symm hnot_adj_pw
      · exact ⟨u, (G.mem_setNeighborSet (P : Set V) u).mpr ⟨p, hpP, hadj_pu⟩, hadj_wu⟩

/-- On every finite simple graph without isolated vertices (`∀ v, 1 ≤ G.degree v`), the union of
the open neighborhoods of a maximum `2`-packing dominates `G`, giving `γ(G) ≤ Δ(G) ρ(G)`. -/
theorem dominationNumber_le_maxDegree_mul_packingNumber (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    G.dominationNumber ≤ G.maxDegree * G.packingNumber := by
  classical
  obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  have hdom : G.IsDominatingSet ((G.finsetNeighborFinset P : Finset V) : Set V) := by
    rw [coe_finsetNeighborFinset]
    exact isDominatingSet_setNeighborSet_of_card_eq_packingNumber G hP hcard fun p _ ↦ hdeg p
  calc
    G.dominationNumber ≤ (G.finsetNeighborFinset P).card :=
      G.dominationNumber_le_of_isDominatingSet hdom
    _ = (P.biUnion fun p ↦ G.neighborFinset p).card := by
      rw [G.finsetNeighborFinset_def]
    _ ≤ ∑ p ∈ P, (G.neighborFinset p).card := Finset.card_biUnion_le
    _ = ∑ p ∈ P, G.degree p := by simp [G.card_neighborFinset_eq_degree]
    _ ≤ ∑ _p ∈ P, G.maxDegree := Finset.sum_le_sum fun p _ ↦ G.degree_le_maxDegree p
    _ = G.maxDegree * G.packingNumber := by
      rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- On every connected finite simple graph with at least two vertices, `γ(G) ≤ Δ(G) ρ(G)`. -/
theorem dominationNumber_le_maxDegree_mul_packingNumber_of_connected [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.dominationNumber ≤ G.maxDegree * G.packingNumber := by
  refine dominationNumber_le_maxDegree_mul_packingNumber G fun v ↦ ?_
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩

/-- Unconditional maximum-degree domination–packing bound valid on all finite simple graphs
(including graphs with isolated vertices): `γ(G) ≤ max 1 Δ(G) * ρ(G)`. -/
theorem dominationNumber_le_max_one_maxDegree_mul_packingNumber (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.dominationNumber ≤ max 1 G.maxDegree * G.packingNumber := by
  classical
  obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  let piece : V → Finset V := fun p ↦
    if (G.neighborFinset p).Nonempty then G.neighborFinset p else {p}
  let D : Finset V := P.biUnion piece
  have hmem_piece_of_adj : ∀ {p u : V}, p ∈ P → G.Adj p u → u ∈ D := by
    intro p u hpP hadj
    have hu : u ∈ G.neighborFinset p := (G.mem_neighborFinset p u).mpr hadj
    have hne : (G.neighborFinset p).Nonempty := ⟨u, hu⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpP, ?_⟩
    dsimp [piece]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    exact hu
  have hdom : G.IsDominatingSet (D : Set V) := by
    rw [isDominatingSet_iff]
    intro w hw
    by_cases hwP : w ∈ P
    · by_cases hne : (G.neighborFinset w).Nonempty
      · obtain ⟨u, hu⟩ := hne
        have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu
        exact ⟨u, Finset.mem_coe.mpr (hmem_piece_of_adj hwP hadj), hadj⟩
      · exfalso
        apply hw
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w, hwP, ?_⟩)
        dsimp [piece]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact Finset.mem_singleton_self w
    · have hnot : ¬ G.IsTwoPacking ((insert w P : Finset V) : Set V) := by
        intro hP'
        have hle := G.le_packingNumber_of_isTwoPacking hP'
        rw [Finset.card_insert_of_notMem hwP, hcard] at hle
        omega
      have hex : ∃ p ∈ P, ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet p) := by
        by_contra! hall
        apply hnot
        rw [Finset.coe_insert, isTwoPacking_iff]
        intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hxP
        · rcases Set.mem_insert_iff.mp hy with rfl | hyP
          · exact absurd rfl hxy
          · exact hall y hyP
        · rcases Set.mem_insert_iff.mp hy with rfl | hyP
          · exact (hall x hxP).symm
          · exact (isTwoPacking_iff G (P : Set V)).mp hP hxP hyP hxy
      obtain ⟨p, hpP, hndisj⟩ := hex
      obtain ⟨u, huw, hup⟩ := Set.not_disjoint_iff.mp hndisj
      rcases (G.mem_closedNeighborSet w u).mp huw with huw_eq | hadj_wu
      · rw [huw_eq] at hup
        rcases (G.mem_closedNeighborSet p w).mp hup with hwp_eq | hadj_pw
        · exact absurd (hwp_eq ▸ hpP) hwP
        · exact absurd (Finset.mem_coe.mpr (hmem_piece_of_adj hpP hadj_pw)) hw
      · rcases (G.mem_closedNeighborSet p u).mp hup with hup_eq | hadj_pu
        · rw [hup_eq] at hadj_wu
          exact absurd (Finset.mem_coe.mpr (hmem_piece_of_adj hpP hadj_wu.symm)) hw
        · exact ⟨u, Finset.mem_coe.mpr (hmem_piece_of_adj hpP hadj_pu), hadj_wu⟩
  calc
    G.dominationNumber ≤ D.card := G.dominationNumber_le_of_isDominatingSet hdom
    _ ≤ ∑ p ∈ P, (piece p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, max 1 G.maxDegree := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      dsimp [piece]
      split_ifs with hne
      · rw [G.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree p).trans (le_max_right 1 G.maxDegree)
      · simp
    _ = max 1 G.maxDegree * G.packingNumber := by
      rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

end MaxDegreePackingBound

/-! ### 4. Neighborhood and Second-Neighborhood Notation -/

section SecondNeighborhoods

variable {V : Type*}

/-- Metric characterization of the closed neighborhood: `u ∈ N_G[v]` iff `edist_G(u, v) ≤ 1`. -/
theorem mem_closedNeighborSet_iff_edist_le_one (G : SimpleGraph V) (v u : V) :
    u ∈ G.closedNeighborSet v ↔ G.edist u v ≤ 1 := by
  rw [mem_closedNeighborSet]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hadj)
    · simp
    · rw [edist_eq_one_iff_adj.mpr hadj.symm]
  · intro hle
    rcases eq_or_ne u v with rfl | hne
    · exact Or.inl rfl
    · have hpos : 0 < G.edist u v := pos_iff_ne_zero.mpr (mt edist_eq_zero_iff.mp hne)
      have heq1 : G.edist u v = 1 := le_antisymm hle (Order.one_le_iff_pos.mpr hpos)
      exact Or.inr (edist_eq_one_iff_adj.mp heq1).symm

/-- The second open neighborhood `N^2_G(v)` of `v` in `G`, consisting of all vertices at extended
distance `1` or `2` from `v`. -/
def secondOpenNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  {u : V | G.edist u v = 1 ∨ G.edist u v = 2}

theorem secondOpenNeighborSet_def (G : SimpleGraph V) (v : V) :
    secondOpenNeighborSet G v = {u : V | G.edist u v = 1 ∨ G.edist u v = 2} := by
  rfl

theorem mem_secondOpenNeighborSet_iff_edist {G : SimpleGraph V} {v u : V} :
    u ∈ secondOpenNeighborSet G v ↔ G.edist u v = 1 ∨ G.edist u v = 2 := by
  rfl

/-- Adjacency characterization of `secondOpenNeighborSet`: `u ∈ N^2_G(v)` iff `u ≠ v` and `u` is
either adjacent to `v` or shares a common neighbor with `v`. -/
@[simp, grind =]
theorem mem_secondOpenNeighborSet_iff {G : SimpleGraph V} {v u : V} :
    u ∈ secondOpenNeighborSet G v ↔ u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) := by
  rw [mem_secondOpenNeighborSet_iff_edist, edist_eq_one_iff_adj, edist_eq_two_iff]
  refine ⟨?_, ?_⟩
  · rintro (hadj | ⟨hne, _, w, hw⟩)
    · exact ⟨hadj.ne, Or.inl hadj⟩
    · rw [mem_commonNeighbors] at hw
      exact ⟨hne, Or.inr ⟨w, hw.1, hw.2.symm⟩⟩
  · rintro ⟨hne, hadj | ⟨w, huw, hwv⟩⟩
    · exact Or.inl hadj
    · by_cases huv : G.Adj u v
      · exact Or.inl huv
      · exact Or.inr ⟨hne, huv, w, G.mem_commonNeighbors.mpr ⟨huw, hwv.symm⟩⟩

theorem notMem_secondOpenNeighborSet_self (G : SimpleGraph V) (v : V) :
    v ∉ secondOpenNeighborSet G v := by
  simp

theorem neighborSet_subset_secondOpenNeighborSet (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ secondOpenNeighborSet G v := by
  intro u hu
  rw [mem_neighborSet] at hu
  exact mem_secondOpenNeighborSet_iff.mpr ⟨hu.ne.symm, Or.inl hu.symm⟩

/-- The second closed neighborhood `N^2_G[v]` of `v` in `G`, consisting of all vertices at extended
distance at most `2` from `v`. -/
def secondClosedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  {u : V | G.edist u v ≤ 2}

theorem secondClosedNeighborSet_def (G : SimpleGraph V) (v : V) :
    secondClosedNeighborSet G v = {u : V | G.edist u v ≤ 2} := by
  rfl

theorem mem_secondClosedNeighborSet_iff_edist {G : SimpleGraph V} {v u : V} :
    u ∈ secondClosedNeighborSet G v ↔ G.edist u v ≤ 2 := by
  rfl

/-- Adjacency characterization of `secondClosedNeighborSet`: `u ∈ N^2_G[v]` iff `u = v`,
`G.Adj u v`, or `u` and `v` share a common neighbor. -/
@[simp, grind =]
theorem mem_secondClosedNeighborSet_iff {G : SimpleGraph V} {v u : V} :
    u ∈ secondClosedNeighborSet G v ↔ u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  rw [mem_secondClosedNeighborSet_iff_edist]
  refine ⟨?_, ?_⟩
  · intro hle
    by_contra! hno
    rcases hno with ⟨hne, hnadj, hnow⟩
    have hgt : (2 : ℕ∞) < G.edist u v := by
      rw [two_lt_edist_iff]
      refine ⟨hne, hnadj, ?_⟩
      ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro huw hvw
      exact hnow w huw hvw.symm
    exact not_lt_of_ge hle hgt
  · rintro (rfl | hadj | ⟨w, huw, hwv⟩)
    · simp
    · rw [edist_eq_one_iff_adj.mpr hadj]
      norm_num
    · refine (G.edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans ?_
      norm_num

theorem self_mem_secondClosedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ secondClosedNeighborSet G v := by
  simp

/-- Decomposition `N^2_G[v] = N^2_G(v) ∪ {v}`. -/
theorem secondClosedNeighborSet_eq_union (G : SimpleGraph V) (v : V) :
    secondClosedNeighborSet G v = secondOpenNeighborSet G v ∪ {v} := by
  ext u
  by_cases huv : u = v <;> simp [huv]

theorem secondOpenNeighborSet_subset_secondClosedNeighborSet (G : SimpleGraph V) (v : V) :
    secondOpenNeighborSet G v ⊆ secondClosedNeighborSet G v := by
  rw [secondClosedNeighborSet_eq_union]
  exact Set.subset_union_left

theorem closedNeighborSet_subset_secondClosedNeighborSet (G : SimpleGraph V) (v : V) :
    G.closedNeighborSet v ⊆ secondClosedNeighborSet G v := by
  intro u hu
  rcases (G.mem_closedNeighborSet v u).mp hu with rfl | hadj
  · simp
  · exact mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj.symm))

/-- A vertex `u` lies outside `N^2_G[v]` iff `3 ≤ edist_G(u, v)`. -/
theorem notMem_secondClosedNeighborSet_iff_three_le_edist {G : SimpleGraph V} {v u : V} :
    u ∉ secondClosedNeighborSet G v ↔ 3 ≤ G.edist u v := by
  rw [mem_secondClosedNeighborSet_iff_edist, not_le]
  have h23 : (2 : ℕ∞) + 1 = 3 := by norm_num
  rw [← h23, ENat.add_one_le_iff (by simp)]

end SecondNeighborhoods

end Papers.arxiv_2602_18402
