module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra Tanınmış,
   "A Benders Decomposition Approach for the k-Defensive Domination Problem", arXiv:2605.17982,
   https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Defensive
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

/-!
# Integer Programming Formulation `(kDD)` and Bipartite Matching Integrality

Formalization of Section 2 (model `(kDD)` and its bipartite matching LP relaxation) of
Bilge Varol, Tinaz Ekim, and Kubra Taninmis, *"A Benders Decomposition Approach for the
k-Defensive Domination Problem"* (`arXiv:2605.17982`):

1. **Formulation `(kDD)` and `y`-relaxation**: `allKAttacks`, `defenderIndicator`, `kddObjective`,
   `IsKDDFeasible`, `IsKDDRelaxedFeasible`, and exact equivalence with
   `SimpleGraph.IsKDefensiveDominatingSet` and optimal value `G.kDefDomNumber k`.
2. **Bipartite graph `G_l` and total unimodularity**: `attackDefenderBipartite`,
   `AttackDefenderEdge`, `scenarioIncidenceMatrix`, `scenarioActiveIncidenceMatrix`, total
   unimodularity, Hoffman-Kruskal integrality of `scenarioMatchingPolyhedron`, product-level
   integrality of `relaxedKDDPolyhedron` and `kddSupportedYSlice`, and equal `x`-projections and
   optimal values for `(kDD)` and its `y`-relaxation.
3. **Witnesses on `cycleGraph 4`**: feasibility and optimal value `3`, infeasibility of `{0, 1}`,
   and explicit fractional matching `c4ScenarioHalfMatching`.

## Main declarations

- `Papers.«arxiv-2605.17982».allKAttacks`, `Papers.«arxiv-2605.17982».defenderIndicator`,
  `Papers.«arxiv-2605.17982».kddObjective`, `Papers.«arxiv-2605.17982».IsKDDFeasible`,
  `Papers.«arxiv-2605.17982».IsKDDRelaxedFeasible`
- `Papers.«arxiv-2605.17982».attackDefenderBipartite`,
  `Papers.«arxiv-2605.17982».AttackDefenderEdge`,
  `Papers.«arxiv-2605.17982».scenarioIncidenceMatrix`,
  `Papers.«arxiv-2605.17982».scenarioMatchingPolyhedron`,
  `Papers.«arxiv-2605.17982».isTotallyUnimodular_scenarioIncidenceMatrix`,
  `Papers.«arxiv-2605.17982».extremePoints_scenarioMatchingPolyhedron_subset_intPoints`,
  `Papers.«arxiv-2605.17982».integerHull_scenarioMatchingPolyhedron_eq`,
  `Papers.«arxiv-2605.17982».scenarioMatchingPolyhedron_nonempty_iff_defends`
- `Papers.«arxiv-2605.17982».ActiveKDDVar`, `Papers.«arxiv-2605.17982».relaxedKDDPolyhedron`,
  `Papers.«arxiv-2605.17982».kddSupportedYSlice`,
  `Papers.«arxiv-2605.17982».integerHull_relaxedKDDPolyhedron_eq`,
  `Papers.«arxiv-2605.17982».isKDDRelaxedFeasible_iff_exists_isKDDFeasible`,
  `Papers.«arxiv-2605.17982».kddOptValue_eq_kDefDomNumber`,
  `Papers.«arxiv-2605.17982».kddRelaxedOptValue_eq_kddOptValue`,
  `Papers.«arxiv-2605.17982».cycleGraph_four_kdd_feasible`,
  `Papers.«arxiv-2605.17982».c4ScenarioHalfMatching`
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

open scoped Matrix

/-! ### 1. Decision Variables, `(kDD)` Formulation, and `y`-Relaxation -/

section KDDFormulation

variable {V : Type*}

private lemma mem_closedNeighborFinset_comm [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i j : V) :
    i ∈ G.closedNeighborFinset j ↔ j ∈ G.closedNeighborFinset i := by
  simp only [SimpleGraph.mem_closedNeighborFinset]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩

private lemma zero_or_one_of_mem_intPoints_unit {α : Type*} {y : α → ℝ} {e : α}
    (hy0 : 0 ≤ y e) (hy1 : y e ≤ 1) (hyZ : y ∈ intPoints α) :
    y e = 0 ∨ y e = 1 := by
  obtain ⟨m, hm⟩ := mem_intPoints_iff.mp hyZ e
  have h0 : (0 : ℤ) ≤ m := by exact_mod_cast (hm ▸ hy0 : (0 : ℝ) ≤ (m : ℝ))
  have h1 : m ≤ 1 := by exact_mod_cast (hm ▸ hy1 : (m : ℝ) ≤ 1)
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact Or.inl (by simpa using hm.symm)
  · exact Or.inr (by simpa using hm.symm)

/-- The family of all `k`-element attack scenarios in a finite vertex type `V`. -/
def allKAttacks (V : Type*) [Fintype V] (k : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard k

/-- Definitional unfolding of `allKAttacks`. -/
lemma allKAttacks_def (V : Type*) [Fintype V] (k : ℕ) :
    allKAttacks V k = (Finset.univ : Finset V).powersetCard k := rfl

@[grind =]
lemma mem_allKAttacks_iff [Fintype V] {k : ℕ} {A : Finset V} :
    A ∈ allKAttacks V k ↔ A.card = k := by
  simp [allKAttacks_def]

@[simp]
lemma allKAttacks_zero (V : Type*) [Fintype V] : allKAttacks V 0 = {∅} := by
  ext A; simp [allKAttacks_def]

/-- The `{0, 1}`-valued real indicator vector of a finite defender set `D : Finset V`. -/
def defenderIndicator [DecidableEq V] (D : Finset V) (i : V) : ℝ :=
  if i ∈ D then 1 else 0

/-- Definitional unfolding of `defenderIndicator`. -/
lemma defenderIndicator_def [DecidableEq V] (D : Finset V) :
    defenderIndicator D = fun i ↦ if i ∈ D then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma defenderIndicator_apply [DecidableEq V] (D : Finset V) (i : V) :
    defenderIndicator D i = if i ∈ D then 1 else 0 := rfl

lemma defenderIndicator_of_mem [DecidableEq V] {D : Finset V} {i : V} (hi : i ∈ D) :
    defenderIndicator D i = 1 := by simp [hi]

lemma defenderIndicator_of_notMem [DecidableEq V] {D : Finset V} {i : V} (hi : i ∉ D) :
    defenderIndicator D i = 0 := by simp [hi]

lemma defenderIndicator_eq_zero_or_one [DecidableEq V] (D : Finset V) (i : V) :
    defenderIndicator D i = 0 ∨ defenderIndicator D i = 1 := by
  by_cases hi : i ∈ D
  · exact Or.inr (defenderIndicator_of_mem hi)
  · exact Or.inl (defenderIndicator_of_notMem hi)

lemma defenderIndicator_injective [DecidableEq V] :
    Function.Injective (defenderIndicator (V := V)) := by
  intro D₁ D₂ h; ext i; have hi := congrFun h i
  by_cases h1 : i ∈ D₁ <;> by_cases h2 : i ∈ D₂
  · exact iff_of_true h1 h2
  · simp only [defenderIndicator_apply, h1, h2, ↓reduceIte] at hi; norm_num at hi
  · simp only [defenderIndicator_apply, h1, h2, ↓reduceIte] at hi; norm_num at hi
  · exact iff_of_false h1 h2

/-- Reconstructs the defender set `D` from a binary `{0, 1}` vector `x : V → ℝ`. -/
lemma exists_finset_eq_defenderIndicator [Finite V] [DecidableEq V] {x : V → ℝ}
    (hx : ∀ i : V, x i = 0 ∨ x i = 1) :
    ∃ D : Finset V, x = defenderIndicator D := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨Finset.univ.filter fun i ↦ x i = 1, funext fun i ↦ ?_⟩
  rcases hx i with h0 | h1
  · rw [defenderIndicator_of_notMem (by simp [h0]), h0]
  · rw [defenderIndicator_of_mem (by simp [h1]), h1]

/-- Objective function of the `(kDD)` formulation, counting the total defender weight `∑ i, x i`. -/
def kddObjective [Fintype V] (x : V → ℝ) : ℝ := ∑ i : V, x i

/-- Definitional unfolding of `kddObjective`. -/
lemma kddObjective_def [Fintype V] (x : V → ℝ) :
    kddObjective x = ∑ i : V, x i := rfl

@[simp, grind =]
lemma kddObjective_apply [Fintype V] (x : V → ℝ) :
    kddObjective x = ∑ i : V, x i := rfl

lemma kddObjective_defenderIndicator [Fintype V] [DecidableEq V] (D : Finset V) :
    kddObjective (defenderIndicator D) = (D.card : ℝ) := by
  rw [kddObjective_def]; simp only [defenderIndicator_apply, Finset.sum_boole]; simp

/-- Feasibility predicate for the integer programming formulation of `k`-defensive domination on
a finite graph `G`: every `k`-attack `A` assigns each `j ∈ A` to a unique defender in `N[j]`,
each vertex `i ∈ N[A]` defends at most `x i` attacked vertices in `A ∩ N[i]`, and all variables
`x i` and `y A i j` take `{0, 1}` values. -/
def IsKDDFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (y : Finset V → V → V → ℝ) : Prop :=
  (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
  (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
    ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x i) ∧
  (∀ i : V, x i = 0 ∨ x i = 1) ∧
  (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, y A i j = 0 ∨ y A i j = 1)

/-- Definitional unfolding of `IsKDDFeasible`. -/
lemma isKDDFeasible_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (y : Finset V → V → V → ℝ) :
    IsKDDFeasible G k x y =
      ((∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
       (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
         ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x i) ∧
       (∀ i : V, x i = 0 ∨ x i = 1) ∧
       (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, y A i j = 0 ∨ y A i j = 1)) := rfl

lemma isKDDFeasible_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (y : Finset V → V → V → ℝ) :
    IsKDDFeasible G k x y ↔
      (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
      (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
        ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x i) ∧
      (∀ i : V, x i = 0 ∨ x i = 1) ∧
      (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, y A i j = 0 ∨ y A i j = 1) := Iff.rfl

/-- Feasibility predicate for the `y`-relaxed formulation of `k`-defensive domination, replacing
binary integrality of `y A i j` by nonnegativity `0 ≤ y A i j` while keeping `x i ∈ {0, 1}`. -/
def IsKDDRelaxedFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (y : Finset V → V → V → ℝ) : Prop :=
  (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
  (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
    ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x i) ∧
  (∀ i : V, x i = 0 ∨ x i = 1) ∧
  (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, 0 ≤ y A i j)

/-- Definitional unfolding of `IsKDDRelaxedFeasible`. -/
lemma isKDDRelaxedFeasible_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (y : Finset V → V → V → ℝ) :
    IsKDDRelaxedFeasible G k x y =
      ((∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
       (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
         ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x i) ∧
       (∀ i : V, x i = 0 ∨ x i = 1) ∧
       (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, 0 ≤ y A i j)) := rfl

lemma isKDDRelaxedFeasible_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (y : Finset V → V → V → ℝ) :
    IsKDDRelaxedFeasible G k x y ↔
      (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
      (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
        ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x i) ∧
      (∀ i : V, x i = 0 ∨ x i = 1) ∧
      (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, 0 ≤ y A i j) := Iff.rfl

/-- Every integer `(kDD)` feasible solution is also `y`-relaxed feasible. -/
lemma IsKDDFeasible.isKDDRelaxedFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {x : V → ℝ} {y : Finset V → V → V → ℝ} (h : IsKDDFeasible G k x y) :
    IsKDDRelaxedFeasible G k x y := by
  rcases h with ⟨hcov, hcap, hx, hy⟩
  refine ⟨hcov, hcap, hx, fun A hA i j hj ↦ ?_⟩
  rcases hy A hA i j hj with h0 | h1 <;> [exact h0.symm.le; exact h1 ▸ zero_le_one]

/-- In any `y`-relaxed `(kDD)` feasible solution, assignment variables on closed neighborhood
pairs automatically satisfy `y A i j ≤ 1`. -/
lemma IsKDDRelaxedFeasible.le_one_of_mem_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} {y : Finset V → V → V → ℝ}
    (h : IsKDDRelaxedFeasible G k x y) {A : Finset V} (hA : A ∈ allKAttacks V k)
    {i j : V} (hj : j ∈ A) (hij : i ∈ G.closedNeighborFinset j) :
    y A i j ≤ 1 := by
  rcases (isKDDRelaxedFeasible_iff G k x y).mp h with ⟨hcov, -, -, hy⟩
  calc
    y A i j ≤ ∑ i' ∈ G.closedNeighborFinset j, y A i' j :=
      Finset.single_le_sum (fun i' _ ↦ hy A hA i' j hj) hij
    _ = 1 := hcov A hA j hj

end KDDFormulation

/-! ### 2. Bipartite Matching Graph `G_l`, Total Unimodularity, and Scenario Integrality -/

section BipartiteMatchingPolyhedron

variable {V : Type*}

/-- The scenario bipartite graph joining each defender `i ∈ D` to every attacked vertex
`j ∈ A ∩ N[i]` (equivalently `i ∈ N[j]`). Using the disjoint union `↥D ⊕ ↥A` keeps defender and
attacker roles distinct even when `D ∩ A` is nonempty. -/
def attackDefenderBipartite (G : SimpleGraph V) (D A : Finset V) :
    SimpleGraph (↥D ⊕ ↥A) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => i.1 ∈ G.closedNeighborSet j.1
    | Sum.inr j, Sum.inl i => i.1 ∈ G.closedNeighborSet j.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of `attackDefenderBipartite`. -/
lemma attackDefenderBipartite_def (G : SimpleGraph V) (D A : Finset V) :
    (attackDefenderBipartite G D A).Adj = fun u v ↦ match u, v with
      | Sum.inl i, Sum.inr j => i.1 ∈ G.closedNeighborSet j.1
      | Sum.inr j, Sum.inl i => i.1 ∈ G.closedNeighborSet j.1
      | _, _ => False := rfl

@[simp, grind =]
lemma attackDefenderBipartite_adj_inl_inr (G : SimpleGraph V) (D A : Finset V)
    (i : ↥D) (j : ↥A) :
    (attackDefenderBipartite G D A).Adj (Sum.inl i) (Sum.inr j) ↔
      i.1 ∈ G.closedNeighborSet j.1 := Iff.rfl

@[simp, grind =]
lemma attackDefenderBipartite_adj_inr_inl (G : SimpleGraph V) (D A : Finset V)
    (j : ↥A) (i : ↥D) :
    (attackDefenderBipartite G D A).Adj (Sum.inr j) (Sum.inl i) ↔
      i.1 ∈ G.closedNeighborSet j.1 := Iff.rfl

@[simp]
lemma not_attackDefenderBipartite_adj_inl_inl (G : SimpleGraph V) (D A : Finset V)
    (i₁ i₂ : ↥D) :
    ¬ (attackDefenderBipartite G D A).Adj (Sum.inl i₁) (Sum.inl i₂) :=
  id

@[simp]
lemma not_attackDefenderBipartite_adj_inr_inr (G : SimpleGraph V) (D A : Finset V)
    (j₁ j₂ : ↥A) :
    ¬ (attackDefenderBipartite G D A).Adj (Sum.inr j₁) (Sum.inr j₂) :=
  id

/-- `attackDefenderBipartite G D A` is bipartite with parts `Set.range Sum.inl` (defenders `D`)
and `Set.range Sum.inr` (attacked vertices `A`). -/
theorem attackDefenderBipartite_isBipartiteWith (G : SimpleGraph V) (D A : Finset V) :
    (attackDefenderBipartite G D A).IsBipartiteWith
      (Set.range (Sum.inl : ↥D → ↥D ⊕ ↥A))
      (Set.range (Sum.inr : ↥A → ↥D ⊕ ↥A)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h
  · intro u v hadj
    cases u with
    | inl i => cases v with
      | inl i' => exact False.elim ((not_attackDefenderBipartite_adj_inl_inl G D A i i') hadj)
      | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | inr j => cases v with
      | inl i => exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
      | inr j' => exact False.elim ((not_attackDefenderBipartite_adj_inr_inr G D A j j') hadj)

/-- `attackDefenderBipartite G D A` is a bipartite simple graph. -/
theorem attackDefenderBipartite_isBipartite (G : SimpleGraph V) (D A : Finset V) :
    (attackDefenderBipartite G D A).IsBipartite :=
  SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨_, _, attackDefenderBipartite_isBipartiteWith G D A⟩

/-- Over any commutative ring `R`, the unoriented incidence matrix of
`attackDefenderBipartite G D A` is totally unimodular. -/
theorem isTotallyUnimodular_incMatrix_attackDefenderBipartite (G : SimpleGraph V)
    (D A : Finset V) [DecidableEq (↥D ⊕ ↥A)]
    [DecidableRel (attackDefenderBipartite G D A).Adj] (R : Type*) [CommRing R] :
    ((attackDefenderBipartite G D A).incMatrix R).IsTotallyUnimodular :=
  (attackDefenderBipartite_isBipartite G D A).isTotallyUnimodular_incMatrix R

/-- Admissible defender-attack pairs `(i, j)` with `i ∈ D`, `j ∈ A`, and `i ∈ N[j]`,
representing the edges of `attackDefenderBipartite G D A`. -/
abbrev AttackDefenderEdge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) : Type _ :=
  { p : ↥D × ↥A // p.1.1 ∈ G.closedNeighborFinset p.2.1 }

/-- Canonical bijection between `AttackDefenderEdge G D A` and the `SimpleGraph.edgeSet` of
`attackDefenderBipartite G D A`. -/
noncomputable def attackDefenderEdgeEquivEdgeSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    AttackDefenderEdge G D A ≃ ↥(attackDefenderBipartite G D A).edgeSet := by
  let toEdge : AttackDefenderEdge G D A → ↥(attackDefenderBipartite G D A).edgeSet :=
    fun e ↦ ⟨s(Sum.inl e.1.1, Sum.inr e.1.2), by
      rw [SimpleGraph.mem_edgeSet, attackDefenderBipartite_adj_inl_inr,
        ← SimpleGraph.coe_closedNeighborFinset]; exact e.2⟩
  refine Equiv.ofBijective toEdge ⟨fun e₁ e₂ h ↦ ?_, ?_⟩
  · have hsym := congrArg Subtype.val h; rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
    · cases h1
  · rintro ⟨x, hx⟩; induction x using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hx
    cases u with
    | inl i => cases v with
      | inl i' => exact False.elim ((not_attackDefenderBipartite_adj_inl_inl G D A i i') hx)
      | inr j =>
        exact ⟨⟨(i, j), by rw [← Finset.mem_coe, SimpleGraph.coe_closedNeighborFinset]; exact hx⟩,
          rfl⟩
    | inr j => cases v with
      | inl i =>
        exact ⟨⟨(i, j), by rw [← Finset.mem_coe, SimpleGraph.coe_closedNeighborFinset]; exact hx⟩,
          Subtype.ext Sym2.eq_swap⟩
      | inr j' => exact False.elim ((not_attackDefenderBipartite_adj_inr_inr G D A j j') hx)

@[simp]
lemma attackDefenderEdgeEquivEdgeSet_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (e : AttackDefenderEdge G D A) :
    (attackDefenderEdgeEquivEdgeSet G D A e : Sym2 (↥D ⊕ ↥A)) =
      s(Sum.inl e.1.1, Sum.inr e.1.2) := rfl

/-- The integer constraint matrix of the scenario-`A` matching LP for fixed defenders `D`:
rows indexed by `↥A ⊕ ↥D` and columns indexed by `AttackDefenderEdge G D A`. -/
def scenarioIncidenceMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D A : Finset V) :
    Matrix (↥A ⊕ ↥D) (AttackDefenderEdge G D A) ℤ :=
  Matrix.of fun r e ↦ match r with
    | Sum.inl j => if e.1.2 = j then 1 else 0
    | Sum.inr i => if e.1.1 = i then 1 else 0

/-- Definitional unfolding of `scenarioIncidenceMatrix`. -/
lemma scenarioIncidenceMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D A : Finset V) :
    scenarioIncidenceMatrix G D A = Matrix.of fun r e ↦ match r with
      | Sum.inl j => if e.1.2 = j then 1 else 0
      | Sum.inr i => if e.1.1 = i then 1 else 0 := rfl

@[simp, grind =]
lemma scenarioIncidenceMatrix_apply_inl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (j : ↥A) (e : AttackDefenderEdge G D A) :
    scenarioIncidenceMatrix G D A (Sum.inl j) e = if e.1.2 = j then 1 else 0 := rfl

@[simp, grind =]
lemma scenarioIncidenceMatrix_apply_inr [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (i : ↥D) (e : AttackDefenderEdge G D A) :
    scenarioIncidenceMatrix G D A (Sum.inr i) e = if e.1.1 = i then 1 else 0 := rfl

private lemma scenarioIncidenceMatrix_ne_zero_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D A : Finset V} {r : ↥A ⊕ ↥D} {e : AttackDefenderEdge G D A} :
    scenarioIncidenceMatrix G D A r e ≠ 0 ↔ r = Sum.inl e.1.2 ∨ r = Sum.inr e.1.1 := by
  cases r with
  | inl j => by_cases h : e.1.2 = j <;> [simp [h]; simp [h, Ne.symm h]]
  | inr i => by_cases h : e.1.1 = i <;> [simp [h]; simp [h, Ne.symm h]]

/-- Total unimodularity of the scenario-`A` bipartite matching constraint matrix
`scenarioIncidenceMatrix G D A`, proved via the Heller-Tompkins row-bipartition criterion. -/
theorem isTotallyUnimodular_scenarioIncidenceMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    (scenarioIncidenceMatrix G D A).IsTotallyUnimodular := by
  refine Matrix.isTotallyUnimodular_of_row_bipartition ?_ ?_
    (Set.range (Sum.inl : ↥A → ↥A ⊕ ↥D)) ?_ ?_
  · intro r e; cases r with
    | inl j => by_cases h : e.1.2 = j <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
    | inr i => by_cases h : e.1.1 = i <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  · intro e r₁ r₂ r₃ h₁ h₂ h₃; rw [scenarioIncidenceMatrix_ne_zero_iff] at h₁ h₂ h₃
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> tauto
  · intro e r₁ r₂ hne h₁ heq
    have h₂ : scenarioIncidenceMatrix G D A r₂ e ≠ 0 := heq ▸ h₁
    rw [scenarioIncidenceMatrix_ne_zero_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    exacts [False.elim (hne rfl), by simp, by simp, False.elim (hne rfl)]
  · intro e r₁ r₂ _ h₁ _
    have h1 : scenarioIncidenceMatrix G D A r₁ e = 1 := by
      rcases scenarioIncidenceMatrix_ne_zero_iff.mp h₁ with rfl | rfl <;> simp
    have h2 : 0 ≤ scenarioIncidenceMatrix G D A r₂ e := by
      cases r₂ with
      | inl j => by_cases h : e.1.2 = j <;> simp [h]
      | inr i => by_cases h : e.1.1 = i <;> simp [h]
    omega

/-- Over any commutative ring `R`, the cast of `scenarioIncidenceMatrix G D A` is totally
unimodular. -/
theorem isTotallyUnimodular_scenarioIncidenceMatrix_ring [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] (G : SimpleGraph V) (D A : Finset V) :
    ((scenarioIncidenceMatrix G D A).map (Int.castRingHom R)).IsTotallyUnimodular :=
  (isTotallyUnimodular_scenarioIncidenceMatrix G D A).map (Int.castRingHom R)

/-- Active-row restriction of `scenarioIncidenceMatrix G D A` to rows indexed by `A` and
`D ∩ N[A]`, matching the active defender constraints in the subproblem. -/
def scenarioActiveIncidenceMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    Matrix (↥A ⊕ ↥(D ∩ G.finsetClosedNeighborFinset A)) (AttackDefenderEdge G D A) ℤ :=
  (scenarioIncidenceMatrix G D A).submatrix
    (Sum.map id fun i ↦ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩) id

/-- Definitional unfolding of `scenarioActiveIncidenceMatrix`. -/
lemma scenarioActiveIncidenceMatrix_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    scenarioActiveIncidenceMatrix G D A = (scenarioIncidenceMatrix G D A).submatrix
      (Sum.map id fun i ↦ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩) id := rfl

/-- The active-row scenario constraint matrix restricted to `A` and `D ∩ N[A]` is totally
unimodular. -/
theorem isTotallyUnimodular_scenarioActiveIncidenceMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    (scenarioActiveIncidenceMatrix G D A).IsTotallyUnimodular :=
  (isTotallyUnimodular_scenarioIncidenceMatrix G D A).submatrix _ _

/-- The LP relaxation matching polyhedron for fixed defender set `D` and attack scenario `A`,
requiring `y ≥ 0`, exact coverage `∑_{i ∈ N[j] ∩ D} y_ij = 1` for `j ∈ A`, and defender
capacity `∑_{j ∈ A ∩ N[i]} y_ij ≤ 1` for `i ∈ D`. -/
def scenarioMatchingPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) : Set (AttackDefenderEdge G D A → ℝ) :=
  { y | (∀ e, 0 ≤ y e) ∧
    (∀ j : ↥A, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j),
      y e = 1) ∧
    (∀ i : ↥D, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i),
      y e ≤ 1) }

/-- Definitional unfolding of `scenarioMatchingPolyhedron`. -/
lemma scenarioMatchingPolyhedron_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    scenarioMatchingPolyhedron G D A =
      { y | (∀ e, 0 ≤ y e) ∧
        (∀ j : ↥A, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j),
          y e = 1) ∧
        (∀ i : ↥D, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i),
          y e ≤ 1) } := rfl

@[simp, grind =]
lemma mem_scenarioMatchingPolyhedron_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D A : Finset V} {y : AttackDefenderEdge G D A → ℝ} :
    y ∈ scenarioMatchingPolyhedron G D A ↔
      (∀ e, 0 ≤ y e) ∧
        (∀ j : ↥A, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j),
          y e = 1) ∧
        (∀ i : ↥D, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i),
          y e ≤ 1) := Iff.rfl

/-- Defenders outside `N[A]` have zero incident edges in `AttackDefenderEdge G D A`, so the
capacity constraint on `D` is equivalent to restricting to `D ∩ N[A]`. -/
lemma mem_scenarioMatchingPolyhedron_iff_active [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D A : Finset V} {y : AttackDefenderEdge G D A → ℝ} :
    y ∈ scenarioMatchingPolyhedron G D A ↔
      (∀ e, 0 ≤ y e) ∧
        (∀ j : ↥A, ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j),
          y e = 1) ∧
        (∀ i ∈ D ∩ G.finsetClosedNeighborFinset A,
          ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1.1 = i),
            y e ≤ 1) := by
  rw [mem_scenarioMatchingPolyhedron_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hiD : i ∈ D := (Finset.mem_inter.mp hi).1
    have hfil : Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1.1 = i) =
        Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = ⟨i, hiD⟩) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Subtype.ext_iff]
    rw [hfil]; exact h ⟨i, hiD⟩
  · by_cases hiN : i.1 ∈ G.finsetClosedNeighborFinset A
    · have hfil : Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i) =
          Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1.1 = i.1) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Subtype.ext_iff
      rw [hfil]; exact h i.1 (Finset.mem_inter.mpr ⟨i.2, hiN⟩)
    · have hempty : Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e _ heq; apply hiN
        rw [← heq, SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
        exact Finset.mem_biUnion.mpr ⟨e.1.2.1, e.1.2.2, e.2⟩
      rw [hempty, Finset.sum_empty]; exact zero_le_one

/-- Every coordinate of a vector in `scenarioMatchingPolyhedron G D A` is at most `1`. -/
lemma scenarioMatchingPolyhedron_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D A : Finset V} {y : AttackDefenderEdge G D A → ℝ}
    (hy : y ∈ scenarioMatchingPolyhedron G D A) (e : AttackDefenderEdge G D A) :
    y e ≤ 1 := by
  rcases mem_scenarioMatchingPolyhedron_iff.mp hy with ⟨hy0, hcov, -⟩
  calc
    y e ≤ ∑ e' ∈ Finset.univ.filter (fun e' : AttackDefenderEdge G D A ↦ e'.1.2 = e.1.2),
        y e' := Finset.single_le_sum (fun e' _ ↦ hy0 e')
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    _ = 1 := hcov e.1.2

private lemma scenarioIncidenceMatrix_mulVec_inl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (y : AttackDefenderEdge G D A → ℝ) (j : ↥A) :
    ((scenarioIncidenceMatrix G D A).map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inl j) =
      ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j), y e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, scenarioIncidenceMatrix_apply_inl,
    apply_ite, Int.cast_one, Int.cast_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ by by_cases h : e.1.2 = j <;> simp [h]

private lemma scenarioIncidenceMatrix_mulVec_inr [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (y : AttackDefenderEdge G D A → ℝ) (i : ↥D) :
    ((scenarioIncidenceMatrix G D A).map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inr i) =
      ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i), y e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, scenarioIncidenceMatrix_apply_inr,
    apply_ite, Int.cast_one, Int.cast_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ by by_cases h : e.1.1 = i <;> simp [h]

private lemma scenarioMatchingPolyhedron_eq_box_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    scenarioMatchingPolyhedron G D A =
      { y : AttackDefenderEdge G D A → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ y ∧
        y ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun r : ↥A ⊕ ↥D ↦ ((Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ 0) r : ℤ) : ℝ)) ≤
          (scenarioIncidenceMatrix G D A).map (Int.cast : ℤ → ℝ) *ᵥ y ∧
        (scenarioIncidenceMatrix G D A).map (Int.cast : ℤ → ℝ) *ᵥ y ≤
          (fun r : ↥A ⊕ ↥D ↦ ((Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) r : ℤ) : ℝ)) } := by
  ext y
  rw [mem_scenarioMatchingPolyhedron_iff, Set.mem_ofPred_eq]
  simp only [Pi.le_def, Sum.forall, scenarioIncidenceMatrix_mulVec_inl,
    scenarioIncidenceMatrix_mulVec_inr, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, Int.cast_one]
  refine ⟨fun ⟨hy0, hcov, hcap⟩ ↦ ?_, fun ⟨hy0, _, hlo, hhi⟩ ↦ ?_⟩
  · refine ⟨hy0, fun e ↦ scenarioMatchingPolyhedron_le_one ⟨hy0, hcov, hcap⟩ e,
      ⟨fun j ↦ (hcov j).ge, fun i ↦ Finset.sum_nonneg fun e _ ↦ hy0 e⟩,
      ⟨fun j ↦ (hcov j).le, hcap⟩⟩
  · exact ⟨hy0, fun j ↦ le_antisymm (hhi.1 j) (hlo.1 j), hhi.2⟩

/-- `scenarioMatchingPolyhedron G D A` is convex. -/
theorem convex_scenarioMatchingPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) : Convex ℝ (scenarioMatchingPolyhedron G D A) := by
  rintro y₁ ⟨h0₁, hcov₁, hcap₁⟩ y₂ ⟨h0₂, hcov₂, hcap₂⟩ a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (h0₁ e)) (mul_nonneg hb (h0₂ e)),
    fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcov₁ j, hcov₂ j]; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]; nlinarith [hcap₁ i, hcap₂ i]

/-- `scenarioMatchingPolyhedron G D A` is bounded in `AttackDefenderEdge G D A → ℝ`. -/
theorem isBounded_scenarioMatchingPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    Bornology.IsBounded (scenarioMatchingPolyhedron G D A) := by
  refine (isCompact_univ_pi fun _ : AttackDefenderEdge G D A ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset ?_
  intro y hy e _
  exact ⟨(mem_scenarioMatchingPolyhedron_iff.mp hy).1 e, scenarioMatchingPolyhedron_le_one hy e⟩

/-- Every extreme point of `scenarioMatchingPolyhedron G D A` belongs to
`intPoints (AttackDefenderEdge G D A)`, by Hoffman-Kruskal integrality and total unimodularity
of `scenarioIncidenceMatrix G D A`. -/
theorem extremePoints_scenarioMatchingPolyhedron_subset_intPoints [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    Set.extremePoints ℝ (scenarioMatchingPolyhedron G D A) ⊆
      intPoints (AttackDefenderEdge G D A) := by
  rw [scenarioMatchingPolyhedron_eq_box_inter]
  exact (isTotallyUnimodular_scenarioIncidenceMatrix G D A).extremePoints_box_inter_subset_intPoints
    (fun _ ↦ 0) (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1))

/-- Every extreme point of `scenarioMatchingPolyhedron G D A` is `{0, 1}`-valued on every
edge. -/
theorem extremePoints_scenarioMatchingPolyhedron_zero_or_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) {y : AttackDefenderEdge G D A → ℝ}
    (hy : y ∈ Set.extremePoints ℝ (scenarioMatchingPolyhedron G D A))
    (e : AttackDefenderEdge G D A) :
    y e = 0 ∨ y e = 1 :=
  zero_or_one_of_mem_intPoints_unit ((mem_scenarioMatchingPolyhedron_iff.mp hy.1).1 e)
    (scenarioMatchingPolyhedron_le_one hy.1 e)
    (extremePoints_scenarioMatchingPolyhedron_subset_intPoints G D A hy)

/-- The integer hull of `scenarioMatchingPolyhedron G D A` coincides with
`scenarioMatchingPolyhedron G D A`. -/
theorem integerHull_scenarioMatchingPolyhedron_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    integerHull (scenarioMatchingPolyhedron G D A) = scenarioMatchingPolyhedron G D A := by
  rw [scenarioMatchingPolyhedron_eq_box_inter]
  exact (isTotallyUnimodular_scenarioIncidenceMatrix G D A).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1))

/-- The scenario-`A` matching polyhedron is nonempty if and only if it contains a `{0, 1}`
integral matching vector. -/
theorem scenarioMatchingPolyhedron_nonempty_iff_exists_zero_or_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    (scenarioMatchingPolyhedron G D A).Nonempty ↔
      ∃ y ∈ scenarioMatchingPolyhedron G D A, ∀ e, y e = 0 ∨ y e = 1 := by
  refine ⟨fun hne ↦ ?_, fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩⟩
  have hhull : (integerHull (scenarioMatchingPolyhedron G D A)).Nonempty := by
    rwa [integerHull_scenarioMatchingPolyhedron_eq]
  obtain ⟨y, hyP, hyZ⟩ := integerHull_nonempty_iff.mp hhull
  exact ⟨y, hyP, fun e ↦ zero_or_one_of_mem_intPoints_unit
    ((mem_scenarioMatchingPolyhedron_iff.mp hyP).1 e)
    (scenarioMatchingPolyhedron_le_one hyP e) hyZ⟩

/-- Integral points of `scenarioMatchingPolyhedron G D A` exist if and only if `D` defends `A`
in `G`. -/
theorem scenarioMatchingPolyhedron_inter_intPoints_nonempty_iff_defends
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D A : Finset V) :
    (scenarioMatchingPolyhedron G D A ∩ intPoints (AttackDefenderEdge G D A)).Nonempty ↔
      G.Defends (D : Set V) (A : Set V) := by
  constructor
  · rintro ⟨y, hyP, hyZ⟩
    rw [SimpleGraph.defends_iff_exists_inj_subtype]
    have hy01 : ∀ e : AttackDefenderEdge G D A, y e = 0 ∨ y e = 1 := fun e ↦
      zero_or_one_of_mem_intPoints_unit ((mem_scenarioMatchingPolyhedron_iff.mp hyP).1 e)
        (scenarioMatchingPolyhedron_le_one hyP e) hyZ
    have hex : ∀ j : ↥A, ∃ e : AttackDefenderEdge G D A, e.1.2 = j ∧ y e = 1 := fun j ↦ by
      have hsum := (mem_scenarioMatchingPolyhedron_iff.mp hyP).2.1 j
      by_contra hnot; push Not at hnot
      have h0 : ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j),
          y e = 0 :=
        Finset.sum_eq_zero fun e he ↦ (hy01 e).resolve_right (hnot e (Finset.mem_filter.mp he).2)
      linarith
    choose e_of he_snd he_val using hex
    refine ⟨fun j ↦ (e_of j).1.1, fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
    · by_contra hne
      have hne_e : e_of j₁ ≠ e_of j₂ := fun h ↦
        hne ((he_snd j₁).symm.trans ((congrArg (fun e ↦ e.1.2) h).trans (he_snd j₂)))
      have hcap := (mem_scenarioMatchingPolyhedron_iff.mp hyP).2.2 (e_of j₁).1.1
      let S := Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = (e_of j₁).1.1)
      have hsub : {e_of j₁, e_of j₂} ⊆ S := by
        intro e he; rcases Finset.mem_insert.mp he with rfl | he'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp he']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      have h2 : (2 : ℝ) ≤ ∑ e ∈ S, y e := calc
        (2 : ℝ) = y (e_of j₁) + y (e_of j₂) := by rw [he_val j₁, he_val j₂]; norm_num
        _ = ∑ e ∈ ({e_of j₁, e_of j₂} : Finset _), y e := (Finset.sum_pair hne_e).symm
        _ ≤ ∑ e ∈ S, y e := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun e _ _ ↦ (mem_scenarioMatchingPolyhedron_iff.mp hyP).1 e
      linarith
    · have hmem := (e_of j).2; rw [he_snd j] at hmem
      rw [← SimpleGraph.coe_closedNeighborFinset]; exact hmem
  · intro hdef; rw [SimpleGraph.defends_iff_exists_inj_subtype] at hdef
    obtain ⟨f, hinj, hmap⟩ := hdef
    let y : AttackDefenderEdge G D A → ℝ := fun e ↦ if e.1.1 = f e.1.2 then 1 else 0
    refine ⟨y, ?_, mem_intPoints_iff.mpr fun e ↦ ?_⟩
    · rw [mem_scenarioMatchingPolyhedron_iff]
      refine ⟨fun e ↦ by by_cases h : e.1.1 = f e.1.2 <;> simp [y, h], fun j ↦ ?_, fun i ↦ ?_⟩
      · have hjN : (f j).1 ∈ G.closedNeighborFinset j.1 := by
          rw [← Finset.mem_coe, SimpleGraph.coe_closedNeighborFinset]; exact hmap j
        let e₀ : AttackDefenderEdge G D A := ⟨(f j, j), hjN⟩
        rw [Finset.sum_eq_single e₀]
        · simp [y, e₀]
        · intro e he hne
          have hej : e.1.2 = j := (Finset.mem_filter.mp he).2
          have hne_fst : e.1.1 ≠ f e.1.2 := fun heq ↦
            hne (Subtype.ext (Prod.ext (by simpa [e₀, hej] using heq) hej))
          simp [y, hne_fst]
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
      · by_cases hex : ∃ j : ↥A, f j = i ∧ i.1 ∈ G.closedNeighborFinset j.1
        · obtain ⟨j₀, hj₀f, hj₀N⟩ := hex
          let e₀ : AttackDefenderEdge G D A := ⟨(i, j₀), hj₀N⟩
          rw [Finset.sum_eq_single e₀]
          · simp [y, e₀, hj₀f]
          · intro e he hne
            have hei : e.1.1 = i := (Finset.mem_filter.mp he).2
            have hne_eq : e.1.1 ≠ f e.1.2 := fun heq ↦
              hne (Subtype.ext (Prod.ext hei (hinj (by rw [← heq, hei, hj₀f]))))
            simp [y, hne_eq]
          · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
        · push Not at hex
          have hzero : ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i),
              y e = 0 := Finset.sum_eq_zero fun e he ↦ by
            have hei : e.1.1 = i := (Finset.mem_filter.mp he).2
            have hne_eq : e.1.1 ≠ f e.1.2 := fun heq ↦ hex e.1.2 (hei ▸ heq.symm) (hei ▸ e.2)
            simp [y, hne_eq]
          rw [hzero]; exact zero_le_one
    · by_cases h : e.1.1 = f e.1.2 <;> [exact ⟨1, by simp [y, h]⟩; exact ⟨0, by simp [y, h]⟩]

/-- The scenario-`A` matching polyhedron is nonempty if and only if `D` defends `A` in `G`. -/
theorem scenarioMatchingPolyhedron_nonempty_iff_defends [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    (scenarioMatchingPolyhedron G D A).Nonempty ↔ G.Defends (D : Set V) (A : Set V) := by
  rw [← scenarioMatchingPolyhedron_inter_intPoints_nonempty_iff_defends G D A,
    ← integerHull_nonempty_iff, integerHull_scenarioMatchingPolyhedron_eq]

end BipartiteMatchingPolyhedron

/-! ### 3. Full `y`-Relaxed Polyhedron and `(kDD)` Equivalence -/

section FullPolyhedronAndEquivalence

variable {V : Type*}

/-- Active assignment indices `(A, e)` for the `y`-relaxed `(kDD)` subproblem at fixed defender
set `D`, pairing each `k`-attack `A ∈ allKAttacks V k` with an edge `e`. -/
abbrev ActiveKDDVar [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Type _ :=
  (A : ↥(allKAttacks V k)) × AttackDefenderEdge G D A.1

/-- The block-diagonal integer constraint matrix of the `y`-relaxed `(kDD)` subproblem for fixed
defenders `D`. -/
def kddIncidenceMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    Matrix ((A : ↥(allKAttacks V k)) × (↥A.1 ⊕ ↥D)) (ActiveKDDVar G k D) ℤ :=
  Matrix.of fun r v ↦
    match r.2 with
    | Sum.inl j => if r.1 = v.1 ∧ v.2.1.2.1 = j.1 then 1 else 0
    | Sum.inr i => if r.1 = v.1 ∧ v.2.1.1 = i then 1 else 0

/-- Definitional unfolding of `kddIncidenceMatrix`. -/
lemma kddIncidenceMatrix_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    kddIncidenceMatrix G k D = Matrix.of fun r v ↦
      match r.2 with
      | Sum.inl j => if r.1 = v.1 ∧ v.2.1.2.1 = j.1 then 1 else 0
      | Sum.inr i => if r.1 = v.1 ∧ v.2.1.1 = i then 1 else 0 := rfl

@[simp, grind =]
lemma kddIncidenceMatrix_apply_inl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) (A : ↥(allKAttacks V k)) (j : ↥A.1)
    (v : ActiveKDDVar G k D) :
    kddIncidenceMatrix G k D ⟨A, Sum.inl j⟩ v =
      if A = v.1 ∧ v.2.1.2.1 = j.1 then 1 else 0 := rfl

@[simp, grind =]
lemma kddIncidenceMatrix_apply_inr [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) (A : ↥(allKAttacks V k)) (i : ↥D)
    (v : ActiveKDDVar G k D) :
    kddIncidenceMatrix G k D ⟨A, Sum.inr i⟩ v =
      if A = v.1 ∧ v.2.1.1 = i then 1 else 0 := rfl

private lemma kddIncidenceMatrix_ne_zero_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    {r : (A : ↥(allKAttacks V k)) × (↥A.1 ⊕ ↥D)} {v : ActiveKDDVar G k D} :
    kddIncidenceMatrix G k D r v ≠ 0 ↔
      r = ⟨v.1, Sum.inl v.2.1.2⟩ ∨ r = ⟨v.1, Sum.inr v.2.1.1⟩ := by
  rcases r with ⟨A, r2⟩; cases r2 with
  | inl j =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h; simp⟩
    obtain ⟨rfl, hj⟩ : A = v.1 ∧ v.2.1.2.1 = j.1 := by
      by_contra hnot; exact h (by simp [kddIncidenceMatrix_apply_inl, hnot])
    exact Or.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Subtype.ext hj.symm))))
  | inr i =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h; simp⟩
    obtain ⟨rfl, hi⟩ : A = v.1 ∧ v.2.1.1 = i := by
      by_contra hnot; exact h (by simp [kddIncidenceMatrix_apply_inr, hnot])
    exact Or.inr (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr hi.symm)))

/-- Total unimodularity of the full `y`-relaxed `(kDD)` subproblem constraint matrix
`kddIncidenceMatrix G k D` for any fixed defender set `D`. -/
theorem isTotallyUnimodular_kddIncidenceMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    (kddIncidenceMatrix G k D).IsTotallyUnimodular := by
  let S : Set ((A : ↥(allKAttacks V k)) × (↥A.1 ⊕ ↥D)) := { r | ∃ j, r.2 = Sum.inl j }
  refine Matrix.isTotallyUnimodular_of_row_bipartition ?_ ?_ S ?_ ?_
  · rintro ⟨A, r2⟩ v; cases r2 with
    | inl j => by_cases h : A = v.1 ∧ v.2.1.2.1 = j.1 <;>
        [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
    | inr i => by_cases h : A = v.1 ∧ v.2.1.1 = i <;>
        [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  · intro v r₁ r₂ r₃ h₁ h₂ h₃; rw [kddIncidenceMatrix_ne_zero_iff] at h₁ h₂ h₃
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> tauto
  · intro v r₁ r₂ hne h₁ heq
    have h₂ : kddIncidenceMatrix G k D r₂ v ≠ 0 := heq ▸ h₁
    rw [kddIncidenceMatrix_ne_zero_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    exacts [False.elim (hne rfl), by simp [S], by simp [S], False.elim (hne rfl)]
  · intro v r₁ r₂ _ h₁ _
    have h1 : kddIncidenceMatrix G k D r₁ v = 1 := by
      rcases kddIncidenceMatrix_ne_zero_iff.mp h₁ with rfl | rfl <;> simp
    have h2 : 0 ≤ kddIncidenceMatrix G k D r₂ v := by
      rcases r₂ with ⟨A, r2⟩; cases r2 with
      | inl j => by_cases h : A = v.1 ∧ v.2.1.2.1 = j.1 <;> simp [h]
      | inr i => by_cases h : A = v.1 ∧ v.2.1.1 = i <;> simp [h]
    omega

/-- The product `y`-relaxed `(kDD)` matching polyhedron for fixed defender set `D`, sliced over
all `k`-attacks `A ∈ allKAttacks V k`. -/
def relaxedKDDPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Set (ActiveKDDVar G k D → ℝ) :=
  { z | ∀ A : ↥(allKAttacks V k), (fun e ↦ z ⟨A, e⟩) ∈ scenarioMatchingPolyhedron G D A.1 }

/-- Definitional unfolding of `relaxedKDDPolyhedron`. -/
lemma relaxedKDDPolyhedron_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (D : Finset V) :
    relaxedKDDPolyhedron G k D =
      { z | ∀ A : ↥(allKAttacks V k), (fun e ↦ z ⟨A, e⟩) ∈ scenarioMatchingPolyhedron G D A.1 } :=
  rfl

@[simp, grind =]
lemma mem_relaxedKDDPolyhedron_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} {z : ActiveKDDVar G k D → ℝ} :
    z ∈ relaxedKDDPolyhedron G k D ↔
      ∀ A : ↥(allKAttacks V k), (fun e ↦ z ⟨A, e⟩) ∈ scenarioMatchingPolyhedron G D A.1 :=
  Iff.rfl

private lemma kddIncidenceMatrix_mulVec_inl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) (z : ActiveKDDVar G k D → ℝ)
    (A : ↥(allKAttacks V k)) (j : ↥A.1) :
    ((kddIncidenceMatrix G k D).map (Int.cast : ℤ → ℝ) *ᵥ z) ⟨A, Sum.inl j⟩ =
      ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A.1 ↦ e.1.2 = j), z ⟨A, e⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kddIncidenceMatrix_apply_inl,
    apply_ite, Int.cast_one, Int.cast_zero, Fintype.sum_sigma, Finset.sum_filter]
  rw [Finset.sum_eq_single A]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hj : e.1.2 = j
    · simp [hj]
    · have hjval : e.1.2.1 ≠ j.1 := fun h ↦ hj (Subtype.ext h)
      simp [hj, hjval]
  · exact fun A' _ hne ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hne.symm]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ A))

private lemma kddIncidenceMatrix_mulVec_inr [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) (z : ActiveKDDVar G k D → ℝ)
    (A : ↥(allKAttacks V k)) (i : ↥D) :
    ((kddIncidenceMatrix G k D).map (Int.cast : ℤ → ℝ) *ᵥ z) ⟨A, Sum.inr i⟩ =
      ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A.1 ↦ e.1.1 = i), z ⟨A, e⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kddIncidenceMatrix_apply_inr,
    apply_ite, Int.cast_one, Int.cast_zero, Fintype.sum_sigma, Finset.sum_filter]
  rw [Finset.sum_eq_single A]
  · exact Finset.sum_congr rfl fun e _ ↦ by by_cases hi : e.1.1 = i <;> simp [hi]
  · exact fun A' _ hne ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hne.symm]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ A))

private lemma relaxedKDDPolyhedron_eq_box_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    relaxedKDDPolyhedron G k D =
      { z : ActiveKDDVar G k D → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ z ∧ z ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun r : (A : ↥(allKAttacks V k)) × (↥A.1 ⊕ ↥D) ↦
          ((match r.2 with | Sum.inl _ => (1 : ℤ) | Sum.inr _ => 0 : ℤ) : ℝ)) ≤
          (kddIncidenceMatrix G k D).map (Int.cast : ℤ → ℝ) *ᵥ z ∧
        (kddIncidenceMatrix G k D).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
          (fun _ : (A : ↥(allKAttacks V k)) × (↥A.1 ⊕ ↥D) ↦ ((1 : ℤ) : ℝ)) } := by
  ext z; rw [mem_relaxedKDDPolyhedron_iff, Set.mem_ofPred_eq]; constructor
  · intro hz; refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_, ?_⟩
    · simp only [Int.cast_zero]; exact (mem_scenarioMatchingPolyhedron_iff.mp (hz v.1)).1 v.2
    · simp only [Int.cast_one]; exact scenarioMatchingPolyhedron_le_one (hz v.1) v.2
    · rintro ⟨A, j | i⟩
      · rw [kddIncidenceMatrix_mulVec_inl]
        simpa using ((mem_scenarioMatchingPolyhedron_iff.mp (hz A)).2.1 j).ge
      · rw [kddIncidenceMatrix_mulVec_inr]
        simpa using Finset.sum_nonneg fun e _ ↦ (mem_scenarioMatchingPolyhedron_iff.mp (hz A)).1 e
    · rintro ⟨A, j | i⟩
      · rw [kddIncidenceMatrix_mulVec_inl]
        simpa using ((mem_scenarioMatchingPolyhedron_iff.mp (hz A)).2.1 j).le
      · rw [kddIncidenceMatrix_mulVec_inr]
        simpa using (mem_scenarioMatchingPolyhedron_iff.mp (hz A)).2.2 i
  · rintro ⟨hz0, _, hlo, hhi⟩ A; rw [mem_scenarioMatchingPolyhedron_iff]
    refine ⟨fun e ↦ by simpa using hz0 ⟨A, e⟩, fun j ↦ ?_, fun i ↦ ?_⟩
    · have h1 := hlo ⟨A, Sum.inl j⟩; have h2 := hhi ⟨A, Sum.inl j⟩
      rw [kddIncidenceMatrix_mulVec_inl] at h1 h2; dsimp only at h1 h2
      rw [Int.cast_one] at h1 h2; exact le_antisymm h2 h1
    · have h2 := hhi ⟨A, Sum.inr i⟩; rw [kddIncidenceMatrix_mulVec_inr] at h2; simpa using h2

/-- `relaxedKDDPolyhedron G k D` is convex. -/
theorem convex_relaxedKDDPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Convex ℝ (relaxedKDDPolyhedron G k D) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab A
  exact convex_scenarioMatchingPolyhedron G D A.1 (hz₁ A) (hz₂ A) ha hb hab

/-- `relaxedKDDPolyhedron G k D` is bounded in `ActiveKDDVar G k D → ℝ`. -/
theorem isBounded_relaxedKDDPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    Bornology.IsBounded (relaxedKDDPolyhedron G k D) := by
  refine (isCompact_univ_pi fun _ : ActiveKDDVar G k D ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset ?_
  intro z hz v _
  exact ⟨(mem_scenarioMatchingPolyhedron_iff.mp (hz v.1)).1 v.2,
    scenarioMatchingPolyhedron_le_one (hz v.1) v.2⟩

/-- Every extreme point of the full `y`-relaxed `(kDD)` polyhedron `relaxedKDDPolyhedron G k D`
lies in `intPoints (ActiveKDDVar G k D)`. -/
theorem extremePoints_relaxedKDDPolyhedron_subset_intPoints [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    Set.extremePoints ℝ (relaxedKDDPolyhedron G k D) ⊆ intPoints (ActiveKDDVar G k D) := by
  rw [relaxedKDDPolyhedron_eq_box_inter]
  exact (isTotallyUnimodular_kddIncidenceMatrix G k D).extremePoints_box_inter_subset_intPoints
    (fun _ ↦ 0) (fun _ ↦ 1)
    (fun r ↦ match r.2 with | Sum.inl _ => 1 | Sum.inr _ => 0) (fun _ ↦ 1)

/-- Every extreme point of `relaxedKDDPolyhedron G k D` is `{0, 1}`-valued. -/
theorem extremePoints_relaxedKDDPolyhedron_zero_or_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) {z : ActiveKDDVar G k D → ℝ}
    (hz : z ∈ Set.extremePoints ℝ (relaxedKDDPolyhedron G k D)) (v : ActiveKDDVar G k D) :
    z v = 0 ∨ z v = 1 :=
  zero_or_one_of_mem_intPoints_unit ((mem_scenarioMatchingPolyhedron_iff.mp (hz.1 v.1)).1 v.2)
    (scenarioMatchingPolyhedron_le_one (hz.1 v.1) v.2)
    (extremePoints_relaxedKDDPolyhedron_subset_intPoints G k D hz)

/-- The integer hull of `relaxedKDDPolyhedron G k D` coincides with
`relaxedKDDPolyhedron G k D`. -/
theorem integerHull_relaxedKDDPolyhedron_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    integerHull (relaxedKDDPolyhedron G k D) = relaxedKDDPolyhedron G k D := by
  rw [relaxedKDDPolyhedron_eq_box_inter]
  exact (isTotallyUnimodular_kddIncidenceMatrix G k D).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ 1)
    (fun r ↦ match r.2 with | Sum.inl _ => 1 | Sum.inr _ => 0) (fun _ ↦ 1)

/-- `relaxedKDDPolyhedron G k D` is nonempty if and only if `D` is a `k`-defensive dominating set
of `G`. -/
theorem relaxedKDDPolyhedron_nonempty_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    (relaxedKDDPolyhedron G k D).Nonempty ↔ G.IsKDefensiveDominatingSet k (D : Set V) := by
  rw [SimpleGraph.isKDefensiveDominatingSet_iff]
  constructor
  · rintro ⟨z, hz⟩ A hA
    exact (scenarioMatchingPolyhedron_nonempty_iff_defends G D A).mp
      ⟨_, hz ⟨A, mem_allKAttacks_iff.mpr hA⟩⟩
  · intro hdef
    have hex : ∀ A : ↥(allKAttacks V k), ∃ y, y ∈ scenarioMatchingPolyhedron G D A.1 := fun A ↦
      (scenarioMatchingPolyhedron_nonempty_iff_defends G D A.1).mpr
        (hdef A.1 (mem_allKAttacks_iff.mp A.2))
    choose y hy using hex
    exact ⟨fun v ↦ y v.1 v.2, fun A ↦ hy A⟩

/-- Linear embedding extending a vector on active `(kDD)` variables `ActiveKDDVar G k D` by `0`
to `Finset V → V → V → ℝ`. -/
noncomputable def extendKDDVar [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (D : Finset V) : (ActiveKDDVar G k D → ℝ) →ₗ[ℝ] (Finset V → V → V → ℝ) where
  toFun z A i j :=
    if h : A ∈ allKAttacks V k ∧ i ∈ D ∧ j ∈ A ∧ i ∈ G.closedNeighborFinset j then
      z ⟨⟨A, h.1⟩, ⟨(⟨i, h.2.1⟩, ⟨j, h.2.2.1⟩), h.2.2.2⟩⟩
    else 0
  map_add' z₁ z₂ := by
    ext A i j
    by_cases h : A ∈ allKAttacks V k ∧ i ∈ D ∧ j ∈ A ∧ i ∈ G.closedNeighborFinset j
    · rw [dite_eq_left_of_eq_true (eq_true h)]; dsimp only [Pi.add_apply]
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]; dsimp only [Pi.add_apply]
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h), add_zero]
  map_smul' c z := by
    ext A i j
    by_cases h : A ∈ allKAttacks V k ∧ i ∈ D ∧ j ∈ A ∧ i ∈ G.closedNeighborFinset j
    · rw [dite_eq_left_of_eq_true (eq_true h)]; dsimp only [Pi.smul_apply, RingHom.id_apply]
      rw [dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h)]; dsimp only [Pi.smul_apply, RingHom.id_apply]
      rw [dite_eq_right_of_eq_false (eq_false h), smul_zero]

private lemma extendKDDVar_apply_mem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) (z : ActiveKDDVar G k D → ℝ)
    {A : Finset V} (hA : A ∈ allKAttacks V k) {i : V} (hi : i ∈ D)
    {j : V} (hj : j ∈ A) (hij : i ∈ G.closedNeighborFinset j) :
    extendKDDVar G k D z A i j = z ⟨⟨A, hA⟩, ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨hA, hi, hj, hij⟩)

private lemma extendKDDVar_apply_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) (z : ActiveKDDVar G k D → ℝ)
    {A : Finset V} {i j : V}
    (h : A ∉ allKAttacks V k ∨ i ∉ D ∨ j ∉ A ∨ i ∉ G.closedNeighborFinset j) :
    extendKDDVar G k D z A i j = 0 :=
  dite_eq_right_of_eq_false (eq_false (by tauto))

lemma extendKDDVar_injective [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    Function.Injective (extendKDDVar G k D) := by
  intro z₁ z₂ h
  ext ⟨⟨A, hA⟩, ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩⟩
  have heval := congrFun (congrFun (congrFun h A) i) j
  rwa [extendKDDVar_apply_mem G k D z₁ hA hi hj hij,
    extendKDDVar_apply_mem G k D z₂ hA hi hj hij] at heval

/-- The slice of `y`-relaxed `(kDD)` solutions `y : Finset V → V → V → ℝ` at fixed defender set
`D` supported on active `(A, i, j)` triples (`A ∈ allKAttacks V k`, `i ∈ D`, `j ∈ A`,
`i ∈ N[j]`). -/
def kddSupportedYSlice [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Set (Finset V → V → V → ℝ) :=
  { y | IsKDDRelaxedFeasible G k (defenderIndicator D) y ∧
    ∀ A i j, (A ∉ allKAttacks V k ∨ i ∉ D ∨ j ∉ A ∨ i ∉ G.closedNeighborFinset j) →
      y A i j = 0 }

lemma mem_kddSupportedYSlice_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} {y : Finset V → V → V → ℝ} :
    y ∈ kddSupportedYSlice G k D ↔
      IsKDDRelaxedFeasible G k (defenderIndicator D) y ∧
      ∀ A i j, (A ∉ allKAttacks V k ∨ i ∉ D ∨ j ∉ A ∨ i ∉ G.closedNeighborFinset j) →
        y A i j = 0 := Iff.rfl

private lemma sum_closedNeighborFinset_eq_filter_snd [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (j : ↥A) (f : V → ℝ)
    (hf0 : ∀ i ∉ D, i ∈ G.closedNeighborFinset j.1 → f i = 0) :
    ∑ i ∈ G.closedNeighborFinset j.1, f i =
      ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = j),
        f e.1.1.1 := by
  have hsub : ∑ i ∈ G.closedNeighborFinset j.1, f i =
      ∑ i ∈ (G.closedNeighborFinset j.1).filter (· ∈ D), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hiD : i ∈ D
    · simp [hiD]
    · simp [hiD, hf0 i hiD hi]
  rw [hsub]
  refine Finset.sum_bij'
    (fun i hi ↦ ⟨(⟨i, (Finset.mem_filter.mp hi).2⟩, j), (Finset.mem_filter.mp hi).1⟩)
    (fun e _ ↦ e.1.1.1)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun e he ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2 ▸ e.2, e.1.1.2⟩)
    (fun _ _ ↦ rfl) (fun e he ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp he).2.symm))
    (fun _ _ ↦ rfl)

private lemma sum_inter_closedNeighborFinset_eq_filter_fst [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (i : ↥D) (g : V → ℝ) :
    ∑ j ∈ A ∩ G.closedNeighborFinset i.1, g j =
      ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i),
        g e.1.2.1 := by
  refine Finset.sum_bij'
    (fun j hj ↦ ⟨(i, ⟨j, (Finset.mem_inter.mp hj).1⟩),
      (mem_closedNeighborFinset_comm G i.1 j).mpr (Finset.mem_inter.mp hj).2⟩)
    (fun e _ ↦ e.1.2.1)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun e he ↦ Finset.mem_inter.mpr ⟨e.1.2.2,
      (mem_closedNeighborFinset_comm G i.1 e.1.2.1).mp ((Finset.mem_filter.mp he).2 ▸ e.2)⟩)
    (fun _ _ ↦ rfl) (fun e he ↦ Subtype.ext (Prod.ext (Finset.mem_filter.mp he).2.symm rfl))
    (fun _ _ ↦ rfl)

private lemma relaxed_zero_outside_defenders [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} {y : Finset V → V → V → ℝ}
    (hy : IsKDDRelaxedFeasible G k (defenderIndicator D) y)
    {A : Finset V} (hA : A ∈ allKAttacks V k) {i j : V} (hiD : i ∉ D) (hj : j ∈ A)
    (hij : i ∈ G.closedNeighborFinset j) :
    y A i j = 0 := by
  rcases (isKDDRelaxedFeasible_iff G k (defenderIndicator D) y).mp hy with ⟨-, hcap, -, hy0⟩
  have hiN : i ∈ G.finsetClosedNeighborFinset A := by
    rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact Finset.mem_biUnion.mpr ⟨j, hj, hij⟩
  have hle := hcap A hA i hiN
  rw [defenderIndicator_of_notMem hiD] at hle
  have hterm : y A i j ≤ ∑ j' ∈ A ∩ G.closedNeighborFinset i, y A i j' :=
    Finset.single_le_sum (fun j' hj' ↦ hy0 A hA i j' (Finset.mem_inter.mp hj').1)
      (Finset.mem_inter.mpr ⟨hj, (mem_closedNeighborFinset_comm G i j).mp hij⟩)
  exact le_antisymm (hterm.trans hle) (hy0 A hA i j hj)

private lemma relaxed_slice_mem_relaxedKDDPolyhedron [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} {y : Finset V → V → V → ℝ}
    (hy : IsKDDRelaxedFeasible G k (defenderIndicator D) y) :
    (fun v : ActiveKDDVar G k D ↦ y v.1.1 v.2.1.1.1 v.2.1.2.1) ∈
      relaxedKDDPolyhedron G k D := by
  rcases (isKDDRelaxedFeasible_iff G k (defenderIndicator D) y).mp hy with ⟨hcov, hcap, -, hy0⟩
  intro A; rw [mem_scenarioMatchingPolyhedron_iff]
  refine ⟨fun e ↦ hy0 A.1 A.2 e.1.1.1 e.1.2.1 e.1.2.2, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hsum := sum_closedNeighborFinset_eq_filter_snd G D A.1 j (fun i ↦ y A.1 i j.1)
      fun i hiD hij ↦ relaxed_zero_outside_defenders hy A.2 hiD j.2 hij
    have heq : ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A.1 ↦ e.1.2 = j),
        y A.1 e.1.1.1 e.1.2.1 =
        ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A.1 ↦ e.1.2 = j),
          y A.1 e.1.1.1 j.1 :=
      Finset.sum_congr rfl fun e he ↦ by rw [congrArg Subtype.val (Finset.mem_filter.mp he).2]
    rw [heq, ← hsum]; exact hcov A.1 A.2 j.1 j.2
  · have hsum := sum_inter_closedNeighborFinset_eq_filter_fst G D A.1 i (fun j ↦ y A.1 i.1 j)
    have heq : ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A.1 ↦ e.1.1 = i),
        y A.1 e.1.1.1 e.1.2.1 =
        ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A.1 ↦ e.1.1 = i),
          y A.1 i.1 e.1.2.1 :=
      Finset.sum_congr rfl fun e he ↦ by rw [congrArg Subtype.val (Finset.mem_filter.mp he).2]
    rw [heq, ← hsum]
    by_cases hiN : i.1 ∈ G.finsetClosedNeighborFinset A.1
    · simpa [defenderIndicator_of_mem i.2] using hcap A.1 A.2 i.1 hiN
    · have hempty : A.1 ∩ G.closedNeighborFinset i.1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro j hj; apply hiN
        rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
        exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_inter.mp hj).1,
          (mem_closedNeighborFinset_comm G i.1 j).mpr (Finset.mem_inter.mp hj).2⟩
      rw [hempty, Finset.sum_empty]; exact zero_le_one

private lemma extendKDDVar_zero_or_one_of_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {D : Finset V} {z : ActiveKDDVar G k D → ℝ}
    (hz01 : ∀ v : ActiveKDDVar G k D, z v = 0 ∨ z v = 1) (A : Finset V) (i j : V) :
    extendKDDVar G k D z A i j = 0 ∨ extendKDDVar G k D z A i j = 1 := by
  by_cases h : A ∈ allKAttacks V k ∧ i ∈ D ∧ j ∈ A ∧ i ∈ G.closedNeighborFinset j
  · rw [extendKDDVar_apply_mem G k D z h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact hz01 ⟨⟨A, h.1⟩, ⟨(⟨i, h.2.1⟩, ⟨j, h.2.2.1⟩), h.2.2.2⟩⟩
  · exact Or.inl (extendKDDVar_apply_eq_zero G k D z (by tauto))

/-- `kddSupportedYSlice G k D` is the injective linear image of `relaxedKDDPolyhedron G k D`
under `extendKDDVar G k D`. -/
theorem kddSupportedYSlice_eq_image_relaxedKDDPolyhedron [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    kddSupportedYSlice G k D = extendKDDVar G k D '' relaxedKDDPolyhedron G k D := by
  ext y; constructor
  · intro hy
    rcases (mem_kddSupportedYSlice_iff.mp hy) with ⟨hyrel, hsupp⟩
    let z : ActiveKDDVar G k D → ℝ := fun v ↦ y v.1.1 v.2.1.1.1 v.2.1.2.1
    refine ⟨z, relaxed_slice_mem_relaxedKDDPolyhedron hyrel, ?_⟩
    ext A i j
    by_cases h : A ∈ allKAttacks V k ∧ i ∈ D ∧ j ∈ A ∧ i ∈ G.closedNeighborFinset j
    · exact extendKDDVar_apply_mem G k D z h.1 h.2.1 h.2.2.1 h.2.2.2
    · rw [extendKDDVar_apply_eq_zero G k D z (by tauto)]
      exact (hsupp A i j (by tauto)).symm
  · rintro ⟨z, hz, rfl⟩
    rw [mem_kddSupportedYSlice_iff]
    refine ⟨(isKDDRelaxedFeasible_iff G k (defenderIndicator D) (extendKDDVar G k D z)).mpr
      ⟨fun A hA j hj ↦ ?_, fun A hA i hiN ↦ ?_, defenderIndicator_eq_zero_or_one D,
        fun A hA i j hj ↦ ?_⟩, fun A i j hcond ↦ extendKDDVar_apply_eq_zero G k D z hcond⟩
    · have hsum := sum_closedNeighborFinset_eq_filter_snd G D A ⟨j, hj⟩
        (fun i ↦ extendKDDVar G k D z A i j)
        fun i hiD _ ↦ extendKDDVar_apply_eq_zero G k D z (Or.inr (Or.inl hiD))
      have heq : ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = ⟨j, hj⟩),
          extendKDDVar G k D z A e.1.1.1 j =
          ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.2 = ⟨j, hj⟩),
            z ⟨⟨A, hA⟩, e⟩ := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [show j = e.1.2.1 from (congrArg Subtype.val (Finset.mem_filter.mp he).2).symm]
        exact extendKDDVar_apply_mem G k D z hA e.1.1.2 e.1.2.2 e.2
      rw [hsum, heq]; exact (mem_scenarioMatchingPolyhedron_iff.mp (hz ⟨A, hA⟩)).2.1 ⟨j, hj⟩
    · by_cases hiD : i ∈ D
      · rw [defenderIndicator_of_mem hiD, sum_inter_closedNeighborFinset_eq_filter_fst G D A
          ⟨i, hiD⟩ (fun j ↦ extendKDDVar G k D z A i j)]
        have heq : ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = ⟨i, hiD⟩),
            extendKDDVar G k D z A i e.1.2.1 =
            ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = ⟨i, hiD⟩),
              z ⟨⟨A, hA⟩, e⟩ := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [show i = e.1.1.1 from (congrArg Subtype.val (Finset.mem_filter.mp he).2).symm]
          exact extendKDDVar_apply_mem G k D z hA e.1.1.2 e.1.2.2 e.2
        rw [heq]; exact (mem_scenarioMatchingPolyhedron_iff.mp (hz ⟨A, hA⟩)).2.2 ⟨i, hiD⟩
      · rw [defenderIndicator_of_notMem hiD]
        exact (Finset.sum_eq_zero fun j _ ↦
          extendKDDVar_apply_eq_zero G k D z (Or.inr (Or.inl hiD))).le
    · by_cases hi : i ∈ D <;> by_cases hij : i ∈ G.closedNeighborFinset j
      · rw [extendKDDVar_apply_mem G k D z hA hi hj hij]
        exact (mem_scenarioMatchingPolyhedron_iff.mp (hz ⟨A, hA⟩)).1 ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩
      · rw [extendKDDVar_apply_eq_zero G k D z (Or.inr (Or.inr (Or.inr hij)))]
      · rw [extendKDDVar_apply_eq_zero G k D z (Or.inr (Or.inl hi))]
      · rw [extendKDDVar_apply_eq_zero G k D z (Or.inr (Or.inl hi))]

/-- Every extreme point of `kddSupportedYSlice G k D` is `{0, 1}`-valued on every triple
`(A, i, j)`. -/
theorem extremePoints_kddSupportedYSlice_zero_or_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) {y : Finset V → V → V → ℝ}
    (hy : y ∈ Set.extremePoints ℝ (kddSupportedYSlice G k D)) (A : Finset V) (i j : V) :
    y A i j = 0 ∨ y A i j = 1 := by
  rw [kddSupportedYSlice_eq_image_relaxedKDDPolyhedron] at hy
  obtain ⟨z, hzP, rfl⟩ := hy.1
  have hz_ext : z ∈ Set.extremePoints ℝ (relaxedKDDPolyhedron G k D) := by
    refine ⟨hzP, fun z₁ hz₁ z₂ hz₂ hseg ↦ ?_⟩
    have himg_seg : extendKDDVar G k D z ∈
        openSegment ℝ (extendKDDVar G k D z₁) (extendKDDVar G k D z₂) := by
      rw [openSegment_eq_image] at hseg ⊢; obtain ⟨t, ht, htz⟩ := hseg
      refine ⟨t, ht, ?_⟩
      simpa [AffineMap.lineMap_apply_module, map_add, map_smul] using
        congrArg (extendKDDVar G k D) htz
    exact extendKDDVar_injective G k D (hy.2 ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ himg_seg)
  exact extendKDDVar_zero_or_one_of_mem
    (extremePoints_relaxedKDDPolyhedron_zero_or_one G k D hz_ext) A i j

/-- `kddSupportedYSlice G k D` equals the convex hull of its `{0, 1}`-valued points. -/
theorem kddSupportedYSlice_eq_convexHull_zero_or_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    kddSupportedYSlice G k D =
      convexHull ℝ { y ∈ kddSupportedYSlice G k D | ∀ A i j, y A i j = 0 ∨ y A i j = 1 } := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [kddSupportedYSlice_eq_image_relaxedKDDPolyhedron]
    rintro _ ⟨z, hz, rfl⟩
    have hz_hull : z ∈ integerHull (relaxedKDDPolyhedron G k D) := by
      rw [integerHull_relaxedKDDPolyhedron_eq]; exact hz
    rw [integerHull_def] at hz_hull
    have himg : extendKDDVar G k D z ∈
        convexHull ℝ (extendKDDVar G k D '' (relaxedKDDPolyhedron G k D ∩
          intPoints (ActiveKDDVar G k D))) := by
      rw [← LinearMap.image_convexHull]; exact ⟨z, hz_hull, rfl⟩
    refine convexHull_mono ?_ himg
    rintro _ ⟨w, ⟨hwP, hwZ⟩, rfl⟩
    have hw01 : ∀ v, w v = 0 ∨ w v = 1 := fun v ↦
      zero_or_one_of_mem_intPoints_unit ((mem_scenarioMatchingPolyhedron_iff.mp (hwP v.1)).1 v.2)
        (scenarioMatchingPolyhedron_le_one (hwP v.1) v.2) hwZ
    exact ⟨⟨w, hwP, rfl⟩, fun A i j ↦ extendKDDVar_zero_or_one_of_mem hw01 A i j⟩
  · refine convexHull_min (fun _ h ↦ h.1) ?_
    rw [kddSupportedYSlice_eq_image_relaxedKDDPolyhedron]
    exact (convex_relaxedKDDPolyhedron G k D).linear_image (extendKDDVar G k D)

/-- Binary defender indicator `defenderIndicator D` extends to an integer `(kDD)` solution if
and only if `D` is a `k`-defensive dominating set of `G`. -/
theorem isKDDFeasible_defenderIndicator_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    (∃ y, IsKDDFeasible G k (defenderIndicator D) y) ↔
      G.IsKDefensiveDominatingSet k (D : Set V) := by
  constructor
  · rintro ⟨y, hy⟩; rw [← relaxedKDDPolyhedron_nonempty_iff G k D]
    exact ⟨_, relaxed_slice_mem_relaxedKDDPolyhedron hy.isKDDRelaxedFeasible⟩
  · intro hD
    have hhull : (integerHull (relaxedKDDPolyhedron G k D)).Nonempty := by
      rw [integerHull_relaxedKDDPolyhedron_eq, relaxedKDDPolyhedron_nonempty_iff]; exact hD
    obtain ⟨z, hzP, hzZ⟩ := integerHull_nonempty_iff.mp hhull
    have hz01 : ∀ v, z v = 0 ∨ z v = 1 := fun v ↦
      zero_or_one_of_mem_intPoints_unit ((mem_scenarioMatchingPolyhedron_iff.mp (hzP v.1)).1 v.2)
        (scenarioMatchingPolyhedron_le_one (hzP v.1) v.2) hzZ
    have hmem : extendKDDVar G k D z ∈ kddSupportedYSlice G k D := by
      rw [kddSupportedYSlice_eq_image_relaxedKDDPolyhedron]; exact ⟨z, hzP, rfl⟩
    rcases (isKDDRelaxedFeasible_iff G k (defenderIndicator D) (extendKDDVar G k D z)).mp
        hmem.1 with ⟨hcov, hcap, hx, -⟩
    exact ⟨extendKDDVar G k D z, (isKDDFeasible_iff _ _ _ _).mpr ⟨hcov, hcap, hx,
      fun A _ i j _ ↦ extendKDDVar_zero_or_one_of_mem hz01 A i j⟩⟩

/-- Binary defender indicator `defenderIndicator D` extends to a `y`-relaxed `(kDD)` solution
if and only if `D` is a `k`-defensive dominating set of `G`. -/
theorem isKDDRelaxedFeasible_defenderIndicator_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    (∃ y, IsKDDRelaxedFeasible G k (defenderIndicator D) y) ↔
      G.IsKDefensiveDominatingSet k (D : Set V) := by
  constructor
  · rintro ⟨y, hy⟩; rw [← relaxedKDDPolyhedron_nonempty_iff G k D]
    exact ⟨_, relaxed_slice_mem_relaxedKDDPolyhedron hy⟩
  · intro hD; obtain ⟨y, hy⟩ := (isKDDFeasible_defenderIndicator_iff G k D).mpr hD
    exact ⟨y, hy.isKDDRelaxedFeasible⟩

/-- Integer `(kDD)` and `y`-relaxed `(kDD)` have the exact same projection onto `x`: every
`y`-relaxed feasible `x` admits an integral `{0, 1}`-valued assignment `y'`. -/
theorem isKDDRelaxedFeasible_iff_exists_isKDDFeasible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    (∃ y, IsKDDRelaxedFeasible G k x y) ↔ (∃ y, IsKDDFeasible G k x y) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨y, hy.isKDDRelaxedFeasible⟩⟩
  obtain ⟨D, rfl⟩ := exists_finset_eq_defenderIndicator hy.2.2.1
  exact (isKDDFeasible_defenderIndicator_iff G k D).mpr
    ((isKDDRelaxedFeasible_defenderIndicator_iff G k D).mp ⟨y, hy⟩)

/-- Adding explicit upper bounds `y A i j ≤ 1` to the `y`-relaxed `(kDD)` model also preserves
the exact same projection onto `x`. -/
theorem isKDDRelaxedFeasible_unitBox_iff_exists_isKDDFeasible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    (∃ y, IsKDDRelaxedFeasible G k x y ∧
      ∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, y A i j ≤ 1) ↔
      (∃ y, IsKDDFeasible G k x y) := by
  refine ⟨fun ⟨y, hy, _⟩ ↦ (isKDDRelaxedFeasible_iff_exists_isKDDFeasible G k x).mp ⟨y, hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, hy.isKDDRelaxedFeasible, fun A hA i j hj ↦ ?_⟩⟩
  rcases hy.2.2.2 A hA i j hj with h0 | h1 <;> [exact h0.symm ▸ zero_le_one; exact h1.le]

/-- Characterization of the `x`-projection of integer `(kDD)` via `k`-defensive dominating
sets. -/
theorem isKDDFeasible_iff_exists_isKDefensiveDominatingSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    (∃ y, IsKDDFeasible G k x y) ↔
      ∃ D : Finset V, x = defenderIndicator D ∧ G.IsKDefensiveDominatingSet k (D : Set V) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨D, rfl⟩ := exists_finset_eq_defenderIndicator hy.2.2.1
    exact ⟨D, rfl, (isKDDFeasible_defenderIndicator_iff G k D).mp ⟨y, hy⟩⟩
  · rintro ⟨D, rfl, hD⟩; exact (isKDDFeasible_defenderIndicator_iff G k D).mpr hD

/-- Characterization of the `x`-projection of `y`-relaxed `(kDD)` via `k`-defensive dominating
sets. -/
theorem isKDDRelaxedFeasible_iff_exists_isKDefensiveDominatingSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    (∃ y, IsKDDRelaxedFeasible G k x y) ↔
      ∃ D : Finset V, x = defenderIndicator D ∧ G.IsKDefensiveDominatingSet k (D : Set V) := by
  rw [isKDDRelaxedFeasible_iff_exists_isKDDFeasible]
  exact isKDDFeasible_iff_exists_isKDefensiveDominatingSet G k x

/-- The optimal objective value of `(kDD)` is attained and equals `G.kDefDomNumber k`. -/
theorem isLeast_kddObjective_feasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    IsLeast { obj : ℝ | ∃ x y, IsKDDFeasible G k x y ∧ kddObjective x = obj }
      (G.kDefDomNumber k : ℝ) := by
  refine ⟨?_, fun _ ⟨x, y, hy, hobj⟩ ↦ ?_⟩
  · obtain ⟨D, hD, hcard⟩ := G.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber k
    obtain ⟨y, hy⟩ := (isKDDFeasible_defenderIndicator_iff G k D).mpr hD
    exact ⟨defenderIndicator D, y, hy, by simp [hcard]⟩
  · obtain ⟨D, rfl, hD⟩ := (isKDDFeasible_iff_exists_isKDefensiveDominatingSet G k x).mp ⟨y, hy⟩
    rw [← hobj, kddObjective_defenderIndicator]
    exact Nat.cast_le.mpr (G.kDefDomNumber_le_of_isKDefensiveDominatingSet hD)

/-- The optimal objective value of `y`-relaxed `(kDD)` is attained and equals
`G.kDefDomNumber k`. -/
theorem isLeast_kddObjective_relaxedFeasible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    IsLeast { obj : ℝ | ∃ x y, IsKDDRelaxedFeasible G k x y ∧ kddObjective x = obj }
      (G.kDefDomNumber k : ℝ) := by
  have hset : { obj : ℝ | ∃ x y, IsKDDRelaxedFeasible G k x y ∧ kddObjective x = obj } =
      { obj : ℝ | ∃ x y, IsKDDFeasible G k x y ∧ kddObjective x = obj } := by
    ext obj; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, y, hy, hobj⟩ ↦ ?_, fun ⟨x, y, hy, hobj⟩ ↦ ⟨x, y, hy.isKDDRelaxedFeasible, hobj⟩⟩
    obtain ⟨y', hy'⟩ := (isKDDRelaxedFeasible_iff_exists_isKDDFeasible G k x).mp ⟨y, hy⟩
    exact ⟨x, y', hy', hobj⟩
  rw [hset]; exact isLeast_kddObjective_feasible G k

/-- The infimum of the `(kDD)` objective over integer feasible solutions equals
`(G.kDefDomNumber k : ℝ)`. -/
theorem kddOptValue_eq_kDefDomNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    sInf { obj : ℝ | ∃ x y, IsKDDFeasible G k x y ∧ kddObjective x = obj } =
      (G.kDefDomNumber k : ℝ) :=
  (isLeast_kddObjective_feasible G k).csInf_eq

/-- Integer `(kDD)` and `y`-relaxed `(kDD)` have the exact same optimal objective value. -/
theorem kddRelaxedOptValue_eq_kddOptValue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    sInf { obj : ℝ | ∃ x y, IsKDDRelaxedFeasible G k x y ∧ kddObjective x = obj } =
      sInf { obj : ℝ | ∃ x y, IsKDDFeasible G k x y ∧ kddObjective x = obj } := by
  rw [(isLeast_kddObjective_relaxedFeasible G k).csInf_eq, kddOptValue_eq_kDefDomNumber]

end FullPolyhedronAndEquivalence

/-! ### 4. Concrete Non-Vacuity and Integrality Witnesses on `cycleGraph 4` -/

section Witnesses

/-- On `cycleGraph 4` with `k = 3`, `D = {0, 1, 2}` yields a feasible `(kDD)` solution of
objective value `3`. -/
theorem cycleGraph_four_kdd_feasible :
    ∃ y, IsKDDFeasible (SimpleGraph.cycleGraph 4) 3
        (defenderIndicator ({0, 1, 2} : Finset (Fin 4))) y ∧
      kddObjective (defenderIndicator ({0, 1, 2} : Finset (Fin 4))) = 3 := by
  obtain ⟨y, hy⟩ := (isKDDFeasible_defenderIndicator_iff (SimpleGraph.cycleGraph 4) 3
    ({0, 1, 2} : Finset (Fin 4))).mpr SimpleGraph.isKDefensiveDominatingSet_cycleGraph_four_three
  refine ⟨y, hy, ?_⟩; rw [kddObjective_defenderIndicator]; norm_num

/-- On `cycleGraph 4` with `k = 3`, `{0, 1}` is infeasible even for the `y`-relaxed `(kDD)`
formulation. -/
theorem cycleGraph_four_not_kdd_relaxed_feasible :
    ¬ ∃ y, IsKDDRelaxedFeasible (SimpleGraph.cycleGraph 4) 3
      (defenderIndicator ({0, 1} : Finset (Fin 4))) y := by
  rw [isKDDRelaxedFeasible_defenderIndicator_iff]
  exact SimpleGraph.not_isKDefensiveDominatingSet_cycleGraph_four_two

/-- Exact optimal objective value `3` for both integer `(kDD)` and `y`-relaxed `(kDD)` on
`cycleGraph 4` with `k = 3`. -/
theorem cycleGraph_four_kdd_optValue :
    sInf { obj : ℝ | ∃ x y, IsKDDFeasible (SimpleGraph.cycleGraph 4) 3 x y ∧
        kddObjective x = obj } = 3 ∧
    sInf { obj : ℝ | ∃ x y, IsKDDRelaxedFeasible (SimpleGraph.cycleGraph 4) 3 x y ∧
        kddObjective x = obj } = 3 := by
  rw [kddRelaxedOptValue_eq_kddOptValue, kddOptValue_eq_kDefDomNumber,
    SimpleGraph.kDefDomNumber_cycleGraph_four_three]
  norm_num

/-- Explicit half-integral fractional matching in
`scenarioMatchingPolyhedron (cycleGraph 4) {0, 1, 2} {0, 2, 3}`, assigning weight `1 / 2` to the
`6`-cycle edges `(0, 0), (1, 0), (1, 2), (2, 2), (0, 3), (2, 3)` and `0` elsewhere. -/
noncomputable def c4ScenarioHalfMatching :
    AttackDefenderEdge (SimpleGraph.cycleGraph 4) ({0, 1, 2} : Finset (Fin 4))
      ({0, 2, 3} : Finset (Fin 4)) → ℝ :=
  fun e ↦
    if (e.1.1.1 = 0 ∧ e.1.2.1 = 0) ∨ (e.1.1.1 = 1 ∧ e.1.2.1 = 0) ∨
       (e.1.1.1 = 1 ∧ e.1.2.1 = 2) ∨ (e.1.1.1 = 2 ∧ e.1.2.1 = 2) ∨
       (e.1.1.1 = 0 ∧ e.1.2.1 = 3) ∨ (e.1.1.1 = 2 ∧ e.1.2.1 = 3)
    then 1 / 2 else 0

private lemma c4_closedNeighborFinset_mem (i j : Fin 4) :
    i ∈ (SimpleGraph.cycleGraph 4).closedNeighborFinset j ↔
      i = j ∨ (SimpleGraph.cycleGraph 4).Adj j i :=
  SimpleGraph.mem_closedNeighborFinset _ _ _

private lemma c4_half_snd_eq {j i₁ i₂ : Fin 4} (hj : j ∈ ({0, 2, 3} : Finset (Fin 4)))
    (hi₁ : i₁ ∈ ({0, 1, 2} : Finset (Fin 4))) (hi₂ : i₂ ∈ ({0, 1, 2} : Finset (Fin 4)))
    (hne : i₁ ≠ i₂)
    (hn1 : i₁ = j ∨ (SimpleGraph.cycleGraph 4).Adj j i₁)
    (hn2 : i₂ = j ∨ (SimpleGraph.cycleGraph 4).Adj j i₂)
    (hall : ∀ iv ∈ ({0, 1, 2} : Finset (Fin 4)),
      iv = j ∨ (SimpleGraph.cycleGraph 4).Adj j iv → iv = i₁ ∨ iv = i₂) :
    ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge (SimpleGraph.cycleGraph 4)
        ({0, 1, 2} : Finset (Fin 4)) ({0, 2, 3} : Finset (Fin 4)) ↦ e.1.2 = ⟨j, hj⟩),
        c4ScenarioHalfMatching e =
      c4ScenarioHalfMatching ⟨(⟨i₁, hi₁⟩, ⟨j, hj⟩), (c4_closedNeighborFinset_mem i₁ j).mpr hn1⟩ +
        c4ScenarioHalfMatching ⟨(⟨i₂, hi₂⟩, ⟨j, hj⟩),
          (c4_closedNeighborFinset_mem i₂ j).mpr hn2⟩ := by
  let e₁ : AttackDefenderEdge (SimpleGraph.cycleGraph 4) {0, 1, 2} {0, 2, 3} :=
    ⟨(⟨i₁, hi₁⟩, ⟨j, hj⟩), (c4_closedNeighborFinset_mem i₁ j).mpr hn1⟩
  let e₂ : AttackDefenderEdge (SimpleGraph.cycleGraph 4) {0, 1, 2} {0, 2, 3} :=
    ⟨(⟨i₂, hi₂⟩, ⟨j, hj⟩), (c4_closedNeighborFinset_mem i₂ j).mpr hn2⟩
  rw [show Finset.univ.filter (fun e : AttackDefenderEdge (SimpleGraph.cycleGraph 4)
      {0, 1, 2} {0, 2, 3} ↦ e.1.2 = ⟨j, hj⟩) = {e₁, e₂} from ?_,
    Finset.sum_pair (fun h ↦ hne (congrArg (fun e ↦ e.1.1.1) h))]
  ext ⟨⟨⟨iv, hiv⟩, ⟨jv, hjv⟩⟩, hij⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  refine ⟨fun hej ↦ ?_, fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ h.2)⟩
  rcases hall iv hiv (by rw [← c4_closedNeighborFinset_mem, ← hej]; exact hij) with rfl | rfl
  exacts [Or.inl ⟨rfl, hej⟩, Or.inr ⟨rfl, hej⟩]

private lemma c4_half_fst_eq {i j₁ j₂ : Fin 4} (hi : i ∈ ({0, 1, 2} : Finset (Fin 4)))
    (hj₁ : j₁ ∈ ({0, 2, 3} : Finset (Fin 4))) (hj₂ : j₂ ∈ ({0, 2, 3} : Finset (Fin 4)))
    (hne : j₁ ≠ j₂)
    (hn1 : i = j₁ ∨ (SimpleGraph.cycleGraph 4).Adj j₁ i)
    (hn2 : i = j₂ ∨ (SimpleGraph.cycleGraph 4).Adj j₂ i)
    (hall : ∀ jv ∈ ({0, 2, 3} : Finset (Fin 4)),
      i = jv ∨ (SimpleGraph.cycleGraph 4).Adj jv i → jv = j₁ ∨ jv = j₂) :
    ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge (SimpleGraph.cycleGraph 4)
        ({0, 1, 2} : Finset (Fin 4)) ({0, 2, 3} : Finset (Fin 4)) ↦ e.1.1 = ⟨i, hi⟩),
        c4ScenarioHalfMatching e =
      c4ScenarioHalfMatching ⟨(⟨i, hi⟩, ⟨j₁, hj₁⟩), (c4_closedNeighborFinset_mem i j₁).mpr hn1⟩ +
        c4ScenarioHalfMatching ⟨(⟨i, hi⟩, ⟨j₂, hj₂⟩),
          (c4_closedNeighborFinset_mem i j₂).mpr hn2⟩ := by
  let e₁ : AttackDefenderEdge (SimpleGraph.cycleGraph 4) {0, 1, 2} {0, 2, 3} :=
    ⟨(⟨i, hi⟩, ⟨j₁, hj₁⟩), (c4_closedNeighborFinset_mem i j₁).mpr hn1⟩
  let e₂ : AttackDefenderEdge (SimpleGraph.cycleGraph 4) {0, 1, 2} {0, 2, 3} :=
    ⟨(⟨i, hi⟩, ⟨j₂, hj₂⟩), (c4_closedNeighborFinset_mem i j₂).mpr hn2⟩
  rw [show Finset.univ.filter (fun e : AttackDefenderEdge (SimpleGraph.cycleGraph 4)
      {0, 1, 2} {0, 2, 3} ↦ e.1.1 = ⟨i, hi⟩) = {e₁, e₂} from ?_,
    Finset.sum_pair (fun h ↦ hne (congrArg (fun e ↦ e.1.2.1) h))]
  ext ⟨⟨⟨iv, hiv⟩, ⟨jv, hjv⟩⟩, hij⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  refine ⟨fun hei ↦ ?_, fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
  rcases hall jv hjv (by rw [← c4_closedNeighborFinset_mem, ← hei]; exact hij) with rfl | rfl
  exacts [Or.inl ⟨hei, rfl⟩, Or.inr ⟨hei, rfl⟩]

/-- `c4ScenarioHalfMatching` lies in
`scenarioMatchingPolyhedron (cycleGraph 4) {0, 1, 2} {0, 2, 3}` while lying outside `intPoints`
(hence is a genuine convex combination of integer matchings). -/
theorem c4ScenarioHalfMatching_mem_polyhedron_not_int :
    c4ScenarioHalfMatching ∈
      scenarioMatchingPolyhedron (SimpleGraph.cycleGraph 4) ({0, 1, 2} : Finset (Fin 4))
        ({0, 2, 3} : Finset (Fin 4)) \
      intPoints (AttackDefenderEdge (SimpleGraph.cycleGraph 4) ({0, 1, 2} : Finset (Fin 4))
        ({0, 2, 3} : Finset (Fin 4))) := by
  refine ⟨?_, ?_⟩
  · rw [mem_scenarioMatchingPolyhedron_iff]
    refine ⟨fun e ↦ by dsimp [c4ScenarioHalfMatching]; split_ifs <;> norm_num,
      fun j ↦ ?_, fun i ↦ ?_⟩
    · rcases j with ⟨jv, hjv⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hjv
      rcases hjv with rfl | rfl | rfl
      · rw [c4_half_snd_eq (j := 0) (i₁ := 0) (i₂ := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; norm_num [c4ScenarioHalfMatching]
      · rw [c4_half_snd_eq (j := 2) (i₁ := 1) (i₂ := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; norm_num [c4ScenarioHalfMatching]
      · rw [c4_half_snd_eq (j := 3) (i₁ := 0) (i₂ := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; norm_num [c4ScenarioHalfMatching]
    · rcases i with ⟨iv, hiv⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hiv
      rcases hiv with rfl | rfl | rfl
      · rw [c4_half_fst_eq (i := 0) (j₁ := 0) (j₂ := 3) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; norm_num [c4ScenarioHalfMatching]
      · rw [c4_half_fst_eq (i := 1) (j₁ := 0) (j₂ := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; norm_num [c4ScenarioHalfMatching]
      · rw [c4_half_fst_eq (i := 2) (j₁ := 2) (j₂ := 3) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; norm_num [c4ScenarioHalfMatching]
  · intro hz
    let e0 : AttackDefenderEdge (SimpleGraph.cycleGraph 4) {0, 1, 2} {0, 2, 3} :=
      ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), (c4_closedNeighborFinset_mem 0 0).mpr (by decide)⟩
    obtain ⟨m, hm⟩ := mem_intPoints_iff.mp hz e0
    have hval : (m : ℝ) = 1 / 2 := by simpa [c4ScenarioHalfMatching, e0] using hm
    have htwo : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have heq : 2 * m = 1 := Int.cast_injective htwo
    omega

/-- Negative scenario polyhedron witness: on `cycleGraph 4`, `{0, 1}` cannot defend `{0, 2, 3}`,
so `scenarioMatchingPolyhedron (cycleGraph 4) {0, 1} {0, 2, 3} = ∅`. -/
theorem cycleGraph_four_scenario_empty :
    scenarioMatchingPolyhedron (SimpleGraph.cycleGraph 4) ({0, 1} : Finset (Fin 4))
      ({0, 2, 3} : Finset (Fin 4)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hdef : (SimpleGraph.cycleGraph 4).Defends
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
      (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    (scenarioMatchingPolyhedron_nonempty_iff_defends (SimpleGraph.cycleGraph 4) {0, 1}
      {0, 2, 3}).mp ⟨y, hy⟩
  have hle := hdef.encard_le_defenders
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at hle
  revert hle; decide

end Witnesses

end Papers.arxiv_2605_17982
