module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Ciacco, Luigi Di Puglia Pugliese,
   Francesca Guerriero, "Traveling Salesman Problem with a preprocessing method for classical
   and quantum optimization", arXiv:2603.23290 (v2), https://arxiv.org/abs/2603.23290v2, DOI:
   https://doi.org/10.1109/SmartComp-Companion70724.2026.00036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.Combinatorial.TravelingSalesman.Tour
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm

/-!
# Traveling Salesman Problem: Graph Model and ILP Formulation (`arXiv:2603.23290v2`, §2)

This module formalizes Section 2, Subsection 2.1, the arc-count identity in Section 3, and the
Euclidean
distance properties of Subsection 3.2 from Alessia Ciacco, Luigi Di Puglia Pugliese, and Francesca
Guerriero, *"Traveling Salesman Problem with a preprocessing method for classical and quantum
optimization"* (`arXiv:2603.23290v2`).

## Main declarations

- `Papers.arxiv_2603_23290.arcCount_toDigraph_top`: the complete loopless directed graph
  `(⊤ : SimpleGraph V).toDigraph` on `n = Fintype.card V` vertices has `n * (n - 1)` arcs.
- `Papers.arxiv_2603_23290.IsSymmetricNonnegCost`,
  `Papers.arxiv_2603_23290.SatisfiesTriangleInequality`, and
  `Papers.arxiv_2603_23290.euclideanCostMatrix`: symmetric non-negative travel cost matrices,
  the triangle inequality, and Euclidean distance matrices in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2603_23290.IsDfjFeasible` and `Papers.arxiv_2603_23290.IsDfjOptimal`:
  Dantzig–Fulkerson–Johnson (DFJ) integer linear programming feasibility and optimality on any
  candidate digraph `D`, using canonical `Optimization.TravelingSalesman.tourCost` and
  `Optimization.TravelingSalesman.permToMatrix`.
- `Papers.arxiv_2603_23290.isDfjFeasible_iff_isTourILPFeasible_and_support` and
  `Papers.arxiv_2603_23290.isDfjOptimal_toDigraph_top_iff`: equivalence between DFJ feasibility
  and optimality on `(⊤ : SimpleGraph V).toDigraph` and
  `Optimization.TravelingSalesman.IsTourILPFeasible`.
- `Papers.arxiv_2603_23290.isDfjFeasible_nonempty_iff_isHamiltonian` and
  `Papers.arxiv_2603_23290.exists_isDfjOptimal_of_isHamiltonian`: exact correspondence between
  DFJ feasibility and Hamiltonian cycles on symmetric loopless digraphs for `3 ≤ Fintype.card V`,
  together with existence of a minimum-cost DFJ tour.

## Source correspondence

- `short_paper_v2.tex`:
  - §2 `\label{sec:problem_statement}` (lines 164–186) and §3 (`|A| = n(n - 1)`, line 219):
    complete loopless directed graph `(⊤ : SimpleGraph V).toDigraph`, `arcCount_toDigraph_top`,
    and `IsSymmetricNonnegCost`.
  - §2.1 `\label{sec:mathematical_formulation}` (`\eqref{eq:objective}`–`\eqref{eq:binary}`,
    lines 188–215): `Optimization.TravelingSalesman.tourCost`, `IsDfjFeasible`, `IsDfjOptimal`,
    `isDfjOptimal_toDigraph_top_iff`, `IsDfjFeasible.mono`, `tourCost_le_of_isDfjOptimal_mono`,
    `isDfjFeasible_nonempty_iff_isHamiltonian`, and `exists_isDfjOptimal_of_isHamiltonian`.
  - §3.2 Euclidean TSP (lines 285–294): `SatisfiesTriangleInequality`, `euclideanCostMatrix`,
    `isSymmetricNonnegCost_euclideanCostMatrix`, and
    `satisfiesTriangleInequality_euclideanCostMatrix`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23290

open Finset Function Equiv Equiv.Perm PaperLib.Optimization.TravelingSalesman

section GraphAndCosts

/-- The complete loopless directed graph `(⊤ : SimpleGraph V).toDigraph` on `n = Fintype.card V`
vertices has `n * (n - 1)` directed arcs. -/
theorem arcCount_toDigraph_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).toDigraph.arcCount = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun p : V × V ↦ (⊤ : SimpleGraph V).toDigraph.Adj p.1 p.2) =
        Finset.univ.offDiag := by
    ext ⟨u, v⟩
    simp [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
  rw [hfilter, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]

/-- A travel cost matrix `c : Matrix V V ℝ` is symmetric and non-negative if `0 ≤ c i j` and
`c i j = c j i` for all `i, j : V`. -/
def IsSymmetricNonnegCost {V : Type*} (c : Matrix V V ℝ) : Prop :=
  (∀ i j : V, 0 ≤ c i j) ∧ (∀ i j : V, c i j = c j i)

/-- Definitional expansion of `IsSymmetricNonnegCost`. -/
theorem isSymmetricNonnegCost_def {V : Type*} (c : Matrix V V ℝ) :
    IsSymmetricNonnegCost c = ((∀ i j : V, 0 ≤ c i j) ∧ (∀ i j : V, c i j = c j i)) := rfl

/-- Characterization of `IsSymmetricNonnegCost`. -/
@[simp, grind =]
theorem isSymmetricNonnegCost_iff {V : Type*} (c : Matrix V V ℝ) :
    IsSymmetricNonnegCost c ↔ (∀ i j : V, 0 ≤ c i j) ∧ (∀ i j : V, c i j = c j i) := Iff.rfl

/-- A travel cost matrix `c : Matrix V V ℝ` satisfies the triangle inequality if
`c i j ≤ c i k + c k j` for all vertices `i, j, k : V`. -/
def SatisfiesTriangleInequality {V : Type*} (c : Matrix V V ℝ) : Prop :=
  ∀ i j k : V, c i j ≤ c i k + c k j

/-- Definitional expansion of `SatisfiesTriangleInequality`. -/
theorem satisfiesTriangleInequality_def {V : Type*} (c : Matrix V V ℝ) :
    SatisfiesTriangleInequality c = ∀ i j k : V, c i j ≤ c i k + c k j := rfl

/-- Characterization of `SatisfiesTriangleInequality`. -/
@[simp, grind =]
theorem satisfiesTriangleInequality_iff {V : Type*} (c : Matrix V V ℝ) :
    SatisfiesTriangleInequality c ↔ ∀ i j k : V, c i j ≤ c i k + c k j := Iff.rfl

/-- Pairwise Euclidean distance matrix associated with a planar point configuration
`p : V → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanCostMatrix {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ dist (p i) (p j)

/-- Definitional expansion of `euclideanCostMatrix`. -/
theorem euclideanCostMatrix_def {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) :
    euclideanCostMatrix p = Matrix.of fun i j ↦ dist (p i) (p j) := rfl

/-- Entry evaluation of `euclideanCostMatrix`. -/
@[simp, grind =]
theorem euclideanCostMatrix_apply {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    euclideanCostMatrix p i j = dist (p i) (p j) := rfl

/-- Every planar Euclidean distance matrix is symmetric and non-negative. -/
theorem isSymmetricNonnegCost_euclideanCostMatrix {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) :
    IsSymmetricNonnegCost (euclideanCostMatrix p) :=
  ⟨fun i j ↦ by rw [euclideanCostMatrix_apply]; exact dist_nonneg,
   fun i j ↦ by simp only [euclideanCostMatrix_apply]; exact dist_comm (p i) (p j)⟩

/-- Every planar Euclidean distance matrix satisfies the triangle inequality. -/
theorem satisfiesTriangleInequality_euclideanCostMatrix {V : Type*}
    (p : V → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesTriangleInequality (euclideanCostMatrix p) :=
  fun i j k ↦ by simp only [euclideanCostMatrix_apply]; exact dist_triangle (p i) (p k) (p j)

end GraphAndCosts

section IlpFormulation

/-- When `x` vanishes outside candidate arcs of `D`, `tourCost c x` equals the sum of
`c i j * x i j` restricted to candidate arcs `(i, j)` of `D`. -/
theorem tourCost_eq_sum_arcs {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (c : Matrix V V ℝ) {x : Matrix V V ℝ} (hsupp : ∀ i j : V, ¬ D.Adj i j → x i j = 0) :
    tourCost c x =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2), c p.1 p.2 * x p.1 p.2 := by
  rw [tourCost_def, ← Finset.sum_product', Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hadj
  · rfl
  · simp [hsupp p.1 p.2 hadj]

/-- Feasibility predicate for the Dantzig–Fulkerson–Johnson (DFJ) integer linear programming
formulation of the Traveling Salesman Problem restricted to candidate arcs of a digraph `D`:
1. `support`: `x i j = 0` whenever `¬ D.Adj i j`;
2. `binary`: `x i j ∈ {0, 1}` on every candidate arc `D.Adj i j`;
3. `inDegree_one`: `∑ i : V, x i j = 1` for every vertex `j : V`;
4. `outDegree_one`: `∑ i : V, x j i = 1` for every vertex `j : V`;
5. `subtour_elim`: `∑ i ∈ S, ∑ j ∈ S, x i j ≤ S.card - 1` for every proper subset `S ⊂ V`
   with `2 ≤ S.card`. -/
structure IsDfjFeasible {V : Type*} [Fintype V] (D : Digraph V) (x : Matrix V V ℝ) : Prop where
  /-- Decision variables vanish outside candidate arcs of `D`. -/
  support : ∀ i j : V, ¬ D.Adj i j → x i j = 0
  /-- Binary domain constraint `x i j ∈ {0, 1}` on candidate arcs. -/
  binary : ∀ i j : V, D.Adj i j → x i j = 0 ∨ x i j = 1
  /-- In-degree constraint: each city has incoming flow `1`. -/
  inDegree_one : ∀ j : V, ∑ i : V, x i j = 1
  /-- Out-degree constraint: each city has outgoing flow `1`. -/
  outDegree_one : ∀ j : V, ∑ i : V, x j i = 1
  /-- Subtour elimination constraints for proper subsets `S ⊂ V` with `2 ≤ S.card`. -/
  subtour_elim : ∀ S : Finset V, S ≠ Finset.univ → 2 ≤ S.card →
    ∑ i ∈ S, ∑ j ∈ S, x i j ≤ (S.card : ℝ) - 1

/-- In-degree constraint restricted to incoming candidate arcs of `D`. -/
theorem IsDfjFeasible.sum_inArcs_eq_one {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] {x : Matrix V V ℝ} (hx : IsDfjFeasible D x) (j : V) :
    ∑ i ∈ Finset.univ.filter (fun i : V ↦ D.Adj i j), x i j = 1 := by
  rw [Finset.sum_filter, ← hx.inDegree_one j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hadj
  · rfl
  · exact (hx.support i j hadj).symm

/-- Out-degree constraint restricted to outgoing candidate arcs of `D`. -/
theorem IsDfjFeasible.sum_outArcs_eq_one {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] {x : Matrix V V ℝ} (hx : IsDfjFeasible D x) (j : V) :
    ∑ i ∈ Finset.univ.filter (fun i : V ↦ D.Adj j i), x j i = 1 := by
  rw [Finset.sum_filter, ← hx.outDegree_one j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hadj
  · rfl
  · exact (hx.support j i hadj).symm

/-- Any DFJ feasible solution on a subgraph `D₁ ≤ D₂` remains DFJ feasible on `D₂`. -/
theorem IsDfjFeasible.mono {V : Type*} [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {x : Matrix V V ℝ} (hx : IsDfjFeasible D₁ x) : IsDfjFeasible D₂ x where
  support i j hnot := hx.support i j fun h1 ↦ hnot (hle h1)
  binary i j h2 := by
    by_cases h1 : D₁.Adj i j
    · exact hx.binary i j h1
    · exact Or.inl (hx.support i j h1)
  inDegree_one := hx.inDegree_one
  outDegree_one := hx.outDegree_one
  subtour_elim := hx.subtour_elim

/-- Every DFJ feasible variable `x i j` takes values in `{0, 1}`. -/
theorem IsDfjFeasible.zero_or_one {V : Type*} [Fintype V] {D : Digraph V} {x : Matrix V V ℝ}
    (hx : IsDfjFeasible D x) (i j : V) : x i j = 0 ∨ x i j = 1 := by
  by_cases hadj : D.Adj i j
  · exact hx.binary i j hadj
  · exact Or.inl (hx.support i j hadj)

/-- Every DFJ feasible matrix on a loopless digraph has zero diagonal. -/
theorem IsDfjFeasible.hasZeroDiagonal {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {x : Matrix V V ℝ} (hx : IsDfjFeasible D x) :
    HasZeroDiagonal x :=
  fun i ↦ hx.support i i (hloop.not_adj_self i)

/-- Every DFJ feasible matrix satisfies the canonical degree constraints `SatisfiesDegree`. -/
theorem IsDfjFeasible.satisfiesDegree {V : Type*} [Fintype V] {D : Digraph V}
    {x : Matrix V V ℝ} (hx : IsDfjFeasible D x) :
    SatisfiesDegree x :=
  ⟨hx.inDegree_one, hx.outDegree_one⟩

/-- Equivalence between arc-restricted DFJ feasibility on a loopless digraph `D` and the
canonical cutset TSP ILP feasibility predicate `IsTourILPFeasible` coupled with arc support. -/
theorem isDfjFeasible_iff_isTourILPFeasible_and_support {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) {x : Matrix V V ℝ} :
    IsDfjFeasible D x ↔ IsTourILPFeasible x ∧ ∀ i j : V, ¬ D.Adj i j → x i j = 0 := by
  constructor
  · intro hx
    refine ⟨?_, hx.support⟩
    rw [isTourILPFeasible_iff_of_outCutset]
    refine ⟨hx.satisfiesDegree, ?_, hx.hasZeroDiagonal hloop, fun i j ↦ hx.zero_or_one i j⟩
    rw [satisfiesOutCutset_iff]
    intro S hSne hSne_univ
    have hsplit :
        (∑ i ∈ S, ∑ j ∈ S, x i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) = (S.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ i ∈ S, (∑ j ∈ S, x i j) + (∑ j ∈ Sᶜ, x i j) = 1 := fun i _ ↦ by
        rw [Finset.sum_add_sum_compl, hx.outDegree_one i]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hcard : 2 ≤ S.card
    · have hsub := hx.subtour_elim S hSne_univ hcard
      linarith
    · have hcard1 : S.card = 1 := by
        have hpos := Finset.card_pos.mpr hSne
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hdiag : x v v = 0 := hx.hasZeroDiagonal hloop v
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at hsplit ⊢
      linarith
  · rintro ⟨hx, hsupp⟩
    rw [isTourILPFeasible_iff_of_outCutset] at hx
    rcases hx with ⟨hdeg, hout, _, hbin⟩
    refine ⟨hsupp, fun i j _ ↦ hbin i j, hdeg.1, hdeg.2, ?_⟩
    intro S hSne_univ hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcut : 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j := hout S hSne hSne_univ
    have hsplit :
        (∑ i ∈ S, ∑ j ∈ S, x i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) = (S.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ i ∈ S, (∑ j ∈ S, x i j) + (∑ j ∈ Sᶜ, x i j) = 1 := fun i _ ↦ by
        rw [Finset.sum_add_sum_compl, hdeg.2 i]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith

/-- On the complete loopless directed graph `(⊤ : SimpleGraph V).toDigraph`, DFJ feasibility
coincides exactly with `IsTourILPFeasible`. -/
theorem isDfjFeasible_toDigraph_top_iff_isTourILPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {x : Matrix V V ℝ} :
    IsDfjFeasible (⊤ : SimpleGraph V).toDigraph x ↔ IsTourILPFeasible x := by
  have hloop : (⊤ : SimpleGraph V).toDigraph.IsLoopless := by
    intro v hv
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj] at hv
    exact hv rfl
  rw [isDfjFeasible_iff_isTourILPFeasible_and_support hloop]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i j hnot ↦ ?_⟩⟩
  rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, not_not] at hnot
  subst hnot
  exact (isTourILPFeasible_iff.mp h).2.2.2.1 i

/-- If `σ : Perm V` is a single cycle visiting every vertex (`σ.IsCycle` and `∀ v, σ v ≠ v`)
whose arcs all lie in `D`, then `permToMatrix σ` is feasible for the DFJ ILP on `D`. -/
theorem isDfjFeasible_permToMatrix {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {σ : Perm V} (hσ : σ.IsCycle) (hnofix : ∀ v : V, σ v ≠ v) (hadj : ∀ i : V, D.Adj i (σ i)) :
    IsDfjFeasible D (permToMatrix σ : Matrix V V ℝ) where
  support i j hnot := by
    rw [permToMatrix_apply]
    refine ite_eq_right fun heq ↦ False.elim (hnot ?_)
    simpa [heq] using hadj i
  binary i j _ := isBinaryMatrix_permToMatrix σ i j
  inDegree_one := (satisfiesDegree_permToMatrix σ).1
  outDegree_one := (satisfiesDegree_permToMatrix σ).2
  subtour_elim S hS_ne hS_card := by
    have hinner :
        ∀ i ∈ S, ∑ j ∈ S, (permToMatrix σ : Matrix V V ℝ) i j =
          if σ i ∈ S then (1 : ℝ) else 0 := by
      intro i _
      simp [permToMatrix_apply]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S.filter (fun i ↦ σ i ∈ S) ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
      have hinv : ∀ i ∈ S, σ i ∈ S := fun i hi ↦ by
        have hi' : i ∈ S.filter (fun i ↦ σ i ∈ S) := by
          rw [heq]
          exact hi
        exact (Finset.mem_filter.mp hi').2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hS_ne (Finset.Subset.antisymm (Finset.subset_univ S)
          (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      have hw_not_S : w ∉ S := (Finset.mem_sdiff.mp hw).2
      have hsame : σ.SameCycle u w := hσ.sameCycle (hnofix u) (hnofix w)
      obtain ⟨k, rfl⟩ := hsame
      have hpow_mem : ∀ m : ℕ, (σ ^ m) u ∈ S := by
        intro m
        induction m with
        | zero => simpa using hu
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply]
          exact hinv _ ih
      have hzpow : ∀ z : ℤ, (σ ^ z) u ∈ S := by
        intro z
        have hord_pos : 0 < orderOf σ := orderOf_pos σ
        have hm_nonneg : 0 ≤ z % (orderOf σ : ℤ) := Int.emod_nonneg z (by omega)
        have hpow_eq : (σ ^ z) u = (σ ^ (z % (orderOf σ : ℤ)).toNat) u := by
          calc (σ ^ z) u = (σ ^ (z % (orderOf σ : ℤ))) u := by
                rw [zpow_eq_zpow_emod (n := orderOf σ)]
                rw [zpow_natCast, pow_orderOf_eq_one]
            _ = (σ ^ (z % (orderOf σ : ℤ)).toNat) u := by
                rw [← zpow_natCast, Int.toNat_of_nonneg hm_nonneg]
        rw [hpow_eq]
        exact hpow_mem _
      exact hw_not_S (hzpow k)
    have hcard_lt : (S.filter (fun i ↦ σ i ∈ S)).card < S.card := Finset.card_lt_card hsub
    have h1 : ((S.filter (fun i ↦ σ i ∈ S)).card + 1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hcard_lt
    linarith

/-- On `3 ≤ Fintype.card V` vertices and any loopless digraph `D`, every DFJ feasible matrix `x`
arises from a cyclic permutation `σ : Perm V` (`σ.IsCycle` with `∀ v, σ v ≠ v`) whose arcs all
lie in `D`. -/
theorem exists_isCycle_of_isDfjFeasible {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (hcard : 3 ≤ Fintype.card V) {x : Matrix V V ℝ}
    (hx : IsDfjFeasible D x) :
    ∃ σ : Perm V,
      σ.IsCycle ∧ (∀ v : V, σ v ≠ v) ∧ (∀ i : V, D.Adj i (σ i)) ∧ x = permToMatrix σ := by
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨htour, hsupp⟩ := (isDfjFeasible_iff_isTourILPFeasible_and_support hloop).mp hx
  obtain ⟨σ, ⟨_, hx_eq⟩, _⟩ := existsUnique_perm_of_isTourILPFeasible htour
  have hadj : ∀ i : V, D.Adj i (σ i) := by
    intro i
    by_contra hnot
    have h0 := hsupp i (σ i) hnot
    have h1 : x i (σ i) = 1 := by rw [hx_eq, permToMatrix_apply]; simp
    linarith
  have hno_fix : ∀ i : V, σ i ≠ i := by
    intro i heq
    have hi := hadj i
    rw [heq] at hi
    exact hloop.not_adj_self i hi
  have htrans : ∀ u v : V, σ.SameCycle u v := by
    intro u v
    by_contra hnot_same
    let S : Finset V := Finset.univ.filter fun w ↦ σ.SameCycle u w
    have hu_S : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Perm.SameCycle.refl σ u⟩
    have hv_not_S : v ∉ S := fun hv ↦ hnot_same (Finset.mem_filter.mp hv).2
    have hS_ne : S ≠ Finset.univ := fun heq ↦ hv_not_S (heq ▸ Finset.mem_univ v)
    have hσu_S : σ u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp⟩⟩
    have hS_card : 2 ≤ S.card :=
      Finset.one_lt_card.mpr ⟨u, hu_S, σ u, hσu_S, (hno_fix u).symm⟩
    have hS_inv : ∀ i ∈ S, σ i ∈ S := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2.trans ⟨1, by simp⟩⟩
    have hsum_S : ∑ i ∈ S, ∑ j ∈ S, x i j = (S.card : ℝ) := by
      rw [hx_eq]
      have hinner : ∀ i ∈ S, ∑ j ∈ S, (permToMatrix σ : Matrix V V ℝ) i j = 1 := fun i hi ↦ by
        simp [permToMatrix_apply, hS_inv i hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub := hx.subtour_elim S hS_ne hS_card
    linarith
  obtain ⟨u₀⟩ := hnonempty
  have hcyc : σ.IsCycle := ⟨u₀, hno_fix u₀, fun w _ ↦ htrans u₀ w⟩
  exact ⟨σ, hcyc, hno_fix, hadj, hx_eq⟩

/-- For `3 ≤ Fintype.card V` and any symmetric loopless digraph `D`, the DFJ TSP ILP on `D` admits
a feasible solution if and only if the undirected graph `D.toSimpleGraphStrict` is Hamiltonian. -/
theorem isDfjFeasible_nonempty_iff_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) (hsym : D.IsSymmetric) (hcard : 3 ≤ Fintype.card V) :
    (∃ x : Matrix V V ℝ, IsDfjFeasible D x) ↔ D.toSimpleGraphStrict.IsHamiltonian := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hcyc, _, hadj, _⟩ := exists_isCycle_of_isDfjFeasible hloop hcard hx
    refine SimpleGraph.IsHamiltonian.of_perm hcyc (fun v ↦ ?_) hcard
    refine ⟨fun heq ↦ ?_, hadj v, hsym (hadj v)⟩
    have hadj_v : D.Adj (σ v) (σ v) := by
      conv_lhs => rw [← heq]
      exact hadj v
    exact hloop.not_adj_self (σ v) hadj_v
  · intro hH
    obtain ⟨a, c, hc⟩ := hH (by omega)
    rcases hn : Fintype.card V with _ | _ | m
    · omega
    · omega
    · have hlen_supp : c.tail.support.length = m + 2 :=
        hc.isHamiltonian_tail.length_support.trans hn
      let e : Fin (m + 2) ≃ V :=
        (finCongr hlen_supp).symm.trans hc.isHamiltonian_tail.getVertEquiv
      let σ₀ : Perm (Fin (m + 2)) := finRotate (m + 2)
      let σ : Perm V := e.symm.trans (σ₀.trans e)
      have hσ_cyc : σ.IsCycle := by
        obtain ⟨x₀, hx₀_ne, hx₀_cyc⟩ := isCycle_finRotate (n := m)
        refine ⟨e x₀, ?_, fun y hy ↦ ?_⟩
        · intro h
          have h0 : σ₀ x₀ = x₀ := by
            have := congrArg e.symm h
            simpa [σ] using this
          exact hx₀_ne h0
        · have hy' : σ₀ (e.symm y) ≠ e.symm y := fun h ↦ hy (by
            have := congrArg e h
            simpa [σ] using this)
          obtain ⟨k, hk⟩ := hx₀_cyc hy'
          refine ⟨k, ?_⟩
          have hpos_pow : ∀ n : ℕ, (σ ^ n) (e x₀) = e ((σ₀ ^ n) x₀) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
              simp [σ]
          have hneg_pow : ∀ n : ℕ, (σ ^ (-(n : ℤ))) (e x₀) = e ((σ₀ ^ (-(n : ℤ))) x₀) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Nat.cast_succ, neg_add, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one,
                Perm.mul_apply, ih, zpow_add, zpow_neg_one, Perm.mul_apply]
              simp [σ, Perm.inv_def]
          have hconj : ∀ z : ℤ, (σ ^ z) (e x₀) = e ((σ₀ ^ z) x₀) := by
            intro z
            cases z with
            | ofNat n => exact hpos_pow n
            | negSucc n =>
              have hneg1 : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
              rw [hneg1]
              exact hneg_pow (n + 1)
          rw [hconj k, hk, Equiv.apply_symm_apply]
      have h1_val : (1 : Fin (m + 2)).1 = 1 := by simp
      have hσ_nofix : ∀ v : V, σ v ≠ v := by
        intro v heq
        have h0 : σ₀ (e.symm v) = e.symm v := by
          have := congrArg e.symm heq
          simpa [σ] using this
        have h1 : (finRotate (m + 2) (e.symm v)).1 = (e.symm v).1 := congrArg Fin.val h0
        have hlt := (e.symm v).2
        by_cases hlast : (e.symm v).1 + 1 < m + 2
        · rw [finRotate_apply, Fin.val_add, h1_val, Nat.mod_eq_of_lt hlast] at h1
          omega
        · have hlast_eq : e.symm v = Fin.last (m + 1) := Fin.ext (by
            rw [Fin.val_last]; omega)
          rw [hlast_eq, finRotate_last] at h1
          simp at h1
      have hc_not_nil : ¬ c.Nil := hc.isCycle.not_nil
      have hget_tail : ∀ k : ℕ, c.tail.getVert k = c.getVert (k + 1) := by
        intro k
        rcases c with _ | ⟨u, p⟩
        · exact (hc_not_nil SimpleGraph.Walk.Nil.nil).elim
        · simp
      have hadj_walk : ∀ i : Fin (m + 2), D.toSimpleGraphStrict.Adj (e i) (e (σ₀ i)) := by
        intro i
        have he_apply : ∀ k : Fin (m + 2), e k = c.getVert (k.1 + 1) := fun k ↦ by
          simp only [e, Equiv.trans_apply, SimpleGraph.Walk.IsHamiltonian.getVertEquiv_apply,
            Function.comp_apply, finCongr_symm, finCongr_apply, Fin.val_cast, hget_tail]
        rw [he_apply i, he_apply (σ₀ i)]
        by_cases hlast : i.1 + 1 < m + 2
        · have hσ₀_val : (σ₀ i).1 = i.1 + 1 := by
            rw [finRotate_apply, Fin.val_add, h1_val, Nat.mod_eq_of_lt hlast]
          rw [hσ₀_val]
          exact c.adj_getVert_succ (by rw [hc.length_eq, hn]; omega)
        · have hi_eq : i.1 = m + 1 := by omega
          have hσ₀_zero : σ₀ i = 0 := by
            calc σ₀ i = σ₀ (Fin.last (m + 1)) := by
                  congr 1
                  exact Fin.ext (by rw [Fin.val_last]; omega)
              _ = 0 := finRotate_last
          rw [hσ₀_zero]
          simp only [Fin.val_zero, zero_add]
          rw [hi_eq]
          have h_end : c.getVert (m + 2) = a := by
            rw [← hn, ← hc.length_eq, SimpleGraph.Walk.getVert_length]
          have h_one : c.getVert 1 = c.snd := by
            rcases c with _ | ⟨u, p⟩
            · exact (hc_not_nil SimpleGraph.Walk.Nil.nil).elim
            · simp
          rw [h_end, h_one]
          exact c.adj_snd hc_not_nil
      refine ⟨permToMatrix σ, isDfjFeasible_permToMatrix hσ_cyc hσ_nofix fun v ↦ ?_⟩
      have hadj_v := hadj_walk (e.symm v)
      simpa [σ] using hadj_v.2.1

/-- Optimality predicate for the DFJ TSP ILP on a candidate digraph `D` and cost matrix `c`:
`x` is feasible on `D` and achieves minimum `tourCost c x` among all feasible solutions on `D`. -/
def IsDfjOptimal {V : Type*} [Fintype V] (D : Digraph V) (c x : Matrix V V ℝ) : Prop :=
  IsDfjFeasible D x ∧ ∀ y : Matrix V V ℝ, IsDfjFeasible D y → tourCost c x ≤ tourCost c y

/-- Definitional expansion of `IsDfjOptimal`. -/
theorem isDfjOptimal_def {V : Type*} [Fintype V] (D : Digraph V) (c x : Matrix V V ℝ) :
    IsDfjOptimal D c x =
      (IsDfjFeasible D x ∧
        ∀ y : Matrix V V ℝ, IsDfjFeasible D y → tourCost c x ≤ tourCost c y) := rfl

/-- Characterization of `IsDfjOptimal`. -/
@[simp, grind =]
theorem isDfjOptimal_iff {V : Type*} [Fintype V] {D : Digraph V} {c x : Matrix V V ℝ} :
    IsDfjOptimal D c x ↔
      IsDfjFeasible D x ∧ ∀ y : Matrix V V ℝ, IsDfjFeasible D y → tourCost c x ≤ tourCost c y :=
  Iff.rfl

/-- On the complete loopless directed graph `(⊤ : SimpleGraph V).toDigraph`, DFJ optimality
coincides with minimizing `tourCost c` over `IsTourILPFeasible`. -/
theorem isDfjOptimal_toDigraph_top_iff {V : Type*} [Fintype V] [DecidableEq V]
    {c x : Matrix V V ℝ} :
    IsDfjOptimal (⊤ : SimpleGraph V).toDigraph c x ↔
      IsTourILPFeasible x ∧
        ∀ y : Matrix V V ℝ, IsTourILPFeasible y → tourCost c x ≤ tourCost c y := by
  simp only [isDfjOptimal_iff, isDfjFeasible_toDigraph_top_iff_isTourILPFeasible]

/-- Restricting to a subgraph `D₁ ≤ D₂` can never yield a tour strictly cheaper than an optimal
tour on `D₂`. -/
theorem tourCost_le_of_isDfjOptimal_mono {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hle : D₁ ≤ D₂) {c x₁ x₂ : Matrix V V ℝ} (hopt : IsDfjOptimal D₂ c x₂)
    (hfeas : IsDfjFeasible D₁ x₁) :
    tourCost c x₂ ≤ tourCost c x₁ :=
  hopt.2 x₁ (hfeas.mono hle)

/-- Every finite symmetric loopless digraph `D` with `3 ≤ Fintype.card V` whose underlying
undirected graph `D.toSimpleGraphStrict` is Hamiltonian admits an optimal DFJ TSP solution. -/
theorem exists_isDfjOptimal_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) (hsym : D.IsSymmetric) (hcard : 3 ≤ Fintype.card V)
    (hH : D.toSimpleGraphStrict.IsHamiltonian) (c : Matrix V V ℝ) :
    ∃ x : Matrix V V ℝ, IsDfjOptimal D c x := by
  classical
  let tours : Finset (Perm V) :=
    Finset.univ.filter fun σ : Perm V ↦ IsDfjFeasible D (permToMatrix σ : Matrix V V ℝ)
  have htours_ne : tours.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (isDfjFeasible_nonempty_iff_isHamiltonian hloop hsym hcard).mpr hH
    obtain ⟨σ₀, _, _, _, hx₀_eq⟩ := exists_isCycle_of_isDfjFeasible hloop hcard hx₀
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hx₀_eq ▸ hx₀⟩⟩
  obtain ⟨σ, hσ_mem, hσ_min⟩ :=
    Finset.exists_min_image tours (fun τ : Perm V ↦ tourCost c (permToMatrix τ)) htours_ne
  refine ⟨permToMatrix σ, (Finset.mem_filter.mp hσ_mem).2, fun y hy ↦ ?_⟩
  obtain ⟨τ, _, _, _, hy_eq⟩ := exists_isCycle_of_isDfjFeasible hloop hcard hy
  rw [hy_eq]
  exact hσ_min τ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hy_eq ▸ hy⟩)

end IlpFormulation

end Papers.arxiv_2603_23290
