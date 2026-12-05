module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Cycles and Offline Optimal Tours

This module defines weighted cycles on `n ≥ 3` vertices using `SimpleGraph.cycleGraph`, together
with the offline optimal exploration cost `WeightedCycle.opt` defined as the infimum of
`SimpleGraph.walkLength` over all spanning closed walks from the starting vertex.

## Main definitions

* `Papers.arxiv_2607_11203.WeightedCycle`: a cycle graph on `n ≥ 3` vertices with a starting
  vertex and non-negative edge weights.
* `Papers.arxiv_2607_11203.WeightedCycle.IsSpanningClosedWalk`: predicate for a closed walk
  visiting every vertex of the cycle.
* `Papers.arxiv_2607_11203.WeightedCycle.opt`: the offline optimum tour cost.
* `Papers.arxiv_2607_11203.WeightedCycle.IsHeavyEdge` and
  `Papers.arxiv_2607_11203.WeightedCycle.HasHeavyEdge`: heavy edge notions from Section 3.1 of
  `arXiv:2607.11203`.
* `Papers.arxiv_2607_11203.WeightedCycle.IsNontrivial`: nontrivial cycle with starting vertex
  (Section 3.1 of `arXiv:2607.11203`).

## Main results

* `Papers.arxiv_2607_11203.WeightedCycle.opt_eq_min`: characterizes the offline optimum on a
  cycle as `min (∑ e, w(e)) (2 * (∑ e, w(e) - max_e w(e)))` (Section 3.1 of `arXiv:2607.11203`).
* `Papers.arxiv_2607_11203.WeightedCycle.opt_independent_of_start`: `opt` does not depend on the
  starting vertex.
-/

public section

namespace Papers.arxiv_2607_11203

/-- A weighted cycle on `n ≥ 3` vertices (`SimpleGraph.cycleGraph n`) with a designated starting
vertex and non-negative edge weights. -/
@[ext]
structure WeightedCycle where
  /-- Number of vertices of the cycle. -/
  numVertices : ℕ
  /-- Every simple cycle has at least three vertices. -/
  three_le : 3 ≤ numVertices
  /-- Designated starting vertex for online graph exploration. -/
  start : Fin numVertices
  /-- Edge weight function on pairs of vertices. -/
  weight : Sym2 (Fin numVertices) → ℝ
  /-- Non-negativity of edge weights on all edges of the cycle. -/
  weight_nonneg : ∀ ⦃u v : Fin numVertices⦄,
    (SimpleGraph.cycleGraph numVertices).Adj u v → 0 ≤ weight s(u, v)

namespace WeightedCycle

/-- Every weighted cycle has a nonzero number of vertices. -/
instance instNeZeroNumVertices (Γ : WeightedCycle) : NeZero Γ.numVertices :=
  ⟨by have := Γ.three_le; omega⟩

/-- The underlying `SimpleGraph` of a weighted cycle. -/
abbrev graph (Γ : WeightedCycle) : SimpleGraph (Fin Γ.numVertices) :=
  SimpleGraph.cycleGraph Γ.numVertices

private theorem fin_ofNat_zero {n : ℕ} [NeZero n] : Fin.ofNat n 0 = 0 := rfl

private theorem fin_ofNat_succ {n : ℕ} [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  change (k + 1) % n = (k % n + 1 % n) % n
  rw [Nat.add_mod]

private theorem fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  apply Fin.ext
  change (a + b) % n = (a % n + b % n) % n
  rw [Nat.add_mod]

private theorem fin_ofNat_self {n : ℕ} [NeZero n] : Fin.ofNat n n = 0 := by
  apply Fin.ext
  change n % n = 0 % n
  simp

private theorem fin_ofNat_val {n : ℕ} [NeZero n] (i : Fin n) :
    Fin.ofNat n i.val = i := by
  apply Fin.ext
  change i.val % n = i.val
  exact Nat.mod_eq_of_lt i.isLt

private theorem fin_two_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (2 : Fin n) ≠ 0 := by
  intro h
  have hv : (2 : Fin n).val = 0 := congrArg Fin.val h
  have h2 : (2 : Fin n).val = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- In a cycle on `n ≥ 3` vertices, `v` is adjacent to `v + 1`. -/
theorem adj_add_one (Γ : WeightedCycle) (v : Fin Γ.numVertices) :
    Γ.graph.Adj v (v + 1) := by
  have h2 : 2 ≤ Γ.numVertices := by have := Γ.three_le; omega
  obtain ⟨m, hm⟩ : ∃ m, Γ.numVertices = m + 2 := ⟨Γ.numVertices - 2, by omega⟩
  cases Γ with
  | mk n h3 s w hw =>
    dsimp only [graph] at *
    subst hm
    rw [SimpleGraph.cycleGraph_adj]
    right
    simp

/-- In a cycle on `n ≥ 3` vertices, `v` is adjacent to `v - 1`. -/
theorem adj_sub_one (Γ : WeightedCycle) (v : Fin Γ.numVertices) :
    Γ.graph.Adj v (v - 1) := by
  have h := Γ.adj_add_one (v - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Characterization of adjacency in a weighted cycle. -/
theorem adj_iff (Γ : WeightedCycle) {u v : Fin Γ.numVertices} :
    Γ.graph.Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  have h2 : 2 ≤ Γ.numVertices := by have := Γ.three_le; omega
  obtain ⟨m, hm⟩ : ∃ m, Γ.numVertices = m + 2 := ⟨Γ.numVertices - 2, by omega⟩
  cases Γ with
  | mk n h3 s w hw =>
    dsimp only [graph] at *
    subst hm
    rw [SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · right; exact (eq_add_of_sub_eq h).trans (add_comm _ _)
      · left; exact (eq_add_of_sub_eq h).trans (add_comm _ _)
    · rintro (rfl | rfl)
      · right; simp
      · left; simp

/-- The `i`-th edge of the cycle starting from `Γ.start` in the `+1` direction. -/
def cycleEdge (Γ : WeightedCycle) (i : Fin Γ.numVertices) : Sym2 (Fin Γ.numVertices) :=
  s(Γ.start + i, Γ.start + i + 1)

/-- Explicit formula for `cycleEdge`. -/
theorem cycleEdge_eq (Γ : WeightedCycle) (i : Fin Γ.numVertices) :
    Γ.cycleEdge i = s(Γ.start + i, Γ.start + i + 1) := by rfl

/-- The weight of the `i`-th edge of the cycle starting from `Γ.start` in the `+1` direction. -/
def edgeWeight (Γ : WeightedCycle) (i : Fin Γ.numVertices) : ℝ :=
  Γ.weight (Γ.cycleEdge i)

/-- Explicit formula for `edgeWeight`. -/
theorem edgeWeight_eq (Γ : WeightedCycle) (i : Fin Γ.numVertices) :
    Γ.edgeWeight i = Γ.weight (Γ.cycleEdge i) := by rfl

/-- Every cycle edge weight is non-negative. -/
theorem edgeWeight_nonneg (Γ : WeightedCycle) (i : Fin Γ.numVertices) :
    0 ≤ Γ.edgeWeight i :=
  Γ.weight_nonneg (Γ.adj_add_one (Γ.start + i))

/-- The map `i ↦ Γ.cycleEdge i` is injective on `Fin Γ.numVertices`. -/
theorem cycleEdge_injective (Γ : WeightedCycle) : Function.Injective Γ.cycleEdge := by
  intro i j hij
  dsimp only [cycleEdge] at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact add_left_cancel h1
  · exfalso
    have hsum : (Γ.start + j) + (1 + 1) = Γ.start + j := by
      calc (Γ.start + j) + (1 + 1) = (Γ.start + j + 1) + 1 := by abel
        _ = (Γ.start + i) + 1 := by rw [← h1]
        _ = Γ.start + j := h2
    have h2eq : (1 : Fin Γ.numVertices) + 1 = 2 := by
      apply Fin.ext
      change (1 % Γ.numVertices + 1 % Γ.numVertices) % Γ.numVertices = 2 % Γ.numVertices
      have h3 := Γ.three_le
      simp [Nat.mod_eq_of_lt (by omega : 1 < Γ.numVertices),
        Nat.mod_eq_of_lt (by omega : 2 < Γ.numVertices)]
    rw [h2eq] at hsum
    have h2zero : (2 : Fin Γ.numVertices) = 0 :=
      add_left_cancel (hsum.trans (add_zero _).symm)
    exact fin_two_ne_zero Γ.three_le h2zero

/-- Every edge of `Γ.graph` is uniquely of the form `Γ.cycleEdge i`. -/
theorem existsUnique_cycleEdge_of_adj (Γ : WeightedCycle) {u v : Fin Γ.numVertices}
    (h : Γ.graph.Adj u v) : ∃! i : Fin Γ.numVertices, Γ.cycleEdge i = s(u, v) := by
  rw [Γ.adj_iff] at h
  rcases h with rfl | rfl
  · refine ⟨u - Γ.start, ?_, fun j hj ↦ Γ.cycleEdge_injective (hj.trans ?_)⟩
    · simp [cycleEdge]
    · simp [cycleEdge]
  · refine ⟨v - Γ.start, ?_, fun j hj ↦ Γ.cycleEdge_injective (hj.trans ?_)⟩
    · simp [cycleEdge, Sym2.eq_swap]
    · simp [cycleEdge, Sym2.eq_swap]

/-- Sum of all edge weights of the cycle. -/
def totalWeight (Γ : WeightedCycle) : ℝ :=
  ∑ i : Fin Γ.numVertices, Γ.edgeWeight i

/-- Total weight of a weighted cycle is non-negative. -/
theorem totalWeight_nonneg (Γ : WeightedCycle) : 0 ≤ Γ.totalWeight :=
  Finset.sum_nonneg fun i _ ↦ Γ.edgeWeight_nonneg i

/-- Maximum edge weight in the cycle. -/
noncomputable def maxEdgeWeight (Γ : WeightedCycle) : ℝ :=
  (Finset.univ.image Γ.edgeWeight).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Every edge weight is bounded above by `Γ.maxEdgeWeight`. -/
theorem edgeWeight_le_maxEdgeWeight (Γ : WeightedCycle) (i : Fin Γ.numVertices) :
    Γ.edgeWeight i ≤ Γ.maxEdgeWeight :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- `Γ.maxEdgeWeight ≤ c` if and only if every edge weight is at most `c`. -/
theorem maxEdgeWeight_le_iff (Γ : WeightedCycle) {c : ℝ} :
    Γ.maxEdgeWeight ≤ c ↔ ∀ i : Fin Γ.numVertices, Γ.edgeWeight i ≤ c := by
  unfold maxEdgeWeight
  rw [Finset.max'_le_iff]
  constructor
  · intro h i
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro h y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact h i

/-- There exists an edge attaining `Γ.maxEdgeWeight`. -/
theorem exists_edgeWeight_eq_maxEdgeWeight (Γ : WeightedCycle) :
    ∃ i : Fin Γ.numVertices, Γ.edgeWeight i = Γ.maxEdgeWeight := by
  have hmem := Finset.max'_mem (Finset.univ.image Γ.edgeWeight)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

/-- `maxEdgeWeight` is non-negative. -/
theorem maxEdgeWeight_nonneg (Γ : WeightedCycle) : 0 ≤ Γ.maxEdgeWeight := by
  obtain ⟨i, hi⟩ := Γ.exists_edgeWeight_eq_maxEdgeWeight
  exact hi ▸ Γ.edgeWeight_nonneg i

/-- `maxEdgeWeight` is at most `totalWeight`. -/
theorem maxEdgeWeight_le_totalWeight (Γ : WeightedCycle) :
    Γ.maxEdgeWeight ≤ Γ.totalWeight := by
  obtain ⟨i, hi⟩ := Γ.exists_edgeWeight_eq_maxEdgeWeight
  rw [← hi, totalWeight]
  exact Finset.single_le_sum (fun j _ ↦ Γ.edgeWeight_nonneg j) (Finset.mem_univ i)

/-- Edge `i` is a *heavy edge* if its weight strictly exceeds the sum of all other edge weights. -/
def IsHeavyEdge (Γ : WeightedCycle) (i : Fin Γ.numVertices) : Prop :=
  Γ.totalWeight - Γ.edgeWeight i < Γ.edgeWeight i

/-- Predicate stating that `Γ` has a heavy edge. -/
def HasHeavyEdge (Γ : WeightedCycle) : Prop :=
  ∃ i : Fin Γ.numVertices, Γ.IsHeavyEdge i

/-- Equivalent characterization of `IsHeavyEdge` via the sum over all other edges. -/
theorem isHeavyEdge_iff_sum_erase (Γ : WeightedCycle) (i : Fin Γ.numVertices) :
    Γ.IsHeavyEdge i ↔ ∑ j ∈ Finset.univ.erase i, Γ.edgeWeight j < Γ.edgeWeight i := by
  unfold IsHeavyEdge totalWeight
  have hsum := Finset.add_sum_erase Finset.univ Γ.edgeWeight (Finset.mem_univ i)
  constructor <;> intro h <;> linarith

/-- A heavy edge, if it exists, is strictly heavier than every other edge and therefore unique. -/
theorem IsHeavyEdge.edgeWeight_lt {Γ : WeightedCycle} {i j : Fin Γ.numVertices}
    (hi : Γ.IsHeavyEdge i) (hij : j ≠ i) : Γ.edgeWeight j < Γ.edgeWeight i := by
  rw [isHeavyEdge_iff_sum_erase] at hi
  have hle : Γ.edgeWeight j ≤ ∑ k ∈ Finset.univ.erase i, Γ.edgeWeight k :=
    Finset.single_le_sum (fun k _ ↦ Γ.edgeWeight_nonneg k)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  linarith

/-- A cycle has at most one heavy edge. -/
theorem IsHeavyEdge.unique {Γ : WeightedCycle} {i j : Fin Γ.numVertices}
    (hi : Γ.IsHeavyEdge i) (hj : Γ.IsHeavyEdge j) : i = j := by
  by_contra hne
  have h1 := hi.edgeWeight_lt (Ne.symm hne)
  have h2 := hj.edgeWeight_lt hne
  linarith

/-- A heavy edge necessarily attains `Γ.maxEdgeWeight`. -/
theorem IsHeavyEdge.eq_maxEdgeWeight {Γ : WeightedCycle} {i : Fin Γ.numVertices}
    (hi : Γ.IsHeavyEdge i) : Γ.edgeWeight i = Γ.maxEdgeWeight := by
  apply le_antisymm (Γ.edgeWeight_le_maxEdgeWeight i)
  obtain ⟨j, hj⟩ := Γ.exists_edgeWeight_eq_maxEdgeWeight
  rw [← hj]
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · exact le_of_lt (hi.edgeWeight_lt hji)

/-- `Γ` has a heavy edge if and only if `2 * (totalWeight - maxEdgeWeight) < totalWeight`. -/
theorem hasHeavyEdge_iff (Γ : WeightedCycle) :
    Γ.HasHeavyEdge ↔ 2 * (Γ.totalWeight - Γ.maxEdgeWeight) < Γ.totalWeight := by
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi.eq_maxEdgeWeight]
    unfold IsHeavyEdge at hi
    linarith
  · intro h
    obtain ⟨i, hi⟩ := Γ.exists_edgeWeight_eq_maxEdgeWeight
    refine ⟨i, ?_⟩
    unfold IsHeavyEdge
    linarith

/-- A weighted cycle (with starting vertex) is *nontrivial* if it has no heavy edge incident to
`Γ.start` (note `3 ≤ Γ.numVertices` holds for every `WeightedCycle`). -/
def IsNontrivial (Γ : WeightedCycle) : Prop :=
  ∀ i : Fin Γ.numVertices, Γ.IsHeavyEdge i → i.val ≠ 0 ∧ i.val ≠ Γ.numVertices - 1

/-- A closed walk from `Γ.start` to `Γ.start` is *spanning* if it visits every vertex of `Γ`. -/
def IsSpanningClosedWalk (Γ : WeightedCycle)
    (p : Γ.graph.Walk Γ.start Γ.start) : Prop :=
  ∀ v : Fin Γ.numVertices, v ∈ p.support

/-- Characterization of `IsSpanningClosedWalk`. -/
theorem isSpanningClosedWalk_iff (Γ : WeightedCycle) {p : Γ.graph.Walk Γ.start Γ.start} :
    Γ.IsSpanningClosedWalk p ↔ ∀ v : Fin Γ.numVertices, v ∈ p.support := Iff.rfl

/-- Characterization of `IsNontrivial`. -/
theorem isNontrivial_iff (Γ : WeightedCycle) :
    Γ.IsNontrivial ↔ ∀ i : Fin Γ.numVertices, Γ.IsHeavyEdge i →
      i.val ≠ 0 ∧ i.val ≠ Γ.numVertices - 1 := Iff.rfl

/-- Characterization of `IsHeavyEdge`. -/
theorem isHeavyEdge_iff (Γ : WeightedCycle) (i : Fin Γ.numVertices) :
    Γ.IsHeavyEdge i ↔ Γ.totalWeight - Γ.edgeWeight i < Γ.edgeWeight i := Iff.rfl

/-- Characterization of `HasHeavyEdge` as existence of a heavy edge. -/
theorem hasHeavyEdge_iff_exists (Γ : WeightedCycle) :
    Γ.HasHeavyEdge ↔ ∃ i : Fin Γ.numVertices, Γ.IsHeavyEdge i := Iff.rfl

/-- The offline optimum cost `opt(Γ)`: the minimum length of a closed walk in `Γ` starting and
ending at `Γ.start` that visits every vertex. -/
noncomputable def opt (Γ : WeightedCycle) : ℝ :=
  sInf { c : ℝ | ∃ p : Γ.graph.Walk Γ.start Γ.start,
    Γ.IsSpanningClosedWalk p ∧ SimpleGraph.walkLength Γ.weight p = c }

/-- Number of times a walk traverses the `i`-th cycle edge. -/
def edgeCount (Γ : WeightedCycle) {u v : Fin Γ.numVertices}
    (p : Γ.graph.Walk u v) (i : Fin Γ.numVertices) : ℕ :=
  p.edges.count (Γ.cycleEdge i)

/-- The weighted length of any walk equals the sum of edge weights weighted by traversal counts. -/
theorem walkLength_eq_sum_edgeCount (Γ : WeightedCycle) {u v : Fin Γ.numVertices}
    (p : Γ.graph.Walk u v) :
    SimpleGraph.walkLength Γ.weight p =
      ∑ i : Fin Γ.numVertices, (Γ.edgeCount p i : ℝ) * Γ.edgeWeight i := by
  induction p with
  | nil =>
    simp [edgeCount]
  | @cons a b c hab q ih =>
    rw [SimpleGraph.walkLength_cons, ih]
    obtain ⟨i₀, hi₀, huniq⟩ := Γ.existsUnique_cycleEdge_of_adj hab
    have hcount : ∀ i : Fin Γ.numVertices,
        (Γ.edgeCount (SimpleGraph.Walk.cons hab q) i : ℝ) =
          (if i = i₀ then 1 else 0) + (Γ.edgeCount q i : ℝ) := by
      intro i
      simp only [edgeCount, SimpleGraph.Walk.edges_cons, List.count_cons]
      by_cases hi : i = i₀
      · subst hi
        simp [hi₀, add_comm]
      · have hne : s(a, b) ≠ Γ.cycleEdge i := by
          intro heq
          exact hi (huniq i heq.symm)
        simp [hi, beq_eq_false_iff_ne.mpr hne]
    calc Γ.weight s(a, b) + ∑ i : Fin Γ.numVertices, (Γ.edgeCount q i : ℝ) * Γ.edgeWeight i
        = Γ.edgeWeight i₀ + ∑ i : Fin Γ.numVertices, (Γ.edgeCount q i : ℝ) * Γ.edgeWeight i := by
          rw [edgeWeight, hi₀]
      _ = ∑ i : Fin Γ.numVertices,
            ((if i = i₀ then (1 : ℝ) else 0) * Γ.edgeWeight i +
              (Γ.edgeCount q i : ℝ) * Γ.edgeWeight i) := by
          rw [Finset.sum_add_distrib]
          simp
      _ = ∑ i : Fin Γ.numVertices,
            (Γ.edgeCount (SimpleGraph.Walk.cons hab q) i : ℝ) * Γ.edgeWeight i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcount i, add_mul]

/-- Number of edges in a walk crossing a Boolean vertex cut `P`. -/
private def cutCrossings {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Bool) : ℕ :=
  match p with
  | .nil => 0
  | .cons (v := w) _ q => (if P u ≠ P w then 1 else 0) + cutCrossings q P

/-- Parity of `cutCrossings` equals whether endpoints lie on different sides of the cut. -/
private theorem cutCrossings_mod_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Bool) :
    cutCrossings p P % 2 = if P u ≠ P v then 1 else 0 := by
  induction p with
  | nil => simp [cutCrossings]
  | @cons a b c _ q ih =>
    simp only [cutCrossings]
    cases ha : P a <;> cases hb : P b <;> cases hc : P c <;>
      simp_all <;> omega

/-- If a walk visits a vertex on the opposite side of `P` from its start, it crosses `P` at least
once. -/
private theorem one_le_cutCrossings_of_mem_support {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (P : V → Bool) (hw : w ∈ p.support) (hdiff : P u ≠ P w) :
    1 ≤ cutCrossings p P := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact absurd rfl hdiff
  | @cons a b c _ q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact absurd rfl hdiff
    · simp only [cutCrossings]
      by_cases hab : P a ≠ P b
      · simp [hab]
      · have hab' : P a = P b := not_ne_iff.mp hab
        have hbw : P b ≠ P w := hab' ▸ hdiff
        have := ih hwq hbw
        omega

/-- A closed walk visiting a vertex on the opposite side of `P` crosses `P` at least twice. -/
private theorem two_le_cutCrossings_closed {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u u) (P : V → Bool) (hw : w ∈ p.support) (hdiff : P u ≠ P w) :
    2 ≤ cutCrossings p P := by
  have h1 := one_le_cutCrossings_of_mem_support p P hw hdiff
  have hmod := cutCrossings_mod_two p P
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hmod
  omega

/-- Auxiliary vertex cut separating the arc `(i, j]` from its complement relative to `Γ.start`. -/
private def arcCut (Γ : WeightedCycle) (i j : Fin Γ.numVertices) (v : Fin Γ.numVertices) : Bool :=
  decide (i.val < (v - Γ.start).val ∧ (v - Γ.start).val ≤ j.val)

private theorem arcCut_cross_iff (Γ : WeightedCycle) {i j : Fin Γ.numVertices} (hij : i.val < j.val)
    {u v : Fin Γ.numVertices} (hadj : Γ.graph.Adj u v) :
    (arcCut Γ i j u ≠ arcCut Γ i j v) ↔
      (s(u, v) = Γ.cycleEdge i ∨ s(u, v) = Γ.cycleEdge j) := by
  have hstep : ∀ x : Fin Γ.numVertices,
      (arcCut Γ i j x ≠ arcCut Γ i j (x + 1)) ↔
        (s(x, x + 1) = Γ.cycleEdge i ∨ s(x, x + 1) = Γ.cycleEdge j) := by
    intro x
    set k : Fin Γ.numVertices := x - Γ.start with hk_def
    have hx : x = Γ.start + k := by simp [hk_def]
    have hx1 : x + 1 = Γ.start + (k + 1) := by rw [hx]; abel
    have hsub1 : x + 1 - Γ.start = k + 1 := by rw [hx1]; simp
    have h1val : (1 : Fin Γ.numVertices).val = 1 := by
      have h3 := Γ.three_le
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hk1_val : (k + 1).val = if k.val + 1 < Γ.numVertices then k.val + 1 else 0 := by
      rw [Fin.val_add, h1val]
      by_cases hlt : k.val + 1 < Γ.numVertices
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · have heq : k.val + 1 = Γ.numVertices := by omega
        simp [heq]
    have hce : ∀ m : Fin Γ.numVertices, s(x, x + 1) = Γ.cycleEdge m ↔ k = m := by
      intro m
      have hxe : s(x, x + 1) = Γ.cycleEdge k := by
        simp [cycleEdge, hx]
      rw [hxe]
      exact ⟨fun h ↦ Γ.cycleEdge_injective h, fun h ↦ by rw [h]⟩
    rw [hce i, hce j]
    simp only [arcCut, ← hk_def, hsub1, ne_eq, decide_eq_decide]
    rw [hk1_val]
    have hi_lt : i.val < Γ.numVertices := i.isLt
    have hj_lt : j.val < Γ.numVertices := j.isLt
    have hk_lt : k.val < Γ.numVertices := k.isLt
    by_cases hlt : k.val + 1 < Γ.numVertices
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro hne
        by_contra hnor
        push Not at hnor
        have hki : k.val ≠ i.val := fun h ↦ hnor.1 (Fin.ext h)
        have hkj : k.val ≠ j.val := fun h ↦ hnor.2 (Fin.ext h)
        apply hne
        constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩
      · rintro (hki | hkj)
        · intro heq
          have hkiv : k.val = i.val := congrArg Fin.val hki
          have : i.val < k.val ∧ k.val ≤ j.val := heq.mpr ⟨by omega, by omega⟩
          omega
        · intro heq
          have hkjv : k.val = j.val := congrArg Fin.val hkj
          have : i.val < k.val + 1 ∧ k.val + 1 ≤ j.val := heq.mp ⟨by omega, by omega⟩
          omega
    · simp only [hlt, ↓reduceIte]
      have hkeq : k.val = Γ.numVertices - 1 := by omega
      constructor
      · intro hne
        by_contra hnor
        push Not at hnor
        have hkj : k.val ≠ j.val := fun h ↦ hnor.2 (Fin.ext h)
        apply hne
        constructor <;> intro ⟨ha, hb⟩ <;> omega
      · rintro (hki | hkj)
        · have hkiv : k.val = i.val := congrArg Fin.val hki
          omega
        · intro heq
          have hkjv : k.val = j.val := congrArg Fin.val hkj
          have : i.val < 0 ∧ 0 ≤ j.val := heq.mp ⟨by omega, by omega⟩
          omega
  rw [Γ.adj_iff] at hadj
  rcases hadj with rfl | rfl
  · exact hstep u
  · have h := hstep v
    rw [ne_comm, Sym2.eq_swap] at h
    exact h

private theorem cutCrossings_arcCut_eq (Γ : WeightedCycle) {i j : Fin Γ.numVertices}
    (hij : i.val < j.val) {u v : Fin Γ.numVertices} (p : Γ.graph.Walk u v) :
    cutCrossings p (arcCut Γ i j) = Γ.edgeCount p i + Γ.edgeCount p j := by
  induction p with
  | nil => simp [cutCrossings, edgeCount]
  | @cons a b c hab q ih =>
    simp only [cutCrossings, edgeCount, SimpleGraph.Walk.edges_cons, List.count_cons] at ih ⊢
    rw [ih]
    have hcross := Γ.arcCut_cross_iff hij hab
    have hne_ij : Γ.cycleEdge i ≠ Γ.cycleEdge j := fun h ↦
      Nat.ne_of_lt hij (congrArg Fin.val (Γ.cycleEdge_injective h))
    have hne_ji : Γ.cycleEdge j ≠ Γ.cycleEdge i := Ne.symm hne_ij
    by_cases hi : s(a, b) = Γ.cycleEdge i
    · have hcr : arcCut Γ i j a ≠ arcCut Γ i j b := hcross.mpr (Or.inl hi)
      simp [hi, hcr, hne_ij]
      omega
    · by_cases hj : s(a, b) = Γ.cycleEdge j
      · have hcr : arcCut Γ i j a ≠ arcCut Γ i j b := hcross.mpr (Or.inr hj)
        simp [hj, hcr, hne_ji]
        omega
      · have hncr : ¬ (arcCut Γ i j a ≠ arcCut Γ i j b) := by
          intro hcr
          rcases hcross.mp hcr with h1 | h2
          · exact hi h1
          · exact hj h2
        simp [hncr, beq_eq_false_iff_ne.mpr hi, beq_eq_false_iff_ne.mpr hj]

/-- In any spanning closed walk on a cycle, any two distinct edges are traversed at least twice in
total. -/
theorem two_le_edgeCount_add_edgeCount (Γ : WeightedCycle) {p : Γ.graph.Walk Γ.start Γ.start}
    (hp : Γ.IsSpanningClosedWalk p) {i j : Fin Γ.numVertices} (hij : i ≠ j) :
    2 ≤ Γ.edgeCount p i + Γ.edgeCount p j := by
  have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  rcases hlt_or with hlt | hgt
  · rw [← Γ.cutCrossings_arcCut_eq hlt p]
    refine two_le_cutCrossings_closed p (arcCut Γ i j) (hp (Γ.start + j)) ?_
    simp only [arcCut, sub_self, Fin.val_zero, add_sub_cancel_left]
    have hj : i.val < j.val ∧ j.val ≤ j.val := ⟨hlt, le_rfl⟩
    simp [hj]
  · rw [add_comm, ← Γ.cutCrossings_arcCut_eq hgt p]
    refine two_le_cutCrossings_closed p (arcCut Γ j i) (hp (Γ.start + i)) ?_
    simp only [arcCut, sub_self, Fin.val_zero, add_sub_cancel_left]
    have hi : j.val < i.val ∧ i.val ≤ i.val := ⟨hgt, le_rfl⟩
    simp [hi]

/-- Lower bound: every spanning closed walk has length at least
`min Γ.totalWeight (2 * (Γ.totalWeight - Γ.maxEdgeWeight))`. -/
theorem min_le_walkLength_of_isSpanningClosedWalk (Γ : WeightedCycle)
    {p : Γ.graph.Walk Γ.start Γ.start} (hp : Γ.IsSpanningClosedWalk p) :
    min Γ.totalWeight (2 * (Γ.totalWeight - Γ.maxEdgeWeight)) ≤
      SimpleGraph.walkLength Γ.weight p := by
  rw [Γ.walkLength_eq_sum_edgeCount p]
  by_cases hall : ∀ i : Fin Γ.numVertices, 1 ≤ Γ.edgeCount p i
  · apply le_trans (min_le_left _ _)
    rw [totalWeight]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (Γ.edgeCount p i : ℝ) := by exact_mod_cast hall i
    have hw := Γ.edgeWeight_nonneg i
    nlinarith
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hzero : Γ.edgeCount p i₀ = 0 := by omega
    apply le_trans (min_le_right _ _)
    have hmax : Γ.edgeWeight i₀ ≤ Γ.maxEdgeWeight := Γ.edgeWeight_le_maxEdgeWeight i₀
    have hsum_erase :
        ∑ j ∈ Finset.univ.erase i₀, Γ.edgeWeight j = Γ.totalWeight - Γ.edgeWeight i₀ := by
      have h := Finset.add_sum_erase Finset.univ Γ.edgeWeight (Finset.mem_univ i₀)
      unfold totalWeight
      linarith
    calc 2 * (Γ.totalWeight - Γ.maxEdgeWeight)
        ≤ 2 * (Γ.totalWeight - Γ.edgeWeight i₀) := by linarith
      _ = 2 * ∑ j ∈ Finset.univ.erase i₀, Γ.edgeWeight j := by rw [hsum_erase]
      _ = ∑ j ∈ Finset.univ.erase i₀, 2 * Γ.edgeWeight j := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, (Γ.edgeCount p j : ℝ) * Γ.edgeWeight j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have h2 : 2 ≤ Γ.edgeCount p j := by
            have := Γ.two_le_edgeCount_add_edgeCount hp hne
            omega
          have h2r : (2 : ℝ) ≤ (Γ.edgeCount p j : ℝ) := by exact_mod_cast h2
          have hw := Γ.edgeWeight_nonneg j
          nlinarith
      _ ≤ ∑ j : Fin Γ.numVertices, (Γ.edgeCount p j : ℝ) * Γ.edgeWeight j := by
          have h := Finset.add_sum_erase Finset.univ
            (fun j ↦ (Γ.edgeCount p j : ℝ) * Γ.edgeWeight j) (Finset.mem_univ i₀)
          rw [hzero] at h
          simp only [Nat.cast_zero, zero_mul, zero_add] at h
          exact le_of_eq h

/-- Walk of `k` consecutive `+1` steps starting from vertex `u`. -/
def arcWalkPlus (Γ : WeightedCycle) (u : Fin Γ.numVertices) :
    (k : ℕ) → Γ.graph.Walk u (u + Fin.ofNat Γ.numVertices k)
  | 0 => SimpleGraph.Walk.nil.copy rfl (by rw [fin_ofNat_zero, add_zero])
  | k + 1 =>
    let w := Γ.arcWalkPlus u k
    have hadj : Γ.graph.Adj (u + Fin.ofNat Γ.numVertices k)
        (u + Fin.ofNat Γ.numVertices (k + 1)) := by
      rw [fin_ofNat_succ, ← add_assoc]
      exact Γ.adj_add_one (u + Fin.ofNat Γ.numVertices k)
    w.append hadj.toWalk

/-- Length of `arcWalkPlus` starting at vertex `u` is the sum of the `k` consecutive edge
weights. -/
theorem walkLength_arcWalkPlus (Γ : WeightedCycle) (u : Fin Γ.numVertices) (k : ℕ) :
    SimpleGraph.walkLength Γ.weight (Γ.arcWalkPlus u k) =
      ∑ m ∈ Finset.range k, Γ.edgeWeight ((u - Γ.start) + Fin.ofNat Γ.numVertices m) := by
  induction k with
  | zero =>
    simp [arcWalkPlus, SimpleGraph.walkLength]
  | succ k ih =>
    simp only [arcWalkPlus, SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk,
      Finset.sum_range_succ, ih]
    congr 1
    have h1 : Γ.start + (u - Γ.start + Fin.ofNat Γ.numVertices k) =
        u + Fin.ofNat Γ.numVertices k := by abel
    have h2 : u + Fin.ofNat Γ.numVertices (k + 1) =
        Γ.start + (u - Γ.start + Fin.ofNat Γ.numVertices k) + 1 := by
      rw [fin_ofNat_succ]
      abel
    simp only [edgeWeight, cycleEdge, h1, h2]

/-- Every vertex `u + Fin.ofNat n m` for `m ≤ k` lies in the support of `arcWalkPlus u k`. -/
theorem mem_support_arcWalkPlus (Γ : WeightedCycle) (u : Fin Γ.numVertices) {k m : ℕ}
    (hm : m ≤ k) : u + Fin.ofNat Γ.numVertices m ∈ (Γ.arcWalkPlus u k).support := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [arcWalkPlus]
  | succ k ih =>
    simp only [arcWalkPlus, SimpleGraph.Walk.mem_support_append_iff]
    by_cases hmk : m ≤ k
    · left; exact ih hmk
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      right
      simp [SimpleGraph.Adj.toWalk]

/-- Full-cycle spanning closed walk of length `Γ.totalWeight`. -/
def fullCycleWalk (Γ : WeightedCycle) : Γ.graph.Walk Γ.start Γ.start :=
  (Γ.arcWalkPlus Γ.start Γ.numVertices).copy rfl (by rw [fin_ofNat_self, add_zero])

/-- `fullCycleWalk` visits every vertex of `Γ`. -/
theorem isSpanningClosedWalk_fullCycleWalk (Γ : WeightedCycle) :
    Γ.IsSpanningClosedWalk Γ.fullCycleWalk := by
  intro v
  rw [fullCycleWalk, SimpleGraph.Walk.support_copy]
  have hv : Γ.start + Fin.ofNat Γ.numVertices (v - Γ.start).val = v := by
    rw [fin_ofNat_val, add_sub_cancel]
  rw [← hv]
  exact Γ.mem_support_arcWalkPlus Γ.start (le_of_lt (v - Γ.start).isLt)

/-- Total weight of `Γ` as a `Finset.range` sum over `Fin.ofNat Γ.numVertices m`. -/
theorem totalWeight_eq_sum_range (Γ : WeightedCycle) :
    Γ.totalWeight =
      ∑ m ∈ Finset.range Γ.numVertices, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by
  rw [totalWeight]
  symm
  rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fin_ofNat_val]

/-- The weighted length of `fullCycleWalk` equals `Γ.totalWeight`. -/
theorem walkLength_fullCycleWalk (Γ : WeightedCycle) :
    SimpleGraph.walkLength Γ.weight Γ.fullCycleWalk = Γ.totalWeight := by
  have hcopy : SimpleGraph.walkLength Γ.weight Γ.fullCycleWalk =
      SimpleGraph.walkLength Γ.weight (Γ.arcWalkPlus Γ.start Γ.numVertices) := by
    simp [fullCycleWalk, SimpleGraph.walkLength]
  rw [hcopy, Γ.walkLength_arcWalkPlus Γ.start Γ.numVertices, Γ.totalWeight_eq_sum_range]
  simp only [sub_self, zero_add]

/-- Spanning closed walk avoiding edge `i₀` by traversing both sides out and back. -/
def avoidEdgeWalk (Γ : WeightedCycle) (i₀ : Fin Γ.numVertices) :
    Γ.graph.Walk Γ.start Γ.start :=
  let w₁ : Γ.graph.Walk Γ.start (Γ.start + Fin.ofNat Γ.numVertices i₀.val) :=
    Γ.arcWalkPlus Γ.start i₀.val
  let back₁ : Γ.graph.Walk Γ.start Γ.start := w₁.append w₁.reverse
  let k₂ : ℕ := Γ.numVertices - 1 - i₀.val
  let u₂ : Fin Γ.numVertices := Γ.start + i₀ + 1
  have hu₂ : u₂ + Fin.ofNat Γ.numVertices k₂ = Γ.start := by
    have hsum : i₀.val + 1 + k₂ = Γ.numVertices := by have := i₀.isLt; omega
    calc u₂ + Fin.ofNat Γ.numVertices k₂
        = Γ.start + (Fin.ofNat Γ.numVertices i₀.val + 1 + Fin.ofNat Γ.numVertices k₂) := by
          rw [fin_ofNat_val]; dsimp only [u₂]; abel
      _ = Γ.start + Fin.ofNat Γ.numVertices (i₀.val + 1 + k₂) := by
          rw [← fin_ofNat_succ, ← fin_ofNat_add]
      _ = Γ.start := by rw [hsum, fin_ofNat_self, add_zero]
  let w₂ : Γ.graph.Walk u₂ Γ.start := (Γ.arcWalkPlus u₂ k₂).copy rfl hu₂
  let back₂ : Γ.graph.Walk Γ.start Γ.start := w₂.reverse.append w₂
  back₁.append back₂

/-- `avoidEdgeWalk i₀` visits every vertex of `Γ`. -/
theorem isSpanningClosedWalk_avoidEdgeWalk (Γ : WeightedCycle) (i₀ : Fin Γ.numVertices) :
    Γ.IsSpanningClosedWalk (Γ.avoidEdgeWalk i₀) := by
  intro v
  dsimp only [avoidEdgeWalk]
  simp only [SimpleGraph.Walk.mem_support_append_iff]
  set r := (v - Γ.start).val
  have hr_lt : r < Γ.numVertices := (v - Γ.start).isLt
  by_cases hle : r ≤ i₀.val
  · left; left
    have hv : Γ.start + Fin.ofNat Γ.numVertices r = v := by
      dsimp only [r]
      rw [fin_ofNat_val, add_sub_cancel]
    rw [← hv]
    exact Γ.mem_support_arcWalkPlus Γ.start hle
  · right; right
    rw [SimpleGraph.Walk.support_copy]
    set m := r - (i₀.val + 1)
    have hm_le : m ≤ Γ.numVertices - 1 - i₀.val := by omega
    have hrm : i₀.val + 1 + m = r := by omega
    have hv : (Γ.start + i₀ + 1) + Fin.ofNat Γ.numVertices m = v := by
      calc (Γ.start + i₀ + 1) + Fin.ofNat Γ.numVertices m
          = Γ.start + (Fin.ofNat Γ.numVertices i₀.val + 1 + Fin.ofNat Γ.numVertices m) := by
            rw [fin_ofNat_val]; abel
        _ = Γ.start + Fin.ofNat Γ.numVertices (i₀.val + 1 + m) := by
            rw [← fin_ofNat_succ, ← fin_ofNat_add]
        _ = Γ.start + Fin.ofNat Γ.numVertices r := by rw [hrm]
        _ = v := by dsimp only [r]; rw [fin_ofNat_val, add_sub_cancel]
    rw [← hv]
    exact Γ.mem_support_arcWalkPlus (Γ.start + i₀ + 1) hm_le

/-- The weighted length of `avoidEdgeWalk i₀` equals `2 * (Γ.totalWeight - Γ.edgeWeight i₀)`. -/
theorem walkLength_avoidEdgeWalk (Γ : WeightedCycle) (i₀ : Fin Γ.numVertices) :
    SimpleGraph.walkLength Γ.weight (Γ.avoidEdgeWalk i₀) =
      2 * (Γ.totalWeight - Γ.edgeWeight i₀) := by
  dsimp only [avoidEdgeWalk]
  simp only [SimpleGraph.walkLength_append, SimpleGraph.walkLength_reverse]
  have hcopy : ∀ (hv : (Γ.start + i₀ + 1) +
      Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - i₀.val) = Γ.start),
      SimpleGraph.walkLength Γ.weight
        ((Γ.arcWalkPlus (Γ.start + i₀ + 1) (Γ.numVertices - 1 - i₀.val)).copy rfl hv) =
      SimpleGraph.walkLength Γ.weight
        (Γ.arcWalkPlus (Γ.start + i₀ + 1) (Γ.numVertices - 1 - i₀.val)) := by
    intro hv
    simp [SimpleGraph.walkLength]
  set f : ℕ → ℝ := fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m)
  have hw1 : SimpleGraph.walkLength Γ.weight (Γ.arcWalkPlus Γ.start i₀.val) =
      ∑ m ∈ Finset.range i₀.val, f m := by
    rw [Γ.walkLength_arcWalkPlus Γ.start i₀.val]
    simp only [sub_self, zero_add, f]
  have hw2 : SimpleGraph.walkLength Γ.weight
      (Γ.arcWalkPlus (Γ.start + i₀ + 1) (Γ.numVertices - 1 - i₀.val)) =
      ∑ m ∈ Finset.range (Γ.numVertices - 1 - i₀.val), f (i₀.val + 1 + m) := by
    rw [Γ.walkLength_arcWalkPlus (Γ.start + i₀ + 1) (Γ.numVertices - 1 - i₀.val)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [f]
    congr 1
    rw [fin_ofNat_add, fin_ofNat_succ, fin_ofNat_val]
    abel
  rw [hcopy _, hw1, hw2, Γ.totalWeight_eq_sum_range]
  have hi₀_lt : i₀.val < Γ.numVertices := i₀.isLt
  have hsplit1 : Γ.numVertices = (i₀.val + 1) + (Γ.numVertices - 1 - i₀.val) := by omega
  have hsum_split :
      ∑ m ∈ Finset.range Γ.numVertices, f m =
        (∑ m ∈ Finset.range i₀.val, f m) + Γ.edgeWeight i₀ +
          ∑ m ∈ Finset.range (Γ.numVertices - 1 - i₀.val), f (i₀.val + 1 + m) := by
    conv_lhs => rw [hsplit1]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    simp only [f, fin_ofNat_val]
  change (∑ m ∈ Finset.range i₀.val, f m) + (∑ m ∈ Finset.range i₀.val, f m) +
    ((∑ m ∈ Finset.range (Γ.numVertices - 1 - i₀.val), f (i₀.val + 1 + m)) +
      (∑ m ∈ Finset.range (Γ.numVertices - 1 - i₀.val), f (i₀.val + 1 + m))) =
    2 * ((∑ m ∈ Finset.range Γ.numVertices, f m) - Γ.edgeWeight i₀)
  rw [hsum_split]
  ring

/-- Characterization of the offline optimum cost on a cycle (Section 3.1 of `arXiv:2607.11203`):
`opt(Γ) = min (∑ e, w(e)) (2 * (∑ e, w(e) - max_e w(e)))`. -/
theorem opt_eq_min (Γ : WeightedCycle) :
    Γ.opt = min Γ.totalWeight (2 * (Γ.totalWeight - Γ.maxEdgeWeight)) := by
  unfold opt
  set S : Set ℝ := { c : ℝ | ∃ p : Γ.graph.Walk Γ.start Γ.start,
    Γ.IsSpanningClosedWalk p ∧ SimpleGraph.walkLength Γ.weight p = c }
  have hne : S.Nonempty := ⟨Γ.totalWeight, Γ.fullCycleWalk,
    Γ.isSpanningClosedWalk_fullCycleWalk, Γ.walkLength_fullCycleWalk⟩
  have hlb : ∀ c ∈ S, min Γ.totalWeight (2 * (Γ.totalWeight - Γ.maxEdgeWeight)) ≤ c := by
    rintro c ⟨p, hp, rfl⟩
    exact Γ.min_le_walkLength_of_isSpanningClosedWalk hp
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := Γ.exists_edgeWeight_eq_maxEdgeWeight
    have hmem1 : Γ.totalWeight ∈ S :=
      ⟨Γ.fullCycleWalk, Γ.isSpanningClosedWalk_fullCycleWalk, Γ.walkLength_fullCycleWalk⟩
    have hmem2 : 2 * (Γ.totalWeight - Γ.maxEdgeWeight) ∈ S := by
      refine ⟨Γ.avoidEdgeWalk i₀, Γ.isSpanningClosedWalk_avoidEdgeWalk i₀, ?_⟩
      rw [Γ.walkLength_avoidEdgeWalk i₀, hi₀]
    have hbdd : BddBelow S := ⟨_, hlb⟩
    exact le_min (csInf_le hbdd hmem1) (csInf_le hbdd hmem2)
  · exact le_csInf hne hlb

/-- The offline optimum cost is attained by an explicit spanning closed walk. -/
theorem exists_spanningClosedWalk_eq_opt (Γ : WeightedCycle) :
    ∃ p : Γ.graph.Walk Γ.start Γ.start,
      Γ.IsSpanningClosedWalk p ∧ SimpleGraph.walkLength Γ.weight p = Γ.opt := by
  rw [Γ.opt_eq_min]
  by_cases h : Γ.totalWeight ≤ 2 * (Γ.totalWeight - Γ.maxEdgeWeight)
  · refine ⟨Γ.fullCycleWalk, Γ.isSpanningClosedWalk_fullCycleWalk, ?_⟩
    rw [Γ.walkLength_fullCycleWalk, min_eq_left h]
  · obtain ⟨i₀, hi₀⟩ := Γ.exists_edgeWeight_eq_maxEdgeWeight
    refine ⟨Γ.avoidEdgeWalk i₀, Γ.isSpanningClosedWalk_avoidEdgeWalk i₀, ?_⟩
    rw [Γ.walkLength_avoidEdgeWalk i₀, hi₀, min_eq_right (le_of_not_ge h)]

/-- Every spanning closed walk has weighted length at least `Γ.opt`. -/
theorem opt_le_walkLength (Γ : WeightedCycle) {p : Γ.graph.Walk Γ.start Γ.start}
    (hp : Γ.IsSpanningClosedWalk p) : Γ.opt ≤ SimpleGraph.walkLength Γ.weight p := by
  rw [Γ.opt_eq_min]
  exact Γ.min_le_walkLength_of_isSpanningClosedWalk hp

/-- `Γ.opt` is non-negative. -/
theorem opt_nonneg (Γ : WeightedCycle) : 0 ≤ Γ.opt := by
  rw [Γ.opt_eq_min]
  have h1 := Γ.totalWeight_nonneg
  have h2 := Γ.maxEdgeWeight_le_totalWeight
  exact le_min h1 (by linarith)

/-- Formula for `opt(Γ)` when `Γ` has a heavy edge `i₀`. -/
theorem opt_eq_of_isHeavyEdge (Γ : WeightedCycle) {i₀ : Fin Γ.numVertices}
    (hi₀ : Γ.IsHeavyEdge i₀) : Γ.opt = 2 * (Γ.totalWeight - Γ.edgeWeight i₀) := by
  rw [Γ.opt_eq_min, hi₀.eq_maxEdgeWeight]
  have hlt : 2 * (Γ.totalWeight - Γ.maxEdgeWeight) < Γ.totalWeight :=
    Γ.hasHeavyEdge_iff.mp ⟨i₀, hi₀⟩
  exact min_eq_right (le_of_lt hlt)

/-- Formula for `opt(Γ)` when `Γ` has no heavy edge. -/
theorem opt_eq_of_not_hasHeavyEdge (Γ : WeightedCycle) (h : ¬Γ.HasHeavyEdge) :
    Γ.opt = Γ.totalWeight := by
  rw [Γ.opt_eq_min]
  have hle : Γ.totalWeight ≤ 2 * (Γ.totalWeight - Γ.maxEdgeWeight) := by
    rw [Γ.hasHeavyEdge_iff] at h
    exact le_of_not_gt h
  exact min_eq_left hle

/-- Changing the starting vertex of a weighted cycle does not change `Γ.opt`. -/
theorem opt_independent_of_start (Γ : WeightedCycle) (s' : Fin Γ.numVertices) :
    (WeightedCycle.mk Γ.numVertices Γ.three_le s' Γ.weight Γ.weight_nonneg).opt = Γ.opt := by
  set Γ' : WeightedCycle := WeightedCycle.mk Γ.numVertices Γ.three_le s' Γ.weight Γ.weight_nonneg
  have heq_edge : ∀ i : Fin Γ.numVertices,
      Γ'.edgeWeight i = Γ.edgeWeight (i + (s' - Γ.start)) := by
    intro i
    simp only [edgeWeight, cycleEdge, Γ']
    congr 1
    have h1 : s' + i = Γ.start + (i + (s' - Γ.start)) := by abel
    rw [h1]
  have htot : Γ'.totalWeight = Γ.totalWeight := by
    unfold totalWeight
    calc ∑ i : Fin Γ.numVertices, Γ'.edgeWeight i
        = ∑ i : Fin Γ.numVertices, Γ.edgeWeight (i + (s' - Γ.start)) :=
          Finset.sum_congr rfl fun i _ ↦ heq_edge i
      _ = ∑ i : Fin Γ.numVertices, Γ.edgeWeight i :=
          Equiv.sum_comp (Equiv.addRight (s' - Γ.start)) Γ.edgeWeight
  have hmax : Γ'.maxEdgeWeight = Γ.maxEdgeWeight := by
    unfold maxEdgeWeight
    have himg : Finset.univ.image Γ'.edgeWeight = Finset.univ.image Γ.edgeWeight := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i + (s' - Γ.start), (heq_edge i).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j - (s' - Γ.start), by rw [heq_edge]; simp⟩
    simp only [himg]
  rw [Γ'.opt_eq_min, Γ.opt_eq_min, htot, hmax]

private theorem fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (u v : Fin n) (h1 : v = u + 1) (h2 : u = v + 1) : False := by
  have hsum : u + (1 + 1) = u := by
    calc u + (1 + 1) = (u + 1) + 1 := by abel
      _ = v + 1 := by rw [← h1]
      _ = u := h2.symm
  have h2eq : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    change (1 % n + 1 % n) % n = 2 % n
    simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
  rw [h2eq] at hsum
  exact fin_two_ne_zero hn (add_left_cancel (hsum.trans (add_zero _).symm))

/-- Construct a `WeightedCycle` on `n ≥ 3` vertices starting at `0` from an edge-weight function
`w : Fin n → ℝ` specifying the weight of edge `(i, i + 1)` (matching the paper's tuple notation
`(w₁, ..., wₙ)`). -/
@[expose] def ofEdgeWeights {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i : Fin n, 0 ≤ w i) : WeightedCycle where
  numVertices := n
  three_le := hn
  start := ⟨0, by omega⟩
  weight := Sym2.lift ⟨fun u v ↦
    let _ : NeZero n := ⟨by omega⟩
    if v = u + 1 then w u else if u = v + 1 then w v else 0, by
    intro u v
    let _ : NeZero n := ⟨by omega⟩
    dsimp only
    split_ifs with h1 h2 h3 <;>
      first | rfl | exact False.elim (fin_add_one_ne_sub_one hn u v ‹_› ‹_›)⟩
  weight_nonneg := by
    intro u v _
    let _ : NeZero n := ⟨by omega⟩
    simp only [Sym2.lift_mk]
    split_ifs
    · exact hw u
    · exact hw v
    · exact le_rfl

/-- The `i`-th edge weight of `ofEdgeWeights hn w hw` equals `w i`. -/
@[simp]
theorem edgeWeight_ofEdgeWeights {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i : Fin n, 0 ≤ w i) (i : Fin n) :
    (ofEdgeWeights hn w hw).edgeWeight i = w i := by
  let _ : NeZero n := ⟨by omega⟩
  change (if (0 : Fin n) + i + 1 = (0 : Fin n) + i + 1 then w ((0 : Fin n) + i)
    else if (0 : Fin n) + i = (0 : Fin n) + i + 1 + 1 then w ((0 : Fin n) + i + 1) else 0) = w i
  simp

/-- Total weight of `ofEdgeWeights` equals `∑ i, w i`. -/
theorem totalWeight_ofEdgeWeights {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i : Fin n, 0 ≤ w i) :
    (ofEdgeWeights hn w hw).totalWeight = ∑ i : Fin n, w i := by
  unfold totalWeight
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact edgeWeight_ofEdgeWeights hn w hw i

end WeightedCycle

end Papers.arxiv_2607_11203
