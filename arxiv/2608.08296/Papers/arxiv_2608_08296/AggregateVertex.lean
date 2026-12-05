module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.Sparsification
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Aggregate Sparsification Per-Part Bisection & Ordered Adjacency Partition

This module defines the level invariant `LevelPartitionInv` and implements the per-vertex and
per-part CREW PRAM subroutines used at each level of `Theorem~\ref{cor:aggregate-sparsification}`
(`main.tex` L273–306):

1. `LevelPartitionInv`: ordered `P`-partition invariant on CSR adjacency arrays with active-vertex
   offsets `actOff[0..P]` and active-vertex array `actData`.
2. `aggSplitVertexAdjProg`: stably partitions one active vertex `v`'s internal adjacency slice
   `adjData[leftDel[v]..rightDel[v])` by `sideArr[u] ∈ {0, 1}` via `partitionProg` and updates
   `leftDel[v]` or `rightDel[v]` in place.
3. `aggBisectPartProg`: applies `twoGraphSparsificationSubgraphProg` to active part `A_p`, records
   `sideArr[v]`, and runs `aggSplitVertexAdjProg` in parallel across all `v ∈ A_p`.

## Main definitions

- `LevelPartitionInv`: level-`j` ordered partition invariant.
- `aggSplitVertexAdjProg`: per-vertex internal adjacency partitioning subroutine.
- `aggBisectPartProg`: per-part CREW bisection and delimiter-update subroutine.

## Main results

- `LevelPartitionInv.partSlice`: every part `p < P` yields a valid `SubgraphSlice`.
- `LevelPartitionInv.act_card_le_two_mul_edges`: each active part has at most `2 m_p` vertices.
- `eval_aggSplitVertexAdjProg`: exact permutation, side-partitioning, and delimiter update.
- `eval_aggBisectPartProg`: `5 m_p / 12` edge balance and strict per-part CREW isolation.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Level-`j` Ordered Partition Invariant and Pure Graph Helpers -/

/-- Level invariant maintained across the `t = 4 * Nat.clog 2 k` bisection levels of
`Theorem~\ref{cor:aggregate-sparsification}` (`main.tex` L291–295). -/
structure LevelPartitionInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : ℕ) (mem : Mem) (adjOff adjData leftDel rightDel actOff actData : ArrId)
    (P : ℕ) (partOf : Fin n → Fin P) : Prop where
  /-- `adjOff` and `adjData` form a valid CSR representation of `G`. -/
  csr : CSRGraph G w mem adjOff adjData
  /-- Delimiters partition each vertex's CSR adjacency slice. -/
  del_bounds : ∀ v : Fin n,
    mem adjOff v.1 ≤ mem leftDel v.1 ∧
    mem leftDel v.1 ≤ mem rightDel v.1 ∧
    mem rightDel v.1 ≤ mem adjOff (v.1 + 1)
  /-- Left block `[adjOff[v], leftDel[v])` holds strictly earlier-part neighbors. -/
  left_ordered : ∀ (v : Fin n) (j : ℕ),
    mem adjOff v.1 ≤ j → j < mem leftDel v.1 →
    ∃ hu : mem adjData j < n, partOf ⟨mem adjData j, hu⟩ < partOf v
  /-- Internal block `[leftDel[v], rightDel[v])` holds same-part neighbors. -/
  internal_ordered : ∀ (v : Fin n) (j : ℕ),
    mem leftDel v.1 ≤ j → j < mem rightDel v.1 →
    ∃ hu : mem adjData j < n, partOf ⟨mem adjData j, hu⟩ = partOf v
  /-- Right block `[rightDel[v], adjOff[v+1])` holds strictly later-part neighbors. -/
  right_ordered : ∀ (v : Fin n) (j : ℕ),
    mem rightDel v.1 ≤ j → j < mem adjOff (v.1 + 1) →
    ∃ hu : mem adjData j < n, partOf v < partOf ⟨mem adjData j, hu⟩
  /-- Active list offsets start at zero. -/
  act_off_zero : mem actOff 0 = 0
  /-- Active list offsets are nondecreasing. -/
  act_off_mono : ∀ p < P, mem actOff p ≤ mem actOff (p + 1)
  /-- Total number of active vertices is at most `n`. -/
  act_off_end : mem actOff P ≤ n
  /-- Active list of part `p` has no duplicates. -/
  act_nodup : ∀ (p : Fin P) (i₁ i₂ : ℕ),
    mem actOff p.1 ≤ i₁ → i₁ < mem actOff (p.1 + 1) →
    mem actOff p.1 ≤ i₂ → i₂ < mem actOff (p.1 + 1) →
    mem actData i₁ = mem actData i₂ → i₁ = i₂
  /-- Active list of part `p` contains exactly the vertices of part `p` with an internal edge. -/
  act_mem : ∀ (p : Fin P) (v : Fin n),
    (∃ i, mem actOff p.1 ≤ i ∧ i < mem actOff (p.1 + 1) ∧ mem actData i = v.1) ↔
      (partOf v = p ∧ mem leftDel v.1 < mem rightDel v.1)
  /-- Every entry in part `p`'s active list is a valid vertex index `< n`. -/
  act_lt : ∀ (p : Fin P) (i : ℕ),
    mem actOff p.1 ≤ i → i < mem actOff (p.1 + 1) → mem actData i < n

/-- Active vertex set of part `p` under `LevelPartitionInv`. -/
def activeSet {n P : ℕ} (mem : Mem) (leftDel rightDel : ArrId) (partOf : Fin n → Fin P)
    (p : Fin P) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ partOf v = p ∧ mem leftDel v.1 < mem rightDel v.1)

/-- Full vertex set of part `p`. -/
def partSet {n P : ℕ} (partOf : Fin n → Fin P) (p : Fin P) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ partOf v = p)

theorem mem_activeSet {n P : ℕ} {mem : Mem} {leftDel rightDel : ArrId}
    {partOf : Fin n → Fin P} {p : Fin P} {v : Fin n} :
    v ∈ activeSet mem leftDel rightDel partOf p ↔
      partOf v = p ∧ mem leftDel v.1 < mem rightDel v.1 := by
  simp [activeSet]

theorem mem_partSet {n P : ℕ} {partOf : Fin n → Fin P} {p : Fin P} {v : Fin n} :
    v ∈ partSet partOf p ↔ partOf v = p := by
  simp [partSet]

/-- Distinct vertices occupy disjoint CSR adjacency slices. -/
theorem CSRGraph.slice_disjoint {n w : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {mem : Mem} {adjOff adjData : ArrId} (hG : CSRGraph G w mem adjOff adjData)
    {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂) {j : ℕ}
    (h1 : mem adjOff v₁.1 ≤ j) (h2 : j < mem adjOff (v₁.1 + 1))
    (h3 : mem adjOff v₂.1 ≤ j) (h4 : j < mem adjOff (v₂.1 + 1)) : False := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hM := hG.off_mono (show v₁.1 + 1 ≤ v₂.1 by omega) (Nat.le_of_lt v₂.isLt)
    omega
  · have hM := hG.off_mono (show v₂.1 + 1 ≤ v₁.1 by omega) (Nat.le_of_lt v₁.isLt)
    omega

/-- Active-offset monotonicity for any `p₁ ≤ p₂ ≤ P`. -/
theorem LevelPartitionInv.act_off_mono_le {n w P : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {mem : Mem} {adjOff adjData leftDel rightDel actOff actData : ArrId}
    {partOf : Fin n → Fin P}
    (h : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData P partOf)
    {p₁ p₂ : ℕ} (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ P) :
    mem actOff p₁ ≤ mem actOff p₂ := by
  induction p₂ with
  | zero =>
    have : p₁ = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    by_cases hEq : p₁ = k + 1
    · subst hEq; exact le_refl _
    · exact le_trans (ih (by omega) (by omega)) (h.act_off_mono k (by omega))

/-- If two vertices in the same part `p` are adjacent in `G`, then both are active. -/
theorem LevelPartitionInv.adj_mem_activeSet {n w P : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel actOff actData : ArrId}
    {partOf : Fin n → Fin P}
    (h : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData P partOf)
    {p : Fin P} {v u : Fin n} (hv : partOf v = p) (hu : partOf u = p) (hadj : G.Adj v u) :
    v ∈ activeSet mem leftDel rightDel partOf p ∧
    u ∈ activeSet mem leftDel rightDel partOf p ∧
    ∃ j, mem leftDel v.1 ≤ j ∧ j < mem rightDel v.1 ∧ mem adjData j = u.1 := by
  have hPos : ∀ {a b : Fin n}, partOf a = p → partOf b = p → G.Adj a b →
      ∃ j, mem leftDel a.1 ≤ j ∧ j < mem rightDel a.1 ∧ mem adjData j = b.1 := by
    intro a b ha hb hab
    rcases h.csr.exists_pos_of_adj hab with ⟨j, hj1, hj2, hjb⟩
    have hdb := h.del_bounds a
    by_cases hL : j < mem leftDel a.1
    · rcases h.left_ordered a j hj1 hL with ⟨hlt, hltP⟩
      have hEq : (⟨mem adjData j, hlt⟩ : Fin n) = b := Fin.ext hjb
      rw [hEq, ha, hb] at hltP
      exact absurd hltP (lt_irrefl _)
    · by_cases hR : j < mem rightDel a.1
      · exact ⟨j, by omega, hR, hjb⟩
      · rcases h.right_ordered a j (by omega) hj2 with ⟨hlt, hgtP⟩
        have hEq : (⟨mem adjData j, hlt⟩ : Fin n) = b := Fin.ext hjb
        rw [hEq, ha, hb] at hgtP
        exact absurd hgtP (lt_irrefl _)
  rcases hPos hv hu hadj with ⟨jv, hjv1, hjv2, hjvu⟩
  rcases hPos hu hv hadj.symm with ⟨ju, hju1, hju2, _⟩
  exact ⟨mem_activeSet.mpr ⟨hv, by omega⟩, mem_activeSet.mpr ⟨hu, by omega⟩, jv, hjv1, hjv2, hjvu⟩

/-- Every part `p < P` in `LevelPartitionInv` forms a valid `SubgraphSlice` on its active set. -/
theorem LevelPartitionInv.partSlice {n w P : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {mem : Mem} {adjOff adjData leftDel rightDel actOff actData : ArrId}
    {partOf : Fin n → Fin P}
    (h : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData P partOf)
    (p : Fin P) :
    SubgraphSlice G (activeSet mem leftDel rightDel partOf p) w mem actData adjData leftDel
      rightDel (mem actOff p.1) (mem actOff (p.1 + 1) - mem actOff p.1) := by
  have hMono := h.act_off_mono p.1 p.isLt
  have hAdd : mem actOff p.1 + (mem actOff (p.1 + 1) - mem actOff p.1) = mem actOff (p.1 + 1) :=
    by omega
  refine ⟨fun i hi ↦ h.act_lt p _ (by omega) (by omega),
    fun i₁ h₁ i₂ h₂ hEq ↦ by
      have hInj := h.act_nodup p _ _ (by omega) (by omega) (by omega) (by omega) hEq
      omega,
    fun v ↦ by
      rw [mem_activeSet, ← h.act_mem p v]
      constructor
      · rintro ⟨i, hi1, hi2, hEq⟩
        exact ⟨i - mem actOff p.1, by omega, by rwa [Nat.add_sub_of_le hi1]⟩
      · rintro ⟨i, hi, hEq⟩
        exact ⟨mem actOff p.1 + i, by omega, by omega, hEq⟩,
    fun v _ ↦ by
      have hdb := h.del_bounds v
      have hlt := h.csr.off_lt (show v.1 + 1 ≤ n by omega)
      exact ⟨hdb.2.1, lt_of_le_of_lt hdb.2.2 hlt⟩,
    fun v _ j hj1 hj2 ↦ by
      have hdb := h.del_bounds v
      exact (h.csr.adj_mem v j (le_trans hdb.1 hj1) (lt_of_lt_of_le hj2 hdb.2.2)).1,
    fun v _ j₁ j₂ h1 h2 h3 h4 hEq ↦ by
      have hdb := h.del_bounds v
      exact h.csr.adj_nodup v j₁ j₂ (le_trans hdb.1 h1) (lt_of_lt_of_le h2 hdb.2.2)
        (le_trans hdb.1 h3) (lt_of_lt_of_le h4 hdb.2.2) hEq,
    fun v hv u ↦ by
      rw [mem_activeSet] at hv ⊢
      constructor
      · rintro ⟨⟨huP, _⟩, hadj⟩
        exact (h.adj_mem_activeSet hv.1 huP hadj).2.2
      · rintro ⟨j, hj1, hj2, hju⟩
        have hdb := h.del_bounds v
        have hM := h.csr.adj_mem v j (le_trans hdb.1 hj1) (lt_of_lt_of_le hj2 hdb.2.2)
        have hEqU : (⟨mem adjData j, hM.1⟩ : Fin n) = u := Fin.ext hju
        have hAdj : G.Adj v u := hEqU ▸ hM.2
        rcases h.internal_ordered v j hj1 hj2 with ⟨hlt, hpEq⟩
        have huP : partOf u = p := by
          have hEqU' : (⟨mem adjData j, hlt⟩ : Fin n) = u := Fin.ext hju
          rw [← hEqU', hpEq, hv.1]
        exact ⟨mem_activeSet.mp (h.adj_mem_activeSet hv.1 huP hAdj).2.1, hAdj⟩⟩

/-- Induced edges inside part `p` equal induced edges inside its active set `A_p`. -/
theorem LevelPartitionInv.inducedEdgeCount_eq_active {n w P : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel actOff actData : ArrId}
    {partOf : Fin n → Fin P}
    (h : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData P partOf)
    (p : Fin P) :
    inducedEdgeCount G (partSet partOf p) =
      inducedEdgeCount G (activeSet mem leftDel rightDel partOf p) := by
  have h2A := two_mul_inducedEdgeCount G (partSet partOf p)
  have h2B := two_mul_inducedEdgeCount G (activeSet mem leftDel rightDel partOf p)
  have hSumEq : ∑ v ∈ partSet partOf p, inducedDeg G (partSet partOf p) v =
      ∑ v ∈ activeSet mem leftDel rightDel partOf p,
        inducedDeg G (activeSet mem leftDel rightDel partOf p) v := by
    have hSub : activeSet mem leftDel rightDel partOf p ⊆ partSet partOf p := by
      intro v hv; rw [mem_partSet]; exact (mem_activeSet.mp hv).1
    rw [← Finset.sum_subset hSub]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
      congr 1; ext u
      simp only [Finset.mem_filter, mem_partSet, mem_activeSet]
      constructor
      · rintro ⟨huP, hadj⟩
        exact ⟨mem_activeSet.mp (h.adj_mem_activeSet (mem_activeSet.mp hv).1 huP hadj).2.1, hadj⟩
      · rintro ⟨⟨huP, _⟩, hadj⟩; exact ⟨huP, hadj⟩
    · intro v hvP hvNotA
      rw [inducedDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u huP hadj
      exact hvNotA (h.adj_mem_activeSet (mem_partSet.mp hvP) (mem_partSet.mp huP) hadj).1
  omega

/-- Every active part `p` has at most `2 * m_p` active vertices. -/
theorem LevelPartitionInv.act_card_le_two_mul_edges {n w P : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel actOff actData : ArrId}
    {partOf : Fin n → Fin P}
    (h : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData P partOf)
    (p : Fin P) :
    mem actOff (p.1 + 1) - mem actOff p.1 ≤
      2 * inducedEdgeCount G (activeSet mem leftDel rightDel partOf p) := by
  have hSlice := h.partSlice p
  rw [← hSlice.card_eq, two_mul_inducedEdgeCount]
  calc (activeSet mem leftDel rightDel partOf p).card
      = ∑ _v ∈ activeSet mem leftDel rightDel partOf p, 1 := by simp
    _ ≤ ∑ v ∈ activeSet mem leftDel rightDel partOf p,
          inducedDeg G (activeSet mem leftDel rightDel partOf p) v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hD := hSlice.deg_eq hv
        have hLt := (mem_activeSet.mp hv).2
        omega

/-- Total active vertices across all `P` parts is at most `2 * ∑_p m_p`. -/
theorem LevelPartitionInv.act_end_le_two_mul_sum_edges {n w P : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {mem : Mem} {adjOff adjData leftDel rightDel actOff actData : ArrId}
    {partOf : Fin n → Fin P}
    (h : LevelPartitionInv G w mem adjOff adjData leftDel rightDel actOff actData P partOf) :
    mem actOff P ≤ 2 * ∑ p : Fin P, inducedEdgeCount G (partSet partOf p) := by
  have hTele : ∀ k ≤ P, mem actOff k =
      ∑ p ∈ Finset.range k, (mem actOff (p + 1) - mem actOff p) := by
    intro k hk
    induction k with
    | zero => simp [h.act_off_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hM := h.act_off_mono k (by omega)
      omega
  rw [hTele P (le_refl P), Finset.mul_sum, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpLt := Finset.mem_range.mp hp
  simp only [hpLt, dite_true]
  rw [h.inducedEdgeCount_eq_active ⟨p, hpLt⟩]
  exact h.act_card_le_two_mul_edges ⟨p, hpLt⟩

/-- Sum of induced edge counts across all parts is at most `G.edgeFinset.card`. -/
theorem sum_inducedEdgeCount_partSet_le {n P : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (partOf : Fin n → Fin P) :
    ∑ p : Fin P, inducedEdgeCount G (partSet partOf p) ≤ G.edgeFinset.card := by
  have h2 : 2 * ∑ p : Fin P, inducedEdgeCount G (partSet partOf p) ≤ 2 * G.edgeFinset.card := by
    rw [Finset.mul_sum, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hEq : ∑ p : Fin P, 2 * inducedEdgeCount G (partSet partOf p) =
        ∑ p : Fin P, ∑ v ∈ partSet partOf p, inducedDeg G (partSet partOf p) v :=
      Finset.sum_congr rfl fun p _ ↦ two_mul_inducedEdgeCount G (partSet partOf p)
    rw [hEq]
    calc ∑ p : Fin P, ∑ v ∈ partSet partOf p, inducedDeg G (partSet partOf p) v
        ≤ ∑ p : Fin P, ∑ v ∈ partSet partOf p, G.degree v := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun u hu ↦ ?_
          rw [Finset.mem_filter] at hu
          exact (G.mem_neighborFinset v u).mpr hu.2
      _ = ∑ v : Fin n, G.degree v := by
          have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P)) (partSet partOf) := by
            intro p₁ _ p₂ _ hne
            change Disjoint (partSet partOf p₁) (partSet partOf p₂)
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            rw [mem_partSet] at hv1 hv2
            exact hne (hv1.symm.trans hv2)
          rw [← Finset.sum_biUnion hDisj]
          congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_partSet, exists_eq']
  omega

/-! ### Pure Stable-Partition Bijection Helper -/

/-- Exact bijection properties of the 2-way stable partition of a slice `a[0..k)` by `0/1`
flags `f[0..k)`. -/
private theorem stable_partition_bij {k : ℕ} (a f b : ℕ → ℕ)
    (hf01 : ∀ q < k, f q ≤ 1)
    (h0 : ∀ (p : ℕ) (hp : p < filterCount (fun i ↦ decide (f i = 0)) k),
      b p = a (((List.range k).filter (fun i ↦ decide (f i = 0)))[p]'hp))
    (h1 : ∀ (q : ℕ) (hq : q < filterCount (fun i ↦ decide (f i ≠ 0)) k),
      b (filterCount (fun i ↦ decide (f i = 0)) k + q) =
        a (((List.range k).filter (fun i ↦ decide (f i ≠ 0)))[q]'hq)) :
    let cnt0 := filterCount (fun i ↦ decide (f i = 0)) k
    cnt0 ≤ k ∧
    (∀ r < cnt0, ∃ q < k, f q = 0 ∧ b r = a q) ∧
    (∀ r, cnt0 ≤ r → r < k → ∃ q < k, f q = 1 ∧ b r = a q) ∧
    (∀ q < k, ∃ r < k, b r = a q) ∧
    ((∀ q₁ < k, ∀ q₂ < k, a q₁ = a q₂ → q₁ = q₂) →
      ∀ r₁ < k, ∀ r₂ < k, b r₁ = b r₂ → r₁ = r₂) := by
  set P0 : ℕ → Bool := fun i ↦ decide (f i = 0)
  set P1 : ℕ → Bool := fun i ↦ decide (f i ≠ 0)
  have hP1Not : P1 = fun i ↦ !P0 i := by
    funext i; simp only [P0, P1]; by_cases h : f i = 0 <;> simp [h]
  have hSum : filterCount P0 k + filterCount P1 k = k := by
    rw [hP1Not]; exact filterCount_add_not P0 k
  have hLe : filterCount P0 k ≤ k := by omega
  have hL0 : ((List.range k).filter P0).length = filterCount P0 k := rfl
  have hL1 : ((List.range k).filter P1).length = filterCount P1 k := rfl
  have hPart0 : ∀ r < filterCount P0 k, ∃ q < k, f q = 0 ∧ b r = a q := by
    intro r hr
    let q := ((List.range k).filter P0)[r]'hr
    have hMem : q ∈ (List.range k).filter P0 := List.getElem_mem hr
    rw [List.mem_filter, List.mem_range] at hMem
    exact ⟨q, hMem.1, by simpa [P0] using hMem.2, h0 r hr⟩
  have hPart1 : ∀ r, filterCount P0 k ≤ r → r < k → ∃ q < k, f q = 1 ∧ b r = a q := by
    intro r hr1 hr2
    have hqLt : r - filterCount P0 k < filterCount P1 k := by omega
    let q := ((List.range k).filter P1)[r - filterCount P0 k]'hqLt
    have hMem : q ∈ (List.range k).filter P1 := List.getElem_mem hqLt
    rw [List.mem_filter, List.mem_range] at hMem
    have hne0 : f q ≠ 0 := by simpa [P1] using hMem.2
    have hle1 := hf01 q hMem.1
    have hEq := h1 (r - filterCount P0 k) hqLt
    rw [Nat.add_sub_of_le hr1] at hEq
    exact ⟨q, hMem.1, by omega, hEq⟩
  have hSurj : ∀ q < k, ∃ r < k, b r = a q := by
    intro q hq
    by_cases hf : f q = 0
    · have hMem : q ∈ (List.range k).filter P0 := by
        rw [List.mem_filter, List.mem_range]; exact ⟨hq, by simp [P0, hf]⟩
      rcases List.getElem_of_mem hMem with ⟨r, hr, hreq⟩
      exact ⟨r, by rw [hL0] at hr; omega, by rw [h0 r hr, hreq]⟩
    · have hMem : q ∈ (List.range k).filter P1 := by
        rw [List.mem_filter, List.mem_range]; exact ⟨hq, by simp [P1, hf]⟩
      rcases List.getElem_of_mem hMem with ⟨j, hj, hjeq⟩
      exact ⟨filterCount P0 k + j, by rw [hL1] at hj; omega, by rw [h1 j hj, hjeq]⟩
  have hInj : (∀ q₁ < k, ∀ q₂ < k, a q₁ = a q₂ → q₁ = q₂) →
      ∀ r₁ < k, ∀ r₂ < k, b r₁ = b r₂ → r₁ = r₂ := by
    intro haInj r₁ hr₁ r₂ hr₂ hEq
    have hNodup0 : ((List.range k).filter P0).Nodup := List.nodup_range.filter P0
    have hNodup1 : ((List.range k).filter P1).Nodup := List.nodup_range.filter P1
    by_cases h10 : r₁ < filterCount P0 k <;> by_cases h20 : r₂ < filterCount P0 k
    · have hA := h0 r₁ h10; have hB := h0 r₂ h20
      rw [hA, hB] at hEq
      have hMem1 : ((List.range k).filter P0)[r₁]'h10 ∈ (List.range k).filter P0 :=
        List.getElem_mem h10
      have hMem2 : ((List.range k).filter P0)[r₂]'h20 ∈ (List.range k).filter P0 :=
        List.getElem_mem h20
      rw [List.mem_filter, List.mem_range] at hMem1 hMem2
      have hQeq := haInj _ hMem1.1 _ hMem2.1 hEq
      exact (List.Nodup.getElem_inj_iff hNodup0).mp hQeq
    · rcases hPart0 r₁ h10 with ⟨q₁, hq1, hf1, hb1⟩
      rcases hPart1 r₂ (by omega) hr₂ with ⟨q₂, hq2, hf2, hb2⟩
      have hQeq := haInj q₁ hq1 q₂ hq2 (hb1.symm.trans (hEq.trans hb2))
      subst hQeq; omega
    · rcases hPart1 r₁ (by omega) hr₁ with ⟨q₁, hq1, hf1, hb1⟩
      rcases hPart0 r₂ h20 with ⟨q₂, hq2, hf2, hb2⟩
      have hQeq := haInj q₁ hq1 q₂ hq2 (hb1.symm.trans (hEq.trans hb2))
      subst hQeq; omega
    · have hj1 : r₁ - filterCount P0 k < filterCount P1 k := by omega
      have hj2 : r₂ - filterCount P0 k < filterCount P1 k := by omega
      have hA := h1 (r₁ - filterCount P0 k) hj1
      have hB := h1 (r₂ - filterCount P0 k) hj2
      rw [Nat.add_sub_of_le (by omega : filterCount P0 k ≤ r₁)] at hA
      rw [Nat.add_sub_of_le (by omega : filterCount P0 k ≤ r₂)] at hB
      rw [hA, hB] at hEq
      have hMem1 : ((List.range k).filter P1)[r₁ - filterCount P0 k]'hj1 ∈
          (List.range k).filter P1 := List.getElem_mem hj1
      have hMem2 : ((List.range k).filter P1)[r₂ - filterCount P0 k]'hj2 ∈
          (List.range k).filter P1 := List.getElem_mem hj2
      rw [List.mem_filter, List.mem_range] at hMem1 hMem2
      have hQeq := haInj _ hMem1.1 _ hMem2.1 hEq
      have hSubEq := (List.Nodup.getElem_inj_iff hNodup1).mp hQeq
      omega
  exact ⟨hLe, hPart0, hPart1, hSurj, hInj⟩

/-! ### Per-Vertex Internal Adjacency Partition (`aggSplitVertexAdjProg`) -/

/-- Phase 1 of `aggSplitVertexAdjProg`: reads `ld = leftDel[v]`, `deg = rightDel[v] - ld`, and
allocates `nbrs[q] = adjData[ld + q]` (`arr 10`) and `flgs[q] = sideArr[nbrs[q]]` (`arr 11`). -/
private def aggSplitVertexPrepProg : PRAMProg :=
  .seq (.setReg 8 (.load 2 (.reg 14))) <|
  .seq (.setReg 9 (.sub (.load 3 (.reg 14)) (.reg 8))) <|
  .seq (.allocFill 10 15 (.reg 9) (.load 1 (.add (.reg 8) (.reg 15)))) <|
  .allocFill 11 15 (.reg 9) (.load 6 (.load 10 (.reg 15)))

/-- Phase 2 of `aggSplitVertexAdjProg`: stably partitions `nbrs` by `flgs`, writes the result back
into `adjData[ld .. ld + deg)`, and updates `leftDel[v]` or `rightDel[v]` to `ld + cnt0`. -/
private def aggSplitVertexApplyProg : PRAMProg :=
  .seq (.call [.reg 9] [10, 11] [10] [12] partitionProg) <|
  .seq (.parWrite 15 (.reg 9) (.const 1) 1 (.add (.reg 8) (.reg 15)) (.load 12 (.reg 15))) <|
  .ifNz (.load 6 (.reg 14))
    (.parWrite 15 (.const 1) (.const 1) 2 (.reg 14) (.add (.reg 8) (.reg 10)))
    (.parWrite 15 (.const 1) (.const 1) 3 (.reg 14) (.add (.reg 8) (.reg 10)))

/-- Per-vertex CREW subroutine partitioning active vertex `v = env 14`'s internal adjacency slice
`adjData[leftDel[v]..rightDel[v])` by `sideArr[u] ∈ {0, 1}` and updating `leftDel[v]` /
`rightDel[v]`.
Arrays: `arr 1 = adjData`, `arr 2 = leftDel`, `arr 3 = rightDel`, `arr 6 = sideArr`. -/
def aggSplitVertexAdjProg : PRAMProg :=
  .seq aggSplitVertexPrepProg aggSplitVertexApplyProg

private theorem eval_aggSplitVertexPrepProg {w n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Finset (Fin n)} {s : PRAMState} {v : Fin n}
    (he14 : s.env 14 = v.1)
    (hBound : 16 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ reg ∈ [1, 2, 3, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hDel : s.mem (s.arrEnv 2) v.1 ≤ s.mem (s.arrEnv 3) v.1 ∧
      s.mem (s.arrEnv 3) v.1 ≤ 2 * G.edgeFinset.card)
    (hAdj : ∀ j, s.mem (s.arrEnv 2) v.1 ≤ j → j < s.mem (s.arrEnv 3) v.1 →
      ∃ hu : s.mem (s.arrEnv 1) j < n, (⟨s.mem (s.arrEnv 1) j, hu⟩ : Fin n) ∈ A)
    (hSide01 : ∀ u ∈ A, s.mem (s.arrEnv 6) u.1 ≤ 1) :
    let ld := s.mem (s.arrEnv 2) v.1
    let deg := s.mem (s.arrEnv 3) v.1 - ld
    ∃ s' W D R T,
      Eval .crew w aggSplitVertexPrepProg s s' W D R T ∧
      s'.scope = s.scope ∧ s'.nextArr = s.nextArr + 2 ∧
      s'.env 14 = v.1 ∧ s'.env 8 = ld ∧ s'.env 9 = deg ∧
      (∀ reg ∈ [1, 2, 3, 6], s'.arrEnv reg = s.arrEnv reg) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 10) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 11) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 10) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 11) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ q < deg, s'.mem (s'.arrEnv 10) q = s.mem (s.arrEnv 1) (ld + q)) ∧
      (∀ q < deg, s'.mem (s'.arrEnv 11) q =
        s.mem (s.arrEnv 6) (s.mem (s.arrEnv 1) (ld + q))) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 1 ∧ ld ≤ p.2 ∧ p.2 < ld + deg) ∨
        p = (s.arrEnv 2, v.1) ∨
        p = (s.arrEnv 3, v.1) ∨
        (p.1 = s.arrEnv 6 ∧ ∃ u ∈ A, p.2 = u.1) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 20 * (deg + 1) ∧ D ≤ 25 := by
  intro ld deg
  have hvLt : v.1 < n := v.isLt
  have hldLt : ld < 2 ^ w := by omega
  have hrdLt : s.mem (s.arrEnv 3) v.1 < 2 ^ w := by omega
  let s1 := s.setReg 8 ld
  have hE1 : Eval .crew w (.setReg 8 (.load 2 (.reg 14))) s s1 2 2
      (fun p ↦ p = (s.arrEnv 2, v.1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he14]; omega))
        (by simpa [he14] using hldLt))
      (by simp [he14, ld])
      (by funext p; simp [he14])
  let s2 := s1.setReg 9 deg
  have hE2 : Eval .crew w (.setReg 9 (.sub (.load 3 (.reg 14)) (.reg 8))) s1 s2 4 4
      (fun p ↦ p = (s.arrEnv 3, v.1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load (WExpr.fits_reg (by simp [s1, he14]; omega))
          (by simpa [s1, he14] using hrdLt))
        (WExpr.fits_reg (by simp [s1]; omega)))
      (by simp [s1, he14, deg, ld])
      (by funext p; simp [s1, he14])
  let a10 : ArrId := s2.nextArr :: s2.scope
  let eNbr : WExpr := .load 1 (.add (.reg 8) (.reg 15))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 10) (var := 15)
      (lenExpr := .reg 9) (initExpr := eNbr) (s := s2)
      (WExpr.fits_reg (by simp [s2, s1]; omega))
      (fun q hq ↦ by
        have hqd : q < deg := by simpa [s2, s1] using hq
        have hAd := hAdj (ld + q) (by omega) (by omega)
        refine ⟨by omega, WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by simp [s2, s1]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp [s2, s1]; omega))
          (by
            simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s2, s1,
                PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
                Function.update_self, Function.update_of_ne (by decide : (8 : ℕ) ≠ 15),
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 9)]
            have := hAd.1; omega)⟩) with ⟨mem3, hE3, hw3, ho3⟩
  let s3 : PRAMState :=
    { s2 with mem := mem3, arrEnv := Function.update s2.arrEnv 10 a10, nextArr := s2.nextArr + 1 }
  have hs3_m6 : ∀ j, mem3 (s.arrEnv 6) j = s.mem (s.arrEnv 6) j := fun j ↦
    ho3 _ j (Or.inl (AllocUnder.ne_of_not (hFresh 6 (by decide)) (AllocUnder.self s.scope _)))
  have hs3_m10 : ∀ q < deg, mem3 a10 q = s.mem (s.arrEnv 1) (ld + q) := fun q hq ↦ by
    have hw := hw3 q (by simpa [s2, s1] using hq)
    simpa [a10, eNbr, s2, s1] using hw
  let a11 : ArrId := s3.nextArr :: s3.scope
  let eFlg : WExpr := .load 6 (.load 10 (.reg 15))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 11) (var := 15)
      (lenExpr := .reg 9) (initExpr := eFlg) (s := s3)
      (WExpr.fits_reg (by simp [s3, s2, s1]; omega))
      (fun q hq ↦ by
        have hqd : q < deg := by simpa [s3, s2, s1] using hq
        rcases hAdj (ld + q) (by omega) (by omega) with ⟨huLt, huA⟩
        have hS := hSide01 _ huA
        have hL10 : (WExpr.load 10 (.reg 15)).eval w s3.mem s3.arrEnv
            (Function.update s3.env 15 q) = s.mem (s.arrEnv 1) (ld + q) := by
          simp [s3, hs3_m10 q hqd]
        refine ⟨by omega, WExpr.fits_load
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, s3, Function.update_self, hs3_m10 q hqd]; omega))
          (by
            rw [hL10]
            simp only [s3, s2, s1, PRAMState.setReg_arrEnv,
                Function.update_of_ne (by decide : (6 : ℕ) ≠ 10), hs3_m6]
            exact lt_of_le_of_lt hS (by omega))⟩) with ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := mem4, arrEnv := Function.update s3.arrEnv 11 a11, nextArr := s3.nextArr + 1 }
  have hConsNe : a10 ≠ a11 := fun hEq ↦ by
    have h1 := (List.cons.inj hEq).1
    change s.nextArr = s.nextArr + 1 at h1; omega
  have hs4_m10 : ∀ q < deg, s4.mem a10 q = s.mem (s.arrEnv 1) (ld + q) := fun q hq ↦
    (ho4 a10 q (Or.inl hConsNe)).trans (hs3_m10 q hq)
  have hs4_m11 : ∀ q < deg, s4.mem a11 q = s.mem (s.arrEnv 6) (s.mem (s.arrEnv 1) (ld + q)) :=
    fun q hq ↦ by
      have hw := hw4 q (by simpa [s3, s2, s1] using hq)
      simpa [s4, a11, eFlg, s3, s2, s1, hs3_m10 q hq, hs3_m6] using hw
  have hC3 : eNbr.cost = 4 := by decide
  have hC4 : eFlg.cost = 3 := by decide
  have hL3 : (WExpr.reg 9).eval w s2.mem s2.arrEnv s2.env = deg := by
    simp [s2]
  have hL4 : (WExpr.reg 9).eval w s3.mem s3.arrEnv s3.env = deg := by
    simp [s3, s2]
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)),
    rfl, rfl,
    by simp [s4, s3, s2, s1, he14],
    by simp [s4, s3, s2, s1],
    by simp [s4, s3, s2],
    fun reg hreg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl <;> simp [s4, s3, s2, s1],
    by simpa [s4, s3, s2, s1, a10] using AllocUnder.self s.scope s.nextArr,
    by simpa [s4, s3, s2, s1, a11] using
      AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)),
    by
      change ¬ AllocUnder s.scope (s.nextArr + 2) (s.nextArr :: s.scope)
      exact not_allocUnder_cons_of_lt (by omega),
    by
      change ¬ AllocUnder s.scope (s.nextArr + 2) ((s.nextArr + 1) :: s.scope)
      exact not_allocUnder_cons_of_lt (by omega),
    fun aid j hAu ↦
      (ho4 aid j (Or.inl (AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))))).trans
        (ho3 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)))),
    fun q hq ↦ by simpa [s4, s3] using hs4_m10 q hq,
    fun q hq ↦ by simpa [s4] using hs4_m11 q hq,
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · exact False.elim h
      · exact False.elim h
      · rw [h.1]; exact AllocUnder.self s.scope s.nextArr
      · rw [h.1]; exact AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)),
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases h with hr | ⟨q, hq, hri⟩
        · exact False.elim hr
        · have hqd : q < deg := by simpa [s2, s1] using hq
          simp only [eNbr, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
              WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (8 : ℕ) ≠ 15),
              Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), s2, s1, PRAMState.setReg_mem,
              PRAMState.setReg_env, PRAMState.setReg_arrEnv, false_or] at hri
          left; rw [hri]; exact ⟨rfl, by omega, by omega⟩
      · rcases h with hr | ⟨q, hq, hri⟩
        · exact False.elim hr
        · have hqd : q < deg := by simpa [s3, s2, s1] using hq
          simp only [eFlg, WExpr.reads_reg, WExpr.reads_load, WExpr.eval_reg, WExpr.eval_load,
              Function.update_self, s3, s2, s1, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
              Function.update_of_ne (by decide : (6 : ℕ) ≠ 10), false_or] at hri
          rcases hri with h10 | h6
          · right; right; right; right
            rw [h10]; exact AllocUnder.self s.scope s.nextArr
          · right; right; right; left
            rw [h6, hs3_m10 q hqd]
            rcases hAdj (ld + q) (by omega) (by omega) with ⟨huLt, huA⟩
            exact ⟨rfl, ⟨s.mem (s.arrEnv 1) (ld + q), huLt⟩, huA, rfl⟩,
    by rw [hL3, hL4, hC3, hC4]; simp; omega,
    by rw [hC3, hC4]; simp⟩

private theorem eval_aggSplitVertexApplyProg {w n ld deg : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Finset (Fin n)} {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    {v : Fin n}
    (hw : 4 ≤ w) (hvA : v ∈ A) (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (hBound : 16 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he14 : s.env 14 = v.1) (he8 : s.env 8 = ld) (he9 : s.env 9 = deg)
    (hDelB : ld + deg ≤ 2 * G.edgeFinset.card)
    (hDisj : ∀ a ∈ [1, 2, 3], ∀ b ∈ [1, 2, 3, 6], a ≠ b → s.arrEnv a ≠ s.arrEnv b)
    (hFresh : ∀ reg ∈ [1, 2, 3, 6, 10, 11], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hAlloc10 : AllocUnder sc baseNext (s.arrEnv 10) ∧ AllocUnder sc baseNext (s.arrEnv 11))
    (hNbrEq : ∀ q < deg, s.mem (s.arrEnv 10) q = s.mem (s.arrEnv 1) (ld + q))
    (hFlgEq : ∀ q < deg, s.mem (s.arrEnv 11) q =
      s.mem (s.arrEnv 6) (s.mem (s.arrEnv 1) (ld + q)))
    (hAdj : ∀ j, ld ≤ j → j < ld + deg →
      ∃ hu : s.mem (s.arrEnv 1) j < n, (⟨s.mem (s.arrEnv 1) j, hu⟩ : Fin n) ∈ A)
    (hAdjNodup : ∀ j₁ j₂, ld ≤ j₁ → j₁ < ld + deg → ld ≤ j₂ → j₂ < ld + deg →
      s.mem (s.arrEnv 1) j₁ = s.mem (s.arrEnv 1) j₂ → j₁ = j₂)
    (hSide01 : ∀ u ∈ A, s.mem (s.arrEnv 6) u.1 ≤ 1) :
    ∃ s' W D R T, ∃ mid : ℕ,
      Eval .crew w aggSplitVertexApplyProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr < s'.nextArr ∧
      ld ≤ mid ∧ mid ≤ ld + deg ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 1 → aid ≠ s.arrEnv 2 →
        aid ≠ s.arrEnv 3 → s'.mem aid j = s.mem aid j) ∧
      (∀ j, (j < ld ∨ ld + deg ≤ j) → s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j) ∧
      (∀ j, j ≠ v.1 → s'.mem (s.arrEnv 2) j = s.mem (s.arrEnv 2) j) ∧
      (∀ j, j ≠ v.1 → s'.mem (s.arrEnv 3) j = s.mem (s.arrEnv 3) j) ∧
      (∀ j, ld ≤ j → j < mid →
        ∃ j', ld ≤ j' ∧ j' < ld + deg ∧
          s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
          s.mem (s.arrEnv 6) (s'.mem (s.arrEnv 1) j) = 0) ∧
      (∀ j, mid ≤ j → j < ld + deg →
        ∃ j', ld ≤ j' ∧ j' < ld + deg ∧
          s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
          s.mem (s.arrEnv 6) (s'.mem (s.arrEnv 1) j) = 1) ∧
      (∀ j', ld ≤ j' → j' < ld + deg →
        ∃ j, ld ≤ j ∧ j < ld + deg ∧ s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
      (∀ j₁ j₂, ld ≤ j₁ → j₁ < ld + deg → ld ≤ j₂ → j₂ < ld + deg →
        s'.mem (s.arrEnv 1) j₁ = s'.mem (s.arrEnv 1) j₂ → j₁ = j₂) ∧
      (s.mem (s.arrEnv 6) v.1 = 0 →
        s'.mem (s.arrEnv 2) v.1 = s.mem (s.arrEnv 2) v.1 ∧ s'.mem (s.arrEnv 3) v.1 = mid) ∧
      (s.mem (s.arrEnv 6) v.1 ≠ 0 →
        s'.mem (s.arrEnv 2) v.1 = mid ∧ s'.mem (s.arrEnv 3) v.1 = s.mem (s.arrEnv 3) v.1) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 1 ∧ ld ≤ p.2 ∧ p.2 < ld + deg) ∨
        p = (s.arrEnv 2, v.1) ∨
        p = (s.arrEnv 3, v.1) ∨
        AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → p = (s.arrEnv 6, v.1) ∨ AllocUnder sc baseNext p.1) ∧
      W ≤ 460 * (deg + 1) ∧ D ≤ 230 * (Nat.clog 2 deg + 1) := by
  have hvLt : v.1 < n := v.isLt
  -- Step 1: call `partitionProg` on `(deg, arr 10, arr 11)` → `(env 10 = cnt0, arr 12 = partArr)`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 9].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([10, 11].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = deg := he9
  have hsc1_a0 : sc1.arrEnv 0 = s.arrEnv 10 := rfl
  have hsc1_a1 : sc1.arrEnv 1 = s.arrEnv 11 := rfl
  rcases eval_partitionProg (w := w) (s := sc1) hw (by rw [hsc1_0]; omega)
      (fun hA ↦ hFresh 10 (by decide) (AllocUnder.of_child (hsc1_a0 ▸ hA)))
      (fun hA ↦ hFresh 11 (by decide) (AllocUnder.of_child (hsc1_a1 ▸ hA)))
      (fun q hq ↦ by
        rw [hsc1_0] at hq; rw [hsc1_a0]; change s.mem (s.arrEnv 10) q < 2 ^ w
        rw [hNbrEq q hq]; have := (hAdj (ld + q) (by omega) (by omega)).1; omega)
      (fun q hq ↦ by
        rw [hsc1_0] at hq; rw [hsc1_a1]; change s.mem (s.arrEnv 11) q ≤ 1
        rw [hFlgEq q hq]
        rcases hAdj (ld + q) (by omega) (by omega) with ⟨_, huA⟩
        exact hSide01 _ huA) with
    ⟨sb1, W1, D1, R1, T1, hEb1, _, _, hsb1A0, hTb1, hRb1, hCnt0, hPart0, hPart1, hW1, hD1⟩
  rw [hsc1_0, hsc1_a1] at hCnt0
  rw [hsc1_0, hsc1_a0, hsc1_a1] at hPart0 hPart1
  rw [hsc1_0] at hW1 hD1
  have hCall1 : Eval .crew w (.call [.reg 9] [10, 11] [10] [12] partitionProg) s _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he9]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [10] ((List.range 1).map sb1.env)
      arrEnv := writeRegs s.arrEnv [12] ((List.range 1).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb1 fun hT ↦
      hAu (AllocUnder.of_child (hTb1 aid j hT))
  let cnt0 := filterCount (fun i ↦ decide (s.mem (s.arrEnv 11) i = 0)) deg
  let partArr : ArrId := sb1.arrEnv 0
  have hPartAlloc : AllocUnder sc baseNext partArr :=
    hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hsb1A0)
  have hs1_e8 : s1.env 8 = ld := by simp [s1, he8]
  have hs1_e9 : s1.env 9 = deg := by simp [s1, he9]
  have hs1_e10 : s1.env 10 = cnt0 := by simp [s1, sc1, hCnt0, cnt0]
  have hs1_e14 : s1.env 14 = v.1 := by simp [s1, he14]
  have hs1_a1 : s1.arrEnv 1 = s.arrEnv 1 := by simp [s1]
  have hs1_a2 : s1.arrEnv 2 = s.arrEnv 2 := by simp [s1]
  have hs1_a3 : s1.arrEnv 3 = s.arrEnv 3 := by simp [s1]
  have hs1_a6 : s1.arrEnv 6 = s.arrEnv 6 := by simp [s1]
  have hs1_a12 : s1.arrEnv 12 = partArr := by simp [s1, partArr]
  -- Apply `stable_partition_bij`
  have hBij := stable_partition_bij (k := deg)
    (fun q ↦ s.mem (s.arrEnv 10) q) (fun q ↦ s.mem (s.arrEnv 11) q) (fun r ↦ sb1.mem partArr r)
    (fun q hq ↦ by
      rw [hFlgEq q hq]
      rcases hAdj (ld + q) (by omega) (by omega) with ⟨_, huA⟩
      exact hSide01 _ huA)
    hPart0 hPart1
  rcases hBij with ⟨hCnt0Le, hB0, hB1, hBSurj, hBInj⟩
  have hBInj' : ∀ r₁ < deg, ∀ r₂ < deg, sb1.mem partArr r₁ = sb1.mem partArr r₂ → r₁ = r₂ :=
    hBInj fun q₁ hq1 q₂ hq2 hEq ↦ by
      rw [hNbrEq q₁ hq1, hNbrEq q₂ hq2] at hEq
      have := hAdjNodup (ld + q₁) (ld + q₂) (by omega) (by omega) (by omega) (by omega) hEq
      omega
  have hPartFit : ∀ r < deg, sb1.mem partArr r < 2 ^ w := fun r hr ↦ by
    by_cases hr0 : r < cnt0
    · rcases hB0 r hr0 with ⟨q, hq, _, hEq⟩
      rw [hEq, hNbrEq q hq]; have := (hAdj (ld + q) (by omega) (by omega)).1; omega
    · rcases hB1 r (by omega) hr with ⟨q, hq, _, hEq⟩
      rw [hEq, hNbrEq q hq]; have := (hAdj (ld + q) (by omega) (by omega)).1; omega
  -- Step 2: write `partArr[0..deg)` back into `adjData[ld .. ld + deg)`
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 9)
      (condExpr := .const 1) (arrReg := 1) (idxExpr := .add (.reg 8) (.reg 15))
      (valExpr := .load 12 (.reg 15)) (s := s1)
      (WExpr.fits_reg (by rw [hs1_e9]; omega))
      (fun r hr ↦ by
        have hrd : r < deg := by simpa [hs1_e9] using hr
        refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨
          WExpr.fits_add (WExpr.fits_reg (by simp [hs1_e8]; omega))
            (WExpr.fits_reg (by simp; omega)) (by simp [hs1_e8]; omega),
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs1_a12]; exact hPartFit r hrd)⟩⟩)
      (fun r₁ _ r₂ _ _ _ hEq ↦ by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hs1_e8] at hEq
        omega) with ⟨mem2, hE2, hw2, ho2⟩
  let s2 : PRAMState := { s1 with mem := mem2 }
  have hs2_m6 : s2.mem (s2.arrEnv 6) v.1 = s.mem (s.arrEnv 6) v.1 := by
    rw [show s2.arrEnv 6 = s.arrEnv 6 from hs1_a6]
    change mem2 (s.arrEnv 6) v.1 = _
    rw [ho2 (s.arrEnv 6) v.1
      (Or.inl (hs1_a1 ▸ (hDisj 1 (by decide) 6 (by decide) (by omega)).symm))]
    exact hs1_pres _ v.1 (hFresh 6 (by decide))
  have hs2_m2 : ∀ j, s2.mem (s.arrEnv 2) j = s.mem (s.arrEnv 2) j := fun j ↦
    (ho2 _ j (Or.inl (hs1_a1 ▸ (hDisj 1 (by decide) 2 (by decide) (by omega)).symm))).trans
      (hs1_pres _ j (hFresh 2 (by decide)))
  have hs2_m3 : ∀ j, s2.mem (s.arrEnv 3) j = s.mem (s.arrEnv 3) j := fun j ↦
    (ho2 _ j (Or.inl (hs1_a1 ▸ (hDisj 1 (by decide) 3 (by decide) (by omega)).symm))).trans
      (hs1_pres _ j (hFresh 3 (by decide)))
  have hs2_m1_in : ∀ r < deg, mem2 (s.arrEnv 1) (ld + r) = sb1.mem partArr r := fun r hr ↦ by
    have hw := hw2 r (by simpa [hs1_e9] using hr) (by simp)
    simpa [hs1_e8, hs1_a1, hs1_a12] using hw
  have hs2_m1_out : ∀ j, (j < ld ∨ ld + deg ≤ j) → mem2 (s.arrEnv 1) j = s.mem (s.arrEnv 1) j :=
    fun j hj ↦ (ho2 (s.arrEnv 1) j (Or.inr fun r hr _ hIdx ↦ by
      have hrd : r < deg := by simpa [hs1_e9] using hr
      simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
          Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hs1_e8] at hIdx
      omega)).trans (hs1_pres _ j (hFresh 1 (by decide)))
  -- Step 3: update `leftDel[v]` (if `sideArr[v] ≠ 0`) or `rightDel[v]` (if `sideArr[v] = 0`)
  have hCondFit : (WExpr.load 6 (.reg 14)).Fits w s2.mem s2.arrEnv s2.env :=
    WExpr.fits_load (WExpr.fits_reg (by rw [show s2.env 14 = v.1 from hs1_e14]; omega))
      (by
        simp only [WExpr.eval_reg, show s2.env 14 = v.1 from hs1_e14, hs2_m6]
        have := hSide01 v hvA; omega)
  have hCondEv : (WExpr.load 6 (.reg 14)).eval w s2.mem s2.arrEnv s2.env =
      s.mem (s.arrEnv 6) v.1 := by
    simp only [WExpr.eval_reg, WExpr.eval_load, show s2.env 14 = v.1 from hs1_e14, hs2_m6]
  have hWrite1 : ∀ (arrR : ℕ), arrR = 2 ∨ arrR = 3 →
      ∃ mem3, Eval .crew w
          (.parWrite 15 (.const 1) (.const 1) arrR (.reg 14) (.add (.reg 8) (.reg 10)))
          s2 { s2 with mem := mem3 } 7 7
          (fun _ ↦ False) (fun p ↦ p = (s2.arrEnv arrR, v.1)) ∧
        mem3 (s2.arrEnv arrR) v.1 = ld + cnt0 ∧
        (∀ aid j, aid ≠ s2.arrEnv arrR ∨ j ≠ v.1 → mem3 aid j = mem2 aid j) := by
    intro arrR hArrR
    rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .const 1)
        (condExpr := .const 1) (arrReg := arrR) (idxExpr := .reg 14)
        (valExpr := .add (.reg 8) (.reg 10)) (s := s2) (WExpr.fits_const (by omega))
        (fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨
            WExpr.fits_reg (by simp [s2, hs1_e14]; omega),
            WExpr.fits_add (WExpr.fits_reg (by simp [s2, hs1_e8]; omega))
              (WExpr.fits_reg (by simp [s2, hs1_e10]; omega))
              (by simp [s2, hs1_e8, hs1_e10]; omega)⟩⟩)
        (fun i₁ h1 i₂ h2 _ _ _ ↦ by simp at h1 h2; omega) with
      ⟨mem3, hE3, hw3, ho3⟩
    have hR3 : (fun p ↦ WExpr.Reads w s2.mem s2.arrEnv s2.env (.const 1) p ∨
        ∃ i < (WExpr.const 1).eval w s2.mem s2.arrEnv s2.env,
          WExpr.Reads w s2.mem s2.arrEnv (Function.update s2.env 15 i) (.const 1) p ∨
            (WExpr.const 1).eval w s2.mem s2.arrEnv (Function.update s2.env 15 i) ≠ 0 ∧
            (WExpr.Reads w s2.mem s2.arrEnv (Function.update s2.env 15 i) (.reg 14) p ∨
             WExpr.Reads w s2.mem s2.arrEnv (Function.update s2.env 15 i)
               (.add (.reg 8) (.reg 10)) p)) = fun _ ↦ False := by
      funext p; simp
    have hT3 : (fun p ↦ p.1 = s2.arrEnv arrR ∧
        ∃ i < (WExpr.const 1).eval w s2.mem s2.arrEnv s2.env,
          (WExpr.const 1).eval w s2.mem s2.arrEnv (Function.update s2.env 15 i) ≠ 0 ∧
          (WExpr.reg 14).eval w s2.mem s2.arrEnv (Function.update s2.env 15 i) = p.2) =
        fun p ↦ p = (s2.arrEnv arrR, v.1) := by
      funext ⟨a, j⟩; apply propext
      simp only [WExpr.eval_const, WExpr.eval_reg, Nat.lt_one_iff, ne_eq, one_ne_zero,
          not_false_eq_true, true_and, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15),
          show s2.env 14 = v.1 from hs1_e14, exists_eq_left, Prod.mk.injEq, eq_comm (a := v.1)]
    have hW3 : (WExpr.const 1).cost + max 1 ((WExpr.const 1).eval w s2.mem s2.arrEnv s2.env) *
        (1 + (WExpr.const 1).cost + (WExpr.reg 14).cost + (WExpr.add (.reg 8) (.reg 10)).cost) =
        7 := by simp
    have hD3 : (WExpr.const 1).cost + 1 + (WExpr.const 1).cost + (WExpr.reg 14).cost +
        (WExpr.add (.reg 8) (.reg 10)).cost = 7 := by simp
    rw [hR3, hT3, hW3, hD3] at hE3
    refine ⟨mem3, hE3, ?_, fun aid j hne ↦ ho3 aid j (by
      rcases hne with ha | hj
      · exact Or.inl ha
      · exact Or.inr fun i hi _ hIdx ↦ hj (by
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15),
              show s2.env 14 = v.1 from hs1_e14] at hIdx
          exact hIdx.symm))⟩
    have hw := hw3 0 (by simp) (by simp)
    simpa [s2, hs1_e8, hs1_e10, hs1_e14] using hw
  have hStep3 : ∃ mem3 T3,
      Eval .crew w (.ifNz (.load 6 (.reg 14))
        (.parWrite 15 (.const 1) (.const 1) 2 (.reg 14) (.add (.reg 8) (.reg 10)))
        (.parWrite 15 (.const 1) (.const 1) 3 (.reg 14) (.add (.reg 8) (.reg 10))))
        s2 { s2 with mem := mem3 } 9 9 (fun p ↦ p = (s.arrEnv 6, v.1)) T3 ∧
      (∀ aid j, aid ≠ s.arrEnv 2 → aid ≠ s.arrEnv 3 → mem3 aid j = mem2 aid j) ∧
      (∀ j, j ≠ v.1 → mem3 (s.arrEnv 2) j = mem2 (s.arrEnv 2) j) ∧
      (∀ j, j ≠ v.1 → mem3 (s.arrEnv 3) j = mem2 (s.arrEnv 3) j) ∧
      (s.mem (s.arrEnv 6) v.1 = 0 →
        mem3 (s.arrEnv 2) v.1 = s.mem (s.arrEnv 2) v.1 ∧ mem3 (s.arrEnv 3) v.1 = ld + cnt0) ∧
      (s.mem (s.arrEnv 6) v.1 ≠ 0 →
        mem3 (s.arrEnv 2) v.1 = ld + cnt0 ∧ mem3 (s.arrEnv 3) v.1 = s.mem (s.arrEnv 3) v.1) ∧
      (∀ p, T3 p → p = (s.arrEnv 2, v.1) ∨ p = (s.arrEnv 3, v.1)) := by
    have hRcond : (fun p ↦ WExpr.Reads w s2.mem s2.arrEnv s2.env (.load 6 (.reg 14)) p ∨ False) =
        fun p ↦ p = (s.arrEnv 6, v.1) := by
      funext p; simp [show s2.arrEnv 6 = s.arrEnv 6 from hs1_a6, show s2.env 14 = v.1 from hs1_e14]
    by_cases hSv : s.mem (s.arrEnv 6) v.1 = 0
    · rcases hWrite1 3 (Or.inr rfl) with ⟨mem3, hE3, hw3, ho3⟩
      have hIf := Eval.ifNz_false (pThen := .parWrite 15 (.const 1) (.const 1) 2 (.reg 14)
        (.add (.reg 8) (.reg 10))) hCondFit (by rw [hCondEv]; exact hSv) hE3
      rw [hRcond] at hIf
      have hC : (WExpr.load 6 (.reg 14)).cost + 7 = 9 := by decide
      rw [hC] at hIf
      refine ⟨mem3, _, hIf,
        fun aid j _ h3 ↦ ho3 aid j (Or.inl (hs1_a3 ▸ h3)),
        fun j _ ↦ ho3 _ j (Or.inl (hs1_a3 ▸ (hDisj 2 (by decide) 3 (by decide) (by omega)))),
        fun j hj ↦ ho3 _ j (Or.inr hj),
        fun _ ↦ ⟨(ho3 _ v.1 (Or.inl (hs1_a3 ▸
          (hDisj 2 (by decide) 3 (by decide) (by omega))))).trans (hs2_m2 v.1),
          by rw [← hs1_a3]; exact hw3⟩,
        fun hne ↦ absurd hSv hne,
        fun p hp ↦ Or.inr (by rw [hp, show s2.arrEnv 3 = s.arrEnv 3 from hs1_a3])⟩
    · rcases hWrite1 2 (Or.inl rfl) with ⟨mem3, hE3, hw3, ho3⟩
      have hIf := Eval.ifNz_true (pElse := .parWrite 15 (.const 1) (.const 1) 3 (.reg 14)
        (.add (.reg 8) (.reg 10))) hCondFit (by rw [hCondEv]; exact hSv) hE3
      rw [hRcond] at hIf
      have hC : (WExpr.load 6 (.reg 14)).cost + 7 = 9 := by decide
      rw [hC] at hIf
      refine ⟨mem3, _, hIf,
        fun aid j h2 _ ↦ ho3 aid j (Or.inl (hs1_a2 ▸ h2)),
        fun j hj ↦ ho3 _ j (Or.inr hj),
        fun j _ ↦ ho3 _ j (Or.inl (hs1_a2 ▸ (hDisj 3 (by decide) 2 (by decide) (by omega)))),
        fun h0 ↦ absurd h0 hSv,
        fun _ ↦ ⟨by rw [← hs1_a2]; exact hw3,
          (ho3 _ v.1 (Or.inl (hs1_a2 ▸ (hDisj 3 (by decide) 2 (by decide) (by omega))))).trans
            (hs2_m3 v.1)⟩,
        fun p hp ↦ Or.inl (by rw [hp, show s2.arrEnv 2 = s.arrEnv 2 from hs1_a2])⟩
  rcases hStep3 with ⟨mem3, T3, hE3, ho3_other, ho3_2, ho3_3, hDel0, hDel1, hT3⟩
  let s3 : PRAMState := { s2 with mem := mem3 }
  have hs3_m1 : ∀ j, mem3 (s.arrEnv 1) j = mem2 (s.arrEnv 1) j := fun j ↦
    ho3_other (s.arrEnv 1) j (hDisj 1 (by decide) 2 (by decide) (by omega))
      (hDisj 1 (by decide) 3 (by decide) (by omega))
  have hL2 : (WExpr.reg 9).eval w s1.mem s1.arrEnv s1.env = deg := hs1_e9
  have hC2 : (WExpr.add (.reg 8) (.reg 15)).cost = 3 := by decide
  have hV2 : (WExpr.load 12 (.reg 15)).cost = 2 := by decide
  refine ⟨s3, _, _, _, _, ld + cnt0,
    Eval.seq hCall1 (Eval.seq hE2 hE3), hsc, by change s.nextArr < s.nextArr + 1; omega,
    by omega, by omega,
    fun aid j hAu h1 h2 h3 ↦
      (ho3_other aid j h2 h3).trans ((ho2 aid j (Or.inl (hs1_a1 ▸ h1))).trans (hs1_pres aid j hAu)),
    fun j hj ↦ (hs3_m1 j).trans (hs2_m1_out j hj),
    fun j hj ↦ (ho3_2 j hj).trans (hs2_m2 j),
    fun j hj ↦ (ho3_3 j hj).trans (hs2_m3 j),
    fun j hj1 hj2 ↦ by
      rcases hB0 (j - ld) (by omega) with ⟨q, hq, hf0, hEq⟩
      have hM : mem3 (s.arrEnv 1) j = s.mem (s.arrEnv 1) (ld + q) := by
        rw [hs3_m1 j, show j = ld + (j - ld) by omega, hs2_m1_in (j - ld) (by omega), hEq,
          hNbrEq q hq]
      refine ⟨ld + q, by omega, by omega, hM, ?_⟩
      change s.mem (s.arrEnv 6) (mem3 (s.arrEnv 1) j) = 0
      rw [hM, ← hFlgEq q hq]; exact hf0,
    fun j hj1 hj2 ↦ by
      rcases hB1 (j - ld) (by omega) (by omega) with ⟨q, hq, hf1, hEq⟩
      have hM : mem3 (s.arrEnv 1) j = s.mem (s.arrEnv 1) (ld + q) := by
        rw [hs3_m1 j, show j = ld + (j - ld) by omega, hs2_m1_in (j - ld) (by omega), hEq,
          hNbrEq q hq]
      refine ⟨ld + q, by omega, by omega, hM, ?_⟩
      change s.mem (s.arrEnv 6) (mem3 (s.arrEnv 1) j) = 1
      rw [hM, ← hFlgEq q hq]; exact hf1,
    fun j' hj1 hj2 ↦ by
      rcases hBSurj (j' - ld) (by omega) with ⟨r, hr, hEq⟩
      refine ⟨ld + r, by omega, by omega, ?_⟩
      change mem3 (s.arrEnv 1) (ld + r) = _
      rw [hs3_m1, hs2_m1_in r hr, hEq, hNbrEq (j' - ld) (by omega), Nat.add_sub_of_le hj1],
    fun j₁ j₂ h1 h2 h3 h4 hEq ↦ by
      change mem3 (s.arrEnv 1) j₁ = mem3 (s.arrEnv 1) j₂ at hEq
      rw [hs3_m1 j₁, hs3_m1 j₂, show j₁ = ld + (j₁ - ld) by omega,
        show j₂ = ld + (j₂ - ld) by omega, hs2_m1_in (j₁ - ld) (by omega),
        hs2_m1_in (j₂ - ld) (by omega)] at hEq
      have := hBInj' (j₁ - ld) (by omega) (j₂ - ld) (by omega) hEq
      omega,
    hDel0, hDel1,
    fun p hp ↦ by
      rcases hp with h | h | h
      · exact Or.inr (Or.inr (Or.inr
          (hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child (hTb1 p.1 p.2 h)))))
      · rcases h with ⟨ha, r, hr, _, hIdx⟩
        have hrd : r < deg := by simpa [hs1_e9] using hr
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hs1_e8] at hIdx
        exact Or.inl ⟨ha.trans hs1_a1, by omega, by omega⟩
      · rcases hT3 p h with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3)),
    fun p hp ↦ by
      rcases hp with h | h | h
      · rcases h with ⟨e, he, hr⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr
        · rcases hRb1 p.1 p.2 hrc with ⟨ha, _⟩ | ⟨ha, _⟩ | hAu
          · right; rw [ha, hsc1_a0]; exact hAlloc10.1
          · right; rw [ha, hsc1_a1]; exact hAlloc10.2
          · right; exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hAu)
      · rcases h with hr | ⟨_, _, hc | ⟨_, hi | hv⟩⟩
        · exact False.elim hr
        · exact False.elim hc
        · exact False.elim (WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hi)
        · simp only [WExpr.reads_reg, WExpr.reads_load, hs1_a12, false_or] at hv
          right; rw [hv]; exact hPartAlloc
      · exact Or.inl h,
    by
      rw [hL2, hC2, hV2]
      simp; omega,
    by
      rw [hC2, hV2]
      simp; omega⟩

/-- Full specification of `aggSplitVertexAdjProg`: stably partitions active vertex `v`'s internal
adjacency slice by `sideArr` and updates `leftDel[v]` or `rightDel[v]` in `O(deg + 1)` work and
`O(log deg + 1)` depth on a CREW PRAM. -/
theorem eval_aggSplitVertexAdjProg {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} {s : PRAMState} {v : Fin n}
    (hw : 4 ≤ w) (hvA : v ∈ A) (he14 : s.env 14 = v.1)
    (hBound : 16 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hDisj : ∀ a ∈ [1, 2, 3], ∀ b ∈ [1, 2, 3, 6], a ≠ b → s.arrEnv a ≠ s.arrEnv b)
    (hFresh : ∀ reg ∈ [1, 2, 3, 6], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hDel : s.mem (s.arrEnv 2) v.1 ≤ s.mem (s.arrEnv 3) v.1 ∧
      s.mem (s.arrEnv 3) v.1 ≤ 2 * G.edgeFinset.card)
    (hAdj : ∀ j, s.mem (s.arrEnv 2) v.1 ≤ j → j < s.mem (s.arrEnv 3) v.1 →
      ∃ hu : s.mem (s.arrEnv 1) j < n, (⟨s.mem (s.arrEnv 1) j, hu⟩ : Fin n) ∈ A)
    (hAdjNodup : ∀ j₁ j₂, s.mem (s.arrEnv 2) v.1 ≤ j₁ → j₁ < s.mem (s.arrEnv 3) v.1 →
      s.mem (s.arrEnv 2) v.1 ≤ j₂ → j₂ < s.mem (s.arrEnv 3) v.1 →
      s.mem (s.arrEnv 1) j₁ = s.mem (s.arrEnv 1) j₂ → j₁ = j₂)
    (hSide01 : ∀ u ∈ A, s.mem (s.arrEnv 6) u.1 ≤ 1) :
    let ld := s.mem (s.arrEnv 2) v.1
    let rd := s.mem (s.arrEnv 3) v.1
    let deg := rd - ld
    ∃ s' W D R T, ∃ mid : ℕ,
      Eval .crew w aggSplitVertexAdjProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      ld ≤ mid ∧ mid ≤ rd ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → aid ≠ s.arrEnv 1 → aid ≠ s.arrEnv 2 →
        aid ≠ s.arrEnv 3 → s'.mem aid j = s.mem aid j) ∧
      (∀ j, (j < ld ∨ rd ≤ j) → s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j) ∧
      (∀ j, j ≠ v.1 → s'.mem (s.arrEnv 2) j = s.mem (s.arrEnv 2) j) ∧
      (∀ j, j ≠ v.1 → s'.mem (s.arrEnv 3) j = s.mem (s.arrEnv 3) j) ∧
      (∀ j, ld ≤ j → j < mid →
        ∃ j', ld ≤ j' ∧ j' < rd ∧
          s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
          s.mem (s.arrEnv 6) (s'.mem (s.arrEnv 1) j) = 0) ∧
      (∀ j, mid ≤ j → j < rd →
        ∃ j', ld ≤ j' ∧ j' < rd ∧
          s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
          s.mem (s.arrEnv 6) (s'.mem (s.arrEnv 1) j) = 1) ∧
      (∀ j', ld ≤ j' → j' < rd →
        ∃ j, ld ≤ j ∧ j < rd ∧ s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
      (∀ j₁ j₂, ld ≤ j₁ → j₁ < rd → ld ≤ j₂ → j₂ < rd →
        s'.mem (s.arrEnv 1) j₁ = s'.mem (s.arrEnv 1) j₂ → j₁ = j₂) ∧
      (s.mem (s.arrEnv 6) v.1 = 0 →
        s'.mem (s.arrEnv 2) v.1 = ld ∧ s'.mem (s.arrEnv 3) v.1 = mid) ∧
      (s.mem (s.arrEnv 6) v.1 ≠ 0 →
        s'.mem (s.arrEnv 2) v.1 = mid ∧ s'.mem (s.arrEnv 3) v.1 = rd) ∧
      (∀ p, T p →
        (p.1 = s.arrEnv 1 ∧ ld ≤ p.2 ∧ p.2 < rd) ∨
        p = (s.arrEnv 2, v.1) ∨
        p = (s.arrEnv 3, v.1) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 1 ∧ ld ≤ p.2 ∧ p.2 < rd) ∨
        p = (s.arrEnv 2, v.1) ∨
        p = (s.arrEnv 3, v.1) ∨
        (p.1 = s.arrEnv 6 ∧ ∃ u ∈ A, p.2 = u.1) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 480 * (deg + 1) ∧ D ≤ 260 * (Nat.clog 2 deg + 1) := by
  intro ld rd deg
  have hRdEq : ld + deg = rd := by omega
  rcases eval_aggSplitVertexPrepProg (w := w) (G := G) (A := A) (s := s) (v := v)
      he14 hBound hFresh hDel hAdj hSide01 with
    ⟨s1, W1, D1, R1, T1, hE1, hs1Sc, hs1Nx, hs1_14, hs1_8, hs1_9, hs1_a, hs1_A10, hs1_A11,
      hs1_F10, hs1_F11, hs1_pres, hs1_10, hs1_11, hT1, hR1, hW1, hD1⟩
  have hs1_m : ∀ reg ∈ [1, 2, 3, 6], ∀ j, s1.mem (s1.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ by rw [hs1_a reg hreg]; exact hs1_pres _ j (hFresh reg hreg)
  rcases eval_aggSplitVertexApplyProg (w := w) (n := n) (ld := ld) (deg := deg) (G := G) (A := A)
      (s := s1) (sc := s.scope) (baseNext := s.nextArr) (v := v)
      hw hvA hs1Sc (by omega) hBound hs1_14 hs1_8 hs1_9 (by omega)
      (fun a ha b hb hab ↦ by
        have ha4 : a ∈ [1, 2, 3, 6] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
          rcases ha with rfl | rfl | rfl <;> simp
        rw [hs1_a a ha4, hs1_a b hb]; exact hDisj a ha b hb hab)
      (fun reg hreg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hs1_a 1 (by decide)]
          exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a 2 (by decide)]
          exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a 3 (by decide)]
          exact fun hA ↦ hFresh 3 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · rw [hs1_a 6 (by decide)]
          exact fun hA ↦ hFresh 6 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA))
        · exact hs1_F10
        · exact hs1_F11)
      ⟨hs1_A10, hs1_A11⟩
      (fun q hq ↦ by rw [hs1_10 q hq, hs1_m 1 (by decide)])
      (fun q hq ↦ by rw [hs1_11 q hq, hs1_m 1 (by decide), hs1_m 6 (by decide)])
      (fun j h1 h2 ↦ by rw [hs1_m 1 (by decide)]; exact hAdj j h1 (by omega))
      (fun j₁ j₂ h1 h2 h3 h4 hEq ↦ by
        rw [hs1_m 1 (by decide), hs1_m 1 (by decide)] at hEq
        exact hAdjNodup j₁ j₂ h1 (by omega) h3 (by omega) hEq)
      (fun u hu ↦ by rw [hs1_m 6 (by decide)]; exact hSide01 u hu) with
    ⟨s2, W2, D2, R2, T2, mid, hE2, hs2Sc, hs2Nx, hMid1, hMid2, hs2_pres, hs2_m1o, hs2_m2o,
      hs2_m3o, hs2_0, hs2_1, hs2_surj, hs2_nodup, hs2_d0, hs2_d1, hT2, hR2, hW2, hD2⟩
  rw [hRdEq] at hMid2
  rw [hs1_a 1 (by decide), hRdEq] at hs2_m1o hs2_surj hs2_nodup
  rw [hs1_a 2 (by decide)] at hs2_m2o
  rw [hs1_a 3 (by decide)] at hs2_m3o
  rw [hs1_a 1 (by decide), hs1_a 6 (by decide), hRdEq] at hs2_0 hs2_1
  rw [hs1_a 2 (by decide), hs1_a 3 (by decide), hs1_a 6 (by decide)] at hs2_d0 hs2_d1
  rw [hs1_a 1 (by decide), hs1_a 2 (by decide), hs1_a 3 (by decide), hRdEq] at hT2
  rw [hs1_a 6 (by decide)] at hR2
  have hm1 : ∀ j, s1.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j := fun j ↦
    hs1_pres _ j (hFresh 1 (by decide))
  have hm2 : ∀ j, s1.mem (s.arrEnv 2) j = s.mem (s.arrEnv 2) j := fun j ↦
    hs1_pres _ j (hFresh 2 (by decide))
  have hm3 : ∀ j, s1.mem (s.arrEnv 3) j = s.mem (s.arrEnv 3) j := fun j ↦
    hs1_pres _ j (hFresh 3 (by decide))
  have hm6 : ∀ j, s1.mem (s.arrEnv 6) j = s.mem (s.arrEnv 6) j := fun j ↦
    hs1_pres _ j (hFresh 6 (by decide))
  refine ⟨s2, _, _, _, _, mid, Eval.seq hE1 hE2, hs2Sc, by omega, hMid1, hMid2,
    fun aid j hAu h1 h2 h3 ↦
      (hs2_pres aid j (fun hA ↦ hAu (AllocUnder.mono (by omega) (hs1Sc ▸ hA)))
        (by rw [hs1_a 1 (by decide)]; exact h1) (by rw [hs1_a 2 (by decide)]; exact h2)
        (by rw [hs1_a 3 (by decide)]; exact h3)).trans (hs1_pres aid j hAu),
    fun j hj ↦ (hs2_m1o j hj).trans (hm1 j),
    fun j hj ↦ (hs2_m2o j hj).trans (hm2 j),
    fun j hj ↦ (hs2_m3o j hj).trans (hm3 j),
    fun j h1 h2 ↦ by
      rcases hs2_0 j h1 h2 with ⟨j', h1', h2', hEq, hS0⟩
      exact ⟨j', h1', h2', hEq.trans (hm1 j'), (hm6 _).symm.trans hS0⟩,
    fun j h1 h2 ↦ by
      rcases hs2_1 j h1 h2 with ⟨j', h1', h2', hEq, hS1⟩
      exact ⟨j', h1', h2', hEq.trans (hm1 j'), (hm6 _).symm.trans hS1⟩,
    fun j' h1 h2 ↦ by
      rcases hs2_surj j' h1 h2 with ⟨j, h1', h2', hEq⟩
      exact ⟨j, h1', h2', hEq.trans (hm1 j')⟩,
    hs2_nodup,
    fun h0 ↦ by
      have h := hs2_d0 ((hm6 v.1).trans h0)
      exact ⟨h.1.trans (hm2 v.1), h.2⟩,
    fun hne ↦ by
      have h := hs2_d1 (by rw [hm6 v.1]; exact hne)
      exact ⟨h.1, h.2.trans (hm3 v.1)⟩,
    fun p hp ↦ by
      rcases hp with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (hT1 p h1)))
      · exact hT2 p h2,
    fun p hp ↦ by
      rcases hp with h1 | h2
      · rw [hRdEq] at hR1; exact hR1 p h1
      · rcases hR2 p h2 with h6 | hA
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Prod.fst h6, v, hvA,
            congrArg Prod.snd h6⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hA))),
    by omega, by omega⟩


end Papers.arxiv_2608_08296
