module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anagha Khiste, Ganesh Tarte, Vinayak Joshi,
   "A Proof of the Conjecture on complemented zero-divisor graphs of semigroups",
   arXiv:2604.15535, https://arxiv.org/abs/2604.15535. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15535.Neighborhoods

import PaperLib.GroupTheory.Semigroup.ZeroDivisorCore

/-!
# Isomorphism Characterization for Uniquely Complemented Zero-Divisor Graphs

Final stage of the formalization of `arXiv:2604.15535` (*A Proof of the Conjecture on
complemented zero-divisor graphs of semigroups*, Anagha Khiste, Ganesh Tarte, and Vinayak Joshi):

1. **DeMeyer–DeMeyer properties**: preconnectedness (and connectedness under nonempty vertex set),
   diameter bounds (`ediam ≤ 3` and `diam ≤ 3`), cycle-core decomposition into $3$- and $4$-cycles
   with pendant degree-$1$ non-core leaves, and closed-neighborhood covering for arbitrary
   non-adjacent vertex pairs.
2. **Global partition into strata `A_k`**:
   `Papers.arxiv_2604_15535.neighborSet_subset_biUnion_strataSet`
   and walk induction along preconnectedness yield
   `Papers.arxiv_2604_15535.biUnion_strataSet_eq_univ`, proving every vertex of `G(S)` lies in a
   unique stratum `A_k` (`1 ≤ k ≤ n - 1`), is multiplicatively idempotent, represents a unique
   nonempty proper subset `Papers.arxiv_2604_15535.vertexFinset` of `Fin n`, has finite
   neighborhood of size `2 ^ k - 1`, and satisfies `Finite (nonZeroZeroDivisors S)` with
   `Nat.card (nonZeroZeroDivisors S) = 2 ^ n - 2`.
3. **Graph and semigroup isomorphisms**: explicit graph isomorphism
   `Papers.arxiv_2604_15535.powersetGraphIso` identifying `zeroDivisorGraph S` with
   `zeroDivisorGraph (InfSemigroup (Set (Fin n)))` (`a i ↦ {i}`, `b i ↦ {i}ᶜ`,
   `∏_{r ∈ I} b r ↦ (I : Set (Fin n))ᶜ`), proving the graph-isomorphism conclusion for `Fin n`,
   for `Fin (cliqueNum G)`, and for arbitrary `[Finite X]` of cardinality `n`, together with the
   explicit semigroup isomorphism `Papers.arxiv_2604_15535.powersetMulEquiv` onto
   `InfSemigroup (Set X)` under $S = V(G(S)) \cup \{0, 1\}$.
4. **Joint non-vacuity and sharpness witnesses**: unital power-set witnesses for all `n ≥ 3`,
   strictly non-unital witnesses `Semigroup.NonUnitalPowerset (Fin 3)`, and sharpness showing the
   extra unital condition $S = V(G(S)) \cup \{0, 1\}$ is essential for semigroup isomorphism.

## Main declarations

- `Papers.arxiv_2604_15535.neighborSet_union_subset_closedNeighborSet_of_not_adj`
- `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties`
- `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties_connected`
- `Papers.arxiv_2604_15535.neighborSet_subset_biUnion_strataSet`
- `Papers.arxiv_2604_15535.biUnion_strataSet_eq_univ`
- `Papers.arxiv_2604_15535.exists_mem_strataSet_of_nonZeroZeroDivisors`
- `Papers.arxiv_2604_15535.existsUnique_finset_of_nonZeroZeroDivisors`
- `Papers.arxiv_2604_15535.mul_self_of_nonZeroZeroDivisors`
- `Papers.arxiv_2604_15535.degree_mem_strataSet_eq`
- `Papers.arxiv_2604_15535.natCard_strataSet_eq`
- `Papers.arxiv_2604_15535.vertexFinset`, `Papers.arxiv_2604_15535.vertexFinset_eq_iff`
- `Papers.arxiv_2604_15535.finite_nonZeroZeroDivisors`,
  `Papers.arxiv_2604_15535.natCard_nonZeroZeroDivisors_eq`
- `Papers.arxiv_2604_15535.powersetGraphIso`,
  `Papers.arxiv_2604_15535.powersetGraphIso_symm_finsetProd`,
  `Papers.arxiv_2604_15535.powersetGraphIso_symm_singleton`,
  `Papers.arxiv_2604_15535.powersetGraphIso_symm_complement`
- `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_fin`
- `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_cliqueNum`
- `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_of_card`
- `Papers.arxiv_2604_15535.eq_zero_or_one_or_mem_nonZeroZeroDivisors_of_univ_eq`
- `Papers.arxiv_2604_15535.powersetMulEquiv`,
  `Papers.arxiv_2604_15535.powersetMulEquiv_symm_zero`,
  `Papers.arxiv_2604_15535.powersetMulEquiv_symm_one`,
  `Papers.arxiv_2604_15535.powersetMulEquiv_symm_vertex`
- `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_fin_of_union`
- `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_of_card_of_union`
- `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_of_commMonoidWithZero`
- `Papers.arxiv_2604_15535.infSemigroup_fin_witness`
- `Papers.arxiv_2604_15535.nonUnitalPowerset_fin_three_witness`
- `Papers.arxiv_2604_15535.nonUnitalPowerset_not_mulEquiv_infSemigroup`

## Source correspondence

`Proof_of_-_Conjucture_3_17_April-2026.tex` (compiled lines 1–963):
- Section 1, Conjecture `\ref{c3}`:
  `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_cliqueNum`.
- Section 2, Theorem `\ref{2.1}`:
  `Papers.arxiv_2604_15535.neighborSet_union_subset_closedNeighborSet_of_not_adj`,
  `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties`,
  `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties_connected`.
- Section 2, Observation `(13)`:
  `Papers.arxiv_2604_15535.neighborSet_subset_biUnion_strataSet`,
  `Papers.arxiv_2604_15535.biUnion_strataSet_eq_univ`,
  `Papers.arxiv_2604_15535.exists_mem_strataSet_of_nonZeroZeroDivisors`,
  `Papers.arxiv_2604_15535.existsUnique_finset_of_nonZeroZeroDivisors`,
  `Papers.arxiv_2604_15535.mul_self_of_nonZeroZeroDivisors`,
  `Papers.arxiv_2604_15535.degree_mem_strataSet_eq`,
  `Papers.arxiv_2604_15535.natCard_strataSet_eq`,
  `Papers.arxiv_2604_15535.finite_nonZeroZeroDivisors`,
  `Papers.arxiv_2604_15535.natCard_nonZeroZeroDivisors_eq`.
- Section 2, Theorem `\ref{2.2}`: `Papers.arxiv_2604_15535.powersetGraphIso`,
  `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_fin`,
  `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_of_card`,
  `Papers.arxiv_2604_15535.powersetMulEquiv`,
  `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_fin_of_union`,
  `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_of_card_of_union`,
  `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_of_commMonoidWithZero`.
-/

public section

namespace Papers.arxiv_2604_15535

open Semigroup

section DeMeyerSummary

variable (S : Type*) [SemigroupWithZero S] [IsMulCommutative S]

/-- Closed-neighborhood covering property for any pair of non-adjacent vertices (allowing `x = y`)
in `Semigroup.zeroDivisorGraph S`. -/
theorem neighborSet_union_subset_closedNeighborSet_of_not_adj
    {x y : Semigroup.nonZeroZeroDivisors S}
    (hnadj : ¬ (Semigroup.zeroDivisorGraph S).Adj x y) :
    ∃ z : Semigroup.nonZeroZeroDivisors S,
      (Semigroup.zeroDivisorGraph S).neighborSet x ∪
          (Semigroup.zeroDivisorGraph S).neighborSet y ⊆
        (Semigroup.zeroDivisorGraph S).closedNeighborSet z := by
  by_cases hxy : x = y
  · subst hxy
    rw [Set.union_self]
    exact ⟨x, SimpleGraph.neighborSet_subset_closedNeighborSet _ x⟩
  · exact Semigroup.exists_neighborSet_union_subset_closedNeighborSet hxy hnadj

/-- Combined DeMeyer–DeMeyer structural properties of `Semigroup.zeroDivisorGraph S` for any
commutative semigroup with zero `S`. -/
theorem demeyer_zeroDivisorGraph_properties :
    let G := Semigroup.zeroDivisorGraph S
    G.Preconnected ∧
      (G.ediam ≤ 3 ∧ G.diam ≤ 3) ∧
      ((∃ (u : Semigroup.nonZeroZeroDivisors S) (w : G.Walk u u), w.IsCycle) →
        (G.coreSet =
          ⋃ (u : Semigroup.nonZeroZeroDivisors S) (w : G.Walk u u)
            (_ : w.IsCycle ∧ (w.length = 3 ∨ w.length = 4)), {v | v ∈ w.support}) ∧
          (∀ ⦃u v : G.coreSet⦄, G.core.Adj u v →
            ∃ w : G.Walk u.1 u.1,
              w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) ∧ s(u.1, v.1) ∈ w.edges) ∧
          ∀ a ∉ G.coreSet,
            (∃! b, b ∈ G.coreSet ∧ G.neighborSet a = {b}) ∧
              Nat.card (G.neighborSet a) = 1 ∧
              ∀ [Fintype (G.neighborSet a)], G.degree a = 1) ∧
      ∀ ⦃x y : Semigroup.nonZeroZeroDivisors S⦄, ¬ G.Adj x y →
        ∃ z : Semigroup.nonZeroZeroDivisors S,
          G.neighborSet x ∪ G.neighborSet y ⊆ G.closedNeighborSet z := by
  dsimp only
  refine ⟨zeroDivisorGraph_preconnected S,
    ⟨zeroDivisorGraph_ediam_le_three S, zeroDivisorGraph_diam_le_three S⟩,
    fun hcyc ↦ ?_, fun x y hna ↦ neighborSet_union_subset_closedNeighborSet_of_not_adj S hna⟩
  have hcore : (Semigroup.zeroDivisorGraph S).coreSet.Nonempty :=
    (SimpleGraph.nonempty_coreSet_iff _).mpr hcyc
  refine ⟨coreSet_eq_biUnion_triangle_or_fourCycle S,
    fun _ _ huv ↦ exists_triangle_or_fourCycle_of_core_adj S huv, fun a ha ↦
    ⟨existsUnique_adj_coreSet_of_notMem_coreSet S hcore ha,
      natCard_neighborSet_eq_one_of_notMem_coreSet S hcore ha, ?_⟩⟩
  intro _
  exact degree_eq_one_of_notMem_coreSet S hcore ha

/-- Connected variant of `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties` when
`Semigroup.nonZeroZeroDivisors S` is nonempty. -/
theorem demeyer_zeroDivisorGraph_properties_connected
    [Nonempty (Semigroup.nonZeroZeroDivisors S)] :
    let G := Semigroup.zeroDivisorGraph S
    G.Connected ∧
      (G.ediam ≤ 3 ∧ G.diam ≤ 3) ∧
      ((∃ (u : Semigroup.nonZeroZeroDivisors S) (w : G.Walk u u), w.IsCycle) →
        (G.coreSet =
          ⋃ (u : Semigroup.nonZeroZeroDivisors S) (w : G.Walk u u)
            (_ : w.IsCycle ∧ (w.length = 3 ∨ w.length = 4)), {v | v ∈ w.support}) ∧
          (∀ ⦃u v : G.coreSet⦄, G.core.Adj u v →
            ∃ w : G.Walk u.1 u.1,
              w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) ∧ s(u.1, v.1) ∈ w.edges) ∧
          ∀ a ∉ G.coreSet,
            (∃! b, b ∈ G.coreSet ∧ G.neighborSet a = {b}) ∧
              Nat.card (G.neighborSet a) = 1 ∧
              ∀ [Fintype (G.neighborSet a)], G.degree a = 1) ∧
      ∀ ⦃x y : Semigroup.nonZeroZeroDivisors S⦄, ¬ G.Adj x y →
        ∃ z : Semigroup.nonZeroZeroDivisors S,
          G.neighborSet x ∪ G.neighborSet y ⊆ G.closedNeighborSet z := by
  obtain ⟨_, hdiam, hcore, hcov⟩ := demeyer_zeroDivisorGraph_properties S
  exact ⟨zeroDivisorGraph_connected S, hdiam, hcore, hcov⟩

end DeMeyerSummary

section GlobalPartition

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

private lemma mem_biUnion_strataSet_of_walk
    (U : Set (Semigroup.nonZeroZeroDivisors S))
    (hclosed : ∀ x ∈ U, (Semigroup.zeroDivisorGraph S).neighborSet x ⊆ U)
    {u v : Semigroup.nonZeroZeroDivisors S}
    (w : (Semigroup.zeroDivisorGraph S).Walk u v) (hu : u ∈ U) :
    v ∈ U := by
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu hadj)

/-- Every neighbor of a vertex in `⋃ k ∈ Finset.Icc 1 (n - 1), strataSet b k` remains in that
union. -/
theorem neighborSet_subset_biUnion_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ ⋃ k ∈ Finset.Icc 1 (n - 1),
      strataSet (fun r ↦ huniq.complement (a r)) k) :
    (Semigroup.zeroDivisorGraph S).neighborSet x ⊆
      ⋃ k ∈ Finset.Icc 1 (n - 1),
        strataSet (fun r ↦ huniq.complement (a r)) k := by
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_Icc] at hx
  obtain ⟨k, ⟨hk1, hk2⟩, hxk⟩ := hx
  rw [neighborSet_mem_strataSet_eq_biUnion_layerNeighborSet huniq hclique hn a ha hk1 hk2 hxk]
  intro y hy
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_range, Finset.mem_Icc] at hy ⊢
  obtain ⟨j, hj, hy_layer⟩ := hy
  refine ⟨n - k + j, ⟨by omega, by omega⟩, ?_⟩
  exact (mem_layerNeighborSet_iff.mp hy_layer).1

/-- The strata `strataSet b k` (`1 ≤ k ≤ n - 1`) cover the entire vertex set of
`Semigroup.zeroDivisorGraph S`. -/
theorem biUnion_strataSet_eq_univ
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a)) :
    (⋃ k ∈ Finset.Icc 1 (n - 1),
        strataSet (fun r ↦ huniq.complement (a r)) k) = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  let U : Set (Semigroup.nonZeroZeroDivisors S) :=
    ⋃ k ∈ Finset.Icc 1 (n - 1), strataSet (fun r ↦ huniq.complement (a r)) k
  let x₀ : Semigroup.nonZeroZeroDivisors S := a ⟨0, by omega⟩
  have hx₀ : x₀ ∈ U := by
    refine Set.mem_iUnion₂.mpr ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, ?_⟩
    exact clique_mem_strataSet_pred huniq hclique hn a ha ⟨0, by omega⟩
  obtain ⟨w⟩ := zeroDivisorGraph_preconnected S x₀ y
  exact mem_biUnion_strataSet_of_walk U
    (fun _ hx ↦ neighborSet_subset_biUnion_strataSet huniq hclique hn a ha hx) w hx₀

/-- Every vertex of `Semigroup.zeroDivisorGraph S` belongs to `strataSet b k` for some
`k ∈ Finset.Icc 1 (n - 1)`. -/
theorem exists_mem_strataSet_of_nonZeroZeroDivisors
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    ∃ k ∈ Finset.Icc 1 (n - 1),
      x ∈ strataSet (fun r ↦ huniq.complement (a r)) k := by
  have hx : x ∈ ⋃ k ∈ Finset.Icc 1 (n - 1),
      strataSet (fun r ↦ huniq.complement (a r)) k := by
    rw [biUnion_strataSet_eq_univ huniq hclique hn a ha]
    exact Set.mem_univ x
  simpa only [Set.mem_iUnion, exists_prop] using hx

/-- Every vertex `x : Semigroup.nonZeroZeroDivisors S` is represented by a unique nonempty proper
subset `I ⊂ Fin n` as `∏ r ∈ I, b r`. -/
theorem existsUnique_finset_of_nonZeroZeroDivisors
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    ∃! I : Finset (Fin n), ∃ hI : I.Nonempty, I ≠ Finset.univ ∧
      x.1 = Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI := by
  obtain ⟨k, hk, hx_k⟩ :=
    exists_mem_strataSet_of_nonZeroZeroDivisors huniq hclique hn a ha x
  rw [Finset.mem_Icc] at hk
  obtain ⟨I, hI, hI_card, hxI⟩ := mem_strataSet_iff.mp hx_k
  have hI_nu : I ≠ Finset.univ := fun hu ↦ by
    have hc := congrArg Finset.card hu
    rw [hI_card, Finset.card_fin] at hc
    omega
  refine ⟨I, ⟨hI, hI_nu, hxI⟩, ?_⟩
  rintro J ⟨hJ, _, hxJ⟩
  exact finsetProd_complement_injective huniq hclique hn a ha hJ hI (hxJ.symm.trans hxI)

/-- Every vertex of `Semigroup.zeroDivisorGraph S` is multiplicatively idempotent
(`x.1 * x.1 = x.1`). -/
theorem mul_self_of_nonZeroZeroDivisors
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    x.1 * x.1 = x.1 := by
  obtain ⟨k, _, hxk⟩ :=
    exists_mem_strataSet_of_nonZeroZeroDivisors huniq hclique hn a ha x
  exact mul_self_of_mem_strataSet huniq hclique hn a ha hxk

/-- Unified degree formula `degree x = 2 ^ k - 1` for every `x ∈ strataSet b k`
(`1 ≤ k ≤ n - 1`). -/
theorem degree_mem_strataSet_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k)
    [Fintype ((Semigroup.zeroDivisorGraph S).neighborSet x)] :
    (Semigroup.zeroDivisorGraph S).degree x = 2 ^ k - 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact (natCard_neighborSet_mem_strataSet_eq huniq hclique hn a ha hk1 hk2 hx).2

/-- Canonical nonempty proper subset `vertexFinset ... x ⊂ Fin n` whose product of `b r`
equals `x.1`. -/
noncomputable def vertexFinset
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) : Finset (Fin n) :=
  (existsUnique_finset_of_nonZeroZeroDivisors huniq hclique hn a ha x).choose

/-- `vertexFinset ... x` is nonempty. -/
theorem vertexFinset_nonempty
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    (vertexFinset huniq hclique hn a ha x).Nonempty :=
  (existsUnique_finset_of_nonZeroZeroDivisors huniq hclique hn a ha x).choose_spec.1.choose

/-- `vertexFinset ... x` is a proper subset of `Fin n`. -/
theorem vertexFinset_ne_univ
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    vertexFinset huniq hclique hn a ha x ≠ Finset.univ :=
  (existsUnique_finset_of_nonZeroZeroDivisors huniq hclique hn a ha x).choose_spec.1.choose_spec.1

/-- Product representation `∏ r ∈ vertexFinset ... x, b r = x.1`. -/
theorem finsetProd_vertexFinset_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1)
      (vertexFinset huniq hclique hn a ha x)
      (vertexFinset_nonempty huniq hclique hn a ha x) = x.1 :=
  (existsUnique_finset_of_nonZeroZeroDivisors huniq hclique hn a ha x)
    |>.choose_spec.1.choose_spec.2.symm

/-- Uniqueness characterization of `Papers.arxiv_2604_15535.vertexFinset`. -/
theorem vertexFinset_eq_iff
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {x : Semigroup.nonZeroZeroDivisors S} {I : Finset (Fin n)} :
    vertexFinset huniq hclique hn a ha x = I ↔
      ∃ hI : I.Nonempty, I ≠ Finset.univ ∧
        x.1 = Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI := by
  refine ⟨fun hEq ↦ ?_, fun hspec ↦ ?_⟩
  · subst hEq
    exact ⟨vertexFinset_nonempty huniq hclique hn a ha x,
      vertexFinset_ne_univ huniq hclique hn a ha x,
      (finsetProd_vertexFinset_eq huniq hclique hn a ha x).symm⟩
  · exact ((existsUnique_finset_of_nonZeroZeroDivisors huniq hclique hn a ha x).unique
      (existsUnique_finset_of_nonZeroZeroDivisors huniq hclique hn a ha x).choose_spec.1
      hspec)

/-- `vertexFinset` of `huniq.complement (a i)` is `{i}`. -/
@[simp]
theorem vertexFinset_complement
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    vertexFinset huniq hclique hn a ha (huniq.complement (a i)) = {i} := by
  let _ : NeZero n := ⟨by omega⟩
  refine (vertexFinset_eq_iff huniq hclique hn a ha).mpr
    ⟨Finset.singleton_nonempty i, fun hu ↦ ?_, ?_⟩
  · have hc := congrArg Finset.card hu
    rw [Finset.card_singleton, Finset.card_fin] at hc
    omega
  · rw [Semigroup.finsetProd_singleton]

/-- `vertexFinset` of `a i` is `Finset.univ.erase i`. -/
@[simp]
theorem vertexFinset_clique
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    vertexFinset huniq hclique hn a ha (a i) = Finset.univ.erase i := by
  let _ : NeZero n := ⟨by omega⟩
  have he : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega)
  refine (vertexFinset_eq_iff huniq hclique hn a ha).mpr
    ⟨he, fun hu ↦ Finset.notMem_erase i Finset.univ (by rw [hu]; exact Finset.mem_univ i), ?_⟩
  exact (finsetProd_erase_complement_eq_clique huniq hclique hn a ha i).symm

/-- `Papers.arxiv_2604_15535.vertexFinset` is injective on `Semigroup.nonZeroZeroDivisors S`. -/
theorem vertexFinset_injective
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a)) :
    Function.Injective (vertexFinset huniq hclique hn a ha) := by
  intro x y hxy
  have hx := finsetProd_vertexFinset_eq huniq hclique hn a ha x
  have hy := finsetProd_vertexFinset_eq huniq hclique hn a ha y
  have hprod :
      Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1)
          (vertexFinset huniq hclique hn a ha x)
          (vertexFinset_nonempty huniq hclique hn a ha x) =
        Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1)
          (vertexFinset huniq hclique hn a ha y)
          (vertexFinset_nonempty huniq hclique hn a ha y) :=
    Semigroup.finsetProd_congr hxy _ _ fun _ _ ↦ rfl
  exact Subtype.ext (hx.symm.trans (hprod.trans hy))

/-- Exact cardinality `n.choose k` of each stratum `strataSet b k` (`1 ≤ k ≤ n - 1`). -/
theorem natCard_strataSet_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (strataSet (fun r ↦ huniq.complement (a r)) k).Finite ∧
      Nat.card (strataSet (fun r ↦ huniq.complement (a r)) k) = n.choose k := by
  classical
  let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
  have hpos : 0 < k := by omega
  have hlt : k < n := by omega
  let e : strataSet (fun r ↦ huniq.complement (a r)) k ≃
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
    { toFun := fun x ↦
        let I := vertexFinset huniq hclique hn a ha x.1
        have hI_card : I.card = k := by
          obtain ⟨J, hJ, hJ_card, hxJ⟩ := mem_strataSet_iff.mp x.2
          have hJ_nu : J ≠ Finset.univ := fun hu ↦ by
            have hc := congrArg Finset.card hu
            rw [hJ_card, Finset.card_fin] at hc
            omega
          have hIJ : I = J :=
            (vertexFinset_eq_iff huniq hclique hn a ha).mpr ⟨hJ, hJ_nu, hxJ⟩
          exact hIJ ▸ hJ_card
        ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩⟩
      invFun := fun I ↦
        have hI_card : I.1.card = k := (Finset.mem_powersetCard.mp I.2).2
        have hI : I.1.Nonempty := Finset.card_pos.mp (hI_card.symm ▸ hpos)
        have hI_nu : I.1 ≠ Finset.univ := fun hu ↦ by
          have hc := congrArg Finset.card hu
          rw [hI_card, Finset.card_fin] at hc
          omega
        ⟨⟨Semigroup.finsetProd b I.1 hI,
            finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩,
          I.1, hI, hI_card, rfl⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact finsetProd_vertexFinset_eq huniq hclique hn a ha x.1
      right_inv := fun I ↦ by
        apply Subtype.ext
        have hI_card : I.1.card = k := (Finset.mem_powersetCard.mp I.2).2
        have hI : I.1.Nonempty := Finset.card_pos.mp (hI_card.symm ▸ hpos)
        have hI_nu : I.1 ≠ Finset.univ := fun hu ↦ by
          have hc := congrArg Finset.card hu
          rw [hI_card, Finset.card_fin] at hc
          omega
        exact (vertexFinset_eq_iff huniq hclique hn a ha).mpr ⟨hI, hI_nu, rfl⟩ }
  have hfin : Finite (strataSet (fun r ↦ huniq.complement (a r)) k) :=
    Finite.of_equiv _ e.symm
  refine ⟨Set.toFinite _, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

end GlobalPartition

section GraphIsomorphism

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Explicit graph isomorphism `Semigroup.zeroDivisorGraph S ≃g
Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n)))` mapping `a i ↦ {i}`,
`b i ↦ {i}ᶜ`, and `∏ r ∈ I, b r ↦ (I : Set (Fin n))ᶜ`. -/
noncomputable def powersetGraphIso
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a)) :
    Semigroup.zeroDivisorGraph S ≃g
      Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n))) where
  toFun x :=
    let I := vertexFinset huniq hclique hn a ha x
    have hI := vertexFinset_nonempty huniq hclique hn a ha x
    have hI_nu := vertexFinset_ne_univ huniq hclique hn a ha x
    ⟨⟨(I : Set (Fin n))ᶜ⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.nonempty_compl.mpr fun hu ↦ hI_nu (Finset.eq_univ_iff_forall.mpr fun r ↦
          Finset.mem_coe.mp (hu ▸ Set.mem_univ r)),
        fun hu ↦ let ⟨r, hr⟩ := hI; (hu ▸ Set.mem_univ r) (Finset.mem_coe.mpr hr)⟩⟩
  invFun u :=
    let _ := Classical.propDecidable
    let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
    let hu := InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp u.2
    let I : Finset (Fin n) := Finset.univ.filter fun r ↦ r ∉ u.1.val
    have hI : I.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hu.2
      ext r
      simp only [Set.mem_univ, iff_true]
      by_contra hrA
      have hr_in : r ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrA⟩
      rw [hne] at hr_in
      exact Finset.notMem_empty r hr_in
    have hI_nu : I ≠ Finset.univ := fun huniv ↦ by
      obtain ⟨r, hrA⟩ := hu.1
      have hr_in : r ∈ I := by rw [huniv]; exact Finset.mem_univ r
      exact (Finset.mem_filter.mp hr_in).2 hrA
    ⟨Semigroup.finsetProd b I hI,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩
  left_inv x := by
    let _ := Classical.propDecidable
    apply Subtype.ext
    let I := vertexFinset huniq hclique hn a ha x
    have hI := vertexFinset_nonempty huniq hclique hn a ha x
    let I' : Finset (Fin n) := Finset.univ.filter fun r ↦ r ∉ ((I : Set (Fin n))ᶜ)
    have hI'_eq : I' = I := by
      ext r
      simp only [I', Finset.mem_filter, Finset.mem_univ, Set.mem_compl_iff, Finset.mem_coe,
        not_not, true_and]
    exact (Semigroup.finsetProd_congr hI'_eq _ hI fun _ _ ↦ rfl).trans
      (finsetProd_vertexFinset_eq huniq hclique hn a ha x)
  right_inv u := by
    let _ := Classical.propDecidable
    let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
    apply Subtype.ext
    apply InfSemigroup.ext
    let hu := InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp u.2
    let I : Finset (Fin n) := Finset.univ.filter fun r ↦ r ∉ u.1.val
    have hI : I.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hu.2
      ext r
      simp only [Set.mem_univ, iff_true]
      by_contra hrA
      have hr_in : r ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrA⟩
      rw [hne] at hr_in
      exact Finset.notMem_empty r hr_in
    have hI_nu : I ≠ Finset.univ := fun huniv ↦ by
      obtain ⟨r, hrA⟩ := hu.1
      have hr_in : r ∈ I := by rw [huniv]; exact Finset.mem_univ r
      exact (Finset.mem_filter.mp hr_in).2 hrA
    let x' : Semigroup.nonZeroZeroDivisors S :=
      ⟨Semigroup.finsetProd b I hI,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩
    have hx' : vertexFinset huniq hclique hn a ha x' = I :=
      (vertexFinset_eq_iff huniq hclique hn a ha).mpr ⟨hI, hI_nu, rfl⟩
    change ((vertexFinset huniq hclique hn a ha x' : Finset (Fin n)) : Set (Fin n))ᶜ = u.1.val
    rw [hx']
    ext r
    simp only [I, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, not_not]
  map_rel_iff' {x y} := by
    let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
    let I := vertexFinset huniq hclique hn a ha x
    let J := vertexFinset huniq hclique hn a ha y
    have hI := vertexFinset_nonempty huniq hclique hn a ha x
    have hJ := vertexFinset_nonempty huniq hclique hn a ha y
    have hI_nu := vertexFinset_ne_univ huniq hclique hn a ha x
    have hJ_nu := vertexFinset_ne_univ huniq hclique hn a ha y
    have hcompl : ∀ {K : Finset (Fin n)}, K.Nonempty → K ≠ Finset.univ →
        ((K : Set (Fin n))ᶜ).Nonempty ∧ (K : Set (Fin n))ᶜ ≠ Set.univ := fun hK hK_nu ↦
      ⟨Set.nonempty_compl.mpr fun hu ↦ hK_nu (Finset.eq_univ_iff_forall.mpr fun r ↦
          Finset.mem_coe.mp (hu ▸ Set.mem_univ r)),
        fun hu ↦ let ⟨r, hr⟩ := hK; (hu ▸ Set.mem_univ r) (Finset.mem_coe.mpr hr)⟩
    have hL :
        (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n)))).Adj
            ⟨⟨(I : Set (Fin n))ᶜ⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
              (hcompl hI hI_nu)⟩
            ⟨⟨(J : Set (Fin n))ᶜ⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
              (hcompl hJ hJ_nu)⟩ ↔
          I ∪ J = Finset.univ := by
      rw [InfSemigroup.zeroDivisorGraph_set_adj, Set.disjoint_iff, Set.subset_empty_iff]
      refine ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun r ↦ ?_, fun hu ↦ ?_⟩
      · by_contra hrIJ
        rw [Finset.mem_union, not_or] at hrIJ
        have hr : r ∈ ((I : Set (Fin n))ᶜ ∩ (J : Set (Fin n))ᶜ) :=
          ⟨Finset.mem_coe.not.mpr hrIJ.1, Finset.mem_coe.not.mpr hrIJ.2⟩
        rw [h] at hr
        exact hr
      · ext r
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_and, not_not]
        intro hrI
        have hr := hu ▸ Finset.mem_univ r
        exact (Finset.mem_union.mp hr).resolve_left hrI
    have hmul_eq : x.1 * y.1 =
        Semigroup.finsetProd b (I ∪ J) (hI.mono Finset.subset_union_left) := by
      have hidem : ∀ r ∈ J, b r * b r = b r := fun r _ ↦
        complement_mul_self_of_nClique huniq hclique hn a ha r
      have hm := Semigroup.finsetProd_mul_finsetProd_of_idem b hI hJ hidem
      rwa [finsetProd_vertexFinset_eq huniq hclique hn a ha x,
        finsetProd_vertexFinset_eq huniq hclique hn a ha y] at hm
    have hR : (Semigroup.zeroDivisorGraph S).Adj x y ↔ I ∪ J = Finset.univ := by
      rw [Semigroup.zeroDivisorGraph_adj]
      refine ⟨fun ⟨_, hxy0⟩ ↦ ?_, fun hunion ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
      · rw [hmul_eq] at hxy0
        exact (finsetProd_complement_eq_zero_iff huniq hclique hn a ha
          (hI.mono Finset.subset_union_left)).mp hxy0
      · have hIJ : I = J := congrArg (vertexFinset huniq hclique hn a ha) heq
        rw [hIJ, Finset.union_self] at hunion
        exact hJ_nu hunion
      · rw [hmul_eq]
        exact (finsetProd_complement_eq_zero_iff huniq hclique hn a ha
          (hI.mono Finset.subset_union_left)).mpr hunion
    exact hL.trans hR.symm

/-- Evaluation formula for `powersetGraphIso` on an arbitrary vertex `x`: its image subset is the
complement `(vertexFinset ... x : Set (Fin n))ᶜ`. -/
@[simp]
theorem powersetGraphIso_apply_val
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (x : Semigroup.nonZeroZeroDivisors S) :
    (powersetGraphIso huniq hclique hn a ha x).1.val =
      ((vertexFinset huniq hclique hn a ha x : Finset (Fin n)) : Set (Fin n))ᶜ :=
  by dsimp [powersetGraphIso]

/-- `powersetGraphIso` maps clique elements `a i` to singletons `{i}`. -/
theorem powersetGraphIso_clique_apply_val
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    (powersetGraphIso huniq hclique hn a ha (a i)).1.val = {i} := by
  rw [powersetGraphIso_apply_val, vertexFinset_clique]
  ext r
  simp

/-- `powersetGraphIso` maps orthogonal complements `huniq.complement (a i)` to coatoms `{i}ᶜ`. -/
theorem powersetGraphIso_complement_apply_val
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    (powersetGraphIso huniq hclique hn a ha (huniq.complement (a i))).1.val =
      ({i}ᶜ : Set (Fin n)) := by
  rw [powersetGraphIso_apply_val, vertexFinset_complement]
  simp

/-- `powersetGraphIso` maps `x = ∏ r ∈ I, b r` to `(I : Set (Fin n))ᶜ`. -/
theorem powersetGraphIso_finsetProd_apply_val
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {x : Semigroup.nonZeroZeroDivisors S} {I : Finset (Fin n)}
    (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (hxI : x.1 = Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI) :
    (powersetGraphIso huniq hclique hn a ha x).1.val = (I : Set (Fin n))ᶜ := by
  rw [powersetGraphIso_apply_val, (vertexFinset_eq_iff huniq hclique hn a ha).mpr ⟨hI, hI_nu, hxI⟩]

/-- Inverse evaluation of `powersetGraphIso`: any vertex represented by `(I : Set (Fin n))ᶜ`
maps back to `∏ r ∈ I, b r`. -/
theorem powersetGraphIso_symm_finsetProd
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {u : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n)))}
    {I : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ)
    (hu : u.1.val = (I : Set (Fin n))ᶜ) :
    ((powersetGraphIso huniq hclique hn a ha).symm u).1 =
      Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI := by
  let f := powersetGraphIso huniq hclique hn a ha
  let x : Semigroup.nonZeroZeroDivisors S :=
    ⟨Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩
  have hx : f.symm u = x := by
    apply f.injective
    apply Subtype.ext
    apply InfSemigroup.ext
    rw [congrArg (fun v ↦ v.1.val) (f.apply_symm_apply u), hu,
      powersetGraphIso_finsetProd_apply_val huniq hclique hn a ha hI hI_nu rfl]
  exact congrArg Subtype.val hx

/-- Inverse evaluation of `powersetGraphIso` on a singleton `{i}`. -/
theorem powersetGraphIso_symm_singleton
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {u : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n)))}
    {i : Fin n} (hu : u.1.val = {i}) :
    (powersetGraphIso huniq hclique hn a ha).symm u = a i := by
  let f := powersetGraphIso huniq hclique hn a ha
  apply f.injective
  apply Subtype.ext
  apply InfSemigroup.ext
  rw [congrArg (fun v ↦ v.1.val) (f.apply_symm_apply u), hu, powersetGraphIso_clique_apply_val]

/-- Inverse evaluation of `powersetGraphIso` on a coatom `{i}ᶜ`. -/
theorem powersetGraphIso_symm_complement
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {u : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n)))}
    {i : Fin n} (hu : u.1.val = ({i}ᶜ : Set (Fin n))) :
    (powersetGraphIso huniq hclique hn a ha).symm u = huniq.complement (a i) := by
  let f := powersetGraphIso huniq hclique hn a ha
  apply f.injective
  apply Subtype.ext
  apply InfSemigroup.ext
  rw [congrArg (fun v ↦ v.1.val) (f.apply_symm_apply u), hu,
    powersetGraphIso_complement_apply_val]

/-- Every uniquely complemented zero-divisor graph of clique number `n ≥ 3` has finite vertex set
(`Finite (Semigroup.nonZeroZeroDivisors S)`). -/
theorem finite_nonZeroZeroDivisors
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n) :
    Finite (Semigroup.nonZeroZeroDivisors S) := by
  obtain ⟨a, ha⟩ := exists_nClique_zeroDivisorGraph hclique
  let e := powersetGraphIso huniq hclique hn a ha
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Exact vertex count `Nat.card (Semigroup.nonZeroZeroDivisors S) = 2 ^ n - 2`. -/
theorem natCard_nonZeroZeroDivisors_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n) :
    Nat.card (Semigroup.nonZeroZeroDivisors S) = 2 ^ n - 2 := by
  obtain ⟨a, ha⟩ := exists_nClique_zeroDivisorGraph hclique
  let e := powersetGraphIso huniq hclique hn a ha
  rw [Nat.card_congr e.toEquiv, InfSemigroup.natCard_nonZeroZeroDivisors_set, Nat.card_fin]

/-- Zero-divisor graph isomorphism `G(S) ≃g G(InfSemigroup (Set (Fin n)))` for any commutative
semigroup with zero `S` whose zero-divisor graph satisfies `HasUniqueComplement` and has
clique number `n ≥ 3`. -/
theorem zeroDivisorGraph_iso_infSemigroup_fin
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n) :
    Nonempty (Semigroup.zeroDivisorGraph S ≃g
      Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n)))) := by
  obtain ⟨a, ha⟩ := exists_nClique_zeroDivisorGraph hclique
  exact ⟨powersetGraphIso huniq hclique hn a ha⟩

/-- Clique-number graph-isomorphism theorem: whenever `Semigroup.zeroDivisorGraph S` satisfies
`HasUniqueComplement` and `3 ≤ cliqueNum`, it is isomorphic to the zero-divisor graph of the
power-set semigroup on `Fin cliqueNum`. -/
theorem zeroDivisorGraph_iso_infSemigroup_cliqueNum
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    (hn : 3 ≤ (Semigroup.zeroDivisorGraph S).cliqueNum) :
    Nonempty (Semigroup.zeroDivisorGraph S ≃g
      Semigroup.zeroDivisorGraph
        (Semigroup.InfSemigroup (Set (Fin (Semigroup.zeroDivisorGraph S).cliqueNum)))) :=
  zeroDivisorGraph_iso_infSemigroup_fin huniq rfl hn

/-- Arbitrary finite-ground-set form: `G(S) ≃g G(InfSemigroup (Set X))` for any `[Finite X]`
with `Nat.card X = n`. -/
theorem zeroDivisorGraph_iso_infSemigroup_of_card
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {X : Type*} [Finite X] {n : ℕ}
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (hcard : Nat.card X = n) :
    Nonempty (Semigroup.zeroDivisorGraph S ≃g
      Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set X))) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let eFin : X ≃ Fin n := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨g⟩ := zeroDivisorGraph_iso_infSemigroup_fin huniq hclique hn
  exact ⟨g.trans eFin.symm.infSemigroupSetMulEquiv.semigroupZeroDivisorGraphIso⟩

end GraphIsomorphism

section SemigroupIsomorphism

variable {S : Type*}

/-- Under `S = V(G(S)) ∪ {0, one}` where `one` is a multiplicative identity and `3 ≤ n`
with an `n`-clique `a`, `one ≠ 0`, `one ∉ V(G(S))`, `0 ∉ V(G(S))`, and every `x : S` satisfies
`x = 0 ∨ x = one ∨ x ∈ V(G(S))`. -/
theorem eq_zero_or_one_or_mem_nonZeroZeroDivisors_of_univ_eq
    [SemigroupWithZero S] [IsMulCommutative S]
    {n : ℕ} (hn : 3 ≤ n) (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    (one ≠ 0 ∧ one ∉ Semigroup.nonZeroZeroDivisors S ∧
      (0 : S) ∉ Semigroup.nonZeroZeroDivisors S) ∧
      ∀ x : S, x = 0 ∨ x = one ∨ x ∈ Semigroup.nonZeroZeroDivisors S := by
  have hx₀ : (a ⟨0, by omega⟩).1 ≠ 0 := (a ⟨0, by omega⟩).2.1
  have hone0 : one ≠ 0 := fun h ↦ by
    have hmul := hone (a ⟨0, by omega⟩).1
    rw [h, mul_zero] at hmul
    exact hx₀ hmul.symm
  have hone_v : one ∉ Semigroup.nonZeroZeroDivisors S := by
    rintro ⟨_, b, hb0, hmul⟩
    have h1 := hone b
    rw [mul_comm' b one, hmul] at h1
    exact hb0 h1.symm
  have h0_v : (0 : S) ∉ Semigroup.nonZeroZeroDivisors S := fun h ↦ h.1 rfl
  refine ⟨⟨hone0, hone_v, h0_v⟩, fun x ↦ ?_⟩
  have hx : x ∈ Semigroup.nonZeroZeroDivisors S ∪ ({0, one} : Set S) := huniv ▸ Set.mem_univ x
  rcases hx with hxv | h01
  · exact Or.inr (Or.inr hxv)
  · rcases h01 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp h1))

/-- Explicit multiplicative equivalence `S ≃* Semigroup.InfSemigroup (Set (Fin n))` extending
`Papers.arxiv_2604_15535.powersetGraphIso` by `0 ↦ ⟨∅⟩` and `one ↦ ⟨Set.univ⟩` whenever `one` is
a unity and `S = V(G(S)) ∪ {0, one}`. -/
noncomputable def powersetMulEquiv [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    S ≃* Semigroup.InfSemigroup (Set (Fin n)) where
  toFun x :=
    let _ := Classical.propDecidable
    if hx : x ∈ Semigroup.nonZeroZeroDivisors S then
      (powersetGraphIso huniq hclique hn a ha ⟨x, hx⟩).1
    else if x = one then 1 else 0
  invFun A :=
    let _ := Classical.propDecidable
    if hA : A ∈ Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))) then
      ((powersetGraphIso huniq hclique hn a ha).symm ⟨A, hA⟩).1
    else if A = 1 then one else 0
  left_inv x := by
    classical
    let f := powersetGraphIso huniq hclique hn a ha
    have hpart := eq_zero_or_one_or_mem_nonZeroZeroDivisors_of_univ_eq hn a hone huniv
    have hone0 : one ≠ 0 := hpart.1.1
    have hone_v : one ∉ Semigroup.nonZeroZeroDivisors S := hpart.1.2.1
    have h0_v : (0 : S) ∉ Semigroup.nonZeroZeroDivisors S := hpart.1.2.2
    have h01_set : (0 : Semigroup.InfSemigroup (Set (Fin n))) ≠ 1 := fun h ↦ by
      let _ : NeZero n := ⟨by omega⟩
      have hval : (∅ : Set (Fin n)) = Set.univ := congrArg Semigroup.InfSemigroup.val h
      have h0 : (0 : Fin n) ∈ (∅ : Set (Fin n)) := hval ▸ Set.mem_univ 0
      exact h0
    have hone_set_v : (1 : Semigroup.InfSemigroup (Set (Fin n))) ∉
        Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))) := fun h ↦
      (InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp h).2 rfl
    have h0_set_v : (0 : Semigroup.InfSemigroup (Set (Fin n))) ∉
        Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))) := fun h ↦ h.1 rfl
    rcases hpart.2 x with hx0 | hx1 | hx
    · rw [hx0]
      simp [h0_v, hone0.symm, h0_set_v, h01_set]
    · rw [hx1]
      simp [hone_v, hone_set_v]
    · simp only [hx, ↓reduceDIte, (powersetGraphIso huniq hclique hn a ha ⟨x, hx⟩).2]
      exact congrArg Subtype.val (f.left_inv ⟨x, hx⟩)
  right_inv A := by
    classical
    let f := powersetGraphIso huniq hclique hn a ha
    have hpart := eq_zero_or_one_or_mem_nonZeroZeroDivisors_of_univ_eq hn a hone huniv
    have hone0 : one ≠ 0 := hpart.1.1
    have hone_v : one ∉ Semigroup.nonZeroZeroDivisors S := hpart.1.2.1
    have h0_v : (0 : S) ∉ Semigroup.nonZeroZeroDivisors S := hpart.1.2.2
    have h01_set : (0 : Semigroup.InfSemigroup (Set (Fin n))) ≠ 1 := fun h ↦ by
      let _ : NeZero n := ⟨by omega⟩
      have hval : (∅ : Set (Fin n)) = Set.univ := congrArg Semigroup.InfSemigroup.val h
      have h0 : (0 : Fin n) ∈ (∅ : Set (Fin n)) := hval ▸ Set.mem_univ 0
      exact h0
    have hone_set_v : (1 : Semigroup.InfSemigroup (Set (Fin n))) ∉
        Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))) := fun h ↦
      (InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp h).2 rfl
    have h0_set_v : (0 : Semigroup.InfSemigroup (Set (Fin n))) ∉
        Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n))) := fun h ↦ h.1 rfl
    rcases InfSemigroup.eq_zero_or_one_or_mem_nonZeroZeroDivisors_set A with hA0 | hA1 | hA
    · rw [hA0]
      simp [h0_set_v, h01_set, h0_v, hone0.symm]
    · rw [hA1]
      simp [hone_set_v, hone_v]
    · simp only [hA, ↓reduceDIte, ((powersetGraphIso huniq hclique hn a ha).symm ⟨A, hA⟩).2]
      exact congrArg Subtype.val (f.right_inv ⟨A, hA⟩)
  map_mul' x y := by
    classical
    let f := powersetGraphIso huniq hclique hn a ha
    let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
    have hpart := eq_zero_or_one_or_mem_nonZeroZeroDivisors_of_univ_eq hn a hone huniv
    have hone0 : one ≠ 0 := hpart.1.1
    have hone_v : one ∉ Semigroup.nonZeroZeroDivisors S := hpart.1.2.1
    have h0_v : (0 : S) ∉ Semigroup.nonZeroZeroDivisors S := hpart.1.2.2
    have htoF_vertex : ∀ z : Semigroup.nonZeroZeroDivisors S,
        (if hz : z.1 ∈ Semigroup.nonZeroZeroDivisors S then (f ⟨z.1, hz⟩).1
          else if z.1 = one then 1 else 0) = (f z).1 := fun z ↦ by
      simp [z.2]
    have htoF_one :
        (if hx : one ∈ Semigroup.nonZeroZeroDivisors S then (f ⟨one, hx⟩).1
          else if one = one then 1 else 0) = 1 := by
      simp [hone_v]
    have htoF_zero :
        (if hx : (0 : S) ∈ Semigroup.nonZeroZeroDivisors S then (f ⟨0, hx⟩).1
          else if (0 : S) = one then 1 else 0) = 0 := by
      simp [h0_v, hone0.symm]
    rcases hpart.2 x with hx0 | hx1 | hx
    · rw [hx0, zero_mul]
      dsimp only
      rw [htoF_zero, zero_mul]
    · rw [hx1, mul_comm' one y, hone y]
      dsimp only
      rw [htoF_one, one_mul]
    · rcases hpart.2 y with hy0 | hy1 | hy
      · rw [hy0, mul_zero]
        dsimp only
        rw [htoF_zero, mul_zero]
      · rw [hy1, hone x]
        dsimp only
        rw [htoF_one, mul_one]
      · dsimp only
        let xv : Semigroup.nonZeroZeroDivisors S := ⟨x, hx⟩
        let yv : Semigroup.nonZeroZeroDivisors S := ⟨y, hy⟩
        let I := vertexFinset huniq hclique hn a ha xv
        let J := vertexFinset huniq hclique hn a ha yv
        have hI := vertexFinset_nonempty huniq hclique hn a ha xv
        have hJ := vertexFinset_nonempty huniq hclique hn a ha yv
        have hidem : ∀ r ∈ J, b r * b r = b r := fun r _ ↦
          complement_mul_self_of_nClique huniq hclique hn a ha r
        have hmul_prod : x * y =
            Semigroup.finsetProd b (I ∪ J) (hI.mono Finset.subset_union_left) := by
          have hm := Semigroup.finsetProd_mul_finsetProd_of_idem b hI hJ hidem
          rwa [finsetProd_vertexFinset_eq huniq hclique hn a ha xv,
            finsetProd_vertexFinset_eq huniq hclique hn a ha yv] at hm
        have hR :
            ((if hx' : x ∈ Semigroup.nonZeroZeroDivisors S then (f ⟨x, hx'⟩).1
                else if x = one then 1 else 0) *
              (if hy' : y ∈ Semigroup.nonZeroZeroDivisors S then (f ⟨y, hy'⟩).1
                else if y = one then 1 else 0)).val =
              ((I ∪ J : Finset (Fin n)) : Set (Fin n))ᶜ := by
          rw [InfSemigroup.mul_val, htoF_vertex xv, htoF_vertex yv,
            powersetGraphIso_apply_val, powersetGraphIso_apply_val,
            Finset.coe_union, Set.compl_union]
        apply InfSemigroup.ext
        rw [hR]
        by_cases hIJ : I ∪ J = Finset.univ
        · have hxy0 : x * y = 0 := by
            rw [hmul_prod]
            exact (finsetProd_complement_eq_zero_iff huniq hclique hn a ha
              (hI.mono Finset.subset_union_left)).mpr hIJ
          rw [hxy0, htoF_zero, InfSemigroup.zero_val, hIJ, Finset.coe_univ, Set.compl_univ,
            Set.bot_eq_empty]
        · have hxy_v : x * y ∈ Semigroup.nonZeroZeroDivisors S := by
            rw [hmul_prod]
            exact finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha
              (hI.mono Finset.subset_union_left) hIJ
          rw [htoF_vertex ⟨x * y, hxy_v⟩,
            powersetGraphIso_finsetProd_apply_val huniq hclique hn a ha
              (hI.mono Finset.subset_union_left) hIJ hmul_prod]

/-- Evaluation of `powersetMulEquiv` at `0`. -/
theorem powersetMulEquiv_zero [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    powersetMulEquiv huniq hclique hn a ha hone huniv 0 = 0 :=
  MulEquiv.map_zero_of_semigroupWithZero _

/-- Evaluation of `powersetMulEquiv` at the unity `one`. -/
@[simp]
theorem powersetMulEquiv_one [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    powersetMulEquiv huniq hclique hn a ha hone huniv one = 1 := by
  let e := powersetMulEquiv huniq hclique hn a ha hone huniv
  have hx₀ : (a ⟨0, by omega⟩).1 ≠ 0 := (a ⟨0, by omega⟩).2.1
  have hne0 : e one ≠ 0 := fun hz ↦ by
    have h0 : (a ⟨0, by omega⟩).1 = 0 := by
      apply e.injective
      rw [MulEquiv.map_zero_of_semigroupWithZero, ← hone (a ⟨0, by omega⟩).1, map_mul, hz,
        mul_zero]
    exact hx₀ h0
  rcases InfSemigroup.eq_zero_or_one_or_mem_nonZeroZeroDivisors_set (e one) with
      hz | hunit | hv
  · exact absurd hz hne0
  · exact hunit
  · obtain ⟨B, hB0, hmul⟩ := hv.2
    have hB_s : e.symm B ≠ 0 := fun hz ↦ hB0 <| by
      have hz' := congrArg e hz
      rwa [e.apply_symm_apply, MulEquiv.map_zero_of_semigroupWithZero] at hz'
    have hmul_s : e.symm B = 0 := by
      calc e.symm B = e.symm B * one := (hone _).symm
        _ = e.symm (e (e.symm B) * e one) := by rw [← map_mul, e.symm_apply_apply]
        _ = e.symm (B * e one) := by rw [e.apply_symm_apply]
        _ = e.symm 0 := by rw [mul_comm' B (e one), hmul]
        _ = 0 := MulEquiv.map_zero_of_semigroupWithZero _
    exact absurd hmul_s hB_s

/-- On `Semigroup.nonZeroZeroDivisors S`, `powersetMulEquiv` agrees with `powersetGraphIso`. -/
@[simp]
theorem powersetMulEquiv_vertex [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one})
    (x : Semigroup.nonZeroZeroDivisors S) :
    (powersetMulEquiv huniq hclique hn a ha hone huniv x.1).val =
      (powersetGraphIso huniq hclique hn a ha x).1.val := by
  classical
  dsimp [powersetMulEquiv]
  simp [x.2]

/-- Inverse evaluation of `powersetMulEquiv` at `0`. -/
theorem powersetMulEquiv_symm_zero [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    (powersetMulEquiv huniq hclique hn a ha hone huniv).symm 0 = 0 := by
  let e := powersetMulEquiv huniq hclique hn a ha hone huniv
  exact e.injective (by rw [e.apply_symm_apply, powersetMulEquiv_zero])

/-- Inverse evaluation of `powersetMulEquiv` at `1`. -/
@[simp]
theorem powersetMulEquiv_symm_one [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    (powersetMulEquiv huniq hclique hn a ha hone huniv).symm 1 = one := by
  let e := powersetMulEquiv huniq hclique hn a ha hone huniv
  exact e.injective (by rw [e.apply_symm_apply, powersetMulEquiv_one])

/-- On nonzero zero divisors, `(powersetMulEquiv ...).symm` agrees with
`(powersetGraphIso ...).symm`. -/
@[simp]
theorem powersetMulEquiv_symm_vertex [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {one : S} (hone : ∀ x : S, x * one = x)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one})
    (u : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin n)))) :
    (powersetMulEquiv huniq hclique hn a ha hone huniv).symm u.1 =
      ((powersetGraphIso huniq hclique hn a ha).symm u).1 := by
  let e := powersetMulEquiv huniq hclique hn a ha hone huniv
  let f := powersetGraphIso huniq hclique hn a ha
  apply e.injective
  rw [e.apply_symm_apply]
  apply InfSemigroup.ext
  rw [powersetMulEquiv_vertex]
  exact (congrArg (fun v ↦ v.1.val) (f.apply_symm_apply u)).symm

/-- Semigroup isomorphism `S ≃* Semigroup.InfSemigroup (Set (Fin n))` under a unity `one`
satisfying `S = V(G(S)) ∪ {0, one}`. -/
theorem mulEquiv_infSemigroup_fin_of_union [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (h1 : ∃ one : S, (∀ x : S, x * one = x) ∧
      (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    Nonempty (S ≃* Semigroup.InfSemigroup (Set (Fin n))) := by
  obtain ⟨one, hone, huniv⟩ := h1
  obtain ⟨a, ha⟩ := exists_nClique_zeroDivisorGraph hclique
  exact ⟨powersetMulEquiv huniq hclique hn a ha hone huniv⟩

/-- Arbitrary finite-ground-set form: `S ≃* Semigroup.InfSemigroup (Set X)` for `[Finite X]`
with `Nat.card X = n`. -/
theorem mulEquiv_infSemigroup_of_card_of_union [SemigroupWithZero S] [IsMulCommutative S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {X : Type*} [Finite X] {n : ℕ}
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (hcard : Nat.card X = n)
    (h1 : ∃ one : S, (∀ x : S, x * one = x) ∧
      (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, one}) :
    Nonempty (S ≃* Semigroup.InfSemigroup (Set X)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let eFin : X ≃ Fin n := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨e⟩ := mulEquiv_infSemigroup_fin_of_union huniq hclique hn h1
  exact ⟨e.trans eFin.symm.infSemigroupSetMulEquiv⟩

/-- Bundled `[CommMonoidWithZero S]` specialization of the semigroup isomorphism onto
`Semigroup.InfSemigroup (Set X)` when `S = V(G(S)) ∪ {0, 1}`. -/
theorem mulEquiv_infSemigroup_of_commMonoidWithZero [CommMonoidWithZero S]
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {X : Type*} [Finite X] {n : ℕ}
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (hcard : Nat.card X = n)
    (huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, (1 : S)}) :
    Nonempty (S ≃* Semigroup.InfSemigroup (Set X)) :=
  mulEquiv_infSemigroup_of_card_of_union huniq hclique hn hcard ⟨(1 : S), mul_one, huniv⟩

end SemigroupIsomorphism

section Witnesses

/-- Unital joint non-vacuity witness for every `n ≥ 3`: `Semigroup.InfSemigroup (Set (Fin n))`
simultaneously satisfies the hypotheses and conclusions of the DeMeyer–DeMeyer properties
(connected, diameter at most `3`, nonempty core), the unique-complement graph isomorphism, the
power-set semigroup isomorphism, and vertex cardinality `2 ^ n - 2`. -/
theorem infSemigroup_fin_witness (n : ℕ) (hn : 3 ≤ n) :
    let S := Semigroup.InfSemigroup (Set (Fin n))
    Nonempty (Semigroup.nonZeroZeroDivisors S) ∧
      (Semigroup.zeroDivisorGraph S).HasUniqueComplement ∧
      (Semigroup.zeroDivisorGraph S).IsUniquelyComplemented ∧
      (Semigroup.zeroDivisorGraph S).cliqueNum = n ∧
      (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, (1 : S)} ∧
      (Semigroup.zeroDivisorGraph S).Connected ∧
      (Semigroup.zeroDivisorGraph S).coreSet.Nonempty ∧
      Nat.card (Semigroup.nonZeroZeroDivisors S) = 2 ^ n - 2 ∧
      Nonempty (Semigroup.zeroDivisorGraph S ≃g
        Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin n)))) ∧
      Nonempty (S ≃* Semigroup.InfSemigroup (Set (Fin n))) := by
  let _ : NeZero n := ⟨by omega⟩
  let S := Semigroup.InfSemigroup (Set (Fin n))
  have hsing : ∀ i : Fin n, ({i} : Set (Fin n)) ≠ Set.univ := fun i hu ↦ by
    let j : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj_mem : j ∈ ({i} : Set (Fin n)) := hu ▸ Set.mem_univ j
    rw [Set.mem_singleton_iff] at hj_mem
    dsimp only [j] at hj_mem
    split_ifs at hj_mem with hi0
    · have hv : (1 : ℕ) = 0 := congrArg Fin.val (hj_mem.trans hi0)
      omega
    · exact hi0 hj_mem.symm
  let v0 : Semigroup.nonZeroZeroDivisors S :=
    ⟨⟨{⟨0, by omega⟩}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty _, hsing ⟨0, by omega⟩⟩⟩
  let v1 : Semigroup.nonZeroZeroDivisors S :=
    ⟨⟨{⟨1, by omega⟩}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty _, hsing ⟨1, by omega⟩⟩⟩
  let v2 : Semigroup.nonZeroZeroDivisors S :=
    ⟨⟨{⟨2, by omega⟩}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty _, hsing ⟨2, by omega⟩⟩⟩
  have h01 : (Semigroup.zeroDivisorGraph S).Adj v0 v1 := by
    rw [InfSemigroup.zeroDivisorGraph_set_adj]
    exact Set.disjoint_singleton.mpr (by intro h; simp only [Fin.ext_iff] at h; omega)
  have h12 : (Semigroup.zeroDivisorGraph S).Adj v1 v2 := by
    rw [InfSemigroup.zeroDivisorGraph_set_adj]
    exact Set.disjoint_singleton.mpr (by intro h; simp only [Fin.ext_iff] at h; omega)
  have h20 : (Semigroup.zeroDivisorGraph S).Adj v2 v0 := by
    rw [InfSemigroup.zeroDivisorGraph_set_adj]
    exact Set.disjoint_singleton.mpr (by intro h; simp only [Fin.ext_iff] at h; omega)
  have hne : Nonempty (Semigroup.nonZeroZeroDivisors S) := ⟨v0⟩
  have huniq := InfSemigroup.zeroDivisorGraph_set_hasUniqueComplement (Fin n)
  have hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n := by
    rw [InfSemigroup.zeroDivisorGraph_set_cliqueNum_eq (Fin n) (by simpa using by omega),
      Nat.card_fin]
  have huniv : (Set.univ : Set S) = Semigroup.nonZeroZeroDivisors S ∪ {0, (1 : S)} := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    rcases InfSemigroup.eq_zero_or_one_or_mem_nonZeroZeroDivisors_set x with h0 | h1 | hv
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hv
  refine ⟨hne, huniq, huniq.isUniquelyComplemented, hclique, huniv,
    zeroDivisorGraph_connected S, ⟨v0, SimpleGraph.mem_coreSet_of_triangle h01 h12 h20⟩,
    natCard_nonZeroZeroDivisors_eq huniq hclique hn,
    zeroDivisorGraph_iso_infSemigroup_fin huniq hclique hn,
    mulEquiv_infSemigroup_of_commMonoidWithZero huniq hclique hn (Nat.card_fin n) huniv⟩

/-- Strictly non-unital joint non-vacuity witness: `Semigroup.NonUnitalPowerset (Fin 3)` has
unique complements, clique number `3`, connected zero-divisor graph isomorphic to
`G(InfSemigroup (Set (Fin 3)))`, yet no multiplicative identity element. -/
theorem nonUnitalPowerset_fin_three_witness :
    let S := Semigroup.NonUnitalPowerset (Fin 3)
    (Semigroup.zeroDivisorGraph S).Connected ∧
      (Semigroup.zeroDivisorGraph S).HasUniqueComplement ∧
      (Semigroup.zeroDivisorGraph S).cliqueNum = 3 ∧
      (¬ ∃ e : S, ∀ a : S, e * a = a) ∧
      Nonempty (Semigroup.zeroDivisorGraph S ≃g
        Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))) := by
  obtain ⟨_, hconn, huniq, hclique⟩ :=
    nonUnitalFinThreeSet_connected_and_hasUniqueComplement_witness
  exact ⟨hconn, huniq, hclique, nonUnitalPowerset_no_identity (Fin 3),
    zeroDivisorGraph_iso_infSemigroup_fin huniq hclique (le_refl 3)⟩

/-- Sharpness witness for the unitality hypothesis `S = V(G(S)) ∪ {0, 1}`:
`Semigroup.NonUnitalPowerset (Fin 3)` has a zero-divisor graph isomorphic to
`G(InfSemigroup (Set (Fin 3)))`, yet the two semigroups are not isomorphic. -/
theorem nonUnitalPowerset_not_mulEquiv_infSemigroup :
    Nonempty (Semigroup.zeroDivisorGraph (Semigroup.NonUnitalPowerset (Fin 3)) ≃g
        Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))) ∧
      ¬ Nonempty (Semigroup.NonUnitalPowerset (Fin 3) ≃* Semigroup.InfSemigroup (Set (Fin 3))) := by
  refine ⟨nonUnitalPowerset_fin_three_witness.2.2.2.2, ?_⟩
  rintro ⟨e⟩
  apply nonUnitalPowerset_no_identity (Fin 3)
  refine ⟨e.symm 1, fun a ↦ ?_⟩
  calc e.symm 1 * a = e.symm 1 * e.symm (e a) := by rw [e.symm_apply_apply]
    _ = e.symm (1 * e a) := (map_mul e.symm 1 (e a)).symm
    _ = a := by rw [one_mul, e.symm_apply_apply]

end Witnesses

end Papers.arxiv_2604_15535
