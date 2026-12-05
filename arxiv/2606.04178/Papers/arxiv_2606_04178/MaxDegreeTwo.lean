module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Guillaume and Tyriana Williams, "A
   Structural Approach to Burning Number", arXiv:2606.04178 (v3), https://arxiv.org/abs/2606.04178.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BurningBounds

/-!
# Maximum-Degree Characterization of Graphs with Burning Number 2

Formalizes Section 3.1 (Theorem 3.1) of Jean Guillaume and Tyriana Williams,
*A Structural Approach to Burning Number* (`arXiv:2606.04178v3`): for any nontrivial finite simple
graph `G` on `n = Fintype.card V` vertices, `G.burningNumber = 2` holds if and only if `G`
possesses a vertex of degree at least `n - 2` (equivalently `n ≤ G.maxDegree + 2`, or
`Fintype.card V - 2 ≤ G.maxDegree` when `2 ≤ Fintype.card V`). Also records the single-vertex
degeneracy witness showing why `Fintype.card V - 2 ≤ G.maxDegree` requires the Section 1 standing
nontriviality assumption `[Nontrivial V]`.

## Main declarations

- `Papers.arxiv_2606_04178.burningNumber_le_two_of_card_le_degree_add_two`,
  `Papers.arxiv_2606_04178.exists_card_le_degree_add_two_of_burningNumber_le_two`,
  `Papers.arxiv_2606_04178.burningNumber_le_two_iff_exists_card_le_degree_add_two`
- `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_exists_card_le_degree_add_two`,
  `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_card_le_maxDegree_add_two`,
  `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_card_sub_two_le_maxDegree`
- `Papers.arxiv_2606_04178.card_sub_two_le_maxDegree_and_burningNumber_eq_one_unit`
- `Papers.arxiv_2606_04178.burningNumber_eq_two_pathGraph_three`,
  `Papers.arxiv_2606_04178.burningNumber_ne_two_pathGraph_five`

## Source correspondence

- Section 3.1, Theorem 3.1 (`arXiv:2606.04178v3`):
  `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_card_sub_two_le_maxDegree`,
  `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_card_le_maxDegree_add_two`,
  `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_exists_card_le_degree_add_two`.
-/

@[expose] public section

namespace Papers.arxiv_2606_04178

open SimpleGraph

section MaxDegreeCharacterization

variable {V : Type*} [Fintype V]

/-- Sufficiency at vertex level: if `v : V` satisfies `Fintype.card V ≤ G.degree v + 2`, then
`G.burningNumber ≤ 2` (choosing `v` in round `0` leaves at most one non-neighbor, chosen in round
`1`). -/
theorem burningNumber_le_two_of_card_le_degree_add_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : Fintype.card V ≤ G.degree v + 2) : G.burningNumber ≤ 2 := by
  classical
  let nonNbrs : Finset V := (Finset.univ.erase v) \ G.neighborFinset v
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
  have hcard_erase : (Finset.univ.erase v : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hcard_nonNbrs : nonNbrs.card ≤ 1 := by
    have hdiff : nonNbrs.card = (Finset.univ.erase v).card - (G.neighborFinset v).card :=
      Finset.card_sdiff_of_subset hsub
    rw [hdiff, hcard_erase, card_neighborFinset_eq_degree]
    omega
  by_cases hne : nonNbrs.Nonempty
  · obtain ⟨v', hv'⟩ := hne
    have honly : ∀ y ∈ nonNbrs, y = v' := fun y hy ↦
      Finset.card_le_one.mp hcard_nonNbrs y hy v' hv'
    refine burningNumber_le_of_isBurningSeq (m := 2) (x := ![v, v']) ?_
    rw [isBurningSeq_iff]
    intro y
    by_cases hy_eq : y = v
    · subst hy_eq; exact ⟨0, by simp⟩
    · by_cases hadj : G.Adj v y
      · refine ⟨0, ?_⟩
        simpa using edist_le (Adj.toWalk hadj)
      · have hy_mem : y ∈ nonNbrs := Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy_eq, Finset.mem_univ y⟩,
            fun h ↦ hadj ((G.mem_neighborFinset v y).mp h)⟩
        obtain rfl : y = v' := honly y hy_mem
        exact ⟨1, by simp⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have huniv : G.IsUniversal v := fun y hvy ↦ by
      by_contra hnadj
      have hy_mem : y ∈ nonNbrs := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hvy.symm, Finset.mem_univ y⟩,
          fun h ↦ hnadj ((G.mem_neighborFinset v y).mp h)⟩
      rw [hne] at hy_mem
      exact Finset.notMem_empty y hy_mem
    exact huniv.burningNumber_le_two

/-- Necessity at vertex level: on any nonempty finite simple graph `G` with `G.burningNumber ≤ 2`,
some vertex `v : V` satisfies `Fintype.card V ≤ G.degree v + 2`. -/
theorem exists_card_le_degree_add_two_of_burningNumber_le_two [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.burningNumber ≤ 2) :
    ∃ v : V, Fintype.card V ≤ G.degree v + 2 := by
  classical
  obtain ⟨x, hx⟩ := burningNumber_le_iff.mp hG
  refine ⟨x 0, ?_⟩
  have hcov : (Finset.univ : Finset V) ⊆
      insert (x 0) (insert (x 1) (G.neighborFinset (x 0))) := by
    intro y _
    obtain ⟨k, hk⟩ := isBurningSeq_iff.mp hx y
    fin_cases k
    · simp only [Fin.zero_eta, Nat.sub_zero] at hk
      have h1 : G.edist (x 0) y ≤ 1 := by simpa using hk
      rcases edist_le_one_iff_adj_or_eq.mp h1 with hadj | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((G.mem_neighborFinset (x 0) y).mpr hadj))
      · exact Finset.mem_insert_self _ _
    · simp only [Fin.mk_one, Nat.sub_self, Nat.cast_zero, nonpos_iff_eq_zero,
        edist_eq_zero_iff] at hk
      subst hk
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : Fintype.card V ≤ (insert (x 0) (insert (x 1) (G.neighborFinset (x 0)))).card := by
    simpa only [Finset.card_univ] using Finset.card_le_card hcov
  have hins1 : (insert (x 0) (insert (x 1) (G.neighborFinset (x 0)))).card ≤
      (insert (x 1) (G.neighborFinset (x 0))).card + 1 := Finset.card_insert_le _ _
  have hins2 : (insert (x 1) (G.neighborFinset (x 0))).card ≤
      (G.neighborFinset (x 0)).card + 1 := Finset.card_insert_le _ _
  rw [card_neighborFinset_eq_degree] at hins2
  omega

/-- On any nonempty finite simple graph `G`, `G.burningNumber ≤ 2` holds if and only if some vertex
has degree at least `Fintype.card V - 2` (in subtraction-free form
`Fintype.card V ≤ G.degree v + 2`). -/
theorem burningNumber_le_two_iff_exists_card_le_degree_add_two [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.burningNumber ≤ 2 ↔ ∃ v : V, Fintype.card V ≤ G.degree v + 2 :=
  ⟨exists_card_le_degree_add_two_of_burningNumber_le_two,
    fun ⟨_, hv⟩ ↦ burningNumber_le_two_of_card_le_degree_add_two hv⟩

/-- On any nontrivial finite simple graph `G`, `G.burningNumber = 2` holds if and only if `G`
possesses a vertex `v` with `Fintype.card V ≤ G.degree v + 2`. -/
theorem burningNumber_eq_two_iff_exists_card_le_degree_add_two [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.burningNumber = 2 ↔ ∃ v : V, Fintype.card V ≤ G.degree v + 2 := by
  rw [← burningNumber_le_two_iff_exists_card_le_degree_add_two]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h (two_le_burningNumber G)⟩

/-- On any nontrivial finite simple graph `G`, `G.burningNumber = 2` holds if and only if
`Fintype.card V ≤ G.maxDegree + 2`. -/
theorem burningNumber_eq_two_iff_card_le_maxDegree_add_two [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.burningNumber = 2 ↔ Fintype.card V ≤ G.maxDegree + 2 := by
  rw [burningNumber_eq_two_iff_exists_card_le_degree_add_two]
  refine ⟨fun ⟨v, hv⟩ ↦ hv.trans (Nat.add_le_add_right (G.degree_le_maxDegree v) 2), fun hmax ↦ ?_⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, hv ▸ hmax⟩

/-- For any nontrivial finite simple graph `G`, `G.burningNumber = 2` holds if and only if
`Fintype.card V - 2 ≤ G.maxDegree`. -/
theorem burningNumber_eq_two_iff_card_sub_two_le_maxDegree [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.burningNumber = 2 ↔ Fintype.card V - 2 ≤ G.maxDegree := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [burningNumber_eq_two_iff_card_le_maxDegree_add_two]
  omega

/-- Single-vertex boundary check: on `Unit`, `(⊥ : SimpleGraph Unit)` satisfies
`Fintype.card Unit - 2 ≤ maxDegree` (`0 ≤ 0`) while its burning number is `1 ≠ 2`, showing that
`[Nontrivial V]` (`|V| ≥ 2`) is needed for `G.burningNumber = 2 ↔ Fintype.card V - 2 ≤ G.maxDegree`.
-/
theorem card_sub_two_le_maxDegree_and_burningNumber_eq_one_unit :
    Fintype.card Unit - 2 ≤ (⊥ : SimpleGraph Unit).maxDegree ∧
      (⊥ : SimpleGraph Unit).burningNumber = 1 :=
  ⟨Nat.zero_le _, by simp⟩

end MaxDegreeCharacterization

section Benchmarks

/-- Positive nontrivial witness: `pathGraph 3` has `maxDegree = 2 ≥ 3 - 2` and burning number `2`.
-/
theorem burningNumber_eq_two_pathGraph_three :
    (pathGraph 3).burningNumber = 2 ∧ Fintype.card (Fin 3) - 2 ≤ (pathGraph 3).maxDegree := by
  refine ⟨?_, ?_⟩
  · rw [burningNumber_eq_two_iff_exists_card_le_degree_add_two]
    exact ⟨1, by decide⟩
  · have hdeg : (pathGraph 3).degree 1 = 2 := by decide
    have hle := (pathGraph 3).degree_le_maxDegree 1
    rw [Fintype.card_fin]
    omega

/-- Negative nontrivial witness: `pathGraph 5` has `maxDegree = 2 < 5 - 2` and burning number
`3 ≠ 2`. -/
theorem burningNumber_ne_two_pathGraph_five :
    (pathGraph 5).burningNumber = 3 ∧ (pathGraph 5).maxDegree < Fintype.card (Fin 5) - 2 := by
  refine ⟨?_, ?_⟩
  · rw [burningNumber_pathGraph]
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le, Real.sqrt_le_iff]; norm_num
    · refine Nat.succ_le_of_lt ?_
      rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]; norm_num
  · have hmax : (pathGraph 5).maxDegree ≤ 2 :=
      (pathGraph 5).maxDegree_le_of_forall_degree_le 2 fun v ↦ by fin_cases v <;> decide
    rw [Fintype.card_fin]
    omega

end Benchmarks

end Papers.arxiv_2606_04178
