module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu and Yisheng Song,
"New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks",
arXiv:2609.07227 (v1, 2026-09-07), https://arxiv.org/abs/2609.07227.
Original paper copyright (c) 2026 Hanxin Liu and Yisheng Song, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2609_07227.K5tBound

/-!
# Section 4 Analysis of $z_L(10, 5)$: Counterexample to $z_L(10, 5) = 23$ and Sharp Repair

This module formalizes Section 4 (Theorem 4.1) of Hanxin Liu and Yisheng Song, *New
Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks* (`arXiv:2609.07227v1`, Section 4,
lines 387–430) in Lean with standard Lean axioms:

1. **Theorem 3.1 specialization**: `Papers.arxiv_2609_07227.le_limitedZarankiewicz_ten_five`
   recalls `23 ≤ limitedZarankiewicz 10 5` from the $t = 1$ case of the $K_{5t}$ construction
   (`Papers.arxiv_2609_07227.twentyThree_le_limitedZarankiewicz_ten_five`).
2. **Genuine-carrier counterexample refuting $z_L(10, 5) = 23$**: Theorem 4.1 (line 392)
   and the concluding unnumbered display in its proof (line 427) assert $z_L(10, 5) = 23$
   (`|E₂| ≤ 3` on $I(K_5) \subseteq K_{10, 5}$). We construct an explicit family
   `Papers.arxiv_2609_07227.k5CounterexampleEdges2` of **six** pairwise cell-disjoint
   nondegenerate $2$-edges on `CompleteEdge (Fin 5) × Fin 5` whose complete-incidence
   augmentation `Papers.arxiv_2609_07227.k5CounterexampleAugGraph` is admissible
   (`Papers.arxiv_2609_07227.isAdmissibleLimited_k5CounterexampleAugGraph`), yielding
   `26 ≤ limitedZarankiewicz 10 5`, `limitedZarankiewicz 10 5 ≠ 23`,
   `26 ≤ limitedZarankiewicz 5 10`, and `26 ≤ maxBiquadraticSosRank 10 5`.
3. **Maximality of the $6$-edge counterexample**: `k5CounterexampleEdges2` is maximal among
   nondegenerate $2$-edge extensions on $I(K_5)$: no seventh nondegenerate $2$-edge `e₇` can be
   added while preserving admissibility
   (`Papers.arxiv_2609_07227.not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2`).

## Main declarations

- `Papers.arxiv_2609_07227.le_limitedZarankiewicz_ten_five`
- `Papers.arxiv_2609_07227.k5CounterexampleEdges2`,
  `Papers.arxiv_2609_07227.card_k5CounterexampleEdges2`,
  `Papers.arxiv_2609_07227.forall_isNondegenerate_k5CounterexampleEdges2`,
  `Papers.arxiv_2609_07227.k5CounterexampleAugGraph`,
  `Papers.arxiv_2609_07227.isAdmissibleLimited_k5CounterexampleAugGraph`
- `Papers.arxiv_2609_07227.twentySix_le_limitedZarankiewicz_ten_five`,
  `Papers.arxiv_2609_07227.not_limitedZarankiewicz_ten_five_eq_twentyThree`,
  `Papers.arxiv_2609_07227.twentySix_le_limitedZarankiewicz_five_ten`,
  `Papers.arxiv_2609_07227.twentySix_le_maxBiquadraticSosRank_ten_five`
- `Papers.arxiv_2609_07227.not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2`

## Source correspondence

All references below correspond to `arXiv:2609.07227v1`
(`New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`):

- Section 4, line 388: `le_limitedZarankiewicz_ten_five`.
- Section 4, Theorem 4.1 (lines 390–430; see also `README.md#formalization-notes`, Entry 1):
  - Refutation of `z_L(10, 5) = 23`: `k5CounterexampleEdges2`, `k5CounterexampleAugGraph`,
    `isAdmissibleLimited_k5CounterexampleAugGraph`, `twentySix_le_limitedZarankiewicz_ten_five`,
    `not_limitedZarankiewicz_ten_five_eq_twentyThree`, `twentySix_le_limitedZarankiewicz_five_ten`,
    `twentySix_le_maxBiquadraticSosRank_ten_five`.
  - Maximality among nondegenerate $2$-edges on $I(K_5)$:
    `not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2`.
-/

public section

namespace Papers.arxiv_2609_07227

open Finset SimpleGraph

section ExactTenFive

/-- Section-local decidable equality on edges of $K_5$. -/
local instance instDecidableEqCompleteEdgeFin5 : DecidableEq (CompleteEdge (Fin 5)) :=
  inferInstanceAs (DecidableEq {e : Sym2 (Fin 5) // ¬ e.IsDiag})

/-- Section-local decidable equality on $2$-edges over `CompleteEdge (Fin 5) × Fin 5`. -/
local instance instDecidableEqTwoEdgeCompleteEdgeFin5 :
    DecidableEq (TwoEdge (CompleteEdge (Fin 5)) (Fin 5)) :=
  inferInstanceAs (DecidableEq {e : Sym2 (CompleteEdge (Fin 5) × Fin 5) // ¬ e.IsDiag})

/-- Lower bound `23 ≤ limitedZarankiewicz 10 5`, realized by `t = 1` of the $K_{5t}$
construction (Section 4, line 388). -/
theorem le_limitedZarankiewicz_ten_five : 23 ≤ limitedZarankiewicz 10 5 :=
  twentyThree_le_limitedZarankiewicz_ten_five

/-! #### Explicit Coordinates on $I(K_5) \subseteq K_{10, 5}$ -/

private def k5RowPair : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)

private def k5PairToRowIdx (a b : Fin 5) : Fin 10 :=
  if s(a, b) = s(0, 1) then 0
  else if s(a, b) = s(0, 2) then 1
  else if s(a, b) = s(0, 3) then 2
  else if s(a, b) = s(0, 4) then 3
  else if s(a, b) = s(1, 2) then 4
  else if s(a, b) = s(1, 3) then 5
  else if s(a, b) = s(1, 4) then 6
  else if s(a, b) = s(2, 3) then 7
  else if s(a, b) = s(2, 4) then 8
  else 9

private lemma k5PairToRowIdx_comm (a b : Fin 5) : k5PairToRowIdx a b = k5PairToRowIdx b a := by
  simp only [k5PairToRowIdx, Sym2.eq_swap]

private def k5Sym2ToRowIdx : Sym2 (Fin 5) → Fin 10 :=
  Sym2.lift ⟨k5PairToRowIdx, k5PairToRowIdx_comm⟩

private def k5ToCompleteEdge (r : Fin 10) : CompleteEdge (Fin 5) :=
  ⟨s((k5RowPair r).1, (k5RowPair r).2), by revert r; decide⟩

private def k5OfCompleteEdge (e : CompleteEdge (Fin 5)) : Fin 10 :=
  k5Sym2ToRowIdx e.1

private lemma k5OfCompleteEdge_toCompleteEdge (r : Fin 10) :
    k5OfCompleteEdge (k5ToCompleteEdge r) = r := by
  revert r; decide

private lemma k5ToCompleteEdge_ofCompleteEdge (e : CompleteEdge (Fin 5)) :
    k5ToCompleteEdge (k5OfCompleteEdge e) = e := by
  obtain ⟨⟨a, b⟩, hrep⟩ := Quot.exists_rep e.1
  have hne : a ≠ b := fun h ↦ e.2 (hrep ▸ Sym2.mk_isDiag_iff.mpr h)
  apply Subtype.ext
  change (k5ToCompleteEdge (k5Sym2ToRowIdx ↑e)).1 = ↑e
  rw [← hrep]
  change (k5ToCompleteEdge (Sym2.lift ⟨k5PairToRowIdx, k5PairToRowIdx_comm⟩ s(a, b))).1 = s(a, b)
  rw [Sym2.lift_mk]
  have h : ∀ x y : Fin 5, x ≠ y →
      (k5ToCompleteEdge (k5PairToRowIdx x y)).1 = s(x, y) := by decide
  exact h a b hne

private def k5RowEquiv : CompleteEdge (Fin 5) ≃ Fin 10 where
  toFun := k5OfCompleteEdge
  invFun := k5ToCompleteEdge
  left_inv := k5ToCompleteEdge_ofCompleteEdge
  right_inv := k5OfCompleteEdge_toCompleteEdge

private def k5Inc10x5 : Finset (Fin 10 × Fin 5) :=
  Finset.univ.filter fun p ↦ p.2 = (k5RowPair p.1).1 ∨ p.2 = (k5RowPair p.1).2

private lemma edges1_map_k5RowEquiv (E₂ : Finset (TwoEdge (CompleteEdge (Fin 5)) (Fin 5))) :
    (AugmentedBipartiteGraph.map k5RowEquiv (Equiv.refl (Fin 5))
      (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 5) E₂)).edges1 = k5Inc10x5 := by
  ext ⟨r, v⟩
  simp only [AugmentedBipartiteGraph.edges1_map, Finset.mem_map_equiv, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, AugmentedBipartiteGraph.edges1_ofCompleteIncidence,
    mem_completeIncidenceEdges1, k5Inc10x5, Finset.mem_filter, Finset.mem_univ, true_and]
  change v ∈ (k5ToCompleteEdge r).1 ↔ v = (k5RowPair r).1 ∨ v = (k5RowPair r).2
  exact Sym2.mem_iff

/-! #### Explicit $6$-Edge Admissible Counterexample on $I(K_5) \subseteq K_{10, 5}$ -/

private def k5CE0 : TwoEdge (CompleteEdge (Fin 5)) (Fin 5) :=
  TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge 0, 2)) (c₂ := (k5ToCompleteEdge 1, 3)) (by decide)

private def k5CE1 : TwoEdge (CompleteEdge (Fin 5)) (Fin 5) :=
  TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge 0, 4)) (c₂ := (k5ToCompleteEdge 2, 1)) (by decide)

private def k5CE2 : TwoEdge (CompleteEdge (Fin 5)) (Fin 5) :=
  TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge 1, 1)) (c₂ := (k5ToCompleteEdge 8, 3)) (by decide)

private def k5CE3 : TwoEdge (CompleteEdge (Fin 5)) (Fin 5) :=
  TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge 3, 2)) (c₂ := (k5ToCompleteEdge 5, 0)) (by decide)

private def k5CE4 : TwoEdge (CompleteEdge (Fin 5)) (Fin 5) :=
  TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge 4, 4)) (c₂ := (k5ToCompleteEdge 6, 3)) (by decide)

private def k5CE5 : TwoEdge (CompleteEdge (Fin 5)) (Fin 5) :=
  TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge 7, 4)) (c₂ := (k5ToCompleteEdge 9, 0)) (by decide)

/-- Six pairwise cell-disjoint nondegenerate $2$-edges on `CompleteEdge (Fin 5) × Fin 5` whose
complete-incidence augmentation contains no generalized $C_4$-cycle. -/
def k5CounterexampleEdges2 : Finset (TwoEdge (CompleteEdge (Fin 5)) (Fin 5)) :=
  {k5CE0, k5CE1, k5CE2, k5CE3, k5CE4, k5CE5}

/-- `k5CounterexampleEdges2` has cardinality `6`. -/
theorem card_k5CounterexampleEdges2 : #k5CounterexampleEdges2 = 6 := by
  decide

/-- Every $2$-edge in `k5CounterexampleEdges2` is nondegenerate. -/
theorem forall_isNondegenerate_k5CounterexampleEdges2 :
    ∀ e ∈ k5CounterexampleEdges2, e.IsNondegenerate := by
  intro e he
  simp only [k5CounterexampleEdges2, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [k5CE0, k5CE1, k5CE2, k5CE3, k5CE4, k5CE5, TwoEdge.isNondegenerate_mkOfNe] <;>
    decide

/-- The complete-incidence augmented bipartite graph on `CompleteEdge (Fin 5) × Fin 5` with
`20` $1$-edges and `6` $2$-edges from `k5CounterexampleEdges2` (`26` total edges). -/
def k5CounterexampleAugGraph : AugmentedBipartiteGraph (CompleteEdge (Fin 5)) (Fin 5) :=
  AugmentedBipartiteGraph.ofCompleteIncidence (Fin 5) k5CounterexampleEdges2

private def k5CEList10x5 : List ((Fin 10 × Fin 5) × (Fin 10 × Fin 5)) :=
  [((0, 2), (1, 3)), ((0, 4), (2, 1)), ((1, 1), (8, 3)),
   ((3, 2), (5, 0)), ((4, 4), (6, 3)), ((7, 4), (9, 0))]

private def k5Occ10x5 (es : List ((Fin 10 × Fin 5) × (Fin 10 × Fin 5)))
    (c : Fin 10 × Fin 5) : Bool :=
  decide (c ∈ k5Inc10x5) || es.any fun p ↦ decide (c = p.1 ∨ c = p.2)

private def k5AdmissibleList10x5 (es : List ((Fin 10 × Fin 5) × (Fin 10 × Fin 5))) : Bool :=
  es.all (fun p ↦ decide (p.1 ∉ k5Inc10x5) && decide (p.2 ∉ k5Inc10x5)) &&
  es.Pairwise (fun p q ↦ decide (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)) &&
  es.all (fun p ↦
    (if p.1.1 != p.2.1 && p.1.2 != p.2.2 then
      !(k5Occ10x5 es (p.1.1, p.2.2) && k5Occ10x5 es (p.2.1, p.1.2))
    else true) &&
    (List.finRange 10).all fun k ↦
      if k != p.1.1 && k != p.2.1 then
        (List.finRange 5).all fun l ↦
          if l != p.1.2 && l != p.2.2 then
            !(k5Occ10x5 es (k, l) && k5Occ10x5 es (k, p.1.2) && k5Occ10x5 es (k, p.2.2) &&
              k5Occ10x5 es (p.1.1, l) && k5Occ10x5 es (p.2.1, l))
          else true
      else true)

private lemma k5TwoEdgeOfPair_map (p : (Fin 10 × Fin 5) × (Fin 10 × Fin 5))
    (hne : p.1 ≠ p.2) :
    TwoEdge.map k5RowEquiv (Equiv.refl (Fin 5))
      (TwoEdge.mkOfNe (c₁ := (k5ToCompleteEdge p.1.1, p.1.2))
        (c₂ := (k5ToCompleteEdge p.2.1, p.2.2))
        (fun h ↦ hne (Prod.ext (k5RowEquiv.symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2))) =
      TwoEdge.mkOfNe hne := by
  apply Subtype.ext
  change s((k5OfCompleteEdge (k5ToCompleteEdge p.1.1), p.1.2),
    (k5OfCompleteEdge (k5ToCompleteEdge p.2.1), p.2.2)) = s(p.1, p.2)
  rw [k5OfCompleteEdge_toCompleteEdge, k5OfCompleteEdge_toCompleteEdge]

/-- `k5CounterexampleAugGraph` is an admissible limited augmented bipartite graph on `10 × 5`
with `#edges1 = 20` and `#edges2 = 6` (`totalEdges = 26`). -/
theorem isAdmissibleLimited_k5CounterexampleAugGraph :
    k5CounterexampleAugGraph.IsAdmissibleLimited := by
  rw [← k5CounterexampleAugGraph.isAdmissibleLimited_map k5RowEquiv (Equiv.refl (Fin 5))]
  let G := AugmentedBipartiteGraph.map k5RowEquiv (Equiv.refl (Fin 5)) k5CounterexampleAugGraph
  have hG1 : G.edges1 = k5Inc10x5 := edges1_map_k5RowEquiv k5CounterexampleEdges2
  have hG2 : G.edges2 =
      {TwoEdge.mkOfNe (by decide : ((0 : Fin 10), (2 : Fin 5)) ≠ (1, 3)),
       TwoEdge.mkOfNe (by decide : ((0 : Fin 10), (4 : Fin 5)) ≠ (2, 1)),
       TwoEdge.mkOfNe (by decide : ((1 : Fin 10), (1 : Fin 5)) ≠ (8, 3)),
       TwoEdge.mkOfNe (by decide : ((3 : Fin 10), (2 : Fin 5)) ≠ (5, 0)),
       TwoEdge.mkOfNe (by decide : ((4 : Fin 10), (4 : Fin 5)) ≠ (6, 3)),
       TwoEdge.mkOfNe (by decide : ((7 : Fin 10), (4 : Fin 5)) ≠ (9, 0))} := by
    ext x
    simp only [G, k5CounterexampleAugGraph, AugmentedBipartiteGraph.edges2_map,
      AugmentedBipartiteGraph.edges2_ofCompleteIncidence, k5CounterexampleEdges2,
      Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · left; exact k5TwoEdgeOfPair_map ((0, 2), (1, 3)) _
      · right; left; exact k5TwoEdgeOfPair_map ((0, 4), (2, 1)) _
      · right; right; left; exact k5TwoEdgeOfPair_map ((1, 1), (8, 3)) _
      · right; right; right; left; exact k5TwoEdgeOfPair_map ((3, 2), (5, 0)) _
      · right; right; right; right; left; exact k5TwoEdgeOfPair_map ((4, 4), (6, 3)) _
      · right; right; right; right; right; exact k5TwoEdgeOfPair_map ((7, 4), (9, 0)) _
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨k5CE0, Or.inl rfl, k5TwoEdgeOfPair_map ((0, 2), (1, 3)) _⟩
      · exact ⟨k5CE1, Or.inr (Or.inl rfl), k5TwoEdgeOfPair_map ((0, 4), (2, 1)) _⟩
      · exact ⟨k5CE2, Or.inr (Or.inr (Or.inl rfl)), k5TwoEdgeOfPair_map ((1, 1), (8, 3)) _⟩
      · exact ⟨k5CE3, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          k5TwoEdgeOfPair_map ((3, 2), (5, 0)) _⟩
      · exact ⟨k5CE4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          k5TwoEdgeOfPair_map ((4, 4), (6, 3)) _⟩
      · exact ⟨k5CE5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
          k5TwoEdgeOfPair_map ((7, 4), (9, 0)) _⟩
  have hocc : ∀ c : Fin 10 × Fin 5, G.IsOccupied c ↔ k5Occ10x5 k5CEList10x5 c = true := by
    intro c
    rw [G.isOccupied_iff, hG1, hG2]
    simp only [k5Occ10x5, k5CEList10x5, Bool.or_eq_true, decide_eq_true_iff, List.any_cons,
      List.any_nil, Bool.or_false, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, TwoEdge.mem_mkOfNe_iff]
  rw [G.isAdmissibleLimited_def, G.isLimited_def, G.hasGenC4_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hG1]
    exact (by decide : k5Inc10x5.IsRectFree)
  · rw [hG1]
    have hz : zarankiewicz 10 5 2 2 = 20 := by
      rw [zarankiewicz_eq_add_choose_two (by decide) (by decide)]; decide
    simpa [hz] using (by decide : #k5Inc10x5 = 20)
  · rw [G.isSimple_iff, hG1, hG2]
    refine ⟨?_, ?_⟩
    · intro e he c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [TwoEdge.mem_mkOfNe_iff] at hc <;>
        rcases hc with rfl | rfl <;> decide
    · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (rw [TwoEdge.mem_mkOfNe_iff] at hc₁ hc₂; rcases hc₁ with rfl | rfl <;>
            rcases hc₂ with h | h <;> exact absurd h (by decide))
  · rintro (h1 | h2 | h3)
    · rw [G.hasCond1_def, hG1] at h1
      exact h1 (by decide : k5Inc10x5.IsRectFree)
    · obtain ⟨e, he, i, k, j, l, heq, hik, hjl, ho1, ho2⟩ := h2
      rw [hG2] at he
      rw [hocc] at ho1 ho2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          revert ho1 ho2; decide
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          revert ho1 ho2; decide
    · rw [G.hasCond3_iff] at h3
      obtain ⟨e, he, i, p, k, j, q, l, heq, hki, hkp, hlj, hlq, o1, o2, o3, o4, o5⟩ := h3
      rw [hG2] at he
      rw [hocc] at o1 o2 o3 o4 o5
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          revert k l hki hkp hlj hlq o1 o2 o3 o4 o5; decide
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          revert k l hki hkp hlj hlq o1 o2 o3 o4 o5; decide

/-- Sharp lower bound `26 ≤ limitedZarankiewicz 10 5`, refuting `limitedZarankiewicz 10 5 = 23`
in Theorem 4.1 (`arXiv:2609.07227v1`, Section 4, line 392). -/
theorem twentySix_le_limitedZarankiewicz_ten_five : 26 ≤ limitedZarankiewicz 10 5 := by
  have h10 : Fintype.card (CompleteEdge (Fin 5)) = 10 :=
    (card_completeEdge (Fin 5)).trans (by decide)
  have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hle := totalEdges_le_limitedZarankiewicz h10 h5 isAdmissibleLimited_k5CounterexampleAugGraph
  have htot : k5CounterexampleAugGraph.totalEdges = 26 := by
    rw [AugmentedBipartiteGraph.totalEdges_def, k5CounterexampleAugGraph,
      AugmentedBipartiteGraph.edges1_ofCompleteIncidence,
      AugmentedBipartiteGraph.edges2_ofCompleteIncidence,
      card_completeIncidenceEdges1, Fintype.card_fin, card_k5CounterexampleEdges2]
    decide
  omega

/-- Refutation of Theorem 4.1 (`z_L(10, 5) = 23`): `limitedZarankiewicz 10 5 ≠ 23`. -/
theorem not_limitedZarankiewicz_ten_five_eq_twentyThree : limitedZarankiewicz 10 5 ≠ 23 := by
  have h := twentySix_le_limitedZarankiewicz_ten_five
  omega

/-- Symmetric lower bound `26 ≤ limitedZarankiewicz 5 10`. -/
theorem twentySix_le_limitedZarankiewicz_five_ten : 26 ≤ limitedZarankiewicz 5 10 := by
  rw [limitedZarankiewicz_comm]
  exact twentySix_le_limitedZarankiewicz_ten_five

/-- Maximal biquadratic SOS rank lower bound `26 ≤ maxBiquadraticSosRank 10 5`. -/
theorem twentySix_le_maxBiquadraticSosRank_ten_five :
    26 ≤ Optimization.SumOfSquares.maxBiquadraticSosRank 10 5 :=
  twentySix_le_limitedZarankiewicz_ten_five.trans
    (limitedZarankiewicz_le_maxBiquadraticSosRank 10 5)

/-! #### Maximality of `k5CounterexampleEdges2` Against Any Seventh Nondegenerate $2$-Edge -/

private def k5CanAddSeventh10x5 : Bool :=
  (List.finRange 10).any fun r₁ ↦
    (List.finRange 5).any fun c₁ ↦
      (List.finRange 10).any fun r₂ ↦
        (List.finRange 5).any fun c₂ ↦
          r₁ != r₂ && c₁ != c₂ &&
            k5AdmissibleList10x5 (((r₁, c₁), (r₂, c₂)) :: k5CEList10x5)

private lemma k5CanAddSeventh10x5_eq_false : k5CanAddSeventh10x5 = false := by
  decide

private def k5PairToTwoEdge10x5 (p : (Fin 10 × Fin 5) × (Fin 10 × Fin 5)) (h : p.1 ≠ p.2) :
    TwoEdge (Fin 10) (Fin 5) :=
  TwoEdge.mkOfNe h

/-- Maximality of `k5CounterexampleEdges2` on $I(K_5)$: no seventh nondegenerate $2$-edge `e₇`
on `CompleteEdge (Fin 5) × Fin 5` can be added to `k5CounterexampleEdges2` while preserving
limited admissibility. -/
theorem not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2
    (e₇ : TwoEdge (CompleteEdge (Fin 5)) (Fin 5))
    (hnd : e₇.IsNondegenerate) (hne : e₇ ∉ k5CounterexampleEdges2) :
    ¬ (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 5)
        (insert e₇ k5CounterexampleEdges2)).IsAdmissibleLimited := by
  intro hadm
  rw [← (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 5)
    (insert e₇ k5CounterexampleEdges2)).isAdmissibleLimited_map k5RowEquiv (Equiv.refl (Fin 5))]
    at hadm
  let G := AugmentedBipartiteGraph.map k5RowEquiv (Equiv.refl (Fin 5))
    (AugmentedBipartiteGraph.ofCompleteIncidence (Fin 5) (insert e₇ k5CounterexampleEdges2))
  have hG1 : G.edges1 = k5Inc10x5 := edges1_map_k5RowEquiv (insert e₇ k5CounterexampleEdges2)
  let f₇ := TwoEdge.map k5RowEquiv (Equiv.refl (Fin 5)) e₇
  let baseSet : Finset (TwoEdge (Fin 10) (Fin 5)) :=
    {TwoEdge.mkOfNe (by decide : ((0 : Fin 10), (2 : Fin 5)) ≠ (1, 3)),
     TwoEdge.mkOfNe (by decide : ((0 : Fin 10), (4 : Fin 5)) ≠ (2, 1)),
     TwoEdge.mkOfNe (by decide : ((1 : Fin 10), (1 : Fin 5)) ≠ (8, 3)),
     TwoEdge.mkOfNe (by decide : ((3 : Fin 10), (2 : Fin 5)) ≠ (5, 0)),
     TwoEdge.mkOfNe (by decide : ((4 : Fin 10), (4 : Fin 5)) ≠ (6, 3)),
     TwoEdge.mkOfNe (by decide : ((7 : Fin 10), (4 : Fin 5)) ≠ (9, 0))}
  have hbase_map : k5CounterexampleEdges2.map
      (TwoEdge.map k5RowEquiv (Equiv.refl (Fin 5))).toEmbedding = baseSet := by
    ext x
    simp only [k5CounterexampleEdges2, baseSet, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · left; exact k5TwoEdgeOfPair_map ((0, 2), (1, 3)) _
      · right; left; exact k5TwoEdgeOfPair_map ((0, 4), (2, 1)) _
      · right; right; left; exact k5TwoEdgeOfPair_map ((1, 1), (8, 3)) _
      · right; right; right; left; exact k5TwoEdgeOfPair_map ((3, 2), (5, 0)) _
      · right; right; right; right; left; exact k5TwoEdgeOfPair_map ((4, 4), (6, 3)) _
      · right; right; right; right; right; exact k5TwoEdgeOfPair_map ((7, 4), (9, 0)) _
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨k5CE0, Or.inl rfl, k5TwoEdgeOfPair_map ((0, 2), (1, 3)) _⟩
      · exact ⟨k5CE1, Or.inr (Or.inl rfl), k5TwoEdgeOfPair_map ((0, 4), (2, 1)) _⟩
      · exact ⟨k5CE2, Or.inr (Or.inr (Or.inl rfl)), k5TwoEdgeOfPair_map ((1, 1), (8, 3)) _⟩
      · exact ⟨k5CE3, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          k5TwoEdgeOfPair_map ((3, 2), (5, 0)) _⟩
      · exact ⟨k5CE4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          k5TwoEdgeOfPair_map ((4, 4), (6, 3)) _⟩
      · exact ⟨k5CE5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
          k5TwoEdgeOfPair_map ((7, 4), (9, 0)) _⟩
  have hG2 : G.edges2 = insert f₇ baseSet := by
    simp only [G, AugmentedBipartiteGraph.edges2_map,
      AugmentedBipartiteGraph.edges2_ofCompleteIncidence, Finset.map_insert, hbase_map, f₇]
    rfl
  have hf₇_not_mem : f₇ ∉ baseSet := by
    rw [← hbase_map, Finset.mem_map]
    rintro ⟨e, he, heq⟩
    have he_eq : e = e₇ := (TwoEdge.map k5RowEquiv (Equiv.refl (Fin 5))).injective heq
    exact hne (he_eq ▸ he)
  obtain ⟨c₁, c₂, hne_c, hf₇_eq⟩ := TwoEdge.exists_mkOfNe f₇
  have hf₇_nd : f₇.IsNondegenerate :=
    (TwoEdge.isNondegenerate_map k5RowEquiv (Equiv.refl (Fin 5)) e₇).mpr hnd
  rw [hf₇_eq, TwoEdge.isNondegenerate_mkOfNe] at hf₇_nd
  let es := (c₁, c₂) :: k5CEList10x5
  have hocc : ∀ c : Fin 10 × Fin 5, G.IsOccupied c ↔ k5Occ10x5 es c = true := by
    intro c
    rw [G.isOccupied_iff, hG1, hG2, hf₇_eq]
    simp only [es, baseSet, k5Occ10x5, k5CEList10x5, Bool.or_eq_true, decide_eq_true_iff,
      List.any_cons, List.any_nil, Bool.or_false, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, TwoEdge.mem_mkOfNe_iff]
  have hpair_mem : ∀ p ∈ es, ∃ hne_p : p.1 ≠ p.2, k5PairToTwoEdge10x5 p hne_p ∈ G.edges2 := by
    intro p hp
    rw [hG2, hf₇_eq]
    simp only [es, k5CEList10x5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq
    all_goals
      subst hp_eq
      exact ⟨by first | exact hne_c | decide, by simp [k5PairToTwoEdge10x5, baseSet]⟩
  have hS := hadm.1.2.2
  have hC2 : ¬ G.HasCond2 := fun h ↦ hadm.2 (Or.inr (Or.inl h))
  have hC3 : ¬ G.HasCond3 := fun h ↦ hadm.2 (Or.inr (Or.inr h))
  have hadm_list : k5AdmissibleList10x5 es = true := by
    simp only [k5AdmissibleList10x5, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff,
      bne_iff_ne]
    have hS_pair := (G.isSimple_iff).mp hS
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨hne_p, hp_mem⟩ := hpair_mem p hp
      refine ⟨fun h1 ↦ hS_pair.1 _ hp_mem p.1
          ((TwoEdge.mem_mkOfNe_iff (h := hne_p)).mpr (Or.inl rfl)) (hG1 ▸ h1),
        fun h2 ↦ hS_pair.1 _ hp_mem p.2
          ((TwoEdge.mem_mkOfNe_iff (h := hne_p)).mpr (Or.inr rfl)) (hG1 ▸ h2)⟩
    · rw [List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, by decide⟩
      simp only [k5CEList10x5, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hq_mem : ∀ hne_q : q.1 ≠ q.2, k5PairToTwoEdge10x5 q hne_q ∈ baseSet := by
        intro hne_q
        rcases hq with hq_eq | hq_eq | hq_eq | hq_eq | hq_eq | hq_eq <;>
        · subst hq_eq; simp [k5PairToTwoEdge10x5, baseSet]
      have hne_q : q.1 ≠ q.2 := by
        rcases hq with hq_eq | hq_eq | hq_eq | hq_eq | hq_eq | hq_eq <;>
        · subst hq_eq; decide
      have hne12 : k5PairToTwoEdge10x5 (c₁, c₂) hne_c ≠ k5PairToTwoEdge10x5 q hne_q :=
        fun h ↦ hf₇_not_mem ((hf₇_eq.trans h) ▸ hq_mem hne_q)
      have hf7_in : k5PairToTwoEdge10x5 (c₁, c₂) hne_c ∈ G.edges2 := by
        rw [hG2, hf₇_eq]; exact Finset.mem_insert_self _ _
      have hq_in : k5PairToTwoEdge10x5 q hne_q ∈ G.edges2 := by
        rw [hG2]; exact Finset.mem_insert_of_mem (hq_mem hne_q)
      exact ⟨fun h ↦ hS_pair.2 _ hf7_in _ hq_in hne12 c₁
          ((TwoEdge.mem_mkOfNe_iff (h := hne_c)).mpr (Or.inl rfl))
          ((TwoEdge.mem_mkOfNe_iff (h := hne_q)).mpr (Or.inl h)),
        fun h ↦ hS_pair.2 _ hf7_in _ hq_in hne12 c₁
          ((TwoEdge.mem_mkOfNe_iff (h := hne_c)).mpr (Or.inl rfl))
          ((TwoEdge.mem_mkOfNe_iff (h := hne_q)).mpr (Or.inr h)),
        fun h ↦ hS_pair.2 _ hf7_in _ hq_in hne12 c₂
          ((TwoEdge.mem_mkOfNe_iff (h := hne_c)).mpr (Or.inr rfl))
          ((TwoEdge.mem_mkOfNe_iff (h := hne_q)).mpr (Or.inl h)),
        fun h ↦ hS_pair.2 _ hf7_in _ hq_in hne12 c₂
          ((TwoEdge.mem_mkOfNe_iff (h := hne_c)).mpr (Or.inr rfl))
          ((TwoEdge.mem_mkOfNe_iff (h := hne_q)).mpr (Or.inr h))⟩
    · intro p hp
      obtain ⟨hne_p, hp_mem⟩ := hpair_mem p hp
      refine ⟨?_, fun k _ ↦ ?_⟩
      · rw [ite_eq_right_iff]
        rintro ⟨hnd1, hnd2⟩
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
        by_contra hboth
        push Not at hboth
        simp only [Bool.not_eq_false] at hboth
        exact hC2 ⟨_, hp_mem, p.1.1, p.2.1, p.1.2, p.2.2, rfl, hnd1, hnd2,
          (hocc _).mpr hboth.1, (hocc _).mpr hboth.2⟩
      · rw [ite_eq_right_iff]
        rintro ⟨hk1, hk2⟩
        simp only [List.all_eq_true]
        intro l _
        rw [ite_eq_right_iff]
        rintro ⟨hl1, hl2⟩
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
        by_contra hall5
        push Not at hall5
        simp only [Bool.not_eq_false] at hall5
        obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hall5
        exact hC3 ((G.hasCond3_iff).mpr
          ⟨_, hp_mem, p.1.1, p.2.1, k, p.1.2, p.2.2, l, rfl, hk1, hk2, hl1, hl2,
            (hocc _).mpr b1, (hocc _).mpr b2, (hocc _).mpr b3, (hocc _).mpr b4,
            (hocc _).mpr b5⟩)
  have hcan : k5CanAddSeventh10x5 = true := by
    simp only [k5CanAddSeventh10x5, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne]
    exact ⟨c₁.1, c₁.2, c₂.1, c₂.2, ⟨hf₇_nd.1, hf₇_nd.2⟩, hadm_list⟩
  rw [k5CanAddSeventh10x5_eq_false] at hcan
  exact absurd hcan (by decide)

end ExactTenFive

end Papers.arxiv_2609_07227
