module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.UpperBounds

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Hypergraph Lower Bound (Theorem 1.2)

This module formalizes Section 3 of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover:
Structures and Algorithm"* (`arXiv:2605.21920`), proving that for any integer `n ≥ 3` there exists
a hypergraph `H` on `n + 3` vertices with `τ(H) = 3` and `\overrightarrow{τ}(H) = n`.

## Main definitions

- `Papers.«arxiv-2605.21920».lowerBoundHypergraph`: the hypergraph `H_G` on `V ⊕ Fin 3`
  associated to a graph `G` on `V`.

## Main results

- `Papers.«arxiv-2605.21920».minimal_isVertexCover_lowerBoundHypergraph` (Proposition 3.1 /
  `lem:construction-msc`),
- `Papers.«arxiv-2605.21920».sumCoverCost_A_before_B_lt` (Proposition 3.2 / `lem:a-to-b`),
- `Papers.«arxiv-2605.21920».isMinSumSetCover_lowerBoundHypergraph_A_before_B` (Lemma 3.3 /
  `lem:construction-mssc`),
- `Papers.«arxiv-2605.21920».thm_main_1` (Theorem 1.2 / `thm:main-1`).
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section Construction

variable {V : Type*}

/-- The vertex subset `A = V(G)` embedded as the left summand of `V ⊕ Fin 3`. -/
def sideA (V : Type*) : Set (V ⊕ Fin 3) := Set.range Sum.inl

/-- The three special vertices `B = {b₁, b₂, b₃}` embedded as the right summand of `V ⊕ Fin 3`. -/
def sideB (V : Type*) : Set (V ⊕ Fin 3) := Set.range Sum.inr

/-- Predicate characterizing subsets `X ⊆ V` that generate hyperedges `X ∪ {b_k}` in `H_G`:
`X` is nonempty and either `|X| ≠ 2` or `X` is an edge of `G`. -/
def IsValidSubset (G : SimpleGraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ (X.card ≠ 2 ∨ ∃ u v : V, G.Adj u v ∧ (X : Set V) = {u, v})

/-- The hypergraph `H_G` on `V ⊕ Fin 3` from Section 3 (`main.tex:370-381`). -/
def lowerBoundHypergraph (G : SimpleGraph V) : Hypergraph (V ⊕ Fin 3) where
  vertexSet := Set.univ
  edgeSet :=
    { e : Set (V ⊕ Fin 3) | ∃ (X : Finset V) (k : Fin 3),
      IsValidSubset G X ∧ e = insert (Sum.inr k) (Sum.inl '' (X : Set V)) }
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

theorem lowerBoundHypergraph_vertexSet (G : SimpleGraph V) :
    V(lowerBoundHypergraph G) = Set.univ := by rfl

theorem mem_lowerBoundHypergraph_vertexSet (G : SimpleGraph V) (x : V ⊕ Fin 3) :
    x ∈ V(lowerBoundHypergraph G) := by
  rw [lowerBoundHypergraph_vertexSet]; trivial

theorem mem_lowerBoundHypergraph_edgeSet_iff (G : SimpleGraph V) (e : Set (V ⊕ Fin 3)) :
    e ∈ E(lowerBoundHypergraph G) ↔
      ∃ (X : Finset V) (k : Fin 3),
        IsValidSubset G X ∧ e = insert (Sum.inr k) (Sum.inl '' (X : Set V)) := by rfl

theorem lowerBoundHypergraph_finite_vertexSet [Finite V] (G : SimpleGraph V) :
    V(lowerBoundHypergraph G).Finite :=
  Set.toFinite _

theorem lowerBoundHypergraph_hasNonemptyEdges (G : SimpleGraph V) :
    (lowerBoundHypergraph G).HasNonemptyEdges := by
  rintro e he
  rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k, -, rfl⟩
  exact ⟨Sum.inr k, Set.mem_insert _ _⟩

theorem lowerBoundHypergraph_order [Fintype V] (G : SimpleGraph V) :
    (lowerBoundHypergraph G).order = Fintype.card V + 3 := by
  rw [Hypergraph.order_def, lowerBoundHypergraph_vertexSet, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]

private theorem pair_edge_injective {X₁ X₂ : Finset V} {k₁ k₂ : Fin 3}
    (h : (insert (Sum.inr k₁) (Sum.inl '' (X₁ : Set V)) : Set (V ⊕ Fin 3)) =
      insert (Sum.inr k₂) (Sum.inl '' (X₂ : Set V))) :
    X₁ = X₂ ∧ k₁ = k₂ := by
  have hk : k₁ = k₂ := by
    have hmem : (Sum.inr k₁ : V ⊕ Fin 3) ∈
        insert (Sum.inr k₂) (Sum.inl '' (X₂ : Set V)) := h ▸ Set.mem_insert _ _
    rcases hmem with h1 | ⟨x, -, h2⟩
    · exact Sum.inr.inj h1
    · exact nomatch h2
  refine ⟨?_, hk⟩
  ext x
  have hiff : (Sum.inl x : V ⊕ Fin 3) ∈ insert (Sum.inr k₁) (Sum.inl '' (X₁ : Set V)) ↔
      (Sum.inl x : V ⊕ Fin 3) ∈ insert (Sum.inr k₂) (Sum.inl '' (X₂ : Set V)) := by rw [h]
  simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Sum.inl.injEq,
    reduceCtorEq, false_or, exists_eq_right] at hiff
  exact hiff

theorem isVertexCover_sideA (G : SimpleGraph V) :
    (lowerBoundHypergraph G).IsVertexCover (sideA V) := by
  intro e he
  rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k, hX, rfl⟩
  obtain ⟨a, ha⟩ := hX.1
  exact ⟨Sum.inl a, Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩, ⟨a, rfl⟩⟩

theorem isVertexCover_sideB (G : SimpleGraph V) :
    (lowerBoundHypergraph G).IsVertexCover (sideB V) := by
  intro e he
  rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k, -, rfl⟩
  exact ⟨Sum.inr k, Set.mem_insert _ _, ⟨k, rfl⟩⟩

/-- **Proposition 3.1 (`lem:construction-msc`)**: `A` and `B` are minimal set covers of `H_G`,
and they are the only minimal set covers (for any nonempty graph `G`). -/
theorem minimal_isVertexCover_lowerBoundHypergraph [Nonempty V] (G : SimpleGraph V)
    (S : Set (V ⊕ Fin 3)) :
    Minimal (lowerBoundHypergraph G).IsVertexCover S ↔ S = sideA V ∨ S = sideB V := by
  have hcover_or : ∀ T : Set (V ⊕ Fin 3), (lowerBoundHypergraph G).IsVertexCover T →
      sideA V ⊆ T ∨ sideB V ⊆ T := by
    intro T hT
    by_cases hA : sideA V ⊆ T
    · exact Or.inl hA
    · right
      rw [Set.not_subset] at hA
      rcases hA with ⟨_, ⟨a, rfl⟩, haT⟩
      rintro _ ⟨k, rfl⟩
      have he : insert (Sum.inr k) (Sum.inl '' (({a} : Finset V) : Set V)) ∈
          E(lowerBoundHypergraph G) := by
        rw [mem_lowerBoundHypergraph_edgeSet_iff]
        exact ⟨{a}, k, ⟨Finset.singleton_nonempty a, Or.inl (by simp)⟩, rfl⟩
      obtain ⟨x, hxe, hxT⟩ := hT _ he
      rcases hxe with rfl | ⟨y, hy, rfl⟩
      · exact hxT
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        exact absurd (hy ▸ hxT) haT
  have hdisj : Disjoint (sideA V) (sideB V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨k, hk⟩
    exact nomatch hk
  have hAne : (sideA V).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨Sum.inl v, v, rfl⟩
  have hBne : (sideB V).Nonempty := ⟨Sum.inr 0, 0, rfl⟩
  constructor
  · intro hmin
    rcases hcover_or S hmin.1 with hA | hB
    · left
      exact Set.Subset.antisymm (hmin.2 (isVertexCover_sideA G) hA) hA
    · right
      exact Set.Subset.antisymm (hmin.2 (isVertexCover_sideB G) hB) hB
  · rintro (rfl | rfl)
    · refine ⟨isVertexCover_sideA G, fun T hT hTA => ?_⟩
      rcases hcover_or T hT with hAT | hBT
      · exact hAT
      · obtain ⟨x, hxB⟩ := hBne
        exact absurd (hTA (hBT hxB)) (Set.disjoint_right.mp hdisj hxB)
    · refine ⟨isVertexCover_sideB G, fun T hT hTB => ?_⟩
      rcases hcover_or T hT with hAT | hBT
      · obtain ⟨x, hxA⟩ := hAne
        exact absurd (hTB (hAT hxA)) (Set.disjoint_left.mp hdisj hxA)
      · exact hBT

/-- When `3 ≤ |V|`, the minimum set cover number of `H_G` is `3`. -/
theorem tau_lowerBoundHypergraph [Fintype V] (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    tau (lowerBoundHypergraph G) = 3 := by
  have hV := lowerBoundHypergraph_finite_vertexSet G
  have hne := lowerBoundHypergraph_hasNonemptyEdges G
  have hBcard : (sideB V).ncard = 3 := by
    rw [sideB, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  have hAcard : (sideA V).ncard = Fintype.card V := by
    rw [sideA, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
  apply le_antisymm
  · have hle := tau_le_ncard_of_isVertexCover hV hne (isVertexCover_sideB G) (Set.toFinite _)
    rwa [hBcard] at hle
  · obtain ⟨T, -, hTf, hTcov, hTcard⟩ := exists_min_isVertexCover hV hne
    by_cases hA : sideA V ⊆ T
    · have := Set.ncard_le_ncard hA hTf
      omega
    · rw [Set.not_subset] at hA
      rcases hA with ⟨_, ⟨a, rfl⟩, haT⟩
      have hB : sideB V ⊆ T := by
        rintro _ ⟨k, rfl⟩
        have he : insert (Sum.inr k) (Sum.inl '' (({a} : Finset V) : Set V)) ∈
            E(lowerBoundHypergraph G) := by
          rw [mem_lowerBoundHypergraph_edgeSet_iff]
          exact ⟨{a}, k, ⟨Finset.singleton_nonempty a, Or.inl (by simp)⟩, rfl⟩
        obtain ⟨x, hxe, hxT⟩ := hTcov _ he
        rcases hxe with rfl | ⟨y, hy, rfl⟩
        · exact hxT
        · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
          exact absurd (hy ▸ hxT) haT
      have := Set.ncard_le_ncard hB hTf
      omega

end Construction

section CostAnalysis

variable {V : Type*}

/-- Counting identity: the number of valid subsets `X ⊆ V` equals
`2 ^ |V| - 1 - |V|.choose 2 + |E(G)|`. -/
private theorem card_validSubsets [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    { X : Finset V | IsValidSubset G X }.ncard =
      2 ^ Fintype.card V - 1 - (Fintype.card V).choose 2 + G.edgeFinset.card := by
  classical
  set n := Fintype.card V
  set m := G.edgeFinset.card
  have hnc : { X : Finset V | IsValidSubset G X }.ncard =
      (Finset.univ.filter (fun X : Finset V => IsValidSubset G X)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext X; simp
  rw [hnc]
  have h1 : 1 + n.choose 2 ≤ 2 ^ n := by
    have hdisj : Disjoint ({∅} : Finset (Finset V)) (Finset.univ.powersetCard 2) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_powersetCard]
      simp
    have hsub : {∅} ∪ Finset.univ.powersetCard 2 ⊆ (Finset.univ : Finset V).powerset := by
      intro X hX
      simp only [Finset.mem_powerset]
      exact Finset.subset_univ X
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_powersetCard,
      Finset.card_powerset, Finset.card_univ] at hle
    exact hle
  -- Partition `Finset.univ : Finset (Finset V)` into `{∅}`, non-edge pairs, and valid subsets.
  let nonEdgePairs : Finset (Finset V) :=
    (Finset.univ.powersetCard 2).filter (fun X => ¬ ∃ u v, G.Adj u v ∧ (X : Set V) = {u, v})
  let edgePairs : Finset (Finset V) :=
    (Finset.univ.powersetCard 2).filter (fun X => ∃ u v, G.Adj u v ∧ (X : Set V) = {u, v})
  have hedgePairs_card : edgePairs.card = m := by
    have hbij : edgePairs = G.edgeFinset.image (fun e : Sym2 V => e.toFinset) := by
      ext X
      simp only [edgePairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨-, u, v, huv, hX⟩
        refine ⟨s(u, v), huv, ?_⟩
        ext x
        have hx : x ∈ (X : Set V) ↔ x ∈ ({u, v} : Set V) := by rw [hX]
        simpa using hx.symm
      · rintro ⟨e, he, rfl⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := he
          refine ⟨?_, u, v, huv, ?_⟩
          · have hset : (s(u, v) : Sym2 V).toFinset = {u, v} := by ext x; simp
            rw [hset, Finset.card_pair huv.ne]
          · ext x; simp
    rw [hbij, Finset.card_image_of_injOn]
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have ha : a = c ∨ a = d := by
          have : a ∈ (s(a, b) : Sym2 V).toFinset := by simp
          rw [heq] at this; simpa using this
        have hb : b = c ∨ b = d := by
          have : b ∈ (s(a, b) : Sym2 V).toFinset := by simp
          rw [heq] at this; simpa using this
        have hc : c = a ∨ c = b := by
          have : c ∈ (s(c, d) : Sym2 V).toFinset := by simp
          rw [← heq] at this; simpa using this
        have hd : d = a ∨ d = b := by
          have : d ∈ (s(c, d) : Sym2 V).toFinset := by simp
          rw [← heq] at this; simpa using this
        rcases ha with rfl | rfl <;> rcases hb with hbc | hbd
        · rcases hd with rfl | rfl <;> simp [hbc]
        · simp [hbd]
        · simp [hbc, Sym2.eq_swap]
        · rcases hc with rfl | rfl <;> simp [hbd]
  have hpair_split : edgePairs.card + nonEdgePairs.card = n.choose 2 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V).powersetCard 2)
      (p := fun X => ∃ u v, G.Adj u v ∧ (X : Set V) = {u, v})
    rw [Finset.card_powersetCard, Finset.card_univ] at h
    exact h
  have hcompl : Finset.univ.filter (fun X : Finset V => ¬ IsValidSubset G X) =
      insert ∅ nonEdgePairs := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsValidSubset, not_and_or,
      Finset.not_nonempty_iff_eq_empty, not_or, not_not, Finset.mem_insert, nonEdgePairs,
      Finset.mem_powersetCard, Finset.subset_univ]
  have hnotmem : (∅ : Finset V) ∉ nonEdgePairs := by
    simp [nonEdgePairs]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset V)))
    (p := fun X : Finset V => IsValidSubset G X)
  rw [hcompl, Finset.card_insert_of_notMem hnotmem, Finset.card_univ, Fintype.card_finset] at hpart
  have hpart' : (Finset.univ.filter (fun X : Finset V => IsValidSubset G X)).card +
      (nonEdgePairs.card + 1) = 2 ^ n := hpart
  change (Finset.univ.filter (fun X : Finset V => IsValidSubset G X)).card =
    2 ^ n - 1 - n.choose 2 + m
  omega

/-- Degree of each special vertex `b_k ∈ B` in `H_G` (Equation `eq:5` in `main.tex:402`). -/
theorem degree_inr_lowerBoundHypergraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Fin 3) :
    (lowerBoundHypergraph G).degree (Sum.inr k) =
      2 ^ Fintype.card V - 1 - (Fintype.card V).choose 2 + G.edgeFinset.card := by
  classical
  rw [Hypergraph.degree_def, ← card_validSubsets G]
  have himg : (fun X : Finset V => (insert (Sum.inr k) (Sum.inl '' (X : Set V)) : Set (V ⊕ Fin 3)))
      '' { X : Finset V | IsValidSubset G X } =
      (lowerBoundHypergraph G).incEdges (Sum.inr k) := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Hypergraph.mem_incEdges_iff,
      mem_lowerBoundHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨⟨X, k, hX, rfl⟩, Set.mem_insert _ _⟩
    · rintro ⟨⟨X, k', hX, rfl⟩, hmem⟩
      rcases hmem with hkk' | ⟨x, -, hx⟩
      · have hEq : k' = k := (Sum.inr.inj hkk').symm
        subst hEq
        exact ⟨X, hX, rfl⟩
      · exact nomatch hx
  rw [← himg]
  exact Set.ncard_image_of_injective _ fun X₁ X₂ heq => (pair_edge_injective heq).1

/-- Exact effective coverage and cost of any ordering `π_B` that places `B` in the first three
positions (Equations `eq:5` and `eq:6`, `main.tex:400-408`). -/
theorem effCov_and_cost_B_first [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (πB : VertexOrdering (lowerBoundHypergraph G))
    (hB : ∀ k : Fin 3, (πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < 3) :
    (∀ i : Fin (lowerBoundHypergraph G).order, i.1 < 3 →
      effCov (lowerBoundHypergraph G) πB i =
        2 ^ Fintype.card V - 1 - (Fintype.card V).choose 2 + G.edgeFinset.card) ∧
    (∀ i : Fin (lowerBoundHypergraph G).order, 3 ≤ i.1 →
      effCov (lowerBoundHypergraph G) πB i = 0) ∧
    sumCoverCost (lowerBoundHypergraph G) πB =
      6 * (2 ^ Fintype.card V - 1 - (Fintype.card V).choose 2 + G.edgeFinset.card) := by
  classical
  have hord := lowerBoundHypergraph_order G
  have hne := lowerBoundHypergraph_hasNonemptyEdges G
  have hV := lowerBoundHypergraph_finite_vertexSet G
  -- The first three positions are precisely the three vertices of `B`.
  have hfirst3_inr : ∀ i : Fin (lowerBoundHypergraph G).order, i.1 < 3 →
      ∃ k : Fin 3, (πB.symm i : V ⊕ Fin 3) = Sum.inr k := by
    let f : Fin 3 → Fin 3 :=
      fun k => ⟨(πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩).1, hB k⟩
    have hfinj : Function.Injective f := by
      intro k₁ k₂ heq
      have hval := congrArg Fin.val heq
      exact Sum.inr.inj (congrArg Subtype.val (πB.injective (Fin.ext hval)))
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    intro i hi
    obtain ⟨k, hk⟩ := hfsurj ⟨i.1, hi⟩
    refine ⟨k, ?_⟩
    have hval := congrArg Fin.val hk
    have hpi : πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩ = i := Fin.ext hval
    rw [← hpi, Equiv.symm_apply_apply]
  have hcov_lt3 : ∀ i : Fin (lowerBoundHypergraph G).order, i.1 < 3 →
      effCov (lowerBoundHypergraph G) πB i =
        2 ^ Fintype.card V - 1 - (Fintype.card V).choose 2 + G.edgeFinset.card := by
    intro i hi
    obtain ⟨k, hk⟩ := hfirst3_inr i hi
    rw [effCov_eq_ncard_coveredAt, ← degree_inr_lowerBoundHypergraph G k, Hypergraph.degree_def]
    congr 1
    ext e
    rw [mem_coveredAt_iff hne πB, Hypergraph.mem_incEdges_iff, hk]
    constructor
    · rintro ⟨he, hmem, -⟩; exact ⟨he, hmem⟩
    · rintro ⟨he, hmem⟩
      refine ⟨he, hmem, fun j hj hje => ?_⟩
      obtain ⟨k', hk'⟩ := hfirst3_inr j (lt_trans hj hi)
      rw [hk'] at hje
      rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k₀, -, rfl⟩
      have hk_eq : k = k₀ := by
        rcases hmem with h1 | ⟨_, -, h2⟩
        · exact Sum.inr.inj h1
        · exact nomatch h2
      have hk'_eq : k' = k₀ := by
        rcases hje with h1 | ⟨_, -, h2⟩
        · exact Sum.inr.inj h1
        · exact nomatch h2
      have hsame : (πB.symm j : V ⊕ Fin 3) = (πB.symm i : V ⊕ Fin 3) := by
        rw [hk', hk, hk'_eq, hk_eq]
      exact ne_of_lt hj (πB.symm.injective (Subtype.ext hsame))
  have hcov_ge3 : ∀ i : Fin (lowerBoundHypergraph G).order, 3 ≤ i.1 →
      effCov (lowerBoundHypergraph G) πB i = 0 := by
    intro i hi
    rw [effCov_eq_ncard_coveredAt, Set.ncard_eq_zero
      (((lowerBoundHypergraph G).finite_edgeSet_of_finite_vertexSet hV).subset
        (coveredAt_subset_edgeSet _ _ _))]
    ext e
    rw [mem_coveredAt_iff hne πB]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro he _ hmin
    rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k, -, rfl⟩
    have hjlt : πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩ < i :=
      Fin.lt_def.mpr (lt_of_lt_of_le (hB k) hi)
    exact hmin (πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩) hjlt (by simp)
  refine ⟨hcov_lt3, hcov_ge3, ?_⟩
  rw [sumCoverCost_eq_sum_effCov, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (lowerBoundHypergraph G).order => i.1 < 3)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (lowerBoundHypergraph G).order => ¬ i.1 < 3),
      (i.1 + 1) * effCov (lowerBoundHypergraph G) πB i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      rw [hcov_ge3 i (by omega), mul_zero]
  rw [hzero, add_zero]
  set c := 2 ^ Fintype.card V - 1 - (Fintype.card V).choose 2 + G.edgeFinset.card
  have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (lowerBoundHypergraph G).order => i.1 < 3),
      (i.1 + 1) * effCov (lowerBoundHypergraph G) πB i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (lowerBoundHypergraph G).order => i.1 < 3),
        (i.1 + 1)) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [hcov_lt3 i (Finset.mem_filter.mp hi).2]
  rw [hcongr]
  have hsum6 : ∑ i ∈ Finset.univ.filter (fun i : Fin (lowerBoundHypergraph G).order => i.1 < 3),
      (i.1 + 1) = 6 := by
    have hfilt : Finset.univ.filter (fun i : Fin (lowerBoundHypergraph G).order => i.1 < 3) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt]
    simp [Fin.ext_iff]
  rw [hsum6]

/-- Existence of an ordering of `H_G` that places `B` first. -/
private theorem exists_B_first_ordering [Finite V] (G : SimpleGraph V) :
    ∃ πB : VertexOrdering (lowerBoundHypergraph G),
      ∀ k : Fin 3, (πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < 3 := by
  have := Fintype.ofFinite V
  have hord := lowerBoundHypergraph_order G
  let eqV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let πB : VertexOrdering (lowerBoundHypergraph G) :=
    { toFun := fun x => match x.1 with
        | Sum.inr k => ⟨k.1, by omega⟩
        | Sum.inl v => ⟨3 + (eqV v).1, by have := (eqV v).2; omega⟩
      invFun := fun i =>
        if hi : i.1 < 3 then ⟨Sum.inr ⟨i.1, hi⟩, trivial⟩
        else ⟨Sum.inl (eqV.symm ⟨i.1 - 3, by have := i.2; omega⟩), trivial⟩
      left_inv := by
        rintro ⟨v | k, -⟩
        · have hnot : ¬ (3 + (eqV v).1 < 3) := by omega
          simp only [hnot, ↓reduceDIte]
          apply Subtype.ext
          refine congrArg Sum.inl ?_
          have hfin : (⟨3 + (eqV v).1 - 3, by have := (eqV v).2; omega⟩ : Fin (Fintype.card V)) =
              eqV v := Fin.ext (by dsimp; omega)
          rw [hfin, Equiv.symm_apply_apply]
        · simp [k.2]
      right_inv := by
        intro i
        by_cases hi : i.1 < 3
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext; dsimp
          rw [Equiv.apply_symm_apply]; dsimp; omega }
  exact ⟨πB, fun k => k.2⟩

/-- Existence of an ordering of `H_G` that places `A` first. -/
private theorem exists_A_first_ordering [Fintype V] (G : SimpleGraph V) :
    ∃ πA : VertexOrdering (lowerBoundHypergraph G),
      ∀ a : V, (πA ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < Fintype.card V := by
  have hord := lowerBoundHypergraph_order G
  let eqV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let πA : VertexOrdering (lowerBoundHypergraph G) :=
    { toFun := fun x => match x.1 with
        | Sum.inl v => ⟨(eqV v).1, by have := (eqV v).2; omega⟩
        | Sum.inr k => ⟨Fintype.card V + k.1, by have := k.2; omega⟩
      invFun := fun i =>
        if hi : i.1 < Fintype.card V then ⟨Sum.inl (eqV.symm ⟨i.1, hi⟩), trivial⟩
        else ⟨Sum.inr ⟨i.1 - Fintype.card V, by have := i.2; omega⟩, trivial⟩
      left_inv := by
        rintro ⟨v | k, -⟩
        · simp [(eqV v).2]
        · have hnot : ¬ (Fintype.card V + k.1 < Fintype.card V) := by omega
          simp only [hnot, ↓reduceDIte]
          exact Subtype.ext (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
      right_inv := by
        intro i
        by_cases hi : i.1 < Fintype.card V
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext; dsimp; rw [Equiv.apply_symm_apply]
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext; dsimp; omega }
  exact ⟨πA, fun a => (eqV a).2⟩

/-- Elementary sum identity: `∑ i : Fin n, (i + 1) * 2 ^ (n - 1 - i) = 2 ^ (n + 1) - (n + 2)`. -/
private theorem sum_weighted_pow_two (n : ℕ) :
    ∑ i : Fin n, (i.1 + 1) * 2 ^ (n - 1 - i.1) + (n + 2) = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, ((i.castSucc).1 + 1) * 2 ^ (n + 1 - 1 - (i.castSucc).1) =
        2 * ∑ i : Fin n, (i.1 + 1) * 2 ^ (n - 1 - i.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : n + 1 - 1 - i.1 = (n - 1 - i.1) + 1 := by have := i.2; omega
      simp only [Fin.val_castSucc, hi, pow_succ]
      ring
    rw [hcongr]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    omega

/-- Elementary sum identity: `∑ i : Fin n, (n - 1 - i) = n.choose 2`. -/
private theorem sum_remaining_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, (n - 1 - i.1) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hcongr : ∑ i : Fin n, (n - 1 - i.1) = n.choose 2 := ih
    have hsucc : ∑ i : Fin n, (n - (i.1 + 1)) = ∑ i : Fin n, (n - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hsucc, hcongr, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Effective coverage formula for an ordering `π` of `H_G` that places `A` before `B`, together
with its implied cover size `|S_π| = |V|`. -/
theorem effCov_and_coverSize_A_before_B [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (π : VertexOrdering (lowerBoundHypergraph G))
    (hA : ∀ a : V, (π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < Fintype.card V) :
    ∃ σ : VertexOrdering G.toHypergraph,
      (∀ i : Fin (Fintype.card V),
        (σ.symm (finCongr (toHypergraph_order G).symm i) : V) = Classical.choose
          (show ∃ a : V, (π.symm ⟨i.1, by rw [lowerBoundHypergraph_order]; omega⟩ : V ⊕ Fin 3) =
            Sum.inl a from by
              rcases h : (π.symm ⟨i.1, by rw [lowerBoundHypergraph_order]; omega⟩).1 with a | k
              · exact ⟨a, rfl⟩
              · exfalso
                let f : V → Fin (Fintype.card V) :=
                  fun a => ⟨(π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1, hA a⟩
                have hfinj : Function.Injective f := by
                  intro a b hab
                  have hval := congrArg Fin.val hab
                  exact Sum.inl.inj (congrArg Subtype.val (π.injective (Fin.ext hval)))
                have hfbij : Function.Bijective f :=
                  (Fintype.bijective_iff_injective_and_card f).mpr
                    ⟨hfinj, (Fintype.card_fin _).symm⟩
                obtain ⟨a, ha⟩ := hfbij.2 i
                have hval := congrArg Fin.val ha
                have hpi : π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩ =
                    ⟨i.1, by rw [lowerBoundHypergraph_order]; omega⟩ := Fin.ext hval
                have := congrArg (fun x => (π.symm x).1) hpi
                rw [Equiv.symm_apply_apply, h] at this
                exact nomatch this)) ∧
      (∀ i : Fin (Fintype.card V),
        effCov G.toHypergraph σ (finCongr (toHypergraph_order G).symm i) ≤
          Fintype.card V - 1 - i.1 ∧
        effCov (lowerBoundHypergraph G) π ⟨i.1, by rw [lowerBoundHypergraph_order]; omega⟩ =
          3 * effCov G.toHypergraph σ (finCongr (toHypergraph_order G).symm i) +
            3 * (2 ^ (Fintype.card V - 1 - i.1) - (Fintype.card V - 1 - i.1))) ∧
      (∀ i : Fin (lowerBoundHypergraph G).order, Fintype.card V ≤ i.1 →
        effCov (lowerBoundHypergraph G) π i = 0) ∧
      coverSize (lowerBoundHypergraph G) π = Fintype.card V := by
  classical
  set n := Fintype.card V
  have hord := lowerBoundHypergraph_order G
  have hordG : G.toHypergraph.order = n := toHypergraph_order G
  let f : V → Fin n := fun a => ⟨(π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1, hA a⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    exact Sum.inl.inj (congrArg Subtype.val (π.injective (Fin.ext hval)))
  let eqA : V ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, (Fintype.card_fin n).symm⟩)
  let σ : VertexOrdering G.toHypergraph :=
    ((Equiv.Set.univ V).trans eqA).trans (finCongr hordG.symm)
  have hσ_symm_val : ∀ j : Fin G.toHypergraph.order,
      (σ.symm j : V) = eqA.symm (finCongr hordG j) := fun _ => rfl
  have hσ_symm_i : ∀ i : Fin n, (σ.symm (finCongr hordG.symm i) : V) = eqA.symm i := fun i => by
    rw [hσ_symm_val]
    congr 1
  have hσ_symm : ∀ i : Fin n,
      (π.symm ⟨i.1, by omega⟩ : V ⊕ Fin 3) = Sum.inl (σ.symm (finCongr hordG.symm i) : V) := by
    intro i
    have heq : π ⟨Sum.inl (eqA.symm i), mem_lowerBoundHypergraph_vertexSet G _⟩ =
        ⟨i.1, by omega⟩ := by
      have hval := congrArg Fin.val (eqA.apply_symm_apply i)
      exact Fin.ext hval
    have h1 := congrArg (fun x => (π.symm x : V ⊕ Fin 3)) heq
    rw [Equiv.symm_apply_apply] at h1
    rw [← h1, hσ_symm_i]
  have hneH := lowerBoundHypergraph_hasNonemptyEdges G
  have hVH := lowerBoundHypergraph_finite_vertexSet G
  have hneG := toHypergraph_hasNonemptyEdges G
  have hVG := toHypergraph_finite_vertexSet G
  -- Main effective coverage computation at position `i : Fin n`.
  have hcov_i : ∀ i : Fin n,
      effCov G.toHypergraph σ (finCongr hordG.symm i) ≤ n - 1 - i.1 ∧
      effCov (lowerBoundHypergraph G) π ⟨i.1, by omega⟩ =
        3 * effCov G.toHypergraph σ (finCongr hordG.symm i) +
          3 * (2 ^ (n - 1 - i.1) - (n - 1 - i.1)) := by
    intro i
    set v_i : V := (σ.symm (finCongr hordG.symm i) : V)
    let rem : Finset V := Finset.univ.filter (fun u : V => i.1 < (eqA u).1)
    have hrem_card : rem.card = n - 1 - i.1 := by
      have hbij : rem = (Finset.univ.filter (fun j : Fin n => i.1 < j.1)).image eqA.symm := by
        ext u
        simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hu; exact ⟨eqA u, hu, Equiv.symm_apply_apply _ _⟩
        · rintro ⟨j, hj, rfl⟩; simpa using hj
      rw [hbij, Finset.card_image_of_injective _ eqA.symm.injective]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun j : Fin n => j.1 ≤ i.1)
      have hle_card : (Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)).card = i.1 + 1 := by
        have hbij2 : Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) =
            (Finset.range (i.1 + 1)).attach.image
              (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) i.2⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj; exact ⟨j.1, by omega, rfl⟩
          · rintro ⟨a, ha, hja⟩; have : a = j.1 := congrArg Fin.val hja; omega
        rw [hbij2, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hnot : Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1) =
          Finset.univ.filter (fun j : Fin n => i.1 < j.1) := by ext j; simp
      rw [hle_card, hnot, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hv_not_rem : v_i ∉ rem := by
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have : eqA v_i = i := by rw [show v_i = eqA.symm i from hσ_symm_i i, Equiv.apply_symm_apply]
      rw [this]
    -- Edges of `G` covered at `i` correspond bijectively to `u ∈ rem` adjacent to `v_i`.
    let remAdj : Finset V := rem.filter (fun u => G.Adj v_i u)
    have hcovG_eq : effCov G.toHypergraph σ (finCongr hordG.symm i) = remAdj.card := by
      rw [effCov_eq_ncard_coveredAt, ← Set.ncard_coe_finset]
      have himg : (fun u : V => ({v_i, u} : Set V)) '' (remAdj : Set V) =
          coveredAt G.toHypergraph σ (finCongr hordG.symm i) := by
        ext e
        rw [mem_coveredAt_iff hneG σ]
        simp only [Set.mem_image, Finset.mem_coe, remAdj, rem, Finset.mem_filter, Finset.mem_univ,
          true_and, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨u, ⟨hu_gt, hadj⟩, rfl⟩
          refine ⟨⟨v_i, u, hadj, rfl⟩, Set.mem_insert _ _, fun j hj hje => ?_⟩
          have hj_lt : j.1 < i.1 := hj
          rw [hσ_symm_val] at hje
          rcases hje with h1 | h2
          · have : eqA (eqA.symm (finCongr hordG j)) = eqA v_i := congrArg eqA h1
            have hvi_eq : eqA v_i = i := by
              rw [show v_i = eqA.symm i from hσ_symm_i i, Equiv.apply_symm_apply]
            rw [Equiv.apply_symm_apply, hvi_eq] at this
            have := congrArg Fin.val this; dsimp at this; omega
          · have : eqA (eqA.symm (finCongr hordG j)) = eqA u := congrArg eqA h2
            rw [Equiv.apply_symm_apply] at this
            have := congrArg Fin.val this; dsimp at this; omega
        · rintro ⟨⟨a, b, hab, rfl⟩, hmem, hmin⟩
          have hvi_symm : (σ.symm (finCongr hordG.symm i) : V) = v_i := rfl
          rw [hvi_symm] at hmem
          have hcase : ∃ u, G.Adj v_i u ∧ ({a, b} : Set V) = {v_i, u} := by
            rcases hmem with rfl | rfl
            · exact ⟨b, hab, rfl⟩
            · exact ⟨a, hab.symm, Set.pair_comm _ _⟩
          rcases hcase with ⟨u, hadj, heq⟩
          refine ⟨u, ⟨?_, hadj⟩, heq.symm⟩
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt | heq_i
          · have hmin_u := hmin (finCongr hordG.symm (eqA u)) hlt
            have hu_eq : (σ.symm (finCongr hordG.symm (eqA u)) : V) = u := by
              rw [hσ_symm_i, Equiv.symm_apply_apply]
            rw [hu_eq, heq] at hmin_u
            exact hmin_u (Set.mem_insert_of_mem _ rfl)
          · have : eqA u = eqA v_i := by
              have hvi_eq : eqA v_i = i := by
                rw [show v_i = eqA.symm i from hσ_symm_i i, Equiv.apply_symm_apply]
              rw [hvi_eq]; exact Fin.ext heq_i
            exact hadj.ne (eqA.injective this).symm
      rw [← himg, ← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => by
        have h1 : G.Adj v_i u₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
        have hmem : u₁ ∈ ({v_i, u₂} : Set V) := heq ▸ Set.mem_insert_of_mem v_i rfl
        rcases hmem with rfl | rfl
        · exact absurd rfl h1.ne
        · rfl
    have hcovG_le : effCov G.toHypergraph σ (finCongr hordG.symm i) ≤ n - 1 - i.1 := by
      rw [hcovG_eq, ← hrem_card]
      exact Finset.card_filter_le _ _
    -- Now count hyperedges of `H_G` covered at position `i`.
    -- A hyperedge `insert (inr k) (inl '' X)` is covered at `i` iff `v_i ∈ X` and
    -- `X \ {v_i} ⊆ rem`.
    let goodY : Finset (Finset V) :=
      rem.powerset.filter (fun Y => Y.card ≠ 1 ∨ ∃ u ∈ remAdj, Y = {u})
    have hgoodY_card : goodY.card = remAdj.card + (2 ^ (n - 1 - i.1) - (n - 1 - i.1)) := by
      let singletons : Finset (Finset V) := rem.powersetCard 1
      let adjSingletons : Finset (Finset V) := remAdj.image (fun u => {u})
      let nonSingletons : Finset (Finset V) := rem.powerset.filter (fun Y => Y.card ≠ 1)
      have hgood_eq : goodY = adjSingletons ∪ nonSingletons := by
        ext Y
        simp only [goodY, adjSingletons, nonSingletons, Finset.mem_union, Finset.mem_filter,
          Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨hYrem, h1 | ⟨u, hu, rfl⟩⟩
          · exact Or.inr ⟨hYrem, h1⟩
          · exact Or.inl ⟨u, hu, rfl⟩
        · rintro (⟨u, hu, rfl⟩ | ⟨hYrem, h1⟩)
          · refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hu).1,
              Or.inr ⟨u, hu, rfl⟩⟩
          · exact ⟨hYrem, Or.inl h1⟩
      have hdisj : Disjoint adjSingletons nonSingletons := by
        rw [Finset.disjoint_left]
        intro Y h1 h2
        rcases Finset.mem_image.mp h1 with ⟨u, -, rfl⟩
        exact (Finset.mem_filter.mp h2).2 (Finset.card_singleton u)
      have hadj_card : adjSingletons.card = remAdj.card :=
        Finset.card_image_of_injective _ Finset.singleton_injective
      have hpart := Finset.card_filter_add_card_filter_not (s := rem.powerset)
        (p := fun Y : Finset V => Y.card = 1)
      have hsing_eq : rem.powerset.filter (fun Y => Y.card = 1) = rem.powersetCard 1 := by
        ext Y; simp [Finset.mem_powersetCard]
      rw [hsing_eq, Finset.card_powersetCard, Nat.choose_one_right, Finset.card_powerset,
        hrem_card] at hpart
      have hnon_card : nonSingletons.card = 2 ^ (n - 1 - i.1) - (n - 1 - i.1) := by
        change (rem.powerset.filter (fun Y => ¬ Y.card = 1)).card = _
        omega
      rw [hgood_eq, Finset.card_union_of_disjoint hdisj, hadj_card, hnon_card]
    have hcovH_eq : effCov (lowerBoundHypergraph G) π ⟨i.1, by omega⟩ =
        (goodY ×ˢ (Finset.univ : Finset (Fin 3))).card := by
      rw [effCov_eq_ncard_coveredAt, ← Set.ncard_coe_finset]
      let g : Finset V × Fin 3 → Set (V ⊕ Fin 3) := fun p =>
        insert (Sum.inr p.2) (Sum.inl '' ((insert v_i p.1 : Finset V) : Set V))
      have himg : g '' (↑(goodY ×ˢ (Finset.univ : Finset (Fin 3))) : Set (Finset V × Fin 3)) =
          coveredAt (lowerBoundHypergraph G) π ⟨i.1, by omega⟩ := by
        ext e
        rw [mem_coveredAt_iff hneH π, hσ_symm i]
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
          Prod.exists, mem_lowerBoundHypergraph_edgeSet_iff]
        constructor
        · rintro ⟨Y, k, hY, rfl⟩
          have hYrem : Y ⊆ rem := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
          have hvi_not_Y : v_i ∉ Y := fun hm => hv_not_rem (hYrem hm)
          have hval : IsValidSubset G (insert v_i Y) := by
            refine ⟨Finset.insert_nonempty v_i Y, ?_⟩
            rcases (Finset.mem_filter.mp hY).2 with hne1 | ⟨u, hu, rfl⟩
            · left; rw [Finset.card_insert_of_notMem hvi_not_Y]; omega
            · right; exact ⟨v_i, u, (Finset.mem_filter.mp hu).2, by simp⟩
          refine ⟨⟨insert v_i Y, k, hval, rfl⟩,
            Set.mem_insert_of_mem _ ⟨v_i, Finset.mem_insert_self v_i Y, rfl⟩, fun j hj hje => ?_⟩
          have hj_lt : j.1 < n := lt_trans hj i.2
          have hj_symm := hσ_symm ⟨j.1, hj_lt⟩
          have hfin_j : (⟨j.1, by omega⟩ : Fin (lowerBoundHypergraph G).order) = j := rfl
          rw [hfin_j] at hj_symm
          rw [hj_symm] at hje
          rcases hje with h1 | ⟨x, hx, h2⟩
          · exact nomatch h1
          · have hx_eq : x = (σ.symm (finCongr hordG.symm ⟨j.1, hj_lt⟩) : V) := Sum.inl.inj h2
            rw [Finset.mem_coe, Finset.mem_insert] at hx
            rcases hx with rfl | hxY
            · have : eqA v_i = eqA (σ.symm (finCongr hordG.symm ⟨j.1, hj_lt⟩) : V) :=
                congrArg eqA hx_eq
              rw [show v_i = eqA.symm i from hσ_symm_i i, hσ_symm_i,
                Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
              have hji : j.1 < i.1 := hj
              have := congrArg Fin.val this; dsimp at this; omega
            · have hxrem := (Finset.mem_filter.mp (hYrem hxY)).2
              have : eqA x = ⟨j.1, hj_lt⟩ := by
                rw [hx_eq, hσ_symm_i, Equiv.apply_symm_apply]
              rw [this] at hxrem
              have : j.1 < i.1 := hj
              omega
        · rintro ⟨⟨X, k, hX, rfl⟩, hmem, hmin⟩
          have hviX : v_i ∈ X := by
            rcases hmem with h1 | ⟨x, hx, h2⟩
            · exact nomatch h1
            · have hxvi : x = v_i := Sum.inl.inj h2
              exact hxvi ▸ hx
          let Y := X.erase v_i
          have hYsub : Y ⊆ rem := by
            intro u hu
            have huX : u ∈ X := Finset.mem_of_mem_erase hu
            have huv : u ≠ v_i := Finset.ne_of_mem_erase hu
            simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hle
            push Not at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · have hj_lt : (eqA u).1 < (lowerBoundHypergraph G).order := by omega
              have hmin_u := hmin ⟨(eqA u).1, hj_lt⟩ hlt
              have hsymm_u := hσ_symm (eqA u)
              have hsu : (σ.symm (finCongr hordG.symm (eqA u)) : V) = u := by
                rw [hσ_symm_i, Equiv.symm_apply_apply]
              rw [hsu] at hsymm_u
              rw [hsymm_u] at hmin_u
              exact hmin_u (Set.mem_insert_of_mem _ ⟨u, huX, rfl⟩)
            · have : eqA u = eqA v_i := by
                have hvi_eq : eqA v_i = i := by
                  rw [show v_i = eqA.symm i from hσ_symm_i i, Equiv.apply_symm_apply]
                rw [hvi_eq]; exact Fin.ext heq
              exact huv (eqA.injective this)
          have hYgood : Y ∈ goodY := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨hYsub, ?_⟩
            rcases hX.2 with hne2 | ⟨a, b, hab, hXab⟩
            · left
              have hcard := Finset.card_erase_of_mem hviX
              have hpos : 0 < X.card := Finset.card_pos.mpr hX.1
              change (X.erase v_i).card ≠ 1
              omega
            · right
              have hXfin : X = {a, b} := by
                ext x
                have hx : x ∈ (X : Set V) ↔ x ∈ ({a, b} : Set V) := by rw [hXab]
                simpa using hx
              subst hXfin
              rw [Finset.mem_insert, Finset.mem_singleton] at hviX
              rcases hviX with rfl | rfl
              · refine ⟨b, Finset.mem_filter.mpr ⟨hYsub ?_, hab⟩, ?_⟩
                · exact Finset.mem_erase.mpr ⟨hab.ne.symm, by simp⟩
                · ext x; simp only [Y, Finset.mem_erase, Finset.mem_insert,
                    Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1,
                    fun h => ⟨h ▸ hab.ne.symm, Or.inr h⟩⟩
              · refine ⟨a, Finset.mem_filter.mpr ⟨hYsub ?_, hab.symm⟩, ?_⟩
                · exact Finset.mem_erase.mpr ⟨hab.ne, by simp⟩
                · ext x; simp only [Y, Finset.mem_erase, Finset.mem_insert,
                    Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1,
                    fun h => ⟨h ▸ hab.ne, Or.inl h⟩⟩
          refine ⟨Y, k, hYgood, ?_⟩
          dsimp [g, Y]
          rw [Finset.insert_erase hviX]
      rw [← himg, ← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => by
        have hpair := pair_edge_injective heq
        have hp1_not : v_i ∉ p₁.1 := fun hm =>
          hv_not_rem (Finset.mem_powerset.mp (Finset.mem_filter.mp
            (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1).1 hm)
        have hp2_not : v_i ∉ p₂.1 := fun hm =>
          hv_not_rem (Finset.mem_powerset.mp (Finset.mem_filter.mp
            (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1).1 hm)
        have hYeq : p₁.1 = p₂.1 := by
          have := congrArg (fun s : Finset V => s.erase v_i) hpair.1
          simpa [Finset.erase_insert hp1_not, Finset.erase_insert hp2_not] using this
        exact Prod.ext hYeq hpair.2
    refine ⟨hcovG_le, ?_⟩
    rw [hcovH_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hgoodY_card, hcovG_eq]
    ring
  have hcov_ge_n : ∀ i : Fin (lowerBoundHypergraph G).order, n ≤ i.1 →
      effCov (lowerBoundHypergraph G) π i = 0 := by
    intro i hi
    rw [effCov_eq_ncard_coveredAt, Set.ncard_eq_zero
      (((lowerBoundHypergraph G).finite_edgeSet_of_finite_vertexSet hVH).subset
        (coveredAt_subset_edgeSet _ _ _))]
    ext e
    rw [mem_coveredAt_iff hneH π]
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro he _ hmin
    rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k, hX, rfl⟩
    obtain ⟨a, ha⟩ := hX.1
    have hjlt : π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩ < i :=
      Fin.lt_def.mpr (lt_of_lt_of_le (hA a) hi)
    exact hmin (π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩) hjlt
      (by simp only [Equiv.symm_apply_apply]; exact Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
  have hcov_size : coverSize (lowerBoundHypergraph G) π = n := by
    have hn_pos : 0 < n := Fintype.card_pos
    apply le_antisymm
    · refine coverSize_le_of_forall π fun e he => ?_
      rcases (mem_lowerBoundHypergraph_edgeSet_iff G e).mp he with ⟨X, k, hX, rfl⟩
      obtain ⟨a, ha⟩ := hX.1
      have hle := edgeCoverPos_le_of_mem π
        (e := insert (Sum.inr k) (Sum.inl '' (X : Set V)))
        (v := ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩)
        (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
      have := hA a
      omega
    · have hlast := (hcov_i ⟨n - 1, by omega⟩).2
      have hpos : 0 < effCov (lowerBoundHypergraph G) π ⟨n - 1, by omega⟩ := by
        have hsub : n - 1 - (n - 1) = 0 := by omega
        rw [hlast, hsub]
        omega
      rw [effCov_eq_ncard_coveredAt] at hpos
      have hne_cov : (coveredAt (lowerBoundHypergraph G) π ⟨n - 1, by omega⟩).Nonempty :=
        (Set.ncard_pos (((lowerBoundHypergraph G).finite_edgeSet_of_finite_vertexSet hVH).subset
          (coveredAt_subset_edgeSet _ _ _))).mp hpos
      obtain ⟨e, he⟩ := hne_cov
      have hle := edgeCoverPos_le_coverSize hVH π (coveredAt_subset_edgeSet _ _ _ he)
      have hpos_e := edgeCoverPos_eq_of_mem_coveredAt he
      dsimp at hpos_e
      omega
  refine ⟨σ, ?_, hcov_i, hcov_ge_n, hcov_size⟩
  intro i
  have hspec := Classical.choose_spec
    (show ∃ a : V, (π.symm ⟨i.1, by rw [lowerBoundHypergraph_order]; omega⟩ : V ⊕ Fin 3) =
      Sum.inl a from ⟨(σ.symm (finCongr hordG.symm i) : V), hσ_symm i⟩)
  exact Sum.inl.inj ((hσ_symm i).symm.trans hspec)

/-- **Proposition 3.2 (`lem:a-to-b`)**: for any nonempty finite graph `G`, the cost of any
ordering `π` of `H_G` placing `A` before `B` is strictly smaller than that of any ordering `π_B`
placing `B` before `A`. -/
theorem sumCoverCost_A_before_B_lt [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (π πB : VertexOrdering (lowerBoundHypergraph G))
    (hA : ∀ a : V, (π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < Fintype.card V)
    (hB : ∀ k : Fin 3, (πB ⟨Sum.inr k, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < 3) :
    sumCoverCost (lowerBoundHypergraph G) π < sumCoverCost (lowerBoundHypergraph G) πB := by
  classical
  set n := Fintype.card V
  set m := G.edgeFinset.card
  have hn_pos : 0 < n := Fintype.card_pos
  have hord := lowerBoundHypergraph_order G
  have hordG : G.toHypergraph.order = n := toHypergraph_order G
  have hcostB := (effCov_and_cost_B_first G πB hB).2.2
  obtain ⟨σ, -, hcov_i, hcov_ge_n, -⟩ := effCov_and_coverSize_A_before_B G π hA
  -- Define `δ i = (n - 1 - i) - r_σ(i)` for `i : Fin n`.
  let rσ : Fin n → ℕ := fun i => effCov G.toHypergraph σ (finCongr hordG.symm i)
  let δ : Fin n → ℕ := fun i => (n - 1 - i.1) - rσ i
  have hrσ_le : ∀ i : Fin n, rσ i ≤ n - 1 - i.1 := fun i => (hcov_i i).1
  have hsum_rσ : ∑ i : Fin n, rσ i = m := by
    have h1 := sum_effCov_eq_size (toHypergraph_finite_vertexSet G)
      (toHypergraph_hasNonemptyEdges G) σ
    rw [toHypergraph_size_eq G] at h1
    change ∑ i : Fin n, rσ i = G.edgeFinset.card
    rw [← h1]
    exact Fintype.sum_equiv (finCongr hordG.symm) _ _ fun _ => rfl
  have hsum_δ : ∑ i : Fin n, δ i + m = n.choose 2 := by
    rw [← hsum_rσ, ← Finset.sum_add_distrib]
    have hcongr : ∑ i : Fin n, (δ i + rσ i) = ∑ i : Fin n, (n - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hrσ_le i)
    rw [hcongr, sum_remaining_eq_choose_two n]
  have hpow_ge : ∀ k : ℕ, k ≤ 2 ^ k := fun k => le_of_lt (Nat.lt_two_pow_self)
  have hcost_π : sumCoverCost (lowerBoundHypergraph G) π =
      ∑ i : Fin n, (i.1 + 1) * (3 * 2 ^ (n - 1 - i.1) - 3 * δ i) := by
    rw [sumCoverCost_eq_sum_effCov, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (lowerBoundHypergraph G).order => i.1 < n)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (lowerBoundHypergraph G).order => ¬ i.1 < n),
        (i.1 + 1) * effCov (lowerBoundHypergraph G) π i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_filter.mp hi).2
        rw [hcov_ge_n i (by omega), mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have hval := congrArg Fin.val hab
      exact Fin.ext hval
    · intro j _
      exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i hi
      set j : Fin n := ⟨i.1, (Finset.mem_filter.mp hi).2⟩
      have heq := (hcov_i j).2
      have hfin : (⟨j.1, by omega⟩ : Fin (lowerBoundHypergraph G).order) = i := rfl
      rw [hfin] at heq
      rw [heq]
      have hle1 : n - 1 - j.1 ≤ 2 ^ (n - 1 - j.1) := hpow_ge _
      have hle2 : rσ j ≤ n - 1 - j.1 := hrσ_le j
      have hδ_eq : δ j = n - 1 - j.1 - rσ j := rfl
      have hcoeff : 3 * rσ j + 3 * (2 ^ (n - 1 - j.1) - (n - 1 - j.1)) =
          3 * 2 ^ (n - 1 - j.1) - 3 * δ j := by omega
      rw [← hcoeff]
  -- Work in `ℤ` for clean arithmetic.
  have hcost_π_int : (sumCoverCost (lowerBoundHypergraph G) π : ℤ) =
      3 * (∑ i : Fin n, ((i.1 : ℤ) + 1) * (2 : ℤ) ^ (n - 1 - i.1)) -
      3 * (∑ i : Fin n, ((i.1 : ℤ) + 1) * (δ i : ℤ)) := by
    rw [hcost_π, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : 3 * δ i ≤ 3 * 2 ^ (n - 1 - i.1) := by
      have := hpow_ge (n - 1 - i.1)
      have := hrσ_le i
      dsimp only [δ]; omega
    rw [Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    ring
  have hsum_pow_int : (∑ i : Fin n, ((i.1 : ℤ) + 1) * (2 : ℤ) ^ (n - 1 - i.1)) + ((n : ℤ) + 2) =
      (2 : ℤ) ^ (n + 1) := by
    have := sum_weighted_pow_two n
    exact_mod_cast this
  have hsum_δ_ge : 2 * (∑ i : Fin n, (δ i : ℤ)) - (δ ⟨0, hn_pos⟩ : ℤ) ≤
      ∑ i : Fin n, ((i.1 : ℤ) + 1) * (δ i : ℤ) := by
    have h1 : ∀ i : Fin n, (2 : ℤ) * (δ i : ℤ) - (if i.1 = 0 then (δ i : ℤ) else 0) ≤
        ((i.1 : ℤ) + 1) * (δ i : ℤ) := by
      intro i
      by_cases hi0 : i.1 = 0
      · simp [hi0]; omega
      · simp only [hi0, ↓reduceIte, sub_zero]
        have hi1 : (1 : ℤ) ≤ (i.1 : ℤ) := by exact_mod_cast (show 1 ≤ i.1 by omega)
        have hnonneg : (0 : ℤ) ≤ (δ i : ℤ) := Nat.cast_nonneg _
        nlinarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    have hite : ∑ i : Fin n, (if i.1 = 0 then (δ i : ℤ) else 0) = (δ ⟨0, hn_pos⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
      · simp
      · intro i _ hne_i
        have : i.1 ≠ 0 := fun h => hne_i (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hite] at hsum_le
    exact hsum_le
  have hδ0_lt : (δ ⟨0, hn_pos⟩ : ℤ) < (n : ℤ) := by
    have : δ ⟨0, hn_pos⟩ < n := by dsimp [δ]; omega
    exact_mod_cast this
  have hsum_δ_int : (∑ i : Fin n, (δ i : ℤ)) + (m : ℤ) = (n.choose 2 : ℤ) := by
    exact_mod_cast hsum_δ
  have hchoose_le : 1 + n.choose 2 ≤ 2 ^ n := by
    have hdisj : Disjoint ({∅} : Finset (Finset V)) (Finset.univ.powersetCard 2) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_powersetCard]; simp
    have hsub : {∅} ∪ Finset.univ.powersetCard 2 ⊆ (Finset.univ : Finset V).powerset :=
      fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_powersetCard,
      Finset.card_powerset, Finset.card_univ] at hle
    exact hle
  have hcostB_int : (sumCoverCost (lowerBoundHypergraph G) πB : ℤ) =
      6 * ((2 : ℤ) ^ n - 1 - (n.choose 2 : ℤ) + (m : ℤ)) := by
    rw [hcostB]
    have hle1 : 1 ≤ 2 ^ n := by omega
    have hle2 : n.choose 2 ≤ 2 ^ n - 1 := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle2, Nat.cast_sub hle1]
    push_cast
    ring
  have hpow_succ : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ]; ring
  have hlt_int : (sumCoverCost (lowerBoundHypergraph G) π : ℤ) <
      (sumCoverCost (lowerBoundHypergraph G) πB : ℤ) := by
    linarith
  exact_mod_cast hlt_int

/-- Deleting a vertex `a₀ ∈ A` from `H_G` yields a hypergraph isomorphic to `H_{G - a₀}`. -/
private def deleteInlLowerBoundHypergraphIso (G : SimpleGraph V) (a₀ : V) :
    HypergraphIso (deleteVertices (lowerBoundHypergraph G) {Sum.inl a₀})
      (lowerBoundHypergraph (G.induce ({a₀} : Set V)ᶜ)) where
  toEquiv :=
    { toFun := fun x =>
        match x with
        | ⟨Sum.inl v, _, hne⟩ => ⟨Sum.inl ⟨v, fun hv => hne (by simpa [hv])⟩, trivial⟩
        | ⟨Sum.inr k, _, _⟩ => ⟨Sum.inr k, trivial⟩
      invFun := fun y =>
        match y with
        | ⟨Sum.inl v, _⟩ => ⟨Sum.inl v.1, trivial, fun h => v.2 (Sum.inl.inj h)⟩
        | ⟨Sum.inr k, _⟩ => ⟨Sum.inr k, trivial, fun h => nomatch h⟩
      left_inv := by rintro ⟨v | k, _, _⟩ <;> rfl
      right_inv := by rintro ⟨v | k, _⟩ <;> rfl }
  map_edge := by
    classical
    rintro e he
    rw [mem_deleteVertices_edgeSet_iff, mem_lowerBoundHypergraph_edgeSet_iff] at he
    rcases he with ⟨⟨X, k, hX, rfl⟩, hdisj⟩
    have haX : a₀ ∉ X := fun hm =>
      Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem _ ⟨a₀, hm, rfl⟩) rfl
    let X' : Finset ↥({a₀} : Set V)ᶜ :=
      X.attach.map ⟨fun x => ⟨x.1, fun h => haX (h ▸ x.2)⟩,
        fun x y h => by
          have hval := congrArg Subtype.val h
          exact Subtype.ext hval⟩
    have hX'_card : X'.card = X.card := by simp [X']
    have hX'_valid : IsValidSubset (G.induce ({a₀} : Set V)ᶜ) X' := by
      refine ⟨?_, ?_⟩
      · obtain ⟨u, hu⟩ := hX.1
        exact ⟨⟨u, fun h => haX (h ▸ hu)⟩, Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩⟩
      · rcases hX.2 with hne2 | ⟨u, v, huv, hXuv⟩
        · left; omega
        · right
          have huX : u ∈ X := by
            have : u ∈ (X : Set V) := hXuv ▸ Set.mem_insert u {v}
            exact Finset.mem_coe.mp this
          have hvX : v ∈ X := by
            have : v ∈ (X : Set V) := hXuv ▸ Set.mem_insert_of_mem u rfl
            exact Finset.mem_coe.mp this
          refine ⟨⟨u, fun h => haX (h ▸ huX)⟩, ⟨v, fun h => haX (h ▸ hvX)⟩, huv, ?_⟩
          ext w
          simp only [X', Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
            true_and, Subtype.exists, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
          constructor
          · rintro ⟨a, ha, haw⟩
            have hmem : a ∈ ({u, v} : Set V) := hXuv ▸ Finset.mem_coe.mpr ha
            rw [← haw]
            exact hmem
          · rintro (h | h)
            · exact ⟨u, huX, h.symm⟩
            · exact ⟨v, hvX, h.symm⟩
    rw [mem_lowerBoundHypergraph_edgeSet_iff]
    refine ⟨X', k, hX'_valid, ?_⟩
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨_, ⟨⟨v | j, _, hne⟩, hmem, rfl⟩, rfl⟩
      · rcases hmem with h1 | ⟨a, ha, h2⟩
        · exact nomatch h1
        · have hav : a = v := Sum.inl.inj h2
          subst hav
          right
          exact ⟨⟨a, fun h => haX (h ▸ ha)⟩,
            Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · rcases hmem with h1 | ⟨_, -, h2⟩
        · dsimp only at h1 ⊢; left; exact congrArg Sum.inr (Sum.inr.inj h1)
        · exact nomatch h2
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨⟨Sum.inr k, trivial⟩,
          ⟨⟨Sum.inr k, trivial, fun h => nomatch h⟩, Or.inl rfl, rfl⟩, rfl⟩
      · rcases Finset.mem_map.mp hw with ⟨⟨a, ha⟩, -, haw⟩
        have hwa : w.1 = a := congrArg Subtype.val haw.symm
        refine ⟨⟨Sum.inl w, trivial⟩,
          ⟨⟨Sum.inl w.1, trivial, fun h => w.2 (Sum.inl.inj h)⟩,
            Or.inr ⟨a, ha, congrArg Sum.inl hwa.symm⟩, rfl⟩, rfl⟩
  inv_edge := by
    classical
    rintro e he
    rw [mem_lowerBoundHypergraph_edgeSet_iff] at he
    rcases he with ⟨X', k, hX', rfl⟩
    let X : Finset V := X'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hX_valid : IsValidSubset G X := by
      refine ⟨?_, ?_⟩
      · obtain ⟨u, hu⟩ := hX'.1
        exact ⟨u.1, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
      · rcases hX'.2 with hne2 | ⟨u, v, huv, hXuv⟩
        · left; simpa [X] using hne2
        · right
          refine ⟨u.1, v.1, huv, ?_⟩
          ext x
          simp only [X, Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hmem : w ∈ ({u, v} : Set ↥({a₀} : Set V)ᶜ) := hXuv ▸ Finset.mem_coe.mpr hw
            rcases hmem with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨u, Finset.mem_coe.mp (hXuv ▸ Set.mem_insert u {v}), rfl⟩
            · exact ⟨v, Finset.mem_coe.mp (hXuv ▸ Set.mem_insert_of_mem u rfl), rfl⟩
    rw [mem_deleteVertices_edgeSet_iff, mem_lowerBoundHypergraph_edgeSet_iff]
    refine ⟨⟨X, k, hX_valid, ?_⟩, ?_⟩
    · ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe,
        Equiv.coe_fn_symm_mk]
      constructor
      · rintro ⟨_, ⟨⟨v | j, _⟩, hmem, rfl⟩, rfl⟩
        · rcases hmem with h1 | ⟨w, hw, h2⟩
          · exact nomatch h1
          · have hwv : w = v := Sum.inl.inj h2
            subst hwv
            right
            exact ⟨w.1, Finset.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩
        · rcases hmem with h1 | ⟨_, -, h2⟩
          · dsimp only at h1 ⊢; left; exact congrArg Sum.inr (Sum.inr.inj h1)
          · exact nomatch h2
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨⟨Sum.inr k, trivial, fun h => nomatch h⟩,
            ⟨⟨Sum.inr k, trivial⟩, Or.inl rfl, rfl⟩, rfl⟩
        · rcases Finset.mem_map.mp ha with ⟨w, hw, rfl⟩
          exact ⟨⟨Sum.inl w.1, trivial, fun h => w.2 (Sum.inl.inj h)⟩,
            ⟨⟨Sum.inl w, trivial⟩, Or.inr ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro y ⟨_, ⟨⟨v | j, _⟩, -, rfl⟩, rfl⟩ hy
      · exact v.2 (Sum.inl.inj hy)
      · exact nomatch hy

/-- **Lemma 3.3 (`lem:construction-mssc`)**: for any nonempty finite graph `G`, every minimum
sum set cover `π` of `H_G` places all vertices of `A` before all vertices of `B`. -/
theorem isMinSumSetCover_lowerBoundHypergraph_A_before_B [Finite V] [Nonempty V]
    (G : SimpleGraph V) {π : VertexOrdering (lowerBoundHypergraph G)}
    (hπ : IsMinSumSetCover (lowerBoundHypergraph G) π) :
    ∀ a : V, (π ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  suffices hgen : ∀ (n : ℕ), 1 ≤ n → ∀ {W : Type _} [Fintype W] (G' : SimpleGraph W),
      Fintype.card W = n →
      ∀ (π' : VertexOrdering (lowerBoundHypergraph G')),
        IsMinSumSetCover (lowerBoundHypergraph G') π' →
        ∀ a : W, (π' ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G' _⟩).1 < n from
    hgen (Fintype.card V) Fintype.card_pos G rfl π hπ
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ W _ G' hcard π' hπ'
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    have hV := lowerBoundHypergraph_finite_vertexSet G'
    have hne := lowerBoundHypergraph_hasNonemptyEdges G'
    have hord := lowerBoundHypergraph_order G'
    have hord_pos : 0 < (lowerBoundHypergraph G').order := by omega
    rcases h0 : (π'.symm ⟨0, hord_pos⟩).1 with a₀ | k₀
    · -- First vertex is `a₀ ∈ A`.
      by_cases hn0 : n = 0
      · subst hn0
        intro a
        have ha : a = a₀ := by
          have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim a a₀
        subst ha
        have hpi : π' ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G' _⟩ = ⟨0, hord_pos⟩ := by
          apply π'.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Subtype.ext h0.symm
        rw [hpi]
        exact Nat.zero_lt_one
      · have hn1 : 1 ≤ n := by omega
        have hpref1 : prefixSet (lowerBoundHypergraph G') π' 1 = {Sum.inl a₀} := by
          rw [prefixSet_one (lowerBoundHypergraph G') π' hord_pos, h0]
        have hH_eq : deleteVertices (lowerBoundHypergraph G')
            (prefixSet (lowerBoundHypergraph G') π' 1) =
            deleteVertices (lowerBoundHypergraph G') {Sum.inl a₀} := by rw [hpref1]
        have htail := isMinSumSetCover_tailOrdering hV hne hπ' hord_pos
        let ψ := HypergraphIso.ofEq hH_eq
        let φ := deleteInlLowerBoundHypergraphIso G' a₀
        let τ1 := ψ.mapOrdering (tailOrdering hV π' hord_pos)
        have hτ1_opt : IsMinSumSetCover (deleteVertices (lowerBoundHypergraph G') {Sum.inl a₀})
            τ1 :=
          ψ.isMinSumSetCover_mapOrdering_iff.mpr htail
        have hφ_opt : IsMinSumSetCover (lowerBoundHypergraph (G'.induce ({a₀} : Set W)ᶜ))
            (φ.mapOrdering τ1) :=
          φ.isMinSumSetCover_mapOrdering_iff.mpr hτ1_opt
        have hcard_sub : Fintype.card ↥({a₀} : Set W)ᶜ = n := by
          have := Fintype.card_subtype_compl (fun x : W => x = a₀)
          simp only [Fintype.card_unique] at this
          change Fintype.card {x : W // x ∉ ({a₀} : Set W)} = n
          simp only [Set.mem_singleton_iff]
          omega
        have hIH := ih hn1 (G'.induce ({a₀} : Set W)ᶜ) hcard_sub (φ.mapOrdering τ1) hφ_opt
        intro a
        by_cases ha : a = a₀
        · subst ha
          have hpi : π' ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G' _⟩ = ⟨0, hord_pos⟩ := by
            apply π'.symm.injective
            rw [Equiv.symm_apply_apply]
            exact Subtype.ext h0.symm
          rw [hpi]
          exact Nat.zero_lt_succ n
        · have hlt_n := hIH ⟨a, ha⟩
          have hval_eq :
              (φ.mapOrdering τ1 ⟨Sum.inl ⟨a, ha⟩, mem_lowerBoundHypergraph_vertexSet _ _⟩).1 =
              (π' ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G' _⟩).1 - 1 := by
            rw [HypergraphIso.mapOrdering_apply_val, HypergraphIso.mapOrdering_apply_val,
              tailOrdering_apply_val]
            congr 3
            apply Subtype.ext
            rw [HypergraphIso.ofEq_toEquiv_symm_val]
            rfl
          have hne0 : (π' ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G' _⟩).1 ≠ 0 := by
            intro hzero
            have hpi : π' ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G' _⟩ = ⟨0, hord_pos⟩ :=
              Fin.ext hzero
            have := congrArg (fun x => (π'.symm x).1) hpi
            rw [Equiv.symm_apply_apply, h0] at this
            exact ha (Sum.inl.inj this)
          omega
    · -- First vertex is `k₀ ∈ B`: contradicts optimality by Proposition 2.4 + Proposition 3.2!
      exfalso
      obtain ⟨πB, hB⟩ := exists_B_first_ordering G'
      obtain ⟨πA, hA⟩ := exists_A_first_ordering G'
      have hB_cov := effCov_and_cost_B_first G' πB hB
      have hanti := effCov_antitone_of_isMinSumSetCover hV hne hπ'
      have hcov0 : effCov (lowerBoundHypergraph G') π' ⟨0, hord_pos⟩ =
          2 ^ Fintype.card W - 1 - (Fintype.card W).choose 2 + G'.edgeFinset.card := by
        rw [effCov_zero_eq_degree hne π' hord_pos, h0, degree_inr_lowerBoundHypergraph G' k₀]
      have hle_costB : sumCoverCost (lowerBoundHypergraph G') πB ≤
          sumCoverCost (lowerBoundHypergraph G') π' := by
        rw [sumCoverCost_eq_sum_effCov, sumCoverCost_eq_sum_effCov]
        refine (weighted_sum_ge_of_prefix_le_suffix_ge (effCov (lowerBoundHypergraph G') π')
          (effCov (lowerBoundHypergraph G') πB)
          (by rw [sum_effCov_eq_size hV hne π', sum_effCov_eq_size hV hne πB]) 3 ?_ ?_).1
        · intro i hi
          rw [hB_cov.1 i hi, ← hcov0]
          exact hanti (Nat.zero_le i.1)
        · intro i hi
          rw [hB_cov.2.1 i hi]
          exact Nat.zero_le _
      have hlt_A := sumCoverCost_A_before_B_lt G' πA πB hA hB
      have hopt := hπ'.le πA
      omega

/-- **Theorem 1.2 (`thm:main-1`, `main.tex:129-130`)**: for every integer `n ≥ 3`, there exists a
finite hypergraph `H` on `n + 3` vertices with nonempty edges such that `τ(H) = 3` and
`\overrightarrow{τ}(H) = n`. -/
theorem thm_main_1 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (H : Hypergraph (Fin n ⊕ Fin 3)),
      V(H).Finite ∧ H.HasNonemptyEdges ∧ H.order = n + 3 ∧ tau H = 3 ∧ tauPlus H = n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G : SimpleGraph (Fin n) := ⊥
  let H := lowerBoundHypergraph G
  have hV := lowerBoundHypergraph_finite_vertexSet G
  have hne := lowerBoundHypergraph_hasNonemptyEdges G
  have hord : H.order = n + 3 := by
    simpa [H] using lowerBoundHypergraph_order G
  have hτ : tau H = 3 := by
    simpa [H] using tau_lowerBoundHypergraph G (by simpa using hn)
  have htp : tauPlus H = n := by
    obtain ⟨σ, hσ, hσ_size⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
    have hA : ∀ a : Fin n,
        (σ ⟨Sum.inl a, mem_lowerBoundHypergraph_vertexSet G _⟩).1 < Fintype.card (Fin n) := by
      have := isMinSumSetCover_lowerBoundHypergraph_A_before_B G hσ
      simpa [Nat.card_fin] using this
    obtain ⟨-, -, -, -, hcov⟩ := effCov_and_coverSize_A_before_B G σ hA
    simp only [Fintype.card_fin] at hcov
    change tauPlus (lowerBoundHypergraph G) = n
    omega
  exact ⟨H, hV, hne, hord, hτ, htp⟩

end CostAnalysis

end Papers.arxiv_2605_21920
