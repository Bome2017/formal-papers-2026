module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Boyan Xu, and Xu Yang,
"Linear Lower Bounds for the Modular Chromatic Index", arXiv:2608.02239 (v1),
https://arxiv.org/abs/2608.02239. Original preprint dedicated to the public domain under CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
Section 4(b) of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_02239.Defs

/-!
# Cyclic-Interval Complement Construction and Disproof of the Additive-Constant Conjecture

This module formalizes the explicit cyclic-interval complement bipartite graphs $G_{k,c}$, the
resulting linear lower bound $\chi'_k \ge k + \lfloor (k + 1) / 3 \rfloor$, and the disproof of the
Botler–Colucci–Kohayakawa additive-constant conjecture (even within finite simple bipartite graphs)
from Sections 1 and 2 of Xiao-Chuan Liu, Boyan Xu, and Xu Yang, *Linear Lower Bounds for the
Modular Chromatic Index* (`arXiv:2608.02239v1`, `modk723.tex`).

## Main declarations

- **Cyclic-interval complement construction**:
  - `SimpleGraph.cyclicCoreGraph`, `SimpleGraph.cyclicCoreGraph_def`,
    `SimpleGraph.instDecidableRelCyclicCoreGraphAdj`, `SimpleGraph.cyclicCoreGraph_adj_inl_inl`,
    `SimpleGraph.cyclicCoreGraph_adj_inl_inr`, `SimpleGraph.cyclicCoreGraph_adj_inr_inl`,
    `SimpleGraph.cyclicCoreGraph_adj_inr_inr`.
  - `SimpleGraph.isBipartiteWith_cyclicCoreGraph`, `SimpleGraph.isBipartite_cyclicCoreGraph`,
    `SimpleGraph.degree_cyclicCoreGraph_inl`, `SimpleGraph.degree_cyclicCoreGraph_inr`,
    `SimpleGraph.le_card_commonNeighbors_cyclicCoreGraph`.
  - `SimpleGraph.cyclicPendantCount`, `SimpleGraph.cyclicPendantCount_def`,
    `SimpleGraph.cyclicPendantCount_inl`, `SimpleGraph.cyclicPendantCount_inr`.
  - `SimpleGraph.cyclicModGraph`, `SimpleGraph.cyclicModGraph_def`,
    `SimpleGraph.instDecidableRelCyclicModGraphAdj`, `SimpleGraph.cyclicModGraph_adj_inl_inl`,
    `SimpleGraph.cyclicModGraph_adj_inl_inr`, `SimpleGraph.cyclicModGraph_adj_inr_inl`,
    `SimpleGraph.cyclicModGraph_adj_inr_inr`, `SimpleGraph.isPendantExtensionOn_cyclicModGraph`.
  - `SimpleGraph.isBipartiteWith_cyclicModGraph`, `SimpleGraph.isBipartite_cyclicModGraph`,
    `SimpleGraph.degree_cyclicModGraph_inl_inl`, `SimpleGraph.degree_cyclicModGraph_inl_inr`,
    `SimpleGraph.degree_cyclicModGraph_inr`, `SimpleGraph.maxDegree_cyclicModGraph`,
    `SimpleGraph.le_card_commonNeighbors_cyclicModGraph`.
- **Cyclic lower-bound theorem and extremal consequence**:
  - `SimpleGraph.modChromaticIndex_cyclicModGraph`,
    `SimpleGraph.exists_bipartite_maxDegree_and_modChromaticIndex_eq_add_succ`,
    `SimpleGraph.exists_bipartite_modChromaticIndex_eq_add_succ`,
    `SimpleGraph.modChromaticIndex_cyclicModGraph_eight_two`,
    `SimpleGraph.exists_bipartite_modChromaticIndex_eq_add_div_three`,
    `SimpleGraph.add_div_three_le_extremalModChromaticIndex`.
- **Disproof of the Botler–Colucci–Kohayakawa conjecture**:
  - `SimpleGraph.not_bipartiteBotlerColucciKohayakawaBound`,
    `SimpleGraph.not_botlerColucciKohayakawaBound`.

## Source correspondence

- `modk723.tex`, Theorem 1.2 (lines 143–154, 160–162, and proof on lines 337–403):
  `cyclicCoreGraph`, `cyclicModGraph`, `isBipartite_cyclicModGraph`,
  `degree_cyclicModGraph_inl_inl`, `degree_cyclicModGraph_inl_inr`,
  `degree_cyclicModGraph_inr`, `maxDegree_cyclicModGraph`,
  `le_card_commonNeighbors_cyclicModGraph`, `modChromaticIndex_cyclicModGraph`,
  `exists_bipartite_maxDegree_and_modChromaticIndex_eq_add_succ`,
  `exists_bipartite_modChromaticIndex_eq_add_succ`, `modChromaticIndex_cyclicModGraph_eight_two`,
  `exists_bipartite_modChromaticIndex_eq_add_div_three`, and
  `add_div_three_le_extremalModChromaticIndex`.
- `modk723.tex`, Conjecture 1.1 (lines 77 and 126–140):
  `not_bipartiteBotlerColucciKohayakawaBound` and `not_botlerColucciKohayakawaBound`.
-/

@[expose] public section

namespace Papers.arxiv_2608_02239

open Finset SimpleGraph

/-! ### 1. Cyclic-interval complement bipartite construction -/

section CyclicGraph

/-- The balanced bipartite graph on `ZMod (k + c + 1) ⊕ ZMod (k + c + 1)` in which each left vertex
`Sum.inl i` ($x_i \in X$) is adjacent to each right vertex `Sum.inr j` ($w_j \in W$) precisely when
`j` lies outside the cyclic interval $\{i, i + 1, \dots, i + c\}$ modulo `k + c + 1`. -/
def cyclicCoreGraph (k c : ℕ) :
    SimpleGraph (ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) where
  Adj
    | Sum.inl i, Sum.inr j => ∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1))
    | Sum.inr j, Sum.inl i => ∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1))
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> exact h⟩
  loopless := ⟨by
    rintro (i | j) h <;> exact h⟩

/-- Definitional expansion of `SimpleGraph.cyclicCoreGraph` adjacency. -/
lemma cyclicCoreGraph_def (k c : ℕ) (u v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inr j => ∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1))
      | Sum.inr j, Sum.inl i => ∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1))
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := by
  cases u <;> cases v <;> rfl

/-- Computable decidability of adjacency in `SimpleGraph.cyclicCoreGraph`. -/
instance instDecidableRelCyclicCoreGraphAdj (k c : ℕ) :
    DecidableRel (cyclicCoreGraph k c).Adj
  | Sum.inl i, Sum.inr j =>
    inferInstanceAs (Decidable (∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1))))
  | Sum.inr j, Sum.inl i =>
    inferInstanceAs (Decidable (∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1))))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

@[simp, grind =]
theorem cyclicCoreGraph_adj_inl_inl (k c : ℕ) (i i' : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).Adj (Sum.inl i) (Sum.inl i') ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem cyclicCoreGraph_adj_inl_inr (k c : ℕ) (i j : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).Adj (Sum.inl i) (Sum.inr j) ↔
      ∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1)) :=
  Iff.rfl

@[simp, grind =]
theorem cyclicCoreGraph_adj_inr_inl (k c : ℕ) (j i : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).Adj (Sum.inr j) (Sum.inl i) ↔
      ∀ t : Fin (c + 1), j ≠ i + (t.val : ZMod (k + c + 1)) :=
  Iff.rfl

@[simp, grind =]
theorem cyclicCoreGraph_adj_inr_inr (k c : ℕ) (j j' : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).Adj (Sum.inr j) (Sum.inr j') ↔ False :=
  Iff.rfl

/-- `cyclicCoreGraph k c` is explicitly bipartite between its left part `Set.range Sum.inl` and its
right part `Set.range Sum.inr`. -/
theorem isBipartiteWith_cyclicCoreGraph (k c : ℕ) :
    (cyclicCoreGraph k c).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    cases hj
  mem_of_adj := by
    rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp at hadj
    · exact Or.inl ⟨⟨i₁, rfl⟩, ⟨j₂, rfl⟩⟩
    · exact Or.inr ⟨⟨j₁, rfl⟩, ⟨i₂, rfl⟩⟩
    · simp at hadj

/-- `cyclicCoreGraph k c` is bipartite for all parameters `k` and `c`. -/
theorem isBipartite_cyclicCoreGraph (k c : ℕ) : (cyclicCoreGraph k c).IsBipartite :=
  (isBipartiteWith_cyclicCoreGraph k c).isBipartite

private def cyclicShiftAddEmb (k c : ℕ) (i : ZMod (k + c + 1)) :
    Fin (c + 1) ↪ ZMod (k + c + 1) where
  toFun t := i + (t.val : ZMod (k + c + 1))
  inj' t₁ t₂ h := by
    have hcast : (t₁.val : ZMod (k + c + 1)) = (t₂.val : ZMod (k + c + 1)) :=
      add_left_cancel h
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega : t₁.val < k + c + 1),
      ZMod.val_natCast_of_lt (by omega : t₂.val < k + c + 1)] at hv
    exact Fin.ext hv

private def cyclicShiftSubEmb (k c : ℕ) (j : ZMod (k + c + 1)) :
    Fin (c + 1) ↪ ZMod (k + c + 1) where
  toFun t := j - (t.val : ZMod (k + c + 1))
  inj' t₁ t₂ h := by
    have hcast : (t₁.val : ZMod (k + c + 1)) = (t₂.val : ZMod (k + c + 1)) :=
      sub_right_inj.mp h
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega : t₁.val < k + c + 1),
      ZMod.val_natCast_of_lt (by omega : t₂.val < k + c + 1)] at hv
    exact Fin.ext hv

private lemma neighborFinset_cyclicCoreGraph_inl (k c : ℕ) (i : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).neighborFinset (Sum.inl i) =
      ((Finset.univ : Finset (ZMod (k + c + 1))) \
        (Finset.univ : Finset (Fin (c + 1))).map (cyclicShiftAddEmb k c i)).map
        Function.Embedding.inr := by
  ext z
  cases z with
  | inl i' => simp
  | inr j =>
    simp only [mem_neighborFinset, cyclicCoreGraph_adj_inl_inr, Finset.mem_map,
      Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_exists]
    refine ⟨fun h t heq ↦ h t heq.symm, fun h t heq ↦ h t heq.symm⟩

private lemma neighborFinset_cyclicCoreGraph_inr (k c : ℕ) (j : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).neighborFinset (Sum.inr j) =
      ((Finset.univ : Finset (ZMod (k + c + 1))) \
        (Finset.univ : Finset (Fin (c + 1))).map (cyclicShiftSubEmb k c j)).map
        Function.Embedding.inl := by
  ext z
  cases z with
  | inr j' => simp
  | inl i =>
    simp only [mem_neighborFinset, cyclicCoreGraph_adj_inr_inl, Finset.mem_map,
      Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_exists]
    exact ⟨fun h t hsub ↦ h t (eq_add_of_sub_eq hsub),
      fun h t hj ↦ h t (sub_eq_of_eq_add hj)⟩

/-- Every left vertex `Sum.inl i` ($x_i \in X$) in `cyclicCoreGraph k c` has degree `k`. -/
theorem degree_cyclicCoreGraph_inl (k c : ℕ) (i : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).degree (Sum.inl i) = k := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cyclicCoreGraph_inl, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- Every right vertex `Sum.inr j` ($w_j \in W$) in `cyclicCoreGraph k c` has degree `k`. -/
theorem degree_cyclicCoreGraph_inr (k c : ℕ) (j : ZMod (k + c + 1)) :
    (cyclicCoreGraph k c).degree (Sum.inr j) = k := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cyclicCoreGraph_inr, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- When `3 * c + 2 ≤ k`, any two vertices `Sum.inr j` and `Sum.inr j'` in the right part of
`cyclicCoreGraph k c` share at least `2 * c + 1` common neighbors in the left part. -/
theorem le_card_commonNeighbors_cyclicCoreGraph {k c : ℕ} (hk : 3 * c + 2 ≤ k)
    (j j' : ZMod (k + c + 1)) :
    2 * c + 1 ≤
      ((cyclicCoreGraph k c).neighborFinset (Sum.inr j) ∩
        (cyclicCoreGraph k c).neighborFinset (Sum.inr j') ∩
        (Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl).card := by
  let Ij := (Finset.univ : Finset (Fin (c + 1))).map (cyclicShiftSubEmb k c j)
  let Ij' := (Finset.univ : Finset (Fin (c + 1))).map (cyclicShiftSubEmb k c j')
  have hinter :
      (cyclicCoreGraph k c).neighborFinset (Sum.inr j) ∩
          (cyclicCoreGraph k c).neighborFinset (Sum.inr j') ∩
          (Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl =
        ((Finset.univ : Finset (ZMod (k + c + 1))) \ (Ij ∪ Ij')).map
          Function.Embedding.inl := by
    rw [neighborFinset_cyclicCoreGraph_inr, neighborFinset_cyclicCoreGraph_inr,
      ← Finset.map_inter, ← Finset.map_inter]
    congr 1
    ext i
    simp [Ij, Ij']
  rw [hinter, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, ZMod.card]
  have hunion : (Ij ∪ Ij').card ≤ 2 * (c + 1) := by
    calc (Ij ∪ Ij').card
        ≤ Ij.card + Ij'.card := Finset.card_union_le Ij Ij'
      _ = (c + 1) + (c + 1) := by simp [Ij, Ij']
      _ = 2 * (c + 1) := by omega
  omega

/-- Multiplicity of degree-one pendant vertices attached to each vertex of `cyclicCoreGraph k c`:
`0` on the left part (`Sum.inl`) and `c + 1` on the right part (`Sum.inr`). -/
def cyclicPendantCount (k c : ℕ) : ZMod (k + c + 1) ⊕ ZMod (k + c + 1) → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => c + 1

/-- Definitional expansion of `SimpleGraph.cyclicPendantCount`. -/
lemma cyclicPendantCount_def (k c : ℕ) (v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) :
    cyclicPendantCount k c v =
      match v with
      | Sum.inl _ => 0
      | Sum.inr _ => c + 1 := by
  cases v <;> rfl

@[simp, grind =]
theorem cyclicPendantCount_inl (k c : ℕ) (i : ZMod (k + c + 1)) :
    cyclicPendantCount k c (Sum.inl i) = 0 :=
  rfl

@[simp, grind =]
theorem cyclicPendantCount_inr (k c : ℕ) (j : ZMod (k + c + 1)) :
    cyclicPendantCount k c (Sum.inr j) = c + 1 :=
  rfl

/-- The explicit cyclic-interval complement bipartite graph $G_{k,c}$, obtained from
`cyclicCoreGraph k c` by attaching `c + 1` distinct degree-one pendant vertices to each vertex
`Sum.inr j` ($w_j \in W$). -/
def cyclicModGraph (k c : ℕ) :
    SimpleGraph ((ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) ⊕
      Σ v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c v)) :=
  attachPendants (cyclicCoreGraph k c) (cyclicPendantCount k c)

/-- Definitional expansion of `Papers.arxiv_2608_02239.cyclicModGraph` as a pendant completion of
`cyclicCoreGraph k c`. -/
lemma cyclicModGraph_def (k c : ℕ) :
    cyclicModGraph k c = attachPendants (cyclicCoreGraph k c) (cyclicPendantCount k c) :=
  rfl

/-- Computable decidability of adjacency in `Papers.arxiv_2608_02239.cyclicModGraph`. -/
instance instDecidableRelCyclicModGraphAdj (k c : ℕ) :
    DecidableRel (cyclicModGraph k c).Adj :=
  inferInstanceAs
    (DecidableRel (attachPendants (cyclicCoreGraph k c) (cyclicPendantCount k c)).Adj)

@[simp, grind =]
theorem cyclicModGraph_adj_inl_inl (k c : ℕ)
    (u v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) :
    (cyclicModGraph k c).Adj (Sum.inl u) (Sum.inl v) ↔ (cyclicCoreGraph k c).Adj u v := by
  rw [cyclicModGraph_def, attachPendants_adj_inl_inl]

@[simp, grind =]
theorem cyclicModGraph_adj_inl_inr (k c : ℕ)
    (v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1))
    (p : Σ w : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c w)) :
    (cyclicModGraph k c).Adj (Sum.inl v) (Sum.inr p) ↔ v = p.1 := by
  rw [cyclicModGraph_def, attachPendants_adj_inl_inr]

@[simp, grind =]
theorem cyclicModGraph_adj_inr_inl (k c : ℕ)
    (p : Σ w : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c w))
    (v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) :
    (cyclicModGraph k c).Adj (Sum.inr p) (Sum.inl v) ↔ p.1 = v := by
  rw [cyclicModGraph_def, attachPendants_adj_inr_inl]

@[simp, grind =]
theorem cyclicModGraph_adj_inr_inr (k c : ℕ)
    (p q : Σ w : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c w)) :
    (cyclicModGraph k c).Adj (Sum.inr p) (Sum.inr q) ↔ False := by
  rw [cyclicModGraph_def, attachPendants_adj_inr_inr]

/-- `cyclicModGraph k c` is a pendant extension of `cyclicCoreGraph k c` supported on the right
part `Set.range Sum.inr`. -/
theorem isPendantExtensionOn_cyclicModGraph (k c : ℕ) :
    IsPendantExtensionOn (cyclicCoreGraph k c) (Set.range Sum.inr) (cyclicModGraph k c) := by
  rw [cyclicModGraph_def]
  refine isPendantExtensionOn_attachPendants (cyclicCoreGraph k c) ?_
  rintro (i | j) hv
  · rfl
  · exact False.elim (hv ⟨j, rfl⟩)

/-- Explicit bipartition of `cyclicModGraph k c` placing `X` together with all pendant leaves on
one side and `W` on the other. -/
theorem isBipartiteWith_cyclicModGraph (k c : ℕ) :
    (cyclicModGraph k c).IsBipartiteWith
      ((Sum.inl '' (Set.range Sum.inl : Set (ZMod (k + c + 1) ⊕ ZMod (k + c + 1)))) ∪
        Set.range Sum.inr)
      (Sum.inl '' (Set.range Sum.inr)) := by
  rw [cyclicModGraph_def]
  refine IsBipartiteWith.attachPendants (isBipartiteWith_cyclicCoreGraph k c) ?_
  rintro (i | j) hv
  · rfl
  · exact False.elim (hv ⟨j, rfl⟩)

/-- `cyclicModGraph k c` is bipartite for all parameters `k` and `c`. -/
theorem isBipartite_cyclicModGraph (k c : ℕ) : (cyclicModGraph k c).IsBipartite :=
  (isBipartiteWith_cyclicModGraph k c).isBipartite

/-- Every $X$-vertex `Sum.inl (Sum.inl i)` ($x_i$) in `cyclicModGraph k c` has degree `k`. -/
theorem degree_cyclicModGraph_inl_inl (k c : ℕ) (i : ZMod (k + c + 1)) :
    (cyclicModGraph k c).degree (Sum.inl (Sum.inl i)) = k := by
  have h :
      (attachPendants (cyclicCoreGraph k c) (cyclicPendantCount k c)).degree
        (Sum.inl (Sum.inl i)) = k := by
    rw [degree_attachPendants_inl, degree_cyclicCoreGraph_inl, cyclicPendantCount_inl, add_zero]
  exact h

/-- Every $W$-vertex `Sum.inl (Sum.inr j)` ($w_j$) in `cyclicModGraph k c` has degree
`k + c + 1`. -/
theorem degree_cyclicModGraph_inl_inr (k c : ℕ) (j : ZMod (k + c + 1)) :
    (cyclicModGraph k c).degree (Sum.inl (Sum.inr j)) = k + c + 1 := by
  have h :
      (attachPendants (cyclicCoreGraph k c) (cyclicPendantCount k c)).degree
        (Sum.inl (Sum.inr j)) = k + c + 1 := by
    rw [degree_attachPendants_inl, degree_cyclicCoreGraph_inr, cyclicPendantCount_inr, add_assoc]
  exact h

/-- Every pendant vertex `Sum.inr p` in `cyclicModGraph k c` has degree `1`. -/
theorem degree_cyclicModGraph_inr (k c : ℕ)
    (p : Σ v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c v)) :
    (cyclicModGraph k c).degree (Sum.inr p) = 1 :=
  degree_attachPendants_inr (cyclicCoreGraph k c) (cyclicPendantCount k c) p

/-- For all parameters `k` and `c`, `cyclicModGraph k c` has maximum degree `k + c + 1`. -/
theorem maxDegree_cyclicModGraph (k c : ℕ) :
    (cyclicModGraph k c).maxDegree = k + c + 1 := by
  apply le_antisymm
  · refine (cyclicModGraph k c).maxDegree_le_of_forall_degree_le (k + c + 1) ?_
    rintro ((i | j) | p)
    · rw [degree_cyclicModGraph_inl_inl]
      omega
    · rw [degree_cyclicModGraph_inl_inr]
    · rw [degree_cyclicModGraph_inr]
      omega
  · have hdeg0 := degree_cyclicModGraph_inl_inr k c 0
    exact le_trans hdeg0.symm.le ((cyclicModGraph k c).degree_le_maxDegree (Sum.inl (Sum.inr 0)))

/-- When `3 * c + 2 ≤ k`, any two $W$-vertices `Sum.inl (Sum.inr j)` and `Sum.inl (Sum.inr j')` in
`cyclicModGraph k c` share at least `2 * c + 1` common neighbors in the $X$-part. -/
theorem le_card_commonNeighbors_cyclicModGraph {k c : ℕ} (hk : 3 * c + 2 ≤ k)
    (j j' : ZMod (k + c + 1)) :
    2 * c + 1 ≤
      ((cyclicModGraph k c).neighborFinset (Sum.inl (Sum.inr j)) ∩
        (cyclicModGraph k c).neighborFinset (Sum.inl (Sum.inr j')) ∩
        ((Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl).map
          Function.Embedding.inl).card := by
  have hcard :
      ((cyclicModGraph k c).neighborFinset (Sum.inl (Sum.inr j)) ∩
          (cyclicModGraph k c).neighborFinset (Sum.inl (Sum.inr j')) ∩
          ((Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl).map
            Function.Embedding.inl).card =
        ((cyclicCoreGraph k c).neighborFinset (Sum.inr j) ∩
          (cyclicCoreGraph k c).neighborFinset (Sum.inr j') ∩
          (Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl).card :=
    card_neighborFinset_attachPendants_inter_map_inl (cyclicCoreGraph k c)
      (cyclicPendantCount k c)
      ((Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl)
      (Sum.inr j) (Sum.inr j')
  rw [hcard]
  exact le_card_commonNeighbors_cyclicCoreGraph hk j j'

end CyclicGraph

/-! ### 2. Main cyclic lower-bound theorem and extremal consequence -/

section MainLowerBound

/-- **Cyclic Lower-Bound Evaluation**: for all integers `c ≥ 0` and `k ≥ 3 * c + 2`, the bipartite
cyclic-interval complement graph `cyclicModGraph k c` satisfies
`(cyclicModGraph k c).modChromaticIndex k = k + c + 1`. -/
theorem modChromaticIndex_cyclicModGraph {k c : ℕ} (hk : 3 * c + 2 ≤ k) :
    modChromaticIndex (cyclicModGraph k c) k = k + c + 1 := by
  let V :=
    (ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) ⊕
      Σ v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c v)
  let X₀ : Finset (ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) :=
    (Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inl
  let W₀ : Finset (ZMod (k + c + 1) ⊕ ZMod (k + c + 1)) :=
    (Finset.univ : Finset (ZMod (k + c + 1))).map Function.Embedding.inr
  let X : Finset V := X₀.map Function.Embedding.inl
  let W : Finset V := W₀.map Function.Embedding.inl
  let P : Finset V :=
    (Finset.univ :
      Finset (Σ v : ZMod (k + c + 1) ⊕ ZMod (k + c + 1), Fin (cyclicPendantCount k c v))).map
      Function.Embedding.inr
  let L : Finset V := X ∪ P
  have hBip : (cyclicModGraph k c).IsBipartiteWith (L : Set V) (W : Set V) := by
    have hL :
        (L : Set V) =
          (Sum.inl '' (Set.range Sum.inl : Set (ZMod (k + c + 1) ⊕ ZMod (k + c + 1)))) ∪
            Set.range Sum.inr := by
      simp only [L, X, X₀, P, Finset.coe_union, Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rfl
    have hW : (W : Set V) = Sum.inl '' (Set.range Sum.inr) := by
      simp only [W, W₀, Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rfl
    rw [hL, hW]
    exact isBipartiteWith_cyclicModGraph k c
  have hW_card : W.card = k + c + 1 := by
    simp [W, W₀]
  have hW_deg : ∀ w ∈ W, (cyclicModGraph k c).degree w = k + c + 1 := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu
    exact degree_cyclicModGraph_inl_inr k c j
  have hX_deg : ∀ x ∈ X, (cyclicModGraph k c).degree x ≤ k := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact (degree_cyclicModGraph_inl_inl k c i).le
  have h_codeg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      2 * c + 1 ≤
        ((cyclicModGraph k c).neighborFinset u ∩
          (cyclicModGraph k c).neighborFinset v ∩ X).card := by
    intro u hu v hv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu₀
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hv₀
    exact Function.const _ (le_card_commonNeighbors_cyclicModGraph hk j j')
  exact modChromaticIndex_eq_of_codegree (by omega) (by omega) hBip hW_card hW_deg
    Finset.subset_union_left hX_deg h_codeg (maxDegree_cyclicModGraph k c)

/-- For every pair of natural numbers `c` and `k` with `3 * c + 2 ≤ k`, there exists a finite
simple bipartite graph `G` with decidable adjacency satisfying `G.maxDegree = k + c + 1` and
`G.modChromaticIndex k = k + c + 1`. -/
theorem exists_bipartite_maxDegree_and_modChromaticIndex_eq_add_succ {c k : ℕ}
    (hk : 3 * c + 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.maxDegree = k + c + 1 ∧ modChromaticIndex G k = k + c + 1 :=
  ⟨_, inferInstance, cyclicModGraph k c, inferInstance, isBipartite_cyclicModGraph k c,
    maxDegree_cyclicModGraph k c, modChromaticIndex_cyclicModGraph hk⟩

/-- For every pair of natural numbers `c` and `k` with `3 * c + 2 ≤ k`, there exists a finite
simple bipartite graph `G` satisfying `modChromaticIndex G k = k + c + 1`. -/
theorem exists_bipartite_modChromaticIndex_eq_add_succ {c k : ℕ} (hk : 3 * c + 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ modChromaticIndex G k = k + c + 1 :=
  ⟨_, inferInstance, cyclicModGraph k c, isBipartite_cyclicModGraph k c,
    modChromaticIndex_cyclicModGraph hk⟩

/-- Concrete instance `(k, c) = (8, 2)`: the explicit finite simple bipartite graph
`cyclicModGraph 8 2` ($G_{8,2}$) has mod `8` chromatic index `11 = 8 + 3`. -/
theorem modChromaticIndex_cyclicModGraph_eight_two :
    modChromaticIndex (cyclicModGraph 8 2) 8 = 11 :=
  modChromaticIndex_cyclicModGraph (by omega)

/-- For every integer `k ≥ 2`, there exists a finite simple bipartite graph `G` satisfying
`modChromaticIndex G k = k + (k + 1) / 3`. -/
theorem exists_bipartite_modChromaticIndex_eq_add_div_three {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ modChromaticIndex G k = k + (k + 1) / 3 := by
  let c : ℕ := (k - 2) / 3
  have hc_le : 3 * c + 2 ≤ k := by omega
  have hval : k + c + 1 = k + (k + 1) / 3 := by omega
  exact ⟨_, inferInstance, cyclicModGraph k c, isBipartite_cyclicModGraph k c,
    (modChromaticIndex_cyclicModGraph hc_le).trans hval⟩

/-- **Linear Extremal Lower Bound (`k + ⌊(k + 1) / 3⌋ ≤ χ'_k`)**: for every integer `k ≥ 2`, the
extremal mod `k` chromatic index satisfies
`((k + (k + 1) / 3 : ℕ) : ℕ∞) ≤ extremalModChromaticIndex k`. -/
theorem add_div_three_le_extremalModChromaticIndex {k : ℕ} (hk : 2 ≤ k) :
    ((k + (k + 1) / 3 : ℕ) : ℕ∞) ≤ extremalModChromaticIndex k := by
  obtain ⟨V, _, G, _, hmod⟩ := exists_bipartite_modChromaticIndex_eq_add_div_three hk
  rw [← hmod]
  exact le_extremalModChromaticIndex G k

end MainLowerBound

/-! ### 3. Disproof of the Botler–Colucci–Kohayakawa conjecture -/

section DisproofOfConjecture

/-- **Disproof of the Bipartite Botler–Colucci–Kohayakawa Bound**: there is no absolute constant
`C` such that `G.modChromaticIndex k ≤ k + C` holds for every integer `k ≥ 2` and every finite
simple bipartite graph `G`. -/
theorem not_bipartiteBotlerColucciKohayakawaBound :
    ¬ BipartiteBotlerColucciKohayakawaBound := by
  rw [bipartiteBotlerColucciKohayakawaBound_iff_forall_finite.{0}]
  rintro ⟨C, hC⟩
  let k : ℕ := 3 * C + 2
  have hle := hC k (by omega) _ (cyclicModGraph k C) (isBipartite_cyclicModGraph k C)
  rw [modChromaticIndex_cyclicModGraph (le_rfl : 3 * C + 2 ≤ k)] at hle
  omega

/-- **Disproof of the Botler–Colucci–Kohayakawa Conjecture**: there is no absolute constant `C`
such that `G.modChromaticIndex k ≤ k + C` holds for every integer `k ≥ 2` and every finite simple
graph `G`. -/
theorem not_botlerColucciKohayakawaBound :
    ¬ BotlerColucciKohayakawaBound :=
  fun h ↦ not_bipartiteBotlerColucciKohayakawaBound h.bipartite

end DisproofOfConjecture

end Papers.arxiv_2608_02239
