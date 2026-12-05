module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On the
   representation number of chessboard graphs", arXiv:2609.22311,
   https://arxiv.org/abs/2609.22311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22311.Defs

import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
import PaperLib.Combinatorics.WordRepresentable.Uniformization
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Representation Numbers of Queen Graphs

This module formalizes all results on queen graphs (`\subsection{Queen graphs}`) from Kitaev and
Pyatkin, *On the representation number of chessboard graphs* (`arXiv:2609.22311`), including:

- Neighborhood comparability of word-representable graphs (`comparability_thm`);
- Non-comparability of the neighborhood of `(2, 2)` in `Queen_{3,3}`
  (`not_isComparabilityGraph_neighborSet_queenGraph_3_3`,
  `not_isWordRepresentable_queenGraph_three_three`) and hence `ℛ(Queen_{m,n}) = ∞` for all
  `m, n ≥ 3` (`not_isWordRepresentable_queenGraph`, `thm_Q33`);
- Exact representation numbers for all small boards (`repNumENat_queenGraph_one_n`,
  `repNumENat_queenGraph_m_one`, `repNumENat_queenGraph_two_two`,
  `isKWordRepresentable_two_queenGraph_two_three`, `repNumENat_queenGraph_two_three`,
  `repNumENat_queenGraph_three_two`, `isKWordRepresentable_two_queenGraph_two_four`,
  `repNumENat_queenGraph_two_four`, `repNumENat_queenGraph_four_two`);
- `3`-word-representability (`queen_2n_isKWordRepresentable_three`) and
  non-`2`-word-representability (`not_isKWordRepresentable_two_queenGraph_two_n`) of `Queen_{2,n}`
  for all `n ≥ 5`, giving `ℛ(Queen_{2,n}) = ℛ(Queen_{n,2}) = 3` for `n ≥ 5`
  (`repNumENat_queenGraph_two_n`, `repNumENat_queenGraph_n_two`).
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### Neighborhood comparability and non-representability of `Queen_{m,n}` for `m, n ≥ 3` -/

/-- If a graph `G` is word-representable, then the open neighbourhood of every vertex `v` in `G`
is a comparability graph. -/
theorem comparability_thm {V : Type*} {G : SimpleGraph V} (hG : G.IsWordRepresentable) (v : V) :
    (G.induce (G.neighborSet v)).IsComparabilityGraph :=
  hG.isComparabilityGraph_neighborSet v

private abbrev Q33 : SimpleGraph (rectBoard 3 3) := queenGraph (rectBoard 3 3)

private def q33Center : rectBoard 3 3 :=
  ⟨(2, 2), by rw [mem_rectBoard_iff]; omega⟩

private abbrev N33 : SimpleGraph (Q33.neighborSet q33Center) :=
  Q33.induce (Q33.neighborSet q33Center)

private def n11 : Q33.neighborSet q33Center :=
  ⟨⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n12 : Q33.neighborSet q33Center :=
  ⟨⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n13 : Q33.neighborSet q33Center :=
  ⟨⟨(1, 3), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n21 : Q33.neighborSet q33Center :=
  ⟨⟨(2, 1), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n23 : Q33.neighborSet q33Center :=
  ⟨⟨(2, 3), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n31 : Q33.neighborSet q33Center :=
  ⟨⟨(3, 1), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n32 : Q33.neighborSet q33Center :=
  ⟨⟨(3, 2), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private def n33 : Q33.neighborSet q33Center :=
  ⟨⟨(3, 3), by rw [mem_rectBoard_iff]; omega⟩, by decide⟩

private lemma not_n33_orientation_of_adj_n11_n12 {D : Digraph (Q33.neighborSet q33Center)}
    (hD : D.IsTransitiveOrientationOf N33) (h11_12 : D.Adj n11 n12) : False := by
  have h32_12 : D.Adj n32 n12 :=
    (hD.adj_iff_of_p3 (a := n11) (b := n12) (c := n32)
      (by decide) (by decide) (by decide)).mp h11_12
  have h13_12 : D.Adj n13 n12 :=
    (hD.adj_iff_of_p3 (a := n13) (b := n12) (c := n32)
      (by decide) (by decide) (by decide)).mpr h32_12
  have h23_12 : D.Adj n23 n12 :=
    (hD.adj_iff_of_p3 (a := n11) (b := n12) (c := n23)
      (by decide) (by decide) (by decide)).mp h11_12
  have h21_12 : D.Adj n21 n12 :=
    (hD.adj_iff_of_p3 (a := n13) (b := n12) (c := n21)
      (by decide) (by decide) (by decide)).mp h13_12
  have h23_33 : D.Adj n23 n33 :=
    (hD.adj_iff_of_p3_rev (a := n12) (b := n23) (c := n33)
      (by decide) (by decide) (by decide)).mp h23_12
  have h21_31 : D.Adj n21 n31 :=
    (hD.adj_iff_of_p3_rev (a := n12) (b := n21) (c := n31)
      (by decide) (by decide) (by decide)).mp h21_12
  rcases hD.adj_or_adj_of_adj (by decide : N33.Adj n31 n33) with h31_33 | h33_31
  · have h21_33 : D.Adj n21 n33 := hD.isTransitive.trans h21_31 h31_33
    exact (by decide : ¬ N33.Adj n21 n33) (hD.adj_of_adj h21_33)
  · have h23_31 : D.Adj n23 n31 := hD.isTransitive.trans h23_33 h33_31
    exact (by decide : ¬ N33.Adj n23 n31) (hD.adj_of_adj h23_31)

/-- The open neighbourhood of `(2, 2)` in `Queen_{3,3}` does not admit a transitive orientation,
and hence is not a comparability graph. -/
theorem not_isComparabilityGraph_neighborSet_queenGraph_3_3 :
    ¬ ((queenGraph (rectBoard 3 3)).induce
      ((queenGraph (rectBoard 3 3)).neighborSet
        ⟨(2, 2), by rw [mem_rectBoard_iff]; omega⟩)).IsComparabilityGraph := by
  rw [isComparabilityGraph_iff]
  rintro ⟨D, hD⟩
  rcases hD.adj_or_adj_of_adj (by decide : N33.Adj n11 n12) with h11_12 | h12_11
  · exact not_n33_orientation_of_adj_n11_n12 hD h11_12
  · exact not_n33_orientation_of_adj_n11_n12 hD.reverse h12_11

/-- `Queen_{3,3}` is not word-representable. -/
theorem not_isWordRepresentable_queenGraph_three_three :
    ¬ (queenGraph (rectBoard 3 3)).IsWordRepresentable := by
  intro h
  exact not_isComparabilityGraph_neighborSet_queenGraph_3_3
    (comparability_thm h ⟨(2, 2), by rw [mem_rectBoard_iff]; omega⟩)

/-- For all `m ≥ 3` and `n ≥ 3`, the queen graph `Queen_{m,n}` is not word-representable. -/
theorem not_isWordRepresentable_queenGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ (queenGraph (rectBoard m n)).IsWordRepresentable := by
  intro h
  exact not_isWordRepresentable_queenGraph_three_three
    (h.of_embedding (queenGraphRectBoardEmbedding hm hn))

/-- For all `m ≥ 3` and `n ≥ 3`, the representation number of `Queen_{m,n}` is `∞`. -/
theorem thm_Q33 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (queenGraph (rectBoard m n)).repNumENat = ⊤ :=
  (repNumENat_eq_top_iff _).mpr (not_isWordRepresentable_queenGraph hm hn)

/-! ### Exact representation numbers for small queen graphs -/

/-- For all `n ≥ 1`, `Queen_{1,n}` is a complete graph and therefore has representation
number `1`. -/
theorem repNumENat_queenGraph_one_n {n : ℕ} (_hn : 1 ≤ n) :
    (queenGraph (rectBoard 1 n)).repNumENat = 1 := by
  rw [repNumENat_eq_one_iff]
  refine ⟨inferInstance, ?_⟩
  ext u v
  simp only [queenGraph_adj, queenAdj_def, top_adj, ne_eq]
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  constructor
  · exact fun h heq ↦ h.1 (congrArg Subtype.val heq)
  · intro hne
    refine ⟨fun h ↦ hne (Subtype.ext h), Or.inl ?_⟩
    omega

/-- For all `m ≥ 1`, `Queen_{m,1}` has representation number `1`. -/
theorem repNumENat_queenGraph_m_one {m : ℕ} (hm : 1 ≤ m) :
    (queenGraph (rectBoard m 1)).repNumENat = 1 :=
  (repNumENat_queenGraph_comm m 1).trans (repNumENat_queenGraph_one_n hm)

/-- `Queen_{2,2}` is isomorphic to `K_4` and therefore has representation number `1`. -/
theorem repNumENat_queenGraph_two_two :
    (queenGraph (rectBoard 2 2)).repNumENat = 1 := by
  rw [repNumENat_eq_one_iff]
  refine ⟨inferInstance, ?_⟩
  ext u v
  simp only [queenGraph_adj, queenAdj_def, top_adj, ne_eq]
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  constructor
  · exact fun h heq ↦ h.1 (congrArg Subtype.val heq)
  · intro hne
    refine ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
    omega

private def b23 (r c : ℤ) (hr : 1 ≤ r ∧ r ≤ 2 := by omega) (hc : 1 ≤ c ∧ c ≤ 3 := by omega) :
    rectBoard 2 3 :=
  ⟨(r, c), by rw [mem_rectBoard_iff]; omega⟩

private def word23 : List (rectBoard 2 3) :=
  [b23 1 1, b23 2 3, b23 1 3, b23 2 1, b23 1 2, b23 2 2,
   b23 2 3, b23 1 1, b23 2 1, b23 1 3, b23 1 2, b23 2 2]

/-- `Queen_{2,3}` is `2`-word-representable via the explicit `12`-letter `2`-uniform word
`x_{1,1} x_{2,3} x_{1,3} x_{2,1} x_{1,2} x_{2,2} x_{2,3} x_{1,1} x_{2,1} x_{1,3} x_{1,2} x_{2,2}`.
-/
theorem isKWordRepresentable_two_queenGraph_two_three :
    (queenGraph (rectBoard 2 3)).IsKWordRepresentable 2 :=
  ⟨by decide, word23, by simp only [List.isKUniform_iff_count]; decide,
    by simp only [SimpleGraph.wordRepresents_iff]; decide⟩

/-- The representation number of `Queen_{2,3}` is `2`. -/
theorem repNumENat_queenGraph_two_three :
    (queenGraph (rectBoard 2 3)).repNumENat = 2 :=
  repNumENat_eq_two_of_isKWordRepresentable_two isKWordRepresentable_two_queenGraph_two_three
    (u := b23 1 1) (v := b23 2 3) (by decide) (by decide)

/-- The representation number of `Queen_{3,2}` is `2`. -/
theorem repNumENat_queenGraph_three_two :
    (queenGraph (rectBoard 3 2)).repNumENat = 2 :=
  (repNumENat_queenGraph_comm 3 2).trans repNumENat_queenGraph_two_three

private def b24 (r c : ℤ) (hr : 1 ≤ r ∧ r ≤ 2 := by omega) (hc : 1 ≤ c ∧ c ≤ 4 := by omega) :
    rectBoard 2 4 :=
  ⟨(r, c), by rw [mem_rectBoard_iff]; omega⟩

private def word24 : List (rectBoard 2 4) :=
  [b24 1 1, b24 1 2, b24 2 1, b24 1 3, b24 2 2, b24 1 4, b24 1 1, b24 2 3,
   b24 1 2, b24 2 4, b24 1 3, b24 1 4, b24 2 1, b24 2 2, b24 2 3, b24 2 4]

/-- `Queen_{2,4}` is `2`-word-representable via the explicit `16`-letter `2`-uniform word
`x_{1,1} x_{1,2} x_{2,1} x_{1,3} x_{2,2} x_{1,4} x_{1,1} x_{2,3} x_{1,2} x_{2,4} x_{1,3} x_{1,4}
x_{2,1} x_{2,2} x_{2,3} x_{2,4}`. -/
theorem isKWordRepresentable_two_queenGraph_two_four :
    (queenGraph (rectBoard 2 4)).IsKWordRepresentable 2 :=
  ⟨by decide, word24, by simp only [List.isKUniform_iff_count]; decide,
    by simp only [SimpleGraph.wordRepresents_iff]; decide⟩

/-- The representation number of `Queen_{2,4}` is `2`. -/
theorem repNumENat_queenGraph_two_four :
    (queenGraph (rectBoard 2 4)).repNumENat = 2 :=
  repNumENat_eq_two_of_isKWordRepresentable_two isKWordRepresentable_two_queenGraph_two_four
    (u := b24 1 1) (v := b24 2 3) (by decide) (by decide)

/-- The representation number of `Queen_{4,2}` is `2`. -/
theorem repNumENat_queenGraph_four_two :
    (queenGraph (rectBoard 4 2)).repNumENat = 2 :=
  (repNumENat_queenGraph_comm 4 2).trans repNumENat_queenGraph_two_four

/-! ### `3`-representability and representation number `3` of `Queen_{2,n}` for `n ≥ 5` -/

private lemma length_flatMap_pair {α : Type*} (m : ℕ) (f g : ℕ → α) :
    ((List.range m).flatMap (fun k ↦ [f k, g k])).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
    simp
    omega

private lemma getElem_flatMap_pair {α : Type*} (m : ℕ) (f g : ℕ → α) (idx : ℕ)
    (hidx : idx < 2 * m) :
    ((List.range m).flatMap (fun k ↦ [f k, g k]))[idx]'(by
      rw [length_flatMap_pair]; exact hidx) =
      if idx % 2 = 0 then f (idx / 2) else g (idx / 2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hlen : ((List.range m).flatMap (fun k ↦ [f k, g k])).length = 2 * m :=
      length_flatMap_pair m f g
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : idx < 2 * m
    · rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
      exact ih hlt
    · rw [List.getElem_append_right (by rw [hlen]; omega)]
      simp only [hlen]
      have hdiff : idx - 2 * m = 0 ∨ idx - 2 * m = 1 := by omega
      rcases hdiff with h0 | h1
      · have hmod : idx % 2 = 0 := by omega
        have hdiv : idx / 2 = m := by omega
        simp [h0, hmod, hdiv]
      · have hmod : idx % 2 = 1 := by omega
        have hdiv : idx / 2 = m := by omega
        simp [h1, hmod, hdiv]

private lemma length_flatMap_singleton {α : Type*} (m : ℕ) (f : ℕ → α) :
    ((List.range m).flatMap (fun k ↦ [f k])).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
    simp

private lemma getElem_flatMap_singleton {α : Type*} (m : ℕ) (f : ℕ → α) (idx : ℕ)
    (hidx : idx < m) :
    ((List.range m).flatMap (fun k ↦ [f k]))[idx]'(by
      rw [length_flatMap_singleton]; exact hidx) = f idx := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hlen : ((List.range m).flatMap (fun k ↦ [f k])).length = m :=
      length_flatMap_singleton m f
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : idx < m
    · rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
      exact ih hlt
    · rw [List.getElem_append_right (by rw [hlen]; omega)]
      simp only [hlen]
      have heq : idx = m := by omega
      simp [heq]

/-- Raw `(row, col)` word `Q_n` on `ℕ × ℕ` before projecting onto `rectBoard 2 n`. -/
private def queenWord2nRaw (n : ℕ) : List (ℕ × ℕ) :=
  [(1, 1)] ++
    (List.range (n - 1)).flatMap (fun k ↦ [(1, k + 2), (2, k + 1)]) ++
    [(2, n)] ++
    (List.range n).flatMap (fun k ↦ [(1, k + 1)]) ++
    [(2, 1), (2, 2)] ++
    (List.range (n - 2)).flatMap (fun k ↦ [(1, k + 1), (2, k + 3)]) ++
    [(1, n - 1), (1, n)] ++
    (List.range n).flatMap (fun k ↦ [(2, k + 1)])

private lemma length_queenWord2nRaw {n : ℕ} (hn : 3 ≤ n) :
    (queenWord2nRaw n).length = 6 * n := by
  unfold queenWord2nRaw
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_flatMap_pair, length_flatMap_singleton]
  omega

private lemma queenWord2nRaw_block_lengths (n : ℕ) :
    ((List.range (n - 1)).flatMap (fun k ↦ [(1, k + 2), (2, k + 1)])).length = 2 * (n - 1) ∧
    ((List.range n).flatMap (fun k ↦ [(1, k + 1)])).length = n ∧
    ((List.range (n - 2)).flatMap (fun k ↦ [(1, k + 1), (2, k + 3)])).length = 2 * (n - 2) :=
  ⟨length_flatMap_pair (n - 1) _ _, length_flatMap_singleton n _, length_flatMap_pair (n - 2) _ _⟩

private lemma getElem_queenWord2nRaw_low {n : ℕ} (hn : 3 ≤ n) (idx : ℕ) (hidx : idx < 2 * n) :
    (queenWord2nRaw n)[idx]'(by rw [length_queenWord2nRaw hn]; omega) =
      if idx = 0 then (1, 1)
      else if idx ≤ 2 * n - 2 then
        if (idx - 1) % 2 = 0 then (1, (idx - 1) / 2 + 2) else (2, (idx - 1) / 2 + 1)
      else (2, n) := by
  unfold queenWord2nRaw
  obtain ⟨h2, h4, h6⟩ := queenWord2nRaw_block_lengths n
  by_cases c0 : idx = 0
  · subst c0
    simp
  by_cases c1 : idx ≤ 2 * n - 2
  · simp only [c0, c1, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4]; omega)]
    rw [List.getElem_append_left (by simp [h2]; omega)]
    rw [List.getElem_append_left (by simp [h2]; omega)]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    exact getElem_flatMap_pair (n - 1) (fun k ↦ (1, k + 2)) (fun k ↦ (2, k + 1))
      (idx - 1) (by omega)
  · simp only [c0, c1, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4]; omega)]
    rw [List.getElem_append_left (by simp [h2]; omega)]
    rw [List.getElem_append_right (by simp [h2]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2]
    have hidx0 : idx - (1 + 2 * (n - 1)) = 0 := by omega
    simp [hidx0]

private lemma getElem_queenWord2nRaw_mid {n : ℕ} (hn : 3 ≤ n) (idx : ℕ)
    (hlo : 2 * n ≤ idx) (hhi : idx < 3 * n) :
    (queenWord2nRaw n)[idx]'(by rw [length_queenWord2nRaw hn]; omega) =
      (1, idx - 2 * n + 1) := by
  unfold queenWord2nRaw
  obtain ⟨h2, h4, h6⟩ := queenWord2nRaw_block_lengths n
  rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
  rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
  rw [List.getElem_append_left (by simp [h2, h4]; omega)]
  rw [List.getElem_append_left (by simp [h2, h4]; omega)]
  rw [List.getElem_append_right (by simp [h2]; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, h2]
  have hsub : idx - (1 + 2 * (n - 1) + 1) = idx - 2 * n := by omega
  rw [getElem_flatMap_singleton n (fun k ↦ (1, k + 1)) _ (by omega), hsub]

private lemma getElem_queenWord2nRaw_high {n : ℕ} (hn : 3 ≤ n) (idx : ℕ)
    (hlo : 3 * n ≤ idx) (hhi : idx < 6 * n) :
    (queenWord2nRaw n)[idx]'(by rw [length_queenWord2nRaw hn]; omega) =
      if idx = 3 * n then (2, 1)
      else if idx = 3 * n + 1 then (2, 2)
      else if idx ≤ 5 * n - 3 then
        if (idx - (3 * n + 2)) % 2 = 0 then (1, (idx - (3 * n + 2)) / 2 + 1)
        else (2, (idx - (3 * n + 2)) / 2 + 3)
      else if idx = 5 * n - 2 then (1, n - 1)
      else if idx = 5 * n - 1 then (1, n)
      else (2, idx - 5 * n + 1) := by
  unfold queenWord2nRaw
  obtain ⟨h2, h4, h6⟩ := queenWord2nRaw_block_lengths n
  by_cases c4 : idx = 3 * n
  · simp only [c4, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4]; omega)]
    rw [List.getElem_append_right (by simp [h2, h4]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2, h4]
    have hidx0 : 3 * n - (1 + 2 * (n - 1) + 1 + n) = 0 := by omega
    simp [hidx0]
  by_cases c5 : idx = 3 * n + 1
  · simp only [c5, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4]; omega)]
    rw [List.getElem_append_right (by simp [h2, h4]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2, h4]
    have hidx1 : 3 * n + 1 - (1 + 2 * (n - 1) + 1 + n) = 1 := by omega
    simp [hidx1]
  by_cases c6 : idx ≤ 5 * n - 3
  · simp only [c4, c5, c6, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_right (by simp [h2, h4]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2, h4]
    have hsub : idx - (1 + 2 * (n - 1) + 1 + n + 2) = idx - (3 * n + 2) := by omega
    rw [getElem_flatMap_pair (n - 2) (fun k ↦ (1, k + 1)) (fun k ↦ (2, k + 3))
      _ (by omega), hsub]
  by_cases c7 : idx = 5 * n - 2
  · simp only [c7, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_right (by simp [h2, h4, h6]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2, h4, h6]
    have hidx0 : 5 * n - 2 - (1 + 2 * (n - 1) + 1 + n + 2 + 2 * (n - 2)) = 0 := by omega
    simp only [hidx0, List.getElem_cons_zero,
      show ¬ 5 * n - 2 = 3 * n by omega,
      show ¬ 5 * n - 2 = 3 * n + 1 by omega,
      show ¬ 5 * n - 2 ≤ 5 * n - 3 by omega, ↓reduceIte]
  by_cases c8 : idx = 5 * n - 1
  · simp only [c8, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h2, h4, h6]; omega)]
    rw [List.getElem_append_right (by simp [h2, h4, h6]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2, h4, h6]
    have hidx1 : 5 * n - 1 - (1 + 2 * (n - 1) + 1 + n + 2 + 2 * (n - 2)) = 1 := by omega
    simp only [hidx1, List.getElem_cons_succ, List.getElem_cons_zero,
      show ¬ 5 * n - 1 = 3 * n by omega,
      show ¬ 5 * n - 1 = 3 * n + 1 by omega,
      show ¬ 5 * n - 1 ≤ 5 * n - 3 by omega,
      show ¬ 5 * n - 1 = 5 * n - 2 by omega, ↓reduceIte]
  · simp only [c4, c5, c6, c7, c8, ↓reduceIte]
    rw [List.getElem_append_right (by simp [h2, h4, h6]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, h2, h4, h6]
    have hsub : idx - (1 + 2 * (n - 1) + 1 + n + 2 + 2 * (n - 2) + 2) = idx - 5 * n := by omega
    rw [getElem_flatMap_singleton n (fun k ↦ (2, k + 1)) _ (by omega), hsub]

private def pos1a (i : ℕ) : ℕ :=
  if i = 1 then 0 else 2 * i - 3

private def pos1b (n i : ℕ) : ℕ :=
  2 * n + i - 1

private def pos1c (n i : ℕ) : ℕ :=
  if i ≤ n - 2 then 3 * n + 2 * i else if i = n - 1 then 5 * n - 2 else 5 * n - 1

private def pos2a (n j : ℕ) : ℕ :=
  if j ≤ n - 1 then 2 * j else 2 * n - 1

private def pos2b (n j : ℕ) : ℕ :=
  if j = 1 then 3 * n else if j = 2 then 3 * n + 1 else 3 * n + 2 * j - 3

private def pos2c (n j : ℕ) : ℕ :=
  5 * n + j - 1

private lemma pos1_order {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    pos1a i < pos1b n i ∧ pos1b n i < pos1c n i ∧ pos1c n i < 6 * n := by
  unfold pos1a pos1b pos1c
  split_ifs <;> omega

private lemma pos2_order {n j : ℕ} (hn : 3 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    pos2a n j < pos2b n j ∧ pos2b n j < pos2c n j ∧ pos2c n j < 6 * n := by
  unfold pos2a pos2b pos2c
  split_ifs <;> omega

private lemma queenWord2nRaw_getElem_eq_one_iff {n i idx : ℕ} (hn : 3 ≤ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hidx : idx < 6 * n) :
    (queenWord2nRaw n)[idx]'(by rw [length_queenWord2nRaw hn]; exact hidx) = (1, i) ↔
      idx = pos1a i ∨ idx = pos1b n i ∨ idx = pos1c n i := by
  constructor
  · intro h
    by_cases hA : idx < 2 * n
    · left
      rw [getElem_queenWord2nRaw_low hn idx hA] at h
      unfold pos1a
      split_ifs at h <;> simp only [Prod.mk.injEq, Nat.reduceEqDiff, false_and, true_and] at h <;>
        split_ifs <;> omega
    · by_cases hB : idx < 3 * n
      · right; left
        rw [getElem_queenWord2nRaw_mid hn idx (by omega) hB] at h
        unfold pos1b
        simp only [Prod.mk.injEq, true_and] at h
        omega
      · right; right
        rw [getElem_queenWord2nRaw_high hn idx (by omega) hidx] at h
        unfold pos1c
        split_ifs at h <;> simp only [Prod.mk.injEq, Nat.reduceEqDiff, false_and, true_and] at h <;>
          split_ifs <;> omega
  · rintro (rfl | rfl | rfl)
    · have hlt : pos1a i < 2 * n := by unfold pos1a; split_ifs <;> omega
      rw [getElem_queenWord2nRaw_low hn _ hlt]
      unfold pos1a
      split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega
    · have hlo : 2 * n ≤ pos1b n i := by unfold pos1b; omega
      have hhi : pos1b n i < 3 * n := by unfold pos1b; omega
      rw [getElem_queenWord2nRaw_mid hn _ hlo hhi]
      unfold pos1b
      simp only [Prod.mk.injEq, true_and]
      omega
    · have hlo : 3 * n ≤ pos1c n i := by unfold pos1c; split_ifs <;> omega
      have hhi : pos1c n i < 6 * n := by unfold pos1c; split_ifs <;> omega
      rw [getElem_queenWord2nRaw_high hn _ hlo hhi]
      unfold pos1c
      split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

private lemma queenWord2nRaw_getElem_eq_two_iff {n j idx : ℕ} (hn : 3 ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hidx : idx < 6 * n) :
    (queenWord2nRaw n)[idx]'(by rw [length_queenWord2nRaw hn]; exact hidx) = (2, j) ↔
      idx = pos2a n j ∨ idx = pos2b n j ∨ idx = pos2c n j := by
  constructor
  · intro h
    by_cases hA : idx < 2 * n
    · left
      rw [getElem_queenWord2nRaw_low hn idx hA] at h
      unfold pos2a
      split_ifs at h <;> simp only [Prod.mk.injEq, Nat.reduceEqDiff, false_and, true_and] at h <;>
        split_ifs <;> omega
    · by_cases hM : idx < 3 * n
      · rw [getElem_queenWord2nRaw_mid hn idx (by omega) hM] at h
        simp at h
      · by_cases hB : idx < 5 * n
        · right; left
          rw [getElem_queenWord2nRaw_high hn idx (by omega) hidx] at h
          unfold pos2b
          split_ifs at h <;> simp only [Prod.mk.injEq, Nat.reduceEqDiff, false_and,
            true_and] at h <;>
            split_ifs <;> omega
        · right; right
          rw [getElem_queenWord2nRaw_high hn idx (by omega) hidx] at h
          unfold pos2c
          split_ifs at h <;> simp only [Prod.mk.injEq, Nat.reduceEqDiff, false_and,
            true_and] at h <;>
            omega
  · rintro (rfl | rfl | rfl)
    · have hlt : pos2a n j < 2 * n := by unfold pos2a; split_ifs <;> omega
      rw [getElem_queenWord2nRaw_low hn _ hlt]
      unfold pos2a
      split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega
    · have hlo : 3 * n ≤ pos2b n j := by unfold pos2b; split_ifs <;> omega
      have hhi : pos2b n j < 6 * n := by unfold pos2b; split_ifs <;> omega
      rw [getElem_queenWord2nRaw_high hn _ hlo hhi]
      unfold pos2b
      split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega
    · have hlo : 3 * n ≤ pos2c n j := by unfold pos2c; omega
      have hhi : pos2c n j < 6 * n := by unfold pos2c; omega
      rw [getElem_queenWord2nRaw_high hn _ hlo hhi]
      unfold pos2c
      split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

private lemma queenWord2nRaw_alternatesIn_row1 {n i i' : ℕ} (hn : 3 ≤ n)
    (hi1 : 1 ≤ i) (hi'n : i' ≤ n) (hii' : i < i') :
    (queenWord2nRaw n).AlternatesIn (1, i) (1, i') := by
  have h1 := pos1_order hn hi1 (by omega : i ≤ n)
  have h2 := pos1_order hn (by omega : 1 ≤ i') hi'n
  rw [alternatesIn_iff_three_indices (by simp; omega)
    h1.1 h1.2.1 (by rw [length_queenWord2nRaw hn]; exact h1.2.2)
    (fun idx hidx ↦ queenWord2nRaw_getElem_eq_one_iff hn hi1 (by omega)
      (by rw [length_queenWord2nRaw hn] at hidx; exact hidx))
    h2.1 h2.2.1 (by rw [length_queenWord2nRaw hn]; exact h2.2.2)
    (fun idx hidx ↦ queenWord2nRaw_getElem_eq_one_iff hn (by omega) hi'n
      (by rw [length_queenWord2nRaw hn] at hidx; exact hidx))]
  left
  unfold pos1a pos1b pos1c
  split_ifs <;> omega

private lemma queenWord2nRaw_alternatesIn_row2 {n j j' : ℕ} (hn : 3 ≤ n)
    (hj1 : 1 ≤ j) (hj'n : j' ≤ n) (hjj' : j < j') :
    (queenWord2nRaw n).AlternatesIn (2, j) (2, j') := by
  have h1 := pos2_order hn hj1 (by omega : j ≤ n)
  have h2 := pos2_order hn (by omega : 1 ≤ j') hj'n
  rw [alternatesIn_iff_three_indices (by simp; omega)
    h1.1 h1.2.1 (by rw [length_queenWord2nRaw hn]; exact h1.2.2)
    (fun idx hidx ↦ queenWord2nRaw_getElem_eq_two_iff hn hj1 (by omega)
      (by rw [length_queenWord2nRaw hn] at hidx; exact hidx))
    h2.1 h2.2.1 (by rw [length_queenWord2nRaw hn]; exact h2.2.2)
    (fun idx hidx ↦ queenWord2nRaw_getElem_eq_two_iff hn (by omega) hj'n
      (by rw [length_queenWord2nRaw hn] at hidx; exact hidx))]
  left
  unfold pos2a pos2b pos2c
  split_ifs <;> omega

private lemma queenWord2nRaw_alternatesIn_cross_iff {n i j : ℕ} (hn : 3 ≤ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (queenWord2nRaw n).AlternatesIn (1, i) (2, j) ↔
      (i : ℤ) - (j : ℤ) ≤ 1 ∧ (j : ℤ) - (i : ℤ) ≤ 1 := by
  have h1 := pos1_order hn hi1 hin
  have h2 := pos2_order hn hj1 hjn
  rw [alternatesIn_iff_three_indices (by simp)
    h1.1 h1.2.1 (by rw [length_queenWord2nRaw hn]; exact h1.2.2)
    (fun idx hidx ↦ queenWord2nRaw_getElem_eq_one_iff hn hi1 hin
      (by rw [length_queenWord2nRaw hn] at hidx; exact hidx))
    h2.1 h2.2.1 (by rw [length_queenWord2nRaw hn]; exact h2.2.2)
    (fun idx hidx ↦ queenWord2nRaw_getElem_eq_two_iff hn hj1 hjn
      (by rw [length_queenWord2nRaw hn] at hidx; exact hidx))]
  unfold pos1a pos1b pos1c pos2a pos2b pos2c
  split_ifs <;> omega

private def rawToBoard2n (n : ℕ) (hn : 1 ≤ n) (p : ℕ × ℕ) : rectBoard 2 n :=
  if hp : 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ n then
    ⟨((p.1 : ℤ), (p.2 : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
  else
    ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩

private lemma rawToBoard2n_valid {n : ℕ} (hn : 1 ≤ n) {r c : ℕ}
    (hr : 1 ≤ r ∧ r ≤ 2) (hc : 1 ≤ c ∧ c ≤ n) :
    rawToBoard2n n hn (r, c) = ⟨((r : ℤ), (c : ℤ)), by rw [mem_rectBoard_iff]; omega⟩ := by
  unfold rawToBoard2n
  split_ifs with h
  · rfl
  · exact absurd ⟨hr.1, hr.2, hc.1, hc.2⟩ h

private def queenWord2n (n : ℕ) (hn : 3 ≤ n) : List (rectBoard 2 n) :=
  (queenWord2nRaw n).map (rawToBoard2n n (by omega))

private lemma length_queenWord2n {n : ℕ} (hn : 3 ≤ n) :
    (queenWord2n n hn).length = 6 * n := by
  unfold queenWord2n
  rw [List.length_map, length_queenWord2nRaw hn]

private def threeFinEmb {L : ℕ} (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < L) :
    Fin 3 ↪ Fin L where
  toFun k :=
    match k with
    | ⟨0, _⟩ => ⟨a, by omega⟩
    | ⟨1, _⟩ => ⟨b, by omega⟩
    | ⟨2, _⟩ => ⟨c, hc⟩
  inj' := fun k₁ k₂ hk ↦ by
    rcases k₁ with ⟨_ | _ | _ | k₁, hk₁⟩ <;> rcases k₂ with ⟨_ | _ | _ | k₂, hk₂⟩ <;>
      simp only [Fin.mk.injEq] at hk ⊢ <;> omega

private lemma mem_range_threeFinEmb {L : ℕ} (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < L)
    (idx : Fin L) :
    idx ∈ Set.range (threeFinEmb a b c hab hbc hc) ↔ idx.1 = a ∨ idx.1 = b ∨ idx.1 = c := by
  simp only [Set.mem_range, threeFinEmb]
  constructor
  · rintro ⟨⟨_ | _ | _ | k, hk⟩, h⟩
    · left; exact (congrArg Fin.val h).symm
    · right; left; exact (congrArg Fin.val h).symm
    · right; right; exact (congrArg Fin.val h).symm
    · omega
  · rintro (h | h | h)
    · exact ⟨⟨0, by decide⟩, Fin.ext h.symm⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext h.symm⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext h.symm⟩

private lemma queenWord2n_isKUniform {n : ℕ} (hn : 3 ≤ n) :
    (queenWord2n n hn).IsKUniform 3 := by
  intro v
  have hv := mem_rectBoard_iff.mp v.2
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, v.1.1 = r := ⟨v.1.1.toNat, by omega⟩
  obtain ⟨c, hc_eq⟩ : ∃ c : ℕ, v.1.2 = c := ⟨v.1.2.toNat, by omega⟩
  have hr : 1 ≤ r ∧ r ≤ 2 := by omega
  have hc : 1 ≤ c ∧ c ≤ n := by omega
  have hv_eq : rawToBoard2n n (by omega) (r, c) = v := by
    rw [rawToBoard2n_valid (by omega) hr hc]
    ext <;> simp [hr_eq, hc_eq]
  have h_get_iff : ∀ (idx : ℕ) (hidx : idx < 6 * n),
      (queenWord2n n hn)[idx]'(by rw [length_queenWord2n hn]; exact hidx) = v ↔
        (queenWord2nRaw n)[idx]'(by rw [length_queenWord2nRaw hn]; exact hidx) = (r, c) := by
    intro idx hidx
    unfold queenWord2n
    rw [List.getElem_map]
    have hidx' : idx < (queenWord2nRaw n).length := by rw [length_queenWord2nRaw hn]; exact hidx
    have hp : 1 ≤ ((queenWord2nRaw n)[idx]'hidx').1 ∧ ((queenWord2nRaw n)[idx]'hidx').1 ≤ 2 ∧
        1 ≤ ((queenWord2nRaw n)[idx]'hidx').2 ∧ ((queenWord2nRaw n)[idx]'hidx').2 ≤ n := by
      by_cases hA : idx < 2 * n
      · rw [getElem_queenWord2nRaw_low hn idx hA]; split_ifs <;> omega
      · by_cases hB : idx < 3 * n
        · rw [getElem_queenWord2nRaw_mid hn idx (by omega) hB]; omega
        · rw [getElem_queenWord2nRaw_high hn idx (by omega) hidx]; split_ifs <;> omega
    rw [← hv_eq,
      rawToBoard2n_valid (by omega) ⟨hp.1, hp.2.1⟩ ⟨hp.2.2.1, hp.2.2.2⟩,
      rawToBoard2n_valid (by omega) hr hc]
    simp only [Subtype.mk.injEq, Nat.cast_inj, Prod.ext_iff]
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr1 | hr2
  · have hord := pos1_order hn hc.1 hc.2
    refine ⟨threeFinEmb (pos1a c) (pos1b n c) (pos1c n c) hord.1 hord.2.1
      (by rw [length_queenWord2n hn]; exact hord.2.2), fun idx ↦ ?_⟩
    have hidx : idx.1 < 6 * n := length_queenWord2n hn ▸ idx.2
    change (queenWord2n n hn)[idx.1]'idx.2 = v ↔ _
    rw [h_get_iff idx.1 hidx, hr1, queenWord2nRaw_getElem_eq_one_iff hn hc.1 hc.2 hidx,
      mem_range_threeFinEmb]
  · have hord := pos2_order hn hc.1 hc.2
    refine ⟨threeFinEmb (pos2a n c) (pos2b n c) (pos2c n c) hord.1 hord.2.1
      (by rw [length_queenWord2n hn]; exact hord.2.2), fun idx ↦ ?_⟩
    have hidx : idx.1 < 6 * n := length_queenWord2n hn ▸ idx.2
    change (queenWord2n n hn)[idx.1]'idx.2 = v ↔ _
    rw [h_get_iff idx.1 hidx, hr2, queenWord2nRaw_getElem_eq_two_iff hn hc.1 hc.2 hidx,
      mem_range_threeFinEmb]

private lemma mem_queenWord2nRaw_bounds {n : ℕ} (hn : 3 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ queenWord2nRaw n) :
    1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  have hlen : idx < 6 * n := by rw [length_queenWord2nRaw hn] at hidx; exact hidx
  by_cases hA : idx < 2 * n
  · rw [getElem_queenWord2nRaw_low hn idx hA]; split_ifs <;> omega
  · by_cases hB : idx < 3 * n
    · rw [getElem_queenWord2nRaw_mid hn idx (by omega) hB]; omega
    · rw [getElem_queenWord2nRaw_high hn idx (by omega) hlen]; split_ifs <;> omega

private lemma queenWord2n_wordRepresents {n : ℕ} (hn : 3 ≤ n) :
    (queenGraph (rectBoard 2 n)).WordRepresents (queenWord2n n hn) := by
  have hunif := queenWord2n_isKUniform hn
  refine ⟨fun v ↦ hunif.mem (by omega) v, ?_⟩
  intro u v huv
  have huv' : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  obtain ⟨r₁, hr₁_eq⟩ : ∃ r₁ : ℕ, u.1.1 = r₁ := ⟨u.1.1.toNat, by omega⟩
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁ : ℕ, u.1.2 = c₁ := ⟨u.1.2.toNat, by omega⟩
  obtain ⟨r₂, hr₂_eq⟩ : ∃ r₂ : ℕ, v.1.1 = r₂ := ⟨v.1.1.toNat, by omega⟩
  obtain ⟨c₂, hc₂_eq⟩ : ∃ c₂ : ℕ, v.1.2 = c₂ := ⟨v.1.2.toNat, by omega⟩
  have hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 2 := by omega
  have hc₁ : 1 ≤ c₁ ∧ c₁ ≤ n := by omega
  have hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 2 := by omega
  have hc₂ : 1 ≤ c₂ ∧ c₂ ≤ n := by omega
  have hu_eq : rawToBoard2n n (by omega) (r₁, c₁) = u := by
    rw [rawToBoard2n_valid (by omega) hr₁ hc₁]
    ext <;> simp [hr₁_eq, hc₁_eq]
  have hv_eq : rawToBoard2n n (by omega) (r₂, c₂) = v := by
    rw [rawToBoard2n_valid (by omega) hr₂ hc₂]
    ext <;> simp [hr₂_eq, hc₂_eq]
  have hrc_ne : (r₁, c₁) ≠ (r₂, c₂) := fun h ↦ huv (by rw [← hu_eq, ← hv_eq, h])
  have halt_iff : (queenWord2n n hn).AlternatesIn u v ↔
      (queenWord2nRaw n).AlternatesIn (r₁, c₁) (r₂, c₂) := by
    unfold queenWord2n
    rw [← hu_eq, ← hv_eq, List.alternatesIn_iff_filter, List.alternatesIn_iff_filter]
    have hfilt : ((queenWord2nRaw n).map (rawToBoard2n n (by omega))).filter
        (fun x ↦ decide (x = rawToBoard2n n (by omega) (r₁, c₁) ∨
          x = rawToBoard2n n (by omega) (r₂, c₂))) =
        ((queenWord2nRaw n).filter (fun p ↦ decide (p = (r₁, c₁) ∨ p = (r₂, c₂)))).map
          (rawToBoard2n n (by omega)) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro p hp
      have hpb := mem_queenWord2nRaw_bounds hn hp
      simp only [Function.comp_apply,
        rawToBoard2n_valid (by omega) ⟨hpb.1, hpb.2.1⟩ ⟨hpb.2.2.1, hpb.2.2.2⟩,
        rawToBoard2n_valid (by omega) hr₁ hc₁,
        rawToBoard2n_valid (by omega) hr₂ hc₂, Subtype.mk.injEq,
        Nat.cast_inj, Prod.ext_iff]
    rw [hfilt, List.length_map, List.isChain_map,
      List.isChain_iff_getElem, List.isChain_iff_getElem]
    refine and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
    let L := (queenWord2nRaw n).filter (fun p ↦ decide (p = (r₁, c₁) ∨ p = (r₂, c₂)))
    have hk' : k < L.length := Nat.lt_of_succ_lt hk
    change ¬ rawToBoard2n n (by omega) L[k] = rawToBoard2n n (by omega) L[k + 1] ↔
      ¬ L[k] = L[k + 1]
    have ha : L[k] = (r₁, c₁) ∨ L[k] = (r₂, c₂) := by
      have hmem := (List.mem_filter.mp (List.getElem_mem hk')).2
      simp only [decide_eq_true_eq] at hmem
      exact hmem
    have hb : L[k + 1] = (r₁, c₁) ∨ L[k + 1] = (r₂, c₂) := by
      have hmem := (List.mem_filter.mp (List.getElem_mem hk)).2
      simp only [decide_eq_true_eq] at hmem
      exact hmem
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rw [ha, hb] <;>
      simp only [hu_eq, hv_eq, huv, huv.symm, hrc_ne, hrc_ne.symm]
  have hu1 : u.1 = ((r₁ : ℤ), (c₁ : ℤ)) := Prod.ext hr₁_eq hc₁_eq
  have hv1 : v.1 = ((r₂ : ℤ), (c₂ : ℤ)) := Prod.ext hr₂_eq hc₂_eq
  rw [halt_iff, queenGraph_adj, queenAdj_iff_abs, hu1, hv1]
  have hr₁_cases : r₁ = 1 ∨ r₁ = 2 := by omega
  have hr₂_cases : r₂ = 1 ∨ r₂ = 2 := by omega
  rcases hr₁_cases with hr1 | hr1 <;> rcases hr₂_cases with hr2 | hr2
  · simp only [hr1, hr2] at hrc_ne ⊢
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hrc_ne (by simp [h])
    constructor
    · intro _
      rcases lt_or_gt_of_ne hc_ne with hlt | hgt
      · exact queenWord2nRaw_alternatesIn_row1 hn hc₁.1 hc₂.2 hlt
      · exact (queenWord2nRaw_alternatesIn_row1 hn hc₂.1 hc₁.2 hgt).symm
    · intro _
      refine ⟨fun h ↦ hc_ne (Nat.cast_inj.mp (Prod.mk.inj h).2), Or.inl trivial⟩
  · simp only [hr1, hr2, Nat.cast_one, Nat.cast_ofNat, ne_eq, Prod.mk.injEq]
    rw [queenWord2nRaw_alternatesIn_cross_iff hn hc₁.1 hc₁.2 hc₂.1 hc₂.2,
      show |(1 : ℤ) - 2| = 1 by decide, eq_comm (a := (1 : ℤ)) (b := |(c₁ : ℤ) - (c₂ : ℤ)|),
      abs_eq (by omega : (0 : ℤ) ≤ 1)]
    constructor
    · rintro ⟨_, h | h | h | h⟩ <;> omega
    · intro h
      refine ⟨by omega, ?_⟩
      by_cases heq : (c₁ : ℤ) = (c₂ : ℤ)
      · exact Or.inr (Or.inl heq)
      · by_cases h1 : (c₁ : ℤ) - (c₂ : ℤ) = 1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
  · simp only [hr1, hr2, Nat.cast_one, Nat.cast_ofNat, ne_eq, Prod.mk.injEq]
    have hsymm : (queenWord2nRaw n).AlternatesIn (2, c₁) (1, c₂) ↔
        (queenWord2nRaw n).AlternatesIn (1, c₂) (2, c₁) := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [hsymm, queenWord2nRaw_alternatesIn_cross_iff hn hc₂.1 hc₂.2 hc₁.1 hc₁.2,
      show |(2 : ℤ) - 1| = 1 by decide, eq_comm (a := (1 : ℤ)) (b := |(c₁ : ℤ) - (c₂ : ℤ)|),
      abs_eq (by omega : (0 : ℤ) ≤ 1)]
    constructor
    · rintro ⟨_, h | h | h | h⟩ <;> omega
    · intro h
      refine ⟨by omega, ?_⟩
      by_cases heq : (c₁ : ℤ) = (c₂ : ℤ)
      · exact Or.inr (Or.inl heq)
      · by_cases h1 : (c₁ : ℤ) - (c₂ : ℤ) = 1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
  · simp only [hr1, hr2] at hrc_ne ⊢
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hrc_ne (by simp [h])
    constructor
    · intro _
      rcases lt_or_gt_of_ne hc_ne with hlt | hgt
      · exact queenWord2nRaw_alternatesIn_row2 hn hc₁.1 hc₂.2 hlt
      · exact (queenWord2nRaw_alternatesIn_row2 hn hc₂.1 hc₁.2 hgt).symm
    · intro _
      refine ⟨fun h ↦ hc_ne (Nat.cast_inj.mp (Prod.mk.inj h).2), Or.inl trivial⟩

/-- For all `n ≥ 5`, the queen graph `Queen_{2,n}` is `3`-word-representable. -/
theorem queen_2n_isKWordRepresentable_three {n : ℕ} (hn : 5 ≤ n) :
    (queenGraph (rectBoard 2 n)).IsKWordRepresentable 3 :=
  ⟨by decide, queenWord2n n (by omega), queenWord2n_isKUniform (by omega),
    queenWord2n_wordRepresents (by omega)⟩

/-- Induced subgraph embedding of the triangular prism `K_2 □ K_3` into columns `1, 3, 5` of
`Queen_{2,n}` for `n ≥ 5`. -/
private def triangularPrismEmbeddingQueenTwoN {n : ℕ} (hn : 5 ≤ n) :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) ↪g queenGraph (rectBoard 2 n) where
  toFun p := ⟨((p.1 : ℤ) + 1, 2 * (p.2 : ℤ) + 1), by rw [mem_rectBoard_iff]; omega⟩
  inj' p q h := by
    have h1 := congrArg (fun z : rectBoard 2 n ↦ z.1.1) h
    have h2 := congrArg (fun z : rectBoard 2 n ↦ z.1.2) h
    simp only at h1 h2
    ext <;> omega
  map_rel_iff' {p q} := by
    change queenAdj ((p.1 : ℤ) + 1, 2 * (p.2 : ℤ) + 1) ((q.1 : ℤ) + 1, 2 * (q.2 : ℤ) + 1) ↔
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).Adj p q
    simp only [boxProd_adj, top_adj, ne_eq, queenAdj_def, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hr | hc | hd1 | hd2⟩
      · right
        refine ⟨fun hc ↦ hne ⟨by omega, by omega⟩, Fin.ext (by omega)⟩
      · left
        refine ⟨fun hr ↦ hne ⟨by omega, by omega⟩, Fin.ext (by omega)⟩
      · exfalso
        exact hne ⟨by omega, by omega⟩
      · exfalso
        exact hne ⟨by omega, by omega⟩
    · rintro (⟨hr, hc⟩ | ⟨hc, hr⟩)
      · refine ⟨fun h ↦ hr (Fin.ext (by omega)), Or.inr (Or.inl ?_)⟩
        omega
      · refine ⟨fun h ↦ hc (Fin.ext (by omega)), Or.inl ?_⟩
        omega

/-- For all `n ≥ 5`, `Queen_{2,n}` contains an induced triangular prism in columns `1, 3, 5` and
is therefore not `2`-word-representable. -/
theorem not_isKWordRepresentable_two_queenGraph_two_n {n : ℕ} (hn : 5 ≤ n) :
    ¬ (queenGraph (rectBoard 2 n)).IsKWordRepresentable 2 := by
  intro h2
  exact not_isKWordRepresentable_two_triangularPrism
    (h2.of_embedding (triangularPrismEmbeddingQueenTwoN hn))

/-- For all `n ≥ 5`, the representation number of `Queen_{2,n}` is `3`. -/
theorem repNumENat_queenGraph_two_n {n : ℕ} (hn : 5 ≤ n) :
    (queenGraph (rectBoard 2 n)).repNumENat = 3 :=
  repNumENat_eq_three (queen_2n_isKWordRepresentable_three hn)
    (not_isKWordRepresentable_two_queenGraph_two_n hn)

/-- For all `n ≥ 5`, the representation number of `Queen_{n,2}` is `3`. -/
theorem repNumENat_queenGraph_n_two {n : ℕ} (hn : 5 ≤ n) :
    (queenGraph (rectBoard n 2)).repNumENat = 3 :=
  (repNumENat_queenGraph_comm n 2).trans (repNumENat_queenGraph_two_n hn)

end Papers.arxiv_2609_22311
