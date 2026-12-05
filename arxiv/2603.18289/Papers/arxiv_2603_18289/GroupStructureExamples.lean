module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18289.Defs
public import Papers.arxiv_2603_18289.PartitionsAndProperties
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Strict Gridlock vs. Group Structure Examples (`G₇` and `G₉`)

This module formalizes Section 4 and Appendix A of `arXiv:2603.18289v1`, constructing the two
25-vertex graphs `G7Graph` and `G9Graph` (each built from five 5-cliques with four edges
between every pair of cliques), proving that every 5-clique is monochromatic in any
locally-optimal coloring, computing their strict-gridlock polynomials
$X^5 - 5 X^4 + 10 X^3 - 10 X^2 + 4 X$ and $X^5 - 5 X^2 + 4 X$, and comparing their SG counts.

## Main declarations

* `Papers.arxiv_2603_18289.CliqueVertex`, `Papers.arxiv_2603_18289.G7Graph`,
  `Papers.arxiv_2603_18289.G9Graph`: the two 25-vertex group-structure graphs (`fig:G7`,
  `fig:G9`).
* `Papers.arxiv_2603_18289.G7Graph_clique_monochromatic`,
  `Papers.arxiv_2603_18289.G9Graph_clique_monochromatic`: clique monochromaticity
  (`thm:consistent_color`).
* `Papers.arxiv_2603_18289.sgSet_G7Graph_equiv_cycleColoring`,
  `Papers.arxiv_2603_18289.card_cycleGraph5_coloring`,
  `Papers.arxiv_2603_18289.sgCount_G7Graph`,
  `Papers.arxiv_2603_18289.sgPoly_G7Graph`: strict-gridlock count and polynomial of `G7Graph`.
* `Papers.arxiv_2603_18289.loCount_G9Graph`, `Papers.arxiv_2603_18289.sgCount_G9Graph`,
  `Papers.arxiv_2603_18289.sgPoly_G9Graph`: locally-optimal and strict-gridlock counts and
  polynomial of `G9Graph`.
* `Papers.arxiv_2603_18289.sgCount_G7Graph_le_G9Graph`,
  `Papers.arxiv_2603_18289.sgCount_G7Graph_lt_G9Graph`,
  `Papers.arxiv_2603_18289.sgCount_G7Graph_two`,
  `Papers.arxiv_2603_18289.sgCount_G9Graph_two`: comparison and `k = 2` counts.

## Source correspondence

Corresponds to Section 4 (`main.tex:506-532`) and Appendix A (`main.tex:561-615`) of
`arXiv:2603.18289v1`, matching figures `graphG7.png`, `graphG9.png`, `G9_colors_adjacent.png`,
and `G9_colors_not_adjacent_2.png`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open SimpleGraph Finset Polynomial

public section

section GraphDefinitions

/-- Canonical 25-vertex type: 5 cliques indexed by `Fin 5`, each having 4 interior vertices
`Sum.inl j` (`j : Fin 4`) and 1 exterior vertex `Sum.inr ()`. -/
abbrev CliqueVertex : Type := Fin 5 × (Fin 4 ⊕ Unit)

/-- The 25-vertex graph from Figure 6(a) (`fig:G7`): five 5-cliques in which the interior
vertices split into twin pairs `{0, 1}` and `{2, 3}`, with `{0, 1}` of clique `k` forming a
$K_{2,2}$ with `{2, 3}` of cliques `k + 1` and `k + 2`. -/
def G7Graph : SimpleGraph CliqueVertex where
  Adj v w :=
    (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
    (v.1 ≠ w.1 ∧ ∃ j₁ j₂ : Fin 4, v.2 = Sum.inl j₁ ∧ w.2 = Sum.inl j₂ ∧
      (((w.1 = v.1 + 1 ∨ w.1 = v.1 + 2) ∧ j₁.val < 2 ∧ 2 ≤ j₂.val) ∨
       ((v.1 = w.1 + 1 ∨ v.1 = w.1 + 2) ∧ j₂.val < 2 ∧ 2 ≤ j₁.val)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hk, hp⟩ | ⟨hk, j₁, j₂, h1, h2, hb⟩
    · exact Or.inl ⟨hk.symm, hp.symm⟩
    · exact Or.inr ⟨hk.symm, j₂, j₁, h2, h1, hb.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hp⟩ | ⟨hk, _⟩
    · exact hp rfl
    · exact hk rfl⟩

/-- Definitional expansion of `G7Graph.Adj`. -/
lemma G7Graph_def :
    G7Graph.Adj = fun v w ↦
      (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
      (v.1 ≠ w.1 ∧ ∃ j₁ j₂ : Fin 4, v.2 = Sum.inl j₁ ∧ w.2 = Sum.inl j₂ ∧
        (((w.1 = v.1 + 1 ∨ w.1 = v.1 + 2) ∧ j₁.val < 2 ∧ 2 ≤ j₂.val) ∨
         ((v.1 = w.1 + 1 ∨ v.1 = w.1 + 2) ∧ j₂.val < 2 ∧ 2 ≤ j₁.val))) := by
  unfold G7Graph; rfl

/-- Adjacency characterization for `G7Graph`. -/
@[simp]
lemma G7Graph_adj (v w : CliqueVertex) :
    G7Graph.Adj v w ↔
      (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
      (v.1 ≠ w.1 ∧ ∃ j₁ j₂ : Fin 4, v.2 = Sum.inl j₁ ∧ w.2 = Sum.inl j₂ ∧
        (((w.1 = v.1 + 1 ∨ w.1 = v.1 + 2) ∧ j₁.val < 2 ∧ 2 ≤ j₂.val) ∨
         ((v.1 = w.1 + 1 ∨ v.1 = w.1 + 2) ∧ j₂.val < 2 ∧ 2 ≤ j₁.val))) := by
  rw [G7Graph_def]

instance instDecidableRelG7GraphAdj : DecidableRel G7Graph.Adj :=
  fun v w ↦ decidable_of_iff _ (G7Graph_adj v w).symm

/-- The 25-vertex graph from Figure 6(b) (`fig:G9`): five 5-cliques in which each interior
vertex `(k, Sum.inl j)` connects to `(k + 1, Sum.inl (j + 1))`, `(k + 2, Sum.inl (j + 1))`,
`(k - 1, Sum.inl (j - 1))`, and `(k - 2, Sum.inl (j - 1))`. -/
def G9Graph : SimpleGraph CliqueVertex where
  Adj v w :=
    (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
    (v.1 ≠ w.1 ∧ ∃ j₁ j₂ : Fin 4, v.2 = Sum.inl j₁ ∧ w.2 = Sum.inl j₂ ∧
      (((w.1 = v.1 + 1 ∨ w.1 = v.1 + 2) ∧ j₂ = j₁ + 1) ∨
       ((v.1 = w.1 + 1 ∨ v.1 = w.1 + 2) ∧ j₁ = j₂ + 1)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hk, hp⟩ | ⟨hk, j₁, j₂, h1, h2, hb⟩
    · exact Or.inl ⟨hk.symm, hp.symm⟩
    · exact Or.inr ⟨hk.symm, j₂, j₁, h2, h1, hb.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, hp⟩ | ⟨hk, _⟩
    · exact hp rfl
    · exact hk rfl⟩

/-- Definitional expansion of `G9Graph.Adj`. -/
lemma G9Graph_def :
    G9Graph.Adj = fun v w ↦
      (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
      (v.1 ≠ w.1 ∧ ∃ j₁ j₂ : Fin 4, v.2 = Sum.inl j₁ ∧ w.2 = Sum.inl j₂ ∧
        (((w.1 = v.1 + 1 ∨ w.1 = v.1 + 2) ∧ j₂ = j₁ + 1) ∨
         ((v.1 = w.1 + 1 ∨ v.1 = w.1 + 2) ∧ j₁ = j₂ + 1))) := by
  unfold G9Graph; rfl

/-- Adjacency characterization for `G9Graph`. -/
@[simp]
lemma G9Graph_adj (v w : CliqueVertex) :
    G9Graph.Adj v w ↔
      (v.1 = w.1 ∧ v.2 ≠ w.2) ∨
      (v.1 ≠ w.1 ∧ ∃ j₁ j₂ : Fin 4, v.2 = Sum.inl j₁ ∧ w.2 = Sum.inl j₂ ∧
        (((w.1 = v.1 + 1 ∨ w.1 = v.1 + 2) ∧ j₂ = j₁ + 1) ∨
         ((v.1 = w.1 + 1 ∨ v.1 = w.1 + 2) ∧ j₁ = j₂ + 1))) := by
  rw [G9Graph_def]

instance instDecidableRelG9GraphAdj : DecidableRel G9Graph.Adj :=
  fun v w ↦ decidable_of_iff _ (G9Graph_adj v w).symm

private lemma degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [mem_neighborFinset]

/-- Exterior vertices in `G7Graph` have degree `4`. -/
lemma G7Graph_degree_inr (k : Fin 5) : G7Graph.degree (k, Sum.inr ()) = 4 := by
  rw [degree_eq_card_filter]; revert k; decide

/-- Interior vertices in `G7Graph` have degree `8`. -/
lemma G7Graph_degree_inl (k : Fin 5) (j : Fin 4) : G7Graph.degree (k, Sum.inl j) = 8 := by
  rw [degree_eq_card_filter]; revert k j; decide

/-- Exterior vertices in `G9Graph` have degree `4`. -/
lemma G9Graph_degree_inr (k : Fin 5) : G9Graph.degree (k, Sum.inr ()) = 4 := by
  rw [degree_eq_card_filter]; revert k; decide

/-- Interior vertices in `G9Graph` have degree `8`. -/
lemma G9Graph_degree_inl (k : Fin 5) (j : Fin 4) : G9Graph.degree (k, Sum.inl j) = 8 := by
  rw [degree_eq_card_filter]; revert k j; decide

/-- Every two distinct cliques in `G7Graph` have exactly `4` edges between them. -/
lemma G7Graph_between_clique_card {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    (Finset.univ.filter fun p : (Fin 4 ⊕ Unit) × (Fin 4 ⊕ Unit) ↦
      G7Graph.Adj (k₁, p.1) (k₂, p.2)).card = 4 := by
  revert k₁ k₂ hne; decide

/-- Every two distinct cliques in `G9Graph` have exactly `4` edges between them. -/
lemma G9Graph_between_clique_card {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    (Finset.univ.filter fun p : (Fin 4 ⊕ Unit) × (Fin 4 ⊕ Unit) ↦
      G9Graph.Adj (k₁, p.1) (k₂, p.2)).card = 4 := by
  revert k₁ k₂ hne; decide

/-- Each group `k : Fin 5` induces a 5-clique in `G7Graph`. -/
lemma G7Graph_isNClique (k : Fin 5) :
    G7Graph.IsNClique 5 (Finset.univ.filter fun v : CliqueVertex ↦ v.1 = k) := by
  refine ⟨fun v hv w hw hvw ↦ ?_, by revert k; decide⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
  rw [G7Graph_adj]
  exact Or.inl ⟨hv.trans hw.symm, fun h2 ↦ hvw (Prod.ext (hv.trans hw.symm) h2)⟩

/-- Each group `k : Fin 5` induces a 5-clique in `G9Graph`. -/
lemma G9Graph_isNClique (k : Fin 5) :
    G9Graph.IsNClique 5 (Finset.univ.filter fun v : CliqueVertex ↦ v.1 = k) := by
  refine ⟨fun v hv w hw hvw ↦ ?_, by revert k; decide⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
  rw [G9Graph_adj]
  exact Or.inl ⟨hv.trans hw.symm, fun h2 ↦ hvw (Prod.ext (hv.trans hw.symm) h2)⟩

/-- In `G7Graph`, `(k, Sum.inl 0)` and `(k, Sum.inl 1)` are twin vertices. -/
lemma G7Graph_twins_zero_one (k : Fin 5) :
    (G7Graph.neighborFinset (k, Sum.inl 0)).erase (k, Sum.inl 1) =
      (G7Graph.neighborFinset (k, Sum.inl 1)).erase (k, Sum.inl 0) := by
  ext w; simp only [mem_erase, mem_neighborFinset]; revert k w; decide

/-- In `G7Graph`, `(k, Sum.inl 2)` and `(k, Sum.inl 3)` are twin vertices. -/
lemma G7Graph_twins_two_three (k : Fin 5) :
    (G7Graph.neighborFinset (k, Sum.inl 2)).erase (k, Sum.inl 3) =
      (G7Graph.neighborFinset (k, Sum.inl 3)).erase (k, Sum.inl 2) := by
  ext w; simp only [mem_erase, mem_neighborFinset]; revert k w; decide

/-- In `G9Graph`, each interior vertex has a unique neighbor in every other clique. -/
lemma G9Graph_between_clique_unique {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) (j₁ : Fin 4) :
    ∃! j₂ : Fin 4, G9Graph.Adj (k₁, Sum.inl j₁) (k₂, Sum.inl j₂) := by
  dsimp [ExistsUnique]; revert k₁ k₂ hne j₁; decide

end GraphDefinitions

section CliqueMonochromatic

private lemma colorCount_ext_eq {G : SimpleGraph CliqueVertex} [DecidableRel G.Adj]
    (hG : ∀ k : Fin 5, ∀ w : CliqueVertex,
      G.Adj (k, Sum.inr ()) w ↔ w.1 = k ∧ w.2 ≠ Sum.inr ())
    {α : Type*} [DecidableEq α] (c : CliqueVertex → α) (k : Fin 5) (γ : α) :
    colorCount G c (k, Sum.inr ()) γ =
      (Finset.univ.filter fun j : Fin 4 ↦ c (k, Sum.inl j) = γ).card := by
  rw [colorCount_eq_card_univ_filter]; symm
  refine Finset.card_bij (fun j _ ↦ ((k, Sum.inl j) : CliqueVertex)) ?_ ?_ ?_
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨(hG k _).mpr ⟨rfl, Sum.inl_ne_inr⟩, hj⟩
  · intro j₁ _ j₂ _ h; exact Sum.inl.inj (congrArg Prod.snd h)
  · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
    have hadj := (hG k w).mp hw.1
    rcases w with ⟨k', j | ⟨⟩⟩
    · refine ⟨j, by simpa using hadj.1 ▸ hw.2, Prod.ext hadj.1.symm rfl⟩
    · exact absurd rfl hadj.2

private lemma G7Graph_adj_inr (k : Fin 5) (w : CliqueVertex) :
    G7Graph.Adj (k, Sum.inr ()) w ↔ w.1 = k ∧ w.2 ≠ Sum.inr () := by
  simp only [G7Graph_adj, reduceCtorEq, false_and, exists_false, and_false, or_false]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

private lemma G9Graph_adj_inr (k : Fin 5) (w : CliqueVertex) :
    G9Graph.Adj (k, Sum.inr ()) w ↔ w.1 = k ∧ w.2 ≠ Sum.inr () := by
  simp only [G9Graph_adj, reduceCtorEq, false_and, exists_false, and_false, or_false]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

private lemma ext_not_two_two {G : SimpleGraph CliqueVertex} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : CliqueVertex → α} (hc : IsLocallyOptimal G c)
    {k : Fin 5} (hdeg : G.degree (k, Sum.inr ()) = 4) {γ₁ γ₂ : α} (hne : γ₁ ≠ γ₂)
    (h1 : 2 ≤ colorCount G c (k, Sum.inr ()) γ₁)
    (h2 : 2 ≤ colorCount G c (k, Sum.inr ()) γ₂) : False := by
  have hlo := ((isLocallyOptimal_iff G c).mp hc (k, Sum.inr ())).2
  by_cases hc1 : c (k, Sum.inr ()) = γ₁
  · have hne2 : γ₂ ≠ c (k, Sum.inr ()) := fun h ↦ hne (hc1.symm.trans h.symm)
    have hlt := hlo γ₂ hne2
    have hsum := colorCount_add_colorCount_ne_le_degree G c (k, Sum.inr ()) hne2
    rw [hdeg] at hsum; omega
  · have hne1 : γ₁ ≠ c (k, Sum.inr ()) := Ne.symm hc1
    have hlt := hlo γ₁ hne1
    have hsum := colorCount_add_colorCount_ne_le_degree G c (k, Sum.inr ()) hne1
    rw [hdeg] at hsum; omega

private lemma colorCount_ext_ge2 {G : SimpleGraph CliqueVertex} [DecidableRel G.Adj]
    (hG : ∀ k : Fin 5, ∀ w : CliqueVertex,
      G.Adj (k, Sum.inr ()) w ↔ w.1 = k ∧ w.2 ≠ Sum.inr ())
    {α : Type*} [DecidableEq α] (c : CliqueVertex → α) {k : Fin 5} {a b : Fin 4}
    (hab : a ≠ b) {col : α} (ha : c (k, Sum.inl a) = col) (hb : c (k, Sum.inl b) = col) :
    2 ≤ colorCount G c (k, Sum.inr ()) col := by
  rw [colorCount_ext_eq hG]
  have hsub : ({a, b} : Finset (Fin 4)) ⊆
      Finset.univ.filter fun j : Fin 4 ↦ c (k, Sum.inl j) = col := by
    intro j hj; simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [ha, hb]
  exact (Finset.card_pair hab).symm.le.trans (Finset.card_le_card hsub)

/-- In `G7Graph`, every 5-clique is monochromatic under any locally-optimal coloring
(`thm:consistent_color`). -/
theorem G7Graph_clique_monochromatic {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G7Graph c) (k : Fin 5) (p q : Fin 4 ⊕ Unit) :
    c (k, p) = c (k, q) := by
  have h01 : c (k, Sum.inl 0) = c (k, Sum.inl 1) := twin_color_eq hc (G7Graph_twins_zero_one k)
  have h23 : c (k, Sum.inl 2) = c (k, Sum.inl 3) := twin_color_eq hc (G7Graph_twins_two_three k)
  have h02 : c (k, Sum.inl 0) = c (k, Sum.inl 2) := by
    by_contra hne
    exact ext_not_two_two hc (G7Graph_degree_inr k) hne
      (colorCount_ext_ge2 G7Graph_adj_inr c (by decide : (0 : Fin 4) ≠ 1) rfl h01.symm)
      (colorCount_ext_ge2 G7Graph_adj_inr c (by decide : (2 : Fin 4) ≠ 3) rfl h23.symm)
  have h3 : c (k, Sum.inl 3) = c (k, Sum.inl 0) := h23.symm.trans h02.symm
  have hin : ∀ j : Fin 4, c (k, Sum.inl j) = c (k, Sum.inl 0) := fun j ↦ by
    fin_cases j <;> first | rfl | exact h01.symm | exact h02.symm | exact h3
  have hext : c (k, Sum.inr ()) = c (k, Sum.inl 0) := by
    have hpos := ((isLocallyOptimal_iff G7Graph c).mp hc (k, Sum.inr ())).1
    rw [colorCount_ext_eq G7Graph_adj_inr, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    simp only [mem_filter, mem_univ, true_and] at hj
    exact hj.symm.trans (hin j)
  have hall : ∀ r : Fin 4 ⊕ Unit, c (k, r) = c (k, Sum.inl 0) :=
    fun r ↦ match r with | Sum.inl j => hin j | Sum.inr () => hext
  exact (hall p).trans (hall q).symm

/-- Clique-shift automorphism `(k, p) ↦ (k + s, p)` of `G9Graph`. -/
def G9Graph_shiftK (s : Fin 5) : G9Graph ≃g G9Graph where
  toFun v := (v.1 + s, v.2)
  invFun v := (v.1 - s, v.2)
  left_inv v := Prod.ext (add_sub_cancel_right v.1 s) rfl
  right_inv v := Prod.ext (sub_add_cancel v.1 s) rfl
  map_rel_iff' := by
    intro v w; simp only [G9Graph_adj, Equiv.coe_fn_mk, ne_eq, add_left_inj]
    have hstep : ∀ a b c : Fin 5, a + s = b + s + c ↔ a = b + c :=
      fun a b c ↦ by rw [add_right_comm, add_left_inj]
    simp only [hstep]

/-- Interior-cycle rotation `(k, Sum.inl j) ↦ (k, Sum.inl (j + t))` of `G9Graph`. -/
def G9Graph_shiftJ (t : Fin 4) : G9Graph ≃g G9Graph where
  toFun v := (v.1, Sum.map (· + t) id v.2)
  invFun v := (v.1, Sum.map (· - t) id v.2)
  left_inv := by rintro ⟨k, j | ⟨⟩⟩ <;> simp
  right_inv := by rintro ⟨k, j | ⟨⟩⟩ <;> simp
  map_rel_iff' := by
    rintro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    simp only [G9Graph_adj, Equiv.coe_fn_mk]
    refine or_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
    · rcases p₁ with j₁ | ⟨⟩ <;> rcases p₂ with j₂ | ⟨⟩ <;> simp [add_left_inj]
    · have hstep : ∀ x y : Fin 4, x + t = y + t + 1 ↔ x = y + 1 :=
        fun x y ↦ by rw [add_right_comm, add_left_inj]
      constructor
      · rintro ⟨j₁, j₂, h1, h2, hb⟩
        rcases p₁ with a₁ | ⟨⟩ <;> rcases p₂ with a₂ | ⟨⟩ <;>
          simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at h1 h2
        subst h1; subst h2; exact ⟨a₁, a₂, rfl, rfl, by simpa [hstep] using hb⟩
      · rintro ⟨j₁, j₂, rfl, rfl, hb⟩
        exact ⟨j₁ + t, j₂ + t, rfl, rfl, by simpa [hstep] using hb⟩

private lemma fin4_reflect_invol (j : Fin 4) : 3 - (3 - j) = j := by revert j; decide

/-- Reflection automorphism `(k, Sum.inl j) ↦ (-k, Sum.inl (3 - j))` of `G9Graph`. -/
def G9Graph_reflect : G9Graph ≃g G9Graph where
  toFun v := (-v.1, Sum.map (3 - ·) id v.2)
  invFun v := (-v.1, Sum.map (3 - ·) id v.2)
  left_inv := by rintro ⟨k, j | ⟨⟩⟩ <;> simp
  right_inv := by rintro ⟨k, j | ⟨⟩⟩ <;> simp
  map_rel_iff' := by
    have hk_eq : ∀ a b : Fin 5, (-a = -b + 1 ↔ b = a + 1) ∧ (-a = -b + 2 ↔ b = a + 2) := by
      decide
    have hj_eq : ∀ a b : Fin 4, 3 - a = (3 - b) + 1 ↔ b = a + 1 := by decide
    have hinj : Function.Injective (3 - · : Fin 4 → Fin 4) := fun a b h ↦ by
      dsimp only at h; rw [← fin4_reflect_invol a, ← fin4_reflect_invol b, h]
    rintro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    simp only [G9Graph_adj, Equiv.coe_fn_mk, ne_eq, neg_inj]
    refine or_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_)
    · rcases p₁ with j₁ | ⟨⟩ <;> rcases p₂ with j₂ | ⟨⟩ <;> simp [hinj.eq_iff]
    · constructor
      · rintro ⟨j₁, j₂, h1, h2, hb⟩
        rcases p₁ with a₁ | ⟨⟩ <;> rcases p₂ with a₂ | ⟨⟩ <;>
          simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at h1 h2
        subst h1; subst h2; refine ⟨a₁, a₂, rfl, rfl, ?_⟩
        rcases hb with ⟨hk, hj⟩ | ⟨hk, hj⟩
        · exact Or.inr ⟨hk.imp (hk_eq k₂ k₁).1.mp (hk_eq k₂ k₁).2.mp, (hj_eq a₂ a₁).mp hj⟩
        · exact Or.inl ⟨hk.imp (hk_eq k₁ k₂).1.mp (hk_eq k₁ k₂).2.mp, (hj_eq a₁ a₂).mp hj⟩
      · rintro ⟨j₁, j₂, rfl, rfl, hb⟩
        refine ⟨3 - j₁, 3 - j₂, rfl, rfl, ?_⟩
        rcases hb with ⟨hk, hj⟩ | ⟨hk, hj⟩
        · exact Or.inr ⟨hk.imp (hk_eq k₁ k₂).1.mpr (hk_eq k₁ k₂).2.mpr, (hj_eq j₁ j₂).mpr hj⟩
        · exact Or.inl ⟨hk.imp (hk_eq k₂ k₁).1.mpr (hk_eq k₂ k₁).2.mpr, (hj_eq j₂ j₁).mpr hj⟩

private lemma G9Graph_out_card (k : Fin 5) (j : Fin 4) :
    (Finset.univ.filter fun w : CliqueVertex ↦ G9Graph.Adj (k, Sum.inl j) w ∧ w.1 ≠ k).card =
      4 := by
  revert k j; decide

private lemma fin4_pair_shift (j₁ j₂ : Fin 4) (h : j₁ ≠ j₂) :
    ∃ t : Fin 4, (1 + t = j₁ ∧ 2 + t = j₂) ∨ (1 + t = j₂ ∧ 2 + t = j₁) ∨
      (1 + t = j₁ ∧ 3 + t = j₂) := by
  revert j₁ j₂ h; decide

private lemma fin4_sum_ne_inl_card (j₀ : Fin 4) :
    (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦ p ≠ Sum.inl j₀).card = 4 := by
  revert j₀; decide

private lemma fin4_sum_ne_pair_card (j₁ j₂ : Fin 4) (hj : j₁ ≠ j₂) :
    (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦ p ≠ Sum.inl j₁ ∧ p ≠ Sum.inl j₂).card = 3 := by
  revert j₁ j₂ hj; decide

private lemma G9Graph_not_four_neighbors_ne {α : Type*} [DecidableEq α]
    {c : CliqueVertex → α} (hc : IsLocallyOptimal G9Graph c) {k : Fin 5} {j : Fin 4} {β : α}
    (hβ : β ≠ c (k, Sum.inl j)) {S : Finset CliqueVertex} (hS_card : S.card = 4)
    (hS_adj : ∀ w ∈ S, G9Graph.Adj (k, Sum.inl j) w) (hS_col : ∀ w ∈ S, c w = β) : False := by
  have hge : 4 ≤ colorCount G9Graph c (k, Sum.inl j) β := by
    rw [colorCount_def]
    calc 4 = S.card := hS_card.symm
      _ ≤ ((G9Graph.neighborFinset (k, Sum.inl j)).filter fun w ↦ c w = β).card :=
        Finset.card_le_card fun w hw ↦ mem_filter.mpr
          ⟨(G9Graph.mem_neighborFinset _ _).mpr (hS_adj w hw), hS_col w hw⟩
  have hsum := colorCount_add_colorCount_ne_le_degree G9Graph c (k, Sum.inl j) hβ
  rw [G9Graph_degree_inl] at hsum
  have hlt := ((isLocallyOptimal_iff G9Graph c).mp hc (k, Sum.inl j)).2 β hβ
  omega

private lemma G9Graph_all_out_eq_of_three_in {α : Type*} [DecidableEq α]
    {c : CliqueVertex → α} (hc : IsLocallyOptimal G9Graph c) {k : Fin 5} {j : Fin 4} {β : α}
    (hβ : β ≠ c (k, Sum.inl j))
    (hin3 : 3 ≤ (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦
      p ≠ Sum.inl j ∧ c (k, p) = β).card)
    (hnoself : ∀ p : Fin 4 ⊕ Unit, p ≠ Sum.inl j → c (k, p) ≠ c (k, Sum.inl j))
    {u : CliqueVertex} (hu_out : u.1 ≠ k) (hu_adj : G9Graph.Adj (k, Sum.inl j) u) :
    c u = c (k, Sum.inl j) := by
  by_contra hne
  have hbeta : 3 ≤ colorCount G9Graph c (k, Sum.inl j) β := by
    rw [colorCount_def]
    refine hin3.trans (Finset.card_le_card_of_injOn (fun p ↦ (k, p)) ?_ ?_)
    · intro p hp
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_neighborFinset] at hp ⊢
      exact ⟨by rw [G9Graph_adj]; exact Or.inl ⟨rfl, Ne.symm hp.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; exact congrArg Prod.snd h
  have hsub : ((G9Graph.neighborFinset (k, Sum.inl j)).filter
      fun w ↦ c w = c (k, Sum.inl j)) ⊆
      (Finset.univ.filter fun w : CliqueVertex ↦
        G9Graph.Adj (k, Sum.inl j) w ∧ w.1 ≠ k).erase u := by
    intro w hw; simp only [mem_filter, mem_neighborFinset] at hw
    refine mem_erase.mpr ⟨fun hwu ↦ hne (hwu ▸ hw.2),
      mem_filter.mpr ⟨mem_univ w, hw.1, fun hwk ↦ ?_⟩⟩
    exact hnoself w.2 (fun hp ↦ G9Graph.ne_of_adj hw.1 (Prod.ext hwk.symm hp.symm))
      (by rcases w with ⟨k', p'⟩; dsimp at hwk; subst hwk; exact hw.2)
  have hu_mem : u ∈ Finset.univ.filter fun w : CliqueVertex ↦
      G9Graph.Adj (k, Sum.inl j) w ∧ w.1 ≠ k := mem_filter.mpr ⟨mem_univ u, hu_adj, hu_out⟩
  have hself : colorCount G9Graph c (k, Sum.inl j) (c (k, Sum.inl j)) ≤ 3 := by
    rw [colorCount_def]
    exact (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_erase_of_mem hu_mem, G9Graph_out_card k j])
  have hlt := ((isLocallyOptimal_iff G9Graph c).mp hc (k, Sum.inl j)).2 β hβ
  omega

private lemma G9Graph_all_out_eq_of_pair {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G9Graph c) {blue col other : α}
    (hcb : col ≠ blue) (hco : col ≠ other) {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂)
    (h1 : c (0, Sum.inl j₁) = col) (h2 : c (0, Sum.inl j₂) = other)
    (hother : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → c (0, Sum.inl i) = blue)
    (hext : c (0, Sum.inr ()) = blue)
    {u : CliqueVertex} (hu_out : u.1 ≠ 0) (hu_adj : G9Graph.Adj (0, Sum.inl j₁) u) :
    c u = col := by
  rw [← h1]
  have hin3 : 3 ≤ (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦
      p ≠ Sum.inl j₁ ∧ c (0, p) = blue).card := by
    refine (fin4_sum_ne_pair_card j₁ j₂ hj).symm.le.trans (Finset.card_le_card ?_)
    rintro (i | ⟨⟩) hp
    · simp only [mem_filter, mem_univ, true_and, ne_eq, Sum.inl.injEq] at hp ⊢
      exact ⟨hp.1, hother i hp.1 hp.2⟩
    · simp only [mem_filter, mem_univ, true_and, ne_eq, reduceCtorEq, not_false_eq_true]
      exact hext
  refine G9Graph_all_out_eq_of_three_in hc (hβ := h1 ▸ hcb.symm) hin3 ?_ hu_out hu_adj
  rintro (i | ⟨⟩) hi hEq
  · by_cases hij₂ : i = j₂
    · exact hco (h1.symm.trans (hEq.symm.trans (hij₂ ▸ h2)))
    · exact hcb (h1.symm.trans (hEq.symm.trans (hother i (fun h ↦ hi (congrArg Sum.inl h)) hij₂)))
  · exact hcb (h1.symm.trans (hEq.symm.trans hext))

private lemma G9Graph_case_adj {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G9Graph c) {blue red green : α}
    (hbr : red ≠ blue) (hbg : green ≠ blue) (hrg : red ≠ green)
    (h0 : c (0, Sum.inl 0) = blue) (h1 : c (0, Sum.inl 1) = red)
    (h2 : c (0, Sum.inl 2) = green) (h3 : c (0, Sum.inl 3) = blue)
    (hext : c (0, Sum.inr ()) = blue) : False := by
  have hother : ∀ i : Fin 4, i ≠ 1 → i ≠ 2 → c (0, Sum.inl i) = blue := fun i hi1 hi2 ↦ by
    fin_cases i <;> first | exact h0 | exact absurd rfl hi1 | exact absurd rfl hi2 | exact h3
  have hout1 : ∀ u : CliqueVertex, u.1 ≠ 0 → G9Graph.Adj (0, Sum.inl 1) u → c u = red :=
    fun u hu ha ↦ G9Graph_all_out_eq_of_pair hc hbr hrg (by decide) h1 h2 hother hext hu ha
  have hc23 : c (2, Sum.inl 3) = green := G9Graph_all_out_eq_of_pair hc hbg hrg.symm (by decide)
    h2 h1 (fun i hi2 hi1 ↦ hother i hi1 hi2) hext (by decide) (by decide)
  have hc12 : c (1, Sum.inl 2) = red := hout1 _ (by decide) (by decide)
  have hc22 : c (2, Sum.inl 2) = red := hout1 _ (by decide) (by decide)
  have hc30 : c (3, Sum.inl 0) = red := hout1 _ (by decide) (by decide)
  have hc40 : c (4, Sum.inl 0) = red := hout1 _ (by decide) (by decide)
  refine G9Graph_not_four_neighbors_ne hc (k := 2) (j := 3) (β := red) (by rw [hc23]; exact hrg)
    (S := {(1, Sum.inl 2), (2, Sum.inl 2), (3, Sum.inl 0), (4, Sum.inl 0)}) (by decide)
    (fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> decide)
    (fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption)

private lemma G9Graph_ext_unique_branch {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G9Graph c) {k : Fin 5} {j₁ j₂ : Fin 4}
    {red green : α} (hrg : red ≠ green)
    (h1 : c (k, Sum.inl j₁) = red) (h2 : c (k, Sum.inl j₂) = green) :
    (∀ p : Fin 4 ⊕ Unit, c (k, p) = red → p = Sum.inl j₁) ∨
      (∀ p : Fin 4 ⊕ Unit, c (k, p) = green → p = Sum.inl j₂) := by
  have hne_ext : ∀ {j : Fin 4} {col other : α}, col ≠ other →
      (∀ i : Fin 4, c (k, Sum.inl i) = col → i = j) →
      (∃ i : Fin 4, c (k, Sum.inl i) = other) → c (k, Sum.inr ()) ≠ col := by
    rintro j col other hne hu ⟨i, hi⟩ hext
    have h1c : colorCount G9Graph c (k, Sum.inr ()) col ≤ 1 := by
      rw [colorCount_ext_eq G9Graph_adj_inr]
      exact (Finset.card_le_card fun a ha ↦ mem_singleton.mpr
        (hu a (mem_filter.mp ha).2)).trans_eq (Finset.card_singleton j)
    have hge1 : 0 < colorCount G9Graph c (k, Sum.inr ()) other := by
      rw [colorCount_ext_eq G9Graph_adj_inr, Finset.card_pos]
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    have hlo := ((isLocallyOptimal_iff G9Graph c).mp hc (k, Sum.inr ())).2 other (hext ▸ hne.symm)
    rw [hext] at hlo; omega
  by_cases hr : ∃ a : Fin 4, a ≠ j₁ ∧ c (k, Sum.inl a) = red
  · right; obtain ⟨a, ha, hca⟩ := hr
    have hr2 := colorCount_ext_ge2 G9Graph_adj_inr c ha.symm h1 hca
    have huniq_g : ∀ i : Fin 4, c (k, Sum.inl i) = green → i = j₂ := fun i hi ↦ by
      by_contra hne
      exact ext_not_two_two hc (G9Graph_degree_inr k) hrg hr2
        (colorCount_ext_ge2 G9Graph_adj_inr c (Ne.symm hne) h2 hi)
    rintro (i | ⟨⟩) hig
    · exact congrArg Sum.inl (huniq_g i hig)
    · exact absurd hig (hne_ext hrg.symm huniq_g ⟨j₁, h1⟩)
  · left; push Not at hr
    have huniq_r : ∀ i : Fin 4, c (k, Sum.inl i) = red → i = j₁ :=
      fun i hi ↦ by by_contra hne; exact hr i hne hi
    rintro (i | ⟨⟩) hir
    · exact congrArg Sum.inl (huniq_r i hir)
    · exact absurd hir (hne_ext hrg huniq_r ⟨j₂, h2⟩)

private lemma G9Graph_case_opp_unique {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G9Graph c) {red green : α} (hrg : red ≠ green)
    (h12 : c (1, Sum.inl 2) = red) (hc22 : c (2, Sum.inl 2) = red)
    (hc20 : c (2, Sum.inl 0) = green) (hc40 : c (4, Sum.inl 0) = red)
    (hc42 : c (4, Sum.inl 2) = green)
    (huniq : ∀ p : Fin 4 ⊕ Unit, c (1, p) = red → p = Sum.inl 2) : False := by
  have h1ext_ne : c (1, Sum.inr ()) ≠ red := fun h ↦ Sum.inr_ne_inl (huniq (Sum.inr ()) h)
  have h1_ext_ge2 : 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦
      c (1, Sum.inl j) = c (1, Sum.inr ())).card := by
    have hpos_r : 0 < (Finset.univ.filter fun j : Fin 4 ↦ c (1, Sum.inl j) = red).card :=
      Finset.card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ 2, h12⟩⟩
    have hlt := ((isLocallyOptimal_iff G9Graph c).mp hc (1, Sum.inr ())).2 red h1ext_ne.symm
    rw [colorCount_ext_eq G9Graph_adj_inr, colorCount_ext_eq G9Graph_adj_inr] at hlt; omega
  have h1_in3 : 3 ≤ (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦
      p ≠ Sum.inl 2 ∧ c (1, p) = c (1, Sum.inr ())).card := by
    let S1 : Finset (Fin 4 ⊕ Unit) := ((Finset.univ.filter fun j : Fin 4 ↦
      c (1, Sum.inl j) = c (1, Sum.inr ())).image Sum.inl) ∪ {Sum.inr ()}
    have hS1 : 3 ≤ S1.card := by
      dsimp [S1]; rw [Finset.card_union_of_disjoint (by simp), Finset.card_singleton,
        Finset.card_image_of_injective _ Sum.inl_injective]; omega
    refine hS1.trans (Finset.card_le_card fun p hp ↦ ?_)
    simp only [S1, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton] at hp ⊢
    rcases hp with ⟨j, hj, rfl⟩ | rfl
    · exact ⟨fun h ↦ h1ext_ne (hj.symm.trans (congrArg (fun x ↦ c (1, x)) h |>.trans h12)), hj⟩
    · exact ⟨Sum.inr_ne_inl, rfl⟩
  have hout12 : ∀ u : CliqueVertex, u.1 ≠ 1 → G9Graph.Adj (1, Sum.inl 2) u → c u = red := by
    intro u hu ha; rw [← h12]
    refine G9Graph_all_out_eq_of_three_in hc (hβ := h12 ▸ h1ext_ne) h1_in3
      (fun p hp hEq ↦ hp (huniq p (hEq.trans h12))) hu ha
  have hc23 : c (2, Sum.inl 3) = red := hout12 _ (by decide) (by decide)
  have hc41 : c (4, Sum.inl 1) = red := hout12 _ (by decide) (by decide)
  have h4_red := colorCount_ext_ge2 G9Graph_adj_inr c (by decide : (0 : Fin 4) ≠ 1) hc40 hc41
  have h4ext_red : c (4, Sum.inr ()) = red := by
    by_contra hne
    have hlt := ((isLocallyOptimal_iff G9Graph c).mp hc (4, Sum.inr ())).2 red (Ne.symm hne)
    have hsum := colorCount_add_colorCount_ne_le_degree G9Graph c (4, Sum.inr ()) (Ne.symm hne)
    rw [G9Graph_degree_inr] at hsum; omega
  have h43_ne_green : c (4, Sum.inl 3) ≠ green := fun h43g ↦
    ext_not_two_two hc (G9Graph_degree_inr 4) hrg h4_red
      (colorCount_ext_ge2 G9Graph_adj_inr c (by decide : (2 : Fin 4) ≠ 3) hc42 h43g)
  have hc21 : c (2, Sum.inl 1) = green := by
    rw [← hc42]
    have h4_in3 : 3 ≤ (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦
        p ≠ Sum.inl 2 ∧ c (4, p) = red).card := by
      have h3 : ({Sum.inl 0, Sum.inl 1, Sum.inr ()} : Finset (Fin 4 ⊕ Unit)).card = 3 := by decide
      refine h3.symm.le.trans (Finset.card_le_card fun p hp ↦ ?_)
      simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with rfl | rfl | rfl <;> refine ⟨by decide, by assumption⟩
    refine G9Graph_all_out_eq_of_three_in hc (hβ := hc42 ▸ hrg) h4_in3 ?_ (by decide) (by decide)
    rintro (j' | ⟨⟩) hj' hEq
    · fin_cases j'
      · exact hrg (hc40.symm.trans (hEq.trans hc42))
      · exact hrg (hc41.symm.trans (hEq.trans hc42))
      · exact hj' rfl
      · exact h43_ne_green (hEq.trans hc42)
    · exact hrg (h4ext_red.symm.trans (hEq.trans hc42))
  exact ext_not_two_two hc (G9Graph_degree_inr 2) hrg
    (colorCount_ext_ge2 G9Graph_adj_inr c (by decide : (2 : Fin 4) ≠ 3) hc22 hc23)
    (colorCount_ext_ge2 G9Graph_adj_inr c (by decide : (0 : Fin 4) ≠ 1) hc20 hc21)

private lemma G9Graph_case_opp {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G9Graph c) {blue red green : α}
    (hbr : red ≠ blue) (hbg : green ≠ blue) (hrg : red ≠ green)
    (h0 : c (0, Sum.inl 0) = blue) (h1 : c (0, Sum.inl 1) = red)
    (h2 : c (0, Sum.inl 2) = blue) (h3 : c (0, Sum.inl 3) = green)
    (hext : c (0, Sum.inr ()) = blue) : False := by
  have hother : ∀ i : Fin 4, i ≠ 1 → i ≠ 3 → c (0, Sum.inl i) = blue := fun i hi1 hi3 ↦ by
    fin_cases i <;> first | exact h0 | exact absurd rfl hi1 | exact h2 | exact absurd rfl hi3
  have hout1 : ∀ u : CliqueVertex, u.1 ≠ 0 → G9Graph.Adj (0, Sum.inl 1) u → c u = red :=
    fun u hu ha ↦ G9Graph_all_out_eq_of_pair hc hbr hrg (by decide) h1 h3 hother hext hu ha
  have hout3 : ∀ u : CliqueVertex, u.1 ≠ 0 → G9Graph.Adj (0, Sum.inl 3) u → c u = green :=
    fun u hu ha ↦ G9Graph_all_out_eq_of_pair hc hbg hrg.symm (by decide) h3 h1
      (fun i hi3 hi1 ↦ hother i hi1 hi3) hext hu ha
  have h12 : c (1, Sum.inl 2) = red := hout1 _ (by decide) (by decide)
  have h22 : c (2, Sum.inl 2) = red := hout1 _ (by decide) (by decide)
  have h40 : c (4, Sum.inl 0) = red := hout1 _ (by decide) (by decide)
  have h10 : c (1, Sum.inl 0) = green := hout3 _ (by decide) (by decide)
  have h20 : c (2, Sum.inl 0) = green := hout3 _ (by decide) (by decide)
  have h42 : c (4, Sum.inl 2) = green := hout3 _ (by decide) (by decide)
  rcases G9Graph_ext_unique_branch hc (k := 1) (j₁ := 2) (j₂ := 0) hrg h12 h10 with
    huniq1 | huniq2
  · exact G9Graph_case_opp_unique hc hrg h12 h22 h20 h40 h42 huniq1
  · let c' := c ∘ (G9Graph_shiftJ 2).symm
    have hc' : IsLocallyOptimal G9Graph c' := hc.map_iso (G9Graph_shiftJ 2)
    have hshift : ∀ (k : Fin 5) (j : Fin 4), c' (k, Sum.inl j) = c (k, Sum.inl (j + 2)) :=
      fun k j ↦ by
        change c (k, Sum.inl (j - 2)) = c (k, Sum.inl (j + 2))
        rw [(by decide : ∀ x : Fin 4, x - 2 = x + 2) j]
    have huniq' : ∀ p : Fin 4 ⊕ Unit, c' (1, p) = green → p = Sum.inl 2 := by
      rintro (j | ⟨⟩) hj
      · rw [hshift] at hj
        exact congrArg Sum.inl ((by decide : ∀ x : Fin 4, x + 2 = 0 → x = 2) j
          (Sum.inl.inj (huniq2 (Sum.inl (j + 2)) hj)))
      · exact absurd (huniq2 (Sum.inr ()) hj) Sum.inr_ne_inl
    exact G9Graph_case_opp_unique hc' hrg.symm (by simpa [hshift] using h10)
      (by simpa [hshift] using h20) (by simpa [hshift] using h22)
      (by simpa [hshift] using h42) (by simpa [hshift] using h40) huniq'

private lemma G9Graph_clique_zero_monochromatic {α : Type*} [DecidableEq α]
    {c : CliqueVertex → α} (hc : IsLocallyOptimal G9Graph c) (j : Fin 4) :
    c (0, Sum.inl j) = c (0, Sum.inr ()) := by
  by_contra hne
  let S := Finset.univ.filter fun i : Fin 4 ↦ c (0, Sum.inl i) = c (0, Sum.inr ())
  have hpos : 0 < S.card := by
    have hlo := ((isLocallyOptimal_iff G9Graph c).mp hc (0, Sum.inr ())).1
    rwa [colorCount_ext_eq G9Graph_adj_inr] at hlo
  have hcomp_card : S.card + (Finset.univ \ S).card = 4 := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  have hlt4 : S.card < 4 := by
    have hcp : 0 < (Finset.univ \ S).card :=
      Finset.card_pos.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ j, by simp [S, hne]⟩⟩
    omega
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · obtain ⟨i₁, hi₁, _, _, _⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    simp only [S, mem_sdiff, mem_filter, mem_univ, true_and] at hi₁
    have hlo := ((isLocallyOptimal_iff G9Graph c).mp hc (0, Sum.inr ())).2
      (c (0, Sum.inl i₁)) hi₁
    have hge1 : 0 < (Finset.univ.filter fun a : Fin 4 ↦
        c (0, Sum.inl a) = c (0, Sum.inl i₁)).card :=
      Finset.card_pos.mpr ⟨i₁, mem_filter.mpr ⟨mem_univ i₁, rfl⟩⟩
    simp only [colorCount_ext_eq G9Graph_adj_inr] at hlo
    change (Finset.univ.filter fun a : Fin 4 ↦ c (0, Sum.inl a) = c (0, Sum.inl i₁)).card <
      S.card at hlo
    omega
  · obtain ⟨j₁, j₂, hj12, hdiff⟩ := Finset.card_eq_two.mp (by omega : (Finset.univ \ S).card = 2)
    have hj1m : j₁ ∈ Finset.univ \ S := hdiff ▸ mem_insert_self j₁ {j₂}
    have hj2m : j₂ ∈ Finset.univ \ S := hdiff ▸ mem_insert_of_mem (mem_singleton_self j₂)
    simp only [S, mem_sdiff, mem_filter, mem_univ, true_and] at hj1m hj2m
    have hrg : c (0, Sum.inl j₁) ≠ c (0, Sum.inl j₂) := by
      intro heq
      have hge2 := colorCount_ext_ge2 G9Graph_adj_inr c hj12 rfl heq.symm
      have hlo := ((isLocallyOptimal_iff G9Graph c).mp hc (0, Sum.inr ())).2
        (c (0, Sum.inl j₁)) hj1m
      simp only [colorCount_ext_eq G9Graph_adj_inr] at hlo hge2
      change 2 ≤ (Finset.univ.filter fun i : Fin 4 ↦
        c (0, Sum.inl i) = c (0, Sum.inl j₁)).card at hge2
      change (Finset.univ.filter fun i : Fin 4 ↦ c (0, Sum.inl i) = c (0, Sum.inl j₁)).card <
        S.card at hlo
      omega
    have hother_b : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → c (0, Sum.inl i) = c (0, Sum.inr ()) := by
      intro i hi1 hi2; by_contra hni
      have him : i ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ i, by simp [S, hni]⟩
      rw [hdiff, mem_insert, mem_singleton] at him; exact him.elim hi1 hi2
    obtain ⟨t, ht⟩ := fin4_pair_shift j₁ j₂ hj12
    let c' := c ∘ G9Graph_shiftJ t
    have hc' : IsLocallyOptimal G9Graph c' := hc.map_iso (G9Graph_shiftJ t).symm
    have hval : ∀ x : Fin 4, c' (0, Sum.inl x) = c (0, Sum.inl (x + t)) := fun _ ↦ rfl
    have hne_of : ∀ {x y : Fin 4}, x ≠ y → ∀ {z : Fin 4}, y + t = z → x + t ≠ z :=
      fun hxy _ hz h ↦ hxy (add_right_cancel (h.trans hz.symm))
    rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact G9Graph_case_adj hc' hj1m hj2m hrg
        (by rw [hval]; exact hother_b _ (hne_of (by decide) ha) (hne_of (by decide) hb))
        (by rw [hval, ha]) (by rw [hval, hb])
        (by rw [hval]; exact hother_b _ (hne_of (by decide) ha) (hne_of (by decide) hb)) rfl
    · exact G9Graph_case_adj hc' hj2m hj1m hrg.symm
        (by rw [hval]; exact hother_b _ (hne_of (by decide) hb) (hne_of (by decide) ha))
        (by rw [hval, ha]) (by rw [hval, hb])
        (by rw [hval]; exact hother_b _ (hne_of (by decide) hb) (hne_of (by decide) ha)) rfl
    · exact G9Graph_case_opp hc' hj1m hj2m hrg
        (by rw [hval]; exact hother_b _ (hne_of (by decide) ha) (hne_of (by decide) hb))
        (by rw [hval, ha])
        (by rw [hval]; exact hother_b _ (hne_of (by decide) ha) (hne_of (by decide) hb))
        (by rw [hval, hb]) rfl
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ S).card = 1)
    have hj₀_ne : c (0, Sum.inl j₀) ≠ c (0, Sum.inr ()) := by
      have : j₀ ∈ Finset.univ \ S := hj₀ ▸ mem_singleton_self j₀
      simp only [S, mem_sdiff, mem_filter, mem_univ, true_and] at this; exact this
    have hother : ∀ i : Fin 4, i ≠ j₀ → c (0, Sum.inl i) = c (0, Sum.inr ()) := by
      intro i hi; by_contra hni
      have : i ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ i, by simp [S, hni]⟩
      rw [hj₀, mem_singleton] at this; exact hi this
    let T : Finset CliqueVertex :=
      (Finset.univ.filter fun p : Fin 4 ⊕ Unit ↦ p ≠ Sum.inl j₀).image (0, ·)
    refine G9Graph_not_four_neighbors_ne hc (k := 0) (j := j₀) (β := c (0, Sum.inr ()))
      hj₀_ne.symm (S := T) ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
      exact fin4_sum_ne_inl_card j₀
    · intro w hw
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
      rw [G9Graph_adj]; exact Or.inl ⟨rfl, Ne.symm (mem_filter.mp hp).2⟩
    · intro w hw
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
      rcases p with i | ⟨⟩
      · exact hother i (fun h ↦ (mem_filter.mp hp).2 (congrArg Sum.inl h))
      · rfl

/-- In `G9Graph`, every 5-clique is monochromatic under any locally-optimal coloring
(`thm:consistent_color`). -/
theorem G9Graph_clique_monochromatic {α : Type*} [DecidableEq α] {c : CliqueVertex → α}
    (hc : IsLocallyOptimal G9Graph c) (k : Fin 5) (p q : Fin 4 ⊕ Unit) :
    c (k, p) = c (k, q) := by
  let c' := c ∘ G9Graph_shiftK k
  have hc' : IsLocallyOptimal G9Graph c' := hc.map_iso (G9Graph_shiftK k).symm
  have hall : ∀ r : Fin 4 ⊕ Unit, c (k, r) = c (k, Sum.inr ()) := by
    rintro (j | ⟨⟩)
    · simpa [c', G9Graph_shiftK] using G9Graph_clique_zero_monochromatic hc' j
    · rfl
  exact (hall p).trans (hall q).symm

end CliqueMonochromatic

section G7Polynomial

private lemma G7Graph_degree_pos (v : CliqueVertex) : 0 < G7Graph.degree v := by
  rcases v with ⟨k, j | ⟨⟩⟩
  · rw [G7Graph_degree_inl]; omega
  · rw [G7Graph_degree_inr]; omega

private lemma G7Graph_out_cliques (i : Fin 5) (j : Fin 4) :
    ∀ w : CliqueVertex, w.1 ≠ i → G7Graph.Adj (i, Sum.inl j) w →
      ((j.val < 2 ∧ (w.1 = i + 1 ∨ w.1 = i + 2)) ∨
       (2 ≤ j.val ∧ (w.1 = i - 1 ∨ w.1 = i - 2))) := by
  intro w hw hadj; rw [G7Graph_adj] at hadj
  rcases hadj with ⟨h1, _⟩ | ⟨_, j₁, j₂, h1, h2, hb⟩
  · exact absurd h1.symm hw
  · cases h1
    rcases hb with ⟨hk, hj1, _⟩ | ⟨hk, _, hj1⟩
    · exact Or.inl ⟨hj1, hk⟩
    · refine Or.inr ⟨hj1, ?_⟩
      rcases hk with rfl | rfl <;> [left; right] <;> exact eq_sub_of_add_eq rfl

private lemma G7Graph_adj_in_clique (i : Fin 5) (j : Fin 4) :
    (Finset.univ.filter fun w : CliqueVertex ↦ G7Graph.Adj (i, Sum.inl j) w ∧ w.1 = i).card =
      4 := by
  revert i j; decide

private lemma G7Graph_adj_out_clique_le_two (i : Fin 5) (j : Fin 4) (k' : Fin 5) (hk' : k' ≠ i) :
    (Finset.univ.filter fun w : CliqueVertex ↦ G7Graph.Adj (i, Sum.inl j) w ∧ w.1 = k').card ≤
      2 := by
  revert i j k' hk'; decide

private lemma G7Graph_out_inl2_card (i : Fin 5) :
    (Finset.univ.filter fun w : CliqueVertex ↦
      G7Graph.Adj (i + 2, Sum.inl 2) w ∧ w.1 ≠ i + 2).card = 4 := by
  revert i; decide

private lemma G7Graph_k'_ne (i : Fin 5) (j : Fin 4) :
    (if j.val < 2 then i + 1 else i - 2) ≠ i ∧
      (if j.val < 2 then i + 1 else i - 2) + 1 ≠ i := by
  revert i j; decide

private lemma G7Graph_lo_eq_step {α : Type*} [DecidableEq α] {f : Fin 5 → α}
    (hc : IsLocallyOptimal G7Graph fun v : CliqueVertex ↦ f v.1) (i : Fin 5)
    (hi : f i = f (i + 1)) : f (i + 2) = f (i + 1) := by
  by_contra hne
  have h4 : 4 ≤ colorCount G7Graph (fun v ↦ f v.1) (i + 2, Sum.inl 2) (f (i + 1)) := by
    rw [colorCount_eq_card_univ_filter]
    conv_lhs => rw [← G7Graph_out_inl2_card i]
    refine Finset.card_le_card fun w hw ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    refine ⟨hw.1, ?_⟩
    rcases G7Graph_out_cliques (i + 2) 2 w hw.2 hw.1 with ⟨h2, _⟩ | ⟨_, hk⟩
    · exact absurd h2 (by decide)
    · rcases hk with hk1 | hk1
      · rw [hk1, show (2 : Fin 5) = 1 + 1 from rfl, ← add_assoc, add_sub_cancel_right]
      · rw [hk1, add_sub_cancel_right, hi]
  have hsum := colorCount_add_colorCount_ne_le_degree G7Graph (fun v ↦ f v.1)
    (i + 2, Sum.inl 2) (Ne.symm hne)
  rw [G7Graph_degree_inl] at hsum
  have hlt := ((isLocallyOptimal_iff G7Graph (fun v ↦ f v.1)).mp hc (i + 2, Sum.inl 2)).2
    (f (i + 1)) (Ne.symm hne)
  dsimp only at hlt hsum
  omega

/-- A clique-constant coloring of `G7Graph` is locally optimal iff it is constant or a proper
coloring of `cycleGraph 5`. -/
lemma G7Graph_cliqueConst_isLocallyOptimal_iff {α : Type*} [DecidableEq α] (f : Fin 5 → α) :
    IsLocallyOptimal G7Graph (fun v : CliqueVertex ↦ f v.1) ↔
      (∀ i j : Fin 5, f i = f j) ∨ (∀ i : Fin 5, f i ≠ f (i + 1)) := by
  constructor
  · intro hc
    by_cases hprop : ∀ i : Fin 5, f i ≠ f (i + 1)
    · exact Or.inr hprop
    · left; push Not at hprop; obtain ⟨i₀, hi₀⟩ := hprop
      have h1 : f (i₀ + 2) = f (i₀ + 1) := G7Graph_lo_eq_step hc i₀ hi₀
      have h2 : f (i₀ + 3) = f (i₀ + 2) := by
        simpa [add_assoc] using G7Graph_lo_eq_step hc (i₀ + 1) (by rw [add_assoc]; exact h1.symm)
      have h3 : f (i₀ + 4) = f (i₀ + 3) := by
        simpa [add_assoc] using G7Graph_lo_eq_step hc (i₀ + 2) (by rw [add_assoc]; exact h2.symm)
      have hall : ∀ d : Fin 5, f (i₀ + d) = f i₀ := fun d ↦ by
        fin_cases d <;> simp [hi₀.symm, h1, h2, h3]
      intro a b
      rw [← sub_add_cancel a i₀, add_comm, hall, ← sub_add_cancel b i₀, add_comm, hall]
  · rintro (hconst | hprop)
    · rw [show (fun v : CliqueVertex ↦ f v.1) = fun _ ↦ f 0 from funext fun v ↦ hconst v.1 0]
      exact isLocallyOptimal_const G7Graph_degree_pos (f 0)
    · rw [isLocallyOptimal_iff]
      rintro ⟨i, j | ⟨⟩⟩
      · have hge4 : 4 ≤ colorCount G7Graph (fun v ↦ f v.1) (i, Sum.inl j) (f i) := by
          rw [colorCount_eq_card_univ_filter]
          conv_lhs => rw [← G7Graph_adj_in_clique i j]
          refine Finset.card_le_card fun w hw ↦ ?_
          simp only [mem_filter, mem_univ, true_and] at hw ⊢
          exact ⟨hw.1, congrArg f hw.2⟩
        refine ⟨by dsimp only; omega, fun γ hγ ↦ ?_⟩
        let a : Fin 5 := if j.val < 2 then i + 1 else i - 2
        let k' : Fin 5 := if f a = γ then a else a + 1
        have hk'_ne : k' ≠ i := by
          have hne := G7Graph_k'_ne i j
          dsimp [k']; split_ifs
          · exact hne.1
          · exact hne.2
        have hle2 : colorCount G7Graph (fun v ↦ f v.1) (i, Sum.inl j) γ ≤ 2 := by
          rw [colorCount_eq_card_univ_filter]
          refine (Finset.card_le_card fun w hw ↦ ?_).trans
            (G7Graph_adj_out_clique_le_two i j k' hk'_ne)
          simp only [mem_filter, mem_univ, true_and] at hw ⊢
          refine ⟨hw.1, ?_⟩
          have hwi : w.1 ≠ i := fun h ↦ hγ (hw.2.symm.trans (congrArg f h))
          have hpair : w.1 = a ∨ w.1 = a + 1 := by
            rcases G7Graph_out_cliques i j w hwi hw.1 with ⟨hj2, hk⟩ | ⟨hj2, hk⟩
            · dsimp [a]; simp only [hj2, ite_true]; simpa [add_assoc] using hk
            · dsimp [a]; simp only [show ¬ j.val < 2 by omega, ite_false]
              rcases hk with hk1 | hk1
              · right; rw [hk1, show (2 : Fin 5) = 1 + 1 from rfl, ← sub_sub, sub_add_cancel]
              · left; exact hk1
          dsimp [k']; split_ifs with ha
          · exact hpair.resolve_right fun h ↦ hprop a (ha.trans (h ▸ hw.2.symm))
          · exact hpair.resolve_left fun h ↦ ha (h ▸ hw.2)
        dsimp only at *; omega
      · have hpos : 0 < colorCount G7Graph (fun v ↦ f v.1) (i, Sum.inr ()) (f i) := by
          rw [colorCount_ext_eq G7Graph_adj_inr, Finset.card_pos]
          exact ⟨0, mem_filter.mpr ⟨mem_univ 0, rfl⟩⟩
        have hz : ∀ γ ≠ f i, colorCount G7Graph (fun v ↦ f v.1) (i, Sum.inr ()) γ = 0 :=
          fun γ hγ ↦ by
            rw [colorCount_ext_eq G7Graph_adj_inr, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
            exact hγ hj.symm
        exact ⟨hpos, fun γ hγ ↦ by rw [hz γ hγ]; exact hpos⟩

/-- Strict-gridlock `k`-colorings of `G7Graph` correspond bijectively to proper `k`-colorings
of the 5-cycle `cycleGraph 5` (`main.tex:599-605`). -/
noncomputable def sgSet_G7Graph_equiv_cycleColoring (k : ℕ) :
    sgSet G7Graph k ≃ (cycleGraph 5).Coloring (Fin k) where
  toFun c := Coloring.mk (fun i ↦ c.1 (i, Sum.inr ())) fun {u v} huv ↦ by
    have hsg := (isStrictGridlock_iff G7Graph c.1).mp (mem_sgSet.mp c.2)
    have hc_eq : ∀ w : CliqueVertex, c.1 w = c.1 (w.1, Sum.inr ()) :=
      fun w ↦ G7Graph_clique_monochromatic hsg.1 w.1 w.2 (Sum.inr ())
    have hc_lo : IsLocallyOptimal G7Graph (fun w : CliqueVertex ↦ c.1 (w.1, Sum.inr ())) := by
      simpa only [← hc_eq] using hsg.1
    rcases (G7Graph_cliqueConst_isLocallyOptimal_iff fun i ↦ c.1 (i, Sum.inr ())).mp hc_lo with
      hconst | hprop
    · obtain ⟨a, b, hab⟩ := hsg.2
      exact absurd ((hc_eq a).trans (hconst a.1 b.1) |>.trans (hc_eq b).symm) hab
    · rw [cycleGraph_adj] at huv
      rcases huv with h | h
      · have : u = v + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm 1 v)
        subst this; exact (hprop v).symm
      · have : v = u + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm 1 u)
        subst this; exact hprop u
  invFun C := ⟨fun v ↦ C v.1, by
    rw [mem_sgSet, isStrictGridlock_iff]
    have hprop : ∀ i : Fin 5, C i ≠ C (i + 1) :=
      fun i ↦ C.valid (by rw [cycleGraph_adj]; right; exact Fin.ext (by simp))
    refine ⟨(G7Graph_cliqueConst_isLocallyOptimal_iff C).mpr (Or.inr hprop),
      (0, Sum.inr ()), (1, Sum.inr ()), hprop 0⟩⟩
  left_inv c := by
    ext v
    exact congrArg Fin.val
      (G7Graph_clique_monochromatic ((isStrictGridlock_iff _ _).mp (mem_sgSet.mp c.2)).1
        v.1 (Sum.inr ()) v.2)
  right_inv _ := by ext i; rfl

private abbrev PathFun (n k : ℕ) :=
  {f : Fin (n + 1) → Fin k // ∀ i : Fin n, f i.castSucc ≠ f i.succ}

private abbrev CycleFun (n k : ℕ) :=
  {f : Fin (n + 2) → Fin k //
    (∀ i : Fin (n + 1), f i.castSucc ≠ f i.succ) ∧ f (Fin.last (n + 1)) ≠ f 0}

private lemma card_pathFun (n k : ℕ) : Fintype.card (PathFun n k) = k * (k - 1) ^ n := by
  induction n with
  | zero =>
    have e : PathFun 0 k ≃ Fin k :=
      { toFun := fun f ↦ f.1 0
        invFun := fun a ↦ ⟨fun _ ↦ a, fun i ↦ Fin.elim0 i⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
        right_inv := fun _ ↦ rfl }
    simp [Fintype.card_congr e]
  | succ n ih =>
    have e : PathFun (n + 1) k ≃ Σ g : PathFun n k, Finset.univ.erase (g.1 (Fin.last n)) :=
      { toFun := fun ⟨f, hf⟩ ↦
          ⟨⟨Fin.init f, fun i ↦ by simpa [Fin.init, Fin.castSucc_succ] using hf i.castSucc⟩,
            ⟨f (Fin.last (n + 1)), mem_erase.mpr
              ⟨(hf (Fin.last n)).symm, mem_univ _⟩⟩⟩
        invFun := fun ⟨⟨g, hg⟩, x⟩ ↦
          ⟨Fin.snoc g x.1, Fin.lastCases
            (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using (mem_erase.mp x.2).1.symm)
            (fun i ↦ by
              rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hg i)⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Fin.snoc_init_self f)
        right_inv := fun ⟨⟨g, _⟩, x⟩ ↦ by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_coe, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.sum_const, smul_eq_mul, ih]
    ring

private lemma card_cycleFun_zero (k : ℕ) : Fintype.card (CycleFun 0 k) = k * (k - 1) := by
  have e : CycleFun 0 k ≃ PathFun 1 k :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf.1⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f, hf, (hf 0).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_pathFun]; simp

private lemma card_cycleFun_succ (n k : ℕ) :
    Fintype.card (CycleFun (n + 1) k) + Fintype.card (CycleFun n k) =
      Fintype.card (PathFun (n + 2) k) := by
  classical
  let P := Finset.univ.filter fun f : Fin (n + 3) → Fin k ↦
    ∀ i : Fin (n + 2), f i.castSucc ≠ f i.succ
  have hsplit := Finset.card_filter_add_card_filter_not (s := P)
    (p := fun f ↦ f (Fin.last (n + 2)) ≠ f 0)
  have h1 : (P.filter fun f ↦ f (Fin.last (n + 2)) ≠ f 0).card =
      Fintype.card (CycleFun (n + 1) k) := by
    rw [Fintype.card_of_subtype (P.filter fun f ↦ f (Fin.last (n + 2)) ≠ f 0)]
    intro f; simp [P]
  have h2 : (P.filter fun f ↦ ¬ f (Fin.last (n + 2)) ≠ f 0).card =
      Fintype.card (CycleFun n k) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf ↦ (⟨Fin.init f,
      fun i ↦ by simpa [Fin.init, Fin.castSucc_succ] using
        (mem_filter.mp (mem_filter.mp hf).1).2 i.castSucc,
      by
        have h := mem_filter.mp hf
        have h0 := (mem_filter.mp h.1).2 (Fin.last (n + 1))
        have hlast : f (Fin.last (n + 2)) = f 0 := not_not.mp h.2
        simpa [Fin.init, hlast] using h0⟩ : CycleFun n k)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro f₁ hf₁ f₂ hf₂ h
      simp only [P, mem_filter, mem_univ, true_and, not_not, Subtype.mk.injEq] at hf₁ hf₂ h
      have h0 : f₁ 0 = f₂ 0 := by simpa [Fin.init, Fin.castSucc_zero] using congrFun h 0
      rw [← Fin.snoc_init_self f₁, ← Fin.snoc_init_self f₂, h, hf₁.2, hf₂.2, h0]
    · rintro ⟨g, hg⟩ _
      refine ⟨Fin.snoc g (g 0), ?_,
        Subtype.ext (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc])⟩
      simp only [P, mem_filter, mem_univ, true_and, not_not, Fin.snoc_last]
      refine ⟨Fin.lastCases ?_ fun i ↦ ?_, by simp⟩
      · simpa [Fin.snoc_last, Fin.snoc_castSucc] using hg.2
      · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg.1 i
  have hP : P.card = Fintype.card (PathFun (n + 2) k) := by
    rw [Fintype.card_of_subtype P]; intro f; simp [P]
  rw [h1, h2, hP] at hsplit; exact hsplit

private lemma cast_mul_sub_one_pow (k n : ℕ) (hn : 1 ≤ n) :
    ((k * (k - 1) ^ n : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) ^ n := by
  cases k with
  | zero => simp [zero_pow (by omega : n ≠ 0)]
  | succ k => push_cast; simp

/-- Chromatic count of `cycleGraph 5` in `Fin k` (`main.tex:604`):
`k * (k - 1)^4 - k * (k - 1)^3 + k * (k - 1) * (k - 2)` in `ℤ`, equal to
`k^5 - 5 * k^4 + 10 * k^3 - 10 * k^2 + 4 * k`. -/
theorem card_cycleGraph5_coloring (k : ℕ) :
    (Fintype.card ((cycleGraph 5).Coloring (Fin k)) : ℤ) =
      (k : ℤ) * ((k : ℤ) - 1) ^ 4 - (k : ℤ) * ((k : ℤ) - 1) ^ 3 +
        (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
  have eC5 : (cycleGraph 5).Coloring (Fin k) ≃ CycleFun 3 k :=
    { toFun := fun C ↦ ⟨C,
        fun i ↦ C.valid (by rw [cycleGraph_adj]; right; fin_cases i <;> decide),
        C.valid (by rw [cycleGraph_adj]; decide)⟩
      invFun := fun ⟨f, hf1, hf2⟩ ↦ Coloring.mk f fun {u v} huv ↦ by
        rw [cycleGraph_adj] at huv
        fin_cases u <;> fin_cases v
        all_goals try (exfalso; revert huv; decide)
        all_goals first
          | exact hf1 0 | exact (hf1 0).symm
          | exact hf1 1 | exact (hf1 1).symm
          | exact hf1 2 | exact (hf1 2).symm
          | exact hf1 3 | exact (hf1 3).symm
          | exact hf2 | exact hf2.symm
      left_inv _ := by ext i; rfl
      right_inv _ := by ext i; rfl }
  have h1 := card_cycleFun_succ 0 k
  have h2 := card_cycleFun_succ 1 k
  have h3 := card_cycleFun_succ 2 k
  rw [card_cycleFun_zero, card_pathFun] at h1
  rw [card_pathFun] at h2 h3
  simp only [Nat.reduceAdd] at h1 h2 h3
  have hnat : Fintype.card ((cycleGraph 5).Coloring (Fin k)) + k * (k - 1) ^ 3 +
      k * (k - 1) = k * (k - 1) ^ 4 + k * (k - 1) ^ 2 := by
    rw [Fintype.card_congr eC5]; omega
  have hcast := congrArg (Nat.cast (R := ℤ)) hnat
  have hc1 : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    simpa using cast_mul_sub_one_pow k 1 (by decide)
  simp only [Nat.cast_add, cast_mul_sub_one_pow k 4 (by decide),
    cast_mul_sub_one_pow k 3 (by decide), cast_mul_sub_one_pow k 2 (by decide), hc1] at hcast
  linarith

/-- Exact strict-gridlock count for `G7Graph` (`main.tex:604`). -/
theorem sgCount_G7Graph (k : ℕ) :
    (sgCount G7Graph k : ℤ) =
      (k : ℤ) ^ 5 - 5 * (k : ℤ) ^ 4 + 10 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
  rw [sgCount_def, ← Fintype.card_coe, Fintype.card_congr (sgSet_G7Graph_equiv_cycleColoring k),
    card_cycleGraph5_coloring]
  ring

/-- The strict-gridlock polynomial of `G7Graph` (`main.tex:529, 600`). -/
theorem sgPoly_G7Graph :
    sgPoly G7Graph = X ^ 5 - 5 * X ^ 4 + 10 * X ^ 3 - 10 * X ^ 2 + 4 * X := by
  have hlo : loPoly G7Graph = X ^ 5 - 5 * X ^ 4 + 10 * X ^ 3 - 10 * X ^ 2 + 5 * X := by
    refine (eq_loPoly_of_eval_eq G7Graph fun k ↦ ?_).symm
    have hadd := congrArg (Nat.cast (R := ℤ)) (sgCount_add_eq_loCount G7Graph_degree_pos k)
    push_cast at hadd
    have hsg := sgCount_G7Graph k
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
    omega
  rw [sgPoly_def, hlo]; ring

end G7Polynomial

section G9Polynomial

private lemma G9Graph_degree_pos (v : CliqueVertex) : 0 < G9Graph.degree v := by
  rcases v with ⟨k, j | ⟨⟩⟩
  · rw [G9Graph_degree_inl]; omega
  · rw [G9Graph_degree_inr]; omega

private lemma G9Graph_adj_in_clique (i : Fin 5) (j : Fin 4) :
    (Finset.univ.filter fun w : CliqueVertex ↦ G9Graph.Adj (i, Sum.inl j) w ∧ w.1 = i).card =
      4 := by
  revert i j; decide

private lemma G9Graph_out_neighbor_in_clique (i : Fin 5) (j : Fin 4) {k' : Fin 5}
    (hk' : k' ≠ i) : ∃ w : CliqueVertex, G9Graph.Adj (i, Sum.inl j) w ∧ w.1 = k' := by
  obtain ⟨j₂, hj₂, _⟩ := G9Graph_between_clique_unique hk'.symm j
  exact ⟨(k', Sum.inl j₂), hj₂, rfl⟩

/-- A clique-constant coloring of `G9Graph` is locally optimal iff it does not assign four
cliques one shared color and the fifth clique a different color (`main.tex:612`). -/
lemma G9Graph_cliqueConst_isLocallyOptimal_iff {α : Type*} [DecidableEq α] (f : Fin 5 → α) :
    IsLocallyOptimal G9Graph (fun v : CliqueVertex ↦ f v.1) ↔
      ¬ ∃ i : Fin 5, ∃ γ : α, γ ≠ f i ∧ ∀ j : Fin 5, j ≠ i → f j = γ := by
  constructor
  · rintro hc ⟨i, γ, hγ, hrest⟩
    have h4 : 4 ≤ colorCount G9Graph (fun v ↦ f v.1) (i, Sum.inl 0) γ := by
      rw [colorCount_eq_card_univ_filter]
      conv_lhs => rw [← G9Graph_out_card i 0]
      refine Finset.card_le_card fun w hw ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, hrest w.1 hw.2⟩
    have hsum := colorCount_add_colorCount_ne_le_degree G9Graph (fun v ↦ f v.1)
      (i, Sum.inl 0) hγ
    rw [G9Graph_degree_inl] at hsum
    have hlt := ((isLocallyOptimal_iff G9Graph (fun v ↦ f v.1)).mp hc (i, Sum.inl 0)).2 γ hγ
    dsimp only at hlt hsum
    omega
  · intro hnot
    rw [isLocallyOptimal_iff]
    rintro ⟨i, j | ⟨⟩⟩
    · have hge4 : 4 ≤ colorCount G9Graph (fun v ↦ f v.1) (i, Sum.inl j) (f i) := by
        rw [colorCount_eq_card_univ_filter]
        conv_lhs => rw [← G9Graph_adj_in_clique i j]
        refine Finset.card_le_card fun w hw ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact ⟨hw.1, congrArg f hw.2⟩
      refine ⟨by dsimp only; omega, fun γ hγ ↦ ?_⟩
      push Not at hnot
      obtain ⟨k', hk', hfk'⟩ := hnot i γ hγ
      obtain ⟨w₀, hw₀_adj, hw₀_k⟩ := G9Graph_out_neighbor_in_clique i j hk'
      have hsub : (Finset.univ.filter fun w : CliqueVertex ↦
          G9Graph.Adj (i, Sum.inl j) w ∧ f w.1 = γ) ⊆
          (Finset.univ.filter fun w : CliqueVertex ↦
            G9Graph.Adj (i, Sum.inl j) w ∧ w.1 ≠ i).erase w₀ := by
        intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
        refine mem_erase.mpr ⟨fun hwu ↦ hfk' (by rw [hwu, hw₀_k] at hw; exact hw.2),
          mem_filter.mpr ⟨mem_univ w, hw.1, fun hwi ↦ hγ (hw.2.symm.trans (congrArg f hwi))⟩⟩
      have hw₀_mem : w₀ ∈ Finset.univ.filter fun w : CliqueVertex ↦
          G9Graph.Adj (i, Sum.inl j) w ∧ w.1 ≠ i :=
        mem_filter.mpr ⟨mem_univ w₀, hw₀_adj, hw₀_k ▸ hk'⟩
      have hle3 : colorCount G9Graph (fun v ↦ f v.1) (i, Sum.inl j) γ ≤ 3 := by
        rw [colorCount_eq_card_univ_filter]
        exact (Finset.card_le_card hsub).trans_eq
          (by rw [Finset.card_erase_of_mem hw₀_mem, G9Graph_out_card i j])
      dsimp only at *; omega
    · have hpos : 0 < colorCount G9Graph (fun v ↦ f v.1) (i, Sum.inr ()) (f i) := by
        rw [colorCount_ext_eq G9Graph_adj_inr, Finset.card_pos]
        exact ⟨0, mem_filter.mpr ⟨mem_univ 0, rfl⟩⟩
      have hz : ∀ γ ≠ f i, colorCount G9Graph (fun v ↦ f v.1) (i, Sum.inr ()) γ = 0 :=
        fun γ hγ ↦ by
          rw [colorCount_ext_eq G9Graph_adj_inr, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
          exact hγ hj.symm
      exact ⟨hpos, fun γ hγ ↦ by rw [hz γ hγ]; exact hpos⟩

private lemma fin5_exists_ne_two (i₁ i₂ : Fin 5) : ∃ j : Fin 5, j ≠ i₁ ∧ j ≠ i₂ := by
  revert i₁ i₂; decide

private lemma erase_subtype_heq {k : ℕ} {γ₁ γ₂ a₁ a₂ : Fin k}
    {p₁ : a₁ ∈ Finset.univ.erase γ₁} {p₂ : a₂ ∈ Finset.univ.erase γ₂}
    (hγ : γ₁ = γ₂) (ha : a₁ = a₂) :
    HEq (⟨a₁, p₁⟩ : ↥(Finset.univ.erase γ₁)) (⟨a₂, p₂⟩ : ↥(Finset.univ.erase γ₂)) := by
  subst hγ ha; rfl

/-- Exact locally-optimal `k`-coloring count for `G9Graph` (`main.tex:612`). -/
theorem loCount_G9Graph (k : ℕ) :
    (loCount G9Graph k : ℤ) = (k : ℤ) ^ 5 - 5 * (k : ℤ) ^ 2 + 5 * (k : ℤ) := by
  classical
  let Bad := Finset.univ.filter fun f : Fin 5 → Fin k ↦
    ∃ i : Fin 5, ∃ γ : Fin k, γ ≠ f i ∧ ∀ j : Fin 5, j ≠ i → f j = γ
  have hlo_equiv : loSet G9Graph k ≃ {f : Fin 5 → Fin k // f ∉ Bad} :=
    { toFun := fun c ↦ ⟨fun i ↦ c.1 (i, Sum.inr ()), by
        have hc := mem_loSet.mp c.2
        have hmono : ∀ w : CliqueVertex, c.1 w = c.1 (w.1, Sum.inr ()) :=
          fun w ↦ G9Graph_clique_monochromatic hc w.1 w.2 (Sum.inr ())
        have hc' : IsLocallyOptimal G9Graph (fun w : CliqueVertex ↦ c.1 (w.1, Sum.inr ())) := by
          simpa only [← hmono] using hc
        simp only [Bad, mem_filter, mem_univ, true_and]
        exact (G9Graph_cliqueConst_isLocallyOptimal_iff _).mp hc'⟩
      invFun := fun f ↦ ⟨fun v ↦ f.1 v.1, by
        rw [mem_loSet, G9Graph_cliqueConst_isLocallyOptimal_iff]
        have hf := f.2
        simpa only [Bad, mem_filter, mem_univ, true_and] using hf⟩
      left_inv := fun c ↦ by
        ext v
        exact congrArg Fin.val
          (G9Graph_clique_monochromatic (mem_loSet.mp c.2) v.1 (Sum.inr ()) v.2)
      right_inv := fun f ↦ by ext i; rfl }
  have hbad_equiv : Bad ≃ Σ (_ : Fin 5) (γ : Fin k), Finset.univ.erase γ :=
    { toFun := fun f ↦
        have hex : ∃ i : Fin 5, ∃ γ : Fin k, γ ≠ f.1 i ∧ ∀ j : Fin 5, j ≠ i → f.1 j = γ :=
          (mem_filter.mp f.2).2
        let i := Classical.choose hex
        let γ := Classical.choose (Classical.choose_spec hex)
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        ⟨i, γ, ⟨f.1 i, mem_erase.mpr ⟨hspec.1.symm, mem_univ _⟩⟩⟩
      invFun := fun ⟨i, γ, α⟩ ↦
        ⟨fun j ↦ if j = i then α.1 else γ, mem_filter.mpr ⟨mem_univ _,
          ⟨i, γ, by simpa [eq_comm] using (mem_erase.mp α.2).1,
            fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj⟩⟩⟩
      left_inv := fun f ↦ by
        ext j
        set hex : ∃ i : Fin 5, ∃ γ : Fin k, γ ≠ f.1 i ∧ ∀ j : Fin 5, j ≠ i → f.1 j = γ :=
          (mem_filter.mp f.2).2
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        dsimp only; split_ifs with hj
        · subst hj; rfl
        · exact congrArg Fin.val (hspec.2 j hj).symm
      right_inv := fun ⟨i, γ, α⟩ ↦ by
        set f : Fin 5 → Fin k := fun j ↦ if j = i then α.1 else γ
        have hex : ∃ i' : Fin 5, ∃ γ' : Fin k, γ' ≠ f i' ∧ ∀ j : Fin 5, j ≠ i' → f j = γ' :=
          ⟨i, γ, by simpa [f, eq_comm] using (mem_erase.mp α.2).1,
            fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj⟩
        set i' := Classical.choose hex
        set γ' := Classical.choose (Classical.choose_spec hex)
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        obtain ⟨j₀, hj₀1, hj₀2⟩ := fin5_exists_ne_two i i'
        have hγ_eq : γ' = γ := by
          calc γ' = f j₀ := (hspec.2 j₀ hj₀2).symm
            _ = γ := ite_eq_right_iff.mpr fun h ↦ absurd h hj₀1
        have hi_eq : i' = i := by
          by_contra hne
          have hfi' : f i' = γ := ite_eq_right_iff.mpr fun h ↦ absurd h hne
          exact hspec.1 (hγ_eq.trans hfi'.symm)
        refine Sigma.ext hi_eq (heq_of_eq (Sigma.ext hγ_eq ?_))
        refine erase_subtype_heq hγ_eq ?_
        have hi' : Classical.choose hex = i := hi_eq
        simp only [f, hi', ↓reduceIte] }
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 5 → Fin k))) (p := fun f ↦ f ∈ Bad)
  have hlo_card : loCount G9Graph k =
      ((Finset.univ : Finset (Fin 5 → Fin k)).filter fun f ↦ f ∉ Bad).card := by
    rw [loCount_def, ← Fintype.card_coe, Fintype.card_congr hlo_equiv, Fintype.card_of_subtype]
    intro f; simp
  have hbad_card : ((Finset.univ : Finset (Fin 5 → Fin k)).filter fun f ↦ f ∈ Bad).card =
      5 * k * (k - 1) := by
    have heq : ((Finset.univ : Finset (Fin 5 → Fin k)).filter fun f ↦ f ∈ Bad) = Bad := by
      ext f; simp
    rw [heq, ← Fintype.card_coe, Fintype.card_congr hbad_equiv]
    simp only [Fintype.card_sigma, Fintype.card_coe, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
    ring
  have htot : (Finset.univ : Finset (Fin 5 → Fin k)).card = k ^ 5 := by simp
  rw [← hlo_card, hbad_card, htot, mul_assoc 5 k (k - 1), ← pow_one (k - 1)] at hsplit
  have hcast := congrArg (Nat.cast (R := ℤ)) hsplit
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_mul_sub_one_pow k 1 (by decide),
    pow_one, Nat.cast_pow] at hcast
  linarith

/-- Exact strict-gridlock `k`-coloring count for `G9Graph` (`main.tex:608`). -/
theorem sgCount_G9Graph (k : ℕ) :
    (sgCount G9Graph k : ℤ) = (k : ℤ) ^ 5 - 5 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
  have hadd := congrArg (Nat.cast (R := ℤ)) (sgCount_add_eq_loCount G9Graph_degree_pos k)
  push_cast at hadd
  have hlo := loCount_G9Graph k
  linarith

/-- The strict-gridlock polynomial of `G9Graph` (`main.tex:529, 608`). -/
theorem sgPoly_G9Graph :
    sgPoly G9Graph = X ^ 5 - 5 * X ^ 2 + 4 * X := by
  have hlo : loPoly G9Graph = X ^ 5 - 5 * X ^ 2 + 5 * X := by
    refine (eq_loPoly_of_eval_eq G9Graph fun k ↦ ?_).symm
    have := loCount_G9Graph k
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
    omega
  rw [sgPoly_def, hlo]; ring

end G9Polynomial

section ComparisonAndWitnesses

/-- For every `k : ℕ`, `G9Graph` has at least as many strict-gridlock `k`-colorings as `G7Graph`
(Section 4, `main.tex:529`). -/
theorem sgCount_G7Graph_le_G9Graph (k : ℕ) : sgCount G7Graph k ≤ sgCount G9Graph k := by
  have hdiff : (sgCount G9Graph k : ℤ) - (sgCount G7Graph k : ℤ) =
      5 * (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 := by
    rw [sgCount_G9Graph, sgCount_G7Graph]; ring
  have hnonneg : (0 : ℤ) ≤ 5 * (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 := by positivity
  omega

/-- For `k ≥ 2`, `G9Graph` has strictly more strict-gridlock `k`-colorings than `G7Graph`
(Section 4, `main.tex:529`). -/
theorem sgCount_G7Graph_lt_G9Graph {k : ℕ} (hk : 2 ≤ k) :
    sgCount G7Graph k < sgCount G9Graph k := by
  have hdiff : (sgCount G9Graph k : ℤ) - (sgCount G7Graph k : ℤ) =
      5 * (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 := by
    rw [sgCount_G9Graph, sgCount_G7Graph]; ring
  have hk1 : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hpos : (0 : ℤ) < 5 * (k : ℤ) ^ 2 * ((k : ℤ) - 1) ^ 2 := by positivity
  omega

/-- For `k = 2`, `G7Graph` has `0` strict-gridlock colorings (Section 4, `main.tex:529`). -/
theorem sgCount_G7Graph_two : sgCount G7Graph 2 = 0 := by
  have h := sgCount_G7Graph 2; norm_num at h; omega

/-- For `k = 2`, `G9Graph` has `20` strict-gridlock colorings (Section 4, `main.tex:529`). -/
theorem sgCount_G9Graph_two : sgCount G9Graph 2 = 20 := by
  have h := sgCount_G9Graph 2; norm_num at h; omega

/-- Non-vacuity witness: explicit strict-gridlock `2`-coloring of `G9Graph`. -/
theorem G9Graph_strictGridlock_two_witness :
    ∃ c : CliqueVertex → Fin 2, IsStrictGridlock G9Graph c := by
  let f : Fin 5 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  refine ⟨fun v ↦ f v.1, ?_⟩
  rw [isStrictGridlock_iff, G9Graph_cliqueConst_isLocallyOptimal_iff]
  refine ⟨?_, (0, Sum.inr ()), (2, Sum.inr ()), by decide⟩
  rintro ⟨i, γ, hγ, hrest⟩
  fin_cases i
  · have h := (hrest 1 (by decide)).trans (hrest 2 (by decide)).symm; simp [f] at h
  · have h := (hrest 0 (by decide)).trans (hrest 2 (by decide)).symm; simp [f] at h
  · have h := (hrest 0 (by decide)).trans (hrest 3 (by decide)).symm; simp [f] at h
  · have h := (hrest 0 (by decide)).trans (hrest 2 (by decide)).symm; simp [f] at h
  · have h := (hrest 0 (by decide)).trans (hrest 2 (by decide)).symm; simp [f] at h

/-- Non-vacuity: `G9Graph` admits strict-gridlock `2`-colorings (`0 < sgCount G9Graph 2`). -/
theorem G9Graph_sgCount_two_pos : 0 < sgCount G9Graph 2 := by
  obtain ⟨c, hc⟩ := G9Graph_strictGridlock_two_witness
  rw [sgCount_def, Finset.card_pos]
  exact ⟨c, mem_sgSet.mpr hc⟩

/-- Non-vacuity witness: explicit strict-gridlock `3`-coloring of `G7Graph`. -/
theorem G7Graph_strictGridlock_three_witness :
    ∃ c : CliqueVertex → Fin 3, IsStrictGridlock G7Graph c := by
  let f : Fin 5 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
  refine ⟨fun v ↦ f v.1, ?_⟩
  rw [isStrictGridlock_iff, G7Graph_cliqueConst_isLocallyOptimal_iff]
  exact ⟨Or.inr fun i ↦ by fin_cases i <;> decide,
    (0, Sum.inr ()), (1, Sum.inr ()), by decide⟩

/-- Non-vacuity: `G7Graph` admits strict-gridlock `3`-colorings (`0 < sgCount G7Graph 3`). -/
theorem G7Graph_sgCount_three_pos : 0 < sgCount G7Graph 3 := by
  obtain ⟨c, hc⟩ := G7Graph_strictGridlock_three_witness
  rw [sgCount_def, Finset.card_pos]
  exact ⟨c, mem_sgSet.mpr hc⟩

end ComparisonAndWitnesses

end

end Papers.arxiv_2603_18289
