module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Berge

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for $3$-Uniform Berge-$K_4$ Saturation

This module introduces the core definitions and structural characterizations for $3$-uniform
Berge-$K_4$-saturated hypergraphs (`arXiv:2601.18455v1`) on top of `TauCeti.UniformHypergraph`
and `PaperLib.Combinatorics.Hypergraph.Berge`, proved under standard Lean axioms.

## Main declarations

- **Berge-$K_4$ pattern & good/bad pairs**: `Papers.arxiv_2601_18455.bergeK4Graph`,
  `Papers.arxiv_2601_18455.bergeK4MinusEdge`, `Papers.arxiv_2601_18455.IsGoodPair`,
  `Papers.arxiv_2601_18455.IsBadPair`,
  `Papers.arxiv_2601_18455.containsBerge_bergeK4Graph_iff_exists_core`,
  `Papers.arxiv_2601_18455.containsBerge_bergeK4Graph_card_edges_ge`,
  `Papers.arxiv_2601_18455.five_le_bergeSaturationNumber`,
  `Papers.arxiv_2601_18455.insertEdge_containsBerge_bergeK4Graph_iff`,
  `Papers.arxiv_2601_18455.isBergeSaturated_bergeK4Graph_iff`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 1.1 (Definitions and notations):
  `bergeK4Graph`, `IsGoodPair`, `IsBadPair`.
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Berge-$K_4$ graph and minus-one-edge graph -/

section Graphs

/-- The complete graph $K_4$ on `Fin 4`. -/
@[expose] def bergeK4Graph : SimpleGraph (Fin 4) := ⊤

/-- Definitional unfolding of `bergeK4Graph`. -/
lemma bergeK4Graph_def : bergeK4Graph = (⊤ : SimpleGraph (Fin 4)) := rfl

/-- Two vertices of `bergeK4Graph` are adjacent iff they are distinct. -/
@[simp, grind =] lemma bergeK4Graph_adj {i j : Fin 4} : bergeK4Graph.Adj i j ↔ i ≠ j := Iff.rfl

/-- Decidability of adjacency in `bergeK4Graph`. -/
instance instDecidableRelBergeK4GraphAdj : DecidableRel bergeK4Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

/-- `bergeK4Graph` is nonempty (not `⊥`). -/
lemma bergeK4Graph_ne_bot : bergeK4Graph ≠ ⊥ := by
  intro h
  have hadj : bergeK4Graph.Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- `bergeK4Graph` has `6` edges. -/
theorem bergeK4Graph_card_edgeSet : Fintype.card bergeK4Graph.edgeSet = 6 := by
  decide

/-- The graph $K_4 - e$ on `Fin 4` obtained by removing the edge `s(0, 1)` from $K_4$. -/
@[expose] def bergeK4MinusEdge : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ s(i, j) ≠ s(0, 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `bergeK4MinusEdge`. -/
lemma bergeK4MinusEdge_def {i j : Fin 4} :
    bergeK4MinusEdge.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s(0, 1) := Iff.rfl

/-- Adjacency characterization of `bergeK4MinusEdge`. -/
@[simp, grind =] lemma bergeK4MinusEdge_adj_iff {i j : Fin 4} :
    bergeK4MinusEdge.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s(0, 1) := Iff.rfl

/-- Decidability of adjacency in `bergeK4MinusEdge`. -/
instance instDecidableRelBergeK4MinusEdgeAdj : DecidableRel bergeK4MinusEdge.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ s(i, j) ≠ s(0, 1)))

/-- `bergeK4MinusEdge` has `5` edges. -/
theorem bergeK4MinusEdge_card_edgeSet :
    Fintype.card bergeK4MinusEdge.edgeSet = 5 := by
  decide

end Graphs

/-! ### Explicit Berge-$K_4$ characterization -/

section CoreCharacterization

variable {V : Type*}

private def pairEdgeFin4 (i j : Fin 4) (hij : i ≠ j) : bergeK4Graph.edgeSet :=
  ⟨s(i, j), bergeK4Graph.mem_edgeSet.mpr (bergeK4Graph_adj.mpr hij)⟩

private lemma inj_vec4 {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hEq
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hEq hab | exact absurd hEq.symm hab
    | exact absurd hEq hac | exact absurd hEq.symm hac
    | exact absurd hEq had | exact absurd hEq.symm had
    | exact absurd hEq hbc | exact absurd hEq.symm hbc
    | exact absurd hEq hbd | exact absurd hEq.symm hbd
    | exact absurd hEq hcd | exact absurd hEq.symm hcd

private lemma inj_vec6 {α : Type*} {e₁ e₂ e₃ e₄ e₅ e₆ : α}
    (d₁ : e₁ ≠ e₂) (d₂ : e₁ ≠ e₃) (d₃ : e₁ ≠ e₄) (d₄ : e₁ ≠ e₅) (d₅ : e₁ ≠ e₆)
    (d₆ : e₂ ≠ e₃) (d₇ : e₂ ≠ e₄) (d₈ : e₂ ≠ e₅) (d₉ : e₂ ≠ e₆)
    (d₁₀ : e₃ ≠ e₄) (d₁₁ : e₃ ≠ e₅) (d₁₂ : e₃ ≠ e₆)
    (d₁₃ : e₄ ≠ e₅) (d₁₄ : e₄ ≠ e₆) (d₁₅ : e₅ ≠ e₆) :
    Function.Injective ![e₁, e₂, e₃, e₄, e₅, e₆] := by
  intro i j hEq
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hEq d₁ | exact absurd hEq.symm d₁
    | exact absurd hEq d₂ | exact absurd hEq.symm d₂
    | exact absurd hEq d₃ | exact absurd hEq.symm d₃
    | exact absurd hEq d₄ | exact absurd hEq.symm d₄
    | exact absurd hEq d₅ | exact absurd hEq.symm d₅
    | exact absurd hEq d₆ | exact absurd hEq.symm d₆
    | exact absurd hEq d₇ | exact absurd hEq.symm d₇
    | exact absurd hEq d₈ | exact absurd hEq.symm d₈
    | exact absurd hEq d₉ | exact absurd hEq.symm d₉
    | exact absurd hEq d₁₀ | exact absurd hEq.symm d₁₀
    | exact absurd hEq d₁₁ | exact absurd hEq.symm d₁₁
    | exact absurd hEq d₁₂ | exact absurd hEq.symm d₁₂
    | exact absurd hEq d₁₃ | exact absurd hEq.symm d₁₃
    | exact absurd hEq d₁₄ | exact absurd hEq.symm d₁₄
    | exact absurd hEq d₁₅ | exact absurd hEq.symm d₁₅

private def idxK4 (p : Sym2 (Fin 4)) : Fin 6 :=
  if p = s(0, 1) then 0
  else if p = s(0, 2) then 1
  else if p = s(0, 3) then 2
  else if p = s(1, 2) then 3
  else if p = s(1, 3) then 4
  else 5

private lemma idxK4_inj : ∀ p ∈ bergeK4Graph.edgeSet, ∀ q ∈ bergeK4Graph.edgeSet,
    idxK4 p = idxK4 q → p = q := by
  intro p hp q hq
  refine Sym2.ind (fun a c hac ↦ Sym2.ind (fun d e hde ↦ ?_) q hq) p hp
  have hac' : a ≠ c := bergeK4Graph.mem_edgeSet.mp hac
  have hde' : d ≠ e := bergeK4Graph.mem_edgeSet.mp hde
  revert a c d e hac' hde'
  decide

private lemma bergeK4Graph_edgeSet_cases (p : bergeK4Graph.edgeSet) :
    p.1 = s(0, 1) ∨ p.1 = s(0, 2) ∨ p.1 = s(0, 3) ∨
      p.1 = s(1, 2) ∨ p.1 = s(1, 3) ∨ p.1 = s(2, 3) := by
  rcases p with ⟨p, hp⟩
  refine Sym2.ind (fun a c hac ↦ ?_) p hp
  have hac' : a ≠ c := bergeK4Graph.mem_edgeSet.mp hac
  revert a c hac'
  decide

/-- `H` contains a Berge-$K_4$ iff there exist `4` distinct vertices and `6` pairwise distinct
hyperedges of `H` covering all `6` pairs of the `4` vertices. -/
theorem containsBerge_bergeK4Graph_iff_exists_core {H : UniformHypergraph 3 V} :
    H.ContainsBerge bergeK4Graph ↔
      ∃ v₀ v₁ v₂ v₃ : V,
        v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        ∃ e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : H.edges,
          e₀₁ ≠ e₀₂ ∧ e₀₁ ≠ e₀₃ ∧ e₀₁ ≠ e₁₂ ∧ e₀₁ ≠ e₁₃ ∧ e₀₁ ≠ e₂₃ ∧
          e₀₂ ≠ e₀₃ ∧ e₀₂ ≠ e₁₂ ∧ e₀₂ ≠ e₁₃ ∧ e₀₂ ≠ e₂₃ ∧
          e₀₃ ≠ e₁₂ ∧ e₀₃ ≠ e₁₃ ∧ e₀₃ ≠ e₂₃ ∧
          e₁₂ ≠ e₁₃ ∧ e₁₂ ≠ e₂₃ ∧ e₁₃ ≠ e₂₃ ∧
          v₀ ∈ e₀₁.1 ∧ v₁ ∈ e₀₁.1 ∧ v₀ ∈ e₀₂.1 ∧ v₂ ∈ e₀₂.1 ∧
          v₀ ∈ e₀₃.1 ∧ v₃ ∈ e₀₃.1 ∧ v₁ ∈ e₁₂.1 ∧ v₂ ∈ e₁₂.1 ∧
          v₁ ∈ e₁₃.1 ∧ v₃ ∈ e₁₃.1 ∧ v₂ ∈ e₂₃.1 ∧ v₃ ∈ e₂₃.1 := by
  rw [containsBerge_iff]
  constructor
  · rintro ⟨b⟩
    refine ⟨b.toVert 0, b.toVert 1, b.toVert 2, b.toVert 3,
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      b.toEdge (pairEdgeFin4 0 1 (by decide)),
      b.toEdge (pairEdgeFin4 0 2 (by decide)),
      b.toEdge (pairEdgeFin4 0 3 (by decide)),
      b.toEdge (pairEdgeFin4 1 2 (by decide)),
      b.toEdge (pairEdgeFin4 1 3 (by decide)),
      b.toEdge (pairEdgeFin4 2 3 (by decide)), ?_⟩
    have hinj := b.toEdge.injective
    refine ⟨fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _)⟩
  · rintro ⟨v₀, v₁, v₂, v₃, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃,
      e₀₁, e₀₂, e₀₃, e₁₂, e₁₃, e₂₃,
      d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁, d₁₂, d₁₃, d₁₄, d₁₅,
      m₀₁l, m₀₁r, m₀₂l, m₀₂r, m₀₃l, m₀₃r, m₁₂l, m₁₂r, m₁₃l, m₁₃r, m₂₃l, m₂₃r⟩
    let fv : Fin 4 → V := ![v₀, v₁, v₂, v₃]
    have hfv : Function.Injective fv := inj_vec4 h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃
    let fe : bergeK4Graph.edgeSet → H.edges :=
      fun p ↦ ![e₀₁, e₀₂, e₀₃, e₁₂, e₁₃, e₂₃] (idxK4 p.1)
    have hfe : Function.Injective fe := fun p q hEq ↦
      Subtype.ext (idxK4_inj p.1 p.2 q.1 q.2
        (inj_vec6 d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ d₁₁ d₁₂ d₁₃ d₁₄ d₁₅ hEq))
    refine ⟨{ toVert := ⟨fv, hfv⟩, toEdge := ⟨fe, hfe⟩, mem_toEdge := ?_ }⟩
    intro p w hw
    rcases bergeK4Graph_edgeSet_cases p with hp | hp | hp | hp | hp | hp
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4 s(0, 1) = 0 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₀₁l | exact m₀₁r
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4 s(0, 2) = 1 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₀₂l | exact m₀₂r
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4 s(0, 3) = 2 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₀₃l | exact m₀₃r
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4 s(1, 2) = 3 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₁₂l | exact m₁₂r
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4 s(1, 3) = 4 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₁₃l | exact m₁₃r
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4 s(2, 3) = 5 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₂₃l | exact m₂₃r

/-- Any `3`-uniform hypergraph containing a Berge-$K_4$ has at least `6` hyperedges. -/
theorem containsBerge_bergeK4Graph_card_edges_ge {H : UniformHypergraph 3 V}
    (h : H.ContainsBerge bergeK4Graph) : 6 ≤ #H.edges := by
  rcases containsBerge_iff.mp h with ⟨b⟩
  rw [← bergeK4Graph_card_edgeSet, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective b.toEdge b.toEdge.injective

/-- Every Berge-$K_4$-saturated `3`-graph on `Fin n` with `5 ≤ n` has at least `5` hyperedges. -/
theorem card_edges_ge_five_of_isBergeSaturated {n : ℕ} (hn : 5 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hsat : H.IsBergeSaturated bergeK4Graph) :
    5 ≤ #H.edges := by
  by_contra hlt
  push Not at hlt
  have hlt_choose : #H.edges < n.choose 3 := by
    have h10 : 10 ≤ n.choose 3 :=
      (show (5 : ℕ).choose 3 = 10 by decide) ▸ Nat.choose_le_choose 3 hn
    omega
  have hne : ((univ : Finset (Fin n)).powersetCard 3 \ H.edges).Nonempty := by
    apply card_pos.mp
    have hsub := H.edges_subset_powersetCard
    rw [card_sdiff_of_subset hsub, card_powersetCard, card_univ, Fintype.card_fin]
    omega
  rcases hne with ⟨e, he⟩
  rcases mem_sdiff.mp he with ⟨he3, hnot⟩
  have hcard : #e = 3 := (mem_powersetCard.mp he3).2
  have h6 : 6 ≤ #(H.insertEdge e hcard).edges :=
    containsBerge_bergeK4Graph_card_edges_ge ((isBergeSaturated_iff.mp hsat).2 e hcard hnot)
  have hins : #(H.insertEdge e hcard).edges ≤ #H.edges + 1 := by
    rw [insertEdge_def]
    exact card_insert_le e H.edges
  omega

/-- For every `n ≥ 5`, `5 ≤ bergeSaturationNumber 3 n bergeK4Graph`. -/
theorem five_le_bergeSaturationNumber {n : ℕ} (hn : 5 ≤ n) :
    5 ≤ bergeSaturationNumber 3 n bergeK4Graph := by
  rw [bergeSaturationNumber_def]
  rcases exists_isBergeSaturated_of_ne_bot bergeK4Graph_ne_bot 3 n with ⟨H₀, hsat₀⟩
  refine le_csInf ⟨#H₀.edges, H₀, hsat₀, rfl⟩ ?_
  rintro _ ⟨H, hsat, rfl⟩
  exact card_edges_ge_five_of_isBergeSaturated hn hsat

end CoreCharacterization

/-! ### Good pairs, bad pairs, and saturation bridge -/

section GoodBadPairs

variable {V V' : Type*}

/-- A pair `(u, v)` of vertices in `H` is **good** if adding `{u, v}` creates a Berge-$K_4$
(equivalently, `u ≠ v` and there exist `2` other vertices `x, y` and `5` distinct hyperedges of
`H` covering the remaining `5` pairs of `{u, v, x, y}`). -/
def IsGoodPair (H : UniformHypergraph 3 V) (u v : V) : Prop :=
  ∃ b : BergeCopy bergeK4MinusEdge H, b.toVert 0 = u ∧ b.toVert 1 = v

/-- Definitional unfolding of `IsGoodPair H u v`. -/
lemma isGoodPair_def (H : UniformHypergraph 3 V) (u v : V) :
    IsGoodPair H u v = ∃ b : BergeCopy bergeK4MinusEdge H, b.toVert 0 = u ∧ b.toVert 1 = v := by
  rfl

/-- Logical characterization of `IsGoodPair H u v`. -/
@[grind =] lemma isGoodPair_iff {H : UniformHypergraph 3 V} {u v : V} :
    IsGoodPair H u v ↔ ∃ b : BergeCopy bergeK4MinusEdge H, b.toVert 0 = u ∧ b.toVert 1 = v := by
  rfl

/-- Vertices of a good pair are distinct. -/
lemma IsGoodPair.ne {H : UniformHypergraph 3 V} {u v : V} (h : IsGoodPair H u v) : u ≠ v := by
  rcases h with ⟨b, rfl, rfl⟩
  exact fun heq ↦ absurd (b.toVert.injective heq) (by decide)

/-- Goodness of a pair is symmetric. -/
lemma IsGoodPair.symm {H : UniformHypergraph 3 V} {u v : V} (h : IsGoodPair H u v) :
    IsGoodPair H v u := by
  rcases h with ⟨b, hu, hv⟩
  let swap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hadj : ∀ i j : Fin 4, bergeK4MinusEdge.Adj (swap01 i) (swap01 j) ↔
      bergeK4MinusEdge.Adj i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hmap_mem : ∀ {p : Sym2 (Fin 4)},
      p ∈ bergeK4MinusEdge.edgeSet → p.map swap01 ∈ bergeK4MinusEdge.edgeSet := by
    intro p hp
    refine Sym2.ind (fun a c hab ↦ ?_) p hp
    exact bergeK4MinusEdge.mem_edgeSet.mpr ((hadj a c).mpr (bergeK4MinusEdge.mem_edgeSet.mp hab))
  let eEdge : bergeK4MinusEdge.edgeSet ≃ bergeK4MinusEdge.edgeSet :=
    { toFun := fun p ↦ ⟨p.1.map swap01, hmap_mem p.2⟩
      invFun := fun p ↦ ⟨p.1.map swap01, hmap_mem p.2⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (by dsimp; rw [Sym2.map_map]; simp [swap01])
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (by dsimp; rw [Sym2.map_map]; simp [swap01]) }
  refine ⟨{ toVert := swap01.toEmbedding.trans b.toVert
            toEdge := eEdge.toEmbedding.trans b.toEdge
            mem_toEdge := fun p w hw ↦
              b.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, rfl⟩) }, ?_, ?_⟩
  · simpa [swap01] using hv
  · simpa [swap01] using hu

/-- Symmetry equivalence for `IsGoodPair`. -/
lemma isGoodPair_comm {H : UniformHypergraph 3 V} {u v : V} :
    IsGoodPair H u v ↔ IsGoodPair H v u :=
  ⟨IsGoodPair.symm, IsGoodPair.symm⟩

/-- Goodness is monotone under hyperedge inclusion. -/
lemma IsGoodPair.mono_edges {H H' : UniformHypergraph 3 V} {u v : V}
    (h : IsGoodPair H u v) (hsub : H.edges ⊆ H'.edges) : IsGoodPair H' u v := by
  rcases h with ⟨b, hu, hv⟩
  refine ⟨{ toVert := b.toVert
            toEdge := ⟨fun p ↦ ⟨(b.toEdge p).1, hsub (b.toEdge p).2⟩,
              fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
            mem_toEdge := fun p _ hw ↦ b.mem_toEdge p hw }, hu, hv⟩

/-- Hypergraph isomorphisms preserve `IsGoodPair`. -/
theorem isGoodPair_iso_iff {H₁ : UniformHypergraph 3 V} {H₂ : UniformHypergraph 3 V'}
    (eH : H₁.Iso H₂) {u v : V} : IsGoodPair H₁ u v ↔ IsGoodPair H₂ (eH u) (eH v) := by
  constructor
  · rintro ⟨b, hu, hv⟩
    refine ⟨{ toVert := b.toVert.trans eH.toEquiv.toEmbedding
              toEdge :=
                { toFun := fun p ↦
                    ⟨(b.toEdge p).1.map eH.toEquiv.toEmbedding,
                      eH.map_mem_edges_iff.mpr (b.toEdge p).2⟩
                  inj' := fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext
                    (Finset.map_injective eH.toEquiv.toEmbedding (Subtype.mk.inj hEq))) }
              mem_toEdge := fun p _ hw ↦ mem_map.mpr ⟨b.toVert _, b.mem_toEdge p hw, rfl⟩ },
      by simp [hu], by simp [hv]⟩
  · rintro ⟨b, hu, hv⟩
    refine ⟨{ toVert := b.toVert.trans eH.symm.toEquiv.toEmbedding
              toEdge :=
                { toFun := fun p ↦
                    ⟨(b.toEdge p).1.map eH.symm.toEquiv.toEmbedding,
                      eH.symm.map_mem_edges_iff.mpr (b.toEdge p).2⟩
                  inj' := fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext
                    (Finset.map_injective eH.symm.toEquiv.toEmbedding (Subtype.mk.inj hEq))) }
              mem_toEdge := fun p _ hw ↦ mem_map.mpr ⟨b.toVert _, b.mem_toEdge p hw, rfl⟩ },
      by dsimp; rw [hu, Iso.symm_toEquiv, ← Iso.coe_toEquiv eH, Equiv.symm_apply_apply],
      by dsimp; rw [hv, Iso.symm_toEquiv, ← Iso.coe_toEquiv eH, Equiv.symm_apply_apply]⟩

private lemma inj_vec5 {α : Type*} {e₁ e₂ e₃ e₄ e₅ : α}
    (d₁ : e₁ ≠ e₂) (d₂ : e₁ ≠ e₃) (d₃ : e₁ ≠ e₄) (d₄ : e₁ ≠ e₅)
    (d₅ : e₂ ≠ e₃) (d₆ : e₂ ≠ e₄) (d₇ : e₂ ≠ e₅)
    (d₈ : e₃ ≠ e₄) (d₉ : e₃ ≠ e₅) (d₁₀ : e₄ ≠ e₅) :
    Function.Injective ![e₁, e₂, e₃, e₄, e₅] := by
  intro i j hEq
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hEq d₁ | exact absurd hEq.symm d₁
    | exact absurd hEq d₂ | exact absurd hEq.symm d₂
    | exact absurd hEq d₃ | exact absurd hEq.symm d₃
    | exact absurd hEq d₄ | exact absurd hEq.symm d₄
    | exact absurd hEq d₅ | exact absurd hEq.symm d₅
    | exact absurd hEq d₆ | exact absurd hEq.symm d₆
    | exact absurd hEq d₇ | exact absurd hEq.symm d₇
    | exact absurd hEq d₈ | exact absurd hEq.symm d₈
    | exact absurd hEq d₉ | exact absurd hEq.symm d₉
    | exact absurd hEq d₁₀ | exact absurd hEq.symm d₁₀

private def idxK4Minus (p : Sym2 (Fin 4)) : Fin 5 :=
  if p = s(0, 2) then 0
  else if p = s(0, 3) then 1
  else if p = s(1, 2) then 2
  else if p = s(1, 3) then 3
  else 4

private lemma idxK4Minus_inj : ∀ p ∈ bergeK4MinusEdge.edgeSet, ∀ q ∈ bergeK4MinusEdge.edgeSet,
    idxK4Minus p = idxK4Minus q → p = q := by
  intro p hp q hq
  refine Sym2.ind (fun a c hac ↦ Sym2.ind (fun d e hde ↦ ?_) q hq) p hp
  have hac' := bergeK4MinusEdge_adj_iff.mp (bergeK4MinusEdge.mem_edgeSet.mp hac)
  have hde' := bergeK4MinusEdge_adj_iff.mp (bergeK4MinusEdge.mem_edgeSet.mp hde)
  revert a c d e hac' hde'
  decide

private lemma bergeK4MinusEdge_edgeSet_cases (p : bergeK4MinusEdge.edgeSet) :
    p.1 = s(0, 2) ∨ p.1 = s(0, 3) ∨ p.1 = s(1, 2) ∨ p.1 = s(1, 3) ∨ p.1 = s(2, 3) := by
  rcases p with ⟨p, hp⟩
  refine Sym2.ind (fun a c hac ↦ ?_) p hp
  have hac' := bergeK4MinusEdge_adj_iff.mp (bergeK4MinusEdge.mem_edgeSet.mp hac)
  revert a c hac'
  decide

/-- Explicit characterization of `IsGoodPair H u v` via `2` core partners and `5` pairwise
distinct hyperedges of `H`. -/
theorem isGoodPair_iff_explicit {H : UniformHypergraph 3 V} {u v : V} :
    IsGoodPair H u v ↔
      u ≠ v ∧ ∃ x y : V, x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧
        ∃ e₁₃ e₁₄ e₂₃ e₂₄ e₃₄ : H.edges,
          e₁₃ ≠ e₁₄ ∧ e₁₃ ≠ e₂₃ ∧ e₁₃ ≠ e₂₄ ∧ e₁₃ ≠ e₃₄ ∧
          e₁₄ ≠ e₂₃ ∧ e₁₄ ≠ e₂₄ ∧ e₁₄ ≠ e₃₄ ∧
          e₂₃ ≠ e₂₄ ∧ e₂₃ ≠ e₃₄ ∧ e₂₄ ≠ e₃₄ ∧
          u ∈ e₁₃.1 ∧ x ∈ e₁₃.1 ∧ u ∈ e₁₄.1 ∧ y ∈ e₁₄.1 ∧
          v ∈ e₂₃.1 ∧ x ∈ e₂₃.1 ∧ v ∈ e₂₄.1 ∧ y ∈ e₂₄.1 ∧
          x ∈ e₃₄.1 ∧ y ∈ e₃₄.1 := by
  constructor
  · rintro ⟨b, rfl, rfl⟩
    refine ⟨fun h ↦ absurd (b.toVert.injective h) (by decide), b.toVert 2, b.toVert 3,
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      fun h ↦ absurd (b.toVert.injective h) (by decide),
      b.toEdge ⟨s(0, 2), bergeK4MinusEdge.mem_edgeSet.mpr (by decide)⟩,
      b.toEdge ⟨s(0, 3), bergeK4MinusEdge.mem_edgeSet.mpr (by decide)⟩,
      b.toEdge ⟨s(1, 2), bergeK4MinusEdge.mem_edgeSet.mpr (by decide)⟩,
      b.toEdge ⟨s(1, 3), bergeK4MinusEdge.mem_edgeSet.mpr (by decide)⟩,
      b.toEdge ⟨s(2, 3), bergeK4MinusEdge.mem_edgeSet.mpr (by decide)⟩, ?_⟩
    have hinj := b.toEdge.injective
    refine ⟨fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      fun h ↦ absurd (hinj h) (by decide), fun h ↦ absurd (hinj h) (by decide),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _),
      b.mem_toEdge _ (Sym2.mem_mk_left _ _), b.mem_toEdge _ (Sym2.mem_mk_right _ _)⟩
  · rintro ⟨huv, x, y, hxu, hxv, hyu, hyv, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
      d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀,
      m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
    let fv : Fin 4 → V := ![u, v, x, y]
    have hfv : Function.Injective fv := inj_vec4 huv hxu.symm hyu.symm hxv.symm hyv.symm hxy
    let fe : bergeK4MinusEdge.edgeSet → H.edges :=
      fun p ↦ ![e₁₃, e₁₄, e₂₃, e₂₄, e₃₄] (idxK4Minus p.1)
    have hfe : Function.Injective fe := fun p q hEq ↦
      Subtype.ext (idxK4Minus_inj p.1 p.2 q.1 q.2
        (inj_vec5 d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ hEq))
    refine ⟨{ toVert := ⟨fv, hfv⟩, toEdge := ⟨fe, hfe⟩, mem_toEdge := ?_ }, rfl, rfl⟩
    intro p w hw
    rcases bergeK4MinusEdge_edgeSet_cases p with hp | hp | hp | hp | hp
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4Minus s(0, 2) = 0 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₁ | exact m₂
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4Minus s(0, 3) = 1 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₃ | exact m₄
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4Minus s(1, 2) = 2 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₅ | exact m₆
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4Minus s(1, 3) = 3 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₇ | exact m₈
    · rw [hp] at hw
      simp only [Function.Embedding.coeFn_mk, fe, hp, show idxK4Minus s(2, 3) = 4 by decide]
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | exact m₉ | exact m₁₀

/-- A pair `(u, v)` of distinct vertices in `H` is **bad** if it is not good. -/
def IsBadPair (H : UniformHypergraph 3 V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ IsGoodPair H u v

/-- Definitional unfolding of `IsBadPair H u v`. -/
lemma isBadPair_def (H : UniformHypergraph 3 V) (u v : V) :
    IsBadPair H u v = (u ≠ v ∧ ¬ IsGoodPair H u v) := by rfl

/-- Logical characterization of `IsBadPair H u v`. -/
@[grind =] lemma isBadPair_iff {H : UniformHypergraph 3 V} {u v : V} :
    IsBadPair H u v ↔ u ≠ v ∧ ¬ IsGoodPair H u v := by rfl

/-- Vertices of a bad pair are distinct. -/
lemma IsBadPair.ne {H : UniformHypergraph 3 V} {u v : V} (h : IsBadPair H u v) : u ≠ v :=
  (isBadPair_iff.mp h).1

/-- A bad pair is not good. -/
lemma IsBadPair.not_isGoodPair {H : UniformHypergraph 3 V} {u v : V} (h : IsBadPair H u v) :
    ¬ IsGoodPair H u v := (isBadPair_iff.mp h).2

/-- Badness of a pair is symmetric. -/
lemma IsBadPair.symm {H : UniformHypergraph 3 V} {u v : V} (h : IsBadPair H u v) :
    IsBadPair H v u :=
  isBadPair_iff.mpr ⟨h.ne.symm, fun hg ↦ h.not_isGoodPair hg.symm⟩

/-- Symmetry equivalence for `IsBadPair`. -/
lemma isBadPair_comm {H : UniformHypergraph 3 V} {u v : V} :
    IsBadPair H u v ↔ IsBadPair H v u :=
  ⟨IsBadPair.symm, IsBadPair.symm⟩

/-- Every pair of distinct vertices is either good or bad. -/
lemma isGoodPair_or_isBadPair (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    IsGoodPair H u v ∨ IsBadPair H u v := by
  by_cases hg : IsGoodPair H u v
  · exact Or.inl hg
  · exact Or.inr ⟨huv, hg⟩

/-- Hypergraph isomorphisms preserve `IsBadPair`. -/
theorem isBadPair_iso_iff {H₁ : UniformHypergraph 3 V} {H₂ : UniformHypergraph 3 V'}
    (eH : H₁.Iso H₂) {u v : V} : IsBadPair H₁ u v ↔ IsBadPair H₂ (eH u) (eH v) :=
  and_congr (EquivLike.injective eH).ne_iff.symm (not_congr (isGoodPair_iso_iff eH))

/-- In a Berge-$K_4$-free $3$-graph `H`, adding a missing `3`-edge `e` creates a Berge-$K_4$ iff
some pair of distinct vertices of `e` is good in `H`. -/
theorem insertEdge_containsBerge_bergeK4Graph_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree bergeK4Graph) {e : Finset V} (he : #e = 3) (hnot : e ∉ H.edges) :
    (H.insertEdge e he).ContainsBerge bergeK4Graph ↔
      ∃ u ∈ e, ∃ v ∈ e, IsGoodPair H u v := by
  rw [containsBerge_iff]
  constructor
  · rintro ⟨b⟩
    have hex_e : ∃ p : bergeK4Graph.edgeSet, (b.toEdge p).1 = e := by
      by_contra hno
      push Not at hno
      have hinH : ∀ p : bergeK4Graph.edgeSet, (b.toEdge p).1 ∈ H.edges := fun p ↦ by
        have hp := mem_insertEdge_edges_iff.mp (b.toEdge p).2
        exact hp.elim (fun hEq ↦ absurd hEq (hno p)) id
      let b' : BergeCopy bergeK4Graph H :=
        { toVert := b.toVert
          toEdge := ⟨fun p ↦ ⟨(b.toEdge p).1, hinH p⟩,
            fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
          mem_toEdge := fun p _ hw ↦ b.mem_toEdge p hw }
      exact (isBergeFree_iff.mp hfree) (containsBerge_iff.mpr ⟨b'⟩)
    rcases hex_e with ⟨⟨p, hp⟩, hp_eq⟩
    refine Sym2.ind (fun i j hij hp_eq' ↦ ?_) p hp hp_eq
    have hij' : i ≠ j := bergeK4Graph.mem_edgeSet.mp hij
    have hu : b.toVert i ∈ e := by
      have hm := b.mem_toEdge ⟨s(i, j), hij⟩ (Sym2.mem_mk_left _ _)
      rwa [hp_eq'] at hm
    have hv : b.toVert j ∈ e := by
      have hm := b.mem_toEdge ⟨s(i, j), hij⟩ (Sym2.mem_mk_right _ _)
      rwa [hp_eq'] at hm
    refine ⟨b.toVert i, hu, b.toVert j, hv, isGoodPair_iff.mpr ?_⟩
    have hex_kl : ∀ i j : Fin 4, i ≠ j →
        ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by decide
    rcases hex_kl i j hij' with ⟨k, l, hki, hkj, hli, hlj, hkl⟩
    let σFun : Fin 4 → Fin 4 := ![i, j, k, l]
    have hσInj : Function.Injective σFun :=
      inj_vec4 hij' hki.symm hli.symm hkj.symm hlj.symm hkl
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσInj)
    have hmap_mem : ∀ q ∈ bergeK4MinusEdge.edgeSet, q.map σ ∈ bergeK4Graph.edgeSet := by
      intro q hq
      refine Sym2.ind (fun a c hac ↦ ?_) q hq
      exact bergeK4Graph.mem_edgeSet.mpr (σ.injective.ne
        (bergeK4MinusEdge_adj_iff.mp (bergeK4MinusEdge.mem_edgeSet.mp hac)).1)
    have hinH' : ∀ q : bergeK4MinusEdge.edgeSet,
        (b.toEdge ⟨q.1.map σ, hmap_mem q.1 q.2⟩).1 ∈ H.edges := by
      rintro ⟨q, hq⟩
      refine Sym2.ind (fun a c hac ↦ ?_) q hq
      have hab' := bergeK4MinusEdge_adj_iff.mp (bergeK4MinusEdge.mem_edgeSet.mp hac)
      have hne01 : s(σ a, σ c) ≠ s(i, j) := by
        have hs : s(σ 0, σ 1) = s(i, j) := by simp [σ, σFun]
        rw [← hs]
        intro hEq
        exact hab'.2 (Sym2.map.injective σ.injective hEq)
      have hmem := mem_insertEdge_edges_iff.mp
        (b.toEdge ⟨s(σ a, σ c), bergeK4Graph.mem_edgeSet.mpr (σ.injective.ne hab'.1)⟩).2
      refine hmem.elim (fun hEq ↦ ?_) id
      have hEqEdge := b.toEdge.injective (Subtype.ext (hEq.trans hp_eq'.symm))
      exact absurd (congrArg Subtype.val hEqEdge) hne01
    let bMinus : BergeCopy bergeK4MinusEdge H :=
      { toVert := σ.toEmbedding.trans b.toVert
        toEdge :=
          { toFun := fun q ↦ ⟨(b.toEdge ⟨q.1.map σ, hmap_mem q.1 q.2⟩).1, hinH' q⟩
            inj' := fun q₁ q₂ hEq ↦ by
              have h1 := b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))
              exact Subtype.ext (Sym2.map.injective σ.injective (congrArg Subtype.val h1)) }
        mem_toEdge := fun q w hw ↦ b.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, rfl⟩) }
    exact ⟨bMinus, by simp [bMinus, σ, σFun], by simp [bMinus, σ, σFun]⟩
  · rintro ⟨u, hu, v, hv, hgp⟩
    rcases isGoodPair_iff.mp hgp with ⟨b, rfl, rfl⟩
    have hnot_in : ∀ q : bergeK4MinusEdge.edgeSet, (b.toEdge q).1 ≠ e := fun q hEq ↦
      hnot (hEq ▸ (b.toEdge q).2)
    have hminus : ∀ p ∈ bergeK4Graph.edgeSet, p ≠ s(0, 1) → p ∈ bergeK4MinusEdge.edgeSet := by
      intro p hp hne
      refine Sym2.ind (fun a c hac hne' ↦ ?_) p hp hne
      exact bergeK4MinusEdge.mem_edgeSet.mpr (bergeK4MinusEdge_adj_iff.mpr
        ⟨bergeK4Graph.mem_edgeSet.mp hac, hne'⟩)
    let fe : bergeK4Graph.edgeSet → (H.insertEdge e he).edges := fun p ↦
      if hp : p.1 = s(0, 1) then ⟨e, mem_insertEdge_edges_iff.mpr (Or.inl rfl)⟩
      else ⟨(b.toEdge ⟨p.1, hminus p.1 p.2 hp⟩).1,
        mem_insertEdge_edges_iff.mpr (Or.inr (b.toEdge _).2)⟩
    have hfe : Function.Injective fe := by
      intro p₁ p₂ hEq
      by_cases h1 : p₁.1 = s(0, 1) <;> by_cases h2 : p₂.1 = s(0, 1)
      · exact Subtype.ext (h1.trans h2.symm)
      · simp only [fe, h1, h2, ↓reduceDIte] at hEq
        exact absurd (Subtype.mk.inj hEq).symm (hnot_in _)
      · simp only [fe, h1, h2, ↓reduceDIte] at hEq
        exact absurd (Subtype.mk.inj hEq) (hnot_in _)
      · simp only [fe, h1, h2, ↓reduceDIte] at hEq
        have h3 := b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))
        exact Subtype.ext (Subtype.mk.inj h3)
    refine ⟨{ toVert := b.toVert, toEdge := ⟨fe, hfe⟩, mem_toEdge := ?_ }⟩
    intro p w hw
    simp only [Function.Embedding.coeFn_mk]
    by_cases hp : p.1 = s(0, 1)
    · simp only [fe, hp, ↓reduceDIte]
      rcases Sym2.mem_iff.mp (hp ▸ hw) with rfl | rfl
      · exact hu
      · exact hv
    · simp only [fe, hp, ↓reduceDIte]
      exact b.mem_toEdge ⟨p.1, hminus p.1 p.2 hp⟩ hw

/-- Characterization of Berge-$K_4$ saturation in terms of good pairs. -/
theorem isBergeSaturated_bergeK4Graph_iff [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsBergeSaturated bergeK4Graph ↔
      H.IsBergeFree bergeK4Graph ∧
        ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∉ H.edges →
          IsGoodPair H a b ∨ IsGoodPair H b c ∨ IsGoodPair H a c := by
  rw [isBergeSaturated_iff]
  constructor
  · rintro ⟨hfree, hsat⟩
    refine ⟨hfree, fun a b c hab hbc hac hnot ↦ ?_⟩
    have hcard : #({a, b, c} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    have hC := (insertEdge_containsBerge_bergeK4Graph_iff hfree hcard hnot).mp
      (hsat {a, b, c} hcard hnot)
    rcases hC with ⟨u, hu, v, hv, huv⟩
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv.ne
    · exact Or.inl huv
    · exact Or.inr (Or.inr huv)
    · exact Or.inl huv.symm
    · exact absurd rfl huv.ne
    · exact Or.inr (Or.inl huv)
    · exact Or.inr (Or.inr huv.symm)
    · exact Or.inr (Or.inl huv.symm)
    · exact absurd rfl huv.ne
  · rintro ⟨hfree, hgood⟩
    refine ⟨hfree, fun e he hnot ↦ ?_⟩
    rcases card_eq_three.mp he with ⟨a, b, c, hab, hac, hbc, rfl⟩
    rw [insertEdge_containsBerge_bergeK4Graph_iff hfree he hnot]
    rcases hgood a b c hab hbc hac hnot with h | h | h
    · exact ⟨a, by simp, b, by simp, h⟩
    · exact ⟨b, by simp, c, by simp, h⟩
    · exact ⟨a, by simp, c, by simp, h⟩

/-- In a Berge-$K_4$-saturated `3`-graph, every non-edge `{a, b, c}` contains a good pair. -/
lemma exists_isGoodPair_of_notMem_saturated [DecidableEq V] {H : UniformHypergraph 3 V}
    (hsat : H.IsBergeSaturated bergeK4Graph) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hnot : {a, b, c} ∉ H.edges) :
    IsGoodPair H a b ∨ IsGoodPair H b c ∨ IsGoodPair H a c :=
  (isBergeSaturated_bergeK4Graph_iff.mp hsat).2 a b c hab hbc hac hnot

end GoodBadPairs

end Papers.arxiv_2601_18455
