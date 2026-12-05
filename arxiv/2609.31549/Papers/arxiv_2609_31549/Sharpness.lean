module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Observations
import Mathlib.Data.Fin.VecNotation

/-!
# Shift-Chain Sharpness Counterexamples and Figure 1 Witnesses

This module formalizes the sharpness counterexamples showing that `2`- and `3`-shift-chains are
not always properly `2`-colorable (`triangleShiftChain` and `smithNineVertexShiftChain`), as well
as positive and negative illustrative witnesses from Figure 1 of the source paper
(`figOneShiftChain` and its `3`-coordinate projection, and `figOneNonChain`).

## Main declarations

- **Figure 1 witnesses**:
  - `Papers.arxiv_2609_31549.UniformChain.figOneShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.isShiftChain_figOneShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.card_edges_figOneShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.card_edges_coordProj_figOneShiftChain`: the
    `6`-vertex, `5`-edge `4`-shift-chain of Figure 1(a) and its `4`-edge projection onto
    `{0, 1, 2}`.
  - `Papers.arxiv_2609_31549.UniformChain.figOneNonChain`,
    `Papers.arxiv_2609_31549.UniformChain.not_isShiftChain_figOneNonChain`: the `7`-vertex,
    `2`-edge non-shift-chain of Figure 1(b) witnessing incomparability.
- **Sharpness counterexamples (`r = 2, 3`)**:
  - `Papers.arxiv_2609_31549.UniformChain.triangleShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.isShiftChain_triangleShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.not_isTwoColorable_triangleShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.isColorable_three_triangleShiftChain`:
    `K₃` on `Fin 3`.
  - `Papers.arxiv_2609_31549.UniformChain.smithNineVertexShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.isShiftChain_smithNineVertexShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.not_isTwoColorable_smithNineVertexShiftChain`,
    `Papers.arxiv_2609_31549.UniformChain.isColorable_three_smithNineVertexShiftChain`:
    Smith's `9`-vertex, `11`-edge `3`-shift-chain on `Fin 9`.

## Source correspondence

Coverage of `main.tex`:
- Figure 1(a)-(b):
  `Papers.arxiv_2609_31549.UniformChain.figOneShiftChain`,
  `Papers.arxiv_2609_31549.UniformChain.card_edges_coordProj_figOneShiftChain`,
  `Papers.arxiv_2609_31549.UniformChain.figOneNonChain`,
  `Papers.arxiv_2609_31549.UniformChain.not_isShiftChain_figOneNonChain`.
- Optimal uniformity bound `r = 2, 3` sharpness: `UniformChain.triangleShiftChain`,
  `Papers.arxiv_2609_31549.UniformChain.not_isTwoColorable_triangleShiftChain`,
  `Papers.arxiv_2609_31549.UniformChain.smithNineVertexShiftChain`,
  `Papers.arxiv_2609_31549.UniformChain.not_isTwoColorable_smithNineVertexShiftChain`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_31549

open Hypergraph
open TauCeti (UniformHypergraph)

namespace UniformChain

section SharpnessCounterexamples

private lemma card_pair_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    #({a, b} : Finset (Fin n)) = 2 := Finset.card_pair (ne_of_lt hab)

private lemma orderEmbOfFin_pair_of_lt {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : #({a, b} : Finset (Fin n)) = 2) :
    (({a, b} : Finset (Fin n)).orderEmbOfFin hcard : Fin 2 → Fin n) = ![a, b] := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun i ↦ by fin_cases i <;> simp) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all

private lemma card_triple_of_lt {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    #({a, b, c} : Finset (Fin n)) = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc)]),
    Finset.card_pair (ne_of_lt hbc)]

private lemma orderEmbOfFin_triple_of_lt {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (hcard : #({a, b, c} : Finset (Fin n)) = 3) :
    (({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard : Fin 3 → Fin n) = ![a, b, c] := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun i ↦ by fin_cases i <;> simp) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [hab.trans hbc]

private lemma card_quad_of_lt {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    #({a, b, c, d} : Finset (Fin n)) = 4 := by
  rw [Finset.card_insert_of_notMem
      (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt ((hab.trans hbc).trans hcd)]),
    card_triple_of_lt hbc hcd]

private lemma orderEmbOfFin_quad_of_lt {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcard : #({a, b, c, d} : Finset (Fin n)) = 4) :
    (({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hcard : Fin 4 → Fin n) = ![a, b, c, d] := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun i ↦ by fin_cases i <;> simp) fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp_all [hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd]

private lemma map_first_three_quad {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcard : #({a, b, c, d} : Finset (Fin n)) = 4) :
    ({0, 1, 2} : Finset (Fin 4)).map
        (({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hcard).toEmbedding =
      {a, b, c} := by
  have hord := congrFun (orderEmbOfFin_quad_of_lt hab hbc hcd hcard)
  have h0 : ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hcard 0 = a := hord 0
  have h1 : ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := hord 1
  have h2 : ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hcard 2 = c := hord 2
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · simp at hi
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
    · exact ⟨2, Or.inr (Or.inr rfl), h2⟩

private lemma edgeLt_triple_of_lt {n : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hab₁ : a₁ < b₁) (hbc₁ : b₁ < c₁) (hab₂ : a₂ < b₂) (hbc₂ : b₂ < c₂)
    (hc₁ : #({a₁, b₁, c₁} : Finset (Fin n)) = 3)
    (hc₂ : #({a₂, b₂, c₂} : Finset (Fin n)) = 3)
    (hle : a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂) (hlt : a₁ < a₂ ∨ b₁ < b₂ ∨ c₁ < c₂) :
    EdgeLt ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂} hc₁ hc₂ := by
  rw [edgeLt_iff_edgeLe_and_exists_lt]
  have h1 := congrFun (orderEmbOfFin_triple_of_lt hab₁ hbc₁ hc₁)
  have h2 := congrFun (orderEmbOfFin_triple_of_lt hab₂ hbc₂ hc₂)
  refine ⟨edgeLe_iff.mpr fun i ↦ match i with
      | 0 => by simpa [h1 0, h2 0] using hle.1
      | 1 => by simpa [h1 1, h2 1] using hle.2.1
      | 2 => by simpa [h1 2, h2 2] using hle.2.2, ?_⟩
  rcases hlt with ha | hb | hc
  exacts [⟨0, by simpa [h1 0, h2 0] using ha⟩, ⟨1, by simpa [h1 1, h2 1] using hb⟩,
    ⟨2, by simpa [h1 2, h2 2] using hc⟩]

private lemma edgeLt_quad_of_lt {n : ℕ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin n}
    (hab₁ : a₁ < b₁) (hbc₁ : b₁ < c₁) (hcd₁ : c₁ < d₁)
    (hab₂ : a₂ < b₂) (hbc₂ : b₂ < c₂) (hcd₂ : c₂ < d₂)
    (hc₁ : #({a₁, b₁, c₁, d₁} : Finset (Fin n)) = 4)
    (hc₂ : #({a₂, b₂, c₂, d₂} : Finset (Fin n)) = 4)
    (hle : a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ ∧ d₁ ≤ d₂)
    (hlt : a₁ < a₂ ∨ b₁ < b₂ ∨ c₁ < c₂ ∨ d₁ < d₂) :
    EdgeLt ({a₁, b₁, c₁, d₁} : Finset (Fin n)) {a₂, b₂, c₂, d₂} hc₁ hc₂ := by
  rw [edgeLt_iff_edgeLe_and_exists_lt]
  have h1 := congrFun (orderEmbOfFin_quad_of_lt hab₁ hbc₁ hcd₁ hc₁)
  have h2 := congrFun (orderEmbOfFin_quad_of_lt hab₂ hbc₂ hcd₂ hc₂)
  refine ⟨edgeLe_iff.mpr fun i ↦ match i with
      | 0 => by simpa [h1 0, h2 0] using hle.1
      | 1 => by simpa [h1 1, h2 1] using hle.2.1
      | 2 => by simpa [h1 2, h2 2] using hle.2.2.1
      | 3 => by simpa [h1 3, h2 3] using hle.2.2.2, ?_⟩
  rcases hlt with ha | hb | hc | hd
  exacts [⟨0, by simpa [h1 0, h2 0] using ha⟩, ⟨1, by simpa [h1 1, h2 1] using hb⟩,
    ⟨2, by simpa [h1 2, h2 2] using hc⟩, ⟨3, by simpa [h1 3, h2 3] using hd⟩]

/-! ### Figure 1 illustrative shift-chain and non-shift-chain witnesses -/

private def figOneEdgeVec : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 2, 4}
  | 2 => {0, 2, 3, 4}
  | 3 => {1, 2, 3, 5}
  | 4 => {2, 3, 4, 5}

private lemma figOneEdgeVec_card (i : Fin 5) : #(figOneEdgeVec i) = 4 := by
  fin_cases i <;> exact card_quad_of_lt (by decide) (by decide) (by decide)

private lemma figOneEdgeVec_step (k : Fin 4) :
    EdgeLt (figOneEdgeVec ⟨k.1, by omega⟩) (figOneEdgeVec ⟨k.1 + 1, by omega⟩)
      (figOneEdgeVec_card _) (figOneEdgeVec_card _) := by
  fin_cases k <;>
    exact edgeLt_quad_of_lt (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (by decide) (by decide)

private lemma figOneEdgeVec_strictMono {i j : Fin 5} (hij : i < j) :
    EdgeLt (figOneEdgeVec i) (figOneEdgeVec j) (figOneEdgeVec_card i) (figOneEdgeVec_card j) := by
  obtain ⟨b, hb⟩ := j
  induction b with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ m ih =>
    have hm : m < 5 := Nat.lt_of_succ_lt hb
    have hstep := figOneEdgeVec_step ⟨m, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Fin.lt_def.mp hij) with hlt | heq
    · exact (ih hm (Fin.lt_def.mpr hlt)).trans hstep
    · obtain rfl : i = ⟨m, hm⟩ := Fin.ext heq; exact hstep

private lemma figOneEdgeVec_injective : Function.Injective figOneEdgeVec := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ((figOneEdgeVec_strictMono hlt).ne hij).elim
  · rfl
  · exact ((figOneEdgeVec_strictMono hgt).ne hij.symm).elim

/-- The `6`-vertex, `5`-edge `4`-shift-chain of Figure 1(a) (`0`-indexed rendering of
`{{1,2,3,4}, {1,2,3,5}, {1,3,4,5}, {2,3,4,6}, {3,4,5,6}}`). -/
@[expose]
def figOneShiftChain : UniformHypergraph 4 (Fin 6) where
  edges := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 2, 3, 4}, {1, 2, 3, 5}, {2, 3, 4, 5}}
  edge_card := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      exact card_quad_of_lt (by decide) (by decide) (by decide)

lemma figOneShiftChain_def :
    figOneShiftChain.edges =
      {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 2, 3, 4}, {1, 2, 3, 5}, {2, 3, 4, 5}} := rfl

private lemma figOneShiftChain_edges_eq_image :
    figOneShiftChain.edges = Finset.univ.image figOneEdgeVec := by
  ext e
  simp only [figOneShiftChain_def, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [figOneEdgeVec]⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

@[simp]
theorem card_edges_figOneShiftChain : #figOneShiftChain.edges = 5 := by
  rw [figOneShiftChain_edges_eq_image, Finset.card_image_of_injective _ figOneEdgeVec_injective,
    Finset.card_univ, Fintype.card_fin]

/-- `figOneShiftChain` is a `4`-shift-chain. -/
theorem isShiftChain_figOneShiftChain : IsShiftChain figOneShiftChain := by
  rw [isShiftChain_iff]
  intro e he f hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (figOneShiftChain_edges_eq_image ▸ he)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (figOneShiftChain_edges_eq_image ▸ hf)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl (figOneEdgeVec_strictMono hlt).edgeLe
  · exact Or.inl (EdgeLe.refl _ _)
  · exact Or.inr (figOneEdgeVec_strictMono hgt).edgeLe

/-- Projecting `figOneShiftChain` onto its first three coordinates `{0, 1, 2}` yields a
`3`-shift-chain with `4` distinct edges (`{0, 1, 2}`, `{0, 2, 3}`, `{1, 2, 3}`, `{2, 3, 4}`). -/
theorem card_edges_coordProj_figOneShiftChain :
    #(coordProj (r' := 3) figOneShiftChain ({0, 1, 2} : Finset (Fin 4)) (by decide)).edges = 4 ∧
      IsShiftChain
        (coordProj (r' := 3) figOneShiftChain ({0, 1, 2} : Finset (Fin 4)) (by decide)) := by
  let I : Finset (Fin 4) := {0, 1, 2}
  have hI : #I = 3 := by decide
  refine ⟨?_, isShiftChain_figOneShiftChain.coordProj I hI⟩
  have hproj_eq : (coordProj figOneShiftChain I hI).edges =
      ({{0, 1, 2}, {0, 2, 3}, {1, 2, 3}, {2, 3, 4}} : Finset (Finset (Fin 6))) := by
    ext f
    rw [mem_coordProj_edges_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      simp only [figOneShiftChain_def, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [show I = ({0, 1, 2} : Finset (Fin 4)) from rfl,
          map_first_three_quad (by decide) (by decide) (by decide)]; decide
      · rw [show I = ({0, 1, 2} : Finset (Fin 4)) from rfl,
          map_first_three_quad (by decide) (by decide) (by decide)]; decide
      · rw [show I = ({0, 1, 2} : Finset (Fin 4)) from rfl,
          map_first_three_quad (by decide) (by decide) (by decide)]; decide
      · rw [show I = ({0, 1, 2} : Finset (Fin 4)) from rfl,
          map_first_three_quad (by decide) (by decide) (by decide)]; decide
      · rw [show I = ({0, 1, 2} : Finset (Fin 4)) from rfl,
          map_first_three_quad (by decide) (by decide) (by decide)]; decide
    · intro hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · refine ⟨{0, 1, 2, 3}, by simp [figOneShiftChain_def], ?_⟩
        exact map_first_three_quad (a := (0 : Fin 6)) (by decide) (by decide) (by decide)
          (figOneShiftChain.edge_card _ (by simp [figOneShiftChain_def]))
      · refine ⟨{0, 2, 3, 4}, by simp [figOneShiftChain_def], ?_⟩
        exact map_first_three_quad (a := (0 : Fin 6)) (by decide) (by decide) (by decide)
          (figOneShiftChain.edge_card _ (by simp [figOneShiftChain_def]))
      · refine ⟨{1, 2, 3, 5}, by simp [figOneShiftChain_def], ?_⟩
        exact map_first_three_quad (a := (1 : Fin 6)) (by decide) (by decide) (by decide)
          (figOneShiftChain.edge_card _ (by simp [figOneShiftChain_def]))
      · refine ⟨{2, 3, 4, 5}, by simp [figOneShiftChain_def], ?_⟩
        exact map_first_three_quad (a := (2 : Fin 6)) (by decide) (by decide) (by decide)
          (figOneShiftChain.edge_card _ (by simp [figOneShiftChain_def]))
  rw [hproj_eq]
  decide

/-- The `7`-vertex, `2`-edge `4`-uniform hypergraph of Figure 1(b) (`0`-indexed rendering of
`{{1,2,5,7}, {3,4,5,6}}`), witnessing two incomparable edges. -/
@[expose]
def figOneNonChain : UniformHypergraph 4 (Fin 7) where
  edges := {{0, 1, 4, 6}, {2, 3, 4, 5}}
  edge_card := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact card_quad_of_lt (by decide) (by decide) (by decide)

lemma figOneNonChain_def :
    figOneNonChain.edges = ({{0, 1, 4, 6}, {2, 3, 4, 5}} : Finset (Finset (Fin 7))) := rfl

/-- `figOneNonChain` is not a `4`-shift-chain: `{0,1,4,6}` and `{2,3,4,5}` are incomparable
because `0 < 2` at coordinate `0` while `5 < 6` at coordinate `3`. -/
theorem not_isShiftChain_figOneNonChain : ¬ IsShiftChain figOneNonChain := by
  intro h
  have he : ({0, 1, 4, 6} : Finset (Fin 7)) ∈ figOneNonChain.edges := by simp [figOneNonChain_def]
  have hf : ({2, 3, 4, 5} : Finset (Fin 7)) ∈ figOneNonChain.edges := by simp [figOneNonChain_def]
  have h1 := congrFun (orderEmbOfFin_quad_of_lt (a := (0 : Fin 7)) (b := 1) (c := 4) (d := 6)
    (by decide) (by decide) (by decide) (figOneNonChain.edge_card _ he))
  have h2 := congrFun (orderEmbOfFin_quad_of_lt (a := (2 : Fin 7)) (b := 3) (c := 4) (d := 5)
    (by decide) (by decide) (by decide) (figOneNonChain.edge_card _ hf))
  rcases (isShiftChain_iff.mp h) _ he _ hf with hle | hge
  · have h3 := hle.orderEmbOfFin_le 3
    rw [h1 3, h2 3] at h3
    exact absurd h3 (by decide)
  · have h0 := hge.orderEmbOfFin_le 0
    rw [h1 0, h2 0] at h0
    exact absurd h0 (by decide)

/-! ### Optimal uniformity sharpness counterexamples (`r = 2, 3`) -/

/-- The `3`-vertex triangle `2`-shift-chain `K₃` on `Fin 3` (`{0, 1} <_E {0, 2} <_E {1, 2}`). -/
@[expose]
def triangleShiftChain : UniformHypergraph 2 (Fin 3) := UniformHypergraph.complete 2 (Fin 3)

lemma triangleShiftChain_def : triangleShiftChain = UniformHypergraph.complete 2 (Fin 3) := rfl

@[simp]
theorem card_edges_triangleShiftChain : #triangleShiftChain.edges = 3 := by
  rw [triangleShiftChain_def, UniformHypergraph.card_edges_complete]
  decide

/-- `triangleShiftChain` is a `2`-shift-chain. -/
theorem isShiftChain_triangleShiftChain : IsShiftChain triangleShiftChain := by
  have hmem : ∀ {e : Finset (Fin 3)}, e ∈ triangleShiftChain.edges →
      e = {0, 1} ∨ e = {0, 2} ∨ e = {1, 2} := fun {e} he ↦ by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (triangleShiftChain.edge_card e he)
    fin_cases u <;> fin_cases v
    exacts [(huv rfl).elim, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl (Finset.pair_comm 1 0),
      (huv rfl).elim, Or.inr (Or.inr rfl), Or.inr (Or.inl (Finset.pair_comm 2 0)),
      Or.inr (Or.inr (Finset.pair_comm 2 1)), (huv rfl).elim]
  have h01_02 : EdgeLe (r := 2) ({0, 1} : Finset (Fin 3)) {0, 2}
      (card_pair_of_lt (by decide)) (card_pair_of_lt (by decide)) :=
    edgeLe_iff.mpr fun i ↦ by
      have h1 := congrFun (orderEmbOfFin_pair_of_lt (a := (0 : Fin 3)) (b := 1) (by decide)
        (card_pair_of_lt (by decide))) i
      have h2 := congrFun (orderEmbOfFin_pair_of_lt (a := (0 : Fin 3)) (b := 2) (by decide)
        (card_pair_of_lt (by decide))) i
      rw [h1, h2]
      match i with | 0 => decide | 1 => decide
  have h02_12 : EdgeLe (r := 2) ({0, 2} : Finset (Fin 3)) {1, 2}
      (card_pair_of_lt (by decide)) (card_pair_of_lt (by decide)) :=
    edgeLe_iff.mpr fun i ↦ by
      have h1 := congrFun (orderEmbOfFin_pair_of_lt (a := (0 : Fin 3)) (b := 2) (by decide)
        (card_pair_of_lt (by decide))) i
      have h2 := congrFun (orderEmbOfFin_pair_of_lt (a := (1 : Fin 3)) (b := 2) (by decide)
        (card_pair_of_lt (by decide))) i
      rw [h1, h2]
      match i with | 0 => decide | 1 => decide
  rw [isShiftChain_iff]
  intro e he f hf
  rcases hmem he with rfl | rfl | rfl <;> rcases hmem hf with rfl | rfl | rfl
  exacts [Or.inl (EdgeLe.refl _ _), Or.inl h01_02, Or.inl (h01_02.trans h02_12),
    Or.inr h01_02, Or.inl (EdgeLe.refl _ _), Or.inl h02_12,
    Or.inr (h01_02.trans h02_12), Or.inr h02_12, Or.inl (EdgeLe.refl _ _)]

/-- `triangleShiftChain` is not properly `2`-colorable. -/
theorem not_isTwoColorable_triangleShiftChain :
    ¬ triangleShiftChain.toHypergraph.IsTwoColorable := by
  rintro ⟨c, hc⟩
  rw [isProperColoring_def] at hc
  have hne_pair : ∀ {a b : Fin 3}, a ≠ b → c a ≠ c b := fun {a b} hab ↦ by
    have hmem : (({a, b} : Finset (Fin 3)) : Set (Fin 3)) ∈
        triangleShiftChain.toHypergraph.edgeSet := by
      rw [UniformHypergraph.coe_mem_toHypergraph_edgeSet, triangleShiftChain_def,
        UniformHypergraph.mem_edges_complete]
      exact Finset.card_pair hab
    obtain ⟨u, hu, v, hv, huv⟩ := hc _ hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [(huv rfl).elim, huv, huv.symm, (huv rfl).elim]
  have h01 : c 0 ≠ c 1 := hne_pair (by decide)
  have h12 : c 1 ≠ c 2 := hne_pair (by decide)
  have h02 : c 0 ≠ c 2 := hne_pair (by decide)
  revert h01 h12 h02; cases c 0 <;> cases c 1 <;> cases c 2 <;> decide

/-- `triangleShiftChain` is properly `3`-colorable. -/
theorem isColorable_three_triangleShiftChain : IsColorable triangleShiftChain.toHypergraph 3 := by
  refine isColorable_iff.mpr ⟨id, isProperColoring_def _ _ |>.mpr ?_⟩
  rw [triangleShiftChain.toHypergraph_edgeSet]
  rintro _ ⟨e, he, rfl⟩
  have hcard : #e = 2 := triangleShiftChain.edge_card e he
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #e)
  exact ⟨u, hu, v, hv, huv⟩

private def smithEdgeVec : Fin 11 → Finset (Fin 9)
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {1, 3, 4}
  | 3 => {2, 3, 4}
  | 4 => {2, 3, 5}
  | 5 => {2, 4, 6}
  | 6 => {3, 5, 6}
  | 7 => {4, 5, 6}
  | 8 => {4, 5, 7}
  | 9 => {4, 5, 8}
  | 10 => {6, 7, 8}

private lemma smithEdgeVec_card (i : Fin 11) : #(smithEdgeVec i) = 3 := by
  fin_cases i <;> exact card_triple_of_lt (by decide) (by decide)

private lemma smithEdgeVec_step (k : Fin 10) :
    EdgeLt (smithEdgeVec ⟨k.1, by omega⟩) (smithEdgeVec ⟨k.1 + 1, by omega⟩)
      (smithEdgeVec_card _) (smithEdgeVec_card _) := by
  fin_cases k <;>
    exact edgeLt_triple_of_lt (by decide) (by decide) (by decide) (by decide) _ _
      (by decide) (by decide)

private lemma smithEdgeVec_strictMono {i j : Fin 11} (hij : i < j) :
    EdgeLt (smithEdgeVec i) (smithEdgeVec j) (smithEdgeVec_card i) (smithEdgeVec_card j) := by
  obtain ⟨b, hb⟩ := j
  induction b with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ m ih =>
    have hm : m < 11 := Nat.lt_of_succ_lt hb
    have hstep := smithEdgeVec_step ⟨m, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Fin.lt_def.mp hij) with hlt | heq
    · exact (ih hm (Fin.lt_def.mpr hlt)).trans hstep
    · obtain rfl : i = ⟨m, hm⟩ := Fin.ext heq; exact hstep

private lemma smithEdgeVec_injective : Function.Injective smithEdgeVec := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ((smithEdgeVec_strictMono hlt).ne hij).elim
  · rfl
  · exact ((smithEdgeVec_strictMono hgt).ne hij.symm).elim

/-- Smith's `9`-vertex, `11`-edge `3`-shift-chain on `Fin 9` (`0`-indexed rendering of
`{{1,2,3}, {1,4,5}, {2,4,5}, {3,4,5}, {3,4,6}, {3,5,7}, {4,6,7}, {5,6,7}, {5,6,8}, {5,6,9},
{7,8,9}}`), witnessing that `3`-shift-chains need not be properly `2`-colorable. -/
@[expose]
def smithNineVertexShiftChain : UniformHypergraph 3 (Fin 9) where
  edges :=
    {{0, 1, 2}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {2, 3, 5}, {2, 4, 6},
     {3, 5, 6}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}, {6, 7, 8}}
  edge_card := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact card_triple_of_lt (by decide) (by decide)

lemma smithNineVertexShiftChain_def :
    smithNineVertexShiftChain.edges =
      {{0, 1, 2}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {2, 3, 5}, {2, 4, 6},
       {3, 5, 6}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}, {6, 7, 8}} := rfl

private lemma smithNineVertexShiftChain_edges_eq_image :
    smithNineVertexShiftChain.edges = Finset.univ.image smithEdgeVec := by
  ext e
  simp only [smithNineVertexShiftChain_def, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [smithEdgeVec]⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
    ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩]

@[simp]
theorem card_edges_smithNineVertexShiftChain : #smithNineVertexShiftChain.edges = 11 := by
  rw [smithNineVertexShiftChain_edges_eq_image,
    Finset.card_image_of_injective _ smithEdgeVec_injective, Finset.card_univ, Fintype.card_fin]

/-- `smithNineVertexShiftChain` is a `3`-shift-chain. -/
theorem isShiftChain_smithNineVertexShiftChain : IsShiftChain smithNineVertexShiftChain := by
  rw [isShiftChain_iff]
  intro e he f hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (smithNineVertexShiftChain_edges_eq_image ▸ he)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (smithNineVertexShiftChain_edges_eq_image ▸ hf)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl (smithEdgeVec_strictMono hlt).edgeLe
  · exact Or.inl (EdgeLe.refl _ _)
  · exact Or.inr (smithEdgeVec_strictMono hgt).edgeLe

private lemma not_mono_triple {c : Fin 9 → Bool}
    (hc : smithNineVertexShiftChain.toHypergraph.IsProperColoring c) {a b d : Fin 9}
    (hmem : ({a, b, d} : Finset (Fin 9)) ∈ smithNineVertexShiftChain.edges) :
    ¬ (c a = c b ∧ c b = c d) := by
  rintro ⟨hab, hbd⟩
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def _ _).mp hc _
    (smithNineVertexShiftChain.coe_mem_toHypergraph_edgeSet.mpr hmem)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  have hcu : c u = c a := by
    rcases hu with hu | hu | hu
    exacts [congrArg c hu, (congrArg c hu).trans hab.symm,
      (congrArg c hu).trans (hab.trans hbd).symm]
  have hcv : c v = c a := by
    rcases hv with hv | hv | hv
    exacts [congrArg c hv, (congrArg c hv).trans hab.symm,
      (congrArg c hv).trans (hab.trans hbd).symm]
  exact huv (hcu.trans hcv.symm)

private lemma ne_of_bool_fan {c : Fin 9 → Bool} {x y u₀ u₁ u₂ : Fin 9}
    (hbase : ¬ (c u₀ = c u₁ ∧ c u₁ = c u₂)) (h0 : ¬ (c x = c y ∧ c y = c u₀))
    (h1 : ¬ (c x = c y ∧ c y = c u₁)) (h2 : ¬ (c x = c y ∧ c y = c u₂)) : c x ≠ c y := by
  intro hxy; cases hx : c x <;> rw [hx] at hxy
  · have c0 : c u₀ = true := by cases h : c u₀ <;> simp_all
    have c1 : c u₁ = true := by cases h : c u₁ <;> simp_all
    have c2 : c u₂ = true := by cases h : c u₂ <;> simp_all
    exact hbase ⟨c0.trans c1.symm, c1.trans c2.symm⟩
  · have c0 : c u₀ = false := by cases h : c u₀ <;> simp_all
    have c1 : c u₁ = false := by cases h : c u₁ <;> simp_all
    have c2 : c u₂ = false := by cases h : c u₂ <;> simp_all
    exact hbase ⟨c0.trans c1.symm, c1.trans c2.symm⟩

/-- `smithNineVertexShiftChain` is not properly `2`-colorable. -/
theorem not_isTwoColorable_smithNineVertexShiftChain :
    ¬ smithNineVertexShiftChain.toHypergraph.IsTwoColorable := by
  rintro ⟨c, hc⟩
  have hmem (i : Fin 11) : smithEdgeVec i ∈ smithNineVertexShiftChain.edges :=
    smithNineVertexShiftChain_edges_eq_image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hc34 : c 3 ≠ c 4 := ne_of_bool_fan (not_mono_triple hc (hmem 0))
    (fun ⟨h1, h2⟩ ↦ not_mono_triple hc (hmem 1) ⟨h2.symm.trans h1.symm, h1⟩)
    (fun ⟨h1, h2⟩ ↦ not_mono_triple hc (hmem 2) ⟨h2.symm.trans h1.symm, h1⟩)
    (fun ⟨h1, h2⟩ ↦ not_mono_triple hc (hmem 3) ⟨h2.symm.trans h1.symm, h1⟩)
  have hc45 : c 4 ≠ c 5 := ne_of_bool_fan (not_mono_triple hc (hmem 10))
    (not_mono_triple hc (hmem 7)) (not_mono_triple hc (hmem 8)) (not_mono_triple hc (hmem 9))
  have he4 := not_mono_triple hc (hmem 4)
  have he5 := not_mono_triple hc (hmem 5)
  have he6 := not_mono_triple hc (hmem 6)
  cases h3 : c 3
  · have h4 : c 4 = true := by cases h : c 4 <;> simp_all
    have h5 : c 5 = false := by cases h : c 5 <;> simp_all
    have h2 : c 2 = true := by cases h : c 2 <;> simp_all
    have h6 : c 6 = true := by cases h : c 6 <;> simp_all
    exact he5 ⟨h2.trans h4.symm, h4.trans h6.symm⟩
  · have h4 : c 4 = false := by cases h : c 4 <;> simp_all
    have h5 : c 5 = true := by cases h : c 5 <;> simp_all
    have h2 : c 2 = false := by cases h : c 2 <;> simp_all
    have h6 : c 6 = false := by cases h : c 6 <;> simp_all
    exact he5 ⟨h2.trans h4.symm, h4.trans h6.symm⟩

/-- `smithNineVertexShiftChain` is properly `3`-colorable. -/
theorem isColorable_three_smithNineVertexShiftChain :
    IsColorable smithNineVertexShiftChain.toHypergraph 3 := by
  let c : Fin 9 → Fin 3 := ![0, 0, 1, 1, 2, 0, 1, 2, 0]
  refine isColorable_iff.mpr ⟨c, isProperColoring_def _ _ |>.mpr ?_⟩
  rw [smithNineVertexShiftChain.toHypergraph_edgeSet]
  rintro _ ⟨e, he, rfl⟩
  have htriple : ∀ {a b d : Fin 9}, c a ≠ c b ∨ c a ≠ c d →
      ∃ u ∈ ({a, b, d} : Finset (Fin 9)), ∃ v ∈ ({a, b, d} : Finset (Fin 9)), c u ≠ c v := by
    rintro a b d (hab | had)
    exacts [⟨a, by simp, b, by simp, hab⟩, ⟨a, by simp, d, by simp, had⟩]
  simp only [smithNineVertexShiftChain_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact htriple (by decide)

end SharpnessCounterexamples

end UniformChain

end Papers.arxiv_2609_31549
