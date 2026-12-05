module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Balanced-Clique Crossing Colourings and Existence Constructions

This module defines `(a, b; δ, Δ, γ)`-colourings (`IsAbcColouring`), modeling the
blue subgraph `G` of a red- and blue-coloured complete graph whose vertex set partitions into two
blue cliques `C₁ = A₁ ∪ B₁` and `C₂ = A₂ ∪ B₂` with controlled crossing blue edges, and proves
three existence constructions:

1. **Balanced cyclic construction (`exists_abcColouring_a`)**: for all `d ≤ a`, a
   `d`-regular crossing bipartite subgraph between two blue cliques of size `a`.
2. **Modular bipartite construction (`exists_abcColouring_b`)**: for all `a ≤ b` and
   `Δ ≤ b`, an asymmetric crossing construction with `|Aᵢ| = a`, `|Bᵢ| = b`, crossing degrees
   between `⌊a * Δ / b⌋` and `Δ`, and zero common-neighbour requirement.
3. **Probabilistic construction (`exists_abcColouring_c`)**: for `12 ≤ a`, `0 < p < 1`,
   and `17 * log (a + b) < a * p ^ 2`, a random crossing colouring via multiplicative Chernoff
   bounds and a union bound with lower degree bound `(1 / 2) * a * p`, upper degree bound
   `2 * (a + b) * p`, and common-neighbour bound `⌊(1 / 2) * p ^ 2 * a⌋`.

## Main declarations

- `IsAbcColouring`, `isAbcColouring_def`, `isAbcColouring_iff`, `iso_isAbcColouring_iff`:
  `(a, b; δ, Δ, γ)`-colouring predicate, definitional characterizations, and isomorphism invariance.
- `exists_abcColouring_a`, `exists_abcColouring_b`, `exists_abcColouring_c`:
  deterministic and probabilistic existence theorems for `(a, b; δ, Δ, γ)`-colourings.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Definition `\label{dfn:colourings}`: `IsAbcColouring`, `isAbcColouring_def`,
    `isAbcColouring_iff`, `iso_isAbcColouring_iff`.
  - Lemma `\label{lem:existence-of-colourings}` (a)–(c): `exists_abcColouring_a`,
    `exists_abcColouring_b`, `exists_abcColouring_c`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### Definition and isomorphism invariance of `(a, b; δ, Δ, γ)`-colourings -/

section Definition

/-- A simple graph `G` on `V` (representing the blue subgraph of a two-coloured complete graph) is
an **`(a, b; δ, Δ, γ)`-colouring** if `V` partitions into four pairwise disjoint sets
`A₁, B₁, A₂, B₂` of sizes `a, b, a, b` such that `C₁ = A₁ ∪ B₁` and `C₂ = A₂ ∪ B₂` are blue
cliques, every blue edge between `C₁` and `C₂` meets `A₁ ∪ A₂`, every vertex has between `δ` and
`Δ` blue neighbours in the opposite part, and every pair of vertices in a part has at least `γ`
common blue neighbours in the opposite part. -/
def IsAbcColouring {V : Type*} (G : SimpleGraph V) (a b : ℕ) (δ Δ γ : ℝ) : Prop :=
  ∃ A₁ B₁ A₂ B₂ : Set V,
    Disjoint A₁ B₁ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ B₂ ∧
    Disjoint B₁ A₂ ∧ Disjoint B₁ B₂ ∧ Disjoint A₂ B₂ ∧
    A₁ ∪ B₁ ∪ A₂ ∪ B₂ = Set.univ ∧
    A₁.ncard = a ∧ A₂.ncard = a ∧ B₁.ncard = b ∧ B₂.ncard = b ∧
    G.IsClique (A₁ ∪ B₁) ∧ G.IsClique (A₂ ∪ B₂) ∧
    (∀ u ∈ A₁ ∪ B₁, ∀ v ∈ A₂ ∪ B₂, G.Adj u v → u ∈ A₁ ∨ v ∈ A₂) ∧
    (∀ v ∈ A₁ ∪ B₁,
      δ ≤ ((G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ) ∧
      ((G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ) ≤ Δ) ∧
    (∀ v ∈ A₂ ∪ B₂,
      δ ≤ ((G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ) ∧
      ((G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ) ≤ Δ) ∧
    (∀ u ∈ A₁ ∪ B₁, ∀ v ∈ A₁ ∪ B₁,
      γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ)) ∧
    (∀ u ∈ A₂ ∪ B₂, ∀ v ∈ A₂ ∪ B₂,
      γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ))

/-- Definitional unfolding of `IsAbcColouring`. -/
lemma isAbcColouring_def {V : Type*} (G : SimpleGraph V) (a b : ℕ) (δ Δ γ : ℝ) :
    IsAbcColouring G a b δ Δ γ =
      (∃ A₁ B₁ A₂ B₂ : Set V,
        Disjoint A₁ B₁ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ B₂ ∧
        Disjoint B₁ A₂ ∧ Disjoint B₁ B₂ ∧ Disjoint A₂ B₂ ∧
        A₁ ∪ B₁ ∪ A₂ ∪ B₂ = Set.univ ∧ A₁.ncard = a ∧ A₂.ncard = a ∧
        B₁.ncard = b ∧ B₂.ncard = b ∧ G.IsClique (A₁ ∪ B₁) ∧ G.IsClique (A₂ ∪ B₂) ∧
        (∀ u ∈ A₁ ∪ B₁, ∀ v ∈ A₂ ∪ B₂, G.Adj u v → u ∈ A₁ ∨ v ∈ A₂) ∧
        (∀ v ∈ A₁ ∪ B₁, δ ≤ ((G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ) ∧
          ((G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ) ≤ Δ) ∧
        (∀ v ∈ A₂ ∪ B₂, δ ≤ ((G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ) ∧
          ((G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ) ≤ Δ) ∧
        (∀ u ∈ A₁ ∪ B₁, ∀ v ∈ A₁ ∪ B₁,
          γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ)) ∧
        (∀ u ∈ A₂ ∪ B₂, ∀ v ∈ A₂ ∪ B₂,
          γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ))) := rfl

/-- Characterization of `IsAbcColouring` in terms of the four partition classes. -/
@[simp, grind =]
theorem isAbcColouring_iff {V : Type*} {G : SimpleGraph V} {a b : ℕ} {δ Δ γ : ℝ} :
    IsAbcColouring G a b δ Δ γ ↔
      ∃ A₁ B₁ A₂ B₂ : Set V,
        Disjoint A₁ B₁ ∧ Disjoint A₁ A₂ ∧ Disjoint A₁ B₂ ∧
        Disjoint B₁ A₂ ∧ Disjoint B₁ B₂ ∧ Disjoint A₂ B₂ ∧
        A₁ ∪ B₁ ∪ A₂ ∪ B₂ = Set.univ ∧ A₁.ncard = a ∧ A₂.ncard = a ∧
        B₁.ncard = b ∧ B₂.ncard = b ∧ G.IsClique (A₁ ∪ B₁) ∧ G.IsClique (A₂ ∪ B₂) ∧
        (∀ u ∈ A₁ ∪ B₁, ∀ v ∈ A₂ ∪ B₂, G.Adj u v → u ∈ A₁ ∨ v ∈ A₂) ∧
        (∀ v ∈ A₁ ∪ B₁, δ ≤ ((G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ) ∧
          ((G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ) ≤ Δ) ∧
        (∀ v ∈ A₂ ∪ B₂, δ ≤ ((G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ) ∧
          ((G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ) ≤ Δ) ∧
        (∀ u ∈ A₁ ∪ B₁, ∀ v ∈ A₁ ∪ B₁,
          γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ (A₂ ∪ B₂)).ncard : ℝ)) ∧
        (∀ u ∈ A₂ ∪ B₂, ∀ v ∈ A₂ ∪ B₂,
          γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ (A₁ ∪ B₁)).ncard : ℝ)) := Iff.rfl

private lemma IsAbcColouring.map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {a b : ℕ} {δ Δ γ : ℝ} (h : IsAbcColouring G a b δ Δ γ) :
    IsAbcColouring H a b δ Δ γ := by
  rcases h with ⟨A₁, B₁, A₂, B₂, hAB₁, hAA, hAB₂, hBA, hBB, hAB₂', huniv,
    ha₁, ha₂, hb₁, hb₂, hc₁, hc₂, hcross, hdeg₁, hdeg₂, hcomm₁, hcomm₂⟩
  have hinj : Function.Injective e := e.injective
  have hdisj {S T : Set V} (hd : Disjoint S T) := Set.disjoint_image_of_injective hinj hd
  have hclique {S : Set V} (hs : G.IsClique S) : H.IsClique (e '' S) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact e.map_rel_iff.mpr (hs hu hv (fun huv ↦ hne (congrArg e huv)))
  have hdeg_eq (v : V) (S : Set V) :
      (H.neighborSet (e v) ∩ e '' S).ncard = (G.neighborSet v ∩ S).ncard := by
    rw [← Set.ncard_image_of_injective (G.neighborSet v ∩ S) hinj]; congr 1; ext y
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_image]
    exact ⟨fun ⟨hy, x, hx, hxy⟩ ↦ ⟨x, ⟨e.map_rel_iff.mp (hxy ▸ hy), hx⟩, hxy⟩,
      fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ ⟨hxy ▸ e.map_rel_iff.mpr hx1, x, hx2, hxy⟩⟩
  have hcomm_eq (u v : V) (S : Set V) :
      (H.neighborSet (e u) ∩ H.neighborSet (e v) ∩ e '' S).ncard =
        (G.neighborSet u ∩ G.neighborSet v ∩ S).ncard := by
    rw [← Set.ncard_image_of_injective (G.neighborSet u ∩ G.neighborSet v ∩ S) hinj]
    congr 1; ext y; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_image]
    exact ⟨fun ⟨⟨hyu, hyv⟩, x, hx, hxy⟩ ↦
        ⟨x, ⟨⟨e.map_rel_iff.mp (hxy ▸ hyu), e.map_rel_iff.mp (hxy ▸ hyv)⟩, hx⟩, hxy⟩,
      fun ⟨x, ⟨⟨hxu, hxv⟩, hx⟩, hxy⟩ ↦
        ⟨⟨hxy ▸ e.map_rel_iff.mpr hxu, hxy ▸ e.map_rel_iff.mpr hxv⟩, x, hx, hxy⟩⟩
  refine ⟨e '' A₁, e '' B₁, e '' A₂, e '' B₂,
    hdisj hAB₁, hdisj hAA, hdisj hAB₂, hdisj hBA, hdisj hBB, hdisj hAB₂',
    by simp only [← Set.image_union, huniv, e.surjective.range_eq ▸ Set.image_univ],
    by simpa [Set.ncard_image_of_injective _ hinj] using ha₁,
    by simpa [Set.ncard_image_of_injective _ hinj] using ha₂,
    by simpa [Set.ncard_image_of_injective _ hinj] using hb₁,
    by simpa [Set.ncard_image_of_injective _ hinj] using hb₂,
    by rw [← Set.image_union]; exact hclique hc₁,
    by rw [← Set.image_union]; exact hclique hc₂,
    fun _ hu _ hv hadj ↦ by
      rw [← Set.image_union] at hu hv; rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      exact (hcross u' hu' v' hv' (e.map_rel_iff.mp hadj)).elim
        (fun h ↦ Or.inl ⟨u', h, rfl⟩) (fun h ↦ Or.inr ⟨v', h, rfl⟩),
    fun _ hv ↦ by
      rw [← Set.image_union] at hv; rcases hv with ⟨v', hv', rfl⟩
      rw [← Set.image_union, hdeg_eq]; exact hdeg₁ v' hv',
    fun _ hv ↦ by
      rw [← Set.image_union] at hv; rcases hv with ⟨v', hv', rfl⟩
      rw [← Set.image_union, hdeg_eq]; exact hdeg₂ v' hv',
    fun _ hu _ hv ↦ by
      rw [← Set.image_union] at hu hv; rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩; rw [← Set.image_union, hcomm_eq]; exact hcomm₁ u' hu' v' hv',
    fun _ hu _ hv ↦ by
      rw [← Set.image_union] at hu hv; rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩; rw [← Set.image_union, hcomm_eq]; exact hcomm₂ u' hu' v' hv'⟩

/-- Graph isomorphism invariance of `IsAbcColouring`. -/
theorem iso_isAbcColouring_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : ℕ) (δ Δ γ : ℝ) :
    IsAbcColouring G a b δ Δ γ ↔ IsAbcColouring H a b δ Δ γ :=
  ⟨fun h ↦ h.map_iso e, fun h ↦ h.map_iso e.symm⟩

private lemma exists_isAbcColouring_of_equiv {V W : Type*} (e : V ≃ W) {G : SimpleGraph V}
    {a b : ℕ} {δ Δ γ : ℝ} (h : IsAbcColouring G a b δ Δ γ) :
    ∃ H : SimpleGraph W, IsAbcColouring H a b δ Δ γ :=
  ⟨e.simpleGraph G, (iso_isAbcColouring_iff ⟨e, fun {u v} ↦ by simp⟩ a b δ Δ γ).mp h⟩

private lemma isAbcColouring_sumBlocks {a b : ℕ} {δ Δ γ : ℝ}
    {G : SimpleGraph ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b))}
    (hc₁ : ∀ x y, x ≠ y → G.Adj (Sum.inl x) (Sum.inl y))
    (hc₂ : ∀ x y, x ≠ y → G.Adj (Sum.inr x) (Sum.inr y))
    (hcross : ∀ u v, G.Adj (Sum.inl u) (Sum.inr v) → u.isLeft ∨ v.isLeft)
    (hdeg₁ : ∀ u, δ ≤ ((G.neighborSet (Sum.inl u) ∩ Set.range Sum.inr).ncard : ℝ) ∧
      ((G.neighborSet (Sum.inl u) ∩ Set.range Sum.inr).ncard : ℝ) ≤ Δ)
    (hdeg₂ : ∀ v, δ ≤ ((G.neighborSet (Sum.inr v) ∩ Set.range Sum.inl).ncard : ℝ) ∧
      ((G.neighborSet (Sum.inr v) ∩ Set.range Sum.inl).ncard : ℝ) ≤ Δ)
    (hcomm₁ : ∀ u v,
      γ ≤ ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v) ∩ Set.range Sum.inr).ncard :
        ℝ))
    (hcomm₂ : ∀ u v,
      γ ≤ ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v) ∩ Set.range Sum.inl).ncard :
        ℝ)) :
    IsAbcColouring G a b δ Δ γ := by
  let A₁ : Set ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b)) := Sum.inl '' Set.range Sum.inl
  let B₁ : Set ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b)) := Sum.inl '' Set.range Sum.inr
  let A₂ : Set ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b)) := Sum.inr '' Set.range Sum.inl
  let B₂ : Set ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b)) := Sum.inr '' Set.range Sum.inr
  have hC₁ : A₁ ∪ B₁ = Set.range Sum.inl := by
    ext x; rcases x with (i | j) | (i | j) <;> simp [A₁, B₁]
  have hC₂ : A₂ ∪ B₂ = Set.range Sum.inr := by
    ext y; rcases y with (i | j) | (i | j) <;> simp [A₂, B₂]
  rw [isAbcColouring_iff]
  refine ⟨A₁, B₁, A₂, B₂,
    Set.disjoint_image_of_injective Sum.inl_injective (by simp [Set.disjoint_iff_forall_ne]),
    by simp [A₁, A₂, Set.disjoint_iff_forall_ne], by simp [A₁, B₂, Set.disjoint_iff_forall_ne],
    by simp [B₁, A₂, Set.disjoint_iff_forall_ne], by simp [B₁, B₂, Set.disjoint_iff_forall_ne],
    Set.disjoint_image_of_injective Sum.inr_injective (by simp [Set.disjoint_iff_forall_ne]),
    by ext u; rcases u with (i | j) | (i | j) <;> simp [A₁, B₁, A₂, B₂],
    by rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin],
    by rw [Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin],
    by rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin],
    by rw [Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin],
    by rw [hC₁]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact hc₁ x y (fun e ↦ h (congrArg Sum.inl e)),
    by rw [hC₂]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact hc₂ x y (fun e ↦ h (congrArg Sum.inr e)), ?_,
    by rw [hC₁, hC₂]; rintro _ ⟨u, rfl⟩; exact hdeg₁ u,
    by rw [hC₁, hC₂]; rintro _ ⟨v, rfl⟩; exact hdeg₂ v,
    by rw [hC₁, hC₂]; rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact hcomm₁ u v,
    by rw [hC₁, hC₂]; rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact hcomm₂ u v⟩
  rw [hC₁, hC₂]; rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hadj; rcases hcross u v hadj with hu | hv
  · rcases u with i | j
    · exact Or.inl ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
    · simp at hu
  · rcases v with i | j
    · exact Or.inr ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
    · simp at hv

end Definition

/-! ### Part (a): Balanced `d`-regular cyclic construction -/

section PartA

private def cyclicAbcGraph (a d : ℕ) : SimpleGraph (Fin a ⊕ Fin a) where
  Adj u v := match u, v with
    | Sum.inl i₁, Sum.inl i₂ => i₁ ≠ i₂
    | Sum.inr j₁, Sum.inr j₂ => j₁ ≠ j₂
    | Sum.inl i, Sum.inr j => (j.1 + a - i.1) % a < d
    | Sum.inr j, Sum.inl i => (j.1 + a - i.1) % a < d
  symm.symm u v h := by cases u <;> cases v <;> simpa [ne_comm] using h
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

private lemma ncard_fin_shift_lt {a d : ℕ} (hd : d ≤ a) (f : Fin a ≃ Fin a) :
    {x : Fin a | (f x).1 < d}.ncard = d := by
  have hset : {k : Fin a | k.1 < d} = Set.range (Fin.castLE hd) := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  have hinj : Function.Injective (Fin.castLE hd) := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have himg : f '' {x : Fin a | (f x).1 < d} = {k : Fin a | k.1 < d} := by
    ext k; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, hxk⟩ ↦ hxk ▸ hx, fun hk ↦ ⟨f.symm k, by simpa using hk, by simp⟩⟩
  rw [← Set.ncard_image_of_injective _ f.injective, himg, hset,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma cyclicAbcGraph_isAbcColouring {a d : ℕ} (hd : d ≤ a) :
    IsAbcColouring (cyclicAbcGraph a d) a 0 d d 0 := by
  have hmod {j i : Fin a} : (j - i).1 = (j.1 + a - i.1) % a := by
    rw [Fin.sub_def, Fin.val_mk]; congr 1; have hi : i.1 ≤ a := i.isLt.le; omega
  rw [isAbcColouring_iff]
  refine ⟨Set.range Sum.inl, ∅, Set.range Sum.inr, ∅, disjoint_bot_right,
    by simp [Set.disjoint_iff_forall_ne], disjoint_bot_right, disjoint_bot_left,
    disjoint_bot_left, disjoint_bot_right, by ext x; cases x <;> simp, ?_, ?_, by simp,
    by simp, ?_, ?_, fun _ hu _ _ _ ↦ Or.inl (by simpa using hu), ?_, ?_,
    fun _ _ _ _ ↦ Nat.cast_nonneg _, fun _ _ _ _ ↦ Nat.cast_nonneg _⟩
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro u hu v hv hne; simp only [Set.union_empty, Set.mem_range] at hu hv
    rcases hu with ⟨i₁, rfl⟩; rcases hv with ⟨i₂, rfl⟩; exact fun h ↦ hne (congrArg Sum.inl h)
  · intro u hu v hv hne; simp only [Set.union_empty, Set.mem_range] at hu hv
    rcases hu with ⟨j₁, rfl⟩; rcases hv with ⟨j₂, rfl⟩; exact fun h ↦ hne (congrArg Sum.inr h)
  · rintro _ hv; simp only [Set.union_empty, Set.mem_range] at hv ⊢; rcases hv with ⟨i, rfl⟩
    have : NeZero a := ⟨(Fin.pos i).ne'⟩
    have hset : (cyclicAbcGraph a d).neighborSet (Sum.inl i) ∩ Set.range Sum.inr =
        Sum.inr '' {j : Fin a | (j - i).1 < d} := by ext y; cases y <;> simp [cyclicAbcGraph, hmod]
    have hshift : {j : Fin a | (j - i).1 < d}.ncard = d := ncard_fin_shift_lt hd
      ⟨fun j ↦ j - i, fun k ↦ k + i, fun j ↦ by simp, fun k ↦ by simp⟩
    rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, hshift]; exact ⟨le_rfl, le_rfl⟩
  · rintro _ hv; simp only [Set.union_empty, Set.mem_range] at hv ⊢; rcases hv with ⟨j, rfl⟩
    have : NeZero a := ⟨(Fin.pos j).ne'⟩
    have hset : (cyclicAbcGraph a d).neighborSet (Sum.inr j) ∩ Set.range Sum.inl =
        Sum.inl '' {i : Fin a | (j - i).1 < d} := by ext x; cases x <;> simp [cyclicAbcGraph, hmod]
    have hshift : {i : Fin a | (j - i).1 < d}.ncard = d := ncard_fin_shift_lt hd
      ⟨fun i ↦ j - i, fun k ↦ j - k, fun i ↦ by simp, fun k ↦ by simp⟩
    rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, hshift]; exact ⟨le_rfl, le_rfl⟩

/-- **Balanced cyclic colouring**: for every `d ≤ a`, there exists an `(a, 0; d, d, 0)`-colouring
on `2 * a` vertices, realized by two blue cliques of order `a` with a `d`-regular cyclic bipartite
graph between them. -/
theorem exists_abcColouring_a {a d : ℕ} (hd : d ≤ a) :
    ∃ G : SimpleGraph (Fin (2 * a)), IsAbcColouring G a 0 d d 0 :=
  exists_isAbcColouring_of_equiv (finSumFinEquiv.trans (finCongr (two_mul a).symm))
    (cyclicAbcGraph_isAbcColouring hd)

end PartA

/-! ### Part (b): Modular bipartite construction -/

section PartB

private def bipartiteModAdj (a b Δ : ℕ) (i : Fin a) (j : Fin b) : Prop :=
  ∃ r < Δ, (i.1 * Δ + r) % b = j.1

private def bipartiteAbcGraph (a b Δ : ℕ) :
    SimpleGraph ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b)) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => x ≠ y
    | Sum.inr x, Sum.inr y => x ≠ y
    | Sum.inl (Sum.inl i), Sum.inr (Sum.inr j) => bipartiteModAdj a b Δ i j
    | Sum.inl (Sum.inr j), Sum.inr (Sum.inl i) => bipartiteModAdj a b Δ i j
    | Sum.inr (Sum.inr j), Sum.inl (Sum.inl i) => bipartiteModAdj a b Δ i j
    | Sum.inr (Sum.inl i), Sum.inl (Sum.inr j) => bipartiteModAdj a b Δ i j
    | _, _ => False
  symm.symm u v h := by
    rcases u with x | x <;> rcases v with y | y
    · exact h.symm
    · rcases x with i | j <;> rcases y with i' | j' <;> exact h
    · rcases x with i | j <;> rcases y with i' | j' <;> exact h
    · exact h.symm
  loopless := ⟨fun u h ↦ by rcases u with x | x <;> exact h rfl⟩

private lemma mod_eq_mod_of_lt {b x r₁ r₂ : ℕ} (h₁ : r₁ < b) (h₂ : r₂ < b)
    (heq : (x + r₁) % b = (x + r₂) % b) : r₁ = r₂ := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this h₂ h₁ heq.symm (le_of_not_ge hle)).symm
  have hdvd : b ∣ r₂ - r₁ := by
    have := (Nat.modEq_iff_dvd' (by omega : x + r₁ ≤ x + r₂)).mp heq
    rwa [show (x + r₂) - (x + r₁) = r₂ - r₁ by omega] at this
  rcases hdvd with ⟨_ | k, hk⟩
  · omega
  · have : r₂ - r₁ ≥ b := by nlinarith
    omega

private lemma ncard_bipartiteModAdj_right {a b Δ : ℕ} (hb : 0 < b) (hΔ : Δ ≤ b) (i : Fin a) :
    {j : Fin b | bipartiteModAdj a b Δ i j}.ncard = Δ := by
  let f : Fin Δ → Fin b := fun r ↦ ⟨(i.1 * Δ + r.1) % b, Nat.mod_lt _ hb⟩
  have hfinj : Function.Injective f := fun r₁ r₂ hr ↦ Fin.ext <|
    mod_eq_mod_of_lt (r₁.isLt.trans_le hΔ) (r₂.isLt.trans_le hΔ) (congrArg Fin.val hr)
  have hrange : {j : Fin b | bipartiteModAdj a b Δ i j} = Set.range f := by
    ext j; simp only [Set.mem_ofPred_eq, bipartiteModAdj, Set.mem_range, f, Fin.ext_iff]
    exact ⟨fun ⟨r, hr, hmod⟩ ↦ ⟨⟨r, hr⟩, hmod⟩, fun ⟨r, hr⟩ ↦ ⟨r.1, r.isLt, hr⟩⟩
  rw [hrange, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_bipartiteModAdj_left_bounds {a b Δ : ℕ} (hb : 0 < b) (hab : a ≤ b)
    (hΔ : Δ ≤ b) (j : Fin b) :
    a * Δ / b ≤ {i : Fin a | bipartiteModAdj a b Δ i j}.ncard ∧
      {i : Fin a | bipartiteModAdj a b Δ i j}.ncard ≤ Δ := by
  classical
  let S : Set (Fin a) := {i : Fin a | bipartiteModAdj a b Δ i j}
  let T : Set (Fin (a * Δ)) := {k : Fin (a * Δ) | k.1 % b = j.1}
  have hST : S.ncard = T.ncard := by
    have hΔ_pos (k : T) : 0 < Δ := by
      by_contra h0; have h0' : Δ = 0 := by omega
      have hmul : a * Δ = 0 := by rw [h0', mul_zero]
      have hk := k.1.isLt; omega
    let toT : S → T := fun i ↦ ⟨⟨i.1.1 * Δ + Classical.choose i.2, by
        have hr : Classical.choose i.2 < Δ := (Classical.choose_spec i.2).1
        have hi : i.1.1 + 1 ≤ a := i.1.isLt; nlinarith⟩, (Classical.choose_spec i.2).2⟩
    let ofT : T → S := fun k ↦
      ⟨⟨k.1.1 / Δ, (Nat.div_lt_iff_lt_mul (hΔ_pos k)).mpr k.1.isLt⟩,
        ⟨k.1.1 % Δ, Nat.mod_lt _ (hΔ_pos k), by rw [Nat.div_add_mod']; exact k.2⟩⟩
    have hleft : Function.LeftInverse ofT toT := fun i ↦ Subtype.ext <| Fin.ext <| by
      let r := Classical.choose i.2; have hr : r < Δ := (Classical.choose_spec i.2).1
      calc (i.1.1 * Δ + r) / Δ = (Δ * i.1.1 + r) / Δ := by rw [mul_comm i.1.1 Δ]
        _ = i.1.1 := by rw [Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) hr),
            Nat.div_eq_of_lt hr, add_zero]
    have hright : Function.RightInverse ofT toT := fun k ↦ Subtype.ext <| Fin.ext <| by
      have hΔp := hΔ_pos k; let i' : Fin a := ⟨k.1.1 / Δ, (Nat.div_lt_iff_lt_mul hΔp).mpr k.1.isLt⟩
      have hi' : bipartiteModAdj a b Δ i' j :=
        ⟨k.1.1 % Δ, Nat.mod_lt _ hΔp, by dsimp [i']; rw [Nat.div_add_mod']; exact k.2⟩
      change i'.1 * Δ + Classical.choose hi' = k.1.1
      rw [mod_eq_mod_of_lt ((Classical.choose_spec hi').1.trans_le hΔ)
        ((Nat.mod_lt _ hΔp).trans_le hΔ) ((Classical.choose_spec hi').2.trans
          (by dsimp [i']; rw [Nat.div_add_mod']; exact k.2.symm))]
      exact Nat.div_add_mod' k.1.1 Δ
    rw [← Nat.card_coe_set_eq S, ← Nat.card_coe_set_eq T]
    exact Nat.card_congr ⟨toT, ofT, hleft, hright⟩
  rw [hST]; constructor
  · let g : Fin (a * Δ / b) → T := fun q ↦ ⟨⟨q.1 * b + j.1, by
        have hqb := Nat.mul_le_mul_right b q.isLt
        have hdiv := Nat.div_mul_le_self (a * Δ) b; linarith [j.isLt]⟩, by
      simp only [T, Set.mem_ofPred_eq]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]⟩
    have hginj : Function.Injective g := fun _ _ hq ↦ Fin.ext <|
      Nat.eq_of_mul_eq_mul_right hb (Nat.add_right_cancel (congrArg (fun x ↦ x.1.1) hq))
    calc a * Δ / b = Fintype.card (Fin (a * Δ / b)) := (Fintype.card_fin _).symm
      _ = (Set.range fun q ↦ (g q).1).ncard := by
          rw [Set.ncard_range_of_injective (fun _ _ h ↦ hginj (Subtype.ext h)),
            Nat.card_eq_fintype_card]
      _ ≤ T.ncard := Set.ncard_le_ncard (Set.range_subset_iff.mpr fun q ↦ (g q).2) (Set.toFinite T)
  · let h : T → Fin Δ := fun k ↦ ⟨k.1.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr
      (lt_of_lt_of_le k.1.isLt ((Nat.mul_le_mul_right Δ hab).trans_eq (mul_comm b Δ)))⟩
    have hhinj : Function.Injective h := fun k₁ k₂ hk ↦ Subtype.ext <| Fin.ext <| by
      have hdiv : k₁.1.1 / b = k₂.1.1 / b := congrArg Fin.val hk
      rw [← Nat.div_add_mod k₁.1.1 b, ← Nat.div_add_mod k₂.1.1 b, hdiv, k₁.2.trans k₂.2.symm]
    rw [← Nat.card_coe_set_eq T]
    exact (Nat.card_le_card_of_injective h hhinj).trans_eq
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

private lemma bipartiteAbcGraph_isAbcColouring {a b Δ : ℕ} (hab : a ≤ b) (hΔ : Δ ≤ b) :
    IsAbcColouring (bipartiteAbcGraph a b Δ) a b (Nat.floor (a * Δ / b : ℝ)) Δ 0 := by
  have hfloor : (Nat.floor (a * Δ / b : ℝ) : ℝ) = ((a * Δ / b : ℕ) : ℝ) := by
    rw [show ((a : ℝ) * (Δ : ℝ) / (b : ℝ)) = (((a * Δ : ℕ) : ℝ) / (b : ℝ)) by push_cast; rfl,
      Nat.floor_div_eq_div]
  have hle_Δ : ((a * Δ / b : ℕ) : ℝ) ≤ (Δ : ℝ) :=
    Nat.cast_le.mpr (Nat.div_le_of_le_mul (Nat.mul_le_mul_right Δ hab))
  refine isAbcColouring_sumBlocks (fun _ _ h ↦ h) (fun _ _ h ↦ h) ?_ ?_ ?_
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
  · intro u v hadj; rcases u with i | j <;> rcases v with i' | j'
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim hadj
  · intro u; rcases u with i | j
    · have hnb : (bipartiteAbcGraph a b Δ).neighborSet (Sum.inl (Sum.inl i)) ∩ Set.range Sum.inr =
          (Sum.inr ∘ Sum.inr) '' {j' : Fin b | bipartiteModAdj a b Δ i j'} := by
        ext y; rcases y with (i' | j') | (i' | j') <;> simp [bipartiteAbcGraph]
      rw [hfloor, hnb, Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective),
        ncard_bipartiteModAdj_right (lt_of_lt_of_le (Fin.pos i) hab) hΔ i]
      exact ⟨hle_Δ, le_rfl⟩
    · have hnb : (bipartiteAbcGraph a b Δ).neighborSet (Sum.inl (Sum.inr j)) ∩ Set.range Sum.inr =
          (Sum.inr ∘ Sum.inl) '' {i' : Fin a | bipartiteModAdj a b Δ i' j} := by
        ext y; rcases y with (i' | j') | (i' | j') <;> simp [bipartiteAbcGraph]
      rw [hfloor, hnb, Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective)]
      have hbds := ncard_bipartiteModAdj_left_bounds (Fin.pos j) hab hΔ j
      exact ⟨Nat.cast_le.mpr hbds.1, Nat.cast_le.mpr hbds.2⟩
  · intro v; rcases v with i | j
    · have hnb : (bipartiteAbcGraph a b Δ).neighborSet (Sum.inr (Sum.inl i)) ∩ Set.range Sum.inl =
          (Sum.inl ∘ Sum.inr) '' {j' : Fin b | bipartiteModAdj a b Δ i j'} := by
        ext y; rcases y with (i' | j') | (i' | j') <;> simp [bipartiteAbcGraph]
      rw [hfloor, hnb, Set.ncard_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective),
        ncard_bipartiteModAdj_right (lt_of_lt_of_le (Fin.pos i) hab) hΔ i]
      exact ⟨hle_Δ, le_rfl⟩
    · have hnb : (bipartiteAbcGraph a b Δ).neighborSet (Sum.inr (Sum.inr j)) ∩ Set.range Sum.inl =
          (Sum.inl ∘ Sum.inl) '' {i' : Fin a | bipartiteModAdj a b Δ i' j} := by
        ext y; rcases y with (i' | j') | (i' | j') <;> simp [bipartiteAbcGraph]
      rw [hfloor, hnb, Set.ncard_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective)]
      have hbds := ncard_bipartiteModAdj_left_bounds (Fin.pos j) hab hΔ j
      exact ⟨Nat.cast_le.mpr hbds.1, Nat.cast_le.mpr hbds.2⟩

/-- **Asymmetric modular bipartite colouring**: whenever `a ≤ b` and `Δ ≤ b`, there exists an
`(a, b; ⌊a * Δ / b⌋, Δ, 0)`-colouring on `2 * (a + b)` vertices, realized by two blue cliques of
order `a + b` with two copies of a biregular bipartite graph embedded between `A₁ × B₂` and
`A₂ × B₁`. -/
theorem exists_abcColouring_b {a b Δ : ℕ} (hab : a ≤ b) (hΔ : Δ ≤ b) :
    ∃ G : SimpleGraph (Fin (2 * (a + b))),
      IsAbcColouring G a b (Nat.floor (a * Δ / b : ℝ)) Δ 0 := by
  let e : (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b) ≃ Fin (2 * (a + b)) :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (two_mul (a + b)).symm))
  exact exists_isAbcColouring_of_equiv e (bipartiteAbcGraph_isAbcColouring hab hΔ)

end PartB

/-! ### Part (c): Probabilistic construction via multiplicative Chernoff bounds -/

section PartC

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

private abbrev CrossingEdge (a b : ℕ) :=
  {e : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) // e.1.isLeft ∨ e.2.isLeft}

private def randomAbcGraph (a b : ℕ) (ω : CrossingEdge a b → ℕ) :
    SimpleGraph ((Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b)) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => x ≠ y
    | Sum.inr x, Sum.inr y => x ≠ y
    | Sum.inl x, Sum.inr y => ∃ h : x.isLeft ∨ y.isLeft, ω ⟨(x, y), h⟩ = 1
    | Sum.inr y, Sum.inl x => ∃ h : x.isLeft ∨ y.isLeft, ω ⟨(x, y), h⟩ = 1
  symm.symm u v h := by
    rcases u with x | x <;> rcases v with y | y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

private lemma eq_bernoulliMeasure_of_zero_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {q : unitInterval} (h01 : ν {n : ℕ | n ≠ 0 ∧ n ≠ 1} = 0)
    (h1 : ν {1} = (toNNReal q : ℝ≥0∞)) : ν = Ber((1 : ℕ), 0, q) := by
  have hmem1 {s : Set ℕ} (h1s : 1 ∈ s) (h0s : 0 ∉ s) : ν s = (toNNReal q : ℝ≥0∞) := by
    have hs_eq : s = {1} ∪ (s ∩ {n : ℕ | n ≠ 0 ∧ n ≠ 1}) := by
      ext n; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hn ↦ if hn1 : n = 1 then Or.inl hn1 else
          Or.inr ⟨hn, fun hn0 ↦ h0s (hn0 ▸ hn), hn1⟩,
        fun h ↦ h.elim (fun hn1 ↦ hn1 ▸ h1s) And.left⟩
    have hnull := measure_mono_null (Set.inter_subset_right (s := s)) h01
    rw [hs_eq]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero, h1]))
      (h1.symm.le.trans (measure_mono Set.subset_union_left))
  refine eq_bernoulliMeasure ?_ (fun _ _ ↦ hmem1) ?_ ?_
  · intro s _ h1s h0s
    have hsub : sᶜ ⊆ {n : ℕ | n ≠ 0 ∧ n ≠ 1} := fun n hn ↦
      ⟨fun h0 ↦ hn (h0.symm ▸ h0s), fun h1' ↦ hn (h1'.symm ▸ h1s)⟩
    have htot := measure_add_measure_compl (μ := ν) (MeasurableSet.of_discrete (s := s))
    rw [measure_mono_null hsub h01, add_zero, measure_univ] at htot; exact htot
  · intro s _ h1s h0s
    have htot := measure_add_measure_compl (μ := ν) (MeasurableSet.of_discrete (s := s))
    rw [hmem1 (s := sᶜ) h1s (not_not.mpr h0s), measure_univ, add_comm] at htot
    have hcoe : (toNNReal q : ℝ≥0∞) + (toNNReal (σ q) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add]; congr 1; ext; simp
    exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp (htot.trans hcoe.symm)
  · intro s _ h1s h0s
    have hsub : s ⊆ {n : ℕ | n ≠ 0 ∧ n ≠ 1} := fun n hn ↦
      ⟨fun h0 ↦ h0s (h0 ▸ hn), fun h1' ↦ h1s (h1' ▸ hn)⟩
    exact measure_mono_null hsub h01

private lemma hasLaw_mul_bernoulli {ι : Type*} [Fintype ι] (q : unitInterval)
    {i j : ι} (hij : i ≠ j) :
    HasLaw (fun ω : ι → ℕ ↦ ω i * ω j) Ber((1 : ℕ), 0, q * q)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)) := by
  let P := Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)
  have hi := hasLaw_eval_pi_bernoulliMeasure (ι := ι) q i
  have hj := hasLaw_eval_pi_bernoulliMeasure (ι := ι) q j
  have hind := (iIndepFun_eval_pi_bernoulliMeasure ι q).indepFun hij
  have hm : Measurable (fun ω : ι → ℕ ↦ ω i * ω j) := Measurable.of_discrete
  have h01_coord (k : ι) : P {ω : ι → ℕ | ω k ≠ 0 ∧ ω k ≠ 1} = 0 := by
    change P ((fun ω : ι → ℕ ↦ ω k) ⁻¹' {n : ℕ | n ≠ 0 ∧ n ≠ 1}) = 0
    rw [← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
      (hasLaw_eval_pi_bernoulliMeasure (ι := ι) q k).map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q MeasurableSet.of_discrete (by simp) (by simp)
  have h01_prod : P {ω : ι → ℕ | ω i * ω j ≠ 0 ∧ ω i * ω j ≠ 1} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null (h01_coord i) (h01_coord j))
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
    by_cases hi0 : ω i = 0 <;> by_cases hj0 : ω j = 0 <;>
      by_cases hi1 : ω i = 1 <;> by_cases hj1 : ω j = 1 <;> simp_all
  have h1_prod : P {ω : ι → ℕ | ω i * ω j = 1} = (toNNReal (q * q) : ℝ≥0∞) := by
    have hpre : {ω : ι → ℕ | ω i * ω j = 1} =
        ((fun ω : ι → ℕ ↦ ω i) ⁻¹' {1}) ∩ ((fun ω : ι → ℕ ↦ ω j) ⁻¹' {1}) := by
      ext ω; simp [mul_eq_one]
    rw [hpre, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
      (measurableSet_singleton 1)]
    have h1_coord (k : ι) : P ((fun ω : ι → ℕ ↦ ω k) ⁻¹' {1}) = (toNNReal q : ℝ≥0∞) := by
      rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 1),
        (hasLaw_eval_pi_bernoulliMeasure (ι := ι) q k).map_eq]
      exact bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)
    rw [h1_coord i, h1_coord j, ← ENNReal.coe_mul]; congr 1
  refine ⟨hm.aemeasurable, ?_⟩
  have hprob : IsProbabilityMeasure (P.map (fun ω : ι → ℕ ↦ ω i * ω j)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact eq_bernoulliMeasure_of_zero_one
    (by rw [Measure.map_apply hm MeasurableSet.of_discrete]; exact h01_prod)
    (by rw [Measure.map_apply hm (measurableSet_singleton 1)]; exact h1_prod)

private lemma iIndepFun_mul_pi_bernoulli {ι κ : Type*} [Fintype ι] [Finite κ]
    (q : unitInterval) {e₁ e₂ : κ → ι} (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) (hdisj : ∀ w₁ w₂, e₁ w₁ ≠ e₂ w₂) :
    iIndepFun (fun (w : κ) (ω : ι → ℕ) ↦ ω (e₁ w) * ω (e₂ w))
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)) := by
  have := Fintype.ofFinite κ
  let P := Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)
  let Z : κ → (ι → ℕ) → ℕ × ℕ := fun w ω ↦ (ω (e₁ w), ω (e₂ w))
  have hZmeas : ∀ w, Measurable (Z w) := fun _ ↦ Measurable.of_discrete
  have hsum_inj : Function.Injective (Sum.elim e₁ e₂) := by
    rintro (w₁ | w₁) (w₂ | w₂) h
    · exact congrArg Sum.inl (he₁ h)
    · exact False.elim (hdisj w₁ w₂ h)
    · exact False.elim (hdisj w₂ w₁ h.symm)
    · exact congrArg Sum.inr (he₂ h)
  have hind_all := (iIndepFun_eval_pi_bernoulliMeasure ι q).precomp hsum_inj
  have hind_pair (w : κ) := (iIndepFun_eval_pi_bernoulliMeasure ι q).indepFun (hdisj w w)
  have hmap_eq : P.map (fun ω w ↦ Z w ω) = Measure.pi fun w ↦ P.map (Z w) := by
    rw [Measure.ext_iff_singleton]; intro x
    have hpre : (fun ω w ↦ Z w ω) ⁻¹' {x} = ⋂ s : κ ⊕ κ,
        (fun ω : ι → ℕ ↦ ω (Sum.elim e₁ e₂ s)) ⁻¹'
          {Sum.elim (fun w ↦ (x w).1) (fun w ↦ (x w).2) s} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff, Z,
        Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.ext_iff]; exact forall_and
    rw [Measure.map_apply (measurable_pi_iff.mpr hZmeas) (measurableSet_singleton x), hpre,
      hind_all.meas_iInter (fun _ ↦ ⟨_, measurableSet_singleton _, rfl⟩), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]; rw [← Finset.prod_mul_distrib, Measure.pi_singleton]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hw_pre : Z w ⁻¹' {x w} = ((fun ω : ι → ℕ ↦ ω (e₁ w)) ⁻¹' {(x w).1}) ∩
        ((fun ω : ι → ℕ ↦ ω (e₂ w)) ⁻¹' {(x w).2}) := by ext ω; simp [Z, Prod.ext_iff]
    rw [Measure.map_apply (hZmeas w) (measurableSet_singleton (x w)), hw_pre]
    exact ((hind_pair w).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton (x w).1) (measurableSet_singleton (x w).2)).symm
  exact ((iIndepFun_iff_map_fun_eq_pi_map (fun w ↦ (hZmeas w).aemeasurable)).mpr hmap_eq).comp
    (fun _ p ↦ p.1 * p.2) (fun _ ↦ Measurable.of_discrete)

private lemma hasLaw_sum_mul_pi_bernoulli {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : unitInterval) {e₁ e₂ : κ → ι} (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) (hdisj : ∀ w₁ w₂, e₁ w₁ ≠ e₂ w₂) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ w : κ, ω (e₁ w) * ω (e₂ w)) Bin(Fintype.card κ, q * q)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)) :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_mul_pi_bernoulli q he₁ he₂ hdisj) (fun w ↦ hasLaw_mul_bernoulli q (hdisj w w))

private lemma hasLaw_sum_coord_pi_bernoulli {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : unitInterval) {e : κ → ι} (he : Function.Injective e) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ w : κ, ω (e w)) Bin(Fintype.card κ, q)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)) :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    ((iIndepFun_eval_pi_bernoulliMeasure ι q).precomp he)
    (fun w ↦ hasLaw_eval_pi_bernoulliMeasure q (e w))

private lemma card_lt_pairs_mul_two_le (N : ℕ) :
    2 * ((Finset.univ : Finset (Fin N × Fin N)).filter (fun uv ↦ uv.1 < uv.2)).card ≤
      N * N - N := by
  let P := (Finset.univ : Finset (Fin N × Fin N)).filter (fun uv ↦ uv.1 < uv.2)
  let Q := (Finset.univ : Finset (Fin N × Fin N)).filter (fun uv ↦ uv.2 < uv.1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro uv hP hQ
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ; exact lt_asymm hP hQ
  have hsub : P ∪ Q ⊆ (Finset.univ : Finset (Fin N)).offDiag := fun uv huv ↦ by
    simp only [Finset.mem_union, P, Q, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag] at huv ⊢; exact huv.elim (fun h ↦ h.ne) (fun h ↦ h.ne')
  have hPQ : P.card = Q.card := Finset.card_bij (fun uv _ ↦ (uv.2, uv.1))
    (fun uv huv ↦ by simpa [P, Q] using huv)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun uv huv ↦ ⟨(uv.2, uv.1), by simpa [P, Q] using huv, Prod.ext rfl rfl⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hPQ, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin] at hle; change P.card + P.card ≤ N * N - N at hle; linarith

private lemma union_bound_lt_one {N a : ℕ} {p : ℝ} (hN : 12 ≤ N)
    (hlog : 17 * Real.log (N : ℝ) < (a : ℝ) * p ^ 2) :
    ((N ^ 2 + 3 * N : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hstep1 : ((N ^ 2 + 3 * N : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) <
      ((N : ℝ) ^ 2 + 3 * (N : ℝ)) * Real.exp (-(17 / 8 : ℝ) * Real.log (N : ℝ)) := by
    push_cast; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
  have hpow8 : (((N : ℝ) ^ 2 + 3 * (N : ℝ)) * Real.exp (-(17 / 8 : ℝ) * Real.log (N : ℝ))) ^ 8 <
      (1 : ℝ) ^ 8 := by
    have hpow_exp : (Real.exp (-(17 / 8 : ℝ) * Real.log (N : ℝ))) ^ 8 = ((N : ℝ) ^ 17)⁻¹ := by
      rw [← Real.exp_nat_mul, show (8 : ℕ) * (-(17 / 8 : ℝ) * Real.log (N : ℝ)) =
        -((17 : ℕ) * Real.log (N : ℝ)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hNpos]
    have hpoly : ((N : ℝ) ^ 2 + 3 * (N : ℝ)) ^ 8 < (N : ℝ) ^ 17 := by
      have hpow_3 : ((N : ℝ) + 3) ^ 8 ≤ ((5 / 4 : ℝ) ^ 8) * (N : ℝ) ^ 8 :=
        (pow_le_pow_left₀ (by positivity) (by linarith : (N : ℝ) + 3 ≤ 5 / 4 * N) 8).trans_eq
          (by ring)
      have h54 : (5 / 4 : ℝ) ^ 8 < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN12
      have hpos8 : 0 < (N : ℝ) ^ 8 := by positivity
      calc ((N : ℝ) ^ 2 + 3 * (N : ℝ)) ^ 8 = (N : ℝ) ^ 8 * ((N : ℝ) + 3) ^ 8 := by
            rw [show (N : ℝ) ^ 2 + 3 * (N : ℝ) = (N : ℝ) * ((N : ℝ) + 3) by ring, mul_pow]
        _ ≤ (N : ℝ) ^ 8 * ((5 / 4 : ℝ) ^ 8 * (N : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_left hpow_3 (by positivity)
        _ < (N : ℝ) ^ 8 * ((N : ℝ) * (N : ℝ) ^ 8) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h54 hpos8) hpos8
        _ = (N : ℝ) ^ 17 := by ring
    rw [mul_pow, hpow_exp, one_pow]
    exact (mul_lt_mul_of_pos_right hpoly (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  exact hstep1.trans (lt_of_pow_lt_pow_left₀ 8 (by positivity) hpow8)

private lemma ncard_setOf_eq_one_eq_sum {α : Type*} [Fintype α] {f : α → ℕ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : {x : α | f x = 1}.ncard = ∑ x : α, f x := by
  classical
  have hfin : {x : α | f x = 1} = ((Finset.univ.filter fun x : α ↦ f x = 1) : Set α) := by
    ext x; simp
  rw [hfin, Set.ncard_coe_finset, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ (by rcases hf x with h | h <;> simp [h])

private def randDeg₁ (a b : ℕ) : (Fin a ⊕ Fin b) → (CrossingEdge a b → ℕ) → ℕ
  | Sum.inl i, ω => ∑ v : Fin a ⊕ Fin b, ω ⟨(Sum.inl i, v), Or.inl rfl⟩
  | Sum.inr j, ω => ∑ i : Fin a, ω ⟨(Sum.inr j, Sum.inl i), Or.inr rfl⟩

private def randDeg₂ (a b : ℕ) : (Fin a ⊕ Fin b) → (CrossingEdge a b → ℕ) → ℕ
  | Sum.inl i, ω => ∑ u : Fin a ⊕ Fin b, ω ⟨(u, Sum.inl i), Or.inr rfl⟩
  | Sum.inr j, ω => ∑ i : Fin a, ω ⟨(Sum.inl i, Sum.inr j), Or.inl rfl⟩

private def randComm₁ (a b : ℕ) (u v : Fin a ⊕ Fin b) (ω : CrossingEdge a b → ℕ) : ℕ :=
  ∑ w : Fin a, ω ⟨(u, Sum.inl w), Or.inr rfl⟩ * ω ⟨(v, Sum.inl w), Or.inr rfl⟩

private def randComm₂ (a b : ℕ) (u v : Fin a ⊕ Fin b) (ω : CrossingEdge a b → ℕ) : ℕ :=
  ∑ w : Fin a, ω ⟨(Sum.inl w, u), Or.inl rfl⟩ * ω ⟨(Sum.inl w, v), Or.inl rfl⟩

private lemma binomial_chernoff_bad_tails {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {a b n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (han : a ≤ n) (hnab : n ≤ a + b) (hX : HasLaw X Bin(n, ⟨p, hp0.le, hp1.le⟩) μ) :
    μ.real {ω | (X ω : ℝ) ≤ (1 / 2 : ℝ) * a * p} ≤ Real.exp (-(a : ℝ) * p ^ 2 / 8) ∧
      μ.real {ω | 2 * ((a : ℝ) + (b : ℝ)) * p ≤ (X ω : ℝ)} ≤
        Real.exp (-(a : ℝ) * p ^ 2 / 8) := by
  let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have han' : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr han
  have hnab' : (n : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hnab
  have hp2 : p ^ 2 ≤ p := by nlinarith
  refine ⟨?_, ?_⟩
  · have hsub : {ω | (X ω : ℝ) ≤ (1 / 2 : ℝ) * a * p} ⊆
        {ω | (X ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((q : ℝ) * n)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.trans (by dsimp [q]; nlinarith)
    have hch := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX
      (δ := (1 / 2 : ℝ)) (by norm_num)
    rw [show -((q : ℝ) * n) * (1 / 2 : ℝ) ^ 2 / 2 = -(p * (n : ℝ)) / 8 by dsimp [q]; ring] at hch
    exact (measureReal_mono hsub).trans (hch.trans (Real.exp_le_exp.mpr (by nlinarith)))
  · have hsub : {ω | 2 * ((a : ℝ) + (b : ℝ)) * p ≤ (X ω : ℝ)} ⊆
        {ω | (1 + (1 : ℝ)) * ((q : ℝ) * n) ≤ (X ω : ℝ)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact (by dsimp [q]; nlinarith : (1 + (1 : ℝ)) * ((q : ℝ) * n) ≤ _).trans hω
    have hch := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX
      (δ := (1 : ℝ)) (by norm_num) (by norm_num)
    rw [show -((q : ℝ) * n) * (1 : ℝ) ^ 2 / 3 = -(p * (n : ℝ)) / 3 by dsimp [q]; ring] at hch
    exact (measureReal_mono hsub).trans (hch.trans (Real.exp_le_exp.mpr (by nlinarith)))

private lemma deg_union_bad_le {a b : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (D : (Fin a ⊕ Fin b) → (CrossingEdge a b → ℕ) → ℕ)
    (hD : ∀ u : Fin a ⊕ Fin b, u.elim
      (fun _ ↦ HasLaw (D u) Bin(a + b, ⟨p, hp0.le, hp1.le⟩)
        (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)))
      (fun _ ↦ HasLaw (D u) Bin(a, ⟨p, hp0.le, hp1.le⟩)
        (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)))) :
    (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)).real
        (⋃ u, {ω | (D u ω : ℝ) ≤ (1 / 2 : ℝ) * a * p}) ≤
        ((a + b : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) ∧
      (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)).real
        (⋃ u, {ω | 2 * (a + b) * p ≤ (D u ω : ℝ)}) ≤
        ((a + b : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) := by
  have hcard : ((Finset.univ : Finset (Fin a ⊕ Fin b)).card : ℝ) *
      Real.exp (-(a : ℝ) * p ^ 2 / 8) = ((a + b : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have htail : ∀ u : Fin a ⊕ Fin b,
      (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)).real
          {ω | (D u ω : ℝ) ≤ (1 / 2 : ℝ) * a * p} ≤ Real.exp (-(a : ℝ) * p ^ 2 / 8) ∧
        (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)).real
          {ω | 2 * ((a : ℝ) + (b : ℝ)) * p ≤ (D u ω : ℝ)} ≤ Real.exp (-(a : ℝ) * p ^ 2 / 8)
    | Sum.inl i =>
        binomial_chernoff_bad_tails hp0 hp1 (Nat.le_add_right a b) le_rfl (hD (Sum.inl i))
    | Sum.inr j =>
        binomial_chernoff_bad_tails hp0 hp1 le_rfl (Nat.le_add_right a b) (hD (Sum.inr j))
  refine ⟨(measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun u _ ↦
      (htail u).1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])),
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun u _ ↦
      (htail u).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))⟩

private lemma comm_union_bad_le {a b : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (C : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → (CrossingEdge a b → ℕ) → ℕ)
    (hC : ∀ {u v}, u ≠ v → HasLaw (C u v) Bin(a, ⟨p, hp0.le, hp1.le⟩ * ⟨p, hp0.le, hp1.le⟩)
      (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩))) :
    (Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, ⟨p, hp0.le, hp1.le⟩)).real
        (⋃ uv : {uv : Fin (a + b) × Fin (a + b) // uv.1 < uv.2},
          {ω | (C (finSumFinEquiv.symm uv.1.1) (finSumFinEquiv.symm uv.1.2) ω : ℝ) ≤
            (1 / 2 : ℝ) * p ^ 2 * a}) ≤
      (Fintype.card {uv : Fin (a + b) × Fin (a + b) // uv.1 < uv.2} : ℝ) *
        Real.exp (-(a : ℝ) * p ^ 2 / 8) := by
  let q : unitInterval := ⟨p, hp0.le, hp1.le⟩; let q2 : unitInterval := q * q
  let μ : Measure (CrossingEdge a b → ℕ) := Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, q)
  have hcomm_bound {X : (CrossingEdge a b → ℕ) → ℕ} (hX : HasLaw X Bin(a, q2) μ) :
      μ.real {ω | (X ω : ℝ) ≤ (1 / 2 : ℝ) * p ^ 2 * a} ≤ Real.exp (-(a : ℝ) * p ^ 2 / 8) := by
    have hch := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX (δ := (1 / 2 : ℝ))
      (by norm_num)
    have hq2 : (q2 : ℝ) = p ^ 2 := by dsimp [q2, q]; ring
    rwa [show (1 - (1 / 2 : ℝ)) * ((q2 : ℝ) * a) = (1 / 2 : ℝ) * p ^ 2 * a by rw [hq2]; ring,
      show -((q2 : ℝ) * a) * (1 / 2 : ℝ) ^ 2 / 2 = -(a : ℝ) * p ^ 2 / 8 by rw [hq2]; ring] at hch
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ uv : {uv : Fin (a + b) × Fin (a + b) // uv.1 < uv.2},
        μ.real {ω | (C (finSumFinEquiv.symm uv.1.1) (finSumFinEquiv.symm uv.1.2) ω : ℝ) ≤
          (1 / 2 : ℝ) * p ^ 2 * a}
      ≤ ∑ _uv : {uv : Fin (a + b) × Fin (a + b) // uv.1 < uv.2},
          Real.exp (-(a : ℝ) * p ^ 2 / 8) := Finset.sum_le_sum fun uv _ ↦
          hcomm_bound (hC (finSumFinEquiv.symm.injective.ne uv.2.ne))
    _ = (Fintype.card {uv : Fin (a + b) × Fin (a + b) // uv.1 < uv.2} : ℝ) *
          Real.exp (-(a : ℝ) * p ^ 2 / 8) := by simp

private lemma exists_good_crossingEdge_assignment {a b : ℕ} {p : ℝ}
    (ha : 12 ≤ a) (hp0 : 0 < p) (hp1 : p < 1)
    (hlog : 17 * Real.log ((a : ℝ) + (b : ℝ)) < (a : ℝ) * p ^ 2) :
    ∃ ω : CrossingEdge a b → ℕ,
      (∀ e, ω e = 0 ∨ ω e = 1) ∧
      (∀ u, (1 / 2 : ℝ) * a * p < (randDeg₁ a b u ω : ℝ) ∧
        (randDeg₁ a b u ω : ℝ) < 2 * (a + b) * p) ∧
      (∀ v, (1 / 2 : ℝ) * a * p < (randDeg₂ a b v ω : ℝ) ∧
        (randDeg₂ a b v ω : ℝ) < 2 * (a + b) * p) ∧
      (∀ {u v}, u ≠ v → (1 / 2 : ℝ) * p ^ 2 * a < (randComm₁ a b u v ω : ℝ)) ∧
      (∀ {u v}, u ≠ v → (1 / 2 : ℝ) * p ^ 2 * a < (randComm₂ a b u v ω : ℝ)) := by
  let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
  let μ : Measure (CrossingEdge a b → ℕ) := Measure.pi fun _ : CrossingEdge a b ↦ Ber((1 : ℕ), 0, q)
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hD₁ := deg_union_bad_le hp0 hp1 (randDeg₁ a b) fun u ↦ by cases u with
    | inl i =>
      have h := hasLaw_sum_coord_pi_bernoulli q
        (fun _ _ h ↦ by simpa using congrArg (fun x : CrossingEdge a b ↦ x.1.2) h)
        (e := fun v : Fin a ⊕ Fin b ↦ (⟨(Sum.inl i, v), Or.inl rfl⟩ : CrossingEdge a b))
      rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    | inr j =>
      have h := hasLaw_sum_coord_pi_bernoulli q
        (fun _ _ h ↦ by simpa using congrArg (fun x : CrossingEdge a b ↦ x.1.2) h)
        (e := fun i : Fin a ↦ (⟨(Sum.inr j, Sum.inl i), Or.inr rfl⟩ : CrossingEdge a b))
      rwa [Fintype.card_fin] at h
  have hD₂ := deg_union_bad_le hp0 hp1 (randDeg₂ a b) fun v ↦ by cases v with
    | inl i =>
      have h := hasLaw_sum_coord_pi_bernoulli q
        (fun _ _ h ↦ by simpa using congrArg (fun x : CrossingEdge a b ↦ x.1.1) h)
        (e := fun u : Fin a ⊕ Fin b ↦ (⟨(u, Sum.inl i), Or.inr rfl⟩ : CrossingEdge a b))
      rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    | inr j =>
      have h := hasLaw_sum_coord_pi_bernoulli q
        (fun _ _ h ↦ by simpa using congrArg (fun x : CrossingEdge a b ↦ x.1.1) h)
        (e := fun i : Fin a ↦ (⟨(Sum.inl i, Sum.inr j), Or.inl rfl⟩ : CrossingEdge a b))
      rwa [Fintype.card_fin] at h
  have hC₁ := comm_union_bad_le hp0 hp1 (randComm₁ a b) fun {u v} huv ↦ by
    have h := hasLaw_sum_mul_pi_bernoulli q
      (e₁ := fun w : Fin a ↦ (⟨(u, Sum.inl w), Or.inr rfl⟩ : CrossingEdge a b))
      (e₂ := fun w : Fin a ↦ (⟨(v, Sum.inl w), Or.inr rfl⟩ : CrossingEdge a b))
      (fun _ _ h ↦ by simpa using congrArg (fun x ↦ x.1.2) h)
      (fun _ _ h ↦ by simpa using congrArg (fun x ↦ x.1.2) h)
      (fun _ _ h ↦ huv (congrArg (fun x ↦ x.1.1) h))
    rwa [Fintype.card_fin] at h
  have hC₂ := comm_union_bad_le hp0 hp1 (randComm₂ a b) fun {u v} huv ↦ by
    have h := hasLaw_sum_mul_pi_bernoulli q
      (e₁ := fun w : Fin a ↦ (⟨(Sum.inl w, u), Or.inl rfl⟩ : CrossingEdge a b))
      (e₂ := fun w : Fin a ↦ (⟨(Sum.inl w, v), Or.inl rfl⟩ : CrossingEdge a b))
      (fun _ _ h ↦ by simpa using congrArg (fun x ↦ x.1.1) h)
      (fun _ _ h ↦ by simpa using congrArg (fun x ↦ x.1.1) h)
      (fun _ _ h ↦ huv (congrArg (fun x ↦ x.1.2) h))
    rwa [Fintype.card_fin] at h
  let PairIdx := {uv : Fin (a + b) × Fin (a + b) // uv.1 < uv.2}
  let E_supp : Set (CrossingEdge a b → ℕ) := ⋃ e : CrossingEdge a b, {ω | ω e ≠ 0 ∧ ω e ≠ 1}
  let E_low₁ := ⋃ u : Fin a ⊕ Fin b, {ω | (randDeg₁ a b u ω : ℝ) ≤ (1 / 2 : ℝ) * a * p}
  let E_high₁ := ⋃ u : Fin a ⊕ Fin b, {ω | 2 * (a + b) * p ≤ (randDeg₁ a b u ω : ℝ)}
  let E_low₂ := ⋃ v : Fin a ⊕ Fin b, {ω | (randDeg₂ a b v ω : ℝ) ≤ (1 / 2 : ℝ) * a * p}
  let E_high₂ := ⋃ v : Fin a ⊕ Fin b, {ω | 2 * (a + b) * p ≤ (randDeg₂ a b v ω : ℝ)}
  let E_comm₁ := ⋃ uv : PairIdx, {ω | (randComm₁ a b (finSumFinEquiv.symm uv.1.1)
    (finSumFinEquiv.symm uv.1.2) ω : ℝ) ≤ (1 / 2 : ℝ) * p ^ 2 * a}
  let E_comm₂ := ⋃ uv : PairIdx, {ω | (randComm₂ a b (finSumFinEquiv.symm uv.1.1)
    (finSumFinEquiv.symm uv.1.2) ω : ℝ) ≤ (1 / 2 : ℝ) * p ^ 2 * a}
  have hE_supp : μ.real E_supp = 0 := by
    refine le_antisymm ((measureReal_iUnion_fintype_le _).trans ?_) measureReal_nonneg
    have hterm (e : CrossingEdge a b) :
        μ.real {ω : CrossingEdge a b → ℕ | ω e ≠ 0 ∧ ω e ≠ 1} = 0 := by
      rw [(hasLaw_eval_pi_bernoulliMeasure (ι := CrossingEdge a b) q e).measureReal_eq
        (p := fun n : ℕ ↦ n ≠ 0 ∧ n ≠ 1) MeasurableSet.of_discrete]
      exact bernoulliMeasure_real_apply_of_notMem_of_notMem q
        MeasurableSet.of_discrete (by simp) (by simp)
    simp [hterm]
  let Bad := E_supp ∪ E_low₁ ∪ E_high₁ ∪ E_low₂ ∪ E_high₂ ∪ E_comm₁ ∪ E_comm₂
  have hBad_lt : μ.real Bad < 1 := by
    have hU : μ.real Bad ≤ μ.real E_supp + μ.real E_low₁ + μ.real E_high₁ + μ.real E_low₂ +
        μ.real E_high₂ + μ.real E_comm₁ + μ.real E_comm₂ := by
      linarith [measureReal_union_le (μ := μ)
          (E_supp ∪ E_low₁ ∪ E_high₁ ∪ E_low₂ ∪ E_high₂ ∪ E_comm₁) E_comm₂,
        measureReal_union_le (μ := μ) (E_supp ∪ E_low₁ ∪ E_high₁ ∪ E_low₂ ∪ E_high₂) E_comm₁,
        measureReal_union_le (μ := μ) (E_supp ∪ E_low₁ ∪ E_high₁ ∪ E_low₂) E_high₂,
        measureReal_union_le (μ := μ) (E_supp ∪ E_low₁ ∪ E_high₁) E_low₂,
        measureReal_union_le (μ := μ) (E_supp ∪ E_low₁) E_high₁,
        measureReal_union_le (μ := μ) E_supp E_low₁]
    have hPair_le : 2 * Fintype.card PairIdx ≤ (a + b) * (a + b) - (a + b) := by
      rw [Fintype.card_subtype]; exact card_lt_pairs_mul_two_le (a + b)
    have hcoef : ((4 * (a + b) + 2 * Fintype.card PairIdx : ℕ) : ℝ) ≤
        (((a + b) ^ 2 + 3 * (a + b) : ℕ) : ℝ) := by
      have : 1 ≤ a + b := by omega
      have : a + b ≤ (a + b) * (a + b) := Nat.le_mul_self (a + b)
      rw [sq]; exact Nat.cast_le.mpr (by omega)
    push_cast at hD₁ hD₂
    have hsum_le : μ.real Bad ≤
        (((a + b) ^ 2 + 3 * (a + b) : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) := calc
      μ.real Bad ≤ ((4 * (a + b) + 2 * Fintype.card PairIdx : ℕ) : ℝ) *
          Real.exp (-(a : ℝ) * p ^ 2 / 8) := by
        push_cast; linarith [hU, hE_supp, hD₁.1, hD₁.2, hD₂.1, hD₂.2, hC₁, hC₂]
      _ ≤ (((a + b) ^ 2 + 3 * (a + b) : ℕ) : ℝ) * Real.exp (-(a : ℝ) * p ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    exact hsum_le.trans_lt (union_bound_lt_one (by omega : 12 ≤ a + b) (by simpa using hlog))
  obtain ⟨ω, hω⟩ : ∃ ω : CrossingEdge a b → ℕ, ω ∉ Bad := by
    by_contra hnone; push Not at hnone
    have hBad : Bad = Set.univ := Set.eq_univ_of_forall hnone
    rw [hBad, measureReal_def, measure_univ, ENNReal.toReal_one] at hBad_lt
    exact lt_irrefl (1 : ℝ) hBad_lt
  have ⟨hωS, hωL₁, hωH₁, hωL₂, hωH₂, hωC₁, hωC₂⟩ :
      ω ∉ E_supp ∧ ω ∉ E_low₁ ∧ ω ∉ E_high₁ ∧ ω ∉ E_low₂ ∧
      ω ∉ E_high₂ ∧ ω ∉ E_comm₁ ∧ ω ∉ E_comm₂ := by
    simpa only [Bad, Set.mem_union, not_or, and_assoc] using hω
  have hω_comm (C : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → (CrossingEdge a b → ℕ) → ℕ)
      (hC_symm : ∀ u v, C u v ω = C v u ω)
      (hE : ω ∉ ⋃ uv : PairIdx, {ω' | (C (finSumFinEquiv.symm uv.1.1)
        (finSumFinEquiv.symm uv.1.2) ω' : ℝ) ≤ (1 / 2 : ℝ) * p ^ 2 * a})
      {u v : Fin a ⊕ Fin b} (huv : u ≠ v) : (1 / 2 : ℝ) * p ^ 2 * a < (C u v ω : ℝ) := by
    rcases lt_or_gt_of_ne (finSumFinEquiv.injective.ne huv) with hlt | hlt
    · by_contra hle; push Not at hle
      exact hE (Set.mem_iUnion.mpr ⟨⟨(finSumFinEquiv u, finSumFinEquiv v), hlt⟩,
        by simpa using hle⟩)
    · by_contra hle; push Not at hle; rw [hC_symm u v] at hle
      exact hE (Set.mem_iUnion.mpr ⟨⟨(finSumFinEquiv v, finSumFinEquiv u), hlt⟩,
        by simpa using hle⟩)
  refine ⟨ω, fun e ↦ by by_contra h01; push Not at h01; exact hωS (Set.mem_iUnion.mpr ⟨e, h01⟩),
    fun u ↦ ⟨by by_contra hle; push Not at hle; exact hωL₁ (Set.mem_iUnion.mpr ⟨u, hle⟩),
      by by_contra hle; push Not at hle; exact hωH₁ (Set.mem_iUnion.mpr ⟨u, hle⟩)⟩,
    fun v ↦ ⟨by by_contra hle; push Not at hle; exact hωL₂ (Set.mem_iUnion.mpr ⟨v, hle⟩),
      by by_contra hle; push Not at hle; exact hωH₂ (Set.mem_iUnion.mpr ⟨v, hle⟩)⟩,
    hω_comm (randComm₁ a b) (fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) hωC₁,
    hω_comm (randComm₂ a b) (fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) hωC₂⟩

private lemma randomAbcGraph_isAbcColouring {a b : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : CrossingEdge a b → ℕ} (hω_supp : ∀ e, ω e = 0 ∨ ω e = 1)
    (hω_deg₁ : ∀ u, (1 / 2 : ℝ) * a * p < (randDeg₁ a b u ω : ℝ) ∧
      (randDeg₁ a b u ω : ℝ) < 2 * (a + b) * p)
    (hω_deg₂ : ∀ v, (1 / 2 : ℝ) * a * p < (randDeg₂ a b v ω : ℝ) ∧
      (randDeg₂ a b v ω : ℝ) < 2 * (a + b) * p)
    (hω_comm₁ : ∀ {u v}, u ≠ v → (1 / 2 : ℝ) * p ^ 2 * a < (randComm₁ a b u v ω : ℝ))
    (hω_comm₂ : ∀ {u v}, u ≠ v → (1 / 2 : ℝ) * p ^ 2 * a < (randComm₂ a b u v ω : ℝ)) :
    IsAbcColouring (randomAbcGraph a b ω) a b ((1 / 2 : ℝ) * a * p) (2 * (a + b) * p)
      (Nat.floor ((1 / 2 : ℝ) * p ^ 2 * a)) := by
  have hdeg₁_eq (u : Fin a ⊕ Fin b) :
      ((randomAbcGraph a b ω).neighborSet (Sum.inl u) ∩ Set.range Sum.inr).ncard =
        randDeg₁ a b u ω := by
    cases u with
    | inl i =>
      have hnb : (randomAbcGraph a b ω).neighborSet (Sum.inl (Sum.inl i)) ∩ Set.range Sum.inr =
          Sum.inr '' {v : Fin a ⊕ Fin b | ω ⟨(Sum.inl i, v), Or.inl rfl⟩ = 1} := by
        ext y; rcases y with y | y <;> simp [randomAbcGraph]
      rw [hnb, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact ncard_setOf_eq_one_eq_sum (fun v ↦ hω_supp _)
    | inr j =>
      have hnb : (randomAbcGraph a b ω).neighborSet (Sum.inl (Sum.inr j)) ∩ Set.range Sum.inr =
          (Sum.inr ∘ Sum.inl) '' {i : Fin a | ω ⟨(Sum.inr j, Sum.inl i), Or.inr rfl⟩ = 1} := by
        ext y; rcases y with y | (i | j') <;> simp [randomAbcGraph]
      rw [hnb, Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective)]
      exact ncard_setOf_eq_one_eq_sum (fun _ ↦ hω_supp _)
  have hdeg₂_eq (v : Fin a ⊕ Fin b) :
      ((randomAbcGraph a b ω).neighborSet (Sum.inr v) ∩ Set.range Sum.inl).ncard =
        randDeg₂ a b v ω := by
    cases v with
    | inl i =>
      have hnb : (randomAbcGraph a b ω).neighborSet (Sum.inr (Sum.inl i)) ∩ Set.range Sum.inl =
          Sum.inl '' {u : Fin a ⊕ Fin b | ω ⟨(u, Sum.inl i), Or.inr rfl⟩ = 1} := by
        ext x; rcases x with x | x <;> simp [randomAbcGraph]
      rw [hnb, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact ncard_setOf_eq_one_eq_sum (fun u ↦ hω_supp _)
    | inr j =>
      have hnb : (randomAbcGraph a b ω).neighborSet (Sum.inr (Sum.inr j)) ∩ Set.range Sum.inl =
          (Sum.inl ∘ Sum.inl) '' {i : Fin a | ω ⟨(Sum.inl i, Sum.inr j), Or.inl rfl⟩ = 1} := by
        ext x; rcases x with (i | j') | x <;> simp [randomAbcGraph]
      rw [hnb, Set.ncard_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective)]
      exact ncard_setOf_eq_one_eq_sum (fun _ ↦ hω_supp _)
  have hfloor_le : (Nat.floor ((1 / 2 : ℝ) * p ^ 2 * a) : ℝ) ≤ (1 / 2 : ℝ) * p ^ 2 * a :=
    Nat.floor_le (by positivity)
  have hp2_le : (1 / 2 : ℝ) * p ^ 2 * a ≤ (1 / 2 : ℝ) * a * p := by
    have : p ^ 2 ≤ p := by nlinarith
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; nlinarith
  have hprod_01 (e₁ e₂ : CrossingEdge a b) : ω e₁ * ω e₂ = 0 ∨ ω e₁ * ω e₂ = 1 := by
    rcases hω_supp e₁ with h | h <;> rcases hω_supp e₂ with h' | h' <;> simp [h, h']
  refine isAbcColouring_sumBlocks (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ ⟨h, _⟩ ↦ h)
    (fun u ↦ by rw [hdeg₁_eq u]; exact ⟨(hω_deg₁ u).1.le, (hω_deg₁ u).2.le⟩)
    (fun v ↦ by rw [hdeg₂_eq v]; exact ⟨(hω_deg₂ v).1.le, (hω_deg₂ v).2.le⟩) ?_ ?_
  · intro u v; by_cases huv : u = v
    · subst huv; rw [Set.inter_self, hdeg₁_eq u]
      exact hfloor_le.trans (hp2_le.trans (hω_deg₁ u).1.le)
    · have hsub : (Sum.inr ∘ Sum.inl) ''
          {w : Fin a | ω ⟨(u, Sum.inl w), Or.inr rfl⟩ * ω ⟨(v, Sum.inl w), Or.inr rfl⟩ = 1} ⊆
          (randomAbcGraph a b ω).neighborSet (Sum.inl u) ∩
            (randomAbcGraph a b ω).neighborSet (Sum.inl v) ∩ Set.range Sum.inr := by
        rintro _ ⟨w, hw, rfl⟩; simp only [Set.mem_ofPred_eq, mul_eq_one] at hw
        exact ⟨⟨⟨Or.inr rfl, hw.1⟩, ⟨Or.inr rfl, hw.2⟩⟩, ⟨Sum.inl w, rfl⟩⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
        ncard_setOf_eq_one_eq_sum (fun _ ↦ hprod_01 _ _)] at hle
      exact hfloor_le.trans ((hω_comm₁ huv).le.trans (Nat.cast_le.mpr hle))
  · intro u v; by_cases huv : u = v
    · subst huv; rw [Set.inter_self, hdeg₂_eq u]
      exact hfloor_le.trans (hp2_le.trans (hω_deg₂ u).1.le)
    · have hsub : (Sum.inl ∘ Sum.inl) ''
          {w : Fin a | ω ⟨(Sum.inl w, u), Or.inl rfl⟩ * ω ⟨(Sum.inl w, v), Or.inl rfl⟩ = 1} ⊆
          (randomAbcGraph a b ω).neighborSet (Sum.inr u) ∩
            (randomAbcGraph a b ω).neighborSet (Sum.inr v) ∩ Set.range Sum.inl := by
        rintro _ ⟨w, hw, rfl⟩; simp only [Set.mem_ofPred_eq, mul_eq_one] at hw
        exact ⟨⟨⟨Or.inl rfl, hw.1⟩, ⟨Or.inl rfl, hw.2⟩⟩, ⟨Sum.inl w, rfl⟩⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
        ncard_setOf_eq_one_eq_sum (fun _ ↦ hprod_01 _ _)] at hle
      exact hfloor_le.trans ((hω_comm₂ huv).le.trans (Nat.cast_le.mpr hle))

/-- **Probabilistic colouring**: for every `12 ≤ a`, `b : ℕ`, and `0 < p < 1` satisfying
`17 * log (a + b) < a * p ^ 2`, there exists an
`(a, b; (1 / 2) * a * p, 2 * (a + b) * p, ⌊(1 / 2) * p ^ 2 * a⌋)`-colouring on `2 * (a + b)`
vertices. -/
theorem exists_abcColouring_c {a b : ℕ} {p : ℝ} (ha : 12 ≤ a) (hp0 : 0 < p) (hp1 : p < 1)
    (hlog : 17 * Real.log ((a : ℝ) + (b : ℝ)) < (a : ℝ) * p ^ 2) :
    ∃ G : SimpleGraph (Fin (2 * (a + b))),
      IsAbcColouring G a b ((1 / 2 : ℝ) * a * p) (2 * (a + b) * p)
        (Nat.floor ((1 / 2 : ℝ) * p ^ 2 * a)) := by
  obtain ⟨ω, hsupp, hdeg₁, hdeg₂, hcomm₁, hcomm₂⟩ :=
    exists_good_crossingEdge_assignment ha hp0 hp1 hlog
  let e : (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b) ≃ Fin (2 * (a + b)) :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (two_mul (a + b)).symm))
  exact exists_isAbcColouring_of_equiv e
    (randomAbcGraph_isAbcColouring hp0 hp1 hsupp hdeg₁ hdeg₂ hcomm₁ hcomm₂)

end PartC

end Papers.arxiv_2606_11410
