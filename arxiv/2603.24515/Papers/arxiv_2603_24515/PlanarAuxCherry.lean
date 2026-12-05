module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24515.AffineIncidence
public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Auxiliary Planar Graphs, $1$-Subdivision Lifting, and Cherry Counting

This module builds on `Papers.arxiv_2603_24515.AffineIncidence` to formalize the auxiliary
planar graph lifting and cherry-counting extremal bounds of Conlon, Mulrenin, and Pohoata
(*Two counterexamples to a conjecture about even cycles*, arXiv:2603.24515v1)
under standard Lean axioms:

1. **Auxiliary planar graphs $G_\Pi^{i, j}(H)$**: `planarAuxGraph`, its containment in
   `completeBipartiteGraph (linesInPlane K₁ P) (linesInPlane K₂ P)`, and decidability over
   finite fields.
2. **General $1$-subdivision lifting**: `oneSubdivision_isContained_of_planarAuxGraph` lifts any
   subgraph `B ⊑ planarAuxGraph H hK₁sub hK₂sub P` to `B.oneSubdivision ⊑ H`.
3. **Eight-cycle specialization**: `cycleGraphFourOneSubdivisionIso` establishes
   `(cycleGraph 4).oneSubdivision ≃g cycleGraph 8`, and `free_cycleGraph_four_planarAuxGraph`
   proves that every `planarAuxGraph` of a $C_8$-free subgraph `H` is $C_4$-free.
4. **Cherry double-counting & extremal bounds**: `sum_choose_two_degree_inl_eq_sum_planarAuxGraph`,
   `choose_two_degree_inl_lower_bound`, `card_edgeFinset_le_of_free_cycleGraph_eight_fin_five`
   (`#H.edgeFinset ≤ 2 * q ^ (23 / 4)` in $\mathbb{F}_q^5$), and
   `card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph`
   (`#H.edgeFinset ≤ (1 + √(t + s)) * q ^ (k + 1 - 1 / (2 * s))` in $\mathbb{F}_q^k$ for `k ≥ 2`).

## Main declarations

- `Papers.arxiv_2603_24515.planarAuxGraph`
- `Papers.arxiv_2603_24515.oneSubdivision_isContained_of_planarAuxGraph`
- `Papers.arxiv_2603_24515.cycleGraphFourOneSubdivisionIso`
- `Papers.arxiv_2603_24515.free_cycleGraph_four_planarAuxGraph`
- `Papers.arxiv_2603_24515.sum_choose_two_degree_inl_eq_sum_planarAuxGraph`
- `Papers.arxiv_2603_24515.choose_two_degree_inl_lower_bound`
- `Papers.arxiv_2603_24515.card_edgeFinset_le_of_free_cycleGraph_eight_fin_five`
- `Papers.arxiv_2603_24515.card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph`

## Source correspondence

All labels below refer to `cycles.tex`:
- `\label{lem: no-rectangles}`: `planarAuxGraph`, `oneSubdivision_isContained_of_planarAuxGraph`,
  `cycleGraphFourOneSubdivisionIso`, `free_cycleGraph_four_planarAuxGraph`.
- `\label{eq: psi-one-hand}` and `\label{eq: psi-other-hand}`:
  `sum_choose_two_degree_inl_eq_sum_planarAuxGraph`, `choose_two_degree_inl_lower_bound`.
- `\label{thm: main}` upper bound: `card_edgeFinset_le_of_free_cycleGraph_eight_fin_five`.
- Section 4 $1$-subdivision generalization:
  `card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph
open scoped Affine

namespace Papers.arxiv_2603_24515

open scoped Papers.arxiv_2603_24515

section PlanarAuxAndCherryCounting

/-- The **auxiliary planar bipartite graph** $G_P^{1, 2}(H)$ on
`linesInPlane K₁ P ⊕ linesInPlane K₂ P` associated with a subgraph
`H : SimpleGraph ((Fin k → F) ⊕ ℒ)` (`K₁ ⊆ ℒ`, `K₂ ⊆ ℒ`): `.inl ℓ₁` and `.inr ℓ₂` are adjacent iff
there exists `x ∈ ℓ₁.1 ∩ ℓ₂.1` whose incidences with both `ℓ₁` and `ℓ₂` are edges of `H`. -/
def planarAuxGraph {F : Type*} [Field F] {k : ℕ} {ℒ : Set (AffineSubspace F (Fin k → F))}
    (H : SimpleGraph ((Fin k → F) ⊕ ℒ)) {K₁ K₂ : Set (AffineSubspace F (Fin k → F))}
    (hK₁ : K₁ ⊆ ℒ) (hK₂ : K₂ ⊆ ℒ) (P : AffineSubspace F (Fin k → F)) :
    SimpleGraph (linesInPlane K₁ P ⊕ linesInPlane K₂ P) where
  Adj
    | .inl ℓ₁, .inr ℓ₂ =>
      ∃ x : Fin k → F, (x ∈ (ℓ₁ : AffineSubspace F (Fin k → F)) ∧
          x ∈ (ℓ₂ : AffineSubspace F (Fin k → F))) ∧
        H.Adj (.inl x) (.inr ⟨ℓ₁.1, hK₁ ℓ₁.2.1⟩) ∧ H.Adj (.inl x) (.inr ⟨ℓ₂.1, hK₂ ℓ₂.2.1⟩)
    | .inr ℓ₂, .inl ℓ₁ =>
      ∃ x : Fin k → F, (x ∈ (ℓ₁ : AffineSubspace F (Fin k → F)) ∧
          x ∈ (ℓ₂ : AffineSubspace F (Fin k → F))) ∧
        H.Adj (.inl x) (.inr ⟨ℓ₁.1, hK₁ ℓ₁.2.1⟩) ∧ H.Adj (.inl x) (.inr ⟨ℓ₂.1, hK₂ ℓ₂.2.1⟩)
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

lemma planarAuxGraph_def {F : Type*} [Field F] {k : ℕ} {ℒ : Set (AffineSubspace F (Fin k → F))}
    (H : SimpleGraph ((Fin k → F) ⊕ ℒ)) {K₁ K₂ : Set (AffineSubspace F (Fin k → F))}
    (hK₁ : K₁ ⊆ ℒ) (hK₂ : K₂ ⊆ ℒ) (P : AffineSubspace F (Fin k → F))
    (u v : linesInPlane K₁ P ⊕ linesInPlane K₂ P) :
    (planarAuxGraph H hK₁ hK₂ P).Adj u v ↔
      match u, v with
      | .inl ℓ₁, .inr ℓ₂ =>
        ∃ x : Fin k → F, (x ∈ (ℓ₁ : AffineSubspace F (Fin k → F)) ∧
            x ∈ (ℓ₂ : AffineSubspace F (Fin k → F))) ∧
          H.Adj (.inl x) (.inr ⟨ℓ₁.1, hK₁ ℓ₁.2.1⟩) ∧ H.Adj (.inl x) (.inr ⟨ℓ₂.1, hK₂ ℓ₂.2.1⟩)
      | .inr ℓ₂, .inl ℓ₁ =>
        ∃ x : Fin k → F, (x ∈ (ℓ₁ : AffineSubspace F (Fin k → F)) ∧
            x ∈ (ℓ₂ : AffineSubspace F (Fin k → F))) ∧
          H.Adj (.inl x) (.inr ⟨ℓ₁.1, hK₁ ℓ₁.2.1⟩) ∧ H.Adj (.inl x) (.inr ⟨ℓ₂.1, hK₂ ℓ₂.2.1⟩)
      | _, _ => False := by cases u <;> cases v <;> rfl

@[simp, grind =]
lemma planarAuxGraph_adj_inl_inr {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {H : SimpleGraph ((Fin k → F) ⊕ ℒ)}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {hK₁ : K₁ ⊆ ℒ} {hK₂ : K₂ ⊆ ℒ}
    {P : AffineSubspace F (Fin k → F)} {ℓ₁ : linesInPlane K₁ P} {ℓ₂ : linesInPlane K₂ P} :
    (planarAuxGraph H hK₁ hK₂ P).Adj (.inl ℓ₁) (.inr ℓ₂) ↔
      ∃ x : Fin k → F, (x ∈ (ℓ₁ : AffineSubspace F (Fin k → F)) ∧
          x ∈ (ℓ₂ : AffineSubspace F (Fin k → F))) ∧
        H.Adj (.inl x) (.inr ⟨ℓ₁.1, hK₁ ℓ₁.2.1⟩) ∧ H.Adj (.inl x) (.inr ⟨ℓ₂.1, hK₂ ℓ₂.2.1⟩) :=
  Iff.rfl

@[simp, grind =]
lemma planarAuxGraph_adj_inr_inl {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {H : SimpleGraph ((Fin k → F) ⊕ ℒ)}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {hK₁ : K₁ ⊆ ℒ} {hK₂ : K₂ ⊆ ℒ}
    {P : AffineSubspace F (Fin k → F)} {ℓ₂ : linesInPlane K₂ P} {ℓ₁ : linesInPlane K₁ P} :
    (planarAuxGraph H hK₁ hK₂ P).Adj (.inr ℓ₂) (.inl ℓ₁) ↔
      ∃ x : Fin k → F, (x ∈ (ℓ₁ : AffineSubspace F (Fin k → F)) ∧
          x ∈ (ℓ₂ : AffineSubspace F (Fin k → F))) ∧
        H.Adj (.inl x) (.inr ⟨ℓ₁.1, hK₁ ℓ₁.2.1⟩) ∧ H.Adj (.inl x) (.inr ⟨ℓ₂.1, hK₂ ℓ₂.2.1⟩) :=
  Iff.rfl

@[simp]
lemma planarAuxGraph_adj_inl_inl {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {H : SimpleGraph ((Fin k → F) ⊕ ℒ)}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {hK₁ : K₁ ⊆ ℒ} {hK₂ : K₂ ⊆ ℒ}
    {P : AffineSubspace F (Fin k → F)} {ℓ₁ ℓ₁' : linesInPlane K₁ P} :
    ¬(planarAuxGraph H hK₁ hK₂ P).Adj (.inl ℓ₁) (.inl ℓ₁') := id

@[simp]
lemma planarAuxGraph_adj_inr_inr {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {H : SimpleGraph ((Fin k → F) ⊕ ℒ)}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} {hK₁ : K₁ ⊆ ℒ} {hK₂ : K₂ ⊆ ℒ}
    {P : AffineSubspace F (Fin k → F)} {ℓ₂ ℓ₂' : linesInPlane K₂ P} :
    ¬(planarAuxGraph H hK₁ hK₂ P).Adj (.inr ℓ₂) (.inr ℓ₂') := id

/-- `planarAuxGraph H hK₁ hK₂ P` is a spanning subgraph of `completeBipartiteGraph`. -/
theorem planarAuxGraph_le_completeBipartiteGraph {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} (H : SimpleGraph ((Fin k → F) ⊕ ℒ))
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : K₁ ⊆ ℒ) (hK₂ : K₂ ⊆ ℒ)
    (P : AffineSubspace F (Fin k → F)) :
    planarAuxGraph H hK₁ hK₂ P ≤
      completeBipartiteGraph (linesInPlane K₁ P) (linesInPlane K₂ P) :=
  fun u v huv ↦ by cases u <;> cases v <;> simp at huv ⊢

/-- Classical decidability of adjacency in `planarAuxGraph`. -/
noncomputable scoped instance instDecidableRelPlanarAuxGraph {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} (H : SimpleGraph ((Fin k → F) ⊕ ℒ))
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁ : K₁ ⊆ ℒ) (hK₂ : K₂ ⊆ ℒ)
    (P : AffineSubspace F (Fin k → F)) :
    DecidableRel (planarAuxGraph H hK₁ hK₂ P).Adj :=
  Classical.decRel _

/-- **General $1$-subdivision lifting**: for any simple graph `B`, if `B` embeds as a subgraph of
`planarAuxGraph H hK₁ hK₂ P` (for distinct parallel line classes `K₁, K₂ ⊆ ℒ` and any plane `P`),
then `B.oneSubdivision` embeds as a subgraph of `H`. -/
theorem oneSubdivision_isContained_of_planarAuxGraph {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {H : SimpleGraph ((Fin k → F) ⊕ ℒ)}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁sub : K₁ ⊆ ℒ) (hK₂sub : K₂ ⊆ ℒ)
    (hK₁ : IsParallelLineClass K₁) (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂)
    {P : AffineSubspace F (Fin k → F)} {W : Type*} {B : SimpleGraph W}
    (hB : B ⊑ planarAuxGraph H hK₁sub hK₂sub P) :
    B.oneSubdivision ⊑ H := by
  classical
  obtain ⟨f⟩ := hB
  let Gaux := planarAuxGraph H hK₁sub hK₂sub P
  let lineMap : linesInPlane K₁ P ⊕ linesInPlane K₂ P → ℒ
    | .inl ℓ₁ => ⟨ℓ₁.1, hK₁sub ℓ₁.2.1⟩
    | .inr ℓ₂ => ⟨ℓ₂.1, hK₂sub ℓ₂.2.1⟩
  have hlineMap_inj : Function.Injective lineMap := fun a b hab ↦ by
    have hval : (lineMap a).1 = (lineMap b).1 := Subtype.mk.inj hab
    rcases a with ℓ₁ | ℓ₂ <;> rcases b with ℓ₁' | ℓ₂'
    · exact congrArg Sum.inl (Subtype.ext hval)
    · exact False.elim <|
        Set.disjoint_left.mp (hK₁.disjoint_of_ne hK₂ hne) ℓ₁.2.1 (hval ▸ ℓ₂'.2.1)
    · exact False.elim <|
        Set.disjoint_left.mp (hK₂.disjoint_of_ne hK₁ hne.symm) ℓ₂.2.1 (hval ▸ ℓ₁'.2.1)
    · exact congrArg Sum.inr (Subtype.ext hval)
  have hedge_ex : ∀ e : {e : Sym2 W // e ∈ B.edgeSet},
      ∃ x : Fin k → F, ∀ w ∈ e.1,
        x ∈ (lineMap (f w)).1 ∧ H.Adj (.inl x) (.inr (lineMap (f w))) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hadjAux : Gaux.Adj (f u) (f v) := f.toHom.map_adj he
    rcases hfu : f u with ℓ₁ | ℓ₂ <;> rcases hfv : f v with ℓ₁' | ℓ₂'
    · rw [hfu, hfv] at hadjAux; exact False.elim hadjAux
    · rw [hfu, hfv, planarAuxGraph_adj_inl_inr] at hadjAux
      obtain ⟨x, ⟨hx₁, hx₂⟩, hadj₁, hadj₂⟩ := hadjAux
      refine ⟨x, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · simpa [hfu, lineMap] using ⟨hx₁, hadj₁⟩
      · simpa [hfv, lineMap] using ⟨hx₂, hadj₂⟩
    · rw [hfu, hfv, planarAuxGraph_adj_inr_inl] at hadjAux
      obtain ⟨x, ⟨hx₁, hx₂⟩, hadj₁, hadj₂⟩ := hadjAux
      refine ⟨x, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · simpa [hfu, lineMap] using ⟨hx₂, hadj₂⟩
      · simpa [hfv, lineMap] using ⟨hx₁, hadj₁⟩
    · rw [hfu, hfv] at hadjAux; exact False.elim hadjAux
  let ptOf : {e : Sym2 W // e ∈ B.edgeSet} → (Fin k → F) := fun e ↦ Classical.choose (hedge_ex e)
  have hptOf_spec : ∀ (e : {e : Sym2 W // e ∈ B.edgeSet}), ∀ w ∈ e.1,
      ptOf e ∈ (lineMap (f w)).1 ∧ H.Adj (.inl (ptOf e)) (.inr (lineMap (f w))) :=
    fun e ↦ Classical.choose_spec (hedge_ex e)
  have hptOf_inj : Function.Injective ptOf := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hpt
    refine Subtype.ext ?_
    change e₁ = e₂
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hadj₁ : Gaux.Adj (f u₁) (f v₁) := f.toHom.map_adj he₁
    have hadj₂ : Gaux.Adj (f u₂) (f v₂) := f.toHom.map_adj he₂
    set x := ptOf ⟨s(u₁, v₁), he₁⟩
    have hu₁ : x ∈ (lineMap (f u₁)).1 :=
      (hptOf_spec ⟨s(u₁, v₁), he₁⟩ u₁ (Sym2.mem_mk_left _ _)).1
    have hv₁ : x ∈ (lineMap (f v₁)).1 :=
      (hptOf_spec ⟨s(u₁, v₁), he₁⟩ v₁ (Sym2.mem_mk_right _ _)).1
    have hu₂ : x ∈ (lineMap (f u₂)).1 :=
      hpt ▸ (hptOf_spec ⟨s(u₂, v₂), he₂⟩ u₂ (Sym2.mem_mk_left _ _)).1
    have hv₂ : x ∈ (lineMap (f v₂)).1 :=
      hpt ▸ (hptOf_spec ⟨s(u₂, v₂), he₂⟩ v₂ (Sym2.mem_mk_right _ _)).1
    have huniq₁ : ∀ {a b : W} {ℓa ℓb : linesInPlane K₁ P},
        f.toHom a = .inl ℓa → f.toHom b = .inl ℓb → x ∈ ℓa.1 → x ∈ ℓb.1 → a = b :=
      fun {a b ℓa ℓb} hfa hfb hxa hxb ↦ f.injective <| by
        rw [hfa, hfb]
        exact congrArg Sum.inl (Subtype.ext <|
          (hK₁.existsUnique_line_mem x).unique ⟨ℓa.2.1, hxa⟩ ⟨ℓb.2.1, hxb⟩)
    have huniq₂ : ∀ {a b : W} {ℓa ℓb : linesInPlane K₂ P},
        f.toHom a = .inr ℓa → f.toHom b = .inr ℓb → x ∈ ℓa.1 → x ∈ ℓb.1 → a = b :=
      fun {a b ℓa ℓb} hfa hfb hxa hxb ↦ f.injective <| by
        rw [hfa, hfb]
        exact congrArg Sum.inr (Subtype.ext <|
          (hK₂.existsUnique_line_mem x).unique ⟨ℓa.2.1, hxa⟩ ⟨ℓb.2.1, hxb⟩)
    change x ∈ (lineMap (f.toHom u₁)).1 at hu₁
    change x ∈ (lineMap (f.toHom v₁)).1 at hv₁
    change x ∈ (lineMap (f.toHom u₂)).1 at hu₂
    change x ∈ (lineMap (f.toHom v₂)).1 at hv₂
    rcases hfu₁ : f.toHom u₁ with ℓ₁u₁ | ℓ₂u₁ <;> rcases hfv₁ : f.toHom v₁ with ℓ₁v₁ | ℓ₂v₁
    · have : Gaux.Adj (f.toHom u₁) (f.toHom v₁) := hadj₁
      rw [hfu₁, hfv₁] at this; exact False.elim this
    · have hu₁' : x ∈ ℓ₁u₁.1 := by simpa [hfu₁, lineMap] using hu₁
      have hv₁' : x ∈ ℓ₂v₁.1 := by simpa [hfv₁, lineMap] using hv₁
      rcases hfu₂ : f.toHom u₂ with ℓ₁u₂ | ℓ₂u₂ <;> rcases hfv₂ : f.toHom v₂ with ℓ₁v₂ | ℓ₂v₂
      · have : Gaux.Adj (f.toHom u₂) (f.toHom v₂) := hadj₂
        rw [hfu₂, hfv₂] at this; exact False.elim this
      · have hu₂' : x ∈ ℓ₁u₂.1 := by simpa [hfu₂, lineMap] using hu₂
        have hv₂' : x ∈ ℓ₂v₂.1 := by simpa [hfv₂, lineMap] using hv₂
        rw [huniq₁ hfu₁ hfu₂ hu₁' hu₂', huniq₂ hfv₁ hfv₂ hv₁' hv₂']
      · have hu₂' : x ∈ ℓ₂u₂.1 := by simpa [hfu₂, lineMap] using hu₂
        have hv₂' : x ∈ ℓ₁v₂.1 := by simpa [hfv₂, lineMap] using hv₂
        rw [huniq₁ hfu₁ hfv₂ hu₁' hv₂', huniq₂ hfv₁ hfu₂ hv₁' hu₂', Sym2.eq_swap]
      · have : Gaux.Adj (f.toHom u₂) (f.toHom v₂) := hadj₂
        rw [hfu₂, hfv₂] at this; exact False.elim this
    · have hu₁' : x ∈ ℓ₂u₁.1 := by simpa [hfu₁, lineMap] using hu₁
      have hv₁' : x ∈ ℓ₁v₁.1 := by simpa [hfv₁, lineMap] using hv₁
      rcases hfu₂ : f.toHom u₂ with ℓ₁u₂ | ℓ₂u₂ <;> rcases hfv₂ : f.toHom v₂ with ℓ₁v₂ | ℓ₂v₂
      · have : Gaux.Adj (f.toHom u₂) (f.toHom v₂) := hadj₂
        rw [hfu₂, hfv₂] at this; exact False.elim this
      · have hu₂' : x ∈ ℓ₁u₂.1 := by simpa [hfu₂, lineMap] using hu₂
        have hv₂' : x ∈ ℓ₂v₂.1 := by simpa [hfv₂, lineMap] using hv₂
        rw [huniq₂ hfu₁ hfv₂ hu₁' hv₂', huniq₁ hfv₁ hfu₂ hv₁' hu₂', Sym2.eq_swap]
      · have hu₂' : x ∈ ℓ₂u₂.1 := by simpa [hfu₂, lineMap] using hu₂
        have hv₂' : x ∈ ℓ₁v₂.1 := by simpa [hfv₂, lineMap] using hv₂
        rw [huniq₂ hfu₁ hfu₂ hu₁' hu₂', huniq₁ hfv₁ hfv₂ hv₁' hv₂']
      · have : Gaux.Adj (f.toHom u₂) (f.toHom v₂) := hadj₂
        rw [hfu₂, hfv₂] at this; exact False.elim this
    · have : Gaux.Adj (f.toHom u₁) (f.toHom v₁) := hadj₁
      rw [hfu₁, hfv₁] at this; exact False.elim this
  refine ⟨⟨{
    toFun := fun | .inl w => .inr (lineMap (f w)) | .inr e => .inl (ptOf e)
    map_rel' := fun {a b} hab ↦ by
      rcases a with w | e <;> rcases b with w' | e'
      · exact False.elim hab
      · exact (H.adj_comm _ _).mp (hptOf_spec e' w hab).2
      · exact (hptOf_spec e w' hab).2
      · exact False.elim hab }, fun a b hab ↦ ?_⟩⟩
  rcases a with w | e <;> rcases b with w' | e'
  · exact congrArg Sum.inl (f.injective (hlineMap_inj (Sum.inr.inj hab)))
  · exact False.elim (Sum.inr_ne_inl hab)
  · exact False.elim (Sum.inl_ne_inr hab)
  · exact congrArg Sum.inr (hptOf_inj (Sum.inl.inj hab))

private def cycleFourSubdivToFinEight : OneSubdivVertex (cycleGraph 4) → Fin 8
  | .inl i => ⟨2 * i.1, by omega⟩
  | .inr e =>
    if e.1 = s(0, 1) then 1 else if e.1 = s(1, 2) then 3 else if e.1 = s(2, 3) then 5 else 7

private def finEightToCycleFourSubdiv : Fin 8 → OneSubdivVertex (cycleGraph 4)
  | 0 => .inl 0 | 1 => .inr ⟨s(0, 1), by decide⟩ | 2 => .inl 1 | 3 => .inr ⟨s(1, 2), by decide⟩
  | 4 => .inl 2 | 5 => .inr ⟨s(2, 3), by decide⟩ | 6 => .inl 3 | 7 => .inr ⟨s(3, 0), by decide⟩

private lemma cycleFourEdgeSet_cases (e : Sym2 (Fin 4)) (he : e ∈ (cycleGraph 4).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) := by
  induction e using Sym2.ind with | _ a b =>
  fin_cases a <;> fin_cases b <;>
    first
    | exact False.elim (by revert he; decide)
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; left; rfl)
    | (right; right; right; rfl)
    | (left; exact Sym2.eq_swap)
    | (right; left; exact Sym2.eq_swap)
    | (right; right; left; exact Sym2.eq_swap)
    | (right; right; right; exact Sym2.eq_swap)

/-- Explicit graph isomorphism $(C_4)' \simeq_g C_8$ between `(cycleGraph 4).oneSubdivision` and
`cycleGraph 8`. -/
def cycleGraphFourOneSubdivisionIso :
    (cycleGraph 4).oneSubdivision ≃g cycleGraph 8 where
  toFun := cycleFourSubdivToFinEight
  invFun := finEightToCycleFourSubdiv
  left_inv x := by
    rcases x with i | ⟨e, he⟩
    · fin_cases i <;> rfl
    · rcases cycleFourEdgeSet_cases e he with rfl | rfl | rfl | rfl <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | ⟨e, he⟩ <;> rcases y with j | ⟨e', he'⟩
    · fin_cases i <;> fin_cases j <;> decide
    · rcases cycleFourEdgeSet_cases e' he' with rfl | rfl | rfl | rfl <;>
        fin_cases i <;>
        (dsimp only [Equiv.coe_fn_mk, cycleFourSubdivToFinEight];
          rw [oneSubdivision_adj_inl_inr, Sym2.mem_iff]; decide +revert)
    · rcases cycleFourEdgeSet_cases e he with rfl | rfl | rfl | rfl <;>
        fin_cases j <;>
        (dsimp only [Equiv.coe_fn_mk, cycleFourSubdivToFinEight];
          rw [oneSubdivision_adj_inr_inl, Sym2.mem_iff]; decide +revert)
    · rcases cycleFourEdgeSet_cases e he with rfl | rfl | rfl | rfl <;>
        rcases cycleFourEdgeSet_cases e' he' with rfl | rfl | rfl | rfl <;>
        (dsimp only [Equiv.coe_fn_mk, cycleFourSubdivToFinEight];
          simp only [oneSubdivision_adj_inr_inr, iff_false]; decide +revert)

/-- If `H` is $C_8$-free, then every planar auxiliary graph `planarAuxGraph H hK₁sub hK₂sub P` for
distinct parallel line classes `K₁, K₂ ⊆ ℒ` is $C_4$-free. -/
theorem free_cycleGraph_four_planarAuxGraph {F : Type*} [Field F] {k : ℕ}
    {ℒ : Set (AffineSubspace F (Fin k → F))} {H : SimpleGraph ((Fin k → F) ⊕ ℒ)}
    {K₁ K₂ : Set (AffineSubspace F (Fin k → F))} (hK₁sub : K₁ ⊆ ℒ) (hK₂sub : K₂ ⊆ ℒ)
    (hK₁ : IsParallelLineClass K₁) (hK₂ : IsParallelLineClass K₂) (hne : K₁ ≠ K₂)
    (P : AffineSubspace F (Fin k → F)) (hfree : (cycleGraph 8).Free H) :
    (cycleGraph 4).Free (planarAuxGraph H hK₁sub hK₂sub P) :=
  fun hcont ↦ (free_congr cycleGraphFourOneSubdivisionIso Iso.refl).mpr hfree
    (oneSubdivision_isContained_of_planarAuxGraph hK₁sub hK₂sub hK₁ hK₂ hne hcont)

private lemma card_filter_lt_prod_subset {m : ℕ} (S : Finset (Fin m)) :
    #((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S) =
      (#S).choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun (p : Fin m × Fin m) _ ↦ ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hlt, h1, h2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hlt.ne⟩
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact h1
    · exact Finset.mem_singleton.mp hz' ▸ h2
  · intro p₁ hp₁ p₂ hp₂ hpair
    obtain ⟨_, hlt₁, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hlt₂, _⟩ := Finset.mem_filter.mp hp₂
    have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := hpair ▸ Finset.mem_insert_self _ _
    have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hn₁ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := hpair.symm ▸ Finset.mem_insert_self _ _
    have hn₂ : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) :=
      hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂ hn₁ hn₂; ext <;> omega
  · intro T hT
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
    have haS := hTsub (Finset.mem_insert_self a {b})
    have hbS := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, haS, hbS⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hbS, haS⟩,
        Finset.pair_comm b a⟩

private lemma card_filter_lt_fin (m : ℕ) :
    #((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2) = m.choose 2 := by
  simpa using card_filter_lt_prod_subset (Finset.univ : Finset (Fin m))

/-- **Cherry double-counting identity**: for an injective family `K : Fin m → Set (AffineSubspace F
(Fin k → F))` of parallel line classes over `[Fintype F]` and any subgraph
`H ≤ pointLineIncidenceGraph F (⋃ i, K i)`, `∑ x, (H.degree (.inl x)).choose 2` equals the sum of
`#(planarAuxGraph H ... P.1).edgeFinset` over all `i < j` and `P : commonPlanes (K i) (K j)`. -/
theorem sum_choose_two_degree_inl_eq_sum_planarAuxGraph {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    {K : Fin m → Set (AffineSubspace F (Fin k → F))} (hinj : Function.Injective K)
    (hK : ∀ i, IsParallelLineClass (K i))
    {H : SimpleGraph ((Fin k → F) ⊕ ↥(⋃ i, K i))} [DecidableRel H.Adj]
    (hH : H ≤ pointLineIncidenceGraph F (⋃ i, K i)) :
    ∑ x : Fin k → F, (H.degree (.inl x)).choose 2 =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
        ∑ P : commonPlanes (K p.1) (K p.2),
          #(planarAuxGraph H (Set.subset_iUnion K p.1)
              (Set.subset_iUnion K p.2) P.1).edgeFinset := by
  classical
  let ℒ := ⋃ i, K i
  let lineOf : (Fin k → F) → Fin m → ℒ := fun x i ↦
    ⟨Classical.choose ((hK i).existsUnique_line_mem x).exists,
      Set.mem_iUnion.mpr ⟨i, (Classical.choose_spec ((hK i).existsUnique_line_mem x).exists).1⟩⟩
  have hline_class : ∀ x i, (lineOf x i).1 ∈ K i := fun x i ↦
    (Classical.choose_spec ((hK i).existsUnique_line_mem x).exists).1
  have hline_mem : ∀ x i, x ∈ (lineOf x i).1 := fun x i ↦
    (Classical.choose_spec ((hK i).existsUnique_line_mem x).exists).2
  have hdeg_eq : ∀ x : Fin k → F,
      H.degree (.inl x) =
        #(Finset.univ.filter fun i : Fin m ↦ H.Adj (.inl x) (.inr (lineOf x i))) := fun x ↦ by
    rw [← H.card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun (i : Fin m) _ ↦ (.inr (lineOf x i) : (Fin k → F) ⊕ ℒ)) ?_ ?_ ?_
    · intro i hi; rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq
      have hLeq : (lineOf x i₁).1 = (lineOf x i₂).1 := Subtype.mk.inj (Sum.inr.inj heq)
      by_contra hne
      exact Set.disjoint_left.mp
        ((hK i₁).disjoint_of_ne (hK i₂) fun hKeq ↦ hne (hinj hKeq))
        (hline_class x i₁) (hLeq ▸ hline_class x i₂)
    · intro v hv
      rw [mem_neighborFinset] at hv
      have hinc : (pointLineIncidenceGraph F ℒ).Adj (.inl x) v := hH hv
      rcases v with _ | ⟨L, hL⟩
      · exact False.elim hinc
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
        have hu := ((hK i).existsUnique_line_mem x).unique ⟨hi, hinc⟩
          ⟨hline_class x i, hline_mem x i⟩
        have hsub : (⟨L, hL⟩ : ℒ) = lineOf x i := Subtype.ext hu
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub ▸ hv⟩,
          congrArg Sum.inr hsub.symm⟩
  have hchoose_pt : ∀ x : Fin k → F,
      (H.degree (.inl x)).choose 2 =
        #((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
          p.1 < p.2 ∧ H.Adj (.inl x) (.inr (lineOf x p.1)) ∧
            H.Adj (.inl x) (.inr (lineOf x p.2))) := fun x ↦ by
    rw [hdeg_eq x,
      ← card_filter_lt_prod_subset (Finset.univ.filter fun i ↦ H.Adj (.inl x) (.inr (lineOf x i)))]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hchoose_pt]
  have hswap :
      (∑ x : Fin k → F,
        #((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
          p.1 < p.2 ∧ H.Adj (.inl x) (.inr (lineOf x p.1)) ∧
            H.Adj (.inl x) (.inr (lineOf x p.2)))) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
        #(Finset.univ.filter fun x : Fin k → F ↦
          H.Adj (.inl x) (.inr (lineOf x p.1)) ∧ H.Adj (.inl x) (.inr (lineOf x p.2))) := by
    trans ∑ x : Fin k → F,
        #(((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).filter fun p ↦
          H.Adj (.inl x) (.inr (lineOf x p.1)) ∧ H.Adj (.inl x) (.inr (lineOf x p.2)))
    · refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hKne : K p.1 ≠ K p.2 := fun heq ↦ (Finset.mem_filter.mp hp).2.ne (hinj heq)
  let hsub₁ : K p.1 ⊆ ℒ := Set.subset_iUnion K p.1
  let hsub₂ : K p.2 ⊆ ℒ := Set.subset_iUnion K p.2
  rw [← Finset.card_sigma]
  let planeOf : (Fin k → F) → commonPlanes (K p.1) (K p.2) := fun x ↦
    let hEx := (inter_nonempty_iff_exists_commonPlane (hK p.1) (hK p.2) hKne
      (hline_class x p.1) (hline_class x p.2)).mp ⟨x, hline_mem x p.1, hline_mem x p.2⟩
    ⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩
  have hplaneOf_le₁ : ∀ x, (lineOf x p.1).1 ≤ (planeOf x).1 := fun x ↦
    (Classical.choose_spec ((inter_nonempty_iff_exists_commonPlane (hK p.1) (hK p.2) hKne
      (hline_class x p.1) (hline_class x p.2)).mp ⟨x, hline_mem x p.1, hline_mem x p.2⟩)).2.1
  have hplaneOf_le₂ : ∀ x, (lineOf x p.2).1 ≤ (planeOf x).1 := fun x ↦
    (Classical.choose_spec ((inter_nonempty_iff_exists_commonPlane (hK p.1) (hK p.2) hKne
      (hline_class x p.1) (hline_class x p.2)).mp ⟨x, hline_mem x p.1, hline_mem x p.2⟩)).2.2
  let mapX : (Fin k → F) → Σ P : commonPlanes (K p.1) (K p.2),
      Sym2 (linesInPlane (K p.1) P.1 ⊕ linesInPlane (K p.2) P.1) := fun x ↦
    ⟨planeOf x, s(.inl ⟨(lineOf x p.1).1, hline_class x p.1, hplaneOf_le₁ x⟩,
      .inr ⟨(lineOf x p.2).1, hline_class x p.2, hplaneOf_le₂ x⟩)⟩
  refine Finset.card_bij (fun (x : Fin k → F) _ ↦ mapX x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hadj₁, hadj₂⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mem_edgeFinset, mem_edgeSet, planarAuxGraph_adj_inl_inr]
    exact ⟨x, ⟨hline_mem x p.1, hline_mem x p.2⟩, hadj₁, hadj₂⟩
  · intro x₁ _ x₂ _ heq
    let π : (Σ P : commonPlanes (K p.1) (K p.2),
        Sym2 (linesInPlane (K p.1) P.1 ⊕ linesInPlane (K p.2) P.1)) →
        Sym2 (AffineSubspace F (Fin k → F) ⊕ AffineSubspace F (Fin k → F)) := fun z ↦
      z.2.map fun | .inl ℓ => .inl ℓ.1 | .inr ℓ => .inr ℓ.1
    have hπ : π (mapX x₁) = π (mapX x₂) := congrArg π heq
    dsimp only [π, mapX] at hπ
    change Sym2.map _ s(_, _) = Sym2.map _ s(_, _) at hπ
    rw [Sym2.map_mk, Sym2.map_mk] at hπ
    rcases Sym2.eq_iff.mp hπ with ⟨hl₁, hr₂⟩ | ⟨hl₁, _⟩
    · have hL₁ : (lineOf x₁ p.1).1 = (lineOf x₂ p.1).1 := Sum.inl.inj hl₁
      have hL₂ : (lineOf x₁ p.2).1 = (lineOf x₂ p.2).1 := Sum.inr.inj hr₂
      have hu := existsUnique_inter_of_mem_linesInPlane (hK p.1) (hK p.2) hKne (planeOf x₁).2
        ⟨hline_class x₁ p.1, hplaneOf_le₁ x₁⟩ ⟨hline_class x₁ p.2, hplaneOf_le₂ x₁⟩
      exact hu.unique ⟨hline_mem x₁ p.1, hline_mem x₁ p.2⟩
        ⟨hL₁.symm ▸ hline_mem x₂ p.1, hL₂.symm ▸ hline_mem x₂ p.2⟩
    · exact False.elim (Sum.inl_ne_inr hl₁)
  · rintro ⟨P, e⟩ hmem
    have he := mem_edgeFinset.mp (Finset.mem_sigma.mp hmem).2
    induction e using Sym2.ind with | _ u v =>
    have hex_edge :
        ∃ (ℓ₁ : linesInPlane (K p.1) P.1) (ℓ₂ : linesInPlane (K p.2) P.1) (x : Fin k → F),
          s(u, v) = s(.inl ℓ₁, .inr ℓ₂) ∧ x ∈ ℓ₁.1 ∧ x ∈ ℓ₂.1 ∧
          H.Adj (.inl x) (.inr ⟨ℓ₁.1, hsub₁ ℓ₁.2.1⟩) ∧
          H.Adj (.inl x) (.inr ⟨ℓ₂.1, hsub₂ ℓ₂.2.1⟩) := by
      rcases u with ℓ₁ | ℓ₂ <;> rcases v with ℓ₁' | ℓ₂'
      · exact False.elim he
      · obtain ⟨x, ⟨hx₁, hx₂⟩, ha₁, ha₂⟩ := he; exact ⟨ℓ₁, ℓ₂', x, rfl, hx₁, hx₂, ha₁, ha₂⟩
      · obtain ⟨x, ⟨hx₁, hx₂⟩, ha₁, ha₂⟩ := he
        exact ⟨ℓ₁', ℓ₂, x, Sym2.eq_swap, hx₁, hx₂, ha₁, ha₂⟩
      · exact False.elim he
    obtain ⟨ℓ₁, ℓ₂, x, he_eq, hx₁, hx₂, ha₁, ha₂⟩ := hex_edge
    have hL₁_eq : ℓ₁.1 = (lineOf x p.1).1 :=
      ((hK p.1).existsUnique_line_mem x).unique ⟨ℓ₁.2.1, hx₁⟩
        ⟨hline_class x p.1, hline_mem x p.1⟩
    have hL₂_eq : ℓ₂.1 = (lineOf x p.2).1 :=
      ((hK p.2).existsUnique_line_mem x).unique ⟨ℓ₂.2.1, hx₂⟩
        ⟨hline_class x p.2, hline_mem x p.2⟩
    have ha₁' : H.Adj (.inl x) (.inr (lineOf x p.1)) := by
      convert ha₁ using 2; exact Subtype.ext hL₁_eq.symm
    have ha₂' : H.Adj (.inl x) (.inr (lineOf x p.2)) := by
      convert ha₂ using 2; exact Subtype.ext hL₂_eq.symm
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha₁', ha₂'⟩, ?_⟩
    have hPeq : planeOf x = P :=
      Subtype.ext <| (existsUnique_commonPlane_left (hK p.1) (hK p.2) hKne ℓ₁.2.1).unique
        ⟨(planeOf x).2, hL₁_eq.symm ▸ hplaneOf_le₁ x⟩ ⟨P.2, ℓ₁.2.2⟩
    dsimp [mapX]
    refine Sigma.ext hPeq ?_
    rw [he_eq]
    cases hPeq
    apply heq_of_eq
    have h1 : (⟨(lineOf x p.1).1, hline_class x p.1, hplaneOf_le₁ x⟩ : linesInPlane (K p.1) _) =
        ℓ₁ := Subtype.ext hL₁_eq.symm
    have h2 : (⟨(lineOf x p.2).1, hline_class x p.2, hplaneOf_le₂ x⟩ : linesInPlane (K p.2) _) =
        ℓ₂ := Subtype.ext hL₂_eq.symm
    rw [h1, h2]

/-- Convexity / Cauchy–Schwarz lower bound on the cherry count: for any subgraph
`H ≤ completeBipartiteGraph (Fin k → F) W` over `[Fintype F]`,
`(#H.edgeFinset : ℝ) ^ 2 / (2 * q ^ k) - (#H.edgeFinset : ℝ) / 2 ≤ ∑ x, (d(x)).choose 2`. -/
theorem choose_two_degree_inl_lower_bound {F : Type*} [Field F] [Fintype F] {k : ℕ} {W : Type*}
    [Fintype W] {H : SimpleGraph ((Fin k → F) ⊕ W)} [DecidableRel H.Adj]
    (hH : H ≤ completeBipartiteGraph (Fin k → F) W) :
    (#H.edgeFinset : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ k) - (#H.edgeFinset : ℝ) / 2 ≤
      ∑ x : Fin k → F, ((H.degree (.inl x)).choose 2 : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : Fin k → F, H.degree (.inl x) = #H.edgeFinset :=
    sum_degree_inl_eq_card_edgeFinset hH
  have hcs_int :
      (∑ x : Fin k → F, (H.degree (.inl x) : ℤ)) ^ 2 ≤
        (Fintype.card (Fin k → F) : ℤ) * ∑ x : Fin k → F, (H.degree (.inl x) : ℤ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℤ))
      (fun x ↦ (H.degree (.inl x) : ℤ))
  have hcs : (#H.edgeFinset : ℝ) ^ 2 ≤
      ((Fintype.card F : ℝ) ^ k) * ∑ x : Fin k → F, ((H.degree (.inl x) : ℝ) ^ 2) := by
    have hcs_nat : (#H.edgeFinset) ^ 2 ≤
        Fintype.card (Fin k → F) * ∑ x : Fin k → F, (H.degree (.inl x)) ^ 2 := by
      rw [← hsum]; exact_mod_cast hcs_int
    rw [Fintype.card_fun, Fintype.card_fin] at hcs_nat
    exact_mod_cast hcs_nat
  have hchoose_id : ∀ d : ℕ, (d : ℝ) ^ 2 = (d : ℝ) + 2 * (d.choose 2 : ℝ) := fun d ↦ by
    have h1 : d.choose 2 * 2 = d * (d - 1) :=
      Nat.choose_two_right d ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
    cases d with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel] at h1
      have hring : (n + 1) ^ 2 = (n + 1) + (n + 1) * n := by ring
      have hnat : (n + 1) ^ 2 = (n + 1) + 2 * (n + 1).choose 2 := by linarith
      exact_mod_cast hnat
  have hsq_sum :
      ∑ x : Fin k → F, ((H.degree (.inl x) : ℝ) ^ 2) =
        (#H.edgeFinset : ℝ) + 2 * ∑ x : Fin k → F, ((H.degree (.inl x)).choose 2 : ℝ) := by
    simp_rw [hchoose_id]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_real : ∑ x : Fin k → F, (H.degree (.inl x) : ℝ) = (#H.edgeFinset : ℝ) := by
      exact_mod_cast hsum
    rw [hsum_real]
  rw [hsq_sum] at hcs
  have hdiv : (#H.edgeFinset : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ) ^ k) ≤
      ((#H.edgeFinset : ℝ) + 2 * ∑ x : Fin k → F, ((H.degree (.inl x)).choose 2 : ℝ)) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

private lemma edge_bound_of_planarAuxGraph_le {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 2 ≤ k) {K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin k → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    {H : SimpleGraph ((Fin k → F) ⊕ ↥(⋃ i : Fin (Fintype.card F), K i))} [DecidableRel H.Adj]
    (hH : H ≤ pointLineIncidenceGraph F (⋃ i : Fin (Fintype.card F), K i))
    {C₀ M γ : ℝ} (hC₀ : 0 ≤ C₀) (hM : 1 < M) (hMC₀ : C₀ ≤ M * (M - 1)) (hγ : γ ≤ 1)
    (hplane : ∀ p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
        (fun p ↦ p.1 < p.2),
      ∀ P : commonPlanes (K p.1) (K p.2),
        (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
            P.1).edgeFinset : ℝ) ≤ C₀ * (Fintype.card F : ℝ) ^ ((2 : ℝ) - γ)) :
    (#H.edgeFinset : ℝ) ≤ M * (Fintype.card F : ℝ) ^ ((k : ℝ) + 1 - γ / 2) := by
  classical
  let q : ℕ := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlow := choose_two_degree_inl_lower_bound
    (hH.trans (pointLineIncidenceGraph_le_completeBipartiteGraph F
      (⋃ i : Fin (Fintype.card F), K i)))
  have hcherry_real :
      (∑ x : Fin k → F, ((H.degree (.inl x)).choose 2 : ℝ)) =
        ∑ p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
            (fun p ↦ p.1 < p.2),
          ∑ P : commonPlanes (K p.1) (K p.2),
            (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
              P.1).edgeFinset : ℝ) := by
    exact_mod_cast sum_choose_two_degree_inl_eq_sum_planarAuxGraph hinj hK hH
  have hsum_planes :
      ∀ p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
          (fun p ↦ p.1 < p.2),
        (∑ P : commonPlanes (K p.1) (K p.2),
          (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
            P.1).edgeFinset : ℝ)) ≤
          ((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ)) := fun p hp ↦ by
    have hKne : K p.1 ≠ K p.2 := fun heq ↦ (Finset.mem_filter.mp hp).2.ne (hinj heq)
    have hcP : Fintype.card (commonPlanes (K p.1) (K p.2)) = q ^ (k - 2) := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_commonPlanes (hK p.1) (hK p.2) hKne
    calc
      (∑ P : commonPlanes (K p.1) (K p.2),
          (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
            P.1).edgeFinset : ℝ))
        ≤ ∑ _P : commonPlanes (K p.1) (K p.2), (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ)) :=
          Finset.sum_le_sum fun P _ ↦ hplane p hp P
      _ = ((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ)) := by
          rw [Finset.sum_const, Finset.card_univ, hcP, nsmul_eq_mul, Nat.cast_pow]
  have hchoose_le : (q.choose 2 : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
    have h1 : q.choose 2 * 2 = q * (q - 1) :=
      Nat.choose_two_right q ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd
    have hnat : 2 * q.choose 2 ≤ q ^ 2 := by
      linarith [Nat.mul_le_mul_left q (Nat.sub_le q 1), pow_two q]
    have hcast : (2 : ℝ) * (q.choose 2 : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hpsi_le :
      (∑ x : Fin k → F, ((H.degree (.inl x)).choose 2 : ℝ)) ≤
        ((q : ℝ) ^ 2 / 2) * (((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ))) := by
    rw [hcherry_real]
    calc
      (∑ p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
          (fun p ↦ p.1 < p.2),
          ∑ P : commonPlanes (K p.1) (K p.2),
            (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
              P.1).edgeFinset : ℝ))
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
            (fun p ↦ p.1 < p.2),
            (((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ))) :=
          Finset.sum_le_sum hsum_planes
      _ = (q.choose 2 : ℝ) * (((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ))) := by
          rw [Finset.sum_const, card_filter_lt_fin q, nsmul_eq_mul]
      _ ≤ ((q : ℝ) ^ 2 / 2) * (((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ))) := by
          gcongr
  set E : ℝ := (#H.edgeFinset : ℝ)
  set α : ℝ := (k : ℝ) + 1 - γ / 2
  set B : ℝ := (q : ℝ) ^ α
  have hE_nonneg : 0 ≤ E := Nat.cast_nonneg _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hq_pos _
  have hB_sq : B ^ 2 = (q : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hq_pos.le]; ring_nf
  have hqk_merge : (q : ℝ) ^ 2 * (q : ℝ) ^ (k - 2) = (q : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hquad_le : E ^ 2 - (q : ℝ) ^ k * E ≤ C₀ * B ^ 2 := by
    have hcomb := hlow.trans hpsi_le
    have hmul :
        (2 * (q : ℝ) ^ k) * (E ^ 2 / (2 * (q : ℝ) ^ k) - E / 2) = E ^ 2 - (q : ℝ) ^ k * E := by
      field_simp
    have hrhs_eq :
        (2 * (q : ℝ) ^ k) *
            (((q : ℝ) ^ 2 / 2) * (((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ)))) =
          C₀ * B ^ 2 := by
      rw [hB_sq]
      have hexp :
          (q : ℝ) ^ k * ((q : ℝ) ^ 2 * (q : ℝ) ^ (k - 2)) * (q : ℝ) ^ ((2 : ℝ) - γ) =
            (q : ℝ) ^ (2 * α) := by
        rw [hqk_merge, ← pow_add, ← Real.rpow_natCast (q : ℝ) (k + k), ← Real.rpow_add hq_pos]
        congr 1; push_cast; dsimp [α]; ring
      calc
        (2 * (q : ℝ) ^ k) *
            (((q : ℝ) ^ 2 / 2) * (((q : ℝ) ^ (k - 2)) * (C₀ * (q : ℝ) ^ ((2 : ℝ) - γ))))
          = C₀ * ((q : ℝ) ^ k * ((q : ℝ) ^ 2 * (q : ℝ) ^ (k - 2)) *
              (q : ℝ) ^ ((2 : ℝ) - γ)) := by ring
        _ = C₀ * (q : ℝ) ^ (2 * α) := by rw [hexp]
    have hle := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * (q : ℝ) ^ k)
    rwa [hmul, hrhs_eq] at hle
  have hqk_le_B : (q : ℝ) ^ k ≤ B := by
    rw [← Real.rpow_natCast (q : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le hq_one (by dsimp [α]; linarith)
  by_contra hgt
  push Not at hgt
  have hM_sub : 0 < M - 1 := by linarith
  have h1 : E * (E - B) ≤ E * (E - (q : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_left (by linarith) hE_nonneg
  have hEB : (M - 1) * B < E - B := by linarith
  have h2 : (M * B) * ((M - 1) * B) < E * (E - B) :=
    mul_lt_mul hgt hEB.le (by positivity) (by positivity)
  have h3 : C₀ * B ^ 2 ≤ (M * B) * ((M - 1) * B) := by
    calc
      C₀ * B ^ 2 ≤ (M * (M - 1)) * B ^ 2 := mul_le_mul_of_nonneg_right hMC₀ (sq_nonneg B)
      _ = (M * B) * ((M - 1) * B) := by ring
  linarith

/-- **$O(q^{23 / 4})$ upper bound on $C_8$-free subgraphs in $\mathbb{F}_q^5$**: for any finite
field `F` of cardinality `q = Fintype.card F`, any family `K : Fin q → Set (AffineSubspace F
(Fin 5 → F))` of `q` distinct parallel line classes, and any $C_8$-free subgraph
`H ≤ pointLineIncidenceGraph F (⋃ i, K i)`, `#H.edgeFinset ≤ 2 * q ^ (23 / 4)`. -/
theorem card_edgeFinset_le_of_free_cycleGraph_eight_fin_five {F : Type*} [Field F] [Fintype F]
    {K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin 5 → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    {H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))} [DecidableRel H.Adj]
    (hH : H ≤ pointLineIncidenceGraph F (⋃ i, K i)) (hfree : (cycleGraph 8).Free H) :
    (#H.edgeFinset : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ ((23 : ℝ) / 4) := by
  classical
  let q : ℕ := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hplane :
      ∀ p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
          (fun p ↦ p.1 < p.2),
        ∀ P : commonPlanes (K p.1) (K p.2),
          (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
              P.1).edgeFinset : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ ((2 : ℝ) - (1 : ℝ) / 2) := by
    intro p hp P
    have hKne : K p.1 ≠ K p.2 := fun heq ↦ (Finset.mem_filter.mp hp).2.ne (hinj heq)
    have hfree4 := free_cycleGraph_four_planarAuxGraph
      (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2) (hK p.1) (hK p.2) hKne P.1 hfree
    have hkst := card_edgeFinset_le_mul_sqrt_add_of_free_cycleGraph_four
      (planarAuxGraph_le_completeBipartiteGraph H _ _ P.1) hfree4
    have hc₁ : Fintype.card (linesInPlane (K p.1) P.1) = q := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_linesInPlane_left (hK p.1) (hK p.2) hKne P.2
    have hc₂ : Fintype.card (linesInPlane (K p.2) P.1) = q := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_linesInPlane_right (hK p.1) (hK p.2) hKne P.2
    rw [hc₁, hc₂] at hkst
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ q by omega))
    have hq_le : (q : ℝ) ≤ (q : ℝ) * Real.sqrt (q : ℝ) :=
      le_mul_of_one_le_right hq_pos.le hsqrt_ge
    have hpow32 : (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) ^ ((2 : ℝ) - (1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]; norm_num
    linarith
  have hmain := edge_bound_of_planarAuxGraph_le (by norm_num : 2 ≤ 5) hinj hK hH
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 2 * (2 - 1)) (by norm_num : (1 : ℝ) / 2 ≤ 1) hplane
  have hexp : ((5 : ℕ) : ℝ) + 1 - ((1 : ℝ) / 2) / 2 = (23 : ℝ) / 4 := by norm_num
  rwa [hexp] at hmain

/-- **General $1$-subdivision Kővári–Sós–Turán bound in $\mathbb{F}_q^k$ (`2 ≤ k`)**: for any
`1 ≤ s`, `1 ≤ t`, `2 ≤ k`, any finite field `F` of size `q = Fintype.card F`, any family of `q`
distinct parallel line classes in `Fin k → F`, and any subgraph `H` of the point–line incidence
graph avoiding `(completeBipartiteGraph (Fin s) (Fin t)).oneSubdivision`,
`(#H.edgeFinset : ℝ) ≤ (1 + √(t + s)) * q ^ (k + 1 - 1 / (2 * s))`. -/
theorem card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph {F : Type*} [Field F]
    [Fintype F] {k s t : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin k → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    {H : SimpleGraph ((Fin k → F) ⊕ ↥(⋃ i, K i))} [DecidableRel H.Adj]
    (hH : H ≤ pointLineIncidenceGraph F (⋃ i, K i))
    (hfree : ((completeBipartiteGraph (Fin s) (Fin t)).oneSubdivision).Free H) :
    (#H.edgeFinset : ℝ) ≤
      (1 + Real.sqrt ((t : ℝ) + (s : ℝ))) *
        (Fintype.card F : ℝ) ^ ((k : ℝ) + 1 - 1 / (2 * (s : ℝ))) := by
  classical
  let q : ℕ := Fintype.card F
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  set C₀ : ℝ := (t : ℝ) + (s : ℝ)
  have hC₀_pos : 0 < C₀ := by positivity
  have hplane :
      ∀ p ∈ (Finset.univ : Finset (Fin (Fintype.card F) × Fin (Fintype.card F))).filter
          (fun p ↦ p.1 < p.2),
        ∀ P : commonPlanes (K p.1) (K p.2),
          (#(planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2)
              P.1).edgeFinset : ℝ) ≤ C₀ * (Fintype.card F : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by
    intro p hp P
    have hKne : K p.1 ≠ K p.2 := fun heq ↦ (Finset.mem_filter.mp hp).2.ne (hinj heq)
    have hfree_kst : (completeBipartiteGraph (Fin s) (Fin t)).Free
        (planarAuxGraph H (Set.subset_iUnion K p.1) (Set.subset_iUnion K p.2) P.1) :=
      fun hcont ↦ hfree
        (oneSubdivision_isContained_of_planarAuxGraph _ _ (hK p.1) (hK p.2) hKne hcont)
    have hkst := card_edgeFinset_le_of_free_completeBipartiteGraph hs ht
      (planarAuxGraph_le_completeBipartiteGraph H _ _ P.1) hfree_kst
    have hc₁ : Fintype.card (linesInPlane (K p.1) P.1) = q := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_linesInPlane_left (hK p.1) (hK p.2) hKne P.2
    have hc₂ : Fintype.card (linesInPlane (K p.2) P.1) = q := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_linesInPlane_right (hK p.1) (hK p.2) hKne P.2
    rw [hc₁, hc₂] at hkst
    have ht_rpow_le : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) := by
      by_cases ht1 : t = 1
      · subst ht1
        have hzero : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
        rw [hzero, Real.zero_rpow (one_div_ne_zero hs_pos.ne')]; norm_num
      · have ht_ge2 : (1 : ℝ) ≤ (t : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
          linarith
        calc
          ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ ((t : ℝ) - 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht_ge2
              (div_le_one_of_le₀ (Nat.one_le_cast.mpr hs) hs_pos.le)
          _ = (t : ℝ) - 1 := Real.rpow_one _
          _ ≤ (t : ℝ) := by linarith
    have hq_prod : (q : ℝ) * (q : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) =
        (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hq1_le : (q : ℝ) ≤ (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (q : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hq_one <| by
        have := div_le_one_of_le₀ (Nat.one_le_cast.mpr hs) hs_pos.le; linarith
    have hterm1 :
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (q : ℝ) * (q : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
          (t : ℝ) * (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by
      rw [mul_assoc, hq_prod]
      exact mul_le_mul_of_nonneg_right ht_rpow_le (by positivity)
    have hterm2 :
        ((s : ℝ) - 1) * (q : ℝ) ≤ (s : ℝ) * (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) :=
      (by nlinarith : ((s : ℝ) - 1) * (q : ℝ) ≤ (s : ℝ) * (q : ℝ)).trans
        (mul_le_mul_of_nonneg_left hq1_le (Nat.cast_nonneg s))
    have htot :
        (t : ℝ) * (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) +
            (s : ℝ) * (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) =
          C₀ * (q : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by dsimp [C₀]; ring
    linarith
  have hMC₀ : C₀ ≤ (1 + Real.sqrt C₀) * ((1 + Real.sqrt C₀) - 1) := by
    have hring : (1 + Real.sqrt C₀) * ((1 + Real.sqrt C₀) - 1) =
        Real.sqrt C₀ + (Real.sqrt C₀) ^ 2 := by ring
    rw [hring, Real.sq_sqrt hC₀_pos.le]
    linarith [Real.sqrt_nonneg C₀]
  have hmain := edge_bound_of_planarAuxGraph_le hk hinj hK hH hC₀_pos.le
    (by linarith [Real.sqrt_pos.mpr hC₀_pos] : 1 < 1 + Real.sqrt C₀) hMC₀
    (div_le_one_of_le₀ (Nat.one_le_cast.mpr hs) hs_pos.le) hplane
  have hexp : (k : ℝ) + 1 - (1 / (s : ℝ)) / 2 = (k : ℝ) + 1 - 1 / (2 * (s : ℝ)) := by ring
  rwa [hexp] at hmain

end PlanarAuxAndCherryCounting

end Papers.arxiv_2603_24515
