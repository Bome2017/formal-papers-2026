module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Marty, "Counting Successor-Closed
   Subsets of Functional Digraphs", arXiv:2608.27145, https://arxiv.org/abs/2608.27145. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27145.CycleExtension

import Mathlib.Tactic.Ring

/-!
# From Functional Digraphs to Stars and Concentrated Cycle-Rooted Stars

This module formalizes Section 4 of Mathias Marty, *Counting Successor-Closed Subsets of Functional
Digraphs* (`arXiv:2608.27145`), in Lean with standard Lean axioms:
- Sibling lift (`siblingsLift`) on digraphs, preserving vertex count, `arcCount`, and functionality,
  and increasing `countingPoly` in the coefficient-wise order (`countingPoly_le_siblingsLift`),
  together with finite-tree reductions to `vertexRootedStar` and `vertexRootedPath`
  (`countingPoly_le_vertexRootedStar_of_isVertexRootedTree`,
  `countingPoly_vertexRootedPath_le_of_isVertexRootedTree`).
- Move lift (`moveLift`) on cycle-rooted trees, preserving vertex count, `arcCount`, and
  functionality, and preserving `countingPoly` (`countingPoly_moveLift`), together with reductions
  of any cycle-rooted tree to `concentratedCycleRootedStar` above and `cycleDigraph` below.
- Theorem 4.1: upper and lower bounds `countingPoly_bounds_of_decomposition` and
  `countingPoly_bounds_of_isFunctional` for every finite loopless functional digraph, plus the
  explicit product formulas for `graphFOfSizes` and `graphHOfSizes`.
- Definition 4.2 & Proposition 4.3: `CycleLengthSpace`, `graphI`, `countingPoly_graphI`,
  `countingPoly_graphI_antitone_coord`, `countingPoly_graphI_antitone`,
  `countingPoly_graphI_bounds`, and `arcCount_graphI` with the Hamming-weight deficit formula.

## Main declarations

- `siblingsLift`, `siblingsLift_adj`, `isFunctional_siblingsLift`,
  `isVertexRootedTree_siblingsLift`, `arcCount_siblingsLift`, `countingPoly_le_siblingsLift`
- `countingPoly_le_vertexRootedStar_of_isVertexRootedTree`,
  `countingPoly_vertexRootedPath_le_of_isVertexRootedTree`
- `moveLift`, `moveLift_adj`, `isFunctional_moveLift`, `isCycleRootedTree_moveLift`,
  `arcCount_moveLift`, `countingPoly_moveLift`, `moveLift_cycleRootedStar_iso`
- `countingPoly_le_concentratedCycleRootedStar_of_isCycleRootedTree`,
  `countingPoly_cycleDigraph_le_of_isCycleRootedTree`
- `graphFOfSizes`, `graphHOfSizes`, `countingPoly_graphFOfSizes`, `countingPoly_graphHOfSizes`,
  `countingPoly_bounds_of_decomposition`, `countingPoly_bounds_of_isFunctional`
- `CycleLengthSpace`, `instPartialOrderCycleLengthSpace`, `graphI`, `countingPoly_graphI`,
  `countingPoly_graphI_antitone_coord`, `countingPoly_graphI_antitone`,
  `countingPoly_graphI_update_le`, `countingPoly_graphI_bounds`, `hammingWeight`,
  `arcCount_graphI`, `arcCount_graphI_top_sub`

## Source correspondence

- `counting_successor_closed_subsets.tex` (Section 4):
  - Lemma 4.5 & Equation (3): `siblingsLift`, `isFunctional_siblingsLift`,
    `arcCount_siblingsLift`, `countingPoly_le_siblingsLift`.
  - Remark 4.7, Lemma 4.8 & Equation (4): `moveLift`, `moveLift_cycleRootedStar_iso`,
    `isFunctional_moveLift`, `arcCount_moveLift`, `countingPoly_moveLift`.
  - Theorem 4.1: `graphFOfSizes`, `graphHOfSizes`, `countingPoly_graphFOfSizes`,
    `countingPoly_graphHOfSizes`, `countingPoly_bounds_of_decomposition`,
    `countingPoly_bounds_of_isFunctional`.
  - Definition 4.2 & Proposition 4.3: `CycleLengthSpace`, `instPartialOrderCycleLengthSpace`,
    `graphI`, `countingPoly_graphI`, `countingPoly_graphI_antitone_coord`,
    `countingPoly_graphI_antitone`, `countingPoly_graphI_update_le`, `countingPoly_graphI_bounds`,
    `hammingWeight`, `arcCount_graphI`, `arcCount_graphI_top_sub`.
-/

@[expose] public section
open Finset Function Relation
namespace Papers.arxiv_2608_27145

/-! ### Section 1: Sibling Lift & Tree Reductions -/

section SiblingLift
/-- Sibling lift of a vertex `v` in `G` onto target vertex `w`: every arc `u → v` is redirected
to `u → w`, while outgoing arcs from `u` not targeting `v` remain unchanged. -/
def siblingsLift {V : Type*} (G : Digraph V) (v w : V) : Digraph V where
  Adj u z := (G.Adj u v ∧ z = w) ∨ (¬ G.Adj u v ∧ G.Adj u z)

lemma siblingsLift_def {V : Type*} (G : Digraph V) (v w : V) :
    siblingsLift G v w = ⟨fun u z ↦ (G.Adj u v ∧ z = w) ∨ (¬ G.Adj u v ∧ G.Adj u z)⟩ := rfl

@[simp, grind =] theorem siblingsLift_adj {V : Type*} (G : Digraph V) (v w u z : V) :
    (siblingsLift G v w).Adj u z ↔ (G.Adj u v ∧ z = w) ∨ (¬ G.Adj u v ∧ G.Adj u z) := .rfl

/-- `siblingsLift` preserves functionality of `G`. -/
theorem isFunctional_siblingsLift {V : Type*} {G : Digraph V} (hfunc : IsFunctional G) (v w : V) :
    IsFunctional (siblingsLift G v w) := by
  rw [isFunctional_iff]; intro u z₁ hz₁ z₂ hz₂
  rw [Digraph.mem_outNeighborSet_iff, siblingsLift_adj] at hz₁ hz₂
  rcases hz₁ with ⟨huv, rfl⟩ | ⟨nhuv, huz₁⟩
  · rcases hz₂ with ⟨_, rfl⟩ | ⟨nhuv', _⟩
    · rfl
    · exact (nhuv' huv).elim
  · rcases hz₂ with ⟨huv, _⟩ | ⟨_, huz₂⟩
    · exact (nhuv huv).elim
    · exact hfunc.eq_of_adj huz₁ huz₂

/-- In a finite vertex-rooted tree `(T, r)`, if `T.Adj v w`, then `siblingsLift T v w` is also
a vertex-rooted tree rooted at `r`. -/
theorem isVertexRootedTree_siblingsLift {V : Type*} [Finite V] {T : Digraph V} {r v w : V}
    (hT : IsVertexRootedTree T r) (hvw : T.Adj v w) :
    IsVertexRootedTree (siblingsLift T v w) r := by
  have hfunc := hT.isFunctional; have hacyc := hT.isAcyclic; have hsink := hT.isSink
  have hfunc' : IsFunctional (siblingsLift T v w) := isFunctional_siblingsLift hfunc v w
  have hstep_to_r : ∀ x : V, ReflTransGen (siblingsLift T v w).Adj x r := by
    intro x
    have hxr : ReflTransGen T.Adj x r :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((isVertexRootedTree_iff.mp hT).2.2 x).choose⟩
    have hwr : ReflTransGen T.Adj w r :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((isVertexRootedTree_iff.mp hT).2.2 w).choose⟩
    have hwr' : ReflTransGen (siblingsLift T v w).Adj w r := by
      suffices hgen : ∀ z : V, ReflTransGen T.Adj w z → ReflTransGen T.Adj z r →
          ReflTransGen (siblingsLift T v w).Adj z r from hgen w .refl hwr
      intro z hwz hzr
      induction hzr using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head c d hcd _ ihw =>
        by_cases hcv : T.Adj c v
        · have hdc : d = v := hfunc.eq_of_adj hcd hcv
          exact (hacyc v (TransGen.head hvw (TransGen.tail' hwz (hdc ▸ hcd)))).elim
        · exact .head ((siblingsLift_adj T v w c d).mpr (.inr ⟨hcv, hcd⟩)) (ihw (hwz.tail hcd))
    induction hxr using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab _ ih =>
      by_cases hav : T.Adj a v
      · exact .head ((siblingsLift_adj T v w a w).mpr (.inl ⟨hav, rfl⟩)) hwr'
      · exact .head ((siblingsLift_adj T v w a b).mpr (.inr ⟨hav, hab⟩)) ih
  have hacyc' : (siblingsLift T v w).IsAcyclic := by
    intro x hxx
    have hnot_self : ∀ a : V, ¬ (siblingsLift T v w).Adj a a := fun a haa ↦ by
      rw [siblingsLift_adj] at haa; rcases haa with ⟨hav, rfl⟩ | ⟨_, haa⟩
      exacts [hacyc v (.head hvw (.single hav)), hT.isLoopless a haa]
    have hmono : ∀ {a b : V}, (siblingsLift T v w).Adj a b → ReflTransGen T.Adj a b := by
      intro a b hab; rw [siblingsLift_adj] at hab
      rcases hab with ⟨hav, rfl⟩ | ⟨_, hab⟩
      · exact .head hav (.single hvw)
      · exact .single hab
    obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hxx
    have hxy' : ReflTransGen T.Adj x y := hmono hxy
    have hyx' : ReflTransGen T.Adj y x :=
      ReflTransGen.head_induction_on hyx .refl fun hadj _ ih ↦ (hmono hadj).trans ih
    rcases ReflTransGen.cases_head_iff.mp hxy' with rfl | ⟨u, hxu, huy⟩
    · exact hnot_self x hxy
    · exact hacyc x (TransGen.head' hxu (huy.trans hyx'))
  rw [isVertexRootedTree_iff_functional_acyclic_sink_reach]
  refine ⟨hfunc', hacyc', fun y hry ↦ ?_, hstep_to_r⟩
  rw [siblingsLift_adj] at hry; rcases hry with ⟨hrv, _⟩ | ⟨_, hry⟩
  exacts [hsink v hrv, hsink y hry]

/-- `siblingsLift` preserves `arcCount` on any finite functional digraph. -/
theorem arcCount_siblingsLift {V : Type*} [Fintype V] {T : Digraph V}
    (hfunc : IsFunctional T) (v w : V) :
    (siblingsLift T v w).arcCount = T.arcCount := by
  classical
  have hfunc' : IsFunctional (siblingsLift T v w) := isFunctional_siblingsLift hfunc v w
  have hact : outActiveFinset (siblingsLift T v w) = outActiveFinset T := by
    ext u; simp only [mem_outActiveFinset_iff, isOutActive_iff, siblingsLift_adj]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rcases hz with ⟨huv, -⟩ | ⟨-, huz⟩
      exacts [⟨v, huv⟩, ⟨z, huz⟩]
    · by_cases huv : T.Adj u v
      · exact ⟨w, .inl ⟨huv, rfl⟩⟩
      · exact ⟨z, .inr ⟨huv, hz⟩⟩
  rw [← hfunc'.card_outActiveFinset_eq_arcCount, ← hfunc.card_outActiveFinset_eq_arcCount, hact]

/-- Every successor-closed subset of `G` remains successor-closed in `siblingsLift G v w` whenever
`G.Adj v w`. -/
theorem isSuccessorClosed_siblingsLift {V : Type*} {G : Digraph V} {v w : V} (hvw : G.Adj v w)
    {U : Set V} (hU : IsSuccessorClosed G U) : IsSuccessorClosed (siblingsLift G v w) U := by
  intro u z hu huz; rw [siblingsLift_adj] at huz
  rcases huz with ⟨huv, rfl⟩ | ⟨-, huz⟩
  exacts [hU (hU hu huv) hvw, hU hu huz]

/-- Sibling lift is inflationary with respect to `countingPoly` whenever `G.Adj v w`. -/
theorem countingPoly_le_siblingsLift {V : Type*} [Fintype V] {G : Digraph V} {v w : V}
    (hvw : G.Adj v w) :
    countingPoly G ≼ countingPoly (siblingsLift G v w) := by
  classical
  intro t; rw [coeff_countingPoly, coeff_countingPoly]
  exact_mod_cast Finset.card_le_card fun U hU ↦ by
    simp only [Finset.mem_filter, mem_successorClosedFinset_iff] at hU ⊢
    exact ⟨isSuccessorClosed_siblingsLift hvw hU.1, hU.2⟩

/-- Every finite vertex-rooted tree `(T, r)` on `n = Fintype.card V` vertices satisfies
`countingPoly T ≼ countingPoly (vertexRootedStar (Fintype.card V - 1))`. -/
theorem countingPoly_le_vertexRootedStar_of_isVertexRootedTree {V : Type*} [Fintype V]
    {T : Digraph V} {r : V} (hT : IsVertexRootedTree T r) :
    countingPoly T ≼ countingPoly (vertexRootedStar (Fintype.card V - 1)) := by
  classical
  have haux : ∀ k : ℕ, ∀ T' : Digraph V, IsVertexRootedTree T' r →
      Fintype.card V - 1 - (childrenFinset T' r).card ≤ k →
      countingPoly T' ≼ countingPoly (vertexRootedStar (Fintype.card V - 1)) := by
    intro k; induction k with
    | zero =>
      intro T' hT' hk
      have hcard_le : (childrenFinset T' r).card ≤ Fintype.card V - 1 := by
        have hr_not : r ∉ childrenFinset T' r := fun hr ↦
          hT'.isLoopless r (mem_childrenFinset_iff.mp hr)
        have hsub : childrenFinset T' r ⊆ Finset.univ.erase r := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxr ↦ hr_not (hxr ▸ hx), Finset.mem_univ x⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at this
      have hcard_eq : (childrenFinset T' r).card = Fintype.card V - 1 := by omega
      have hsub_eq : childrenFinset T' r = Finset.univ.erase r := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; refine Finset.mem_erase.mpr ⟨fun hxr ↦ ?_, Finset.mem_univ x⟩
          exact hT'.isLoopless r (hxr ▸ (mem_childrenFinset_iff.mp hx : T'.Adj x r))
        · rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; exact hcard_eq.ge
      let e0 : (Finset.univ.erase r : Finset V) ≃ Fin (Fintype.card V - 1) :=
        Fintype.equivFinOfCardEq (by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ])
      let e : V ≃ Fin ((Fintype.card V - 1) + 1) :=
        { toFun := fun x ↦ if hx : x = r then 0 else (e0 ⟨x, Finset.mem_erase.mpr
            ⟨hx, Finset.mem_univ x⟩⟩).succ
          invFun := Fin.cases r (fun i ↦ (e0.symm i).1)
          left_inv := fun x ↦ by
            by_cases hx : x = r
            · subst hx; simp
            · simp [hx]
          right_inv := fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp
            · have hne : (e0.symm j).1 ≠ r := (Finset.mem_erase.mp (e0.symm j).2).1
              simp [hne] }
      have he_r : e r = 0 := by simp [e]
      have he_ne {x : V} (hx : x ≠ r) : e x ≠ 0 := by
        change (if hx' : x = r then 0 else _) ≠ 0
        rw [dite_eq_right (fun h ↦ (hx h).elim)]; exact Fin.succ_ne_zero _
      have hiso : T'.Iso (vertexRootedStar (Fintype.card V - 1)) :=
        { toEquiv := e
          map_rel_iff' := fun {x y} ↦ by
            change (vertexRootedStar (Fintype.card V - 1)).Adj (e x) (e y) ↔ T'.Adj x y
            rw [vertexRootedStar_adj]
            refine ⟨fun ⟨hx0, hy0⟩ ↦ ?_, fun hxy ↦ ?_⟩
            · have hxr : x ≠ r := fun h ↦ hx0 (h ▸ he_r)
              have hyr : y = r := e.injective (hy0.trans he_r.symm)
              subst hyr; rw [← mem_childrenFinset_iff, hsub_eq]
              exact Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩
            · have hxr : x ≠ r := fun h ↦ hT'.isSink y (h ▸ hxy)
              by_cases hyr : y = r
              · subst hyr; exact ⟨he_ne hxr, he_r⟩
              · have hxr' : x ∈ childrenFinset T' r :=
                  hsub_eq ▸ Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩
                exact (hyr (hT'.isFunctional.eq_of_adj hxy (mem_childrenFinset_iff.mp hxr'))).elim }
      rw [countingPoly_eq_of_iso hiso]
    | succ m ih =>
      intro T' hT' hk
      by_cases hall : ∀ x : V, x ≠ r → T'.Adj x r
      · have hcard : (childrenFinset T' r).card = Fintype.card V - 1 := by
          have heq : childrenFinset T' r = Finset.univ.erase r := by
            ext x; simp only [mem_childrenFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun hxr h ↦ hT'.isLoopless r (h ▸ hxr), fun h ↦ hall x h⟩
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        exact ih T' hT' (by omega)
      · push Not at hall
        obtain ⟨u, hur, hnot⟩ := hall
        have hur_reach : ReflTransGen T'.Adj u r :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
            ⟨((isVertexRootedTree_iff.mp hT').2.2 u).choose⟩
        obtain ⟨v, huv_reach, hvr⟩ : ∃ v : V, ReflTransGen T'.Adj u v ∧ T'.Adj v r := by
          rcases (ReflTransGen.cases_tail_iff T'.Adj u r).mp hur_reach with rfl | ⟨v, huv, hvr⟩
          · exact (hur rfl).elim
          · exact ⟨v, huv, hvr⟩
        obtain ⟨a, hav⟩ : ∃ a : V, T'.Adj a v := by
          rcases (ReflTransGen.cases_tail_iff T'.Adj u v).mp huv_reach with rfl | ⟨a, _, hav⟩
          · exact (hnot hvr).elim
          · exact ⟨a, hav⟩
        have ha_not : a ∉ childrenFinset T' r := fun ha ↦ by
          have har := mem_childrenFinset_iff.mp ha
          exact hT'.isLoopless r ((hT'.isFunctional.eq_of_adj hav har) ▸ hvr)
        let T'' := siblingsLift T' v r
        have hT'' : IsVertexRootedTree T'' r := isVertexRootedTree_siblingsLift hT' hvr
        have hsub : childrenFinset T' r ⊂ childrenFinset T'' r := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨a, ?_, ha_not⟩
            rw [mem_childrenFinset_iff, siblingsLift_adj]; exact .inl ⟨hav, rfl⟩
          · intro c hc; rw [mem_childrenFinset_iff] at hc ⊢
            rw [siblingsLift_adj]
            by_cases hcv : T'.Adj c v
            · exact .inl ⟨hcv, rfl⟩
            · exact .inr ⟨hcv, hc⟩
        have hlt := Finset.card_lt_card hsub
        exact Polynomial.CoeffLe.trans (countingPoly_le_siblingsLift hvr) (ih T'' hT'' (by omega))
  exact haux (Fintype.card V - 1) T hT (Nat.sub_le _ _)

/-- Every finite vertex-rooted tree `(T, r)` on `n = Fintype.card V` vertices satisfies
`countingPoly (vertexRootedPath (Fintype.card V - 1)) ≼ countingPoly T`: for every `t ≤ n`,
`T` admits at least one successor-closed subset of size `t`. -/
theorem countingPoly_vertexRootedPath_le_of_isVertexRootedTree {V : Type*} [Fintype V]
    {T : Digraph V} {r : V} (hT : IsVertexRootedTree T r) :
    countingPoly (vertexRootedPath (Fintype.card V - 1)) ≼ countingPoly T := by
  classical
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hex : ∀ k ≤ Fintype.card V,
      ∃ U : Finset V, IsSuccessorClosed T (U : Set V) ∧ U.card = k := fun k hk ↦ by
    induction k with
    | zero => exact ⟨∅, by simp, rfl⟩
    | succ m ih =>
      obtain ⟨U, hU_sc, hU_card⟩ := ih (by omega)
      have hne : (Finset.univ \ U).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
        omega
      let S : Set V := (Finset.univ \ U : Finset V)
      have : Nonempty ↥S := by
        obtain ⟨y, hy⟩ := hne; exact ⟨⟨y, hy⟩⟩
      have hS_acyc : (T.induce S).IsAcyclic := hT.isAcyclic.induce S
      obtain ⟨x, hx_src⟩ := (Digraph.isAcyclic_reverse_iff.mpr hS_acyc).exists_isSource
      have hx_sink : (T.induce S).IsSink x := Digraph.isSource_reverse_iff.mp hx_src
      have hx_not : x.1 ∉ U := (Finset.mem_sdiff.mp x.2).2
      refine ⟨insert x.1 U, ?_, ?_⟩
      · intro a b ha hab
        rcases Finset.mem_insert.mp ha with rfl | haU
        · by_contra hb_not
          have hbS : b ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
            fun hbu ↦ hb_not (Finset.mem_insert_of_mem hbu)⟩
          exact hx_sink ⟨b, hbS⟩ (Digraph.induce_adj.mpr hab)
        · exact Finset.mem_insert_of_mem (hU_sc haU hab)
      · rw [Finset.card_insert_of_notMem hx_not, hU_card]
  rw [countingPoly_vertexRootedPath, show Fintype.card V - 1 + 2 = Fintype.card V + 1 by omega]
  intro t
  rw [show (∑ i ∈ Finset.range (Fintype.card V + 1), (Polynomial.X : Polynomial ℝ) ^ i).coeff t =
      if t ≤ Fintype.card V then 1 else 0 by
    rw [show (∑ i ∈ Finset.range (Fintype.card V + 1), (Polynomial.X : Polynomial ℝ) ^ i).coeff t =
        ∑ i ∈ Finset.range (Fintype.card V + 1), ((Polynomial.X : Polynomial ℝ) ^ i).coeff t from
      map_sum (Polynomial.lcoeff ℝ t) _ _]
    simp only [Polynomial.coeff_X_pow]
    split_ifs with ht
    · rw [Finset.sum_eq_single t]
      · simp
      · intro b _ hbt; simp [hbt.symm]
      · intro ht_mem; exact (ht_mem (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero]; intro b hb
      have hbt : t ≠ b := by rw [Finset.mem_range] at hb; omega
      simp [hbt]]
  rw [coeff_countingPoly]
  split_ifs with ht
  · obtain ⟨U, hU_sc, hU_card⟩ := hex t ht
    exact_mod_cast Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr
      ⟨mem_successorClosedFinset_iff.mpr hU_sc, hU_card⟩⟩
  · exact Nat.cast_nonneg _

end SiblingLift

/-! ### Section 2: Move Lift & Cycle-Rooted Tree Reductions -/

section MoveLift
/-- Move lift of a cycle vertex `v` in a digraph `G` onto target cycle vertex `w`: every arc
`u → v` whose tail `u` is NOT a cycle vertex of `G` is redirected to `u → w`, leaving arcs from
cycle vertices and arcs not targeting `v` unchanged. -/
noncomputable def moveLift {V : Type*} (G : Digraph V) (v w : V) : Digraph V where
  Adj u z := (u ∉ cycleVertexSet G ∧ G.Adj u v ∧ z = w) ∨
    ((u ∈ cycleVertexSet G ∨ ¬ G.Adj u v) ∧ G.Adj u z)

lemma moveLift_def {V : Type*} (G : Digraph V) (v w : V) :
    moveLift G v w = ⟨fun u z ↦ (u ∉ cycleVertexSet G ∧ G.Adj u v ∧ z = w) ∨
      ((u ∈ cycleVertexSet G ∨ ¬ G.Adj u v) ∧ G.Adj u z)⟩ := rfl

@[simp, grind =] theorem moveLift_adj {V : Type*} (G : Digraph V) (v w u z : V) :
    (moveLift G v w).Adj u z ↔ (u ∉ cycleVertexSet G ∧ G.Adj u v ∧ z = w) ∨
      ((u ∈ cycleVertexSet G ∨ ¬ G.Adj u v) ∧ G.Adj u z) := .rfl

/-- `moveLift` preserves functionality of `G`. -/
theorem isFunctional_moveLift {V : Type*} {G : Digraph V} (hfunc : IsFunctional G) (v w : V) :
    IsFunctional (moveLift G v w) := by
  rw [isFunctional_iff]; intro u z₁ hz₁ z₂ hz₂
  rw [Digraph.mem_outNeighborSet_iff, moveLift_adj] at hz₁ hz₂
  rcases hz₁ with ⟨huc, huv, rfl⟩ | ⟨hor₁, huz₁⟩
  · rcases hz₂ with ⟨_, _, rfl⟩ | ⟨hor₂, _⟩
    · rfl
    · rcases hor₂ with hc | nhuv
      exacts [(huc hc).elim, (nhuv huv).elim]
  · rcases hz₂ with ⟨huc, huv, _⟩ | ⟨_, huz₂⟩
    · rcases hor₁ with hc | nhuv
      exacts [(huc hc).elim, (nhuv huv).elim]
    · exact hfunc.eq_of_adj huz₁ huz₂

/-- `moveLift` preserves `arcCount` on any finite functional digraph. -/
theorem arcCount_moveLift {V : Type*} [Fintype V] {G : Digraph V}
    (hfunc : IsFunctional G) (v w : V) :
    (moveLift G v w).arcCount = G.arcCount := by
  classical
  have hfunc' : IsFunctional (moveLift G v w) := isFunctional_moveLift hfunc v w
  have hact : outActiveFinset (moveLift G v w) = outActiveFinset G := by
    ext u; simp only [mem_outActiveFinset_iff, isOutActive_iff, moveLift_adj]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rcases hz with ⟨_, huv, -⟩ | ⟨-, huz⟩
      exacts [⟨v, huv⟩, ⟨z, huz⟩]
    · by_cases h : u ∉ cycleVertexSet G ∧ G.Adj u v
      · exact ⟨w, .inl ⟨h.1, h.2, rfl⟩⟩
      · rw [not_and_or, not_not] at h
        exact ⟨z, .inr ⟨h, hz⟩⟩
  rw [← hfunc'.card_outActiveFinset_eq_arcCount, ← hfunc.card_outActiveFinset_eq_arcCount, hact]

/-- If `G` is a cycle-rooted tree and `v, w` lie on the cycle of `G` with `w ∈ cycleVertexSet G`,
then `moveLift G v w` is also a cycle-rooted tree with the exact same cycle `c` and cycle vertices.
-/
theorem isCycleRootedTree_moveLift {V : Type*} {G : Digraph V} {v w : V}
    (hG : IsCycleRootedTree G) (hw : w ∈ cycleVertexSet G) :
    IsCycleRootedTree (moveLift G v w) := by
  obtain ⟨hloop, hfunc, ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  have hloop' : (moveLift G v w).IsLoopless := fun x hxx ↦ by
    rw [moveLift_adj] at hxx; rcases hxx with ⟨hxc, hxv, rfl⟩ | ⟨_, hxx⟩
    exacts [hxc hw, hloop x hxx]
  have hfunc' : IsFunctional (moveLift G v w) := isFunctional_moveLift hfunc v w
  have hc' : ∀ i : Fin ℓ, (moveLift G v w).Adj (c i)
      (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩) := fun i ↦ by
    rw [moveLift_adj]; exact .inr ⟨.inl (hrange ▸ ⟨i, rfl⟩), hc i⟩
  rcases (hrange ▸ hw : w ∈ Set.range c) with ⟨iw, rfl⟩
  refine ⟨hloop', hfunc', ℓ, c, hℓ, hc', fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := hreach x
  induction hxi using ReflTransGen.head_induction_on with
  | refl => exact ⟨i, .refl⟩
  | @head a b hab _ ih =>
    by_cases h : a ∉ cycleVertexSet G ∧ G.Adj a v
    · exact ⟨iw, .single ((moveLift_adj G v (c iw) a (c iw)).mpr (.inl ⟨h.1, h.2, rfl⟩))⟩
    · rw [not_and_or, not_not] at h
      obtain ⟨j, hbj⟩ := ih
      exact ⟨j, .head ((moveLift_adj G v (c iw) a b).mpr (.inr ⟨h, hab⟩)) hbj⟩

/-- `moveLift G v w` preserves the cycle vertex set when `G` is a cycle-rooted tree and
`w ∈ cycleVertexSet G`. -/
theorem cycleVertexSet_moveLift {V : Type*} {G : Digraph V} {v w : V}
    (hG : IsCycleRootedTree G) (hw : w ∈ cycleVertexSet G) :
    cycleVertexSet (moveLift G v w) = cycleVertexSet G := by
  obtain ⟨_, hfunc, ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG
  have hG' := isCycleRootedTree_moveLift hG (v := v) hw
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  have hc' : ∀ i : Fin ℓ, (moveLift G v w).Adj (c i)
      (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩) := fun i ↦ by
    rw [moveLift_adj]; exact .inr ⟨.inl (hrange ▸ ⟨i, rfl⟩), hc i⟩
  have hreach' : ∀ x : V, ∃ i : Fin ℓ, ReflTransGen (moveLift G v w).Adj x (c i) := by
    intro x
    rcases (hrange ▸ hw : w ∈ Set.range c) with ⟨iw, rfl⟩
    obtain ⟨i, hxi⟩ := hreach x
    induction hxi using ReflTransGen.head_induction_on with
    | refl => exact ⟨i, .refl⟩
    | @head a b hab _ ih =>
      by_cases h : a ∉ cycleVertexSet G ∧ G.Adj a v
      · exact ⟨iw, .single ((moveLift_adj G v (c iw) a (c iw)).mpr (.inl ⟨h.1, h.2, rfl⟩))⟩
      · rw [not_and_or, not_not] at h
        obtain ⟨j, hbj⟩ := ih
        exact ⟨j, .head ((moveLift_adj G v (c iw) a b).mpr (.inr ⟨h, hab⟩)) hbj⟩
  rw [cycleVertexSet_eq_range_of_isCycleRootedTree hG'.isFunctional hℓ hc' hreach', hrange]

/-- For any finite cycle-rooted tree `G` and `v, w ∈ cycleVertexSet G`, `moveLift G v w` preserves
`countingPoly` (`countingPoly (moveLift G v w) = countingPoly G`). -/
theorem countingPoly_moveLift {V : Type*} [Fintype V] {G : Digraph V} {v w : V}
    (hG : IsCycleRootedTree G) (hv : v ∈ cycleVertexSet G) (hw : w ∈ cycleVertexSet G) :
    countingPoly (moveLift G v w) = countingPoly G := by
  classical
  by_cases hvw : v = w
  · subst hvw
    have heq : moveLift G v v = G := by
      ext u z; rw [moveLift_adj]
      refine ⟨fun h ↦ h.elim (fun ⟨_, huv, rfl⟩ ↦ huv) fun ⟨_, huz⟩ ↦ huz, fun huz ↦ ?_⟩
      by_cases h : u ∉ cycleVertexSet G ∧ G.Adj u v
      · exact .inl ⟨h.1, h.2, hG.isFunctional.eq_of_adj huz h.2⟩
      · rw [not_and_or, not_not] at h; exact .inr ⟨h, huz⟩
    rw [heq]
  have hG' : IsCycleRootedTree (moveLift G v w) := isCycleRootedTree_moveLift hG hw
  have hcyc_eq : cycleVertexSet (moveLift G v w) = cycleVertexSet G := cycleVertexSet_moveLift hG hw
  let G' := moveLift G v w
  have hnonCyc_eq : ∀ u z : V, u ∉ cycleVertexSet G →
      ((nonCycleGraph G').Adj u z ↔
        (G.Adj u v ∧ z = w) ∨ (¬ G.Adj u v ∧ G.Adj u z)) := fun u z hu ↦ by
    rw [nonCycleGraph_adj, hcyc_eq, moveLift_adj]
    refine ⟨fun ⟨hor, _⟩ ↦ ?_, fun hor ↦ ⟨?_, hu⟩⟩
    · rcases hor with ⟨_, huv, rfl⟩ | ⟨hor', huz⟩
      · exact .inl ⟨huv, rfl⟩
      · exact .inr ⟨hor'.resolve_left hu, huz⟩
    · rcases hor with ⟨huv, rfl⟩ | ⟨nhuv, huz⟩
      · exact .inl ⟨hu, huv, rfl⟩
      · exact .inr ⟨.inr nhuv, huz⟩
  have hsub_eq_of_nonCyc : ∀ x : V, x ∉ cycleVertexSet G →
      countingPoly (subtreeAt (nonCycleGraph G') x) =
      countingPoly (subtreeAt (nonCycleGraph G) x) := fun x hx ↦ by
    have hset : subtreeSet (nonCycleGraph G') x = subtreeSet (nonCycleGraph G) x := by
      ext y; simp only [mem_subtreeSet_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · induction h using ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head a b hab hbx ih =>
          have ha : a ∉ cycleVertexSet G := hcyc_eq ▸ ((nonCycleGraph_adj G' a b).mp hab).2
          rcases (hnonCyc_eq a b ha).mp hab with ⟨_, hbw⟩ | ⟨_, habG⟩
          · exfalso
            rcases ReflTransGen.head_induction_on hbx
              (motive := fun z _ ↦ z = x ∨ ∃ u, (nonCycleGraph G').Adj z u) (.inl rfl)
              (fun {c d} hcd _ _ ↦ .inr ⟨d, hcd⟩) with hwx | ⟨u, hwu⟩
            · exact hx (hwx ▸ hbw ▸ hw)
            · exact ((nonCycleGraph_adj G' b u).mp hwu).2 (hcyc_eq ▸ hbw ▸ hw)
          · exact .head ⟨habG, ha⟩ ih
      · induction h using ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head a b hab hbx ih =>
          have ha : a ∉ cycleVertexSet G := ((nonCycleGraph_adj G a b).mp hab).2
          have hb : b ∉ cycleVertexSet G := by
            intro hbc
            rcases ReflTransGen.head_induction_on hbx
              (motive := fun z _ ↦ z = x ∨ ∃ u, (nonCycleGraph G).Adj z u) (.inl rfl)
              (fun {c d} hcd _ _ ↦ .inr ⟨d, hcd⟩) with hbx_eq | ⟨u, hbu⟩
            · exact hx (hbx_eq ▸ hbc)
            · exact ((nonCycleGraph_adj G b u).mp hbu).2 hbc
          have nhav : ¬ G.Adj a v := fun hav ↦ hb (hG.isFunctional.eq_of_adj hab.1 hav ▸ hv)
          exact .head ((nonCycleGraph_adj G' a b).mpr
            ⟨(moveLift_adj G v w a b).mpr (.inr ⟨.inr nhav, hab.1⟩), hcyc_eq ▸ ha⟩) ih
    have hiso : (subtreeAt (nonCycleGraph G') x).Iso (subtreeAt (nonCycleGraph G) x) :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y, hset ▸ hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y, hset.symm ▸ hy⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {y₁ y₂} ↦ by
          change (subtreeAt (nonCycleGraph G) x).Adj ⟨y₁.1, _⟩ ⟨y₂.1, _⟩ ↔
            (subtreeAt (nonCycleGraph G') x).Adj y₁ y₂
          rw [subtreeAt_adj, subtreeAt_adj]
          have hy₁ : y₁.1 ∉ cycleVertexSet G := by
            rcases ReflTransGen.cases_head_iff.mp (mem_subtreeSet_iff.mp y₁.2) with heq | ⟨z, hz, _⟩
            · exact heq.symm ▸ hx
            · exact hcyc_eq ▸ ((nonCycleGraph_adj G' y₁.1 z).mp hz).2
          have hy₂ : y₂.1 ∉ cycleVertexSet G := by
            have hy₂' : y₂.1 ∈ subtreeSet (nonCycleGraph G) x := hset ▸ y₂.2
            rcases ReflTransGen.cases_head_iff.mp (mem_subtreeSet_iff.mp hy₂')
              with heq | ⟨z, hz, _⟩
            · exact heq.symm ▸ hx
            · exact ((nonCycleGraph_adj G y₂.1 z).mp hz).2
          rw [nonCycleGraph_adj, hnonCyc_eq y₁.1 y₂.1 hy₁]
          refine ⟨fun ⟨hyG, _⟩ ↦ ?_, fun hor ↦ ?_⟩
          · have nhy₁v : ¬ G.Adj y₁.1 v :=
              fun h ↦ hy₂ (hG.isFunctional.eq_of_adj hyG h ▸ hv)
            exact Or.inr ⟨nhy₁v, hyG⟩
          · rcases hor with ⟨_, hy₂w⟩ | ⟨_, hyG⟩
            · exact (hy₂ (hy₂w ▸ hw)).elim
            · exact ⟨hyG, hy₁⟩ }
    exact countingPoly_eq_of_iso hiso
  have htree_prod : ∀ {H : Digraph V} (hH : IsFunctional H) (u : V),
      countingPoly (subtreeAt (nonCycleGraph H) u) =
      1 + Polynomial.X * ∏ c ∈ childrenFinset (nonCycleGraph H) u,
        countingPoly (subtreeAt (nonCycleGraph H) c) := fun {H} hH u ↦ by
    have htree := isVertexRootedTree_subtreeAt_nonCycleGraph hH u
    rw [← countingPoly_subtreeAt_root htree,
      countingPoly_subtreeAt (G := subtreeAt (nonCycleGraph H) u) (r := ⟨u, .refl⟩) htree
        ⟨u, .refl⟩]
    congr 2
    refine Finset.prod_bij (fun y _ ↦ y.1) ?_ ?_ ?_ ?_
    · intro y hy; rw [mem_childrenFinset_iff, subtreeAt_adj] at hy
      exact mem_childrenFinset_iff.mpr hy
    · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
    · intro c hc; rw [mem_childrenFinset_iff] at hc
      exact ⟨⟨c, .single hc⟩, mem_childrenFinset_iff.mpr ((subtreeAt_adj _ _ _ _).mpr hc), rfl⟩
    · intro y hy; rw [mem_childrenFinset_iff, subtreeAt_adj] at hy
      exact countingPoly_eq_of_iso (subtreeAtSubtreeAtIso hy)
  rw [countingPoly_of_isCycleRootedTree hG', countingPoly_of_isCycleRootedTree hG]
  have hfin_eq : cycleVertexFinset G' = cycleVertexFinset G := by
    ext x; simp [G', mem_cycleVertexFinset_iff, hcyc_eq]
  change 1 + ∏ u ∈ cycleVertexFinset G', (countingPoly (subtreeAt (nonCycleGraph G') u) - 1) =
    1 + ∏ u ∈ cycleVertexFinset G, (countingPoly (subtreeAt (nonCycleGraph G) u) - 1)
  rw [hfin_eq]; congr 1
  have hv_mem : v ∈ cycleVertexFinset G := mem_cycleVertexFinset_iff.mpr hv
  have hw_mem : w ∈ cycleVertexFinset G := mem_cycleVertexFinset_iff.mpr hw
  let S₀ := (cycleVertexFinset G).erase v |>.erase w
  have hv_erase_w : v ∈ (cycleVertexFinset G).erase w := Finset.mem_erase.mpr ⟨hvw, hv_mem⟩
  have hsplit : ∀ f : V → Polynomial ℝ,
      ∏ u ∈ cycleVertexFinset G, f u = f w * (f v * ∏ u ∈ S₀, f u) := fun f ↦ by
    rw [← Finset.mul_prod_erase (cycleVertexFinset G) f hw_mem]
    congr 1
    exact (Finset.mul_prod_erase ((cycleVertexFinset G).erase w) f hv_erase_w).symm.trans (by
      rw [Finset.erase_right_comm])
  rw [hsplit, hsplit]
  have hS₀ : ∀ u ∈ S₀,
      countingPoly (subtreeAt (nonCycleGraph G') u) - 1 =
      countingPoly (subtreeAt (nonCycleGraph G) u) - 1 := fun u hu ↦ by
    have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huw : u ≠ w := (Finset.mem_erase.mp hu).1
    have hch : childrenFinset (nonCycleGraph G') u = childrenFinset (nonCycleGraph G) u := by
      ext c; simp only [mem_childrenFinset_iff, nonCycleGraph_adj]
      refine ⟨fun ⟨hc_adj, hc'⟩ ↦ ?_, fun ⟨hc_adj, hc⟩ ↦ ?_⟩
      · have hc : c ∉ cycleVertexSet G := hcyc_eq ▸ hc'
        rcases (hnonCyc_eq c u hc).mp ((nonCycleGraph_adj G' c u).mpr ⟨hc_adj, hc'⟩)
          with ⟨_, rfl⟩ | ⟨_, hcu⟩
        · exact (huw rfl).elim
        · exact ⟨hcu, hc⟩
      · have nhcv : ¬ G.Adj c v := fun hcv ↦ huv (hG.isFunctional.eq_of_adj hc_adj hcv)
        exact ⟨(moveLift_adj G v w c u).mpr (.inr ⟨.inr nhcv, hc_adj⟩), hcyc_eq ▸ hc⟩
    rw [htree_prod hG'.isFunctional u, htree_prod hG.isFunctional u, hch]
    congr 3; refine Finset.prod_congr rfl fun c hc ↦ ?_
    exact hsub_eq_of_nonCyc c ((nonCycleGraph_adj G c u).mp (mem_childrenFinset_iff.mp hc)).2
  rw [Finset.prod_congr rfl hS₀]
  have hv_ch : childrenFinset (nonCycleGraph G') v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
    rw [mem_childrenFinset_iff, nonCycleGraph_adj, hcyc_eq, moveLift_adj] at hc
    rcases hc with ⟨⟨_, _, hvw'⟩ | ⟨hor, hcv⟩, hc_non⟩
    · exact hvw hvw'
    · exact (hor.resolve_left hc_non) hcv
  have hv_val : countingPoly (subtreeAt (nonCycleGraph G') v) - 1 = Polynomial.X := by
    rw [htree_prod hG'.isFunctional v, hv_ch, Finset.prod_empty, mul_one, add_sub_cancel_left]
  have hw_ch : childrenFinset (nonCycleGraph G') w =
      childrenFinset (nonCycleGraph G) w ∪ childrenFinset (nonCycleGraph G) v := by
    ext c; simp only [Finset.mem_union, mem_childrenFinset_iff, nonCycleGraph_adj]
    refine ⟨fun ⟨hc_adj, hc_non'⟩ ↦ ?_, fun hor ↦ ?_⟩
    · have hc_non : c ∉ cycleVertexSet G := hcyc_eq ▸ hc_non'
      rcases (hnonCyc_eq c w hc_non).mp
        ((nonCycleGraph_adj G' c w).mpr ⟨hc_adj, hc_non'⟩) with ⟨hcv, _⟩ | ⟨_, hcw⟩
      · exact .inr ⟨hcv, hc_non⟩
      · exact .inl ⟨hcw, hc_non⟩
    · rcases hor with ⟨hcw, hc_non⟩ | ⟨hcv, hc_non⟩
      · by_cases hcv : G.Adj c v
        · exact (hvw (hG.isFunctional.eq_of_adj hcv hcw)).elim
        · exact ⟨(moveLift_adj G v w c w).mpr (.inr ⟨.inr hcv, hcw⟩), hcyc_eq ▸ hc_non⟩
      · exact ⟨(moveLift_adj G v w c w).mpr (.inl ⟨hc_non, hcv, rfl⟩), hcyc_eq ▸ hc_non⟩
  have hdisj : Disjoint (childrenFinset (nonCycleGraph G) w) (childrenFinset (nonCycleGraph G) v) :=
    Finset.disjoint_left.mpr fun c hcw hcv ↦ by
      rw [mem_childrenFinset_iff, nonCycleGraph_adj] at hcw hcv
      exact hvw (hG.isFunctional.eq_of_adj hcv.1 hcw.1)
  have hw_val : countingPoly (subtreeAt (nonCycleGraph G') w) - 1 =
      Polynomial.X * ((∏ c ∈ childrenFinset (nonCycleGraph G) w,
        countingPoly (subtreeAt (nonCycleGraph G) c)) *
      (∏ c ∈ childrenFinset (nonCycleGraph G) v,
        countingPoly (subtreeAt (nonCycleGraph G) c))) := by
    rw [htree_prod hG'.isFunctional w, hw_ch, add_sub_cancel_left,
      Finset.prod_union hdisj]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      have hcn := ((nonCycleGraph_adj G c w).mp (mem_childrenFinset_iff.mp hc)).2
      exact hsub_eq_of_nonCyc c hcn
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      have hcn := ((nonCycleGraph_adj G c v).mp (mem_childrenFinset_iff.mp hc)).2
      exact hsub_eq_of_nonCyc c hcn
  rw [hv_val, hw_val, htree_prod hG.isFunctional w, htree_prod hG.isFunctional v]
  simp only [add_sub_cancel_left]; ring

/-- Applying `moveLift` to a cycle-rooted star `cycleRootedStar s` (`2 ≤ ℓ`) at two distinct cycle
roots `⟨i, 0⟩` and `⟨j, 0⟩` yields a digraph isomorphic to
`cycleRootedStar (Function.update (Function.update s i 0) j (s i + s j))`. -/
theorem moveLift_cycleRootedStar_iso {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (s : Fin ℓ → ℕ)
    {i j : Fin ℓ} (hij : i ≠ j) :
    Nonempty ((moveLift (cycleRootedStar s) ⟨i, 0⟩ ⟨j, 0⟩).Iso
      (cycleRootedStar (Function.update (Function.update s i 0) j (s i + s j)))) := by
  classical
  let s' : Fin ℓ → ℕ := Function.update (Function.update s i 0) j (s i + s j)
  have hs'_i : s' i = 0 := by
    dsimp only [s']; rw [Function.update_of_ne hij, Function.update_self]
  have hs'_j : s' j = s i + s j := by dsimp only [s']; rw [Function.update_self]
  have hs'_other : ∀ k : Fin ℓ, k ≠ i → k ≠ j → s' k = s k := fun k hki hkj ↦ by
    dsimp only [s']; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hcyc : cycleVertexSet (cycleRootedStar s) = {p | p.2 = 0} := by
    have hG := isCycleRootedTree_cycleRootedOfTrees (T := fun k ↦ vertexRootedStar (s k))
      (r := fun _ ↦ 0) hℓ (fun k ↦ isVertexRootedTree_vertexRootedStar (s k))
    have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree
      (c := ⟨fun k ↦ ⟨k, 0⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩) hG.isFunctional hℓ
      (fun k ↦ by
        rw [cycleRootedOfTrees_adj]
        refine .inr ⟨rfl, ?_, rfl, rfl⟩
        intro heq
        have hval := congrArg Fin.val heq
        change k.val = (k.val + 1) % ℓ at hval
        by_cases hk1 : k.val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hk1] at hval; omega
        · have hk_eq : k.val + 1 = ℓ := by have := k.isLt; omega
          rw [hk_eq, Nat.mod_self] at hval; omega)
      (fun ⟨k, v⟩ ↦ ⟨k, by
        by_cases hv : v = 0
        · subst hv; exact .refl
        · refine .single ?_
          rw [cycleRootedOfTrees_adj]
          exact .inl ⟨rfl, by rw [vertexRootedStar_adj]; exact ⟨hv, rfl⟩⟩⟩)
    change cycleVertexSet (cycleRootedOfTrees (fun k ↦ vertexRootedStar (s k))
      (fun _ ↦ 0)) = _ at hrange
    rw [← cycleRootedStar_def] at hrange
    ext ⟨k, v⟩; rw [hrange]; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hv ↦ ⟨k, Sigma.ext rfl (heq_of_eq hv.symm)⟩⟩
    obtain ⟨rfl, h0⟩ := Sigma.mk.inj ha
    exact (eq_of_heq h0).symm
  let toFun : (Σ k : Fin ℓ, Fin (s k + 1)) → (Σ k : Fin ℓ, Fin (s' k + 1)) := fun ⟨k, v⟩ ↦
    if hki : k = i then
      if hv0 : v.val = 0 then ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩
      else ⟨j, ⟨s j + v.val, by
        have hlt : v.val < s i + 1 := hki ▸ v.isLt
        rw [hs'_j]; omega⟩⟩
    else if hkj : k = j then ⟨j, ⟨v.val, by
        have hlt : v.val < s j + 1 := hkj ▸ v.isLt
        rw [hs'_j]; omega⟩⟩
    else ⟨k, ⟨v.val, by rw [hs'_other k hki hkj]; exact v.isLt⟩⟩
  let invFun : (Σ k : Fin ℓ, Fin (s' k + 1)) → (Σ k : Fin ℓ, Fin (s k + 1)) := fun ⟨k, v⟩ ↦
    if hkj : k = j then
      if hv_lt : v.val < s j + 1 then ⟨j, ⟨v.val, hv_lt⟩⟩
      else ⟨i, ⟨v.val - s j, by
        have hlt : v.val < s' j + 1 := hkj ▸ v.isLt
        rw [hs'_j] at hlt; omega⟩⟩
    else if hki : k = i then ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩
    else ⟨k, ⟨v.val, by rw [← hs'_other k hki hkj]; exact v.isLt⟩⟩
  have hto_zero : ∀ k : Fin ℓ, toFun ⟨k, 0⟩ = ⟨k, 0⟩ := fun k ↦ by
    dsimp only [toFun]; by_cases hki : k = i
    · subst hki; rw [dite_eq_left rfl, dite_eq_left (Fin.val_zero _)]; rfl
    · by_cases hkj : k = j
      · subst hkj; rw [dite_eq_right hki, dite_eq_left rfl]; rfl
      · rw [dite_eq_right hki, dite_eq_right hkj]; rfl
  have hto_ne : ∀ (v : Fin (s i + 1)) (hv : v ≠ 0),
      toFun ⟨i, v⟩ = ⟨j, ⟨s j + v.val, by rw [hs'_j]; have := v.isLt; omega⟩⟩ := by
    intro v hv; dsimp only [toFun]
    have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
    rw [dite_eq_left rfl, dite_eq_right hv0]
  have hto_j : ∀ v : Fin (s j + 1),
      toFun ⟨j, v⟩ = ⟨j, ⟨v.val, by rw [hs'_j]; have := v.isLt; omega⟩⟩ := fun v ↦ by
    dsimp only [toFun]; rw [dite_eq_right hij.symm, dite_eq_left rfl]
  have hto_other : ∀ {k : Fin ℓ} (hki : k ≠ i) (hkj : k ≠ j) (v : Fin (s k + 1)),
      toFun ⟨k, v⟩ = ⟨k, ⟨v.val, by rw [hs'_other k hki hkj]; exact v.isLt⟩⟩ :=
    fun hki hkj v ↦ by dsimp only [toFun]; rw [dite_eq_right hki, dite_eq_right hkj]
  have hinv_j_lt : ∀ (v : Fin (s' j + 1)) (hv : v.val < s j + 1),
      invFun ⟨j, v⟩ = ⟨j, ⟨v.val, hv⟩⟩ := fun v hv ↦ by
    dsimp only [invFun]; rw [dite_eq_left rfl, dite_eq_left hv]
  have hinv_j_ge : ∀ (v : Fin (s' j + 1)) (hv : ¬ v.val < s j + 1),
      invFun ⟨j, v⟩ = ⟨i, ⟨v.val - s j, by
        have hlt : v.val < s' j + 1 := v.isLt
        have heq : s' j + 1 = s i + s j + 1 := by rw [hs'_j]
        omega⟩⟩ := fun v hv ↦ by
    dsimp only [invFun]; rw [dite_eq_left rfl, dite_eq_right hv]
  have hinv_i : ∀ v : Fin (s' i + 1), invFun ⟨i, v⟩ = ⟨i, 0⟩ := fun v ↦ by
    dsimp only [invFun]; rw [dite_eq_right hij, dite_eq_left rfl]; rfl
  have hinv_other : ∀ {k : Fin ℓ} (hki : k ≠ i) (hkj : k ≠ j) (v : Fin (s' k + 1)),
      invFun ⟨k, v⟩ = ⟨k, ⟨v.val, by rw [← hs'_other k hki hkj]; exact v.isLt⟩⟩ :=
    fun hki hkj v ↦ by dsimp only [invFun]; rw [dite_eq_right hkj, dite_eq_right hki]
  have hleft : LeftInverse invFun toFun := by
    rintro ⟨k, v⟩; by_cases hki : k = i
    · subst hki; by_cases hv : v = 0
      · subst hv; rw [hto_zero, hinv_i]
      · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hv (Fin.ext h)
        rw [hto_ne v hv, hinv_j_ge _ (by dsimp only; omega)]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
    · by_cases hkj : k = j
      · subst hkj; rw [hto_j, hinv_j_lt _ v.isLt]
      · rw [hto_other hki hkj, hinv_other hki hkj]
  have hright : RightInverse invFun toFun := by
    rintro ⟨k, v⟩; by_cases hkj : k = j
    · subst hkj; by_cases hv : v.val < s k + 1
      · rw [hinv_j_lt v hv, hto_j]
      · have hlt_v : v.val < s' k + 1 := v.isLt
        have heq : s' k + 1 = s i + s k + 1 := congrArg (· + 1) hs'_j
        have hne : (⟨v.val - s k, by omega⟩ : Fin (s i + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hinv_j_ge v hv, hto_ne _ hne]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    · by_cases hki : k = i
      · subst hki
        have hv0 : v = 0 := Fin.ext (by
          have hlt_v : v.val < s' k + 1 := v.isLt
          have heq : s' k + 1 = 0 + 1 := by rw [hs'_i]
          omega)
        subst hv0; rw [hinv_i, hto_zero]
      · rw [hinv_other hki hkj, hto_other hki hkj]
  have hto_snd_zero : ∀ p : Σ k : Fin ℓ, Fin (s k + 1),
      (toFun p).2 = 0 ↔ p.2 = 0 := by
    rintro ⟨k, v⟩; by_cases hki : k = i
    · subst hki; by_cases hv : v = 0
      · subst hv; rw [hto_zero]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · rw [hto_ne v hv]; refine ⟨fun h ↦ ?_, fun h ↦ absurd h hv⟩
        exfalso
        have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv (Fin.ext h0)
        have := congrArg Fin.val h; dsimp at this; omega
    · by_cases hkj : k = j
      · subst hkj; rw [hto_j]; simp only [Fin.ext_iff, Fin.val_zero]
      · rw [hto_other hki hkj]; simp only [Fin.ext_iff, Fin.val_zero]
  have hto_fst : ∀ {k : Fin ℓ} {v : Fin (s k + 1)},
      (toFun ⟨k, v⟩).1 = if k = i ∧ v ≠ 0 then j else k := by
    intro k v; by_cases hki : k = i
    · subst hki; by_cases hv : v = 0
      · subst hv; rw [hto_zero]; simp
      · rw [hto_ne v hv]; simp [hv]
    · by_cases hkj : k = j
      · subst hkj; rw [hto_j]; simp [hki]
      · rw [hto_other hki hkj]; simp [hki]
  have hadj_iff : ∀ u z : Σ k : Fin ℓ, Fin (s k + 1),
      (cycleRootedStar s').Adj (toFun u) (toFun z) ↔
        (moveLift (cycleRootedStar s) ⟨i, 0⟩ ⟨j, 0⟩).Adj u z := by
    intro ⟨ku, vu⟩ ⟨kz, vz⟩
    have hadj' : ∀ {a b : Σ k : Fin ℓ, Fin (s' k + 1)},
        (cycleRootedStar s').Adj a b ↔
          (a.2 ≠ 0 ∧ a.1 = b.1 ∧ b.2 = 0) ∨
          (a.2 = 0 ∧ a.1 ≠ b.1 ∧ (a.1.val + 1) % ℓ = b.1.val ∧ b.2 = 0) := by
      intro ⟨ak, av⟩ ⟨bk, bv⟩; rw [cycleRootedStar_adj]
      refine or_congr ⟨fun ⟨h, hav, hbv⟩ ↦ ?_, fun ⟨hav, h, hbv⟩ ↦ ⟨h, ?_, hbv⟩⟩ Iff.rfl
      · dsimp only at h hav hbv; subst h; exact ⟨hav, rfl, hbv⟩
      · dsimp only at h hav hbv; subst h; exact hav
    have hadj : ∀ {a b : Σ k : Fin ℓ, Fin (s k + 1)},
        (cycleRootedStar s).Adj a b ↔
          (a.2 ≠ 0 ∧ a.1 = b.1 ∧ b.2 = 0) ∨
          (a.2 = 0 ∧ a.1 ≠ b.1 ∧ (a.1.val + 1) % ℓ = b.1.val ∧ b.2 = 0) := by
      intro ⟨ak, av⟩ ⟨bk, bv⟩; rw [cycleRootedStar_adj]
      refine or_congr ⟨fun ⟨h, hav, hbv⟩ ↦ ?_, fun ⟨hav, h, hbv⟩ ↦ ⟨h, ?_, hbv⟩⟩ Iff.rfl
      · dsimp only at h hav hbv; subst h; exact ⟨hav, rfl, hbv⟩
      · dsimp only at h hav hbv; subst h; exact hav
    rw [hadj', moveLift_adj, hadj, hadj, hcyc]
    simp only [Set.mem_ofPred_eq]
    by_cases hvu0 : vu = 0
    · subst hvu0
      have htu : toFun ⟨ku, 0⟩ = ⟨ku, 0⟩ := hto_zero ku
      rw [htu]
      simp only [ne_eq, not_true_eq_false, false_and, true_or, true_and, hto_snd_zero]
      by_cases hvz0 : vz = 0
      · subst hvz0; rw [hto_zero]; simp
      · simp [hvz0]
    · have htu_ne : (toFun ⟨ku, vu⟩).2 ≠ 0 := fun h ↦ hvu0 ((hto_snd_zero ⟨ku, vu⟩).mp h)
      have htu_fst : (toFun ⟨ku, vu⟩).1 = if ku = i then j else ku := by
        rw [hto_fst]; simp [hvu0]
      simp only [htu_ne, ne_eq, not_false_eq_true, true_and, false_and,
        or_false, hto_snd_zero, hvu0, false_or, htu_fst]
      by_cases hvz0 : vz = 0
      · subst hvz0; rw [hto_zero]
        by_cases hki : ku = i
        · subst hki
          simp only [↓reduceIte, Sigma.ext_iff]
          refine ⟨fun ⟨hj, _⟩ ↦ ?_, ?_⟩
          · subst hj; exact .inl ⟨⟨trivial, trivial⟩, rfl, HEq.rfl⟩
          · rintro (⟨-, h, _⟩ | ⟨hneg, _⟩)
            · exact ⟨h.symm, trivial⟩
            · exact (hneg ⟨trivial, trivial⟩).elim
        · simp only [hki, ↓reduceIte]
          refine ⟨fun ⟨h, _⟩ ↦ .inr ⟨fun ⟨hf, _⟩ ↦ hf.elim, h, trivial⟩, ?_⟩
          rintro (⟨⟨hf, _⟩, _⟩ | ⟨_, h, _⟩)
          · exact hf.elim
          · exact ⟨h, trivial⟩
      · refine ⟨fun h ↦ absurd h.2 hvz0, ?_⟩
        rintro (⟨-, h⟩ | ⟨-, -, h⟩)
        · obtain ⟨rfl, h0⟩ := Sigma.mk.inj h
          exact absurd (eq_of_heq h0) hvz0
        · exact absurd h hvz0
  exact ⟨{
    toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
    map_rel_iff' := fun {u z} ↦ hadj_iff u z }⟩

/-- Every finite cycle-rooted tree `G` of cycle length `ℓ = cycleLen G` and total vertex count
`n = Fintype.card V` satisfies
`countingPoly G ≼ countingPoly (concentratedCycleRootedStar ℓ (n - ℓ))`. -/
theorem countingPoly_le_concentratedCycleRootedStar_of_isCycleRootedTree {V : Type*} [Fintype V]
    {G : Digraph V} (hG : IsCycleRootedTree G) :
    countingPoly G ≼ countingPoly (concentratedCycleRootedStar (cycleLen G)
      (Fintype.card V - cycleLen G)) := by
  classical
  obtain ⟨_, hfunc, ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  have hlen : cycleLen G = ℓ := by
    rw [← card_cycleVertexFinset]
    have hfin : cycleVertexFinset G = Finset.univ.map c := by
      ext x; simp [mem_cycleVertexFinset_iff, hrange]
    rw [hfin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hlen, countingPoly_of_isCycleRootedTree hG,
    countingPoly_concentratedCycleRootedStar (by omega)]
  have hfin : cycleVertexFinset G = Finset.univ.map c := by
    ext x; simp [mem_cycleVertexFinset_iff, hrange]
  rw [hfin, Finset.prod_map]
  have hle_i : ∀ i : Fin ℓ,
      countingPoly (subtreeAt (nonCycleGraph G) (c i)) - 1 ≼
      Polynomial.X * (1 + Polynomial.X) ^
        (Fintype.card (subtreeSet (nonCycleGraph G) (c i)) - 1) := fun i ↦ by
    have hTi := isVertexRootedTree_subtreeAt_nonCycleGraph hfunc (c i)
    have hbound := countingPoly_le_vertexRootedStar_of_isVertexRootedTree hTi
    rw [countingPoly_vertexRootedStar] at hbound
    intro t; have ht := hbound t
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one]
    split_ifs with h0
    · subst h0; simp only [Polynomial.coeff_X_mul_zero]
      have hpos := one_coeffLe_countingPoly (subtreeAt (nonCycleGraph G) (c i)) 0
      simp only [Polynomial.coeff_one, ↓reduceIte] at hpos
      have hle0 : (countingPoly (subtreeAt (nonCycleGraph G) (c i))).coeff 0 ≤ 1 := by
        simpa using ht
      linarith
    · simp only [sub_zero]
      have ht' : (countingPoly (subtreeAt (nonCycleGraph G) (c i))).coeff t ≤
          (1 + Polynomial.X * (1 + Polynomial.X) ^
            (Fintype.card (subtreeSet (nonCycleGraph G) (c i)) - 1)).coeff t := ht
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right h0, zero_add] at ht'
      exact ht'
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
      0 ≼ countingPoly (subtreeAt (nonCycleGraph G) (c i)) - 1 := fun i _ ↦
    coeffLe_sub_iff.mpr (one_coeffLe_countingPoly _)
  have hprod_le : (∏ i : Fin ℓ, (countingPoly (subtreeAt (nonCycleGraph G) (c i)) - 1)) ≼
      ∏ i : Fin ℓ, Polynomial.X * (1 + Polynomial.X) ^
        (Fintype.card (subtreeSet (nonCycleGraph G) (c i)) - 1) :=
    coeffLe_prod hnonneg fun i _ ↦ hle_i i
  have hcards : (∑ i : Fin ℓ, (Fintype.card (subtreeSet (nonCycleGraph G) (c i)) - 1)) =
      Fintype.card V - ℓ := by
    have hcard_iso : Fintype.card V =
        ∑ i : Fin ℓ, Fintype.card (subtreeSet (nonCycleGraph G) (c i)) := by
      have hiso := isoCycleRootedOfNonCycleTrees hfunc hℓ hc hreach
      rw [Fintype.card_congr hiso.toEquiv, Fintype.card_sigma]
    have hpos_i : ∀ i : Fin ℓ, 1 ≤ Fintype.card (subtreeSet (nonCycleGraph G) (c i)) := fun i ↦
      Fintype.card_pos_iff.mpr ⟨⟨c i, .refl⟩⟩
    have hadd : (∑ i : Fin ℓ, (Fintype.card (subtreeSet (nonCycleGraph G) (c i)) - 1)) +
        ∑ _ : Fin ℓ, 1 = ∑ i : Fin ℓ, Fintype.card (subtreeSet (nonCycleGraph G) (c i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := hpos_i i; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  have hprod_eq : (∏ i : Fin ℓ, (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^
      (Fintype.card (subtreeSet (nonCycleGraph G) (c i)) - 1)) =
      Polynomial.X ^ ℓ * (1 + Polynomial.X) ^ (Fintype.card V - ℓ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, hcards]
  rw [hprod_eq] at hprod_le
  exact Polynomial.CoeffLe.add (Polynomial.CoeffLe.refl 1) hprod_le

/-- Repeated cycle extension lowers any finite cycle-rooted tree `G` on `n = Fintype.card V`
vertices to the pure cycle `cycleDigraph (Fintype.card V)`:
`countingPoly (cycleDigraph (Fintype.card V)) ≼ countingPoly G`. -/
theorem countingPoly_cycleDigraph_le_of_isCycleRootedTree {V : Type*} [Fintype V]
    {G : Digraph V} (hG : IsCycleRootedTree G) :
    countingPoly (cycleDigraph (Fintype.card V)) ≼ countingPoly G := by
  classical
  have haux : ∀ k : ℕ, ∀ G' : Digraph V, IsCycleRootedTree G' →
      Fintype.card V - cycleLen G' ≤ k →
      countingPoly (cycleDigraph (Fintype.card V)) ≼ countingPoly G' := by
    intro k; induction k with
    | zero =>
      intro G' hG' hk
      have hlen_le : cycleLen G' ≤ Fintype.card V := by
        rw [← card_cycleVertexFinset]; exact (cycleVertexFinset G').card_le_univ
      have hlen_eq : cycleLen G' = Fintype.card V := by omega
      obtain ⟨_, hfunc', ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG'
      have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc' hℓ hc hreach
      have hfin_eq : cycleVertexFinset G' = Finset.univ.map c := by
        ext x; simp [mem_cycleVertexFinset_iff, hrange]
      have hℓ_card : ℓ = Fintype.card V := by
        have := card_cycleVertexFinset G'
        rw [hfin_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
        omega
      let e : Fin (Fintype.card V) ≃ V :=
        (Fin.castOrderIso hℓ_card).toEquiv.symm.trans (Equiv.ofBijective c
          ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, by simp [hℓ_card]⟩))
      have hiso : (cycleDigraph (Fintype.card V)).Iso G' :=
        { toEquiv := e
          map_rel_iff' := fun {i j} ↦ by
            have he_apply : ∀ a : Fin (Fintype.card V), e a = c ⟨a.val, by omega⟩ := fun a ↦ rfl
            change G'.Adj (e i) (e j) ↔ (cycleDigraph (Fintype.card V)).Adj i j
            rw [he_apply i, he_apply j, cycleDigraph_adj]
            let i' : Fin ℓ := ⟨i.val, by omega⟩
            let j' : Fin ℓ := ⟨j.val, by omega⟩
            change G'.Adj (c i') (c j') ↔ _
            refine ⟨fun hcij ↦ ?_, fun ⟨_, hmod⟩ ↦ ?_⟩
            · let k' : Fin ℓ := ⟨(i'.val + 1) % ℓ, Nat.mod_lt _ i'.pos⟩
              have hk' : j' = k' := c.injective (hfunc'.eq_of_adj hcij (hc i'))
              refine ⟨fun hij ↦ hG'.isLoopless (c i') ?_, ?_⟩
              · have hij' : i' = j' := Fin.ext (by
                  have : i.val = j.val := congrArg Fin.val hij
                  exact this)
                exact hij' ▸ hcij
              · have := congrArg Fin.val hk'; simpa [i', j', k', hℓ_card] using this.symm
            · have hk' : j' = ⟨(i'.val + 1) % ℓ, Nat.mod_lt _ i'.pos⟩ := by
                apply Fin.ext; dsimp only [i', j']; simpa [hℓ_card] using hmod.symm
              rw [hk']; exact hc i' }
      rw [countingPoly_eq_of_iso hiso]
    | succ m ih =>
      intro G' hG' hk
      by_cases hall : ∀ x : V, x ∈ cycleVertexSet G'
      · have hfin : cycleVertexFinset G' = Finset.univ := by
          ext x; simp [mem_cycleVertexFinset_iff, hall x]
        have hlen : cycleLen G' = Fintype.card V := by
          rw [← card_cycleVertexFinset, hfin, Finset.card_univ]
        exact ih G' hG' (by omega)
      · push Not at hall
        obtain ⟨u, hu_non⟩ := hall
        obtain ⟨_, hfunc', ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG'
        obtain ⟨i₀, hui₀, -⟩ := existsUnique_nonCycleGraph_reach hfunc' hℓ hc hreach u
        let Ti := subtreeAt (nonCycleGraph G') (c i₀)
        have hTi := isVertexRootedTree_subtreeAt_nonCycleGraph hfunc' (c i₀)
        let S : Set (subtreeSet (nonCycleGraph G') (c i₀)) :=
          {x : subtreeSet (nonCycleGraph G') (c i₀) | x.1 ∉ cycleVertexSet G'}
        have : Nonempty ↥S := ⟨⟨⟨u, hui₀⟩, hu_non⟩⟩
        obtain ⟨v_sub, hv_src⟩ := (hTi.isAcyclic.induce S).exists_isSource
        have hv_non : v_sub.1.1 ∉ cycleVertexSet G' := v_sub.2
        have hv_leaf_G' : G'.IsInTreeLeaf v_sub.1.1 := by
          rw [Digraph.isInTreeLeaf_iff_isSource]; intro x hx
          by_cases hx_cyc : x ∈ cycleVertexSet G'
          · have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc' hℓ hc hreach
            rcases (hrange ▸ hx_cyc : x ∈ Set.range c) with ⟨k, rfl⟩
            have hxv : v_sub.1.1 = c ⟨(k.val + 1) % ℓ, Nat.mod_lt _ k.pos⟩ :=
              hfunc'.eq_of_adj hx (hc k)
            exact hv_non (hrange ▸ ⟨_, hxv.symm⟩)
          · have hx_sub : x ∈ subtreeSet (nonCycleGraph G') (c i₀) :=
              mem_subtreeSet_iff.mpr (.head ⟨hx, hx_cyc⟩ (mem_subtreeSet_iff.mp v_sub.1.2))
            exact hv_src ⟨⟨x, hx_sub⟩, hx_cyc⟩ (Digraph.induce_adj.mpr
              ((subtreeAt_adj _ _ _ _).mpr ⟨hx, hx_cyc⟩))
        have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc' hℓ hc hreach
        have hc0 : c ⟨0, by omega⟩ ∈ cycleVertexSet G' := hrange ▸ ⟨⟨0, by omega⟩, rfl⟩
        let G'' := cycleExtend G' v_sub.1.1 (c ⟨0, by omega⟩)
        have hG'' := isCycleRootedTree_cycleExtend hG' hv_leaf_G' hc0
        have hlen_lt : cycleLen G'' = cycleLen G' + 1 := cycleLen_cycleExtend hG' hv_leaf_G' hc0
        have hpoly_le := countingPoly_cycleExtend_coeffLe hG' hv_leaf_G' hc0
        exact Polynomial.CoeffLe.trans (ih G'' hG'' (by omega)) hpoly_le
  exact haux (Fintype.card V) G hG (Nat.sub_le _ _)

end MoveLift

/-! ### Section 3: Theorem 4.1 -/

section Theorem41
/-- Lower-bound functional digraph `F` associated with vertex-rooted component sizes `nv` and
cycle-rooted component sizes `nc`: disjoint union of `vertexRootedPath (nv i - 1)` and
`cycleDigraph (nc j)`. -/
def graphFOfSizes {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ) :
    Digraph ((Σ i : Fin sv, Fin ((nv i - 1) + 1)) ⊕ (Σ j : Fin sc, Fin (nc j))) :=
  (Digraph.sigma fun i ↦ vertexRootedPath (nv i - 1)).sum
    (Digraph.sigma fun j ↦ cycleDigraph (nc j))

/-- Upper-bound functional digraph `H` associated with vertex-rooted sizes `nv`, cycle-rooted
sizes `nc`, and cycle lengths `ℓ`: disjoint union of `vertexRootedStar (nv i - 1)` and
`concentratedCycleRootedStar (ℓ j) (nc j - ℓ j)`. -/
def graphHOfSizes {sv sc : ℕ} (nv : Fin sv → ℕ) (nc ℓ : Fin sc → ℕ) :
    Digraph ((Σ i : Fin sv, Fin ((nv i - 1) + 1)) ⊕
      (Σ j : Fin sc, Σ i : Fin (ℓ j), Fin ((if i.val = 0 then nc j - ℓ j else 0) + 1))) :=
  (Digraph.sigma fun i ↦ vertexRootedStar (nv i - 1)).sum
    (Digraph.sigma fun j ↦ concentratedCycleRootedStar (ℓ j) (nc j - ℓ j))

/-- Closed-form counting polynomial of `graphFOfSizes nv nc` when `1 ≤ nv i` and `1 ≤ nc j`. -/
theorem countingPoly_graphFOfSizes {sv sc : ℕ} {nv : Fin sv → ℕ} {nc : Fin sc → ℕ}
    (hnv : ∀ i, 1 ≤ nv i) (hnc : ∀ j, 1 ≤ nc j) :
    countingPoly (graphFOfSizes nv nc) =
      (∏ i : Fin sv, ∑ k ∈ Finset.range (nv i + 1), Polynomial.X ^ k) *
      (∏ j : Fin sc, (1 + Polynomial.X ^ nc j)) := by
  rw [graphFOfSizes, countingPoly_sum, countingPoly_sigma, countingPoly_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [countingPoly_vertexRootedPath, show nv i - 1 + 2 = nv i + 1 by have := hnv i; omega]
  · refine Finset.prod_congr rfl fun j _ ↦ countingPoly_cycleDigraph (hnc j)

/-- Closed-form counting polynomial of `graphHOfSizes nv nc ℓ` when `1 ≤ ℓ j`. -/
theorem countingPoly_graphHOfSizes {sv sc : ℕ} {nv : Fin sv → ℕ} {nc ℓ : Fin sc → ℕ}
    (hℓ : ∀ j, 1 ≤ ℓ j) :
    countingPoly (graphHOfSizes nv nc ℓ) =
      (∏ i : Fin sv, (1 + Polynomial.X * (1 + Polynomial.X) ^ (nv i - 1))) *
      (∏ j : Fin sc, (1 + Polynomial.X ^ ℓ j * (1 + Polynomial.X) ^ (nc j - ℓ j))) := by
  rw [graphHOfSizes, countingPoly_sum, countingPoly_sigma, countingPoly_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ countingPoly_vertexRootedStar _
  · refine Finset.prod_congr rfl fun j _ ↦ countingPoly_concentratedCycleRootedStar (hℓ j) _

/-- Decomposition form of the extremal star/path upper- and lower-bound theorem: given an
explicit decomposition `φ : G.Iso ((Digraph.sigma Tv).sum (Digraph.sigma Tc))` into vertex-rooted
trees `(Tv i, rv i)` and cycle-rooted trees `Tc j` with `nv i = Fintype.card (α i)`,
`nc j = Fintype.card (γ j)`, and `ℓ j = cycleLen (Tc j)`, `countingPoly F ≼ countingPoly G ≼
countingPoly H`, vertex and arc counts match, and the closed-form polynomials hold. -/
theorem countingPoly_bounds_of_decomposition {V : Type*} [Fintype V] {G : Digraph V}
    {sv sc : ℕ} {α : Fin sv → Type*} {γ : Fin sc → Type*}
    [∀ i, Fintype (α i)] [∀ j, Fintype (γ j)]
    {Tv : ∀ i, Digraph (α i)} {rv : ∀ i, α i} {Tc : ∀ j, Digraph (γ j)}
    (hTv : ∀ i, IsVertexRootedTree (Tv i) (rv i)) (hTc : ∀ j, IsCycleRootedTree (Tc j))
    (φ : G.Iso ((Digraph.sigma Tv).sum (Digraph.sigma Tc))) :
    let nv : Fin sv → ℕ := fun i ↦ Fintype.card (α i)
    let nc : Fin sc → ℕ := fun j ↦ Fintype.card (γ j)
    let ℓ : Fin sc → ℕ := fun j ↦ cycleLen (Tc j)
    (∀ i, 1 ≤ nv i) ∧ (∀ j, 2 ≤ ℓ j ∧ ℓ j ≤ nc j) ∧
    Fintype.card V = (∑ i, nv i) + (∑ j, nc j) ∧
    G.arcCount = (∑ i, (nv i - 1)) + (∑ j, nc j) ∧
    countingPoly (graphFOfSizes nv nc) ≼ countingPoly G ∧
    countingPoly G ≼ countingPoly (graphHOfSizes nv nc ℓ) ∧
    countingPoly (graphFOfSizes nv nc) =
      (∏ i : Fin sv, ∑ k ∈ Finset.range (nv i + 1), Polynomial.X ^ k) *
      (∏ j : Fin sc, (1 + Polynomial.X ^ nc j)) ∧
    countingPoly (graphHOfSizes nv nc ℓ) =
      (∏ i : Fin sv, (1 + Polynomial.X * (1 + Polynomial.X) ^ (nv i - 1))) *
      (∏ j : Fin sc, (1 + Polynomial.X ^ ℓ j * (1 + Polynomial.X) ^ (nc j - ℓ j))) := by
  classical
  let nv (i : Fin sv) : ℕ := Fintype.card (α i)
  let nc (j : Fin sc) : ℕ := Fintype.card (γ j)
  let ℓ (j : Fin sc) : ℕ := cycleLen (Tc j)
  have hnv : ∀ i, 1 ≤ nv i := fun i ↦ Fintype.card_pos_iff.mpr ⟨rv i⟩
  have hℓ_bounds : ∀ j, 2 ≤ ℓ j ∧ ℓ j ≤ nc j := fun j ↦ by
    obtain ⟨_, hfunc_j, ℓj, cj, hℓj, hcj, hreach_j⟩ := isCycleRootedTree_iff.mp (hTc j)
    have hrange_j := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc_j hℓj hcj hreach_j
    have hfin_j : cycleVertexFinset (Tc j) = Finset.univ.map cj := by
      ext x; simp [mem_cycleVertexFinset_iff, hrange_j]
    have hlen_eq : ℓ j = ℓj := by
      dsimp only [ℓ]; rw [← card_cycleVertexFinset, hfin_j, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    have hle : (cycleVertexFinset (Tc j)).card ≤ Fintype.card (γ j) :=
      (cycleVertexFinset (Tc j)).card_le_univ
    rw [card_cycleVertexFinset] at hle
    exact ⟨hlen_eq ▸ hℓj, hle⟩
  have hcardV : Fintype.card V = (∑ i, nv i) + (∑ j, nc j) := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  have harcG : G.arcCount = (∑ i, (nv i - 1)) + (∑ j, nc j) := by
    rw [← φ.arcCount_eq, Digraph.arcCount_sum, arcCount_sigma, arcCount_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := (hTv i).arcCount_add_one_eq_card; change (Tv i).arcCount + 1 = nv i at h; omega
    · refine Finset.sum_congr rfl fun j _ ↦ (hTc j).arcCount_eq_card
  have hpolyG : countingPoly G = (∏ i, countingPoly (Tv i)) * (∏ j, countingPoly (Tc j)) := by
    rw [countingPoly_eq_of_iso φ, countingPoly_sum, countingPoly_sigma, countingPoly_sigma]
  have hF_le : countingPoly (graphFOfSizes nv nc) ≼ countingPoly G := by
    rw [graphFOfSizes, countingPoly_sum, countingPoly_sigma, countingPoly_sigma, hpolyG]
    refine coeffLe_mul (zero_coeffLe_prod fun i _ ↦ zero_coeffLe_countingPoly _)
      (zero_coeffLe_prod fun j _ ↦ zero_coeffLe_countingPoly _)
      (coeffLe_prod (fun i _ ↦ zero_coeffLe_countingPoly _) fun i _ ↦
        countingPoly_vertexRootedPath_le_of_isVertexRootedTree (hTv i))
      (coeffLe_prod (fun j _ ↦ zero_coeffLe_countingPoly _) fun j _ ↦
        countingPoly_cycleDigraph_le_of_isCycleRootedTree (hTc j))
  have h_leH : countingPoly G ≼ countingPoly (graphHOfSizes nv nc ℓ) := by
    rw [graphHOfSizes, countingPoly_sum, countingPoly_sigma, countingPoly_sigma, hpolyG]
    refine coeffLe_mul (zero_coeffLe_prod fun i _ ↦ zero_coeffLe_countingPoly _)
      (zero_coeffLe_prod fun j _ ↦ zero_coeffLe_countingPoly _)
      (coeffLe_prod (fun i _ ↦ zero_coeffLe_countingPoly _) fun i _ ↦
        countingPoly_le_vertexRootedStar_of_isVertexRootedTree (hTv i))
      (coeffLe_prod (fun j _ ↦ zero_coeffLe_countingPoly _) fun j _ ↦
        countingPoly_le_concentratedCycleRootedStar_of_isCycleRootedTree (hTc j))
  exact ⟨hnv, hℓ_bounds, hcardV, harcG, hF_le, h_leH,
    countingPoly_graphFOfSizes hnv fun j ↦
      Nat.le_trans (by decide) ((hℓ_bounds j).1.trans (hℓ_bounds j).2),
    countingPoly_graphHOfSizes fun j ↦ Nat.le_trans (by decide) (hℓ_bounds j).1⟩

/-- Every finite loopless functional digraph `G` decomposes into vertex-rooted trees and
cycle-rooted trees whose component sizes `nv, nc` and cycle lengths `ℓ` satisfy
`countingPoly F ≼ countingPoly G ≼ countingPoly H`, preserves vertex count and `arcCount`, and
yields the exact closed-form polynomials. -/
theorem countingPoly_bounds_of_isFunctional {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) :
    ∃ (sv sc : ℕ) (nv : Fin sv → ℕ) (nc ℓ : Fin sc → ℕ),
      (∀ i, 1 ≤ nv i) ∧ (∀ j, 2 ≤ ℓ j ∧ ℓ j ≤ nc j) ∧
      Fintype.card V = (∑ i, nv i) + (∑ j, nc j) ∧
      G.arcCount = (∑ i, (nv i - 1)) + (∑ j, nc j) ∧
      countingPoly (graphFOfSizes nv nc) ≼ countingPoly G ∧
      countingPoly G ≼ countingPoly (graphHOfSizes nv nc ℓ) ∧
      countingPoly (graphFOfSizes nv nc) =
        (∏ i : Fin sv, ∑ k ∈ Finset.range (nv i + 1), Polynomial.X ^ k) *
        (∏ j : Fin sc, (1 + Polynomial.X ^ nc j)) ∧
      countingPoly (graphHOfSizes nv nc ℓ) =
        (∏ i : Fin sv, (1 + Polynomial.X * (1 + Polynomial.X) ^ (nv i - 1))) *
        (∏ j : Fin sc, (1 + Polynomial.X ^ ℓ j * (1 + Polynomial.X) ^ (nc j - ℓ j))) := by
  obtain ⟨sv, sc, α, γ, _, _, Tv, rv, Tc, hTv, hTc, ⟨φ⟩⟩ :=
    exists_functional_digraph_decomposition hloop hfunc
  exact ⟨sv, sc, fun i ↦ Fintype.card (α i), fun j ↦ Fintype.card (γ j),
    fun j ↦ cycleLen (Tc j), countingPoly_bounds_of_decomposition hTv hTc φ⟩

end Theorem41

/-! ### Section 4: Space of Cycle-Length Assignments (Definition 4.2 & Proposition 4.3) -/

section CycleLengthSpace
/-- The space of cycle-length assignments `∏_{j : Fin sc} {t // 1 ≤ t ∧ t ≤ nc j}`, equipped
with the coordinate-wise partial order. -/
def CycleLengthSpace {sc : ℕ} (nc : Fin sc → ℕ) : Type :=
  ∀ j : Fin sc, {t : ℕ // 1 ≤ t ∧ t ≤ nc j}

/-- Coordinate-wise partial order instance on `CycleLengthSpace nc`. -/
instance instPartialOrderCycleLengthSpace {sc : ℕ} (nc : Fin sc → ℕ) :
    PartialOrder (CycleLengthSpace nc) where
  le ℓ₁ ℓ₂ := ∀ j : Fin sc, (ℓ₁ j).1 ≤ (ℓ₂ j).1
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ j := (h₁₂ j).trans (h₂₃ j)
  le_antisymm _ _ h₁₂ h₂₁ := funext fun j ↦ Subtype.ext (le_antisymm (h₁₂ j) (h₂₁ j))

/-- Coordinate-wise characterization of `≤` on `CycleLengthSpace nc`. -/
@[simp, grind =] theorem cycleLengthSpace_le_iff {sc : ℕ} {nc : Fin sc → ℕ}
    {ℓ₁ ℓ₂ : CycleLengthSpace nc} : ℓ₁ ≤ ℓ₂ ↔ ∀ j : Fin sc, (ℓ₁ j).1 ≤ (ℓ₂ j).1 := .rfl

/-- Canonical digraph `I(ℓ)` associated with vertex-rooted component sizes `nv`, cycle-rooted
component sizes `nc`, and cycle-length assignment `ℓ`. -/
def graphI {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ) (ℓ : CycleLengthSpace nc) :=
  graphHOfSizes nv nc (fun j ↦ (ℓ j).1)

/-- Closed-form counting polynomial of `graphI nv nc ℓ`. -/
theorem countingPoly_graphI {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ)
    (ℓ : CycleLengthSpace nc) :
    countingPoly (graphI nv nc ℓ) =
      (∏ i : Fin sv, (1 + Polynomial.X * (1 + Polynomial.X) ^ (nv i - 1))) *
      (∏ j : Fin sc, (1 + Polynomial.X ^ (ℓ j).1 * (1 + Polynomial.X) ^ (nc j - (ℓ j).1))) :=
  countingPoly_graphHOfSizes (fun j ↦ (ℓ j).2.1)

/-- Single-step algebraic comparison for concentrated cycle-rooted stars:
`countingPoly (concentratedCycleRootedStar (t + 1) (m - (t + 1))) ≼
countingPoly (concentratedCycleRootedStar t (m - t))` for all `1 ≤ t < m`. -/
theorem countingPoly_concentratedCycleRootedStar_succ_le {t m : ℕ} (ht : 1 ≤ t) (htm : t + 1 ≤ m) :
    countingPoly (concentratedCycleRootedStar (t + 1) (m - (t + 1))) ≼
      countingPoly (concentratedCycleRootedStar t (m - t)) := by
  rw [countingPoly_concentratedCycleRootedStar (by omega),
    countingPoly_concentratedCycleRootedStar ht]
  have hsub_eq : m - t = (m - (t + 1)) + 1 := by omega
  rw [hsub_eq, pow_succ]
  have hdiff : (1 + (Polynomial.X : Polynomial ℝ) ^ t *
        ((1 + Polynomial.X) ^ (m - (t + 1)) * (1 + Polynomial.X))) -
      (1 + Polynomial.X ^ (t + 1) * (1 + Polynomial.X) ^ (m - (t + 1))) =
      (Polynomial.X : Polynomial ℝ) ^ t * (1 + Polynomial.X) ^ (m - (t + 1)) := by
    rw [pow_succ]; ring
  rw [← coeffLe_sub_iff]
  have hpow : (1 + (Polynomial.X : Polynomial ℝ) ^ t *
        ((1 + Polynomial.X) ^ (m - (t + 1)) * (1 + Polynomial.X))) -
      (1 + Polynomial.X ^ (t + 1) * (1 + Polynomial.X) ^ (m - (t + 1))) =
      1 + Polynomial.X ^ t * (1 + Polynomial.X) ^ (m - (t + 1) + 1) -
      (1 + Polynomial.X ^ t * Polynomial.X * (1 + Polynomial.X) ^ (m - (t + 1))) := by
    rw [pow_succ (1 + Polynomial.X) (m - (t + 1)), pow_succ Polynomial.X t]
  rw [← hpow, hdiff]
  exact coeffLe_mul_of_nonneg (zero_coeffLe_X_pow t) (zero_coeffLe_one_add_X_pow _)

/-- Coordinate-wise monotonicity on `CycleLengthSpace nc`: whenever `ℓ₁ ≤ ℓ₂`,
`countingPoly (graphI nv nc ℓ₂) ≼ countingPoly (graphI nv nc ℓ₁)`. -/
theorem countingPoly_graphI_antitone_coord {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ)
    {ℓ₁ ℓ₂ : CycleLengthSpace nc} (hle : ℓ₁ ≤ ℓ₂) :
    countingPoly (graphI nv nc ℓ₂) ≼ countingPoly (graphI nv nc ℓ₁) := by
  have hstep : ∀ (t t' m : ℕ), 1 ≤ t → t ≤ t' → t' ≤ m →
      countingPoly (concentratedCycleRootedStar t' (m - t')) ≼
      countingPoly (concentratedCycleRootedStar t (m - t)) := fun t t' m ht htt' htm ↦ by
    have haux : ∀ k t', 1 ≤ t → t + k = t' → t' ≤ m →
        countingPoly (concentratedCycleRootedStar t' (m - t')) ≼
        countingPoly (concentratedCycleRootedStar t (m - t)) := by
      intro k; induction k with
      | zero => intro t' _ h _; subst h; exact Polynomial.CoeffLe.refl _
      | succ d ih =>
        intro t' _ hsum hle'
        have hd_eq : t' = (t + d) + 1 := by omega
        subst hd_eq
        exact Polynomial.CoeffLe.trans
          (countingPoly_concentratedCycleRootedStar_succ_le (by omega) hle')
          (ih (t + d) (by omega) rfl (by omega))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htt'
    exact haux k t' ht hk.symm htm
  change countingPoly (graphHOfSizes nv nc fun j ↦ (ℓ₂ j).1) ≼
    countingPoly (graphHOfSizes nv nc fun j ↦ (ℓ₁ j).1)
  have heq₂ : countingPoly (graphHOfSizes nv nc fun j ↦ (ℓ₂ j).1) =
      (∏ i : Fin sv, countingPoly (vertexRootedStar (nv i - 1))) *
      (∏ j : Fin sc, countingPoly (concentratedCycleRootedStar (ℓ₂ j).1 (nc j - (ℓ₂ j).1))) := by
    rw [graphHOfSizes, countingPoly_sum, countingPoly_sigma, countingPoly_sigma]
  have heq₁ : countingPoly (graphHOfSizes nv nc fun j ↦ (ℓ₁ j).1) =
      (∏ i : Fin sv, countingPoly (vertexRootedStar (nv i - 1))) *
      (∏ j : Fin sc, countingPoly (concentratedCycleRootedStar (ℓ₁ j).1 (nc j - (ℓ₁ j).1))) := by
    rw [graphHOfSizes, countingPoly_sum, countingPoly_sigma, countingPoly_sigma]
  rw [heq₂, heq₁]
  refine coeffLe_mul (zero_coeffLe_prod fun _ _ ↦ zero_coeffLe_countingPoly _)
    (zero_coeffLe_prod fun _ _ ↦ zero_coeffLe_countingPoly _) (Polynomial.CoeffLe.refl _)
    (coeffLe_prod (fun j _ ↦ zero_coeffLe_countingPoly _) fun j _ ↦
      hstep (ℓ₁ j).1 (ℓ₂ j).1 (nc j) (ℓ₁ j).2.1 (hle j) (ℓ₂ j).2.2)

/-- Antitonicity of `ℓ ↦ countingPoly (graphI nv nc ℓ)` on `(CycleLengthSpace nc, ≤)`. -/
theorem countingPoly_graphI_antitone {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ)
    {ℓ₁ ℓ₂ : CycleLengthSpace nc} (hle : ℓ₁ ≤ ℓ₂) :
    countingPoly (graphI nv nc ℓ₂) ≼ countingPoly (graphI nv nc ℓ₁) :=
  countingPoly_graphI_antitone_coord nv nc hle

/-- Single-coordinate monotonicity of `graphI`: increasing coordinate `j` from `t` to `t'`
(`1 ≤ t ≤ t' ≤ nc j`) coefficient-wise lowers `countingPoly (graphI nv nc _)`. -/
theorem countingPoly_graphI_update_le {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ)
    (ℓ : CycleLengthSpace nc) (j : Fin sc) {t t' : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ nc j) (ht'1 : 1 ≤ t') (ht'2 : t' ≤ nc j) (htt' : t ≤ t') :
    countingPoly (graphI nv nc (Function.update ℓ j ⟨t', ht'1, ht'2⟩)) ≼
      countingPoly (graphI nv nc (Function.update ℓ j ⟨t, ht1, ht2⟩)) := by
  refine countingPoly_graphI_antitone_coord nv nc fun r ↦ ?_
  dsimp only [CycleLengthSpace] at ℓ ⊢
  by_cases hr : r = j
  · subst hr; rw [Function.update_self, Function.update_self]; exact htt'
  · rw [Function.update_of_ne hr, Function.update_of_ne hr]

/-- Corner bounds for `graphI` on `CycleLengthSpace nc`:
`countingPoly (graphI nv nc top) ≼ countingPoly (graphI nv nc ℓ) ≼ countingPoly (graphI nv nc bot)`.
-/
theorem countingPoly_graphI_bounds {sv sc : ℕ} (nv : Fin sv → ℕ) {nc : Fin sc → ℕ}
    (hnc : ∀ j, 1 ≤ nc j) (ℓ : CycleLengthSpace nc) :
    let bot : CycleLengthSpace nc := fun j ↦ ⟨1, le_rfl, hnc j⟩
    let top : CycleLengthSpace nc := fun j ↦ ⟨nc j, hnc j, le_rfl⟩
    countingPoly (graphI nv nc top) ≼ countingPoly (graphI nv nc ℓ) ∧
    countingPoly (graphI nv nc ℓ) ≼ countingPoly (graphI nv nc bot) :=
  ⟨countingPoly_graphI_antitone_coord nv nc fun j ↦ (ℓ j).2.2,
   countingPoly_graphI_antitone_coord nv nc fun j ↦ (ℓ j).2.1⟩

/-- Hamming weight of a finite `ℕ`-valued vector: the number of nonzero coordinates. -/
def hammingWeight {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun j ↦ v j ≠ 0).card

lemma hammingWeight_def {n : ℕ} (v : Fin n → ℕ) :
    hammingWeight v = (Finset.univ.filter fun j ↦ v j ≠ 0).card := rfl

/-- Edge-count balance formula on `CycleLengthSpace nc`: the number of arcs removed in
`graphI nv nc ℓ` relative to the all-genuine-cycle baseline equals the number of coordinates `j`
with `(ℓ j).1 = 1`. -/
theorem arcCount_graphI {sv sc : ℕ} (nv : Fin sv → ℕ) (nc : Fin sc → ℕ)
    (ℓ : CycleLengthSpace nc) :
    (graphI nv nc ℓ).arcCount + (Finset.univ.filter fun j : Fin sc ↦ (ℓ j).1 = 1).card =
      (∑ i : Fin sv, (nv i - 1)) + ∑ j : Fin sc, nc j := by
  classical
  rw [graphI, graphHOfSizes, Digraph.arcCount_sum, arcCount_sigma, arcCount_sigma]
  have h1 : (∑ i : Fin sv, (vertexRootedStar (nv i - 1)).arcCount) = ∑ i : Fin sv, (nv i - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ arcCount_vertexRootedStar _
  have h2 : (∑ j : Fin sc, (concentratedCycleRootedStar (ℓ j).1 (nc j - (ℓ j).1)).arcCount) +
      (Finset.univ.filter fun j : Fin sc ↦ (ℓ j).1 = 1).card = ∑ j : Fin sc, nc j := by
    have heq : (Finset.univ.filter fun j : Fin sc ↦ (ℓ j).1 = 1).card =
        ∑ j : Fin sc, if (ℓ j).1 = 1 then 1 else 0 := by rw [Finset.card_filter]
    rw [heq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 := (ℓ j).2.1; have hj2 := (ℓ j).2.2
    by_cases h1j : (ℓ j).1 = 1
    · rw [h1j, arcCount_concentratedCycleRootedStar_one, ite_eq_left rfl]; omega
    · rw [arcCount_concentratedCycleRootedStar_of_two_le (by omega), ite_eq_right h1j]; omega
  omega

/-- Hamming-weight deficit formula relative to the top element `top := fun j ↦ nc j` when
`2 ≤ nc j` for all `j`:
`(graphI nv nc top).arcCount - (graphI nv nc ℓ).arcCount =`
`sc - hammingWeight (fun j ↦ (ℓ j).1 - 1)`. -/
theorem arcCount_graphI_top_sub {sv sc : ℕ} (nv : Fin sv → ℕ) {nc : Fin sc → ℕ}
    (hnc : ∀ j, 2 ≤ nc j) (ℓ : CycleLengthSpace nc) :
    let top : CycleLengthSpace nc := fun j ↦ ⟨nc j, by have := hnc j; omega, le_rfl⟩
    (graphI nv nc top).arcCount - (graphI nv nc ℓ).arcCount =
      sc - hammingWeight (fun j ↦ (ℓ j).1 - 1) := by
  classical
  intro top
  have htop_eq : (Finset.univ.filter fun j : Fin sc ↦ (top j).1 = 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; have := hnc j; dsimp only [top]; omega
  have htop := arcCount_graphI nv nc top
  rw [htop_eq, add_zero] at htop
  have hℓ := arcCount_graphI nv nc ℓ
  have hcompl : (Finset.univ.filter fun j : Fin sc ↦ (ℓ j).1 = 1).card +
      hammingWeight (fun j ↦ (ℓ j).1 - 1) = sc := by
    rw [hammingWeight_def]
    have hpred : (Finset.univ.filter fun j : Fin sc ↦ (ℓ j).1 - 1 ≠ 0) =
        Finset.univ.filter fun j : Fin sc ↦ ¬ (ℓ j).1 = 1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj1 := (ℓ j).2.1; omega
    rw [hpred, Finset.card_filter_add_card_filter_not]
    simp
  omega

end CycleLengthSpace
end Papers.arxiv_2608_27145
