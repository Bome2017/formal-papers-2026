module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.WeightedMatching.Basic
public import PaperLib.Combinatorics.WeightedMatching.CellStarSplitting
public import PaperLib.Combinatorics.WeightedMatching.Spider
public import PaperLib.Combinatorics.WeightedMatching.Tetracellular
public import Papers.arxiv_2609_38493.Defs

import PaperLib.Combinatorics.WeightedMatching.Reductions
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Problem 31: Local Spider Replacement and Power-of-Three Divisibility for $E_n$

This module formalizes Section 3 of Dunkelberg's *One and Seven-Eighths Divisibility Problems of
Propp* (`arXiv:2609.38493`), treating Propp's Problem 31 for the equilateral triangle graph with
included midpoints $E_n$:

## Main declarations

1. **Triangle-with-midpoint spider lemma**:
   - `equilateral_spider_lemma`, `equilateral_spider_lemma_inv`: local replacement on
     `Fin 4 ⊕ Fin 3 ⊕ W` scaling `matchingGenFun` by `1 / 3`.
   - `equilateralSpiderLocalReplace`, `equilateral_spider_lemma_local`,
     `equilateral_spider_lemma_local_inv`: local-configuration isomorphism version for an arbitrary
     finite weighted graph containing an embedded triangle with midpoint.
2. **Derivation from the tetrahedral spider lemma (Remark 2, lines 297–299)**:
   - `restrictTetraPendant`, `equilateral_spider_of_tetrahedral_pendant`,
     `equilateral_spider_of_tetrahedral_spider`: deducing the `1 / 3` replacement factor directly
     from `WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six` when a fourth outer
     vertex has a pendant leaf neighbor.
3. **Tetracellular structure, `E_n → E_n' → E_n'' → E_n'''`, and Theorem `\label{equilthree}`**:
   - `triCell_injective`, `card_triCell_image`, `equilateralTriangleGraph_isTetracellular`:
     partition of `equilateralTriangleGraph n` into `n * (n - 1) / 2` edge-disjoint $K_4$ cells.
   - `equilSplitGraph`, `equilReducedGraph`, `equilateralTriangleGraph_direct_spider_identity`:
     explicit Section 3 construction `E_n → E_n' → E_n'' → E_n'''` via `splitCellGraph`,
     `triangleSpider_matchingGenFun_inv`, and incident edge reweighting, yielding
     `(equilateralTriangleGraph n).perfectMatchingCount =
       3 ^ (n / 2) * (equilReducedGraph n).perfectMatchingCount`.
   - `equilateralTriangleGraph_pow_three_dvd`: `3 ^ (n / 2) ∣
     (equilateralTriangleGraph n).perfectMatchingCount` for all `n : ℕ`.
   - `equilateralTriangleGraph_two_perfectMatchingCount`,
     `equilateralTriangleGraph_three_perfectMatchingCount`: concrete evaluation witnesses for
     `n = 2` (`3`) and `n = 3` (`0`).

## Source correspondence

- `arXiv:2609.38493`, Section 3:
  - Lemma `\label{equillemma}`: `equilateral_spider_lemma`, `equilateral_spider_lemma_inv`,
    `equilateralSpiderLocalReplace`, `equilateral_spider_lemma_local`,
    `equilateral_spider_lemma_local_inv`.
  - Remark (lines 297–299): `restrictTetraPendant`, `equilateral_spider_of_tetrahedral_pendant`,
    `equilateral_spider_of_tetrahedral_spider`.
  - Theorem `\label{equilthree}` and proof (lines 303–338):
    `equilateralTriangleGraph_isTetracellular`, `card_triCell_image`,
    `equilateralTriangleGraph_direct_spider_identity`, `equilateralTriangleGraph_pow_three_dvd`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2609_38493

private lemma dite_eq_left_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : P) : dite P t e = t h := by
  split_ifs; rfl

private lemma dite_eq_right_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : ¬P) : dite P t e = e h := by
  split_ifs; rfl

private lemma ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = if Q then a else b := by
  split_ifs with hP hQ hQ
  · rfl
  · exact False.elim (hQ (h.mp hP))
  · exact False.elim (hP (h.mpr hQ))
  · rfl

/-! ### 1. Lemma `\label{equillemma}`: Triangle-with-Midpoint Spider Replacement -/

section EquilateralSpider

/-- **Equilateral Spider Lemma**: replacing a unit-weight triangle
`{0, 1, 2}` with central midpoint `3` attached by unit-weight matching edges to three outer
vertices `{0, 1, 2}` (with no inner-to-rest edges, while pre-existing outer edges are preserved
additively) by adding `1 / 3` on pairs of outer vertices scales the matching generating function by
`1 / 3`, equivalently `w.matchingGenFun = 3 * (triangleSpiderReplace w).matchingGenFun`. -/
theorem equilateral_spider_lemma {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (h3 : (3 : R) ≠ 0) (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = if i = j then 0 else 1)
    (hKN : ∀ (i : Fin 4) (j : Fin 3),
      w.weight (.inl i) (.inr (.inl j)) = if i = j.castSucc then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    w.matchingGenFun = 3 * (WeightedGraph.EdgeWeight.triangleSpiderReplace w).matchingGenFun :=
  WeightedGraph.EdgeWeight.triangleSpider_matchingGenFun h3 w hKK hKN hKW

/-- Inverse-factor form of `equilateral_spider_lemma`:
`(triangleSpiderReplace w).matchingGenFun = (1 / 3) * w.matchingGenFun`. -/
theorem equilateral_spider_lemma_inv {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (h3 : (3 : R) ≠ 0) (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = if i = j then 0 else 1)
    (hKN : ∀ (i : Fin 4) (j : Fin 3),
      w.weight (.inl i) (.inr (.inl j)) = if i = j.castSucc then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    (WeightedGraph.EdgeWeight.triangleSpiderReplace w).matchingGenFun =
      (1 / 3 : R) * w.matchingGenFun :=
  WeightedGraph.EdgeWeight.triangleSpider_matchingGenFun_inv h3 w hKK hKN hKW

/-- Local triangle-with-midpoint replacement in an arbitrary finite weighted graph `w` on `V`:
removes the four vertices `Set.range inner` and adds `1 / 3` between distinct outer vertices in
`Set.range outer` to pre-existing weights, keeping all other weights unchanged. -/
@[expose] noncomputable def equilateralSpiderLocalReplace {V R : Type*} [Field R]
    (w : WeightedGraph.EdgeWeight V R) (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V) :
    WeightedGraph.EdgeWeight {v : V // ∀ i : Fin 4, v ≠ inner i} R where
  weight u v := by
    classical
    exact w.weight u.1 v.1 +
      if u ≠ v ∧ (∃ i : Fin 3, u.1 = outer i) ∧ (∃ j : Fin 3, v.1 = outer j) then
        (1 : R) / 3
      else 0
  symm u v := by
    classical
    rw [w.weight_symm u.1 v.1]
    congr 1
    by_cases h1 : u ≠ v ∧ (∃ i : Fin 3, u.1 = outer i) ∧ (∃ j : Fin 3, v.1 = outer j)
    · have h2 : v ≠ u ∧ (∃ i : Fin 3, v.1 = outer i) ∧ (∃ j : Fin 3, u.1 = outer j) :=
        ⟨h1.1.symm, h1.2.2, h1.2.1⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (v ≠ u ∧ (∃ i : Fin 3, v.1 = outer i) ∧ (∃ j : Fin 3, u.1 = outer j)) :=
        fun ⟨a, b, c⟩ ↦ h1 ⟨a.symm, c, b⟩
      rw [ite_eq_right h1, ite_eq_right h2]
  diag v := by classical simp

/-- Weight of `equilateralSpiderLocalReplace` between two distinct outer vertices. -/
theorem equilateralSpiderLocalReplace_weight_outer {V R : Type*} [Field R]
    (w : WeightedGraph.EdgeWeight V R) (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V)
    {u v : {v : V // ∀ i : Fin 4, v ≠ inner i}} {i j : Fin 3}
    (huv : u ≠ v) (hi : u.1 = outer i) (hj : v.1 = outer j) :
    (equilateralSpiderLocalReplace w inner outer).weight u v =
      w.weight u.1 v.1 + (1 : R) / 3 := by
  classical
  change w.weight u.1 v.1 + (if _ then _ else _) = _
  rw [ite_eq_left ⟨huv, ⟨i, hi⟩, ⟨j, hj⟩⟩]

/-- Weight of `equilateralSpiderLocalReplace` when endpoints are equal or not both outer. -/
theorem equilateralSpiderLocalReplace_weight_not_outer {V R : Type*} [Field R]
    (w : WeightedGraph.EdgeWeight V R) (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V)
    {u v : {v : V // ∀ i : Fin 4, v ≠ inner i}}
    (hnot : ¬ (u ≠ v ∧ (∃ i : Fin 3, u.1 = outer i) ∧ (∃ j : Fin 3, v.1 = outer j))) :
    (equilateralSpiderLocalReplace w inner outer).weight u v = w.weight u.1 v.1 := by
  classical
  change w.weight u.1 v.1 + (if _ then _ else _) = _
  rw [ite_eq_right hnot, add_zero]

private noncomputable def localEquilFullEquiv {V : Type*}
    (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j) :
    Fin 4 ⊕ Fin 3 ⊕ {v : V // (∀ i : Fin 4, v ≠ inner i) ∧ (∀ j : Fin 3, v ≠ outer j)} ≃
      V where
  toFun | .inl i => inner i | .inr (.inl j) => outer j | .inr (.inr x) => x.1
  invFun v := by
    classical
    exact if hi : ∃ i : Fin 4, v = inner i then .inl hi.choose
    else if hj : ∃ j : Fin 3, v = outer j then .inr (.inl hj.choose)
    else .inr (.inr ⟨v, fun i heq ↦ hi ⟨i, heq⟩, fun j heq ↦ hj ⟨j, heq⟩⟩)
  left_inv x := by
    classical
    rcases x with i | (j | x)
    · have hi : ∃ k : Fin 4, inner i = inner k := ⟨i, rfl⟩
      dsimp only; rw [dite_eq_left_of hi]
      exact congrArg Sum.inl (inner.injective hi.choose_spec.symm)
    · have hni : ¬ ∃ i : Fin 4, outer j = inner i := fun ⟨i, hi⟩ ↦ hdisj i j hi.symm
      have hj : ∃ k : Fin 3, outer j = outer k := ⟨j, rfl⟩
      dsimp only; rw [dite_eq_right_of hni, dite_eq_left_of hj]
      exact congrArg (Sum.inr ∘ Sum.inl) (outer.injective hj.choose_spec.symm)
    · dsimp only; rw [dite_eq_right_of fun ⟨i, hi⟩ ↦ x.2.1 i hi,
        dite_eq_right_of fun ⟨j, hj⟩ ↦ x.2.2 j hj]
  right_inv v := by
    classical
    dsimp only; split_ifs with hi hj <;>
      first | exact hi.choose_spec.symm | exact hj.choose_spec.symm | rfl

private noncomputable def localEquilRemEquiv {V : Type*}
    (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j) :
    Fin 3 ⊕ {v : V // (∀ i : Fin 4, v ≠ inner i) ∧ (∀ j : Fin 3, v ≠ outer j)} ≃
      {v : V // ∀ i : Fin 4, v ≠ inner i} where
  toFun | .inl j => ⟨outer j, fun i heq ↦ hdisj i j heq.symm⟩ | .inr x => ⟨x.1, x.2.1⟩
  invFun v := by
    classical
    exact if hj : ∃ j : Fin 3, v.1 = outer j then .inl hj.choose
      else .inr ⟨v.1, v.2, fun j heq ↦ hj ⟨j, heq⟩⟩
  left_inv x := by
    classical
    rcases x with j | x
    · have hj : ∃ k : Fin 3, outer j = outer k := ⟨j, rfl⟩
      dsimp only; rw [dite_eq_left_of hj]
      exact congrArg Sum.inl (outer.injective hj.choose_spec.symm)
    · dsimp only; rw [dite_eq_right_of fun ⟨j, hj⟩ ↦ x.2.2 j hj]
  right_inv v := by
    classical
    dsimp only; split_ifs with hj
    · exact Subtype.ext hj.choose_spec.symm
    · rfl

/-- Local-configuration isomorphism form of Lemma `\label{equillemma}` for an arbitrary finite
weighted graph `w` on `V` containing an embedded unit-weight triangle with midpoint (`inner`)
attached by unit-weight matching edges to three outer vertices (`outer`). -/
theorem equilateral_spider_lemma_local {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    (h3 : (3 : R) ≠ 0) (w : WeightedGraph.EdgeWeight V R)
    (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j)
    (hKK : ∀ i j : Fin 4, w.weight (inner i) (inner j) = if i = j then 0 else 1)
    (hKext : ∀ (i : Fin 4) (v : V), (∀ k : Fin 4, v ≠ inner k) →
      w.weight (inner i) v = if ∃ j : Fin 3, i = j.castSucc ∧ v = outer j then 1 else 0) :
    w.matchingGenFun =
      3 * (equilateralSpiderLocalReplace w inner outer).matchingGenFun := by
  classical
  let eFull := localEquilFullEquiv inner outer hdisj
  let eRem := localEquilRemEquiv inner outer hdisj
  let w0 := w.comap eFull
  have hKN0 : ∀ (i : Fin 4) (j : Fin 3),
      w0.weight (.inl i) (.inr (.inl j)) = if i = j.castSucc then 1 else 0 := fun i j ↦ by
    change w.weight (inner i) (outer j) = if i = j.castSucc then 1 else 0
    rw [hKext i (outer j) (fun k heq ↦ hdisj k j heq.symm)]
    by_cases hij : i = j.castSucc
    · simp [hij]
    · exact (ite_eq_right fun ⟨k, h1, hk⟩ ↦
        hij (h1.trans (congrArg Fin.castSucc (outer.injective hk.symm)))).trans
        (ite_eq_right hij).symm
  have hKW0 : ∀ (i : Fin 4)
      (x : {v : V // (∀ k : Fin 4, v ≠ inner k) ∧ (∀ j : Fin 3, v ≠ outer j)}),
      w0.weight (.inl i) (.inr (.inr x)) = 0 := fun i x ↦ by
    change w.weight (inner i) x.1 = 0; rw [hKext i x.1 x.2.1]
    exact ite_eq_right fun ⟨j, _, hj⟩ ↦ x.2.2 j hj
  have hrep : (equilateralSpiderLocalReplace w inner outer).comap eRem =
      WeightedGraph.EdgeWeight.triangleSpiderReplace w0 := by
    ext u v; rcases u with i | x <;> rcases v with j | y
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inl_inl]
      by_cases hij : i = j
      · subst hij
        rw [equilateralSpiderLocalReplace_weight_not_outer _ _ _ (fun ⟨hne, _⟩ ↦ hne rfl),
          ite_eq_left rfl, add_zero]
        rfl
      · rw [equilateralSpiderLocalReplace_weight_outer _ _ _
            (eRem.injective.ne (fun h ↦ hij (Sum.inl.inj h))) rfl rfl, ite_eq_right hij]
        rfl
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inl_inr,
        equilateralSpiderLocalReplace_weight_not_outer _ _ _ (fun ⟨_, _, k, hk⟩ ↦ y.2.2 k hk)]
      rfl
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inr_inl,
        equilateralSpiderLocalReplace_weight_not_outer _ _ _
          (fun ⟨_, ⟨k, hk⟩, _⟩ ↦ x.2.2 k hk)]
      rfl
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inr_inr,
        equilateralSpiderLocalReplace_weight_not_outer _ _ _
          (fun ⟨_, ⟨k, hk⟩, _⟩ ↦ x.2.2 k hk)]
      rfl
  have hw_eq : w.matchingGenFun = w0.matchingGenFun := by
    simpa only [Equiv.symm_symm] using
      (WeightedGraph.EdgeWeight.matchingGenFun_congr eFull.symm w).symm
  have hrep_eq : (equilateralSpiderLocalReplace w inner outer).matchingGenFun =
      (WeightedGraph.EdgeWeight.triangleSpiderReplace w0).matchingGenFun := by
    rw [← hrep]; simpa only [Equiv.symm_symm] using
      (WeightedGraph.EdgeWeight.matchingGenFun_congr eRem.symm
        (equilateralSpiderLocalReplace w inner outer)).symm
  rw [hw_eq, hrep_eq]; exact equilateral_spider_lemma h3 w0 hKK hKN0 hKW0

/-- Inverse-factor local-configuration form of Lemma `\label{equillemma}`. -/
theorem equilateral_spider_lemma_local_inv {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    (h3 : (3 : R) ≠ 0) (w : WeightedGraph.EdgeWeight V R)
    (inner : Fin 4 ↪ V) (outer : Fin 3 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j)
    (hKK : ∀ i j : Fin 4, w.weight (inner i) (inner j) = if i = j then 0 else 1)
    (hKext : ∀ (i : Fin 4) (v : V), (∀ k : Fin 4, v ≠ inner k) →
      w.weight (inner i) v = if ∃ j : Fin 3, i = j.castSucc ∧ v = outer j then 1 else 0) :
    (equilateralSpiderLocalReplace w inner outer).matchingGenFun =
      (1 / 3 : R) * w.matchingGenFun := by
  rw [equilateral_spider_lemma_local h3 w inner outer hdisj hKK hKext,
    ← mul_assoc, one_div_mul_cancel h3, one_mul]

end EquilateralSpider

/-! ### 2. Remark (lines 297–299): Deducing Lemma `\label{equillemma}` from Tetrahedral Spider -/

section RemarkTetraToEquil

private lemma matchingGenFun_empty_eq_one {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] [IsEmpty V] (w : WeightedGraph.EdgeWeight V R) :
    w.matchingGenFun = 1 := by
  let d : TauCeti.PerfectMatching V :=
    TauCeti.PerfectMatching.ofInvolutive (f := fun x : V ↦ isEmptyElim x)
      (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
  have hunique : Unique (TauCeti.PerfectMatching V) :=
    ⟨⟨d⟩, fun μ ↦ Subtype.ext (Equiv.ext fun x ↦ isEmptyElim x)⟩
  have hemptyV : IsEmpty (Sym2 V) := ⟨fun e ↦ e.ind isEmptyElim⟩
  rw [WeightedGraph.EdgeWeight.matchingGenFun_def, @Fintype.sum_unique _ _ _ _ hunique,
    WeightedGraph.EdgeWeight.matchingWeight_def,
    Finset.eq_empty_of_isEmpty (@default _ hunique.toInhabited).edgeFinset, Finset.prod_empty]

private def pendantLeafEquiv (V : Type*) : Unit ⊕ (Unit ⊕ V) ≃ (V ⊕ Unit) ⊕ Unit where
  toFun | .inl () => .inr () | .inr (.inl ()) => .inl (.inr ()) | .inr (.inr v) => .inl (.inl v)
  invFun | .inl (.inl v) => .inr (.inr v) | .inl (.inr ()) => .inr (.inl ()) | .inr () => .inl ()
  left_inv x := by rcases x with ⟨⟩ | (⟨⟩ | v) <;> rfl
  right_inv x := by rcases x with (v | ⟨⟩) | ⟨⟩ <;> rfl

private def pendantRemEquiv (V : Type*) : {b : Unit ⊕ V // b ≠ .inl ()} ≃ V where
  toFun | ⟨.inl (), h⟩ => False.elim (h rfl) | ⟨.inr v, _⟩ => v
  invFun v := ⟨.inr v, Sum.inr_ne_inl⟩
  left_inv x := by
    rcases x with ⟨⟨⟩ | v, h⟩
    · exact False.elim (h rfl)
    · rfl
  right_inv _ := rfl

private lemma matchingGenFun_pendant_of_cutBridge {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (w : WeightedGraph.EdgeWeight ((V ⊕ Unit) ⊕ Unit) R)
    (h1 : w.weight (.inl (.inr ())) (.inr ()) = 1)
    (h0 : ∀ v : V, w.weight (.inl (.inl v)) (.inr ()) = 0) :
    w.matchingGenFun = w.restrictInl.restrictInl.matchingGenFun := by
  classical
  let w' := w.comap (pendantLeafEquiv V)
  have hw : w.matchingGenFun = w'.matchingGenFun := by
    simpa only [Equiv.symm_symm] using
      (WeightedGraph.EdgeWeight.matchingGenFun_congr (pendantLeafEquiv V).symm w).symm
  have hcross : ∀ (a : Unit) (b : Unit ⊕ V),
      (a ≠ () ∨ b ≠ .inl ()) → w'.weight (.inl a) (.inr b) = 0 := by
    rintro ⟨⟩ (⟨⟩ | v) hne; · simp at hne
    · rw [WeightedGraph.EdgeWeight.comap_weight]; change w.weight (.inr ()) (.inl (.inl v)) = 0
      rw [w.weight_symm]; exact h0 v
  have hcb := WeightedGraph.EdgeWeight.matchingGenFun_cutBridge_of_odd
    w' () (.inl ()) hcross ⟨0, by simp⟩
  have hbridge : w'.weight (.inl ()) (.inr (.inl ())) = 1 := by
    rw [WeightedGraph.EdgeWeight.comap_weight]; change w.weight (.inr ()) (.inl (.inr ())) = 1
    rw [w.weight_symm]; exact h1
  have hempty : (w'.restrictInlSubtype {a : Unit // a ≠ ()}).matchingGenFun = 1 := by
    have : IsEmpty {a : Unit // a ≠ ()} := ⟨fun ⟨⟨⟩, ha⟩ ↦ ha rfl⟩
    exact matchingGenFun_empty_eq_one _
  have hrem : (w'.restrictInrSubtype {b : Unit ⊕ V // b ≠ .inl ()}).comap (pendantRemEquiv V).symm =
      w.restrictInl.restrictInl := by ext u v; rfl
  rw [hw, hcb, hbridge, hempty, one_mul, one_mul]
  have hc := WeightedGraph.EdgeWeight.matchingGenFun_congr (pendantRemEquiv V)
    (w'.restrictInrSubtype {b : Unit ⊕ V // b ≠ .inl ()})
  rw [hrem] at hc; exact hc.symm

private def fin4ToTriOpt (i : Fin 4) : Option (Fin 3) :=
  if h : i.val < 3 then some ⟨i.val, h⟩ else none

@[simp] private lemma fin4ToTriOpt_castSucc (j : Fin 3) :
    fin4ToTriOpt j.castSucc = some j := by simp [fin4ToTriOpt, j.isLt]

@[simp] private lemma fin4ToTriOpt_three : fin4ToTriOpt 3 = none := by simp [fin4ToTriOpt]

private def augTetraLeftEquiv (W : Type*) :
    ((Fin 4 ⊕ Fin 3 ⊕ W) ⊕ Unit) ⊕ Unit ≃ Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit) where
  toFun
    | .inl (.inl (.inl i)) => .inl i | .inl (.inl (.inr (.inl j))) => .inr (.inl j.castSucc)
    | .inl (.inl (.inr (.inr x))) => .inr (.inr (.inl x))
    | .inl (.inr ()) => .inr (.inl 3) | .inr () => .inr (.inr (.inr ()))
  invFun
    | .inl i => .inl (.inl (.inl i))
    | .inr (.inl i) => match fin4ToTriOpt i with
        | some j => .inl (.inl (.inr (.inl j))) | none => .inl (.inr ())
    | .inr (.inr (.inl x)) => .inl (.inl (.inr (.inr x))) | .inr (.inr (.inr ())) => .inr ()
  left_inv x := by rcases x with ((i | (j | x)) | ⟨⟩) | ⟨⟩ <;> simp
  right_inv x := by
    rcases x with i | (i | (x | ⟨⟩)) <;> first | rfl |
      (dsimp only; unfold fin4ToTriOpt; split_ifs with h; · rfl
       · have h3 : i = 3 := Fin.ext (by omega); subst h3; rfl)

private def augTetraRightEquiv (W : Type*) :
    ((Fin 3 ⊕ W) ⊕ Unit) ⊕ Unit ≃ Fin 4 ⊕ (W ⊕ Unit) where
  toFun
    | .inl (.inl (.inl j)) => .inl j.castSucc | .inl (.inl (.inr x)) => .inr (.inl x)
    | .inl (.inr ()) => .inl 3 | .inr () => .inr (.inr ())
  invFun
    | .inl i => match fin4ToTriOpt i with | some j => .inl (.inl (.inl j)) | none => .inl (.inr ())
    | .inr (.inl x) => .inl (.inl (.inr x)) | .inr (.inr ()) => .inr ()
  left_inv x := by rcases x with ((j | x) | ⟨⟩) | ⟨⟩ <;> simp
  right_inv x := by
    rcases x with i | (x | ⟨⟩) <;> first | rfl |
      (dsimp only; unfold fin4ToTriOpt; split_ifs with h; · rfl
       · have h3 : i = 3 := Fin.ext (by omega); subst h3; rfl)

/-- Restriction of a tetrahedral spider weight on `Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit)` to
`Fin 4 ⊕ Fin 3 ⊕ W` obtained by deleting the fourth outer vertex and its pendant leaf. -/
@[expose] def restrictTetraPendant {W R : Type*} [CommSemiring R]
    (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit)) R) :
    WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R where
  weight
    | .inl i, .inl j => w.weight (.inl i) (.inl j)
    | .inl i, .inr (.inl j) => w.weight (.inl i) (.inr (.inl j.castSucc))
    | .inr (.inl j), .inl i => w.weight (.inr (.inl j.castSucc)) (.inl i)
    | .inl i, .inr (.inr x) => w.weight (.inl i) (.inr (.inr (.inl x)))
    | .inr (.inr x), .inl i => w.weight (.inr (.inr (.inl x))) (.inl i)
    | .inr (.inl i), .inr (.inl j) => w.weight (.inr (.inl i.castSucc)) (.inr (.inl j.castSucc))
    | .inr (.inl i), .inr (.inr x) => w.weight (.inr (.inl i.castSucc)) (.inr (.inr (.inl x)))
    | .inr (.inr x), .inr (.inl i) => w.weight (.inr (.inr (.inl x))) (.inr (.inl i.castSucc))
    | .inr (.inr x), .inr (.inr y) => w.weight (.inr (.inr (.inl x))) (.inr (.inr (.inl y)))
  symm u v := by
    rcases u with i | (i | x) <;> rcases v with j | (j | y) <;> exact w.weight_symm _ _
  diag u := by rcases u with i | (i | x) <;> exact w.diag _

/-- Remark 2 (lines 297–299) starting directly from a tetrahedral spider configuration whose
fourth outer vertex `.inr (.inl 3)` has a pendant leaf `.inr (.inr (.inr ()))` of weight `1`
with no other neighbors: both `w` and its tetrahedral spider replacement reduce by the forced
pendant edge to `restrictTetraPendant w` and `triangleSpiderReplace (restrictTetraPendant w)`. -/
theorem equilateral_spider_of_tetrahedral_pendant {W R : Type*} [Field R] [Fintype W]
    [DecidableEq W] (h3 : (3 : R) ≠ 0)
    (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit)) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = if i = j then 0 else 1)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W ⊕ Unit), w.weight (.inl i) (.inr (.inr x)) = 0)
    (hLeaf : w.weight (.inr (.inl 3)) (.inr (.inr (.inr ()))) = 1)
    (hLeafOther : ∀ j : Fin 3, w.weight (.inr (.inl j.castSucc)) (.inr (.inr (.inr ()))) = 0)
    (hLeafIsol : ∀ x : W, w.weight (.inr (.inr (.inl x))) (.inr (.inr (.inr ()))) = 0) :
    (WeightedGraph.EdgeWeight.triangleSpiderReplace (restrictTetraPendant w)).matchingGenFun =
      (1 / 3 : R) * (restrictTetraPendant w).matchingGenFun := by
  have hsum3 : (1 : R) * 1 + 1 * 1 + 1 * 1 = 3 := by ring
  have hSpider := WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six
    (1 : R) 1 1 1 1 1 (hsum3.symm ▸ h3) w
    (fun i j ↦ by rw [WeightedGraph.EdgeWeight.tetraWeight_const]; exact hKK i j)
    hKN hKW
  dsimp only at hSpider; rw [hsum3] at hSpider
  have hL : w.matchingGenFun = (restrictTetraPendant w).matchingGenFun := by
    have hp := matchingGenFun_pendant_of_cutBridge (w.comap (augTetraLeftEquiv W))
      (by simpa [augTetraLeftEquiv] using hLeaf) fun v ↦ by
        rcases v with i | (j | x)
        · simpa [augTetraLeftEquiv] using hKW i (.inr ())
        · simpa [augTetraLeftEquiv] using hLeafOther j
        · simpa [augTetraLeftEquiv] using hLeafIsol x
    have hcomap : (w.comap (augTetraLeftEquiv W)).restrictInl.restrictInl =
        restrictTetraPendant w := by
      ext u v; rcases u with i | (i | x) <;> rcases v with j | (j | y) <;> rfl
    rw [hcomap] at hp
    have hc := WeightedGraph.EdgeWeight.matchingGenFun_congr (augTetraLeftEquiv W).symm w
    simp only [Equiv.symm_symm] at hc; exact hc.symm.trans hp
  let wRep := WeightedGraph.EdgeWeight.tetraSpiderReplace
    (WeightedGraph.EdgeWeight.tetraWeight (1 : R) 1 1 1 1 1) 3 w
  have hR : wRep.matchingGenFun =
      (WeightedGraph.EdgeWeight.triangleSpiderReplace (restrictTetraPendant w)).matchingGenFun :=
    by
    have hp := matchingGenFun_pendant_of_cutBridge (wRep.comap (augTetraRightEquiv W))
      (by simpa [wRep, augTetraRightEquiv] using hLeaf) fun v ↦ by
        rcases v with j | x
        · simpa [wRep, augTetraRightEquiv] using hLeafOther j
        · simpa [wRep, augTetraRightEquiv] using hLeafIsol x
    have hcomap : (wRep.comap (augTetraRightEquiv W)).restrictInl.restrictInl =
        WeightedGraph.EdgeWeight.triangleSpiderReplace (restrictTetraPendant w) := by
      ext u v; rcases u with i | x <;> rcases v with j | y <;> try rfl
      dsimp only [WeightedGraph.EdgeWeight.restrictInl_weight,
        WeightedGraph.EdgeWeight.comap_weight, Equiv.coe_fn_mk, augTetraRightEquiv, wRep]
      rw [WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inl_inl,
        WeightedGraph.EdgeWeight.tetraWeight_const,
        WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inl_inl]
      have hopp := WeightedGraph.EdgeWeight.oppFin4_fst_eq_snd_iff i.castSucc j.castSucc
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left (hopp.mpr rfl), ite_eq_left rfl, zero_div]; rfl
      · rw [ite_eq_right (mt (Fin.castSucc_inj.mp ∘ hopp.mp) hij), ite_eq_right hij]; rfl
    rw [hcomap] at hp
    have hc := WeightedGraph.EdgeWeight.matchingGenFun_congr (augTetraRightEquiv W).symm wRep
    simp only [Equiv.symm_symm] at hc; exact hc.symm.trans hp
  rw [hL, hR] at hSpider
  rw [hSpider, ← mul_assoc, one_div_mul_cancel h3, one_mul]

private def augTetraWeight {W R : Type*} [CommSemiring R]
    (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R) :
    WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ (W ⊕ Unit)) R where
  weight
    | .inl i, .inl j => if i = j then 0 else 1
    | .inl i, .inr (.inl j) => if i = j then 1 else 0
    | .inr (.inl j), .inl i => if i = j then 1 else 0
    | .inr (.inl i), .inr (.inl j) =>
        match fin4ToTriOpt i, fin4ToTriOpt j with
        | some a, some b => w.weight (.inr (.inl a)) (.inr (.inl b)) | _, _ => 0
    | .inr (.inl i), .inr (.inr (.inl x)) =>
        match fin4ToTriOpt i with
        | some j => w.weight (.inr (.inl j)) (.inr (.inr x)) | none => 0
    | .inr (.inr (.inl x)), .inr (.inl i) =>
        match fin4ToTriOpt i with
        | some j => w.weight (.inr (.inr x)) (.inr (.inl j)) | none => 0
    | .inr (.inl i), .inr (.inr (.inr ())) => if i.val = 3 then 1 else 0
    | .inr (.inr (.inr ())), .inr (.inl i) => if i.val = 3 then 1 else 0
    | .inr (.inr (.inl x)), .inr (.inr (.inl y)) => w.weight (.inr (.inr x)) (.inr (.inr y))
    | _, _ => 0
  symm u v := by
    rcases u with i | (i | (x | ⟨⟩)) <;> rcases v with j | (j | (y | ⟨⟩)) <;>
      first | rfl | exact w.weight_symm _ _ | (dsimp only; simp_rw [eq_comm]; done) |
        (dsimp only; cases fin4ToTriOpt i <;> cases fin4ToTriOpt j <;>
          first | rfl | exact w.weight_symm _ _) |
        (dsimp only; first
          | (cases fin4ToTriOpt i <;> first | rfl | exact w.weight_symm _ _)
          | (cases fin4ToTriOpt j <;> first | rfl | exact w.weight_symm _ _))
  diag u := by
    rcases u with i | (i | (x | ⟨⟩))
    · simp
    · dsimp only; cases fin4ToTriOpt i with | none => rfl | some a => exact w.diag (.inr (.inl a))
    · exact w.diag (.inr (.inr x))
    · rfl

/-- Proof of Lemma `\label{equillemma}` from `tetrahedralSpider_matchingGenFun_six` by augmenting
a fourth outer vertex with a unit-weight pendant leaf (Remark 2, lines 297–299). -/
theorem equilateral_spider_of_tetrahedral_spider {W R : Type*} [Field R] [Fintype W]
    [DecidableEq W] (h3 : (3 : R) ≠ 0) (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 3 ⊕ W) R)
    (hKK : ∀ i j : Fin 4, w.weight (.inl i) (.inl j) = if i = j then 0 else 1)
    (hKN : ∀ (i : Fin 4) (j : Fin 3),
      w.weight (.inl i) (.inr (.inl j)) = if i = j.castSucc then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    (WeightedGraph.EdgeWeight.triangleSpiderReplace w).matchingGenFun =
      (1 / 3 : R) * w.matchingGenFun := by
  let wAug := augTetraWeight w
  have hres : restrictTetraPendant wAug = w := by
    ext u v
    rcases u with i | (i | x) <;> rcases v with j | (j | y)
    · exact (hKK i j).symm
    · change (if i = j.castSucc then (1 : R) else 0) = w.weight (.inl i) (.inr (.inl j))
      exact (hKN i j).symm
    · exact (hKW i y).symm
    · change (if j = i.castSucc then (1 : R) else 0) = w.weight (.inr (.inl i)) (.inl j)
      rw [w.weight_symm]; exact (hKN j i).symm
    · dsimp only [restrictTetraPendant, wAug, augTetraWeight]
      rw [fin4ToTriOpt_castSucc, fin4ToTriOpt_castSucc]
    · dsimp only [restrictTetraPendant, wAug, augTetraWeight]; rw [fin4ToTriOpt_castSucc]
    · rw [w.weight_symm]; exact (hKW j x).symm
    · dsimp only [restrictTetraPendant, wAug, augTetraWeight]; rw [fin4ToTriOpt_castSucc]
    · rfl
  have h := equilateral_spider_of_tetrahedral_pendant h3 wAug
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i x ↦ by rcases x with x | ⟨⟩ <;> rfl)
    rfl (fun j ↦ ite_eq_right (Nat.ne_of_lt j.isLt)) (fun _ ↦ rfl)
  rwa [hres] at h

end RemarkTetraToEquil

/-! ### 3. Tetracellular Structure and Theorem `\label{equilthree}` -/

section TetracellularEquilateral

/-- The cell-indexing map `triCell n : EquilateralIntVertex n → Finset (EquilateralVertex n)` is
injective because `triMid n c = Sum.inr c` is the unique interior vertex in `triCell n c`. -/
theorem triCell_injective (n : ℕ) : Function.Injective (triCell n) := by
  intro c₁ c₂ h
  have hm := (mem_triCell n c₂ _).mp (h ▸ (mem_triCell n c₁ _).mpr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hm with h1 | h1 | h1 | h1
  · obtain ⟨p, hp, _⟩ := triTop_eq_inl n c₂; exact absurd (hp ▸ h1) Sum.inr_ne_inl
  · obtain ⟨p, hp, _⟩ := triLeft_eq_inl n c₂; exact absurd (hp ▸ h1) Sum.inr_ne_inl
  · obtain ⟨p, hp, _⟩ := triRight_eq_inl n c₂; exact absurd (hp ▸ h1) Sum.inr_ne_inl
  · exact Sum.inr.inj h1

/-- The number of $K_4$ cells `triCell n c` in $E_n$ is `n * (n - 1) / 2`. -/
theorem card_triCell_image (n : ℕ) :
    #(Finset.univ.image (triCell n)) = n * (n - 1) / 2 := by
  rw [Finset.card_image_of_injective Finset.univ (triCell_injective n), Finset.card_univ,
    card_equilateralIntVertex]

/-- The equilateral triangle graph with midpoints $E_n$ admits a tetracellular decomposition into
its `n * (n - 1) / 2` cells `triCell n c`. -/
theorem equilateralTriangleGraph_isTetracellular (n : ℕ) :
    (equilateralTriangleGraph n).IsTetracellularDecomposition
      (Finset.univ.image (triCell n)) := by
  rw [SimpleGraph.isTetracellularDecomposition_def]
  refine ⟨fun T hT u hu v hv huv ↦ ?_, fun T hT ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    exact (equilateralTriangleGraph_adj n u v).mpr ⟨huv, c, hu, hv⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT; exact card_triCell n c
  · obtain ⟨c, hc, hc_uniq⟩ := equilateralTriangleGraph_cell_unique huv
    refine ⟨triCell n c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c), hc.1, hc.2⟩, ?_⟩
    rintro T ⟨hT, huT, hvT⟩; obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hT
    rw [hc_uniq c' ⟨huT, hvT⟩]

private lemma choose_two_even (m : ℕ) :
    (2 * m) * (2 * m - 1) / 2 = m * (2 * m - 1) := by
  rcases m with _ | k; · simp
  · rw [show (2 * (k + 1)) * (2 * (k + 1) - 1) = 2 * ((k + 1) * (2 * k + 1)) by
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring,
      Nat.mul_div_cancel_left _ (by decide), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

private lemma choose_two_succ_even (m : ℕ) :
    (2 * m) * (2 * m + 1) / 2 = m * (2 * m + 1) := by
  rw [show (2 * m) * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
    Nat.mul_div_cancel_left _ (by decide)]

private lemma choose_two_odd (m : ℕ) :
    (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
  rw [show 2 * m + 1 - 1 = 2 * m by omega,
    show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
    Nat.mul_div_cancel_left _ (by decide)]

private lemma choose_two_succ_odd (m : ℕ) :
    (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
  rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
    Nat.mul_div_cancel_left _ (by decide)]

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, choose_two_even]; rcases m with _ | k; · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  · rw [choose_two_odd, show 2 * m + 1 - 1 = 2 * m by omega]; ring

private lemma card_equilateralVertex_sub_two_mul_cells (n : ℕ) :
    Fintype.card (EquilateralVertex n) - 2 * #(Finset.univ.image (triCell n)) = n := by
  rw [card_equilateralVertex, card_triCell_image, two_mul_choose_two_eq]
  rcases n with _ | k; · simp
  · have h1 : (k + 1) * (k + 1 - 1) = (k + 1) * k := rfl
    have h2 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

/-- **Theorem `\label{equilthree}`** (Problem 31): for all `n : ℕ`, `3 ^ (n / 2)` divides the
number of perfect matchings of the equilateral triangle graph with midpoints $E_n$. -/
theorem equilateralTriangleGraph_pow_three_dvd (n : ℕ) :
    3 ^ (n / 2) ∣ (equilateralTriangleGraph n).perfectMatchingCount := by
  have hle : 2 * #(Finset.univ.image (triCell n)) ≤ Fintype.card (EquilateralVertex n) := by
    rw [card_equilateralVertex, card_triCell_image, two_mul_choose_two_eq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hdvd := SimpleGraph.pow_three_dvd_perfectMatchingCount_of_tetracellular
    (equilateralTriangleGraph n) (Finset.univ.image (triCell n))
    (equilateralTriangleGraph_isTetracellular n) hle
  rwa [card_equilateralVertex_sub_two_mul_cells] at hdvd

/-- When `n` is odd, $E_n$ has `n ^ 2` (odd) vertices, so
`(equilateralTriangleGraph n).perfectMatchingCount = 0`. -/
theorem equilateralTriangleGraph_perfectMatchingCount_of_odd {n : ℕ} (hn : Odd n) :
    (equilateralTriangleGraph n).perfectMatchingCount = 0 := by
  rw [SimpleGraph.perfectMatchingCount_of_odd _ (card_equilateralVertex n ▸ hn.mul hn)]

end TetracellularEquilateral

/-! ### 4. Direct Section 3 Construction `E_n → E_n' → E_n'' → E_n'''` -/

section DirectSpiderConstruction

/-- The three exterior corners `(i, j)`, `(i, j + 1)`, `(i + 1, j + 1)` of triangular cell
`c = (i, j)` in `EquilateralExtVertex n`. -/
def triExtCorner (n : ℕ) (c : EquilateralIntVertex n) : Fin 3 → EquilateralExtVertex n
  | 0 => ⟨(⟨c.1.1.1, by have h := c.2; have hlt := c.1.2.isLt; omega⟩,
      ⟨c.1.2.1, by have hlt := c.1.2.isLt; omega⟩), Fin.mk_le_mk.mpr c.2⟩
  | 1 => ⟨(⟨c.1.1.1, by have h := c.2; have hlt := c.1.2.isLt; omega⟩,
      ⟨c.1.2.1 + 1, by have hlt := c.1.2.isLt; omega⟩),
      Fin.mk_le_mk.mpr (by have h := c.2; omega)⟩
  | 2 => ⟨(⟨c.1.1.1 + 1, by have h := c.2; have hlt := c.1.2.isLt; omega⟩,
      ⟨c.1.2.1 + 1, by have hlt := c.1.2.isLt; omega⟩),
      Fin.mk_le_mk.mpr (by have h := c.2; omega)⟩

private def triCellVert (n : ℕ) (c : EquilateralIntVertex n) : Fin 4 → EquilateralVertex n
  | 0 => triTop n c | 1 => triLeft n c | 2 => triRight n c | 3 => triMid n c

private lemma sum_inl_triExtCorner (n : ℕ) (c : EquilateralIntVertex n) (j : Fin 3) :
    Sum.inl (triExtCorner n c j) = triCellVert n c j.castSucc := by
  fin_cases j <;> dsimp only [triCellVert]
  · obtain ⟨p, hp, h1, h2⟩ := triTop_eq_inl n c
    rw [hp]; exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
  · obtain ⟨p, hp, h1, h2⟩ := triLeft_eq_inl n c
    rw [hp]; exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
  · obtain ⟨p, hp, h1, h2⟩ := triRight_eq_inl n c
    rw [hp]; exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))

private lemma triCellVert_injective (n : ℕ) (c : EquilateralIntVertex n) :
    Function.Injective (triCellVert n c) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij (triTop_ne_triLeft n c) | exact absurd hij (triTop_ne_triRight n c)
    | exact absurd hij (triTop_ne_triMid n c) | exact absurd hij (triTop_ne_triLeft n c).symm
    | exact absurd hij (triLeft_ne_triRight n c) | exact absurd hij (triLeft_ne_triMid n c)
    | exact absurd hij (triTop_ne_triRight n c).symm
    | exact absurd hij (triLeft_ne_triRight n c).symm
    | exact absurd hij (triRight_ne_triMid n c) | exact absurd hij (triTop_ne_triMid n c).symm
    | exact absurd hij (triLeft_ne_triMid n c).symm
    | exact absurd hij (triRight_ne_triMid n c).symm

private lemma triCellVert_mem (n : ℕ) (c : EquilateralIntVertex n) (i : Fin 4) :
    triCellVert n c i ∈ triCell n c := by
  rw [mem_triCell]; fin_cases i <;> simp [triCellVert]

private lemma exists_unique_triCellVert {n : ℕ} {c : EquilateralIntVertex n}
    {v : EquilateralVertex n} (hv : v ∈ triCell n c) :
    ∃! i : Fin 4, triCellVert n c i = v := by
  rcases (mem_triCell n c v).mp hv with rfl | rfl | rfl | rfl <;> first
    | exact ⟨0, rfl, fun j hj ↦ triCellVert_injective n c hj⟩
    | exact ⟨1, rfl, fun j hj ↦ triCellVert_injective n c hj⟩
    | exact ⟨2, rfl, fun j hj ↦ triCellVert_injective n c hj⟩
    | exact ⟨3, rfl, fun j hj ↦ triCellVert_injective n c hj⟩

/-- Vertex type of the Section 3 split graph $E_n'$ obtained by splitting around exterior vertices
of $E_n$: `EquilateralIntVertex n × Fin 4` (cell copies `(c, i)`), `EquilateralIntVertex n × Fin 3`
(subdivision vertices `s_{c, j}`), and `EquilateralExtVertex n` (green center vertices `g_v`). -/
abbrev EquilSplitVertex (n : ℕ) : Type :=
  (EquilateralIntVertex n × Fin 4) ⊕ (EquilateralIntVertex n × Fin 3) ⊕ EquilateralExtVertex n

/-- The Section 3 split graph $E_n'$ obtained from `equilateralTriangleGraph n` by vertex
splitting at each exterior vertex. -/
@[expose] def equilSplitGraph (n : ℕ) : SimpleGraph (EquilSplitVertex n) where
  Adj u v := match u, v with
    | .inl (c₁, i₁), .inl (c₂, i₂) => c₁ = c₂ ∧ i₁ ≠ i₂
    | .inl (c₁, i), .inr (.inl (c₂, j)) => c₁ = c₂ ∧ i = j.castSucc
    | .inr (.inl (c₂, j)), .inl (c₁, i) => c₁ = c₂ ∧ i = j.castSucc
    | .inr (.inl (c, j)), .inr (.inr v) => triExtCorner n c j = v
    | .inr (.inr v), .inr (.inl (c, j)) => triExtCorner n c j = v
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨c₁, i₁⟩ | (⟨c₁, j₁⟩ | v₁) <;>
      rcases y with ⟨c₂, i₂⟩ | (⟨c₂, j₂⟩ | v₂) <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨c, i⟩ | (⟨c, j⟩ | v) <;> first | exact h.2 rfl | exact h⟩

/-- Vertex type of $E_n''$ and $E_n'''$: triangle-replacement vertices
`EquilateralIntVertex n × Fin 3` and green center vertices `EquilateralExtVertex n`. -/
abbrev EquilReducedVertex (n : ℕ) : Type :=
  (EquilateralIntVertex n × Fin 3) ⊕ EquilateralExtVertex n

/-- The Section 3 reduced unweighted graph underlying $E_n'''$ (all weights `1`). -/
@[expose] def equilReducedGraph (n : ℕ) : SimpleGraph (EquilReducedVertex n) where
  Adj u v := match u, v with
    | .inl (c₁, j₁), .inl (c₂, j₂) => c₁ = c₂ ∧ j₁ ≠ j₂
    | .inl (c, j), .inr v => triExtCorner n c j = v
    | .inr v, .inl (c, j) => triExtCorner n c j = v
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨c₁, j₁⟩ | v₁ <;> rcases y with ⟨c₂, j₂⟩ | v₂ <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨c, j⟩ | v <;> first | exact h.2 rfl | exact h⟩

/-- Adjacency characterization for `equilReducedGraph`. -/
@[simp, grind =]
theorem equilReducedGraph_adj_inl_inl (n : ℕ) (p q : EquilateralIntVertex n × Fin 3) :
    (equilReducedGraph n).Adj (.inl p) (.inl q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- Adjacency characterization for `equilReducedGraph` between subdivision and green vertices. -/
@[simp, grind =]
theorem equilReducedGraph_adj_inl_inr (n : ℕ) (p : EquilateralIntVertex n × Fin 3)
    (v : EquilateralExtVertex n) :
    (equilReducedGraph n).Adj (.inl p) (.inr v) ↔ triExtCorner n p.1 p.2 = v := Iff.rfl

/-- Green vertices form an independent set in `equilReducedGraph`. -/
@[simp]
theorem not_equilReducedGraph_adj_inr_inr (n : ℕ) (u v : EquilateralExtVertex n) :
    ¬ (equilReducedGraph n).Adj (.inr u) (.inr v) := id

private abbrev EquilCellInc (n : ℕ) :=
  {p : ↥(Finset.univ.image (triCell n)) × EquilateralVertex n // p.2 ∈ p.1.1}

private noncomputable def mkEquilCellInc (n : ℕ) (c : EquilateralIntVertex n) (i : Fin 4) :
    EquilCellInc n :=
  ⟨(⟨triCell n c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩, triCellVert n c i),
    triCellVert_mem n c i⟩

private noncomputable def cellOfInc {n : ℕ} (q : EquilCellInc n) : EquilateralIntVertex n :=
  (Finset.mem_image.mp q.1.1.2).choose

private lemma cellOfInc_spec {n : ℕ} (q : EquilCellInc n) :
    triCell n (cellOfInc q) = q.1.1.1 :=
  (Finset.mem_image.mp q.1.1.2).choose_spec.2

private lemma mem_triCell_cellOfInc {n : ℕ} (q : EquilCellInc n) :
    q.1.2 ∈ triCell n (cellOfInc q) := by
  rw [cellOfInc_spec]; exact q.2

private noncomputable def equilCellIncEquiv (n : ℕ) :
    EquilateralIntVertex n × Fin 4 ≃ EquilCellInc n where
  toFun p := mkEquilCellInc n p.1 p.2
  invFun q := (cellOfInc q, (exists_unique_triCellVert (mem_triCell_cellOfInc q)).choose)
  left_inv p := by
    rcases p with ⟨c, i⟩; set q := mkEquilCellInc n c i
    have hceq : cellOfInc q = c := triCell_injective n (cellOfInc_spec q)
    have hspec := (exists_unique_triCellVert (mem_triCell_cellOfInc q)).choose_spec.1
    exact Prod.ext hceq (triCellVert_injective n (cellOfInc q)
      (hspec.trans (congrArg (fun x ↦ triCellVert n x i) hceq.symm)))
  right_inv q :=
    Subtype.ext (Prod.ext (Subtype.ext (cellOfInc_spec q))
      (exists_unique_triCellVert (mem_triCell_cellOfInc q)).choose_spec.1)

private noncomputable def splitCellFullEquiv (n : ℕ) :
    EquilSplitVertex n ⊕ (EquilateralIntVertex n ⊕ EquilateralIntVertex n) ≃
      EquilCellInc n ⊕ (EquilCellInc n ⊕ EquilateralVertex n) where
  toFun
    | .inl (.inl (c, i)) => .inl (equilCellIncEquiv n (c, i))
    | .inl (.inr (.inl (c, j))) => .inr (.inl (equilCellIncEquiv n (c, j.castSucc)))
    | .inl (.inr (.inr v)) => .inr (.inr (.inl v))
    | .inr (.inl c) => .inr (.inl (equilCellIncEquiv n (c, 3)))
    | .inr (.inr c) => .inr (.inr (.inr c))
  invFun
    | .inl q => .inl (.inl ((equilCellIncEquiv n).symm q))
    | .inr (.inl q) =>
        let p := (equilCellIncEquiv n).symm q
        if h : p.2.val < 3 then .inl (.inr (.inl (p.1, ⟨p.2.val, h⟩))) else .inr (.inl p.1)
    | .inr (.inr (.inl v)) => .inl (.inr (.inr v))
    | .inr (.inr (.inr c)) => .inr (.inr c)
  left_inv x := by
    rcases x with (⟨c, i⟩ | (⟨c, j⟩ | v)) | (c | c)
    · simp only [Equiv.symm_apply_apply]
    · simp only [Equiv.symm_apply_apply, Fin.val_castSucc, j.isLt, ↓reduceDIte]
    · rfl
    · simp only [Equiv.symm_apply_apply, show ¬ (3 : Fin 4).val < 3 by decide, ↓reduceDIte]
    · rfl
  right_inv y := by
    rcases y with q | (q | (v | c))
    · simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    · dsimp only; set p := (equilCellIncEquiv n).symm q; split_ifs with h
      · have hcast : (⟨p.2.val, h⟩ : Fin 3).castSucc = p.2 := Fin.ext rfl
        change Sum.inr (Sum.inl (equilCellIncEquiv n (p.1, (⟨p.2.val, h⟩ : Fin 3).castSucc))) =
          Sum.inr (Sum.inl q)
        rw [hcast]; exact congrArg (Sum.inr ∘ Sum.inl) ((equilCellIncEquiv n).apply_symm_apply q)
      · have h3 : p.2 = 3 := Fin.ext (by have := p.2.isLt; omega)
        change Sum.inr (Sum.inl (equilCellIncEquiv n (p.1, 3))) = Sum.inr (Sum.inl q)
        rw [← h3]; exact congrArg (Sum.inr ∘ Sum.inl) ((equilCellIncEquiv n).apply_symm_apply q)
    · rfl
    · rfl

@[simp] private lemma splitCellFullEquiv_inl_inl (n : ℕ) (c : EquilateralIntVertex n) (i : Fin 4) :
    splitCellFullEquiv n (.inl (.inl (c, i))) = .inl (equilCellIncEquiv n (c, i)) := rfl

@[simp] private lemma splitCellFullEquiv_inl_sub (n : ℕ) (c : EquilateralIntVertex n) (j : Fin 3) :
    splitCellFullEquiv n (.inl (.inr (.inl (c, j)))) =
      .inr (.inl (equilCellIncEquiv n (c, j.castSucc))) := rfl

@[simp] private lemma splitCellFullEquiv_inl_ext (n : ℕ) (v : EquilateralExtVertex n) :
    splitCellFullEquiv n (.inl (.inr (.inr v))) = .inr (.inr (.inl v)) := rfl

@[simp] private lemma splitCellFullEquiv_inr_inl (n : ℕ) (c : EquilateralIntVertex n) :
    splitCellFullEquiv n (.inr (.inl c)) = .inr (.inl (equilCellIncEquiv n (c, 3))) := rfl

@[simp] private lemma splitCellFullEquiv_inr_inr (n : ℕ) (c : EquilateralIntVertex n) :
    splitCellFullEquiv n (.inr (.inr c)) = .inr (.inr (.inr c)) := rfl

private lemma equilSplitGraph_adj_iff (n : ℕ) (u v : EquilSplitVertex n) :
    (equilSplitGraph n).Adj u v ↔ match u, v with
      | .inl (c₁, i₁), .inl (c₂, i₂) => c₁ = c₂ ∧ i₁ ≠ i₂
      | .inl (c₁, i), .inr (.inl (c₂, j)) => c₁ = c₂ ∧ i = j.castSucc
      | .inr (.inl (c₂, j)), .inl (c₁, i) => c₁ = c₂ ∧ i = j.castSucc
      | .inr (.inl (c, j)), .inr (.inr w) => triExtCorner n c j = w
      | .inr (.inr w), .inr (.inl (c, j)) => triExtCorner n c j = w
      | _, _ => False := Iff.rfl

private lemma wSplit_restrictInl (n : ℕ) :
    (((WeightedGraph.splitCellGraph (equilateralTriangleGraph n)
        (Finset.univ.image (triCell n))).toEdgeWeight ℕ).comap
      (splitCellFullEquiv n)).restrictInl = (equilSplitGraph n).toEdgeWeight ℕ := by
  classical
  ext x y
  rw [WeightedGraph.EdgeWeight.restrictInl_weight, WeightedGraph.EdgeWeight.comap_weight,
    SimpleGraph.toEdgeWeight_weight, SimpleGraph.toEdgeWeight_weight]
  refine ite_eq_ite_of_iff ?_ 1 0
  rw [equilSplitGraph_adj_iff]
  rcases x with ⟨c₁, i₁⟩ | (⟨c₁, j₁⟩ | v₁) <;>
    rcases y with ⟨c₂, i₂⟩ | (⟨c₂, j₂⟩ | v₂) <;> simp only [splitCellFullEquiv_inl_inl,
      splitCellFullEquiv_inl_sub, splitCellFullEquiv_inl_ext]
  · rw [WeightedGraph.splitCellGraph_adj_inl_inl]
    exact ⟨fun ⟨hc, hi⟩ ↦ by
        have hceq : c₁ = c₂ := triCell_injective n (congrArg Subtype.val hc)
        subst hceq; exact ⟨rfl, fun h ↦ hi (congrArg (triCellVert n c₁) h)⟩,
      fun ⟨hceq, hi⟩ ↦ by subst hceq; exact ⟨rfl, fun h ↦ hi (triCellVert_injective n c₁ h)⟩⟩
  · rw [WeightedGraph.splitCellGraph_adj_inl_sub, (equilCellIncEquiv n).injective.eq_iff,
      Prod.ext_iff]
  · simp
  · rw [WeightedGraph.splitCellGraph_adj_sub_inl, (equilCellIncEquiv n).injective.eq_iff,
      Prod.ext_iff, eq_comm, eq_comm (a := j₁.castSucc)]
  · simp
  · rw [WeightedGraph.splitCellGraph_adj_sub_center]
    change triCellVert n c₁ j₁.castSucc = Sum.inl v₂ ↔ triExtCorner n c₁ j₁ = v₂
    rw [← sum_inl_triExtCorner, Sum.inl.injEq]
  · simp
  · rw [WeightedGraph.splitCellGraph_adj_center_sub]
    change Sum.inl v₁ = triCellVert n c₂ j₂.castSucc ↔ triExtCorner n c₂ j₂ = v₁
    rw [← sum_inl_triExtCorner, Sum.inl.injEq, eq_comm]
  · simp

private lemma wSplit_inr_inr_weight_eq {n : ℕ} (c : EquilateralIntVertex n) :
    (((WeightedGraph.splitCellGraph (equilateralTriangleGraph n)
        (Finset.univ.image (triCell n))).toEdgeWeight ℕ).comap
      (splitCellFullEquiv n)).weight (.inr (.inr c)) (.inr (.inl c)) = 1 := by
  classical
  rw [WeightedGraph.EdgeWeight.comap_weight, SimpleGraph.toEdgeWeight_weight]
  refine ite_eq_left ?_
  rw [splitCellFullEquiv_inr_inr, splitCellFullEquiv_inr_inl,
    WeightedGraph.splitCellGraph_adj_center_sub]
  rfl

private lemma wSplit_inr_inr_weight_ne {n : ℕ} (c : EquilateralIntVertex n)
    {x : EquilSplitVertex n ⊕ (EquilateralIntVertex n ⊕ EquilateralIntVertex n)}
    (hx : x ≠ .inr (.inl c)) :
    (((WeightedGraph.splitCellGraph (equilateralTriangleGraph n)
        (Finset.univ.image (triCell n))).toEdgeWeight ℕ).comap
      (splitCellFullEquiv n)).weight (.inr (.inr c)) x = 0 := by
  classical
  rw [WeightedGraph.EdgeWeight.comap_weight, SimpleGraph.toEdgeWeight_weight]
  refine ite_eq_right ?_
  rw [splitCellFullEquiv_inr_inr]
  rcases x with (⟨c', i⟩ | (⟨c', j⟩ | v)) | (c' | c')
  · rw [splitCellFullEquiv_inl_inl]; exact WeightedGraph.not_splitCellGraph_adj_center_inl _ _ _ _
  · rw [splitCellFullEquiv_inl_sub, WeightedGraph.splitCellGraph_adj_center_sub]
    change ¬ (Sum.inr c = triCellVert n c' j.castSucc)
    rw [← sum_inl_triExtCorner]; exact Sum.inr_ne_inl
  · rw [splitCellFullEquiv_inl_ext]
    exact WeightedGraph.not_splitCellGraph_adj_center_center _ _ _ _
  · rw [splitCellFullEquiv_inr_inl, WeightedGraph.splitCellGraph_adj_center_sub]
    exact fun h ↦ hx (congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Sum.inr.inj h).symm)
  · rw [splitCellFullEquiv_inr_inr]
    exact WeightedGraph.not_splitCellGraph_adj_center_center _ _ _ _

private def midDiagMatch (I : Type*) : TauCeti.PerfectMatching (I ⊕ I) :=
  TauCeti.PerfectMatching.ofInvolutive
    (show Function.Involutive (Sum.swap : I ⊕ I → I ⊕ I) from fun x ↦ by cases x <;> rfl)
    (fun x ↦ by cases x <;> simp)

private lemma midDiagMatch_val {I : Type*} (x : I ⊕ I) : (midDiagMatch I).val x = x.swap := by
  dsimp [midDiagMatch]; rw [TauCeti.PerfectMatching.ofInvolutive_apply]

private lemma matchingGenFun_sum_forced_pairs {A I R : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [CommSemiring R]
    (w : WeightedGraph.EdgeWeight (A ⊕ (I ⊕ I)) R)
    (h1 : ∀ c : I, w.weight (.inr (.inr c)) (.inr (.inl c)) = 1)
    (h0 : ∀ (c : I) (x : A ⊕ (I ⊕ I)), x ≠ .inr (.inl c) → w.weight (.inr (.inr c)) x = 0) :
    w.matchingGenFun = w.restrictInl.matchingGenFun := by
  let P : TauCeti.PerfectMatching (A ⊕ (I ⊕ I)) → Prop :=
    fun μ ↦ ∀ c : I, μ.val (.inr (.inr c)) = .inr (.inl c)
  let join : TauCeti.PerfectMatching A → {μ : TauCeti.PerfectMatching (A ⊕ (I ⊕ I)) // P μ} :=
    fun μ₁ ↦ ⟨TauCeti.PerfectMatching.sum μ₁ (midDiagMatch I), fun c ↦ by
      rw [TauCeti.PerfectMatching.sum_val_inr, midDiagMatch_val]; rfl⟩
  have hbij : Function.Bijective join := by
    refine ⟨fun μ₁ μ₂ heq ↦ Subtype.ext (Equiv.ext fun x ↦
      @Sum.inl.inj A (I ⊕ I) (μ₁.val x) (μ₂.val x) ?_), ?_⟩
    · have h := DFunLike.congr_fun (congrArg Subtype.val (congrArg Subtype.val heq)) (.inl x)
      rwa [TauCeti.PerfectMatching.sum_val_inl, TauCeti.PerfectMatching.sum_val_inl] at h
    · rintro ⟨μ, hμ⟩
      have hB : ∀ b : I ⊕ I, (μ.val (.inr b)).isRight := by
        rintro (c | c)
        · rw [μ.apply_eq_of_apply_eq (hμ c)]; rfl
        · rw [hμ c]; rfl
      refine ⟨μ.restrictInl hB, Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))⟩
      rcases x with a | (c | c)
      · exact (TauCeti.PerfectMatching.sum_val_inl _ _ a).trans (μ.inl_restrictInl_val hB a)
      · rw [TauCeti.PerfectMatching.sum_val_inr, midDiagMatch_val, Sum.swap_inl]
        exact (μ.apply_eq_of_apply_eq (hμ c)).symm
      · rw [TauCeti.PerfectMatching.sum_val_inr, midDiagMatch_val, Sum.swap_inr]
        exact (hμ c).symm
  have hw_zero : ∑ μ : {μ // ¬ P μ}, w.matchingWeight μ.1 = 0 := by
    refine Fintype.sum_eq_zero _ fun ⟨μ, hnot⟩ ↦ ?_
    simp only [P, not_forall] at hnot; obtain ⟨c, hc⟩ := hnot
    exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inr (.inr c)))
      (by rw [WeightedGraph.EdgeWeight.evalSym2_mk, h0 c _ hc])
  have hw_join : ∀ μ₁ : TauCeti.PerfectMatching A,
      w.matchingWeight (join μ₁).1 = w.restrictInl.matchingWeight μ₁ := fun μ₁ ↦ by
    have hdisj : Disjoint (μ₁.edgeFinset.map Function.Embedding.inl.sym2Map)
        ((midDiagMatch I).edgeFinset.map Function.Embedding.inr.sym2Map) := by
      refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h₂
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ => simp at heq
    have hjoin_val : (join μ₁).1 = TauCeti.PerfectMatching.sum μ₁ (midDiagMatch I) := rfl
    rw [hjoin_val, WeightedGraph.EdgeWeight.matchingWeight_def,
      TauCeti.PerfectMatching.edgeFinset_sum, Finset.prod_union hdisj, Finset.prod_map,
      Finset.prod_map, WeightedGraph.EdgeWeight.matchingWeight_def]
    have hL : ∏ e ∈ μ₁.edgeFinset, w.evalSym2 (Function.Embedding.inl.sym2Map e) =
        ∏ e ∈ μ₁.edgeFinset, w.restrictInl.evalSym2 e :=
      Finset.prod_congr rfl fun e _ ↦ (WeightedGraph.EdgeWeight.restrictInl_evalSym2 w e).symm
    have hR : ∏ e ∈ (midDiagMatch I).edgeFinset,
        w.evalSym2 (Function.Embedding.inr.sym2Map e) = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨x, rfl⟩ := ((midDiagMatch I).mem_edgeFinset_iff e).mp he
      simp only [Function.Embedding.sym2Map_apply, Function.Embedding.inr_apply, Sym2.map_mk,
        WeightedGraph.EdgeWeight.evalSym2_mk]
      rcases x with c | c
      · rw [midDiagMatch_val, Sum.swap_inl, w.weight_symm, h1]
      · rw [midDiagMatch_val, Sum.swap_inr, h1]
    rw [hL, hR, mul_one]
  rw [WeightedGraph.EdgeWeight.matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype P,
    hw_zero, add_zero, ← Fintype.sum_bijective join hbij _ _ (fun _ ↦ rfl)]
  simp_rw [hw_join, ← WeightedGraph.EdgeWeight.matchingGenFun_def]

private lemma equilSplitGraph_perfectMatchingCount (n : ℕ) :
    (equilSplitGraph n).perfectMatchingCount = (equilateralTriangleGraph n).perfectMatchingCount :=
  by
  classical
  let : Fintype (EquilCellInc n) := Fintype.ofEquiv _ (equilCellIncEquiv n)
  let Graw := WeightedGraph.splitCellGraph (equilateralTriangleGraph n)
    (Finset.univ.image (triCell n))
  let wRaw := Graw.toEdgeWeight ℕ
  let wSplit := wRaw.comap (splitCellFullEquiv n)
  have hgen : wSplit.matchingGenFun = (equilSplitGraph n).perfectMatchingCount := by
    rw [matchingGenFun_sum_forced_pairs wSplit (fun c ↦ wSplit_inr_inr_weight_eq c)
        (fun c _ hx ↦ wSplit_inr_inr_weight_ne c hx), wSplit_restrictInl,
      SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount, Nat.cast_id]
  have hwSplit_eq : wSplit.matchingGenFun = (equilateralTriangleGraph n).perfectMatchingCount := by
    have hc := WeightedGraph.EdgeWeight.matchingGenFun_congr (splitCellFullEquiv n).symm wRaw
    simp only [Equiv.symm_symm] at hc
    rw [hc, SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount, Nat.cast_id]
    have hfin : ∀ f₁ f₂ : Fintype (EquilCellInc n ⊕ (EquilCellInc n ⊕ EquilateralVertex n)),
        @SimpleGraph.perfectMatchingCount _ f₁ Graw =
          @SimpleGraph.perfectMatchingCount _ f₂ Graw :=
      fun f₁ f₂ ↦ Subsingleton.elim f₁ f₂ ▸ rfl
    exact (hfin _ _).trans (WeightedGraph.perfectMatchingCount_splitCellGraph
      (equilateralTriangleGraph n) (Finset.univ.image (triCell n))
      (equilateralTriangleGraph_isTetracellular n).1
      (equilateralTriangleGraph_isTetracellular n).2.2)
  exact hgen.symm.trans hwSplit_eq

private abbrev EquilSpiderVert (n : ℕ) (S : Finset (EquilateralIntVertex n)) :=
  ({c : EquilateralIntVertex n // c ∉ S} × Fin 4) ⊕
    ((EquilateralIntVertex n × Fin 3) ⊕ EquilateralExtVertex n)

private def equilSpiderState (n : ℕ) (S : Finset (EquilateralIntVertex n)) :
    WeightedGraph.EdgeWeight (EquilSpiderVert n S) ℚ where
  weight
    | .inl (c₁, i₁), .inl (c₂, i₂) => if c₁ = c₂ ∧ i₁ ≠ i₂ then 1 else 0
    | .inl (c₁, i), .inr (.inl (c₂, j)) => if c₁.1 = c₂ ∧ i = j.castSucc then 1 else 0
    | .inr (.inl (c₂, j)), .inl (c₁, i) => if c₁.1 = c₂ ∧ i = j.castSucc then 1 else 0
    | .inr (.inl (c₁, j₁)), .inr (.inl (c₂, j₂)) =>
        if c₁ ∈ S ∧ c₁ = c₂ ∧ j₁ ≠ j₂ then (1 : ℚ) / 3 else 0
    | .inr (.inl (c, j)), .inr (.inr v) => if triExtCorner n c j = v then 1 else 0
    | .inr (.inr v), .inr (.inl (c, j)) => if triExtCorner n c j = v then 1 else 0
    | _, _ => 0
  symm u v := by
    rcases u with ⟨c₁, i₁⟩ | (⟨c₁, j₁⟩ | v₁) <;> rcases v with ⟨c₂, i₂⟩ | (⟨c₂, j₂⟩ | v₂) <;>
      try rfl
    · by_cases h1 : c₁ = c₂ ∧ i₁ ≠ i₂
      · exact (ite_eq_left h1).trans (ite_eq_left ⟨h1.1.symm, h1.2.symm⟩).symm
      · exact (ite_eq_right h1).trans (ite_eq_right fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩).symm
    · by_cases h1 : c₁ ∈ S ∧ c₁ = c₂ ∧ j₁ ≠ j₂
      · exact (ite_eq_left h1).trans
          (ite_eq_left ⟨h1.2.1 ▸ h1.1, h1.2.1.symm, h1.2.2.symm⟩).symm
      · exact (ite_eq_right h1).trans
          (ite_eq_right fun ⟨a, b, d⟩ ↦ h1 ⟨b ▸ a, b.symm, d.symm⟩).symm
  diag u := by rcases u with ⟨c, i⟩ | (⟨c, j⟩ | v) <;> simp

private abbrev EquilSpiderRem (n : ℕ) (S : Finset (EquilateralIntVertex n))
    (c₀ : EquilateralIntVertex n) :=
  ({c : EquilateralIntVertex n // c ∉ insert c₀ S} × Fin 4) ⊕
    (({c : EquilateralIntVertex n // c ≠ c₀} × Fin 3) ⊕ EquilateralExtVertex n)

private def equilSpiderSplitEquiv (n : ℕ) (S : Finset (EquilateralIntVertex n))
    (c₀ : EquilateralIntVertex n) (hc₀ : c₀ ∉ S) :
    Fin 4 ⊕ Fin 3 ⊕ EquilSpiderRem n S c₀ ≃ EquilSpiderVert n S where
  toFun
    | .inl i => .inl (⟨c₀, hc₀⟩, i) | .inr (.inl j) => .inr (.inl (c₀, j))
    | .inr (.inr (.inl (c, i))) =>
        .inl (⟨c.1, fun hm ↦ c.2 (Finset.mem_insert_of_mem hm)⟩, i)
    | .inr (.inr (.inr (.inl (c, j)))) => .inr (.inl (c.1, j))
    | .inr (.inr (.inr (.inr v))) => .inr (.inr v)
  invFun
    | .inl (c, i) =>
        if h : c.1 = c₀ then .inl i
        else .inr (.inr (.inl (⟨c.1, fun hm ↦ (Finset.mem_insert.mp hm).elim h c.2⟩, i)))
    | .inr (.inl (c, j)) =>
        if h : c = c₀ then .inr (.inl j) else .inr (.inr (.inr (.inl (⟨c, h⟩, j))))
    | .inr (.inr v) => .inr (.inr (.inr (.inr v)))
  left_inv x := by
    rcases x with i | (j | (⟨⟨c, hc⟩, i⟩ | (⟨⟨c, hc⟩, j⟩ | v)))
    · simp
    · simp
    · have hne : c ≠ c₀ := fun h ↦ hc (h ▸ Finset.mem_insert_self c₀ S); simp [hne]
    · simp [hc]
    · rfl
  right_inv x := by
    rcases x with ⟨⟨c, hc⟩, i⟩ | (⟨c, j⟩ | v) <;> first
      | rfl | (by_cases h : c = c₀ <;> first | (subst h; simp) | simp [h])

private def equilSpiderNextEquiv (n : ℕ) (S : Finset (EquilateralIntVertex n))
    (c₀ : EquilateralIntVertex n) :
    Fin 3 ⊕ EquilSpiderRem n S c₀ ≃ EquilSpiderVert n (insert c₀ S) where
  toFun
    | .inl j => .inr (.inl (c₀, j)) | .inr (.inl p) => .inl p
    | .inr (.inr (.inl (c, j))) => .inr (.inl (c.1, j)) | .inr (.inr (.inr v)) => .inr (.inr v)
  invFun
    | .inl p => .inr (.inl p)
    | .inr (.inl (c, j)) => if h : c = c₀ then .inl j else .inr (.inr (.inl (⟨c, h⟩, j)))
    | .inr (.inr v) => .inr (.inr (.inr v))
  left_inv x := by
    rcases x with j | (p | (⟨⟨c, hc⟩, j⟩ | v))
    · simp
    · rfl
    · simp [hc]
    · rfl
  right_inv x := by
    rcases x with p | (⟨c, j⟩ | v) <;> first
      | rfl | (by_cases h : c = c₀ <;> first | (subst h; simp) | simp [h])

private lemma equilSpiderNext_symm_inr_inl_eq (n : ℕ) (S : Finset (EquilateralIntVertex n))
    (c₀ : EquilateralIntVertex n) (j : Fin 3) :
    (equilSpiderNextEquiv n S c₀).symm (.inr (.inl (c₀, j))) = .inl j := by
  dsimp [equilSpiderNextEquiv]; rw [dite_eq_left_of rfl]

private lemma equilSpiderNext_symm_inr_inl_ne (n : ℕ) (S : Finset (EquilateralIntVertex n))
    {c₀ c : EquilateralIntVertex n} (hc : c ≠ c₀) (j : Fin 3) :
    (equilSpiderNextEquiv n S c₀).symm (.inr (.inl (c, j))) =
      .inr (.inr (.inl (⟨c, hc⟩, j))) := by
  dsimp [equilSpiderNextEquiv]; rw [dite_eq_right_of hc]

private lemma equilSpiderState_insert_matchingGenFun (n : ℕ)
    (S : Finset (EquilateralIntVertex n)) (c₀ : EquilateralIntVertex n) (hc₀ : c₀ ∉ S)
    [DecidableEq (EquilSpiderVert n S)] [DecidableEq (EquilSpiderVert n (insert c₀ S))] :
    (equilSpiderState n (insert c₀ S)).matchingGenFun =
      (1 / 3 : ℚ) * (equilSpiderState n S).matchingGenFun := by
  classical
  let : DecidableEq (EquilSpiderRem n S c₀) := Classical.decEq _
  let eSplit := equilSpiderSplitEquiv n S c₀ hc₀
  let eNext := equilSpiderNextEquiv n S c₀
  let wStep := (equilSpiderState n S).comap eSplit
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have hSpider := WeightedGraph.EdgeWeight.triangleSpider_matchingGenFun_inv h3 wStep
    (fun i j ↦ by
      change (if (⟨c₀, hc₀⟩ : {c // c ∉ S}) = ⟨c₀, hc₀⟩ ∧ i ≠ j then (1 : ℚ) else 0) =
        if i = j then 0 else 1
      by_cases hij : i = j <;> simp [hij])
    (fun i j ↦ by
      change (if c₀ = c₀ ∧ i = j.castSucc then (1 : ℚ) else 0) =
        if i = j.castSucc then 1 else 0
      by_cases hij : i = j.castSucc <;> simp [hij])
    (fun i x ↦ by
      rcases x with ⟨⟨c, hc⟩, i'⟩ | (⟨⟨c, hc⟩, j⟩ | v)
      · have hne : c₀ ≠ c := fun h ↦ hc (h ▸ Finset.mem_insert_self c₀ S)
        change (if (⟨c₀, hc₀⟩ : {c // c ∉ S}) = ⟨c, _⟩ ∧ i ≠ i' then (1 : ℚ) else 0) = 0
        exact ite_eq_right fun ⟨h, _⟩ ↦ hne (congrArg Subtype.val h)
      · change (if c₀ = c ∧ i = j.castSucc then (1 : ℚ) else 0) = 0
        exact ite_eq_right fun ⟨h, _⟩ ↦ hc h.symm
      · rfl)
  have hwNext : (WeightedGraph.EdgeWeight.triangleSpiderReplace wStep).comap eNext.symm =
      equilSpiderState n (insert c₀ S) := by
    ext u v
    have h_inl_sub (c₁ : {c : EquilateralIntVertex n // c ∉ insert c₀ S}) (i₁ : Fin 4)
        (c₂ : EquilateralIntVertex n) (j₂ : Fin 3) :
        ((WeightedGraph.EdgeWeight.triangleSpiderReplace wStep).comap eNext.symm).weight
            (.inl (c₁, i₁)) (.inr (.inl (c₂, j₂))) =
          (equilSpiderState n (insert c₀ S)).weight (.inl (c₁, i₁)) (.inr (.inl (c₂, j₂))) := by
      rw [WeightedGraph.EdgeWeight.comap_weight]
      by_cases h2 : c₂ = c₀
      · subst h2; rw [equilSpiderNext_symm_inr_inl_eq]; rfl
      · rw [equilSpiderNext_symm_inr_inl_ne n S h2]; rfl
    have h_sub_ext (c₁ : EquilateralIntVertex n) (j₁ : Fin 3) (v₂ : EquilateralExtVertex n) :
        ((WeightedGraph.EdgeWeight.triangleSpiderReplace wStep).comap eNext.symm).weight
            (.inr (.inl (c₁, j₁))) (.inr (.inr v₂)) =
          (equilSpiderState n (insert c₀ S)).weight
            (.inr (.inl (c₁, j₁))) (.inr (.inr v₂)) := by
      rw [WeightedGraph.EdgeWeight.comap_weight]
      by_cases h1 : c₁ = c₀
      · subst h1; rw [equilSpiderNext_symm_inr_inl_eq]; rfl
      · rw [equilSpiderNext_symm_inr_inl_ne n S h1]; rfl
    rcases u with ⟨⟨c₁, hc₁⟩, i₁⟩ | (⟨c₁, j₁⟩ | v₁) <;>
      rcases v with ⟨⟨c₂, hc₂⟩, i₂⟩ | (⟨c₂, j₂⟩ | v₂)
    · dsimp only [WeightedGraph.EdgeWeight.comap_weight, eNext, equilSpiderNextEquiv,
        Equiv.coe_fn_symm_mk, WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inr_inr,
        wStep, eSplit, equilSpiderSplitEquiv, Equiv.coe_fn_mk, equilSpiderState]
      exact ite_eq_ite_of_iff (by simp [Subtype.ext_iff]) _ _
    · exact h_inl_sub ⟨c₁, hc₁⟩ i₁ c₂ j₂
    · rfl
    · rw [WeightedGraph.EdgeWeight.weight_symm,
        (equilSpiderState n (insert c₀ S)).weight_symm]
      exact h_inl_sub ⟨c₂, hc₂⟩ i₂ c₁ j₁
    · rw [WeightedGraph.EdgeWeight.comap_weight]
      by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
      · subst h1; subst h2
        rw [equilSpiderNext_symm_inr_inl_eq, equilSpiderNext_symm_inr_inl_eq,
          WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inl_inl]
        dsimp only [wStep, WeightedGraph.EdgeWeight.comap_weight, eSplit, equilSpiderSplitEquiv,
          equilSpiderState]
        by_cases hj : j₁ = j₂ <;> simp [hj, hc₀]
      · subst h1
        rw [equilSpiderNext_symm_inr_inl_ne n S h2, equilSpiderNext_symm_inr_inl_eq,
          WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inl_inr]
        dsimp only [wStep, WeightedGraph.EdgeWeight.comap_weight, eSplit, equilSpiderSplitEquiv,
          equilSpiderState]
        simp [Ne.symm h2]
      · subst h2
        rw [equilSpiderNext_symm_inr_inl_ne n S h1, equilSpiderNext_symm_inr_inl_eq,
          WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inr_inl]
        dsimp only [wStep, WeightedGraph.EdgeWeight.comap_weight, eSplit, equilSpiderSplitEquiv,
          equilSpiderState]
        simp [h1]
      · rw [equilSpiderNext_symm_inr_inl_ne n S h1, equilSpiderNext_symm_inr_inl_ne n S h2,
          WeightedGraph.EdgeWeight.triangleSpiderReplace_weight_inr_inr]
        dsimp only [wStep, WeightedGraph.EdgeWeight.comap_weight, eSplit, equilSpiderSplitEquiv,
          equilSpiderState]
        simp [Finset.mem_insert, h1]
    · exact h_sub_ext c₁ j₁ v₂
    · rfl
    · rw [WeightedGraph.EdgeWeight.weight_symm,
        (equilSpiderState n (insert c₀ S)).weight_symm]
      exact h_sub_ext c₂ j₂ v₁
    · rfl
  have hL : (equilSpiderState n (insert c₀ S)).matchingGenFun =
      (WeightedGraph.EdgeWeight.triangleSpiderReplace wStep).matchingGenFun := by
    rw [← hwNext]; exact WeightedGraph.EdgeWeight.matchingGenFun_congr eNext _
  have hR : wStep.matchingGenFun = (equilSpiderState n S).matchingGenFun := by
    simpa only [Equiv.symm_symm] using
      WeightedGraph.EdgeWeight.matchingGenFun_congr eSplit.symm (equilSpiderState n S)
  rw [hL, hSpider, hR]

private def equilMidWeight (n : ℕ) : WeightedGraph.EdgeWeight (EquilReducedVertex n) ℚ where
  weight
    | .inl (c₁, j₁), .inl (c₂, j₂) => if c₁ = c₂ ∧ j₁ ≠ j₂ then (1 : ℚ) / 3 else 0
    | .inl (c, j), .inr v => if triExtCorner n c j = v then 1 else 0
    | .inr v, .inl (c, j) => if triExtCorner n c j = v then 1 else 0
    | .inr _, .inr _ => 0
  symm u v := by
    rcases u with ⟨c₁, j₁⟩ | v₁ <;> rcases v with ⟨c₂, j₂⟩ | v₂ <;> try rfl
    by_cases h1 : c₁ = c₂ ∧ j₁ ≠ j₂
    · exact (ite_eq_left h1).trans (ite_eq_left ⟨h1.1.symm, h1.2.symm⟩).symm
    · exact (ite_eq_right h1).trans (ite_eq_right fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩).symm
  diag u := by rcases u with ⟨c, j⟩ | v <;> simp

private lemma equilMidWeight_matchingGenFun (n : ℕ) [DecidableEq (EquilReducedVertex n)] :
    (equilMidWeight n).matchingGenFun =
      (1 / 3 : ℚ) ^ (n * (n - 1) / 2) * ((equilateralTriangleGraph n).perfectMatchingCount : ℚ) :=
  by
  classical
  let dEmpty : DecidableEq (EquilSpiderVert n ∅) := Classical.decEq _
  let dUniv : DecidableEq (EquilSpiderVert n Finset.univ) := Classical.decEq _
  have hind : ∀ (S : Finset (EquilateralIntVertex n)) (dS : DecidableEq (EquilSpiderVert n S)),
      @WeightedGraph.EdgeWeight.matchingGenFun _ _ _ _ dS (equilSpiderState n S) =
        (1 / 3 : ℚ) ^ #S *
          @WeightedGraph.EdgeWeight.matchingGenFun _ _ _ _ dEmpty (equilSpiderState n ∅) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro dS; rw [Finset.card_empty, pow_zero, one_mul, Subsingleton.elim dS dEmpty]
    | insert c₀ S hc₀ ih =>
      intro dSi; let dS : DecidableEq (EquilSpiderVert n S) := Classical.decEq _
      rw [Finset.card_insert_of_notMem hc₀, pow_succ', mul_assoc,
        @equilSpiderState_insert_matchingGenFun n S c₀ hc₀ dS dSi, ih dS]
  have huniv := hind Finset.univ dUniv
  rw [Finset.card_univ, card_equilateralIntVertex] at huniv
  let eEmpty : EquilSplitVertex n ≃ EquilSpiderVert n ∅ :=
    { toFun := fun | .inl (c, i) => .inl (⟨c, Finset.notMem_empty _⟩, i) | .inr x => .inr x
      invFun := fun | .inl (c, i) => .inl (c.1, i) | .inr x => .inr x
      left_inv := fun x ↦ by rcases x with ⟨c, i⟩ | x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟨c, hc⟩, i⟩ | x <;> rfl }
  have hw0 : (equilSpiderState n ∅).comap eEmpty = (equilSplitGraph n).toEdgeWeight ℚ := by
    ext x y
    rw [WeightedGraph.EdgeWeight.comap_weight, SimpleGraph.toEdgeWeight_weight]
    rcases x with ⟨c₁, i₁⟩ | (⟨c₁, j₁⟩ | v₁) <;>
      rcases y with ⟨c₂, i₂⟩ | (⟨c₂, j₂⟩ | v₂) <;>
      dsimp only [eEmpty, Equiv.coe_fn_mk, equilSpiderState]
    · exact ite_eq_ite_of_iff (by
        rw [equilSplitGraph_adj_iff]
        exact ⟨fun ⟨hc, hi⟩ ↦ ⟨congrArg Subtype.val hc, hi⟩,
          fun ⟨hc, hi⟩ ↦ ⟨Subtype.ext hc, hi⟩⟩) _ _
    · exact ite_eq_ite_of_iff
        (equilSplitGraph_adj_iff n (.inl (c₁, i₁)) (.inr (.inl (c₂, j₂)))).symm _ _
    · exact (ite_eq_right (equilSplitGraph_adj_iff n (.inl (c₁, i₁)) (.inr (.inr v₂))).mp).symm
    · exact ite_eq_ite_of_iff
        (equilSplitGraph_adj_iff n (.inr (.inl (c₁, j₁))) (.inl (c₂, i₂))).symm _ _
    · rw [ite_eq_right fun ⟨h, _⟩ ↦ Finset.notMem_empty _ h,
        ite_eq_right (equilSplitGraph_adj_iff n (.inr (.inl (c₁, j₁))) (.inr (.inl (c₂, j₂)))).mp]
    · exact ite_eq_ite_of_iff
        (equilSplitGraph_adj_iff n (.inr (.inl (c₁, j₁))) (.inr (.inr v₂))).symm _ _
    · exact (ite_eq_right (equilSplitGraph_adj_iff n (.inr (.inr v₁)) (.inl (c₂, i₂))).mp).symm
    · exact ite_eq_ite_of_iff
        (equilSplitGraph_adj_iff n (.inr (.inr v₁)) (.inr (.inl (c₂, j₂)))).symm _ _
    · exact (ite_eq_right (equilSplitGraph_adj_iff n (.inr (.inr v₁)) (.inr (.inr v₂))).mp).symm
  have hm0 : @WeightedGraph.EdgeWeight.matchingGenFun _ _ _ _ dEmpty (equilSpiderState n ∅) =
      ((equilateralTriangleGraph n).perfectMatchingCount : ℚ) := by
    let : DecidableEq (EquilSplitVertex n) := Classical.decEq _
    have hcon := WeightedGraph.EdgeWeight.matchingGenFun_congr eEmpty.symm (equilSpiderState n ∅)
    simp only [Equiv.symm_symm] at hcon
    rw [← hcon, hw0, SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
      equilSplitGraph_perfectMatchingCount]
  let eUniv : EquilReducedVertex n ≃ EquilSpiderVert n Finset.univ :=
    { toFun := .inr
      invFun := fun | .inl p => False.elim (p.1.2 (Finset.mem_univ p.1.1)) | .inr x => x
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | .inl p => (p.1.2 (Finset.mem_univ p.1.1)).elim
        | .inr _ => rfl }
  have hwUniv : (equilSpiderState n Finset.univ).comap eUniv = equilMidWeight n := by
    ext x y; rw [WeightedGraph.EdgeWeight.comap_weight]
    rcases x with ⟨c₁, j₁⟩ | v₁ <;> rcases y with ⟨c₂, j₂⟩ | v₂
    · dsimp only [eUniv, Equiv.coe_fn_mk, equilSpiderState, equilMidWeight]
      exact ite_eq_ite_of_iff
        ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨Finset.mem_univ c₁, hc⟩⟩ _ _
    · rfl
    · rfl
    · rfl
  have hmUniv : @WeightedGraph.EdgeWeight.matchingGenFun _ _ _ _ dUniv
      (equilSpiderState n Finset.univ) = (equilMidWeight n).matchingGenFun := by
    have hcon := WeightedGraph.EdgeWeight.matchingGenFun_congr eUniv.symm
      (equilSpiderState n Finset.univ)
    simp only [Equiv.symm_symm] at hcon
    rw [← hcon, hwUniv]
  rwa [hmUniv, hm0] at huniv

private lemma card_equilReducedVertex_eq (n : ℕ) :
    Fintype.card (EquilReducedVertex n) =
      3 * (n * (n - 1) / 2) + n * (n + 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, card_equilateralIntVertex, Fintype.card_fin,
    card_isoscelesVertex, mul_comm]

private lemma even_card_equilReducedVertex_of_even {n : ℕ} (hn : Even n) :
    Even (Fintype.card (EquilReducedVertex n)) := by
  rw [card_equilReducedVertex_eq]
  rcases hn with ⟨m, rfl⟩
  rw [← two_mul, choose_two_even, choose_two_succ_even]
  rcases m with _ | k
  · simp
  · refine ⟨4 * k * k + 7 * k + 3, ?_⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring

private lemma equilReduced_odd_of_odd {n : ℕ} (hn : Odd n) :
    Odd (Fintype.card (EquilReducedVertex n)) := by
  rw [card_equilReducedVertex_eq]
  rcases hn with ⟨m, rfl⟩
  rw [choose_two_odd, choose_two_succ_odd]
  exact ⟨4 * m * m + 3 * m, by ring⟩

/-- **Section 3 Spider-Replacement Identity** ($E_n \to E_n' \to E_n'' \to E_n'''$):
for all `n : ℕ`, splitting `E_n` into `E_n'`, applying `triangleSpider_matchingGenFun_inv` around
all `n * (n - 1) / 2` cells to form `E_n''` (`equilMidWeight n`), and scaling edges incident to
the `n * (n + 1) / 2` green vertices by `1 / 3` to form `E_n'''` (`equilReducedGraph n`) yields
`E_n.perfectMatchingCount = 3 ^ (n / 2) * (equilReducedGraph n).perfectMatchingCount`. -/
theorem equilateralTriangleGraph_direct_spider_identity (n : ℕ) :
    (equilateralTriangleGraph n).perfectMatchingCount =
      3 ^ (n / 2) * (equilReducedGraph n).perfectMatchingCount := by
  classical
  let : DecidableEq (EquilReducedVertex n) := Classical.decEq _
  rcases Nat.even_or_odd n with hn | hn
  · let greenSet : Finset (EquilReducedVertex n) :=
      (Finset.univ : Finset (EquilateralExtVertex n)).image Sum.inr
    have hgreen_card : #greenSet = n * (n + 1) / 2 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        card_isoscelesVertex]
    have hInd : ∀ u ∈ greenSet, ∀ v ∈ greenSet, (equilMidWeight n).weight u v = 0 := by
      rintro _ hu _ hv
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv
      rfl
    have hscale1 := WeightedGraph.EdgeWeight.matchingGenFun_scaleIncident
      greenSet (1 / 3 : ℚ) (equilMidWeight n) hInd
    have hEqWeight : (equilMidWeight n).scaleIncident greenSet (1 / 3 : ℚ) =
        ((equilReducedGraph n).toEdgeWeight ℚ).scale (1 / 3 : ℚ) := by
      ext u v
      rw [WeightedGraph.EdgeWeight.scaleIncident_weight, WeightedGraph.EdgeWeight.scale_weight,
        SimpleGraph.toEdgeWeight_weight]
      have hnot (p : EquilateralIntVertex n × Fin 3) :
          (Sum.inl p : EquilReducedVertex n) ∉ greenSet := by simp [greenSet]
      have hin (w : EquilateralExtVertex n) :
          (Sum.inr w : EquilReducedVertex n) ∈ greenSet :=
        Finset.mem_image_of_mem _ (Finset.mem_univ w)
      rcases u with ⟨c₁, j₁⟩ | v₁ <;> rcases v with ⟨c₂, j₂⟩ | v₂ <;> dsimp only [equilMidWeight]
      · rw [ite_eq_right (hnot _), ite_eq_right (hnot _), one_mul, one_mul]
        by_cases h : c₁ = c₂ ∧ j₁ ≠ j₂
        · rw [ite_eq_left h, ite_eq_left ((equilReducedGraph_adj_inl_inl n _ _).mpr h), mul_one]
        · rw [ite_eq_right h, ite_eq_right (mt (equilReducedGraph_adj_inl_inl n _ _).mp h),
            mul_zero]
      · rw [ite_eq_right (hnot _), ite_eq_left (hin _), one_mul]
        by_cases h : triExtCorner n c₁ j₁ = v₂
        · rw [ite_eq_left h, ite_eq_left ((equilReducedGraph_adj_inl_inr n _ _).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (mt (equilReducedGraph_adj_inl_inr n _ _).mp h),
            mul_zero]
      · rw [ite_eq_left (hin _), ite_eq_right (hnot _), mul_one]
        by_cases h : triExtCorner n c₂ j₂ = v₁
        · rw [ite_eq_left h, ite_eq_left
            (SimpleGraph.adj_symm _ ((equilReducedGraph_adj_inl_inr n _ _).mpr h))]
        · rw [ite_eq_right h, ite_eq_right fun hadj ↦
            h ((equilReducedGraph_adj_inl_inr n _ _).mp (SimpleGraph.adj_symm _ hadj)), mul_zero]
      · rw [ite_eq_right (not_equilReducedGraph_adj_inr_inr n v₁ v₂)]; ring
    have hscale2 := WeightedGraph.EdgeWeight.matchingGenFun_scale
      (1 / 3 : ℚ) ((equilReducedGraph n).toEdgeWeight ℚ) (even_card_equilReducedVertex_of_even hn)
    rw [hEqWeight, hscale2, SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount,
      hgreen_card, equilMidWeight_matchingGenFun] at hscale1
    have hexp : n * (n + 1) / 2 + n * (n - 1) / 2 =
        Fintype.card (EquilReducedVertex n) / 2 + n / 2 := by
      rw [card_equilReducedVertex_eq]
      rcases hn with ⟨m, rfl⟩
      rw [← two_mul, choose_two_even, choose_two_succ_even]
      rcases m with _ | k
      · simp
      · have htot : 3 * ((k + 1) * (2 * (k + 1) - 1)) + (k + 1) * (2 * (k + 1) + 1) =
            2 * (4 * k * k + 7 * k + 3) := by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
        rw [htot, Nat.mul_div_cancel_left _ (by decide),
          Nat.mul_div_cancel_left _ (by decide), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        ring
    rw [← mul_assoc, ← pow_add, hexp, pow_add, mul_assoc] at hscale1
    have hpow_ne : (1 / 3 : ℚ) ^ (Fintype.card (EquilReducedVertex n) / 2) ≠ 0 := by positivity
    have hq := mul_left_cancel₀ hpow_ne hscale1
    have hnat : ((equilateralTriangleGraph n).perfectMatchingCount : ℚ) =
        ((3 ^ (n / 2) * (equilReducedGraph n).perfectMatchingCount : ℕ) : ℚ) := by
      calc ((equilateralTriangleGraph n).perfectMatchingCount : ℚ)
          = (3 : ℚ) ^ (n / 2) * ((1 / 3 : ℚ) ^ (n / 2) *
              ((equilateralTriangleGraph n).perfectMatchingCount : ℚ)) := by
              rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num), one_pow, one_mul]
        _ = (3 : ℚ) ^ (n / 2) * ((equilReducedGraph n).perfectMatchingCount : ℚ) := by rw [hq]
        _ = ((3 ^ (n / 2) * (equilReducedGraph n).perfectMatchingCount : ℕ) : ℚ) := by
              push_cast; rfl
    exact Nat.cast_injective hnat
  · rw [equilateralTriangleGraph_perfectMatchingCount_of_odd hn,
      SimpleGraph.perfectMatchingCount_of_odd _ (equilReduced_odd_of_odd hn), mul_zero]

end DirectSpiderConstruction

/-! ### 5. Concrete Evaluation Witnesses (`n = 2` and `n = 3`) -/

section Witnesses

private noncomputable def isoEquilateralTwoTopFinFour :
    equilateralTriangleGraph 2 ≃g (⊤ : SimpleGraph (Fin 4)) := by
  classical
  let e : EquilateralVertex 2 ≃ Fin 4 := Fintype.equivFinOfCardEq (card_equilateralVertex 2)
  refine ⟨e, fun {u v} ↦ ?_⟩
  simp only [SimpleGraph.top_adj, ne_eq, e.injective.eq_iff, equilateralTriangleGraph_adj]
  constructor
  · intro hne
    refine ⟨hne, ⟨(0, 0), le_rfl⟩, ?_⟩
    have huniv : triCell 2 ⟨(0, 0), le_rfl⟩ = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [card_triCell, card_equilateralVertex]
    simp [huniv]
  · exact fun ⟨hne, _⟩ ↦ hne

private lemma iso_perfectMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectMatchingCount = H.perfectMatchingCount := by
  rw [SimpleGraph.perfectMatchingCount_def, SimpleGraph.perfectMatchingCount_def,
    Fintype.card_congr e.toEquiv]
  split_ifs
  · exact e.edgeMatchingCount_eq _
  · rfl

/-- Concrete evaluation witness for `n = 2`: `E_2 ≃ K_4`, so
`(equilateralTriangleGraph 2).perfectMatchingCount = 3`. -/
theorem equilateralTriangleGraph_two_perfectMatchingCount :
    (equilateralTriangleGraph 2).perfectMatchingCount = 3 := by
  rw [iso_perfectMatchingCount_eq isoEquilateralTwoTopFinFour,
    SimpleGraph.perfectMatchingCount_of_even _ ⟨2, by simp⟩]
  simpa using SimpleGraph.edgeMatchingCount_two_top_fin_four

/-- Concrete evaluation witness for `n = 3`: `E_3` has `9` vertices, so
`(equilateralTriangleGraph 3).perfectMatchingCount = 0`. -/
theorem equilateralTriangleGraph_three_perfectMatchingCount :
    (equilateralTriangleGraph 3).perfectMatchingCount = 0 :=
  equilateralTriangleGraph_perfectMatchingCount_of_odd ⟨1, by decide⟩

end Witnesses

end Papers.arxiv_2609_38493
