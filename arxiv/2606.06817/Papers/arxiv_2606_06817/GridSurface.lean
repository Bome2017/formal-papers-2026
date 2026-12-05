module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Myers, Stephen J. Curran,
   "C4-face-magic labeling on a 4x4 Klein bottle grid graph", arXiv:2606.06817,
   https://arxiv.org/abs/2606.06817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Klein Bottle Grid Graphs, Surface Models, and $C_4$-Face-Magic Labelings

This module formalizes under standard Lean axioms the $m \times n$ Klein bottle grid graph
$\mathcal{K}_{m,n}$, its closed combinatorial 2-cell surface model in the Klein bottle, the
canonical 2-cell surface embedding of $\mathcal{K}_{4,4}$, $C_n$-face-magic labelings and the
even-grid $C_4$-face-magic value formula $S = 2mn + 2$, and vertically and horizontally pairwise
balanced $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ with concrete witnesses.

1. **Underlying $m \times n$ Klein bottle grid simple graph (`kleinGridSimpleGraph`,
   `kleinGridGraph44`)**: defined on 0-indexed lattice coordinates `Fin m × Fin n` (`(0, 0)`
   represents `(1, 1)` and `j.rev` represents `n + 1 - j`) with decidable adjacency.
2. **Closed 2-cell Klein bottle surface model (`kleinGridSurfaceModel`)**: constructed for all
   `2 ≤ m` and `2 ≤ n` on `TauCeti.SurfaceModel.{0, 0, 0}` with explicit horizontal and vertical
   darts `Bool × (Fin m × Fin n) × Bool` (faithfully retaining parallel vertical edges when
   `n = 2`), proved closed, Euler characteristic `0`, nonorientable, and genus `2`.
3. **Canonical surface embedding of $\mathcal{K}_{4,4}$ (`kleinGridEmbedding44`)**: closed 2-cell
   `SimpleGraph.SurfaceEmbedding` of `kleinGridGraph44` with 16 facial 4-cycles, proved strong,
   nonorientable, Euler characteristic `0`, and genus `2`.
4. **$C_n$-face-magic labelings and magic-value formula (`IsCnFace`, `IsCnFaceMagicLabeling`,
   `IsSurfaceEmbeddingFaceMagic`, `IsC4FaceMagicK44`, `c4FaceMagic_value_eq_two_mul_add_two`)**:
   proves that every $C_4$-face-magic labeling on $\mathcal{K}_{m,n}$ for even $m, n \ge 2$ has
   face-magic value $2mn + 2$, specializing to $34$ on $\mathcal{K}_{4,4}$
   (`IsC4FaceMagicK44.eq_thirtyFour`).
5. **Pairwise balanced labelings (`IsVerticallyPairwiseBalanced`,
   `IsHorizontallyPairwiseBalanced`)**: formalizes vertical and horizontal pairwise balance on
   $\mathcal{K}_{4,4}$ without truncated natural division and verifies the two canonical examples
   (`exampleVerticallyBalanced`, `exampleHorizontallyBalanced`).

## Main declarations

* `Papers.arxiv_2606_06817.kleinGridSimpleGraph`, `Papers.arxiv_2606_06817.kleinGridGraph44`:
  the $m \times n$ and $4 \times 4$ Klein bottle grid simple graphs.
* `Papers.arxiv_2606_06817.kleinGridSurfaceModel`,
  `Papers.arxiv_2606_06817.kleinGridSurfaceModel_isClosed`,
  `Papers.arxiv_2606_06817.kleinGridSurfaceModel_eulerChar`,
  `Papers.arxiv_2606_06817.not_isOrientable_kleinGridSurfaceModel`,
  `Papers.arxiv_2606_06817.kleinGridSurfaceModel_genus`:
  the closed 2-cell Klein bottle surface model of $\mathcal{K}_{m,n}$ for all $m, n \ge 2$.
* `Papers.arxiv_2606_06817.kleinGridEmbedding44`,
  `Papers.arxiv_2606_06817.kleinGridEmbedding44_isStrong`,
  `Papers.arxiv_2606_06817.not_isOrientable_kleinGridEmbedding44`,
  `Papers.arxiv_2606_06817.kleinGridEmbedding44_eulerChar`,
  `Papers.arxiv_2606_06817.kleinGridEmbedding44_genus`:
  the canonical strong nonorientable genus-2 embedding of $\mathcal{K}_{4,4}$.
* `Papers.arxiv_2606_06817.IsCnFace`, `Papers.arxiv_2606_06817.IsCnFaceMagicLabeling`,
  `Papers.arxiv_2606_06817.IsSurfaceEmbeddingFaceMagic`,
  `Papers.arxiv_2606_06817.IsC4FaceMagicK44`, `Papers.arxiv_2606_06817.isC4FaceMagicK44_iff`,
  `Papers.arxiv_2606_06817.c4FaceMagic_value_eq_two_mul_add_two`,
  `Papers.arxiv_2606_06817.IsC4FaceMagicK44.eq_thirtyFour`:
  $C_n$-face-magic labelings and the $2mn + 2$ ($34$ on $\mathcal{K}_{4,4}$) magic-value theorem.
* `Papers.arxiv_2606_06817.IsVerticallyPairwiseBalanced`,
  `Papers.arxiv_2606_06817.IsHorizontallyPairwiseBalanced`,
  `Papers.arxiv_2606_06817.exampleVerticallyBalanced`,
  `Papers.arxiv_2606_06817.exampleHorizontallyBalanced`:
  pairwise balanced predicates and verified $C_4$-face-magic examples on $\mathcal{K}_{4,4}$.

## Source correspondence

* Section 1 ($C_n$-face-magic definition): `IsCnFace`, `IsCnFaceMagicLabeling`,
  `IsSurfaceEmbeddingFaceMagic`, `IsC4FaceMagicK44`.
* Section 2, Definition 1 ($\mathcal{K}_{m,n}$, Figure `\label{K44}`): `kleinGridSimpleGraph`,
  `kleinGridGraph44`, `kleinGridSurfaceModel`, `kleinGridEmbedding44`.
* Section 2, Lemma 2: `c4FaceMagic_value_eq_two_mul_add_two`,
  `IsC4FaceMagicK44.eq_thirtyFour`.
* Section 2, Definition 3: `IsVerticallyPairwiseBalanced`, `IsHorizontallyPairwiseBalanced`.
* Section 2, Examples 4–5:
  `exampleVerticallyBalanced`, `exampleHorizontallyBalanced`, and their balance theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06817

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### 1. Underlying $m \times n$ Klein Bottle Grid Simple Graph -/

/-- The underlying simple graph of the $m \times n$ Klein bottle grid graph $\mathcal{K}_{m,n}$ on
0-indexed vertices `Fin m × Fin n`, formed by taking the irreflexive symmetric closure of
horizontal grid edges, vertical grid edges, untwisted vertical wraparound edges, and twisted
horizontal seam edges `(m - 1, j) ~ (0, j.rev)`. -/
@[expose] def kleinGridSimpleGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := u ≠ v ∧
    (((u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
      (u.1 = v.1 ∧ u.2.1 + 1 = n ∧ v.2.1 = 0) ∨ (u.1.1 + 1 = m ∧ v.1.1 = 0 ∧ v.2 = u.2.rev)) ∨
     ((v.1.1 + 1 = u.1.1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1) ∨
      (v.1 = u.1 ∧ v.2.1 + 1 = n ∧ u.2.1 = 0) ∨ (v.1.1 + 1 = m ∧ u.1.1 = 0 ∧ u.2 = v.2.rev)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency on `kleinGridSimpleGraph m n`. -/
instance instDecidableRelKleinGridSimpleGraphAdj (m n : ℕ) :
    DecidableRel (kleinGridSimpleGraph m n).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (u ≠ v ∧
    (((u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
      (u.1 = v.1 ∧ u.2.1 + 1 = n ∧ v.2.1 = 0) ∨ (u.1.1 + 1 = m ∧ v.1.1 = 0 ∧ v.2 = u.2.rev)) ∨
     ((v.1.1 + 1 = u.1.1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1) ∨
      (v.1 = u.1 ∧ v.2.1 + 1 = n ∧ u.2.1 = 0) ∨ (v.1.1 + 1 = m ∧ u.1.1 = 0 ∧ u.2 = v.2.rev))))

/-- Definitional unfolding of adjacency in `kleinGridSimpleGraph m n`. -/
theorem kleinGridSimpleGraph_def (m n : ℕ) (u v : Fin m × Fin n) :
    (kleinGridSimpleGraph m n).Adj u v = (u ≠ v ∧
      (((u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
        (u.1 = v.1 ∧ u.2.1 + 1 = n ∧ v.2.1 = 0) ∨ (u.1.1 + 1 = m ∧ v.1.1 = 0 ∧ v.2 = u.2.rev)) ∨
       ((v.1.1 + 1 = u.1.1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1) ∨
        (v.1 = u.1 ∧ v.2.1 + 1 = n ∧ u.2.1 = 0) ∨
        (v.1.1 + 1 = m ∧ u.1.1 = 0 ∧ u.2 = v.2.rev)))) :=
  rfl

@[simp, grind =]
theorem kleinGridSimpleGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (kleinGridSimpleGraph m n).Adj u v ↔ u ≠ v ∧
      (((u.1.1 + 1 = v.1.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
        (u.1 = v.1 ∧ u.2.1 + 1 = n ∧ v.2.1 = 0) ∨ (u.1.1 + 1 = m ∧ v.1.1 = 0 ∧ v.2 = u.2.rev)) ∨
       ((v.1.1 + 1 = u.1.1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1) ∨
        (v.1 = u.1 ∧ v.2.1 + 1 = n ∧ u.2.1 = 0) ∨
        (v.1.1 + 1 = m ∧ u.1.1 = 0 ∧ u.2 = v.2.rev))) :=
  Iff.rfl

/-- The $4 \times 4$ Klein bottle grid simple graph $\mathcal{K}_{4,4}$ on `Fin 4 × Fin 4`. -/
abbrev kleinGridGraph44 : SimpleGraph (Fin 4 × Fin 4) := kleinGridSimpleGraph 4 4

/-! ### 2. Closed 2-Cell Klein Bottle Surface Model for All $m \ge 2, n \ge 2$ -/

private lemma finRotate_rev {n : ℕ} (j : Fin n) :
    finRotate n (finRotate n j).rev = j.rev := by
  match n with
  | 0 => exact j.elim0
  | m + 1 =>
    by_cases hj : j.1 < m
    · rw [finRotate_of_lt hj]
      have hrev_lt : ((⟨j.1 + 1, Nat.succ_lt_succ hj⟩ : Fin (m + 1)).rev : ℕ) < m := by
        rw [Fin.val_rev]; dsimp; omega
      ext
      rw [finRotate_of_lt hrev_lt]
      simp only [Fin.val_rev]; omega
    · have hjeq : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      subst hjeq
      rw [finRotate_last, Fin.rev_zero, finRotate_last, Fin.rev_last]

private lemma rev_finRotate_eq_symm_rev {n : ℕ} (j : Fin n) :
    (finRotate n j).rev = (finRotate n).symm j.rev :=
  ((finRotate n).symm_apply_eq.mpr (finRotate_rev j).symm).symm

private lemma rev_finRotate_rev {n : ℕ} (j : Fin n) :
    (finRotate n j.rev).rev = (finRotate n).symm j := by
  rw [rev_finRotate_eq_symm_rev, Fin.rev_rev]

private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : finRotate n j ≠ j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  by_cases hj : j.1 < k + 1
  · intro heq
    have hval := congrArg Fin.val ((finRotate_of_lt hj).symm.trans heq)
    dsimp only at hval; omega
  · have hlast : j = Fin.last (k + 1) := Fin.ext (by simp [Fin.val_last]; omega)
    subst hlast
    rw [finRotate_last]
    intro heq
    have hval := congrArg Fin.val heq
    simp at hval

private abbrev kleinGridSrc {m n : ℕ} (hm : 2 ≤ m) :
    Bool × (Fin m × Fin n) × Bool → Fin m × Fin n
  | (false, (i, j), true) => (i, j)
  | (false, (i, j), false) =>
      if h : i.1 + 1 < m then (⟨i.1 + 1, by exact h⟩, j) else (⟨0, by omega⟩, j.rev)
  | (true, (i, j), true) => (i, j)
  | (true, (i, j), false) => (i, finRotate n j)

private abbrev kleinGridSerreGraph (m n : ℕ) (hm : 2 ≤ m) (_hn : 2 ≤ n) :
    TauCeti.SerreGraph.{0, 0} where
  V := Fin m × Fin n
  E := Bool × (Fin m × Fin n) × Bool
  src := kleinGridSrc hm
  rev d := (d.1, d.2.1, !d.2.2)
  rev_rev d := by rcases d with ⟨_, _, _⟩; simp
  rev_ne d := by rcases d with ⟨_, _, b⟩; cases b <;> simp

private abbrev kleinGridSideFn {m n : ℕ} (hm : 2 ≤ m) (_hn : 2 ≤ n)
    (f : Fin m × Fin n) (k : Fin 4) : Bool × (Fin m × Fin n) × Bool :=
  let (i, j) := f
  match k with
  | 0 => (false, (i, j), true)
  | 1 =>
      if h : i.1 + 1 < m then (true, (⟨i.1 + 1, by exact h⟩, j), true)
      else (true, (⟨0, by omega⟩, (finRotate n j).rev), false)
  | 2 => (false, (i, finRotate n j), false)
  | 3 => (true, (i, j), false)

private lemma kleinGridSideFn_tgt_side {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : Fin m × Fin n) (k : Fin 4) :
    (kleinGridSerreGraph m n hm hn).tgt (kleinGridSideFn hm hn f k) =
      (kleinGridSerreGraph m n hm hn).src (kleinGridSideFn hm hn f (finRotate 4 k)) := by
  rcases f with ⟨i, j⟩
  fin_cases k
  · change kleinGridSrc hm (false, (i, j), false) =
      kleinGridSrc hm (kleinGridSideFn hm hn (i, j) 1)
    dsimp only [kleinGridSideFn, kleinGridSrc]; split_ifs with hi
    · rfl
    · exact congrArg (Prod.mk _) (finRotate_rev j).symm
  · change kleinGridSrc hm ((kleinGridSideFn hm hn (i, j) 1).1,
        (kleinGridSideFn hm hn (i, j) 1).2.1, !(kleinGridSideFn hm hn (i, j) 1).2.2) =
      kleinGridSrc hm (false, (i, finRotate n j), false)
    dsimp only [kleinGridSideFn, kleinGridSrc]; split_ifs <;> rfl
  · rfl
  · rfl

private abbrev kleinGridComplex (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    TauCeti.PolygonalComplex.{0, 0, 0} where
  graph := kleinGridSerreGraph m n hm hn
  Face := Fin m × Fin n
  sides _ := 4
  sides_pos _ := by decide
  side := kleinGridSideFn hm hn
  tgt_side := kleinGridSideFn_tgt_side hm hn

private abbrev kleinGridCornerTo {m n : ℕ} (hm : 2 ≤ m) :
    (Σ _ : Fin m × Fin n, Fin 4) → (Bool × (Fin m × Fin n)) × Bool
  | ⟨(a, b), 0⟩ => ((false, (a, b)), false)
  | ⟨(a, b), 1⟩ =>
      if h : a.1 + 1 < m then ((true, (⟨a.1 + 1, h⟩, b)), true)
      else ((true, (⟨0, by omega⟩, (finRotate n b).rev)), true)
  | ⟨(a, b), 2⟩ => ((false, (a, finRotate n b)), true)
  | ⟨(a, b), 3⟩ => ((true, (a, b)), false)

private abbrev kleinGridCornerInv {m n : ℕ} (hm : 2 ≤ m) :
    (Bool × (Fin m × Fin n)) × Bool → (Σ _ : Fin m × Fin n, Fin 4)
  | ((false, (i, j)), false) => ⟨(i, j), 0⟩
  | ((false, (i, j)), true) => ⟨(i, (finRotate n).symm j), 2⟩
  | ((true, (i, j)), false) => ⟨(i, j), 3⟩
  | ((true, (i, j)), true) =>
      if _ : 0 < i.1 then ⟨(⟨i.1 - 1, by omega⟩, j), 1⟩
      else ⟨(⟨m - 1, by omega⟩, (finRotate n).symm j.rev), 1⟩

private def kleinGridCornerEquiv {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (kleinGridComplex m n hm hn).Corner ≃ (Bool × (Fin m × Fin n)) × Bool where
  toFun := kleinGridCornerTo hm
  invFun := kleinGridCornerInv hm
  left_inv := by
    rintro ⟨⟨a, b⟩, k⟩
    fin_cases k
    · rfl
    · change kleinGridCornerInv hm (kleinGridCornerTo hm ⟨(a, b), 1⟩) = ⟨(a, b), 1⟩
      dsimp only [kleinGridCornerTo]
      by_cases ha : a.1 + 1 < m
      · have hpos : 0 < a.1 + 1 := Nat.succ_pos _
        rw [dite_eq_left ha]; dsimp only [kleinGridCornerInv]; rw [dite_eq_left hpos]
        have ha' : (⟨a.1 + 1 - 1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp)
        rw [ha']
      · have hnotpos : ¬ (0 < (0 : ℕ)) := lt_irrefl 0
        rw [dite_eq_right ha]; dsimp only [kleinGridCornerInv]; rw [dite_eq_right hnotpos]
        simp only [Fin.rev_rev, Equiv.symm_apply_apply]
        have ha' : (⟨m - 1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
        rw [ha']
    · change (⟨(a, (finRotate n).symm (finRotate n b)), (2 : Fin 4)⟩ :
          Σ _ : Fin m × Fin n, Fin 4) = ⟨(a, b), 2⟩
      rw [Equiv.symm_apply_apply]
    · rfl
  right_inv := by
    rintro ⟨⟨hv, ⟨i, j⟩⟩, copy⟩
    cases hv <;> cases copy
    · rfl
    · change ((false, (i, finRotate n ((finRotate n).symm j))), true) = ((false, (i, j)), true)
      rw [Equiv.apply_symm_apply]
    · rfl
    · dsimp only [kleinGridCornerInv]
      by_cases hi : 0 < i.1
      · have ha : i.1 - 1 + 1 < m := by omega
        rw [dite_eq_left hi]; dsimp only [kleinGridCornerTo]; rw [dite_eq_left ha]
        have hfin : (⟨i.1 - 1 + 1, ha⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rw [hfin]
      · have ha : ¬ (m - 1 + 1 < m) := by omega
        rw [dite_eq_right hi]; dsimp only [kleinGridCornerTo]; rw [dite_eq_right ha]
        simp only [Equiv.apply_symm_apply, Fin.rev_rev]
        have hfin : (⟨0, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rw [hfin]

private lemma kleinGridCornerEquiv_fst {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : (kleinGridComplex m n hm hn).Corner) :
    (kleinGridCornerEquiv hm hn c).1 =
      (((kleinGridComplex m n hm hn).outgoing c).1,
       ((kleinGridComplex m n hm hn).outgoing c).2.1) := by
  rw [(kleinGridComplex m n hm hn).outgoing_def]
  rcases c with ⟨⟨a, b⟩, k⟩
  fin_cases k
  · rfl
  · change (kleinGridCornerTo hm ⟨(a, b), 1⟩).1 =
      ((kleinGridSideFn hm hn (a, b) 1).1, (kleinGridSideFn hm hn (a, b) 1).2.1)
    dsimp only [kleinGridCornerTo, kleinGridSideFn]; split_ifs <;> rfl
  · rfl
  · rfl

private lemma kleinGridComplex_linkDegree {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (e : (kleinGridComplex m n hm hn).graph.E) :
    (kleinGridComplex m n hm hn).linkDegree e = 2 := by
  let C := kleinGridComplex m n hm hn
  have _ : Finite C.Corner := inferInstanceAs (Finite (Σ _ : Fin m × Fin n, Fin 4))
  rw [C.linkDegree_eq_sideCount_rev_add_sideCount, C.sideCount_def, C.sideCount_def, ← Nat.card_sum]
  let gIdx : Bool × (Fin m × Fin n) × Bool → Bool × (Fin m × Fin n) := fun d ↦ (d.1, d.2.1)
  let eqv1 : ({c : C.Corner // C.outgoing c = C.graph.rev e} ⊕
      {c : C.Corner // C.outgoing c = e}) ≃ {c : C.Corner // gIdx (C.outgoing c) = gIdx e} :=
    { toFun := fun s ↦ match s with
        | .inl ⟨c, hc⟩ => ⟨c, by rw [hc]⟩
        | .inr ⟨c, hc⟩ => ⟨c, by rw [hc]⟩
      invFun := fun ⟨c, hc⟩ ↦
        if h : (C.outgoing c).2.2 = e.2.2 then
          .inr ⟨c, by
            rcases ho : C.outgoing c with ⟨b1, p1, d1⟩
            rcases e with ⟨b2, p2, d2⟩
            obtain ⟨rfl, rfl⟩ : b1 = b2 ∧ p1 = p2 := by simpa [gIdx, ho] using hc
            have h3 : d1 = d2 := by simpa [ho] using h
            subst h3; rfl⟩
        else
          .inl ⟨c, by
            rcases ho : C.outgoing c with ⟨b1, p1, d1⟩
            rcases e with ⟨b2, p2, d2⟩
            obtain ⟨rfl, rfl⟩ : b1 = b2 ∧ p1 = p2 := by simpa [gIdx, ho] using hc
            have h3 : d1 = !d2 := by
              have hne : d1 ≠ d2 := by simpa [ho] using h
              cases d1 <;> cases d2 <;> simp_all
            subst h3; rfl⟩
      left_inv := fun s ↦ by
        rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
        · have hne : (C.outgoing c).2.2 ≠ e.2.2 := by
            rw [hc]; rcases e with ⟨_, _, b⟩; cases b <;> intro h <;> cases h
          simp [hne]
        · have heq : (C.outgoing c).2.2 = e.2.2 := by rw [hc]
          simp [heq]
      right_inv := fun ⟨c, hc⟩ ↦ by by_cases h : (C.outgoing c).2.2 = e.2.2 <;> simp [h] }
  let eqv2 : {c : C.Corner // gIdx (C.outgoing c) = gIdx e} ≃ Bool :=
    { toFun := fun ⟨c, _⟩ ↦ (kleinGridCornerEquiv hm hn c).2
      invFun := fun b ↦ ⟨(kleinGridCornerEquiv hm hn).symm (gIdx e, b), by
        have h := kleinGridCornerEquiv_fst hm hn ((kleinGridCornerEquiv hm hn).symm (gIdx e, b))
        rw [Equiv.apply_symm_apply] at h; exact h.symm⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
        have h := (kleinGridCornerEquiv_fst hm hn c).trans hc
        have hpair : kleinGridCornerEquiv hm hn c = (gIdx e, (kleinGridCornerEquiv hm hn c).2) :=
          Prod.ext h rfl
        change (kleinGridCornerEquiv hm hn).symm (gIdx e, (kleinGridCornerEquiv hm hn c).2) = c
        rw [← hpair, Equiv.symm_apply_apply]
      right_inv := fun b ↦ by simp }
  rw [Nat.card_congr (eqv1.trans eqv2), Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma kleinGridSerreGraph_connected {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (kleinGridSerreGraph m n hm hn).Connected := by
  let Γ := kleinGridSerreGraph m n hm hn
  let _ : Quiver Γ.V := Γ.toQuiver
  let i₀ : Fin m := ⟨0, by omega⟩; let j₀ : Fin n := ⟨0, by omega⟩
  refine Γ.connected_iff.mpr ⟨⟨(i₀, j₀)⟩, Γ.preconnected_of_forall_nonempty_path (i₀, j₀) ?_⟩
  rintro ⟨i, j⟩
  have hrow : ∀ (a : ℕ) (ha : a < m), Nonempty (Γ.Path (i₀, j₀) (⟨a, ha⟩, j₀)) := by
    intro a; induction a with
    | zero => intro _; exact ⟨.nil⟩
    | succ a ih =>
      intro ha; obtain ⟨p⟩ := ih (Nat.lt_of_succ_lt ha)
      let e : Γ.E := (false, (⟨a, Nat.lt_of_succ_lt ha⟩, j₀), true)
      have htgt : Γ.tgt e = (⟨a + 1, ha⟩, j₀) := by
        change kleinGridSrc hm (false, (⟨a, Nat.lt_of_succ_lt ha⟩, j₀), false) = (⟨a + 1, ha⟩, j₀)
        dsimp only [kleinGridSrc]; rw [dite_eq_left ha]
      let step : @Quiver.Hom Γ.V Γ.toQuiver (⟨a, Nat.lt_of_succ_lt ha⟩, j₀) (⟨a + 1, ha⟩, j₀) :=
        ⟨e, rfl, htgt⟩
      exact ⟨p.comp step.toPath⟩
  have hcol : ∀ (x : Fin m) (b : ℕ) (hb : b < n), Nonempty (Γ.Path (x, j₀) (x, ⟨b, hb⟩)) := by
    intro x b; induction b with
    | zero => intro _; exact ⟨.nil⟩
    | succ b ih =>
      intro hb; obtain ⟨p⟩ := ih (Nat.lt_of_succ_lt hb)
      let e : Γ.E := (true, (x, ⟨b, Nat.lt_of_succ_lt hb⟩), true)
      have htgt : Γ.tgt e = (x, ⟨b + 1, hb⟩) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        change (x, finRotate (k + 1) ⟨b, Nat.lt_of_succ_lt hb⟩) = (x, ⟨b + 1, hb⟩)
        rw [finRotate_of_lt (by omega)]
      let step : @Quiver.Hom Γ.V Γ.toQuiver (x, ⟨b, Nat.lt_of_succ_lt hb⟩) (x, ⟨b + 1, hb⟩) :=
        ⟨e, rfl, htgt⟩
      exact ⟨p.comp step.toPath⟩
  exact ⟨(hrow i.1 i.2).some.comp (hcol i j.1 j.2).some⟩

private lemma finRotate4_symm_vals :
    (finRotate 4).symm (0 : Fin 4) = 3 ∧ (finRotate 4).symm (1 : Fin 4) = 0 ∧
      (finRotate 4).symm (3 : Fin 4) = 2 := by decide

private lemma kleinGridComplex_hasSurfaceLink {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Fin m × Fin n) : (kleinGridComplex m n hm hn).HasSurfaceLink v := by
  let C := kleinGridComplex m n hm hn
  have _ : Finite C.Face := inferInstanceAs (Finite (Fin m × Fin n))
  rw [C.hasSurfaceLink_iff]
  refine ⟨inferInstance, ?_, .inl fun e _ ↦ kleinGridComplex_linkDegree hm hn e⟩
  rcases v with ⟨i, j⟩
  let L := C.vertexLink (i, j); let _ : Quiver L.V := L.toQuiver
  let j' : Fin n := (finRotate n).symm j
  let eE : L.V := ⟨(false, (i, j), true), rfl⟩
  let eN : L.V := ⟨(true, (i, j), true), rfl⟩
  let eS : L.V := ⟨(true, (i, j'), false), by
    change (i, finRotate n j') = (i, j); rw [Equiv.apply_symm_apply]⟩
  let wVal : Bool × (Fin m × Fin n) × Bool :=
    if 0 < i.1 then (false, (⟨i.1 - 1, by omega⟩, j), false)
    else (false, (⟨m - 1, by omega⟩, j.rev), false)
  have hwSrc : C.graph.src wVal = (i, j) := by
    by_cases hi : 0 < i.1
    · have ha : i.1 - 1 + 1 < m := by omega
      change kleinGridSrc hm wVal = (i, j)
      dsimp only [wVal]; rw [ite_eq_left hi]; dsimp only [kleinGridSrc]; rw [dite_eq_left ha]
      have hfin : (⟨i.1 - 1 + 1, ha⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hfin]
    · have ha : ¬ (m - 1 + 1 < m) := by omega
      change kleinGridSrc hm wVal = (i, j)
      dsimp only [wVal]; rw [ite_eq_right hi]; dsimp only [kleinGridSrc]
      rw [dite_eq_right ha, Fin.rev_rev]
      have hfin : (⟨0, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hfin]
  let eW : L.V := ⟨wVal, hwSrc⟩
  obtain ⟨hr0, hr1, hr3⟩ := finRotate4_symm_vals
  have hcv0 : C.cornerVertex ⟨(i, j), (0 : Fin 4)⟩ = (i, j) := by
    rw [← C.src_outgoing, C.outgoing_def]
  have hEN : Nonempty (L.Path eE eN) :=
    C.nonempty_vertexLink_path ⟨⟨(i, j), (0 : Fin 4)⟩, hcv0⟩
      (by rw [C.outgoing_def])
      (by
        rw [C.incoming_def]
        change (true, (i, j), true) = C.graph.rev (kleinGridSideFn hm hn (i, j)
          ((finRotate 4).symm 0))
        rw [hr0]; rfl)
  have hcv3 : C.cornerVertex ⟨(i, j'), (3 : Fin 4)⟩ = (i, j) := by
    rw [← C.src_outgoing, C.outgoing_def]; exact eS.2
  have hSE : Nonempty (L.Path eS eE) :=
    C.nonempty_vertexLink_path ⟨⟨(i, j'), (3 : Fin 4)⟩, hcv3⟩
      (by rw [C.outgoing_def])
      (by
        rw [C.incoming_def]
        change (false, (i, j), true) = C.graph.rev (kleinGridSideFn hm hn (i, j')
          ((finRotate 4).symm 3))
        rw [hr3]
        change (false, (i, j), true) = (false, (i, finRotate n j'), true)
        rw [Equiv.apply_symm_apply])
  have hES : Nonempty (L.Path eE eS) := ⟨hSE.some.reverse⟩
  have hEW : Nonempty (L.Path eE eW) := by
    by_cases hi : 0 < i.1
    · have ha : i.1 - 1 + 1 < m := by omega
      have hout : C.outgoing ⟨(⟨i.1 - 1, by omega⟩, j), (1 : Fin 4)⟩ = eN.1 := by
        rw [C.outgoing_def]
        change kleinGridSideFn hm hn (⟨i.1 - 1, by omega⟩, j) 1 = (true, (i, j), true)
        dsimp only [kleinGridSideFn]; rw [dite_eq_left ha]
        exact congrArg (fun x : Fin m ↦ (true, (x, j), true)) (Fin.ext (by dsimp; omega))
      have hcv : C.cornerVertex ⟨(⟨i.1 - 1, by omega⟩, j), (1 : Fin 4)⟩ = (i, j) := by
        rw [← C.src_outgoing, hout]
      have hNW : Nonempty (L.Path eN eW) :=
        C.nonempty_vertexLink_path ⟨⟨(⟨i.1 - 1, by omega⟩, j), (1 : Fin 4)⟩, hcv⟩ hout.symm
          (by
            rw [C.incoming_def]
            change wVal = C.graph.rev (kleinGridSideFn hm hn (⟨i.1 - 1, by omega⟩, j)
              ((finRotate 4).symm 1))
            rw [hr1]; dsimp only [wVal]; rw [ite_eq_left hi]; rfl)
      exact ⟨hEN.some.comp hNW.some⟩
    · have ha : ¬ (m - 1 + 1 < m) := by omega
      have hrot_rev : (finRotate n j.rev).rev = j' := rev_finRotate_rev j
      have hout : C.outgoing ⟨(⟨m - 1, by omega⟩, j.rev), (1 : Fin 4)⟩ = eS.1 := by
        rw [C.outgoing_def]
        change kleinGridSideFn hm hn (⟨m - 1, by omega⟩, j.rev) 1 = (true, (i, j'), false)
        dsimp only [kleinGridSideFn]; rw [dite_eq_right ha, hrot_rev]
        exact congrArg (fun x : Fin m ↦ (true, (x, j'), false)) (Fin.ext (by dsimp; omega))
      have hcv : C.cornerVertex ⟨(⟨m - 1, by omega⟩, j.rev), (1 : Fin 4)⟩ = (i, j) := by
        rw [← C.src_outgoing, hout]; exact eS.2
      have hSW : Nonempty (L.Path eS eW) :=
        C.nonempty_vertexLink_path ⟨⟨(⟨m - 1, by omega⟩, j.rev), (1 : Fin 4)⟩, hcv⟩ hout.symm
          (by
            rw [C.incoming_def]
            change wVal = C.graph.rev (kleinGridSideFn hm hn (⟨m - 1, by omega⟩, j.rev)
              ((finRotate 4).symm 1))
            rw [hr1]; dsimp only [wVal]; rw [ite_eq_right hi]; rfl)
      exact ⟨hES.some.comp hSW.some⟩
  refine L.connected_iff.mpr ⟨⟨eE⟩, L.preconnected_of_forall_nonempty_path eE ?_⟩
  rintro ⟨⟨hv, ⟨a, b⟩, dir⟩, hsrc⟩
  cases hv <;> cases dir
  · have hEq : (⟨(false, (a, b), false), hsrc⟩ : L.V) = eW := by
      apply Subtype.ext
      change (false, (a, b), false) = wVal
      change kleinGridSrc hm (false, (a, b), false) = (i, j) at hsrc
      dsimp only [kleinGridSrc] at hsrc
      by_cases ha : a.1 + 1 < m
      · rw [dite_eq_left ha] at hsrc
        have hi : 0 < i.1 := by
          have := congrArg (fun p : Fin m × Fin n ↦ p.1.1) hsrc; dsimp only at this; omega
        dsimp only [wVal]; rw [ite_eq_left hi]
        have hab : b = j := congrArg Prod.snd hsrc
        have ha_eq : a = ⟨i.1 - 1, by omega⟩ := by
          have := congrArg (fun p : Fin m × Fin n ↦ p.1.1) hsrc
          exact Fin.ext (by dsimp only at this ⊢; omega)
        rw [ha_eq, hab]
      · rw [dite_eq_right ha] at hsrc
        have hi : ¬ 0 < i.1 := by
          have := congrArg (fun p : Fin m × Fin n ↦ p.1.1) hsrc; dsimp only at this; omega
        dsimp only [wVal]; rw [ite_eq_right hi]
        have hab : b = j.rev := by
          have := congrArg Prod.snd hsrc; dsimp only at this; rw [← this, Fin.rev_rev]
        have ha_eq : a = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha_eq, hab]
    exact hEq ▸ hEW
  · have hEq : (⟨(false, (a, b), true), hsrc⟩ : L.V) = eE := by
      apply Subtype.ext
      have hp : (a, b) = (i, j) := hsrc
      exact congrArg (fun p ↦ (false, p, true)) hp
    exact hEq ▸ ⟨.nil⟩
  · have hEq : (⟨(true, (a, b), false), hsrc⟩ : L.V) = eS := by
      apply Subtype.ext
      have hp : (a, finRotate n b) = (i, j) := hsrc
      have ha : a = i := congrArg Prod.fst hp
      have hb : b = j' := ((finRotate n).eq_symm_apply).mpr (congrArg Prod.snd hp)
      exact congrArg (fun p ↦ (true, p, false)) (Prod.ext ha hb)
    exact hEq ▸ hES
  · have hEq : (⟨(true, (a, b), true), hsrc⟩ : L.V) = eN := by
      apply Subtype.ext
      have hp : (a, b) = (i, j) := hsrc
      exact congrArg (fun p ↦ (true, p, true)) hp
    exact hEq ▸ hEN

/-- The canonical closed 2-cell Klein bottle surface model of the $m \times n$ grid graph
$\mathcal{K}_{m,n}$ for all $m \ge 2$ and $n \ge 2$, with vertex set `Fin m × Fin n`, dart set
`Bool × (Fin m × Fin n) × Bool` (faithfully keeping parallel vertical edges when `n = 2`), and
$mn$ four-sided faces. -/
@[expose] def kleinGridSurfaceModel (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    TauCeti.SurfaceModel.{0, 0, 0} where
  graph :=
    { V := Fin m × Fin n
      E := Bool × (Fin m × Fin n) × Bool
      src := fun d ↦ match d with
        | (false, (i, j), true) => (i, j)
        | (false, (i, j), false) =>
            if h : i.1 + 1 < m then (⟨i.1 + 1, by exact h⟩, j) else (⟨0, by omega⟩, j.rev)
        | (true, (i, j), true) => (i, j)
        | (true, (i, j), false) => (i, finRotate n j)
      rev := fun d ↦ (d.1, d.2.1, !d.2.2)
      rev_rev := by intro d; rcases d with ⟨_, _, _⟩; simp
      rev_ne := by intro d; rcases d with ⟨_, _, b⟩; cases b <;> simp }
  Face := Fin m × Fin n
  sides _ := 4
  sides_pos := by intro _; decide
  side f k :=
    let (i, j) := f
    match k with
    | 0 => (false, (i, j), true)
    | 1 =>
        if h : i.1 + 1 < m then (true, (⟨i.1 + 1, by exact h⟩, j), true)
        else (true, (⟨0, by omega⟩, (finRotate n j).rev), false)
    | 2 => (false, (i, finRotate n j), false)
    | 3 => (true, (i, j), false)
  tgt_side := by exact kleinGridSideFn_tgt_side hm hn
  finite_face := inferInstanceAs (Finite (Fin m × Fin n))
  connected := by exact kleinGridSerreGraph_connected hm hn
  hasSurfaceLink := by exact kleinGridComplex_hasSurfaceLink hm hn

@[simp, grind =]
theorem kleinGridSurfaceModel_sides (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : (kleinGridSurfaceModel m n hm hn).Face) :
    (kleinGridSurfaceModel m n hm hn).sides f = 4 := rfl

/-- Corner vertices of an internal face `(i, j)` (`i.1 + 1 < m`) in `kleinGridSurfaceModel`. -/
theorem kleinGridSurfaceModel_cornerVertex_of_lt {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i : Fin m} (hi : i.1 + 1 < m) (j : Fin n) :
    (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (0 : Fin 4)⟩ = (i, j) ∧
      (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (1 : Fin 4)⟩ = (⟨i.1 + 1, hi⟩, j) ∧
      (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (2 : Fin 4)⟩ =
        (⟨i.1 + 1, hi⟩, finRotate n j) ∧
      (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (3 : Fin 4)⟩ =
        (i, finRotate n j) := by
  let S := kleinGridSurfaceModel m n hm hn
  refine ⟨by rw [← S.src_outgoing, S.outgoing_def]; rfl, ?_, ?_,
    by rw [← S.src_outgoing, S.outgoing_def]; rfl⟩
  · rw [← S.src_outgoing, S.outgoing_def]
    change kleinGridSrc hm (kleinGridSideFn hm hn (i, j) 1) = _
    dsimp only [kleinGridSideFn, kleinGridSrc]; rw [dite_eq_left hi]
  · rw [← S.src_outgoing, S.outgoing_def]
    change kleinGridSrc hm (kleinGridSideFn hm hn (i, j) 2) = _
    dsimp only [kleinGridSideFn, kleinGridSrc]; rw [dite_eq_left hi]

/-- Corner vertices of a twisted seam face `(i, j)` (`i.1 + 1 = m`) in `kleinGridSurfaceModel`. -/
theorem kleinGridSurfaceModel_cornerVertex_of_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i : Fin m} (hi : i.1 + 1 = m) (j : Fin n) :
    (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (0 : Fin 4)⟩ = (i, j) ∧
      (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (1 : Fin 4)⟩ =
        (⟨0, by omega⟩, j.rev) ∧
      (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (2 : Fin 4)⟩ =
        (⟨0, by omega⟩, (finRotate n j).rev) ∧
      (kleinGridSurfaceModel m n hm hn).cornerVertex ⟨(i, j), (3 : Fin 4)⟩ =
        (i, finRotate n j) := by
  let S := kleinGridSurfaceModel m n hm hn; have hnot : ¬ (i.1 + 1 < m) := by omega
  refine ⟨by rw [← S.src_outgoing, S.outgoing_def]; rfl, ?_, ?_,
    by rw [← S.src_outgoing, S.outgoing_def]; rfl⟩
  · rw [← S.src_outgoing, S.outgoing_def]
    change kleinGridSrc hm (kleinGridSideFn hm hn (i, j) 1) = _
    dsimp only [kleinGridSideFn, kleinGridSrc]
    rw [dite_eq_right hnot]; exact congrArg (Prod.mk _) (finRotate_rev j)
  · rw [← S.src_outgoing, S.outgoing_def]
    change kleinGridSrc hm (kleinGridSideFn hm hn (i, j) 2) = _
    dsimp only [kleinGridSideFn, kleinGridSrc]; rw [dite_eq_right hnot]

/-- The Klein bottle grid surface model `kleinGridSurfaceModel m n hm hn` has `2 * (m * n)`
geometric edges for all `m ≥ 2` and `n ≥ 2` (including `n = 2`). -/
@[simp, grind =]
theorem kleinGridSurfaceModel_natCard_geomEdge (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Nat.card (kleinGridSurfaceModel m n hm hn).graph.GeomEdge = 2 * (m * n) := by
  have hdart := (kleinGridSurfaceModel m n hm hn).natCard_dart_eq_two_mul_geomEdge
  have hE : Nat.card (kleinGridSurfaceModel m n hm hn).graph.E = 4 * (m * n) := by
    change Nat.card (Bool × (Fin m × Fin n) × Bool) = 4 * (m * n)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, Nat.card_fin, Nat.card_fin]; ring
  omega

/-- The Klein bottle grid surface model `kleinGridSurfaceModel m n hm hn` is closed. -/
theorem kleinGridSurfaceModel_isClosed (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (kleinGridSurfaceModel m n hm hn).IsClosed :=
  isClosed_iff_forall_linkDegree_eq_two.mpr (kleinGridComplex_linkDegree hm hn)

/-- The Klein bottle grid surface model has Euler characteristic `0`. -/
@[simp, grind =]
theorem kleinGridSurfaceModel_eulerChar (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (kleinGridSurfaceModel m n hm hn).eulerChar = 0 := by
  rw [(kleinGridSurfaceModel m n hm hn).eulerChar_def, kleinGridSurfaceModel_natCard_geomEdge]
  have hV : Nat.card (kleinGridSurfaceModel m n hm hn).graph.V = m * n := by
    change Nat.card (Fin m × Fin n) = m * n; rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hF : Nat.card (kleinGridSurfaceModel m n hm hn).Face = m * n := by
    change Nat.card (Fin m × Fin n) = m * n; rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  rw [hV, hF]; omega

/-- The Klein bottle grid surface model is nonorientable for all `m ≥ 2` and `n ≥ 2`. -/
theorem not_isOrientable_kleinGridSurfaceModel (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ (kleinGridSurfaceModel m n hm hn).IsOrientable := by
  let S := kleinGridSurfaceModel m n hm hn
  rw [S.isOrientable_iff]; rintro ⟨σ, hσ⟩
  have hopp : ∀ (c₁ c₂ : S.Corner), c₁ ≠ c₂ → S.outgoing c₂ = S.graph.rev (S.outgoing c₁) →
      σ c₂.1 = σ c₁.1 := fun c₁ c₂ hne hout ↦ by
    have hor := hσ c₁ c₂ hne (by rw [hout, S.graph.toGeomEdge_rev])
    cases h1 : σ c₁.1 <;> cases h2 : σ c₂.1
    · rfl
    · rw [S.orientedSide_of_eq_true h2, S.orientedSide_of_eq_false h1, S.graph.rev_rev, hout] at hor
      exact (S.graph.rev_ne _ hor).elim
    · rw [S.orientedSide_of_eq_false h2, S.orientedSide_of_eq_true h1, hout, S.graph.rev_rev] at hor
      exact (S.graph.rev_ne _ hor.symm).elim
    · rfl
  have hhoriz : ∀ (a : ℕ) (ha : a + 1 < m) (j : Fin n),
      σ (⟨a + 1, ha⟩, j) = σ (⟨a, Nat.lt_of_succ_lt ha⟩, j) := fun a ha j ↦ by
    let c₁ : S.Corner := ⟨(⟨a, Nat.lt_of_succ_lt ha⟩, j), (1 : Fin 4)⟩
    let c₂ : S.Corner := ⟨(⟨a + 1, ha⟩, j), (3 : Fin 4)⟩
    refine hopp c₁ c₂ (fun h ↦
      absurd (eq_of_heq (Sigma.mk.inj_iff.mp h).2 : (1 : Fin 4) = 3) (by decide)) ?_
    rw [S.outgoing_def, S.outgoing_def]
    change kleinGridSideFn hm hn (⟨a + 1, ha⟩, j) 3 =
      (kleinGridSerreGraph m n hm hn).rev (kleinGridSideFn hm hn (⟨a, _⟩, j) 1)
    dsimp only [kleinGridSideFn, kleinGridSerreGraph]; rw [dite_eq_left ha]; rfl
  have hrow0 : ∀ (a : ℕ) (ha : a < m),
      σ (⟨a, ha⟩, ⟨0, by omega⟩) = σ (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro a; induction a with
    | zero => intro _; rfl
    | succ a ih => intro ha; exact (hhoriz a ha ⟨0, by omega⟩).trans (ih (Nat.lt_of_succ_lt ha))
  have hvert : ∀ (b : ℕ) (hb : b + 1 < n),
      σ (⟨0, by omega⟩, ⟨b + 1, hb⟩) = σ (⟨0, by omega⟩, ⟨b, Nat.lt_of_succ_lt hb⟩) := fun b hb ↦ by
    have hrot : finRotate n ⟨b, Nat.lt_of_succ_lt hb⟩ = ⟨b + 1, hb⟩ := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact finRotate_of_lt (by omega)
    let i₀ : Fin m := ⟨0, by omega⟩
    let c₁ : S.Corner := ⟨(i₀, ⟨b + 1, hb⟩), (0 : Fin 4)⟩
    let c₂ : S.Corner := ⟨(i₀, ⟨b, Nat.lt_of_succ_lt hb⟩), (2 : Fin 4)⟩
    refine (hopp c₁ c₂ (fun h ↦
      absurd (eq_of_heq (Sigma.mk.inj_iff.mp h).2 : (0 : Fin 4) = 2) (by decide)) ?_).symm
    rw [S.outgoing_def, S.outgoing_def]
    change kleinGridSideFn hm hn (i₀, ⟨b, Nat.lt_of_succ_lt hb⟩) 2 =
      (kleinGridSerreGraph m n hm hn).rev (kleinGridSideFn hm hn (i₀, ⟨b + 1, hb⟩) 0)
    dsimp only [kleinGridSideFn, kleinGridSerreGraph]; rw [hrot]; rfl
  have hcol0 : ∀ (b : ℕ) (hb : b < n),
      σ (⟨0, by omega⟩, ⟨b, hb⟩) = σ (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro b; induction b with
    | zero => intro _; rfl
    | succ b ih => intro hb; exact (hvert b hb).trans (ih (Nat.lt_of_succ_lt hb))
  let b₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := (finRotate n b₀).rev
  let c₁ : S.Corner := ⟨(⟨m - 1, by omega⟩, b₀), (1 : Fin 4)⟩
  let c₂ : S.Corner := ⟨(⟨0, by omega⟩, j₁), (3 : Fin 4)⟩
  have hne : c₁ ≠ c₂ := fun h ↦
    absurd (eq_of_heq (Sigma.mk.inj_iff.mp h).2 : (1 : Fin 4) = 3) (by decide)
  have hout_eq : S.outgoing c₁ = S.outgoing c₂ := by
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    rw [S.outgoing_def, S.outgoing_def]
    change kleinGridSideFn hm hn (⟨m - 1, by omega⟩, b₀) 1 =
      kleinGridSideFn hm hn (⟨0, by omega⟩, j₁) 3
    dsimp only [kleinGridSideFn]; rw [dite_eq_right hnot]
  have hor := hσ c₁ c₂ hne (congrArg S.graph.toGeomEdge hout_eq)
  have hsame : σ c₂.1 = σ c₁.1 := (hcol0 j₁.1 j₁.2).trans (hrow0 (m - 1) (by omega)).symm
  cases hs : σ c₁.1
  · rw [S.orientedSide_of_eq_false (hsame.trans hs), S.orientedSide_of_eq_false hs,
      S.graph.rev_rev, hout_eq] at hor
    exact S.graph.rev_ne _ hor
  · rw [S.orientedSide_of_eq_true (hsame.trans hs), S.orientedSide_of_eq_true hs, hout_eq] at hor
    exact S.graph.rev_ne _ hor.symm

/-- The Klein bottle grid surface model has nonorientable combinatorial genus `2`. -/
@[simp, grind =]
theorem kleinGridSurfaceModel_genus (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (kleinGridSurfaceModel m n hm hn).genus = 2 := by
  have h := genus_of_not_isOrientable (kleinGridSurfaceModel_isClosed m n hm hn)
    (not_isOrientable_kleinGridSurfaceModel m n hm hn)
  rw [kleinGridSurfaceModel_eulerChar] at h; omega

/-! ### 3. Canonical `SimpleGraph.SurfaceEmbedding` of $\mathcal{K}_{4,4}$ -/

private lemma k44_adj_horiz {i : Fin 4} (hi : i.1 < 3) (j : Fin 4) :
    kleinGridGraph44.Adj (i, j) (i + 1, j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hi (by decide) | decide

private lemma k44_adj_vert (i j : Fin 4) : kleinGridGraph44.Adj (i, j) (i, j + 1) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma k44_adj_twist (j : Fin 4) : kleinGridGraph44.Adj (3, j) (0, j.rev) := by
  fin_cases j <;> decide

private lemma k44_adj_rev_vert (j : Fin 4) : kleinGridGraph44.Adj (0, j.rev) (0, (j + 1).rev) := by
  fin_cases j <;> decide

private abbrev k44SideFn (f : Fin 4 × Fin 4) (k : Fin 4) : kleinGridGraph44.Dart :=
  let (i, j) := f
  if hi : i.1 < 3 then
    match k with
    | 0 => ⟨((i, j), (i + 1, j)), by exact k44_adj_horiz hi j⟩
    | 1 => ⟨((i + 1, j), (i + 1, j + 1)), by exact k44_adj_vert (i + 1) j⟩
    | 2 => (⟨((i, j + 1), (i + 1, j + 1)), by exact k44_adj_horiz hi (j + 1)⟩ :
        kleinGridGraph44.Dart).symm
    | 3 => (⟨((i, j), (i, j + 1)), by exact k44_adj_vert i j⟩ : kleinGridGraph44.Dart).symm
  else
    match k with
    | 0 => ⟨((3, j), (0, j.rev)), by exact k44_adj_twist j⟩
    | 1 => ⟨((0, j.rev), (0, (j + 1).rev)), by exact k44_adj_rev_vert j⟩
    | 2 => (⟨((3, j + 1), (0, (j + 1).rev)), by exact k44_adj_twist (j + 1)⟩ :
        kleinGridGraph44.Dart).symm
    | 3 => (⟨((3, j), (3, j + 1)), by exact k44_adj_vert 3 j⟩ : kleinGridGraph44.Dart).symm

private lemma k44SideFn_tgt_side (f : Fin 4 × Fin 4) (k : Fin 4) :
    (k44SideFn f k).snd = (k44SideFn f (finRotate 4 k)).fst := by
  rcases f with ⟨i, j⟩
  by_cases hi : i.1 < 3
  · fin_cases k <;> simp [k44SideFn, hi]
  · have hi3 : i = 3 := Fin.ext (by omega)
    subst hi3; fin_cases k <;> simp [k44SideFn]

private abbrev C44Complex : TauCeti.PolygonalComplex.{0, 0, 0} :=
  kleinGridComplex 4 4 (by decide) (by decide)

private lemma c44_adj_src_tgt (d : Bool × (Fin 4 × Fin 4) × Bool) :
    kleinGridGraph44.Adj (C44Complex.graph.src d) (C44Complex.graph.tgt d) := by
  rcases d with ⟨hv, ⟨i, j⟩, dir⟩
  cases hv <;> cases dir <;> fin_cases i <;> fin_cases j <;> decide

private def s44DartToGraphDart (d : Bool × (Fin 4 × Fin 4) × Bool) : kleinGridGraph44.Dart :=
  ⟨(C44Complex.graph.src d, C44Complex.graph.tgt d), c44_adj_src_tgt d⟩

private def graphDartToS44Dart (d : kleinGridGraph44.Dart) : Bool × (Fin 4 × Fin 4) × Bool :=
  if d.fst.1 = d.snd.1 then
    if d.fst.2 + 1 = d.snd.2 then (true, d.fst, true) else (true, d.snd, false)
  else if (d.fst.1.1 + 1 < 4 ∧ d.fst.1 + 1 = d.snd.1) ∨ (d.fst.1 = 3 ∧ d.snd.1 = 0) then
    (false, d.fst, true)
  else (false, d.snd, false)

private def s44DartEquiv : (Bool × (Fin 4 × Fin 4) × Bool) ≃ kleinGridGraph44.Dart where
  toFun := s44DartToGraphDart
  invFun := graphDartToS44Dart
  left_inv d := by
    rcases d with ⟨hv, ⟨i, j⟩, dir⟩
    cases hv <;> cases dir <;> fin_cases i <;> fin_cases j <;> rfl
  right_inv d := by
    rcases d with ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩; apply SimpleGraph.Dart.ext
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      first | exact absurd hadj (by decide) | rfl

private lemma s44DartEquiv_fst (d : Bool × (Fin 4 × Fin 4) × Bool) :
    (s44DartEquiv d).fst = C44Complex.graph.src d := rfl

private lemma s44DartEquiv_rev (d : Bool × (Fin 4 × Fin 4) × Bool) :
    s44DartEquiv (C44Complex.graph.rev d) = (s44DartEquiv d).symm := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext (C44Complex.graph.src_rev d) (C44Complex.graph.tgt_rev d)

private lemma k44SideFn_eq_s44DartEquiv (f : Fin 4 × Fin 4) (k : Fin 4) :
    k44SideFn f k = s44DartEquiv (C44Complex.side f k) := by
  rcases f with ⟨i, j⟩; apply SimpleGraph.Dart.ext
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private abbrev k44Complex : TauCeti.PolygonalComplex.{0, 0, 0} where
  graph := kleinGridGraph44.toSerreGraph
  Face := Fin 4 × Fin 4
  sides _ := 4
  sides_pos _ := by decide
  side := k44SideFn
  tgt_side := k44SideFn_tgt_side

private lemma k44Complex_sideCount_eq (d : Bool × (Fin 4 × Fin 4) × Bool) :
    k44Complex.sideCount (show k44Complex.graph.E from s44DartEquiv d) =
      C44Complex.sideCount d := by
  rw [k44Complex.sideCount_def, C44Complex.sideCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun c ↦ ?_)
  rw [k44Complex.outgoing_def, C44Complex.outgoing_def]
  change k44SideFn c.1 c.2 = s44DartEquiv d ↔ C44Complex.side c.1 c.2 = d
  rw [k44SideFn_eq_s44DartEquiv]; exact s44DartEquiv.apply_eq_iff_eq

private lemma k44Complex_linkDegree_eq_two (e : k44Complex.graph.E) :
    k44Complex.linkDegree e = 2 := by
  have _ : Finite k44Complex.Corner := inferInstanceAs (Finite (Σ _ : Fin 4 × Fin 4, Fin 4))
  have _ : Finite C44Complex.Corner := inferInstanceAs (Finite (Σ _ : Fin 4 × Fin 4, Fin 4))
  let d : Bool × (Fin 4 × Fin 4) × Bool := s44DartEquiv.symm e
  have he : e = (show k44Complex.graph.E from s44DartEquiv d) :=
    (s44DartEquiv.apply_symm_apply e).symm
  rw [he, k44Complex.linkDegree_eq_sideCount_rev_add_sideCount]
  have hrev : k44Complex.graph.rev (show k44Complex.graph.E from s44DartEquiv d) =
      (show k44Complex.graph.E from s44DartEquiv (C44Complex.graph.rev d)) :=
    (s44DartEquiv_rev d).symm
  rw [hrev, k44Complex_sideCount_eq, k44Complex_sideCount_eq,
    ← C44Complex.linkDegree_eq_sideCount_rev_add_sideCount]
  exact kleinGridComplex_linkDegree (by decide) (by decide) d

private lemma k44Complex_hasSurfaceLink (v : k44Complex.graph.V) : k44Complex.HasSurfaceLink v := by
  have _ : Finite k44Complex.Face := inferInstanceAs (Finite (Fin 4 × Fin 4))
  let v' : C44Complex.graph.V := v
  obtain ⟨_, hconn, _⟩ := (C44Complex.hasSurfaceLink_iff v').mp
    (kleinGridComplex_hasSurfaceLink (by decide) (by decide) v')
  rw [k44Complex.hasSurfaceLink_iff]
  refine ⟨inferInstance, ?_, .inl fun e _ ↦ k44Complex_linkDegree_eq_two e⟩
  have hcv : ∀ (f : Fin 4 × Fin 4) (k : Fin 4),
      (k44Complex.cornerVertex ⟨f, k⟩ : Fin 4 × Fin 4) = C44Complex.cornerVertex ⟨f, k⟩ :=
    fun f k ↦ by
      rw [← k44Complex.src_outgoing, ← C44Complex.src_outgoing, k44Complex.outgoing_def,
        C44Complex.outgoing_def]
      change (k44SideFn f k).fst = C44Complex.graph.src (C44Complex.side f k)
      rw [k44SideFn_eq_s44DartEquiv, s44DartEquiv_fst]
  let linkHom : (C44Complex.vertexLink v').Hom (k44Complex.vertexLink v) :=
    { mapV := fun ⟨d, hd⟩ ↦
        ⟨show k44Complex.graph.E from s44DartEquiv d, (s44DartEquiv_fst d).trans hd⟩
      mapE := fun ⟨⟨⟨f, k⟩, hc⟩, b⟩ ↦ (⟨⟨f, k⟩, (hcv f k).trans hc⟩, b)
      map_src := fun ⟨⟨⟨f, k⟩, hc⟩, b⟩ ↦ by
        apply Subtype.ext
        let ck : {c : k44Complex.Corner // k44Complex.cornerVertex c = v} :=
          ⟨⟨f, k⟩, (hcv f k).trans hc⟩
        let cc : {c : C44Complex.Corner // C44Complex.cornerVertex c = v'} := ⟨⟨f, k⟩, hc⟩
        cases b
        · have hL := k44Complex.vertexLink_src_false ck
          have hR := C44Complex.vertexLink_src_false cc
          change ((k44Complex.vertexLink v).src (ck, false)).1 =
            s44DartEquiv ((C44Complex.vertexLink v').src (cc, false)).1
          rw [hL, hR, s44DartEquiv_rev, k44Complex.incoming_def, C44Complex.incoming_def]
          exact congrArg SimpleGraph.Dart.symm (k44SideFn_eq_s44DartEquiv f _)
        · have hL := k44Complex.vertexLink_src_true ck
          have hR := C44Complex.vertexLink_src_true cc
          change ((k44Complex.vertexLink v).src (ck, true)).1 =
            s44DartEquiv ((C44Complex.vertexLink v').src (cc, true)).1
          rw [hL, hR, k44Complex.outgoing_def, C44Complex.outgoing_def]
          exact k44SideFn_eq_s44DartEquiv f k
      map_rev := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  refine linkHom.connected_of_surjective ?_ hconn
  rintro ⟨e, he⟩
  refine ⟨⟨s44DartEquiv.symm e, ?_⟩, Subtype.ext (s44DartEquiv.apply_symm_apply e)⟩
  exact (s44DartEquiv_fst (s44DartEquiv.symm e)).symm.trans
    ((congrArg (fun x : kleinGridGraph44.Dart ↦ x.fst)
      (s44DartEquiv.apply_symm_apply e)).trans he)

/-- The canonical closed 2-cell surface embedding of the $4 \times 4$ Klein bottle grid graph
$\mathcal{K}_{4,4}$ with 16 facial 4-cycles on `Fin 4 × Fin 4`. -/
@[expose] def kleinGridEmbedding44 : kleinGridGraph44.SurfaceEmbedding.{0, 0} where
  Face := Fin 4 × Fin 4
  sides _ := 4
  sides_pos := by intro _; decide
  side f k :=
    let (i, j) := f
    if hi : i.1 < 3 then
      match k with
      | 0 => ⟨((i, j), (i + 1, j)), by exact k44_adj_horiz hi j⟩
      | 1 => ⟨((i + 1, j), (i + 1, j + 1)), by exact k44_adj_vert (i + 1) j⟩
      | 2 => (⟨((i, j + 1), (i + 1, j + 1)), by exact k44_adj_horiz hi (j + 1)⟩ :
          kleinGridGraph44.Dart).symm
      | 3 => (⟨((i, j), (i, j + 1)), by exact k44_adj_vert i j⟩ : kleinGridGraph44.Dart).symm
    else
      match k with
      | 0 => ⟨((3, j), (0, j.rev)), by exact k44_adj_twist j⟩
      | 1 => ⟨((0, j.rev), (0, (j + 1).rev)), by exact k44_adj_rev_vert j⟩
      | 2 => (⟨((3, j + 1), (0, (j + 1).rev)), by exact k44_adj_twist (j + 1)⟩ :
          kleinGridGraph44.Dart).symm
      | 3 => (⟨((3, j), (3, j + 1)), by exact k44_adj_vert 3 j⟩ : kleinGridGraph44.Dart).symm
  tgt_side := by exact k44SideFn_tgt_side
  connected := by
    let hom : C44Complex.graph.Hom kleinGridGraph44.toSerreGraph :=
      { mapV := id, mapE := s44DartEquiv, map_src := s44DartEquiv_fst, map_rev := s44DartEquiv_rev }
    exact hom.connected_of_surjective Function.surjective_id
      (kleinGridSerreGraph_connected (by decide) (by decide))
  hasSurfaceLink := by exact k44Complex_hasSurfaceLink
  isClosed := by exact isClosed_iff_forall_linkDegree_eq_two.mpr k44Complex_linkDegree_eq_two

@[simp, grind =]
theorem kleinGridEmbedding44_face : kleinGridEmbedding44.Face = (Fin 4 × Fin 4) := rfl

@[simp, grind =]
theorem kleinGridEmbedding44_sides (f : Fin 4 × Fin 4) : kleinGridEmbedding44.sides f = 4 := rfl

/-- Boundary vertices of an internal face `(i, j)` (`i.1 < 3`) of `kleinGridEmbedding44`. -/
theorem kleinGridEmbedding44_faceVertex_of_lt {i : Fin 4} (hi : i.1 < 3) (j : Fin 4) :
    kleinGridEmbedding44.faceVertex (i, j) (0 : Fin 4) = (i, j) ∧
      kleinGridEmbedding44.faceVertex (i, j) (1 : Fin 4) = (i + 1, j) ∧
      kleinGridEmbedding44.faceVertex (i, j) (2 : Fin 4) = (i + 1, j + 1) ∧
      kleinGridEmbedding44.faceVertex (i, j) (3 : Fin 4) = (i, j + 1) := by
  simp [SimpleGraph.SurfaceEmbedding.faceVertex_def, kleinGridEmbedding44, hi]

/-- Boundary vertices of a twisted seam face `(3, j)` of `kleinGridEmbedding44`. -/
theorem kleinGridEmbedding44_faceVertex_three (j : Fin 4) :
    kleinGridEmbedding44.faceVertex (3, j) (0 : Fin 4) = (3, j) ∧
      kleinGridEmbedding44.faceVertex (3, j) (1 : Fin 4) = (0, j.rev) ∧
      kleinGridEmbedding44.faceVertex (3, j) (2 : Fin 4) = (0, (j + 1).rev) ∧
      kleinGridEmbedding44.faceVertex (3, j) (3 : Fin 4) = (3, j + 1) := by
  simp [SimpleGraph.SurfaceEmbedding.faceVertex_def, kleinGridEmbedding44]

private lemma kleinGridEmbedding44_side_eq (f : Fin 4 × Fin 4) (k : Fin 4) :
    kleinGridEmbedding44.side f k = s44DartEquiv (C44Complex.side f k) :=
  k44SideFn_eq_s44DartEquiv f k

private lemma kleinGridEmbedding44_cornerVertex_eq {hm : 2 ≤ 4} {hn : 2 ≤ 4}
    (f : Fin 4 × Fin 4) (k : Fin 4) :
    kleinGridEmbedding44.toSurfaceModel.cornerVertex ⟨f, k⟩ =
      (kleinGridSurfaceModel 4 4 hm hn).cornerVertex ⟨f, k⟩ := by
  rw [← kleinGridEmbedding44.toSurfaceModel.src_outgoing,
    ← (kleinGridSurfaceModel 4 4 hm hn).src_outgoing,
    kleinGridEmbedding44.toSurfaceModel.outgoing_def,
    (kleinGridSurfaceModel 4 4 hm hn).outgoing_def]
  change (kleinGridEmbedding44.side f k).fst = C44Complex.graph.src (C44Complex.side f k)
  rw [kleinGridEmbedding44_side_eq, s44DartEquiv_fst]

/-- The canonical Klein bottle embedding of $\mathcal{K}_{4,4}$ is strong (every face boundary is
a simple 4-cycle). -/
theorem kleinGridEmbedding44_isStrong : kleinGridEmbedding44.IsStrong := by
  rw [SimpleGraph.SurfaceEmbedding.isStrong_iff]
  rintro ⟨i, j⟩
  refine ⟨by rw [kleinGridEmbedding44_sides]; decide, fun a b hab ↦ ?_⟩
  change (k44SideFn (i, j) a).fst = (k44SideFn (i, j) b).fst at hab
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd hab (by decide)

/-- The canonical Klein bottle embedding of $\mathcal{K}_{4,4}$ is nonorientable. -/
theorem not_isOrientable_kleinGridEmbedding44 : ¬ kleinGridEmbedding44.IsOrientable := by
  rw [SimpleGraph.SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  rintro ⟨σ, hσ⟩
  let S44 := kleinGridSurfaceModel 4 4 (by decide) (by decide)
  refine not_isOrientable_kleinGridSurfaceModel 4 4 (by decide) (by decide) ?_
  rw [S44.isOrientable_iff]
  refine ⟨fun f ↦ σ f, fun ⟨f₁, k₁⟩ ⟨f₂, k₂⟩ hne hgeom ↦ ?_⟩
  let ΦS := kleinGridEmbedding44.toSurfaceModel
  let c₁' : ΦS.Corner := ⟨f₁, k₁⟩; let c₂' : ΦS.Corner := ⟨f₂, k₂⟩
  have hout1 : (ΦS.outgoing c₁' : kleinGridGraph44.Dart) =
      s44DartEquiv (S44.outgoing ⟨f₁, k₁⟩) := by
    rw [ΦS.outgoing_def, S44.outgoing_def]; exact kleinGridEmbedding44_side_eq f₁ k₁
  have hout2 : (ΦS.outgoing c₂' : kleinGridGraph44.Dart) =
      s44DartEquiv (S44.outgoing ⟨f₂, k₂⟩) := by
    rw [ΦS.outgoing_def, S44.outgoing_def]; exact kleinGridEmbedding44_side_eq f₂ k₂
  have hgeom' : ΦS.graph.toGeomEdge (ΦS.outgoing c₁') = ΦS.graph.toGeomEdge (ΦS.outgoing c₂') := by
    rw [ΦS.graph.toGeomEdge_eq_toGeomEdge_iff]; rw [S44.graph.toGeomEdge_eq_toGeomEdge_iff] at hgeom
    rcases hgeom with heq | hrev
    · left; exact hout2.trans ((congrArg s44DartEquiv heq).trans hout1.symm)
    · right
      change (ΦS.outgoing c₂' : kleinGridGraph44.Dart) =
        (ΦS.outgoing c₁' : kleinGridGraph44.Dart).symm
      rw [hout2, hout1]
      exact (congrArg s44DartEquiv hrev).trans (s44DartEquiv_rev (S44.outgoing ⟨f₁, k₁⟩))
  have hor := hσ c₁' c₂' hne hgeom'
  have map_or : ∀ (f : Fin 4 × Fin 4) (k : Fin 4),
      (ΦS.orientedSide σ (⟨f, k⟩ : ΦS.Corner) : kleinGridGraph44.Dart) =
        s44DartEquiv (S44.orientedSide (fun f ↦ σ f) (⟨f, k⟩ : S44.Corner)) := fun f k ↦ by
    cases hs : σ f
    · have hs1 : σ (⟨f, k⟩ : ΦS.Corner).1 = false := hs
      have hs2 : (fun x ↦ σ x) (⟨f, k⟩ : S44.Corner).1 = false := hs
      rw [ΦS.orientedSide_of_eq_false hs1, S44.orientedSide_of_eq_false hs2,
        ΦS.outgoing_def, S44.outgoing_def]
      exact (congrArg SimpleGraph.Dart.symm (kleinGridEmbedding44_side_eq f k)).trans
        (s44DartEquiv_rev (C44Complex.side f k)).symm
    · have hs1 : σ (⟨f, k⟩ : ΦS.Corner).1 = true := hs
      have hs2 : (fun x ↦ σ x) (⟨f, k⟩ : S44.Corner).1 = true := hs
      rw [ΦS.orientedSide_of_eq_true hs1, S44.orientedSide_of_eq_true hs2,
        ΦS.outgoing_def, S44.outgoing_def]
      exact kleinGridEmbedding44_side_eq f k
  have hor' : (ΦS.orientedSide σ c₂' : kleinGridGraph44.Dart) =
      (ΦS.orientedSide σ c₁' : kleinGridGraph44.Dart).symm := hor
  rw [map_or f₂ k₂, map_or f₁ k₁] at hor'
  exact s44DartEquiv.injective
    (hor'.trans (s44DartEquiv_rev (S44.orientedSide (fun f ↦ σ f) ⟨f₁, k₁⟩)).symm)

/-- The canonical Klein bottle embedding of $\mathcal{K}_{4,4}$ has Euler characteristic `0`. -/
@[simp, grind =]
theorem kleinGridEmbedding44_eulerChar : kleinGridEmbedding44.eulerChar = 0 := by
  rw [SimpleGraph.SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
  have hV : Nat.card kleinGridGraph44.toSerreGraph.V = 16 := by
    change Nat.card (Fin 4 × Fin 4) = 16; rw [Nat.card_prod, Nat.card_fin]
  have hF : Nat.card kleinGridEmbedding44.Face = 16 := by
    change Nat.card (Fin 4 × Fin 4) = 16; rw [Nat.card_prod, Nat.card_fin]
  have hE : Nat.card kleinGridGraph44.toSerreGraph.GeomEdge = 32 := by
    have hd := kleinGridEmbedding44.toSurfaceModel.natCard_dart_eq_two_mul_geomEdge
    have hdart : Nat.card kleinGridEmbedding44.toSurfaceModel.graph.E = 64 := by
      change Nat.card kleinGridGraph44.Dart = 64
      rw [← Nat.card_congr s44DartEquiv, Nat.card_prod, Nat.card_prod, Nat.card_prod,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
    rw [hdart] at hd
    change 64 = 2 * Nat.card kleinGridGraph44.toSerreGraph.GeomEdge at hd; omega
  change (Nat.card kleinGridGraph44.toSerreGraph.V : ℤ) -
    Nat.card kleinGridGraph44.toSerreGraph.GeomEdge +
    Nat.card kleinGridEmbedding44.Face = 0
  rw [hV, hE, hF]; decide

/-- The canonical Klein bottle embedding of $\mathcal{K}_{4,4}$ has nonorientable genus `2`. -/
@[simp, grind =]
theorem kleinGridEmbedding44_genus : kleinGridEmbedding44.genus = 2 := by
  have h := kleinGridEmbedding44.eulerChar_eq_two_sub_genus not_isOrientable_kleinGridEmbedding44
  rw [kleinGridEmbedding44_eulerChar] at h; omega

/-! ### 4. $C_n$-Face-Magic Labelings and the Face-Magic Value Theorem -/

/-- A face `f` of a polygonal surface model `S` is a $C_n$-face if `3 ≤ n`, `f` has `n` sides, and
its `n` boundary corners sit at pairwise distinct vertices. -/
@[expose] def IsCnFace (S : TauCeti.SurfaceModel) (n : ℕ) (f : S.Face) : Prop :=
  3 ≤ n ∧ S.sides f = n ∧ Function.Injective (fun k : Fin (S.sides f) ↦ S.cornerVertex ⟨f, k⟩)

theorem isCnFace_def (S : TauCeti.SurfaceModel) (n : ℕ) (f : S.Face) :
    IsCnFace S n f = (3 ≤ n ∧ S.sides f = n ∧
      Function.Injective (fun k : Fin (S.sides f) ↦ S.cornerVertex ⟨f, k⟩)) :=
  rfl

@[simp, grind =]
theorem isCnFace_iff {S : TauCeti.SurfaceModel} {n : ℕ} {f : S.Face} :
    IsCnFace S n f ↔ 3 ≤ n ∧ S.sides f = n ∧
      Function.Injective (fun k : Fin (S.sides f) ↦ S.cornerVertex ⟨f, k⟩) :=
  Iff.rfl

private lemma injective_fin4_of_ne {α : Type*} {g : Fin 4 → α}
    (h01 : g 0 ≠ g 1) (h02 : g 0 ≠ g 2) (h03 : g 0 ≠ g 3)
    (h12 : g 1 ≠ g 2) (h13 : g 1 ≠ g 3) (h23 : g 2 ≠ g 3) :
    Function.Injective g := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)

private lemma sum_fin4 {M : Type*} [AddCommMonoid M] (g : Fin 4 → M) :
    (∑ k : Fin 4, g k) = g 0 + g 1 + g 2 + g 3 := by
  change (Finset.univ : Finset (Fin 4)).sum g = _
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ac_rfl

/-- Every face of `kleinGridSurfaceModel m n hm hn` (`2 ≤ m, 2 ≤ n`) is a $C_4$-face. -/
theorem isCnFace_kleinGridSurfaceModel (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : (kleinGridSurfaceModel m n hm hn).Face) :
    IsCnFace (kleinGridSurfaceModel m n hm hn) 4 f := by
  let S := kleinGridSurfaceModel m n hm hn
  rcases f with ⟨i, j⟩; refine ⟨by decide, rfl, ?_⟩
  let g : Fin 4 → Fin m × Fin n := fun k ↦ S.cornerVertex ⟨(i, j), k⟩
  change Function.Injective g
  have hjne : finRotate n j ≠ j := finRotate_ne_self hn j
  by_cases hi : i.1 + 1 < m
  · obtain ⟨h0, h1, h2, h3⟩ := kleinGridSurfaceModel_cornerVertex_of_lt hm hn hi j
    have hg0 : g 0 = (i, j) := h0; have hg1 : g 1 = (⟨i.1 + 1, hi⟩, j) := h1
    have hg2 : g 2 = (⟨i.1 + 1, hi⟩, finRotate n j) := h2
    have hg3 : g 3 = (i, finRotate n j) := h3
    have hine : (⟨i.1 + 1, hi⟩ : Fin m) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    refine injective_fin4_of_ne (g := g) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hg0, hg1]; exact fun h ↦ hine (congrArg Prod.fst h).symm
    · rw [hg0, hg2]; exact fun h ↦ hine (congrArg Prod.fst h).symm
    · rw [hg0, hg3]; exact fun h ↦ hjne (congrArg Prod.snd h).symm
    · rw [hg1, hg2]; exact fun h ↦ hjne (congrArg Prod.snd h).symm
    · rw [hg1, hg3]; exact fun h ↦ hine (congrArg Prod.fst h)
    · rw [hg2, hg3]; exact fun h ↦ hine (congrArg Prod.fst h)
  · have hieq : i.1 + 1 = m := by omega
    obtain ⟨h0, h1, h2, h3⟩ := kleinGridSurfaceModel_cornerVertex_of_eq hm hn hieq j
    have hg0 : g 0 = (i, j) := h0; have hg1 : g 1 = (⟨0, by omega⟩, j.rev) := h1
    have hg2 : g 2 = (⟨0, by omega⟩, (finRotate n j).rev) := h2
    have hg3 : g 3 = (i, finRotate n j) := h3
    have hine : i ≠ (⟨0, by omega⟩ : Fin m) := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hjrev_ne : (finRotate n j).rev ≠ j.rev := fun h ↦ hjne (Fin.rev_injective h)
    refine injective_fin4_of_ne (g := g) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hg0, hg1]; exact fun h ↦ hine (congrArg Prod.fst h)
    · rw [hg0, hg2]; exact fun h ↦ hine (congrArg Prod.fst h)
    · rw [hg0, hg3]; exact fun h ↦ hjne (congrArg Prod.snd h).symm
    · rw [hg1, hg2]; exact fun h ↦ hjrev_ne (congrArg Prod.snd h).symm
    · rw [hg1, hg3]; exact fun h ↦ hine (congrArg Prod.fst h).symm
    · rw [hg2, hg3]; exact fun h ↦ hine (congrArg Prod.fst h).symm

/-- A labeling `x : S.graph.V → ℕ` on a polygonal surface model `S` is a $C_n$-face-magic labeling
with face-magic value `val` if `x` bijects `S.graph.V` onto `{1, ..., |V|}` and every $C_n$-face of
`S` has vertex-label sum equal to `val`. -/
@[expose] def IsCnFaceMagicLabeling (S : TauCeti.SurfaceModel) (n : ℕ) (x : S.graph.V → ℕ)
    (val : ℕ) : Prop :=
  Set.BijOn x Set.univ (Set.Icc 1 (Nat.card S.graph.V)) ∧
    ∀ f : S.Face, IsCnFace S n f → (∑ k : Fin (S.sides f), x (S.cornerVertex ⟨f, k⟩)) = val

theorem isCnFaceMagicLabeling_def (S : TauCeti.SurfaceModel) (n : ℕ) (x : S.graph.V → ℕ)
    (val : ℕ) :
    IsCnFaceMagicLabeling S n x val =
      (Set.BijOn x Set.univ (Set.Icc 1 (Nat.card S.graph.V)) ∧
        ∀ f : S.Face, IsCnFace S n f → (∑ k : Fin (S.sides f), x (S.cornerVertex ⟨f, k⟩)) = val) :=
  rfl

@[simp, grind =]
theorem isCnFaceMagicLabeling_iff {S : TauCeti.SurfaceModel} {n : ℕ} {x : S.graph.V → ℕ}
    {val : ℕ} :
    IsCnFaceMagicLabeling S n x val ↔
      Set.BijOn x Set.univ (Set.Icc 1 (Nat.card S.graph.V)) ∧
        ∀ f : S.Face, IsCnFace S n f →
          (∑ k : Fin (S.sides f), x (S.cornerVertex ⟨f, k⟩)) = val :=
  Iff.rfl

/-- A labeling `x : V → ℕ` on a simple graph 2-cell surface embedding `Φ` is $C_n$-face-magic with
value `val` if it is a $C_n$-face-magic labeling on `Φ.toSurfaceModel`. -/
@[expose] def IsSurfaceEmbeddingFaceMagic {V : Type*} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding) (n : ℕ) (x : V → ℕ) (val : ℕ) : Prop :=
  IsCnFaceMagicLabeling Φ.toSurfaceModel n x val

theorem isSurfaceEmbeddingFaceMagic_def {V : Type*} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding)
    (n : ℕ) (x : V → ℕ) (val : ℕ) :
    IsSurfaceEmbeddingFaceMagic Φ n x val = IsCnFaceMagicLabeling Φ.toSurfaceModel n x val :=
  rfl

@[simp, grind =]
theorem isSurfaceEmbeddingFaceMagic_iff {V : Type*} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding}
    {n : ℕ} {x : V → ℕ} {val : ℕ} :
    IsSurfaceEmbeddingFaceMagic Φ n x val ↔ IsCnFaceMagicLabeling Φ.toSurfaceModel n x val :=
  Iff.rfl

/-- A labeling `x : Fin 4 × Fin 4 → ℕ` is a $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ with
face-magic value `val` if it is $C_4$-face-magic with respect to `kleinGridEmbedding44`. -/
@[expose] def IsC4FaceMagicK44 (x : Fin 4 × Fin 4 → ℕ) (val : ℕ) : Prop :=
  IsSurfaceEmbeddingFaceMagic kleinGridEmbedding44 4 x val

theorem isC4FaceMagicK44_def (x : Fin 4 × Fin 4 → ℕ) (val : ℕ) :
    IsC4FaceMagicK44 x val = IsSurfaceEmbeddingFaceMagic kleinGridEmbedding44 4 x val :=
  rfl

/-- Equivalence of `IsC4FaceMagicK44` with `IsCnFaceMagicLabeling` on the general surface model
`kleinGridSurfaceModel 4 4`. -/
theorem isC4FaceMagicK44_iff_kleinGridSurfaceModel {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsC4FaceMagicK44 x val ↔
      IsCnFaceMagicLabeling (kleinGridSurfaceModel 4 4 (by decide) (by decide)) 4 x val := by
  let ΦS := kleinGridEmbedding44.toSurfaceModel
  let S44 := kleinGridSurfaceModel 4 4 (by decide) (by decide)
  let xΦ : ΦS.graph.V → ℕ := x; let xS : S44.graph.V → ℕ := x
  refine (isCnFaceMagicLabeling_iff (S := ΦS) (n := 4) (x := xΦ) (val := val)).trans
    (Iff.trans ?_ (isCnFaceMagicLabeling_iff (S := S44) (n := 4) (x := xS) (val := val)).symm)
  refine and_congr Iff.rfl (forall_congr' fun f ↦ ?_)
  let fS : S44.Face := f
  have hcv : ∀ k : Fin 4,
      (ΦS.cornerVertex ⟨f, k⟩ : Fin 4 × Fin 4) = S44.cornerVertex ⟨fS, k⟩ :=
    kleinGridEmbedding44_cornerVertex_eq f
  have hcn : IsCnFace ΦS 4 f ↔ IsCnFace S44 4 fS :=
    (isCnFace_iff (S := ΦS)).trans <| Iff.trans
      (and_congr Iff.rfl (and_congr Iff.rfl (by
        change Function.Injective (fun k : Fin 4 ↦ (ΦS.cornerVertex ⟨f, k⟩ : Fin 4 × Fin 4)) ↔
          Function.Injective (fun k : Fin 4 ↦ (S44.cornerVertex ⟨fS, k⟩ : Fin 4 × Fin 4))
        rw [funext hcv]; exact Iff.rfl)))
      (isCnFace_iff (S := S44)).symm
  refine imp_congr hcn ?_
  change (∑ k : Fin 4, x (ΦS.cornerVertex ⟨f, k⟩)) = val ↔
    (∑ k : Fin 4, x (S44.cornerVertex ⟨fS, k⟩)) = val
  simp only [hcv]

private lemma bijOn_univ_Icc_iff {α : Type*} [Fintype α] {x : α → ℕ} :
    Set.BijOn x Set.univ (Set.Icc 1 (Fintype.card α)) ↔
      Function.Injective x ∧ ∀ v, 1 ≤ x v ∧ x v ≤ Fintype.card α := by
  constructor
  · intro hbij
    exact ⟨Set.injOn_univ.mp hbij.injOn, fun v ↦ Set.mem_Icc.mp (hbij.mapsTo (Set.mem_univ v))⟩
  · rintro ⟨hinj, hmem⟩
    refine ⟨fun v _ ↦ Set.mem_Icc.mpr (hmem v), Set.injOn_univ.mpr hinj, ?_⟩
    let toIcc : α → Finset.Icc 1 (Fintype.card α) := fun v ↦ ⟨x v, Finset.mem_Icc.mpr (hmem v)⟩
    have hcard : Fintype.card α = Fintype.card (Finset.Icc 1 (Fintype.card α)) := by
      rw [Fintype.card_coe, Nat.card_Icc]; omega
    have hbij : Function.Bijective toIcc :=
      (Fintype.bijective_iff_injective_and_card toIcc).mpr
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), hcard⟩
    intro y hy
    obtain ⟨v, hv⟩ := hbij.2 ⟨y, Finset.mem_Icc.mpr (Set.mem_Icc.mp hy)⟩
    exact ⟨v, Set.mem_univ v, congrArg Subtype.val hv⟩

/-- Explicit characterization of $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ in terms of
injectivity into `{1, ..., 16}`, the 12 internal 4-face sums, and the 4 twisted seam 4-face
sums. -/
theorem isC4FaceMagicK44_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsC4FaceMagicK44 x val ↔
      (Function.Injective x ∧ ∀ v, 1 ≤ x v ∧ x v ≤ 16) ∧
      (∀ (i : Fin 3) (j : Fin 4),
        x (⟨i.1, by omega⟩, j) + x (⟨i.1, by omega⟩, j + 1) +
          x (⟨i.1 + 1, by omega⟩, j + 1) + x (⟨i.1 + 1, by omega⟩, j) = val) ∧
      (∀ j : Fin 4,
        x (3, j) + x (3, j + 1) + x (0, (j + 1).rev) + x (0, j.rev) = val) := by
  let S44 := kleinGridSurfaceModel 4 4 (by decide) (by decide)
  let xS : S44.graph.V → ℕ := x
  refine isC4FaceMagicK44_iff_kleinGridSurfaceModel.trans <|
    (isCnFaceMagicLabeling_iff (S := S44) (n := 4) (x := xS) (val := val)).trans ?_
  have hcard : Nat.card S44.graph.V = 16 := by
    change Nat.card (Fin 4 × Fin 4) = 16; rw [Nat.card_prod, Nat.card_fin]
  have hfintype : Fintype.card (Fin 4 × Fin 4) = 16 := by decide
  have hbij_iff : Set.BijOn xS Set.univ (Set.Icc 1 (Nat.card S44.graph.V)) ↔
      Function.Injective x ∧ ∀ v, 1 ≤ x v ∧ x v ≤ 16 := by
    rw [hcard]
    change Set.BijOn x Set.univ (Set.Icc 1 16) ↔ Function.Injective x ∧ ∀ v, 1 ≤ x v ∧ x v ≤ 16
    rw [← hfintype, bijOn_univ_Icc_iff, hfintype]
  refine and_congr hbij_iff ?_
  constructor
  · intro hfaces
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · let i4 : Fin 4 := ⟨i.1, by omega⟩
      have hi4 : i4.1 + 1 < 4 := by change i.1 + 1 < 4; omega
      have hf' : x (S44.cornerVertex ⟨(i4, j), (0 : Fin 4)⟩) +
          x (S44.cornerVertex ⟨(i4, j), (1 : Fin 4)⟩) +
          x (S44.cornerVertex ⟨(i4, j), (2 : Fin 4)⟩) +
          x (S44.cornerVertex ⟨(i4, j), (3 : Fin 4)⟩) = val :=
        (sum_fin4 (fun k : Fin 4 ↦ xS (S44.cornerVertex ⟨(i4, j), k⟩))).symm.trans
          (hfaces (i4, j) (isCnFace_kleinGridSurfaceModel 4 4 (by decide) (by decide) (i4, j)))
      obtain ⟨h0, h1, h2, h3⟩ :=
        kleinGridSurfaceModel_cornerVertex_of_lt (by decide) (by decide) hi4 j
      have hrot : finRotate 4 j = j + 1 := by fin_cases j <;> rfl
      rw [h0, h1, h2, h3, hrot] at hf'
      change x (⟨i.1, _⟩, j) + x (⟨i.1 + 1, _⟩, j) + x (⟨i.1 + 1, _⟩, j + 1) +
        x (⟨i.1, _⟩, j + 1) = val at hf'
      omega
    · have hf' : x (S44.cornerVertex ⟨(3, j), (0 : Fin 4)⟩) +
          x (S44.cornerVertex ⟨(3, j), (1 : Fin 4)⟩) +
          x (S44.cornerVertex ⟨(3, j), (2 : Fin 4)⟩) +
          x (S44.cornerVertex ⟨(3, j), (3 : Fin 4)⟩) = val :=
        (sum_fin4 (fun k : Fin 4 ↦ xS (S44.cornerVertex ⟨(3, j), k⟩))).symm.trans
          (hfaces (3, j) (isCnFace_kleinGridSurfaceModel 4 4 (by decide) (by decide) (3, j)))
      obtain ⟨h0, h1, h2, h3⟩ :=
        kleinGridSurfaceModel_cornerVertex_of_eq (m := 4) (by decide) (by decide) (i := 3) rfl j
      have hrot : finRotate 4 j = j + 1 := by fin_cases j <;> rfl
      have hz : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
      rw [h0, h1, h2, h3, hrot, hz] at hf'; omega
  · rintro ⟨hint, hseam⟩ ⟨i, j⟩ _
    refine (sum_fin4 (fun k : Fin 4 ↦ xS (S44.cornerVertex ⟨(i, j), k⟩))).trans ?_
    change x (S44.cornerVertex ⟨(i, j), (0 : Fin 4)⟩) +
      x (S44.cornerVertex ⟨(i, j), (1 : Fin 4)⟩) +
      x (S44.cornerVertex ⟨(i, j), (2 : Fin 4)⟩) +
      x (S44.cornerVertex ⟨(i, j), (3 : Fin 4)⟩) = val
    have hrot : finRotate 4 j = j + 1 := by fin_cases j <;> rfl
    by_cases hi : i.1 < 3
    · have hi' : i.1 + 1 < 4 := by omega
      obtain ⟨h0, h1, h2, h3⟩ :=
        kleinGridSurfaceModel_cornerVertex_of_lt (by decide) (by decide) hi' j
      have hspec := hint ⟨i.1, hi⟩ j
      have hi_eq : (⟨(⟨i.1, hi⟩ : Fin 3).1, by omega⟩ : Fin 4) = i := Fin.ext rfl
      have hi_succ_eq :
          (⟨(⟨i.1, hi⟩ : Fin 3).1 + 1, by omega⟩ : Fin 4) = ⟨i.1 + 1, hi'⟩ := Fin.ext rfl
      rw [h0, h1, h2, h3, hrot]; rw [hi_eq, hi_succ_eq] at hspec; omega
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3
      obtain ⟨h0, h1, h2, h3⟩ :=
        kleinGridSurfaceModel_cornerVertex_of_eq (m := 4) (by decide) (by decide) (i := 3) rfl j
      have hz : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
      rw [h0, h1, h2, h3, hrot, hz]; have hspec := hseam j; omega

private lemma two_mul_sum_Icc_one (N : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 N, k) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]; ring

private def twoByTwoBlockEquiv (m₀ n₀ : ℕ) :
    (Fin m₀ × Fin n₀) × Fin 4 ≃ Fin (2 * m₀) × Fin (2 * n₀) where
  toFun
    | ((i, j), 0) => (⟨2 * i.1, by omega⟩, ⟨2 * j.1, by omega⟩)
    | ((i, j), 1) => (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1, by omega⟩)
    | ((i, j), 2) => (⟨2 * i.1 + 1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)
    | ((i, j), 3) => (⟨2 * i.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)
  invFun p :=
    ((⟨p.1.1 / 2, by omega⟩, ⟨p.2.1 / 2, by omega⟩),
      if p.1.1 % 2 = 0 then (if p.2.1 % 2 = 0 then 0 else 3)
      else (if p.2.1 % 2 = 0 then 1 else 2))
  left_inv := by
    rintro ⟨⟨i, j⟩, k⟩
    fin_cases k <;> (dsimp only; split_ifs <;> try omega) <;> (ext <;> dsimp only <;> omega)
  right_inv := by
    rintro ⟨u, v⟩
    by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0 <;>
    · simp only [hu, hv, ite_true, ite_false]; ext <;> dsimp <;> omega

/-- Every $C_4$-face-magic labeling on the $m \times n$ Klein bottle grid surface model for even
integers $m \ge 2$ and $n \ge 2$ has face-magic value $2mn + 2$. -/
theorem c4FaceMagic_value_eq_two_mul_add_two {m n val : ℕ} {hm : 2 ≤ m} {hn : 2 ≤ n}
    (hme : Even m) (hne : Even n)
    {x : (kleinGridSurfaceModel m n hm hn).graph.V → ℕ}
    (hx : IsCnFaceMagicLabeling (kleinGridSurfaceModel m n hm hn) 4 x val) :
    val = 2 * (m * n) + 2 := by
  let S := kleinGridSurfaceModel m n hm hn
  let x' : Fin m × Fin n → ℕ := x
  obtain ⟨hbij, hfaces⟩ := isCnFaceMagicLabeling_iff.mp hx
  obtain ⟨m₀, hm₀⟩ := hme; obtain ⟨n₀, hn₀⟩ := hne
  have hm2 : m = 2 * m₀ := by omega
  have hn2 : n = 2 * n₀ := by omega
  have hm₀_pos : 0 < m₀ := by omega
  have hn₀_pos : 0 < n₀ := by omega
  have hcardV : Nat.card S.graph.V = m * n := by
    change Nat.card (Fin m × Fin n) = m * n; rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hbij' : Set.BijOn x' Set.univ (Set.Icc 1 (m * n)) := by rw [hcardV] at hbij; exact hbij
  have hsum_x : (∑ v : Fin m × Fin n, x' v) = ∑ k ∈ Finset.Icc 1 (m * n), k := by
    refine Finset.sum_bij (fun v _ ↦ x' v)
      (fun v _ ↦ Finset.mem_Icc.mpr (Set.mem_Icc.mp (hbij'.mapsTo (Set.mem_univ v))))
      (fun u _ v _ huv ↦ hbij'.injOn (Set.mem_univ u) (Set.mem_univ v) huv) ?_ (fun _ _ ↦ rfl)
    intro k hk
    obtain ⟨v, -, rfl⟩ := hbij'.surjOn (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk))
    exact ⟨v, Finset.mem_univ v, rfl⟩
  let castV : Fin (2 * m₀) × Fin (2 * n₀) ≃ Fin m × Fin n :=
    (finCongr hm2.symm).prodCongr (finCongr hn2.symm)
  let blockEquiv : (Fin m₀ × Fin n₀) × Fin 4 ≃ Fin m × Fin n :=
    (twoByTwoBlockEquiv m₀ n₀).trans castV
  have hblock : ∀ p : Fin m₀ × Fin n₀, (∑ k : Fin 4, x' (blockEquiv (p, k))) = val := by
    rintro ⟨i₀, j₀⟩
    let i : Fin m := ⟨2 * i₀.1, by omega⟩
    let j : Fin n := ⟨2 * j₀.1, by omega⟩
    have hi : i.1 + 1 < m := by change 2 * i₀.1 + 1 < m; omega
    have hjrot : finRotate n j = ⟨2 * j₀.1 + 1, by omega⟩ := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      subst hk; exact finRotate_of_lt (by omega)
    have hf := hfaces (i, j) (isCnFace_kleinGridSurfaceModel m n hm hn (i, j))
    obtain ⟨h0, h1, h2, h3⟩ := kleinGridSurfaceModel_cornerVertex_of_lt hm hn hi j
    rw [hjrot] at h2 h3
    have hf' : x' (S.cornerVertex ⟨(i, j), (0 : Fin 4)⟩) +
        x' (S.cornerVertex ⟨(i, j), (1 : Fin 4)⟩) +
        x' (S.cornerVertex ⟨(i, j), (2 : Fin 4)⟩) +
        x' (S.cornerVertex ⟨(i, j), (3 : Fin 4)⟩) = val :=
      (sum_fin4 (fun k : Fin 4 ↦ x (S.cornerVertex ⟨(i, j), k⟩))).symm.trans hf
    rw [h0, h1, h2, h3] at hf'; rw [sum_fin4]; exact hf'
  have hsum_blocks : m₀ * n₀ * val = ∑ v : Fin m × Fin n, x' v := by
    have h1 : m₀ * n₀ * val = ∑ _p : Fin m₀ × Fin n₀, val := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
    have h2 : (∑ _p : Fin m₀ × Fin n₀, val) =
        ∑ p : Fin m₀ × Fin n₀, ∑ k : Fin 4, x' (blockEquiv (p, k)) :=
      Finset.sum_congr rfl fun p _ ↦ (hblock p).symm
    have h3 : (∑ p : Fin m₀ × Fin n₀, ∑ k : Fin 4, x' (blockEquiv (p, k))) =
        ∑ q : (Fin m₀ × Fin n₀) × Fin 4, x' (blockEquiv q) :=
      (Fintype.sum_prod_type (fun q ↦ x' (blockEquiv q))).symm
    exact h1.trans (h2.trans (h3.trans (Equiv.sum_comp blockEquiv x')))
  have hgauss := two_mul_sum_Icc_one (m * n)
  rw [← hsum_x, ← hsum_blocks] at hgauss
  have hmn : m * n = 4 * (m₀ * n₀) := by rw [hm2, hn2]; ring
  have heq : 2 * (m₀ * n₀) * val = 2 * (m₀ * n₀) * (2 * (m * n) + 2) := by
    calc
      2 * (m₀ * n₀) * val = 2 * (m₀ * n₀ * val) := by ring
      _ = m * n * (m * n + 1) := hgauss
      _ = 4 * (m₀ * n₀) * (m * n + 1) := by rw [hmn]
      _ = 2 * (m₀ * n₀) * (2 * (m * n) + 2) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) heq

/-- Every $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ has face-magic value `34`. -/
theorem IsC4FaceMagicK44.eq_thirtyFour {x : Fin 4 × Fin 4 → ℕ} {val : ℕ}
    (hx : IsC4FaceMagicK44 x val) : val = 34 := by
  have hx' := isC4FaceMagicK44_iff_kleinGridSurfaceModel.mp hx
  have hval := c4FaceMagic_value_eq_two_mul_add_two (⟨2, rfl⟩ : Even 4) (⟨2, rfl⟩ : Even 4) hx'
  omega

/-! ### 5. Pairwise Balanced $C_4$-Face-Magic Labelings and Concrete Witnesses -/

/-- A labeling `x : Fin 4 × Fin 4 → ℕ` is vertically pairwise balanced for face-magic value `val`
if `2 * (x (i, 2j) + x (i, 2j + 1)) = val` for all `i : Fin 4` and `j : Fin 2`. -/
@[expose] def IsVerticallyPairwiseBalanced (x : Fin 4 × Fin 4 → ℕ) (val : ℕ) : Prop :=
  ∀ (i : Fin 4) (j : Fin 2),
    2 * (x (i, ⟨2 * j.1, by omega⟩) + x (i, ⟨2 * j.1 + 1, by omega⟩)) = val

theorem isVerticallyPairwiseBalanced_def (x : Fin 4 × Fin 4 → ℕ) (val : ℕ) :
    IsVerticallyPairwiseBalanced x val = (∀ (i : Fin 4) (j : Fin 2),
      2 * (x (i, ⟨2 * j.1, by omega⟩) + x (i, ⟨2 * j.1 + 1, by omega⟩)) = val) := rfl

theorem isVerticallyPairwiseBalanced_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsVerticallyPairwiseBalanced x val ↔ ∀ (i : Fin 4) (j : Fin 2),
      2 * (x (i, ⟨2 * j.1, by omega⟩) + x (i, ⟨2 * j.1 + 1, by omega⟩)) = val := Iff.rfl

@[simp, grind =]
theorem isVerticallyPairwiseBalanced_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    IsVerticallyPairwiseBalanced x 34 ↔ ∀ (i : Fin 4) (j : Fin 2),
      x (i, ⟨2 * j.1, by omega⟩) + x (i, ⟨2 * j.1 + 1, by omega⟩) = 17 :=
  isVerticallyPairwiseBalanced_iff.trans (forall_congr' fun _ ↦ forall_congr' fun _ ↦ by omega)

/-- A labeling `x : Fin 4 × Fin 4 → ℕ` is horizontally pairwise balanced for face-magic value `val`
if `2 * (x (2i, j) + x (2i + 1, j)) = val` for all `i : Fin 2` and `j : Fin 4`. -/
@[expose] def IsHorizontallyPairwiseBalanced (x : Fin 4 × Fin 4 → ℕ) (val : ℕ) : Prop :=
  ∀ (i : Fin 2) (j : Fin 4),
    2 * (x (⟨2 * i.1, by omega⟩, j) + x (⟨2 * i.1 + 1, by omega⟩, j)) = val

theorem isHorizontallyPairwiseBalanced_def (x : Fin 4 × Fin 4 → ℕ) (val : ℕ) :
    IsHorizontallyPairwiseBalanced x val = (∀ (i : Fin 2) (j : Fin 4),
      2 * (x (⟨2 * i.1, by omega⟩, j) + x (⟨2 * i.1 + 1, by omega⟩, j)) = val) := rfl

theorem isHorizontallyPairwiseBalanced_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsHorizontallyPairwiseBalanced x val ↔ ∀ (i : Fin 2) (j : Fin 4),
      2 * (x (⟨2 * i.1, by omega⟩, j) + x (⟨2 * i.1 + 1, by omega⟩, j)) = val := Iff.rfl

@[simp, grind =]
theorem isHorizontallyPairwiseBalanced_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    IsHorizontallyPairwiseBalanced x 34 ↔ ∀ (i : Fin 2) (j : Fin 4),
      x (⟨2 * i.1, by omega⟩, j) + x (⟨2 * i.1 + 1, by omega⟩, j) = 17 :=
  isHorizontallyPairwiseBalanced_iff.trans (forall_congr' fun _ ↦ forall_congr' fun _ ↦ by omega)

/-- Concrete vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ with
magic value `34`. -/
@[expose] def exampleVerticallyBalanced : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 3  | (0, 3) => 14
  | (1, 0) => 8  | (1, 1) => 9  | (1, 2) => 6  | (1, 3) => 11
  | (2, 0) => 2  | (2, 1) => 15 | (2, 2) => 4  | (2, 3) => 13
  | (3, 0) => 7  | (3, 1) => 10 | (3, 2) => 5  | (3, 3) => 12

private def exampleVerticallyBalancedInv : ℕ → Fin 4 × Fin 4
  | 1  => (0, 0) | 2  => (2, 0) | 3  => (0, 2) | 4  => (2, 2)
  | 5  => (3, 2) | 6  => (1, 2) | 7  => (3, 0) | 8  => (1, 0)
  | 9  => (1, 1) | 10 => (3, 1) | 11 => (1, 3) | 12 => (3, 3)
  | 13 => (2, 3) | 14 => (0, 3) | 15 => (2, 1) | _  => (0, 1)

/-- `exampleVerticallyBalanced` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem isC4FaceMagicK44_exampleVerticallyBalanced :
    IsC4FaceMagicK44 exampleVerticallyBalanced 34 := by
  rw [isC4FaceMagicK44_iff]
  have hleft : Function.LeftInverse exampleVerticallyBalancedInv exampleVerticallyBalanced := by
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  exact ⟨⟨hleft.injective, by decide⟩, by decide, by decide⟩

/-- `exampleVerticallyBalanced` is vertically pairwise balanced for face-magic value `34`. -/
theorem isVerticallyPairwiseBalanced_exampleVerticallyBalanced :
    IsVerticallyPairwiseBalanced exampleVerticallyBalanced 34 := by
  rw [isVerticallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `exampleVerticallyBalanced` is not horizontally pairwise balanced for face-magic value `34`. -/
theorem not_isHorizontallyPairwiseBalanced_exampleVerticallyBalanced :
    ¬ IsHorizontallyPairwiseBalanced exampleVerticallyBalanced 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; intro h; have h00 := h 0 0; revert h00; decide

/-- Concrete horizontally pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ with
magic value `34`. -/
@[expose] def exampleHorizontallyBalanced : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 8  | (0, 2) => 2  | (0, 3) => 7
  | (1, 0) => 16 | (1, 1) => 9  | (1, 2) => 15 | (1, 3) => 10
  | (2, 0) => 3  | (2, 1) => 6  | (2, 2) => 4  | (2, 3) => 5
  | (3, 0) => 14 | (3, 1) => 11 | (3, 2) => 13 | (3, 3) => 12

private def exampleHorizontallyBalancedInv : ℕ → Fin 4 × Fin 4
  | 1  => (0, 0) | 2  => (0, 2) | 3  => (2, 0) | 4  => (2, 2)
  | 5  => (2, 3) | 6  => (2, 1) | 7  => (0, 3) | 8  => (0, 1)
  | 9  => (1, 1) | 10 => (1, 3) | 11 => (3, 1) | 12 => (3, 3)
  | 13 => (3, 2) | 14 => (3, 0) | 15 => (1, 2) | _  => (1, 0)

/-- `exampleHorizontallyBalanced` is $C_4$-face-magic on $\mathcal{K}_{4,4}$ with value `34`. -/
theorem isC4FaceMagicK44_exampleHorizontallyBalanced :
    IsC4FaceMagicK44 exampleHorizontallyBalanced 34 := by
  rw [isC4FaceMagicK44_iff]
  have hleft : Function.LeftInverse exampleHorizontallyBalancedInv exampleHorizontallyBalanced := by
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  exact ⟨⟨hleft.injective, by decide⟩, by decide, by decide⟩

/-- `exampleHorizontallyBalanced` is horizontally pairwise balanced for face-magic value `34`. -/
theorem isHorizontallyPairwiseBalanced_exampleHorizontallyBalanced :
    IsHorizontallyPairwiseBalanced exampleHorizontallyBalanced 34 := by
  rw [isHorizontallyPairwiseBalanced_thirtyFour_iff]; decide

/-- `exampleHorizontallyBalanced` is not vertically pairwise balanced for face-magic value `34`. -/
theorem not_isVerticallyPairwiseBalanced_exampleHorizontallyBalanced :
    ¬ IsVerticallyPairwiseBalanced exampleHorizontallyBalanced 34 := by
  rw [isVerticallyPairwiseBalanced_thirtyFour_iff]; intro h; have h00 := h 0 0; revert h00; decide

end Papers.arxiv_2606_06817
