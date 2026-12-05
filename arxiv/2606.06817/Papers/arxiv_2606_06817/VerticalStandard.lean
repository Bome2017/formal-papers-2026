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

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SDiff
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2606_06817.Symmetries

import Mathlib.Tactic.FinCases

/-!
# Vertically Pairwise Balanced Standard, Pseudo-Standard, and Scheme Two Labelings

This module formalizes under standard Lean axioms the classification and binary-difference
parametrization of vertically pairwise balanced $C_4$-face-magic labelings on the $4 \times 4$
Klein bottle grid graph $\mathcal{K}_{4,4}$:

1. **Vertical pairwise balance characterization and cycle invariance
   (`isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen`,
   `isVerticallyPairwiseBalanced_elemVertCycle`, `isVerticallyPairwiseBalanced_vertCycleCombo`)**:
   proves a $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ is vertically pairwise balanced if and
   only if `edgeSumA1 x = 17`, and proves invariance under elementary vertical cycle operations.
2. **Classification of the 12 standard vertically pairwise balanced labelings (`stdVertList`,
   `isStandard_edgeSumA1_eq_seventeen_iff`, `natCard_standard_verticallyBalanced`,
   `isVerticallyPairwiseBalanced_edgeSumA2_mem`)**: constructs the 12 pairwise distinct standard
   vertically pairwise balanced $C_4$-face-magic labelings across `edgeSumA2 ∈ {18, 19, 21, 25}`
   and proves they exhaust all standard $C_4$-face-magic labelings with `edgeSumA1 x = 17`.
3. **Fundamentally standard and pseudo-standard labelings (`IsFundamentallyStandard`,
   `pseudoStdA2Eq18`, `pseudoStdA2Eq19`, `pseudoStdA2Eq21`, `pseudoStdA2Eq25`,
   `IsPseudoStandard`, `fig31LiteralGrid1`, `not_isC4FaceMagicK44_fig31LiteralGrid1`)**: defines
   the 8 fundamentally standard labelings and the 4 pseudo-standard labelings obtained by applying
   $\widehat{V}_3$ and $\widehat{V}_4$ to the third standard labeling in each `edgeSumA2` family,
   verifies their properties, and documents the typographical entry in the first printed pseudo-
   standard grid.
4. **Binary-difference parametrization (`schemeTwoRem_nonempty`, `schemeTwoGrid`,
   `schemeTwoLabeling`, `isFundamentallyOrPseudoStandard_iff_schemeTwo`,
   `schemeTwoLabeling_eq_iff`, `schemeTwoLabeling_vertCycleEquiv_iff`)**: proves that the 8
   fundamentally standard and 4 pseudo-standard labelings coincide with the 12 Scheme Two grids
   indexed by distinct $d_1, d_2 \in \{1, 2, 4, 8\}$ and are pairwise vertical-cycle-nonequivalent.

## Main declarations

* `Papers.arxiv_2606_06817.isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen`,
  `isVerticallyPairwiseBalanced_elemVertCycle`, `isVerticallyPairwiseBalanced_vertCycleCombo`,
  `isVerticallyPairwiseBalanced_edgeSumA2_mem`.
* `Papers.arxiv_2606_06817.stdVertA2Eq18_1` .. `stdVertA2Eq25_3`, `stdVertList`,
  `stdVertList_nodup`, `isStandard_edgeSumA1_eq_seventeen_iff`,
  `isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList`,
  `natCard_standard_verticallyBalanced`.
* `Papers.arxiv_2606_06817.IsFundamentallyStandard`, `pseudoStdA2Eq18`, `pseudoStdA2Eq19`,
  `pseudoStdA2Eq21`, `pseudoStdA2Eq25`, `IsPseudoStandard`, `fig31LiteralGrid1`,
  `not_isC4FaceMagicK44_fig31LiteralGrid1`.
* `Papers.arxiv_2606_06817.schemeTwoRem_nonempty`, `schemeTwoGrid`, `schemeTwoLabeling`,
  `isFundamentallyOrPseudoStandard_iff_schemeTwo`, `schemeTwoLabeling_eq_iff`,
  `schemeTwoLabeling_vertCycleEquiv_iff`.

## Source correspondence

* `C_4_face_magic_labelings_on_a_4x4_Klein_bottle_grid_graph.TEX`
  (`arXiv:2606.06817v1`, Section 3, lines 1337–1457, 1815–2057, and 2207–2420):
  * Proposition 18 (`\label{prop:PermissibleA1Values}`, $a_1 = 17$ case, lines 1337–1457):
    `isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen`,
    `isVerticallyPairwiseBalanced_edgeSumA2_mem`.
  * Proposition 23 (`\label{propVerticalPairwiseBalancedCondition_A1=17}`, Figures 23–26,
    lines 1815–2057): `stdVertA2Eq18_1` .. `stdVertA2Eq25_3`, `stdVertList`,
    `isStandard_edgeSumA1_eq_seventeen_iff`, `natCard_standard_verticallyBalanced`.
  * Definition 25 & Figure 31 (`\label{pseudostandardlabeling12}`, lines 2207–2251):
    `IsFundamentallyStandard`, `pseudoStdA2Eq18`, `pseudoStdA2Eq19`, `pseudoStdA2Eq21`,
    `pseudoStdA2Eq25`, `IsPseudoStandard`.
  * Theorem 26 & Figure 32 (`\label{fig:SchemeTwo}`, lines 2255–2420):
    `schemeTwoRem_nonempty`, `schemeTwoGrid`, `schemeTwoLabeling`,
    `isFundamentallyOrPseudoStandard_iff_schemeTwo`, `schemeTwoLabeling_eq_iff`,
    `schemeTwoLabeling_vertCycleEquiv_iff`.

## Formalization Notes

* In `arXiv:2606.06817v1`, Figure 31 (`\label{pseudostandardlabeling12}`, lines 2220–2225), the
  first displayed $4 \times 4$ grid (illustrating the pseudo-standard labeling for $a_2 = 18$
  obtained in Definition 25 by applying $\widehat{V}_3$ and $\widehat{V}_4$ to the third grid of
  Figure 23) prints `1` at cell $(2, 2)$ (second row from top, third column) in place of `10`.
  Because `1` already appears at $(0, 0)$, the literal printed array (`fig31LiteralGrid1`) repeats
  label `1`, omits `10`, and is neither $C_4$-face-magic nor vertically pairwise balanced
  (`not_isC4FaceMagicK44_fig31LiteralGrid1`), whereas Definition 25's formula
  $\widehat{V}_3(\widehat{V}_4(\text{Fig.\ 23, grid 3}))$ yields `10` at $(2, 2)$
  (`pseudoStdA2Eq18_apply_two_two`) and satisfies Theorem 26 for $(d_1, d_2) = (1, 8)$.
-/

public section

namespace Papers.arxiv_2606_06817

/-! ### 1. Vertical Pairwise Balance Characterization and Vertical Cycle Invariance -/

/-- A $C_4$-face-magic labeling `x` on `kleinGridGraph44` with face-magic value `val` is vertically
pairwise balanced if and only if its first column-0 edge sum `edgeSumA1 x` equals `17`. -/
theorem isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    IsVerticallyPairwiseBalanced x val ↔ edgeSumA1 x = 17 := by
  obtain rfl := hx.eq_thirtyFour
  rw [isVerticallyPairwiseBalanced_thirtyFour_iff]
  refine ⟨fun h ↦ (even_col_edge_sum_eq_edgeSumA1 hx 0 0).symm.trans (h 0 0), fun ha1 i j ↦ ?_⟩
  fin_cases i
  · exact (even_col_edge_sum_eq_edgeSumA1 hx 0 j).trans ha1
  · exact (odd_col_edge_sum_eq_sub_edgeSumA1 hx 0 j).trans (by omega)
  · exact (even_col_edge_sum_eq_edgeSumA1 hx 1 j).trans ha1
  · exact (odd_col_edge_sum_eq_sub_edgeSumA1 hx 1 j).trans (by omega)

/-- Every elementary vertical cycle operation `elemVertCycle k` preserves vertical pairwise
balance. -/
theorem isVerticallyPairwiseBalanced_elemVertCycle (k : Fin 4)
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (h : IsVerticallyPairwiseBalanced x val) :
    IsVerticallyPairwiseBalanced (elemVertCycle k x) val := by
  rw [isVerticallyPairwiseBalanced_iff] at h ⊢
  intro i j
  simp only [elemVertCycle_apply]
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]
    fin_cases j
    · have h1 := h k 1
      change 2 * (x (k, 3) + x (k, 2)) = val
      change 2 * (x (k, 2) + x (k, 3)) = val at h1
      omega
    · have h0 := h k 0
      change 2 * (x (k, 1) + x (k, 0)) = val
      change 2 * (x (k, 0) + x (k, 1)) = val at h0
      omega
  · simp only [hik, ↓reduceIte]
    exact h i j

/-- Equivalence form of vertical pairwise balance under `elemVertCycle k`. -/
theorem isVerticallyPairwiseBalanced_elemVertCycle_iff (k : Fin 4)
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    IsVerticallyPairwiseBalanced (elemVertCycle k x) val ↔
      IsVerticallyPairwiseBalanced x val :=
  ⟨fun h ↦ elemVertCycle_involutive k x ▸ isVerticallyPairwiseBalanced_elemVertCycle k h,
   isVerticallyPairwiseBalanced_elemVertCycle k⟩

/-- Any sequence of elementary vertical cycle operations preserves vertical pairwise balance. -/
theorem isVerticallyPairwiseBalanced_vertCycleSeq (ks : List {k : Fin 4 // k ≠ 0})
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (h : IsVerticallyPairwiseBalanced x val) :
    IsVerticallyPairwiseBalanced (vertCycleSeq ks x) val := by
  induction ks with
  | nil => exact h
  | cons k _ ih => exact isVerticallyPairwiseBalanced_elemVertCycle k.1 ih

/-- Every canonical combination `vertCycleCombo b` preserves vertical pairwise balance. -/
theorem isVerticallyPairwiseBalanced_vertCycleCombo (b : Bool × Bool × Bool)
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (h : IsVerticallyPairwiseBalanced x val) :
    IsVerticallyPairwiseBalanced (vertCycleCombo b x) val := by
  rw [vertCycleCombo_def]
  rcases b with ⟨b₁, b₂, b₃⟩
  have h₃ : IsVerticallyPairwiseBalanced ((if b₃ then elemVertCycle 3 else id) x) val := by
    cases b₃ <;> [exact h; exact isVerticallyPairwiseBalanced_elemVertCycle 3 h]
  have h₂ : IsVerticallyPairwiseBalanced
      ((if b₂ then elemVertCycle 2 else id) ((if b₃ then elemVertCycle 3 else id) x)) val := by
    cases b₂ <;> [exact h₃; exact isVerticallyPairwiseBalanced_elemVertCycle 2 h₃]
  cases b₁ <;> [exact h₂; exact isVerticallyPairwiseBalanced_elemVertCycle 1 h₂]

/-- Vertical pairwise balance is invariant under `IsVerticalCycleEquiv`. -/
theorem isVerticallyPairwiseBalanced_of_vertCycleEquiv
    {x y : Fin 4 × Fin 4 → ℕ} {val : ℕ} (heqv : IsVerticalCycleEquiv x y)
    (hx : IsVerticallyPairwiseBalanced x val) :
    IsVerticallyPairwiseBalanced y val := by
  obtain ⟨ks, rfl⟩ := isVerticalCycleEquiv_iff.mp heqv
  exact isVerticallyPairwiseBalanced_vertCycleSeq ks hx

/-! ### 2. The Twelve Standard Vertically Pairwise Balanced Labelings and Classification -/

/-- First standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 18`. -/
@[expose] def stdVertA2Eq18_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 2  | (0, 3) => 15
  | (1, 0) => 12 | (1, 1) => 5  | (1, 2) => 11 | (1, 3) => 6
  | (2, 0) => 3  | (2, 1) => 14 | (2, 2) => 4  | (2, 3) => 13
  | (3, 0) => 10 | (3, 1) => 7  | (3, 2) => 9  | (3, 3) => 8

/-- Second standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 18`. -/
@[expose] def stdVertA2Eq18_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 2  | (0, 3) => 15
  | (1, 0) => 14 | (1, 1) => 3  | (1, 2) => 13 | (1, 3) => 4
  | (2, 0) => 5  | (2, 1) => 12 | (2, 2) => 6  | (2, 3) => 11
  | (3, 0) => 10 | (3, 1) => 7  | (3, 2) => 9  | (3, 3) => 8

/-- Third standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 18`. -/
@[expose] def stdVertA2Eq18_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 2  | (0, 3) => 15
  | (1, 0) => 14 | (1, 1) => 3  | (1, 2) => 13 | (1, 3) => 4
  | (2, 0) => 7  | (2, 1) => 10 | (2, 2) => 8  | (2, 3) => 9
  | (3, 0) => 12 | (3, 1) => 5  | (3, 2) => 11 | (3, 3) => 6

/-- First standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 19`. -/
@[expose] def stdVertA2Eq19_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 3  | (0, 3) => 14
  | (1, 0) => 12 | (1, 1) => 5  | (1, 2) => 10 | (1, 3) => 7
  | (2, 0) => 2  | (2, 1) => 15 | (2, 2) => 4  | (2, 3) => 13
  | (3, 0) => 11 | (3, 1) => 6  | (3, 2) => 9  | (3, 3) => 8

/-- Second standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 19`. -/
@[expose] def stdVertA2Eq19_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 3  | (0, 3) => 14
  | (1, 0) => 15 | (1, 1) => 2  | (1, 2) => 13 | (1, 3) => 4
  | (2, 0) => 5  | (2, 1) => 12 | (2, 2) => 7  | (2, 3) => 10
  | (3, 0) => 11 | (3, 1) => 6  | (3, 2) => 9  | (3, 3) => 8

/-- Third standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 19`. -/
@[expose] def stdVertA2Eq19_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 3  | (0, 3) => 14
  | (1, 0) => 15 | (1, 1) => 2  | (1, 2) => 13 | (1, 3) => 4
  | (2, 0) => 6  | (2, 1) => 11 | (2, 2) => 8  | (2, 3) => 9
  | (3, 0) => 12 | (3, 1) => 5  | (3, 2) => 10 | (3, 3) => 7

/-- First standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 21`. -/
@[expose] def stdVertA2Eq21_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 5  | (0, 3) => 12
  | (1, 0) => 14 | (1, 1) => 3  | (1, 2) => 10 | (1, 3) => 7
  | (2, 0) => 2  | (2, 1) => 15 | (2, 2) => 6  | (2, 3) => 11
  | (3, 0) => 13 | (3, 1) => 4  | (3, 2) => 9  | (3, 3) => 8

/-- Second standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 21`. -/
@[expose] def stdVertA2Eq21_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 5  | (0, 3) => 12
  | (1, 0) => 15 | (1, 1) => 2  | (1, 2) => 11 | (1, 3) => 6
  | (2, 0) => 3  | (2, 1) => 14 | (2, 2) => 7  | (2, 3) => 10
  | (3, 0) => 13 | (3, 1) => 4  | (3, 2) => 9  | (3, 3) => 8

/-- Third standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 21`. -/
@[expose] def stdVertA2Eq21_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 5  | (0, 3) => 12
  | (1, 0) => 15 | (1, 1) => 2  | (1, 2) => 11 | (1, 3) => 6
  | (2, 0) => 4  | (2, 1) => 13 | (2, 2) => 8  | (2, 3) => 9
  | (3, 0) => 14 | (3, 1) => 3  | (3, 2) => 10 | (3, 3) => 7

/-- First standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 25`. -/
@[expose] def stdVertA2Eq25_1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 9  | (0, 3) => 8
  | (1, 0) => 14 | (1, 1) => 3  | (1, 2) => 6  | (1, 3) => 11
  | (2, 0) => 2  | (2, 1) => 15 | (2, 2) => 10 | (2, 3) => 7
  | (3, 0) => 13 | (3, 1) => 4  | (3, 2) => 5  | (3, 3) => 12

/-- Second standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 25`. -/
@[expose] def stdVertA2Eq25_2 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 9  | (0, 3) => 8
  | (1, 0) => 15 | (1, 1) => 2  | (1, 2) => 7  | (1, 3) => 10
  | (2, 0) => 3  | (2, 1) => 14 | (2, 2) => 11 | (2, 3) => 6
  | (3, 0) => 13 | (3, 1) => 4  | (3, 2) => 5  | (3, 3) => 12

/-- Third standard vertically pairwise balanced $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$
with `edgeSumA2 = 25`. -/
@[expose] def stdVertA2Eq25_3 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 9  | (0, 3) => 8
  | (1, 0) => 15 | (1, 1) => 2  | (1, 2) => 7  | (1, 3) => 10
  | (2, 0) => 4  | (2, 1) => 13 | (2, 2) => 12 | (2, 3) => 5
  | (3, 0) => 14 | (3, 1) => 3  | (3, 2) => 6  | (3, 3) => 11

/-- Complete list of the 12 standard vertically pairwise balanced $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$. -/
@[expose] def stdVertList : List (Fin 4 × Fin 4 → ℕ) :=
  [stdVertA2Eq18_1, stdVertA2Eq18_2, stdVertA2Eq18_3,
   stdVertA2Eq19_1, stdVertA2Eq19_2, stdVertA2Eq19_3,
   stdVertA2Eq21_1, stdVertA2Eq21_2, stdVertA2Eq21_3,
   stdVertA2Eq25_1, stdVertA2Eq25_2, stdVertA2Eq25_3]

/-- Definitional unfolding of `stdVertList`. -/
theorem stdVertList_def :
    stdVertList =
      [stdVertA2Eq18_1, stdVertA2Eq18_2, stdVertA2Eq18_3,
       stdVertA2Eq19_1, stdVertA2Eq19_2, stdVertA2Eq19_3,
       stdVertA2Eq21_1, stdVertA2Eq21_2, stdVertA2Eq21_3,
       stdVertA2Eq25_1, stdVertA2Eq25_2, stdVertA2Eq25_3] := rfl

/-- `stdVertList` contains `12` labelings. -/
@[simp, grind =] theorem stdVertList_length : stdVertList.length = 12 := rfl

/-- The 12 labelings in `stdVertList` are pairwise distinct. -/
theorem stdVertList_nodup : stdVertList.Nodup :=
  List.Nodup.of_map (fun g : Fin 4 × Fin 4 → ℕ ↦ (g (0, 2), g (2, 0))) (by decide)

private def allGridVertices : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)

private def findGridPreimage (g : Fin 4 × Fin 4 → ℕ) (k : ℕ) : Fin 4 × Fin 4 :=
  (allGridVertices.find? fun v ↦ g v == k).getD (0, 0)

private lemma isC4FaceMagicK44_of_check {g : Fin 4 × Fin 4 → ℕ}
    (hinv : ∀ v : Fin 4 × Fin 4, findGridPreimage g (g v) = v)
    (hbdd : ∀ v : Fin 4 × Fin 4, 1 ≤ g v ∧ g v ≤ 16)
    (hint : ∀ (i : Fin 3) (j : Fin 4),
      g (⟨i.1, by omega⟩, j) + g (⟨i.1, by omega⟩, j + 1) +
        g (⟨i.1 + 1, by omega⟩, j + 1) + g (⟨i.1 + 1, by omega⟩, j) = 34)
    (hseam : ∀ j : Fin 4,
      g (3, j) + g (3, j + 1) + g (0, (j + 1).rev) + g (0, j.rev) = 34) :
    IsC4FaceMagicK44 g 34 :=
  isC4FaceMagicK44_iff.mpr ⟨⟨Function.LeftInverse.injective hinv, hbdd⟩, hint, hseam⟩

/-- Every labeling in `stdVertList` is $C_4$-face-magic on `kleinGridGraph44` with value `34`. -/
theorem stdVertList_isC4FaceMagicK44 {x : Fin 4 × Fin 4 → ℕ} (hx : x ∈ stdVertList) :
    IsC4FaceMagicK44 x 34 := by
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact isC4FaceMagicK44_of_check (by decide) (by decide) (by decide) (by decide)

/-- Every labeling in `stdVertList` is a standard labeling. -/
theorem stdVertList_isStandardLabeling {x : Fin 4 × Fin 4 → ℕ} (hx : x ∈ stdVertList) :
    IsStandardLabeling x := by
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide)

/-- Every labeling in `stdVertList` satisfies `edgeSumA1 x = 17`. -/
theorem stdVertList_edgeSumA1 {x : Fin 4 × Fin 4 → ℕ} (hx : x ∈ stdVertList) :
    edgeSumA1 x = 17 := by
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [edgeSumA1_def]; rfl)

/-- Every labeling in `stdVertList` is vertically pairwise balanced for magic value `34`. -/
theorem stdVertList_isVerticallyPairwiseBalanced {x : Fin 4 × Fin 4 → ℕ} (hx : x ∈ stdVertList) :
    IsVerticallyPairwiseBalanced x 34 :=
  (isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen (stdVertList_isC4FaceMagicK44 hx)).mpr
    (stdVertList_edgeSumA1 hx)

/-- The three `stdVertA2Eq18_*` labelings have `edgeSumA2 = 18`. -/
theorem stdVertA2Eq18_edgeSumA2 :
    edgeSumA2 stdVertA2Eq18_1 = 18 ∧
      edgeSumA2 stdVertA2Eq18_2 = 18 ∧
      edgeSumA2 stdVertA2Eq18_3 = 18 := by
  simp only [edgeSumA2_def]; decide

/-- The three `stdVertA2Eq19_*` labelings have `edgeSumA2 = 19`. -/
theorem stdVertA2Eq19_edgeSumA2 :
    edgeSumA2 stdVertA2Eq19_1 = 19 ∧
      edgeSumA2 stdVertA2Eq19_2 = 19 ∧
      edgeSumA2 stdVertA2Eq19_3 = 19 := by
  simp only [edgeSumA2_def]; decide

/-- The three `stdVertA2Eq21_*` labelings have `edgeSumA2 = 21`. -/
theorem stdVertA2Eq21_edgeSumA2 :
    edgeSumA2 stdVertA2Eq21_1 = 21 ∧
      edgeSumA2 stdVertA2Eq21_2 = 21 ∧
      edgeSumA2 stdVertA2Eq21_3 = 21 := by
  simp only [edgeSumA2_def]; decide

/-- The three `stdVertA2Eq25_*` labelings have `edgeSumA2 = 25`. -/
theorem stdVertA2Eq25_edgeSumA2 :
    edgeSumA2 stdVertA2Eq25_1 = 25 ∧
      edgeSumA2 stdVertA2Eq25_2 = 25 ∧
      edgeSumA2 stdVertA2Eq25_3 = 25 := by
  simp only [edgeSumA2_def]; decide

private def stdVertParamGrid (c q p r : ℕ) : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1         | (0, 1) => 16        | (0, 2) => c            | (0, 3) => 17 - c
  | (1, 0) => p         | (1, 1) => 17 - p    | (1, 2) => p + 1 - c    | (1, 3) => 16 + c - p
  | (2, 0) => q         | (2, 1) => 17 - q    | (2, 2) => q + c - 1    | (2, 3) => 18 - c - q
  | (3, 0) => r         | (3, 1) => 17 - r    | (3, 2) => r + 1 - c    | (3, 3) => 16 + c - r

private lemma eq_stdVertParamGrid {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) (h00 : x (0, 0) = 1) (ha1 : edgeSumA1 x = 17) :
    x = stdVertParamGrid (x (0, 2)) (x (2, 0)) (x (1, 0)) (x (3, 0)) := by
  have h01 : x (0, 1) = 16 := by have h := edgeSumA1_def x ▸ ha1; omega
  have ha2 : edgeSumA2 x = 16 + x (0, 2) := by rw [edgeSumA2_def, h01]
  have h03 : x (0, 2) + x (0, 3) = 17 := (even_col_edge_sum_eq_edgeSumA1 hx 0 1).trans ha1
  have ha3 : edgeSumA3 x = 18 - x (0, 2) := by rw [edgeSumA3_def, h00]; omega
  have h21 : x (2, 0) + x (2, 1) = 17 := (even_col_edge_sum_eq_edgeSumA1 hx 1 0).trans ha1
  have h22 : x (2, 1) + x (2, 2) = 16 + x (0, 2) :=
    (even_col_mid_sum_eq_edgeSumA2 hx 1).trans ha2
  have h23 : x (2, 3) + x (2, 0) = 18 - x (0, 2) :=
    (even_col_wrap_sum_eq_edgeSumA3 hx 1).trans ha3
  have h11 : x (1, 0) + x (1, 1) = 17 := by
    have h : x (1, 0) + x (1, 1) = 34 - edgeSumA1 x := odd_col_edge_sum_eq_sub_edgeSumA1 hx 0 0
    omega
  have h12 : x (1, 1) + x (1, 2) + (16 + x (0, 2)) = 34 := by
    rw [← ha2]; exact odd_col_mid_sum_add_edgeSumA2_eq hx 0
  have h13 : x (1, 3) + x (1, 0) + (18 - x (0, 2)) = 34 := by
    rw [← ha3]; exact odd_col_wrap_sum_add_edgeSumA3_eq hx 0
  have h31 : x (3, 0) + x (3, 1) = 17 := by
    have h : x (3, 0) + x (3, 1) = 34 - edgeSumA1 x := odd_col_edge_sum_eq_sub_edgeSumA1 hx 1 0
    omega
  have h32 : x (3, 1) + x (3, 2) + (16 + x (0, 2)) = 34 := by
    rw [← ha2]; exact odd_col_mid_sum_add_edgeSumA2_eq hx 1
  have h33 : x (3, 3) + x (3, 0) + (18 - x (0, 2)) = 34 := by
    rw [← ha3]; exact odd_col_wrap_sum_add_edgeSumA3_eq hx 1
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · rfl
  · change x (0, 3) = 17 - x (0, 2); omega
  · rfl
  · change x (1, 1) = 17 - x (1, 0); omega
  · change x (1, 2) = x (1, 0) + 1 - x (0, 2); omega
  · change x (1, 3) = 16 + x (0, 2) - x (1, 0); omega
  · rfl
  · change x (2, 1) = 17 - x (2, 0); omega
  · change x (2, 2) = x (2, 0) + x (0, 2) - 1; omega
  · change x (2, 3) = 18 - x (0, 2) - x (2, 0); omega
  · rfl
  · change x (3, 1) = 17 - x (3, 0); omega
  · change x (3, 2) = x (3, 0) + 1 - x (0, 2); omega
  · change x (3, 3) = 16 + x (0, 2) - x (3, 0); omega

private def allIn16 (L : List ℕ) : Bool :=
  L.all fun v ↦ decide (1 ≤ v ∧ v ≤ 16)

private def listNodupBool : List ℕ → Bool
  | [] => true
  | v :: vs => !(vs.contains v) && listNodupBool vs

private lemma allIn16_eq_true {L : List ℕ} (h : ∀ v ∈ L, 1 ≤ v ∧ v ≤ 16) :
    allIn16 L = true :=
  List.all_eq_true.mpr fun v hv ↦ decide_eq_true (h v hv)

private lemma listNodupBool_eq_true {L : List ℕ} (h : L.Nodup) :
    listNodupBool L = true := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp h
    simp [listNodupBool, hv, ih hvs]

private def validCQList : List (ℕ × ℕ) :=
  (List.finRange 14).flatMap fun c' ↦
    (List.finRange 6).filterMap fun q' ↦
      let c := c'.1 + 2
      let q := q'.1 + 2
      let L := [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q]
      if decide (q < 18 - c - q) && allIn16 L && listNodupBool L then some (c, q) else none

private def validCQPList : List (ℕ × ℕ × ℕ) :=
  validCQList.flatMap fun ⟨c, q⟩ ↦
    (List.finRange 7).filterMap fun p' ↦
      let p := p'.1 + 9
      let L := [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
                p, 17 - p, p + 1 - c, 16 + c - p]
      if decide (p > 16 + c - p) && allIn16 L && listNodupBool L then some (c, q, p) else none

private def validCQPRList : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 3, 12, 10), (2, 5, 14, 10), (2, 7, 14, 12),
   (3, 2, 12, 11), (3, 5, 15, 11), (3, 6, 15, 12),
   (5, 2, 14, 13), (5, 3, 15, 13), (5, 4, 15, 14),
   (9, 2, 14, 13), (9, 3, 15, 13), (9, 4, 15, 14)]

private lemma mem_validCQPRList_of_validCQP :
    ∀ t ∈ validCQPList, ∀ r' : Fin 7,
      let c := t.1; let q := t.2.1; let p := t.2.2; let r := r'.1 + 9
      let L := [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
                p, 17 - p, p + 1 - c, 16 + c - p,
                r, 17 - r, r + 1 - c, 16 + c - r]
      r > 16 + c - r ∧ min (17 - p) (p + 1 - c) < min (17 - r) (r + 1 - c) ∧
        allIn16 L = true ∧ listNodupBool L = true →
      (c, q, p, r) ∈ validCQPRList := by
  decide

private lemma stdVertParamGrid_mem_stdVertList {c q p r : ℕ}
    (hm : (c, q, p, r) ∈ validCQPRList) :
    stdVertParamGrid c q p r ∈ stdVertList := by
  simp only [validCQPRList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false]
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)
  · exact Or.inr (Or.inl (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl))
  · exact Or.inr (Or.inr (Or.inl (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)))))))))))

private def verts02 : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (2, 0), (2, 1), (2, 2), (2, 3)]

private def verts021 : List (Fin 4 × Fin 4) :=
  verts02 ++ [(1, 0), (1, 1), (1, 2), (1, 3)]

private def verts0213 : List (Fin 4 × Fin 4) :=
  verts021 ++ [(3, 0), (3, 1), (3, 2), (3, 3)]

private lemma mem_stdVertList_of_standard_edgeSumA1_seventeen
    {x : Fin 4 × Fin 4 → ℕ} (hx : IsC4FaceMagicK44 x 34) (hstd : IsStandardLabeling x)
    (ha1 : edgeSumA1 x = 17) : x ∈ stdVertList := by
  obtain ⟨⟨hinj, hbdd⟩, -, -⟩ := isC4FaceMagicK44_iff.mp hx
  obtain ⟨hps, hc1, hc2, hc3⟩ := isStandardLabeling_iff.mp hstd
  obtain ⟨h00, hmin⟩ := isProperlySymmetrized_iff.mp hps
  have hx_eq := eq_stdVertParamGrid hx h00 ha1
  set c := x (0, 2); set q := x (2, 0); set p := x (1, 0); set r := x (3, 0)
  have h01 : x (0, 1) = 16 := by have h := edgeSumA1_def x ▸ ha1; omega
  have hc_ne1 : c ≠ 1 := fun h ↦ absurd (hinj (h.trans h00.symm)) (by decide)
  have hc_ne16 : c ≠ 16 := fun h ↦ absurd (hinj (h.trans h01.symm)) (by decide)
  have hc_bdd := hbdd (0, 2)
  have hc_range : 2 ≤ c ∧ c ≤ 15 := by omega
  have hq_ne1 : q ≠ 1 := fun h ↦ absurd (hinj (h.trans h00.symm)) (by decide)
  have hq_bdd := hbdd (2, 0)
  have h23_eq : x (2, 3) + q = 18 - c := by
    have ha3 : edgeSumA3 x = 18 - c := by
      have h03 : c + x (0, 3) = 17 := (even_col_edge_sum_eq_edgeSumA1 hx 0 1).trans ha1
      rw [edgeSumA3_def, h00]; omega
    exact (even_col_wrap_sum_eq_edgeSumA3 hx 1).trans ha3
  have hq_range : 2 ≤ q ∧ q ≤ 7 := by omega
  have hp_ne16 : p ≠ 16 := fun h ↦ absurd (hinj (h.trans h01.symm)) (by decide)
  have hp_bdd := hbdd (1, 0)
  have h13_eq : x (1, 3) + p + (18 - c) = 34 := by
    have ha3 : edgeSumA3 x = 18 - c := by
      have h03 : c + x (0, 3) = 17 := (even_col_edge_sum_eq_edgeSumA1 hx 0 1).trans ha1
      rw [edgeSumA3_def, h00]; omega
    rw [← ha3]; exact odd_col_wrap_sum_add_edgeSumA3_eq hx 0
  have hp_range : 9 ≤ p ∧ p ≤ 15 := by omega
  have hr_ne16 : r ≠ 16 := fun h ↦ absurd (hinj (h.trans h01.symm)) (by decide)
  have hr_bdd := hbdd (3, 0)
  have h33_eq : x (3, 3) + r + (18 - c) = 34 := by
    have ha3 : edgeSumA3 x = 18 - c := by
      have h03 : c + x (0, 3) = 17 := (even_col_edge_sum_eq_edgeSumA1 hx 0 1).trans ha1
      rw [edgeSumA3_def, h00]; omega
    rw [← ha3]; exact odd_col_wrap_sum_add_edgeSumA3_eq hx 1
  have hr_range : 9 ≤ r ∧ r ≤ 15 := by omega
  let c' : Fin 14 := ⟨c - 2, by omega⟩
  let q' : Fin 6 := ⟨q - 2, by omega⟩
  let p' : Fin 7 := ⟨p - 9, by omega⟩
  let r' : Fin 7 := ⟨r - 9, by omega⟩
  have hc' : c'.1 + 2 = c := by change c - 2 + 2 = c; omega
  have hq' : q'.1 + 2 = q := by change q - 2 + 2 = q; omega
  have hp' : p'.1 + 9 = p := by change p - 9 + 9 = p; omega
  have hr' : r'.1 + 9 = r := by change r - 9 + 9 = r; omega
  have hmap8 : verts02.map x = [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q] := by
    conv_lhs => rw [hx_eq]
    rfl
  have hnodup8 : listNodupBool [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q] = true :=
    listNodupBool_eq_true (hmap8 ▸ (by decide : verts02.Nodup).map hinj)
  have hbdd8 : allIn16 [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q] = true :=
    allIn16_eq_true fun v hv ↦ by
      rw [← hmap8] at hv; obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv; exact hbdd u
  have hmap12 : verts021.map x =
      [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
       p, 17 - p, p + 1 - c, 16 + c - p] := by
    conv_lhs => rw [hx_eq]
    rfl
  have hnodup12 : listNodupBool [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
      p, 17 - p, p + 1 - c, 16 + c - p] = true :=
    listNodupBool_eq_true (hmap12 ▸ (by decide : verts021.Nodup).map hinj)
  have hbdd12 : allIn16 [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
      p, 17 - p, p + 1 - c, 16 + c - p] = true :=
    allIn16_eq_true fun v hv ↦ by
      rw [← hmap12] at hv; obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv; exact hbdd u
  have hmap16 : verts0213.map x =
      [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
       p, 17 - p, p + 1 - c, 16 + c - p,
       r, 17 - r, r + 1 - c, 16 + c - r] := by
    conv_lhs => rw [hx_eq]
    rfl
  have hnodup16 : listNodupBool [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
      p, 17 - p, p + 1 - c, 16 + c - p, r, 17 - r, r + 1 - c, 16 + c - r] = true :=
    listNodupBool_eq_true (hmap16 ▸ (by decide : verts0213.Nodup).map hinj)
  have hbdd16 : allIn16 [1, 16, c, 17 - c, q, 17 - q, q + c - 1, 18 - c - q,
      p, 17 - p, p + 1 - c, 16 + c - p, r, 17 - r, r + 1 - c, 16 + c - r] = true :=
    allIn16_eq_true fun v hv ↦ by
      rw [← hmap16] at hv; obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv; exact hbdd u
  have hcq_mem : (c, q) ∈ validCQList := by
    rw [validCQList, List.mem_flatMap]
    refine ⟨c', List.mem_finRange c', List.mem_filterMap.mpr ⟨q', List.mem_finRange q', ?_⟩⟩
    have hq_lt : q < 18 - c - q := by omega
    simp only [hc', hq', decide_eq_true hq_lt, hbdd8, hnodup8, Bool.and_self, ↓reduceIte]
  have hcqp_mem : (c, q, p) ∈ validCQPList := by
    rw [validCQPList, List.mem_flatMap]
    refine ⟨(c, q), hcq_mem, List.mem_filterMap.mpr ⟨p', List.mem_finRange p', ?_⟩⟩
    have hp_gt : p > 16 + c - p := by omega
    simp only [hp', decide_eq_true hp_gt, hbdd12, hnodup12, Bool.and_self, ↓reduceIte]
  have hmin' : min (17 - p) (p + 1 - c) < min (17 - r) (r + 1 - c) := by
    have e11 : x (1, 1) = 17 - p := by rw [hx_eq]; rfl
    have e12 : x (1, 2) = p + 1 - c := by rw [hx_eq]; rfl
    have e31 : x (3, 1) = 17 - r := by rw [hx_eq]; rfl
    have e32 : x (3, 2) = r + 1 - c := by rw [hx_eq]; rfl
    rwa [e11, e12, e31, e32] at hmin
  have hcqpr_mem : (c, q, p, r) ∈ validCQPRList := by
    have hstep := mem_validCQPRList_of_validCQP (c, q, p) hcqp_mem r'
    simp only [hr'] at hstep
    exact hstep ⟨by omega, hmin', hbdd16, hnodup16⟩
  rw [hx_eq]
  exact stdVertParamGrid_mem_stdVertList hcqpr_mem

/-- Complete classification of standard $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ with
`edgeSumA1 x = 17`: they are precisely the 12 labelings in `stdVertList` with face-magic value
`34`. -/
theorem isStandard_edgeSumA1_eq_seventeen_iff {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ edgeSumA1 x = 17) ↔
      x ∈ stdVertList ∧ val = 34 := by
  constructor
  · rintro ⟨hx, hstd, ha1⟩
    obtain rfl := hx.eq_thirtyFour
    exact ⟨mem_stdVertList_of_standard_edgeSumA1_seventeen hx hstd ha1, rfl⟩
  · rintro ⟨hmem, rfl⟩
    exact ⟨stdVertList_isC4FaceMagicK44 hmem, stdVertList_isStandardLabeling hmem,
      stdVertList_edgeSumA1 hmem⟩

/-- Specialized `val = 34` classification of standard $C_4$-face-magic labelings with
`edgeSumA1 x = 17`. -/
theorem isStandard_edgeSumA1_eq_seventeen_thirtyFour_iff {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ edgeSumA1 x = 17) ↔ x ∈ stdVertList := by
  simpa using isStandard_edgeSumA1_eq_seventeen_iff (x := x) (val := 34)

/-- A labeling `x` is a standard vertically pairwise balanced $C_4$-face-magic labeling on
$\mathcal{K}_{4,4}$ with magic value `34` if and only if `x ∈ stdVertList`. -/
theorem isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList {x : Fin 4 × Fin 4 → ℕ} :
    (IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x 34) ↔
      x ∈ stdVertList := by
  refine ⟨fun ⟨hx, hstd, hvpb⟩ ↦ ?_, fun hmem ↦
    ⟨stdVertList_isC4FaceMagicK44 hmem, stdVertList_isStandardLabeling hmem,
     stdVertList_isVerticallyPairwiseBalanced hmem⟩⟩
  exact isStandard_edgeSumA1_eq_seventeen_thirtyFour_iff.mp
    ⟨hx, hstd, (isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen hx).mp hvpb⟩

/-- Arbitrary-value classification of standard vertically pairwise balanced $C_4$-face-magic
labelings on $\mathcal{K}_{4,4}$. -/
theorem isVerticallyPairwiseBalanced_isStandard_val_iff_mem_stdVertList
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} :
    (IsC4FaceMagicK44 x val ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x val) ↔
      x ∈ stdVertList ∧ val = 34 := by
  constructor
  · rintro ⟨hx, hstd, hvpb⟩
    obtain rfl := hx.eq_thirtyFour
    exact ⟨isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList.mp ⟨hx, hstd, hvpb⟩, rfl⟩
  · rintro ⟨hmem, rfl⟩
    exact isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList.mpr hmem

/-- Permissible `edgeSumA2` values for vertically pairwise balanced $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ anchored at `x (0, 0) = 1`: `edgeSumA2 x ∈ {18, 19, 21, 25}`. -/
theorem isVerticallyPairwiseBalanced_edgeSumA2_mem {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) (h00 : x (0, 0) = 1) (ha1 : edgeSumA1 x = 17) :
    edgeSumA2 x ∈ ({18, 19, 21, 25} : Set ℕ) := by
  have hinj : Function.Injective x := (isC4FaceMagicK44_iff.mp hx).1.1
  have hne : min (x (1, 1)) (x (1, 2)) ≠ min (x (3, 1)) (x (3, 2)) := by
    rcases min_choice (x (1, 1)) (x (1, 2)) with h₁ | h₁ <;>
      rcases min_choice (x (3, 1)) (x (3, 2)) with h₂ | h₂ <;>
      rw [h₁, h₂] <;> intro heq <;> have hv := hinj heq <;> revert hv <;> decide
  obtain ⟨w, hw_magic, hw_ps, hw_col0⟩ :
      ∃ w : Fin 4 × Fin 4 → ℕ,
        IsC4FaceMagicK44 w 34 ∧ IsProperlySymmetrized w ∧ ∀ j, w (0, j) = x (0, j) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, hx, isProperlySymmetrized_iff.mpr ⟨h00, hlt⟩, fun _ ↦ rfl⟩
    · refine ⟨labelAct symV x, (isC4FaceMagicK44_labelAct_iff symV).mpr hx,
        isProperlySymmetrized_iff.mpr ⟨by simpa using h00, ?_⟩, fun j ↦ by simp⟩
      have h1 : min (labelAct symV x (1, 1)) (labelAct symV x (1, 2)) =
          min (x (3, 1)) (x (3, 2)) := by
        simp only [labelAct_apply, symV_symm_apply]; exact min_comm (x (3, 2)) (x (3, 1))
      have h3 : min (labelAct symV x (3, 1)) (labelAct symV x (3, 2)) =
          min (x (1, 1)) (x (1, 2)) := by
        simp only [labelAct_apply, symV_symm_apply]; exact min_comm (x (1, 2)) (x (1, 1))
      rw [h1, h3]; exact hgt
  obtain ⟨y, ⟨hy_magic, hy_std, hy_eqv⟩, -⟩ :=
    existsUnique_standardLabeling_vertCycleEquiv hw_magic hw_ps
  obtain ⟨b, rfl⟩ := isVerticalCycleEquiv_iff_exists_combo.mp hy_eqv
  have hy_a1 : edgeSumA1 (vertCycleCombo b w) = 17 := by
    rw [edgeSumA1_def, vertCycleCombo_zero, vertCycleCombo_zero, hw_col0, hw_col0, ← edgeSumA1_def]
    exact ha1
  have hy_a2 : edgeSumA2 (vertCycleCombo b w) = edgeSumA2 x := by
    rw [edgeSumA2_def, vertCycleCombo_zero, vertCycleCombo_zero, hw_col0, hw_col0, ← edgeSumA2_def]
  have hy_mem : vertCycleCombo b w ∈ stdVertList :=
    isStandard_edgeSumA1_eq_seventeen_thirtyFour_iff.mp ⟨hy_magic, hy_std, hy_a1⟩
  rw [← hy_a2]
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false] at hy_mem
  rcases hy_mem with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h, edgeSumA2_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)

/-- There are `12` standard vertically pairwise balanced $C_4$-face-magic labelings on
$\mathcal{K}_{4,4}$ with magic value `34`. -/
theorem natCard_standard_verticallyBalanced :
    Nat.card {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x 34} = 12 := by
  classical
  let s : Finset (Fin 4 × Fin 4 → ℕ) := stdVertList.toFinset
  have hs_card : s.card = 12 := by
    dsimp only [s]
    rw [List.toFinset_card_of_nodup stdVertList_nodup, stdVertList_length]
  let e : {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x 34} ≃
      {x : Fin 4 × Fin 4 → ℕ // x ∈ s} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, List.mem_toFinset.mpr
        (isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList.mp hx)⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x,
        isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList.mpr (List.mem_toFinset.mp hx)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hs_card]

/-! ### 3. Fundamentally Standard Labelings, Pseudo-Standard Labelings, and Typographical Check -/

/-- A labeling `x : Fin 4 × Fin 4 → ℕ` is fundamentally standard if it is one of the first two
standard vertically pairwise balanced labelings in each of the four `edgeSumA2` families
`{18, 19, 21, 25}`. -/
@[expose] def IsFundamentallyStandard (x : Fin 4 × Fin 4 → ℕ) : Prop :=
  x ∈ [stdVertA2Eq18_1, stdVertA2Eq18_2, stdVertA2Eq19_1, stdVertA2Eq19_2,
       stdVertA2Eq21_1, stdVertA2Eq21_2, stdVertA2Eq25_1, stdVertA2Eq25_2]

/-- Definitional unfolding of `IsFundamentallyStandard`. -/
theorem isFundamentallyStandard_def (x : Fin 4 × Fin 4 → ℕ) :
    IsFundamentallyStandard x =
      (x ∈ [stdVertA2Eq18_1, stdVertA2Eq18_2, stdVertA2Eq19_1, stdVertA2Eq19_2,
            stdVertA2Eq21_1, stdVertA2Eq21_2, stdVertA2Eq25_1, stdVertA2Eq25_2]) := rfl

/-- Explicit membership characterization of `IsFundamentallyStandard`. -/
theorem isFundamentallyStandard_iff {x : Fin 4 × Fin 4 → ℕ} :
    IsFundamentallyStandard x ↔
      x ∈ [stdVertA2Eq18_1, stdVertA2Eq18_2, stdVertA2Eq19_1, stdVertA2Eq19_2,
           stdVertA2Eq21_1, stdVertA2Eq21_2, stdVertA2Eq25_1, stdVertA2Eq25_2] := Iff.rfl

/-- Every fundamentally standard labeling belongs to `stdVertList`. -/
theorem isFundamentallyStandard_mem_stdVertList {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsFundamentallyStandard x) : x ∈ stdVertList := by
  rw [isFundamentallyStandard_iff] at hx
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  tauto

/-- Every fundamentally standard labeling is $C_4$-face-magic with magic value `34`. -/
theorem isFundamentallyStandard_isC4FaceMagicK44 {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsFundamentallyStandard x) : IsC4FaceMagicK44 x 34 :=
  stdVertList_isC4FaceMagicK44 (isFundamentallyStandard_mem_stdVertList hx)

/-- Every fundamentally standard labeling is a standard labeling. -/
theorem isFundamentallyStandard_isStandardLabeling {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsFundamentallyStandard x) : IsStandardLabeling x :=
  stdVertList_isStandardLabeling (isFundamentallyStandard_mem_stdVertList hx)

/-- Every fundamentally standard labeling is properly symmetrized. -/
theorem isFundamentallyStandard_isProperlySymmetrized {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsFundamentallyStandard x) : IsProperlySymmetrized x :=
  (isStandardLabeling_iff.mp (isFundamentallyStandard_isStandardLabeling hx)).1

/-- Every fundamentally standard labeling is vertically pairwise balanced for magic value `34`. -/
theorem isFundamentallyStandard_isVerticallyPairwiseBalanced {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsFundamentallyStandard x) : IsVerticallyPairwiseBalanced x 34 :=
  stdVertList_isVerticallyPairwiseBalanced (isFundamentallyStandard_mem_stdVertList hx)

/-- Pseudo-standard vertically pairwise balanced labeling for `edgeSumA2 = 18`, obtained by
applying `elemVertCycle 2` ($\widehat{V}_3$) and `elemVertCycle 3` ($\widehat{V}_4$) to
`stdVertA2Eq18_3`. -/
@[expose] def pseudoStdA2Eq18 : Fin 4 × Fin 4 → ℕ :=
  elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq18_3)

/-- Pseudo-standard vertically pairwise balanced labeling for `edgeSumA2 = 19`, obtained by
applying `elemVertCycle 2` ($\widehat{V}_3$) and `elemVertCycle 3` ($\widehat{V}_4$) to
`stdVertA2Eq19_3`. -/
@[expose] def pseudoStdA2Eq19 : Fin 4 × Fin 4 → ℕ :=
  elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq19_3)

/-- Pseudo-standard vertically pairwise balanced labeling for `edgeSumA2 = 21`, obtained by
applying `elemVertCycle 2` ($\widehat{V}_3$) and `elemVertCycle 3` ($\widehat{V}_4$) to
`stdVertA2Eq21_3`. -/
@[expose] def pseudoStdA2Eq21 : Fin 4 × Fin 4 → ℕ :=
  elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq21_3)

/-- Pseudo-standard vertically pairwise balanced labeling for `edgeSumA2 = 25`, obtained by
applying `elemVertCycle 2` ($\widehat{V}_3$) and `elemVertCycle 3` ($\widehat{V}_4$) to
`stdVertA2Eq25_3`. -/
@[expose] def pseudoStdA2Eq25 : Fin 4 × Fin 4 → ℕ :=
  elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq25_3)

/-- Definitional unfolding of `pseudoStdA2Eq18`. -/
theorem pseudoStdA2Eq18_def :
    pseudoStdA2Eq18 = elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq18_3) := rfl
/-- Definitional unfolding of `pseudoStdA2Eq19`. -/
theorem pseudoStdA2Eq19_def :
    pseudoStdA2Eq19 = elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq19_3) := rfl
/-- Definitional unfolding of `pseudoStdA2Eq21`. -/
theorem pseudoStdA2Eq21_def :
    pseudoStdA2Eq21 = elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq21_3) := rfl
/-- Definitional unfolding of `pseudoStdA2Eq25`. -/
theorem pseudoStdA2Eq25_def :
    pseudoStdA2Eq25 = elemVertCycle 2 (elemVertCycle 3 stdVertA2Eq25_3) := rfl

/-- A labeling `x : Fin 4 × Fin 4 → ℕ` is pseudo-standard if it is one of the four labelings
`pseudoStdA2Eq18`, `pseudoStdA2Eq19`, `pseudoStdA2Eq21`, or `pseudoStdA2Eq25`. -/
@[expose] def IsPseudoStandard (x : Fin 4 × Fin 4 → ℕ) : Prop :=
  x ∈ [pseudoStdA2Eq18, pseudoStdA2Eq19, pseudoStdA2Eq21, pseudoStdA2Eq25]

/-- Definitional unfolding of `IsPseudoStandard`. -/
theorem isPseudoStandard_def (x : Fin 4 × Fin 4 → ℕ) :
    IsPseudoStandard x =
      (x ∈ [pseudoStdA2Eq18, pseudoStdA2Eq19, pseudoStdA2Eq21, pseudoStdA2Eq25]) := rfl

/-- Explicit membership characterization of `IsPseudoStandard`. -/
theorem isPseudoStandard_iff {x : Fin 4 × Fin 4 → ℕ} :
    IsPseudoStandard x ↔
      x ∈ [pseudoStdA2Eq18, pseudoStdA2Eq19, pseudoStdA2Eq21, pseudoStdA2Eq25] := Iff.rfl

private lemma thirdStd_mem_stdVertList :
    stdVertA2Eq18_3 ∈ stdVertList ∧ stdVertA2Eq19_3 ∈ stdVertList ∧
      stdVertA2Eq21_3 ∈ stdVertList ∧ stdVertA2Eq25_3 ∈ stdVertList := by
  simp [stdVertList_def]

/-- Every pseudo-standard labeling is $C_4$-face-magic on `kleinGridGraph44` with value `34`. -/
theorem isPseudoStandard_isC4FaceMagicK44 {x : Fin 4 × Fin 4 → ℕ} (hx : IsPseudoStandard x) :
    IsC4FaceMagicK44 x 34 := by
  obtain ⟨m18, m19, m21, m25⟩ := thirdStd_mem_stdVertList
  simp only [isPseudoStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact isC4FaceMagicK44_elemVertCycle 2
      (isC4FaceMagicK44_elemVertCycle 3 (stdVertList_isC4FaceMagicK44 m18))
  · exact isC4FaceMagicK44_elemVertCycle 2
      (isC4FaceMagicK44_elemVertCycle 3 (stdVertList_isC4FaceMagicK44 m19))
  · exact isC4FaceMagicK44_elemVertCycle 2
      (isC4FaceMagicK44_elemVertCycle 3 (stdVertList_isC4FaceMagicK44 m21))
  · exact isC4FaceMagicK44_elemVertCycle 2
      (isC4FaceMagicK44_elemVertCycle 3 (stdVertList_isC4FaceMagicK44 m25))

/-- Every pseudo-standard labeling is properly symmetrized. -/
theorem isPseudoStandard_isProperlySymmetrized {x : Fin 4 × Fin 4 → ℕ} (hx : IsPseudoStandard x) :
    IsProperlySymmetrized x := by
  obtain ⟨m18, m19, m21, m25⟩ := thirdStd_mem_stdVertList
  simp only [isPseudoStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact isProperlySymmetrized_elemVertCycle (by decide) (isProperlySymmetrized_elemVertCycle
      (by decide) (isStandardLabeling_iff.mp (stdVertList_isStandardLabeling m18)).1)
  · exact isProperlySymmetrized_elemVertCycle (by decide) (isProperlySymmetrized_elemVertCycle
      (by decide) (isStandardLabeling_iff.mp (stdVertList_isStandardLabeling m19)).1)
  · exact isProperlySymmetrized_elemVertCycle (by decide) (isProperlySymmetrized_elemVertCycle
      (by decide) (isStandardLabeling_iff.mp (stdVertList_isStandardLabeling m21)).1)
  · exact isProperlySymmetrized_elemVertCycle (by decide) (isProperlySymmetrized_elemVertCycle
      (by decide) (isStandardLabeling_iff.mp (stdVertList_isStandardLabeling m25)).1)

/-- Every pseudo-standard labeling is vertically pairwise balanced for magic value `34`. -/
theorem isPseudoStandard_isVerticallyPairwiseBalanced {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsPseudoStandard x) : IsVerticallyPairwiseBalanced x 34 := by
  obtain ⟨m18, m19, m21, m25⟩ := thirdStd_mem_stdVertList
  simp only [isPseudoStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact isVerticallyPairwiseBalanced_elemVertCycle 2 (isVerticallyPairwiseBalanced_elemVertCycle
      3 (stdVertList_isVerticallyPairwiseBalanced m18))
  · exact isVerticallyPairwiseBalanced_elemVertCycle 2 (isVerticallyPairwiseBalanced_elemVertCycle
      3 (stdVertList_isVerticallyPairwiseBalanced m19))
  · exact isVerticallyPairwiseBalanced_elemVertCycle 2 (isVerticallyPairwiseBalanced_elemVertCycle
      3 (stdVertList_isVerticallyPairwiseBalanced m21))
  · exact isVerticallyPairwiseBalanced_elemVertCycle 2 (isVerticallyPairwiseBalanced_elemVertCycle
      3 (stdVertList_isVerticallyPairwiseBalanced m25))

/-- No pseudo-standard labeling satisfies `IsStandardLabeling` (since reversing columns `2` and `3`
inverts both `y (2, 0) < y (2, 3)` and `y (3, 0) > y (3, 3)`). -/
theorem isPseudoStandard_not_isStandardLabeling {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsPseudoStandard x) : ¬ IsStandardLabeling x := by
  simp only [isPseudoStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (rw [isStandardLabeling_iff, isProperlySymmetrized_iff]; decide)

/-- Fundamentally standard and pseudo-standard labelings are disjoint classes. -/
theorem isFundamentallyStandard_disjoint_isPseudoStandard {x : Fin 4 × Fin 4 → ℕ}
    (hf : IsFundamentallyStandard x) : ¬ IsPseudoStandard x :=
  fun hp ↦ isPseudoStandard_not_isStandardLabeling hp
    (isFundamentallyStandard_isStandardLabeling hf)

private lemma vertCycleEquiv_elem23 (y : Fin 4 × Fin 4 → ℕ) :
    IsVerticalCycleEquiv (elemVertCycle 2 (elemVertCycle 3 y)) y := by
  refine isVerticalCycleEquiv_iff.mpr ⟨[⟨3, by decide⟩, ⟨2, by decide⟩], ?_⟩
  rw [vertCycleSeq_cons, vertCycleSeq_cons, vertCycleSeq_nil, elemVertCycle_involutive,
    elemVertCycle_involutive]

/-- `pseudoStdA2Eq18` is vertical cycle equivalent to `stdVertA2Eq18_3`. -/
theorem pseudoStdA2Eq18_vertCycleEquiv :
    IsVerticalCycleEquiv pseudoStdA2Eq18 stdVertA2Eq18_3 :=
  vertCycleEquiv_elem23 stdVertA2Eq18_3

/-- `pseudoStdA2Eq19` is vertical cycle equivalent to `stdVertA2Eq19_3`. -/
theorem pseudoStdA2Eq19_vertCycleEquiv :
    IsVerticalCycleEquiv pseudoStdA2Eq19 stdVertA2Eq19_3 :=
  vertCycleEquiv_elem23 stdVertA2Eq19_3

/-- `pseudoStdA2Eq21` is vertical cycle equivalent to `stdVertA2Eq21_3`. -/
theorem pseudoStdA2Eq21_vertCycleEquiv :
    IsVerticalCycleEquiv pseudoStdA2Eq21 stdVertA2Eq21_3 :=
  vertCycleEquiv_elem23 stdVertA2Eq21_3

/-- `pseudoStdA2Eq25` is vertical cycle equivalent to `stdVertA2Eq25_3`. -/
theorem pseudoStdA2Eq25_vertCycleEquiv :
    IsVerticalCycleEquiv pseudoStdA2Eq25 stdVertA2Eq25_3 :=
  vertCycleEquiv_elem23 stdVertA2Eq25_3

/-- Every pseudo-standard labeling is vertical cycle equivalent to the corresponding third standard
labeling in `[stdVertA2Eq18_3, stdVertA2Eq19_3, stdVertA2Eq21_3, stdVertA2Eq25_3]`. -/
theorem isPseudoStandard_exists_vertCycleEquiv {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsPseudoStandard x) :
    ∃ y ∈ [stdVertA2Eq18_3, stdVertA2Eq19_3, stdVertA2Eq21_3, stdVertA2Eq25_3],
      IsVerticalCycleEquiv x y := by
  simp only [isPseudoStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨stdVertA2Eq18_3, by simp, pseudoStdA2Eq18_vertCycleEquiv⟩
  · exact ⟨stdVertA2Eq19_3, by simp, pseudoStdA2Eq19_vertCycleEquiv⟩
  · exact ⟨stdVertA2Eq21_3, by simp, pseudoStdA2Eq21_vertCycleEquiv⟩
  · exact ⟨stdVertA2Eq25_3, by simp, pseudoStdA2Eq25_vertCycleEquiv⟩

/-- Literal $4 \times 4$ array printed in the first pseudo-standard table, where cell `(2, 2)`
prints `1` in place of `10`. -/
@[expose] def fig31LiteralGrid1 : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1  | (0, 1) => 16 | (0, 2) => 2  | (0, 3) => 15
  | (1, 0) => 14 | (1, 1) => 3  | (1, 2) => 13 | (1, 3) => 4
  | (2, 0) => 9  | (2, 1) => 8  | (2, 2) => 1  | (2, 3) => 7
  | (3, 0) => 6  | (3, 1) => 11 | (3, 2) => 5  | (3, 3) => 12

/-- Cell `(2, 2)` of `fig31LiteralGrid1` equals `1`. -/
@[simp, grind =] theorem fig31LiteralGrid1_apply_two_two : fig31LiteralGrid1 (2, 2) = 1 := rfl

/-- Cell `(2, 2)` of `pseudoStdA2Eq18` equals `10`. -/
@[simp, grind =] theorem pseudoStdA2Eq18_apply_two_two : pseudoStdA2Eq18 (2, 2) = 10 := rfl

/-- `fig31LiteralGrid1` agrees with `pseudoStdA2Eq18` at every vertex except `(2, 2)`. -/
theorem fig31LiteralGrid1_eq_iff_ne_two_two (v : Fin 4 × Fin 4) :
    fig31LiteralGrid1 v = pseudoStdA2Eq18 v ↔ v ≠ (2, 2) := by
  revert v; decide

/-- The literal array `fig31LiteralGrid1` is not $C_4$-face-magic for any value `val`, is not
vertically pairwise balanced for value `34`, and differs from `pseudoStdA2Eq18`. -/
theorem not_isC4FaceMagicK44_fig31LiteralGrid1 :
    (∀ val, ¬ IsC4FaceMagicK44 fig31LiteralGrid1 val) ∧
      ¬ IsVerticallyPairwiseBalanced fig31LiteralGrid1 34 ∧
      fig31LiteralGrid1 ≠ pseudoStdA2Eq18 := by
  refine ⟨fun val hmagic ↦ ?_, ?_, fun heq ↦ ?_⟩
  · have hinj := (isC4FaceMagicK44_iff.mp hmagic).1.1
    have hdup : fig31LiteralGrid1 (0, 0) = fig31LiteralGrid1 (2, 2) := rfl
    exact absurd (hinj hdup) (by decide)
  · rw [isVerticallyPairwiseBalanced_thirtyFour_iff]
    intro h; have h21 := h 2 1; revert h21; decide
  · have h22 := congr_fun heq (2, 2); revert h22; decide

/-! ### 4. Scheme Two Binary-Difference Parametrization and Vertical-Cycle Nonequivalence -/

private lemma schemeTwo_param_cases {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    (d₁ = 1 ∧ (d₂ = 2 ∨ d₂ = 4 ∨ d₂ = 8)) ∨
    (d₁ = 2 ∧ (d₂ = 1 ∨ d₂ = 4 ∨ d₂ = 8)) ∨
    (d₁ = 4 ∧ (d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 8)) ∨
    (d₁ = 8 ∧ (d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 4)) := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
  omega

/-- Removing distinct elements `d₁` and `d₂` chosen from `{1, 2, 4, 8}` leaves a nonempty subset
`{1, 2, 4, 8} \ {d₁, d₂}`. -/
theorem schemeTwoRem_nonempty {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    (({1, 2, 4, 8} : Finset ℕ) \ {d₁, d₂}).Nonempty := by
  rcases schemeTwo_param_cases hd₁ hd₂ with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · exact ⟨4, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨4, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩

/-- Explicit $4 \times 4$ Scheme Two grid in terms of four binary-difference parameters
`d₁, d₂, d₃, d₄`. -/
@[expose] def schemeTwoGrid (d₁ d₂ d₃ d₄ : ℕ) : Fin 4 × Fin 4 → ℕ
  | (0, 0) => 1                 | (0, 1) => 16
  | (0, 2) => 1 + d₁            | (0, 3) => 1 + d₂ + d₃ + d₄
  | (1, 0) => 1 + d₁ + d₂ + d₄  | (1, 1) => 1 + d₃
  | (1, 2) => 1 + d₂ + d₄       | (1, 3) => 1 + d₁ + d₃
  | (2, 0) => 1 + d₂            | (2, 1) => 1 + d₁ + d₃ + d₄
  | (2, 2) => 1 + d₁ + d₂       | (2, 3) => 1 + d₃ + d₄
  | (3, 0) => 1 + d₁ + d₄       | (3, 1) => 1 + d₂ + d₃
  | (3, 2) => 1 + d₄            | (3, 3) => 1 + d₁ + d₂ + d₃

/-- Scheme Two $C_4$-face-magic labeling parameterized by `d₁ ∈ {1, 2, 4, 8}` and
`d₂ ∈ {1, 2, 4, 8} \ {d₁}`, with `d₃ = min({1, 2, 4, 8} \ {d₁, d₂})` and
`d₄ = max({1, 2, 4, 8} \ {d₁, d₂})`. -/
@[expose] def schemeTwoLabeling (d₁ d₂ : ℕ)
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) : Fin 4 × Fin 4 → ℕ :=
  schemeTwoGrid d₁ d₂
    ((({1, 2, 4, 8} : Finset ℕ) \ {d₁, d₂}).min' (schemeTwoRem_nonempty hd₁ hd₂))
    ((({1, 2, 4, 8} : Finset ℕ) \ {d₁, d₂}).max' (schemeTwoRem_nonempty hd₁ hd₂))

/-- Definitional unfolding of `schemeTwoLabeling`. -/
theorem schemeTwoLabeling_def (d₁ d₂ : ℕ)
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    schemeTwoLabeling d₁ d₂ hd₁ hd₂ =
      schemeTwoGrid d₁ d₂
        ((({1, 2, 4, 8} : Finset ℕ) \ {d₁, d₂}).min' (schemeTwoRem_nonempty hd₁ hd₂))
        ((({1, 2, 4, 8} : Finset ℕ) \ {d₁, d₂}).max' (schemeTwoRem_nonempty hd₁ hd₂)) := rfl

private lemma min'_max'_pair {a b : ℕ} {s : Finset ℕ}
    (hs : ∀ x, x ∈ s ↔ x = a ∨ x = b) (hab : a ≤ b) (hne : s.Nonempty) :
    s.min' hne = a ∧ s.max' hne = b := by
  refine ⟨le_antisymm (Finset.min'_le s a ((hs a).mpr (Or.inl rfl)))
      (Finset.le_min' s hne a fun x hx ↦ ?_),
    le_antisymm (Finset.max'_le s hne b fun x hx ↦ ?_)
      (Finset.le_max' s b ((hs b).mpr (Or.inr rfl)))⟩
  · rcases (hs x).mp hx with rfl | rfl <;> [exact le_rfl; exact hab]
  · rcases (hs x).mp hx with rfl | rfl <;> [exact hab; exact le_rfl]

private lemma schemeTwoLabeling_eval {d₁ d₂ a b : ℕ}
    {hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ)}
    {hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}}
    (hs : ∀ x, x ∈ (({1, 2, 4, 8} : Finset ℕ) \ {d₁, d₂}) ↔ x = a ∨ x = b)
    (hab : a ≤ b) :
    schemeTwoLabeling d₁ d₂ hd₁ hd₂ = schemeTwoGrid d₁ d₂ a b := by
  obtain ⟨hmin, hmax⟩ := min'_max'_pair hs hab (schemeTwoRem_nonempty hd₁ hd₂)
  rw [schemeTwoLabeling_def, hmin, hmax]

private lemma schemeTwoLabeling_1_2 {hd₁} {hd₂} :
    schemeTwoLabeling 1 2 hd₁ hd₂ = stdVertA2Eq18_1 := by
  rw [schemeTwoLabeling_eval (a := 4) (b := 8) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_1_4 {hd₁} {hd₂} :
    schemeTwoLabeling 1 4 hd₁ hd₂ = stdVertA2Eq18_2 := by
  rw [schemeTwoLabeling_eval (a := 2) (b := 8) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_1_8 {hd₁} {hd₂} :
    schemeTwoLabeling 1 8 hd₁ hd₂ = pseudoStdA2Eq18 := by
  rw [schemeTwoLabeling_eval (a := 2) (b := 4) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_2_1 {hd₁} {hd₂} :
    schemeTwoLabeling 2 1 hd₁ hd₂ = stdVertA2Eq19_1 := by
  rw [schemeTwoLabeling_eval (a := 4) (b := 8) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_2_4 {hd₁} {hd₂} :
    schemeTwoLabeling 2 4 hd₁ hd₂ = stdVertA2Eq19_2 := by
  rw [schemeTwoLabeling_eval (a := 1) (b := 8) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_2_8 {hd₁} {hd₂} :
    schemeTwoLabeling 2 8 hd₁ hd₂ = pseudoStdA2Eq19 := by
  rw [schemeTwoLabeling_eval (a := 1) (b := 4) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_4_1 {hd₁} {hd₂} :
    schemeTwoLabeling 4 1 hd₁ hd₂ = stdVertA2Eq21_1 := by
  rw [schemeTwoLabeling_eval (a := 2) (b := 8) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_4_2 {hd₁} {hd₂} :
    schemeTwoLabeling 4 2 hd₁ hd₂ = stdVertA2Eq21_2 := by
  rw [schemeTwoLabeling_eval (a := 1) (b := 8) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_4_8 {hd₁} {hd₂} :
    schemeTwoLabeling 4 8 hd₁ hd₂ = pseudoStdA2Eq21 := by
  rw [schemeTwoLabeling_eval (a := 1) (b := 2) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_8_1 {hd₁} {hd₂} :
    schemeTwoLabeling 8 1 hd₁ hd₂ = stdVertA2Eq25_1 := by
  rw [schemeTwoLabeling_eval (a := 2) (b := 4) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_8_2 {hd₁} {hd₂} :
    schemeTwoLabeling 8 2 hd₁ hd₂ = stdVertA2Eq25_2 := by
  rw [schemeTwoLabeling_eval (a := 1) (b := 4) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private lemma schemeTwoLabeling_8_4 {hd₁} {hd₂} :
    schemeTwoLabeling 8 4 hd₁ hd₂ = pseudoStdA2Eq25 := by
  rw [schemeTwoLabeling_eval (a := 1) (b := 2) (by intro x; simp; omega) (by omega)]
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- Exact equivalence between the 8 fundamentally standard and 4 pseudo-standard labelings on
$\mathcal{K}_{4,4}$ and the 12 Scheme Two labelings indexed by `d₁ ∈ {1, 2, 4, 8}` and
`d₂ ∈ {1, 2, 4, 8} \ {d₁}`. -/
theorem isFundamentallyOrPseudoStandard_iff_schemeTwo {x : Fin 4 × Fin 4 → ℕ} :
    (IsFundamentallyStandard x ∨ IsPseudoStandard x) ↔
      ∃ (d₁ : ℕ) (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
        (d₂ : ℕ) (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}),
        x = schemeTwoLabeling d₁ d₂ hd₁ hd₂ := by
  constructor
  · rintro (hf | hp)
    · simp only [isFundamentallyStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by simp, 2, by simp, schemeTwoLabeling_1_2.symm⟩
      · exact ⟨1, by simp, 4, by simp, schemeTwoLabeling_1_4.symm⟩
      · exact ⟨2, by simp, 1, by simp, schemeTwoLabeling_2_1.symm⟩
      · exact ⟨2, by simp, 4, by simp, schemeTwoLabeling_2_4.symm⟩
      · exact ⟨4, by simp, 1, by simp, schemeTwoLabeling_4_1.symm⟩
      · exact ⟨4, by simp, 2, by simp, schemeTwoLabeling_4_2.symm⟩
      · exact ⟨8, by simp, 1, by simp, schemeTwoLabeling_8_1.symm⟩
      · exact ⟨8, by simp, 2, by simp, schemeTwoLabeling_8_2.symm⟩
    · simp only [isPseudoStandard_iff, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨1, by simp, 8, by simp, schemeTwoLabeling_1_8.symm⟩
      · exact ⟨2, by simp, 8, by simp, schemeTwoLabeling_2_8.symm⟩
      · exact ⟨4, by simp, 8, by simp, schemeTwoLabeling_4_8.symm⟩
      · exact ⟨8, by simp, 4, by simp, schemeTwoLabeling_8_4.symm⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rcases schemeTwo_param_cases hd₁ hd₂ with
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact Or.inl (by rw [schemeTwoLabeling_1_2, isFundamentallyStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_1_4, isFundamentallyStandard_iff]; simp)
    · exact Or.inr (by rw [schemeTwoLabeling_1_8, isPseudoStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_2_1, isFundamentallyStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_2_4, isFundamentallyStandard_iff]; simp)
    · exact Or.inr (by rw [schemeTwoLabeling_2_8, isPseudoStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_4_1, isFundamentallyStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_4_2, isFundamentallyStandard_iff]; simp)
    · exact Or.inr (by rw [schemeTwoLabeling_4_8, isPseudoStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_8_1, isFundamentallyStandard_iff]; simp)
    · exact Or.inl (by rw [schemeTwoLabeling_8_2, isFundamentallyStandard_iff]; simp)
    · exact Or.inr (by rw [schemeTwoLabeling_8_4, isPseudoStandard_iff]; simp)

/-- Every `schemeTwoLabeling` is $C_4$-face-magic on `kleinGridGraph44` with magic value `34`. -/
theorem schemeTwoLabeling_isC4FaceMagicK44 {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    IsC4FaceMagicK44 (schemeTwoLabeling d₁ d₂ hd₁ hd₂) 34 := by
  rcases isFundamentallyOrPseudoStandard_iff_schemeTwo.mpr ⟨d₁, hd₁, d₂, hd₂, rfl⟩ with hf | hp
  · exact isFundamentallyStandard_isC4FaceMagicK44 hf
  · exact isPseudoStandard_isC4FaceMagicK44 hp

/-- Every `schemeTwoLabeling` is properly symmetrized. -/
theorem schemeTwoLabeling_isProperlySymmetrized {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    IsProperlySymmetrized (schemeTwoLabeling d₁ d₂ hd₁ hd₂) := by
  rcases isFundamentallyOrPseudoStandard_iff_schemeTwo.mpr ⟨d₁, hd₁, d₂, hd₂, rfl⟩ with hf | hp
  · exact isFundamentallyStandard_isProperlySymmetrized hf
  · exact isPseudoStandard_isProperlySymmetrized hp

/-- Every `schemeTwoLabeling` is vertically pairwise balanced for magic value `34`. -/
theorem schemeTwoLabeling_isVerticallyPairwiseBalanced {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    IsVerticallyPairwiseBalanced (schemeTwoLabeling d₁ d₂ hd₁ hd₂) 34 := by
  rcases isFundamentallyOrPseudoStandard_iff_schemeTwo.mpr ⟨d₁, hd₁, d₂, hd₂, rfl⟩ with hf | hp
  · exact isFundamentallyStandard_isVerticallyPairwiseBalanced hf
  · exact isPseudoStandard_isVerticallyPairwiseBalanced hp

/-- Injectivity of the Scheme Two parametrization `(d₁, d₂) ↦ schemeTwoLabeling d₁ d₂ hd₁ hd₂`. -/
theorem schemeTwoLabeling_eq_iff {d₁ d₂ d₁' d₂' : ℕ}
    {hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ)}
    {hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}}
    {hd₁' : d₁' ∈ ({1, 2, 4, 8} : Finset ℕ)}
    {hd₂' : d₂' ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁'}} :
    schemeTwoLabeling d₁ d₂ hd₁ hd₂ = schemeTwoLabeling d₁' d₂' hd₁' hd₂' ↔
      d₁ = d₁' ∧ d₂ = d₂' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have h02 : 1 + d₁ = 1 + d₁' := congr_fun h (0, 2)
  have h20 : 1 + d₂ = 1 + d₂' := congr_fun h (2, 0)
  omega

private def schemeTwoStdRep (d₁ d₂ : ℕ) : Fin 4 × Fin 4 → ℕ :=
  match d₁, d₂ with
  | 1, 2 => stdVertA2Eq18_1 | 1, 4 => stdVertA2Eq18_2 | 1, _ => stdVertA2Eq18_3
  | 2, 1 => stdVertA2Eq19_1 | 2, 4 => stdVertA2Eq19_2 | 2, _ => stdVertA2Eq19_3
  | 4, 1 => stdVertA2Eq21_1 | 4, 2 => stdVertA2Eq21_2 | 4, _ => stdVertA2Eq21_3
  | _, 1 => stdVertA2Eq25_1 | _, 2 => stdVertA2Eq25_2 | _, _ => stdVertA2Eq25_3

private lemma schemeTwoStdRep_spec {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}) :
    schemeTwoStdRep d₁ d₂ ∈ stdVertList ∧
      IsVerticalCycleEquiv (schemeTwoLabeling d₁ d₂ hd₁ hd₂) (schemeTwoStdRep d₁ d₂) := by
  have hrefl := equivalence_isVerticalCycleEquiv.refl
  rcases schemeTwo_param_cases hd₁ hd₂ with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_1_2 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_1_4 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def],
      schemeTwoLabeling_1_8 ▸ pseudoStdA2Eq18_vertCycleEquiv⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_2_1 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_2_4 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def],
      schemeTwoLabeling_2_8 ▸ pseudoStdA2Eq19_vertCycleEquiv⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_4_1 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_4_2 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def],
      schemeTwoLabeling_4_8 ▸ pseudoStdA2Eq21_vertCycleEquiv⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_8_1 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def], schemeTwoLabeling_8_2 ▸ hrefl _⟩
  · exact ⟨by simp [schemeTwoStdRep, stdVertList_def],
      schemeTwoLabeling_8_4 ▸ pseudoStdA2Eq25_vertCycleEquiv⟩

private lemma schemeTwoStdRep_inj {d₁ d₂ d₁' d₂' : ℕ}
    (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁})
    (hd₁' : d₁' ∈ ({1, 2, 4, 8} : Finset ℕ))
    (hd₂' : d₂' ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁'})
    (heq : schemeTwoStdRep d₁ d₂ = schemeTwoStdRep d₁' d₂') :
    d₁ = d₁' ∧ d₂ = d₂' := by
  have hpair :
      (schemeTwoStdRep d₁ d₂ (0, 2), schemeTwoStdRep d₁ d₂ (2, 0)) =
        (schemeTwoStdRep d₁' d₂' (0, 2), schemeTwoStdRep d₁' d₂' (2, 0)) := by
    rw [heq]
  rcases schemeTwo_param_cases hd₁ hd₂ with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
  rcases schemeTwo_param_cases hd₁' hd₂' with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
  first | exact ⟨rfl, rfl⟩ | (revert hpair; decide)

/-- Pairwise vertical-cycle nonequivalence of the 12 Scheme Two labelings: two Scheme Two
labelings are vertical cycle equivalent if and only if they have the same parameters `(d₁, d₂)`. -/
theorem schemeTwoLabeling_vertCycleEquiv_iff {d₁ d₂ d₁' d₂' : ℕ}
    {hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ)}
    {hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}}
    {hd₁' : d₁' ∈ ({1, 2, 4, 8} : Finset ℕ)}
    {hd₂' : d₂' ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁'}} :
    IsVerticalCycleEquiv (schemeTwoLabeling d₁ d₂ hd₁ hd₂)
        (schemeTwoLabeling d₁' d₂' hd₁' hd₂') ↔
      d₁ = d₁' ∧ d₂ = d₂' := by
  refine ⟨fun heqv ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    subst h1 h2; exact equivalence_isVerticalCycleEquiv.refl _⟩
  obtain ⟨hmem, heqv_rep⟩ := schemeTwoStdRep_spec hd₁ hd₂
  obtain ⟨hmem', heqv_rep'⟩ := schemeTwoStdRep_spec hd₁' hd₂'
  have huniq := existsUnique_standardLabeling_vertCycleEquiv
    (schemeTwoLabeling_isC4FaceMagicK44 hd₁ hd₂)
    (schemeTwoLabeling_isProperlySymmetrized hd₁ hd₂)
  have hrep_eq : schemeTwoStdRep d₁ d₂ = schemeTwoStdRep d₁' d₂' :=
    huniq.unique
      ⟨stdVertList_isC4FaceMagicK44 hmem, stdVertList_isStandardLabeling hmem, heqv_rep⟩
      ⟨stdVertList_isC4FaceMagicK44 hmem', stdVertList_isStandardLabeling hmem',
        equivalence_isVerticalCycleEquiv.trans heqv heqv_rep'⟩
  exact schemeTwoStdRep_inj hd₁ hd₂ hd₁' hd₂' hrep_eq

/-- Every properly symmetrized vertically pairwise balanced $C_4$-face-magic labeling on
$\mathcal{K}_{4,4}$ with magic value `34` is vertical cycle equivalent to a `schemeTwoLabeling`. -/
theorem isVerticallyPairwiseBalanced_exists_schemeTwoLabeling {x : Fin 4 × Fin 4 → ℕ}
    (hx : IsC4FaceMagicK44 x 34) (hps : IsProperlySymmetrized x)
    (hvpb : IsVerticallyPairwiseBalanced x 34) :
    ∃ (d₁ : ℕ) (hd₁ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ))
      (d₂ : ℕ) (hd₂ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁}),
      IsVerticalCycleEquiv x (schemeTwoLabeling d₁ d₂ hd₁ hd₂) := by
  obtain ⟨y, ⟨hy_magic, hy_std, hy_eqv⟩, -⟩ :=
    existsUnique_standardLabeling_vertCycleEquiv hx hps
  have hy_vpb : IsVerticallyPairwiseBalanced y 34 :=
    isVerticallyPairwiseBalanced_of_vertCycleEquiv hy_eqv hvpb
  have hy_mem : y ∈ stdVertList :=
    isVerticallyPairwiseBalanced_isStandard_iff_mem_stdVertList.mp ⟨hy_magic, hy_std, hy_vpb⟩
  simp only [stdVertList_def, List.mem_cons, List.not_mem_nil, or_false] at hy_mem
  rcases hy_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp, 2, by simp, schemeTwoLabeling_1_2.symm ▸ hy_eqv⟩
  · exact ⟨1, by simp, 4, by simp, schemeTwoLabeling_1_4.symm ▸ hy_eqv⟩
  · exact ⟨1, by simp, 8, by simp, schemeTwoLabeling_1_8.symm ▸
      equivalence_isVerticalCycleEquiv.trans hy_eqv
        (equivalence_isVerticalCycleEquiv.symm pseudoStdA2Eq18_vertCycleEquiv)⟩
  · exact ⟨2, by simp, 1, by simp, schemeTwoLabeling_2_1.symm ▸ hy_eqv⟩
  · exact ⟨2, by simp, 4, by simp, schemeTwoLabeling_2_4.symm ▸ hy_eqv⟩
  · exact ⟨2, by simp, 8, by simp, schemeTwoLabeling_2_8.symm ▸
      equivalence_isVerticalCycleEquiv.trans hy_eqv
        (equivalence_isVerticalCycleEquiv.symm pseudoStdA2Eq19_vertCycleEquiv)⟩
  · exact ⟨4, by simp, 1, by simp, schemeTwoLabeling_4_1.symm ▸ hy_eqv⟩
  · exact ⟨4, by simp, 2, by simp, schemeTwoLabeling_4_2.symm ▸ hy_eqv⟩
  · exact ⟨4, by simp, 8, by simp, schemeTwoLabeling_4_8.symm ▸
      equivalence_isVerticalCycleEquiv.trans hy_eqv
        (equivalence_isVerticalCycleEquiv.symm pseudoStdA2Eq21_vertCycleEquiv)⟩
  · exact ⟨8, by simp, 1, by simp, schemeTwoLabeling_8_1.symm ▸ hy_eqv⟩
  · exact ⟨8, by simp, 2, by simp, schemeTwoLabeling_8_2.symm ▸ hy_eqv⟩
  · exact ⟨8, by simp, 4, by simp, schemeTwoLabeling_8_4.symm ▸
      equivalence_isVerticalCycleEquiv.trans hy_eqv
        (equivalence_isVerticalCycleEquiv.symm pseudoStdA2Eq25_vertCycleEquiv)⟩

end Papers.arxiv_2606_06817
