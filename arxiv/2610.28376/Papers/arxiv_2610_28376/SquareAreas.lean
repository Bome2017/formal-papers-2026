module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.Defs

/-!
# Square Areas and Type-$\mathrm{a}$ Modifications

This module defines strict square areas of types $\mathrm{a}_{X,Y,Z}$,
$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$, and $\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$, together with
the lightweight interval descriptor `SquareArea`, the type-$\mathrm{a}$ modification operator
`typeAMod`, the three replacement square areas $J_{\mathrm{b}1}, J_{\mathrm{b}2}, J_{\mathrm{a}}$,
length-shrinkage bounds, and the induction-step splitting lemma under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».SquareAreaKind`, `Papers.«arxiv-2610.28376».SquareArea`: descriptor
  for square-area intervals $I = [x, y]$ with kind and colour triple $(X, Y, Z)$.
- `Papers.«arxiv-2610.28376».IsTypeAWit`, `Papers.«arxiv-2610.28376».IsTypeA`,
  `Papers.«arxiv-2610.28376».IsTypeBlWit`, `Papers.«arxiv-2610.28376».IsTypeBl`,
  `Papers.«arxiv-2610.28376».IsTypeBrWit`, `Papers.«arxiv-2610.28376».IsTypeBr`: strict square
  area predicates for a colouring $g : \mathbb{R} \to \{R, G, B\}$.
- `Papers.«arxiv-2610.28376».typeAMod`: the $(I, \delta)$-modification of $g$ on a type-$\mathrm{a}$
  interval.
- `Papers.«arxiv-2610.28376».typeANewJb1`, `Papers.«arxiv-2610.28376».typeANewJb2`,
  `Papers.«arxiv-2610.28376».typeANewJa`: the three replacement square areas after a
  type-$\mathrm{a}$ modification, together with validity and `< 2 / 3` length-shrinkage proofs.
- `Papers.«arxiv-2610.28376».lem_A_splits`: induction-step splitting lemma showing every abelian
  square of a nearby colouring $h$ inside $I \pm \varepsilon$ lies in one of five smaller
  intervals.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.2 and 4.3
  (`defi:strict-square-areas`, `eq:def-A`, `eq:def-B`, `eq:def-B-right`, `def:A-mod`,
  `def:A-new-areas`, `rem:A-new-small`, `lem:A-splits`, `eq:A-new-areas`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Square-area kinds and strict square-area predicates -/

/-- Shape classification of a square area: monochromatic type $\mathrm{a}$, or symmetric type
$\mathrm{b}^{\mathrm{left}}$ / $\mathrm{b}^{\mathrm{right}}$ with inner half-offset $r > 0$. -/
inductive SquareAreaKind : Type
  | typeA : SquareAreaKind
  | typeBl (r : ℝ) : SquareAreaKind
  | typeBr (r : ℝ) : SquareAreaKind

namespace SquareAreaKind

/-- Predicate holding when a `SquareAreaKind` is type $\mathrm{a}$. -/
def isTypeA : SquareAreaKind → Prop
  | .typeA => True
  | _ => False

/-- Predicate holding when a `SquareAreaKind` is type $\mathrm{b}^{\mathrm{left}}$. -/
def isTypeBl : SquareAreaKind → Prop
  | .typeBl _ => True
  | _ => False

/-- Predicate holding when a `SquareAreaKind` is type $\mathrm{b}^{\mathrm{right}}$. -/
def isTypeBr : SquareAreaKind → Prop
  | .typeBr _ => True
  | _ => False

/-- Predicate holding when a `SquareAreaKind` is either type $\mathrm{b}^{\mathrm{left}}$ or
type $\mathrm{b}^{\mathrm{right}}$. -/
def isTypeB : SquareAreaKind → Prop
  | .typeBl _ => True
  | .typeBr _ => True
  | _ => False

@[simp]
theorem isTypeA_typeA : isTypeA .typeA := trivial

@[simp]
theorem not_isTypeA_typeBl (r : ℝ) : ¬ isTypeA (.typeBl r) := by
  intro h; exact h

@[simp]
theorem not_isTypeA_typeBr (r : ℝ) : ¬ isTypeA (.typeBr r) := by
  intro h; exact h

@[simp]
theorem isTypeBl_typeBl (r : ℝ) : isTypeBl (.typeBl r) := trivial

@[simp]
theorem not_isTypeBl_typeA : ¬ isTypeBl .typeA := by
  intro h; exact h

@[simp]
theorem not_isTypeBl_typeBr (r : ℝ) : ¬ isTypeBl (.typeBr r) := by
  intro h; exact h

@[simp]
theorem isTypeBr_typeBr (r : ℝ) : isTypeBr (.typeBr r) := trivial

@[simp]
theorem not_isTypeBr_typeA : ¬ isTypeBr .typeA := by
  intro h; exact h

@[simp]
theorem not_isTypeBr_typeBl (r : ℝ) : ¬ isTypeBr (.typeBl r) := by
  intro h; exact h

@[simp]
theorem isTypeB_typeBl (r : ℝ) : isTypeB (.typeBl r) := trivial

@[simp]
theorem isTypeB_typeBr (r : ℝ) : isTypeB (.typeBr r) := trivial

@[simp]
theorem not_isTypeB_typeA : ¬ isTypeB .typeA := by
  intro h; exact h

theorem isTypeA_iff {k : SquareAreaKind} : k.isTypeA ↔ k = .typeA := by
  cases k <;> simp [isTypeA]

theorem isTypeB_iff {k : SquareAreaKind} : k.isTypeB ↔ k.isTypeBl ∨ k.isTypeBr := by
  cases k <;> simp [isTypeB, isTypeBl, isTypeBr]

end SquareAreaKind

/-- Witness predicate asserting that $I = [x, y]$ is a square area of type $\mathrm{a}_{X,Y,Z}$
for $g$ with margin parameter $\varepsilon > 0$. -/
def IsTypeAWit (g : ℝ → Colour) (x y ε : ℝ) (X Y Z : Colour) : Prop :=
  IsColourPerm X Y Z ∧ x < y ∧ 0 < ε ∧
    (∀ t ∈ Ico (x - ε) x, g t = X) ∧
    (∀ t ∈ Ico x y, g t = Y) ∧
    (∀ t ∈ Ico y (y + ε), g t = Z)

theorem isTypeAWit_def (g : ℝ → Colour) (x y ε : ℝ) (X Y Z : Colour) :
    IsTypeAWit g x y ε X Y Z ↔
      IsColourPerm X Y Z ∧ x < y ∧ 0 < ε ∧
        (∀ t ∈ Ico (x - ε) x, g t = X) ∧
        (∀ t ∈ Ico x y, g t = Y) ∧
        (∀ t ∈ Ico y (y + ε), g t = Z) := by
  rfl

namespace IsTypeAWit

theorem isColourPerm {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) : IsColourPerm X Y Z :=
  h.1

theorem lt {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) : x < y :=
  h.2.1

theorem eps_pos {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) : 0 < ε :=
  h.2.2.1

theorem eq_X {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) {t : ℝ} (ht : t ∈ Ico (x - ε) x) : g t = X :=
  h.2.2.2.1 t ht

theorem eq_Y {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) {t : ℝ} (ht : t ∈ Ico x y) : g t = Y :=
  h.2.2.2.2.1 t ht

theorem eq_Z {g : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) {t : ℝ} (ht : t ∈ Ico y (y + ε)) : g t = Z :=
  h.2.2.2.2.2 t ht

theorem mono {g : ℝ → Colour} {x y ε ε' : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsTypeAWit g x y ε' X Y Z :=
  ⟨h.isColourPerm, h.lt, hε',
    fun t ht ↦ h.eq_X ⟨by linarith [ht.1], ht.2⟩,
    fun t ht ↦ h.eq_Y ht,
    fun t ht ↦ h.eq_Z ⟨ht.1, by linarith [ht.2]⟩⟩

theorem congr_Ico {g g' : ℝ → Colour} {x y ε : ℝ} {X Y Z : Colour}
    (h : IsTypeAWit g x y ε X Y Z) (hgg' : ∀ t ∈ Ico (x - ε) (y + ε), g' t = g t) :
    IsTypeAWit g' x y ε X Y Z := by
  refine ⟨h.isColourPerm, h.lt, h.eps_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hgg' t ⟨ht.1, by linarith [ht.2, h.lt, h.eps_pos]⟩, h.eq_X ht]
  · rw [hgg' t ⟨by linarith [ht.1, h.eps_pos], by linarith [ht.2, h.eps_pos]⟩, h.eq_Y ht]
  · rw [hgg' t ⟨by linarith [ht.1, h.lt, h.eps_pos], ht.2⟩, h.eq_Z ht]

end IsTypeAWit

/-- Predicate asserting that $I = [x, y]$ is a square area of type $\mathrm{a}_{X,Y,Z}$ for $g$. -/
def IsTypeA (g : ℝ → Colour) (x y : ℝ) (X Y Z : Colour) : Prop :=
  ∃ ε : ℝ, IsTypeAWit g x y ε X Y Z

theorem isTypeA_def (g : ℝ → Colour) (x y : ℝ) (X Y Z : Colour) :
    IsTypeA g x y X Y Z ↔ ∃ ε : ℝ, IsTypeAWit g x y ε X Y Z := by
  rfl

theorem IsTypeA.isColourPerm {g : ℝ → Colour} {x y : ℝ} {X Y Z : Colour}
    (h : IsTypeA g x y X Y Z) : IsColourPerm X Y Z := by
  obtain ⟨ε, hε⟩ := h; exact hε.isColourPerm

theorem IsTypeA.lt {g : ℝ → Colour} {x y : ℝ} {X Y Z : Colour}
    (h : IsTypeA g x y X Y Z) : x < y := by
  obtain ⟨ε, hε⟩ := h; exact hε.lt

/-- Witness predicate asserting that $I = [x, y]$ is a square area of type
$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$ for $g$ with margin $\varepsilon > 0$ and inner offset
$0 < r < (y - x) / 2$. -/
def IsTypeBlWit (g : ℝ → Colour) (x y ε r : ℝ) (X Y Z : Colour) : Prop :=
  IsColourPerm X Y Z ∧ 0 < ε ∧ 0 < r ∧ r < (y - x) / 2 ∧
    (∀ t ∈ Ico (x - ε) x, g t = X) ∧
    (∀ t ∈ Ico x (x + r) ∪ Ico (y - r) (y + ε), g t = Y) ∧
    (∀ t ∈ Ico (x + r) (y - r), g t = Z)

theorem isTypeBlWit_def (g : ℝ → Colour) (x y ε r : ℝ) (X Y Z : Colour) :
    IsTypeBlWit g x y ε r X Y Z ↔
      IsColourPerm X Y Z ∧ 0 < ε ∧ 0 < r ∧ r < (y - x) / 2 ∧
        (∀ t ∈ Ico (x - ε) x, g t = X) ∧
        (∀ t ∈ Ico x (x + r) ∪ Ico (y - r) (y + ε), g t = Y) ∧
        (∀ t ∈ Ico (x + r) (y - r), g t = Z) := by
  rfl

namespace IsTypeBlWit

theorem isColourPerm {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) : IsColourPerm X Y Z :=
  h.1

theorem eps_pos {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) : 0 < ε :=
  h.2.1

theorem r_pos {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) : 0 < r :=
  h.2.2.1

theorem r_lt {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) : r < (y - x) / 2 :=
  h.2.2.2.1

theorem lt {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) : x < y := by
  linarith [h.r_pos, h.r_lt]

theorem u_lt_v {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) : x + r < y - r := by
  linarith [h.r_lt]

theorem eq_X {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico (x - ε) x) : g t = X :=
  h.2.2.2.2.1 t ht

theorem eq_Y_left {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico x (x + r)) : g t = Y :=
  h.2.2.2.2.2.1 t (Or.inl ht)

theorem eq_Y_right {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico (y - r) (y + ε)) : g t = Y :=
  h.2.2.2.2.2.1 t (Or.inr ht)

theorem eq_Z {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico (x + r) (y - r)) : g t = Z :=
  h.2.2.2.2.2.2 t ht

theorem mono {g : ℝ → Colour} {x y ε ε' r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsTypeBlWit g x y ε' r X Y Z := by
  refine ⟨h.isColourPerm, hε', h.r_pos, h.r_lt,
    fun t ht ↦ h.eq_X ⟨by linarith [ht.1], ht.2⟩, fun t ht ↦ ?_, fun t ht ↦ h.eq_Z ht⟩
  rcases ht with ht | ht
  · exact h.eq_Y_left ht
  · exact h.eq_Y_right ⟨ht.1, by linarith [ht.2]⟩

theorem congr_Ico {g g' : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBlWit g x y ε r X Y Z) (hgg' : ∀ t ∈ Ico (x - ε) (y + ε), g' t = g t) :
    IsTypeBlWit g' x y ε r X Y Z := by
  refine ⟨h.isColourPerm, h.eps_pos, h.r_pos, h.r_lt, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [hgg' t ⟨ht.1, by linarith [ht.2, h.lt, h.eps_pos]⟩, h.eq_X ht]
  · rcases ht with ht | ht
    · rw [hgg' t ⟨by linarith [ht.1, h.eps_pos],
        by linarith [ht.2, h.u_lt_v, h.r_pos, h.eps_pos]⟩, h.eq_Y_left ht]
    · rw [hgg' t ⟨by linarith [ht.1, h.u_lt_v, h.r_pos, h.eps_pos], ht.2⟩, h.eq_Y_right ht]
  · rw [hgg' t ⟨by linarith [ht.1, h.r_pos, h.eps_pos],
      by linarith [ht.2, h.r_pos, h.eps_pos]⟩, h.eq_Z ht]

end IsTypeBlWit

/-- Predicate asserting that $I = [x, y]$ is a square area of type
$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$ for $g$. -/
def IsTypeBl (g : ℝ → Colour) (x y : ℝ) (X Y Z : Colour) : Prop :=
  ∃ ε r : ℝ, IsTypeBlWit g x y ε r X Y Z

theorem isTypeBl_def (g : ℝ → Colour) (x y : ℝ) (X Y Z : Colour) :
    IsTypeBl g x y X Y Z ↔ ∃ ε r : ℝ, IsTypeBlWit g x y ε r X Y Z := by
  rfl

theorem IsTypeBl.isColourPerm {g : ℝ → Colour} {x y : ℝ} {X Y Z : Colour}
    (h : IsTypeBl g x y X Y Z) : IsColourPerm X Y Z := by
  obtain ⟨_, _, h⟩ := h; exact h.isColourPerm

theorem IsTypeBl.lt {g : ℝ → Colour} {x y : ℝ} {X Y Z : Colour}
    (h : IsTypeBl g x y X Y Z) : x < y := by
  obtain ⟨_, _, h⟩ := h; exact h.lt

/-- Witness predicate asserting that $I = [x, y]$ is a square area of type
$\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$ for $g$ with margin $\varepsilon > 0$ and inner offset
$0 < r < (y - x) / 2$. -/
def IsTypeBrWit (g : ℝ → Colour) (x y ε r : ℝ) (X Y Z : Colour) : Prop :=
  IsColourPerm X Y Z ∧ 0 < ε ∧ 0 < r ∧ r < (y - x) / 2 ∧
    (∀ t ∈ Ico y (y + ε), g t = X) ∧
    (∀ t ∈ Ico (y - r) y ∪ Ico (x - ε) (x + r), g t = Y) ∧
    (∀ t ∈ Ico (x + r) (y - r), g t = Z)

theorem isTypeBrWit_def (g : ℝ → Colour) (x y ε r : ℝ) (X Y Z : Colour) :
    IsTypeBrWit g x y ε r X Y Z ↔
      IsColourPerm X Y Z ∧ 0 < ε ∧ 0 < r ∧ r < (y - x) / 2 ∧
        (∀ t ∈ Ico y (y + ε), g t = X) ∧
        (∀ t ∈ Ico (y - r) y ∪ Ico (x - ε) (x + r), g t = Y) ∧
        (∀ t ∈ Ico (x + r) (y - r), g t = Z) := by
  rfl

namespace IsTypeBrWit

theorem isColourPerm {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) : IsColourPerm X Y Z :=
  h.1

theorem eps_pos {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) : 0 < ε :=
  h.2.1

theorem r_pos {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) : 0 < r :=
  h.2.2.1

theorem r_lt {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) : r < (y - x) / 2 :=
  h.2.2.2.1

theorem lt {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) : x < y := by
  linarith [h.r_pos, h.r_lt]

theorem u_lt_v {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) : x + r < y - r := by
  linarith [h.r_lt]

theorem eq_X {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico y (y + ε)) : g t = X :=
  h.2.2.2.2.1 t ht

theorem eq_Y_right {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico (y - r) y) : g t = Y :=
  h.2.2.2.2.2.1 t (Or.inl ht)

theorem eq_Y_left {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico (x - ε) (x + r)) : g t = Y :=
  h.2.2.2.2.2.1 t (Or.inr ht)

theorem eq_Z {g : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) {t : ℝ} (ht : t ∈ Ico (x + r) (y - r)) : g t = Z :=
  h.2.2.2.2.2.2 t ht

theorem mono {g : ℝ → Colour} {x y ε ε' r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsTypeBrWit g x y ε' r X Y Z := by
  refine ⟨h.isColourPerm, hε', h.r_pos, h.r_lt,
    fun t ht ↦ h.eq_X ⟨ht.1, by linarith [ht.2]⟩, fun t ht ↦ ?_, fun t ht ↦ h.eq_Z ht⟩
  rcases ht with ht | ht
  · exact h.eq_Y_right ht
  · exact h.eq_Y_left ⟨by linarith [ht.1], ht.2⟩

theorem congr_Ico {g g' : ℝ → Colour} {x y ε r : ℝ} {X Y Z : Colour}
    (h : IsTypeBrWit g x y ε r X Y Z) (hgg' : ∀ t ∈ Ico (x - ε) (y + ε), g' t = g t) :
    IsTypeBrWit g' x y ε r X Y Z := by
  refine ⟨h.isColourPerm, h.eps_pos, h.r_pos, h.r_lt, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [hgg' t ⟨by linarith [ht.1, h.lt, h.eps_pos], ht.2⟩, h.eq_X ht]
  · rcases ht with ht | ht
    · rw [hgg' t ⟨by linarith [ht.1, h.u_lt_v, h.r_pos, h.eps_pos],
        by linarith [ht.2, h.eps_pos]⟩, h.eq_Y_right ht]
    · rw [hgg' t ⟨ht.1, by linarith [ht.2, h.u_lt_v, h.r_pos, h.eps_pos]⟩, h.eq_Y_left ht]
  · rw [hgg' t ⟨by linarith [ht.1, h.r_pos, h.eps_pos],
      by linarith [ht.2, h.r_pos, h.eps_pos]⟩, h.eq_Z ht]

end IsTypeBrWit

/-- Predicate asserting that $I = [x, y]$ is a square area of type
$\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$ for $g$. -/
def IsTypeBr (g : ℝ → Colour) (x y : ℝ) (X Y Z : Colour) : Prop :=
  ∃ ε r : ℝ, IsTypeBrWit g x y ε r X Y Z

theorem isTypeBr_def (g : ℝ → Colour) (x y : ℝ) (X Y Z : Colour) :
    IsTypeBr g x y X Y Z ↔ ∃ ε r : ℝ, IsTypeBrWit g x y ε r X Y Z := by
  rfl

theorem IsTypeBr.isColourPerm {g : ℝ → Colour} {x y : ℝ} {X Y Z : Colour}
    (h : IsTypeBr g x y X Y Z) : IsColourPerm X Y Z := by
  obtain ⟨_, _, h⟩ := h; exact h.isColourPerm

theorem IsTypeBr.lt {g : ℝ → Colour} {x y : ℝ} {X Y Z : Colour}
    (h : IsTypeBr g x y X Y Z) : x < y := by
  obtain ⟨_, _, h⟩ := h; exact h.lt

/-- Descriptor of a square area $I = [x, y]$ with shape classification and colour triple
$(X, Y, Z)$. -/
@[ext]
structure SquareArea : Type where
  /-- Left endpoint $x$ of $I = [x, y]$. -/
  x : ℝ
  /-- Right endpoint $y$ of $I = [x, y]$. -/
  y : ℝ
  /-- Shape classification (`typeA`, `typeBl r`, or `typeBr r`). -/
  kind : SquareAreaKind
  /-- First colour parameter $X$. -/
  cX : Colour
  /-- Second colour parameter $Y$. -/
  cY : Colour
  /-- Third colour parameter $Z$. -/
  cZ : Colour

namespace SquareArea

/-- Closed interval $[x, y]$ associated with a `SquareArea`. -/
def set (I : SquareArea) : Set ℝ :=
  Icc I.x I.y

theorem set_def (I : SquareArea) : I.set = Icc I.x I.y := by
  rfl

@[simp]
theorem set_eq (I : SquareArea) : I.set = Icc I.x I.y := by
  rfl

/-- Signed length $y - x$ of a `SquareArea` interval $I = [x, y]$. -/
def length (I : SquareArea) : ℝ :=
  I.y - I.x

theorem length_def (I : SquareArea) : I.length = I.y - I.x := by
  rfl

@[simp]
theorem length_eq (I : SquareArea) : I.length = I.y - I.x := by
  rfl

/-- Witness predicate asserting that `I` is a valid square area for `g` with margin `ε > 0`. -/
def ValidWit (I : SquareArea) (g : ℝ → Colour) (ε : ℝ) : Prop :=
  match I.kind with
  | .typeA => IsTypeAWit g I.x I.y ε I.cX I.cY I.cZ
  | .typeBl r => IsTypeBlWit g I.x I.y ε r I.cX I.cY I.cZ
  | .typeBr r => IsTypeBrWit g I.x I.y ε r I.cX I.cY I.cZ

theorem validWit_def (I : SquareArea) (g : ℝ → Colour) (ε : ℝ) :
    I.ValidWit g ε ↔
      match I.kind with
      | .typeA => IsTypeAWit g I.x I.y ε I.cX I.cY I.cZ
      | .typeBl r => IsTypeBlWit g I.x I.y ε r I.cX I.cY I.cZ
      | .typeBr r => IsTypeBrWit g I.x I.y ε r I.cX I.cY I.cZ := by
  rfl

@[simp]
theorem validWit_typeA_iff {x y : ℝ} {cX cY cZ : Colour} {g : ℝ → Colour} {ε : ℝ} :
    (⟨x, y, .typeA, cX, cY, cZ⟩ : SquareArea).ValidWit g ε ↔ IsTypeAWit g x y ε cX cY cZ := by
  rfl

@[simp]
theorem validWit_typeBl_iff {x y r : ℝ} {cX cY cZ : Colour} {g : ℝ → Colour} {ε : ℝ} :
    (⟨x, y, .typeBl r, cX, cY, cZ⟩ : SquareArea).ValidWit g ε ↔
      IsTypeBlWit g x y ε r cX cY cZ := by
  rfl

@[simp]
theorem validWit_typeBr_iff {x y r : ℝ} {cX cY cZ : Colour} {g : ℝ → Colour} {ε : ℝ} :
    (⟨x, y, .typeBr r, cX, cY, cZ⟩ : SquareArea).ValidWit g ε ↔
      IsTypeBrWit g x y ε r cX cY cZ := by
  rfl

theorem ValidWit.isColourPerm {I : SquareArea} {g : ℝ → Colour} {ε : ℝ}
    (h : I.ValidWit g ε) : IsColourPerm I.cX I.cY I.cZ := by
  cases hk : I.kind with
  | typeA =>
    rw [validWit_def, hk] at h
    exact h.isColourPerm
  | typeBl r =>
    rw [validWit_def, hk] at h
    exact h.isColourPerm
  | typeBr r =>
    rw [validWit_def, hk] at h
    exact h.isColourPerm

theorem ValidWit.lt {I : SquareArea} {g : ℝ → Colour} {ε : ℝ} (h : I.ValidWit g ε) :
    I.x < I.y := by
  cases hk : I.kind with
  | typeA =>
    rw [validWit_def, hk] at h
    exact h.lt
  | typeBl r =>
    rw [validWit_def, hk] at h
    exact h.lt
  | typeBr r =>
    rw [validWit_def, hk] at h
    exact h.lt

theorem ValidWit.length_pos {I : SquareArea} {g : ℝ → Colour} {ε : ℝ} (h : I.ValidWit g ε) :
    0 < I.length :=
  sub_pos.mpr h.lt

theorem ValidWit.intervalLength_eq {I : SquareArea} {g : ℝ → Colour} {ε : ℝ}
    (h : I.ValidWit g ε) : intervalLength I.set = I.length := by
  rw [set_eq, intervalLength_Icc h.lt.le, length_eq]

theorem ValidWit.eps_pos {I : SquareArea} {g : ℝ → Colour} {ε : ℝ} (h : I.ValidWit g ε) :
    0 < ε := by
  cases hk : I.kind with
  | typeA =>
    rw [validWit_def, hk] at h
    exact h.eps_pos
  | typeBl r =>
    rw [validWit_def, hk] at h
    exact h.eps_pos
  | typeBr r =>
    rw [validWit_def, hk] at h
    exact h.eps_pos

theorem ValidWit.mono {I : SquareArea} {g : ℝ → Colour} {ε ε' : ℝ}
    (h : I.ValidWit g ε) (hε' : 0 < ε') (hle : ε' ≤ ε) : I.ValidWit g ε' := by
  cases hk : I.kind with
  | typeA =>
    rw [validWit_def, hk] at h ⊢
    exact h.mono hε' hle
  | typeBl r =>
    rw [validWit_def, hk] at h ⊢
    exact h.mono hε' hle
  | typeBr r =>
    rw [validWit_def, hk] at h ⊢
    exact h.mono hε' hle

theorem ValidWit.congr_Ico {I : SquareArea} {g g' : ℝ → Colour} {ε : ℝ}
    (h : I.ValidWit g ε) (hgg' : ∀ t ∈ Ico (I.x - ε) (I.y + ε), g' t = g t) :
    I.ValidWit g' ε := by
  cases hk : I.kind with
  | typeA =>
    rw [validWit_def, hk] at h ⊢
    exact h.congr_Ico hgg'
  | typeBl r =>
    rw [validWit_def, hk] at h ⊢
    exact h.congr_Ico hgg'
  | typeBr r =>
    rw [validWit_def, hk] at h ⊢
    exact h.congr_Ico hgg'

/-- Predicate asserting that `I` is a valid square area for `g` (for some margin `ε > 0`). -/
def Valid (I : SquareArea) (g : ℝ → Colour) : Prop :=
  ∃ ε : ℝ, I.ValidWit g ε

theorem valid_def (I : SquareArea) (g : ℝ → Colour) :
    I.Valid g ↔ ∃ ε : ℝ, I.ValidWit g ε := by
  rfl

theorem Valid.isColourPerm {I : SquareArea} {g : ℝ → Colour} (h : I.Valid g) :
    IsColourPerm I.cX I.cY I.cZ := by
  obtain ⟨_, h⟩ := h; exact h.isColourPerm

theorem Valid.lt {I : SquareArea} {g : ℝ → Colour} (h : I.Valid g) : I.x < I.y := by
  obtain ⟨_, h⟩ := h; exact h.lt

theorem Valid.length_pos {I : SquareArea} {g : ℝ → Colour} (h : I.Valid g) : 0 < I.length :=
  sub_pos.mpr h.lt

theorem Valid.intervalLength_eq {I : SquareArea} {g : ℝ → Colour} (h : I.Valid g) :
    intervalLength I.set = I.length := by
  obtain ⟨_, h⟩ := h; exact h.intervalLength_eq

end SquareArea

/-! ### Type-$\mathrm{a}$ modifications and new square areas -/

/-- The $(I, \delta)$-modification `typeAMod g x y X Z δ` of a colouring $g$ on a type-$\mathrm{a}$
square area $I = [x, y]$ with outside colours $X, Z$, setting $p := x + (y - x) / 3$, replacing
$[p - \delta/2, p) \cup [p + \delta/4, p + \delta/2)$ with $X$, and replacing $[p, p + \delta/4)$
with $Z$. -/
noncomputable def typeAMod (g : ℝ → Colour) (x y : ℝ) (X Z : Colour) (δ : ℝ) : ℝ → Colour :=
  fun t ↦
    let p := x + (y - x) / 3
    if t ∈ Ico (p - δ / 2) p ∪ Ico (p + δ / 4) (p + δ / 2) then X
    else if t ∈ Ico p (p + δ / 4) then Z
    else g t

theorem typeAMod_def (g : ℝ → Colour) (x y : ℝ) (X Z : Colour) (δ : ℝ) :
    typeAMod g x y X Z δ = fun t ↦
      let p := x + (y - x) / 3
      if t ∈ Ico (p - δ / 2) p ∪ Ico (p + δ / 4) (p + δ / 2) then X
      else if t ∈ Ico p (p + δ / 4) then Z
      else g t := by
  rfl

theorem typeAMod_apply (g : ℝ → Colour) (x y : ℝ) (X Z : Colour) (δ t : ℝ) :
    typeAMod g x y X Z δ t =
      let p := x + (y - x) / 3
      if t ∈ Ico (p - δ / 2) p ∪ Ico (p + δ / 4) (p + δ / 2) then X
      else if t ∈ Ico p (p + δ / 4) then Z
      else g t := by
  rfl

theorem typeAMod_eq_self_of_not_mem {g : ℝ → Colour} {x y δ t : ℝ} {X Z : Colour}
    (ht : t ∉ Ico (x + (y - x) / 3 - δ / 2) (x + (y - x) / 3 + δ / 2)) :
    typeAMod g x y X Z δ t = g t := by
  rw [typeAMod_apply]
  set p := x + (y - x) / 3
  simp only [mem_Ico, not_and, not_lt] at ht
  have h1 : t ∉ Ico (p - δ / 2) p ∪ Ico (p + δ / 4) (p + δ / 2) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact not_le_of_gt h2 (ht h1 |>.trans' (by linarith))
    · exact not_le_of_gt h2 (ht (by linarith))
  have h2 : t ∉ Ico p (p + δ / 4) := by
    rintro ⟨h1, h2⟩
    exact not_le_of_gt (show t < p + δ / 2 by linarith) (ht (by linarith))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

theorem typeAMod_eq_self_of_lt {g : ℝ → Colour} {x y δ t : ℝ} {X Z : Colour}
    (ht : t < x + (y - x) / 3 - δ / 2) :
    typeAMod g x y X Z δ t = g t :=
  typeAMod_eq_self_of_not_mem fun h ↦ not_le_of_gt ht h.1

theorem typeAMod_eq_self_of_le {g : ℝ → Colour} {x y δ t : ℝ} {X Z : Colour}
    (ht : x + (y - x) / 3 + δ / 2 ≤ t) :
    typeAMod g x y X Z δ t = g t :=
  typeAMod_eq_self_of_not_mem fun h ↦ not_lt_of_ge ht h.2

theorem typeAMod_eq_X_left {g : ℝ → Colour} {x y δ t : ℝ} {X Z : Colour}
    (ht : t ∈ Ico (x + (y - x) / 3 - δ / 2) (x + (y - x) / 3)) :
    typeAMod g x y X Z δ t = X := by
  rw [typeAMod_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ht) h

theorem typeAMod_eq_Z {g : ℝ → Colour} {x y δ t : ℝ} {X Z : Colour}
    (ht : t ∈ Ico (x + (y - x) / 3) (x + (y - x) / 3 + δ / 4)) :
    typeAMod g x y X Z δ t = Z := by
  rw [typeAMod_apply]
  set p := x + (y - x) / 3
  have hnot : t ∉ Ico (p - δ / 2) p ∪ Ico (p + δ / 4) (p + δ / 2) := by
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact not_le_of_gt h2 ht.1
    · exact not_lt_of_ge h1 ht.2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

theorem typeAMod_eq_X_right {g : ℝ → Colour} {x y δ t : ℝ} {X Z : Colour}
    (ht : t ∈ Ico (x + (y - x) / 3 + δ / 4) (x + (y - x) / 3 + δ / 2)) :
    typeAMod g x y X Z δ t = X := by
  rw [typeAMod_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ht) h

theorem typeAMod_measurable {g : ℝ → Colour} (hg : Measurable g)
    (x y : ℝ) (X Z : Colour) (δ : ℝ) :
    Measurable (typeAMod g x y X Z δ) := by
  rw [typeAMod_def]
  set p := x + (y - x) / 3
  refine Measurable.ite (measurableSet_Ico.union measurableSet_Ico) measurable_const ?_
  exact Measurable.ite measurableSet_Ico measurable_const hg

theorem typeAMod_nullMeasurable {g : ℝ → Colour} (hg : NullMeasurable g volume)
    (x y : ℝ) (X Z : Colour) (δ : ℝ) :
    NullMeasurable (typeAMod g x y X Z δ) volume := by
  rw [typeAMod_def]
  set p := x + (y - x) / 3
  refine nullMeasurable_ite (measurableSet_Ico.union measurableSet_Ico)
    measurable_const.nullMeasurable ?_
  exact nullMeasurable_ite measurableSet_Ico measurable_const.nullMeasurable hg

theorem typeAMod_support_subset (g : ℝ → Colour) (x y : ℝ) (X Z : Colour) (δ : ℝ) :
    {t : ℝ | typeAMod g x y X Z δ t ≠ g t} ⊆
      Ico (x + (y - x) / 3 - δ / 2) (x + (y - x) / 3 + δ / 2) := by
  intro t ht
  by_contra hnot
  exact ht (typeAMod_eq_self_of_not_mem hnot)

theorem distReal_typeAMod_le (g : ℝ → Colour) (x y : ℝ) (X Z : Colour) (δ : ℝ) :
    distReal (typeAMod g x y X Z δ) g ≤ ENNReal.ofReal δ := by
  rw [distReal_def]
  refine (measure_mono (typeAMod_support_subset g x y X Z δ)).trans ?_
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

theorem distSet_typeAMod_eq_zero_of_disjoint {s : Set ℝ} (g : ℝ → Colour) (x y : ℝ)
    (X Z : Colour) (δ : ℝ)
    (hdisj : Disjoint s (Ico (x + (y - x) / 3 - δ / 2) (x + (y - x) / 3 + δ / 2))) :
    distSet s (typeAMod g x y X Z δ) g = 0 := by
  rw [distSet_def]
  have hempty : {t ∈ s | typeAMod g x y X Z δ t ≠ g t} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hts
    exact typeAMod_eq_self_of_not_mem (disjoint_left.mp hdisj hts)
  rw [hempty, measure_empty]

/-- First new square area $J_{\mathrm{b}1} = [x - \delta/2, p]$ of type
$\mathrm{b}^{\mathrm{right}}_{Z, X, Y}$ after a type-$\mathrm{a}$ modification. -/
noncomputable def typeANewJb1 (x y : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x - δ / 2, x + (y - x) / 3, .typeBr (δ / 2), Z, X, Y⟩

theorem typeANewJb1_def (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeANewJb1 x y X Y Z δ = ⟨x - δ / 2, x + (y - x) / 3, .typeBr (δ / 2), Z, X, Y⟩ := by
  rfl

@[simp] theorem typeANewJb1_x (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).x = x - δ / 2 := by
  rw [typeANewJb1_def]

@[simp] theorem typeANewJb1_y (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).y = x + (y - x) / 3 := by
  rw [typeANewJb1_def]

@[simp] theorem typeANewJb1_kind (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).kind = .typeBr (δ / 2) := by
  rw [typeANewJb1_def]

@[simp] theorem typeANewJb1_cX (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).cX = Z := by
  rw [typeANewJb1_def]

@[simp] theorem typeANewJb1_cY (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).cY = X := by
  rw [typeANewJb1_def]

@[simp] theorem typeANewJb1_cZ (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).cZ = Y := by
  rw [typeANewJb1_def]

theorem typeANewJb1_set (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).set = Icc (x - δ / 2) (x + (y - x) / 3) := by
  rw [typeANewJb1_def, SquareArea.set_eq]

theorem typeANewJb1_length (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb1 x y X Y Z δ).length = (y - x) / 3 + δ / 2 := by
  rw [SquareArea.length_eq, typeANewJb1_x, typeANewJb1_y]; ring

/-- Second new square area $J_{\mathrm{b}2} = [p - \delta/4, p + \delta/2]$ of type
$\mathrm{b}^{\mathrm{right}}_{Y, X, Z}$ after a type-$\mathrm{a}$ modification. -/
noncomputable def typeANewJb2 (x y : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x + (y - x) / 3 - δ / 4, x + (y - x) / 3 + δ / 2, .typeBr (δ / 4), Y, X, Z⟩

theorem typeANewJb2_def (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeANewJb2 x y X Y Z δ =
      ⟨x + (y - x) / 3 - δ / 4, x + (y - x) / 3 + δ / 2, .typeBr (δ / 4), Y, X, Z⟩ := by
  rfl

@[simp] theorem typeANewJb2_x (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).x = x + (y - x) / 3 - δ / 4 := by
  rw [typeANewJb2_def]

@[simp] theorem typeANewJb2_y (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).y = x + (y - x) / 3 + δ / 2 := by
  rw [typeANewJb2_def]

@[simp] theorem typeANewJb2_kind (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).kind = .typeBr (δ / 4) := by
  rw [typeANewJb2_def]

@[simp] theorem typeANewJb2_cX (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).cX = Y := by
  rw [typeANewJb2_def]

@[simp] theorem typeANewJb2_cY (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).cY = X := by
  rw [typeANewJb2_def]

@[simp] theorem typeANewJb2_cZ (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).cZ = Z := by
  rw [typeANewJb2_def]

theorem typeANewJb2_set (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).set =
      Icc (x + (y - x) / 3 - δ / 4) (x + (y - x) / 3 + δ / 2) := by
  rw [typeANewJb2_def, SquareArea.set_eq]

theorem typeANewJb2_length (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJb2 x y X Y Z δ).length = 3 * δ / 4 := by
  rw [SquareArea.length_eq, typeANewJb2_x, typeANewJb2_y]; ring

/-- Third new square area $J_{\mathrm{a}} = [p + \delta/2, y]$ of type $\mathrm{a}_{X,Y,Z}$ after a
type-$\mathrm{a}$ modification. -/
noncomputable def typeANewJa (x y : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x + (y - x) / 3 + δ / 2, y, .typeA, X, Y, Z⟩

theorem typeANewJa_def (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeANewJa x y X Y Z δ = ⟨x + (y - x) / 3 + δ / 2, y, .typeA, X, Y, Z⟩ := by
  rfl

@[simp] theorem typeANewJa_x (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).x = x + (y - x) / 3 + δ / 2 := by
  rw [typeANewJa_def]

@[simp] theorem typeANewJa_y (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).y = y := by
  rw [typeANewJa_def]

@[simp] theorem typeANewJa_kind (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).kind = .typeA := by
  rw [typeANewJa_def]

@[simp] theorem typeANewJa_cX (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).cX = X := by
  rw [typeANewJa_def]

@[simp] theorem typeANewJa_cY (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).cY = Y := by
  rw [typeANewJa_def]

@[simp] theorem typeANewJa_cZ (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).cZ = Z := by
  rw [typeANewJa_def]

theorem typeANewJa_set (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).set = Icc (x + (y - x) / 3 + δ / 2) y := by
  rw [typeANewJa_def, SquareArea.set_eq]

theorem typeANewJa_length (x y : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeANewJa x y X Y Z δ).length = 2 * (y - x) / 3 - δ / 2 := by
  rw [SquareArea.length_eq, typeANewJa_x, typeANewJa_y]; ring

/-- Validity of $J_{\mathrm{b}1}$, $J_{\mathrm{b}2}$, and $J_{\mathrm{a}}$ for `typeAMod` with
explicit witness margin $\delta / 4$ whenever $0 < \delta < \varepsilon$ and
$\delta < 2(y - x) / 3$. -/
theorem typeAMod_newAreas_validWit {g : ℝ → Colour} {x y ε δ : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε X Y Z) (hδ_pos : 0 < δ) (hδ_lt_eps : δ < ε)
    (hδ_lt_two_thirds : δ < 2 * (y - x) / 3) :
    (typeANewJb1 x y X Y Z δ).ValidWit (typeAMod g x y X Z δ) (δ / 4) ∧
      (typeANewJb2 x y X Y Z δ).ValidWit (typeAMod g x y X Z δ) (δ / 4) ∧
      (typeANewJa x y X Y Z δ).ValidWit (typeAMod g x y X Z δ) (δ / 4) := by
  have hperm := hA.isColourPerm
  refine ⟨?_, ?_, ?_⟩
  · rw [typeANewJb1_def, SquareArea.validWit_typeBr_iff, isTypeBrWit_def]
    refine ⟨hperm.rot_right, by linarith, by linarith, by linarith, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact typeAMod_eq_Z ⟨ht.1, ht.2⟩
    · rcases ht with ht | ht
      · exact typeAMod_eq_X_left ⟨by linarith [ht.1], ht.2⟩
      · have htx : t < x := by linarith [ht.2]
        have htp : t < x + (y - x) / 3 - δ / 2 := by linarith
        rw [typeAMod_eq_self_of_lt htp]
        exact hA.eq_X ⟨by linarith [ht.1], htx⟩
    · have htx : x ≤ t := by linarith [ht.1]
      have htp : t < x + (y - x) / 3 - δ / 2 := by linarith [ht.2]
      have hty : t < y := by linarith [ht.2]
      rw [typeAMod_eq_self_of_lt htp]
      exact hA.eq_Y ⟨htx, hty⟩
  · rw [typeANewJb2_def, SquareArea.validWit_typeBr_iff, isTypeBrWit_def]
    refine ⟨hperm.swap_first, by linarith, by linarith, by linarith, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have htx : x ≤ t := by linarith [ht.1]
      have hty : t < y := by linarith [ht.2]
      rw [typeAMod_eq_self_of_le (by linarith [ht.1])]
      exact hA.eq_Y ⟨htx, hty⟩
    · rcases ht with ht | ht
      · exact typeAMod_eq_X_right ⟨by linarith [ht.1], ht.2⟩
      · exact typeAMod_eq_X_left ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact typeAMod_eq_Z ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [typeANewJa_def, SquareArea.validWit_typeA_iff, isTypeAWit_def]
    refine ⟨hperm, by linarith, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact typeAMod_eq_X_right ⟨by linarith [ht.1], ht.2⟩
    · have htx : x ≤ t := by linarith [ht.1]
      rw [typeAMod_eq_self_of_le ht.1]
      exact hA.eq_Y ⟨htx, ht.2⟩
    · rw [typeAMod_eq_self_of_le (by linarith [ht.1])]
      exact hA.eq_Z ⟨ht.1, by linarith [ht.2]⟩

/-- Version of `typeAMod_newAreas_validWit` using the hypothesis $0 < \delta < \varepsilon \le
2(y - x) / 3$ as stated in the paper. -/
theorem typeAMod_newAreas_validWit_of_le {g : ℝ → Colour} {x y ε δ : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε X Y Z) (hδ_pos : 0 < δ) (hδ_lt_eps : δ < ε)
    (hε_le : ε ≤ 2 * (y - x) / 3) :
    (typeANewJb1 x y X Y Z δ).ValidWit (typeAMod g x y X Z δ) (δ / 4) ∧
      (typeANewJb2 x y X Y Z δ).ValidWit (typeAMod g x y X Z δ) (δ / 4) ∧
      (typeANewJa x y X Y Z δ).ValidWit (typeAMod g x y X Z δ) (δ / 4) :=
  typeAMod_newAreas_validWit hA hδ_pos hδ_lt_eps (lt_of_lt_of_le hδ_lt_eps hε_le)

/-- Existential validity of $J_{\mathrm{b}1}$, $J_{\mathrm{b}2}$, and $J_{\mathrm{a}}$ for
`typeAMod`. -/
theorem typeAMod_newAreas_valid {g : ℝ → Colour} {x y ε δ : ℝ} {X Y Z : Colour}
    (hA : IsTypeAWit g x y ε X Y Z) (hδ_pos : 0 < δ) (hδ_lt_eps : δ < ε)
    (hδ_lt_two_thirds : δ < 2 * (y - x) / 3) :
    (typeANewJb1 x y X Y Z δ).Valid (typeAMod g x y X Z δ) ∧
      (typeANewJb2 x y X Y Z δ).Valid (typeAMod g x y X Z δ) ∧
      (typeANewJa x y X Y Z δ).Valid (typeAMod g x y X Z δ) := by
  obtain ⟨h1, h2, h3⟩ := typeAMod_newAreas_validWit hA hδ_pos hδ_lt_eps hδ_lt_two_thirds
  exact ⟨⟨δ / 4, h1⟩, ⟨δ / 4, h2⟩, ⟨δ / 4, h3⟩⟩

/-- Length shrinkage for new square areas after a type-$\mathrm{a}$ modification: when
$0 < \delta < (y - x) / 100$, all three new intervals have length strictly less than
$\frac{2}{3}(y - x)$. -/
theorem rem_A_new_small {x y δ : ℝ} (X Y Z : Colour) (hδ_pos : 0 < δ)
    (hδ_lt : δ < (y - x) / 100) :
    (typeANewJb1 x y X Y Z δ).length < 2 / 3 * (y - x) ∧
      (typeANewJb2 x y X Y Z δ).length < 2 / 3 * (y - x) ∧
      (typeANewJa x y X Y Z δ).length < 2 / 3 * (y - x) := by
  rw [typeANewJb1_length, typeANewJb2_length, typeANewJa_length]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Measure-imbalance helpers for `colourLeft` and `colourRight` -/

theorem le_colourLeft_of_Ico {m l a b : ℝ} {g : ℝ → Colour} {W : Colour}
    (hma : m - l ≤ a) (hbm : b ≤ m) (hab : a ≤ b)
    (hcol : ∀ t ∈ Ico a b, g t = W) :
    b - a ≤ colourLeft W (Icc (m - l) (m + l)) g := by
  have hl : 0 ≤ l := by linarith
  rw [colourLeft_Icc_mid hl]
  have hsub : Ico a b ⊆ g ⁻¹' {W} ∩ Icc (m - l) m := by
    intro t ht
    exact ⟨hcol t ht, hma.trans ht.1, ht.2.le.trans hbm⟩
  have hfin : volume (g ⁻¹' {W} ∩ Icc (m - l) m) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  have hmono := measureReal_mono hsub hfin
  rwa [Real.volume_real_Ico_of_le hab] at hmono

theorem le_colourRight_of_Ico {m l a b : ℝ} {g : ℝ → Colour} {W : Colour}
    (hma : m ≤ a) (hbm : b ≤ m + l) (hab : a ≤ b)
    (hcol : ∀ t ∈ Ico a b, g t = W) :
    b - a ≤ colourRight W (Icc (m - l) (m + l)) g := by
  have hl : 0 ≤ l := by linarith
  rw [colourRight_Icc_mid hl]
  have hsub : Ico a b ⊆ g ⁻¹' {W} ∩ Icc m (m + l) := by
    intro t ht
    exact ⟨hcol t ht, hma.trans ht.1, ht.2.le.trans hbm⟩
  have hfin : volume (g ⁻¹' {W} ∩ Icc m (m + l)) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  have hmono := measureReal_mono hsub hfin
  rwa [Real.volume_real_Ico_of_le hab] at hmono

theorem colourLeft_eq_zero_of_Ico_ne {m l : ℝ} (hl : 0 ≤ l) {g : ℝ → Colour} {W : Colour}
    (hne : ∀ t ∈ Ico (m - l) m, g t ≠ W) :
    colourLeft W (Icc (m - l) (m + l)) g = 0 := by
  rw [colourLeft_Icc_mid hl]
  have hsub : g ⁻¹' {W} ∩ Icc (m - l) m ⊆ {m} := by
    rintro t ⟨hgt, ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | rfl
    · exact absurd hgt (hne t ⟨ht1, hlt⟩)
    · exact rfl
  have hsing : volume.real ({m} : Set ℝ) = 0 := by
    simp [Measure.real]
  exact le_antisymm ((measureReal_mono hsub (by simp)).trans_eq hsing) measureReal_nonneg

theorem colourRight_eq_zero_of_Ico_ne {m l : ℝ} (hl : 0 ≤ l) {g : ℝ → Colour} {W : Colour}
    (hne : ∀ t ∈ Ico m (m + l), g t ≠ W) :
    colourRight W (Icc (m - l) (m + l)) g = 0 := by
  rw [colourRight_Icc_mid hl]
  have hsub : g ⁻¹' {W} ∩ Icc m (m + l) ⊆ {m + l} := by
    rintro t ⟨hgt, ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | hEq
    · exact absurd hgt (hne t ⟨ht1, hlt⟩)
    · exact hEq
  have hsing : volume.real ({m + l} : Set ℝ) = 0 := by
    simp [Measure.real]
  exact le_antisymm ((measureReal_mono hsub (by simp)).trans_eq hsing) measureReal_nonneg

theorem colourLeft_le_of_Ico {m l a b : ℝ} (hl : 0 ≤ l) (hab : a ≤ b)
    {g : ℝ → Colour} {W : Colour}
    (hmem : ∀ t ∈ Ico (m - l) m, g t = W → t ∈ Ico a b) :
    colourLeft W (Icc (m - l) (m + l)) g ≤ b - a := by
  rw [colourLeft_Icc_mid hl]
  have hsub : g ⁻¹' {W} ∩ Icc (m - l) m ⊆ Ico a b ∪ {m} := by
    rintro t ⟨hgt, ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | rfl
    · exact Or.inl (hmem t ⟨ht1, hlt⟩ hgt)
    · exact Or.inr rfl
  have hfin : volume (Ico a b ∪ {m}) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_Ico_lt_top.ne, by simp⟩)
      (measure_union_le _ _)
  have hmono := measureReal_mono hsub hfin
  have hvol : volume.real (Ico a b ∪ {m}) ≤ b - a := by
    have hv : volume (Ico a b ∪ {m}) ≤ ENNReal.ofReal (b - a) := by
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Ico, Real.volume_singleton, add_zero]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at htr
  exact hmono.trans hvol

theorem colourRight_le_of_Ico {m l a b : ℝ} (hl : 0 ≤ l) (hab : a ≤ b)
    {g : ℝ → Colour} {W : Colour}
    (hmem : ∀ t ∈ Ico m (m + l), g t = W → t ∈ Ico a b) :
    colourRight W (Icc (m - l) (m + l)) g ≤ b - a := by
  rw [colourRight_Icc_mid hl]
  have hsub : g ⁻¹' {W} ∩ Icc m (m + l) ⊆ Ico a b ∪ {m + l} := by
    rintro t ⟨hgt, ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | hEq
    · exact Or.inl (hmem t ⟨ht1, hlt⟩ hgt)
    · exact Or.inr hEq
  have hfin : volume (Ico a b ∪ {m + l}) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_Ico_lt_top.ne, by simp⟩)
      (measure_union_le _ _)
  have hmono := measureReal_mono hsub hfin
  have hvol : volume.real (Ico a b ∪ {m + l}) ≤ b - a := by
    have hv : volume (Ico a b ∪ {m + l}) ≤ ENNReal.ofReal (b - a) := by
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Ico, Real.volume_singleton, add_zero]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at htr
  exact hmono.trans hvol

/-- Convenience bridge from a global `distReal h g ≤ ENNReal.ofReal ε` bound and a strict colour
imbalance $|W_{\mathrm{left}}(U, g) - W_{\mathrm{right}}(U, g)| > \varepsilon$ to
`¬ IsAbelianSquare h U`. -/
theorem not_isAbelianSquare_of_distReal_imbalance {U : Set ℝ} {h g : ℝ → Colour} {ε : ℝ}
    {W : Colour} (hh : NullMeasurable h volume) (hg : NullMeasurable g volume) (hε : 0 ≤ ε)
    (hdist : distReal h g ≤ ENNReal.ofReal ε)
    (himb : ε < |colourLeft W U g - colourRight W U g|) :
    ¬ IsAbelianSquare h U := by
  refine not_isAbelianSquare_of_imbalance hh hg (subset_univ U) ?_ himb
  have hdist' : distSet univ h g ≤ ENNReal.ofReal ε := by
    rw [distSet_def]
    simpa [distReal_def] using hdist
  have h1 : (distSet univ h g : EReal) ≤ (ENNReal.ofReal ε : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdist'
  rwa [EReal.coe_ennreal_ofReal, max_eq_left hε] at h1

/-! ### Induction-step splitting lemma for type-$\mathrm{a}$ modifications (`lem:A-splits`) -/

/-- **Lemma (`lem:A-splits`)**: Let $I = [x, y]$ be a square area of type $\mathrm{a}_{X,Y,Z}$
for a Lebesgue measurable colouring $g$ witnessed by $0 < \varepsilon \le (y - x)/100$, let
$0 < \delta < \varepsilon$, let $g'$ be the $(I, \delta)$-modification of $g$, and let
$0 \le \varepsilon' \le \delta / 100$. If $h : \mathbb{R} \to \{R, G, B\}$ is Lebesgue measurable
with $d_{\mathbb{R}}(h, g') \le \varepsilon'$, then every abelian square
$U \subseteq I \pm \varepsilon$ of $h$ is contained in at least one of
$[x - \varepsilon, x + \varepsilon']$, $J_{\mathrm{b}1} \pm \varepsilon'$,
$J_{\mathrm{b}2} \pm \varepsilon'$, $J_{\mathrm{a}} \pm \varepsilon'$, or
$[y - \varepsilon', y + \varepsilon]$. -/
theorem lem_A_splits {g h : ℝ → Colour} {x y ε δ ε' : ℝ} {X Y Z : Colour} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hA : IsTypeAWit g x y ε X Y Z) (hε_le : ε ≤ (y - x) / 100)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    (hdist : distReal h (typeAMod g x y X Z δ) ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (Icc x y) ε) (hU_sq : IsAbelianSquare h U) :
    U ⊆ Icc (x - ε) (x + ε') ∨
      U ⊆ expandIcc (typeANewJb1 x y X Y Z δ).set ε' ∨
      U ⊆ expandIcc (typeANewJb2 x y X Y Z δ).set ε' ∨
      U ⊆ expandIcc (typeANewJa x y X Y Z δ).set ε' ∨
      U ⊆ Icc (y - ε') (y + ε) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn1, hn2, hn3, hn4, hn5⟩
  obtain ⟨m, l, hl, rfl, _⟩ := hU_sq.exists_mid_len
  let p := x + (y - x) / 3
  let g' := typeAMod g x y X Z δ
  have hp : p = x + (y - x) / 3 := rfl
  have hg' : NullMeasurable g' volume := typeAMod_nullMeasurable hg x y X Z δ
  have hperm := hA.isColourPerm
  rw [isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hxy : x < y := hA.lt
  have hexp : expandIcc (Icc x y) ε = Icc (x - ε) (y + ε) := expandIcc_Icc hxy.le ε
  rw [hexp] at hU_sub
  have hml_ge : x - ε ≤ m - l := (hU_sub ⟨le_rfl, by linarith⟩).1
  have hmpl_le : m + l ≤ y + ε := (hU_sub ⟨by linarith, le_rfl⟩).2
  have hp_sub : δ < (y - x) / 100 := lt_of_lt_of_le hδ_lt hε_le
  have hJb1_eq : expandIcc (typeANewJb1 x y X Y Z δ).set ε' = Icc (x - δ / 2 - ε') (p + ε') := by
    rw [typeANewJb1_set, expandIcc_Icc (by linarith [hp])]
  have hJb2_eq : expandIcc (typeANewJb2 x y X Y Z δ).set ε' =
      Icc (p - δ / 4 - ε') (p + δ / 2 + ε') := by
    rw [typeANewJb2_set, expandIcc_Icc (by linarith [hp])]
  have hJa_eq : expandIcc (typeANewJa x y X Y Z δ).set ε' = Icc (p + δ / 2 - ε') (y + ε') := by
    rw [typeANewJa_set, expandIcc_Icc (by linarith [hp])]
  have hcontra : ∀ W : Colour, ε' < |colourLeft W (Icc (m - l) (m + l)) g' -
      colourRight W (Icc (m - l) (m + l)) g'| → False := fun W himb ↦
    not_isAbelianSquare_of_distReal_imbalance hh hg' hε'_nonneg hdist himb hU_sq
  by_cases hm1 : m ≤ x
  · have hm_gt : x + ε' < m + l := by
      by_contra hle; exact hn1 (Icc_subset_Icc hml_ge (not_lt.mp hle))
    have hL : colourLeft Y (Icc (m - l) (m + l)) g' = 0 := by
      refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
      have htp : t < x + (y - x) / 3 - δ / 2 := by linarith [ht.2, hp]
      dsimp only [g']
      rw [typeAMod_eq_self_of_lt htp, hA.eq_X ⟨hml_ge.trans ht.1, ht.2.trans_le hm1⟩]
      exact hXY
    have hR : ε' < colourRight Y (Icc (m - l) (m + l)) g' := by
      let b := min (m + l) (p - δ / 2)
      have hxb : x + ε' < b := lt_min hm_gt (by linarith [hp])
      have hb_ge : x ≤ b := by linarith
      have hle := le_colourRight_of_Ico hm1 (min_le_left _ _) hb_ge (g := g') (W := Y) fun t ht ↦ ?_
      · linarith
      · have htp : t < x + (y - x) / 3 - δ / 2 := by
          linarith [ht.2.trans_le (min_le_right _ _), hp]
        dsimp only [g']
        rw [typeAMod_eq_self_of_lt htp, hA.eq_Y ⟨ht.1, by linarith⟩]
    exact hcontra Y
      (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
  · push Not at hm1
    by_cases hm2 : m ≤ p
    · by_cases h2a : p + ε' < m + l
      · have hL : colourLeft Z (Icc (m - l) (m + l)) g' = 0 := by
          refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          dsimp only [g']
          rcases lt_or_ge t x with htx | hxt
          · rw [typeAMod_eq_self_of_lt (by linarith), hA.eq_X ⟨hml_ge.trans ht.1, htx⟩]
            exact hXZ
          · rcases lt_or_ge t (x + (y - x) / 3 - δ / 2) with htp | hpt
            · rw [typeAMod_eq_self_of_lt htp, hA.eq_Y ⟨hxt, by linarith⟩]
              exact hYZ
            · rw [typeAMod_eq_X_left ⟨hpt, by linarith [ht.2, hm2, hp]⟩]
              exact hXZ
        have hR : ε' < colourRight Z (Icc (m - l) (m + l)) g' := by
          let b := min (m + l) (p + δ / 4)
          have hpb : p + ε' < b := lt_min h2a (by linarith [hp])
          have hle := le_colourRight_of_Ico hm2 (min_le_left _ _) (by linarith)
            (g := g') (W := Z) fun t ht ↦ by
            dsimp only [g']
            exact typeAMod_eq_Z
              ⟨by linarith [ht.1, hp], by linarith [ht.2.trans_le (min_le_right _ _), hp]⟩
          linarith
        exact hcontra Z
          (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
      · push Not at h2a
        have h2b : m - l < x - δ / 2 - ε' := by
          by_contra hge
          rw [hJb1_eq] at hn2
          exact hn2 (Icc_subset_Icc (not_lt.mp hge) h2a)
        have hL : δ / 2 + ε' < colourLeft X (Icc (m - l) (m + l)) g' := by
          have hle := le_colourLeft_of_Ico (a := m - l) (b := x) le_rfl hm1.le (by linarith)
            (g := g') (W := X) fun t ht ↦ ?_
          · linarith
          · dsimp only [g']
            rw [typeAMod_eq_self_of_lt (by linarith [ht.2]),
              hA.eq_X ⟨hml_ge.trans ht.1, ht.2⟩]
        have hR : colourRight X (Icc (m - l) (m + l)) g' ≤ δ / 2 := by
          have hle : colourRight X (Icc (m - l) (m + l)) g' ≤ p - (p - δ / 2) := by
            refine colourRight_le_of_Ico hl.le (by linarith) fun t ht hgt ↦ ?_
            have htx : x < t := hm1.trans_le ht.1
            have htp : t < x + (y - x) / 3 + δ / 4 := by linarith [ht.2, hp]
            by_contra hnot_mem
            simp only [mem_Ico, not_and, not_lt] at hnot_mem
            dsimp only [g'] at hgt
            rcases lt_or_ge t (x + (y - x) / 3 - δ / 2) with hlt | hge
            · rw [typeAMod_eq_self_of_lt hlt, hA.eq_Y ⟨htx.le, by linarith⟩] at hgt
              exact hXY.symm hgt
            · have hpt : x + (y - x) / 3 ≤ t := by
                have := hnot_mem (by linarith [hp])
                linarith [hp]
              rw [typeAMod_eq_Z ⟨hpt, htp⟩] at hgt
              exact hXZ.symm hgt
          linarith
        have himb : ε' < colourLeft X (Icc (m - l) (m + l)) g' -
            colourRight X (Icc (m - l) (m + l)) g' := by linarith
        exact hcontra X (lt_of_lt_of_le himb (le_abs_self _))
    · push Not at hm2
      by_cases hm3 : m ≤ p + δ / 2
      · by_cases h3a : m - l < p - δ / 4 - ε'
        · have hL : δ / 4 + ε' < colourLeft X (Icc (m - l) (m + l)) g' := by
            let a := max (m - l) (p - δ / 2)
            have ha_le : a ≤ p := max_le (by linarith [hm2]) (by linarith)
            have hle := le_colourLeft_of_Ico (le_max_left _ _) hm2.le ha_le
              (g := g') (W := X) fun t ht ↦ by
              dsimp only [g']
              exact typeAMod_eq_X_left
                ⟨by linarith [(le_max_right _ _).trans ht.1, hp], by linarith [ht.2, hp]⟩
            have hlt : δ / 4 + ε' < p - a := by
              rcases le_total (m - l) (p - δ / 2) with hca | hca
              · rw [show a = p - δ / 2 from max_eq_right hca]; linarith
              · rw [show a = m - l from max_eq_left hca]; linarith
            linarith
          have hR : colourRight X (Icc (m - l) (m + l)) g' ≤ δ / 4 := by
            have hle : colourRight X (Icc (m - l) (m + l)) g' ≤ (p + δ / 2) - (p + δ / 4) := by
              refine colourRight_le_of_Ico hl.le (by linarith) fun t ht hgt ↦ ?_
              have hpt : x + (y - x) / 3 < t := by linarith [hm2.trans_le ht.1, hp]
              have hty : t < y + ε := ht.2.trans_le hmpl_le
              by_contra hnot_mem
              simp only [mem_Ico, not_and, not_lt] at hnot_mem
              dsimp only [g'] at hgt
              rcases lt_or_ge t (x + (y - x) / 3 + δ / 4) with hlt | hge
              · rw [typeAMod_eq_Z ⟨hpt.le, hlt⟩] at hgt
                exact hXZ.symm hgt
              · have htp2 : x + (y - x) / 3 + δ / 2 ≤ t := hnot_mem (by linarith [hp])
                rcases lt_or_ge t y with hty' | hyt
                · rw [typeAMod_eq_self_of_le htp2, hA.eq_Y ⟨by linarith, hty'⟩] at hgt
                  exact hXY.symm hgt
                · rw [typeAMod_eq_self_of_le htp2, hA.eq_Z ⟨hyt, hty⟩] at hgt
                  exact hXZ.symm hgt
            linarith
          have himb : ε' < colourLeft X (Icc (m - l) (m + l)) g' -
              colourRight X (Icc (m - l) (m + l)) g' := by linarith
          exact hcontra X (lt_of_lt_of_le himb (le_abs_self _))
        · push Not at h3a
          have h3b : p + δ / 2 + ε' < m + l := by
            by_contra hle
            rw [hJb2_eq] at hn3
            exact hn3 (Icc_subset_Icc h3a (not_lt.mp hle))
          have hL : colourLeft Y (Icc (m - l) (m + l)) g' = 0 := by
            refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
            have hpt : x + (y - x) / 3 - δ / 2 < t := by linarith [ht.1, hp]
            have htp : t < x + (y - x) / 3 + δ / 2 := by linarith [ht.2.trans_le hm3, hp]
            dsimp only [g']
            rcases lt_or_ge t (x + (y - x) / 3) with htp0 | hp0
            · rw [typeAMod_eq_X_left ⟨hpt.le, htp0⟩]
              exact hXY
            · rcases lt_or_ge t (x + (y - x) / 3 + δ / 4) with htp4 | hp4
              · rw [typeAMod_eq_Z ⟨hp0, htp4⟩]
                exact hYZ.symm
              · rw [typeAMod_eq_X_right ⟨hp4, htp⟩]
                exact hXY
          have hR : ε' < colourRight Y (Icc (m - l) (m + l)) g' := by
            let b := min (m + l) y
            have hpb : p + δ / 2 + ε' < b := lt_min h3b (by linarith [hp])
            have hle := le_colourRight_of_Ico (a := p + δ / 2) (b := b) hm3 (min_le_left _ _)
              (by linarith) (g := g') (W := Y) fun t ht ↦ ?_
            · linarith
            · dsimp only [g']
              rw [typeAMod_eq_self_of_le (by linarith [ht.1, hp]),
                hA.eq_Y ⟨by linarith [ht.1, hp], ht.2.trans_le (min_le_right _ _)⟩]
          exact hcontra Y
            (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
      · push Not at hm3
        by_cases hm4 : m ≤ y
        · by_cases h4a : m - l < p + δ / 2 - ε'
          · have hL : ε' < colourLeft X (Icc (m - l) (m + l)) g' := by
              let a := max (m - l) (p + δ / 4)
              have ha_le : a ≤ p + δ / 2 := max_le (by linarith) (by linarith)
              have hle := le_colourLeft_of_Ico (a := a) (b := p + δ / 2) (le_max_left _ _)
                hm3.le ha_le (g := g') (W := X) fun t ht ↦ by
                dsimp only [g']
                exact typeAMod_eq_X_right
                  ⟨by linarith [(le_max_right _ _).trans ht.1, hp], by linarith [ht.2, hp]⟩
              have hlt : ε' < p + δ / 2 - a := by
                rcases le_total (m - l) (p + δ / 4) with hca | hca
                · rw [show a = p + δ / 4 from max_eq_right hca]; linarith
                · rw [show a = m - l from max_eq_left hca]; linarith
              linarith
            have hR : colourRight X (Icc (m - l) (m + l)) g' = 0 := by
              refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
              have htp : x + (y - x) / 3 + δ / 2 ≤ t := by linarith [hm3.le.trans ht.1, hp]
              have hty : t < y + ε := ht.2.trans_le hmpl_le
              dsimp only [g']
              rcases lt_or_ge t y with hty' | hyt
              · rw [typeAMod_eq_self_of_le htp, hA.eq_Y ⟨by linarith, hty'⟩]
                exact hXY.symm
              · rw [typeAMod_eq_self_of_le htp, hA.eq_Z ⟨hyt, hty⟩]
                exact hXZ.symm
            exact hcontra X
              (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)
          · push Not at h4a
            have h4b : y + ε' < m + l := by
              by_contra hle
              rw [hJa_eq] at hn4
              exact hn4 (Icc_subset_Icc h4a (not_lt.mp hle))
            have hL : colourLeft Z (Icc (m - l) (m + l)) g' = 0 := by
              refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
              have htp4 : x + (y - x) / 3 + δ / 4 < t := by linarith [ht.1, hp]
              have hty : t < y := ht.2.trans_le hm4
              dsimp only [g']
              rcases lt_or_ge t (x + (y - x) / 3 + δ / 2) with htp2 | hp2
              · rw [typeAMod_eq_X_right ⟨htp4.le, htp2⟩]
                exact hXZ
              · rw [typeAMod_eq_self_of_le hp2, hA.eq_Y ⟨by linarith, hty⟩]
                exact hYZ
            have hR : ε' < colourRight Z (Icc (m - l) (m + l)) g' := by
              have hle := le_colourRight_of_Ico (a := y) (b := m + l) hm4 le_rfl
                (by linarith) (g := g') (W := Z) fun t ht ↦ ?_
              · linarith
              · dsimp only [g']
                rw [typeAMod_eq_self_of_le (by linarith [ht.1, hp]),
                  hA.eq_Z ⟨ht.1, ht.2.trans_le hmpl_le⟩]
            exact hcontra Z
              (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
        · push Not at hm4
          have hm5 : m - l < y - ε' := by
            by_contra hge
            exact hn5 (Icc_subset_Icc (not_lt.mp hge) hmpl_le)
          have hR : colourRight Y (Icc (m - l) (m + l)) g' = 0 := by
            refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
            have hyt : y ≤ t := hm4.le.trans ht.1
            have hty : t < y + ε := ht.2.trans_le hmpl_le
            dsimp only [g']
            rw [typeAMod_eq_self_of_le (by linarith [hp]), hA.eq_Z ⟨hyt, hty⟩]
            exact hYZ.symm
          have hL : ε' < colourLeft Y (Icc (m - l) (m + l)) g' := by
            let a := max (m - l) (p + δ / 2)
            have ha_le : a ≤ y := max_le (by linarith) (by linarith [hp])
            have hle := le_colourLeft_of_Ico (a := a) (b := y) (le_max_left _ _) hm4.le ha_le
              (g := g') (W := Y) fun t ht ↦ ?_
            · have hlt : ε' < y - a := by
                rcases le_total (m - l) (p + δ / 2) with hca | hca
                · rw [show a = p + δ / 2 from max_eq_right hca]; linarith [hp]
                · rw [show a = m - l from max_eq_left hca]; linarith
              linarith
            · have hpa : x + (y - x) / 3 + δ / 2 ≤ t := by
                linarith [(le_max_right _ _).trans ht.1, hp]
              dsimp only [g']
              rw [typeAMod_eq_self_of_le hpa, hA.eq_Y ⟨by linarith, ht.2⟩]
          exact hcontra Y
            (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)

end Papers.arxiv_2610_28376
