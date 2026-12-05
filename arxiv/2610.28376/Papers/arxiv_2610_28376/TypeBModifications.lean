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

public import Papers.arxiv_2610_28376.SquareAreas

/-!
# Type-$\mathrm{b}$ Modifications and Splitting Lemmas

This module defines type-$\mathrm{b}^{\mathrm{left}}$ and type-$\mathrm{b}^{\mathrm{right}}$
modifications (`typeBlMod`, `typeBrMod`), the resulting replacement square areas
$J_{\mathrm{a}1}, J_{\mathrm{b}}, J_{\mathrm{a}2}$, their validity and `< 2 / 3` length-shrinkage
bounds, and the induction-step splitting lemmas `lem_Bl_splits` and `lem_Br_splits` under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».typeBlMod`, `Papers.«arxiv-2610.28376».typeBrMod`: the
  $(I, \delta)$-modifications of a colouring $g$ on a type-$\mathrm{b}^{\mathrm{left}}$ or
  type-$\mathrm{b}^{\mathrm{right}}$ interval.
- `Papers.«arxiv-2610.28376».typeBlNewJa1`, `Papers.«arxiv-2610.28376».typeBlNewJb`,
  `Papers.«arxiv-2610.28376».typeBlNewJa2`: the three replacement square areas after a
  type-$\mathrm{b}^{\mathrm{left}}$ modification.
- `Papers.«arxiv-2610.28376».typeBrNewJa1`, `Papers.«arxiv-2610.28376».typeBrNewJb`,
  `Papers.«arxiv-2610.28376».typeBrNewJa2`: the three replacement square areas after a
  type-$\mathrm{b}^{\mathrm{right}}$ modification.
- `Papers.«arxiv-2610.28376».typeBlMod_newAreas_valid`,
  `Papers.«arxiv-2610.28376».typeBrMod_newAreas_valid`,
  `Papers.«arxiv-2610.28376».rem_Bl_new_small`,
  `Papers.«arxiv-2610.28376».rem_Br_new_small`: validity and length-shrinkage lemmas.
- `Papers.«arxiv-2610.28376».lem_Bl_splits`, `Papers.«arxiv-2610.28376».lem_Br_splits`:
  induction-step splitting lemmas for type-$\mathrm{b}^{\mathrm{left}}$ and
  type-$\mathrm{b}^{\mathrm{right}}$ modifications.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.4 (`sec:type-b`,
  `def:B-mod`, `def:B-new-areas`, `rem:B-new-small`, `lem:B-splits`, `eq:B-new-areas`).
-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Type-$\mathrm{b}^{\mathrm{left}}$ modifications (`def:B-mod`) -/

/-- The $(I, \delta)$-modification `typeBlMod g x y r X δ` of a colouring $g$ on a
type-$\mathrm{b}^{\mathrm{left}}$ square area $I = [x, y]$ with inner offset $r$, outside
colour $X$, and $u = x + r$, $v = y - r$, setting $p := u + (v - u) / 3$ and replacing
$[p - \delta/2, p + \delta/2)$ with $X$. -/
noncomputable def typeBlMod (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) : ℝ → Colour :=
  fun t ↦
    let u := x + r; let v := y - r; let p := u + (v - u) / 3
    if t ∈ Ico (p - δ / 2) (p + δ / 2) then X else g t

theorem typeBlMod_def (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) :
    typeBlMod g x y r X δ = fun t ↦
      let u := x + r; let v := y - r; let p := u + (v - u) / 3
      if t ∈ Ico (p - δ / 2) (p + δ / 2) then X else g t := by rfl

theorem typeBlMod_apply (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ t : ℝ) :
    typeBlMod g x y r X δ t =
      let u := x + r; let v := y - r; let p := u + (v - u) / 3
      if t ∈ Ico (p - δ / 2) (p + δ / 2) then X else g t := by rfl

theorem typeBlMod_eq_self_of_not_mem {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : t ∉ Ico (x + r + ((y - r) - (x + r)) / 3 - δ / 2)
      (x + r + ((y - r) - (x + r)) / 3 + δ / 2)) :
    typeBlMod g x y r X δ t = g t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

theorem typeBlMod_eq_self_of_lt {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : t < x + r + ((y - r) - (x + r)) / 3 - δ / 2) :
    typeBlMod g x y r X δ t = g t :=
  typeBlMod_eq_self_of_not_mem fun h ↦ not_le_of_gt ht h.1

theorem typeBlMod_eq_self_of_le {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : x + r + ((y - r) - (x + r)) / 3 + δ / 2 ≤ t) :
    typeBlMod g x y r X δ t = g t :=
  typeBlMod_eq_self_of_not_mem fun h ↦ not_lt_of_ge ht h.2

theorem typeBlMod_eq_X {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : t ∈ Ico (x + r + ((y - r) - (x + r)) / 3 - δ / 2)
      (x + r + ((y - r) - (x + r)) / 3 + δ / 2)) :
    typeBlMod g x y r X δ t = X :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem typeBlMod_measurable {g : ℝ → Colour} (hg : Measurable g)
    (x y r : ℝ) (X : Colour) (δ : ℝ) : Measurable (typeBlMod g x y r X δ) := by
  rw [typeBlMod_def]; exact Measurable.ite measurableSet_Ico measurable_const hg

theorem typeBlMod_nullMeasurable {g : ℝ → Colour} (hg : NullMeasurable g volume)
    (x y r : ℝ) (X : Colour) (δ : ℝ) : NullMeasurable (typeBlMod g x y r X δ) volume := by
  rw [typeBlMod_def]
  exact nullMeasurable_ite measurableSet_Ico measurable_const.nullMeasurable hg

theorem typeBlMod_support_subset (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) :
    {t : ℝ | typeBlMod g x y r X δ t ≠ g t} ⊆
      Ico (x + r + ((y - r) - (x + r)) / 3 - δ / 2)
        (x + r + ((y - r) - (x + r)) / 3 + δ / 2) := by
  intro t ht; by_contra hnot; exact ht (typeBlMod_eq_self_of_not_mem hnot)

theorem distReal_typeBlMod_le (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) :
    distReal (typeBlMod g x y r X δ) g ≤ ENNReal.ofReal δ := by
  rw [distReal_def]
  refine (measure_mono (typeBlMod_support_subset g x y r X δ)).trans ?_
  rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

theorem distSet_typeBlMod_eq_zero_of_disjoint {s : Set ℝ} (g : ℝ → Colour) (x y r : ℝ)
    (X : Colour) (δ : ℝ)
    (hdisj : Disjoint s (Ico (x + r + ((y - r) - (x + r)) / 3 - δ / 2)
      (x + r + ((y - r) - (x + r)) / 3 + δ / 2))) :
    distSet s (typeBlMod g x y r X δ) g = 0 := by
  rw [distSet_def, show {t ∈ s | typeBlMod g x y r X δ t ≠ g t} = ∅ by
    ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hts ↦ typeBlMod_eq_self_of_not_mem (disjoint_left.mp hdisj hts), measure_empty]

/-! ### Type-$\mathrm{b}^{\mathrm{right}}$ modifications (`def:B-mod`) -/

/-- The $(I, \delta)$-modification `typeBrMod g x y r X δ` of a colouring $g$ on a
type-$\mathrm{b}^{\mathrm{right}}$ square area $I = [x, y]$ with inner offset $r$, outside
colour $X$, and $u = x + r$, $v = y - r$, setting $p := u + 2(v - u) / 3$ and replacing
$[p - \delta/2, p + \delta/2)$ with $X$. -/
noncomputable def typeBrMod (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) : ℝ → Colour :=
  fun t ↦
    let u := x + r; let v := y - r; let p := u + 2 * (v - u) / 3
    if t ∈ Ico (p - δ / 2) (p + δ / 2) then X else g t

theorem typeBrMod_def (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) :
    typeBrMod g x y r X δ = fun t ↦
      let u := x + r; let v := y - r; let p := u + 2 * (v - u) / 3
      if t ∈ Ico (p - δ / 2) (p + δ / 2) then X else g t := by rfl

theorem typeBrMod_apply (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ t : ℝ) :
    typeBrMod g x y r X δ t =
      let u := x + r; let v := y - r; let p := u + 2 * (v - u) / 3
      if t ∈ Ico (p - δ / 2) (p + δ / 2) then X else g t := by rfl

theorem typeBrMod_eq_self_of_not_mem {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : t ∉ Ico (x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2)
      (x + r + 2 * ((y - r) - (x + r)) / 3 + δ / 2)) :
    typeBrMod g x y r X δ t = g t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

theorem typeBrMod_eq_self_of_lt {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : t < x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2) :
    typeBrMod g x y r X δ t = g t :=
  typeBrMod_eq_self_of_not_mem fun h ↦ not_le_of_gt ht h.1

theorem typeBrMod_eq_self_of_le {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : x + r + 2 * ((y - r) - (x + r)) / 3 + δ / 2 ≤ t) :
    typeBrMod g x y r X δ t = g t :=
  typeBrMod_eq_self_of_not_mem fun h ↦ not_lt_of_ge ht h.2

theorem typeBrMod_eq_X {g : ℝ → Colour} {x y r δ t : ℝ} {X : Colour}
    (ht : t ∈ Ico (x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2)
      (x + r + 2 * ((y - r) - (x + r)) / 3 + δ / 2)) :
    typeBrMod g x y r X δ t = X :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem typeBrMod_measurable {g : ℝ → Colour} (hg : Measurable g)
    (x y r : ℝ) (X : Colour) (δ : ℝ) : Measurable (typeBrMod g x y r X δ) := by
  rw [typeBrMod_def]; exact Measurable.ite measurableSet_Ico measurable_const hg

theorem typeBrMod_nullMeasurable {g : ℝ → Colour} (hg : NullMeasurable g volume)
    (x y r : ℝ) (X : Colour) (δ : ℝ) : NullMeasurable (typeBrMod g x y r X δ) volume := by
  rw [typeBrMod_def]
  exact nullMeasurable_ite measurableSet_Ico measurable_const.nullMeasurable hg

theorem typeBrMod_support_subset (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) :
    {t : ℝ | typeBrMod g x y r X δ t ≠ g t} ⊆
      Ico (x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2)
        (x + r + 2 * ((y - r) - (x + r)) / 3 + δ / 2) := by
  intro t ht; by_contra hnot; exact ht (typeBrMod_eq_self_of_not_mem hnot)

theorem distReal_typeBrMod_le (g : ℝ → Colour) (x y r : ℝ) (X : Colour) (δ : ℝ) :
    distReal (typeBrMod g x y r X δ) g ≤ ENNReal.ofReal δ := by
  rw [distReal_def]
  refine (measure_mono (typeBrMod_support_subset g x y r X δ)).trans ?_
  rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

theorem distSet_typeBrMod_eq_zero_of_disjoint {s : Set ℝ} (g : ℝ → Colour) (x y r : ℝ)
    (X : Colour) (δ : ℝ)
    (hdisj : Disjoint s (Ico (x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2)
      (x + r + 2 * ((y - r) - (x + r)) / 3 + δ / 2))) :
    distSet s (typeBrMod g x y r X δ) g = 0 := by
  rw [distSet_def, show {t ∈ s | typeBrMod g x y r X δ t ≠ g t} = ∅ by
    ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hts ↦ typeBrMod_eq_self_of_not_mem (disjoint_left.mp hdisj hts), measure_empty]

/-! ### New square areas after type-$\mathrm{b}$ modifications (`def:B-new-areas`) -/

/-- First new square area $J_{\mathrm{a}1} = [x, x + r]$ of type $\mathrm{a}_{X, Y, Z}$ after a
type-$\mathrm{b}^{\mathrm{left}}$ modification. -/
noncomputable def typeBlNewJa1 (x _y r : ℝ) (X Y Z : Colour) : SquareArea :=
  ⟨x, x + r, .typeA, X, Y, Z⟩

theorem typeBlNewJa1_def (x y r : ℝ) (X Y Z : Colour) :
    typeBlNewJa1 x y r X Y Z = ⟨x, x + r, .typeA, X, Y, Z⟩ := by rfl

@[simp] theorem typeBlNewJa1_x (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).x = x := by rw [typeBlNewJa1_def]
@[simp] theorem typeBlNewJa1_y (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).y = x + r := by rw [typeBlNewJa1_def]
@[simp] theorem typeBlNewJa1_kind (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).kind = .typeA := by rw [typeBlNewJa1_def]
@[simp] theorem typeBlNewJa1_cX (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).cX = X := by rw [typeBlNewJa1_def]
@[simp] theorem typeBlNewJa1_cY (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).cY = Y := by rw [typeBlNewJa1_def]
@[simp] theorem typeBlNewJa1_cZ (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).cZ = Z := by rw [typeBlNewJa1_def]
theorem typeBlNewJa1_set (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).set = Icc x (x + r) := by rw [typeBlNewJa1_def, SquareArea.set_eq]
theorem typeBlNewJa1_length (x y r : ℝ) (X Y Z : Colour) :
    (typeBlNewJa1 x y r X Y Z).length = r := by
  rw [SquareArea.length_eq, typeBlNewJa1_x, typeBlNewJa1_y]; ring

/-- Second new square area $J_{\mathrm{b}} = [u, u + 2(v - u)/3]$ of type
$\mathrm{b}^{\mathrm{left}}_{Y, Z, X}$ (with inner offset $(v - u)/3 - \delta/2$) after a
type-$\mathrm{b}^{\mathrm{left}}$ modification. -/
noncomputable def typeBlNewJb (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x + r, x + r + 2 * ((y - r) - (x + r)) / 3,
    .typeBl (((y - r) - (x + r)) / 3 - δ / 2), Y, Z, X⟩

theorem typeBlNewJb_def (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeBlNewJb x y r X Y Z δ =
      ⟨x + r, x + r + 2 * ((y - r) - (x + r)) / 3,
        .typeBl (((y - r) - (x + r)) / 3 - δ / 2), Y, Z, X⟩ := by rfl

@[simp] theorem typeBlNewJb_x (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).x = x + r := by rw [typeBlNewJb_def]
@[simp] theorem typeBlNewJb_y (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).y = x + r + 2 * ((y - r) - (x + r)) / 3 := by
  rw [typeBlNewJb_def]
@[simp] theorem typeBlNewJb_kind (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).kind = .typeBl (((y - r) - (x + r)) / 3 - δ / 2) := by
  rw [typeBlNewJb_def]
@[simp] theorem typeBlNewJb_cX (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).cX = Y := by rw [typeBlNewJb_def]
@[simp] theorem typeBlNewJb_cY (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).cY = Z := by rw [typeBlNewJb_def]
@[simp] theorem typeBlNewJb_cZ (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).cZ = X := by rw [typeBlNewJb_def]
theorem typeBlNewJb_set (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).set =
      Icc (x + r) (x + r + 2 * ((y - r) - (x + r)) / 3) := by
  rw [typeBlNewJb_def, SquareArea.set_eq]
theorem typeBlNewJb_length (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJb x y r X Y Z δ).length = 2 * ((y - r) - (x + r)) / 3 := by
  rw [SquareArea.length_eq, typeBlNewJb_x, typeBlNewJb_y]; ring

/-- Third new square area $J_{\mathrm{a}2} = [p + \delta/2, y - r]$ of type
$\mathrm{a}_{X, Z, Y}$ after a type-$\mathrm{b}^{\mathrm{left}}$ modification. -/
noncomputable def typeBlNewJa2 (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x + r + ((y - r) - (x + r)) / 3 + δ / 2, y - r, .typeA, X, Z, Y⟩

theorem typeBlNewJa2_def (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeBlNewJa2 x y r X Y Z δ =
      ⟨x + r + ((y - r) - (x + r)) / 3 + δ / 2, y - r, .typeA, X, Z, Y⟩ := by rfl

@[simp] theorem typeBlNewJa2_x (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).x = x + r + ((y - r) - (x + r)) / 3 + δ / 2 := by
  rw [typeBlNewJa2_def]
@[simp] theorem typeBlNewJa2_y (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).y = y - r := by rw [typeBlNewJa2_def]
@[simp] theorem typeBlNewJa2_kind (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).kind = .typeA := by rw [typeBlNewJa2_def]
@[simp] theorem typeBlNewJa2_cX (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).cX = X := by rw [typeBlNewJa2_def]
@[simp] theorem typeBlNewJa2_cY (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).cY = Z := by rw [typeBlNewJa2_def]
@[simp] theorem typeBlNewJa2_cZ (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).cZ = Y := by rw [typeBlNewJa2_def]
theorem typeBlNewJa2_set (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).set =
      Icc (x + r + ((y - r) - (x + r)) / 3 + δ / 2) (y - r) := by
  rw [typeBlNewJa2_def, SquareArea.set_eq]
theorem typeBlNewJa2_length (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBlNewJa2 x y r X Y Z δ).length = 2 * ((y - r) - (x + r)) / 3 - δ / 2 := by
  rw [SquareArea.length_eq, typeBlNewJa2_x, typeBlNewJa2_y]; ring

/-- First new square area $J_{\mathrm{a}1} = [y - r, y]$ of type $\mathrm{a}_{Z, Y, X}$ after a
type-$\mathrm{b}^{\mathrm{right}}$ modification. -/
noncomputable def typeBrNewJa1 (_x y r : ℝ) (X Y Z : Colour) : SquareArea :=
  ⟨y - r, y, .typeA, Z, Y, X⟩

theorem typeBrNewJa1_def (x y r : ℝ) (X Y Z : Colour) :
    typeBrNewJa1 x y r X Y Z = ⟨y - r, y, .typeA, Z, Y, X⟩ := by rfl

@[simp] theorem typeBrNewJa1_x (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).x = y - r := by rw [typeBrNewJa1_def]
@[simp] theorem typeBrNewJa1_y (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).y = y := by rw [typeBrNewJa1_def]
@[simp] theorem typeBrNewJa1_kind (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).kind = .typeA := by rw [typeBrNewJa1_def]
@[simp] theorem typeBrNewJa1_cX (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).cX = Z := by rw [typeBrNewJa1_def]
@[simp] theorem typeBrNewJa1_cY (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).cY = Y := by rw [typeBrNewJa1_def]
@[simp] theorem typeBrNewJa1_cZ (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).cZ = X := by rw [typeBrNewJa1_def]
theorem typeBrNewJa1_set (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).set = Icc (y - r) y := by rw [typeBrNewJa1_def, SquareArea.set_eq]
theorem typeBrNewJa1_length (x y r : ℝ) (X Y Z : Colour) :
    (typeBrNewJa1 x y r X Y Z).length = r := by
  rw [SquareArea.length_eq, typeBrNewJa1_x, typeBrNewJa1_y]; ring

/-- Second new square area $J_{\mathrm{b}} = [u + (v - u)/3, v]$ of type
$\mathrm{b}^{\mathrm{right}}_{Y, Z, X}$ (with inner offset $(v - u)/3 - \delta/2$) after a
type-$\mathrm{b}^{\mathrm{right}}$ modification. -/
noncomputable def typeBrNewJb (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x + r + ((y - r) - (x + r)) / 3, y - r,
    .typeBr (((y - r) - (x + r)) / 3 - δ / 2), Y, Z, X⟩

theorem typeBrNewJb_def (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeBrNewJb x y r X Y Z δ =
      ⟨x + r + ((y - r) - (x + r)) / 3, y - r,
        .typeBr (((y - r) - (x + r)) / 3 - δ / 2), Y, Z, X⟩ := by rfl

@[simp] theorem typeBrNewJb_x (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).x = x + r + ((y - r) - (x + r)) / 3 := by rw [typeBrNewJb_def]
@[simp] theorem typeBrNewJb_y (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).y = y - r := by rw [typeBrNewJb_def]
@[simp] theorem typeBrNewJb_kind (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).kind = .typeBr (((y - r) - (x + r)) / 3 - δ / 2) := by
  rw [typeBrNewJb_def]
@[simp] theorem typeBrNewJb_cX (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).cX = Y := by rw [typeBrNewJb_def]
@[simp] theorem typeBrNewJb_cY (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).cY = Z := by rw [typeBrNewJb_def]
@[simp] theorem typeBrNewJb_cZ (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).cZ = X := by rw [typeBrNewJb_def]
theorem typeBrNewJb_set (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).set =
      Icc (x + r + ((y - r) - (x + r)) / 3) (y - r) := by
  rw [typeBrNewJb_def, SquareArea.set_eq]
theorem typeBrNewJb_length (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJb x y r X Y Z δ).length = 2 * ((y - r) - (x + r)) / 3 := by
  rw [SquareArea.length_eq, typeBrNewJb_x, typeBrNewJb_y]; ring

/-- Third new square area $J_{\mathrm{a}2} = [u, p - \delta/2]$ of type
$\mathrm{a}_{Y, Z, X}$ after a type-$\mathrm{b}^{\mathrm{right}}$ modification. -/
noncomputable def typeBrNewJa2 (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) : SquareArea :=
  ⟨x + r, x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2, .typeA, Y, Z, X⟩

theorem typeBrNewJa2_def (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    typeBrNewJa2 x y r X Y Z δ =
      ⟨x + r, x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2, .typeA, Y, Z, X⟩ := by rfl

@[simp] theorem typeBrNewJa2_x (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).x = x + r := by rw [typeBrNewJa2_def]
@[simp] theorem typeBrNewJa2_y (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).y = x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2 := by
  rw [typeBrNewJa2_def]
@[simp] theorem typeBrNewJa2_kind (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).kind = .typeA := by rw [typeBrNewJa2_def]
@[simp] theorem typeBrNewJa2_cX (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).cX = Y := by rw [typeBrNewJa2_def]
@[simp] theorem typeBrNewJa2_cY (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).cY = Z := by rw [typeBrNewJa2_def]
@[simp] theorem typeBrNewJa2_cZ (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).cZ = X := by rw [typeBrNewJa2_def]
theorem typeBrNewJa2_set (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).set =
      Icc (x + r) (x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2) := by
  rw [typeBrNewJa2_def, SquareArea.set_eq]
theorem typeBrNewJa2_length (x y r : ℝ) (X Y Z : Colour) (δ : ℝ) :
    (typeBrNewJa2 x y r X Y Z δ).length = 2 * ((y - r) - (x + r)) / 3 - δ / 2 := by
  rw [SquareArea.length_eq, typeBrNewJa2_x, typeBrNewJa2_y]; ring

/-- Witness validity of $J_{\mathrm{a}1}$, $J_{\mathrm{b}}$, and $J_{\mathrm{a}2}$ for
`typeBlMod`. -/
theorem typeBlMod_newAreas_validWit {g : ℝ → Colour} {x y ε r δ μ : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 2 * ((y - r) - (x + r)) / 3) (hμ_pos : 0 < μ) (hμ_ε : μ ≤ ε)
    (hμ_r : μ ≤ r) (hμ_δ : μ ≤ δ) (hμ_gap : μ ≤ ((y - r) - (x + r)) / 3 - δ / 2) :
    (typeBlNewJa1 x y r X Y Z).ValidWit (typeBlMod g x y r X δ) μ ∧
      (typeBlNewJb x y r X Y Z δ).ValidWit (typeBlMod g x y r X δ) μ ∧
      (typeBlNewJa2 x y r X Y Z δ).ValidWit (typeBlMod g x y r X δ) μ := by
  have hperm := hB.isColourPerm; have hr_pos := hB.r_pos; have huv := hB.u_lt_v
  have hr_b : 0 < ((y - r) - (x + r)) / 3 - δ / 2 := by linarith only [hδ_lt]
  refine ⟨?_, ?_, ?_⟩
  · rw [typeBlNewJa1_def, SquareArea.validWit_typeA_iff, isTypeAWit_def]
    refine ⟨hperm, by linarith, hμ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [typeBlMod_eq_self_of_lt (by linarith [ht.2])]; exact hB.eq_X ⟨by linarith [ht.1], ht.2⟩
    · rw [typeBlMod_eq_self_of_lt (by linarith [ht.2])]; exact hB.eq_Y_left ht
    · rw [typeBlMod_eq_self_of_lt (by linarith [ht.2])]; exact hB.eq_Z ⟨ht.1, by linarith [ht.2]⟩
  · rw [typeBlNewJb_def, SquareArea.validWit_typeBl_iff, isTypeBlWit_def]
    refine ⟨hperm.rot_left, hμ_pos, hr_b, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · rw [typeBlMod_eq_self_of_lt (by linarith [ht.2])]
      exact hB.eq_Y_left ⟨by linarith [ht.1], ht.2⟩
    · rcases ht with ht | ht
      · rw [typeBlMod_eq_self_of_lt (by linarith [ht.2])]; exact hB.eq_Z ⟨ht.1, by linarith [ht.2]⟩
      · rw [typeBlMod_eq_self_of_le (by linarith [ht.1])]
        exact hB.eq_Z ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact typeBlMod_eq_X ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [typeBlNewJa2_def, SquareArea.validWit_typeA_iff, isTypeAWit_def]
    refine ⟨hperm.swap_last, by linarith, hμ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact typeBlMod_eq_X ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [typeBlMod_eq_self_of_le ht.1]; exact hB.eq_Z ⟨by linarith [ht.1], ht.2⟩
    · rw [typeBlMod_eq_self_of_le (by linarith [ht.1])]
      exact hB.eq_Y_right ⟨ht.1, by linarith [ht.2]⟩

/-- Existential validity of $J_{\mathrm{a}1}$, $J_{\mathrm{b}}$, and $J_{\mathrm{a}2}$ for
`typeBlMod`. -/
theorem typeBlMod_newAreas_valid {g : ℝ → Colour} {x y ε r δ : ℝ} {X Y Z : Colour}
    (hB : IsTypeBlWit g x y ε r X Y Z) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 2 * ((y - r) - (x + r)) / 3) :
    (typeBlNewJa1 x y r X Y Z).Valid (typeBlMod g x y r X δ) ∧
      (typeBlNewJb x y r X Y Z δ).Valid (typeBlMod g x y r X δ) ∧
      (typeBlNewJa2 x y r X Y Z δ).Valid (typeBlMod g x y r X δ) := by
  let μ := min (min ε r) (min δ (((y - r) - (x + r)) / 3 - δ / 2))
  have hμ_pos : 0 < μ := lt_min (lt_min hB.eps_pos hB.r_pos) (lt_min hδ_pos (by linarith))
  obtain ⟨h1, h2, h3⟩ := typeBlMod_newAreas_validWit hB hδ_pos hδ_lt hμ_pos
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨(SquareArea.valid_def _ _).mpr ⟨μ, h1⟩, (SquareArea.valid_def _ _).mpr ⟨μ, h2⟩,
    (SquareArea.valid_def _ _).mpr ⟨μ, h3⟩⟩

/-- Witness validity of $J_{\mathrm{a}1}$, $J_{\mathrm{b}}$, and $J_{\mathrm{a}2}$ for
`typeBrMod`. -/
theorem typeBrMod_newAreas_validWit {g : ℝ → Colour} {x y ε r δ μ : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 2 * ((y - r) - (x + r)) / 3) (hμ_pos : 0 < μ) (hμ_ε : μ ≤ ε)
    (hμ_r : μ ≤ r) (hμ_δ : μ ≤ δ) (hμ_gap : μ ≤ ((y - r) - (x + r)) / 3 - δ / 2) :
    (typeBrNewJa1 x y r X Y Z).ValidWit (typeBrMod g x y r X δ) μ ∧
      (typeBrNewJb x y r X Y Z δ).ValidWit (typeBrMod g x y r X δ) μ ∧
      (typeBrNewJa2 x y r X Y Z δ).ValidWit (typeBrMod g x y r X δ) μ := by
  have hperm := hB.isColourPerm; have hr_pos := hB.r_pos; have huv := hB.u_lt_v
  have hr_b : 0 < ((y - r) - (x + r)) / 3 - δ / 2 := by linarith only [hδ_lt]
  refine ⟨?_, ?_, ?_⟩
  · rw [typeBrNewJa1_def, SquareArea.validWit_typeA_iff, isTypeAWit_def]
    refine ⟨hperm.symm_left_right, by linarith, hμ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · rw [typeBrMod_eq_self_of_le (by linarith [ht.1])]; exact hB.eq_Z ⟨by linarith [ht.1], ht.2⟩
    · rw [typeBrMod_eq_self_of_le (by linarith [ht.1])]; exact hB.eq_Y_right ht
    · rw [typeBrMod_eq_self_of_le (by linarith [ht.1])]; exact hB.eq_X ⟨ht.1, by linarith [ht.2]⟩
  · rw [typeBrNewJb_def, SquareArea.validWit_typeBr_iff, isTypeBrWit_def]
    refine ⟨hperm.rot_left, hμ_pos, hr_b, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · rw [typeBrMod_eq_self_of_le (by linarith [ht.1])]
      exact hB.eq_Y_right ⟨ht.1, by linarith [ht.2]⟩
    · rcases ht with ht | ht
      · rw [typeBrMod_eq_self_of_le (by linarith [ht.1])]; exact hB.eq_Z ⟨by linarith [ht.1], ht.2⟩
      · rw [typeBrMod_eq_self_of_lt (by linarith [ht.2])]
        exact hB.eq_Z ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact typeBrMod_eq_X ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [typeBrNewJa2_def, SquareArea.validWit_typeA_iff, isTypeAWit_def]
    refine ⟨hperm.rot_left, by linarith, hμ_pos, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [typeBrMod_eq_self_of_lt (by linarith [ht.2])]
      exact hB.eq_Y_left ⟨by linarith [ht.1], ht.2⟩
    · rw [typeBrMod_eq_self_of_lt ht.2]; exact hB.eq_Z ⟨ht.1, by linarith [ht.2]⟩
    · exact typeBrMod_eq_X ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Existential validity of $J_{\mathrm{a}1}$, $J_{\mathrm{b}}$, and $J_{\mathrm{a}2}$ for
`typeBrMod`. -/
theorem typeBrMod_newAreas_valid {g : ℝ → Colour} {x y ε r δ : ℝ} {X Y Z : Colour}
    (hB : IsTypeBrWit g x y ε r X Y Z) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 2 * ((y - r) - (x + r)) / 3) :
    (typeBrNewJa1 x y r X Y Z).Valid (typeBrMod g x y r X δ) ∧
      (typeBrNewJb x y r X Y Z δ).Valid (typeBrMod g x y r X δ) ∧
      (typeBrNewJa2 x y r X Y Z δ).Valid (typeBrMod g x y r X δ) := by
  let μ := min (min ε r) (min δ (((y - r) - (x + r)) / 3 - δ / 2))
  have hμ_pos : 0 < μ := lt_min (lt_min hB.eps_pos hB.r_pos) (lt_min hδ_pos (by linarith))
  obtain ⟨h1, h2, h3⟩ := typeBrMod_newAreas_validWit hB hδ_pos hδ_lt hμ_pos
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨(SquareArea.valid_def _ _).mpr ⟨μ, h1⟩, (SquareArea.valid_def _ _).mpr ⟨μ, h2⟩,
    (SquareArea.valid_def _ _).mpr ⟨μ, h3⟩⟩

/-- Length shrinkage (`rem:B-new-small`) for the new square areas after a
type-$\mathrm{b}^{\mathrm{left}}$ modification. -/
theorem rem_Bl_new_small {x y r δ : ℝ} (X Y Z : Colour) (hr_pos : 0 < r)
    (hr_lt : r < (y - x) / 2) (hδ_pos : 0 < δ) :
    (typeBlNewJa1 x y r X Y Z).length < (y - x) / 2 ∧
      (typeBlNewJb x y r X Y Z δ).length < 2 / 3 * (y - x) ∧
      (typeBlNewJa2 x y r X Y Z δ).length < 2 / 3 * (y - x) := by
  rw [typeBlNewJa1_length, typeBlNewJb_length, typeBlNewJa2_length]
  exact ⟨hr_lt, by linarith, by linarith⟩

/-- Uniform `< 2 / 3` length shrinkage (`rem:B-new-small`) for `typeBlMod`. -/
theorem rem_Bl_new_small_two_thirds {x y r δ : ℝ} (X Y Z : Colour) (hr_pos : 0 < r)
    (hr_lt : r < (y - x) / 2) (hδ_pos : 0 < δ) :
    (typeBlNewJa1 x y r X Y Z).length < 2 / 3 * (y - x) ∧
      (typeBlNewJb x y r X Y Z δ).length < 2 / 3 * (y - x) ∧
      (typeBlNewJa2 x y r X Y Z δ).length < 2 / 3 * (y - x) := by
  obtain ⟨h1, h2, h3⟩ := rem_Bl_new_small X Y Z hr_pos hr_lt hδ_pos
  exact ⟨by linarith, h2, h3⟩

/-- Length shrinkage (`rem:B-new-small`) for the new square areas after a
type-$\mathrm{b}^{\mathrm{right}}$ modification. -/
theorem rem_Br_new_small {x y r δ : ℝ} (X Y Z : Colour) (hr_pos : 0 < r)
    (hr_lt : r < (y - x) / 2) (hδ_pos : 0 < δ) :
    (typeBrNewJa1 x y r X Y Z).length < (y - x) / 2 ∧
      (typeBrNewJb x y r X Y Z δ).length < 2 / 3 * (y - x) ∧
      (typeBrNewJa2 x y r X Y Z δ).length < 2 / 3 * (y - x) := by
  rw [typeBrNewJa1_length, typeBrNewJb_length, typeBrNewJa2_length]
  exact ⟨hr_lt, by linarith, by linarith⟩

/-- Uniform `< 2 / 3` length shrinkage (`rem:B-new-small`) for `typeBrMod`. -/
theorem rem_Br_new_small_two_thirds {x y r δ : ℝ} (X Y Z : Colour) (hr_pos : 0 < r)
    (hr_lt : r < (y - x) / 2) (hδ_pos : 0 < δ) :
    (typeBrNewJa1 x y r X Y Z).length < 2 / 3 * (y - x) ∧
      (typeBrNewJb x y r X Y Z δ).length < 2 / 3 * (y - x) ∧
      (typeBrNewJa2 x y r X Y Z δ).length < 2 / 3 * (y - x) := by
  obtain ⟨h1, h2, h3⟩ := rem_Br_new_small X Y Z hr_pos hr_lt hδ_pos
  exact ⟨by linarith, h2, h3⟩

/-! ### Induction-step splitting lemmas for type $\mathrm{b}$ (`lem:B-splits`, `eq:B-new-areas`) -/

/-- **Lemma (`lem:B-splits`, left case)**: Let $I = [x, y]$ be a square area of type
$\mathrm{b}^{\mathrm{left}}_{X,Y,Z}$ for a Lebesgue measurable colouring $g$ witnessed by
$0 < \varepsilon \le \min(r, (y - r) - (x + r)) / 100$, let $0 < \delta < \varepsilon$, let $g'$ be
the $(I, \delta)$-modification of $g$, and let $0 \le \varepsilon' \le \delta / 100$. If
$h : \mathbb{R} \to \{R, G, B\}$ is Lebesgue measurable with
$d_{\mathbb{R}}(h, g') \le \varepsilon'$, then every abelian square $U \subseteq I \pm \varepsilon$
of $h$ is contained in at least one of $[x - \varepsilon, x + \varepsilon']$,
$J_{\mathrm{a}1} \pm \varepsilon'$, $J_{\mathrm{b}} \pm \varepsilon'$,
$J_{\mathrm{a}2} \pm \varepsilon'$, or $[y - r - \varepsilon', y + \varepsilon]$. -/
theorem lem_Bl_splits {g h : ℝ → Colour} {x y ε r δ ε' : ℝ} {X Y Z : Colour} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hB : IsTypeBlWit g x y ε r X Y Z)
    (hε_le : ε ≤ min r ((y - r) - (x + r)) / 100)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    (hdist : distReal h (typeBlMod g x y r X δ) ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (Icc x y) ε) (hU_sq : IsAbelianSquare h U) :
    U ⊆ Icc (x - ε) (x + ε') ∨
      U ⊆ expandIcc (typeBlNewJa1 x y r X Y Z).set ε' ∨
      U ⊆ expandIcc (typeBlNewJb x y r X Y Z δ).set ε' ∨
      U ⊆ expandIcc (typeBlNewJa2 x y r X Y Z δ).set ε' ∨
      U ⊆ Icc (y - r - ε') (y + ε) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hn1, hn2, hn3, hn4, hn5⟩
  obtain ⟨m, l, hl, rfl, _⟩ := hU_sq.exists_mid_len
  let u := x + r; let v := y - r; let p := u + (v - u) / 3
  let g' := typeBlMod g x y r X δ
  have hu : u = x + r := rfl; have hv : v = y - r := rfl; have hp : p = u + (v - u) / 3 := rfl
  have hg' : NullMeasurable g' volume := typeBlMod_nullMeasurable hg x y r X δ
  have hperm := hB.isColourPerm; rw [isColourPerm_iff] at hperm
  rcases hperm with ⟨hXY, hYZ, hXZ⟩
  have hxy : x < y := hB.lt
  have hε_r : ε ≤ r / 100 :=
    hε_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hε_vu : ε ≤ (v - u) / 100 :=
    hε_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hδ_r : δ < r / 100 := lt_of_lt_of_le hδ_lt hε_r
  have hδ_vu : δ < (v - u) / 100 := lt_of_lt_of_le hδ_lt hε_vu
  rw [expandIcc_Icc hxy.le ε] at hU_sub
  have hml_ge : x - ε ≤ m - l := (hU_sub ⟨le_rfl, by linarith⟩).1
  have hmpl_le : m + l ≤ y + ε := (hU_sub ⟨by linarith, le_rfl⟩).2
  have hJa1_eq : expandIcc (typeBlNewJa1 x y r X Y Z).set ε' = Icc (x - ε') (u + ε') := by
    rw [typeBlNewJa1_set, expandIcc_Icc (by linarith [hB.r_pos])]
  have hJb_eq : expandIcc (typeBlNewJb x y r X Y Z δ).set ε' =
      Icc (u - ε') (u + 2 * (v - u) / 3 + ε') := by
    rw [typeBlNewJb_set, expandIcc_Icc (by linarith [hu, hv, hB.u_lt_v])]
  have hJa2_eq : expandIcc (typeBlNewJa2 x y r X Y Z δ).set ε' =
      Icc (p + δ / 2 - ε') (v + ε') := by
    rw [typeBlNewJa2_set, expandIcc_Icc (by linarith [hu, hv, hp, hδ_vu])]
  have hcontra : ∀ W : Colour, ε' < |colourLeft W (Icc (m - l) (m + l)) g' -
      colourRight W (Icc (m - l) (m + l)) g'| → False := fun W himb ↦
    not_isAbelianSquare_of_distReal_imbalance hh hg' hε'_nonneg hdist himb hU_sq
  have hcontra_R : ∀ W : Colour, colourLeft W (Icc (m - l) (m + l)) g' = 0 →
      ε' < colourRight W (Icc (m - l) (m + l)) g' → False := fun W hL hR ↦
    hcontra W (by rw [hL, zero_sub, abs_neg, abs_of_nonneg (colourRight_nonneg _ _ _)]; exact hR)
  have hcontra_L : ∀ W : Colour, colourRight W (Icc (m - l) (m + l)) g' = 0 →
      ε' < colourLeft W (Icc (m - l) (m + l)) g' → False := fun W hR hL ↦
    hcontra W (by rw [hR, sub_zero, abs_of_nonneg (colourLeft_nonneg _ _ _)]; exact hL)
  by_cases hm1 : m ≤ x
  · have h1 : x + ε' < m + l := by by_contra hle; exact hn1 (Icc_subset_Icc hml_ge (not_lt.mp hle))
    have hL : colourLeft Y (Icc (m - l) (m + l)) g' = 0 := by
      refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
      dsimp only [g']; rw [typeBlMod_eq_self_of_lt (by linarith [ht.2, hB.r_pos, hδ_vu]),
        hB.eq_X ⟨hml_ge.trans ht.1, ht.2.trans_le hm1⟩]; exact hXY
    have hR : ε' < colourRight Y (Icc (m - l) (m + l)) g' := by
      have hxb : x + ε' < min (m + l) u := lt_min h1 (by linarith [hu, hB.r_pos])
      have hle := le_colourRight_of_Ico hm1 (min_le_left _ _) (by linarith)
        (g := g') (W := Y) fun t ht ↦ ?_
      · linarith
      · dsimp only [g']; rw [typeBlMod_eq_self_of_lt
          (by linarith [ht.2.trans_le (min_le_right _ _), hu, hv, hp, hδ_vu]),
          hB.eq_Y_left ⟨ht.1, by linarith [ht.2.trans_le (min_le_right _ _)]⟩]
    exact hcontra_R Y hL hR
  · push Not at hm1
    by_cases hm2 : m ≤ u
    · by_cases h2a : u + ε' < m + l
      · have hL : colourLeft Z (Icc (m - l) (m + l)) g' = 0 := by
          refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          dsimp only [g']
          rw [typeBlMod_eq_self_of_lt (by linarith [ht.2.trans_le hm2, hu, hv, hp, hδ_vu])]
          rcases lt_or_ge t x with htx | hxt
          · rw [hB.eq_X ⟨hml_ge.trans ht.1, htx⟩]; exact hXZ
          · rw [hB.eq_Y_left ⟨hxt, by linarith [ht.2.trans_le hm2, hu]⟩]; exact hYZ
        have hR : ε' < colourRight Z (Icc (m - l) (m + l)) g' := by
          have hub : u + ε' < min (m + l) (p - δ / 2) :=
            lt_min h2a (by linarith [hu, hv, hp, hδ_vu])
          have hle := le_colourRight_of_Ico hm2 (min_le_left _ _) (by linarith)
            (g := g') (W := Z) fun t ht ↦ ?_
          · linarith
          · have htp : t < p - δ / 2 := ht.2.trans_le (min_le_right _ _)
            dsimp only [g']; rw [typeBlMod_eq_self_of_lt (by linarith [htp, hu, hv, hp]),
              hB.eq_Z ⟨ht.1, by linarith [htp, hu, hv, hp]⟩]
        exact hcontra_R Z hL hR
      · push Not at h2a
        have h2b : m - l < x - ε' := by
          by_contra hge; rw [hJa1_eq] at hn2; exact hn2 (Icc_subset_Icc (not_lt.mp hge) h2a)
        have hL : ε' < colourLeft X (Icc (m - l) (m + l)) g' := by
          have hle := le_colourLeft_of_Ico (a := m - l) (b := x) le_rfl hm1.le (by linarith)
            (g := g') (W := X) fun t ht ↦ ?_
          · linarith
          · dsimp only [g']; rw [typeBlMod_eq_self_of_lt (by linarith [ht.2, hB.r_pos, hδ_vu]),
              hB.eq_X ⟨hml_ge.trans ht.1, ht.2⟩]
        have hR : colourRight X (Icc (m - l) (m + l)) g' = 0 := by
          refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
          have htp : t < p - δ / 2 := by linarith [ht.2.trans_le h2a, hu, hv, hp, hδ_vu]
          dsimp only [g']; rw [typeBlMod_eq_self_of_lt (by linarith [htp, hu, hv, hp])]
          rcases lt_or_ge t u with htu | hut
          · rw [hB.eq_Y_left ⟨hm1.le.trans ht.1, by linarith⟩]; exact hXY.symm
          · rw [hB.eq_Z ⟨hut, by linarith [htp, hu, hv, hp]⟩]; exact hXZ.symm
        exact hcontra_L X hR hL
    · push Not at hm2
      by_cases hm3 : m ≤ p + δ / 2
      · by_cases h3a : u + 2 * (v - u) / 3 + ε' < m + l
        · have hL : colourLeft Z (Icc (m - l) (m + l)) g' ≤ (p - u) - δ / 2 := by
            have hle : colourLeft Z (Icc (m - l) (m + l)) g' ≤ (p - δ / 2) - u := by
              refine colourLeft_le_of_Ico hl.le (by linarith [hu, hv, hp, hδ_vu]) fun t ht hgt ↦ ?_
              have htm : t < p + δ / 2 := ht.2.trans_le hm3
              by_contra hnot_mem; simp only [mem_Ico, not_and, not_lt] at hnot_mem
              dsimp only [g'] at hgt
              rcases lt_or_ge t u with htu | hut
              · rw [typeBlMod_eq_self_of_lt (by linarith [htu, hu, hv, hp, hδ_vu])] at hgt
                rcases lt_or_ge t x with htx | hxt
                · rw [hB.eq_X ⟨hml_ge.trans ht.1, htx⟩] at hgt; exact hXZ hgt
                · rw [hB.eq_Y_left ⟨hxt, htu⟩] at hgt; exact hYZ hgt
              · rw [typeBlMod_eq_X ⟨by linarith [hnot_mem hut, hu, hv, hp],
                  by linarith [htm, hu, hv, hp]⟩] at hgt; exact hXZ hgt
            linarith
          have hR : (p - u) - δ / 2 + ε' < colourRight Z (Icc (m - l) (m + l)) g' := by
            have hlt : (p - u) - δ / 2 + ε' + (p + δ / 2) < min (m + l) v :=
              lt_min (by linarith [hp]) (by linarith [hp, hδ_vu])
            have hle := le_colourRight_of_Ico (a := p + δ / 2) (b := min (m + l) v) hm3
              (min_le_left _ _) (by linarith) (g := g') (W := Z) fun t ht ↦ ?_
            · linarith
            · dsimp only [g']; rw [typeBlMod_eq_self_of_le (by linarith [ht.1, hu, hv, hp]),
                hB.eq_Z ⟨by linarith [ht.1, hu, hv, hp], ht.2.trans_le (min_le_right _ _)⟩]
          have himb : ε' < colourRight Z (Icc (m - l) (m + l)) g' -
              colourLeft Z (Icc (m - l) (m + l)) g' := by linarith
          exact hcontra Z (by rw [abs_sub_comm]; exact lt_of_lt_of_le himb (le_abs_self _))
        · push Not at h3a
          have h3b : m - l < u - ε' := by
            by_contra hge; rw [hJb_eq] at hn3; exact hn3 (Icc_subset_Icc (not_lt.mp hge) h3a)
          have hL : ε' < colourLeft Y (Icc (m - l) (m + l)) g' := by
            have ha_lt : max (m - l) x < u - ε' := max_lt h3b (by linarith [hu, hδ_r])
            have hle := le_colourLeft_of_Ico (a := max (m - l) x) (b := u) (le_max_left _ _)
              hm2.le (by linarith) (g := g') (W := Y) fun t ht ↦ ?_
            · linarith
            · dsimp only [g']; rw [typeBlMod_eq_self_of_lt (by linarith [ht.2, hu, hv, hp, hδ_vu]),
                hB.eq_Y_left ⟨(le_max_right _ _).trans ht.1, ht.2⟩]
          have hR : colourRight Y (Icc (m - l) (m + l)) g' = 0 := by
            refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
            have htv : t < v := by linarith [ht.2.trans_le h3a, hu, hv, hp, hδ_vu]
            dsimp only [g']
            by_cases hmem : t ∈ Ico (p - δ / 2) (p + δ / 2)
            · rw [typeBlMod_eq_X hmem]; exact hXY
            · rw [typeBlMod_eq_self_of_not_mem hmem, hB.eq_Z ⟨hm2.le.trans ht.1, htv⟩]
              exact hYZ.symm
          exact hcontra_L Y hR hL
      · push Not at hm3
        by_cases hm4 : m ≤ v
        · by_cases h4a : m - l < p + δ / 2 - ε'
          · have hL : ε' < colourLeft X (Icc (m - l) (m + l)) g' := by
              have ha_lt : max (m - l) (p - δ / 2) < p + δ / 2 - ε' := max_lt h4a (by linarith)
              have hle := le_colourLeft_of_Ico (a := max (m - l) (p - δ / 2)) (b := p + δ / 2)
                (le_max_left _ _) hm3.le (by linarith) (g := g') (W := X) fun t ht ↦ by
                dsimp only [g']
                exact typeBlMod_eq_X ⟨by linarith [(le_max_right _ _).trans ht.1, hu, hv, hp],
                  by linarith [ht.2, hu, hv, hp]⟩
              linarith
            have hR : colourRight X (Icc (m - l) (m + l)) g' = 0 := by
              refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
              have htp : x + r + ((y - r) - (x + r)) / 3 + δ / 2 ≤ t := by
                linarith [hm3.le.trans ht.1, hu, hv, hp]
              dsimp only [g']
              rcases lt_or_ge t v with htv | hvt
              · rw [typeBlMod_eq_self_of_le htp, hB.eq_Z ⟨by linarith, htv⟩]; exact hXZ.symm
              · rw [typeBlMod_eq_self_of_le htp, hB.eq_Y_right ⟨hvt, ht.2.trans_le hmpl_le⟩]
                exact hXY.symm
            exact hcontra_L X hR hL
          · push Not at h4a
            have h4b : v + ε' < m + l := by
              by_contra hle; rw [hJa2_eq] at hn4; exact hn4 (Icc_subset_Icc h4a (not_lt.mp hle))
            have hL : colourLeft Y (Icc (m - l) (m + l)) g' = 0 := by
              refine colourLeft_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
              have htu : u < t := by linarith [h4a.trans ht.1, hu, hv, hp, hδ_vu]
              dsimp only [g']
              by_cases hmem : t ∈ Ico (p - δ / 2) (p + δ / 2)
              · rw [typeBlMod_eq_X hmem]; exact hXY
              · rw [typeBlMod_eq_self_of_not_mem hmem, hB.eq_Z ⟨htu.le, ht.2.trans_le hm4⟩]
                exact hYZ.symm
            have hR : ε' < colourRight Y (Icc (m - l) (m + l)) g' := by
              have hle := le_colourRight_of_Ico (a := v) (b := m + l) hm4 le_rfl (by linarith)
                (g := g') (W := Y) fun t ht ↦ ?_
              · linarith
              · dsimp only [g']
                rw [typeBlMod_eq_self_of_le (by linarith [ht.1, hu, hv, hp, hδ_vu]),
                  hB.eq_Y_right ⟨ht.1, ht.2.trans_le hmpl_le⟩]
            exact hcontra_R Y hL hR
        · push Not at hm4
          have h5 : m - l < v - ε' := by
            by_contra hge; exact hn5 (Icc_subset_Icc (not_lt.mp hge) hmpl_le)
          have hR : colourRight Z (Icc (m - l) (m + l)) g' = 0 := by
            refine colourRight_eq_zero_of_Ico_ne hl.le fun t ht ↦ ?_
            have hvt : v ≤ t := hm4.le.trans ht.1
            dsimp only [g']; rw [typeBlMod_eq_self_of_le (by linarith [hvt, hu, hv, hp, hδ_vu]),
              hB.eq_Y_right ⟨hvt, ht.2.trans_le hmpl_le⟩]; exact hYZ
          have hL : ε' < colourLeft Z (Icc (m - l) (m + l)) g' := by
            have ha_lt : max (m - l) (p + δ / 2) < v - ε' :=
              max_lt h5 (by linarith [hu, hv, hp, hδ_vu])
            have hle := le_colourLeft_of_Ico (a := max (m - l) (p + δ / 2)) (b := v)
              (le_max_left _ _) hm4.le (by linarith) (g := g') (W := Z) fun t ht ↦ ?_
            · linarith
            · dsimp only [g']
              rw [typeBlMod_eq_self_of_le (by linarith [(le_max_right _ _).trans ht.1, hu, hv, hp]),
                hB.eq_Z ⟨by linarith [(le_max_right _ _).trans ht.1, hu, hv, hp, hδ_vu], ht.2⟩]
          exact hcontra_L Z hR hL

/-! ### Reflection helpers for `lem_Br_splits` -/

private lemma preimage_neg_Icc (a b : ℝ) : Neg.neg ⁻¹' Icc a b = Icc (-b) (-a) := by
  ext t; simp only [mem_preimage, mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma volume_preimage_neg (s : Set ℝ) : volume (Neg.neg ⁻¹' s) = volume s := by
  have h : (Neg.neg : ℝ → ℝ) ⁻¹' s = (fun t : ℝ ↦ (-1 : ℝ) * t) ⁻¹' s := by ext t; simp
  rw [h, Real.volume_preimage_mul_left (by norm_num)]; simp

private lemma isAbelianSquare_comp_neg {f : ℝ → Colour} {U : Set ℝ}
    (hU : IsAbelianSquare f U) : IsAbelianSquare (fun t ↦ f (-t)) (Neg.neg ⁻¹' U) := by
  rw [isAbelianSquare_def] at hU ⊢
  obtain ⟨m, l, hl, rfl, hvol⟩ := hU
  refine ⟨-m, l, hl, by rw [preimage_neg_Icc]; ring_nf, fun W ↦ ?_⟩
  have hL : (fun t ↦ f (-t)) ⁻¹' {W} ∩ Icc (-m - l) (-m) =
      Neg.neg ⁻¹' (f ⁻¹' {W} ∩ Icc m (m + l)) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc]
    constructor <;> rintro ⟨hW, h1, h2⟩ <;> exact ⟨hW, by linarith, by linarith⟩
  have hR : (fun t ↦ f (-t)) ⁻¹' {W} ∩ Icc (-m) (-m + l) =
      Neg.neg ⁻¹' (f ⁻¹' {W} ∩ Icc (m - l) m) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc]
    constructor <;> rintro ⟨hW, h1, h2⟩ <;> exact ⟨hW, by linarith, by linarith⟩
  rw [hL, hR, volume_preimage_neg, volume_preimage_neg, (hvol W).symm]

private lemma distReal_comp_neg (f g : ℝ → Colour) :
    distReal (fun t ↦ f (-t)) (fun t ↦ g (-t)) = distReal f g := by
  rw [distReal_def, distReal_def]
  have heq : {t : ℝ | f (-t) ≠ g (-t)} = Neg.neg ⁻¹' {t : ℝ | f t ≠ g t} := rfl
  conv_lhs => rw [heq]
  exact volume_preimage_neg _

private lemma subset_Icc_of_preimage_neg_subset_le {U : Set ℝ} {a b c d : ℝ}
    (h : Neg.neg ⁻¹' U ⊆ Icc a b) (hc : c ≤ -b) (hd : -a ≤ d) : U ⊆ Icc c d := by
  intro t ht; have hmem := h (show (-t) ∈ Neg.neg ⁻¹' U by simpa using ht)
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- **Lemma (`lem:B-splits`, right case)**: Symmetric analogue of `lem_Bl_splits` for a square
area $I = [x, y]$ of type $\mathrm{b}^{\mathrm{right}}_{X,Y,Z}$. -/
theorem lem_Br_splits {g h : ℝ → Colour} {x y ε r δ ε' : ℝ} {X Y Z : Colour} {U : Set ℝ}
    (hg : NullMeasurable g volume) (hh : NullMeasurable h volume)
    (hB : IsTypeBrWit g x y ε r X Y Z)
    (hε_le : ε ≤ min r ((y - r) - (x + r)) / 100)
    (hδ_pos : 0 < δ) (hδ_lt : δ < ε)
    (hε'_nonneg : 0 ≤ ε') (hε'_le : ε' ≤ δ / 100)
    (hdist : distReal h (typeBrMod g x y r X δ) ≤ ENNReal.ofReal ε')
    (hU_sub : U ⊆ expandIcc (Icc x y) ε) (hU_sq : IsAbelianSquare h U) :
    U ⊆ Icc (x - ε) (x + r + ε') ∨
      U ⊆ expandIcc (typeBrNewJa2 x y r X Y Z δ).set ε' ∨
      U ⊆ expandIcc (typeBrNewJb x y r X Y Z δ).set ε' ∨
      U ⊆ expandIcc (typeBrNewJa1 x y r X Y Z).set ε' ∨
      U ⊆ Icc (y - ε') (y + ε) := by
  let x' := -y; let y' := -x
  have hx' : x' = -y := rfl; have hy' : y' = -x := rfl
  let g₀ : ℝ → Colour := fun t ↦
    if t ∈ Ico (x' - ε) x' then X
    else if t ∈ Ico x' (x' + r) ∪ Ico (y' - r) (y' + ε) then Y
    else if t ∈ Ico (x' + r) (y' - r) then Z
    else g (-t)
  let h' : ℝ → Colour := fun t ↦ h (-t)
  have hqmp_neg : QuasiMeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
    refine ⟨measurable_neg.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply measurable_neg hs, volume_preimage_neg, h0]
  have hg₀ : NullMeasurable g₀ volume :=
    nullMeasurable_ite measurableSet_Ico measurable_const.nullMeasurable
      (nullMeasurable_ite (measurableSet_Ico.union measurableSet_Ico)
        measurable_const.nullMeasurable
        (nullMeasurable_ite measurableSet_Ico measurable_const.nullMeasurable
          (hg.comp_quasiMeasurePreserving hqmp_neg)))
  have hh' : NullMeasurable h' volume := hh.comp_quasiMeasurePreserving hqmp_neg
  have hxy : x < y := hB.lt; have hε_pos : 0 < ε := hB.eps_pos
  have hr_pos : 0 < r := hB.r_pos; have hr_lt : r < (y - x) / 2 := hB.r_lt
  have hB₀ : IsTypeBlWit g₀ x' y' ε r X Y Z := by
    rw [isTypeBlWit_def]
    refine ⟨hB.isColourPerm, hε_pos, hr_pos, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
    · have hn1 : t ∉ Ico (x' - ε) x' := by
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> intro hmem <;> linarith [hmem.2]
      dsimp only [g₀]; rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn1]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
    · have hn1 : t ∉ Ico (x' - ε) x' := fun hmem ↦ by linarith [ht.1, hmem.2]
      have hn2 : t ∉ Ico x' (x' + r) ∪ Ico (y' - r) (y' + ε) := by
        rintro (hmem | hmem) <;> linarith [ht.1, ht.2, hmem.1, hmem.2]
      dsimp only [g₀]; rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn1,
        ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hn2]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hg₀_ae : g₀ =ᵐ[volume] (fun t ↦ g (-t)) := by
    have hsub : {t : ℝ | g₀ t ≠ g (-t)} ⊆ ({x' - ε, x', x' + r, y' - r} : Set ℝ) := by
      intro t ht; simp only [mem_ofPred_eq] at ht; by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      rcases hnot with ⟨hne1, hne2, hne3, hne4⟩
      dsimp only [g₀] at ht; split_ifs at ht with h1 h2 h3
      · exact ht (hB.eq_X ⟨by linarith [h1.2], lt_of_le_of_ne (by linarith [h1.1])
          (fun heq ↦ hne1 (by linarith))⟩).symm
      · rcases h2 with h2a | h2b
        · exact ht (hB.eq_Y_right ⟨by linarith [h2a.2], lt_of_le_of_ne (by linarith [h2a.1])
            (fun heq ↦ hne2 (by linarith))⟩).symm
        · exact ht (hB.eq_Y_left ⟨by linarith [h2b.2], lt_of_le_of_ne (by linarith [h2b.1])
            (fun heq ↦ hne4 (by linarith))⟩).symm
      · exact ht (hB.eq_Z ⟨by linarith [h3.2], lt_of_le_of_ne (by linarith [h3.1])
          (fun heq ↦ hne3 (by linarith))⟩).symm
      · exact ht rfl
    exact ae_iff.mpr (measure_mono_null hsub
      ((by simp : ({x' - ε, x', x' + r, y' - r} : Set ℝ).Finite).measure_zero volume))
  have hmod_ae : typeBlMod g₀ x' y' r X δ =ᵐ[volume] (fun t ↦ typeBrMod g x y r X δ (-t)) := by
    let p' := x' + r + ((y' - r) - (x' + r)) / 3
    let p := x + r + 2 * ((y - r) - (x + r)) / 3
    have hp_neg : p' = -p := by dsimp only [p', p, x', y']; ring
    have hsub : {t : ℝ | typeBlMod g₀ x' y' r X δ t ≠ typeBrMod g x y r X δ (-t)} ⊆
        ({p' - δ / 2, p' + δ / 2} : Set ℝ) ∪ {t : ℝ | g₀ t ≠ g (-t)} := by
      intro t ht; simp only [mem_ofPred_eq] at ht; by_contra hnot
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
        not_or, not_not] at hnot
      rcases hnot with ⟨⟨hne1, hne2⟩, heq_g⟩
      by_cases hmem : t ∈ Ico (p' - δ / 2) (p' + δ / 2)
      · have hmem_r : -t ∈ Ico (p - δ / 2) (p + δ / 2) :=
          ⟨by linarith [hmem.2, hp_neg], lt_of_le_of_ne (by linarith [hmem.1, hp_neg])
            (fun heq ↦ hne1 (by linarith [hp_neg]))⟩
        dsimp only [p'] at hmem; dsimp only [p] at hmem_r
        rw [typeBlMod_eq_X hmem, typeBrMod_eq_X hmem_r] at ht; exact ht rfl
      · have hnot_r : -t ∉ Ico (p - δ / 2) (p + δ / 2) := fun hr ↦
          hmem ⟨by linarith [hr.2, hp_neg], lt_of_le_of_ne (by linarith [hr.1, hp_neg])
            (fun heq ↦ hne2 (by linarith [hp_neg]))⟩
        dsimp only [p'] at hmem; dsimp only [p] at hnot_r
        rw [typeBlMod_eq_self_of_not_mem hmem, typeBrMod_eq_self_of_not_mem hnot_r, heq_g] at ht
        exact ht rfl
    exact ae_iff.mpr (measure_mono_null hsub (measure_union_null
      ((by simp : ({p' - δ / 2, p' + δ / 2} : Set ℝ).Finite).measure_zero volume)
      (ae_iff.mp hg₀_ae)))
  have hdist' : distReal h' (typeBlMod g₀ x' y' r X δ) ≤ ENNReal.ofReal ε' := by
    have hcongr : distReal h' (typeBlMod g₀ x' y' r X δ) =
        distReal h' (fun t ↦ typeBrMod g x y r X δ (-t)) := by
      rw [distReal_def, distReal_def]
      refine measure_congr ?_; filter_upwards [hmod_ae] with t ht; simp [ht]
    rw [hcongr, distReal_comp_neg]; exact hdist
  have hU'_sub : Neg.neg ⁻¹' U ⊆ expandIcc (Icc x' y') ε := by
    rw [expandIcc_Icc (by linarith [hxy])]; rw [expandIcc_Icc hxy.le] at hU_sub
    intro t ht; have hmem := hU_sub (show (-t) ∈ U by simpa using ht)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hε_le' : ε ≤ min r ((y' - r) - (x' + r)) / 100 := by
    simpa [x', y', show (-x - r) - (-y + r) = (y - r) - (x + r) by ring] using hε_le
  rcases lem_Bl_splits hg₀ hh' hB₀ hε_le' hδ_pos hδ_lt hε'_nonneg hε'_le hdist' hU'_sub
      (isAbelianSquare_comp_neg hU_sq) with h1 | h2 | h3 | h4 | h5
  · right; right; right; right
    exact subset_Icc_of_preimage_neg_subset_le h1 (by linarith) (by linarith)
  · right; right; right; left
    rw [typeBlNewJa1_set, expandIcc_Icc (by linarith)] at h2
    rw [typeBrNewJa1_set, expandIcc_Icc (by linarith)]
    exact subset_Icc_of_preimage_neg_subset_le h2 (by linarith) (by linarith)
  · right; right; left
    rw [typeBlNewJb_set, expandIcc_Icc (by linarith [hB₀.u_lt_v])] at h3
    rw [typeBrNewJb_set, expandIcc_Icc (by linarith [hB.u_lt_v])]
    exact subset_Icc_of_preimage_neg_subset_le h3 (by linarith) (by linarith)
  · right; left
    have hlt_l : x' + r + ((y' - r) - (x' + r)) / 3 + δ / 2 ≤ y' - r := by
      have := hδ_lt.trans_le hε_le'; linarith [min_le_right r ((y' - r) - (x' + r)), hB₀.u_lt_v]
    have hlt_r : x + r ≤ x + r + 2 * ((y - r) - (x + r)) / 3 - δ / 2 := by
      have := hδ_lt.trans_le hε_le; linarith [min_le_right r ((y - r) - (x + r)), hB.u_lt_v]
    rw [typeBlNewJa2_set, expandIcc_Icc hlt_l] at h4; rw [typeBrNewJa2_set, expandIcc_Icc hlt_r]
    exact subset_Icc_of_preimage_neg_subset_le h4 (by linarith) (by linarith)
  · left
    exact subset_Icc_of_preimage_neg_subset_le h5 (by linarith) (by linarith)

end Papers.arxiv_2610_28376
