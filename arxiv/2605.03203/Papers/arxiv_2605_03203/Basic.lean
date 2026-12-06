module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.Polyomino

/-!
# Row-Convex, Column-Convex, and Convex Planar Polyominoes

This module develops the geometric foundations of row-convex, column-convex, and convex polyominoes
on $\mathbb{Z} \times \mathbb{Z}$, decidable connectedness, horizontal row projections, row-stacking
connectivity criteria, and behavior under lattice automorphisms from Sections 3, 4, and 5 of
Vincenzo M. Scarrica, *A Partition-Based Generating Function for Row-Convex Polyominoes*
(`arXiv:2605.03203v1`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_03203.IsRowConvex`, `Papers.arxiv_2605_03203.IsColConvex`,
  `Papers.arxiv_2605_03203.IsRowConvexPolyomino`,
  `Papers.arxiv_2605_03203.IsColConvexPolyomino`, `Papers.arxiv_2605_03203.IsConvexPolyomino`:
  horizontal and vertical line-convexity predicates and associated polyomino classes, together with
  decidability instances.
- `Papers.arxiv_2605_03203.rowFst`, `Papers.arxiv_2605_03203.IsRowConvex.rowFst_eq_Icc`,
  `Papers.arxiv_2605_03203.exists_shared_col_succ`, `Papers.arxiv_2605_03203.projY_eq_Icc`,
  `Papers.arxiv_2605_03203.isPolyomino_of_row_stack`: horizontal row slices, contiguous vertical
  projection intervals, and row-stacking connectivity.
- `Papers.arxiv_2605_03203.isRowConvex_map_rotate90_iff`,
  `Papers.arxiv_2605_03203.isColConvex_map_rotate90_iff`: behavior of row- and column-convexity
  under lattice translations, reflections, and $90^\circ$ rotations.

## Source correspondence

- `main.tex`:
  - Section 3 (lines 123–173, polyominoes, convexity, and row/column convexity): `IsRowConvex`,
    `IsColConvex`, `IsRowConvexPolyomino`, `IsColConvexPolyomino`, `IsConvexPolyomino`, `rowFst`,
    `IsRowConvex.rowFst_eq_Icc`, `projY_eq_Icc`, `isPolyomino_of_row_stack`.
  - Section 4, Corollary 4.2 (lines 496–508, rotational symmetry):
    `isRowConvexPolyomino_map_rotate90_iff`, `isColConvexPolyomino_map_rotate90_symm_iff`.
  - Section 5 (lines 513–515, vertical-axis mirror reflection invariance):
    `isRowConvex_map_reflectX_iff`, `isRowConvexPolyomino_map_reflectX_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03203

open Combinatorics.Grid

/-! ### Row-Convexity, Column-Convexity, and Decidable Connectedness -/

section Convexity

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *row-convex* if
every horizontal slice of $P$ is order-convex: whenever $(x_1, y) \in P$, $(x_2, y) \in P$, and
$x_1 \le x \le x_2$, we also have $(x, y) \in P$. -/
@[nolint defsWithUnderscore]
def IsRowConvex (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ x₁ x₂ x y : ℤ, (x₁, y) ∈ P → (x₂, y) ∈ P → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ P

lemma isRowConvex_def (P : Finset (ℤ × ℤ)) :
    IsRowConvex P =
      (∀ x₁ x₂ x y : ℤ, (x₁, y) ∈ P → (x₂, y) ∈ P → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ P) := by rfl

@[simp, grind =] lemma isRowConvex_iff {P : Finset (ℤ × ℤ)} :
    IsRowConvex P ↔
      ∀ x₁ x₂ x y : ℤ, (x₁, y) ∈ P → (x₂, y) ∈ P → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ P := by rfl

/-- Decidability of `IsRowConvex` via bounded quantification on `Finset.Icc`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsRowConvex (P : Finset (ℤ × ℤ)) : Decidable (IsRowConvex P) :=
  decidable_of_iff
    (∀ u ∈ P, ∀ v ∈ P, u.2 = v.2 → ∀ x ∈ Finset.Icc u.1 v.1, (x, u.2) ∈ P) (by
      rw [isRowConvex_iff]
      exact ⟨fun h x₁ x₂ x y h₁ h₂ hx₁ hx₂ ↦
        h (x₁, y) h₁ (x₂, y) h₂ rfl x (Finset.mem_Icc.mpr ⟨hx₁, hx₂⟩),
       fun h u hu v hv huv x hx ↦ by
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
        have hveq : (v.1, u.2) = v := Prod.ext rfl huv
        exact h u.1 v.1 x u.2 hu (hveq.symm ▸ hv) hx₁ hx₂⟩)

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *column-convex* if
every vertical slice of $P$ is order-convex: whenever $(x, y_1) \in P$, $(x, y_2) \in P$, and
$y_1 \le y \le y_2$, we also have $(x, y) \in P$. -/
@[nolint defsWithUnderscore]
def IsColConvex (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ x y₁ y₂ y : ℤ, (x, y₁) ∈ P → (x, y₂) ∈ P → y₁ ≤ y → y ≤ y₂ → (x, y) ∈ P

lemma isColConvex_def (P : Finset (ℤ × ℤ)) :
    IsColConvex P =
      (∀ x y₁ y₂ y : ℤ, (x, y₁) ∈ P → (x, y₂) ∈ P → y₁ ≤ y → y ≤ y₂ → (x, y) ∈ P) := by rfl

@[simp, grind =] lemma isColConvex_iff {P : Finset (ℤ × ℤ)} :
    IsColConvex P ↔
      ∀ x y₁ y₂ y : ℤ, (x, y₁) ∈ P → (x, y₂) ∈ P → y₁ ≤ y → y ≤ y₂ → (x, y) ∈ P := by rfl

/-- Decidability of `IsColConvex` via bounded quantification on `Finset.Icc`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsColConvex (P : Finset (ℤ × ℤ)) : Decidable (IsColConvex P) :=
  decidable_of_iff
    (∀ u ∈ P, ∀ v ∈ P, u.1 = v.1 → ∀ y ∈ Finset.Icc u.2 v.2, (u.1, y) ∈ P) (by
      rw [isColConvex_iff]
      exact ⟨fun h x y₁ y₂ y h₁ h₂ hy₁ hy₂ ↦
        h (x, y₁) h₁ (x, y₂) h₂ rfl y (Finset.mem_Icc.mpr ⟨hy₁, hy₂⟩),
       fun h u hu v hv huv y hy ↦ by
        obtain ⟨hy₁, hy₂⟩ := Finset.mem_Icc.mp hy
        have hveq : (u.1, v.2) = v := Prod.ext huv rfl
        exact h u.1 u.2 v.2 y hu (hveq.symm ▸ hv) hy₁ hy₂⟩)

/-- Horizontal $x$-coordinates of cells of $P$ lying in row $y$:
$\{x \in \mathbb{Z} \mid (x, y) \in P\}$. -/
@[nolint defsWithUnderscore]
def rowFst (P : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  (P.filter (·.2 = y)).image Prod.fst

lemma rowFst_def (P : Finset (ℤ × ℤ)) (y : ℤ) :
    rowFst P y = (P.filter (·.2 = y)).image Prod.fst := by rfl

@[simp, grind =] lemma mem_rowFst {P : Finset (ℤ × ℤ)} {y x : ℤ} :
    x ∈ rowFst P y ↔ (x, y) ∈ P := by
  rw [rowFst_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩⟩
  rintro ⟨⟨a, b⟩, hmem, rfl⟩
  obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hmem
  exact hp

@[simp, grind =] lemma rowFst_empty (y : ℤ) : rowFst ∅ y = ∅ := by
  simp [rowFst_def]

@[simp, grind =] lemma rowFst_nonempty_iff {P : Finset (ℤ × ℤ)} {y : ℤ} :
    (rowFst P y).Nonempty ↔ y ∈ projY P := by
  simp only [Finset.Nonempty, mem_rowFst, mem_projY]

lemma card_rowFst (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (rowFst P y).card = (P.filter (·.2 = y)).card := by
  rw [rowFst_def]
  refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ hfst ↦ ?_
  exact Prod.ext hfst ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)

/-- Single unit-step flood-fill expansion of a subset $S$ within $P$. -/
@[nolint defsWithUnderscore]
def polyominoFloodStep (P S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ P.filter fun v ↦ ∃ u ∈ S, gridGraphZ2.Adj u v

lemma polyominoFloodStep_def (P S : Finset (ℤ × ℤ)) :
    polyominoFloodStep P S = S ∪ P.filter fun v ↦ ∃ u ∈ S, gridGraphZ2.Adj u v := by rfl

private lemma subset_iterate_floodStep_of_le (P S : Finset (ℤ × ℤ)) {j k : ℕ} (hjk : j ≤ k) :
    (polyominoFloodStep P)^[j] S ⊆ (polyominoFloodStep P)^[k] S := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    rw [Function.iterate_succ_apply', polyominoFloodStep_def]
    exact ih.trans Finset.subset_union_left

private lemma iterate_floodStep_subset {P S : Finset (ℤ × ℤ)} (hS : S ⊆ P) :
    ∀ k : ℕ, (polyominoFloodStep P)^[k] S ⊆ P
  | 0 => hS
  | k + 1 => by
    rw [Function.iterate_succ_apply', polyominoFloodStep_def]
    exact Finset.union_subset (iterate_floodStep_subset hS k) (Finset.filter_subset _ P)

private lemma reachable_of_mem_iterate_floodStep {P : Finset (ℤ × ℤ)} {p₀ : P} :
    ∀ {k : ℕ} {v : ℤ × ℤ} (hv : v ∈ (polyominoFloodStep P)^[k] {p₀.1}),
      (polyominoGraph P).Reachable p₀
        ⟨v, iterate_floodStep_subset (Finset.singleton_subset_iff.mpr p₀.2) k hv⟩
  | 0, v, hv => by
    have hveq : v = p₀.1 := Finset.mem_singleton.mp hv
    subst hveq
    exact SimpleGraph.Reachable.refl p₀
  | k + 1, v, hv => by
    rw [Function.iterate_succ_apply', polyominoFloodStep_def] at hv
    rcases Finset.mem_union.mp hv with hvS | hvF
    · exact reachable_of_mem_iterate_floodStep hvS
    · obtain ⟨hvP, u, huS, hadj⟩ := Finset.mem_filter.mp hvF
      exact (reachable_of_mem_iterate_floodStep huS).trans
        (SimpleGraph.Adj.reachable (G := polyominoGraph P) hadj)

private lemma mem_iterate_floodStep_of_walk {P : Finset (ℤ × ℤ)} {p₀ : P} :
    ∀ {u : P} (w : (polyominoGraph P).Walk u p₀),
      u.1 ∈ (polyominoFloodStep P)^[w.length] {p₀.1}
  | _, .nil => Finset.mem_singleton_self _
  | u, .cons hadj w => by
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply', polyominoFloodStep_def]
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨u.2, _, mem_iterate_floodStep_of_walk w, hadj.symm⟩)

/-- Canonical anchor cell of $P$: the leftmost cell in the bottom-most row when $P$ is nonempty,
and $(0, 0)$ when $P = \emptyset$. -/
@[nolint defsWithUnderscore]
def anchorCell (P : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : P.Nonempty then
    let y₀ := (projY P).min' (h.image Prod.snd)
    have hrow₀ : (rowFst P y₀).Nonempty :=
      rowFst_nonempty_iff.mpr (Finset.min'_mem (projY P) (h.image Prod.snd))
    ((rowFst P y₀).min' hrow₀, y₀)
  else (0, 0)

lemma anchorCell_def (P : Finset (ℤ × ℤ)) :
    anchorCell P =
      if h : P.Nonempty then
        let y₀ := (projY P).min' (h.image Prod.snd)
        have hrow₀ : (rowFst P y₀).Nonempty :=
          rowFst_nonempty_iff.mpr (Finset.min'_mem (projY P) (h.image Prod.snd))
        ((rowFst P y₀).min' hrow₀, y₀)
      else (0, 0) := by rfl

@[simp, grind =] lemma anchorCell_empty : anchorCell ∅ = (0, 0) := by simp [anchorCell_def]

/-- For every nonempty configuration $P$, `anchorCell P` belongs to $P$. -/
theorem anchorCell_mem {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) : anchorCell P ∈ P := by
  simp only [anchorCell_def, hP, ↓reduceDIte]
  set y₀ := (projY P).min' (hP.image Prod.snd)
  have hrow₀ : (rowFst P y₀).Nonempty :=
    rowFst_nonempty_iff.mpr (Finset.min'_mem (projY P) (hP.image Prod.snd))
  exact mem_rowFst.mp (Finset.min'_mem (rowFst P y₀) hrow₀)

lemma anchorCell_snd_le {P : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ P) :
    (anchorCell P).2 ≤ c.2 := by
  have hP : P.Nonempty := ⟨c, hc⟩
  simp only [anchorCell_def, hP, ↓reduceDIte]
  exact Finset.min'_le (projY P) c.2 (Finset.mem_image_of_mem Prod.snd hc)

lemma anchorCell_fst_le_of_snd_eq {P : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ P)
    (hy : c.2 = (anchorCell P).2) : (anchorCell P).1 ≤ c.1 := by
  have hP : P.Nonempty := ⟨c, hc⟩
  have hy₀ : c.2 = (projY P).min' (hP.image Prod.snd) := by simpa [anchorCell_def, hP] using hy
  simp only [anchorCell_def, hP, ↓reduceDIte]
  have hc_mem : c.1 ∈ rowFst P ((projY P).min' (hP.image Prod.snd)) := by
    rw [mem_rowFst, ← hy₀]; exact hc
  exact Finset.min'_le _ c.1 hc_mem

/-- Computable decidability of `Combinatorics.Grid.IsPolyomino` via finite flood-fill from
`anchorCell P` (scoped to `Papers.arxiv_2605_03203`). -/
@[nolint defsWithUnderscore]
scoped instance instDecidableIsPolyomino (P : Finset (ℤ × ℤ)) : Decidable (IsPolyomino P) :=
  decidable_of_iff (P.Nonempty ∧ (polyominoFloodStep P)^[P.card] {anchorCell P} = P)
    ⟨fun ⟨hP, hflood⟩ ↦ by
      refine ⟨hP, ?_⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨anchorCell P, anchorCell_mem hP⟩, fun u ↦ ?_⟩
      have hu : u.1 ∈ (polyominoFloodStep P)^[P.card] {anchorCell P} := by rw [hflood]; exact u.2
      exact reachable_of_mem_iterate_floodStep (p₀ := ⟨anchorCell P, anchorCell_mem hP⟩) hu,
     fun ⟨hP, hconn⟩ ↦ ⟨hP, by
      refine Finset.Subset.antisymm
        (iterate_floodStep_subset (Finset.singleton_subset_iff.mpr (anchorCell_mem hP))
          P.card) fun u hu ↦ ?_
      obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨anchorCell P, anchorCell_mem hP⟩
      let q := w.toPath
      have hlen : q.1.length ≤ P.card := by
        have hlt : q.1.length < Fintype.card P := q.2.length_lt
        rw [Fintype.card_coe] at hlt
        exact Nat.le_of_lt hlt
      exact subset_iterate_floodStep_of_le P {anchorCell P} hlen
        (mem_iterate_floodStep_of_walk q.1)⟩⟩

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *row-convex
polyomino* if it is a connected polyomino and row-convex. -/
@[nolint defsWithUnderscore]
def IsRowConvexPolyomino (P : Finset (ℤ × ℤ)) : Prop := IsPolyomino P ∧ IsRowConvex P

lemma isRowConvexPolyomino_def (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino P = (IsPolyomino P ∧ IsRowConvex P) := by rfl

@[simp, grind =] lemma isRowConvexPolyomino_iff {P : Finset (ℤ × ℤ)} :
    IsRowConvexPolyomino P ↔ IsPolyomino P ∧ IsRowConvex P := by rfl

lemma IsRowConvexPolyomino.isPolyomino {P : Finset (ℤ × ℤ)} (hP : IsRowConvexPolyomino P) :
    IsPolyomino P := hP.1

lemma IsRowConvexPolyomino.isRowConvex {P : Finset (ℤ × ℤ)} (hP : IsRowConvexPolyomino P) :
    IsRowConvex P := hP.2

/-- Decidability of `IsRowConvexPolyomino`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsRowConvexPolyomino (P : Finset (ℤ × ℤ)) :
    Decidable (IsRowConvexPolyomino P) :=
  decidable_of_iff (IsPolyomino P ∧ IsRowConvex P) isRowConvexPolyomino_iff.symm

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *column-convex
polyomino* if it is a connected polyomino and column-convex. -/
@[nolint defsWithUnderscore]
def IsColConvexPolyomino (P : Finset (ℤ × ℤ)) : Prop := IsPolyomino P ∧ IsColConvex P

lemma isColConvexPolyomino_def (P : Finset (ℤ × ℤ)) :
    IsColConvexPolyomino P = (IsPolyomino P ∧ IsColConvex P) := by rfl

@[simp, grind =] lemma isColConvexPolyomino_iff {P : Finset (ℤ × ℤ)} :
    IsColConvexPolyomino P ↔ IsPolyomino P ∧ IsColConvex P := by rfl

lemma IsColConvexPolyomino.isPolyomino {P : Finset (ℤ × ℤ)} (hP : IsColConvexPolyomino P) :
    IsPolyomino P := hP.1

lemma IsColConvexPolyomino.isColConvex {P : Finset (ℤ × ℤ)} (hP : IsColConvexPolyomino P) :
    IsColConvex P := hP.2

/-- Decidability of `IsColConvexPolyomino`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsColConvexPolyomino (P : Finset (ℤ × ℤ)) :
    Decidable (IsColConvexPolyomino P) :=
  decidable_of_iff (IsPolyomino P ∧ IsColConvex P) isColConvexPolyomino_iff.symm

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *convex
polyomino* if it is a connected polyomino that is both row-convex and column-convex. -/
@[nolint defsWithUnderscore]
def IsConvexPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ IsRowConvex P ∧ IsColConvex P

lemma isConvexPolyomino_def (P : Finset (ℤ × ℤ)) :
    IsConvexPolyomino P = (IsPolyomino P ∧ IsRowConvex P ∧ IsColConvex P) := by rfl

@[simp, grind =] lemma isConvexPolyomino_iff {P : Finset (ℤ × ℤ)} :
    IsConvexPolyomino P ↔ IsPolyomino P ∧ IsRowConvex P ∧ IsColConvex P := by rfl

lemma IsConvexPolyomino.isPolyomino {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    IsPolyomino P := hP.1

lemma IsConvexPolyomino.isRowConvex {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    IsRowConvex P := hP.2.1

lemma IsConvexPolyomino.isColConvex {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    IsColConvex P := hP.2.2

lemma IsConvexPolyomino.isRowConvexPolyomino {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    IsRowConvexPolyomino P := ⟨hP.1, hP.2.1⟩

lemma IsConvexPolyomino.isColConvexPolyomino {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    IsColConvexPolyomino P := ⟨hP.1, hP.2.2⟩

/-- Decidability of `IsConvexPolyomino`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsConvexPolyomino (P : Finset (ℤ × ℤ)) :
    Decidable (IsConvexPolyomino P) :=
  decidable_of_iff (IsPolyomino P ∧ IsRowConvex P ∧ IsColConvex P) isConvexPolyomino_iff.symm

/-- Every nonempty row $y \in \pi_Y(P)$ of a row-convex configuration $P$ has horizontal slice
`rowFst P y` equal to the closed integer interval between its minimum and maximum
$x$-coordinates. -/
theorem IsRowConvex.rowFst_eq_Icc {P : Finset (ℤ × ℤ)} (hrc : IsRowConvex P) {y : ℤ}
    (hS : (rowFst P y).Nonempty) :
    rowFst P y = Finset.Icc ((rowFst P y).min' hS) ((rowFst P y).max' hS) := by
  apply Finset.Subset.antisymm
  · intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
  · intro x hx
    obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp hx
    rw [mem_rowFst]
    exact isRowConvex_iff.mp hrc _ _ x y
      (mem_rowFst.mp (Finset.min'_mem _ hS))
      (mem_rowFst.mp (Finset.max'_mem _ hS)) hmin hmax

private lemma exists_shared_col_of_walk {P : Finset (ℤ × ℤ)} {y : ℤ} :
    ∀ {u v : P} (_ : (polyominoGraph P).Walk u v),
      u.1.2 ≤ y → y + 1 ≤ v.1.2 → ∃ x : ℤ, (x, y) ∈ P ∧ (x, y + 1) ∈ P
  | _, _, .nil, huy, hvy => by omega
  | u, _, .cons hadj w, huy, hvy => by
    rename_i u'
    by_cases hu' : u'.1.2 ≤ y
    · exact exists_shared_col_of_walk w hu' hvy
    · have hadj' : gridGraphZ2.Adj u.1 u'.1 := hadj
      rw [gridGraphZ2_adj_iff] at hadj'
      have hy_eq : u.1.2 = y ∧ u'.1.2 = y + 1 ∧ u.1.1 = u'.1.1 := by omega
      have h1 : (u.1.1, y) = u.1 := Prod.ext rfl hy_eq.1.symm
      have h2 : (u.1.1, y + 1) = u'.1 := Prod.ext hy_eq.2.2 hy_eq.2.1.symm
      exact ⟨u.1.1, h1.symm ▸ u.2, h2.symm ▸ u'.2⟩

/-- In any connected polyomino $P$, for every $y$ strictly between two occupied rows $y_1 \le y$ and
$y + 1 \le y_2$, rows $y$ and $y + 1$ share at least one column $x$ with $(x, y) \in P$ and
$(x, y + 1) \in P$. -/
theorem exists_shared_col_succ {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P)
    {y₁ y₂ y : ℤ} (hy₁ : y₁ ∈ projY P) (hy₂ : y₂ ∈ projY P) (h₁ : y₁ ≤ y) (h₂ : y + 1 ≤ y₂) :
    ∃ x : ℤ, (x, y) ∈ P ∧ (x, y + 1) ∈ P := by
  obtain ⟨x₁, hx₁⟩ := mem_projY.mp hy₁
  obtain ⟨x₂, hx₂⟩ := mem_projY.mp hy₂
  obtain ⟨w⟩ := hP.connected ⟨(x₁, y₁), hx₁⟩ ⟨(x₂, y₂), hx₂⟩
  exact exists_shared_col_of_walk w h₁ h₂

/-- For any polyomino $P$, the vertical projection $\pi_Y(P)$ is the contiguous integer interval
from $\min \pi_Y(P)$ to $\max \pi_Y(P)$. -/
theorem projY_eq_Icc {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    projY P =
      Finset.Icc ((projY P).min' (hP.nonempty.image Prod.snd))
        ((projY P).max' (hP.nonempty.image Prod.snd)) := by
  have hY : (projY P).Nonempty := hP.nonempty.image Prod.snd
  ext y
  simp only [Finset.mem_Icc]
  constructor
  · exact fun hy ↦ ⟨Finset.min'_le _ y hy, Finset.le_max' _ y hy⟩
  · rintro ⟨hmin, hmax⟩
    rcases eq_or_lt_of_le hmax with rfl | hlt
    · exact Finset.max'_mem _ hY
    · obtain ⟨x, hx, _⟩ := exists_shared_col_succ hP (Finset.min'_mem _ hY)
        (Finset.max'_mem _ hY) hmin (by omega)
      exact mem_projY.mpr ⟨x, hx⟩

/-- Criterion for `IsPolyomino` on a row-convex configuration $P$ supported in rows
$[y_{\min}, y_{\max}]$ whose consecutive rows share at least one column. -/
theorem isPolyomino_of_row_stack {P : Finset (ℤ × ℤ)} (hrc : IsRowConvex P)
    {ymin ymax : ℤ} (hsubY : ∀ u ∈ P, ymin ≤ u.2 ∧ u.2 ≤ ymax)
    (hmin_mem : ∃ x₀ : ℤ, (x₀, ymin) ∈ P)
    (hoverlap : ∀ y ∈ Finset.Ico ymin ymax, ∃ x : ℤ, (x, y) ∈ P ∧ (x, y + 1) ∈ P) :
    IsPolyomino P := by
  obtain ⟨x₀, hx₀⟩ := hmin_mem
  refine ⟨⟨(x₀, ymin), hx₀⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(x₀, ymin), hx₀⟩, ?_⟩
  have hrow_reach : ∀ {y x₁ x₂ : ℤ} (h₁ : (x₁, y) ∈ P) (h₂ : (x₂, y) ∈ P),
      (polyominoGraph P).Reachable ⟨(x₁, y), h₁⟩ ⟨(x₂, y), h₂⟩ := by
    have hstep : ∀ {y a : ℤ} (k : ℕ) (ha : (a, y) ∈ P) (hak : (a + k, y) ∈ P),
        (polyominoGraph P).Reachable ⟨(a, y), ha⟩ ⟨(a + k, y), hak⟩ := by
      intro y a k
      induction k with
      | zero =>
        intro ha hak
        have heq : (⟨(a, y), ha⟩ : P) = ⟨(a + ↑(0 : ℕ), y), hak⟩ := Subtype.ext (by simp)
        rw [heq]
      | succ k ih =>
        intro ha hak
        have hkP : (a + k, y) ∈ P :=
          isRowConvex_iff.mp hrc a (a + ↑(k + 1)) (a + k) y ha hak (by omega) (by omega)
        have hadj : (polyominoGraph P).Adj ⟨(a + k, y), hkP⟩ ⟨(a + ↑(k + 1), y), hak⟩ := by
          rw [polyominoGraph_adj]
          have h1 : gridGraphZ2.Adj (a + k, y) (a + k + 1, y) := gridGraphZ2_adj_add_one_fst _ _
          have heq : (a + k + 1, y) = (a + ↑(k + 1), y) := Prod.ext (by push_cast; ring) rfl
          rwa [heq] at h1
        exact (ih ha hkP).trans hadj.reachable
    intro y x₁ x₂ h₁ h₂
    by_cases hle : x₁ ≤ x₂
    · let k := (x₂ - x₁).toNat
      have hk : x₁ + k = x₂ := by omega
      have h₂' : (x₁ + k, y) ∈ P := hk.symm ▸ h₂
      have hr := hstep k h₁ h₂'
      have heq : (⟨(x₁ + k, y), h₂'⟩ : P) = ⟨(x₂, y), h₂⟩ := Subtype.ext (Prod.ext hk rfl)
      rwa [heq] at hr
    · let k := (x₁ - x₂).toNat
      have hk : x₂ + k = x₁ := by omega
      have h₁' : (x₂ + k, y) ∈ P := hk.symm ▸ h₁
      have hr := hstep k h₂ h₁'
      have heq : (⟨(x₂ + k, y), h₁'⟩ : P) = ⟨(x₁, y), h₁⟩ := Subtype.ext (Prod.ext hk rfl)
      rw [heq] at hr; exact hr.symm
  have hall_row : ∀ (d : ℕ) {x : ℤ} (hx : (x, ymin + d) ∈ P), ymin + d ≤ ymax →
      (polyominoGraph P).Reachable ⟨(x₀, ymin), hx₀⟩ ⟨(x, ymin + d), hx⟩ := by
    intro d
    induction d with
    | zero =>
      intro x hx _
      have hx' : (x, ymin) ∈ P := by simpa using hx
      have hr := hrow_reach hx₀ hx'
      have heq : (⟨(x, ymin), hx'⟩ : P) = ⟨(x, ymin + ↑(0 : ℕ)), hx⟩ := Subtype.ext (by simp)
      rwa [heq] at hr
    | succ d ih =>
      intro x hx hdmax
      obtain ⟨xm, hxm_lo, hxm_hi⟩ := hoverlap (ymin + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hprev := ih hxm_lo (by omega)
      have hadj : (polyominoGraph P).Adj ⟨(xm, ymin + d), hxm_lo⟩
          ⟨(xm, ymin + d + 1), hxm_hi⟩ := by
        rw [polyominoGraph_adj]
        have h1 := (gridGraphZ2_adj_sub_one_snd xm (ymin + d + 1)).symm
        rwa [add_sub_cancel_right] at h1
      have hxm_hi' : (xm, ymin + ↑(d + 1)) ∈ P := by
        have heq : ymin + d + 1 = ymin + ↑(d + 1) := by push_cast; ring
        rwa [← heq]
      have hadj' : (polyominoGraph P).Reachable ⟨(xm, ymin + d), hxm_lo⟩
          ⟨(xm, ymin + ↑(d + 1)), hxm_hi'⟩ := by
        have heq : (⟨(xm, ymin + d + 1), hxm_hi⟩ : P) = ⟨(xm, ymin + ↑(d + 1)), hxm_hi'⟩ :=
          Subtype.ext (Prod.ext rfl (by push_cast; ring))
        simpa [heq] using hadj.reachable
      exact (hprev.trans hadj').trans (hrow_reach hxm_hi' hx)
  intro ⟨⟨x, y⟩, hxy⟩
  obtain ⟨hylo', hyhi'⟩ := hsubY (x, y) hxy
  let d := (y - ymin).toNat
  have hd : ymin + d = y := by omega
  have hxy' : (x, ymin + d) ∈ P := hd.symm ▸ hxy
  have hr := hall_row d hxy' (by omega)
  have heq : (⟨(x, ymin + d), hxy'⟩ : P) = ⟨(x, y), hxy⟩ := Subtype.ext (Prod.ext rfl hd)
  rwa [heq] at hr

/-- $\ell_1$ grid distance lower-bounds the length of every walk in `gridGraphZ2`. -/
lemma natAbs_sub_le_walk_length :
    ∀ {u v : ℤ × ℤ} (w : gridGraphZ2.Walk u v),
      (u.1 - v.1).natAbs + (u.2 - v.2).natAbs ≤ w.length
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
    rw [gridGraphZ2_adj] at hadj
    have ih := natAbs_sub_le_walk_length w
    rw [SimpleGraph.Walk.length_cons]; omega

end Convexity

/-! ### Behavior Under Lattice Automorphisms -/

section Automorphisms

private lemma mem_map_gridIso (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ))
    (c : ℤ × ℤ) : c ∈ P.map e.toEquiv.toEmbedding ↔ e.symm c ∈ P :=
  Finset.mem_map_equiv

/-- Lattice translations preserve `IsRowConvex`. -/
theorem isRowConvex_map_translate_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) ↔ IsRowConvex P := by
  simp only [isRowConvex_iff, mem_map_gridIso, gridTranslateIso_symm_apply]
  constructor
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    have h' := h (x₁ + t.1) (x₂ + t.1) (x + t.1) (y + t.2)
    have e₁ : (x₁ + t.1, y + t.2) - t = (x₁, y) := Prod.ext (by simp) (by simp)
    have e₂ : (x₂ + t.1, y + t.2) - t = (x₂, y) := Prod.ext (by simp) (by simp)
    have e₃ : (x + t.1, y + t.2) - t = (x, y) := Prod.ext (by simp) (by simp)
    rw [e₁, e₂, e₃] at h'
    exact h' h₁ h₂ (by omega) (by omega)
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    exact h (x₁ - t.1) (x₂ - t.1) (x - t.1) (y - t.2) h₁ h₂ (by omega) (by omega)

/-- Lattice translations preserve `IsColConvex`. -/
theorem isColConvex_map_translate_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) ↔ IsColConvex P := by
  simp only [isColConvex_iff, mem_map_gridIso, gridTranslateIso_symm_apply]
  constructor
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    have h' := h (x + t.1) (y₁ + t.2) (y₂ + t.2) (y + t.2)
    have e₁ : (x + t.1, y₁ + t.2) - t = (x, y₁) := Prod.ext (by simp) (by simp)
    have e₂ : (x + t.1, y₂ + t.2) - t = (x, y₂) := Prod.ext (by simp) (by simp)
    have e₃ : (x + t.1, y + t.2) - t = (x, y) := Prod.ext (by simp) (by simp)
    rw [e₁, e₂, e₃] at h'
    exact h' h₁ h₂ (by omega) (by omega)
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    exact h (x - t.1) (y₁ - t.2) (y₂ - t.2) (y - t.2) h₁ h₂ (by omega) (by omega)

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsRowConvex`. -/
theorem isRowConvex_map_reflectX_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridReflectXIso.toEquiv.toEmbedding) ↔ IsRowConvex P := by
  simp only [isRowConvex_iff, mem_map_gridIso, gridReflectXIso_symm_apply]
  constructor
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    have h' := h (-x₂) (-x₁) (-x) y
    simp only [neg_neg] at h'
    exact h' h₂ h₁ (by omega) (by omega)
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    exact h (-x₂) (-x₁) (-x) y h₂ h₁ (by omega) (by omega)

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsColConvex`. -/
theorem isColConvex_map_reflectX_iff (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridReflectXIso.toEquiv.toEmbedding) ↔ IsColConvex P := by
  simp only [isColConvex_iff, mem_map_gridIso, gridReflectXIso_symm_apply]
  refine ⟨fun h x y₁ y₂ y h₁ h₂ hy₁ hy₂ ↦ ?_,
    fun h x y₁ y₂ y h₁ h₂ hy₁ hy₂ ↦ h (-x) y₁ y₂ y h₁ h₂ hy₁ hy₂⟩
  have h' := h (-x) y₁ y₂ y
  simp only [neg_neg] at h'
  exact h' h₁ h₂ hy₁ hy₂

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsRowConvex`. -/
theorem isRowConvex_map_reflectY_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridReflectYIso.toEquiv.toEmbedding) ↔ IsRowConvex P := by
  simp only [isRowConvex_iff, mem_map_gridIso, gridReflectYIso_symm_apply]
  refine ⟨fun h x₁ x₂ x y h₁ h₂ hx₁ hx₂ ↦ ?_,
    fun h x₁ x₂ x y h₁ h₂ hx₁ hx₂ ↦ h x₁ x₂ x (-y) h₁ h₂ hx₁ hx₂⟩
  have h' := h x₁ x₂ x (-y)
  simp only [neg_neg] at h'
  exact h' h₁ h₂ hx₁ hx₂

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsColConvex`. -/
theorem isColConvex_map_reflectY_iff (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridReflectYIso.toEquiv.toEmbedding) ↔ IsColConvex P := by
  simp only [isColConvex_iff, mem_map_gridIso, gridReflectYIso_symm_apply]
  constructor
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    have h' := h x (-y₂) (-y₁) (-y)
    simp only [neg_neg] at h'
    exact h' h₂ h₁ (by omega) (by omega)
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    exact h x (-y₂) (-y₁) (-y) h₂ h₁ (by omega) (by omega)

/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ maps column-convex configurations
to row-convex configurations. -/
theorem isRowConvex_map_rotate90_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridRotate90Iso.toEquiv.toEmbedding) ↔ IsColConvex P := by
  simp only [isRowConvex_iff, isColConvex_iff, mem_map_gridIso, gridRotate90Iso_symm_apply]
  constructor
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    have h' := h (-y₂) (-y₁) (-y) x
    simp only [neg_neg] at h'
    exact h' h₂ h₁ (by omega) (by omega)
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    exact h y (-x₂) (-x₁) (-x) h₂ h₁ (by omega) (by omega)

/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ maps row-convex configurations
to column-convex configurations. -/
theorem isColConvex_map_rotate90_iff (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridRotate90Iso.toEquiv.toEmbedding) ↔ IsRowConvex P := by
  simp only [isRowConvex_iff, isColConvex_iff, mem_map_gridIso, gridRotate90Iso_symm_apply]
  constructor
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    have h' := h (-y) x₁ x₂ x
    simp only [neg_neg] at h'
    exact h' h₁ h₂ hx₁ hx₂
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    exact h y₁ y₂ y (-x) h₁ h₂ hy₁ hy₂

/-- Clockwise $90^\circ$ rotation $(x, y) \mapsto (y, -x)$ maps column-convex configurations to
row-convex configurations. -/
theorem isRowConvex_map_rotate90_symm_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridRotate90Iso.symm.toEquiv.toEmbedding) ↔ IsColConvex P := by
  simp only [isRowConvex_iff, isColConvex_iff, mem_map_gridIso, RelIso.symm_symm,
    gridRotate90Iso_apply]
  constructor
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    have h' := h y₁ y₂ y (-x)
    simp only [neg_neg] at h'
    exact h' h₁ h₂ hy₁ hy₂
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    exact h (-y) x₁ x₂ x h₁ h₂ hx₁ hx₂

/-- Clockwise $90^\circ$ rotation $(x, y) \mapsto (y, -x)$ maps row-convex configurations to
column-convex configurations. -/
theorem isColConvex_map_rotate90_symm_iff (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridRotate90Iso.symm.toEquiv.toEmbedding) ↔ IsRowConvex P := by
  simp only [isRowConvex_iff, isColConvex_iff, mem_map_gridIso, RelIso.symm_symm,
    gridRotate90Iso_apply]
  constructor
  · intro h x₁ x₂ x y h₁ h₂ hx₁ hx₂
    have h' := h y (-x₂) (-x₁) (-x)
    simp only [neg_neg] at h'
    exact h' h₂ h₁ (by omega) (by omega)
  · intro h x y₁ y₂ y h₁ h₂ hy₁ hy₂
    exact h (-y₂) (-y₁) (-y) x h₂ h₁ (by omega) (by omega)

/-- Horizontal reflection preserves `IsRowConvexPolyomino`. -/
theorem isRowConvexPolyomino_map_reflectX_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino (P.map gridReflectXIso.toEquiv.toEmbedding) ↔ IsRowConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isPolyomino_map_iff, isRowConvex_map_reflectX_iff]

/-- Vertical reflection preserves `IsRowConvexPolyomino`. -/
theorem isRowConvexPolyomino_map_reflectY_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino (P.map gridReflectYIso.toEquiv.toEmbedding) ↔ IsRowConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isPolyomino_map_iff, isRowConvex_map_reflectY_iff]

/-- Counterclockwise $90^\circ$ rotation interchanges `IsColConvexPolyomino` and
`IsRowConvexPolyomino`. -/
theorem isRowConvexPolyomino_map_rotate90_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino (P.map gridRotate90Iso.toEquiv.toEmbedding) ↔ IsColConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isColConvexPolyomino_iff, isPolyomino_map_iff,
    isRowConvex_map_rotate90_iff]

/-- Counterclockwise $90^\circ$ rotation interchanges `IsRowConvexPolyomino` and
`IsColConvexPolyomino`. -/
theorem isColConvexPolyomino_map_rotate90_iff (P : Finset (ℤ × ℤ)) :
    IsColConvexPolyomino (P.map gridRotate90Iso.toEquiv.toEmbedding) ↔ IsRowConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isColConvexPolyomino_iff, isPolyomino_map_iff,
    isColConvex_map_rotate90_iff]

/-- Clockwise $90^\circ$ rotation interchanges `IsColConvexPolyomino` and
`IsRowConvexPolyomino`. -/
theorem isRowConvexPolyomino_map_rotate90_symm_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino (P.map gridRotate90Iso.symm.toEquiv.toEmbedding) ↔
      IsColConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isColConvexPolyomino_iff, isPolyomino_map_iff,
    isRowConvex_map_rotate90_symm_iff]

/-- Clockwise $90^\circ$ rotation interchanges `IsRowConvexPolyomino` and
`IsColConvexPolyomino`. -/
theorem isColConvexPolyomino_map_rotate90_symm_iff (P : Finset (ℤ × ℤ)) :
    IsColConvexPolyomino (P.map gridRotate90Iso.symm.toEquiv.toEmbedding) ↔
      IsRowConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isColConvexPolyomino_iff, isPolyomino_map_iff,
    isColConvex_map_rotate90_symm_iff]

/-- Counterclockwise $90^\circ$ rotation preserves `IsConvexPolyomino`. -/
theorem isConvexPolyomino_map_rotate90_iff (P : Finset (ℤ × ℤ)) :
    IsConvexPolyomino (P.map gridRotate90Iso.toEquiv.toEmbedding) ↔ IsConvexPolyomino P := by
  rw [isConvexPolyomino_iff, isConvexPolyomino_iff, isPolyomino_map_iff,
    isRowConvex_map_rotate90_iff, isColConvex_map_rotate90_iff, and_comm (a := IsColConvex P)]

end Automorphisms

end Papers.arxiv_2605_03203
