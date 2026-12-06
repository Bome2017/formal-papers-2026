module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2605_03203.HoleFree
public import Papers.arxiv_2605_03203.RowStacking

/-!
# Benchmark Polyomino Configurations, Convexity Counterexamples, and Row Sub-Partitions

This module formalizes the concrete benchmark polyomino configurations, convexity and hole-freeness
classifications, and row sub-partitions of concave polyominoes from Vincenzo M. Scarrica,
*A Partition-Based Generating Function for Row-Convex Polyominoes* (`arXiv:2605.03203v1`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03203.fig1Polyomino17`,
  `Papers.arxiv_2605_03203.isHoleFree_fig1Polyomino17`,
  `Papers.arxiv_2605_03203.not_isRowConvex_fig1Polyomino17`: the 17-cell corner-extended
  $3 \times 3$ polyomino and its hole-free, non-convex classification.
- `Papers.arxiv_2605_03203.tetrominoI`, `Papers.arxiv_2605_03203.tetrominoO`,
  `Papers.arxiv_2605_03203.tetrominoL`, `Papers.arxiv_2605_03203.tetrominoT`,
  `Papers.arxiv_2605_03203.tetrominoS`: the five normalized convex tetrominoes of area $4$.
- `Papers.arxiv_2605_03203.isConvexPolyomino_horizRow`,
  `Papers.arxiv_2605_03203.exists_isConvexPolyomino_of_pos`,
  `Papers.arxiv_2605_03203.cPentomino5`, `Papers.arxiv_2605_03203.holePolyomino8`,
  `Papers.arxiv_2605_03203.holeHeptomino7`: convex bars for all $N \ge 1$, area-5 concavity,
  and internal holes at areas $8$ and $7$.
- `Papers.arxiv_2605_03203.fig4TikzLeftPolyomino`,
  `Papers.arxiv_2605_03203.fig4TikzRightPolyomino`, `Papers.arxiv_2605_03203.convexPolyomino20`,
  `Papers.arxiv_2605_03203.fig5StackedPolyomino`: multi-row benchmark polyominoes.
- `Papers.arxiv_2605_03203.rowSpan`, `Papers.arxiv_2605_03203.intRuns`,
  `Papers.arxiv_2605_03203.rowBlocks`, `Papers.arxiv_2605_03203.rowSubPartition`,
  `Papers.arxiv_2605_03203.ConsecutiveRowBlocksTouch`: row sub-partitions, span inequalities,
  row-convexity characterization, and consecutive-row block adjacency.

## Source correspondence

- `main.tex`:
  - Section 3, Figure 1 (lines 132–169): `fig1Polyomino17`.
  - Section 3, Figure 2 (lines 179–211): `tetrominoI`, `tetrominoO`,
    `tetrominoL`, `tetrominoT`, `tetrominoS`.
  - Section 3, Figure 3 (lines 219–243) and Section 3 Remark (lines 241–243): `holePolyomino8`,
    `isConvexPolyomino_horizRow`, `exists_isConvexPolyomino_of_pos`, `cPentomino5`,
    `holeHeptomino7`.
  - Section 3, Figure 4 (lines 245–275):
    `fig4TikzLeftPolyomino`, `fig4TikzRightPolyomino`, `convexPolyomino20`.
  - Section 3, Figure 5 (lines 299–334):
    `fig5StackedPolyomino`.
  - Section 7, Definition 7.1 (lines 755–778): `rowSpan`, `intRuns`,
    `rowBlocks`, `rowSubPartition`, `ConsecutiveRowBlocksTouch`,
    `IsRowConvexPolyomino.consecutiveRowBlocksTouch`.

## Formalization Notes

- Figure 1 (lines 148–169 of `arXiv:2605.03203v1`) labels the
  17-cell configuration `fig1Polyomino17` as a "convex polyomino not row-convex", whereas lines
  159–162 define convexity via connected horizontal and vertical line intersections (equivalently
  `HasMonotoneWalk`). Under that definition `fig1Polyomino17` is neither row-convex nor
  column-convex (`not_isConvexPolyomino_fig1Polyomino17`, `not_hasMonotoneWalk_fig1Polyomino17`),
  though it is connected and hole-free (`isPolyomino_fig1Polyomino17`,
  `isHoleFree_fig1Polyomino17`).
- The Section 3 Remark (lines 241–243 of `arXiv:2605.03203v1`) asserts that convex polyominoes
  exist only for $N \le 7$, that concavity first appears at $N = 8$, and that Figure 3 (`N = 8`) is
  the first polyomino with an internal hole. In fact, $1 \times N$ horizontal bars are convex for
  every $N \ge 1$ (`exists_isConvexPolyomino_of_pos`, `isConvexPolyomino_horizRow_eight`), the
  5-cell C-pentomino is row-convex but not column-convex (`not_isConvexPolyomino_cPentomino5`), and
  removing one corner from Figure 3 yields a 7-cell polyomino with an internal hole
  (`not_isHoleFree_holeHeptomino7`).
- Figure 4 (lines 245–275 of `arXiv:2605.03203v1`)
  labels both TikZ configurations as having area $20$ and the left configuration as convex. The
  compiled TikZ coordinates have areas $28$ and $27$ (`card_fig4TikzLeftPolyomino`,
  `card_fig4TikzRightPolyomino`), and the left configuration fails column-convexity at $(3, -4)$
  (`not_isColConvex_fig4TikzLeftPolyomino`), while the right configuration indeed encloses four
  single-cell holes (`(1, -2)`, `(2, -3)`, `(3, -4)`, `(1, -5)`); `convexPolyomino20` gives a
  20-cell convex polyomino.
- Section 7 (lines 770–774 of `arXiv:2605.03203v1`) displays the alignment condition that every
  block in row $i + 1$ touches at least one block in row $i$. This directional condition holds for
  row-convex polyominoes (`IsRowConvexPolyomino.consecutiveRowBlocksTouch`), whereas concave
  polyominoes with downward-hanging branches need not satisfy it
  (`not_consecutiveRowBlocksTouch_hookHexomino6`).
-/

public section

namespace Papers.arxiv_2605_03203

open Combinatorics.Grid

section EscapeHelpers

private def walkAxis (dx dy : ℤ) (hstep : dx.natAbs + dy.natAbs = 1) :
    ∀ (k : ℕ) (x y : ℤ), gridGraphZ2.Walk (x, y) (x + k * dx, y + k * dy)
  | 0, _, _ => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1, x, y =>
    (SimpleGraph.Walk.cons (by rw [gridGraphZ2_adj]; omega)
      (walkAxis dx dy hstep k (x + dx) (y + dy))).copy
      rfl (Prod.ext (by push_cast; ring) (by push_cast; ring))

private lemma mem_support_walkAxis {dx dy : ℤ} {hstep : dx.natAbs + dy.natAbs = 1} :
    ∀ {k : ℕ} {x y : ℤ} {v : ℤ × ℤ}, v ∈ (walkAxis dx dy hstep k x y).support →
      ∃ j ≤ k, v = (x + j * dx, y + j * dy)
  | 0, _, _, _, hv => ⟨0, le_rfl, by
      simp only [walkAxis, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hv; simpa using hv⟩
  | _ + 1, _, _, _, hv => by
    simp only [walkAxis, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := mem_support_walkAxis hv'
      exact ⟨j + 1, Nat.succ_le_succ hj, Prod.ext (by push_cast; ring) (by push_cast; ring)⟩

private lemma isHoleFree_of_box_escape {P : Finset (ℤ × ℤ)} {x₀ x₁ y₀ y₁ : ℤ}
    (hbdd : ∀ p ∈ P, x₀ ≤ p.1 ∧ p.1 ≤ x₁ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₁)
    (hbox : ∀ c ∈ Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁, c ∉ P →
      (∀ a ∈ Finset.Icc x₀ c.1, (a, c.2) ∉ P) ∨ (∀ a ∈ Finset.Icc c.1 x₁, (a, c.2) ∉ P) ∨
        (∀ b ∈ Finset.Icc y₀ c.2, (c.1, b) ∉ P) ∨ (∀ b ∈ Finset.Icc c.2 y₁, (c.1, b) ∉ P)) :
    IsHoleFree P := by
  have hray : ∀ x y : ℤ, (x, y) ∉ P → (∀ a ≤ x, (a, y) ∉ P) ∨ (∀ a ≥ x, (a, y) ∉ P) ∨
      (∀ b ≤ y, (x, b) ∉ P) ∨ (∀ b ≥ y, (x, b) ∉ P) := fun x y hc ↦ by
    by_cases hx0 : x < x₀
    · exact Or.inl fun a ha hP ↦ by have := (hbdd (a, y) hP).1; omega
    · by_cases hx1 : x₁ < x
      · exact Or.inr (Or.inl fun a ha hP ↦ by have := (hbdd (a, y) hP).2.1; omega)
      · by_cases hy0 : y < y₀
        · exact Or.inr (Or.inr (Or.inl fun b hb hP ↦ by have := (hbdd (x, b) hP).2.2.1; omega))
        · by_cases hy1 : y₁ < y
          · exact Or.inr (Or.inr (Or.inr fun b hb hP ↦ by have := (hbdd (x, b) hP).2.2.2; omega))
          · rcases hbox (x, y) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) hc with hL | hR | hD | hU
            · exact Or.inl fun a ha hP ↦ hL a (Finset.mem_Icc.mpr ⟨(hbdd (a, y) hP).1, ha⟩) hP
            · exact Or.inr (Or.inl fun a ha hP ↦
                hR a (Finset.mem_Icc.mpr ⟨ha, (hbdd (a, y) hP).2.1⟩) hP)
            · exact Or.inr (Or.inr (Or.inl fun b hb hP ↦
                hD b (Finset.mem_Icc.mpr ⟨(hbdd (x, b) hP).2.2.1, hb⟩) hP))
            · exact Or.inr (Or.inr (Or.inr fun b hb hP ↦
                hU b (Finset.mem_Icc.mpr ⟨hb, (hbdd (x, b) hP).2.2.2⟩) hP))
  rw [isHoleFree_iff]; intro ⟨x, y⟩ hc
  rcases hray x y hc with hL | hR | hD | hU
  · refine ⟨_, walkAxis (-1) 0 (by decide) (x - (x₀ - 1)).toNat x y, fun v hv ↦ ?_,
      Or.inl fun p hp ↦ by have := (hbdd p hp).1; dsimp only; omega⟩
    obtain ⟨j, _, rfl⟩ := mem_support_walkAxis hv
    simpa [← sub_eq_add_neg] using hL (x - j) (by omega)
  · refine ⟨_, walkAxis 1 0 (by decide) (x₁ + 1 - x).toNat x y, fun v hv ↦ ?_,
      Or.inr (Or.inl fun p hp ↦ by have := (hbdd p hp).2.1; dsimp only; omega)⟩
    obtain ⟨j, _, rfl⟩ := mem_support_walkAxis hv; simpa using hR (x + j) (by omega)
  · refine ⟨_, walkAxis 0 (-1) (by decide) (y - (y₀ - 1)).toNat x y, fun v hv ↦ ?_,
      Or.inr (Or.inr (Or.inl fun p hp ↦ by have := (hbdd p hp).2.2.1; dsimp only; omega))⟩
    obtain ⟨j, _, rfl⟩ := mem_support_walkAxis hv
    simpa [← sub_eq_add_neg] using hD (y - j) (by omega)
  · refine ⟨_, walkAxis 0 1 (by decide) (y₁ + 1 - y).toNat x y, fun v hv ↦ ?_,
      Or.inr (Or.inr (Or.inr fun p hp ↦ by have := (hbdd p hp).2.2.2; dsimp only; omega))⟩
    obtain ⟨j, _, rfl⟩ := mem_support_walkAxis hv; simpa using hU (y + j) (by omega)

private lemma not_isHoleFree_of_surrounded {P : Finset (ℤ × ℤ)} {x y : ℤ}
    (hc : (x, y) ∉ P) (hL : (x - 1, y) ∈ P) (hR : (x + 1, y) ∈ P)
    (hD : (x, y - 1) ∈ P) (hU : (x, y + 1) ∈ P) : ¬ IsHoleFree P := fun hfree ↦ by
  obtain ⟨d, w, hw, hout⟩ := isHoleFree_iff.mp hfree (x, y) hc
  have hd_eq : d = (x, y) := by
    cases w with
    | nil => rfl
    | @cons _ m _ hadj _ =>
      have hm_not : m ∉ P := hw m (by simp)
      rw [← mem_gridNeighbors, mem_gridNeighbors_iff] at hadj
      rcases hadj with rfl | rfl | rfl | rfl <;> exact False.elim (hm_not ‹_›)
  subst hd_eq
  rcases hout with h1 | h2 | h3 | h4
  · have := h1 (x - 1, y) hL; dsimp at this; omega
  · have := h2 (x + 1, y) hR; dsimp at this; omega
  · have := h3 (x, y - 1) hD; dsimp at this; omega
  · have := h4 (x, y + 1) hU; dsimp at this; omega

private def floodStepLocal (P S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ P.filter fun v ↦ ∃ u ∈ S, (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

private lemma iterate_floodStepLocal_subset {P S : Finset (ℤ × ℤ)} (hS : S ⊆ P) :
    ∀ k : ℕ, (floodStepLocal P)^[k] S ⊆ P
  | 0 => hS
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset (iterate_floodStepLocal_subset hS k) (Finset.filter_subset _ P)

private lemma reachable_of_mem_iterate_floodStepLocal {P : Finset (ℤ × ℤ)} {p₀ : P} :
    ∀ {k : ℕ} {v : ℤ × ℤ} (hv : v ∈ (floodStepLocal P)^[k] {p₀.1}),
      (polyominoGraph P).Reachable p₀
        ⟨v, iterate_floodStepLocal_subset (Finset.singleton_subset_iff.mpr p₀.2) k hv⟩
  | 0, v, hv => by have hveq : v = p₀.1 := Finset.mem_singleton.mp hv; subst hveq; exact .refl p₀
  | _ + 1, _, hv => by
    rw [Function.iterate_succ_apply'] at hv
    rcases Finset.mem_union.mp hv with hvS | hvF
    · exact reachable_of_mem_iterate_floodStepLocal hvS
    · obtain ⟨_, _, huS, hadj⟩ := Finset.mem_filter.mp hvF
      exact (reachable_of_mem_iterate_floodStepLocal huS).trans
        (SimpleGraph.Adj.reachable (G := polyominoGraph P) hadj)

private lemma isPolyomino_of_flood {P : Finset (ℤ × ℤ)} (p₀ : ℤ × ℤ) (k : ℕ)
    (hp₀ : p₀ ∈ P) (hflood : (floodStepLocal P)^[k] {p₀} = P) : IsPolyomino P := by
  refine ⟨⟨p₀, hp₀⟩, ?_⟩; rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨p₀, hp₀⟩, fun u ↦ ?_⟩
  have hu : u.1 ∈ (floodStepLocal P)^[k] {p₀} := by rw [hflood]; exact u.2
  exact reachable_of_mem_iterate_floodStepLocal (p₀ := ⟨p₀, hp₀⟩) hu

private lemma isRowConvex_of_bounded {P : Finset (ℤ × ℤ)}
    (h : ∀ u ∈ P, ∀ v ∈ P, u.2 = v.2 → ∀ x ∈ Finset.Icc u.1 v.1, (x, u.2) ∈ P) : IsRowConvex P :=
  isRowConvex_iff.mpr fun x₁ x₂ x y h₁ h₂ hx₁ hx₂ ↦
    h (x₁, y) h₁ (x₂, y) h₂ rfl x (Finset.mem_Icc.mpr ⟨hx₁, hx₂⟩)

private lemma isColConvex_of_bounded {P : Finset (ℤ × ℤ)}
    (h : ∀ u ∈ P, ∀ v ∈ P, u.1 = v.1 → ∀ y ∈ Finset.Icc u.2 v.2, (u.1, y) ∈ P) : IsColConvex P :=
  isColConvex_iff.mpr fun x y₁ y₂ y h₁ h₂ hy₁ hy₂ ↦
    h (x, y₁) h₁ (x, y₂) h₂ rfl y (Finset.mem_Icc.mpr ⟨hy₁, hy₂⟩)

private lemma isNormalized_of_bounded {P : Finset (ℤ × ℤ)}
    (h : (0, 0) ∈ P ∧ (∀ c ∈ P, 0 ≤ c.2) ∧ (∀ c ∈ P, c.2 = 0 → 0 ≤ c.1)) : IsNormalized P :=
  isNormalized_iff.mpr ⟨h.1, h.2.1, fun x hx ↦ h.2.2 (x, 0) hx rfl⟩

private lemma isRowConvexPolyomino_of_certs {P : Finset (ℤ × ℤ)} (p₀ : ℤ × ℤ) (k : ℕ)
    (hp₀ : p₀ ∈ P) (hflood : (floodStepLocal P)^[k] {p₀} = P)
    (hrc : ∀ u ∈ P, ∀ v ∈ P, u.2 = v.2 → ∀ x ∈ Finset.Icc u.1 v.1, (x, u.2) ∈ P) :
    IsRowConvexPolyomino P :=
  isRowConvexPolyomino_iff.mpr ⟨isPolyomino_of_flood p₀ k hp₀ hflood, isRowConvex_of_bounded hrc⟩

private lemma isConvex_of_certs {P : Finset (ℤ × ℤ)} (p₀ : ℤ × ℤ) (k : ℕ) (hp₀ : p₀ ∈ P)
    (hflood : (floodStepLocal P)^[k] {p₀} = P)
    (hrc : ∀ u ∈ P, ∀ v ∈ P, u.2 = v.2 → ∀ x ∈ Finset.Icc u.1 v.1, (x, u.2) ∈ P)
    (hcc : ∀ u ∈ P, ∀ v ∈ P, u.1 = v.1 → ∀ y ∈ Finset.Icc u.2 v.2, (u.1, y) ∈ P) :
    IsConvexPolyomino P :=
  isConvexPolyomino_iff.mpr ⟨isPolyomino_of_flood p₀ k hp₀ hflood,
    isRowConvex_of_bounded hrc, isColConvex_of_bounded hcc⟩

private lemma not_isRowConvex_of_gap {P : Finset (ℤ × ℤ)} (x₁ x₂ x y : ℤ)
    (h₁ : (x₁, y) ∈ P) (h₂ : (x₂, y) ∈ P) (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) (hx : (x, y) ∉ P) :
    ¬ IsRowConvex P := fun hrc ↦ hx (isRowConvex_iff.mp hrc x₁ x₂ x y h₁ h₂ hx₁ hx₂)

private lemma not_isColConvex_of_gap {P : Finset (ℤ × ℤ)} (x y₁ y₂ y : ℤ)
    (h₁ : (x, y₁) ∈ P) (h₂ : (x, y₂) ∈ P) (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) (hy : (x, y) ∉ P) :
    ¬ IsColConvex P := fun hcc ↦ hy (isColConvex_iff.mp hcc x y₁ y₂ y h₁ h₂ hy₁ hy₂)

end EscapeHelpers

/-! ### Corner-Extended 17-Cell Polyomino -/

/-- The 17-cell corner-extended $3 \times 3$ lattice configuration obtained by adjoining the eight
cells $(0, 3), (2, 3), (0, -1), (2, -1), (-1, 0), (-1, 2), (3, 0), (3, 2)$ to
$[0, 2] \times [0, 2]$. -/
@[nolint defsWithUnderscore]
def fig1Polyomino17 : Finset (ℤ × ℤ) :=
  Finset.Icc 0 2 ×ˢ Finset.Icc 0 2 ∪
    {(0, 3), (2, 3), (0, -1), (2, -1), (-1, 0), (-1, 2), (3, 0), (3, 2)}

/-- `fig1Polyomino17` has area $17$. -/
@[simp, grind =] theorem card_fig1Polyomino17 : fig1Polyomino17.card = 17 := by decide
/-- `fig1Polyomino17` is a connected polyomino. -/
theorem isPolyomino_fig1Polyomino17 : IsPolyomino fig1Polyomino17 :=
  isPolyomino_of_flood (1, 1) 3 (by decide) (by decide)
/-- `fig1Polyomino17` is hole-free: every complement cell escapes horizontally or vertically. -/
theorem isHoleFree_fig1Polyomino17 : IsHoleFree fig1Polyomino17 :=
  isHoleFree_of_box_escape (x₀ := -1) (x₁ := 3) (y₀ := -1) (y₁ := 3) (by decide) (by decide)
/-- `fig1Polyomino17` is not row-convex, failing at $(1, 3)$ between $(0, 3)$ and $(2, 3)$. -/
theorem not_isRowConvex_fig1Polyomino17 : ¬ IsRowConvex fig1Polyomino17 :=
  not_isRowConvex_of_gap 0 2 1 3 (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `fig1Polyomino17` is not column-convex, failing at $(3, 1)$ between $(3, 0)$ and $(3, 2)$. -/
theorem not_isColConvex_fig1Polyomino17 : ¬ IsColConvex fig1Polyomino17 :=
  not_isColConvex_of_gap 3 0 2 1 (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `fig1Polyomino17` is not a convex polyomino. -/
theorem not_isConvexPolyomino_fig1Polyomino17 : ¬ IsConvexPolyomino fig1Polyomino17 :=
  fun h ↦ not_isRowConvex_fig1Polyomino17 h.isRowConvex
/-- `fig1Polyomino17` does not admit monotone lattice walks between all pairs of cells. -/
theorem not_hasMonotoneWalk_fig1Polyomino17 : ¬ HasMonotoneWalk fig1Polyomino17 :=
  fun hmono ↦ not_isConvexPolyomino_fig1Polyomino17
    ((isConvexPolyomino_iff_monotone_walk fig1Polyomino17).mpr
      ⟨isPolyomino_fig1Polyomino17.nonempty, hmono⟩)

/-! ### The Five Normalized Convex Tetrominoes -/

/-- The $4 \times 1$ horizontal straight tetromino. -/
@[nolint defsWithUnderscore]
def tetrominoI : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (3, 0)}
/-- The $2 \times 2$ square tetromino. -/
@[nolint defsWithUnderscore]
def tetrominoO : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
/-- Definitional expansion of `tetrominoO`. -/
lemma tetrominoO_def : tetrominoO = {(0, 0), (1, 0), (0, 1), (1, 1)} := by rfl
/-- The normalized L-tetromino with three bottom cells and one upper-left cell. -/
@[nolint defsWithUnderscore]
def tetrominoL : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1)}
/-- The normalized T-tetromino with three bottom cells and one upper-middle cell. -/
@[nolint defsWithUnderscore]
def tetrominoT : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (1, 1)}
/-- The normalized skew S-tetromino with two bottom cells and two left-shifted upper cells. -/
@[nolint defsWithUnderscore]
def tetrominoS : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 1), (0, 1)}

/-- `tetrominoI` has area $4$. -/
@[simp, grind =] theorem card_tetrominoI : tetrominoI.card = 4 := by decide
/-- `tetrominoO` has area $4$. -/
@[simp, grind =] theorem card_tetrominoO : tetrominoO.card = 4 := by decide
/-- `tetrominoL` has area $4$. -/
@[simp, grind =] theorem card_tetrominoL : tetrominoL.card = 4 := by decide
/-- `tetrominoT` has area $4$. -/
@[simp, grind =] theorem card_tetrominoT : tetrominoT.card = 4 := by decide
/-- `tetrominoS` has area $4$. -/
@[simp, grind =] theorem card_tetrominoS : tetrominoS.card = 4 := by decide

/-- `tetrominoI` is canonically normalized. -/
theorem isNormalized_tetrominoI : IsNormalized tetrominoI := isNormalized_of_bounded (by decide)
/-- `tetrominoO` is canonically normalized. -/
theorem isNormalized_tetrominoO : IsNormalized tetrominoO := isNormalized_of_bounded (by decide)
/-- `tetrominoL` is canonically normalized. -/
theorem isNormalized_tetrominoL : IsNormalized tetrominoL := isNormalized_of_bounded (by decide)
/-- `tetrominoT` is canonically normalized. -/
theorem isNormalized_tetrominoT : IsNormalized tetrominoT := isNormalized_of_bounded (by decide)
/-- `tetrominoS` is canonically normalized. -/
theorem isNormalized_tetrominoS : IsNormalized tetrominoS := isNormalized_of_bounded (by decide)

/-- `tetrominoI` is a convex polyomino. -/
theorem isConvexPolyomino_tetrominoI : IsConvexPolyomino tetrominoI :=
  isConvex_of_certs (0, 0) 3 (by decide) (by decide) (by decide) (by decide)
/-- `tetrominoO` is a convex polyomino. -/
theorem isConvexPolyomino_tetrominoO : IsConvexPolyomino tetrominoO :=
  isConvex_of_certs (0, 0) 2 (by decide) (by decide) (by decide) (by decide)
/-- `tetrominoL` is a convex polyomino. -/
theorem isConvexPolyomino_tetrominoL : IsConvexPolyomino tetrominoL :=
  isConvex_of_certs (0, 0) 2 (by decide) (by decide) (by decide) (by decide)
/-- `tetrominoT` is a convex polyomino. -/
theorem isConvexPolyomino_tetrominoT : IsConvexPolyomino tetrominoT :=
  isConvex_of_certs (1, 0) 1 (by decide) (by decide) (by decide) (by decide)
/-- `tetrominoS` is a convex polyomino. -/
theorem isConvexPolyomino_tetrominoS : IsConvexPolyomino tetrominoS :=
  isConvex_of_certs (0, 0) 2 (by decide) (by decide) (by decide) (by decide)

/-- `tetrominoI` is hole-free. -/
theorem isHoleFree_tetrominoI : IsHoleFree tetrominoI := isConvexPolyomino_tetrominoI.isHoleFree
/-- `tetrominoO` is hole-free. -/
theorem isHoleFree_tetrominoO : IsHoleFree tetrominoO := isConvexPolyomino_tetrominoO.isHoleFree
/-- `tetrominoL` is hole-free. -/
theorem isHoleFree_tetrominoL : IsHoleFree tetrominoL := isConvexPolyomino_tetrominoL.isHoleFree
/-- `tetrominoT` is hole-free. -/
theorem isHoleFree_tetrominoT : IsHoleFree tetrominoT := isConvexPolyomino_tetrominoT.isHoleFree
/-- `tetrominoS` is hole-free. -/
theorem isHoleFree_tetrominoS : IsHoleFree tetrominoS := isConvexPolyomino_tetrominoS.isHoleFree

/-! ### Arbitrary-Area Convex Bars, Area-5 Concavity, and Internal Holes -/

/-- Every nonempty horizontal $1 \times N$ bar `horizRow 0 N 0` is a convex polyomino. -/
theorem isConvexPolyomino_horizRow {N : ℕ} (hN : 1 ≤ N) : IsConvexPolyomino (horizRow 0 N 0) := by
  have hrc : IsRowConvex (horizRow 0 N 0) := isRowConvex_iff.mpr fun x₁ x₂ x y h₁ h₂ hx₁ hx₂ ↦ by
    rw [mem_horizRow] at h₁ h₂ ⊢; exact ⟨h₁.1, by omega, by omega⟩
  have hcc : IsColConvex (horizRow 0 N 0) := isColConvex_iff.mpr fun x y₁ y₂ y h₁ h₂ hy₁ hy₂ ↦ by
    rw [mem_horizRow] at h₁ h₂ ⊢; exact ⟨by omega, h₁.2.1, h₁.2.2⟩
  exact isConvexPolyomino_iff.mpr ⟨isPolyomino_of_row_stack hrc (ymin := 0) (ymax := 0)
    (fun u hu ↦ by rw [mem_horizRow] at hu; omega)
    ⟨0, by rw [mem_horizRow]; exact ⟨rfl, le_rfl, by dsimp; omega⟩⟩ (by simp), hrc, hcc⟩

/-- For every integer $N \ge 1$, there exists a convex polyomino of area $N$. -/
theorem exists_isConvexPolyomino_of_pos {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : Finset (ℤ × ℤ), IsConvexPolyomino P ∧ P.card = N :=
  ⟨horizRow 0 N 0, isConvexPolyomino_horizRow hN, card_horizRow 0 N 0⟩

/-- The $1 \times 8$ horizontal bar is a convex polyomino of area $8$. -/
theorem isConvexPolyomino_horizRow_eight :
    IsConvexPolyomino (horizRow 0 8 0) ∧ (horizRow 0 8 0).card = 8 :=
  ⟨isConvexPolyomino_horizRow (by omega), card_horizRow 0 8 0⟩

/-- The 5-cell C-pentomino $\{(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)\}$. -/
@[nolint defsWithUnderscore]
def cPentomino5 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)}
/-- `cPentomino5` has area $5$. -/
@[simp, grind =] theorem card_cPentomino5 : cPentomino5.card = 5 := by decide
/-- `cPentomino5` is a row-convex polyomino. -/
theorem isRowConvexPolyomino_cPentomino5 : IsRowConvexPolyomino cPentomino5 :=
  isRowConvexPolyomino_of_certs (0, 1) 2 (by decide) (by decide) (by decide)
/-- `cPentomino5` is hole-free. -/
theorem isHoleFree_cPentomino5 : IsHoleFree cPentomino5 :=
  isRowConvexPolyomino_cPentomino5.isHoleFree
/-- `cPentomino5` is not column-convex, failing at $(1, 1)$ between $(1, 0)$ and $(1, 2)$. -/
theorem not_isColConvex_cPentomino5 : ¬ IsColConvex cPentomino5 :=
  not_isColConvex_of_gap 1 0 2 1 (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `cPentomino5` is a 5-cell polyomino that is not convex. -/
theorem not_isConvexPolyomino_cPentomino5 : ¬ IsConvexPolyomino cPentomino5 :=
  fun h ↦ not_isColConvex_cPentomino5 h.isColConvex

/-- The 8-cell punctured $3 \times 3$ square $([0, 2] \times [0, 2]) \setminus \{(1, 1)\}$. -/
@[nolint defsWithUnderscore]
def holePolyomino8 : Finset (ℤ × ℤ) := (Finset.Icc 0 2 ×ˢ Finset.Icc 0 2).erase (1, 1)
/-- Definitional expansion of `holePolyomino8`. -/
lemma holePolyomino8_def :
    holePolyomino8 = (Finset.Icc 0 2 ×ˢ Finset.Icc 0 2).erase (1, 1) := by rfl
/-- `holePolyomino8` has area $8$. -/
@[simp, grind =] theorem card_holePolyomino8 : holePolyomino8.card = 8 := by decide
/-- `holePolyomino8` is a connected polyomino. -/
theorem isPolyomino_holePolyomino8 : IsPolyomino holePolyomino8 :=
  isPolyomino_of_flood (0, 0) 4 (by decide) (by decide)
/-- `holePolyomino8` is not row-convex, failing at $(1, 1)$ between $(0, 1)$ and $(2, 1)$. -/
theorem not_isRowConvex_holePolyomino8 : ¬ IsRowConvex holePolyomino8 :=
  not_isRowConvex_of_gap 0 2 1 1 (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `holePolyomino8` is not column-convex, failing at $(1, 1)$ between $(1, 0)$ and $(1, 2)$. -/
theorem not_isColConvex_holePolyomino8 : ¬ IsColConvex holePolyomino8 :=
  not_isColConvex_of_gap 1 0 2 1 (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `holePolyomino8` is not hole-free: $(1, 1)$ is enclosed by its four unit-step neighbors. -/
theorem not_isHoleFree_holePolyomino8 : ¬ IsHoleFree holePolyomino8 :=
  not_isHoleFree_of_surrounded (x := 1) (y := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The 7-cell punctured heptomino obtained by removing $(2, 2)$ from `holePolyomino8`. -/
@[nolint defsWithUnderscore]
def holeHeptomino7 : Finset (ℤ × ℤ) := holePolyomino8.erase (2, 2)
/-- `holeHeptomino7` has area $7$. -/
@[simp, grind =] theorem card_holeHeptomino7 : holeHeptomino7.card = 7 := by decide
/-- `holeHeptomino7` is a connected polyomino. -/
theorem isPolyomino_holeHeptomino7 : IsPolyomino holeHeptomino7 :=
  isPolyomino_of_flood (0, 0) 3 (by decide) (by decide)
/-- `holeHeptomino7` is a 7-cell polyomino with an internal hole at $(1, 1)$. -/
theorem not_isHoleFree_holeHeptomino7 : ¬ IsHoleFree holeHeptomino7 :=
  not_isHoleFree_of_surrounded (x := 1) (y := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-! ### Multi-Row Comparison and Row-Stacking Benchmarks -/

/-- The 8-row left benchmark configuration with rows $y = 0, \dots, -7$ occupied at
$\{0,1,2\}$, $\{0,1,2,3\}$, $\{-1,0,1,2,3\}$, $\{0,1,2,3\}$, $\{0,1,2\}$, $\{0,1,2,3\}$,
$\{0,1,2\}$, and $\{0,1\}$. -/
@[nolint defsWithUnderscore]
def fig4TikzLeftPolyomino : Finset (ℤ × ℤ) :=
  { (0, 0), (1, 0), (2, 0), (0, -1), (1, -1), (2, -1), (3, -1),
    (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (0, -3), (1, -3), (2, -3), (3, -3),
    (0, -4), (1, -4), (2, -4), (0, -5), (1, -5), (2, -5), (3, -5),
    (0, -6), (1, -6), (2, -6), (0, -7), (1, -7) }

/-- `fig4TikzLeftPolyomino` has area $28$. -/
@[simp, grind =] theorem card_fig4TikzLeftPolyomino : fig4TikzLeftPolyomino.card = 28 := by decide
/-- `fig4TikzLeftPolyomino` is a row-convex polyomino. -/
theorem isRowConvexPolyomino_fig4TikzLeftPolyomino : IsRowConvexPolyomino fig4TikzLeftPolyomino :=
  isRowConvexPolyomino_of_certs (1, -3) 6 (by decide) (by decide) (by decide)
/-- `fig4TikzLeftPolyomino` is hole-free. -/
theorem isHoleFree_fig4TikzLeftPolyomino : IsHoleFree fig4TikzLeftPolyomino :=
  isRowConvexPolyomino_fig4TikzLeftPolyomino.isHoleFree
/-- `fig4TikzLeftPolyomino` is not column-convex, failing at $(3, -4)$ between $(3, -5)$ and
$(3, -3)$. -/
theorem not_isColConvex_fig4TikzLeftPolyomino : ¬ IsColConvex fig4TikzLeftPolyomino :=
  not_isColConvex_of_gap 3 (-5) (-3) (-4) (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `fig4TikzLeftPolyomino` is not a convex polyomino. -/
theorem not_isConvexPolyomino_fig4TikzLeftPolyomino : ¬ IsConvexPolyomino fig4TikzLeftPolyomino :=
  fun h ↦ not_isColConvex_fig4TikzLeftPolyomino h.isColConvex

/-- The 8-row right benchmark configuration with non-contiguous rows at $y = -2, -3, -4, -5$. -/
@[nolint defsWithUnderscore]
def fig4TikzRightPolyomino : Finset (ℤ × ℤ) :=
  { (-1, 0), (0, 0), (1, 0), (0, -1), (1, -1), (2, -1), (3, -1),
    (0, -2), (2, -2), (3, -2), (-1, -3), (0, -3), (1, -3), (3, -3), (4, -3),
    (0, -4), (1, -4), (2, -4), (4, -4), (0, -5), (2, -5), (3, -5),
    (0, -6), (1, -6), (2, -6), (0, -7), (1, -7) }

/-- `fig4TikzRightPolyomino` has area $27$. -/
@[simp, grind =] theorem card_fig4TikzRightPolyomino : fig4TikzRightPolyomino.card = 27 := by decide
/-- `fig4TikzRightPolyomino` is a connected polyomino. -/
theorem isPolyomino_fig4TikzRightPolyomino : IsPolyomino fig4TikzRightPolyomino :=
  isPolyomino_of_flood (0, -3) 10 (by decide) (by decide)
/-- `fig4TikzRightPolyomino` is not row-convex, failing at $(1, -2)$ between $(0, -2)$ and
$(2, -2)$. -/
theorem not_isRowConvex_fig4TikzRightPolyomino : ¬ IsRowConvex fig4TikzRightPolyomino :=
  not_isRowConvex_of_gap 0 2 1 (-2) (by decide) (by decide) (by omega) (by omega) (by decide)
/-- `fig4TikzRightPolyomino` is not hole-free, having an enclosed hole at $(1, -2)$. -/
theorem not_isHoleFree_fig4TikzRightPolyomino : ¬ IsHoleFree fig4TikzRightPolyomino :=
  not_isHoleFree_of_surrounded (x := 1) (y := -2) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The $5 \times 4$ rectangular convex polyomino $[0, 4] \times [0, 3]$ of area $20$. -/
@[nolint defsWithUnderscore]
def convexPolyomino20 : Finset (ℤ × ℤ) := Finset.Icc 0 4 ×ˢ Finset.Icc 0 3
/-- `convexPolyomino20` has area $20$. -/
@[simp, grind =] theorem card_convexPolyomino20 : convexPolyomino20.card = 20 := by decide
/-- `convexPolyomino20` is a convex polyomino. -/
theorem isConvexPolyomino_convexPolyomino20 : IsConvexPolyomino convexPolyomino20 :=
  isConvex_of_certs (2, 2) 4 (by decide) (by decide) (by decide) (by decide)
/-- `convexPolyomino20` is hole-free. -/
theorem isHoleFree_convexPolyomino20 : IsHoleFree convexPolyomino20 :=
  isConvexPolyomino_convexPolyomino20.isHoleFree

/-- The 6-cell four-row stacked polyomino $\{(-1, 0), (0, 0), (0, -1), (0, -2), (1, -2), (0, -3)\}$
with row lengths $2, 1, 2, 1$. -/
@[nolint defsWithUnderscore]
def fig5StackedPolyomino : Finset (ℤ × ℤ) := {(-1, 0), (0, 0), (0, -1), (0, -2), (1, -2), (0, -3)}
/-- `fig5StackedPolyomino` has area $6$. -/
@[simp, grind =] theorem card_fig5StackedPolyomino : fig5StackedPolyomino.card = 6 := by decide
/-- `fig5StackedPolyomino` is a row-convex polyomino. -/
theorem isRowConvexPolyomino_fig5StackedPolyomino : IsRowConvexPolyomino fig5StackedPolyomino :=
  isRowConvexPolyomino_of_certs (0, -1) 2 (by decide) (by decide) (by decide)

/-! ### Row Sub-Partitions of Concave Polyominoes -/

/-- Horizontal bounding span of row $y$ of $P \subseteq \mathbb{Z} \times \mathbb{Z}$:
$\max(R_y) - \min(R_y) + 1$ when row $y$ is nonempty, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
def rowSpan (P : Finset (ℤ × ℤ)) (y : ℤ) : ℕ :=
  if h : (rowFst P y).Nonempty then ((rowFst P y).max' h + 1 - (rowFst P y).min' h).toNat else 0

/-- Definitional expansion of `rowSpan`. -/
lemma rowSpan_def (P : Finset (ℤ × ℤ)) (y : ℤ) :
    rowSpan P y =
      if h : (rowFst P y).Nonempty then ((rowFst P y).max' h + 1 - (rowFst P y).min' h).toNat
      else 0 := by rfl

/-- On an unoccupied row, `rowSpan` vanishes. -/
@[simp, grind =] lemma rowSpan_of_not_nonempty {P : Finset (ℤ × ℤ)} {y : ℤ}
    (h : ¬ (rowFst P y).Nonempty) : rowSpan P y = 0 := by simp [rowSpan_def, h]

/-- On a nonempty row, `rowSpan` equals $\max(R_y) - \min(R_y) + 1$. -/
lemma rowSpan_of_nonempty {P : Finset (ℤ × ℤ)} {y : ℤ} (h : (rowFst P y).Nonempty) :
    rowSpan P y = ((rowFst P y).max' h + 1 - (rowFst P y).min' h).toNat := by simp [rowSpan_def, h]

/-- Decompose a strictly increasing integer list into maximal contiguous intervals
`(start, len)`. -/
@[nolint defsWithUnderscore]
def intRuns : List ℤ → List (ℤ × ℕ)
  | [] => []
  | x :: xs =>
    match intRuns xs with
    | [] => [(x, 1)]
    | (a, k) :: rest => if x + 1 = a then (x, k + 1) :: rest else (x, 1) :: (a, k) :: rest

/-- `intRuns` on the empty list is empty. -/
@[simp, grind =] lemma intRuns_nil : intRuns [] = [] := by rfl

/-- Recursive step of `intRuns` on `x :: xs`. -/
lemma intRuns_cons (x : ℤ) (xs : List ℤ) :
    intRuns (x :: xs) =
      match intRuns xs with
      | [] => [(x, 1)]
      | (a, k) :: rest =>
        if x + 1 = a then (x, k + 1) :: rest else (x, 1) :: (a, k) :: rest := by rfl

private lemma pos_snd_of_mem_intRuns : ∀ {l : List ℤ} {p : ℤ × ℕ}, p ∈ intRuns l → 1 ≤ p.2
  | [], _, hp => by simp at hp
  | x :: xs, p, hp => by
    rw [intRuns_cons] at hp
    cases hruns : intRuns xs with
    | nil => rw [hruns] at hp; dsimp only at hp; rw [List.mem_singleton] at hp; subst hp; omega
    | cons b rest =>
      rcases b with ⟨a, k⟩; rw [hruns] at hp; dsimp only at hp
      have htail : ∀ q ∈ (a, k) :: rest, 1 ≤ q.2 := fun q hq ↦
        pos_snd_of_mem_intRuns (by rwa [hruns])
      split_ifs at hp <;> rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp; omega
      · exact htail _ (List.mem_cons_of_mem _ hp')
      · dsimp; omega
      · exact htail _ hp'

private lemma sum_snd_intRuns : ∀ l : List ℤ, ((intRuns l).map Prod.snd).sum = l.length
  | [] => by simp
  | x :: xs => by
    have ih := sum_snd_intRuns xs; rw [intRuns_cons]
    cases hruns : intRuns xs with
    | nil => rw [hruns] at ih; dsimp only; simp only [List.map_nil, List.sum_nil] at ih; simp [← ih]
    | cons b rest =>
      rcases b with ⟨a, k⟩; rw [hruns] at ih; dsimp only
      simp only [List.map_cons, List.sum_cons] at ih
      split_ifs <;> simp only [List.map_cons, List.sum_cons, List.length_cons] <;> omega

private lemma head_fst_intRuns {x : ℤ} {xs : List ℤ} {p : ℤ × ℕ} {ps : List (ℤ × ℕ)}
    (h : intRuns (x :: xs) = p :: ps) : p.1 = x := by
  rw [intRuns_cons] at h
  cases hruns : intRuns xs with
  | nil => rw [hruns] at h; injection h with hp _; rw [← hp]
  | cons b rest =>
    rcases b with ⟨a, k⟩; rw [hruns] at h; dsimp only at h
    split_ifs at h <;> (injection h with hp _; rw [← hp])

private lemma intRuns_eq_nil_iff : ∀ l : List ℤ, intRuns l = [] ↔ l = []
  | [] => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ :: xs => by
    rw [intRuns_cons]; cases intRuns xs with
    | nil => simp
    | cons b _ => rcases b with ⟨_, _⟩; dsimp only; split_ifs <;> simp

private lemma isChain_intRuns_of_pairwise :
    ∀ {l : List ℤ}, l.Pairwise (· < ·) → (intRuns l).IsChain fun p q ↦ p.1 + (p.2 : ℤ) + 1 ≤ q.1
  | [], _ => .nil
  | x :: xs, hp => by
    obtain ⟨hrel, hxs⟩ := List.pairwise_cons.mp hp
    have ih := isChain_intRuns_of_pairwise hxs; rw [intRuns_cons]
    cases hruns : intRuns xs with
    | nil => exact .singleton _
    | cons b rest =>
      rcases b with ⟨a, k⟩; rw [hruns] at ih; dsimp only
      cases xs with
      | nil => simp at hruns
      | cons y _ =>
        have ha : a = y := head_fst_intRuns hruns
        have hxy : x < a := ha ▸ hrel y List.mem_cons_self
        split_ifs with hadj
        · cases rest with
          | nil => exact .singleton _
          | cons _ _ =>
            obtain ⟨_, htail⟩ := List.isChain_cons_cons.mp ih
            exact List.isChain_cons_cons.mpr ⟨by dsimp only; push_cast; omega, htail⟩
        · exact List.isChain_cons_cons.mpr ⟨by dsimp only; omega, ih⟩

private lemma mem_iff_exists_intRuns :
    ∀ {l : List ℤ}, l.Pairwise (· < ·) →
      ∀ z : ℤ, z ∈ l ↔ ∃ p ∈ intRuns l, p.1 ≤ z ∧ z < p.1 + (p.2 : ℤ)
  | [], _, _ => by simp
  | x :: xs, hp, z => by
    obtain ⟨hrel, hxs⟩ := List.pairwise_cons.mp hp
    rw [List.mem_cons, mem_iff_exists_intRuns hxs z, intRuns_cons]
    cases hruns : intRuns xs with
    | nil =>
      dsimp only; simp only [List.not_mem_nil, false_and, exists_false, or_false,
        List.mem_singleton, exists_eq_left, Nat.cast_one]; omega
    | cons b rest =>
      rcases b with ⟨a, k⟩; dsimp only
      have hk : 1 ≤ k := pos_snd_of_mem_intRuns (by rw [hruns]; exact List.mem_cons_self)
      cases xs with
      | nil => simp at hruns
      | cons y _ =>
        have ha : a = y := head_fst_intRuns hruns
        have hxa : x < a := ha ▸ hrel y List.mem_cons_self
        split_ifs with hadj
        · simp only [List.mem_cons, exists_eq_or_imp]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with rfl | ⟨_, _⟩ | hrest
            · exact Or.inl ⟨le_rfl, by push_cast; omega⟩
            · exact Or.inl ⟨by omega, by push_cast; omega⟩
            · exact Or.inr hrest
          · rcases h with ⟨h1, h2⟩ | hrest
            · rcases eq_or_lt_of_le h1 with rfl | _
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨by omega, by push_cast at h2; omega⟩)
            · exact Or.inr (Or.inr hrest)
        · simp only [List.mem_cons, exists_eq_or_imp, Nat.cast_one]
          exact ⟨fun h ↦ h.imp (fun _ ↦ by omega) id, fun h ↦ h.imp (fun ⟨_, _⟩ ↦ by omega) id⟩

private lemma max_intRuns_bound :
    ∀ {b : ℤ × ℕ} {bs : List (ℤ × ℕ)},
      (b :: bs).IsChain (fun p q ↦ p.1 + (p.2 : ℤ) + 1 ≤ q.1) → (∀ p ∈ b :: bs, 1 ≤ p.2) →
      ∃ q ∈ b :: bs, b.1 + (((b :: bs).map Prod.snd).sum : ℤ) + (bs.length : ℤ) ≤ q.1 + (q.2 : ℤ)
  | b, [], _, _ => ⟨b, List.mem_cons_self, by simp⟩
  | b, _ :: _, hchain, hpos => by
    obtain ⟨_, htail⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨q, hq, hle⟩ := max_intRuns_bound htail (fun p hp ↦ hpos p (List.mem_cons_of_mem b hp))
    refine ⟨q, List.mem_cons_of_mem b hq, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hle ⊢; push_cast at hle ⊢; omega

/-- Ordered list of maximal contiguous horizontal intervals `(start, len)` in row $y$ of $P$. -/
@[nolint defsWithUnderscore]
def rowBlocks (P : Finset (ℤ × ℤ)) (y : ℤ) : List (ℤ × ℕ) := intRuns ((rowFst P y).sort (· ≤ ·))
/-- Definitional expansion of `rowBlocks`. -/
lemma rowBlocks_def (P : Finset (ℤ × ℤ)) (y : ℤ) :
    rowBlocks P y = intRuns ((rowFst P y).sort (· ≤ ·)) := by rfl
/-- Ordered sub-partition $\boldsymbol{\mu} = [\mu_1, \dots, \mu_k]$ of positive contiguous block
lengths in row $y$ of $P$. -/
@[nolint defsWithUnderscore]
def rowSubPartition (P : Finset (ℤ × ℤ)) (y : ℤ) : List ℕ := (rowBlocks P y).map Prod.snd
/-- Definitional expansion of `rowSubPartition`. -/
lemma rowSubPartition_def (P : Finset (ℤ × ℤ)) (y : ℤ) :
    rowSubPartition P y = (rowBlocks P y).map Prod.snd := by rfl
/-- `rowSubPartition P y` has the same length as `rowBlocks P y`. -/
@[simp, grind =] lemma length_rowSubPartition (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (rowSubPartition P y).length = (rowBlocks P y).length := by
  rw [rowSubPartition_def, List.length_map]
/-- `rowBlocks P y` is empty if and only if row $y$ of $P$ is empty. -/
@[simp, grind =] lemma rowBlocks_eq_nil_iff {P : Finset (ℤ × ℤ)} {y : ℤ} :
    rowBlocks P y = [] ↔ rowFst P y = ∅ := by
  rw [rowBlocks_def, intRuns_eq_nil_iff, ← List.length_eq_zero_iff, Finset.length_sort,
    Finset.card_eq_zero]
/-- Every part $\mu$ in `rowSubPartition P y` satisfies $1 \le \mu$. -/
theorem pos_of_mem_rowSubPartition {P : Finset (ℤ × ℤ)} {y : ℤ} {μ : ℕ}
    (hμ : μ ∈ rowSubPartition P y) : 1 ≤ μ := by
  rw [rowSubPartition_def, List.mem_map] at hμ
  obtain ⟨p, hp, rfl⟩ := hμ; exact pos_snd_of_mem_intRuns hp
/-- Consecutive horizontal blocks in `rowBlocks P y` are separated by at least one unoccupied cell:
$p_1 + p_2 + 1 \le q_1$. -/
theorem isChain_rowBlocks (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (rowBlocks P y).IsChain fun p q ↦ p.1 + (p.2 : ℤ) + 1 ≤ q.1 :=
  isChain_intRuns_of_pairwise (rowFst P y).sortedLT_sort.pairwise
/-- A column coordinate $x$ belongs to `rowFst P y` if and only if $x$ lies in one of the half-open
intervals $[p_1, p_1 + p_2)$ of `rowBlocks P y`. -/
theorem mem_rowFst_iff_exists_rowBlocks {P : Finset (ℤ × ℤ)} {y x : ℤ} :
    x ∈ rowFst P y ↔ ∃ p ∈ rowBlocks P y, p.1 ≤ x ∧ x < p.1 + (p.2 : ℤ) := by
  rw [← (rowFst P y).mem_sort (· ≤ ·), rowBlocks_def]
  exact mem_iff_exists_intRuns (rowFst P y).sortedLT_sort.pairwise x
/-- The sum of the block lengths in `rowSubPartition P y` equals the number of occupied cells in row
$y$. -/
@[simp, grind =] theorem sum_rowSubPartition (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (rowSubPartition P y).sum = (rowFst P y).card := by
  rw [rowSubPartition_def, rowBlocks_def, sum_snd_intRuns, Finset.length_sort]

/-- Sharp gap-accounting inequality: the sum of block lengths in row $y$ plus the minimum number of
inter-block gaps $(k - 1)$ is bounded above by the horizontal row span `rowSpan P y`. -/
theorem sum_rowSubPartition_add_pred_length_le_rowSpan (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (rowSubPartition P y).sum + ((rowSubPartition P y).length - 1) ≤ rowSpan P y := by
  by_cases hne : (rowFst P y).Nonempty
  · rw [rowSpan_of_nonempty hne, rowSubPartition_def]
    cases hblocks : rowBlocks P y with
    | nil => exact False.elim (hne.ne_empty (rowBlocks_eq_nil_iff.mp hblocks))
    | cons b bs =>
      have hchain := isChain_rowBlocks P y; rw [hblocks] at hchain
      have hpos : ∀ p ∈ b :: bs, 1 ≤ p.2 := fun p hp ↦
        pos_snd_of_mem_intRuns (by rw [← rowBlocks_def, hblocks]; exact hp)
      obtain ⟨q, hq, hbound⟩ := max_intRuns_bound hchain hpos
      have hb_pos : 1 ≤ b.2 := hpos b List.mem_cons_self
      have hq_pos : 1 ≤ q.2 := hpos q hq
      have hmin : (rowFst P y).min' hne ≤ b.1 := Finset.min'_le _ _
        (mem_rowFst_iff_exists_rowBlocks.mpr ⟨b, by rw [hblocks]; exact List.mem_cons_self,
          le_rfl, by omega⟩)
      have hmax : q.1 + (q.2 : ℤ) - 1 ≤ (rowFst P y).max' hne := Finset.le_max' _ _
        (mem_rowFst_iff_exists_rowBlocks.mpr ⟨q, by rwa [hblocks], by omega, by omega⟩)
      simp only [List.length_map, List.length_cons, Nat.add_sub_cancel]; omega
  · simp [rowSpan_of_not_nonempty hne, rowSubPartition_def,
      rowBlocks_eq_nil_iff.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]

/-- The sum $\sum_{i=1}^k \mu_i$ of a row sub-partition is at most the horizontal span $L$ of the
row. -/
theorem sum_rowSubPartition_le_rowSpan (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (rowSubPartition P y).sum ≤ rowSpan P y :=
  Nat.le_trans (Nat.le_add_right _ _) (sum_rowSubPartition_add_pred_length_le_rowSpan P y)

/-- A finite lattice configuration $P$ is row-convex if and only if every horizontal row splits into
at most one contiguous block. -/
theorem isRowConvex_iff_length_rowSubPartition_le_one (P : Finset (ℤ × ℤ)) :
    IsRowConvex P ↔ ∀ y : ℤ, (rowSubPartition P y).length ≤ 1 := by
  simp_rw [length_rowSubPartition]
  refine ⟨fun hrc y ↦ ?_, fun hle ↦ isRowConvex_iff.mpr fun x₁ x₂ x y hx₁ hx₂ h1 h2 ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    cases hblocks : rowBlocks P y with
    | nil => rw [hblocks] at hgt; simp at hgt
    | cons b₁ rest =>
      cases rest with
      | nil => rw [hblocks] at hgt; simp at hgt
      | cons b₂ tail =>
        have hchain := isChain_rowBlocks P y; rw [hblocks] at hchain
        have hgap : b₁.1 + (b₁.2 : ℤ) + 1 ≤ b₂.1 := (List.isChain_cons_cons.mp hchain).1
        have hb₁ : 1 ≤ b₁.2 :=
          pos_snd_of_mem_intRuns (by rw [← rowBlocks_def, hblocks]; exact List.mem_cons_self)
        have hb₂ : 1 ≤ b₂.2 := pos_snd_of_mem_intRuns
          (by rw [← rowBlocks_def, hblocks]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hx₁ : (b₁.1, y) ∈ P := mem_rowFst.mp (mem_rowFst_iff_exists_rowBlocks.mpr
          ⟨b₁, by rw [hblocks]; exact List.mem_cons_self, le_rfl, by omega⟩)
        have hx₂ : (b₂.1, y) ∈ P := mem_rowFst.mp (mem_rowFst_iff_exists_rowBlocks.mpr
          ⟨b₂, by rw [hblocks]; exact List.mem_cons_of_mem _ List.mem_cons_self, le_rfl, by omega⟩)
        have hmid : (b₁.1 + (b₁.2 : ℤ), y) ∈ P :=
          isRowConvex_iff.mp hrc b₁.1 b₂.1 (b₁.1 + b₁.2) y hx₁ hx₂ (by omega) (by omega)
        obtain ⟨q, hq, hq1, hq2⟩ := mem_rowFst_iff_exists_rowBlocks.mp (mem_rowFst.mpr hmid)
        rw [hblocks] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · omega
          · have htr : IsTrans (ℤ × ℕ) (fun p r : ℤ × ℕ ↦ p.1 < r.1) := ⟨fun _ _ _ ↦ lt_trans⟩
            have hch2 : (b₂ :: tail).IsChain (fun p r : ℤ × ℕ ↦ p.1 < r.1) :=
              (List.isChain_cons_cons.mp hchain).2.imp_of_mem_imp fun p r hp _ _ ↦ by
                have := pos_snd_of_mem_intRuns
                  (by rw [← rowBlocks_def, hblocks]; exact List.mem_cons_of_mem _ hp)
                omega
            have hb₂q := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hch2)).1 q hq''
            omega
  · obtain ⟨b₁, hb₁, h1lo, _⟩ := mem_rowFst_iff_exists_rowBlocks.mp (mem_rowFst.mpr hx₁)
    obtain ⟨b₂, hb₂, _, h2hi⟩ := mem_rowFst_iff_exists_rowBlocks.mp (mem_rowFst.mpr hx₂)
    have hy := hle y
    cases hblocks : rowBlocks P y with
    | nil => rw [hblocks] at hb₁; simp at hb₁
    | cons b₀ rest =>
      cases rest with
      | nil =>
        rw [hblocks, List.mem_singleton] at hb₁ hb₂; rw [hb₁] at h1lo; rw [hb₂] at h2hi
        exact mem_rowFst.mp (mem_rowFst_iff_exists_rowBlocks.mpr
          ⟨b₀, by rw [hblocks]; exact List.mem_singleton_self _, by omega, by omega⟩)
      | cons _ _ => rw [hblocks] at hy; simp at hy

/-- Consecutive-row upward block-touching condition: for every pair of consecutive occupied rows
$y, y + 1 \in \pi_Y(P)$, every contiguous block in row $y + 1$ shares at least one column $x$ with
some contiguous block in row $y$. -/
@[nolint defsWithUnderscore]
def ConsecutiveRowBlocksTouch (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ y : ℤ, y ∈ projY P → y + 1 ∈ projY P →
    ∀ b₂ ∈ rowBlocks P (y + 1), ∃ b₁ ∈ rowBlocks P y,
      ∃ x : ℤ, b₁.1 ≤ x ∧ x < b₁.1 + (b₁.2 : ℤ) ∧ b₂.1 ≤ x ∧ x < b₂.1 + (b₂.2 : ℤ)
/-- Definitional expansion of `ConsecutiveRowBlocksTouch`. -/
lemma consecutiveRowBlocksTouch_def (P : Finset (ℤ × ℤ)) :
    ConsecutiveRowBlocksTouch P =
      (∀ y : ℤ, y ∈ projY P → y + 1 ∈ projY P →
        ∀ b₂ ∈ rowBlocks P (y + 1), ∃ b₁ ∈ rowBlocks P y,
          ∃ x : ℤ, b₁.1 ≤ x ∧ x < b₁.1 + (b₁.2 : ℤ) ∧ b₂.1 ≤ x ∧ x < b₂.1 + (b₂.2 : ℤ)) := by rfl
/-- Characterization of `ConsecutiveRowBlocksTouch` in terms of `rowBlocks`. -/
@[simp, grind =] lemma consecutiveRowBlocksTouch_iff {P : Finset (ℤ × ℤ)} :
    ConsecutiveRowBlocksTouch P ↔
      ∀ y : ℤ, y ∈ projY P → y + 1 ∈ projY P →
        ∀ b₂ ∈ rowBlocks P (y + 1), ∃ b₁ ∈ rowBlocks P y,
          ∃ x : ℤ, b₁.1 ≤ x ∧ x < b₁.1 + (b₁.2 : ℤ) ∧ b₂.1 ≤ x ∧ x < b₂.1 + (b₂.2 : ℤ) := by rfl

/-- Every row-convex polyomino satisfies `ConsecutiveRowBlocksTouch`. -/
theorem IsRowConvexPolyomino.consecutiveRowBlocksTouch {P : Finset (ℤ × ℤ)}
    (hP : IsRowConvexPolyomino P) : ConsecutiveRowBlocksTouch P := by
  rw [consecutiveRowBlocksTouch_iff]; intro y hy hy1 b₂ hb₂
  obtain ⟨x, hx0, hx1⟩ := exists_shared_col_succ hP.isPolyomino hy hy1 le_rfl le_rfl
  obtain ⟨b₁, hb₁, h1lo, h1hi⟩ := mem_rowFst_iff_exists_rowBlocks.mp (mem_rowFst.mpr hx0)
  obtain ⟨b₂', hb₂', h2lo, h2hi⟩ := mem_rowFst_iff_exists_rowBlocks.mp (mem_rowFst.mpr hx1)
  have hlen : (rowBlocks P (y + 1)).length ≤ 1 := by
    rw [← length_rowSubPartition]
    exact (isRowConvex_iff_length_rowSubPartition_le_one P).mp hP.isRowConvex (y + 1)
  have hb_eq : b₂' = b₂ := by
    cases hblocks : rowBlocks P (y + 1) with
    | nil => rw [hblocks] at hb₂; simp at hb₂
    | cons _ cs =>
      cases cs with
      | nil => rw [hblocks, List.mem_singleton] at hb₂ hb₂'; exact hb₂'.trans hb₂.symm
      | cons _ _ => rw [hblocks] at hlen; simp at hlen
  subst hb_eq; exact ⟨b₁, hb₁, x, h1lo, h1hi, h2lo, h2hi⟩

/-- Row $y = 1$ of the punctured $3 \times 3$ polyomino `holePolyomino8` has sub-partition $[1, 1]$
inside horizontal span $3$. -/
theorem rowSubPartition_holePolyomino8_one :
    rowSubPartition holePolyomino8 1 = [1, 1] ∧ rowSpan holePolyomino8 1 = 3 := by
  have hrow : rowFst holePolyomino8 1 = {0, 2} := by
    ext x; simp only [mem_rowFst, holePolyomino8_def, Finset.mem_erase, ne_eq, Prod.mk.injEq,
      and_true, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hsort : ({0, 2} : Finset ℤ).sort (· ≤ ·) = [0, 2] := by
    have hnd : ([0, 2] : List ℤ).Nodup := by decide
    have htf : ([0, 2] : List ℤ).toFinset = ({0, 2} : Finset ℤ) := by decide
    rw [← htf]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (by decide)
  refine ⟨by rw [rowSubPartition_def, rowBlocks_def, hrow, hsort]; decide, ?_⟩
  have hne : (rowFst holePolyomino8 1).Nonempty := by rw [hrow]; simp
  rw [rowSpan_of_nonempty hne]
  set m₁ := (rowFst holePolyomino8 1).min' hne; set m₂ := (rowFst holePolyomino8 1).max' hne
  have hm₁ : m₁ ∈ ({0, 2} : Finset ℤ) := hrow ▸ Finset.min'_mem _ hne
  have hm₂ : m₂ ∈ ({0, 2} : Finset ℤ) := hrow ▸ Finset.max'_mem _ hne
  have hle : m₁ ≤ 0 := Finset.min'_le _ 0 (by rw [hrow]; simp)
  have hge : 2 ≤ m₂ := Finset.le_max' _ 2 (by rw [hrow]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂; omega

/-- The 6-cell inverted-hook concave polyomino $\{(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1)\}$
whose downward-hanging cell $(2, 1)$ in row $y = 1$ does not touch row $y = 0$. -/
@[nolint defsWithUnderscore]
def hookHexomino6 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1)}

/-- `hookHexomino6` is a connected polyomino of area $6$ that is not row-convex. -/
theorem isPolyomino_and_not_isRowConvex_hookHexomino6 :
    IsPolyomino hookHexomino6 ∧ hookHexomino6.card = 6 ∧ ¬ IsRowConvex hookHexomino6 :=
  ⟨isPolyomino_of_flood (0, 2) 3 (by decide) (by decide), by decide,
   not_isRowConvex_of_gap 0 2 1 1 (by decide) (by decide) (by omega) (by omega) (by decide)⟩

/-- `hookHexomino6` refutes `ConsecutiveRowBlocksTouch` for general concave polyominoes: block
$(2, 1)$ in row $y = 1$ touches no block in row $y = 0$. -/
theorem not_consecutiveRowBlocksTouch_hookHexomino6 :
    ¬ ConsecutiveRowBlocksTouch hookHexomino6 := by
  rw [consecutiveRowBlocksTouch_iff]
  intro h
  have hy0 : (0 : ℤ) ∈ projY hookHexomino6 := mem_projY.mpr ⟨0, by decide⟩
  have hy1 : (0 + 1 : ℤ) ∈ projY hookHexomino6 := mem_projY.mpr ⟨0, by decide⟩
  have hrow1 : rowFst hookHexomino6 1 = {0, 2} := by
    ext x; simp [mem_rowFst, hookHexomino6]
  have hb₂ : ((2 : ℤ), 1) ∈ rowBlocks hookHexomino6 (0 + 1) := by
    have hsort : ({0, 2} : Finset ℤ).sort (· ≤ ·) = [0, 2] :=
      (List.toFinset_sort (· ≤ ·) (by decide : ([0, 2] : List ℤ).Nodup)).mpr (by decide)
    change ((2 : ℤ), 1) ∈ rowBlocks hookHexomino6 1
    rw [rowBlocks_def, hrow1, hsort]; decide
  obtain ⟨b₁, hb₁, x, h1lo, h1hi, h2lo, h2hi⟩ := h 0 hy0 hy1 (2, 1) hb₂
  have hx0 : (x, (0 : ℤ)) ∈ hookHexomino6 :=
    mem_rowFst.mp (mem_rowFst_iff_exists_rowBlocks.mpr ⟨b₁, hb₁, h1lo, h1hi⟩)
  have hx0' : x = 0 := by simpa [hookHexomino6] using hx0
  dsimp at h2lo h2hi; omega

end Papers.arxiv_2605_03203
