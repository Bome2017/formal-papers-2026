module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_03203.Basic

/-!
# Hole-Free Polyominoes and the Monotone Lattice Walk Characterization

This module formalizes topological absence of internal holes (`IsHoleFree`) via complement grid
walks escaping the bounding rectangle, proves that every row-convex, column-convex, or convex
polyomino is hole-free, and establishes the equivalence (`isConvexPolyomino_iff_monotone_walk`)
between convex polyominoes and nonempty lattice configurations connected by $\ell_1$-geodesic
(monotone) walks from Section 3 of Vincenzo M. Scarrica, *A Partition-Based Generating Function for
Row-Convex Polyominoes* (`arXiv:2605.03203v1`, `main.tex`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03203.IsHoleFree`, `Papers.arxiv_2605_03203.IsRowConvex.isHoleFree`,
  `Papers.arxiv_2605_03203.IsRowConvexPolyomino.isHoleFree`,
  `Papers.arxiv_2605_03203.IsColConvexPolyomino.isHoleFree`,
  `Papers.arxiv_2605_03203.IsConvexPolyomino.isHoleFree`: absence of internal holes and its proof
  for row-convex, column-convex, and convex polyominoes.
- `Papers.arxiv_2605_03203.HasMonotoneWalk`,
  `Papers.arxiv_2605_03203.isConvexPolyomino_iff_monotone_walk`: equivalence between convex
  polyominoes and nonempty lattice sets whose cells are pairwise joined by monotone lattice walks.

## Source correspondence

- `main.tex`:
  - Section 3 (lines 159–173, convex polyominoes via monotone paths and polyominoes without holes):
    `IsHoleFree`, `IsRowConvexPolyomino.isHoleFree`, `HasMonotoneWalk`,
    `isConvexPolyomino_iff_monotone_walk`.

## Formalization Notes

None in the definitions and theorems of this module; prose remarks and figure examples from
Section 3 are analyzed in `Papers/arxiv_2605_03203/Examples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_03203

open Combinatorics.Grid

/-! ### Hole-Free Configurations and Row-Convex Implies Hole-Free -/

section HoleFree

private lemma mem_map_gridIso (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ))
    (c : ℤ × ℤ) : c ∈ P.map e.toEquiv.toEmbedding ↔ e.symm c ∈ P :=
  Finset.mem_map_equiv

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *hole-free* (has no
internal holes) if every complement cell $c \notin P$ admits a walk in `gridGraphZ2` strictly
avoiding $P$ to a cell $d$ strictly outside the axis-aligned bounding rectangle of $P$. -/
@[nolint defsWithUnderscore]
def IsHoleFree (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ c : ℤ × ℤ, c ∉ P →
    ∃ (d : ℤ × ℤ) (w : gridGraphZ2.Walk c d),
      (∀ v ∈ w.support, v ∉ P) ∧
        ((∀ p ∈ P, d.1 < p.1) ∨ (∀ p ∈ P, p.1 < d.1) ∨
          (∀ p ∈ P, d.2 < p.2) ∨ (∀ p ∈ P, p.2 < d.2))

lemma isHoleFree_def (P : Finset (ℤ × ℤ)) :
    IsHoleFree P =
      (∀ c : ℤ × ℤ, c ∉ P →
        ∃ (d : ℤ × ℤ) (w : gridGraphZ2.Walk c d),
          (∀ v ∈ w.support, v ∉ P) ∧
            ((∀ p ∈ P, d.1 < p.1) ∨ (∀ p ∈ P, p.1 < d.1) ∨
              (∀ p ∈ P, d.2 < p.2) ∨ (∀ p ∈ P, p.2 < d.2))) := by rfl

@[simp, grind =] lemma isHoleFree_iff {P : Finset (ℤ × ℤ)} :
    IsHoleFree P ↔
      ∀ c : ℤ × ℤ, c ∉ P →
        ∃ (d : ℤ × ℤ) (w : gridGraphZ2.Walk c d),
          (∀ v ∈ w.support, v ∉ P) ∧
            ((∀ p ∈ P, d.1 < p.1) ∨ (∀ p ∈ P, p.1 < d.1) ∨
              (∀ p ∈ P, d.2 < p.2) ∨ (∀ p ∈ P, p.2 < d.2)) := by rfl

private def walkLeft (y : ℤ) : ∀ (k : ℕ) (x : ℤ), gridGraphZ2.Walk (x, y) (x - k, y)
  | 0, _ => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1, x =>
    (SimpleGraph.Walk.cons (gridGraphZ2_adj_sub_one_fst x y) (walkLeft y k (x - 1))).copy
      rfl (Prod.ext (by push_cast; omega) rfl)

private lemma mem_support_walkLeft {y : ℤ} :
    ∀ {k : ℕ} {x : ℤ} {v : ℤ × ℤ}, v ∈ (walkLeft y k x).support → v.1 ≤ x ∧ v.2 = y
  | 0, x, v, hv => by
    simp only [walkLeft, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hv
    subst hv; exact ⟨le_rfl, rfl⟩
  | k + 1, x, v, hv => by
    simp only [walkLeft, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨le_rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_support_walkLeft hv'
      exact ⟨by omega, h2⟩

private def walkRight (y : ℤ) : ∀ (k : ℕ) (x : ℤ), gridGraphZ2.Walk (x, y) (x + k, y)
  | 0, _ => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1, x =>
    (SimpleGraph.Walk.cons (gridGraphZ2_adj_add_one_fst x y) (walkRight y k (x + 1))).copy
      rfl (Prod.ext (by push_cast; omega) rfl)

private lemma mem_support_walkRight {y : ℤ} :
    ∀ {k : ℕ} {x : ℤ} {v : ℤ × ℤ}, v ∈ (walkRight y k x).support → x ≤ v.1 ∧ v.2 = y
  | 0, x, v, hv => by
    simp only [walkRight, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hv
    subst hv; exact ⟨le_rfl, rfl⟩
  | k + 1, x, v, hv => by
    simp only [walkRight, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨le_rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_support_walkRight hv'
      exact ⟨by omega, h2⟩

/-- Every row-convex finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is
hole-free: any cell outside $P$ can escape horizontally either to the left or to the right of the
bounding box of $P$ without meeting $P$. -/
theorem IsRowConvex.isHoleFree {P : Finset (ℤ × ℤ)} (hP : IsRowConvex P) : IsHoleFree P := by
  rw [isHoleFree_iff]
  intro ⟨x₀, y₀⟩ hc
  by_cases hne : P.Nonempty
  · have hX : (projX P).Nonempty := hne.image Prod.fst
    let xmin := (projX P).min' hX
    let xmax := (projX P).max' hX
    by_cases hL : ∃ x₁ : ℤ, x₁ ≤ x₀ ∧ (x₁, y₀) ∈ P
    · obtain ⟨x₁, hx₁, hx₁P⟩ := hL
      have hR : ∀ x : ℤ, x₀ ≤ x → (x, y₀) ∉ P := fun x hx hxP ↦
        hc (isRowConvex_iff.mp hP x₁ x x₀ y₀ hx₁P hxP hx₁ hx)
      let k := (xmax + 1 - x₀).toNat
      refine ⟨(x₀ + k, y₀), walkRight y₀ k x₀, ?_, Or.inr (Or.inl fun p hp ↦ ?_)⟩
      · intro v hv
        obtain ⟨hv1, hv2⟩ := mem_support_walkRight hv
        rw [← Prod.eta v, hv2]
        exact hR v.1 hv1
      · have hpX : p.1 ≤ xmax := Finset.le_max' (projX P) p.1 (Finset.mem_image_of_mem Prod.fst hp)
        dsimp only; omega
    · push Not at hL
      let k := (x₀ - (xmin - 1)).toNat
      refine ⟨(x₀ - k, y₀), walkLeft y₀ k x₀, ?_, Or.inl fun p hp ↦ ?_⟩
      · intro v hv
        obtain ⟨hv1, hv2⟩ := mem_support_walkLeft hv
        rw [← Prod.eta v, hv2]
        exact hL v.1 hv1
      · have hpX : xmin ≤ p.1 := Finset.min'_le (projX P) p.1 (Finset.mem_image_of_mem Prod.fst hp)
        dsimp only; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨(x₀, y₀), .nil, by simp, Or.inl (by simp)⟩

/-- Every row-convex polyomino is hole-free (has no internal holes). -/
theorem IsRowConvexPolyomino.isHoleFree {P : Finset (ℤ × ℤ)} (hP : IsRowConvexPolyomino P) :
    IsHoleFree P :=
  hP.isRowConvex.isHoleFree

/-- Counterclockwise $90^\circ$ rotation preserves `IsHoleFree`. -/
theorem isHoleFree_map_rotate90_iff (P : Finset (ℤ × ℤ)) :
    IsHoleFree (P.map gridRotate90Iso.toEquiv.toEmbedding) ↔ IsHoleFree P := by
  simp only [isHoleFree_iff]
  constructor
  · intro h c hc
    have hc' : gridRotate90Iso c ∉ P.map gridRotate90Iso.toEquiv.toEmbedding := by
      rw [mem_map_gridIso, gridRotate90Iso.symm_apply_apply]; exact hc
    obtain ⟨d, w, hw, hout⟩ := h (gridRotate90Iso c) hc'
    refine ⟨gridRotate90Iso.symm d,
      (w.map gridRotate90Iso.symm.toHom).copy (gridRotate90Iso.symm_apply_apply c) rfl, ?_, ?_⟩
    · intro v hv
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have hu' := hw u hu
      rwa [mem_map_gridIso] at hu'
    · have hout' :
          (∀ p ∈ P, d.1 < (gridRotate90Iso p).1) ∨ (∀ p ∈ P, (gridRotate90Iso p).1 < d.1) ∨
          (∀ p ∈ P, d.2 < (gridRotate90Iso p).2) ∨ (∀ p ∈ P, (gridRotate90Iso p).2 < d.2) := by
        rcases hout with h1 | h2 | h3 | h4
        · exact Or.inl fun p hp ↦ h1 _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
        · exact Or.inr (Or.inl fun p hp ↦ h2 _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl fun p hp ↦ h3 _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr fun p hp ↦ h4 _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩)))
      simp only [gridRotate90Iso_apply, gridRotate90Iso_symm_apply] at hout' ⊢
      rcases hout' with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inr (Or.inr fun p hp ↦ by have := h1 p hp; omega))
      · exact Or.inr (Or.inr (Or.inl fun p hp ↦ by have := h2 p hp; omega))
      · exact Or.inl fun p hp ↦ h3 p hp
      · exact Or.inr (Or.inl fun p hp ↦ h4 p hp)
  · intro h c hc
    have hc' : gridRotate90Iso.symm c ∉ P := by rwa [mem_map_gridIso] at hc
    obtain ⟨d, w, hw, hout⟩ := h (gridRotate90Iso.symm c) hc'
    refine ⟨gridRotate90Iso d,
      (w.map gridRotate90Iso.toHom).copy (gridRotate90Iso.apply_symm_apply c) rfl, ?_, ?_⟩
    · intro v hv
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [mem_map_gridIso]
      change gridRotate90Iso.symm (gridRotate90Iso u) ∉ P
      rw [gridRotate90Iso.symm_apply_apply]
      exact hw u hu
    · have hmem : ∀ q ∈ P.map gridRotate90Iso.toEquiv.toEmbedding,
          ∃ p ∈ P, gridRotate90Iso p = q := fun q hq ↦ by
        rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      rcases hout with h1 | h2 | h3 | h4
      · refine Or.inr (Or.inr (Or.inl fun q hq ↦ ?_))
        obtain ⟨p, hp, rfl⟩ := hmem q hq; exact h1 p hp
      · refine Or.inr (Or.inr (Or.inr fun q hq ↦ ?_))
        obtain ⟨p, hp, rfl⟩ := hmem q hq; exact h2 p hp
      · refine Or.inr (Or.inl fun q hq ↦ ?_)
        obtain ⟨p, hp, rfl⟩ := hmem q hq
        simp only [gridRotate90Iso_apply]; have := h3 p hp; omega
      · refine Or.inl fun q hq ↦ ?_
        obtain ⟨p, hp, rfl⟩ := hmem q hq
        simp only [gridRotate90Iso_apply]; have := h4 p hp; omega

/-- Every column-convex finite lattice configuration is hole-free. -/
theorem IsColConvex.isHoleFree {P : Finset (ℤ × ℤ)} (hP : IsColConvex P) : IsHoleFree P :=
  (isHoleFree_map_rotate90_iff P).mp ((isRowConvex_map_rotate90_iff P).mpr hP).isHoleFree

/-- Every column-convex polyomino is hole-free. -/
theorem IsColConvexPolyomino.isHoleFree {P : Finset (ℤ × ℤ)} (hP : IsColConvexPolyomino P) :
    IsHoleFree P :=
  hP.isColConvex.isHoleFree

/-- Every convex polyomino is hole-free. -/
theorem IsConvexPolyomino.isHoleFree {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    IsHoleFree P :=
  hP.isRowConvex.isHoleFree

end HoleFree

/-! ### Monotone Lattice Walk Characterization of Convex Polyominoes -/

section MonotoneWalk

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ satisfies
`HasMonotoneWalk P` if every pair of cells $u, v \in P$ is joined in `polyominoGraph P` by a
monotone ($\ell_1$-geodesic) walk of length $|u_1 - v_1| + |u_2 - v_2|$. -/
@[nolint defsWithUnderscore]
def HasMonotoneWalk (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ u v : P, ∃ w : (polyominoGraph P).Walk u v,
    w.length = (u.1.1 - v.1.1).natAbs + (u.1.2 - v.1.2).natAbs

lemma hasMonotoneWalk_def (P : Finset (ℤ × ℤ)) :
    HasMonotoneWalk P =
      (∀ u v : P, ∃ w : (polyominoGraph P).Walk u v,
        w.length = (u.1.1 - v.1.1).natAbs + (u.1.2 - v.1.2).natAbs) := by rfl

@[simp, grind =] lemma hasMonotoneWalk_iff {P : Finset (ℤ × ℤ)} :
    HasMonotoneWalk P ↔
      ∀ u v : P, ∃ w : (polyominoGraph P).Walk u v,
        w.length = (u.1.1 - v.1.1).natAbs + (u.1.2 - v.1.2).natAbs := by rfl

private lemma hasMonotoneWalk_map_iff (e : gridGraphZ2 ≃g gridGraphZ2)
    (he : ∀ u v : ℤ × ℤ,
      ((e u).1 - (e v).1).natAbs + ((e u).2 - (e v).2).natAbs =
        (u.1 - v.1).natAbs + (u.2 - v.2).natAbs)
    (P : Finset (ℤ × ℤ)) :
    HasMonotoneWalk (P.map e.toEquiv.toEmbedding) ↔ HasMonotoneWalk P := by
  simp only [hasMonotoneWalk_iff]
  let iso := polyominoGraphMapIso e P
  constructor
  · intro h u v
    obtain ⟨w, hw⟩ := h (iso u) (iso v)
    refine ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v), ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hw]
    exact he u.1 v.1
  · intro h u v
    obtain ⟨w, hw⟩ := h (iso.symm u) (iso.symm v)
    refine ⟨(w.map iso.toHom).copy (iso.apply_symm_apply u) (iso.apply_symm_apply v), ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hw]
    have h1 := he (e.symm u.1) (e.symm v.1)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm

private lemma mem_of_same_row_geodesic {P : Finset (ℤ × ℤ)} :
    ∀ (k : ℕ) {x₁ x₂ x y : ℤ} {u v : P} (w : (polyominoGraph P).Walk u v),
      u.1 = (x₁, y) → v.1 = (x₂, y) → x₂ - x₁ = k → x₁ ≤ x → x ≤ x₂ →
      w.length = k → (x, y) ∈ P
  | 0, x₁, x₂, x, y, u, _, _, hu, _, hdiff, hx₁, hx₂, _ => by
    have hx : x = x₁ := by omega
    subst hx; rw [← hu]; exact u.2
  | k + 1, x₁, x₂, x, y, u, v, w, hu, hv, hdiff, hx₁, hx₂, hlen => by
    rcases eq_or_lt_of_le hx₁ with rfl | hlt
    · rw [← hu]; exact u.2
    · cases w with
      | nil => simp at hlen
      | @cons _ m _ hadj w' =>
        let incl : polyominoGraph P →g gridGraphZ2 := ⟨Subtype.val, fun h ↦ h⟩
        have hrem := natAbs_sub_le_walk_length (w'.map incl)
        rw [SimpleGraph.Walk.length_map] at hrem
        change (m.1.1 - v.1.1).natAbs + (m.1.2 - v.1.2).natAbs ≤ w'.length at hrem
        have hadj' : (u.1.1 - m.1.1).natAbs + (u.1.2 - m.1.2).natAbs = 1 := hadj
        rw [SimpleGraph.Walk.length_cons] at hlen
        have hm_eq : m.1 = (x₁ + 1, y) := by
          rw [hu] at hadj'
          rw [hv] at hrem
          exact Prod.ext (by omega) (by omega)
        exact mem_of_same_row_geodesic k w' hm_eq hv (by omega) (by omega) hx₂ (by omega)

private def horizMonotoneWalk {P : Finset (ℤ × ℤ)} (hrc : IsRowConvex P) (y : ℤ) :
    ∀ (k : ℕ) (a : ℤ) (ha : (a, y) ∈ P) (hb : (a + k, y) ∈ P),
      {w : (polyominoGraph P).Walk ⟨(a, y), ha⟩ ⟨(a + k, y), hb⟩ // w.length = k}
  | 0, a, ha, hb =>
    ⟨SimpleGraph.Walk.nil.copy rfl (Subtype.ext (by simp)), by simp⟩
  | k + 1, a, ha, hb => by
    have hm : (a + 1, y) ∈ P :=
      isRowConvex_iff.mp hrc a (a + ↑(k + 1)) (a + 1) y ha hb (by omega) (by omega)
    have hb' : (a + 1 + k, y) ∈ P := by
      have heq : a + 1 + (k : ℤ) = a + ↑(k + 1) := by push_cast; ring
      rwa [heq]
    let tail := horizMonotoneWalk hrc y k (a + 1) hm hb'
    have hadj : (polyominoGraph P).Adj ⟨(a, y), ha⟩ ⟨(a + 1, y), hm⟩ :=
      gridGraphZ2_adj_add_one_fst a y
    exact ⟨(SimpleGraph.Walk.cons hadj tail.1).copy rfl
        (Subtype.ext (Prod.ext (by push_cast; ring) rfl)),
      by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, tail.2]⟩

private lemma exists_quadrant_entry {P : Finset (ℤ × ℤ)} {x₀ y₀ : ℤ} :
    ∀ {u v : P} (_ : (polyominoGraph P).Walk u v),
      ¬ (x₀ ≤ u.1.1 ∧ y₀ + 1 ≤ u.1.2) → (x₀ ≤ v.1.1 ∧ y₀ + 1 ≤ v.1.2) →
      (∃ y' : ℤ, y₀ + 1 ≤ y' ∧ (x₀, y') ∈ P) ∨
        (∃ x' : ℤ, x₀ ≤ x' ∧ (x', y₀) ∈ P ∧ (x', y₀ + 1) ∈ P)
  | _, _, .nil, hu, hv => False.elim (hu hv)
  | u, _, .cons hadj w, hu, hv => by
    rename_i m
    by_cases hm : x₀ ≤ m.1.1 ∧ y₀ + 1 ≤ m.1.2
    · have hadj' : gridGraphZ2.Adj u.1 m.1 := hadj
      rw [gridGraphZ2_adj_iff] at hadj'
      rcases hadj' with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · have hy_eq : u.1.2 = y₀ ∧ m.1.2 = y₀ + 1 := by omega
        have hu' : (m.1.1, y₀) ∈ P := by
          have heq : (m.1.1, y₀) = u.1 := Prod.ext hx.symm hy_eq.1.symm
          rw [heq]; exact u.2
        have hm' : (m.1.1, y₀ + 1) ∈ P := by
          have heq : (m.1.1, y₀ + 1) = m.1 := Prod.ext rfl hy_eq.2.symm
          rw [heq]; exact m.2
        exact Or.inr ⟨m.1.1, hm.1, hu', hm'⟩
      · have hx_eq : m.1.1 = x₀ := by omega
        have hm' : (x₀, m.1.2) ∈ P := by
          have heq : (x₀, m.1.2) = m.1 := Prod.ext hx_eq.symm rfl
          rw [heq]; exact m.2
        exact Or.inl ⟨m.1.2, hm.2, hm'⟩
    · exact exists_quadrant_entry w hm hv

private lemma exists_mid_shared_col_le {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P)
    {x₁ y₁ x₂ y₂ : ℤ} (hu : (x₁, y₁) ∈ P) (hv : (x₂, y₂) ∈ P)
    (hx : x₁ ≤ x₂) (hy : y₁ + 1 ≤ y₂) :
    ∃ xm : ℤ, x₁ ≤ xm ∧ xm ≤ x₂ ∧ (xm, y₁) ∈ P ∧ (xm, y₁ + 1) ∈ P := by
  obtain ⟨w⟩ := hP.isPolyomino.connected ⟨(x₁, y₁), hu⟩ ⟨(x₂, y₂), hv⟩
  have hnot : ¬ (x₁ ≤ (⟨(x₁, y₁), hu⟩ : P).1.1 ∧ y₁ + 1 ≤ (⟨(x₁, y₁), hu⟩ : P).1.2) := by
    dsimp; omega
  have hin : x₁ ≤ (⟨(x₂, y₂), hv⟩ : P).1.1 ∧ y₁ + 1 ≤ (⟨(x₂, y₂), hv⟩ : P).1.2 := ⟨hx, hy⟩
  rcases exists_quadrant_entry (x₀ := x₁) (y₀ := y₁) w hnot hin with
    ⟨y', hy', hx₁y'⟩ | ⟨x', hx', hx'0, hx'1⟩
  · exact ⟨x₁, le_rfl, hx, hu,
      isColConvex_iff.mp hP.isColConvex x₁ y₁ y' (y₁ + 1) hu hx₁y' (by omega) hy'⟩
  · by_cases hx'2 : x' ≤ x₂
    · exact ⟨x', hx', hx'2, hx'0, hx'1⟩
    · have hx₂0 : (x₂, y₁) ∈ P :=
        isRowConvex_iff.mp hP.isRowConvex x₁ x' x₂ y₁ hu hx'0 hx (by omega)
      exact ⟨x₂, hx, le_rfl, hx₂0,
        isColConvex_iff.mp hP.isColConvex x₂ y₁ y₂ (y₁ + 1) hx₂0 hv (by omega) hy⟩

private lemma exists_mid_shared_col {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P)
    {x₁ y₁ x₂ y₂ : ℤ} (hu : (x₁, y₁) ∈ P) (hv : (x₂, y₂) ∈ P) (hy : y₁ + 1 ≤ y₂) :
    ∃ xm : ℤ, min x₁ x₂ ≤ xm ∧ xm ≤ max x₁ x₂ ∧ (xm, y₁) ∈ P ∧ (xm, y₁ + 1) ∈ P := by
  by_cases hle : x₁ ≤ x₂
  · obtain ⟨xm, h1, h2, h3, h4⟩ := exists_mid_shared_col_le hP hu hv hle hy
    exact ⟨xm, by omega, by omega, h3, h4⟩
  · let Q := P.map gridReflectXIso.toEquiv.toEmbedding
    have hQ : IsConvexPolyomino Q := isConvexPolyomino_iff.mpr
      ⟨(isPolyomino_map_iff _ P).mpr hP.isPolyomino,
       (isRowConvex_map_reflectX_iff P).mpr hP.isRowConvex,
       (isColConvex_map_reflectX_iff P).mpr hP.isColConvex⟩
    have huQ : (-x₁, y₁) ∈ Q := Finset.mem_map.mpr ⟨(x₁, y₁), hu, rfl⟩
    have hvQ : (-x₂, y₂) ∈ Q := Finset.mem_map.mpr ⟨(x₂, y₂), hv, rfl⟩
    obtain ⟨xm, h1, h2, h3, h4⟩ := exists_mid_shared_col_le hQ huQ hvQ (by omega) hy
    rw [mem_map_gridIso, gridReflectXIso_symm_apply] at h3 h4
    exact ⟨-xm, by omega, by omega, h3, h4⟩

private lemma exists_monotone_walk_row {P : Finset (ℤ × ℤ)} (hrc : IsRowConvex P)
    {x₁ x₂ y : ℤ} (hu : (x₁, y) ∈ P) (hv : (x₂, y) ∈ P) :
    ∃ w : (polyominoGraph P).Walk ⟨(x₁, y), hu⟩ ⟨(x₂, y), hv⟩, w.length = (x₁ - x₂).natAbs := by
  by_cases hle : x₁ ≤ x₂
  · let k := (x₂ - x₁).toNat
    have hk : x₁ + k = x₂ := by omega
    have hv' : (x₁ + k, y) ∈ P := hk.symm ▸ hv
    obtain ⟨w, hw⟩ := horizMonotoneWalk hrc y k x₁ hu hv'
    have hend_eq : (⟨(x₁ + k, y), hv'⟩ : P) = ⟨(x₂, y), hv⟩ := Subtype.ext (Prod.ext hk rfl)
    exact ⟨w.copy rfl hend_eq, by rw [SimpleGraph.Walk.length_copy, hw]; omega⟩
  · let k := (x₁ - x₂).toNat
    have hk : x₂ + k = x₁ := by omega
    have hu' : (x₂ + k, y) ∈ P := hk.symm ▸ hu
    obtain ⟨w, hw⟩ := horizMonotoneWalk hrc y k x₂ hv hu'
    have hend_eq : (⟨(x₂ + k, y), hu'⟩ : P) = ⟨(x₁, y), hu⟩ := Subtype.ext (Prod.ext hk rfl)
    exact ⟨(w.copy rfl hend_eq).reverse,
      by rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hw]; omega⟩

private lemma exists_monotone_walk_up {P : Finset (ℤ × ℤ)} (hP : IsConvexPolyomino P) :
    ∀ (d : ℕ) {x₁ y₁ x₂ : ℤ} (hu : (x₁, y₁) ∈ P) (hv : (x₂, y₁ + d) ∈ P),
      ∃ w : (polyominoGraph P).Walk ⟨(x₁, y₁), hu⟩ ⟨(x₂, y₁ + d), hv⟩,
        w.length = (x₁ - x₂).natAbs + d
  | 0, x₁, y₁, x₂, hu, hv => by
    have hv' : (x₂, y₁) ∈ P := by simpa using hv
    obtain ⟨w, hw⟩ := exists_monotone_walk_row hP.isRowConvex hu hv'
    have hend_eq : (⟨(x₂, y₁), hv'⟩ : P) = ⟨(x₂, y₁ + ↑(0 : ℕ)), hv⟩ := Subtype.ext (by simp)
    exact ⟨w.copy rfl hend_eq, by simp [hw]⟩
  | d + 1, x₁, y₁, x₂, hu, hv => by
    obtain ⟨xm, hmin, hmax, hxm0, hxm1⟩ :=
      exists_mid_shared_col hP hu hv (by omega : y₁ + 1 ≤ y₁ + ↑(d + 1))
    obtain ⟨w₁, hw₁⟩ := exists_monotone_walk_row hP.isRowConvex hu hxm0
    have hadj : (polyominoGraph P).Adj ⟨(xm, y₁), hxm0⟩ ⟨(xm, y₁ + 1), hxm1⟩ := by
      rw [polyominoGraph_adj]
      have h := (gridGraphZ2_adj_sub_one_snd xm (y₁ + 1)).symm
      rwa [add_sub_cancel_right] at h
    have hv' : (x₂, y₁ + 1 + d) ∈ P := by
      have heq : y₁ + 1 + (d : ℤ) = y₁ + ↑(d + 1) := by push_cast; ring
      rwa [heq]
    obtain ⟨w₂, hw₂⟩ := exists_monotone_walk_up hP d hxm1 hv'
    have hend_eq : (⟨(x₂, y₁ + 1 + d), hv'⟩ : P) = ⟨(x₂, y₁ + ↑(d + 1)), hv⟩ :=
      Subtype.ext (Prod.ext rfl (by push_cast; ring))
    refine ⟨(w₁.append (SimpleGraph.Walk.cons hadj w₂)).copy rfl hend_eq, ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_cons, hw₁, hw₂]
    omega

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a convex polyomino
if and only if it is nonempty and every pair of cells in $P$ is joined in $P$ by a monotone lattice
walk of minimal $\ell_1$ length. -/
theorem isConvexPolyomino_iff_monotone_walk (P : Finset (ℤ × ℤ)) :
    IsConvexPolyomino P ↔ P.Nonempty ∧ HasMonotoneWalk P := by
  constructor
  · intro hP
    refine ⟨hP.isPolyomino.nonempty, hasMonotoneWalk_iff.mpr fun ⟨⟨x₁, y₁⟩, hu⟩ ⟨⟨x₂, y₂⟩, hv⟩ ↦ ?_⟩
    by_cases hle : y₁ ≤ y₂
    · let d := (y₂ - y₁).toNat
      have hd : y₁ + d = y₂ := by omega
      have hv' : (x₂, y₁ + d) ∈ P := by rw [hd]; exact hv
      obtain ⟨w, hw⟩ := exists_monotone_walk_up hP d hu hv'
      have hend_eq : (⟨(x₂, y₁ + d), hv'⟩ : P) = ⟨(x₂, y₂), hv⟩ :=
        Subtype.ext (Prod.ext rfl hd)
      exact ⟨w.copy rfl hend_eq, by rw [SimpleGraph.Walk.length_copy, hw]; dsimp; omega⟩
    · let d := (y₁ - y₂).toNat
      have hd : y₂ + d = y₁ := by omega
      have hu' : (x₁, y₂ + d) ∈ P := by rw [hd]; exact hu
      obtain ⟨w, hw⟩ := exists_monotone_walk_up hP d hv hu'
      have hend_eq : (⟨(x₁, y₂ + d), hu'⟩ : P) = ⟨(x₁, y₁), hu⟩ :=
        Subtype.ext (Prod.ext rfl hd)
      exact ⟨(w.copy rfl hend_eq).reverse,
        by rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hw]; dsimp; omega⟩
  · rintro ⟨hne, hmono⟩
    have hrc_of_mono : ∀ Q : Finset (ℤ × ℤ), HasMonotoneWalk Q → IsRowConvex Q := by
      intro Q hQ
      rw [isRowConvex_iff]
      intro x₁ x₂ x y h₁ h₂ hx₁ hx₂
      obtain ⟨w, hw⟩ := hasMonotoneWalk_iff.mp hQ ⟨(x₁, y), h₁⟩ ⟨(x₂, y), h₂⟩
      let k := (x₂ - x₁).toNat
      exact mem_of_same_row_geodesic k w rfl rfl (by omega) hx₁ hx₂ (by dsimp at hw; omega)
    have hrc : IsRowConvex P := hrc_of_mono P hmono
    have hrot_mono : HasMonotoneWalk (P.map gridRotate90Iso.toEquiv.toEmbedding) := by
      refine (hasMonotoneWalk_map_iff gridRotate90Iso ?_ P).mpr hmono
      intro u v
      simp only [gridRotate90Iso_apply]
      omega
    have hcc : IsColConvex P :=
      (isRowConvex_map_rotate90_iff P).mp (hrc_of_mono _ hrot_mono)
    have hconn : (polyominoGraph P).Connected := by
      obtain ⟨p₀, hp₀⟩ := hne
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨⟨p₀, hp₀⟩, fun u ↦ let ⟨w, _⟩ := hasMonotoneWalk_iff.mp hmono ⟨p₀, hp₀⟩ u; ⟨w⟩⟩
    exact isConvexPolyomino_iff.mpr ⟨⟨hne, hconn⟩, hrc, hcc⟩

end MonotoneWalk

end Papers.arxiv_2605_03203
