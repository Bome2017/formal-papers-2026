module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Data.Sym.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Rectangle Partitions and Restricted Partition Families

This module defines canonical integer-sided rectangles up to $90^\circ$ rotation (`CanonRect`),
rectangle partitions of an $m \times n$ rectangle both via continuous axis-aligned tilings of
$[0, m] \times [0, n] \subset \mathbb{R}^2$ (`IsRealRectPartition`) and via lattice tilings of
`Combinatorics.Grid.rectBoard m n` (`IsRectPartition`), their equivalence
(`isRealRectPartition_iff_isRectPartition`), the rectangle partition counting function
`rectPartitionCount` ($p(m, n)$), the unconstrained area multiset count `unconstrainedAreaCount`
($U_m(\ell)$), and the restricted partition families `familyA` ($\mathcal{A}(A, \ell)$), under
standard Lean axioms.

## Main declarations

* `CanonRect`, `CanonRect.area`, `CanonRect.ofRectTile`, `CanonRect.toRectTile`: canonical form
  $a \times b$ ($1 \le a \le b$) of integer-sided rectangles modulo transposition.
* `IsRealRectPartition`, `IsRectPartition`, `isRealRectPartition_iff_isRectPartition`: exact
  rectangle tilings of $[0, m] \times [0, n] \subset \mathbb{R}^2$ and equivalence with lattice
  tilings of `Combinatorics.Grid.rectBoard m n`.
* `rectPartitionCount`, `rectPartitionCount_one_eq`: the rectangle partition function $p(m, n)$
  and the identity $p(1, n) = p(n)$.
* `unconstrainedAreaCount`, `rectPartitionCount_le_unconstrainedAreaCount`: unconstrained multiset
  count $U_m(\ell)$ and the upper comparison $p(m, n) \le U_m(mn)$ for $m \le n$.
* `partBound`, `sigmaParam`, `nuParam`, `familyA`: threshold function $\mu(t)$ and restricted
  partition families $\mathcal{A}(A, \ell)$.

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`, Sections 2 and 4):
  - Section 2: `partBound` ($\mu(t)$), canonical form $a \times b$
    with $a \le b$ (`CanonRect`), and side bounds for $n \ge m$.
  - Definition 2.1: `IsRealRectPartition`, `IsRectPartition`,
    `isRealRectPartition_iff_isRectPartition`, `rectPartitionCount` ($p(m, n)$), and
    `rectPartitionCount_one_eq` ($p(1, n) = p(n)$).
  - Lemma 3.4: `sigmaParam` ($\sigma_\ell$), `nuParam` ($\nu_\ell$), and
    `familyA` ($\mathcal{A}(A, \ell)$).
  - Section 4: `unconstrainedAreaCount` ($U_m(\ell)$) and
    `rectPartitionCount_le_unconstrainedAreaCount` ($p(m, n) \le U_m(mn)$).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open Combinatorics.Grid

namespace Papers.arxiv_2608_22955

/-! ### Canonical Integer-Sided Rectangles -/

/-- Canonical form $a \times b$ ($1 \le a \le b$) of an integer-sided rectangle modulo
transposition $a \times b \sim b \times a$. -/
@[ext]
structure CanonRect where
  /-- Smaller side length of the canonical rectangle. -/
  width : ℕ
  /-- Larger side length of the canonical rectangle. -/
  height : ℕ
  /-- Positivity of the smaller side length. -/
  width_pos : 0 < width
  /-- Canonical ordering $a \le b$. -/
  width_le_height : width ≤ height
  deriving DecidableEq, Repr

namespace CanonRect

/-- Area $a \cdot b$ of a canonical rectangle. -/
def area (r : CanonRect) : ℕ :=
  r.width * r.height

/-- Definitional unfolding of `CanonRect.area`. -/
theorem area_def (r : CanonRect) : r.area = r.width * r.height := by
  rw [area]

/-- Positivity of the larger side length of a canonical rectangle. -/
theorem height_pos (r : CanonRect) : 0 < r.height :=
  lt_of_lt_of_le r.width_pos r.width_le_height

/-- Positivity of the area of a canonical rectangle. -/
theorem area_pos (r : CanonRect) : 0 < r.area :=
  Nat.mul_pos r.width_pos r.height_pos

/-- Every canonical rectangle has width at most its area. -/
theorem width_le_area (r : CanonRect) : r.width ≤ r.area :=
  Nat.le_mul_of_pos_right r.width r.height_pos

/-- Every canonical rectangle has height at most its area. -/
theorem height_le_area (r : CanonRect) : r.height ≤ r.area :=
  Nat.le_mul_of_pos_left r.height r.width_pos

/-- Converts an oriented lattice tile `RectTile` to its canonical rectangle by sorting its side
lengths. -/
def ofRectTile (t : RectTile) : CanonRect where
  width := min t.width t.height
  height := max t.width t.height
  width_pos := lt_min t.width_pos t.height_pos
  width_le_height := min_le_max

/-- Definitional unfolding of `CanonRect.ofRectTile`. -/
theorem ofRectTile_def (t : RectTile) :
    ofRectTile t = ⟨min t.width t.height, max t.width t.height,
      lt_min t.width_pos t.height_pos, min_le_max⟩ := by
  rw [ofRectTile]

@[simp, grind =]
theorem ofRectTile_width (t : RectTile) : (ofRectTile t).width = min t.width t.height := by
  rw [ofRectTile]

@[simp, grind =]
theorem ofRectTile_height (t : RectTile) : (ofRectTile t).height = max t.width t.height := by
  rw [ofRectTile]

/-- Converts a canonical rectangle `r` to the oriented tile `r.width × r.height`. -/
def toRectTile (r : CanonRect) : RectTile where
  width := r.width
  height := r.height
  width_pos := r.width_pos
  height_pos := r.height_pos

/-- Definitional unfolding of `CanonRect.toRectTile`. -/
theorem toRectTile_def (r : CanonRect) :
    r.toRectTile = ⟨r.width, r.height, r.width_pos, r.height_pos⟩ := by
  rw [toRectTile]

@[simp, grind =]
theorem toRectTile_width (r : CanonRect) : r.toRectTile.width = r.width := by
  rw [toRectTile]

@[simp, grind =]
theorem toRectTile_height (r : CanonRect) : r.toRectTile.height = r.height := by
  rw [toRectTile]

@[simp]
theorem ofRectTile_toRectTile (r : CanonRect) : ofRectTile r.toRectTile = r := by
  ext
  · exact min_eq_left r.width_le_height
  · exact max_eq_right r.width_le_height

@[simp]
theorem ofRectTile_swap (t : RectTile) : ofRectTile t.swap = ofRectTile t := by
  ext
  · exact min_comm t.height t.width
  · exact max_comm t.height t.width

@[simp]
theorem area_ofRectTile (t : RectTile) : (ofRectTile t).area = t.width * t.height := by
  simp only [area_def, ofRectTile_def]
  exact min_mul_max t.width t.height

/-- An oriented tile `t` has canonical form `r` if and only if `t` is either `r.toRectTile` or its
transpose `r.toRectTile.swap`. -/
theorem ofRectTile_eq_iff (t : RectTile) (r : CanonRect) :
    ofRectTile t = r ↔ t = r.toRectTile ∨ t = r.toRectTile.swap := by
  constructor
  · intro h
    have hw : min t.width t.height = r.width := congrArg CanonRect.width h
    have hh : max t.width t.height = r.height := congrArg CanonRect.height h
    rcases le_total t.width t.height with hle | hle
    · left
      ext
      · simpa [toRectTile_def, min_eq_left hle] using hw
      · simpa [toRectTile_def, max_eq_right hle] using hh
    · right
      ext
      · simpa [toRectTile_def, max_eq_left hle] using hh
      · simpa [toRectTile_def, min_eq_right hle] using hw
  · rintro (rfl | rfl) <;> simp

end CanonRect

/-! ### Rectangle Partitions (Geometric and Lattice Formulations) -/

/-- Exact lattice rectangle partition of `rectBoard m n` into a multiset `P` of canonical
integer-sided rectangles. -/
def IsRectPartition (m n : ℕ) (P : Multiset CanonRect) : Prop :=
  ∃ (k : ℕ) (tiles : Fin k → RectTile) (anchors : Fin k → ℤ × ℤ),
    Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) = P ∧
    (∀ i, (tiles i).cellsAt (anchors i) ⊆ rectBoard m n) ∧
    (∀ i j, i ≠ j → Disjoint ((tiles i).cellsAt (anchors i)) ((tiles j).cellsAt (anchors j))) ∧
    (rectBoard m n ⊆ Finset.univ.biUnion fun i ↦ (tiles i).cellsAt (anchors i))

/-- Definitional unfolding of `IsRectPartition`. -/
theorem isRectPartition_def (m n : ℕ) (P : Multiset CanonRect) :
    IsRectPartition m n P =
      ∃ (k : ℕ) (tiles : Fin k → RectTile) (anchors : Fin k → ℤ × ℤ),
        Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) = P ∧
        (∀ i, (tiles i).cellsAt (anchors i) ⊆ rectBoard m n) ∧
        (∀ i j, i ≠ j → Disjoint ((tiles i).cellsAt (anchors i)) ((tiles j).cellsAt (anchors j))) ∧
        (rectBoard m n ⊆ Finset.univ.biUnion fun i ↦ (tiles i).cellsAt (anchors i)) := by
  rw [IsRectPartition]

/-- Continuous geometric arrangement of integer-sided axis-aligned rectangles tiling
$[0, m] \times [0, n] \subset \mathbb{R}^2$ with pairwise disjoint interiors. -/
def IsRealRectPartition (m n : ℕ) (P : Multiset CanonRect) : Prop :=
  ∃ (k : ℕ) (tiles : Fin k → RectTile) (origins : Fin k → ℝ × ℝ),
    Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) = P ∧
    (∀ i,
      Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
        Set.Icc (origins i).2 ((origins i).2 + (tiles i).height) ⊆
      Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n) ∧
    (∀ i j, i ≠ j →
      Disjoint
        (Set.Ioo (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
          Set.Ioo (origins i).2 ((origins i).2 + (tiles i).height))
        (Set.Ioo (origins j).1 ((origins j).1 + (tiles j).width) ×ˢ
          Set.Ioo (origins j).2 ((origins j).2 + (tiles j).height))) ∧
    (Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n ⊆
      ⋃ i : Fin k,
        Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
          Set.Icc (origins i).2 ((origins i).2 + (tiles i).height))

/-- Definitional unfolding of `IsRealRectPartition`. -/
theorem isRealRectPartition_def (m n : ℕ) (P : Multiset CanonRect) :
    IsRealRectPartition m n P =
      ∃ (k : ℕ) (tiles : Fin k → RectTile) (origins : Fin k → ℝ × ℝ),
        Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) = P ∧
        (∀ i,
          Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
            Set.Icc (origins i).2 ((origins i).2 + (tiles i).height) ⊆
          Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n) ∧
        (∀ i j, i ≠ j →
          Disjoint
            (Set.Ioo (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
              Set.Ioo (origins i).2 ((origins i).2 + (tiles i).height))
            (Set.Ioo (origins j).1 ((origins j).1 + (tiles j).width) ×ˢ
              Set.Ioo (origins j).2 ((origins j).2 + (tiles j).height))) ∧
        (Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n ⊆
          ⋃ i : Fin k,
            Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
              Set.Icc (origins i).2 ((origins i).2 + (tiles i).height)) := by
  rw [IsRealRectPartition]

private lemma real_rect_coords_int {k : ℕ} (m n : ℕ) (tiles : Fin k → RectTile)
    (origins : Fin k → ℝ × ℝ)
    (hsub : ∀ i,
      Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
        Set.Icc (origins i).2 ((origins i).2 + (tiles i).height) ⊆
      Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint
        (Set.Ioo (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
          Set.Ioo (origins i).2 ((origins i).2 + (tiles i).height))
        (Set.Ioo (origins j).1 ((origins j).1 + (tiles j).width) ×ˢ
          Set.Ioo (origins j).2 ((origins j).2 + (tiles j).height)))
    (hcov : Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n ⊆
      ⋃ i : Fin k,
        Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
          Set.Icc (origins i).2 ((origins i).2 + (tiles i).height)) :
    ∀ i, (∃ x : ℤ, (origins i).1 = x) ∧ (∃ y : ℤ, (origins i).2 = y) := by
  classical
  have hx_int : ∀ i, ∃ x : ℤ, (origins i).1 = x := by
    by_contra! hnot
    let S : Finset ℝ := (Finset.univ.filter fun i ↦ ¬ ∃ x : ℤ, (origins i).1 = x).image
      fun i ↦ (origins i).1
    have hSne : S.Nonempty := by
      rcases hnot with ⟨i₀, hi₀⟩
      exact ⟨(origins i₀).1, Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by push Not; exact hi₀⟩, rfl⟩⟩
    let x₀ : ℝ := S.min' hSne
    obtain ⟨i₀, hi₀_flt, hx₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    have hi₀_not : ¬ ∃ x : ℤ, (origins i₀).1 = x := (Finset.mem_filter.mp hi₀_flt).2
    have hw0_ge1 : (1 : ℝ) ≤ (tiles i₀).width := by exact_mod_cast (tiles i₀).width_pos
    have hh0_ge1 : (1 : ℝ) ≤ (tiles i₀).height := by exact_mod_cast (tiles i₀).height_pos
    have hp0 : ((origins i₀).1, (origins i₀).2) ∈
        Set.Icc (origins i₀).1 ((origins i₀).1 + (tiles i₀).width) ×ˢ
          Set.Icc (origins i₀).2 ((origins i₀).2 + (tiles i₀).height) :=
      ⟨⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩,
       ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩⟩
    have hp2 : ((origins i₀).1, (origins i₀).2 + (tiles i₀).height) ∈
        Set.Icc (origins i₀).1 ((origins i₀).1 + (tiles i₀).width) ×ˢ
          Set.Icc (origins i₀).2 ((origins i₀).2 + (tiles i₀).height) :=
      ⟨⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩,
       ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), le_rfl⟩⟩
    have h0_le : 0 ≤ x₀ := by
      change 0 ≤ S.min' hSne
      rw [← hx₀_eq]
      exact (hsub i₀ hp0).1.1
    have hx₀_le_m : x₀ ≤ m := by
      change S.min' hSne ≤ m
      rw [← hx₀_eq]
      exact (hsub i₀ hp0).1.2
    have hy0_le : 0 ≤ (origins i₀).2 := (hsub i₀ hp0).2.1
    have hy0_hi : (origins i₀).2 + (tiles i₀).height ≤ n := (hsub i₀ hp2).2.2
    have hfl_lt : (⌊x₀⌋ : ℝ) < x₀ :=
      lt_of_le_of_ne (Int.floor_le x₀) fun heq ↦ hi₀_not ⟨⌊x₀⌋, hx₀_eq.trans heq.symm⟩
    have h_lt_ceil : x₀ < (⌊x₀⌋ : ℝ) + 1 := Int.lt_floor_add_one x₀
    have hfl_nonneg : (0 : ℝ) ≤ (⌊x₀⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0_le
    let badY : Finset ℝ :=
      (Finset.univ.image fun j : Fin k ↦ (origins j).2) ∪
        (Finset.univ.image fun j : Fin k ↦ (origins j).2 + (tiles j).height)
    have hIoo_inf : (Set.Ioo (origins i₀).2 ((origins i₀).2 + 1) \ (badY : Set ℝ)).Infinite :=
      (Set.Ioo_infinite (by linarith)).sdiff (Finset.finite_toSet badY)
    obtain ⟨y', hy'⟩ := hIoo_inf.nonempty
    have hy'_Ioo : (origins i₀).2 < y' ∧ y' < (origins i₀).2 + 1 := by
      simpa [Set.mem_Ioo] using hy'.1
    have hy'_not_bad : y' ∉ badY := fun h ↦ hy'.2 (Finset.mem_coe.mpr h)
    have hy'_mem : y' ∈ Set.Icc (0 : ℝ) n := ⟨by linarith, by linarith⟩
    let x_mid : ℝ := (x₀ + (⌊x₀⌋ : ℝ)) / 2
    have hx_mid_gt : (⌊x₀⌋ : ℝ) < x_mid := by dsimp [x_mid]; linarith
    have hx_mid_lt : x_mid < x₀ := by dsimp [x_mid]; linarith
    have hp_left : (x_mid, y') ∈ Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n :=
      ⟨⟨by linarith, by linarith⟩, hy'_mem⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hp_left)
    simp only [Set.mem_prod, Set.mem_Icc] at hj
    have hj_lt_x₀ : (origins j).1 < x₀ := lt_of_le_of_lt hj.1.1 hx_mid_lt
    have hj_int : ∃ x : ℤ, (origins j).1 = x := by
      by_contra hj_not_int
      have hj_mem_S : (origins j).1 ∈ S :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_not_int⟩, rfl⟩
      exact not_le_of_gt hj_lt_x₀ (Finset.min'_le S _ hj_mem_S)
    obtain ⟨x, hx⟩ := hj_int
    have hx_le_fl : x ≤ ⌊x₀⌋ := Int.le_floor.mpr (by rw [← hx]; exact hj_lt_x₀.le)
    have hfl_lt_end : (⌊x₀⌋ : ℝ) < (x : ℝ) + (tiles j).width := by
      rw [← hx]; exact lt_of_lt_of_le hx_mid_gt hj.1.2
    have hfl_lt_Z : ⌊x₀⌋ < x + (tiles j).width := by
      exact_mod_cast (show ((⌊x₀⌋ : ℤ) : ℝ) < ((x + (tiles j).width : ℤ) : ℝ) by
        push_cast; exact hfl_lt_end)
    have hfl1_le_Z : (⌊x₀⌋ : ℝ) + 1 ≤ (x : ℝ) + (tiles j).width := by
      exact_mod_cast (show (⌊x₀⌋ + 1 : ℤ) ≤ x + (tiles j).width by omega)
    have hne : i₀ ≠ j := fun h ↦ by subst h; exact hj_lt_x₀.ne hx₀_eq
    have hy_lo_lt : (origins j).2 < y' := lt_of_le_of_ne hj.2.1 fun heq ↦
      hy'_not_bad (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
    have hy_hi_lt : y' < (origins j).2 + (tiles j).height := lt_of_le_of_ne hj.2.2 fun heq ↦
      hy'_not_bad (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩))
    let x_right : ℝ := (x₀ + ((⌊x₀⌋ : ℝ) + 1)) / 2
    have hxr_gt : x₀ < x_right := by dsimp [x_right]; linarith
    have hxr_lt : x_right < (⌊x₀⌋ : ℝ) + 1 := by dsimp [x_right]; linarith
    have hpt_open : (x_right, y') ∈
        (Set.Ioo (origins i₀).1 ((origins i₀).1 + (tiles i₀).width) ×ˢ
          Set.Ioo (origins i₀).2 ((origins i₀).2 + (tiles i₀).height)) ∩
        (Set.Ioo (origins j).1 ((origins j).1 + (tiles j).width) ×ˢ
          Set.Ioo (origins j).2 ((origins j).2 + (tiles j).height)) :=
      ⟨⟨⟨by rw [hx₀_eq]; exact hxr_gt, by rw [hx₀_eq]; linarith⟩, ⟨hy'_Ioo.1, by linarith⟩⟩,
       ⟨⟨by rw [hx]; exact_mod_cast (by linarith [show (x : ℝ) ≤ ⌊x₀⌋ by exact_mod_cast hx_le_fl]),
         by rw [hx]; linarith⟩, ⟨hy_lo_lt, hy_hi_lt⟩⟩⟩
    exact Set.disjoint_left.mp (hdisj i₀ j hne) hpt_open.1 hpt_open.2
  have hy_int : ∀ i, ∃ y : ℤ, (origins i).2 = y := by
    by_contra! hnot
    let S : Finset ℝ := (Finset.univ.filter fun i ↦ ¬ ∃ y : ℤ, (origins i).2 = y).image
      fun i ↦ (origins i).2
    have hSne : S.Nonempty := by
      rcases hnot with ⟨i₀, hi₀⟩
      exact ⟨(origins i₀).2, Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by push Not; exact hi₀⟩, rfl⟩⟩
    let y₀ : ℝ := S.min' hSne
    obtain ⟨i₀, hi₀_flt, hy₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    have hi₀_not : ¬ ∃ y : ℤ, (origins i₀).2 = y := (Finset.mem_filter.mp hi₀_flt).2
    have hw0_ge1 : (1 : ℝ) ≤ (tiles i₀).width := by exact_mod_cast (tiles i₀).width_pos
    have hh0_ge1 : (1 : ℝ) ≤ (tiles i₀).height := by exact_mod_cast (tiles i₀).height_pos
    have hp0 : ((origins i₀).1, (origins i₀).2) ∈
        Set.Icc (origins i₀).1 ((origins i₀).1 + (tiles i₀).width) ×ˢ
          Set.Icc (origins i₀).2 ((origins i₀).2 + (tiles i₀).height) :=
      ⟨⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩,
       ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩⟩
    have hp2 : ((origins i₀).1 + (tiles i₀).width, (origins i₀).2) ∈
        Set.Icc (origins i₀).1 ((origins i₀).1 + (tiles i₀).width) ×ˢ
          Set.Icc (origins i₀).2 ((origins i₀).2 + (tiles i₀).height) :=
      ⟨⟨le_add_of_nonneg_right (Nat.cast_nonneg _), le_rfl⟩,
       ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩⟩
    have h0_le : 0 ≤ y₀ := by
      change 0 ≤ S.min' hSne
      rw [← hy₀_eq]
      exact (hsub i₀ hp0).2.1
    have hy₀_le_n : y₀ ≤ n := by
      change S.min' hSne ≤ n
      rw [← hy₀_eq]
      exact (hsub i₀ hp0).2.2
    have hx0_le : 0 ≤ (origins i₀).1 := (hsub i₀ hp0).1.1
    have hx0_hi : (origins i₀).1 + (tiles i₀).width ≤ m := (hsub i₀ hp2).1.2
    have hfl_lt : (⌊y₀⌋ : ℝ) < y₀ :=
      lt_of_le_of_ne (Int.floor_le y₀) fun heq ↦ hi₀_not ⟨⌊y₀⌋, hy₀_eq.trans heq.symm⟩
    have h_lt_ceil : y₀ < (⌊y₀⌋ : ℝ) + 1 := Int.lt_floor_add_one y₀
    have hfl_nonneg : (0 : ℝ) ≤ (⌊y₀⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0_le
    let badX : Finset ℝ :=
      (Finset.univ.image fun j : Fin k ↦ (origins j).1) ∪
        (Finset.univ.image fun j : Fin k ↦ (origins j).1 + (tiles j).width)
    have hIoo_inf : (Set.Ioo (origins i₀).1 ((origins i₀).1 + 1) \ (badX : Set ℝ)).Infinite :=
      (Set.Ioo_infinite (by linarith)).sdiff (Finset.finite_toSet badX)
    obtain ⟨x', hx'⟩ := hIoo_inf.nonempty
    have hx'_Ioo : (origins i₀).1 < x' ∧ x' < (origins i₀).1 + 1 := by
      simpa [Set.mem_Ioo] using hx'.1
    have hx'_not_bad : x' ∉ badX := fun h ↦ hx'.2 (Finset.mem_coe.mpr h)
    have hx'_mem : x' ∈ Set.Icc (0 : ℝ) m := ⟨by linarith, by linarith⟩
    let y_mid : ℝ := (y₀ + (⌊y₀⌋ : ℝ)) / 2
    have hy_mid_gt : (⌊y₀⌋ : ℝ) < y_mid := by dsimp [y_mid]; linarith
    have hy_mid_lt : y_mid < y₀ := by dsimp [y_mid]; linarith
    have hp_bot : (x', y_mid) ∈ Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n :=
      ⟨hx'_mem, ⟨by linarith, by linarith⟩⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hp_bot)
    simp only [Set.mem_prod, Set.mem_Icc] at hj
    have hj_lt_y₀ : (origins j).2 < y₀ := lt_of_le_of_lt hj.2.1 hy_mid_lt
    have hj_int : ∃ y : ℤ, (origins j).2 = y := by
      by_contra hj_not_int
      have hj_mem_S : (origins j).2 ∈ S :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_not_int⟩, rfl⟩
      exact not_le_of_gt hj_lt_y₀ (Finset.min'_le S _ hj_mem_S)
    obtain ⟨y, hy⟩ := hj_int
    have hy_le_fl : y ≤ ⌊y₀⌋ := Int.le_floor.mpr (by rw [← hy]; exact hj_lt_y₀.le)
    have hfl_lt_end : (⌊y₀⌋ : ℝ) < (y : ℝ) + (tiles j).height := by
      rw [← hy]; exact lt_of_lt_of_le hy_mid_gt hj.2.2
    have hfl_lt_Z : ⌊y₀⌋ < y + (tiles j).height := by
      exact_mod_cast (show ((⌊y₀⌋ : ℤ) : ℝ) < ((y + (tiles j).height : ℤ) : ℝ) by
        push_cast; exact hfl_lt_end)
    have hfl1_le_Z : (⌊y₀⌋ : ℝ) + 1 ≤ (y : ℝ) + (tiles j).height := by
      exact_mod_cast (show (⌊y₀⌋ + 1 : ℤ) ≤ y + (tiles j).height by omega)
    have hne : i₀ ≠ j := fun h ↦ by subst h; exact hj_lt_y₀.ne hy₀_eq
    have hx_lo_lt : (origins j).1 < x' := lt_of_le_of_ne hj.1.1 fun heq ↦
      hx'_not_bad (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
    have hx_hi_lt : x' < (origins j).1 + (tiles j).width := lt_of_le_of_ne hj.1.2 fun heq ↦
      hx'_not_bad (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩))
    let y_top : ℝ := (y₀ + ((⌊y₀⌋ : ℝ) + 1)) / 2
    have hyt_gt : y₀ < y_top := by dsimp [y_top]; linarith
    have hyt_lt : y_top < (⌊y₀⌋ : ℝ) + 1 := by dsimp [y_top]; linarith
    have hpt_open : (x', y_top) ∈
        (Set.Ioo (origins i₀).1 ((origins i₀).1 + (tiles i₀).width) ×ˢ
          Set.Ioo (origins i₀).2 ((origins i₀).2 + (tiles i₀).height)) ∩
        (Set.Ioo (origins j).1 ((origins j).1 + (tiles j).width) ×ˢ
          Set.Ioo (origins j).2 ((origins j).2 + (tiles j).height)) :=
      ⟨⟨⟨hx'_Ioo.1, by linarith⟩, ⟨by rw [hy₀_eq]; exact hyt_gt, by rw [hy₀_eq]; linarith⟩⟩,
       ⟨⟨hx_lo_lt, hx_hi_lt⟩,
        ⟨by rw [hy]; exact_mod_cast (by linarith [show (y : ℝ) ≤ ⌊y₀⌋ by exact_mod_cast hy_le_fl]),
         by rw [hy]; linarith⟩⟩⟩
    exact Set.disjoint_left.mp (hdisj i₀ j hne) hpt_open.1 hpt_open.2
  exact fun i ↦ ⟨hx_int i, hy_int i⟩

/-- Equivalence between continuous tilings of $[0, m] \times [0, n] \subset \mathbb{R}^2$ by
integer-sided rectangles (`IsRealRectPartition`) and discrete lattice tilings of `rectBoard m n`
(`IsRectPartition`) for positive integers `m` and `n`. -/
theorem isRealRectPartition_iff_isRectPartition {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : Multiset CanonRect) :
    IsRealRectPartition m n P ↔ IsRectPartition m n P := by
  constructor
  · rintro ⟨k, tiles, origins, hP, hsub, hdisj, hcov⟩
    have hint := real_rect_coords_int m n tiles origins hsub hdisj hcov
    choose ax hax using fun i ↦ (hint i).1
    choose ay hay using fun i ↦ (hint i).2
    refine ⟨k, tiles, fun i ↦ (ax i, ay i), hP, fun i ↦ ?_, fun i j hij ↦ ?_, fun p hp ↦ ?_⟩
    · intro p hp
      simp only [RectTile.mem_cellsAt, mem_rectBoard] at hp ⊢
      have hp1 : ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2) ∈
          Set.Icc (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
            Set.Icc (origins i).2 ((origins i).2 + (tiles i).height) := by
        rw [hax i, hay i]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have : (ax i : ℝ) ≤ p.1 := by exact_mod_cast hp.1
          linarith
        · have : (p.1 : ℝ) + 1 ≤ (ax i : ℝ) + (tiles i).width := by
            exact_mod_cast (show p.1 + 1 ≤ ax i + (tiles i).width by omega)
          linarith
        · have : (ay i : ℝ) ≤ p.2 := by exact_mod_cast hp.2.2.1
          linarith
        · have : (p.2 : ℝ) + 1 ≤ (ay i : ℝ) + (tiles i).height := by
            exact_mod_cast (show p.2 + 1 ≤ ay i + (tiles i).height by omega)
          linarith
      have hbox := hsub i hp1
      simp only [Set.mem_prod, Set.mem_Icc] at hbox
      have hp1_gt : (-1 : ℝ) < (p.1 : ℝ) := by linarith [hbox.1.1]
      have hp1_Z : (-1 : ℤ) < p.1 := by exact_mod_cast hp1_gt
      have hp2_gt : (-1 : ℝ) < (p.2 : ℝ) := by linarith [hbox.2.1]
      have hp2_Z : (-1 : ℤ) < p.2 := by exact_mod_cast hp2_gt
      have hp1_lt_m : p.1 < m := by
        exact_mod_cast (show (p.1 : ℝ) < (m : ℝ) by linarith [hbox.1.2])
      have hp2_lt_n : p.2 < n := by
        exact_mod_cast (show (p.2 : ℝ) < (n : ℝ) by linarith [hbox.2.2])
      exact ⟨by omega, hp1_lt_m, by omega, hp2_lt_n⟩
    · rw [Finset.disjoint_left]
      intro p hpi hpj
      simp only [RectTile.mem_cellsAt] at hpi hpj
      have hpt_i : ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2) ∈
          Set.Ioo (origins i).1 ((origins i).1 + (tiles i).width) ×ˢ
            Set.Ioo (origins i).2 ((origins i).2 + (tiles i).height) := by
        rw [hax i, hay i]
        have hpi1 : (ax i : ℝ) ≤ p.1 := by exact_mod_cast hpi.1
        have hpi2 : (p.1 : ℝ) + 1 ≤ (ax i : ℝ) + (tiles i).width := by
          exact_mod_cast (show p.1 + 1 ≤ ax i + (tiles i).width by omega)
        have hpi3 : (ay i : ℝ) ≤ p.2 := by exact_mod_cast hpi.2.2.1
        have hpi4 : (p.2 : ℝ) + 1 ≤ (ay i : ℝ) + (tiles i).height := by
          exact_mod_cast (show p.2 + 1 ≤ ay i + (tiles i).height by omega)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpt_j : ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2) ∈
          Set.Ioo (origins j).1 ((origins j).1 + (tiles j).width) ×ˢ
            Set.Ioo (origins j).2 ((origins j).2 + (tiles j).height) := by
        rw [hax j, hay j]
        have hpj1 : (ax j : ℝ) ≤ p.1 := by exact_mod_cast hpj.1
        have hpj2 : (p.1 : ℝ) + 1 ≤ (ax j : ℝ) + (tiles j).width := by
          exact_mod_cast (show p.1 + 1 ≤ ax j + (tiles j).width by omega)
        have hpj3 : (ay j : ℝ) ≤ p.2 := by exact_mod_cast hpj.2.2.1
        have hpj4 : (p.2 : ℝ) + 1 ≤ (ay j : ℝ) + (tiles j).height := by
          exact_mod_cast (show p.2 + 1 ≤ ay j + (tiles j).height by omega)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      exact Set.disjoint_left.mp (hdisj i j hij) hpt_i hpt_j
    · simp only [mem_rectBoard] at hp
      have hpt : ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2) ∈
          Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) n := by
        have hp01 : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
        have hp02 : (0 : ℝ) ≤ p.2 := by exact_mod_cast hp.2.2.1
        have hpm : (p.1 : ℝ) + 1 ≤ m := by exact_mod_cast (show p.1 + 1 ≤ m by omega)
        have hpn : (p.2 : ℝ) + 1 ≤ n := by exact_mod_cast (show p.2 + 1 ≤ n by omega)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hpt)
      simp only [Set.mem_prod, Set.mem_Icc, hax i, hay i] at hi
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RectTile.mem_cellsAt]
      refine ⟨i, ?_, ?_, ?_, ?_⟩
      · have : (ax i : ℝ) < (p.1 : ℝ) + 1 := by linarith [hi.1.1]
        have hlt : ax i < p.1 + 1 := by
          exact_mod_cast (show ((ax i : ℤ) : ℝ) < ((p.1 + 1 : ℤ) : ℝ) by push_cast; exact this)
        omega
      · have : (p.1 : ℝ) < (ax i : ℝ) + (tiles i).width := by linarith [hi.1.2]
        exact_mod_cast (show (p.1 : ℝ) < ((ax i + (tiles i).width : ℤ) : ℝ) by
          push_cast; exact this)
      · have : (ay i : ℝ) < (p.2 : ℝ) + 1 := by linarith [hi.2.1]
        have hlt : ay i < p.2 + 1 := by
          exact_mod_cast (show ((ay i : ℤ) : ℝ) < ((p.2 + 1 : ℤ) : ℝ) by push_cast; exact this)
        omega
      · have : (p.2 : ℝ) < (ay i : ℝ) + (tiles i).height := by linarith [hi.2.2]
        exact_mod_cast (show (p.2 : ℝ) < ((ay i + (tiles i).height : ℤ) : ℝ) by
          push_cast; exact this)
  · rintro ⟨k, tiles, anchors, hP, hsub, hdisj, hcov⟩
    refine ⟨k, tiles, fun i ↦ ((anchors i).1, (anchors i).2), hP, fun i ↦ ?_,
      fun i j hij ↦ ?_, fun q hq ↦ ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hw := (tiles i).width_pos
      have hh := (tiles i).height_pos
      have h0_mem : anchors i ∈ (tiles i).cellsAt (anchors i) :=
        RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
      have h0_bd := mem_rectBoard.mp (hsub i h0_mem)
      have h1_mem : ((anchors i).1 + (tiles i).width - 1,
          (anchors i).2 + (tiles i).height - 1) ∈ (tiles i).cellsAt (anchors i) :=
        RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩
      have h1_bd := mem_rectBoard.mp (hsub i h1_mem)
      simp only [Set.mem_Icc] at hx hy
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have : (0 : ℝ) ≤ (anchors i).1 := by exact_mod_cast h0_bd.1
        linarith [hx.1]
      · have : ((anchors i).1 + (tiles i).width : ℤ) ≤ m := by omega
        have : ((anchors i).1 : ℝ) + (tiles i).width ≤ m := by exact_mod_cast this
        linarith [hx.2]
      · have : (0 : ℝ) ≤ (anchors i).2 := by exact_mod_cast h0_bd.2.2.1
        linarith [hy.1]
      · have : ((anchors i).2 + (tiles i).height : ℤ) ≤ n := by omega
        have : ((anchors i).2 : ℝ) + (tiles i).height ≤ n := by exact_mod_cast this
        linarith [hy.2]
    · rw [Set.disjoint_left]
      rintro ⟨x, y⟩ hqi hqj
      simp only [Set.mem_prod, Set.mem_Ioo] at hqi hqj
      let px : ℤ := ⌊x⌋
      let py : ℤ := ⌊y⌋
      have hpx_le : (px : ℝ) ≤ x := Int.floor_le x
      have hx_lt : x < (px : ℝ) + 1 := Int.lt_floor_add_one x
      have hpy_le : (py : ℝ) ≤ y := Int.floor_le y
      have hy_lt : y < (py : ℝ) + 1 := Int.lt_floor_add_one y
      have hmem_i : (px, py) ∈ (tiles i).cellsAt (anchors i) := by
        rw [RectTile.mem_cellsAt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : ((anchors i).1 : ℝ) < (px : ℝ) + 1 := by linarith [hqi.1.1]
          have hlt : (anchors i).1 < px + 1 := by
            exact_mod_cast (show (((anchors i).1 : ℤ) : ℝ) < ((px + 1 : ℤ) : ℝ) by
              push_cast; exact this)
          omega
        · have : (px : ℝ) < (anchors i).1 + (tiles i).width := by linarith [hqi.1.2]
          exact_mod_cast (show (px : ℝ) < ((anchors i).1 + (tiles i).width : ℤ) by
            push_cast; exact this)
        · have : ((anchors i).2 : ℝ) < (py : ℝ) + 1 := by linarith [hqi.2.1]
          have hlt : (anchors i).2 < py + 1 := by
            exact_mod_cast (show (((anchors i).2 : ℤ) : ℝ) < ((py + 1 : ℤ) : ℝ) by
              push_cast; exact this)
          omega
        · have : (py : ℝ) < (anchors i).2 + (tiles i).height := by linarith [hqi.2.2]
          exact_mod_cast (show (py : ℝ) < ((anchors i).2 + (tiles i).height : ℤ) by
            push_cast; exact this)
      have hmem_j : (px, py) ∈ (tiles j).cellsAt (anchors j) := by
        rw [RectTile.mem_cellsAt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : ((anchors j).1 : ℝ) < (px : ℝ) + 1 := by linarith [hqj.1.1]
          have hlt : (anchors j).1 < px + 1 := by
            exact_mod_cast (show (((anchors j).1 : ℤ) : ℝ) < ((px + 1 : ℤ) : ℝ) by
              push_cast; exact this)
          omega
        · have : (px : ℝ) < (anchors j).1 + (tiles j).width := by linarith [hqj.1.2]
          exact_mod_cast (show (px : ℝ) < ((anchors j).1 + (tiles j).width : ℤ) by
            push_cast; exact this)
        · have : ((anchors j).2 : ℝ) < (py : ℝ) + 1 := by linarith [hqj.2.1]
          have hlt : (anchors j).2 < py + 1 := by
            exact_mod_cast (show (((anchors j).2 : ℤ) : ℝ) < ((py + 1 : ℤ) : ℝ) by
              push_cast; exact this)
          omega
        · have : (py : ℝ) < (anchors j).2 + (tiles j).height := by linarith [hqj.2.2]
          exact_mod_cast (show (py : ℝ) < ((anchors j).2 + (tiles j).height : ℤ) by
            push_cast; exact this)
      exact Finset.disjoint_left.mp (hdisj i j hij) hmem_i hmem_j
    · rcases q with ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_Icc] at hq
      let px : ℤ := min ⌊x⌋ ((m : ℤ) - 1)
      let py : ℤ := min ⌊y⌋ ((n : ℤ) - 1)
      have hp_bd : (px, py) ∈ rectBoard m n := by
        rw [mem_rectBoard]
        refine ⟨le_min (Int.floor_nonneg.mpr hq.1.1) (by omega),
          lt_of_le_of_lt (min_le_right _ _) (by omega),
          le_min (Int.floor_nonneg.mpr hq.2.1) (by omega),
          lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov hp_bd)
      rw [RectTile.mem_cellsAt] at hi
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc]
      refine ⟨i, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hpx_le_x : (px : ℝ) ≤ x :=
          (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le x)
        have : ((anchors i).1 : ℝ) ≤ (px : ℝ) := Int.cast_le.mpr hi.1
        linarith
      · have hpx_hi : x ≤ (px : ℝ) + 1 := by
          rcases le_total ⌊x⌋ ((m : ℤ) - 1) with hle | hle
          · have : px = ⌊x⌋ := min_eq_left hle
            rw [this]; exact (Int.lt_floor_add_one x).le
          · have : px = (m : ℤ) - 1 := min_eq_right hle
            rw [this]; push_cast; linarith [hq.1.2]
        have : ((px + 1 : ℤ) : ℝ) ≤ ((anchors i).1 + (tiles i).width : ℤ) :=
          Int.cast_le.mpr (by omega : px + 1 ≤ (anchors i).1 + (tiles i).width)
        push_cast at this; linarith
      · have hpy_le_y : (py : ℝ) ≤ y :=
          (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le y)
        have : ((anchors i).2 : ℝ) ≤ (py : ℝ) := Int.cast_le.mpr hi.2.2.1
        linarith
      · have hpy_hi : y ≤ (py : ℝ) + 1 := by
          rcases le_total ⌊y⌋ ((n : ℤ) - 1) with hle | hle
          · have : py = ⌊y⌋ := min_eq_left hle
            rw [this]; exact (Int.lt_floor_add_one y).le
          · have : py = (n : ℤ) - 1 := min_eq_right hle
            rw [this]; push_cast; linarith [hq.2.2]
        have : ((py + 1 : ℤ) : ℝ) ≤ ((anchors i).2 + (tiles i).height : ℤ) :=
          Int.cast_le.mpr (by omega : py + 1 ≤ (anchors i).2 + (tiles i).height)
        push_cast at this; linarith

/-! ### Area and Side-Length Properties of Rectangle Partitions -/

/-- Every rectangle partition `P` of an `m × n` rectangle has total block area `m * n`. -/
theorem sum_area_eq_of_isRectPartition {m n : ℕ} {P : Multiset CanonRect}
    (hP : IsRectPartition m n P) :
    (P.map CanonRect.area).sum = m * n := by
  rcases hP with ⟨k, tiles, anchors, rfl, hsub, hdisj, hcov⟩
  have hunion : (Finset.univ.biUnion fun i : Fin k ↦ (tiles i).cellsAt (anchors i)) =
      rectBoard m n :=
    Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun i _ ↦ hsub i) hcov
  have hcard : #(Finset.univ.biUnion fun i : Fin k ↦ (tiles i).cellsAt (anchors i)) =
      ∑ i : Fin k, #((tiles i).cellsAt (anchors i)) :=
    Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij
  rw [hunion, card_rectBoard] at hcard
  simp only [RectTile.card_cellsAt] at hcard
  rw [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn]
  simp only [Function.comp_def, CanonRect.area_ofRectTile]
  exact hcard.symm

/-- If `m ≤ n` and `P` is a rectangle partition of `m × n`, then every canonical rectangle
`r ∈ P` satisfies `r.width ≤ m` and `r.height ≤ n`. -/
theorem width_le_and_height_le_of_isRectPartition {m n : ℕ} (hmn : m ≤ n)
    {P : Multiset CanonRect} (hP : IsRectPartition m n P) {r : CanonRect} (hr : r ∈ P) :
    r.width ≤ m ∧ r.height ≤ n := by
  rcases hP with ⟨k, tiles, anchors, rfl, hsub, _, _⟩
  simp only [Multiset.mem_coe, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  have hw := (tiles i).width_pos
  have hh := (tiles i).height_pos
  have h0 : anchors i ∈ rectBoard m n :=
    hsub i (RectTile.mem_cellsAt.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩)
  have h1 : ((anchors i).1 + (tiles i).width - 1,
      (anchors i).2 + (tiles i).height - 1) ∈ rectBoard m n :=
    hsub i (RectTile.mem_cellsAt.mpr ⟨by omega, by omega, by omega, by omega⟩)
  rw [mem_rectBoard] at h0 h1
  have hw_le_m : (tiles i).width ≤ m := by omega
  have hh_le_n : (tiles i).height ≤ n := by omega
  simp only [CanonRect.ofRectTile_def]
  constructor
  · exact le_trans (min_le_left _ _) hw_le_m
  · exact max_le (hw_le_m.trans hmn) hh_le_n

private lemma multiset_card_le_sum_area (P : Multiset CanonRect) :
    P.card ≤ (P.map CanonRect.area).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons r P ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have hr := r.area_pos
    omega

/-- The set of rectangle partitions of an `m × n` rectangle is finite. -/
theorem finite_isRectPartition (m n : ℕ) :
    {P : Multiset CanonRect | IsRectPartition m n P}.Finite := by
  let R₀ : Finset CanonRect :=
    ((Finset.Icc 1 (m * n)) ×ˢ (Finset.Icc 1 (m * n))).biUnion fun p ↦
      if h : 0 < p.1 ∧ p.1 ≤ p.2 then {⟨p.1, p.2, h.1, h.2⟩} else ∅
  have hsub : {P : Multiset CanonRect | IsRectPartition m n P} ⊆
      ((Finset.range (m * n + 1)).sigma fun s ↦ R₀.sym s).image
        (fun p : Σ s : ℕ, Sym CanonRect s ↦ p.2.1) := by
    intro P hP
    have harea := sum_area_eq_of_isRectPartition hP
    have hlen : P.card ≤ m * n := (multiset_card_le_sum_area P).trans_eq harea
    have hmem_R₀ : ∀ r ∈ P, r ∈ R₀ := by
      intro r hr
      have hr_le : r.area ≤ m * n :=
        harea ▸ Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
      simp only [R₀, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc]
      refine ⟨(r.width, r.height),
        ⟨⟨r.width_pos, r.width_le_area.trans hr_le⟩,
         ⟨r.height_pos, r.height_le_area.trans hr_le⟩⟩, ?_⟩
      simp [r.width_pos, r.width_le_height]
    simp only [Finset.coe_image, Finset.coe_sigma, Finset.coe_range, Set.mem_image,
      Set.mem_sigma_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_sym_iff]
    exact ⟨⟨P.card, ⟨P, rfl⟩⟩, ⟨Nat.lt_succ_of_le hlen, hmem_R₀⟩, rfl⟩
  exact (Finset.finite_toSet _).subset hsub

/-- The rectangle partition function $p(m, n)$ counting partitions of an $m \times n$ rectangle
into integer-sided rectangular blocks. -/
noncomputable def rectPartitionCount (m n : ℕ) : ℕ :=
  {P : Multiset CanonRect | IsRectPartition m n P}.ncard

/-- Definitional unfolding of `rectPartitionCount`. -/
theorem rectPartitionCount_def (m n : ℕ) :
    rectPartitionCount m n = {P : Multiset CanonRect | IsRectPartition m n P}.ncard := by
  rw [rectPartitionCount]

/-- For positive integers `m, n`, `rectPartitionCount m n` also equals the cardinality of the set
of multisets admitting a continuous geometric tiling of $[0, m] \times [0, n] \subset \mathbb{R}^2$.
-/
theorem rectPartitionCount_eq_real_ncard {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    rectPartitionCount m n = {P : Multiset CanonRect | IsRealRectPartition m n P}.ncard := by
  rw [rectPartitionCount_def]
  congr 1
  ext P
  exact (isRealRectPartition_iff_isRectPartition hm hn P).symm

/-- For `m = 1` and every `n : ℕ`, $p(1, n) = p(n)$, the ordinary integer partition function. -/
theorem rectPartitionCount_one_eq (n : ℕ) :
    rectPartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEq : {P : Multiset CanonRect | IsRectPartition 1 0 P} = {0} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hP
        have harea := sum_area_eq_of_isRectPartition hP
        rw [Nat.mul_zero, Multiset.sum_eq_zero_iff] at harea
        by_contra hne
        obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
        exact r.area_pos.ne' (harea r.area (Multiset.mem_map.mpr ⟨r, hr, rfl⟩))
      · rintro rfl
        refine ⟨0, Fin.elim0, Fin.elim0, rfl, fun i ↦ i.elim0, fun i ↦ i.elim0, fun p hp ↦ ?_⟩
        simp at hp
    rw [rectPartitionCount_def, hEq, Set.ncard_singleton, Fintype.card_unique]
  · let mkUnitRect : ℕ → CanonRect := fun b ↦
      if hb : 0 < b then ⟨1, b, Nat.one_pos, hb⟩ else ⟨1, 1, Nat.one_pos, le_rfl⟩
    let toMultiset : Nat.Partition n → Multiset CanonRect := fun lam ↦
      lam.parts.map mkUnitRect
    have hinj : Function.Injective toMultiset := fun lam₁ lam₂ h ↦ by
      have hmap : lam₁.parts.map (CanonRect.height ∘ mkUnitRect) =
          lam₂.parts.map (CanonRect.height ∘ mkUnitRect) := by
        simpa only [toMultiset, Multiset.map_map] using congrArg (Multiset.map CanonRect.height) h
      have hid₁ : lam₁.parts.map (CanonRect.height ∘ mkUnitRect) = lam₁.parts := by
        calc lam₁.parts.map (CanonRect.height ∘ mkUnitRect)
            = lam₁.parts.map id := Multiset.map_congr rfl fun b hb ↦ by
              simp [mkUnitRect, lam₁.parts_pos hb]
          _ = lam₁.parts := Multiset.map_id _
      have hid₂ : lam₂.parts.map (CanonRect.height ∘ mkUnitRect) = lam₂.parts := by
        calc lam₂.parts.map (CanonRect.height ∘ mkUnitRect)
            = lam₂.parts.map id := Multiset.map_congr rfl fun b hb ↦ by
              simp [mkUnitRect, lam₂.parts_pos hb]
          _ = lam₂.parts := Multiset.map_id _
      rw [hid₁, hid₂] at hmap
      exact Nat.Partition.ext hmap
    have himage : Set.range toMultiset = {P : Multiset CanonRect | IsRectPartition 1 n P} := by
      ext P
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨lam, rfl⟩
        let l := lam.parts.toList
        have hl_perm : (l : Multiset ℕ) = lam.parts := Multiset.coe_toList lam.parts
        have hl_pos : ∀ i : Fin l.length, 0 < l[i] := fun i ↦ by
          have hmem : l[i] ∈ (l : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem i.2)
          rw [hl_perm] at hmem
          exact lam.parts_pos hmem
        have hl_sum : (∑ i : Fin l.length, l[i]) = n := by
          have hofFn : (List.ofFn fun i : Fin l.length ↦ l[i]) = l := List.ofFn_getElem
          have hlam := lam.parts_sum
          rw [← List.sum_ofFn, hofFn, ← Multiset.sum_coe, hl_perm]
          exact hlam
        let tiles : Fin l.length → RectTile := fun i ↦
          ⟨1, l[i], Nat.one_pos, hl_pos i⟩
        let off : Fin l.length → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), l[j]
        let anchors : Fin l.length → ℤ × ℤ := fun i ↦ (0, (off i : ℤ))
        refine ⟨l.length, tiles, anchors, ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun p hp ↦ ?_⟩
        · have h1 : (List.ofFn fun i : Fin l.length ↦ CanonRect.ofRectTile (tiles i)) =
              l.map mkUnitRect := by
            refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
            have hi_len : i < l.length := by simpa using hi₁
            have hpos := hl_pos ⟨i, hi_len⟩
            simp only [List.getElem_ofFn, List.getElem_map, CanonRect.ofRectTile_def]
            dsimp only [tiles, mkUnitRect]
            split_ifs with hneg
            · ext
              · exact min_eq_left (Nat.succ_le_of_lt hpos)
              · exact max_eq_right (Nat.succ_le_of_lt hpos)
            · exact absurd hpos hneg
          rw [h1, ← Multiset.map_coe, hl_perm]
        · intro p hp
          rw [RectTile.mem_cellsAt] at hp
          rw [mem_rectBoard]
          have hsum_le : off i + l[i] ≤ n := by
            have hsub_fin : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hnot : i ∉ Finset.univ.filter (· < i) := by simp
            calc off i + l[i]
                = l[i] + ∑ j ∈ Finset.univ.filter (· < i), l[j] := add_comm _ _
              _ = ∑ j ∈ insert i (Finset.univ.filter (· < i)), l[j] :=
                  (Finset.sum_insert hnot).symm
              _ ≤ ∑ j : Fin l.length, l[j] := Finset.sum_le_sum_of_subset hsub_fin
              _ = n := hl_sum
          have ha2_nn : (0 : ℤ) ≤ (anchors i).2 := by dsimp [anchors]; positivity
          have ha2_hi : (anchors i).2 + (tiles i).height ≤ n := by
            dsimp [anchors, tiles]; exact_mod_cast hsum_le
          have hw1 : (tiles i).width = 1 := rfl
          have ha1 : (anchors i).1 = 0 := rfl
          rw [ha1, hw1] at hp
          refine ⟨by omega, by omega, by omega, by omega⟩
        · rw [Finset.disjoint_left]
          intro p hpi hpj
          rw [RectTile.mem_cellsAt] at hpi hpj
          have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hij
          rcases hlt_or with hlt | hgt
          · have hle_sum : off i + l[i] ≤ off j := by
              have hsub_fin : insert i (Finset.univ.filter (· < i)) ⊆
                  Finset.univ.filter (· < j) := by
                intro r hr
                rcases Finset.mem_insert.mp hr with rfl | hr'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_trans (Finset.mem_filter.mp hr').2 hlt⟩
              have hnot : i ∉ Finset.univ.filter (· < i) := by simp
              calc off i + l[i]
                  = l[i] + ∑ r ∈ Finset.univ.filter (· < i), l[r] := add_comm _ _
                _ = ∑ r ∈ insert i (Finset.univ.filter (· < i)), l[r] :=
                    (Finset.sum_insert hnot).symm
                _ ≤ off j := Finset.sum_le_sum_of_subset hsub_fin
            have : (anchors i).2 + (tiles i).height ≤ (anchors j).2 := by
              dsimp [anchors, tiles]; exact_mod_cast hle_sum
            omega
          · have hle_sum : off j + l[j] ≤ off i := by
              have hsub_fin : insert j (Finset.univ.filter (· < j)) ⊆
                  Finset.univ.filter (· < i) := by
                intro r hr
                rcases Finset.mem_insert.mp hr with rfl | hr'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_trans (Finset.mem_filter.mp hr').2 hgt⟩
              have hnot : j ∉ Finset.univ.filter (· < j) := by simp
              calc off j + l[j]
                  = l[j] + ∑ r ∈ Finset.univ.filter (· < j), l[r] := add_comm _ _
                _ = ∑ r ∈ insert j (Finset.univ.filter (· < j)), l[r] :=
                    (Finset.sum_insert hnot).symm
                _ ≤ off i := Finset.sum_le_sum_of_subset hsub_fin
            have : (anchors j).2 + (tiles j).height ≤ (anchors i).2 := by
              dsimp [anchors, tiles]; exact_mod_cast hle_sum
            omega
        · rw [mem_rectBoard] at hp
          let y : ℕ := Int.toNat p.2
          have hy_eq : (y : ℤ) = p.2 := Int.toNat_of_nonneg hp.2.2.1
          have hlt_sum : y < ∑ i : Fin l.length, l[i] := by rw [hl_sum]; omega
          have hex : ∃ i : Fin l.length, off i ≤ y ∧ y < off i + l[i] := by
            by_contra! hall
            have hind : ∀ m ≤ l.length,
                (∑ j ∈ Finset.univ.filter (fun j : Fin l.length ↦ (j : ℕ) < m), l[j]) ≤ y := by
              intro m hm
              induction m with
              | zero => simp
              | succ m ih =>
                have hsplit : (Finset.univ.filter fun j : Fin l.length ↦ (j : ℕ) < m + 1) =
                    insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin l.length ↦ (j : ℕ) < m) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]; omega
                rw [hsplit, Finset.sum_insert (by simp)]
                have h1 := ih (by omega)
                have hfilt : Finset.univ.filter (· < (⟨m, hm⟩ : Fin l.length)) =
                    Finset.univ.filter (fun j : Fin l.length ↦ (j : ℕ) < m) := by
                  ext j; simp [Fin.lt_def]
                have h1' : off ⟨m, hm⟩ ≤ y := by dsimp [off]; rw [hfilt]; exact h1
                have h2 := hall ⟨m, hm⟩ h1'
                dsimp [off] at h2
                rw [hfilt] at h2
                rw [add_comm]
                exact h2
            have hall_sum := hind l.length le_rfl
            have hfilt_univ : (Finset.univ.filter fun j : Fin l.length ↦ (j : ℕ) < l.length) =
                Finset.univ := by ext j; simp
            rw [hfilt_univ] at hall_sum
            omega
          obtain ⟨i, hi1, hi2⟩ := hex
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RectTile.mem_cellsAt]
          have hi1_Z : (off i : ℤ) ≤ p.2 := by rw [← hy_eq]; exact_mod_cast hi1
          have hi2_Z : p.2 < (off i : ℤ) + (l[i] : ℤ) := by rw [← hy_eq]; exact_mod_cast hi2
          refine ⟨i, ?_, ?_, ?_, ?_⟩
          · dsimp [anchors]; omega
          · dsimp [anchors, tiles]; omega
          · dsimp [anchors]; exact hi1_Z
          · dsimp [anchors, tiles]; exact hi2_Z
      · intro hP
        have harea := sum_area_eq_of_isRectPartition hP
        rw [one_mul] at harea
        have hw1 : ∀ r ∈ P, r.width = 1 := fun r hr ↦ by
          have h := width_le_and_height_le_of_isRectPartition hn hP hr
          have := r.width_pos; omega
        let lam : Nat.Partition n :=
          { parts := P.map CanonRect.height
            parts_pos := fun ha ↦ by
              obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha; exact r.height_pos
            parts_sum := by
              calc (P.map CanonRect.height).sum
                  = (P.map CanonRect.area).sum := by
                    congr 1; refine Multiset.map_congr rfl fun r hr ↦ ?_
                    rw [CanonRect.area_def, hw1 r hr, one_mul]
                _ = n := harea }
        refine ⟨lam, ?_⟩
        dsimp [toMultiset, lam]
        rw [Multiset.map_map]
        calc P.map (mkUnitRect ∘ CanonRect.height)
            = P.map id := Multiset.map_congr rfl fun r hr ↦ by
              have hpos := r.height_pos
              dsimp only [Function.comp_def, mkUnitRect, id]
              split_ifs
              ext
              · exact (hw1 r hr).symm
              · rfl
          _ = P := Multiset.map_id P
    rw [rectPartitionCount_def, ← himage, Set.ncard_range_of_injective hinj,
      Nat.card_eq_fintype_card]

/-! ### Unconstrained Area Multiset Count and Upper Comparison -/

/-- Number $U_m(\ell)$ of multisets of canonical rectangles $a \times b$ ($1 \le a \le m$,
$a \le b$) of total area $\ell$. -/
noncomputable def unconstrainedAreaCount (m l : ℕ) : ℕ :=
  {P : Multiset CanonRect |
    (∀ r ∈ P, r.width ≤ m) ∧ (P.map CanonRect.area).sum = l}.ncard

/-- Definitional unfolding of `unconstrainedAreaCount`. -/
theorem unconstrainedAreaCount_def (m l : ℕ) :
    unconstrainedAreaCount m l =
      {P : Multiset CanonRect |
        (∀ r ∈ P, r.width ≤ m) ∧ (P.map CanonRect.area).sum = l}.ncard := by
  rw [unconstrainedAreaCount]

/-- Every multiset `P` with `(∀ r ∈ P, r.width ≤ m)` and `(P.map CanonRect.area).sum = l` belongs
to a finite ambient set of multisets, establishing finiteness for `unconstrainedAreaCount`. -/
theorem finite_unconstrainedAreaSet (m l : ℕ) :
    {P : Multiset CanonRect |
      (∀ r ∈ P, r.width ≤ m) ∧ (P.map CanonRect.area).sum = l}.Finite := by
  let R₀ : Finset CanonRect :=
    ((Finset.Icc 1 l) ×ˢ (Finset.Icc 1 l)).biUnion fun p ↦
      if h : 0 < p.1 ∧ p.1 ≤ p.2 then {⟨p.1, p.2, h.1, h.2⟩} else ∅
  have hsub : {P : Multiset CanonRect |
      (∀ r ∈ P, r.width ≤ m) ∧ (P.map CanonRect.area).sum = l} ⊆
      ((Finset.range (l + 1)).sigma fun s ↦ R₀.sym s).image
        (fun p : Σ s : ℕ, Sym CanonRect s ↦ p.2.1) := by
    rintro P ⟨_, harea⟩
    have hlen : P.card ≤ l := (multiset_card_le_sum_area P).trans_eq harea
    have hmem_R₀ : ∀ r ∈ P, r ∈ R₀ := by
      intro r hr
      have hr_le : r.area ≤ l :=
        harea ▸ Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
      simp only [R₀, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc]
      refine ⟨(r.width, r.height),
        ⟨⟨r.width_pos, r.width_le_area.trans hr_le⟩,
         ⟨r.height_pos, r.height_le_area.trans hr_le⟩⟩, ?_⟩
      simp [r.width_pos, r.width_le_height]
    simp only [Finset.coe_image, Finset.coe_sigma, Finset.coe_range, Set.mem_image,
      Set.mem_sigma_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_sym_iff]
    exact ⟨⟨P.card, ⟨P, rfl⟩⟩, ⟨Nat.lt_succ_of_le hlen, hmem_R₀⟩, rfl⟩
  exact (Finset.finite_toSet _).subset hsub

/-- For `m ≤ n`, every rectangle partition of `m × n` is counted by `unconstrainedAreaCount`,
yielding $p(m, n) \le U_m(mn)$. -/
theorem rectPartitionCount_le_unconstrainedAreaCount {m n : ℕ} (hmn : m ≤ n) :
    rectPartitionCount m n ≤ unconstrainedAreaCount m (m * n) := by
  rw [rectPartitionCount_def, unconstrainedAreaCount_def]
  refine Set.ncard_le_ncard (fun P hP ↦ ?_) (finite_unconstrainedAreaSet m (m * n))
  exact ⟨fun _ hr ↦ (width_le_and_height_le_of_isRectPartition hmn hP hr).1,
    sum_area_eq_of_isRectPartition hP⟩

/-! ### Threshold Function and Restricted Partition Families -/

/-- Upper part-size cutoff $\mu(t) := \lceil 2\sqrt{t}\log t \rceil$. -/
noncomputable def partBound (t : ℕ) : ℕ :=
  Nat.ceil (2 * Real.sqrt t * Real.log t)

/-- Definitional unfolding of `partBound`. -/
theorem partBound_def (t : ℕ) :
    partBound t = Nat.ceil (2 * Real.sqrt t * Real.log t) := by
  rw [partBound]

/-- Target size cutoff $\sigma_\ell := \lfloor \ell - (2K + 1)\sqrt{\ell}\log\ell \rfloor$. -/
noncomputable def sigmaParam (K l : ℕ) : ℕ :=
  Nat.floor ((l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l)

/-- Definitional unfolding of `sigmaParam`. -/
theorem sigmaParam_def (K l : ℕ) :
    sigmaParam K l = Nat.floor ((l : ℝ) - (2 * (K : ℝ) + 1) * Real.sqrt l * Real.log l) := by
  rw [sigmaParam]

/-- Part-size ceiling $\nu_\ell := \mu(\sigma_\ell)$. -/
noncomputable def nuParam (K l : ℕ) : ℕ :=
  partBound (sigmaParam K l)

/-- Definitional unfolding of `nuParam`. -/
theorem nuParam_def (K l : ℕ) :
    nuParam K l = partBound (sigmaParam K l) := by
  rw [nuParam]

/-- The finite set $\mathcal{A}(A, \ell)$ of all integer partitions $\lambda$ with
$|\lambda| \le \sigma_\ell$ and every part belonging to $\{A, A+1, \dots, \nu_\ell\}$
(parameterized explicitly by $K \ge 1$). -/
noncomputable def familyA (A K l : ℕ) : Finset (Σ t : ℕ, Nat.Partition t) :=
  (Finset.Iic (sigmaParam K l)).sigma fun t ↦
    Finset.univ.filter fun lam : Nat.Partition t ↦
      ∀ b ∈ lam.parts, A ≤ b ∧ b ≤ nuParam K l

/-- Definitional unfolding of `familyA`. -/
theorem familyA_def (A K l : ℕ) :
    familyA A K l =
      (Finset.Iic (sigmaParam K l)).sigma fun t ↦
        Finset.univ.filter fun lam : Nat.Partition t ↦
          ∀ b ∈ lam.parts, A ≤ b ∧ b ≤ nuParam K l := by
  rw [familyA]

/-- Membership characterization for `familyA`. -/
@[simp, grind =]
theorem mem_familyA_iff {A K l : ℕ} {x : Σ t : ℕ, Nat.Partition t} :
    x ∈ familyA A K l ↔
      x.1 ≤ sigmaParam K l ∧ ∀ b ∈ x.2.parts, A ≤ b ∧ b ≤ nuParam K l := by
  simp only [familyA_def, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ,
    true_and]

end Papers.arxiv_2608_22955
