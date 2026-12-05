module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Kang-Yu Wang, Yi-ning Wang,
   "Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions",
   arXiv:2606.19696, https://arxiv.org/abs/2606.19696. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19696.Defs

import PaperLib.Combinatorics.Young.BetaSet
import PaperLib.Combinatorics.Young.RowLens

/-!
# Shifted Durfee Rectangles and the One-Color Frobenius Partition Identity

This module formalizes the Durfee-rectangle decomposition and the one-color generalized Frobenius
partition identity (Lemma 3.1) from Section 3.1 of *Two-colored generalized Frobenius partitions
and minimal-excludant sums over bipartitions* (`arXiv:2606.19696`):

- The shifted Durfee-rectangle decomposition of any Young diagram `μ` with prescribed row-minus-
  column difference `r - s = y` (`shiftedDurfee`, `durfeeRectHeight`, `durfeeRectWidth`,
  `durfeeRectRightArm`, `durfeeRectBottomLeg`, `ofDurfeeRectDecomp`).
- The staircase-removal bijection `finsetCardEquivBoundedYD` between `r`-element subsets of `ℕ`
  and Young diagrams with at most `r` rows, together with its weight identity
  `sum_eq_card_ofBetaSet_add_choose_two`.
- The one-color bijection `oneColorFrobeniusEquivPartition` and identity `cpsi_one_eq_pInt`:
  `cψ_{1, 1/2 + y}(N) = p(N - y(y+1)/2)` for all `y : ℤ` and `N : ℕ`.

## Main declarations
- `shiftedDurfee`, `durfeeRectHeight`, `durfeeRectWidth`, `durfeeRectRightArm`,
  `durfeeRectBottomLeg`, `ofDurfeeRectDecomp`
- `addRowStaircase`, `finsetCardEquivBoundedYD`, `sum_eq_card_ofBetaSet_add_choose_two`
- `oneColorFrobeniusEquivPartition`, `cpsi_one_eq_pInt`

## Source correspondence
Compiled source: `cpsi2_mex2_paper_revised_v14.tex`
(`arXiv:2606.19696`).
- `\label{lemma.durfee}`: `oneColorFrobeniusEquivPartition`, `cpsi_one_eq_pInt`.

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_19696

/-! ### Shifted Durfee rectangle decomposition of Young diagrams -/

/-- The shifted Durfee parameter `t` for shift `y : ℤ` on a Young diagram `μ`: the largest `t`
such that the `(y.toNat + t) × ((-y).toNat + t)` rectangle fits inside `μ`. -/
def shiftedDurfee (y : ℤ) (μ : YoungDiagram) : ℕ :=
  ((Finset.range μ.card).filter fun k ↦ (y.toNat + k, (-y).toNat + k) ∈ μ).card

/-- Definitional expansion of `shiftedDurfee`. -/
theorem shiftedDurfee_def (y : ℤ) (μ : YoungDiagram) :
    shiftedDurfee y μ =
      ((Finset.range μ.card).filter fun k ↦ (y.toNat + k, (-y).toNat + k) ∈ μ).card := by rfl

private theorem lt_card_of_shiftedDiag_mem {y : ℤ} {μ : YoungDiagram} {k : ℕ}
    (hk : (y.toNat + k, (-y).toNat + k) ∈ μ) : k < μ.card := by
  have hsub : (Finset.range (k + 1)).image (fun i ↦ (y.toNat + i, (-y).toNat + i)) ⊆ μ.cells := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_left hik _, Nat.add_le_add_left hik _⟩) hk
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
    have := congrArg Prod.fst h; dsimp at this; omega), Finset.card_range] at hcard
  exact Nat.lt_of_succ_le hcard

private theorem filter_shiftedDiag_eq_range (y : ℤ) (μ : YoungDiagram) :
    (Finset.range μ.card).filter (fun k ↦ (y.toNat + k, (-y).toNat + k) ∈ μ) =
      Finset.range (shiftedDurfee y μ) := by
  set S := (Finset.range μ.card).filter (fun k ↦ (y.toNat + k, (-y).toNat + k) ∈ μ)
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt hab (Finset.mem_range.mp hb1)), ?_⟩
    exact μ.isLowerSet
      (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_left hab _, Nat.add_le_add_left hab _⟩) hb2
  have hsub : S ⊆ Finset.range S.card := by
    intro a ha
    rw [Finset.mem_range]
    have hra : Finset.range (a + 1) ⊆ S := fun b hb ↦
      hdown b a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) ha
    have hle := Finset.card_le_card hra
    rw [Finset.card_range] at hle
    exact Nat.lt_of_succ_le hle
  rw [shiftedDurfee_def]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

/-- Characterization of `k < shiftedDurfee y μ`. -/
theorem lt_shiftedDurfee_iff {y : ℤ} {μ : YoungDiagram} {k : ℕ} :
    k < shiftedDurfee y μ ↔ (y.toNat + k, (-y).toNat + k) ∈ μ := by
  rw [← Finset.mem_range, ← filter_shiftedDiag_eq_range, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_card_of_shiftedDiag_mem h, h⟩⟩

/-- Height `r = y.toNat + shiftedDurfee y μ` of the Durfee rectangle with `r - s = y`. -/
def durfeeRectHeight (y : ℤ) (μ : YoungDiagram) : ℕ :=
  y.toNat + shiftedDurfee y μ

/-- Definitional expansion of `durfeeRectHeight`. -/
theorem durfeeRectHeight_def (y : ℤ) (μ : YoungDiagram) :
    durfeeRectHeight y μ = y.toNat + shiftedDurfee y μ := by rfl

/-- Width `s = (-y).toNat + shiftedDurfee y μ` of the Durfee rectangle with `r - s = y`. -/
def durfeeRectWidth (y : ℤ) (μ : YoungDiagram) : ℕ :=
  (-y).toNat + shiftedDurfee y μ

/-- Definitional expansion of `durfeeRectWidth`. -/
theorem durfeeRectWidth_def (y : ℤ) (μ : YoungDiagram) :
    durfeeRectWidth y μ = (-y).toNat + shiftedDurfee y μ := by rfl

/-- The Durfee rectangle dimensions satisfy `r - s = y`. -/
theorem durfeeRectHeight_sub_width (y : ℤ) (μ : YoungDiagram) :
    (durfeeRectHeight y μ : ℤ) - (durfeeRectWidth y μ : ℤ) = y := by
  rw [durfeeRectHeight_def, durfeeRectWidth_def]
  omega

/-- The cell `(r, s)` just outside the Durfee rectangle does not lie in `μ`. -/
theorem durfeeRect_corner_notMem (y : ℤ) (μ : YoungDiagram) :
    (durfeeRectHeight y μ, durfeeRectWidth y μ) ∉ μ := by
  rw [durfeeRectHeight_def, durfeeRectWidth_def, ← lt_shiftedDurfee_iff]
  exact lt_irrefl _

/-- Every cell `(i, j)` inside the `r × s` Durfee rectangle belongs to `μ`. -/
theorem mem_of_lt_durfeeRect {y : ℤ} {μ : YoungDiagram} {i j : ℕ}
    (hi : i < durfeeRectHeight y μ) (hj : j < durfeeRectWidth y μ) : (i, j) ∈ μ := by
  rw [durfeeRectHeight_def] at hi
  rw [durfeeRectWidth_def] at hj
  have ht : 0 < shiftedDurfee y μ := by omega
  have hmem : (y.toNat + (shiftedDurfee y μ - 1), (-y).toNat + (shiftedDurfee y μ - 1)) ∈ μ :=
    lt_shiftedDurfee_iff.mp (Nat.sub_lt ht Nat.one_pos)
  exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hmem

/-- The Young diagram attached to the right of the `r × s` Durfee rectangle (`r - s = y`). -/
def durfeeRectRightArm (y : ℤ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (durfeeRectHeight y μ) ×ˢ Finset.range μ.card).filter
    fun c ↦ (c.1, durfeeRectWidth y μ + c.2) ∈ μ
  isLowerSet := by
    intro a b hab ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha11, ha12⟩ := Finset.mem_product.mp ha1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩
    · exact lt_of_le_of_lt hab.1 (Finset.mem_range.mp ha11)
    · exact lt_of_le_of_lt hab.2 (Finset.mem_range.mp ha12)
    · exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨hab.1, Nat.add_le_add_left hab.2 _⟩) ha2

/-- Membership in `durfeeRectRightArm y μ`. -/
theorem mem_durfeeRectRightArm {y : ℤ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ durfeeRectRightArm y μ ↔ (c.1, durfeeRectWidth y μ + c.2) ∈ μ := by
  change c ∈ (Finset.range (durfeeRectHeight y μ) ×ˢ Finset.range μ.card).filter _ ↔ _
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hc ↦ ⟨⟨?_, ?_⟩, hc⟩⟩
  · by_contra hge
    exact durfeeRect_corner_notMem y μ
      (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_of_not_lt hge, Nat.le_add_right _ _⟩) hc)
  · have hsub : (Finset.range (c.2 + 1)).image (fun j ↦ (c.1, durfeeRectWidth y μ + j)) ⊆
        μ.cells := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact μ.isLowerSet (Prod.mk_le_mk.mpr
        ⟨le_rfl, Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _⟩) hc
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have := congrArg Prod.snd h; dsimp at this; omega), Finset.card_range] at hle
    exact Nat.lt_of_succ_le hle

/-- The right arm has at most `durfeeRectHeight y μ` rows. -/
theorem colLen_zero_durfeeRectRightArm_le (y : ℤ) (μ : YoungDiagram) :
    (durfeeRectRightArm y μ).colLen 0 ≤ durfeeRectHeight y μ := by
  by_contra hgt
  have hmem : (durfeeRectHeight y μ, 0) ∈ durfeeRectRightArm y μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
  rw [mem_durfeeRectRightArm, add_zero] at hmem
  exact durfeeRect_corner_notMem y μ hmem

/-- The Young diagram attached below the `r × s` Durfee rectangle (`r - s = y`), with row `j`
recording the number of boxes below column `j` of the rectangle. -/
def durfeeRectBottomLeg (y : ℤ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (durfeeRectWidth y μ) ×ˢ Finset.range μ.card).filter
    fun c ↦ (durfeeRectHeight y μ + c.2, c.1) ∈ μ
  isLowerSet := by
    intro a b hab ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha11, ha12⟩ := Finset.mem_product.mp ha1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩
    · exact lt_of_le_of_lt hab.1 (Finset.mem_range.mp ha11)
    · exact lt_of_le_of_lt hab.2 (Finset.mem_range.mp ha12)
    · exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_left hab.2 _, hab.1⟩) ha2

/-- Membership in `durfeeRectBottomLeg y μ`. -/
theorem mem_durfeeRectBottomLeg {y : ℤ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ durfeeRectBottomLeg y μ ↔ (durfeeRectHeight y μ + c.2, c.1) ∈ μ := by
  change c ∈ (Finset.range (durfeeRectWidth y μ) ×ˢ Finset.range μ.card).filter _ ↔ _
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hc ↦ ⟨⟨?_, ?_⟩, hc⟩⟩
  · by_contra hge
    exact durfeeRect_corner_notMem y μ
      (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_add_right _ _, Nat.le_of_not_lt hge⟩) hc)
  · have hsub : (Finset.range (c.2 + 1)).image (fun i ↦ (durfeeRectHeight y μ + i, c.1)) ⊆
        μ.cells := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact μ.isLowerSet (Prod.mk_le_mk.mpr
        ⟨Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _, le_rfl⟩) hc
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have := congrArg Prod.fst h; dsimp at this; omega), Finset.card_range] at hle
    exact Nat.lt_of_succ_le hle

/-- The bottom leg has at most `durfeeRectWidth y μ` rows. -/
theorem colLen_zero_durfeeRectBottomLeg_le (y : ℤ) (μ : YoungDiagram) :
    (durfeeRectBottomLeg y μ).colLen 0 ≤ durfeeRectWidth y μ := by
  by_contra hgt
  have hmem : (durfeeRectWidth y μ, 0) ∈ durfeeRectBottomLeg y μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
  rw [mem_durfeeRectBottomLeg, add_zero] at hmem
  exact durfeeRect_corner_notMem y μ hmem

private def rightArmEmb (s : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (c.1, s + c.2), fun a b h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Nat.add_left_cancel h2)⟩

private def bottomLegEmb (r : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (r + c.2, c.1), fun a b h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h2 (Nat.add_left_cancel h1)⟩

/-- Reconstruct a Young diagram from an `r × s` Durfee rectangle, a right arm `α` with at most `r`
rows, and a bottom leg `β` with at most `s` rows. -/
def ofDurfeeRectDecomp (r s : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) : YoungDiagram where
  cells := (Finset.range r ×ˢ Finset.range s) ∪
    (α.cells.map (rightArmEmb s)) ∪ (β.cells.map (bottomLegEmb r))
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_map, rightArmEmb, bottomLegEmb] at ha ⊢
    rcases ha with (⟨ha1, ha2⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact Or.inl (Or.inl ⟨lt_of_le_of_lt hab.1 ha1, lt_of_le_of_lt hab.2 ha2⟩)
    · have hab1 : b.1 ≤ c.1 := hab.1
      have hab2 : b.2 ≤ s + c.2 := hab.2
      have hc1 : c.1 < r := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (α.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c.2⟩) hc)) hα
      by_cases hb2 : b.2 < s
      · exact Or.inl (Or.inl ⟨lt_of_le_of_lt hab1 hc1, hb2⟩)
      · refine Or.inl (Or.inr ⟨(b.1, b.2 - s), ?_, Prod.ext rfl (Nat.add_sub_of_le (by omega))⟩)
        exact α.isLowerSet (Prod.mk_le_mk.mpr ⟨hab1, by omega⟩) hc
    · have hab1 : b.1 ≤ r + c.2 := hab.1
      have hab2 : b.2 ≤ c.1 := hab.2
      have hc1 : c.1 < s := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (β.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c.2⟩) hc)) hβ
      by_cases hb1 : b.1 < r
      · exact Or.inl (Or.inl ⟨hb1, lt_of_le_of_lt hab2 hc1⟩)
      · refine Or.inr ⟨(b.2, b.1 - r), ?_, Prod.ext (Nat.add_sub_of_le (by omega)) rfl⟩
        exact β.isLowerSet (Prod.mk_le_mk.mpr ⟨hab2, by omega⟩) hc

/-- Membership characterization of `ofDurfeeRectDecomp`. -/
theorem mem_ofDurfeeRectDecomp {r s : ℕ} {α β : YoungDiagram}
    {hα : α.colLen 0 ≤ r} {hβ : β.colLen 0 ≤ s} {c : ℕ × ℕ} :
    c ∈ ofDurfeeRectDecomp r s α β hα hβ ↔
      (c.1 < r ∧ c.2 < s) ∨ (s ≤ c.2 ∧ (c.1, c.2 - s) ∈ α) ∨
        (r ≤ c.1 ∧ (c.2, c.1 - r) ∈ β) := by
  change c ∈ (Finset.range r ×ˢ Finset.range s) ∪
    (α.cells.map (rightArmEmb s)) ∪ (β.cells.map (bottomLegEmb r)) ↔ _
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_map,
    rightArmEmb, bottomLegEmb]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨x, hx, hxc⟩) | ⟨x, hx, hxc⟩)
    · exact Or.inl ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hxc
      exact Or.inr (Or.inl ⟨by omega, by simpa [← h1, ← h2] using hx⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hxc
      exact Or.inr (Or.inr ⟨by omega, by simpa [← h1, ← h2] using hx⟩)
  · rintro (⟨h1, h2⟩ | ⟨h2, hx⟩ | ⟨h1, hx⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨(c.1, c.2 - s), hx, Prod.ext rfl (Nat.add_sub_of_le h2)⟩)
    · exact Or.inr ⟨(c.2, c.1 - r), hx, Prod.ext (Nat.add_sub_of_le h1) rfl⟩

/-- Cell-count formula `|μ| = r * s + |α| + |β|` for the Durfee rectangle decomposition. -/
theorem card_ofDurfeeRectDecomp {r s : ℕ} {α β : YoungDiagram}
    (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) :
    (ofDurfeeRectDecomp r s α β hα hβ).card = r * s + α.card + β.card := by
  change ((Finset.range r ×ˢ Finset.range s) ∪
    (α.cells.map (rightArmEmb s)) ∪ (β.cells.map (bottomLegEmb r))).card = _
  have hdisj1 : Disjoint (Finset.range r ×ˢ Finset.range s) (α.cells.map (rightArmEmb s)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨_, hcs⟩ := Finset.mem_product.mp hc1
    obtain ⟨x, _, hxc⟩ := Finset.mem_map.mp hc2
    have h2 : s + x.2 = c.2 := congrArg Prod.snd (by simpa [rightArmEmb] using hxc)
    have := Finset.mem_range.mp hcs; omega
  have hdisj2 : Disjoint ((Finset.range r ×ˢ Finset.range s) ∪ (α.cells.map (rightArmEmb s)))
      (β.cells.map (bottomLegEmb r)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨x, _, hxc⟩ := Finset.mem_map.mp hc2
    have h1 : r + x.2 = c.1 := congrArg Prod.fst (by simpa [bottomLegEmb] using hxc)
    rcases Finset.mem_union.mp hc1 with hrect | harm
    · have := Finset.mem_range.mp (Finset.mem_product.mp hrect).1; omega
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp harm
      have hz1 : r + x.2 = z.1 := h1
      have hlt : z.1 < r := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (α.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le z.2⟩) hz)) hα
      omega
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_map, Finset.card_map]

/-- Recovering `shiftedDurfee y` from `ofDurfeeRectDecomp`. -/
theorem shiftedDurfee_ofDurfeeRectDecomp {y : ℤ} {r s : ℕ} (hrs : (r : ℤ) - (s : ℤ) = y)
    {α β : YoungDiagram} (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) :
    shiftedDurfee y (ofDurfeeRectDecomp r s α β hα hβ) = min r s := by
  have hr : y.toNat + min r s = r := by omega
  have hs : (-y).toNat + min r s = s := by omega
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hmem := lt_shiftedDurfee_iff.mp (Nat.lt_of_not_ge hgt)
    rw [hr, hs, mem_ofDurfeeRectDecomp] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
    · omega
    · simp only [Nat.sub_self] at h2
      have := YoungDiagram.mem_iff_lt_colLen.mp h2; omega
    · simp only [Nat.sub_self] at h3
      have := YoungDiagram.mem_iff_lt_colLen.mp h3; omega
  · by_cases hmin : min r s = 0
    · omega
    · have hprev : min r s - 1 < shiftedDurfee y (ofDurfeeRectDecomp r s α β hα hβ) := by
        rw [lt_shiftedDurfee_iff, mem_ofDurfeeRectDecomp]
        exact Or.inl ⟨by omega, by omega⟩
      omega

/-- Recovering `durfeeRectHeight y` from `ofDurfeeRectDecomp`. -/
theorem durfeeRectHeight_ofDurfeeRectDecomp {y : ℤ} {r s : ℕ} (hrs : (r : ℤ) - (s : ℤ) = y)
    {α β : YoungDiagram} (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) :
    durfeeRectHeight y (ofDurfeeRectDecomp r s α β hα hβ) = r := by
  rw [durfeeRectHeight_def, shiftedDurfee_ofDurfeeRectDecomp hrs hα hβ]; omega

/-- Recovering `durfeeRectWidth y` from `ofDurfeeRectDecomp`. -/
theorem durfeeRectWidth_ofDurfeeRectDecomp {y : ℤ} {r s : ℕ} (hrs : (r : ℤ) - (s : ℤ) = y)
    {α β : YoungDiagram} (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) :
    durfeeRectWidth y (ofDurfeeRectDecomp r s α β hα hβ) = s := by
  rw [durfeeRectWidth_def, shiftedDurfee_ofDurfeeRectDecomp hrs hα hβ]; omega

/-- Recovering the right arm `α` from `ofDurfeeRectDecomp`. -/
theorem durfeeRectRightArm_ofDurfeeRectDecomp {y : ℤ} {r s : ℕ} (hrs : (r : ℤ) - (s : ℤ) = y)
    {α β : YoungDiagram} (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) :
    durfeeRectRightArm y (ofDurfeeRectDecomp r s α β hα hβ) = α := by
  ext c
  change c ∈ durfeeRectRightArm y (ofDurfeeRectDecomp r s α β hα hβ) ↔ c ∈ α
  rw [mem_durfeeRectRightArm, durfeeRectWidth_ofDurfeeRectDecomp hrs hα hβ, mem_ofDurfeeRectDecomp]
  constructor
  · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)
    · omega
    · simpa using h2
    · have := YoungDiagram.mem_iff_lt_colLen.mp
        (β.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) h2)
      omega
  · intro hc
    exact Or.inr (Or.inl ⟨Nat.le_add_right s c.2, by simpa using hc⟩)

/-- Recovering the bottom leg `β` from `ofDurfeeRectDecomp`. -/
theorem durfeeRectBottomLeg_ofDurfeeRectDecomp {y : ℤ} {r s : ℕ} (hrs : (r : ℤ) - (s : ℤ) = y)
    {α β : YoungDiagram} (hα : α.colLen 0 ≤ r) (hβ : β.colLen 0 ≤ s) :
    durfeeRectBottomLeg y (ofDurfeeRectDecomp r s α β hα hβ) = β := by
  ext c
  change c ∈ durfeeRectBottomLeg y (ofDurfeeRectDecomp r s α β hα hβ) ↔ c ∈ β
  rw [mem_durfeeRectBottomLeg, durfeeRectHeight_ofDurfeeRectDecomp hrs hα hβ,
    mem_ofDurfeeRectDecomp]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h2, h1⟩ | ⟨_, h2⟩)
    · omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp
        (α.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) h1)
      omega
    · simpa using h2
  · intro hc
    exact Or.inr (Or.inr ⟨Nat.le_add_right r c.2, by simpa using hc⟩)

/-- Reconstructing `μ` from its Durfee rectangle decomposition with shift `y`. -/
theorem ofDurfeeRectDecomp_durfeeRect (y : ℤ) (μ : YoungDiagram) :
    ofDurfeeRectDecomp (durfeeRectHeight y μ) (durfeeRectWidth y μ)
      (durfeeRectRightArm y μ) (durfeeRectBottomLeg y μ)
      (colLen_zero_durfeeRectRightArm_le y μ) (colLen_zero_durfeeRectBottomLeg_le y μ) = μ := by
  ext c
  change c ∈ ofDurfeeRectDecomp _ _ _ _ _ _ ↔ c ∈ μ
  rw [mem_ofDurfeeRectDecomp, mem_durfeeRectRightArm, mem_durfeeRectBottomLeg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h2, hc⟩ | ⟨h1, hc⟩)
    · exact mem_of_lt_durfeeRect h1 h2
    · rwa [Nat.add_sub_of_le h2] at hc
    · rwa [Nat.add_sub_of_le h1] at hc
  · intro hc
    by_cases h1 : c.1 < durfeeRectHeight y μ
    · by_cases h2 : c.2 < durfeeRectWidth y μ
      · exact Or.inl ⟨h1, h2⟩
      · have hge : durfeeRectWidth y μ ≤ c.2 := Nat.le_of_not_lt h2
        exact Or.inr (Or.inl ⟨hge, by rwa [Nat.add_sub_of_le hge]⟩)
    · have hge : durfeeRectHeight y μ ≤ c.1 := Nat.le_of_not_lt h1
      exact Or.inr (Or.inr ⟨hge, by rwa [Nat.add_sub_of_le hge]⟩)

/-! ### Staircase removal bijection between finite sets of `ℕ` and bounded-height Young diagrams -/

/-- The finite set obtained by adding the staircase `(r - 1, ..., 1, 0)` to the first `r` row
lengths of a Young diagram `α`. -/
def addRowStaircase (r : ℕ) (α : YoungDiagram) : Finset ℕ :=
  (Finset.range r).image fun i ↦ α.rowLen i + (r - 1 - i)

/-- Definitional expansion of `addRowStaircase`. -/
theorem addRowStaircase_def (r : ℕ) (α : YoungDiagram) :
    addRowStaircase r α = (Finset.range r).image fun i ↦ α.rowLen i + (r - 1 - i) := by rfl

private theorem strictAntiOn_rowLen_add_staircase (r : ℕ) (α : YoungDiagram) :
    StrictAntiOn (fun i ↦ α.rowLen i + (r - 1 - i)) (Set.Iio r) := by
  intro i hi j hj hij
  have hanti : α.rowLen j ≤ α.rowLen i := α.rowLen_anti i j hij.le
  change α.rowLen j + (r - 1 - j) < α.rowLen i + (r - 1 - i)
  have hi' : i < r := hi
  have hj' : j < r := hj
  omega

/-- `addRowStaircase r α` has cardinality `r`. -/
theorem card_addRowStaircase (r : ℕ) (α : YoungDiagram) :
    (addRowStaircase r α).card = r := by
  rw [addRowStaircase_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  exact (strictAntiOn_rowLen_add_staircase r α).injOn
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq

private theorem betaDescElem_addRowStaircase (r : ℕ) (α : YoungDiagram)
    (i : Fin (addRowStaircase r α).card) :
    YoungDiagram.betaDescElem (addRowStaircase r α) i = α.rowLen i.1 + (r - 1 - i.1) := by
  let B := addRowStaircase r α
  have hcard : B.card = r := card_addRowStaircase r α
  let e₁ : Fin r ↪o (ℕᵒᵈ) :=
    OrderEmbedding.ofStrictMono
      (fun j : Fin r ↦ OrderDual.toDual (YoungDiagram.betaDescElem B (Fin.cast hcard.symm j)))
      (fun a b hab ↦ YoungDiagram.strictAnti_betaDescElem B hab)
  let e₂ : Fin r ↪o (ℕᵒᵈ) :=
    OrderEmbedding.ofStrictMono
      (fun j : Fin r ↦ OrderDual.toDual (α.rowLen j.1 + (r - 1 - j.1)))
      (fun a b hab ↦ strictAntiOn_rowLen_add_staircase r α a.2 b.2 hab)
  have hrange : Set.range e₁ = Set.range e₂ := by
    ext x
    simp only [Set.mem_range, e₁, e₂]
    constructor
    · rintro ⟨j, rfl⟩
      have hmem : YoungDiagram.betaDescElem B (Fin.cast hcard.symm j) ∈ addRowStaircase r α :=
        YoungDiagram.betaDescElem_mem B _
      rw [addRowStaircase_def, Finset.mem_image] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, congrArg OrderDual.toDual heq⟩
    · rintro ⟨j, rfl⟩
      have hmem : α.rowLen j.1 + (r - 1 - j.1) ∈ B := by
        change α.rowLen j.1 + (r - 1 - j.1) ∈ addRowStaircase r α
        rw [addRowStaircase_def, Finset.mem_image]
        exact ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin B.card,
          B.orderEmbOfFin rfl k = α.rowLen j.1 + (r - 1 - j.1) := by
        have hmem' : α.rowLen j.1 + (r - 1 - j.1) ∈ Set.range (B.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        exact hmem'
      refine ⟨Fin.cast hcard k.rev, ?_⟩
      change OrderDual.toDual (YoungDiagram.betaDescElem B (Fin.cast hcard.symm
        (Fin.cast hcard k.rev))) = OrderDual.toDual (α.rowLen j.1 + (r - 1 - j.1))
      rw [Fin.cast_cast, Fin.cast_refl, id_eq, YoungDiagram.betaDescElem_apply, Fin.rev_rev, hk]
  have heq : e₁ = e₂ := OrderEmbedding.eq_of_range_eq hrange
  have hval := congrArg (fun e : Fin r ↪o ℕᵒᵈ ↦ OrderDual.ofDual (e (Fin.cast hcard i))) heq
  simpa [e₁, e₂] using hval

/-- Removing the staircase after adding it recovers `α`, provided `α.colLen 0 ≤ r`. -/
theorem ofBetaSet_addRowStaircase {r : ℕ} {α : YoungDiagram} (hα : α.colLen 0 ≤ r) :
    YoungDiagram.ofBetaSet (addRowStaircase r α) = α := by
  ext ⟨i, j⟩
  change (i, j) ∈ YoungDiagram.ofBetaSet (addRowStaircase r α) ↔ (i, j) ∈ α
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < r
  · have hi' : i < (addRowStaircase r α).card := by rwa [card_addRowStaircase]
    rw [YoungDiagram.rowLen_ofBetaSet_lt (addRowStaircase r α) hi',
      betaDescElem_addRowStaircase r α ⟨i, hi'⟩]
    dsimp only
    rw [card_addRowStaircase, Nat.add_sub_cancel]
  · have hi' : (addRowStaircase r α).card ≤ i := by rw [card_addRowStaircase]; omega
    rw [YoungDiagram.rowLen_ofBetaSet_ge (addRowStaircase r α) hi']
    have h0 : α.rowLen i = 0 := by
      by_contra hne
      have hmem : (i, 0) ∈ α := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    rw [h0]

/-- Adding the staircase after removing it recovers `A`. -/
theorem addRowStaircase_ofBetaSet (A : Finset ℕ) :
    addRowStaircase A.card (YoungDiagram.ofBetaSet A) = A := by
  ext x
  rw [addRowStaircase_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < A.card := Finset.mem_range.mp hi
    rw [YoungDiagram.rowLen_ofBetaSet_lt A hi',
      Nat.sub_add_cancel (YoungDiagram.le_betaDescElem A ⟨i, hi'⟩)]
    exact YoungDiagram.betaDescElem_mem A ⟨i, hi'⟩
  · intro hx
    have hmem' : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨k, hk⟩ := hmem'
    refine ⟨k.rev.1, Finset.mem_range.mpr k.rev.2, ?_⟩
    rw [YoungDiagram.rowLen_ofBetaSet_lt A k.rev.2,
      Nat.sub_add_cancel (YoungDiagram.le_betaDescElem A k.rev),
      YoungDiagram.betaDescElem_apply, Fin.rev_rev, hk]

/-- Staircase-removal bijection between `r`-element subsets of `ℕ` and Young diagrams with at most
`r` rows. -/
def finsetCardEquivBoundedYD (r : ℕ) :
    {A : Finset ℕ // A.card = r} ≃ {α : YoungDiagram // α.colLen 0 ≤ r} where
  toFun A := ⟨YoungDiagram.ofBetaSet A.1,
    (YoungDiagram.colLen_zero_ofBetaSet_le A.1).trans_eq A.2⟩
  invFun α := ⟨addRowStaircase r α.1, card_addRowStaircase r α.1⟩
  left_inv := fun ⟨A, hA⟩ ↦ by subst hA; exact Subtype.ext (addRowStaircase_ofBetaSet A)
  right_inv α := Subtype.ext (ofBetaSet_addRowStaircase α.2)

private theorem sum_map_list_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Weight identity for staircase removal on any finite set `A : Finset ℕ` (including `0 ∈ A`):
`∑ a ∈ A, a = (ofBetaSet A).card + A.card.choose 2`. -/
theorem sum_eq_card_ofBetaSet_add_choose_two (A : Finset ℕ) :
    ∑ a ∈ A, a = (YoungDiagram.ofBetaSet A).card + A.card.choose 2 := by
  have hcard : (YoungDiagram.ofBetaSet A).card =
      ∑ i : Fin A.card, (YoungDiagram.ofBetaSet A).rowLen i.1 := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens, sum_map_list_range]
    have hle : (YoungDiagram.ofBetaSet A).colLen 0 ≤ A.card :=
      YoungDiagram.colLen_zero_ofBetaSet_le A
    have hsplit : ∑ i ∈ Finset.range A.card, (YoungDiagram.ofBetaSet A).rowLen i =
        ∑ i ∈ Finset.range ((YoungDiagram.ofBetaSet A).colLen 0),
          (YoungDiagram.ofBetaSet A).rowLen i := by
      refine (Finset.sum_subset (Finset.range_mono hle) fun i _ hi ↦ ?_).symm
      by_contra hne
      have hmem : (i, 0) ∈ YoungDiagram.ofBetaSet A :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      exact hi (Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hmem))
    rw [Fin.sum_univ_eq_sum_range, hsplit]
  have hstair : ∑ i : Fin A.card, (A.card - 1 - i.1) = A.card.choose 2 := by
    have hrev : ∑ i : Fin A.card, (A.card - 1 - i.1) = ∑ i : Fin A.card, i.1 := by
      refine Fintype.sum_equiv (Equiv.ofBijective Fin.rev
        ⟨Fin.rev_injective, fun i ↦ ⟨i.rev, Fin.rev_rev i⟩⟩) _ _ fun i ↦ ?_
      change A.card - 1 - i.1 = (Fin.rev i).1
      rw [Fin.val_rev]; omega
    rw [hrev]
    change (∑ i : Fin A.card, id (i : ℕ)) = A.card.choose 2
    rw [Fin.sum_univ_eq_sum_range]
    simp only [id_eq]
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have hbeta : ∑ i : Fin A.card, YoungDiagram.betaDescElem A i = ∑ a ∈ A, a := by
    let e : Fin A.card ≃ A :=
      (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, fun i ↦ ⟨i.rev, Fin.rev_rev i⟩⟩).trans
        (Equiv.ofBijective (fun k : Fin A.card ↦ ⟨A.orderEmbOfFin rfl k,
          Finset.orderEmbOfFin_mem A rfl k⟩)
          ⟨fun _ _ h ↦ (A.orderEmbOfFin rfl).injective (Subtype.ext_iff.mp h),
           fun ⟨x, hx⟩ ↦ by
             have hmem' : x ∈ Set.range (A.orderEmbOfFin rfl) := by
               rw [Finset.range_orderEmbOfFin]; exact hx
             obtain ⟨k, hk⟩ := hmem'
             exact ⟨k, Subtype.ext hk⟩⟩)
    have hsum := Fintype.sum_equiv e (fun i ↦ YoungDiagram.betaDescElem A i) (fun a : A ↦ a.1)
      (fun i ↦ by rw [YoungDiagram.betaDescElem_apply]; rfl)
    rw [hsum]
    exact Finset.sum_coe_sort A id
  rw [hcard, ← hstair, ← Finset.sum_add_distrib, ← hbeta]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [YoungDiagram.rowLen_ofBetaSet_lt A i.2,
    Nat.sub_add_cancel (YoungDiagram.le_betaDescElem A i)]

/-! ### Lemma 3.1: The one-color generalized Frobenius partition identity -/

/-- Exactness of integer division by `2` on `y * (y + 1)` for all `y : ℤ`. -/
theorem two_mul_tri_int (y : ℤ) : 2 * (y * (y + 1) / 2) = y * (y + 1) := by
  have heven : 2 ∣ y * (y + 1) := by
    rcases Int.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Int.mul_ediv_cancel' heven

/-- Non-negativity of `y * (y + 1) / 2` for all `y : ℤ`. -/
theorem tri_int_nonneg (y : ℤ) : 0 ≤ y * (y + 1) / 2 := by
  have h0 : 0 ≤ y * (y + 1) := by
    rcases le_or_gt 0 y with hy | hy
    · positivity
    · have hy1 : y + 1 ≤ 0 := by omega
      nlinarith
  exact Int.ediv_nonneg h0 (by norm_num)

/-- Weight identity relating Frobenius-row sums to the Durfee-rectangle partition size. -/
theorem weight_eq_durfeeRect_add_tri {r s : ℕ} {y : ℤ} (hrs : (r : ℤ) - (s : ℤ) = y)
    (a b : ℕ) :
    ((r + (a + r.choose 2) + (b + s.choose 2) : ℕ) : ℤ) =
      ((r * s + a + b : ℕ) : ℤ) + y * (y + 1) / 2 := by
  have hcr : (2 * r.choose 2 : ℕ) = r * (r - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  have hcs : (2 * s.choose 2 : ℕ) = s * (s - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have hcrZ : 2 * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
    rcases r with _ | r
    · simp
    · have : ((r + 1) * r : ℤ) = 2 * ((r + 1).choose 2 : ℤ) := by exact_mod_cast hcr.symm
      push_cast; linarith
  have hcsZ : 2 * (s.choose 2 : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
    rcases s with _ | s
    · simp
    · have : ((s + 1) * s : ℤ) = 2 * ((s + 1).choose 2 : ℤ) := by exact_mod_cast hcs.symm
      push_cast; linarith
  have htri := two_mul_tri_int y
  push_cast
  nlinarith

/-- Equivalence between `(1, 1/2 + y)`-colored Frobenius partitions of weight `N` and integer
partitions of `N - y(y+1)/2` whenever `y(y+1)/2 ≤ N`. -/
def oneColorFrobeniusEquivPartition (y : ℤ) (N : ℕ) (hN : y * (y + 1) / 2 ≤ (N : ℤ)) :
    ColoredFrobeniusPartition 1 ((1 : ℚ) / 2 + (y : ℚ)) N ≃
      ((N : ℤ) - y * (y + 1) / 2).toNat.Partition := by
  let M : ℕ := ((N : ℤ) - y * (y + 1) / 2).toNat
  have hM : (M : ℤ) + y * (y + 1) / 2 = (N : ℤ) := by omega
  let eFin1 : Finset (ℕ × Fin 1) ≃ Finset ℕ :=
    { toFun := fun S ↦ S.image Prod.fst
      invFun := fun A ↦ A.image fun m ↦ (m, (0 : Fin 1))
      left_inv := fun S ↦ by
        ext ⟨m, c⟩
        simp only [Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨a, ⟨⟨x, d⟩, hx, rfl⟩, rfl, h0⟩
          have : d = c := Subsingleton.elim d c
          rwa [← this]
        · intro hmc
          exact ⟨m, ⟨(m, c), hmc, rfl⟩, rfl, Subsingleton.elim 0 c⟩
      right_inv := fun A ↦ by
        ext m
        simp }
  have hcard_eFin1 (S : Finset (ℕ × Fin 1)) : (eFin1 S).card = S.card := by
    refine Finset.card_image_of_injOn fun x _ y _ hxy ↦ ?_
    exact Prod.ext hxy (Subsingleton.elim _ _)
  have hsum_eFin1 (S : Finset (ℕ × Fin 1)) : ∑ a ∈ eFin1 S, a = ∑ x ∈ S, x.1 := by
    refine Finset.sum_image fun x _ y _ hxy ↦ Prod.ext hxy (Subsingleton.elim _ _)
  refine (ColoredFrobeniusPartition.equivFinsetPair 1 ((1 : ℚ) / 2 + (y : ℚ)) N).trans ?_
  refine Equiv.trans ?_ YoungDiagram.equivPartition
  refine
    { toFun := fun p ↦ by
        let A := eFin1 p.1.1
        let B := eFin1 p.1.2
        have hdiff : (A.card : ℤ) - (B.card : ℤ) = y := by
          have hq := p.2.1
          rw [← hcard_eFin1 p.1.1, ← hcard_eFin1 p.1.2] at hq
          have hq' : (A.card : ℚ) - (B.card : ℚ) = (y : ℚ) := by linarith
          exact_mod_cast hq'
        let μ := ofDurfeeRectDecomp A.card B.card (YoungDiagram.ofBetaSet A)
          (YoungDiagram.ofBetaSet B) (YoungDiagram.colLen_zero_ofBetaSet_le A)
          (YoungDiagram.colLen_zero_ofBetaSet_le B)
        refine ⟨μ, ?_⟩
        have hwt : A.card + (∑ a ∈ A, a) + ∑ b ∈ B, b = N := by
          rw [hcard_eFin1, hsum_eFin1, hsum_eFin1]; exact p.2.2
        rw [sum_eq_card_ofBetaSet_add_choose_two A,
          sum_eq_card_ofBetaSet_add_choose_two B] at hwt
        have hZ := weight_eq_durfeeRect_add_tri hdiff (YoungDiagram.ofBetaSet A).card
          (YoungDiagram.ofBetaSet B).card
        rw [hwt, ← card_ofDurfeeRectDecomp (YoungDiagram.colLen_zero_ofBetaSet_le A)
          (YoungDiagram.colLen_zero_ofBetaSet_le B)] at hZ
        change ((N : ℤ) = (μ.card : ℤ) + y * (y + 1) / 2) at hZ
        omega
      invFun := fun μ ↦ by
        let r := durfeeRectHeight y μ.1
        let s := durfeeRectWidth y μ.1
        let A := addRowStaircase r (durfeeRectRightArm y μ.1)
        let B := addRowStaircase s (durfeeRectBottomLeg y μ.1)
        refine ⟨(eFin1.symm A, eFin1.symm B), ?_, ?_⟩
        · have hA : (eFin1.symm A).card = r := by
            rw [← hcard_eFin1, Equiv.apply_symm_apply, card_addRowStaircase]
          have hB : (eFin1.symm B).card = s := by
            rw [← hcard_eFin1, Equiv.apply_symm_apply, card_addRowStaircase]
          rw [hA, hB]
          have hsub : (r : ℤ) - (s : ℤ) = y := durfeeRectHeight_sub_width y μ.1
          have hq : (r : ℚ) - (s : ℚ) = (y : ℚ) := by exact_mod_cast hsub
          linarith
        · have hA : (eFin1.symm A).card = r := by
            rw [← hcard_eFin1, Equiv.apply_symm_apply, card_addRowStaircase]
          have hB : (eFin1.symm B).card = s := by
            rw [← hcard_eFin1, Equiv.apply_symm_apply, card_addRowStaircase]
          have hsA : ∑ x ∈ eFin1.symm A, x.1 = ∑ a ∈ A, a := by
            rw [← hsum_eFin1, Equiv.apply_symm_apply]
          have hsB : ∑ x ∈ eFin1.symm B, x.1 = ∑ b ∈ B, b := by
            rw [← hsum_eFin1, Equiv.apply_symm_apply]
          rw [hA, hsA, hsB, sum_eq_card_ofBetaSet_add_choose_two A,
            sum_eq_card_ofBetaSet_add_choose_two B, card_addRowStaircase, card_addRowStaircase,
            ofBetaSet_addRowStaircase (colLen_zero_durfeeRectRightArm_le y μ.1),
            ofBetaSet_addRowStaircase (colLen_zero_durfeeRectBottomLeg_le y μ.1)]
          have hZ := weight_eq_durfeeRect_add_tri (durfeeRectHeight_sub_width y μ.1)
            (durfeeRectRightArm y μ.1).card (durfeeRectBottomLeg y μ.1).card
          have hrec : r * s + (durfeeRectRightArm y μ.1).card +
              (durfeeRectBottomLeg y μ.1).card = μ.1.card := by
            rw [← card_ofDurfeeRectDecomp (colLen_zero_durfeeRectRightArm_le y μ.1)
              (colLen_zero_durfeeRectBottomLeg_le y μ.1), ofDurfeeRectDecomp_durfeeRect]
          rw [hrec, μ.2, hM] at hZ
          exact_mod_cast hZ
      left_inv := fun p ↦ by
        ext1
        have hdiff : ((eFin1 p.1.1).card : ℤ) - ((eFin1 p.1.2).card : ℤ) = y := by
          have hq := p.2.1
          rw [← hcard_eFin1 p.1.1, ← hcard_eFin1 p.1.2] at hq
          have hq' : ((eFin1 p.1.1).card : ℚ) - ((eFin1 p.1.2).card : ℚ) = (y : ℚ) := by linarith
          exact_mod_cast hq'
        dsimp only
        rw [durfeeRectHeight_ofDurfeeRectDecomp hdiff,
          durfeeRectWidth_ofDurfeeRectDecomp hdiff,
          durfeeRectRightArm_ofDurfeeRectDecomp hdiff,
          durfeeRectBottomLeg_ofDurfeeRectDecomp hdiff,
          addRowStaircase_ofBetaSet, addRowStaircase_ofBetaSet,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun μ ↦ by
        refine Subtype.ext ?_
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        ext c
        change c ∈ ofDurfeeRectDecomp _ _ _ _ _ _ ↔ c ∈ μ.1
        rw [mem_ofDurfeeRectDecomp, card_addRowStaircase, card_addRowStaircase,
          ofBetaSet_addRowStaircase (colLen_zero_durfeeRectRightArm_le y μ.1),
          ofBetaSet_addRowStaircase (colLen_zero_durfeeRectBottomLeg_le y μ.1),
          ← mem_ofDurfeeRectDecomp (hα := colLen_zero_durfeeRectRightArm_le y μ.1)
            (hβ := colLen_zero_durfeeRectBottomLeg_le y μ.1),
          ofDurfeeRectDecomp_durfeeRect] }

/-- **One-color generalized Frobenius partition identity**: for every `y : ℤ` and `N : ℕ`,
`cψ_{1, 1/2 + y}(N) = p(N - y(y+1)/2)`, where `p(m) = 0` for `m < 0`. -/
theorem cpsi_one_eq_pInt (y : ℤ) (N : ℕ) :
    cpsi 1 ((1 : ℚ) / 2 + (y : ℚ)) N = pInt ((N : ℤ) - y * (y + 1) / 2) := by
  by_cases hN : y * (y + 1) / 2 ≤ (N : ℤ)
  · rw [cpsi_def, pInt_of_nonneg (by omega),
      Fintype.card_congr (oneColorFrobeniusEquivPartition y N hN)]
  · rw [cpsi_def, pInt_of_neg (by omega), Fintype.card_eq_zero_iff]
    refine ⟨fun P ↦ ?_⟩
    have p := ColoredFrobeniusPartition.equivFinsetPair 1 ((1 : ℚ) / 2 + (y : ℚ)) N P
    let A := p.1.1.image Prod.fst
    let B := p.1.2.image Prod.fst
    have hA : A.card = p.1.1.card := Finset.card_image_of_injOn fun x _ z _ hxz ↦
      Prod.ext hxz (Subsingleton.elim _ _)
    have hB : B.card = p.1.2.card := Finset.card_image_of_injOn fun x _ z _ hxz ↦
      Prod.ext hxz (Subsingleton.elim _ _)
    have hsA : ∑ a ∈ A, a = ∑ x ∈ p.1.1, x.1 :=
      Finset.sum_image fun x _ z _ hxz ↦ Prod.ext hxz (Subsingleton.elim _ _)
    have hsB : ∑ b ∈ B, b = ∑ x ∈ p.1.2, x.1 :=
      Finset.sum_image fun x _ z _ hxz ↦ Prod.ext hxz (Subsingleton.elim _ _)
    have hdiff : (A.card : ℤ) - (B.card : ℤ) = y := by
      have hq := p.2.1
      rw [← hA, ← hB] at hq
      have hq' : (A.card : ℚ) - (B.card : ℚ) = (y : ℚ) := by linarith
      exact_mod_cast hq'
    have hwt : A.card + (∑ a ∈ A, a) + ∑ b ∈ B, b = N := by
      rw [hA, hsA, hsB]; exact p.2.2
    rw [sum_eq_card_ofBetaSet_add_choose_two A,
      sum_eq_card_ofBetaSet_add_choose_two B] at hwt
    have hZ := weight_eq_durfeeRect_add_tri hdiff (YoungDiagram.ofBetaSet A).card
      (YoungDiagram.ofBetaSet B).card
    rw [hwt] at hZ
    omega

end Papers.arxiv_2606_19696
