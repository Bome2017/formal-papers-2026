module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13838.BlowUpAction
public import Papers.arxiv_2606_13838.PeriodicLifts
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ping-Pong Intervals, Complements, Contraction Bounds, and Wandering Sets

This file formalizes the periodic ping-pong partition of `ℝ` for the action `widetildeRho` of
`A ∗ B` from Alonso–Rivas (`arXiv:2606.13838`) under standard Lean axioms, establishing complement
identities, ping-pong inclusions, `1/3`-contraction bounds, reference-point properties on `setIA`
and `setIB`, and invariance and freeness on the complementary wandering sets `setUA`, `setUB`,
and `setU`.

## Main declarations

- `Papers.arxiv_2606_13838.intervalIA`, `Papers.arxiv_2606_13838.intervalIB`,
  `Papers.arxiv_2606_13838.setIA`, `Papers.arxiv_2606_13838.setIB`,
  `Papers.arxiv_2606_13838.setI`: open ping-pong reference intervals and their intersection.
- `Papers.arxiv_2606_13838.compCA`, `Papers.arxiv_2606_13838.compCB`,
  `Papers.arxiv_2606_13838.setCA`, `Papers.arxiv_2606_13838.setCB`: complementary closed
  ping-pong intervals forming disjoint subsets `setCA ⊆ setIB` and `setCB ⊆ setIA`.
- `Papers.arxiv_2606_13838.widetildeRhoA_image_intervalIA`,
  `Papers.arxiv_2606_13838.widetildeRhoA_image_setIA_subset_setCA`,
  `Papers.arxiv_2606_13838.widetildeRhoB_image_intervalIB`,
  `Papers.arxiv_2606_13838.widetildeRhoB_image_setIB_subset_setCB`,
  `Papers.arxiv_2606_13838.widetildeRhoA_sub_le_one_third`,
  `Papers.arxiv_2606_13838.widetildeRhoB_sub_le_one_third`,
  `Papers.arxiv_2606_13838.one_lt_iff_lt_widetildeRhoA`,
  `Papers.arxiv_2606_13838.one_lt_iff_lt_widetildeRhoB`: ping-pong inclusions, `1/3`-slope
  bounds, and reference-point characterizations.
- `Papers.arxiv_2606_13838.setXA`, `Papers.arxiv_2606_13838.setXB`,
  `Papers.arxiv_2606_13838.setUA`, `Papers.arxiv_2606_13838.setUB`,
  `Papers.arxiv_2606_13838.setU`: orbit unions and complementary wandering sets, with
  invariance (`widetildeRhoA_mem_setUA`, `widetildeRhoB_mem_setUB`) and freeness
  (`widetildeRhoA_free_orbit_of_mem_setUA`, `widetildeRhoB_free_orbit_of_mem_setUB`).

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3, Step 2 (lines 499–508):
- Reference and complementary intervals: `intervalIA`, `intervalIB`, `setIA`, `setIB`, `setI`,
  `compCA`, `compCB`, `setCA`, `setCB`, `compl_setIA_eq_setCA`, `compl_setIB_eq_setCB`,
  `compl_union_setCA_setCB`, `setCA_subset_setIB`, `setCB_subset_setIA`,
  `disjoint_setCA_setCB`.
- Orbit unions and wandering sets (displays `\label{eq union}` and `\label{eq union2}`):
  `setXA`, `setXB`, `setUA`, `setUB`, `setU`, `mem_setUA_iff_fract`, `mem_setUB_iff_sub_half`,
  `widetildeRhoA_mem_setUA`, `widetildeRhoB_mem_setUB`, `widetildeRhoA_ne_of_mem_setUA`,
  `widetildeRhoB_ne_of_mem_setUB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13838

open Function
open scoped Topology

/-! ### Ping-pong intervals, complements, and disjointness -/

section Intervals

/-- The `j`-th open reference interval `(j + 1/5, j + 4/5)` for `widetildeRhoA`. -/
noncomputable def intervalIA (j : ℤ) : Set ℝ := Set.Ioo ((j : ℝ) + 1 / 5) ((j : ℝ) + 4 / 5)

/-- The `j`-th open reference interval `(j + 7/10, j + 13/10)` for `widetildeRhoB`. -/
noncomputable def intervalIB (j : ℤ) : Set ℝ := Set.Ioo ((j : ℝ) + 7 / 10) ((j : ℝ) + 13 / 10)

/-- Union `⋃ j : ℤ, intervalIA j` of all `A`-reference intervals. -/
noncomputable def setIA : Set ℝ := ⋃ j : ℤ, intervalIA j

/-- Union `⋃ j : ℤ, intervalIB j` of all `B`-reference intervals. -/
noncomputable def setIB : Set ℝ := ⋃ j : ℤ, intervalIB j

/-- Intersection `setIA ∩ setIB` of the `A`- and `B`-reference interval unions. -/
noncomputable def setI : Set ℝ := setIA ∩ setIB

/-- The `j`-th closed complementary interval `[j - 1/5, j + 1/5]` for `widetildeRhoA`. -/
noncomputable def compCA (j : ℤ) : Set ℝ := Set.Icc ((j : ℝ) - 1 / 5) ((j : ℝ) + 1 / 5)

/-- The `j`-th closed complementary interval `[j + 3/10, j + 7/10]` for `widetildeRhoB`. -/
noncomputable def compCB (j : ℤ) : Set ℝ := Set.Icc ((j : ℝ) + 3 / 10) ((j : ℝ) + 7 / 10)

/-- Union `⋃ j : ℤ, compCA j` of all closed `A`-ping-pong intervals. -/
noncomputable def setCA : Set ℝ := ⋃ j : ℤ, compCA j

/-- Union `⋃ j : ℤ, compCB j` of all closed `B`-ping-pong intervals. -/
noncomputable def setCB : Set ℝ := ⋃ j : ℤ, compCB j

/-- Definitional unfolding of `intervalIA`. -/
theorem intervalIA_def (j : ℤ) :
    intervalIA j = Set.Ioo ((j : ℝ) + 1 / 5) ((j : ℝ) + 4 / 5) := by
  rfl

/-- Membership characterization for `intervalIA`. -/
theorem mem_intervalIA_iff (j : ℤ) (x : ℝ) :
    x ∈ intervalIA j ↔ (j : ℝ) + 1 / 5 < x ∧ x < (j : ℝ) + 4 / 5 := by
  rfl

/-- Definitional unfolding of `intervalIB`. -/
theorem intervalIB_def (j : ℤ) :
    intervalIB j = Set.Ioo ((j : ℝ) + 7 / 10) ((j : ℝ) + 13 / 10) := by
  rfl

/-- Membership characterization for `intervalIB`. -/
theorem mem_intervalIB_iff (j : ℤ) (x : ℝ) :
    x ∈ intervalIB j ↔ (j : ℝ) + 7 / 10 < x ∧ x < (j : ℝ) + 13 / 10 := by
  rfl

/-- Definitional unfolding of `setIA`. -/
theorem setIA_def : setIA = ⋃ j : ℤ, intervalIA j := by
  rfl

/-- Membership characterization for `setIA`. -/
@[simp]
theorem mem_setIA_iff (x : ℝ) : x ∈ setIA ↔ ∃ j : ℤ, x ∈ intervalIA j := by
  simp [setIA]

/-- Definitional unfolding of `setIB`. -/
theorem setIB_def : setIB = ⋃ j : ℤ, intervalIB j := by
  rfl

/-- Membership characterization for `setIB`. -/
@[simp]
theorem mem_setIB_iff (x : ℝ) : x ∈ setIB ↔ ∃ j : ℤ, x ∈ intervalIB j := by
  simp [setIB]

/-- Definitional unfolding of `setI`. -/
theorem setI_def : setI = setIA ∩ setIB := by
  rfl

/-- Membership characterization for `setI`. -/
@[simp]
theorem mem_setI_iff (x : ℝ) : x ∈ setI ↔ x ∈ setIA ∧ x ∈ setIB := by
  rfl

/-- Definitional unfolding of `compCA`. -/
theorem compCA_def (j : ℤ) : compCA j = Set.Icc ((j : ℝ) - 1 / 5) ((j : ℝ) + 1 / 5) := by
  rfl

/-- Membership characterization for `compCA`. -/
theorem mem_compCA_iff (j : ℤ) (x : ℝ) :
    x ∈ compCA j ↔ (j : ℝ) - 1 / 5 ≤ x ∧ x ≤ (j : ℝ) + 1 / 5 := by
  rfl

/-- Definitional unfolding of `compCB`. -/
theorem compCB_def (j : ℤ) : compCB j = Set.Icc ((j : ℝ) + 3 / 10) ((j : ℝ) + 7 / 10) := by
  rfl

/-- Membership characterization for `compCB`. -/
theorem mem_compCB_iff (j : ℤ) (x : ℝ) :
    x ∈ compCB j ↔ (j : ℝ) + 3 / 10 ≤ x ∧ x ≤ (j : ℝ) + 7 / 10 := by
  rfl

/-- Definitional unfolding of `setCA`. -/
theorem setCA_def : setCA = ⋃ j : ℤ, compCA j := by
  rfl

/-- Membership characterization for `setCA`. -/
@[simp]
theorem mem_setCA_iff (x : ℝ) : x ∈ setCA ↔ ∃ j : ℤ, x ∈ compCA j := by
  simp [setCA]

/-- Definitional unfolding of `setCB`. -/
theorem setCB_def : setCB = ⋃ j : ℤ, compCB j := by
  rfl

/-- Membership characterization for `setCB`. -/
@[simp]
theorem mem_setCB_iff (x : ℝ) : x ∈ setCB ↔ ∃ j : ℤ, x ∈ compCB j := by
  simp [setCB]

/-- Half-translation equivalence between `intervalIB j` and `intervalIA j`. -/
theorem mem_intervalIB_iff_sub_half (j : ℤ) (x : ℝ) :
    x ∈ intervalIB j ↔ x - 1 / 2 ∈ intervalIA j := by
  simp only [mem_intervalIB_iff, mem_intervalIA_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Half-translation equivalence between `compCB j` and `compCA j`. -/
theorem mem_compCB_iff_sub_half (j : ℤ) (x : ℝ) :
    x ∈ compCB j ↔ x - 1 / 2 ∈ compCA j := by
  simp only [mem_compCB_iff, mem_compCA_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Half-translation equivalence between `setIB` and `setIA`. -/
theorem mem_setIB_iff_sub_half (x : ℝ) : x ∈ setIB ↔ x - 1 / 2 ∈ setIA := by
  simp only [mem_setIB_iff, mem_setIA_iff, mem_intervalIB_iff_sub_half]

/-- Half-translation equivalence between `setCB` and `setCA`. -/
theorem mem_setCB_iff_sub_half (x : ℝ) : x ∈ setCB ↔ x - 1 / 2 ∈ setCA := by
  simp only [mem_setCB_iff, mem_setCA_iff, mem_compCB_iff_sub_half]

/-- The complement of `setIA` in `ℝ` is `setCA`. -/
theorem compl_setIA_eq_setCA : setIAᶜ = setCA := by
  ext x
  simp only [Set.mem_compl_iff, mem_setIA_iff, mem_setCA_iff, mem_intervalIA_iff,
    mem_compCA_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · push Not at hnot
    let n : ℤ := ⌊x⌋
    have hn_le : (n : ℝ) ≤ x := Int.floor_le x
    have hx_lt : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
    by_cases h1 : (n : ℝ) + 1 / 5 < x
    · have h2 : (n : ℝ) + 4 / 5 ≤ x := hnot n h1
      refine ⟨n + 1, ?_, ?_⟩ <;> push_cast <;> linarith
    · refine ⟨n, by linarith, by linarith⟩
  · rintro ⟨k, hk1, hk2⟩ ⟨j, hj1, hj2⟩
    have hlt_real : (j : ℝ) < (k : ℝ) := by linarith
    have hjk : j + 1 ≤ k := Int.add_one_le_iff.mpr (Int.cast_lt.mp hlt_real)
    have hjk_real : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
    linarith

/-- The complement of `setCA` in `ℝ` is `setIA`. -/
theorem compl_setCA_eq_setIA : setCAᶜ = setIA := by
  rw [← compl_setIA_eq_setCA, compl_compl]

/-- The complement of `setIB` in `ℝ` is `setCB`. -/
theorem compl_setIB_eq_setCB : setIBᶜ = setCB := by
  ext x
  rw [Set.mem_compl_iff, mem_setIB_iff_sub_half, mem_setCB_iff_sub_half, ← Set.mem_compl_iff,
    compl_setIA_eq_setCA]

/-- The complement of `setCB` in `ℝ` is `setIB`. -/
theorem compl_setCB_eq_setIB : setCBᶜ = setIB := by
  rw [← compl_setIB_eq_setCB, compl_compl]

/-- The complement of `setCA ∪ setCB` is `setI`. -/
theorem compl_union_setCA_setCB : (setCA ∪ setCB)ᶜ = setI := by
  rw [Set.compl_union, compl_setCA_eq_setIA, compl_setCB_eq_setIB, setI_def]

/-- Every closed `A`-interval `compCA j` lies inside the open `B`-interval `intervalIB (j - 1)`. -/
theorem compCA_subset_intervalIB (j : ℤ) : compCA j ⊆ intervalIB (j - 1) := by
  intro x hx
  rw [mem_compCA_iff] at hx
  rw [mem_intervalIB_iff]
  push_cast
  constructor <;> linarith

/-- Every closed `B`-interval `compCB j` lies inside the open `A`-interval `intervalIA j`. -/
theorem compCB_subset_intervalIA (j : ℤ) : compCB j ⊆ intervalIA j := by
  intro x hx
  rw [mem_compCB_iff] at hx
  rw [mem_intervalIA_iff]
  constructor <;> linarith

/-- Inclusion `setCA ⊆ setIB`. -/
theorem setCA_subset_setIB : setCA ⊆ setIB := by
  rw [setCA_def, setIB_def]
  exact Set.iUnion_subset fun j ↦ (compCA_subset_intervalIB j).trans (Set.subset_iUnion _ _)

/-- Inclusion `setCB ⊆ setIA`. -/
theorem setCB_subset_setIA : setCB ⊆ setIA := by
  rw [setCB_def, setIA_def]
  exact Set.iUnion_subset fun j ↦ (compCB_subset_intervalIA j).trans (Set.subset_iUnion _ _)

/-- The closed ping-pong sets `setCA` and `setCB` are disjoint. -/
theorem disjoint_setCA_setCB : Disjoint setCA setCB := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hxIA : x ∈ setIA := setCB_subset_setIA hxB
  rw [← compl_setCA_eq_setIA] at hxIA
  exact hxIA hxA

/-- Distinct components `compCA i` and `compCA j` (`i ≠ j`) are disjoint. -/
theorem disjoint_compCA {i j : ℤ} (hij : i ≠ j) : Disjoint (compCA i) (compCA j) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rw [mem_compCA_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith

/-- Distinct components `compCB i` and `compCB j` (`i ≠ j`) are disjoint. -/
theorem disjoint_compCB {i j : ℤ} (hij : i ≠ j) : Disjoint (compCB i) (compCB j) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rw [mem_compCB_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith

/-- `1/4` belongs to the ping-pong intersection `setI`. -/
theorem one_fourth_mem_setI : (1 / 4 : ℝ) ∈ setI :=
  ⟨(mem_setIA_iff _).mpr ⟨0, by rw [mem_intervalIA_iff]; norm_num⟩,
   (mem_setIB_iff _).mpr ⟨-1, by rw [mem_intervalIB_iff]; norm_num⟩⟩

/-- `3/4` belongs to the ping-pong intersection `setI`. -/
theorem three_fourths_mem_setI : (3 / 4 : ℝ) ∈ setI :=
  ⟨(mem_setIA_iff _).mpr ⟨0, by rw [mem_intervalIA_iff]; norm_num⟩,
   (mem_setIB_iff _).mpr ⟨0, by rw [mem_intervalIB_iff]; norm_num⟩⟩

/-- The ping-pong intersection `setI` is nonempty. -/
theorem setI_nonempty : setI.Nonempty := ⟨1 / 4, one_fourth_mem_setI⟩

/-- `1/2` belongs to `compCB 0 = [3/10, 7/10]`. -/
theorem one_half_mem_compCB_zero : (1 / 2 : ℝ) ∈ compCB 0 := by
  rw [mem_compCB_iff]
  norm_num

/-- `1/2` belongs to `setCB`. -/
theorem one_half_mem_setCB : (1 / 2 : ℝ) ∈ setCB :=
  (mem_setCB_iff _).mpr ⟨0, one_half_mem_compCB_zero⟩

/-- `1/2` belongs to `setIA`. -/
theorem one_half_mem_setIA : (1 / 2 : ℝ) ∈ setIA :=
  setCB_subset_setIA one_half_mem_setCB

/-- `1/2` does not belong to `setCA`. -/
theorem one_half_notMem_setCA : (1 / 2 : ℝ) ∉ setCA := by
  rw [← compl_setIA_eq_setCA]
  exact fun h ↦ h one_half_mem_setIA

/-- `1/2` does not belong to `setIB`. -/
theorem one_half_notMem_setIB : (1 / 2 : ℝ) ∉ setIB := by
  rw [← compl_setCB_eq_setIB]
  exact fun h ↦ h one_half_mem_setCB

end Intervals

/-! ### Orbit images, `1/3`-contraction bounds, and reference points -/

section ActionGeometry

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- `widetildeRhoA A a` maps `intervalIA j` onto `(j + blowUpLeft A a, j + blowUpRight A a)`. -/
theorem widetildeRhoA_image_intervalIA (a : A) (j : ℤ) :
    widetildeRhoA A a '' intervalIA j =
      Set.Ioo ((j : ℝ) + blowUpLeft A a) ((j : ℝ) + blowUpRight A a) := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_intervalIA_iff] at hx
    have hx_Icc : x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
    rw [widetildeRhoA_apply_of_mem_Icc a j hx_Icc]
    have himg : (blowUpAction A a ⟨x - j, sub_nonneg.mpr hx_Icc.1, by linarith [hx_Icc.2]⟩ : ℝ) ∈
        Set.Ioo (blowUpLeft A a) (blowUpRight A a) := by
      rw [← blowUpAction_image_Ioo_ref A a]
      exact ⟨⟨x - j, sub_nonneg.mpr hx_Icc.1, by linarith [hx_Icc.2]⟩,
        ⟨by linarith, by linarith⟩, rfl⟩
    exact ⟨by linarith [himg.1], by linarith [himg.2]⟩
  · have hy_sub : y - j ∈ Set.Ioo (blowUpLeft A a) (blowUpRight A a) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [← blowUpAction_image_Ioo_ref A a] at hy_sub
    obtain ⟨p, hp_ref, hp_eq⟩ := hy_sub
    refine ⟨(j : ℝ) + p.1, (mem_intervalIA_iff j _).mpr ⟨by linarith [hp_ref.1],
      by linarith [hp_ref.2]⟩, ?_⟩
    have hx_Icc : (j : ℝ) + p.1 ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) :=
      ⟨by linarith [p.2.1], by linarith [p.2.2]⟩
    rw [widetildeRhoA_apply_of_mem_Icc a j hx_Icc]
    have hsub : (⟨(j : ℝ) + p.1 - j, sub_nonneg.mpr hx_Icc.1, by linarith [hx_Icc.2]⟩ :
        Set.Icc (0 : ℝ) 1) = p := Subtype.ext (by ring)
    dsimp only at hp_eq
    rw [hsub, hp_eq]
    ring

/-- For `1 < a`, `widetildeRhoA A a '' intervalIA j` lies in the open left half
`((j + 1) - 1/5, j + 1)` of `compCA (j + 1)`. -/
theorem widetildeRhoA_image_intervalIA_subset_of_one_lt {a : A} (ha : 1 < a) (j : ℤ) :
    widetildeRhoA A a '' intervalIA j ⊆ Set.Ioo (((j + 1 : ℤ) : ℝ) - 1 / 5) ((j + 1 : ℤ) : ℝ) := by
  rw [widetildeRhoA_image_intervalIA]
  intro y hy
  have h1 := four_fifths_lt_blowUpLeft ha
  have h2 := blowUpRight_lt_one A a
  simp only [Set.mem_Ioo] at hy ⊢
  push_cast
  constructor <;> linarith

/-- For `a < 1`, `widetildeRhoA A a '' intervalIA j` lies in the open right half
`(j, j + 1/5)` of `compCA j`. -/
theorem widetildeRhoA_image_intervalIA_subset_of_lt_one {a : A} (ha : a < 1) (j : ℤ) :
    widetildeRhoA A a '' intervalIA j ⊆ Set.Ioo (j : ℝ) ((j : ℝ) + 1 / 5) := by
  rw [widetildeRhoA_image_intervalIA]
  intro y hy
  have h1 := blowUpLeft_pos A a
  have h2 := blowUpRight_lt_one_fifth ha
  simp only [Set.mem_Ioo] at hy ⊢
  constructor <;> linarith

/-- Ping-pong inclusion for `widetildeRhoA`: for `a ≠ 1`, `widetildeRhoA A a '' setIA ⊆ setCA`. -/
theorem widetildeRhoA_image_setIA_subset_setCA {a : A} (ha : a ≠ 1) :
    widetildeRhoA A a '' setIA ⊆ setCA := by
  rw [setIA_def, setCA_def, Set.image_iUnion]
  refine Set.iUnion_subset fun j ↦ ?_
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · refine (widetildeRhoA_image_intervalIA_subset_of_lt_one hlt j).trans ?_
    refine (?_ : Set.Ioo (j : ℝ) ((j : ℝ) + 1 / 5) ⊆ compCA j).trans (Set.subset_iUnion compCA j)
    intro y hy
    exact (mem_compCA_iff j y).mpr ⟨by linarith [hy.1], hy.2.le⟩
  · refine (widetildeRhoA_image_intervalIA_subset_of_one_lt hgt j).trans ?_
    refine (?_ : Set.Ioo (((j + 1 : ℤ) : ℝ) - 1 / 5) ((j + 1 : ℤ) : ℝ) ⊆ compCA (j + 1)).trans
      (Set.subset_iUnion compCA (j + 1))
    intro y hy
    exact (mem_compCA_iff (j + 1) y).mpr ⟨hy.1.le, by linarith [hy.2]⟩

/-- Slope bound `≤ 1/3` for `widetildeRhoA A a` (`a ≠ 1`) on `[j + 1/5, j + 4/5]`. -/
theorem widetildeRhoA_sub_le_one_third {a : A} (ha : a ≠ 1) (j : ℤ) {x y : ℝ}
    (hx : x ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 4 / 5))
    (hy : y ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 4 / 5)) (hxy : x ≤ y) :
    0 ≤ widetildeRhoA A a y - widetildeRhoA A a x ∧
      widetildeRhoA A a y - widetildeRhoA A a x ≤ (1 / 3) * (y - x) := by
  have hx_Icc : x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_Icc : y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [widetildeRhoA_apply_of_mem_Icc a j hx_Icc, widetildeRhoA_apply_of_mem_Icc a j hy_Icc]
  have h := blowUpAction_sub_le_one_third ha
    ⟨sub_nonneg.mpr hx_Icc.1, by linarith [hx_Icc.2]⟩
    ⟨sub_nonneg.mpr hy_Icc.1, by linarith [hy_Icc.2]⟩
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (sub_le_sub_right hxy (j : ℝ))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Slope bound `≤ 1/3` for `widetildeRhoA A a` (`a ≠ 1`) on `compCB j`. -/
theorem widetildeRhoA_sub_le_one_third_on_compCB {a : A} (ha : a ≠ 1) (j : ℤ) {x y : ℝ}
    (hx : x ∈ compCB j) (hy : y ∈ compCB j) (hxy : x ≤ y) :
    0 ≤ widetildeRhoA A a y - widetildeRhoA A a x ∧
      widetildeRhoA A a y - widetildeRhoA A a x ≤ (1 / 3) * (y - x) := by
  rw [mem_compCB_iff] at hx hy
  exact widetildeRhoA_sub_le_one_third ha j
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy

/-- Reference-point property on `setIA`: for `x ∈ setIA`, `1 < a ↔ x < widetildeRhoA A a x`. -/
theorem one_lt_iff_lt_widetildeRhoA (a : A) {x : ℝ} (hx : x ∈ setIA) :
    1 < a ↔ x < widetildeRhoA A a x := by
  obtain ⟨j, hj⟩ := (mem_setIA_iff x).mp hx
  rw [mem_intervalIA_iff] at hj
  have hx_Icc : x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  rw [widetildeRhoA_apply_of_mem_Icc a j hx_Icc,
    one_lt_iff_lt_blowUpAction a ⟨sub_nonneg.mpr hx_Icc.1, by linarith [hx_Icc.2]⟩
      ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-- Free-orbit characterization on `setIA`: for `x ∈ setIA`, `widetildeRhoA A a x = x ↔ a = 1`. -/
theorem widetildeRhoA_eq_self_iff_eq_one (a : A) {x : ℝ} (hx : x ∈ setIA) :
    widetildeRhoA A a x = x ↔ a = 1 := by
  obtain ⟨j, hj⟩ := (mem_setIA_iff x).mp hx
  rw [mem_intervalIA_iff] at hj
  have hx_Icc : x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  rw [widetildeRhoA_apply_of_mem_Icc a j hx_Icc,
    ← blowUpAction_eq_self_iff_eq_one a ⟨sub_nonneg.mpr hx_Icc.1, by linarith [hx_Icc.2]⟩
      ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-- `widetildeRhoB B b` maps `intervalIB j` onto
`(j + 1/2 + blowUpLeft B b, j + 1/2 + blowUpRight B b)`. -/
theorem widetildeRhoB_image_intervalIB (b : B) (j : ℤ) :
    widetildeRhoB B b '' intervalIB j =
      Set.Ioo ((j : ℝ) + 1 / 2 + blowUpLeft B b) ((j : ℝ) + 1 / 2 + blowUpRight B b) := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x - 1 / 2 ∈ intervalIA j := (mem_intervalIB_iff_sub_half j x).mp hx
    have himg : widetildeRhoA B b (x - 1 / 2) ∈
        Set.Ioo ((j : ℝ) + blowUpLeft B b) ((j : ℝ) + blowUpRight B b) := by
      rw [← widetildeRhoA_image_intervalIA b j]
      exact ⟨x - 1 / 2, hx', rfl⟩
    rw [widetildeRhoB_eq_widetildeRhoA_shift]
    exact ⟨by linarith [himg.1], by linarith [himg.2]⟩
  · have hy' : y - 1 / 2 ∈ Set.Ioo ((j : ℝ) + blowUpLeft B b) ((j : ℝ) + blowUpRight B b) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [← widetildeRhoA_image_intervalIA b j] at hy'
    obtain ⟨z, hz, hz_eq⟩ := hy'
    refine ⟨z + 1 / 2, (mem_intervalIB_iff_sub_half j (z + 1 / 2)).mpr (by ring_nf; exact hz), ?_⟩
    rw [widetildeRhoB_eq_widetildeRhoA_shift, add_sub_cancel_right, hz_eq]
    ring

/-- For `1 < b`, `widetildeRhoB B b '' intervalIB j` lies in `((j + 1) + 3/10, (j + 1) + 1/2)`. -/
theorem widetildeRhoB_image_intervalIB_subset_of_one_lt {b : B} (hb : 1 < b) (j : ℤ) :
    widetildeRhoB B b '' intervalIB j ⊆
      Set.Ioo (((j + 1 : ℤ) : ℝ) + 3 / 10) (((j + 1 : ℤ) : ℝ) + 1 / 2) := by
  rw [widetildeRhoB_image_intervalIB]
  intro y hy
  have h1 := four_fifths_lt_blowUpLeft hb
  have h2 := blowUpRight_lt_one B b
  simp only [Set.mem_Ioo] at hy ⊢
  push_cast
  constructor <;> linarith

/-- For `b < 1`, `widetildeRhoB B b '' intervalIB j` lies in `(j + 1/2, j + 7/10)`. -/
theorem widetildeRhoB_image_intervalIB_subset_of_lt_one {b : B} (hb : b < 1) (j : ℤ) :
    widetildeRhoB B b '' intervalIB j ⊆ Set.Ioo ((j : ℝ) + 1 / 2) ((j : ℝ) + 7 / 10) := by
  rw [widetildeRhoB_image_intervalIB]
  intro y hy
  have h1 := blowUpLeft_pos B b
  have h2 := blowUpRight_lt_one_fifth hb
  simp only [Set.mem_Ioo] at hy ⊢
  constructor <;> linarith

/-- Ping-pong inclusion for `widetildeRhoB`: for `b ≠ 1`, `widetildeRhoB B b '' setIB ⊆ setCB`. -/
theorem widetildeRhoB_image_setIB_subset_setCB {b : B} (hb : b ≠ 1) :
    widetildeRhoB B b '' setIB ⊆ setCB := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_setCB_iff_sub_half, widetildeRhoB_eq_widetildeRhoA_shift, add_sub_cancel_right]
  exact widetildeRhoA_image_setIA_subset_setCA hb ⟨x - 1 / 2, (mem_setIB_iff_sub_half x).mp hx, rfl⟩

/-- Slope bound `≤ 1/3` for `widetildeRhoB B b` (`b ≠ 1`) on `[j + 7/10, j + 13/10]`. -/
theorem widetildeRhoB_sub_le_one_third {b : B} (hb : b ≠ 1) (j : ℤ) {x y : ℝ}
    (hx : x ∈ Set.Icc ((j : ℝ) + 7 / 10) ((j : ℝ) + 13 / 10))
    (hy : y ∈ Set.Icc ((j : ℝ) + 7 / 10) ((j : ℝ) + 13 / 10)) (hxy : x ≤ y) :
    0 ≤ widetildeRhoB B b y - widetildeRhoB B b x ∧
      widetildeRhoB B b y - widetildeRhoB B b x ≤ (1 / 3) * (y - x) := by
  have h := widetildeRhoA_sub_le_one_third hb j (x := x - 1 / 2) (y := y - 1 / 2)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (sub_le_sub_right hxy (1 / 2))
  rw [widetildeRhoB_eq_widetildeRhoA_shift, widetildeRhoB_eq_widetildeRhoA_shift]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Slope bound `≤ 1/3` for `widetildeRhoB B b` (`b ≠ 1`) on `compCA (j + 1)`. -/
theorem widetildeRhoB_sub_le_one_third_on_compCA {b : B} (hb : b ≠ 1) (j : ℤ) {x y : ℝ}
    (hx : x ∈ compCA (j + 1)) (hy : y ∈ compCA (j + 1)) (hxy : x ≤ y) :
    0 ≤ widetildeRhoB B b y - widetildeRhoB B b x ∧
      widetildeRhoB B b y - widetildeRhoB B b x ≤ (1 / 3) * (y - x) := by
  rw [mem_compCA_iff] at hx hy
  push_cast at hx hy
  exact widetildeRhoB_sub_le_one_third hb j
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy

/-- Reference-point property on `setIB`: for `x ∈ setIB`, `1 < b ↔ x < widetildeRhoB B b x`. -/
theorem one_lt_iff_lt_widetildeRhoB (b : B) {x : ℝ} (hx : x ∈ setIB) :
    1 < b ↔ x < widetildeRhoB B b x := by
  rw [one_lt_iff_lt_widetildeRhoA b ((mem_setIB_iff_sub_half x).mp hx),
    widetildeRhoB_eq_widetildeRhoA_shift]
  constructor <;> intro h <;> linarith

/-- Free-orbit characterization on `setIB`: for `x ∈ setIB`, `widetildeRhoB B b x = x ↔ b = 1`. -/
theorem widetildeRhoB_eq_self_iff_eq_one (b : B) {x : ℝ} (hx : x ∈ setIB) :
    widetildeRhoB B b x = x ↔ b = 1 := by
  rw [← widetildeRhoA_eq_self_iff_eq_one b ((mem_setIB_iff_sub_half x).mp hx),
    widetildeRhoB_eq_widetildeRhoA_shift]
  constructor <;> intro h <;> linarith

end ActionGeometry

/-! ### Orbit unions `setXA`, `setXB` and complementary wandering sets `setUA`, `setUB`, `setU` -/

section WanderingSets

/-- Union `⋃ (a ≠ 1), widetildeRhoA A a '' setIA` of all non-identity `A`-orbit intervals. -/
noncomputable def setXA (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] : Set ℝ :=
  ⋃ (a : A) (_ : a ≠ 1), widetildeRhoA A a '' setIA

/-- Union `⋃ (b ≠ 1), widetildeRhoB B b '' setIB` of all non-identity `B`-orbit intervals. -/
noncomputable def setXB (B : Type*) [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] : Set ℝ :=
  ⋃ (b : B) (_ : b ≠ 1), widetildeRhoB B b '' setIB

/-- Complementary wandering set for `widetildeRhoA` inside `setCA`, excluding integer fixed points
and `closure (setXA A)`. -/
noncomputable def setUA (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] : Set ℝ :=
  ⋃ j : ℤ, Set.Ioo ((j : ℝ) - 1 / 5) ((j : ℝ) + 1 / 5) \ ({(j : ℝ)} ∪ closure (setXA A))

/-- Complementary wandering set for `widetildeRhoB` inside `setCB`, excluding half-integer fixed
points and `closure (setXB B)`. -/
noncomputable def setUB (B : Type*) [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] : Set ℝ :=
  ⋃ j : ℤ, Set.Ioo ((j : ℝ) + 3 / 10) ((j : ℝ) + 7 / 10) \
    ({(j : ℝ) + 1 / 2} ∪ closure (setXB B))

/-- Intersection `setUA A ∩ setUB B` of the two factor wandering sets. -/
noncomputable def setU (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] : Set ℝ :=
  setUA A ∩ setUB B

/-- Definitional unfolding of `setXA`. -/
theorem setXA_def (A : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A] :
    setXA A = ⋃ (a : A) (_ : a ≠ 1), widetildeRhoA A a '' setIA := by
  rfl

/-- Membership characterization for `setXA`. -/
@[simp]
theorem mem_setXA_iff (A : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    (x : ℝ) : x ∈ setXA A ↔ ∃ a : A, a ≠ 1 ∧ x ∈ widetildeRhoA A a '' setIA := by
  simp only [setXA, Set.mem_iUnion, exists_prop]

/-- Definitional unfolding of `setXB`. -/
theorem setXB_def (B : Type*) [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    setXB B = ⋃ (b : B) (_ : b ≠ 1), widetildeRhoB B b '' setIB := by
  rfl

/-- Membership characterization for `setXB`. -/
@[simp]
theorem mem_setXB_iff (B : Type*) [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
    (x : ℝ) : x ∈ setXB B ↔ ∃ b : B, b ≠ 1 ∧ x ∈ widetildeRhoB B b '' setIB := by
  simp only [setXB, Set.mem_iUnion, exists_prop]

/-- Definitional unfolding of `setUA`. -/
theorem setUA_def (A : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A] :
    setUA A =
      ⋃ j : ℤ, Set.Ioo ((j : ℝ) - 1 / 5) ((j : ℝ) + 1 / 5) \ ({(j : ℝ)} ∪ closure (setXA A)) := by
  rfl

/-- Membership characterization for `setUA`. -/
theorem mem_setUA_iff (A : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    (x : ℝ) :
    x ∈ setUA A ↔ ∃ j : ℤ,
      ((j : ℝ) - 1 / 5 < x ∧ x < (j : ℝ) + 1 / 5) ∧ x ≠ (j : ℝ) ∧ x ∉ closure (setXA A) := by
  simp only [setUA, Set.mem_iUnion, Set.mem_sdiff, Set.mem_Ioo, Set.mem_union,
    Set.mem_singleton_iff, not_or, and_assoc]

/-- Definitional unfolding of `setUB`. -/
theorem setUB_def (B : Type*) [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    setUB B = ⋃ j : ℤ, Set.Ioo ((j : ℝ) + 3 / 10) ((j : ℝ) + 7 / 10) \
      ({(j : ℝ) + 1 / 2} ∪ closure (setXB B)) := by
  rfl

/-- Membership characterization for `setUB`. -/
theorem mem_setUB_iff (B : Type*) [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]
    (x : ℝ) :
    x ∈ setUB B ↔ ∃ j : ℤ, ((j : ℝ) + 3 / 10 < x ∧ x < (j : ℝ) + 7 / 10) ∧
      x ≠ (j : ℝ) + 1 / 2 ∧ x ∉ closure (setXB B) := by
  simp only [setUB, Set.mem_iUnion, Set.mem_sdiff, Set.mem_Ioo, Set.mem_union,
    Set.mem_singleton_iff, not_or, and_assoc]

/-- Definitional unfolding of `setU`. -/
theorem setU_def (A B : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    setU A B = setUA A ∩ setUB B := by
  rfl

/-- Membership characterization for `setU`. -/
@[simp]
theorem mem_setU_iff (A B : Type*) [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
    [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] (x : ℝ) :
    x ∈ setU A B ↔ x ∈ setUA A ∧ x ∈ setUB B := by
  rfl

section WanderingProperties

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- Inclusion `setXA A ⊆ setCA`. -/
theorem setXA_subset_setCA : setXA A ⊆ setCA := by
  rw [setXA_def]
  exact Set.iUnion₂_subset fun _ ha ↦ widetildeRhoA_image_setIA_subset_setCA ha

/-- Inclusion `setXB B ⊆ setCB`. -/
theorem setXB_subset_setCB : setXB B ⊆ setCB := by
  rw [setXB_def]
  exact Set.iUnion₂_subset fun _ hb ↦ widetildeRhoB_image_setIB_subset_setCB hb

/-- Inclusion `setUA A ⊆ setCA`. -/
theorem setUA_subset_setCA : setUA A ⊆ setCA := fun x hx ↦ by
  obtain ⟨j, hj, -, -⟩ := (mem_setUA_iff A x).mp hx
  exact (mem_setCA_iff x).mpr ⟨j, (mem_compCA_iff j x).mpr ⟨hj.1.le, hj.2.le⟩⟩

/-- Inclusion `setUB B ⊆ setCB`. -/
theorem setUB_subset_setCB : setUB B ⊆ setCB := fun x hx ↦ by
  obtain ⟨j, hj, -, -⟩ := (mem_setUB_iff B x).mp hx
  exact (mem_setCB_iff x).mpr ⟨j, (mem_compCB_iff j x).mpr ⟨hj.1.le, hj.2.le⟩⟩

private lemma setXA_inter_period (k : ℤ) :
    setXA A ∩ Set.Ioo (k : ℝ) ((k : ℝ) + 1) =
      (fun y : ℝ ↦ (k : ℝ) + y) '' blowUpOrbitUnion A := by
  ext x
  simp only [Set.mem_inter_iff, mem_setXA_iff, setIA_def, Set.image_iUnion,
    widetildeRhoA_image_intervalIA, Set.mem_iUnion, Set.mem_Ioo, Set.mem_image,
    mem_blowUpOrbitUnion_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, ha, j, h1, h2⟩, hk1, hk2⟩
    have hbL := blowUpLeft_pos A a
    have hbR := blowUpRight_lt_one A a
    have hjk : j = k := by
      have hlt1 : (j : ℝ) < (k : ℝ) + 1 := by linarith
      have hlt2 : (k : ℝ) < (j : ℝ) + 1 := by linarith
      exact le_antisymm (Int.lt_add_one_iff.mp (by exact_mod_cast hlt1))
        (Int.lt_add_one_iff.mp (by exact_mod_cast hlt2))
    subst hjk
    exact ⟨x - (j : ℝ), ⟨a, ha, by linarith, by linarith⟩, by ring⟩
  · rintro ⟨y, ⟨a, ha, hy1, hy2⟩, rfl⟩
    have hbL := blowUpLeft_pos A a
    have hbR := blowUpRight_lt_one A a
    exact ⟨⟨a, ha, k, by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma mem_closure_setXA_iff_of_mem_period {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    x ∈ closure (setXA A) ↔ x - (k : ℝ) ∈ closure (blowUpOrbitUnion A) := by
  have hopen : IsOpen (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := isOpen_Ioo
  have hinter : x ∈ closure (setXA A) ↔
      x ∈ closure (setXA A ∩ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := by
    refine ⟨fun hcl ↦ mem_closure_iff.mpr fun U hU hxU ↦ ?_,
      fun hcl ↦ closure_mono Set.inter_subset_left hcl⟩
    obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.mp hcl (U ∩ Set.Ioo (k : ℝ) ((k : ℝ) + 1))
      (hU.inter hopen) ⟨hxU, hx⟩
    exact ⟨z, hzU.1, hzS, hzU.2⟩
  rw [hinter, setXA_inter_period]
  let τ : ℝ ≃ₜ ℝ := Homeomorph.addLeft (k : ℝ)
  rw [sub_eq_neg_add]
  change x ∈ closure (τ '' blowUpOrbitUnion A) ↔ τ.symm x ∈ closure (blowUpOrbitUnion A)
  rw [← τ.image_closure]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, τ.symm_apply_apply]; exact hy,
    fun hy ↦ ⟨τ.symm x, hy, τ.apply_symm_apply x⟩⟩

/-- Fractional-part characterization of `setUA A`: `x ∈ setUA A` iff `Int.fract x` belongs to the
wandering complement `(0, 1) \ ([1/5, 4/5] ∪ closure (blowUpOrbitUnion A))`. -/
theorem mem_setUA_iff_fract {x : ℝ} :
    x ∈ setUA A ↔ Int.fract x ∈
      Set.Ioo (0 : ℝ) 1 \ (Set.Icc (1 / 5) (4 / 5) ∪ closure (blowUpOrbitUnion A)) := by
  let n : ℤ := ⌊x⌋
  have hn_eq : (n : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hfr_sub : Int.fract x = x - (n : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · intro hx
    obtain ⟨j, hx_j, hx_ne_j, hx_not_cl⟩ := (mem_setUA_iff A x).mp hx
    rcases lt_or_gt_of_ne hx_ne_j with hlt | hgt
    · have hfl : n = j - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hx_j.1], by push_cast; linarith [hlt]⟩
      have hx_per : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
        rw [hfl]; push_cast; exact ⟨by linarith [hx_j.1], by linarith [hlt]⟩
      refine ⟨⟨by rw [hfr_sub]; linarith [hx_per.1], by rw [hfr_sub]; linarith [hx_per.2]⟩, ?_⟩
      rintro (href | hcl)
      · rw [hfr_sub, hfl] at href; push_cast at href; linarith [href.2, hx_j.1]
      · rw [hfr_sub] at hcl
        exact hx_not_cl ((mem_closure_setXA_iff_of_mem_period hx_per).mpr hcl)
    · have hfl : n = j := Int.floor_eq_iff.mpr ⟨hgt.le, by linarith [hx_j.2]⟩
      have hx_per : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
        rw [hfl]; exact ⟨hgt, by linarith [hx_j.2]⟩
      refine ⟨⟨by rw [hfr_sub]; linarith [hx_per.1], by rw [hfr_sub]; linarith [hx_per.2]⟩, ?_⟩
      rintro (href | hcl)
      · rw [hfr_sub, hfl] at href; linarith [href.1, hx_j.2]
      · rw [hfr_sub] at hcl
        exact hx_not_cl ((mem_closure_setXA_iff_of_mem_period hx_per).mpr hcl)
  · rintro ⟨hfr_Ioo, hfr_not⟩
    have hx_per : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) :=
      ⟨by linarith [hfr_Ioo.1], by linarith [hfr_Ioo.2]⟩
    have hx_not_cl : x ∉ closure (setXA A) := fun hcl ↦
      hfr_not (Or.inr (hfr_sub ▸ (mem_closure_setXA_iff_of_mem_period hx_per).mp hcl))
    have hfr_dich : Int.fract x < 1 / 5 ∨ 4 / 5 < Int.fract x := by
      by_contra! hmid
      exact hfr_not (Or.inl ⟨hmid.1, hmid.2⟩)
    rcases hfr_dich with hlow | hhigh
    · refine (mem_setUA_iff A x).mpr ⟨n, ⟨by linarith [hfr_Ioo.1], by linarith⟩, ?_, hx_not_cl⟩
      intro heq
      linarith [hfr_Ioo.1]
    · refine (mem_setUA_iff A x).mpr
        ⟨n + 1, ⟨by push_cast; linarith, by push_cast; linarith [hfr_Ioo.2]⟩, ?_, hx_not_cl⟩
      intro heq
      push_cast at heq
      linarith [hfr_Ioo.2]

/-- Translation characterization of `setXB B`: `x ∈ setXB B ↔ x - 1/2 ∈ setXA B`. -/
theorem mem_setXB_iff_sub_half {x : ℝ} : x ∈ setXB B ↔ x - 1 / 2 ∈ setXA B := by
  simp only [mem_setXB_iff, mem_setXA_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb, z, hz, rfl⟩
    refine ⟨b, hb, z - 1 / 2, (mem_setIB_iff_sub_half z).mp hz, ?_⟩
    rw [widetildeRhoB_eq_widetildeRhoA_shift, add_sub_cancel_right]
  · rintro ⟨b, hb, z, hz, heq⟩
    refine ⟨b, hb, z + 1 / 2, (mem_setIB_iff_sub_half (z + 1 / 2)).mpr (by ring_nf; exact hz), ?_⟩
    rw [widetildeRhoB_eq_widetildeRhoA_shift, add_sub_cancel_right, heq]
    ring

/-- Translation characterization of `setUB B`: `x ∈ setUB B ↔ x - 1/2 ∈ setUA B`. -/
theorem mem_setUB_iff_sub_half {x : ℝ} : x ∈ setUB B ↔ x - 1 / 2 ∈ setUA B := by
  let τ : ℝ ≃ₜ ℝ := Homeomorph.subRight (1 / 2 : ℝ)
  have hcl : ∀ y : ℝ, y ∈ closure (setXB B) ↔ y - 1 / 2 ∈ closure (setXA B) := fun y ↦ by
    have hset : τ '' setXB B = setXA B := by
      ext z
      refine ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ mem_setXB_iff_sub_half.mp hw, fun hz ↦ ?_⟩
      refine ⟨z + 1 / 2, mem_setXB_iff_sub_half.mpr ?_, by dsimp [τ]; ring⟩
      ring_nf; exact hz
    change y ∈ closure (setXB B) ↔ τ y ∈ closure (setXA B)
    rw [← hset, ← τ.image_closure]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨w, hw, hwy⟩ ↦ τ.injective hwy ▸ hw⟩
  simp only [mem_setUB_iff, mem_setUA_iff, hcl]
  refine ⟨fun ⟨j, ⟨h1, h2⟩, hne, hncl⟩ ↦
      ⟨j, ⟨by linarith, by linarith⟩, fun heq ↦ hne (by linarith), hncl⟩,
    fun ⟨j, ⟨h1, h2⟩, hne, hncl⟩ ↦
      ⟨j, ⟨by linarith, by linarith⟩, fun heq ↦ hne (by linarith), hncl⟩⟩

/-- `setUA A` is invariant under `widetildeRhoA A a` for every `a : A`. -/
theorem widetildeRhoA_mem_setUA (a : A) {x : ℝ} (hx : x ∈ setUA A) :
    widetildeRhoA A a x ∈ setUA A := by
  rw [mem_setUA_iff_fract] at hx ⊢
  rw [widetildeRhoA_apply, fract_periodicLift0]
  exact blowUpAction_mem_wandering A a hx

/-- `setUB B` is invariant under `widetildeRhoB B b` for every `b : B`. -/
theorem widetildeRhoB_mem_setUB (b : B) {x : ℝ} (hx : x ∈ setUB B) :
    widetildeRhoB B b x ∈ setUB B := by
  rw [mem_setUB_iff_sub_half] at hx ⊢
  rw [widetildeRhoB_eq_widetildeRhoA_shift, add_sub_cancel_right]
  exact widetildeRhoA_mem_setUA b hx

/-- Every point of `setUA A` is moved by `widetildeRhoA A a` for `a ≠ 1`. -/
theorem widetildeRhoA_ne_of_mem_setUA {a : A} (ha : a ≠ 1) {x : ℝ} (hx : x ∈ setUA A) :
    widetildeRhoA A a x ≠ x := by
  have hx_fr := mem_setUA_iff_fract.mp hx
  have hne := blowUpAction_ne_of_mem_wandering ha hx_fr
  rw [widetildeRhoA_apply, periodicLift0_apply]
  intro heq
  have hx_eq := Int.floor_add_fract x
  exact hne (by linarith)

/-- Every point of `setUA A` has a free orbit under `widetildeRhoA A`. -/
theorem widetildeRhoA_free_orbit_of_mem_setUA {x : ℝ} (hx : x ∈ setUA A) :
    Injective (fun a : A ↦ widetildeRhoA A a x) := by
  intro a₁ a₂ h
  dsimp only at h
  by_contra hne
  have hinv : a₁⁻¹ * a₂ ≠ 1 := inv_mul_eq_one.not.mpr hne
  refine widetildeRhoA_ne_of_mem_setUA hinv hx ?_
  rw [map_mul, map_inv, RelIso.mul_apply]
  change (widetildeRhoA A a₁).symm (widetildeRhoA A a₂ x) = x
  rw [← h]
  exact (widetildeRhoA A a₁).symm_apply_apply x

/-- Every point of `setUB B` is moved by `widetildeRhoB B b` for `b ≠ 1`. -/
theorem widetildeRhoB_ne_of_mem_setUB {b : B} (hb : b ≠ 1) {x : ℝ} (hx : x ∈ setUB B) :
    widetildeRhoB B b x ≠ x := by
  have hne := widetildeRhoA_ne_of_mem_setUA hb (mem_setUB_iff_sub_half.mp hx)
  rw [widetildeRhoB_eq_widetildeRhoA_shift]
  intro heq
  exact hne (by linarith)

/-- Every point of `setUB B` has a free orbit under `widetildeRhoB B`. -/
theorem widetildeRhoB_free_orbit_of_mem_setUB {x : ℝ} (hx : x ∈ setUB B) :
    Injective (fun b : B ↦ widetildeRhoB B b x) := by
  intro b₁ b₂ h
  dsimp only at h
  by_contra hne
  have hinv : b₁⁻¹ * b₂ ≠ 1 := inv_mul_eq_one.not.mpr hne
  refine widetildeRhoB_ne_of_mem_setUB hinv hx ?_
  rw [map_mul, map_inv, RelIso.mul_apply]
  change (widetildeRhoB B b₁).symm (widetildeRhoB B b₂ x) = x
  rw [← h]
  exact (widetildeRhoB B b₁).symm_apply_apply x

end WanderingProperties

end WanderingSets

end Papers.arxiv_2606_13838
