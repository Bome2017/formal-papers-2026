module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.Transversal
public import Papers.arxiv_2607_18087.AffineClassification

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transversal Designs from Modular Balanced Partition Designs

This module formalizes Section 6 and Illustration 6.1 (`main.tex`
lines 2154–2221) of S. Karthik, P. J. Cameron, and K. Paramasivam, *On modular balanced
partition designs* (`arXiv:2607.18087`), together with three counterexamples (Erratum E6) to the
unrestricted Section 6 construction and two sharp positive constructions of $\mathrm{TD}_1(\kappa,
\lambda)$ on `ZMod (κ * λ)`.

## Main declarations

- `Papers.arxiv_2607_18087.section6ColBlock`,
  `Papers.arxiv_2607_18087.section6Step2Family`,
  `Papers.arxiv_2607_18087.section6Blocks`: the Section 6 Step 1–2 construction applying
  repaired Proposition 5.14 (`oddZModMBPD_shift`) for `ℓ ∈ [1, λ]`.
- `Papers.arxiv_2607_18087.section6_step2_isZModMBPD`,
  `Papers.arxiv_2607_18087.section6_blocks_subset_zmod`: preservation of the MBPD axioms for
  each `ℬ_ℓ`.
- `Papers.arxiv_2607_18087.erratum_sec6_gt_succ_impossible`,
  `Papers.arxiv_2607_18087.erratum_sec6_five_three_impossible`: nonexistence of
  $\mathrm{TD}_1(\kappa, \lambda)$ whenever `2 ≤ λ` and `λ + 1 < κ` (e.g. `(κ, λ) = (5, 3)`).
- `Papers.arxiv_2607_18087.erratum_sec6_fails_of_five_le_odd`,
  `Papers.arxiv_2607_18087.erratum_sec6_twentyfive_five_five_fails`: disproof of the uniform
  Step 2 shift for all odd `κ ≥ 5`, odd `λ ≥ 3`, and every fixed row `i₀ : Fin κ`, including
  `(25, 5, 5)` where `TD_1(5, 5)` exists.
- `Papers.arxiv_2607_18087.illus61Groups`, `Papers.arxiv_2607_18087.illus61Blocks`,
  `Papers.arxiv_2607_18087.erratum_sec6_illus61_fails`: exact formalization of the printed
  `(27, 3, 9)` Illustration 6.1 blocks and verification that `{0, 26}` lies in `4` blocks while
  `{0, 2}` lies in `0` blocks.
- `Papers.arxiv_2607_18087.section6_card_blocks_three_odd`,
  `Papers.arxiv_2607_18087.section6_isTransversalDesign_three_odd`,
  `Papers.arxiv_2607_18087.illus61_repaired_isTransversalDesign`: sharp theorem proving that
  Section 6 Step 2 produces a genuine $\mathrm{TD}_1(3, \lambda)$ with `λ^2` blocks for every
  odd `λ` (and specifically repairs Illustration 6.1 to a $\mathrm{TD}_1(3, 9)$).
- `Papers.arxiv_2607_18087.repairedColGrid`,
  `Papers.arxiv_2607_18087.repairedStep2Family`,
  `Papers.arxiv_2607_18087.repairedTDBlocks`,
  `Papers.arxiv_2607_18087.repairedStep2_isZModMBPD`,
  `Papers.arxiv_2607_18087.repairedTDBlocks_isTransversalDesign`,
  `Papers.arxiv_2607_18087.repairedTDBlocks_isTransversalDesign_of_prime`: general higher-`κ`
  paired-slope repair yielding $\mathrm{TD}_1(\kappa, \lambda)$ with `λ^2` blocks for all odd
  `κ ≥ 3` and odd `λ` coprime to `1, ..., κ - 1` (e.g. prime `λ ≥ κ`).

## Source correspondence

- `main.tex` (`arXiv:2607.18087`, Section 6, lines 2154–2221):
  - Step 1 & Step 2 (`main.tex` lines 2161–2192): `section6ColBlock`, `section6Step2Family`,
    `section6Blocks`, `section6_step2_isZModMBPD`, `section6_isTransversalDesign_three_odd`.
  - Illustration 6.1 (`main.tex` lines 2201–2221): `illus61Groups`, `illus61Families`,
    `illus61Blocks`, `erratum_sec6_illus61_fails`, `illus61_repaired_isTransversalDesign`.

## Formalization Notes

- Section 6 (`main.tex` lines 2154–2192) claims that applying Proposition 5.14 (`A₁`-fixing
  uniform shift `+ ℓ * κ` on `ℬ \ A₁` for `ℓ ∈ [1, λ]`) produces a `TD(κ, λ)` for all odd
  `κ, λ`. This fails in three regimes (`Erratum E6`):
  1. When `κ > λ + 1` (e.g. `(15, 5, 3)`), no `TD_1(κ, λ)` exists at all
     (`erratum_sec6_gt_succ_impossible`, `erratum_sec6_five_three_impossible`).
  2. Whenever `κ ≥ 5` and `λ ≥ 3` are odd (even when `κ = λ = 5` and `TD_1(5, 5)` exists), any
     fixed row `A_{i₀}` leaves at least two unfixed rows shifting by the same sign, producing a
     transverse pair in `λ > 1` blocks (`erratum_sec6_fails_of_five_le_odd`,
     `erratum_sec6_twentyfive_five_five_fails`).
  3. The printed `(27, 3, 9)` tables in Illustration 6.1 (`main.tex` lines 2210–2219) cycle the
     `A₃` entries with period `3` rather than `9`, placing `{0, 26}` in `4` blocks and `{0, 2}`
     in `0` blocks (`erratum_sec6_illus61_fails`).
  Repaired Proposition 5.14 yields `TD_1(3, λ)` for every odd `λ` (including repaired `(27, 3, 9)`
  Illustration 6.1), and shifting each row `i` cyclically by `i * ℓ (mod λ)` yields
  `TD_1(κ, λ)` for all odd `κ, λ` with `Nat.Coprime d λ` for all `0 < d < κ`.
-/

public section

open Finset

namespace Papers.arxiv_2607_18087

/-! ### Common Modular Arithmetic Helpers on `oddZModSMR` -/

private lemma int_mul_cast_zmod_eq_iff {κ lam : ℕ} (hκ : 0 < κ) (_hlam : 0 < lam)
    (a b : ℤ) :
    ((a * (κ : ℤ) : ℤ) : ZMod (κ * lam)) = ((b * (κ : ℤ) : ℤ) : ZMod (κ * lam)) ↔
      (a : ZMod lam) = (b : ZMod lam) := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (a : ZMod lam))]
  have h1 : (((a * (κ : ℤ) : ℤ) : ZMod (κ * lam)) - ((b * (κ : ℤ) : ℤ) : ZMod (κ * lam))) =
      (((a - b) * (κ : ℤ) : ℤ) : ZMod (κ * lam)) := by
    push_cast; ring
  have h2 : ((a : ZMod lam) - (b : ZMod lam)) = (((a - b : ℤ) : ZMod lam)) := by
    push_cast; rfl
  rw [h1, h2, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hk_ne : (κ : ℤ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'
  calc (((κ * lam : ℕ) : ℤ) ∣ (a - b) * (κ : ℤ))
      ↔ ((κ : ℤ) * (lam : ℤ) ∣ (κ : ℤ) * (a - b)) := by push_cast; rw [mul_comm (a - b)]
    _ ↔ ((lam : ℤ) ∣ a - b) := Int.mul_dvd_mul_iff_left hk_ne

private lemma mod_mul_cast_zmod_eq {κ lam : ℕ} (a : ℕ) :
    (((a % lam * κ : ℕ) : ZMod (κ * lam))) = ((a * κ : ℕ) : ZMod (κ * lam)) := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  have h0 : (((a / lam * (κ * lam) : ℕ) : ZMod (κ * lam))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hnat : a * κ = a / lam * (κ * lam) + a % lam * κ := by
    calc a * κ = (lam * (a / lam) + a % lam) * κ := by rw [Nat.div_add_mod a lam]
      _ = (a / lam) * (κ * lam) + a % lam * κ := by ring
  rw [hnat, Nat.cast_add, h0, zero_add]

private lemma oddZModSMR_mem_row_iff {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (i₀ i : Fin κ) (j : Fin lam) :
    Additive.oddZModSMR κ lam i j ∈ Finset.univ.image (Additive.oddZModSMR κ lam i₀) ↔
      i = i₀ := by
  have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam).bijective
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j', hj'⟩
    exact (Prod.mk.inj (hbij.1 (a₁ := (i₀, j')) (a₂ := (i, j)) hj')).1.symm
  · rintro rfl
    exact ⟨j, rfl⟩

/-! ### Section 6 Step 1 & Step 2 Block Families -/

/-- Individual column block `B_{ℓ, j}` obtained from `oddZModMBPD hκ hlam` by fixing row `i₀`
and shifting elements outside row `i₀` by `+ ℓ * κ (mod κ * λ)`. -/
def section6ColBlock (κ lam : ℕ) (i₀ : Fin κ) (ℓ : ℕ) (j : Fin lam) :
    Finset (ZMod (κ * lam)) :=
  Finset.univ.image fun i : Fin κ ↦
    if i = i₀ then Additive.oddZModSMR κ lam i j
    else Additive.oddZModSMR κ lam i j + (ℓ * κ : ZMod (κ * lam))

/-- The `ℓ`-th shifted column-block family `(X, 𝒜, ℬ_ℓ)` in Section 6 Step 2, using repaired
Proposition 5.14 (`oddZModMBPD_shift`) with fixed row block `A_{i₀}`. -/
def section6Step2Family (κ lam : ℕ) (hκ : Odd κ) (hlam : Odd lam)
    (i₀ : Fin κ) (ℓ : ℕ) : Finset (Finset (ZMod (κ * lam))) :=
  let M := oddZModMBPD hκ hlam
  let A₀ : Finset (ZMod (κ * lam)) := Finset.univ.image (Additive.oddZModSMR κ lam i₀)
  M.colBlocks.image fun B ↦
    (B ∩ A₀) ∪ (B \ A₀).image (fun x ↦ x + (ℓ * κ : ZMod (κ * lam)))

/-- Combined block collection `mathscrB = ⋃_{ℓ ∈ [1, λ]} ℬ_ℓ` of Section 6 Step 2. -/
def section6Blocks (κ lam : ℕ) (hκ : Odd κ) (hlam : Odd lam) (i₀ : Fin κ) :
    Finset (Finset (ZMod (κ * lam))) :=
  (Finset.Icc 1 lam).biUnion fun ℓ ↦ section6Step2Family κ lam hκ hlam i₀ ℓ

private lemma shift_colBlock_eq_section6ColBlock {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (i₀ : Fin κ) (ℓ : ℕ) (j : Fin lam) :
    let A₀ : Finset (ZMod (κ * lam)) := Finset.univ.image (Additive.oddZModSMR κ lam i₀)
    let B : Finset (ZMod (κ * lam)) :=
      Finset.univ.image fun i : Fin κ ↦ Additive.oddZModSMR κ lam i j
    ((B ∩ A₀) ∪ (B \ A₀).image (fun x ↦ x + (ℓ * κ : ZMod (κ * lam)))) =
      section6ColBlock κ lam i₀ ℓ j := by
  intro A₀ B
  ext y
  simp only [mem_union, mem_inter, mem_sdiff, mem_image, mem_univ, true_and,
    section6ColBlock, B]
  constructor
  · rintro (⟨⟨i, rfl⟩, hyA⟩ | ⟨x, ⟨⟨i, rfl⟩, hxA⟩, rfl⟩)
    · have hi : i = i₀ := (oddZModSMR_mem_row_iff hκ hlam i₀ i j).mp hyA
      exact ⟨i, by simp [hi]⟩
    · have hne : i ≠ i₀ := fun h ↦ hxA ((oddZModSMR_mem_row_iff hκ hlam i₀ i j).mpr h)
      exact ⟨i, by simp [hne]⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      left
      simp only [↓reduceIte]
      exact ⟨⟨i, rfl⟩, (oddZModSMR_mem_row_iff hκ hlam i i j).mpr rfl⟩
    · right
      simp only [hi, ↓reduceIte]
      exact ⟨Additive.oddZModSMR κ lam i j,
        ⟨⟨i, rfl⟩, fun hm ↦ hi ((oddZModSMR_mem_row_iff hκ hlam i₀ i j).mp hm)⟩, rfl⟩

/-- Explicit column characterization of `section6Step2Family κ lam hκ hlam i₀ ℓ`. -/
lemma section6Step2Family_eq_image_fin {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (i₀ : Fin κ) (ℓ : ℕ) :
    section6Step2Family κ lam hκ hlam i₀ ℓ =
      Finset.univ.image (section6ColBlock κ lam i₀ ℓ) := by
  dsimp only [section6Step2Family]
  rw [oddZModMBPD_colBlocks, Finset.image_image]
  exact Finset.image_congr fun j _ ↦ shift_colBlock_eq_section6ColBlock hκ hlam i₀ ℓ j

private lemma section6Step2Family_lam_eq_zero {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (i₀ : Fin κ) :
    section6Step2Family κ lam hκ hlam i₀ lam = section6Step2Family κ lam hκ hlam i₀ 0 := by
  have hzero : ((lam * κ : ℕ) : ZMod (κ * lam)) = 0 := by
    rw [Nat.mul_comm lam κ, ZMod.natCast_self]
  have h0 : ((0 * κ : ℕ) : ZMod (κ * lam)) = 0 := by simp
  dsimp only [section6Step2Family]
  refine Finset.image_congr fun B _ ↦ ?_
  have hlam' : (lam : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) = 0 := by
    simpa [Nat.cast_mul] using hzero
  have h0' : (0 : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) = 0 := by simp
  simp [hlam', h0']

/-- Every `ℬ_ℓ` (`ℓ : ℕ`) in Section 6 Step 2 forms a valid `(κ * λ, κ, λ)`-MBPD paired with the
fixed row partition `(oddZModMBPD hκ hlam).rowBlocks`. -/
theorem section6_step2_isZModMBPD {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (i₀ : Fin κ) (ℓ : ℕ) :
    IsZModMBPD (κ * lam) κ lam (oddZModMBPD hκ hlam).rowBlocks
      (section6Step2Family κ lam hκ hlam i₀ ℓ) :=
  (oddZModMBPD_shift hκ hlam i₀ ℓ).2

/-- Reindexing `section6Blocks` (`ℓ ∈ [1, λ]`) over `Fin lam`. -/
lemma section6Blocks_eq_biUnion_fin {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) (i₀ : Fin κ) :
    section6Blocks κ lam hκ hlam i₀ =
      (Finset.univ : Finset (Fin lam)).biUnion
        fun ℓ ↦ section6Step2Family κ lam hκ hlam i₀ ℓ.1 := by
  ext B
  simp only [section6Blocks, mem_biUnion, mem_Icc, mem_univ, true_and]
  constructor
  · rintro ⟨ℓ, ⟨h1, hle⟩, hB⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [section6Step2Family_lam_eq_zero] at hB
      exact ⟨⟨0, hlam.pos⟩, hB⟩
    · exact ⟨⟨ℓ, hlt⟩, hB⟩
  · rintro ⟨ℓ, hB⟩
    by_cases h0 : ℓ.1 = 0
    · refine ⟨lam, ⟨hlam.pos, le_rfl⟩, ?_⟩
      rw [section6Step2Family_lam_eq_zero]
      rwa [show ℓ = ⟨0, hlam.pos⟩ from Fin.ext h0] at hB
    · exact ⟨ℓ.1, ⟨Nat.pos_of_ne_zero h0, ℓ.isLt.le⟩, hB⟩

/-- Membership characterization of `section6Blocks` in terms of `(ℓ, j) : Fin lam × Fin lam`. -/
lemma mem_section6Blocks_iff {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) (i₀ : Fin κ)
    {B : Finset (ZMod (κ * lam))} :
    B ∈ section6Blocks κ lam hκ hlam i₀ ↔
      ∃ ℓ j : Fin lam, B = section6ColBlock κ lam i₀ ℓ.1 j := by
  rw [section6Blocks_eq_biUnion_fin]
  simp only [mem_biUnion, mem_univ, true_and, section6Step2Family_eq_image_fin, mem_image]
  constructor
  · rintro ⟨ℓ, j, rfl⟩; exact ⟨ℓ, j, rfl⟩
  · rintro ⟨ℓ, j, rfl⟩; exact ⟨ℓ, j, rfl⟩

/-! ### Erratum E6: Counterexamples to the Unrestricted Section 6 Construction -/

/-- **Erratum E6 (Part 1, parameter impossibility)**: whenever `2 ≤ λ` and `λ + 1 < κ`, even
though `oddZModMBPD hκ hlam` is a valid `(κ * λ, κ, λ)`-MBPD, no transversal design
$\mathrm{TD}_1(\kappa, \lambda)$ can exist on `ZMod (κ * λ)`. -/
theorem erratum_sec6_gt_succ_impossible {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (hlam2 : 2 ≤ lam) (hgt : lam + 1 < κ) (i₀ : Fin κ) :
    IsZModMBPD (κ * lam) κ lam
        (oddZModMBPD hκ hlam).rowBlocks (oddZModMBPD hκ hlam).colBlocks ∧
      (¬ ∃ groups blocks : Finset (Finset (ZMod (κ * lam))),
        BlockDesign.IsTransversalDesign κ lam 1 groups blocks) ∧
      ¬ BlockDesign.IsTransversalDesign κ lam 1
        (oddZModMBPD hκ hlam).rowBlocks (section6Blocks κ lam hκ hlam i₀) := by
  have hno := BlockDesign.not_exists_isTransversalDesign_index_one_of_gt
    (X := ZMod (κ * lam)) hlam2 hgt
  refine ⟨(oddZModMBPD hκ hlam).isZModMBPD, hno, fun htd ↦ hno ⟨_, _, htd⟩⟩

/-- **Erratum E6 (concrete `(15, 5, 3)` counterexample)**: `oddZModMBPD` produces a valid
`(15, 5, 3)`-MBPD, yet no $\mathrm{TD}_1(5, 3)$ exists on `ZMod 15`. -/
theorem erratum_sec6_five_three_impossible (i₀ : Fin 5) :
    let h5 : Odd 5 := ⟨2, rfl⟩
    let h3 : Odd 3 := ⟨1, rfl⟩
    IsZModMBPD 15 5 3 (oddZModMBPD h5 h3).rowBlocks (oddZModMBPD h5 h3).colBlocks ∧
      (¬ ∃ groups blocks : Finset (Finset (ZMod 15)),
        BlockDesign.IsTransversalDesign 5 3 1 groups blocks) ∧
      ¬ BlockDesign.IsTransversalDesign 5 3 1
        (oddZModMBPD h5 h3).rowBlocks (section6Blocks 5 3 h5 h3 i₀) := by
  intro h5 h3
  have hno := BlockDesign.not_exists_isTransversalDesign_five_three_one
  refine ⟨(oddZModMBPD h5 h3).isZModMBPD, hno, fun htd ↦ hno ⟨_, _, htd⟩⟩

/-- **Erratum E6 (Part 2, failure for all odd `κ ≥ 5`, `λ ≥ 3`, and every fixed row `i₀`)**:
even when $\mathrm{TD}_1(\kappa, \lambda)$ exists, fixing any single row `A_{i₀}` leaves at least
two rows on the same side of `(κ - 1)/2` shifting identically by `+ ℓ * κ`, forcing a
transverse pair of points to lie in at least `λ ≥ 3` blocks of `section6Blocks`. -/
theorem erratum_sec6_fails_of_five_le_odd {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (hκ5 : 5 ≤ κ) (hlam3 : 3 ≤ lam) (i₀ : Fin κ) :
    ¬ BlockDesign.IsTransversalDesign κ lam 1
      (oddZModMBPD hκ hlam).rowBlocks (section6Blocks κ lam hκ hlam i₀) := by
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ.pos hlam.pos).ne'⟩
  have h15 : 15 ≤ κ * lam := by nlinarith
  have hM := (oddZModMBPD hκ hlam).isZModMBPD
  have hhalf : 2 ≤ (κ - 1) / 2 := by omega
  have hcol_inj_row : ∀ (ℓ₁ ℓ₂ j₁ j₂ : Fin lam),
      section6ColBlock κ lam i₀ ℓ₁.1 j₁ = section6ColBlock κ lam i₀ ℓ₂.1 j₂ → j₁ = j₂ := by
    intro ℓ₁ ℓ₂ j₁ j₂ hblk
    have hmem : Additive.oddZModSMR κ lam i₀ j₁ ∈ section6ColBlock κ lam i₀ ℓ₂.1 j₂ := by
      rw [← hblk]
      simp only [section6ColBlock, mem_image, mem_univ, true_and]
      exact ⟨i₀, by simp⟩
    simp only [section6ColBlock, mem_image, mem_univ, true_and] at hmem
    obtain ⟨i', hi'⟩ := hmem
    by_cases hi_eq : i' = i₀
    · subst hi_eq
      simp only [↓reduceIte] at hi'
      have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam).bijective
      exact (Prod.mk.inj (hbij.1 hi')).2.symm
    · simp only [hi_eq, ↓reduceIte] at hi'
      have hrange : Additive.oddZModSMR κ lam i₀ j₁ ∈
          Set.range (Additive.oddZModSMR κ lam i') := by
        rw [← hi']
        refine (Additive.add_mul_mem_range_oddZModSMR_iff hκ hlam i' ℓ₂.1).mpr ?_
        exact ⟨j₂, rfl⟩
      obtain ⟨j', hj'⟩ := hrange
      have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam).bijective
      exact False.elim (hi_eq (Prod.mk.inj (hbij.1 hj')).1)
  intro htd
  by_cases hi₀ : i₀.1 ≠ 1 ∧ i₀.1 ≠ 2
  · let i₁ : Fin κ := ⟨1, by omega⟩
    let i₂ : Fin κ := ⟨2, by omega⟩
    have hi₁_ne : i₁ ≠ i₀ := fun h ↦ hi₀.1 (congrArg Fin.val h).symm
    have hi₂_ne : i₂ ≠ i₀ := fun h ↦ hi₀.2 (congrArg Fin.val h).symm
    let x : ZMod (κ * lam) := (1 : ZMod (κ * lam))
    let y : ZMod (κ * lam) := (2 : ZMod (κ * lam))
    have h1val : x.val = 1 := by
      dsimp [x]; rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    have h2val : y.val = 2 := by
      dsimp [y]; rw [← Nat.cast_two, ZMod.val_natCast_of_lt (by omega)]
    have hxy : x ≠ y := fun h ↦ by have hv := congrArg ZMod.val h; omega
    have hx_mod : x.val % κ = 1 := by rw [h1val, Nat.mod_eq_of_lt (by omega)]
    have hy_mod : y.val % κ = 2 := by rw [h2val, Nat.mod_eq_of_lt (by omega)]
    have hnoG : ∀ G ∈ (oddZModMBPD hκ hlam).rowBlocks, ¬ (x ∈ G ∧ y ∈ G) := by
      intro G hG ⟨hxG, hyG⟩
      rw [oddZModMBPD_rowBlocks, mem_image] at hG
      obtain ⟨s, _, rfl⟩ := hG
      simp only [mem_image, mem_univ, true_and] at hxG hyG
      have hxs : x.val % κ = s.1 :=
        (Additive.mem_range_oddZModSMR_iff_mod hκ hlam s).mp hxG
      have hys : y.val % κ = s.1 :=
        (Additive.mem_range_oddZModSMR_iff_mod hκ hlam s).mp hyG
      omega
    let jfun : Fin lam → Fin lam := fun ℓ ↦ ⟨(lam - ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩
    have hjfun_inj : Function.Injective jfun := by
      intro ℓ₁ ℓ₂ heq
      have hval := congrArg Fin.val heq
      change (lam - ℓ₁.1) % lam = (lam - ℓ₂.1) % lam at hval
      apply Fin.ext
      by_cases h1 : ℓ₁.1 = 0 <;> by_cases h2 : ℓ₂.1 = 0
      · rw [h1, h2]
      · have : (lam - ℓ₁.1) % lam = 0 := by simp [h1]
        have : (lam - ℓ₂.1) % lam = lam - ℓ₂.1 := Nat.mod_eq_of_lt (by have := ℓ₂.isLt; omega)
        have := ℓ₂.isLt; omega
      · have : (lam - ℓ₂.1) % lam = 0 := by simp [h2]
        have : (lam - ℓ₁.1) % lam = lam - ℓ₁.1 := Nat.mod_eq_of_lt (by have := ℓ₁.isLt; omega)
        have := ℓ₁.isLt; omega
      · have h1m : (lam - ℓ₁.1) % lam = lam - ℓ₁.1 :=
          Nat.mod_eq_of_lt (by have := ℓ₁.isLt; omega)
        have h2m : (lam - ℓ₂.1) % lam = lam - ℓ₂.1 :=
          Nat.mod_eq_of_lt (by have := ℓ₂.isLt; omega)
        have := ℓ₁.isLt; have := ℓ₂.isLt; omega
    let bfun : Fin lam → Finset (ZMod (κ * lam)) := fun ℓ ↦
      section6ColBlock κ lam i₀ ℓ.1 (jfun ℓ)
    have hbfun_inj : Function.Injective bfun := fun ℓ₁ ℓ₂ heq ↦
      hjfun_inj (hcol_inj_row ℓ₁ ℓ₂ (jfun ℓ₁) (jfun ℓ₂) heq)
    have hbfun_mem : ∀ ℓ : Fin lam,
        bfun ℓ ∈ (section6Blocks κ lam hκ hlam i₀).filter (fun B ↦ x ∈ B ∧ y ∈ B) := by
      intro ℓ
      have hj_mul : (((jfun ℓ).1 + ℓ.1 : ℕ) : ZMod (κ * lam)) * (κ : ZMod (κ * lam)) = 0 := by
        have hmod0 : ((jfun ℓ).1 + ℓ.1) % lam = 0 := by
          dsimp [jfun]
          by_cases h0 : ℓ.1 = 0
          · simp [h0]
          · have hlt := ℓ.isLt
            have hsub_lt : lam - ℓ.1 < lam := by omega
            rw [Nat.mod_eq_of_lt hsub_lt, show lam - ℓ.1 + ℓ.1 = lam by omega, Nat.mod_self]
        rw [← Nat.cast_mul, ← mod_mul_cast_zmod_eq (κ := κ) (lam := lam) ((jfun ℓ).1 + ℓ.1),
          hmod0]
        simp
      have hx_in : x ∈ bfun ℓ := by
        simp only [bfun, section6ColBlock, mem_image, mem_univ, true_and]
        refine ⟨i₁, ?_⟩
        simp only [hi₁_ne, ↓reduceIte]
        rw [Additive.oddZModSMR_of_le_half (by simp [i₁]) (by simp [i₁]; omega)]
        calc ((i₁.1 : ZMod (κ * lam)) + ((jfun ℓ).1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam))) +
              ((ℓ.1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam)))
            = (1 : ZMod (κ * lam)) +
                ((((jfun ℓ).1 + ℓ.1 : ℕ) : ZMod (κ * lam)) * (κ : ZMod (κ * lam))) := by
              push_cast [i₁]; ring
          _ = x := by rw [hj_mul, add_zero]
      have hy_in : y ∈ bfun ℓ := by
        simp only [bfun, section6ColBlock, mem_image, mem_univ, true_and]
        refine ⟨i₂, ?_⟩
        simp only [hi₂_ne, ↓reduceIte]
        rw [Additive.oddZModSMR_of_le_half (by simp [i₂]) (by simp [i₂]; omega)]
        calc ((i₂.1 : ZMod (κ * lam)) + ((jfun ℓ).1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam))) +
              ((ℓ.1 : ZMod (κ * lam)) * (κ : ZMod (κ * lam)))
            = (2 : ZMod (κ * lam)) +
                ((((jfun ℓ).1 + ℓ.1 : ℕ) : ZMod (κ * lam)) * (κ : ZMod (κ * lam))) := by
              push_cast [i₂]; ring
          _ = y := by rw [hj_mul, add_zero]
      exact mem_filter.mpr ⟨(mem_section6Blocks_iff hκ hlam i₀).mpr ⟨ℓ, jfun ℓ, rfl⟩,
        hx_in, hy_in⟩
    have hcard_le : lam ≤
        #((section6Blocks κ lam hκ hlam i₀).filter (fun B ↦ x ∈ B ∧ y ∈ B)) := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ) bfun
        (fun ℓ _ ↦ hbfun_mem ℓ) (fun ℓ₁ _ ℓ₂ _ h ↦ hbfun_inj h)
      simpa using this
    have hcard_eq := htd.card_filter_pair_eq hxy hnoG
    omega
  · push Not at hi₀
    have hi0_lt : i₀.1 = 1 ∨ i₀.1 = 2 := by
      by_cases h1 : i₀.1 = 1
      · exact Or.inl h1
      · exact Or.inr (hi₀ h1)
    let i₁ : Fin κ := ⟨κ - 2, by omega⟩
    let i₂ : Fin κ := ⟨κ - 1, by omega⟩
    have hhalf1 : (κ - 1) / 2 < i₁.1 := by dsimp [i₁]; omega
    have hhalf2 : (κ - 1) / 2 < i₂.1 := by dsimp [i₂]; omega
    have hi₁_ne : i₁ ≠ i₀ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [i₁] at hv
      rcases hi0_lt with h1 | h2 <;> omega
    have hi₂_ne : i₂ ≠ i₀ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [i₂] at hv
      rcases hi0_lt with h1 | h2 <;> omega
    let x : ZMod (κ * lam) := (-2 : ZMod (κ * lam))
    let y : ZMod (κ * lam) := (-1 : ZMod (κ * lam))
    have hxy : x ≠ y := by
      intro h
      have h1 : (1 : ZMod (κ * lam)) = 0 := by
        calc (1 : ZMod (κ * lam)) = (-1 : ZMod (κ * lam)) - (-2 : ZMod (κ * lam)) := by ring
          _ = y - x := rfl
          _ = 0 := by rw [h, sub_self]
      have hv := congrArg ZMod.val h1
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    have hx_row : x = Additive.oddZModSMR κ lam i₁ ⟨0, hlam.pos⟩ := by
      rw [Additive.oddZModSMR_of_gt_half hhalf1]
      have hsub : κ - i₁.1 = 2 := by dsimp [i₁]; omega
      simp [hsub, x]
    have hy_row : y = Additive.oddZModSMR κ lam i₂ ⟨0, hlam.pos⟩ := by
      rw [Additive.oddZModSMR_of_gt_half hhalf2]
      have hsub : κ - i₂.1 = 1 := by dsimp [i₂]; omega
      simp [hsub, y]
    have hnoG : ∀ G ∈ (oddZModMBPD hκ hlam).rowBlocks, ¬ (x ∈ G ∧ y ∈ G) := by
      intro G hG ⟨hxG, hyG⟩
      rw [oddZModMBPD_rowBlocks, mem_image] at hG
      obtain ⟨s, _, rfl⟩ := hG
      simp only [mem_image, mem_univ, true_and] at hxG hyG
      rw [hx_row] at hxG
      rw [hy_row] at hyG
      have hs₁ := (oddZModSMR_mem_row_iff hκ hlam s i₁ ⟨0, hlam.pos⟩).mp (by
        simp [mem_image, hxG])
      have hs₂ := (oddZModSMR_mem_row_iff hκ hlam s i₂ ⟨0, hlam.pos⟩).mp (by
        simp [mem_image, hyG])
      have hi_eq : i₁ = i₂ := hs₁.trans hs₂.symm
      have hv := congrArg Fin.val hi_eq
      dsimp [i₁, i₂] at hv
      omega
    let bfun : Fin lam → Finset (ZMod (κ * lam)) := fun ℓ ↦
      section6ColBlock κ lam i₀ ℓ.1 ℓ
    have hbfun_inj : Function.Injective bfun := fun ℓ₁ ℓ₂ heq ↦
      hcol_inj_row ℓ₁ ℓ₂ ℓ₁ ℓ₂ heq
    have hbfun_mem : ∀ ℓ : Fin lam,
        bfun ℓ ∈ (section6Blocks κ lam hκ hlam i₀).filter (fun B ↦ x ∈ B ∧ y ∈ B) := by
      intro ℓ
      have hx_in : x ∈ bfun ℓ := by
        simp only [bfun, section6ColBlock, mem_image, mem_univ, true_and]
        refine ⟨i₁, ?_⟩
        simp only [hi₁_ne, ↓reduceIte]
        rw [Additive.oddZModSMR_of_gt_half hhalf1]
        have hsub : κ - i₁.1 = 2 := by dsimp [i₁]; omega
        rw [hsub]
        push_cast
        ring
      have hy_in : y ∈ bfun ℓ := by
        simp only [bfun, section6ColBlock, mem_image, mem_univ, true_and]
        refine ⟨i₂, ?_⟩
        simp only [hi₂_ne, ↓reduceIte]
        rw [Additive.oddZModSMR_of_gt_half hhalf2]
        have hsub : κ - i₂.1 = 1 := by dsimp [i₂]; omega
        rw [hsub]
        push_cast
        ring
      exact mem_filter.mpr ⟨(mem_section6Blocks_iff hκ hlam i₀).mpr ⟨ℓ, ℓ, rfl⟩,
        hx_in, hy_in⟩
    have hcard_le : lam ≤
        #((section6Blocks κ lam hκ hlam i₀).filter (fun B ↦ x ∈ B ∧ y ∈ B)) := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ) bfun
        (fun ℓ _ ↦ hbfun_mem ℓ) (fun ℓ₁ _ ℓ₂ _ h ↦ hbfun_inj h)
      simpa using this
    have hcard_eq := htd.card_filter_pair_eq hxy hnoG
    omega

/-- **Erratum E6 (concrete `(25, 5, 5)` witness)**: a genuine $\mathrm{TD}_1(5, 5)$ exists on
`ZMod 25` (via the affine plane over `ZMod 5`), yet Section 6 fails to construct a
$\mathrm{TD}_1(5, 5)$ for every choice of fixed row block `i₀ : Fin 5`. -/
theorem erratum_sec6_twentyfive_five_five_fails :
    (∃ groups blocks : Finset (Finset (ZMod 25)),
      BlockDesign.IsTransversalDesign 5 5 1 groups blocks) ∧
    ∀ i₀ : Fin 5, ¬ BlockDesign.IsTransversalDesign 5 5 1
      (oddZModMBPD (⟨2, rfl⟩ : Odd 5) (⟨2, rfl⟩ : Odd 5)).rowBlocks
      (section6Blocks 5 5 ⟨2, rfl⟩ ⟨2, rfl⟩ i₀) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : ZMod 5 × ZMod 5 ≃ ZMod 25 := Fintype.equivOfCardEq (by decide)
  refine ⟨⟨_, _, (BlockDesign.isTransversalDesign_affineTD (ZMod 5)).map e⟩, fun i₀ ↦ ?_⟩
  exact erratum_sec6_fails_of_five_le_odd ⟨2, rfl⟩ ⟨2, rfl⟩ le_rfl (by omega) i₀

/-! ### Illustration 6.1 Concrete `(27, 3, 9)` Tables and Disproof -/

/-- The `3` groups of cardinality `9` displayed in Illustration 6.1 (`main.tex` lines 2204–2206). -/
@[expose] def illus61Groups : Finset (Finset (ZMod 27)) :=
  {{0, 3, 6, 9, 12, 15, 18, 21, 24},
   {1, 4, 7, 10, 13, 16, 19, 22, 25},
   {26, 23, 20, 17, 14, 11, 8, 5, 2}}

/-- The `9` printed block families `ℬ_1, ..., ℬ_9` of Illustration 6.1
(`main.tex` lines 2210–2218), indexed by `Fin 9`. -/
@[expose] def illus61Families : Fin 9 → Finset (Finset (ZMod 27))
  | 0 => {{0, 1, 26}, {3, 4, 23}, {6, 7, 20}, {9, 10, 17}, {12, 13, 14},
          {15, 16, 11}, {18, 19, 8}, {21, 22, 5}, {24, 25, 2}}
  | 1 => {{0, 4, 17}, {3, 7, 14}, {6, 10, 11}, {9, 13, 8}, {12, 16, 5},
          {15, 19, 2}, {18, 22, 26}, {21, 25, 23}, {24, 1, 20}}
  | 2 => {{0, 7, 26}, {3, 10, 23}, {6, 13, 20}, {9, 16, 17}, {12, 19, 14},
          {15, 22, 11}, {18, 25, 8}, {21, 1, 5}, {24, 4, 2}}
  | 3 => {{0, 10, 8}, {3, 13, 5}, {6, 16, 2}, {9, 19, 26}, {12, 22, 23},
          {15, 25, 20}, {18, 1, 17}, {21, 4, 14}, {24, 7, 11}}
  | 4 => {{0, 13, 17}, {3, 16, 14}, {6, 19, 11}, {9, 22, 8}, {12, 25, 5},
          {15, 1, 2}, {18, 4, 26}, {21, 7, 23}, {24, 10, 20}}
  | 5 => {{0, 16, 26}, {3, 19, 23}, {6, 22, 20}, {9, 25, 17}, {12, 1, 14},
          {15, 4, 11}, {18, 7, 8}, {21, 10, 5}, {24, 13, 2}}
  | 6 => {{0, 19, 8}, {3, 22, 5}, {6, 25, 2}, {9, 1, 26}, {12, 4, 23},
          {15, 7, 20}, {18, 10, 17}, {21, 13, 14}, {24, 16, 11}}
  | 7 => {{0, 22, 17}, {3, 25, 14}, {6, 1, 11}, {9, 4, 8}, {12, 7, 5},
          {15, 10, 2}, {18, 13, 26}, {21, 16, 23}, {24, 19, 20}}
  | 8 => {{0, 25, 26}, {3, 1, 23}, {6, 4, 20}, {9, 7, 17}, {12, 10, 14},
          {15, 13, 11}, {18, 16, 8}, {21, 19, 5}, {24, 22, 2}}

/-- The printed block union `mathscrB = ⋃_{i=1}^9 ℬ_i` of Illustration 6.1. -/
@[expose] def illus61Blocks : Finset (Finset (ZMod 27)) :=
  Finset.univ.biUnion illus61Families

private def illus61Offset : Fin 9 → ℕ
  | 0 => 0 | 1 => 3 | 2 => 0 | 3 => 6 | 4 => 3 | 5 => 0 | 6 => 6 | 7 => 3 | 8 => 0

private def illus61Grid (i : Fin 9) (r : Fin 3) (j : Fin 9) : ZMod 27 :=
  match r.1 with
  | 0 => ((3 * j.1 : ℕ) : ZMod 27)
  | 1 => ((1 + 3 * (j.1 + i.1) : ℕ) : ZMod 27)
  | _ => (26 : ZMod 27) - ((3 * (j.1 + illus61Offset i) : ℕ) : ZMod 27)

private def illus61Block (i j : Fin 9) : Finset (ZMod 27) :=
  Finset.univ.image fun r : Fin 3 ↦ illus61Grid i r j

private lemma illus61Grid_mod_three (i : Fin 9) (r : Fin 3) (j : Fin 9) :
    (illus61Grid i r j).val % 3 = r.1 := by
  revert i r j; decide

private lemma illus61Grid_inj (i : Fin 9) :
    Function.Injective (Function.uncurry (illus61Grid i)) := by
  rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h
  dsimp only [Function.uncurry] at h
  have hr : r₁ = r₂ := Fin.ext (by rw [← illus61Grid_mod_three i r₁ j₁,
    ← illus61Grid_mod_three i r₂ j₂, h])
  subst hr
  have hj : j₁ = j₂ := by revert i r₁ j₁ j₂ h; decide
  exact Prod.ext rfl hj

private lemma illus61Grid_rowBlocks (i : Fin 9) :
    (Finset.univ.image fun r : Fin 3 ↦ Finset.univ.image fun j : Fin 9 ↦ illus61Grid i r j) =
      illus61Groups := by
  have h0 : (Finset.univ.image fun j : Fin 9 ↦ illus61Grid i 0 j) =
      ({0, 3, 6, 9, 12, 15, 18, 21, 24} : Finset (ZMod 27)) := by revert i; decide
  have h1 : (Finset.univ.image fun j : Fin 9 ↦ illus61Grid i 1 j) =
      ({1, 4, 7, 10, 13, 16, 19, 22, 25} : Finset (ZMod 27)) := by revert i; decide
  have h2 : (Finset.univ.image fun j : Fin 9 ↦ illus61Grid i 2 j) =
      ({26, 23, 20, 17, 14, 11, 8, 5, 2} : Finset (ZMod 27)) := by revert i; decide
  ext A
  simp only [mem_image, mem_univ, true_and, illus61Groups, mem_insert, mem_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    fin_cases r
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

private lemma illus61Grid_colBlocks (i : Fin 9) :
    (Finset.univ.image fun j : Fin 9 ↦ Finset.univ.image fun r : Fin 3 ↦ illus61Grid i r j) =
      illus61Families i := by
  have hpt : ∀ j : Fin 9, (Finset.univ.image fun r : Fin 3 ↦ illus61Grid i r j) =
      {illus61Grid i 0 j, illus61Grid i 1 j, illus61Grid i 2 j} := fun j ↦ by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  simp_rw [hpt]
  fin_cases i <;> decide

private lemma illus61Block_injective :
    Function.Injective (fun p : Fin 9 × Fin 9 ↦ illus61Block p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  dsimp only at hEq
  have hmem0 : illus61Grid i₁ 0 j₁ ∈ illus61Block i₂ j₂ := by
    rw [← hEq]; exact mem_image_of_mem _ (mem_univ 0)
  obtain ⟨r₀, _, hr₀⟩ := mem_image.mp hmem0
  have hr₀_eq : r₀ = 0 := by
    apply Fin.ext
    rw [← illus61Grid_mod_three i₂ r₀ j₂, hr₀, illus61Grid_mod_three]
  subst hr₀_eq
  have hj : j₁ = j₂ := by
    have h0' : illus61Grid i₂ 0 j₂ = illus61Grid i₁ 0 j₁ := hr₀
    revert i₁ i₂ j₁ j₂ h0'; decide
  subst hj
  have hmem1 : illus61Grid i₁ 1 j₁ ∈ illus61Block i₂ j₁ := by
    rw [← hEq]; exact mem_image_of_mem _ (mem_univ 1)
  obtain ⟨r₁, _, hr₁⟩ := mem_image.mp hmem1
  have hr₁_eq : r₁ = 1 := by
    apply Fin.ext
    rw [← illus61Grid_mod_three i₂ r₁ j₁, hr₁, illus61Grid_mod_three]
  subst hr₁_eq
  have hi : i₁ = i₂ := by
    have h1' : illus61Grid i₂ 1 j₁ = illus61Grid i₁ 1 j₁ := hr₁
    revert i₁ i₂ j₁ h1'; decide
  exact Prod.ext hi rfl

private lemma illus61Blocks_eq_image :
    illus61Blocks =
      (Finset.univ : Finset (Fin 9 × Fin 9)).image (fun p ↦ illus61Block p.1 p.2) := by
  ext B
  simp only [illus61Blocks, mem_biUnion, mem_univ, true_and, mem_image, Prod.exists]
  constructor
  · rintro ⟨i, hB⟩
    rw [← illus61Grid_colBlocks i, mem_image] at hB
    obtain ⟨j, _, rfl⟩ := hB
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨i, ?_⟩
    rw [← illus61Grid_colBlocks i]
    exact mem_image_of_mem _ (mem_univ j)

private lemma mem_illus61Block_zero_twentySix_iff (i j : Fin 9) :
    ((0 : ZMod 27) ∈ illus61Block i j ∧ (26 : ZMod 27) ∈ illus61Block i j) ↔
      (j = 0 ∧ (i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 8)) := by
  revert i j; decide

private lemma not_mem_illus61Block_zero_two (i j : Fin 9) :
    ¬ ((0 : ZMod 27) ∈ illus61Block i j ∧ (2 : ZMod 27) ∈ illus61Block i j) := by
  revert i j; decide

/-- **Erratum E6 (Part 3, Illustration 6.1)**: each printed family `(illus61Groups, ℬ_i)` is a
valid `(27, 3, 9)`-MBPD and `#illus61Blocks = 81`, yet `{0, 26}` lies in `4` blocks (`ℬ_1, ℬ_3,
ℬ_6, ℬ_9`) and `{0, 2}` lies in `0` blocks, so `(ZMod 27, illus61Groups, illus61Blocks)` is not a
$\mathrm{TD}_1(3, 9)$. -/
theorem erratum_sec6_illus61_fails :
    (∀ i : Fin 9, IsZModMBPD 27 3 9 illus61Groups (illus61Families i)) ∧
      #illus61Blocks = 81 ∧
      #{B ∈ illus61Blocks | (0 : ZMod 27) ∈ B ∧ (26 : ZMod 27) ∈ B} = 4 ∧
      #{B ∈ illus61Blocks | (0 : ZMod 27) ∈ B ∧ (2 : ZMod 27) ∈ B} = 0 ∧
      ¬ BlockDesign.IsTransversalDesign 3 9 1 illus61Groups illus61Blocks := by
  have hmbpd : ∀ i : Fin 9, IsZModMBPD 27 3 9 illus61Groups (illus61Families i) := by
    intro i
    rw [← illus61Grid_rowBlocks i, ← illus61Grid_colBlocks i]
    refine IsZModMBPD.of_grid (by omega) (by omega) rfl (illus61Grid i)
      (illus61Grid_inj i) ?_ ?_
    · revert i; decide
    · revert i; decide
  have hcard81 : #illus61Blocks = 81 := by
    rw [illus61Blocks_eq_image, Finset.card_image_of_injective _ illus61Block_injective,
      card_univ, Fintype.card_prod, Fintype.card_fin]
  have hcard4 : #{B ∈ illus61Blocks | (0 : ZMod 27) ∈ B ∧ (26 : ZMod 27) ∈ B} = 4 := by
    have hfilt : (illus61Blocks.filter fun B ↦ (0 : ZMod 27) ∈ B ∧ (26 : ZMod 27) ∈ B) =
        ({0, 2, 5, 8} : Finset (Fin 9)).image (fun i ↦ illus61Block i 0) := by
      ext B
      simp only [mem_filter, illus61Blocks_eq_image, mem_image, mem_univ, true_and, Prod.exists,
        mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨i, j, rfl⟩, h026⟩
        obtain ⟨rfl, hi⟩ := (mem_illus61Block_zero_twentySix_iff i j).mp h026
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, 0, rfl⟩, (mem_illus61Block_zero_twentySix_iff i 0).mpr ⟨rfl, hi⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦
      (Prod.mk.inj (illus61Block_injective h)).1)]
    decide
  have hcard0 : #{B ∈ illus61Blocks | (0 : ZMod 27) ∈ B ∧ (2 : ZMod 27) ∈ B} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B hB h02
    rw [illus61Blocks_eq_image, mem_image] at hB
    obtain ⟨⟨i, j⟩, _, rfl⟩ := hB
    exact not_mem_illus61Block_zero_two i j h02
  refine ⟨hmbpd, hcard81, hcard4, hcard0, fun htd ↦ ?_⟩
  have hnoG : ∀ G ∈ illus61Groups, ¬ ((0 : ZMod 27) ∈ G ∧ (26 : ZMod 27) ∈ G) := by
    simp only [illus61Groups, mem_insert, mem_singleton]
    rintro G (rfl | rfl | rfl) <;> decide
  have h1 := htd.card_filter_pair_eq (x := (0 : ZMod 27)) (y := (26 : ZMod 27)) (by decide) hnoG
  omega

/-! ### Sharp Repaired Theorem 1: Section 6 Works for `κ = 3` and All Odd `λ` -/

private lemma oddZModSMR_three_eq {lam : ℕ} (i : Fin 3) (t : Fin lam) :
    Additive.oddZModSMR 3 lam i t =
      if i.1 = 0 then (((t.1 : ℤ) * 3 : ℤ) : ZMod (3 * lam))
      else if i.1 = 1 then (1 : ZMod (3 * lam)) + (((t.1 : ℤ) * 3 : ℤ) : ZMod (3 * lam))
      else -(1 : ZMod (3 * lam)) + (((-(t.1 : ℤ) : ℤ) * 3 : ℤ) : ZMod (3 * lam)) := by
  fin_cases i
  · rw [Additive.oddZModSMR_of_val_eq_zero rfl]
    simp
  · rw [Additive.oddZModSMR_of_le_half (by decide) (by decide)]
    simp
  · rw [Additive.oddZModSMR_of_gt_half (by decide)]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub]
    push_cast
    ring

private lemma section6ColBlock_three_mem_iff {lam : ℕ} (hlam : Odd lam)
    (ℓ j : Fin lam) (i : Fin 3) (t : Fin lam) :
    Additive.oddZModSMR 3 lam i t ∈ section6ColBlock 3 lam ⟨0, by omega⟩ ℓ.1 j ↔
      ((i.1 = 0 ∧ (j.1 : ZMod lam) = (t.1 : ZMod lam)) ∨
       (i.1 = 1 ∧ (j.1 : ZMod lam) + (ℓ.1 : ZMod lam) = (t.1 : ZMod lam)) ∨
       (i.1 = 2 ∧ (ℓ.1 : ZMod lam) - (j.1 : ZMod lam) = (-(t.1 : ZMod lam)))) := by
  have h3 : Odd 3 := ⟨1, rfl⟩
  rw [section6ColBlock, mem_image]
  constructor
  · rintro ⟨r, _, hr⟩
    have hr_range : Additive.oddZModSMR 3 lam i t ∈ Set.range (Additive.oddZModSMR 3 lam r) := by
      rw [← hr]
      by_cases hr0 : r = ⟨0, by omega⟩
      · subst hr0; simp [Set.mem_range]
      · simp only [hr0, ↓reduceIte]
        exact (Additive.add_mul_mem_range_oddZModSMR_iff h3 hlam r ℓ.1).mpr ⟨j, rfl⟩
    obtain ⟨t', ht'⟩ := hr_range
    have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR h3 hlam).bijective
    have hri : r = i := (Prod.mk.inj (hbij.1 ht')).1
    subst hri
    rw [oddZModSMR_three_eq r t] at hr
    fin_cases r
    · left
      refine ⟨rfl, ?_⟩
      dsimp only at hr
      rw [oddZModSMR_three_eq] at hr
      simp only [↓reduceIte] at hr
      simpa using (int_mul_cast_zmod_eq_iff (κ := 3) (lam := lam) (by omega) hlam.pos
        j.1 t.1).mp hr
    · right; left
      refine ⟨rfl, ?_⟩
      dsimp only at hr
      rw [oddZModSMR_three_eq] at hr
      have hne0 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by decide
      simp only [hne0, ↓reduceIte] at hr
      have hsub : (((((j.1 : ℤ) + ℓ.1) * 3 : ℤ) : ZMod (3 * lam))) =
          (((t.1 : ℤ) * 3 : ℤ) : ZMod (3 * lam)) := by
        have : (1 : ZMod (3 * lam)) + (((j.1 : ℤ) + ℓ.1) * 3 : ℤ) =
            (1 : ZMod (3 * lam)) + ((t.1 : ℤ) * 3 : ℤ) := by
          calc (1 : ZMod (3 * lam)) + (((j.1 : ℤ) + ℓ.1) * 3 : ℤ)
              = ((1 : ZMod (3 * lam)) + ((j.1 : ℤ) * 3 : ℤ)) + (ℓ.1 * 3 : ZMod (3 * lam)) := by
                push_cast; ring
            _ = (1 : ZMod (3 * lam)) + ((t.1 : ℤ) * 3 : ℤ) := hr
        exact add_left_cancel this
      have hz := (int_mul_cast_zmod_eq_iff (κ := 3) (lam := lam) (by omega) hlam.pos
        (j.1 + ℓ.1) t.1).mp hsub
      simpa [Int.cast_add] using hz
    · right; right
      refine ⟨rfl, ?_⟩
      dsimp only at hr
      rw [oddZModSMR_three_eq] at hr
      have hne0 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by decide
      simp only [hne0, ↓reduceIte] at hr
      have hsub : (((((ℓ.1 : ℤ) - j.1) * 3 : ℤ) : ZMod (3 * lam))) =
          (((-(t.1 : ℤ) : ℤ) * 3 : ℤ) : ZMod (3 * lam)) := by
        have : -(1 : ZMod (3 * lam)) + (((ℓ.1 : ℤ) - j.1) * 3 : ℤ) =
            -(1 : ZMod (3 * lam)) + ((-(t.1 : ℤ) : ℤ) * 3 : ℤ) := by
          calc -(1 : ZMod (3 * lam)) + (((ℓ.1 : ℤ) - j.1) * 3 : ℤ)
              = (-(1 : ZMod (3 * lam)) + ((-(j.1 : ℤ) : ℤ) * 3 : ℤ)) +
                  (ℓ.1 * 3 : ZMod (3 * lam)) := by
                push_cast; ring
            _ = -(1 : ZMod (3 * lam)) + ((-(t.1 : ℤ) : ℤ) * 3 : ℤ) := hr
        exact add_left_cancel this
      have hz := (int_mul_cast_zmod_eq_iff (κ := 3) (lam := lam) (by omega) hlam.pos
        (ℓ.1 - j.1) (-t.1)).mp hsub
      simpa [Int.cast_sub] using hz
  · rintro (⟨hi0, hEq⟩ | ⟨hi1, hEq⟩ | ⟨hi2, hEq⟩)
    · refine ⟨i, mem_univ i, ?_⟩
      have hi : i = ⟨0, by decide⟩ := Fin.ext hi0
      rw [hi, oddZModSMR_three_eq, oddZModSMR_three_eq]
      simp only [↓reduceIte]
      exact (int_mul_cast_zmod_eq_iff (κ := 3) (lam := lam) (by omega) hlam.pos
        j.1 t.1).mpr (by simpa using hEq)
    · refine ⟨i, mem_univ i, ?_⟩
      have hi : i = ⟨1, by decide⟩ := Fin.ext hi1
      have hne0 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      rw [hi, oddZModSMR_three_eq, oddZModSMR_three_eq]
      simp only [hne0, ↓reduceIte]
      have hz : (((j.1 : ℤ) + ℓ.1 : ℤ) : ZMod lam) = ((t.1 : ℤ) : ZMod lam) := by
        simpa [Int.cast_add] using hEq
      have hmul := (int_mul_cast_zmod_eq_iff (κ := 3) (lam := lam) (by omega) hlam.pos
        (j.1 + ℓ.1) t.1).mpr hz
      push_cast at hmul ⊢
      linear_combination hmul
    · refine ⟨i, mem_univ i, ?_⟩
      have hi : i = ⟨2, by decide⟩ := Fin.ext hi2
      have hne0 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      rw [hi, oddZModSMR_three_eq, oddZModSMR_three_eq]
      simp only [hne0, ↓reduceIte]
      have hz : (((ℓ.1 : ℤ) - j.1 : ℤ) : ZMod lam) = ((-(t.1 : ℤ) : ℤ) : ZMod lam) := by
        simpa [Int.cast_sub] using hEq
      have hmul := (int_mul_cast_zmod_eq_iff (κ := 3) (lam := lam) (by omega) hlam.pos
        (ℓ.1 - j.1) (-t.1)).mpr hz
      push_cast at hmul ⊢
      linear_combination hmul

private lemma fin_eq_of_zmod_cast_eq {lam : ℕ} {a b : Fin lam}
    (h : (a.1 : ZMod lam) = (b.1 : ZMod lam)) : a = b := by
  have : NeZero lam := ⟨a.pos.ne'⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
  exact Fin.ext hv

private lemma invTwo_mul_two_of_odd {lam : ℕ} (hlam : Odd lam) :
    (2 : ZMod lam) * (((lam + 1) / 2 : ℕ) : ZMod lam) = 1 := by
  obtain ⟨k, rfl⟩ := hlam
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hcast : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by
    push_cast; ring
  rw [hdiv, hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma section6ColBlock_three_injective {lam : ℕ} (hlam : Odd lam) :
    Function.Injective (fun p : Fin lam × Fin lam ↦
      section6ColBlock 3 lam ⟨0, by omega⟩ p.1.1 p.2) := by
  intro ⟨ℓ₁, j₁⟩ ⟨ℓ₂, j₂⟩ hEq
  dsimp only at hEq
  have h3 : Odd 3 := ⟨1, rfl⟩
  have hm0 : Additive.oddZModSMR 3 lam ⟨0, by omega⟩ j₁ ∈
      section6ColBlock 3 lam ⟨0, by omega⟩ ℓ₂.1 j₂ := by
    rw [← hEq, section6ColBlock, mem_image]
    exact ⟨⟨0, by omega⟩, mem_univ _, by simp⟩
  have hj_eq : j₂ = j₁ := by
    have h0 := (section6ColBlock_three_mem_iff hlam ℓ₂ j₂ ⟨0, by omega⟩ j₁).mp hm0
    rcases h0 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact fin_eq_of_zmod_cast_eq h
    · simp at h1
    · simp at h2
  subst hj_eq
  have hm1 : Additive.oddZModSMR 3 lam ⟨1, by omega⟩
      ⟨(j₂.1 + ℓ₁.1) % lam, Nat.mod_lt _ hlam.pos⟩ ∈
      section6ColBlock 3 lam ⟨0, by omega⟩ ℓ₂.1 j₂ := by
    rw [← hEq]
    refine (section6ColBlock_three_mem_iff hlam ℓ₁ j₂ ⟨1, by omega⟩ _).mpr ?_
    right; left
    refine ⟨rfl, ?_⟩
    have : NeZero lam := ⟨hlam.pos.ne'⟩
    simp [ZMod.natCast_mod]
  have h1 := (section6ColBlock_three_mem_iff hlam ℓ₂ j₂ ⟨1, by omega⟩ _).mp hm1
  rcases h1 with ⟨h0, _⟩ | ⟨_, hl⟩ | ⟨h2, _⟩
  · simp at h0
  · have : NeZero lam := ⟨hlam.pos.ne'⟩
    have hl' : (j₂.1 : ZMod lam) + (ℓ₂.1 : ZMod lam) = (j₂.1 : ZMod lam) + (ℓ₁.1 : ZMod lam) := by
      simpa [ZMod.natCast_mod] using hl
    exact Prod.ext (fin_eq_of_zmod_cast_eq (add_left_cancel hl')).symm rfl
  · simp at h2

/-- Block count of repaired Section 6 for `κ = 3` and every odd `λ`: `|mathscrB| = λ^2`. -/
theorem section6_card_blocks_three_odd {lam : ℕ} (hlam : Odd lam) :
    #(section6Blocks 3 lam ⟨1, rfl⟩ hlam ⟨0, by omega⟩) = lam ^ 2 := by
  have h3 : Odd 3 := ⟨1, rfl⟩
  have heq : section6Blocks 3 lam h3 hlam ⟨0, by omega⟩ =
      (Finset.univ : Finset (Fin lam × Fin lam)).image
        (fun p ↦ section6ColBlock 3 lam ⟨0, by omega⟩ p.1.1 p.2) := by
    ext B
    rw [mem_section6Blocks_iff h3 hlam ⟨0, by omega⟩]
    simp only [mem_image, mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨ℓ, j, h⟩ ↦ ⟨ℓ, j, h.symm⟩, fun ⟨ℓ, j, h⟩ ↦ ⟨ℓ, j, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (section6ColBlock_three_injective hlam),
    card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma existsUnique_pair_three_odd {lam : ℕ} (hlam : Odd lam)
    (i₁ i₂ : Fin 3) (hi : i₁.1 < i₂.1) (t₁ t₂ : Fin lam) :
    ∃! p : Fin lam × Fin lam,
      Additive.oddZModSMR 3 lam i₁ t₁ ∈ section6ColBlock 3 lam ⟨0, by omega⟩ p.1.1 p.2 ∧
      Additive.oddZModSMR 3 lam i₂ t₂ ∈ section6ColBlock 3 lam ⟨0, by omega⟩ p.1.1 p.2 := by
  have : NeZero lam := ⟨hlam.pos.ne'⟩
  have hfin : ∀ z : ZMod lam, ∃ a : Fin lam, (a.1 : ZMod lam) = z := fun z ↦
    ⟨⟨z.val, ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩
  fin_cases i₁ <;> fin_cases i₂
  · simp at hi
  · obtain ⟨ℓ₀, hℓ₀⟩ := hfin ((t₂.1 : ZMod lam) - (t₁.1 : ZMod lam))
    refine ⟨(ℓ₀, t₁), ⟨?_, ?_⟩, ?_⟩
    · exact (section6ColBlock_three_mem_iff hlam ℓ₀ t₁ 0 t₁).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact (section6ColBlock_three_mem_iff hlam ℓ₀ t₁ 1 t₂).mpr
        (Or.inr (Or.inl ⟨rfl, by rw [hℓ₀]; ring⟩))
    · rintro ⟨ℓ, j⟩ ⟨hm1, hm2⟩
      rcases (section6ColBlock_three_mem_iff hlam ℓ j 0 t₁).mp hm1 with
          ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · rcases (section6ColBlock_three_mem_iff hlam ℓ j 1 t₂).mp hm2 with
            ⟨h0, _⟩ | ⟨_, h2⟩ | ⟨h0, _⟩
        · simp at h0
        · have hj : j = t₁ := fin_eq_of_zmod_cast_eq h1
          subst hj
          have hl : (ℓ.1 : ZMod lam) = (ℓ₀.1 : ZMod lam) := by rw [hℓ₀, ← h2]; ring
          exact Prod.ext (fin_eq_of_zmod_cast_eq hl) rfl
        · simp at h0
      · simp at h0
      · simp at h0
  · obtain ⟨ℓ₀, hℓ₀⟩ := hfin ((t₁.1 : ZMod lam) - (t₂.1 : ZMod lam))
    refine ⟨(ℓ₀, t₁), ⟨?_, ?_⟩, ?_⟩
    · exact (section6ColBlock_three_mem_iff hlam ℓ₀ t₁ 0 t₁).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact (section6ColBlock_three_mem_iff hlam ℓ₀ t₁ 2 t₂).mpr
        (Or.inr (Or.inr ⟨rfl, by rw [hℓ₀]; ring⟩))
    · rintro ⟨ℓ, j⟩ ⟨hm1, hm2⟩
      rcases (section6ColBlock_three_mem_iff hlam ℓ j 0 t₁).mp hm1 with
          ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · rcases (section6ColBlock_three_mem_iff hlam ℓ j 2 t₂).mp hm2 with
            ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩
        · simp at h0
        · simp at h0
        · have hj : j = t₁ := fin_eq_of_zmod_cast_eq h1
          subst hj
          have hl : (ℓ.1 : ZMod lam) = (ℓ₀.1 : ZMod lam) := by rw [hℓ₀]; linear_combination h2
          exact Prod.ext (fin_eq_of_zmod_cast_eq hl) rfl
      · simp at h0
      · simp at h0
  · simp at hi
  · simp at hi
  · let w : ZMod lam := (((lam + 1) / 2 : ℕ) : ZMod lam)
    have hw : (2 : ZMod lam) * w = 1 := invTwo_mul_two_of_odd hlam
    obtain ⟨ℓ₀, hℓ₀⟩ := hfin (w * ((t₁.1 : ZMod lam) - (t₂.1 : ZMod lam)))
    obtain ⟨j₀, hj₀⟩ := hfin (w * ((t₁.1 : ZMod lam) + (t₂.1 : ZMod lam)))
    have hadd : (j₀.1 : ZMod lam) + (ℓ₀.1 : ZMod lam) = (t₁.1 : ZMod lam) := by
      rw [hj₀, hℓ₀]
      calc w * ((t₁.1 : ZMod lam) + (t₂.1 : ZMod lam)) +
            w * ((t₁.1 : ZMod lam) - (t₂.1 : ZMod lam))
          = ((2 : ZMod lam) * w) * (t₁.1 : ZMod lam) := by ring
        _ = (t₁.1 : ZMod lam) := by rw [hw, one_mul]
    have hsub : (ℓ₀.1 : ZMod lam) - (j₀.1 : ZMod lam) = -(t₂.1 : ZMod lam) := by
      rw [hj₀, hℓ₀]
      calc w * ((t₁.1 : ZMod lam) - (t₂.1 : ZMod lam)) -
            w * ((t₁.1 : ZMod lam) + (t₂.1 : ZMod lam))
          = -(((2 : ZMod lam) * w) * (t₂.1 : ZMod lam)) := by ring
        _ = -(t₂.1 : ZMod lam) := by rw [hw, one_mul]
    refine ⟨(ℓ₀, j₀), ⟨?_, ?_⟩, ?_⟩
    · exact (section6ColBlock_three_mem_iff hlam ℓ₀ j₀ 1 t₁).mpr (Or.inr (Or.inl ⟨rfl, hadd⟩))
    · exact (section6ColBlock_three_mem_iff hlam ℓ₀ j₀ 2 t₂).mpr (Or.inr (Or.inr ⟨rfl, hsub⟩))
    · rintro ⟨ℓ, j⟩ ⟨hm1, hm2⟩
      rcases (section6ColBlock_three_mem_iff hlam ℓ j 1 t₁).mp hm1 with
          ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩
      · simp at h0
      · rcases (section6ColBlock_three_mem_iff hlam ℓ j 2 t₂).mp hm2 with
            ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩
        · simp at h0
        · simp at h0
        · have hℓ_eq : (ℓ.1 : ZMod lam) = (ℓ₀.1 : ZMod lam) := by
            calc (ℓ.1 : ZMod lam)
                = ((2 : ZMod lam) * w) * (ℓ.1 : ZMod lam) := by rw [hw, one_mul]
              _ = w * (((j.1 : ZMod lam) + (ℓ.1 : ZMod lam)) +
                    ((ℓ.1 : ZMod lam) - (j.1 : ZMod lam))) := by ring
              _ = w * ((t₁.1 : ZMod lam) - (t₂.1 : ZMod lam)) := by rw [h1, h2]; ring
              _ = (ℓ₀.1 : ZMod lam) := hℓ₀.symm
          have hj_eq : (j.1 : ZMod lam) = (j₀.1 : ZMod lam) := by
            calc (j.1 : ZMod lam)
                = ((2 : ZMod lam) * w) * (j.1 : ZMod lam) := by rw [hw, one_mul]
              _ = w * (((j.1 : ZMod lam) + (ℓ.1 : ZMod lam)) -
                    ((ℓ.1 : ZMod lam) - (j.1 : ZMod lam))) := by ring
              _ = w * ((t₁.1 : ZMod lam) + (t₂.1 : ZMod lam)) := by rw [h1, h2]; ring
              _ = (j₀.1 : ZMod lam) := hj₀.symm
          exact Prod.ext (fin_eq_of_zmod_cast_eq hℓ_eq) (fin_eq_of_zmod_cast_eq hj_eq)
      · simp at h0
  · simp at hi
  · simp at hi
  · simp at hi

/-- **Sharp Repaired Section 6 Theorem (`κ = 3`)**: for every odd `λ`, applying repaired
Proposition 5.14 (`+ 3 * ℓ`) fixing row block `A₀` of `oddZModMBPD` across `ℓ ∈ [1, λ]` yields a
genuine transversal design $\mathrm{TD}_1(3, \lambda)$ over `ZMod (3 * λ)`. -/
theorem section6_isTransversalDesign_three_odd {lam : ℕ} (hlam : Odd lam) :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let M := oddZModMBPD h3 hlam
    BlockDesign.IsTransversalDesign 3 lam 1 M.rowBlocks
      (section6Blocks 3 lam h3 hlam ⟨0, by omega⟩) := by
  intro h3 M
  have hM := M.isZModMBPD
  rw [BlockDesign.isTransversalDesign_iff_forall_pair]
  refine ⟨hM.isParallelClass_rowBlocks, hM.card_rowBlocks,
    fun G hG ↦ hM.card_block_of_mem_rowBlocks hG, ?_, ?_⟩
  · intro B hB
    rw [mem_section6Blocks_iff h3 hlam ⟨0, by omega⟩] at hB
    obtain ⟨ℓ, j, rfl⟩ := hB
    have hstep : section6ColBlock 3 lam ⟨0, by omega⟩ ℓ.1 j ∈
        section6Step2Family 3 lam h3 hlam ⟨0, by omega⟩ ℓ.1 := by
      rw [section6Step2Family_eq_image_fin]
      exact mem_image_of_mem _ (mem_univ j)
    exact (section6_step2_isZModMBPD h3 hlam ⟨0, by omega⟩ ℓ.1).card_block_of_mem_colBlocks hstep
  · intro x y hxy
    refine ⟨?_, ?_⟩
    · rintro ⟨G, hG, hxG, hyG⟩ B hB ⟨hxB, hyB⟩
      rw [mem_section6Blocks_iff h3 hlam ⟨0, by omega⟩] at hB
      obtain ⟨ℓ, j, rfl⟩ := hB
      have hstep : section6ColBlock 3 lam ⟨0, by omega⟩ ℓ.1 j ∈
          section6Step2Family 3 lam h3 hlam ⟨0, by omega⟩ ℓ.1 := by
        rw [section6Step2Family_eq_image_fin]
        exact mem_image_of_mem _ (mem_univ j)
      have h1 := (section6_step2_isZModMBPD h3 hlam ⟨0, by omega⟩ ℓ.1).card_inter_eq_one hG hstep
      have h2 : 2 ≤ #(G ∩ section6ColBlock 3 lam ⟨0, by omega⟩ ℓ.1 j) := by
        simpa [Finset.card_pair hxy] using Finset.card_le_card
          (Finset.subset_inter (Finset.insert_subset hxG (Finset.singleton_subset_iff.mpr hyG))
            (Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr hyB)))
      omega
    · intro hnoG
      have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR h3 hlam).bijective
      obtain ⟨⟨i₁, t₁⟩, hx⟩ := hbij.2 x
      obtain ⟨⟨i₂, t₂⟩, hy⟩ := hbij.2 y
      change Additive.oddZModSMR 3 lam i₁ t₁ = x at hx
      change Additive.oddZModSMR 3 lam i₂ t₂ = y at hy
      have hi_ne : i₁ ≠ i₂ := by
        intro heq
        subst heq
        refine hnoG (Finset.univ.image (Additive.oddZModSMR 3 lam i₁)) ?_ ⟨?_, ?_⟩
        · rw [oddZModMBPD_rowBlocks]; exact mem_image_of_mem _ (mem_univ i₁)
        · exact hx ▸ mem_image_of_mem _ (mem_univ t₁)
        · exact hy ▸ mem_image_of_mem _ (mem_univ t₂)
      have huniq : ∃! p : Fin lam × Fin lam,
          x ∈ section6ColBlock 3 lam ⟨0, by omega⟩ p.1.1 p.2 ∧
          y ∈ section6ColBlock 3 lam ⟨0, by omega⟩ p.1.1 p.2 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi_ne) with hlt | hgt
        · simpa [hx, hy] using existsUnique_pair_three_odd hlam i₁ i₂ hlt t₁ t₂
        · obtain ⟨p, ⟨hpy, hpx⟩, hp_uniq⟩ := existsUnique_pair_three_odd hlam i₂ i₁ hgt t₂ t₁
          refine ⟨p, ⟨hx ▸ hpx, hy ▸ hpy⟩, fun q ⟨hqx, hqy⟩ ↦ ?_⟩
          exact hp_uniq q ⟨hy ▸ hqy, hx ▸ hqx⟩
      obtain ⟨p₀, hp₀, hp₀_uniq⟩ := huniq
      have hfeq : (section6Blocks 3 lam h3 hlam ⟨0, by omega⟩).filter
          (fun B ↦ x ∈ B ∧ y ∈ B) = {section6ColBlock 3 lam ⟨0, by omega⟩ p₀.1.1 p₀.2} := by
        ext B
        simp only [mem_filter, mem_singleton, mem_section6Blocks_iff h3 hlam ⟨0, by omega⟩]
        constructor
        · rintro ⟨⟨ℓ, j, rfl⟩, hxB, hyB⟩
          have hpq := hp₀_uniq (ℓ, j) ⟨hxB, hyB⟩
          rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨⟨p₀.1, p₀.2, rfl⟩, hp₀.1, hp₀.2⟩
      rw [hfeq, card_singleton]

private lemma oddZModMBPD_three_nine_rowBlocks :
    (oddZModMBPD (⟨1, rfl⟩ : Odd 3) (⟨4, rfl⟩ : Odd 9)).rowBlocks = illus61Groups := by
  have h3 : Odd 3 := ⟨1, rfl⟩
  have h9 : Odd 9 := ⟨4, rfl⟩
  change (oddZModMBPD h3 h9).rowBlocks = illus61Groups
  rw [oddZModMBPD_rowBlocks h3 h9, ← illus61Grid_rowBlocks 0]
  refine Finset.image_congr fun r _ ↦ Finset.image_congr fun j _ ↦ ?_
  rw [oddZModSMR_three_eq]
  fin_cases r
  · simp [illus61Grid, mul_comm]
  · simp [illus61Grid, mul_comm]
  · simp [illus61Grid, illus61Offset, show (26 : ZMod 27) = -1 by decide]
    ring

/-- **Repaired Illustration 6.1 (`(27, 3, 9)`)**: applying `section6Blocks` to `oddZModMBPD` at
`κ = 3, λ = 9` preserves `illus61Groups` and produces `81` blocks forming a genuine
$\mathrm{TD}_1(3, 9)$ over `ZMod 27`. -/
theorem illus61_repaired_isTransversalDesign :
    let h3 : Odd 3 := ⟨1, rfl⟩
    let h9 : Odd 9 := ⟨4, rfl⟩
    let ℬ := section6Blocks 3 9 h3 h9 ⟨0, by omega⟩
    (oddZModMBPD h3 h9).rowBlocks = illus61Groups ∧
      #ℬ = 81 ∧
      BlockDesign.IsTransversalDesign 3 9 1 illus61Groups ℬ := by
  refine ⟨oddZModMBPD_three_nine_rowBlocks, section6_card_blocks_three_odd ⟨4, rfl⟩, ?_⟩
  rw [← oddZModMBPD_three_nine_rowBlocks]
  exact section6_isTransversalDesign_three_odd ⟨4, rfl⟩

/-! ### Sharp Repaired Theorem 2: Higher-`κ` Paired-Slope Construction -/

/-- Repaired Step 2 `κ × λ` array at shift index `ℓ : Fin lam`: entry `(i, j)` places the
entry `(i, (j + i * ℓ) % λ)` of `Additive.oddZModSMR κ lam`, shifting row `i` cyclically by
`i * ℓ` within its row block `A_i`. -/
def repairedColGrid (κ lam : ℕ) (hlam : 0 < lam) (ℓ : Fin lam) (i : Fin κ) (j : Fin lam) :
    ZMod (κ * lam) :=
  Additive.oddZModSMR κ lam i ⟨(j.1 + i.1 * ℓ.1) % lam, Nat.mod_lt _ hlam⟩

/-- Individual column block `j` extracted from `repairedColGrid κ lam hlam ℓ`. -/
def repairedColBlock (κ lam : ℕ) (hlam : 0 < lam) (ℓ : Fin lam) (j : Fin lam) :
    Finset (ZMod (κ * lam)) :=
  Finset.univ.image fun i : Fin κ ↦ repairedColGrid κ lam hlam ℓ i j

/-- Repaired Step 2 block family `ℬ_ℓ` at shift index `ℓ : Fin lam`. -/
def repairedStep2Family (κ lam : ℕ) (hlam : 0 < lam) (ℓ : Fin lam) :
    Finset (Finset (ZMod (κ * lam))) :=
  Finset.univ.image fun j : Fin lam ↦ repairedColBlock κ lam hlam ℓ j

/-- Full block union `⋃_{ℓ : Fin lam} repairedStep2Family κ lam hlam ℓ` of the paired-slope
construction. -/
def repairedTDBlocks (κ lam : ℕ) (hlam : 0 < lam) :
    Finset (Finset (ZMod (κ * lam))) :=
  Finset.univ.biUnion fun ℓ : Fin lam ↦ repairedStep2Family κ lam hlam ℓ

private def rowSlope (κ : ℕ) (i : Fin κ) : ℤ :=
  if i.1 = 0 then 0
  else if i.1 ≤ (κ - 1) / 2 then (i.1 : ℤ)
  else -((i.1 : ℤ))

private lemma repairedColGrid_eq_add_slope {κ lam : ℕ} (_hκ : Odd κ) (hlam : Odd lam)
    (ℓ : Fin lam) (i : Fin κ) (j : Fin lam) :
    repairedColGrid κ lam hlam.pos ℓ i j =
      Additive.oddZModSMR κ lam i j +
        ((rowSlope κ i * (ℓ.1 : ℤ) * (κ : ℤ) : ℤ) : ZMod (κ * lam)) := by
  dsimp only [repairedColGrid, rowSlope]
  split_ifs with hi0 hile
  · simp [hi0, Additive.oddZModSMR_of_val_eq_zero hi0, Nat.mod_eq_of_lt j.isLt]
  · rw [Additive.oddZModSMR_of_le_half hi0 hile, Additive.oddZModSMR_of_le_half hi0 hile,
      ← Nat.cast_mul, mod_mul_cast_zmod_eq]
    push_cast
    ring
  · have higt : (κ - 1) / 2 < i.1 := Nat.lt_of_not_le hile
    rw [Additive.oddZModSMR_of_gt_half higt, Additive.oddZModSMR_of_gt_half higt,
      ← Nat.cast_mul, mod_mul_cast_zmod_eq]
    push_cast
    ring

private lemma colShiftBij_inj {lam : ℕ} (hlam : 0 < lam) (c : ℕ) :
    Function.Injective (fun j : Fin lam ↦ (⟨(j.1 + c) % lam, Nat.mod_lt _ hlam⟩ : Fin lam)) := by
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  have hmod : j₁.1 ≡ j₂.1 [MOD lam] := Nat.ModEq.add_right_cancel' c hv
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod)

/-- For every odd `κ, λ` and `ℓ : Fin lam`, the paired-slope family `repairedStep2Family` pairs
with `(oddZModMBPD hκ hlam).rowBlocks` to form a valid `(κ * λ, κ, λ)`-MBPD over `ZMod (κ * λ)`.
-/
theorem repairedStep2_isZModMBPD {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) (ℓ : Fin lam) :
    IsZModMBPD (κ * lam) κ lam (oddZModMBPD hκ hlam).rowBlocks
      (repairedStep2Family κ lam hlam.pos ℓ) := by
  have : NeZero (κ * lam) := ⟨(Nat.mul_pos hκ.pos hlam.pos).ne'⟩
  have hbij_smr := (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam).bijective
  have hinj_grid : Function.Injective (Function.uncurry (repairedColGrid κ lam hlam.pos ℓ)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    dsimp only [Function.uncurry, repairedColGrid] at heq
    have hp := hbij_smr.1
      (a₁ := (i₁, ⟨(j₁.1 + i₁.1 * ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩))
      (a₂ := (i₂, ⟨(j₂.1 + i₂.1 * ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩)) heq
    have hi : i₁ = i₂ := (Prod.mk.inj hp).1
    subst hi
    have hj : (⟨(j₁.1 + i₁.1 * ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩ : Fin lam) =
        ⟨(j₂.1 + i₁.1 * ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩ := (Prod.mk.inj hp).2
    exact Prod.ext rfl (colShiftBij_inj hlam.pos (i₁.1 * ℓ.1) hj)
  have hrow_eq : (Finset.univ.image fun i : Fin κ ↦
      Finset.univ.image fun j : Fin lam ↦ repairedColGrid κ lam hlam.pos ℓ i j) =
      (oddZModMBPD hκ hlam).rowBlocks := by
    rw [oddZModMBPD_rowBlocks]
    refine Finset.image_congr fun i _ ↦ ?_
    ext x
    simp only [mem_image, mem_univ, true_and, repairedColGrid]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      have hbij_col := (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨colShiftBij_inj hlam.pos (i.1 * ℓ.1), rfl⟩
      obtain ⟨j, hj⟩ := hbij_col.2 t
      dsimp only at hj
      exact ⟨j, by rw [hj]⟩
  have hcol_eq : (Finset.univ.image fun j : Fin lam ↦
      Finset.univ.image fun i : Fin κ ↦ repairedColGrid κ lam hlam.pos ℓ i j) =
      repairedStep2Family κ lam hlam.pos ℓ := rfl
  have hrow_sum : (Finset.univ.image fun i : Fin κ ↦
      ∑ j : Fin lam, repairedColGrid κ lam hlam.pos ℓ i j) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod (κ * lam))) := by
    have hcongr : (Finset.univ.image fun i : Fin κ ↦
        ∑ j : Fin lam, repairedColGrid κ lam hlam.pos ℓ i j) =
        (oddZModMBPD hκ hlam).rowBlocks.image (fun A ↦ ∑ a ∈ A, a) := by
      rw [← hrow_eq, Finset.image_image]
      refine Finset.image_congr fun i _ ↦ ?_
      have hi_inj : Function.Injective (fun j ↦ repairedColGrid κ lam hlam.pos ℓ i j) :=
        fun j₁ j₂ h ↦ (Prod.mk.inj (@hinj_grid (i, j₁) (i, j₂) h)).2
      dsimp only [Function.comp_def]
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hi_inj h)]
    rw [hcongr, (oddZModMBPD hκ hlam).isZModMBPD.image_sum_rowBlocks]
  let S_c : ℤ := ∑ i : Fin κ, rowSlope κ i
  have hcol_formula : ∀ j : Fin lam,
      (∑ i : Fin κ, repairedColGrid κ lam hlam.pos ℓ i j) =
        ((((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) * (κ : ℤ) : ℤ) : ZMod (κ * lam)) := by
    intro j
    have hrew : (∑ i : Fin κ, repairedColGrid κ lam hlam.pos ℓ i j) =
        (∑ i : Fin κ, Additive.oddZModSMR κ lam i j) +
          ∑ i : Fin κ, ((rowSlope κ i * (ℓ.1 : ℤ) * (κ : ℤ) : ℤ) : ZMod (κ * lam)) := by
      simp_rw [repairedColGrid_eq_add_slope hκ hlam ℓ, Finset.sum_add_distrib]
    rw [hrew, Additive.sum_col_oddZModSMR hκ hlam j]
    have hsum_cast : (∑ i : Fin κ, ((rowSlope κ i * (ℓ.1 : ℤ) * (κ : ℤ) : ℤ) : ZMod (κ * lam))) =
        ((S_c * (ℓ.1 : ℤ) * (κ : ℤ) : ℤ) : ZMod (κ * lam)) := by
      rw [← Int.cast_sum]
      congr 1
      dsimp only [S_c]
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_cast]
    push_cast
    ring
  have hlam_int : (0 : ℤ) < (lam : ℤ) := Nat.cast_pos.mpr hlam.pos
  let fshift : Fin lam → Fin lam := fun j ↦
    ⟨(((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) % (lam : ℤ)).toNat, by
      have hnn := Int.emod_nonneg ((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) hlam_int.ne'
      have hlt := Int.emod_lt_of_pos ((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) hlam_int
      omega⟩
  have hfshift_inj : Function.Injective fshift := by
    intro j₁ j₂ heq
    have hv := congrArg Fin.val heq
    dsimp [fshift] at hv
    have hnn₁ := Int.emod_nonneg ((j₁.1 : ℤ) + S_c * (ℓ.1 : ℤ)) hlam_int.ne'
    have hnn₂ := Int.emod_nonneg ((j₂.1 : ℤ) + S_c * (ℓ.1 : ℤ)) hlam_int.ne'
    have hcast : ((j₁.1 : ℤ) + S_c * (ℓ.1 : ℤ)) % (lam : ℤ) =
        ((j₂.1 : ℤ) + S_c * (ℓ.1 : ℤ)) % (lam : ℤ) := by
      have h1 := Int.toNat_of_nonneg hnn₁
      have h2 := Int.toNat_of_nonneg hnn₂
      omega
    have hz : (((j₁.1 : ℤ) + S_c * (ℓ.1 : ℤ) : ℤ) : ZMod lam) =
        (((j₂.1 : ℤ) + S_c * (ℓ.1 : ℤ) : ℤ) : ZMod lam) := by
      rw [← ZMod.intCast_mod, ← ZMod.intCast_mod ((j₂.1 : ℤ) + _), hcast]
    have hz' : (j₁.1 : ZMod lam) = (j₂.1 : ZMod lam) := by
      push_cast at hz
      exact add_right_cancel hz
    exact fin_eq_of_zmod_cast_eq hz'
  have hfshift_bij : Function.Bijective fshift :=
    (Fintype.bijective_iff_injective_and_card fshift).mpr ⟨hfshift_inj, rfl⟩
  have hcol_sum_eq : (Finset.univ.image fun j : Fin lam ↦
      ∑ i : Fin κ, repairedColGrid κ lam hlam.pos ℓ i j) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod (κ * lam))) := by
    have him : (Finset.univ.image fun j : Fin lam ↦
        ∑ i : Fin κ, repairedColGrid κ lam hlam.pos ℓ i j) =
        Finset.univ.image fun j : Fin lam ↦
          ∑ i : Fin κ, Additive.oddZModSMR κ lam i (fshift j) := by
      refine Finset.image_congr fun j _ ↦ ?_
      rw [hcol_formula j, Additive.sum_col_oddZModSMR hκ hlam (fshift j)]
      have hnn := Int.emod_nonneg ((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) hlam_int.ne'
      have hcast : ((fshift j).1 : ℤ) = ((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) % (lam : ℤ) :=
        Int.toNat_of_nonneg hnn
      have hmod : (((j.1 : ℤ) + S_c * (ℓ.1 : ℤ) : ℤ) : ZMod lam) =
          (((fshift j).1 : ℤ) : ZMod lam) := by
        rw [hcast, ZMod.intCast_mod]
      have hz := (int_mul_cast_zmod_eq_iff hκ.pos hlam.pos
        ((j.1 : ℤ) + S_c * (ℓ.1 : ℤ)) ((fshift j).1 : ℤ)).mpr hmod
      simpa using hz
    have him2 : (Finset.univ.image fun j : Fin lam ↦
        ∑ i : Fin κ, Additive.oddZModSMR κ lam i (fshift j)) =
        Finset.univ.image fun r : Fin lam ↦ ∑ i : Fin κ, Additive.oddZModSMR κ lam i r := by
      ext y
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨fshift j, hj⟩, fun ⟨r, hr⟩ ↦
        let ⟨j, hj⟩ := hfshift_bij.2 r
        ⟨j, hj ▸ hr⟩⟩
    have him3 : (Finset.univ.image fun r : Fin lam ↦
        ∑ i : Fin κ, Additive.oddZModSMR κ lam i r) =
        (oddZModMBPD hκ hlam).colBlocks.image (fun B ↦ ∑ b ∈ B, b) := by
      rw [oddZModMBPD_colBlocks, Finset.image_image]
      refine Finset.image_congr fun r _ ↦ ?_
      have hr_inj : Function.Injective (fun i : Fin κ ↦ Additive.oddZModSMR κ lam i r) :=
        fun i₁ i₂ h ↦ (Prod.mk.inj (hbij_smr.1 h)).1
      dsimp only [Function.comp_def]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hr_inj h)]
    rw [him]
    simpa only [] using him2.trans (him3.trans (oddZModMBPD hκ hlam).isZModMBPD.image_sum_colBlocks)
  rw [← hrow_eq, ← hcol_eq]
  exact IsZModMBPD.of_grid hκ.pos hlam.pos rfl (repairedColGrid κ lam hlam.pos ℓ)
    hinj_grid hrow_sum hcol_sum_eq

private lemma mem_repairedColBlock_iff {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (ℓ j : Fin lam) (i : Fin κ) (t : Fin lam) :
    Additive.oddZModSMR κ lam i t ∈ repairedColBlock κ lam hlam.pos ℓ j ↔
      (j.1 : ZMod lam) + (i.1 : ZMod lam) * (ℓ.1 : ZMod lam) = (t.1 : ZMod lam) := by
  have : NeZero lam := ⟨hlam.pos.ne'⟩
  have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam).bijective
  rw [repairedColBlock, mem_image]
  constructor
  · rintro ⟨i', _, hi'⟩
    dsimp only [repairedColGrid] at hi'
    have hp := hbij.1 (a₁ := (i, t))
      (a₂ := (i', ⟨(j.1 + i'.1 * ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩)) hi'.symm
    have hi : i = i' := (Prod.mk.inj hp).1
    subst hi
    have ht : t = ⟨(j.1 + i.1 * ℓ.1) % lam, Nat.mod_lt _ hlam.pos⟩ := (Prod.mk.inj hp).2
    have hval := congrArg Fin.val ht
    change t.1 = (j.1 + i.1 * ℓ.1) % lam at hval
    have hc := congrArg (fun n : ℕ ↦ (n : ZMod lam)) hval
    simpa [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_comm, eq_comm] using hc.symm
  · intro heq
    refine ⟨i, mem_univ i, ?_⟩
    dsimp only [repairedColGrid]
    congr 1
    apply Fin.ext
    have hcast : ((j.1 + i.1 * ℓ.1 : ℕ) : ZMod lam) = (t.1 : ZMod lam) := by
      simpa [Nat.cast_add, Nat.cast_mul] using heq
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt t.isLt] at hv

private lemma repairedColBlock_injective {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (hκ2 : 2 ≤ κ) :
    Function.Injective (fun p : Fin lam × Fin lam ↦
      repairedColBlock κ lam hlam.pos p.1 p.2) := by
  intro ⟨ℓ₁, j₁⟩ ⟨ℓ₂, j₂⟩ hEq
  dsimp only at hEq
  have hm0 : Additive.oddZModSMR κ lam ⟨0, hκ.pos⟩ j₁ ∈
      repairedColBlock κ lam hlam.pos ℓ₂ j₂ := by
    rw [← hEq]
    exact (mem_repairedColBlock_iff hκ hlam ℓ₁ j₁ ⟨0, hκ.pos⟩ j₁).mpr (by simp)
  have hj_eq : j₂ = j₁ := by
    have h0 := (mem_repairedColBlock_iff hκ hlam ℓ₂ j₂ ⟨0, hκ.pos⟩ j₁).mp hm0
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    exact fin_eq_of_zmod_cast_eq h0
  subst hj_eq
  have hm1 : Additive.oddZModSMR κ lam ⟨1, by omega⟩
      ⟨(j₂.1 + ℓ₁.1) % lam, Nat.mod_lt _ hlam.pos⟩ ∈
      repairedColBlock κ lam hlam.pos ℓ₂ j₂ := by
    rw [← hEq]
    refine (mem_repairedColBlock_iff hκ hlam ℓ₁ j₂ ⟨1, by omega⟩ _).mpr ?_
    have : NeZero lam := ⟨hlam.pos.ne'⟩
    simp [ZMod.natCast_mod]
  have h1 := (mem_repairedColBlock_iff hκ hlam ℓ₂ j₂ ⟨1, by omega⟩ _).mp hm1
  have : NeZero lam := ⟨hlam.pos.ne'⟩
  simp only [Nat.cast_one, one_mul, ZMod.natCast_mod, Nat.cast_add] at h1
  exact Prod.ext (fin_eq_of_zmod_cast_eq (add_left_cancel h1)).symm rfl

/-- When `κ ≥ 3` is odd and `λ` is odd, `repairedTDBlocks κ lam hlam.pos` contains `λ^2`
distinct blocks. -/
theorem repairedTDBlocks_card {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam) (hκ2 : 2 ≤ κ) :
    #(repairedTDBlocks κ lam hlam.pos) = lam ^ 2 := by
  have heq : repairedTDBlocks κ lam hlam.pos =
      (Finset.univ : Finset (Fin lam × Fin lam)).image
        (fun p ↦ repairedColBlock κ lam hlam.pos p.1 p.2) := by
    ext B
    simp only [repairedTDBlocks, repairedStep2Family, mem_biUnion, mem_image, mem_univ,
      true_and, Prod.exists]
  rw [heq, Finset.card_image_of_injective _ (repairedColBlock_injective hκ hlam hκ2),
    card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma existsUnique_repairedPair_of_lt {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (hcop : ∀ d : ℕ, 0 < d → d < κ → Nat.Coprime d lam)
    {i₁ i₂ : Fin κ} (hi : i₁.1 < i₂.1) (t₁ t₂ : Fin lam) :
    ∃! p : Fin lam × Fin lam,
      Additive.oddZModSMR κ lam i₁ t₁ ∈ repairedColBlock κ lam hlam.pos p.1 p.2 ∧
      Additive.oddZModSMR κ lam i₂ t₂ ∈ repairedColBlock κ lam hlam.pos p.1 p.2 := by
  have : NeZero lam := ⟨hlam.pos.ne'⟩
  have hd_pos : 0 < i₂.1 - i₁.1 := by omega
  have hd_lt : i₂.1 - i₁.1 < κ := by have := i₂.isLt; omega
  have hunit : IsUnit ((i₂.1 - i₁.1 : ℕ) : ZMod lam) :=
    (ZMod.isUnit_iff_coprime (i₂.1 - i₁.1) lam).mpr (hcop _ hd_pos hd_lt)
  obtain ⟨u, hu⟩ := hunit
  have hu_cast : (u : ZMod lam) = (i₂.1 : ZMod lam) - (i₁.1 : ZMod lam) := by
    rw [hu, Nat.cast_sub hi.le]
  let ℓ_z : ZMod lam := (u⁻¹ : (ZMod lam)ˣ) * ((t₂.1 : ZMod lam) - (t₁.1 : ZMod lam))
  let j_z : ZMod lam := (t₁.1 : ZMod lam) - (i₁.1 : ZMod lam) * ℓ_z
  let ℓ₀ : Fin lam := ⟨ℓ_z.val, ZMod.val_lt _⟩
  let j₀ : Fin lam := ⟨j_z.val, ZMod.val_lt _⟩
  have hℓ₀ : (ℓ₀.1 : ZMod lam) = ℓ_z := ZMod.natCast_zmod_val _
  have hj₀ : (j₀.1 : ZMod lam) = j_z := ZMod.natCast_zmod_val _
  have h1 : (j₀.1 : ZMod lam) + (i₁.1 : ZMod lam) * (ℓ₀.1 : ZMod lam) = (t₁.1 : ZMod lam) := by
    rw [hj₀, hℓ₀]; dsimp [j_z]; ring
  have h2 : (j₀.1 : ZMod lam) + (i₂.1 : ZMod lam) * (ℓ₀.1 : ZMod lam) = (t₂.1 : ZMod lam) := by
    rw [hj₀, hℓ₀]
    calc j_z + (i₂.1 : ZMod lam) * ℓ_z
        = (t₁.1 : ZMod lam) + ((i₂.1 : ZMod lam) - (i₁.1 : ZMod lam)) * ℓ_z := by
          dsimp [j_z]; ring
      _ = (t₁.1 : ZMod lam) + (u : ZMod lam) *
            ((u⁻¹ : (ZMod lam)ˣ) * ((t₂.1 : ZMod lam) - (t₁.1 : ZMod lam))) := by
          rw [hu_cast]
      _ = (t₂.1 : ZMod lam) := by
          rw [← mul_assoc, Units.mul_inv, one_mul]; ring
  refine ⟨(ℓ₀, j₀), ⟨(mem_repairedColBlock_iff hκ hlam ℓ₀ j₀ i₁ t₁).mpr h1,
    (mem_repairedColBlock_iff hκ hlam ℓ₀ j₀ i₂ t₂).mpr h2⟩, ?_⟩
  rintro ⟨ℓ, j⟩ ⟨hm1, hm2⟩
  have hm1' := (mem_repairedColBlock_iff hκ hlam ℓ j i₁ t₁).mp hm1
  have hm2' := (mem_repairedColBlock_iff hκ hlam ℓ j i₂ t₂).mp hm2
  have hℓ_eq : (ℓ.1 : ZMod lam) = ℓ_z := by
    have hdiff : (u : ZMod lam) * (ℓ.1 : ZMod lam) = (t₂.1 : ZMod lam) - (t₁.1 : ZMod lam) := by
      rw [hu_cast, ← hm2', ← hm1']; ring
    calc (ℓ.1 : ZMod lam) = ((u⁻¹ : (ZMod lam)ˣ) * (u : ZMod lam)) * (ℓ.1 : ZMod lam) := by
          rw [Units.inv_mul, one_mul]
      _ = (u⁻¹ : (ZMod lam)ˣ) * ((u : ZMod lam) * (ℓ.1 : ZMod lam)) := mul_assoc _ _ _
      _ = ℓ_z := by rw [hdiff]
  have hj_eq : (j.1 : ZMod lam) = j_z := by
    dsimp [j_z]
    rw [← hℓ_eq, ← hm1']
    ring
  exact Prod.ext (fin_eq_of_zmod_cast_eq (hℓ_eq.trans hℓ₀.symm))
    (fin_eq_of_zmod_cast_eq (hj_eq.trans hj₀.symm))

/-- **General Repaired Higher-`κ` Transversal Design Theorem**: for all odd `κ, λ` such that
every `0 < d < κ` is coprime to `λ`, the paired-slope block collection
`repairedTDBlocks κ lam hlam.pos` together with `(oddZModMBPD hκ hlam).rowBlocks` forms a
transversal design $\mathrm{TD}_1(\kappa, \lambda)$ over `ZMod (κ * λ)`. -/
theorem repairedTDBlocks_isTransversalDesign {κ lam : ℕ} (hκ : Odd κ) (hlam : Odd lam)
    (hcop : ∀ d : ℕ, 0 < d → d < κ → Nat.Coprime d lam) :
    BlockDesign.IsTransversalDesign κ lam 1
      (oddZModMBPD hκ hlam).rowBlocks (repairedTDBlocks κ lam hlam.pos) := by
  have hM := (oddZModMBPD hκ hlam).isZModMBPD
  rw [BlockDesign.isTransversalDesign_iff_forall_pair]
  refine ⟨hM.isParallelClass_rowBlocks, hM.card_rowBlocks,
    fun G hG ↦ hM.card_block_of_mem_rowBlocks hG, ?_, ?_⟩
  · intro B hB
    rw [repairedTDBlocks, mem_biUnion] at hB
    obtain ⟨ℓ, _, hBℓ⟩ := hB
    exact (repairedStep2_isZModMBPD hκ hlam ℓ).card_block_of_mem_colBlocks hBℓ
  · intro x y hxy
    refine ⟨?_, ?_⟩
    · rintro ⟨G, hG, hxG, hyG⟩ B hB ⟨hxB, hyB⟩
      rw [repairedTDBlocks, mem_biUnion] at hB
      obtain ⟨ℓ, _, hBℓ⟩ := hB
      have h1 := (repairedStep2_isZModMBPD hκ hlam ℓ).card_inter_eq_one hG hBℓ
      have h2 : 2 ≤ #(G ∩ B) := by
        simpa [Finset.card_pair hxy] using Finset.card_le_card
          (Finset.subset_inter (Finset.insert_subset hxG (Finset.singleton_subset_iff.mpr hyG))
            (Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr hyB)))
      omega
    · intro hnoG
      have hbij := (Additive.isSubgroupMagicRectangle_oddZModSMR hκ hlam).bijective
      obtain ⟨⟨i₁, t₁⟩, hx⟩ := hbij.2 x
      obtain ⟨⟨i₂, t₂⟩, hy⟩ := hbij.2 y
      change Additive.oddZModSMR κ lam i₁ t₁ = x at hx
      change Additive.oddZModSMR κ lam i₂ t₂ = y at hy
      have hi_ne : i₁ ≠ i₂ := by
        intro heq
        subst heq
        refine hnoG (Finset.univ.image (Additive.oddZModSMR κ lam i₁)) ?_ ⟨?_, ?_⟩
        · rw [oddZModMBPD_rowBlocks]; exact mem_image_of_mem _ (mem_univ i₁)
        · exact hx ▸ mem_image_of_mem _ (mem_univ t₁)
        · exact hy ▸ mem_image_of_mem _ (mem_univ t₂)
      have huniq : ∃! p : Fin lam × Fin lam,
          x ∈ repairedColBlock κ lam hlam.pos p.1 p.2 ∧
          y ∈ repairedColBlock κ lam hlam.pos p.1 p.2 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi_ne) with hlt | hgt
        · simpa [hx, hy] using existsUnique_repairedPair_of_lt hκ hlam hcop hlt t₁ t₂
        · obtain ⟨p, ⟨hpy, hpx⟩, hp_uniq⟩ :=
            existsUnique_repairedPair_of_lt hκ hlam hcop hgt t₂ t₁
          refine ⟨p, ⟨hx ▸ hpx, hy ▸ hpy⟩, fun q ⟨hqx, hqy⟩ ↦ ?_⟩
          exact hp_uniq q ⟨hy ▸ hqy, hx ▸ hqx⟩
      obtain ⟨p₀, hp₀, hp₀_uniq⟩ := huniq
      have hfeq : (repairedTDBlocks κ lam hlam.pos).filter (fun B ↦ x ∈ B ∧ y ∈ B) =
          {repairedColBlock κ lam hlam.pos p₀.1 p₀.2} := by
        ext B
        simp only [mem_filter, mem_singleton, repairedTDBlocks, repairedStep2Family,
          mem_biUnion, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨ℓ, j, rfl⟩, hxB, hyB⟩
          have hpq := hp₀_uniq (ℓ, j) ⟨hxB, hyB⟩
          rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨⟨p₀.1, p₀.2, rfl⟩, hp₀.1, hp₀.2⟩
      rw [hfeq, card_singleton]

/-- Corollary of `repairedTDBlocks_isTransversalDesign`: whenever `κ` is odd, `λ` is an odd
prime with `κ ≤ λ`, or more generally `Nat.Coprime (Nat.factorial (κ - 1)) λ`, the paired-slope
construction yields a $\mathrm{TD}_1(\kappa, \lambda)$ with `λ^2` blocks (for `κ ≥ 3`). -/
theorem repairedTDBlocks_isTransversalDesign_of_prime {κ p : ℕ} (hκ : Odd κ) (hp : Nat.Prime p)
    (hp_odd : Odd p) (hle : κ ≤ p) :
    BlockDesign.IsTransversalDesign κ p 1
      (oddZModMBPD hκ hp_odd).rowBlocks (repairedTDBlocks κ p hp_odd.pos) := by
  refine repairedTDBlocks_isTransversalDesign hκ hp_odd fun d hd_pos hd_lt ↦ ?_
  have hd_lt_p : d < p := lt_of_lt_of_le hd_lt hle
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt_p)).symm

/-- Factorial-coprime corollary of `repairedTDBlocks_isTransversalDesign`: if `κ, λ` are odd and
`Nat.Coprime (Nat.factorial (κ - 1)) λ`, then `repairedTDBlocks` yields a
$\mathrm{TD}_1(\kappa, \lambda)$. -/
theorem repairedTDBlocks_isTransversalDesign_of_coprime_factorial {κ lam : ℕ} (hκ : Odd κ)
    (hlam : Odd lam) (hcop : Nat.Coprime (Nat.factorial (κ - 1)) lam) :
    BlockDesign.IsTransversalDesign κ lam 1
      (oddZModMBPD hκ hlam).rowBlocks (repairedTDBlocks κ lam hlam.pos) := by
  refine repairedTDBlocks_isTransversalDesign hκ hlam fun d hd_pos hd_lt ↦ ?_
  have hdvd : d ∣ Nat.factorial (κ - 1) := Nat.dvd_factorial hd_pos (by omega)
  exact hcop.coprime_dvd_left hdvd

end Papers.arxiv_2607_18087
