module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dao Nguyen Van Anh, Steven Senger, Dung The
   Tran, Le Anh Vinh, "Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results",
   arXiv:2603.21292, https://arxiv.org/abs/2603.21292. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Positivity

/-!
# Parabolic Distance in Planar Finite Fields: Definitions, Preliminaries, and the `3 / 2` Threshold

This module develops, under standard Lean axioms, the foundational objects, Fourier-analytic and
additive-combinatorial preliminaries, parabolic shear transformations, and the point–line incidence
proof of the full-distance exponent `3 / 2` for the planar parabolic distance functional
`‖x - y‖_P = (x₂ - y₂) + (x₁ - y₁) ^ 2` over finite fields of characteristic different from `2`,
together with a prime-field witness on `ZMod 3` and a characteristic-`2` counterexample on
`GaloisField 2 3` showing that `ringChar F ≠ 2` is indispensable.

## Main declarations

- `Papers.arxiv_2603_21292.parabolicDist`,
  `Papers.arxiv_2603_21292.bipartiteParabolicDistSet`,
  `Papers.arxiv_2603_21292.parabolicDistSet`,
  `Papers.arxiv_2603_21292.mem_parabolicDistSet_product_iff`,
  `Papers.arxiv_2603_21292.bipartiteParabolicDistCount`,
  `Papers.arxiv_2603_21292.parabolicDistCount`,
  `Papers.arxiv_2603_21292.sum_bipartiteParabolicDistCount`,
  `Papers.arxiv_2603_21292.sum_parabolicDistCount`,
  `Papers.arxiv_2603_21292.div_le_card_bipartiteParabolicDistSet`,
  `Papers.arxiv_2603_21292.div_le_card_parabolicDistSet`.
- `Papers.arxiv_2603_21292.verticalFiber`,
  `Papers.arxiv_2603_21292.maxVerticalSlice`,
  `Papers.arxiv_2603_21292.fiberAlignmentEnergy`,
  `Papers.arxiv_2603_21292.fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq`.
- `Papers.arxiv_2603_21292.shearLeft`, `Papers.arxiv_2603_21292.shearRight`,
  `Papers.arxiv_2603_21292.shearEquiv`,
  `Papers.arxiv_2603_21292.shearLeftSet`, `Papers.arxiv_2603_21292.shearRightSet`,
  `Papers.arxiv_2603_21292.parabolicDist_eq_shear`,
  `Papers.arxiv_2603_21292.bipartiteParabolicDistCount_eq_shear`,
  `Papers.arxiv_2603_21292.parabolicDistCount_eq_shear`,
  `Papers.arxiv_2603_21292.verticalFiber_shearLeftSet`,
  `Papers.arxiv_2603_21292.verticalFiber_shearRightSet`,
  `Papers.arxiv_2603_21292.maxVerticalSlice_shearLeftSet`,
  `Papers.arxiv_2603_21292.maxVerticalSlice_shearRightSet`.
- `Papers.arxiv_2603_21292.sum_addChar_mul_eq_ite`,
  `Papers.arxiv_2603_21292.exists_ne_zero_addChar`,
  `Papers.arxiv_2603_21292.unnormFourier`,
  `Papers.arxiv_2603_21292.sum_norm_unnormFourier_sq`,
  `Papers.arxiv_2603_21292.addEnergy_le_card_mul_min`,
  `Papers.arxiv_2603_21292.addEnergy_le_rpow_three_halves`,
  `Papers.arxiv_2603_21292.addEnergy_image_add_right`,
  `Papers.arxiv_2603_21292.addEnergy_image_sub_right`.
- `Papers.arxiv_2603_21292.abs_pointLineIncidences_sub_le_vinh_rpow`,
  `Papers.arxiv_2603_21292.incidenceLine`, `Papers.arxiv_2603_21292.incidenceLineSet`,
  `Papers.arxiv_2603_21292.parabolicDistCount_eq_pointLineIncidences`,
  `Papers.arxiv_2603_21292.parabolicDistCount_ge_of_vinh`,
  `Papers.arxiv_2603_21292.parabolicDistSet_eq_univ_of_rpow_three_halves_lt`,
  `Papers.arxiv_2603_21292.parabolicDistSet_eq_univ_of_one_lt_const`,
  `Papers.arxiv_2603_21292.exists_const_parabolicDistSet_eq_univ`,
  `Papers.arxiv_2603_21292.witness_zmod3_startingpoint`,
  `Papers.arxiv_2603_21292.exists_char_two_counterexample_galoisField`,
  `Papers.arxiv_2603_21292.not_forall_field_parabolicDistSet_eq_univ`.

## Source correspondence

In `parabolicDistances.tex` (`arXiv:2603.21292`):
- `\label{eq:def-parabolic-distance}`, and `\label{eq:bipartite-CS}`
  (Section 1, and `\label{sec:bipartite}`):
  `parabolicDist`, `bipartiteParabolicDistSet`, `parabolicDistSet`,
  `bipartiteParabolicDistCount`, `parabolicDistCount`, and their Cauchy–Schwarz lower bounds.
- `\label{eq:def-K}`, and `\label{eq:def-fiber-energy}`
  (Section 1 and `\label{sec:fiber-energy}`):
  `verticalFiber`, `maxVerticalSlice`, `fiberAlignmentEnergy`, and
  `fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq`.
- `\label{eq:def-shears}`, and `\label{lem:K-preserved}`
  (`\label{sec:proof-main}` and `\label{sec:fiber-energy}`):
  `shearLeft`, `shearRight`, `shearEquiv`, `shearLeftSet`, `shearRightSet`,
  `parabolicDist_eq_shear`, `bipartiteParabolicDistCount_eq_shear`, `parabolicDistCount_eq_shear`,
  `verticalFiber_shearLeftSet`, `verticalFiber_shearRightSet`,
  `card_shearLeftSet_inter_vertical_eq`, `card_shearRightSet_inter_vertical_eq`,
  `maxVerticalSlice_shearLeftSet`, and `maxVerticalSlice_shearRightSet`.
- `\label{sec:preliminaries}`:
  `sum_addChar_mul_eq_ite`, `exists_ne_zero_addChar`, `unnormFourier`,
  `sum_norm_unnormFourier_sq`, `addEnergy_le_card_mul_min`, `addEnergy_le_rpow_three_halves`,
  `addEnergy_image_add_right`, and `addEnergy_image_sub_right`.
- `\label{appendix-section}` (`\label{thm:Vinh-point-line}` and `\label{startingpoint}`):
  `abs_pointLineIncidences_sub_le_vinh_rpow`, `incidenceLine`, `incidenceLineSet`,
  `parabolicDistCount_eq_pointLineIncidences`, `parabolicDistCount_ge_of_vinh`,
  `parabolicDistSet_eq_univ_of_rpow_three_halves_lt`, `parabolicDistSet_eq_univ_of_one_lt_const`,
  and `exists_const_parabolicDistSet_eq_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_21292

/-! ### 1. Parabolic distance, distance sets, and multiplicity counting functions -/

section ParabolicDist

variable {F : Type*} [Ring F]

/-- The planar parabolic distance functional `‖x - y‖_P = (x₂ - y₂) + (x₁ - y₁) ^ 2` on `F × F`. -/
def parabolicDist (x y : F × F) : F :=
  (x.2 - y.2) + (x.1 - y.1) ^ 2

theorem parabolicDist_def (x y : F × F) :
    parabolicDist x y = (x.2 - y.2) + (x.1 - y.1) ^ 2 := by rfl

@[simp, grind =]
theorem parabolicDist_mk (x₁ x₂ y₁ y₂ : F) :
    parabolicDist (x₁, x₂) (y₁, y₂) = (x₂ - y₂) + (x₁ - y₁) ^ 2 := by rfl

@[simp, grind =]
theorem parabolicDist_self (x : F × F) : parabolicDist x x = 0 := by
  simp [parabolicDist_def]

section DecidableRing

variable [DecidableEq F]

/-- The bipartite parabolic distance set `Δ_P(E, B) = { ‖x - y‖_P : x ∈ E, y ∈ B }`. -/
def bipartiteParabolicDistSet (E B : Finset (F × F)) : Finset F :=
  (E ×ˢ B).image (fun p ↦ parabolicDist p.1 p.2)

theorem bipartiteParabolicDistSet_def (E B : Finset (F × F)) :
    bipartiteParabolicDistSet E B = (E ×ˢ B).image (fun p ↦ parabolicDist p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_bipartiteParabolicDistSet_iff {E B : Finset (F × F)} {t : F} :
    t ∈ bipartiteParabolicDistSet E B ↔ ∃ x ∈ E, ∃ y ∈ B, parabolicDist x y = t := by
  rw [bipartiteParabolicDistSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, h⟩
    rcases Finset.mem_product.mp hmem with ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, h⟩

@[simp]
theorem bipartiteParabolicDistSet_empty_left (B : Finset (F × F)) :
    bipartiteParabolicDistSet ∅ B = ∅ := by
  simp [bipartiteParabolicDistSet_def]

@[simp]
theorem bipartiteParabolicDistSet_empty_right (E : Finset (F × F)) :
    bipartiteParabolicDistSet E ∅ = ∅ := by
  simp [bipartiteParabolicDistSet_def]

/-- Nonempty planar sets `E` and `B` determine a nonempty bipartite parabolic distance set. -/
theorem bipartiteParabolicDistSet_nonempty {E B : Finset (F × F)}
    (hE : E.Nonempty) (hB : B.Nonempty) : (bipartiteParabolicDistSet E B).Nonempty := by
  rcases hE with ⟨x, hx⟩
  rcases hB with ⟨y, hy⟩
  exact ⟨parabolicDist x y, mem_bipartiteParabolicDistSet_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩

/-- Monotonicity of `bipartiteParabolicDistSet` in both planar set arguments. -/
theorem bipartiteParabolicDistSet_mono {E₁ E₂ B₁ B₂ : Finset (F × F)}
    (hE : E₁ ⊆ E₂) (hB : B₁ ⊆ B₂) :
    bipartiteParabolicDistSet E₁ B₁ ⊆ bipartiteParabolicDistSet E₂ B₂ :=
  Finset.image_subset_image (Finset.product_subset_product hE hB)

/-- Upper bound `|Δ_P(E, B)| ≤ |F|` over a finite ring `F`. -/
theorem card_bipartiteParabolicDistSet_le_card [Fintype F] (E B : Finset (F × F)) :
    (bipartiteParabolicDistSet E B).card ≤ Fintype.card F :=
  Finset.card_le_univ _

/-- Membership in `Δ_P(A₁ × B₁, A₂ × B₂)` for Cartesian product sets. -/
theorem mem_bipartiteParabolicDistSet_product_iff {A₁ B₁ A₂ B₂ : Finset F} {t : F} :
    t ∈ bipartiteParabolicDistSet (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) ↔
      ∃ a ∈ A₁, ∃ a' ∈ A₂, ∃ b ∈ B₁, ∃ b' ∈ B₂, (b - b') + (a - a') ^ 2 = t := by
  simp only [mem_bipartiteParabolicDistSet_iff, Prod.exists, Finset.mem_product, parabolicDist_mk]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, a', b', ⟨ha', hb'⟩, h⟩
    exact ⟨a, ha, a', ha', b, hb, b', hb', h⟩
  · rintro ⟨a, ha, a', ha', b, hb, b', hb', h⟩
    exact ⟨a, b, ⟨ha, hb⟩, a', b', ⟨ha', hb'⟩, h⟩

/-- The parabolic distance set `Δ_P(E) = { ‖x - y‖_P : x, y ∈ E }` determined by `E ⊆ F × F`. -/
def parabolicDistSet (E : Finset (F × F)) : Finset F :=
  bipartiteParabolicDistSet E E

theorem parabolicDistSet_def (E : Finset (F × F)) :
    parabolicDistSet E = bipartiteParabolicDistSet E E := by rfl

theorem parabolicDistSet_eq_image (E : Finset (F × F)) :
    parabolicDistSet E = (E ×ˢ E).image (fun p ↦ parabolicDist p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_parabolicDistSet_iff {E : Finset (F × F)} {t : F} :
    t ∈ parabolicDistSet E ↔ ∃ x ∈ E, ∃ y ∈ E, parabolicDist x y = t :=
  mem_bipartiteParabolicDistSet_iff

@[simp]
theorem parabolicDistSet_empty : parabolicDistSet (∅ : Finset (F × F)) = ∅ := by
  simp [parabolicDistSet_def]

/-- Every nonempty planar set `E` attains the parabolic distance `0`. -/
theorem zero_mem_parabolicDistSet {E : Finset (F × F)} (hE : E.Nonempty) :
    (0 : F) ∈ parabolicDistSet E := by
  rcases hE with ⟨x, hx⟩
  exact mem_parabolicDistSet_iff.mpr ⟨x, hx, x, hx, parabolicDist_self x⟩

/-- Every nonempty planar set `E` has a nonempty parabolic distance set. -/
theorem parabolicDistSet_nonempty {E : Finset (F × F)} (hE : E.Nonempty) :
    (parabolicDistSet E).Nonempty :=
  ⟨0, zero_mem_parabolicDistSet hE⟩

/-- Monotonicity of `parabolicDistSet` with respect to set inclusion. -/
theorem parabolicDistSet_mono {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    parabolicDistSet E₁ ⊆ parabolicDistSet E₂ :=
  bipartiteParabolicDistSet_mono h h

/-- Upper bound `|Δ_P(E)| ≤ |F|` over a finite ring `F`. -/
theorem card_parabolicDistSet_le_card [Fintype F] (E : Finset (F × F)) :
    (parabolicDistSet E).card ≤ Fintype.card F :=
  card_bipartiteParabolicDistSet_le_card E E

/-- Membership in `Δ_P(A × B)` for a Cartesian product `A ×ˢ B ⊆ F × F`. -/
theorem mem_parabolicDistSet_product_iff {A B : Finset F} {t : F} :
    t ∈ parabolicDistSet (A ×ˢ B) ↔
      ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ B, ∃ b' ∈ B, (b - b') + (a - a') ^ 2 = t :=
  mem_bipartiteParabolicDistSet_product_iff

/-- Bipartite parabolic distance multiplicity
`ν_{E, B}(t) = |{ (x, y) ∈ E × B : ‖x - y‖_P = t }|`. -/
def bipartiteParabolicDistCount (E B : Finset (F × F)) (t : F) : ℕ :=
  ((E ×ˢ B).filter (fun p ↦ parabolicDist p.1 p.2 = t)).card

theorem bipartiteParabolicDistCount_def (E B : Finset (F × F)) (t : F) :
    bipartiteParabolicDistCount E B t =
      ((E ×ˢ B).filter (fun p ↦ parabolicDist p.1 p.2 = t)).card := by rfl

theorem bipartiteParabolicDistCount_eq_card_filter (E B : Finset (F × F)) (t : F) :
    bipartiteParabolicDistCount E B t =
      ((E ×ˢ B).filter (fun p ↦ parabolicDist p.1 p.2 = t)).card := by rfl

@[simp]
theorem bipartiteParabolicDistCount_empty_left (B : Finset (F × F)) (t : F) :
    bipartiteParabolicDistCount ∅ B t = 0 := by
  simp [bipartiteParabolicDistCount_def]

@[simp]
theorem bipartiteParabolicDistCount_empty_right (E : Finset (F × F)) (t : F) :
    bipartiteParabolicDistCount E ∅ t = 0 := by
  simp [bipartiteParabolicDistCount_def]

theorem bipartiteParabolicDistCount_pos_iff {E B : Finset (F × F)} {t : F} :
    0 < bipartiteParabolicDistCount E B t ↔ t ∈ bipartiteParabolicDistSet E B := by
  rw [bipartiteParabolicDistCount_def, Finset.card_pos, mem_bipartiteParabolicDistSet_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, h⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩⟩

theorem bipartiteParabolicDistCount_eq_zero_iff {E B : Finset (F × F)} {t : F} :
    bipartiteParabolicDistCount E B t = 0 ↔ t ∉ bipartiteParabolicDistSet E B := by
  rw [← bipartiteParabolicDistCount_pos_iff]
  omega

/-- Parabolic distance multiplicity `ν(t) = |{ (x, y) ∈ E × E : ‖x - y‖_P = t }|`. -/
def parabolicDistCount (E : Finset (F × F)) (t : F) : ℕ :=
  bipartiteParabolicDistCount E E t

theorem parabolicDistCount_def (E : Finset (F × F)) (t : F) :
    parabolicDistCount E t = bipartiteParabolicDistCount E E t := by rfl

theorem parabolicDistCount_eq_card_filter (E : Finset (F × F)) (t : F) :
    parabolicDistCount E t =
      ((E ×ˢ E).filter (fun p ↦ parabolicDist p.1 p.2 = t)).card := by rfl

@[simp]
theorem parabolicDistCount_empty (t : F) :
    parabolicDistCount (∅ : Finset (F × F)) t = 0 := by
  simp [parabolicDistCount_def]

theorem parabolicDistCount_pos_iff {E : Finset (F × F)} {t : F} :
    0 < parabolicDistCount E t ↔ t ∈ parabolicDistSet E :=
  bipartiteParabolicDistCount_pos_iff

theorem parabolicDistCount_eq_zero_iff {E : Finset (F × F)} {t : F} :
    parabolicDistCount E t = 0 ↔ t ∉ parabolicDistSet E :=
  bipartiteParabolicDistCount_eq_zero_iff

section FiniteRing

variable [Fintype F]

/-- First-moment identity `∑_{t ∈ F} ν_{E, B}(t) = |E| * |B|`. -/
theorem sum_bipartiteParabolicDistCount (E B : Finset (F × F)) :
    ∑ t : F, bipartiteParabolicDistCount E B t = E.card * B.card := by
  rw [← Finset.card_product]
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm

/-- First-moment identity `∑_{t ∈ F} ν(t) = |E| ^ 2`. -/
theorem sum_parabolicDistCount (E : Finset (F × F)) :
    ∑ t : F, parabolicDistCount E t = E.card ^ 2 := by
  rw [sq]
  exact sum_bipartiteParabolicDistCount E E

/-- Positivity of the bipartite second moment `∑_{t ∈ F} ν_{E, B}(t) ^ 2` for nonempty `E, B`. -/
theorem sum_bipartiteParabolicDistCount_sq_pos {E B : Finset (F × F)}
    (hE : E.Nonempty) (hB : B.Nonempty) :
    0 < ∑ t : F, bipartiteParabolicDistCount E B t ^ 2 := by
  rcases bipartiteParabolicDistSet_nonempty hE hB with ⟨t₀, ht₀⟩
  have hpos : 0 < bipartiteParabolicDistCount E B t₀ ^ 2 :=
    pow_pos (bipartiteParabolicDistCount_pos_iff.mpr ht₀) 2
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun t : F ↦ bipartiteParabolicDistCount E B t ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀))

/-- Positivity of the second moment `∑_{t ∈ F} ν(t) ^ 2` for nonempty `E`. -/
theorem sum_parabolicDistCount_sq_pos {E : Finset (F × F)} (hE : E.Nonempty) :
    0 < ∑ t : F, parabolicDistCount E t ^ 2 :=
  sum_bipartiteParabolicDistCount_sq_pos hE hE

/-- Cleared-denominator Cauchy–Schwarz bound `|E| ^ 2 * |B| ^ 2 ≤ |Δ_P(E, B)| * ∑_t ν_{E, B}(t)^2`
in `ℕ`. -/
theorem mul_sq_le_card_bipartiteParabolicDistSet_mul_sum_sq (E B : Finset (F × F)) :
    E.card ^ 2 * B.card ^ 2 ≤
      (bipartiteParabolicDistSet E B).card *
        ∑ t : F, bipartiteParabolicDistCount E B t ^ 2 := by
  let Δ := bipartiteParabolicDistSet E B
  have hsum : ∑ t ∈ Δ, bipartiteParabolicDistCount E B t = E.card * B.card := by
    rw [← sum_bipartiteParabolicDistCount E B]
    refine Finset.sum_subset (Finset.subset_univ Δ) (fun t _ ht ↦ ?_)
    exact bipartiteParabolicDistCount_eq_zero_iff.mpr ht
  calc E.card ^ 2 * B.card ^ 2
      = (∑ t ∈ Δ, 1 * bipartiteParabolicDistCount E B t) ^ 2 := by
        simp only [one_mul, hsum]; ring
    _ ≤ (∑ _t ∈ Δ, 1 ^ 2) * ∑ t ∈ Δ, bipartiteParabolicDistCount E B t ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Δ _ _
    _ = Δ.card * ∑ t ∈ Δ, bipartiteParabolicDistCount E B t ^ 2 := by simp
    _ ≤ Δ.card * ∑ t : F, bipartiteParabolicDistCount E B t ^ 2 :=
        Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))

/-- Cleared-denominator Cauchy–Schwarz bound `|E| ^ 4 ≤ |Δ_P(E)| * ∑_t ν(t) ^ 2` in `ℕ`. -/
theorem pow_four_le_card_parabolicDistSet_mul_sum_sq (E : Finset (F × F)) :
    E.card ^ 4 ≤ (parabolicDistSet E).card * ∑ t : F, parabolicDistCount E t ^ 2 := by
  calc E.card ^ 4 = E.card ^ 2 * E.card ^ 2 := by ring
    _ ≤ (parabolicDistSet E).card * ∑ t : F, parabolicDistCount E t ^ 2 :=
        mul_sq_le_card_bipartiteParabolicDistSet_mul_sum_sq E E

/-- Cleared-denominator Cauchy–Schwarz bound `|E| ^ 2 * |B| ^ 2 ≤ |Δ_P(E, B)| * ∑_t ν_{E, B}(t)^2`
in `ℝ`. -/
theorem mul_sq_le_card_bipartiteParabolicDistSet_mul_sum_sq_real (E B : Finset (F × F)) :
    (E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 ≤
      ((bipartiteParabolicDistSet E B).card : ℝ) *
        ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 := by
  exact_mod_cast mul_sq_le_card_bipartiteParabolicDistSet_mul_sum_sq E B

/-- Cleared-denominator Cauchy–Schwarz bound `|E| ^ 4 ≤ |Δ_P(E)| * ∑_t ν(t) ^ 2` in `ℝ`. -/
theorem pow_four_le_card_parabolicDistSet_mul_sum_sq_real (E : Finset (F × F)) :
    (E.card : ℝ) ^ 4 ≤
      ((parabolicDistSet E).card : ℝ) * ∑ t : F, (parabolicDistCount E t : ℝ) ^ 2 := by
  exact_mod_cast pow_four_le_card_parabolicDistSet_mul_sum_sq E

/-- Fractional Cauchy–Schwarz lower bound
`(|E| ^ 2 * |B| ^ 2) / ∑_t ν_{E, B}(t) ^ 2 ≤ |Δ_P(E, B)|` for nonempty planar sets `E, B`. -/
theorem div_le_card_bipartiteParabolicDistSet {E B : Finset (F × F)}
    (hE : E.Nonempty) (hB : B.Nonempty) :
    ((E.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) /
        (∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2) ≤
      ((bipartiteParabolicDistSet E B).card : ℝ) := by
  have hpos : (0 : ℝ) < ∑ t : F, (bipartiteParabolicDistCount E B t : ℝ) ^ 2 := by
    exact_mod_cast sum_bipartiteParabolicDistCount_sq_pos hE hB
  rw [div_le_iff₀ hpos]
  exact mul_sq_le_card_bipartiteParabolicDistSet_mul_sum_sq_real E B

/-- Fractional Cauchy–Schwarz lower bound `|E| ^ 4 / ∑_t ν(t) ^ 2 ≤ |Δ_P(E)|` for a nonempty
planar set `E`. -/
theorem div_le_card_parabolicDistSet {E : Finset (F × F)} (hE : E.Nonempty) :
    (E.card : ℝ) ^ 4 / (∑ t : F, (parabolicDistCount E t : ℝ) ^ 2) ≤
      ((parabolicDistSet E).card : ℝ) := by
  have hpow : (E.card : ℝ) ^ 4 = (E.card : ℝ) ^ 2 * (E.card : ℝ) ^ 2 := by ring
  rw [hpow, parabolicDistSet_def]
  simp_rw [parabolicDistCount_def]
  exact div_le_card_bipartiteParabolicDistSet hE hE

end FiniteRing

end DecidableRing

end ParabolicDist

/-! ### 2. Vertical fibers, maximum vertical slice, and fiber alignment energy -/

section VerticalFibers

section DecidableOnly

variable {F : Type*} [DecidableEq F]

/-- The vertical fiber `E_u = { y ∈ F : (u, y) ∈ E }` of `E ⊆ F × F` above `u ∈ F`. -/
def verticalFiber (E : Finset (F × F)) (u : F) : Finset F :=
  (E.filter (fun p ↦ p.1 = u)).image Prod.snd

theorem verticalFiber_def (E : Finset (F × F)) (u : F) :
    verticalFiber E u = (E.filter (fun p ↦ p.1 = u)).image Prod.snd := by rfl

@[simp, grind =]
theorem mem_verticalFiber_iff {E : Finset (F × F)} {y u : F} :
    y ∈ verticalFiber E u ↔ (u, y) ∈ E := by
  simp only [verticalFiber_def, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨h, ha⟩, hb⟩ ↦ ha ▸ hb ▸ h, fun h ↦ ⟨u, y, ⟨h, rfl⟩, rfl⟩⟩

@[simp]
theorem verticalFiber_empty (u : F) : verticalFiber (∅ : Finset (F × F)) u = ∅ := by
  simp [verticalFiber_def]

theorem verticalFiber_mono {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) (u : F) :
    verticalFiber E₁ u ⊆ verticalFiber E₂ u :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

/-- Cardinality of `verticalFiber E u` equals the filtered point count `{ p ∈ E : p.1 = u }`. -/
theorem card_verticalFiber_eq_card_filter (E : Finset (F × F)) (u : F) :
    (verticalFiber E u).card = (E.filter (fun p ↦ p.1 = u)).card := by
  rw [verticalFiber_def]
  refine Finset.card_image_of_injOn (fun p hp q hq hsnd ↦ ?_)
  have hp1 : p.1 = u := (Finset.mem_filter.mp hp).2
  have hq1 : q.1 = u := (Finset.mem_filter.mp hq).2
  exact Prod.ext (hp1.trans hq1.symm) hsnd

/-- Vertical fibers of a Cartesian product `A ×ˢ B` equal `B` over `A` and `∅` outside `A`. -/
theorem verticalFiber_product (A B : Finset F) (u : F) :
    verticalFiber (A ×ˢ B) u = if u ∈ A then B else ∅ := by
  ext y
  split_ifs with hu <;> simp [hu]

end DecidableOnly

section FintypeFibers

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- Over a finite type `F`, `|E_u| = |E ∩ ({u} × F)|`. -/
theorem card_verticalFiber_eq_card_inter (E : Finset (F × F)) (u : F) :
    (verticalFiber E u).card = (E ∩ ({u} ×ˢ Finset.univ)).card := by
  rw [card_verticalFiber_eq_card_filter]
  congr 1
  ext ⟨x, y⟩
  simp [eq_comm]

/-- Partition of `E` into vertical fibers: `∑_{u ∈ F} |E_u| = |E|`. -/
theorem sum_card_verticalFiber (E : Finset (F × F)) :
    ∑ u : F, (verticalFiber E u).card = E.card := by
  simp_rw [card_verticalFiber_eq_card_filter]
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Fiberwise summation over `E` decomposed along `verticalFiber E u`. -/
theorem sum_eq_sum_verticalFiber {M : Type*} [AddCommMonoid M]
    (E : Finset (F × F)) (f : F × F → M) :
    ∑ p ∈ E, f p = ∑ u : F, ∑ y ∈ verticalFiber E u, f (u, y) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun u _ ↦ ?_)
  rw [verticalFiber_def, Finset.sum_image]
  · refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    have hp1 : p.1 = u := (Finset.mem_filter.mp hp).2
    rw [← hp1]
  · intro p hp q hq hsnd
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hsnd

/-- Maximum vertical slice size `K_E = max_{u ∈ F} |E ∩ ({u} × F)|`. -/
def maxVerticalSlice (E : Finset (F × F)) : ℕ :=
  Finset.univ.sup (fun u : F ↦ (verticalFiber E u).card)

theorem maxVerticalSlice_def (E : Finset (F × F)) :
    maxVerticalSlice E = Finset.univ.sup (fun u : F ↦ (verticalFiber E u).card) := by rfl

theorem maxVerticalSlice_eq_sup_inter (E : Finset (F × F)) :
    maxVerticalSlice E = Finset.univ.sup (fun u : F ↦ (E ∩ ({u} ×ˢ Finset.univ)).card) := by
  simp_rw [maxVerticalSlice_def, card_verticalFiber_eq_card_inter]

/-- Over a nonempty finite type `F`, `maxVerticalSlice E` agrees with `Finset.max'` of the slice
cardinalities `|E ∩ ({u} × F)|`. -/
theorem maxVerticalSlice_eq_max' [Nonempty F] (E : Finset (F × F)) :
    maxVerticalSlice E =
      (Finset.univ.image (fun u : F ↦ (E ∩ ({u} ×ˢ Finset.univ)).card)).max'
        (Finset.univ_nonempty.image _) := by
  rw [maxVerticalSlice_eq_sup_inter]
  let S : Finset ℕ := Finset.univ.image (fun u : F ↦ (E ∩ ({u} ×ˢ Finset.univ)).card)
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  change Finset.univ.sup (fun u : F ↦ (E ∩ ({u} ×ˢ Finset.univ)).card) = S.max' hS
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le (fun u hu ↦ ?_)
    exact S.le_max' _ (Finset.mem_image_of_mem _ hu)
  · refine S.max'_le hS _ (fun k hk ↦ ?_)
    rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
    exact Finset.le_sup (f := fun u : F ↦ (E ∩ ({u} ×ˢ Finset.univ)).card) hu

@[simp]
theorem maxVerticalSlice_empty : maxVerticalSlice (∅ : Finset (F × F)) = 0 := by
  simp [maxVerticalSlice_def]

theorem card_verticalFiber_le_maxVerticalSlice (E : Finset (F × F)) (u : F) :
    (verticalFiber E u).card ≤ maxVerticalSlice E :=
  Finset.le_sup (f := fun u : F ↦ (verticalFiber E u).card) (Finset.mem_univ u)

theorem maxVerticalSlice_le_iff {E : Finset (F × F)} {k : ℕ} :
    maxVerticalSlice E ≤ k ↔ ∀ u : F, (verticalFiber E u).card ≤ k := by
  simp [maxVerticalSlice_def]

theorem maxVerticalSlice_pos_iff {E : Finset (F × F)} :
    0 < maxVerticalSlice E ↔ E.Nonempty := by
  rw [maxVerticalSlice_def, Finset.lt_sup_iff]
  constructor
  · rintro ⟨u, _, hpos⟩
    rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
    exact ⟨(u, y), mem_verticalFiber_iff.mp hy⟩
  · rintro ⟨⟨u, y⟩, hmem⟩
    exact ⟨u, Finset.mem_univ u, Finset.card_pos.mpr ⟨y, mem_verticalFiber_iff.mpr hmem⟩⟩

theorem maxVerticalSlice_eq_zero_iff {E : Finset (F × F)} :
    maxVerticalSlice E = 0 ↔ E = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, ← maxVerticalSlice_pos_iff]
  omega

theorem maxVerticalSlice_le_card (E : Finset (F × F)) :
    maxVerticalSlice E ≤ E.card := by
  rw [maxVerticalSlice_le_iff, ← sum_card_verticalFiber E]
  intro u
  exact Finset.single_le_sum (f := fun u : F ↦ (verticalFiber E u).card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)

/-- Monotonicity of `maxVerticalSlice` under planar set inclusion. -/
theorem maxVerticalSlice_mono {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    maxVerticalSlice E₁ ≤ maxVerticalSlice E₂ := by
  rw [maxVerticalSlice_le_iff]
  intro u
  exact (Finset.card_le_card (verticalFiber_mono h u)).trans
    (card_verticalFiber_le_maxVerticalSlice E₂ u)

/-- For a Cartesian product `A ×ˢ B` with `A` nonempty, the maximum vertical slice has size
`|B|`. -/
theorem maxVerticalSlice_product (A B : Finset F) (hA : A.Nonempty) :
    maxVerticalSlice (A ×ˢ B) = B.card := by
  refine le_antisymm ?_ ?_
  · rw [maxVerticalSlice_le_iff]
    intro u
    rw [verticalFiber_product]
    split_ifs <;> simp
  · rcases hA with ⟨u, hu⟩
    calc B.card = (verticalFiber (A ×ˢ B) u).card := by simp [verticalFiber_product, hu]
      _ ≤ maxVerticalSlice (A ×ˢ B) := card_verticalFiber_le_maxVerticalSlice _ u

end FintypeFibers

section FiberEnergy

variable {F : Type*} [Add F] [Fintype F] [DecidableEq F]

/-- Fiber alignment energy `\mathcal{E}_{\mathrm{fib}}(E) = ∑_{u, u' ∈ F} E_+(E_u, E_{u'})` of a
planar set `E ⊆ F × F`. -/
def fiberAlignmentEnergy (E : Finset (F × F)) : ℕ :=
  ∑ u : F, ∑ u' : F, Finset.addEnergy (verticalFiber E u) (verticalFiber E u')

theorem fiberAlignmentEnergy_def (E : Finset (F × F)) :
    fiberAlignmentEnergy E =
      ∑ u : F, ∑ u' : F, Finset.addEnergy (verticalFiber E u) (verticalFiber E u') := by rfl

@[simp]
theorem fiberAlignmentEnergy_empty :
    fiberAlignmentEnergy (∅ : Finset (F × F)) = 0 := by
  simp [fiberAlignmentEnergy_def]

theorem fiberAlignmentEnergy_mono {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    fiberAlignmentEnergy E₁ ≤ fiberAlignmentEnergy E₂ := by
  rw [fiberAlignmentEnergy_def, fiberAlignmentEnergy_def]
  exact Finset.sum_le_sum (fun u _ ↦ Finset.sum_le_sum (fun u' _ ↦
    Finset.addEnergy_mono (verticalFiber_mono h u) (verticalFiber_mono h u')))

end FiberEnergy

end VerticalFibers

/-! ### 3. Parabolic shear transformations and preservation of vertical fibers -/

section Shears

section RingShears

variable {F : Type*} [Ring F]

/-- Upward parabolic shear `(x₁, x₂) ↦ (x₁, x₂ + x₁ ^ 2)`. -/
def shearLeft (x : F × F) : F × F :=
  (x.1, x.2 + x.1 ^ 2)

theorem shearLeft_def (x : F × F) : shearLeft x = (x.1, x.2 + x.1 ^ 2) := by rfl

@[simp, grind =]
theorem shearLeft_mk (x₁ x₂ : F) : shearLeft (x₁, x₂) = (x₁, x₂ + x₁ ^ 2) := by rfl

@[simp, grind =]
theorem shearLeft_fst (x : F × F) : (shearLeft x).1 = x.1 := by rfl

@[simp, grind =]
theorem shearLeft_snd (x : F × F) : (shearLeft x).2 = x.2 + x.1 ^ 2 := by rfl

/-- Downward parabolic shear `(y₁, y₂) ↦ (y₁, y₂ - y₁ ^ 2)`. -/
def shearRight (y : F × F) : F × F :=
  (y.1, y.2 - y.1 ^ 2)

theorem shearRight_def (y : F × F) : shearRight y = (y.1, y.2 - y.1 ^ 2) := by rfl

@[simp, grind =]
theorem shearRight_mk (y₁ y₂ : F) : shearRight (y₁, y₂) = (y₁, y₂ - y₁ ^ 2) := by rfl

@[simp, grind =]
theorem shearRight_fst (y : F × F) : (shearRight y).1 = y.1 := by rfl

@[simp, grind =]
theorem shearRight_snd (y : F × F) : (shearRight y).2 = y.2 - y.1 ^ 2 := by rfl

@[simp]
theorem shearRight_shearLeft (x : F × F) : shearRight (shearLeft x) = x := by
  ext <;> simp [shearLeft_def, shearRight_def]

@[simp]
theorem shearLeft_shearRight (y : F × F) : shearLeft (shearRight y) = y := by
  ext <;> simp [shearLeft_def, shearRight_def]

theorem shearLeft_injective : Function.Injective (shearLeft (F := F)) :=
  Function.LeftInverse.injective shearRight_shearLeft

theorem shearRight_injective : Function.Injective (shearRight (F := F)) :=
  Function.LeftInverse.injective shearLeft_shearRight

variable (F) in
/-- Equivalence `F × F ≃ F × F` given by `shearLeft` with inverse `shearRight`. -/
def shearEquiv : F × F ≃ F × F where
  toFun := shearLeft
  invFun := shearRight
  left_inv := shearRight_shearLeft
  right_inv := shearLeft_shearRight

@[simp]
theorem shearEquiv_apply (x : F × F) : shearEquiv F x = shearLeft x := by rfl

@[simp]
theorem shearEquiv_symm_apply (y : F × F) : (shearEquiv F).symm y = shearRight y := by rfl

section DecidableShears

variable [DecidableEq F]

/-- Upward parabolic shear image `A = { (x₁, x₂ + x₁ ^ 2) : x ∈ E }`. -/
def shearLeftSet (E : Finset (F × F)) : Finset (F × F) :=
  E.image shearLeft

/-- Downward parabolic shear image `B = { (y₁, y₂ - y₁ ^ 2) : y ∈ E }`. -/
def shearRightSet (E : Finset (F × F)) : Finset (F × F) :=
  E.image shearRight

theorem shearLeftSet_def (E : Finset (F × F)) : shearLeftSet E = E.image shearLeft := by rfl

theorem shearRightSet_def (E : Finset (F × F)) : shearRightSet E = E.image shearRight := by rfl

@[simp]
theorem shearLeftSet_empty : shearLeftSet (∅ : Finset (F × F)) = ∅ := by
  simp [shearLeftSet_def]

@[simp]
theorem shearRightSet_empty : shearRightSet (∅ : Finset (F × F)) = ∅ := by
  simp [shearRightSet_def]

@[simp]
theorem card_shearLeftSet (E : Finset (F × F)) : (shearLeftSet E).card = E.card :=
  Finset.card_image_of_injective E shearLeft_injective

@[simp]
theorem card_shearRightSet (E : Finset (F × F)) : (shearRightSet E).card = E.card :=
  Finset.card_image_of_injective E shearRight_injective

@[simp, grind =]
theorem mem_shearLeftSet_iff {E : Finset (F × F)} {a : F × F} :
    a ∈ shearLeftSet E ↔ shearRight a ∈ E := by
  simp only [shearLeftSet_def, Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (shearRight_shearLeft x).symm ▸ hx,
    fun h ↦ ⟨shearRight a, h, shearLeft_shearRight a⟩⟩

@[simp, grind =]
theorem mem_shearRightSet_iff {E : Finset (F × F)} {b : F × F} :
    b ∈ shearRightSet E ↔ shearLeft b ∈ E := by
  simp only [shearRightSet_def, Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (shearLeft_shearRight y).symm ▸ hy,
    fun h ↦ ⟨shearLeft b, h, shearRight_shearLeft b⟩⟩

theorem mem_shearLeftSet_iff_exists {E : Finset (F × F)} {a : F × F} :
    a ∈ shearLeftSet E ↔ ∃ x ∈ E, shearLeft x = a :=
  Finset.mem_image

theorem mem_shearRightSet_iff_exists {E : Finset (F × F)} {b : F × F} :
    b ∈ shearRightSet E ↔ ∃ y ∈ E, shearRight y = b :=
  Finset.mem_image

/-- Summation over `shearLeftSet E` reindexed along `shearLeft`. -/
theorem sum_shearLeftSet {M : Type*} [AddCommMonoid M]
    (E : Finset (F × F)) (f : F × F → M) :
    ∑ a ∈ shearLeftSet E, f a = ∑ x ∈ E, f (shearLeft x) :=
  Finset.sum_image (fun _ _ _ _ h ↦ shearLeft_injective h)

/-- Summation over `shearRightSet E` reindexed along `shearRight`. -/
theorem sum_shearRightSet {M : Type*} [AddCommMonoid M]
    (E : Finset (F × F)) (f : F × F → M) :
    ∑ b ∈ shearRightSet E, f b = ∑ y ∈ E, f (shearRight y) :=
  Finset.sum_image (fun _ _ _ _ h ↦ shearRight_injective h)

/-- Each vertical fiber of `shearLeftSet E` is the upward translate `E_u + u ^ 2`. -/
theorem verticalFiber_shearLeftSet (E : Finset (F × F)) (u : F) :
    verticalFiber (shearLeftSet E) u = (verticalFiber E u).image (· + u ^ 2) := by
  ext v
  simp only [mem_verticalFiber_iff, mem_shearLeftSet_iff, shearRight_mk, Finset.mem_image]
  exact ⟨fun h ↦ ⟨v - u ^ 2, h, sub_add_cancel v (u ^ 2)⟩,
    fun ⟨y, hy, h⟩ ↦ h ▸ (add_sub_cancel_right y (u ^ 2)).symm ▸ hy⟩

/-- Each vertical fiber of `shearRightSet E` is the downward translate `E_u - u ^ 2`. -/
theorem verticalFiber_shearRightSet (E : Finset (F × F)) (u : F) :
    verticalFiber (shearRightSet E) u = (verticalFiber E u).image (fun y ↦ y - u ^ 2) := by
  ext v
  simp only [mem_verticalFiber_iff, mem_shearRightSet_iff, shearLeft_mk, Finset.mem_image]
  exact ⟨fun h ↦ ⟨v + u ^ 2, h, add_sub_cancel_right v (u ^ 2)⟩,
    fun ⟨y, hy, h⟩ ↦ h ▸ (sub_add_cancel y (u ^ 2)).symm ▸ hy⟩

@[simp]
theorem card_verticalFiber_shearLeftSet (E : Finset (F × F)) (u : F) :
    (verticalFiber (shearLeftSet E) u).card = (verticalFiber E u).card := by
  rw [verticalFiber_shearLeftSet]
  exact Finset.card_image_of_injective _ (add_left_injective (u ^ 2))

@[simp]
theorem card_verticalFiber_shearRightSet (E : Finset (F × F)) (u : F) :
    (verticalFiber (shearRightSet E) u).card = (verticalFiber E u).card := by
  rw [verticalFiber_shearRightSet]
  exact Finset.card_image_of_injective _ (sub_left_injective (b := u ^ 2))

/-- `shearLeftSet` preserves the size of every vertical line intersection `|A ∩ ({u} × F)|`. -/
theorem card_shearLeftSet_inter_vertical_eq [Fintype F] (E : Finset (F × F)) (u : F) :
    (shearLeftSet E ∩ ({u} ×ˢ Finset.univ)).card = (E ∩ ({u} ×ˢ Finset.univ)).card := by
  rw [← card_verticalFiber_eq_card_inter, ← card_verticalFiber_eq_card_inter,
    card_verticalFiber_shearLeftSet]

/-- `shearRightSet` preserves the size of every vertical line intersection `|B ∩ ({u} × F)|`. -/
theorem card_shearRightSet_inter_vertical_eq [Fintype F] (E : Finset (F × F)) (u : F) :
    (shearRightSet E ∩ ({u} ×ˢ Finset.univ)).card = (E ∩ ({u} ×ˢ Finset.univ)).card := by
  rw [← card_verticalFiber_eq_card_inter, ← card_verticalFiber_eq_card_inter,
    card_verticalFiber_shearRightSet]

/-- `shearLeftSet` preserves the maximum vertical slice size `K_E`. -/
@[simp]
theorem maxVerticalSlice_shearLeftSet [Fintype F] (E : Finset (F × F)) :
    maxVerticalSlice (shearLeftSet E) = maxVerticalSlice E := by
  simp [maxVerticalSlice_def]

/-- `shearRightSet` preserves the maximum vertical slice size `K_E`. -/
@[simp]
theorem maxVerticalSlice_shearRightSet [Fintype F] (E : Finset (F × F)) :
    maxVerticalSlice (shearRightSet E) = maxVerticalSlice E := by
  simp [maxVerticalSlice_def]

end DecidableShears

end RingShears

section CommRingShears

variable {F : Type*} [CommRing F]

/-- Linearizing algebraic identity `(x₂ - y₂) + (x₁ - y₁)^2 = a₂ - b₂ - 2 a₁ b₁` under the
upward and downward parabolic shears `a = shearLeft x`, `b = shearRight y`. -/
theorem parabolicDist_eq_shear (x y : F × F) :
    parabolicDist x y =
      (shearLeft x).2 - (shearRight y).2 - 2 * (shearLeft x).1 * (shearRight y).1 := by
  simp only [parabolicDist_def, shearLeft_fst, shearLeft_snd, shearRight_fst, shearRight_snd]
  ring

/-- Bipartite parabolic distance multiplicity rewritten in sheared coordinates:
`ν_{E, B}(t) = |{ (a, b) ∈ shearLeftSet E × shearRightSet B : a₂ - b₂ - 2 a₁ b₁ = t }|`. -/
theorem bipartiteParabolicDistCount_eq_shear [DecidableEq F]
    (E B : Finset (F × F)) (t : F) :
    bipartiteParabolicDistCount E B t =
      ((shearLeftSet E ×ˢ shearRightSet B).filter
        (fun p ↦ p.1.2 - p.2.2 - 2 * p.1.1 * p.2.1 = t)).card := by
  rw [bipartiteParabolicDistCount_def]
  refine Finset.card_equiv ((shearEquiv F).prodCongr (shearEquiv F).symm) (fun ⟨x, y⟩ ↦ ?_)
  simp [parabolicDist_eq_shear]

/-- Parabolic distance multiplicity rewritten in sheared coordinates:
`ν(t) = |{ (a, b) ∈ shearLeftSet E × shearRightSet E : a₂ - b₂ - 2 a₁ b₁ = t }|`. -/
theorem parabolicDistCount_eq_shear [DecidableEq F] (E : Finset (F × F)) (t : F) :
    parabolicDistCount E t =
      ((shearLeftSet E ×ˢ shearRightSet E).filter
        (fun p ↦ p.1.2 - p.2.2 - 2 * p.1.1 * p.2.1 = t)).card :=
  bipartiteParabolicDistCount_eq_shear E E t

end CommRingShears

end Shears

/-! ### 4. Additive character orthogonality, Plancherel identity, and additive energy bounds -/

section Preliminaries

section FourierPreliminaries

/-- Orthogonality of a nontrivial additive character on a finite field:
`∑_{t ∈ F} χ(α * t) = |F|` if `α = 0`, and `0` otherwise. -/
theorem sum_addChar_mul_eq_ite {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (α : F) [Decidable (α = 0)] :
    ∑ t : F, χ (α * t) = if α = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hα
  · simp [hα]
  · obtain ⟨x, hx⟩ := AddChar.ne_zero_iff.mp hχ
    have hshift : χ.mulShift α ≠ 0 := by
      refine AddChar.ne_zero_iff.mpr ⟨α⁻¹ * x, ?_⟩
      simpa [AddChar.mulShift_apply, mul_inv_cancel_left₀ hα] using hx
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hshift

/-- Every finite field admits a nontrivial complex-valued additive character. -/
theorem exists_ne_zero_addChar (F : Type*) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ ≠ 0 := by
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  exact ⟨χ, AddChar.ne_zero_iff.mpr ⟨1, hχ⟩⟩

/-- Unnormalized one-dimensional discrete Fourier transform
`ĥ(ξ) = ∑_{y ∈ F} h(y) χ(ξ * y)`. -/
noncomputable def unnormFourier {F : Type*} [Mul F] [AddCommGroup F] [Fintype F]
    (χ : AddChar F ℂ) (h : F → ℂ) (ξ : F) : ℂ :=
  ∑ y : F, h y * χ (ξ * y)

theorem unnormFourier_def {F : Type*} [Mul F] [AddCommGroup F] [Fintype F]
    (χ : AddChar F ℂ) (h : F → ℂ) (ξ : F) :
    unnormFourier χ h ξ = ∑ y : F, h y * χ (ξ * y) := by rfl

theorem unnormFourier_apply {F : Type*} [Mul F] [AddCommGroup F] [Fintype F]
    (χ : AddChar F ℂ) (h : F → ℂ) (ξ : F) :
    unnormFourier χ h ξ = ∑ y : F, h y * χ (ξ * y) := by rfl

/-- Plancherel identity for the unnormalized Fourier transform over a finite field:
`∑_{ξ ∈ F} ‖ĥ(ξ)‖ ^ 2 = |F| * ∑_{y ∈ F} ‖h(y)‖ ^ 2`. -/
theorem sum_norm_unnormFourier_sq {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (h : F → ℂ) :
    ∑ ξ : F, ‖unnormFourier χ h ξ‖ ^ 2 = (Fintype.card F : ℝ) * ∑ y : F, ‖h y‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  have hconj_char : ∀ x : F, star (χ x) = χ (-x) := fun x ↦ by
    rw [Complex.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [hnorm_sq, unnormFourier_def, star_sum, star_mul', hconj_char, Finset.sum_mul_sum]
  calc ∑ ξ : F, ∑ y : F, ∑ y' : F, h y * χ (ξ * y) * (star (h y') * χ (-(ξ * y')))
      = ∑ ξ : F, ∑ y : F, ∑ y' : F,
          h y * star (h y') * (χ (ξ * y) * χ (-(ξ * y'))) :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦
          Finset.sum_congr rfl (fun _ _ ↦ by ring)))
    _ = ∑ y : F, ∑ y' : F, ∑ ξ : F,
          h y * star (h y') * χ ((y - y') * ξ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ ↦ ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y' _ ↦ Finset.sum_congr rfl (fun ξ _ ↦ ?_))
        rw [← AddChar.map_add_eq_mul, show ξ * y + -(ξ * y') = (y - y') * ξ by ring]
    _ = ∑ y : F, ∑ y' : F,
          h y * star (h y') *
            (if y - y' = 0 then (Fintype.card F : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ ?_))
        rw [← Finset.mul_sum, sum_addChar_mul_eq_ite hχ (y - y')]
    _ = (Fintype.card F : ℂ) * ∑ y : F, h y * star (h y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ ↦ ?_)
        simp [sub_eq_zero, mul_comm]

end FourierPreliminaries

section AdditiveEnergyBounds

private lemma mul_rpow_half_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by norm_num)]
  · calc x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hpos _ _).symm
      _ = x ^ ((3 : ℝ) / 2) := by norm_num

/-- Trivial upper bound `E_+(P, Q) ≤ |P| * |Q| * min(|P|, |Q|)` on the additive energy of finite
subsets of an additive group. -/
theorem addEnergy_le_card_mul_min {G : Type*} [AddGroup G] [DecidableEq G] (P Q : Finset G) :
    Finset.addEnergy P Q ≤ P.card * Q.card * min P.card Q.card := by
  have hleft : Finset.addEnergy P Q ≤ P.card * Q.card * P.card := by
    rw [Finset.addEnergy_eq_card_filter, ← Finset.card_product, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x ↦ ((x.1.1, x.1.2), x.2.1)) ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, _⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp h2).1⟩)
    · intro x hx y hy hproj
      have hx_eq : x.1.1 + x.1.2 = x.2.1 + x.2.2 := (Finset.mem_filter.mp hx).2
      have hy_eq : y.1.1 + y.1.2 = y.2.1 + y.2.2 := (Finset.mem_filter.mp hy).2
      have h11 : x.1.1 = y.1.1 := congrArg (fun z ↦ z.1.1) hproj
      have h12 : x.1.2 = y.1.2 := congrArg (fun z ↦ z.1.2) hproj
      have h21 : x.2.1 = y.2.1 := congrArg (fun z : (G × G) × G ↦ z.2) hproj
      have h22 : x.2.2 = y.2.2 := add_left_cancel (by
        calc x.2.1 + x.2.2 = x.1.1 + x.1.2 := hx_eq.symm
          _ = y.1.1 + y.1.2 := by rw [h11, h12]
          _ = x.2.1 + y.2.2 := by rw [hy_eq, h21])
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  have hright : Finset.addEnergy P Q ≤ P.card * Q.card * Q.card := by
    rw [Finset.addEnergy_eq_card_filter, ← Finset.card_product, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x ↦ ((x.1.1, x.1.2), x.2.2)) ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, _⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp h2).2⟩)
    · intro x hx y hy hproj
      have hx_eq : x.1.1 + x.1.2 = x.2.1 + x.2.2 := (Finset.mem_filter.mp hx).2
      have hy_eq : y.1.1 + y.1.2 = y.2.1 + y.2.2 := (Finset.mem_filter.mp hy).2
      have h11 : x.1.1 = y.1.1 := congrArg (fun z ↦ z.1.1) hproj
      have h12 : x.1.2 = y.1.2 := congrArg (fun z ↦ z.1.2) hproj
      have h22 : x.2.2 = y.2.2 := congrArg (fun z : (G × G) × G ↦ z.2) hproj
      have h21 : x.2.1 = y.2.1 := add_right_cancel (by
        calc x.2.1 + x.2.2 = x.1.1 + x.1.2 := hx_eq.symm
          _ = y.1.1 + y.1.2 := by rw [h11, h12]
          _ = y.2.1 + x.2.2 := by rw [hy_eq, h22])
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  rcases le_total P.card Q.card with hPQ | hQP
  · simpa [min_eq_left hPQ] using hleft
  · simpa [min_eq_right hQP] using hright

/-- Real-exponent upper bound `E_+(P, Q) ≤ |P| ^ (3 / 2) * |Q| ^ (3 / 2)` on additive energy. -/
theorem addEnergy_le_rpow_three_halves {G : Type*} [AddGroup G] [DecidableEq G]
    (P Q : Finset G) :
    (Finset.addEnergy P Q : ℝ) ≤
      (P.card : ℝ) ^ ((3 : ℝ) / 2) * (Q.card : ℝ) ^ ((3 : ℝ) / 2) := by
  let u : ℝ := P.card
  let v : ℝ := Q.card
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hmin_sq : (min u v) ^ 2 ≤ u * v := by
    rw [sq]
    exact mul_le_mul (min_le_left u v) (min_le_right u v) (le_min hu hv) hu
  have hmin : min u v ≤ u ^ ((1 : ℝ) / 2) * v ^ ((1 : ℝ) / 2) := by
    calc min u v = Real.sqrt ((min u v) ^ 2) := (Real.sqrt_sq (le_min hu hv)).symm
      _ ≤ Real.sqrt (u * v) := Real.sqrt_le_sqrt hmin_sq
      _ = u ^ ((1 : ℝ) / 2) * v ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_mul hu, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hnat : (Finset.addEnergy P Q : ℝ) ≤ u * v * min u v := by
    simpa [u, v, Nat.cast_min] using
      (Nat.cast_le (α := ℝ)).mpr (addEnergy_le_card_mul_min P Q)
  calc (Finset.addEnergy P Q : ℝ)
      ≤ u * v * (u ^ ((1 : ℝ) / 2) * v ^ ((1 : ℝ) / 2)) :=
        hnat.trans (mul_le_mul_of_nonneg_left hmin (mul_nonneg hu hv))
    _ = (u * u ^ ((1 : ℝ) / 2)) * (v * v ^ ((1 : ℝ) / 2)) := by ring
    _ = u ^ ((3 : ℝ) / 2) * v ^ ((3 : ℝ) / 2) := by
        rw [mul_rpow_half_eq_rpow_three_halves hu, mul_rpow_half_eq_rpow_three_halves hv]

/-- Independent translation invariance `E_+(P + a, Q + b) = E_+(P, Q)` in an abelian group. -/
theorem addEnergy_image_add_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P Q : Finset G) (a b : G) :
    Finset.addEnergy (P.image (· + a)) (Q.image (· + b)) = Finset.addEnergy P Q := by
  rw [Finset.addEnergy_eq_card_filter, Finset.addEnergy_eq_card_filter]
  symm
  refine Finset.card_equiv
    (((Equiv.addRight a).prodCongr (Equiv.addRight b)).prodCongr
      ((Equiv.addRight a).prodCongr (Equiv.addRight b))) (fun ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩⟩ ↦ ?_)
  have hadd : (p₁ + a) + (q₁ + b) = (p₂ + a) + (q₂ + b) ↔ p₁ + q₁ = p₂ + q₂ := by
    rw [add_add_add_comm p₁ a q₁ b, add_add_add_comm p₂ a q₂ b, add_right_cancel_iff]
  simp only [Finset.mem_filter, Finset.mem_product, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_addRight, Finset.mem_image, add_left_inj, exists_eq_right, hadd]

/-- Independent subtraction invariance `E_+(P - a, Q - b) = E_+(P, Q)` in an abelian group. -/
theorem addEnergy_image_sub_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P Q : Finset G) (a b : G) :
    Finset.addEnergy (P.image (· - a)) (Q.image (· - b)) = Finset.addEnergy P Q := by
  simpa only [sub_eq_add_neg] using addEnergy_image_add_right P Q (-a) (-b)

/-- Upward parabolic shearing preserves pairwise vertical fiber additive energies:
`E_+(A_u, A_{u'}) = E_+(E_u, E_{u'})`. -/
theorem addEnergy_verticalFiber_shearLeftSet {F : Type*} [Ring F] [DecidableEq F]
    (E : Finset (F × F)) (u u' : F) :
    Finset.addEnergy (verticalFiber (shearLeftSet E) u) (verticalFiber (shearLeftSet E) u') =
      Finset.addEnergy (verticalFiber E u) (verticalFiber E u') := by
  rw [verticalFiber_shearLeftSet, verticalFiber_shearLeftSet, addEnergy_image_add_right]

/-- Downward parabolic shearing preserves pairwise vertical fiber additive energies:
`E_+(B_u, B_{u'}) = E_+(E_u, E_{u'})`. -/
theorem addEnergy_verticalFiber_shearRightSet {F : Type*} [Ring F] [DecidableEq F]
    (E : Finset (F × F)) (u u' : F) :
    Finset.addEnergy (verticalFiber (shearRightSet E) u) (verticalFiber (shearRightSet E) u') =
      Finset.addEnergy (verticalFiber E u) (verticalFiber E u') := by
  rw [verticalFiber_shearRightSet, verticalFiber_shearRightSet, addEnergy_image_sub_right]

@[simp]
theorem fiberAlignmentEnergy_shearLeftSet {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    (E : Finset (F × F)) :
    fiberAlignmentEnergy (shearLeftSet E) = fiberAlignmentEnergy E := by
  simp_rw [fiberAlignmentEnergy_def, addEnergy_verticalFiber_shearLeftSet]

@[simp]
theorem fiberAlignmentEnergy_shearRightSet {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    (E : Finset (F × F)) :
    fiberAlignmentEnergy (shearRightSet E) = fiberAlignmentEnergy E := by
  simp_rw [fiberAlignmentEnergy_def, addEnergy_verticalFiber_shearRightSet]

/-- Fiber alignment energy bound `\mathcal{E}_{\mathrm{fib}}(E) ≤ K_E * |E| ^ 2`. -/
theorem fiberAlignmentEnergy_le_maxVerticalSlice_mul_sq
    {F : Type*} [AddGroup F] [Fintype F] [DecidableEq F] (E : Finset (F × F)) :
    fiberAlignmentEnergy E ≤ maxVerticalSlice E * E.card ^ 2 := by
  rw [fiberAlignmentEnergy_def]
  calc ∑ u : F, ∑ u' : F, Finset.addEnergy (verticalFiber E u) (verticalFiber E u')
      ≤ ∑ u : F, ∑ u' : F,
          maxVerticalSlice E * ((verticalFiber E u).card * (verticalFiber E u').card) := by
        refine Finset.sum_le_sum (fun u _ ↦ Finset.sum_le_sum (fun u' _ ↦ ?_))
        have hmin :
            min (verticalFiber E u).card (verticalFiber E u').card ≤ maxVerticalSlice E :=
          (min_le_left _ _).trans (card_verticalFiber_le_maxVerticalSlice E u)
        calc Finset.addEnergy (verticalFiber E u) (verticalFiber E u')
            ≤ (verticalFiber E u).card * (verticalFiber E u').card *
                min (verticalFiber E u).card (verticalFiber E u').card :=
              addEnergy_le_card_mul_min _ _
          _ ≤ (verticalFiber E u).card * (verticalFiber E u').card * maxVerticalSlice E :=
              Nat.mul_le_mul_left _ hmin
          _ = maxVerticalSlice E * ((verticalFiber E u).card * (verticalFiber E u').card) := by
              ring
    _ = maxVerticalSlice E * ∑ u : F, ∑ u' : F,
          (verticalFiber E u).card * (verticalFiber E u').card := by
        simp_rw [← Finset.mul_sum]
    _ = maxVerticalSlice E * (∑ u : F, (verticalFiber E u).card) ^ 2 := by
        rw [← Finset.sum_mul_sum, sq]
    _ = maxVerticalSlice E * E.card ^ 2 := by rw [sum_card_verticalFiber]

end AdditiveEnergyBounds

end Preliminaries

/-! ### 5. Point–line incidences and the `3 / 2` full-distance threshold -/

section ExponentThreeHalves

/-- Factored-exponent form of Vinh's point–line incidence theorem over a finite field `F`:
`|I(P, L) - |P| * |L| / |F|| ≤ |F| ^ (1 / 2) * |P| ^ (1 / 2) * |L| ^ (1 / 2)`. -/
theorem abs_pointLineIncidences_sub_le_vinh_rpow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Finset (F × F)) (L : Finset (FiniteFieldIncidence.AffineLine F)) :
    |(FiniteFieldIncidence.pointLineIncidences P L : ℝ) -
        (P.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)| ≤
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) *
        (P.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) ^ ((1 : ℝ) / 2) := by
  refine (FiniteFieldIncidence.abs_pointLineIncidences_sub_le_vinh P L).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- The non-vertical affine line `ℓ_{y, t} : v = (2 y₁) u + (y₂ - y₁ ^ 2 + t)` encoding the
parabolic distance equation `‖x - y‖_P = t` after applying `shearLeft` to `x`. -/
def incidenceLine {F : Type*} [Ring F] (y : F × F) (t : F) :
    FiniteFieldIncidence.AffineLine F :=
  FiniteFieldIncidence.AffineLine.nonVertical (2 * y.1) (y.2 - y.1 ^ 2 + t)

theorem incidenceLine_def {F : Type*} [Ring F] (y : F × F) (t : F) :
    incidenceLine y t =
      FiniteFieldIncidence.AffineLine.nonVertical (2 * y.1) (y.2 - y.1 ^ 2 + t) := by rfl

@[simp]
theorem mem_incidenceLine_iff {F : Type*} [Ring F] {p y : F × F} {t : F} :
    FiniteFieldIncidence.AffineLine.mem p (incidenceLine y t) ↔
      p.2 = 2 * y.1 * p.1 + (y.2 - y.1 ^ 2 + t) := by rfl

/-- Over a commutative ring, `shearLeft x` lies on `incidenceLine y t` if and only if
`parabolicDist x y = t`. -/
theorem mem_incidenceLine_shearLeft_iff {F : Type*} [CommRing F] (x y : F × F) (t : F) :
    FiniteFieldIncidence.AffineLine.mem (shearLeft x) (incidenceLine y t) ↔
      parabolicDist x y = t := by
  simp only [mem_incidenceLine_iff, shearLeft_fst, shearLeft_snd, parabolicDist_def]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- The family of incidence lines `L_t = { ℓ_{y, t} : y ∈ E }` associated to `E` and `t`. -/
def incidenceLineSet {F : Type*} [Ring F] [DecidableEq F]
    (E : Finset (F × F)) (t : F) : Finset (FiniteFieldIncidence.AffineLine F) :=
  E.image (fun y ↦ incidenceLine y t)

theorem incidenceLineSet_def {F : Type*} [Ring F] [DecidableEq F]
    (E : Finset (F × F)) (t : F) :
    incidenceLineSet E t = E.image (fun y ↦ incidenceLine y t) := by rfl

@[simp]
theorem mem_incidenceLineSet_iff {F : Type*} [Ring F] [DecidableEq F]
    {E : Finset (F × F)} {t : F} {ℓ : FiniteFieldIncidence.AffineLine F} :
    ℓ ∈ incidenceLineSet E t ↔ ∃ y ∈ E, incidenceLine y t = ℓ :=
  Finset.mem_image

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [DivisionRing F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hchar h2'
  · rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by decide)

/-- Over a field of characteristic `≠ 2`, the map `y ↦ incidenceLine y t` is injective. -/
theorem incidenceLine_injective {F : Type*} [Field F] (hchar : ringChar F ≠ 2) (t : F) :
    Function.Injective (fun y : F × F ↦ incidenceLine y t) := by
  intro y₁ y₂ h
  rcases FiniteFieldIncidence.AffineLine.nonVertical.inj h with ⟨h1, h2⟩
  have hy1 : y₁.1 = y₂.1 := mul_left_cancel₀ (two_ne_zero_of_ringChar_ne_two hchar) h1
  have hy2 : y₁.2 = y₂.2 := by
    rw [hy1] at h2
    linear_combination h2
  exact Prod.ext hy1 hy2

/-- Over a field of characteristic `≠ 2`, `|L_t| = |E|`. -/
theorem card_incidenceLineSet {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E : Finset (F × F)) (t : F) :
    (incidenceLineSet E t).card = E.card :=
  Finset.card_image_of_injective E (incidenceLine_injective hchar t)

/-- Incidence representation `ν(t) = I(shearLeftSet E, incidenceLineSet E t)` over any finite
field of characteristic `≠ 2`. -/
theorem parabolicDistCount_eq_pointLineIncidences
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E : Finset (F × F)) (t : F) :
    parabolicDistCount E t =
      FiniteFieldIncidence.pointLineIncidences (shearLeftSet E) (incidenceLineSet E t) := by
  rw [parabolicDistCount_eq_card_filter,
    FiniteFieldIncidence.pointLineIncidences_eq_card_filter]
  let f : (F × F) × (F × F) ↪ (F × F) × FiniteFieldIncidence.AffineLine F :=
    { toFun := fun p ↦ (shearLeft p.1, incidenceLine p.2 t)
      inj' := fun p q h ↦ Prod.ext
        (shearLeft_injective (congrArg Prod.fst h))
        (incidenceLine_injective hchar t (congrArg Prod.snd h)) }
  rw [← Finset.card_map f]
  congr 1
  ext ⟨p, ℓ⟩
  rw [Finset.mem_map, Finset.mem_filter, Finset.mem_product, mem_shearLeftSet_iff_exists,
    mem_incidenceLineSet_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, heq⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hdist⟩
    rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (mem_incidenceLine_shearLeft_iff x y t).mpr hdist⟩
  · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hmem⟩
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, (mem_incidenceLine_shearLeft_iff x y t).mp hmem⟩, rfl⟩

/-- Lower bound `ν(t) ≥ |E| ^ 2 / |F| - |F| ^ (1 / 2) * |E|` on every parabolic distance
multiplicity over a finite field of characteristic `≠ 2`. -/
theorem parabolicDistCount_ge_of_vinh
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (E : Finset (F × F)) (t : F) :
    (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) -
        (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) * (E.card : ℝ) ≤
      (parabolicDistCount E t : ℝ) := by
  have hvinh :=
    (abs_le.mp (abs_pointLineIncidences_sub_le_vinh_rpow
      (shearLeftSet E) (incidenceLineSet E t))).1
  rw [← parabolicDistCount_eq_pointLineIncidences hchar E t, card_shearLeftSet,
    card_incidenceLineSet hchar E t] at hvinh
  have hsq_half :
      (E.card : ℝ) ^ ((1 : ℝ) / 2) * (E.card : ℝ) ^ ((1 : ℝ) / 2) = (E.card : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hprod :
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) *
          (E.card : ℝ) ^ ((1 : ℝ) / 2) * (E.card : ℝ) ^ ((1 : ℝ) / 2) =
        (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) * (E.card : ℝ) := by
    rw [mul_assoc, hsq_half]
  rw [hprod, ← sq] at hvinh
  linarith

/-- Sharp full-distance threshold: over any finite field `F` with `ringChar F ≠ 2`, every subset
`E ⊆ F × F` with `|E| > |F| ^ (3 / 2)` determines all parabolic distances (`Δ_P(E) = F`). -/
theorem parabolicDistSet_eq_univ_of_rpow_three_halves_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)}
    (hE : (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) < (E.card : ℝ)) :
    parabolicDistSet E = Finset.univ := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : 0 < (E.card : ℝ) := lt_of_le_of_lt (Real.rpow_nonneg hq.le _) hE
  refine Finset.eq_univ_iff_forall.mpr (fun t ↦ ?_)
  rw [← parabolicDistCount_pos_iff, ← Nat.cast_pos (α := ℝ)]
  have hlow := parabolicDistCount_ge_of_vinh hchar E t
  have hstrict : q ^ ((1 : ℝ) / 2) * (E.card : ℝ) < (E.card : ℝ) ^ 2 / q := by
    rw [lt_div_iff₀ hq]
    calc q ^ ((1 : ℝ) / 2) * (E.card : ℝ) * q
        = (q * q ^ ((1 : ℝ) / 2)) * (E.card : ℝ) := by ring
      _ = q ^ ((3 : ℝ) / 2) * (E.card : ℝ) := by
          rw [mul_rpow_half_eq_rpow_three_halves hq.le]
      _ < (E.card : ℝ) * (E.card : ℝ) := mul_lt_mul_of_pos_right hE hE_pos
      _ = (E.card : ℝ) ^ 2 := (sq _).symm
  linarith

/-- Constant-multiple full-distance threshold: for any `C > 1` and any finite field `F` with
`ringChar F ≠ 2`, if `|E| ≥ C * |F| ^ (3 / 2)` then `Δ_P(E) = F`. -/
theorem parabolicDistSet_eq_univ_of_one_lt_const
    {C : ℝ} (hC : 1 < C) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {E : Finset (F × F)}
    (hE : C * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) ≤ (E.card : ℝ)) :
    parabolicDistSet E = Finset.univ := by
  have hq_rpow : 0 < (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  refine parabolicDistSet_eq_univ_of_rpow_three_halves_lt hchar ?_
  calc (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2)
      = 1 * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) := (one_mul _).symm
    _ < C * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) := mul_lt_mul_of_pos_right hC hq_rpow
    _ ≤ (E.card : ℝ) := hE

/-- Uniform-constant asymptotic form of the `3 / 2` full-distance theorem: there exists an
absolute constant `C > 0` such that `|E| ≥ C * |F| ^ (3 / 2)` implies `Δ_P(E) = F` over every
finite field `F` of characteristic `≠ 2`. -/
theorem exists_const_parabolicDistSet_eq_univ.{u} :
    ∃ C > (0 : ℝ), ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ E : Finset (F × F),
        C * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) ≤ (E.card : ℝ) →
          parabolicDistSet E = Finset.univ :=
  ⟨2, by norm_num, fun _ _ _ _ hchar _ hE ↦
    parabolicDistSet_eq_univ_of_one_lt_const (by norm_num) hchar hE⟩

/-! ### 6. Prime-field witness and characteristic-`2` sharpness counterexample -/

/-- Explicit `6`-element proper subset `E = ZMod 3 × {0, 1} ⊊ ZMod 3 × ZMod 3` witnessing all
hypotheses of `parabolicDistSet_eq_univ_of_rpow_three_halves_lt` (`3 ^ (3 / 2) < 6` and
`Δ_P(E) = ZMod 3`). -/
theorem witness_zmod3_startingpoint :
    let E : Finset (ZMod 3 × ZMod 3) := Finset.univ ×ˢ ({0, 1} : Finset (ZMod 3))
    ringChar (ZMod 3) ≠ 2 ∧
      E.card = 6 ∧
      E ≠ Finset.univ ∧
      (Fintype.card (ZMod 3) : ℝ) ^ ((3 : ℝ) / 2) < (E.card : ℝ) ∧
      parabolicDistSet E = Finset.univ := by
  intro E
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : E.card = 6 := by decide
  have hne : E ≠ Finset.univ := fun h ↦ by
    have hmem : ((0 : ZMod 3), (2 : ZMod 3)) ∈ E := h ▸ Finset.mem_univ _
    revert hmem; decide
  have hrpow : (Fintype.card (ZMod 3) : ℝ) ^ ((3 : ℝ) / 2) < (E.card : ℝ) := by
    rw [ZMod.card, hcard]
    have hsq : (((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 : ℝ) < ((6 : ℝ) ^ 2 : ℝ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact ⟨hchar, hcard, hne, hrpow,
    parabolicDistSet_eq_univ_of_rpow_three_halves_lt hchar hrpow⟩

/-- Characteristic-`2` counterexample on `GaloisField 2 3` (`|F| = 8`): for every `Fintype` and
`DecidableEq` structure on `GaloisField 2 3`, there exists a `32`-element subset
`E ⊆ GaloisField 2 3 × GaloisField 2 3` satisfying `|E| = 32 > 8 ^ (3 / 2)` whose parabolic
distance set is contained in a `4`-element `(ZMod 2)`-hyperplane and hence `Δ_P(E) ≠ Finset.univ`,
demonstrating that `ringChar F ≠ 2` cannot be omitted. -/
theorem exists_char_two_counterexample_galoisField :
    ringChar (GaloisField 2 3) = 2 ∧
      Nat.card (GaloisField 2 3) = 8 ∧
      ∀ (_ : Fintype (GaloisField 2 3)) (_ : DecidableEq (GaloisField 2 3)),
        ∃ E : Finset (GaloisField 2 3 × GaloisField 2 3),
          E.card = 32 ∧
          (Fintype.card (GaloisField 2 3) : ℝ) ^ ((3 : ℝ) / 2) < (E.card : ℝ) ∧
          parabolicDistSet E ≠ Finset.univ := by
  let K := GaloisField 2 3
  have hchar : ringChar K = 2 := ringChar.eq K 2
  have hnatCard : Nat.card K = 8 := by
    rw [GaloisField.card 2 3 (by decide)]
    norm_num
  refine ⟨hchar, hnatCard, fun _ _ ↦ ?_⟩
  have hcardK : Fintype.card K = 8 := by
    rw [← Nat.card_eq_fintype_card, hnatCard]
  let b : Module.Basis (Fin 3) (ZMod 2) K :=
    Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 (by decide))
  let V : Finset K := Finset.univ.filter (fun z : K ↦ b.repr z 2 = 0)
  have hcardV : V.card = 4 := by
    have heq :
        V.card = (Finset.univ.filter (fun f : Fin 3 → ZMod 2 ↦ f 2 = 0)).card := by
      refine Finset.card_equiv (b.repr.toEquiv.trans (Finsupp.equivFunOnFinite)) (fun z ↦ ?_)
      simp [V]
    rw [heq]
    decide
  let E : Finset (K × K) := shearRightSet (Finset.univ ×ˢ V)
  have hcardE : E.card = 32 := by
    rw [card_shearRightSet, Finset.card_product, Finset.card_univ, hcardK, hcardV]
  have hrpow : (Fintype.card K : ℝ) ^ ((3 : ℝ) / 2) < (E.card : ℝ) := by
    rw [hcardK, hcardE]
    have hsq : (((8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 : ℝ) < ((32 : ℝ) ^ 2 : ℝ) := by
      rw [← Real.rpow_natCast ((8 : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hnot_univ : parabolicDistSet E ≠ Finset.univ := by
    intro huniv
    have hmem : b 2 ∈ parabolicDistSet E := huniv ▸ Finset.mem_univ (b 2)
    rcases mem_parabolicDistSet_iff.mp hmem with ⟨x, hx, y, hy, hdist⟩
    have hxV : x.2 + x.1 ^ 2 ∈ V := by
      have hx' := mem_shearRightSet_iff.mp hx
      exact (Finset.mem_product.mp hx').2
    have hyV : y.2 + y.1 ^ 2 ∈ V := by
      have hy' := mem_shearRightSet_iff.mp hy
      exact (Finset.mem_product.mp hy').2
    have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hlin : parabolicDist x y = (x.2 + x.1 ^ 2) + (y.2 + y.1 ^ 2) := by
      apply sub_eq_zero.mp
      calc parabolicDist x y - ((x.2 + x.1 ^ 2) + (y.2 + y.1 ^ 2))
          = (2 : K) * (-y.2 - x.1 * y.1) := by rw [parabolicDist_def]; ring
        _ = 0 := by rw [htwo, zero_mul]
    have hcoord0 : b.repr (b 2) 2 = 0 := by
      rw [← hdist, hlin, map_add, Finsupp.add_apply,
        (Finset.mem_filter.mp hxV).2, (Finset.mem_filter.mp hyV).2, add_zero]
    have hcoord1 : b.repr (b 2) 2 = 1 := by simp
    exact zero_ne_one (hcoord0.symm.trans hcoord1)
  exact ⟨E, hcardE, hrpow, hnot_univ⟩

/-- Closed refutation confirming that `parabolicDistSet_eq_univ_of_rpow_three_halves_lt` fails
without the odd-characteristic hypothesis `ringChar F ≠ 2`. -/
theorem not_forall_field_parabolicDistSet_eq_univ :
    ¬ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (E : Finset (F × F)),
      (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2) < (E.card : ℝ) →
        parabolicDistSet E = Finset.univ := by
  classical
  intro hall
  let instFintype : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  rcases exists_char_two_counterexample_galoisField.2.2 instFintype inferInstance with
    ⟨E, _, hrpow, hne⟩
  exact hne (hall (GaloisField 2 3) E hrpow)

end ExponentThreeHalves

end Papers.arxiv_2603_21292
