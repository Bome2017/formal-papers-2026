module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.FullSpaceKernel

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Full-Space Lattice Setup, Plasticity Space, Stress Operator, and Energy Change

This module defines the square and triangular lattices, the full-space plasticity space
`FullSpacePlasticity := Lp (EuclideanSpace ℝ (Fin 2)) 2 volume`, localized ball increments,
the canonical stress operator, the energy-change functional `\Fcal_p`, and the permissible cascade
sets `\Bcal_k(p)` and `\Acal_k(p)` from Section 4 (`\label{sec:formation_thickening}`) of
Olbermann and Schönberger, *Formation of shear bands through discrete localized plastic increments*
(`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.squareLattice`, `ShearBand.FullSpace.triLattice`: the square lattice
  `(2ℤ)²` and triangular lattice `{(2m + n, √3 n) | m, n ∈ ℤ}`, with minimum spacing `2 * δ`
  after scaling by `δ > 0` and pairwise disjoint `δ`-balls.
- `ShearBand.FullSpace.FullSpacePlasticity`, `ShearBand.FullSpace.ballIncR2`,
  `ShearBand.FullSpace.fullSpaceIncrements`: the `L²` plasticity space and admissible localized
  increments.
- `ShearBand.FullSpace.latticeCellAvg`, `ShearBand.FullSpace.fullSpaceStress`,
  `ShearBand.FullSpace.fullSpaceStress_sum`, `ShearBand.FullSpace.fullSpaceStress_band_eq`,
  `ShearBand.FullSpace.fullSpaceStress_band_translate_scale`: canonical stress operator and its
  explicit Eshelby superposition and scaling/translation laws.
- `ShearBand.FullSpace.fullSpaceEnergyChange`, `ShearBand.FullSpace.fullSpaceArgmin`,
  `ShearBand.FullSpace.mem_argmin_fullSpaceEnergyChange_iff`,
  `ShearBand.FullSpace.zero_mem_argmin_fullSpaceEnergyChange_iff`: energy-change functional and
  exact minimizer characterizations.
- `ShearBand.FullSpace.fullSpaceBcal`, `ShearBand.FullSpace.fullSpaceAcal`: permissible cascade
  sets `\Bcal_k(p)` and `\Acal_k(p)`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:formation_thickening}`):

- `\eqref{eq:fpr2}`: `fullSpaceEnergyChange`.
- `\eqref{eq:minimizerschar}`: `mem_argmin_fullSpaceEnergyChange_iff`,
  `zero_mem_argmin_fullSpaceEnergyChange_iff`.
- `\eqref{eq:12}`, `\eqref{eq:Acal}`: `fullSpaceBcal`, `fullSpaceAcal`.

## Formalization notes

None.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-! ### Square and triangular lattices -/

/-- The square lattice `Λ_s = {(2m, 2n) | m, n ∈ ℤ}` in `ℝ²`. -/
@[expose] def squareLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  { y | ∃ m n : ℤ, y = !₂[2 * (m : ℝ), 2 * (n : ℝ)] }

/-- The triangular lattice `Λ_t = {(2m + n, √3 n) | m, n ∈ ℤ}` in `ℝ²`. -/
@[expose] def triLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  { y | ∃ m n : ℤ, y = !₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)] }

/-- Definitional characterization of `squareLattice`. -/
theorem mem_squareLattice_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ squareLattice ↔ ∃ m n : ℤ, y = !₂[2 * (m : ℝ), 2 * (n : ℝ)] :=
  Iff.rfl

/-- Definitional characterization of `triLattice`. -/
theorem mem_triLattice_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ triLattice ↔ ∃ m n : ℤ, y = !₂[2 * (m : ℝ) + (n : ℝ), √3 * (n : ℝ)] :=
  Iff.rfl

/-- The origin belongs to `squareLattice`. -/
theorem zero_mem_squareLattice : (0 : EuclideanSpace ℝ (Fin 2)) ∈ squareLattice :=
  ⟨0, 0, by ext i; fin_cases i <;> simp⟩

/-- The origin belongs to `triLattice`. -/
theorem zero_mem_triLattice : (0 : EuclideanSpace ℝ (Fin 2)) ∈ triLattice :=
  ⟨0, 0, by ext i; fin_cases i <;> simp⟩

/-- `squareLattice` is closed under addition. -/
theorem add_mem_squareLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ squareLattice) (hy : y ∈ squareLattice) : x + y ∈ squareLattice := by
  rcases hx with ⟨m₁, n₁, rfl⟩
  rcases hy with ⟨m₂, n₂, rfl⟩
  refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
  ext i
  fin_cases i <;> simp <;> ring

/-- `squareLattice` is closed under negation. -/
theorem neg_mem_squareLattice {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ squareLattice) : -x ∈ squareLattice := by
  rcases hx with ⟨m, n, rfl⟩
  refine ⟨-m, -n, ?_⟩
  ext i
  fin_cases i <;> simp

/-- `squareLattice` is closed under subtraction. -/
theorem sub_mem_squareLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ squareLattice) (hy : y ∈ squareLattice) : x - y ∈ squareLattice := by
  rw [sub_eq_add_neg]
  exact add_mem_squareLattice hx (neg_mem_squareLattice hy)

/-- `triLattice` is closed under addition. -/
theorem add_mem_triLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ triLattice) (hy : y ∈ triLattice) : x + y ∈ triLattice := by
  rcases hx with ⟨m₁, n₁, rfl⟩
  rcases hy with ⟨m₂, n₂, rfl⟩
  refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
  ext i
  fin_cases i <;> simp <;> ring

/-- `triLattice` is closed under negation. -/
theorem neg_mem_triLattice {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ triLattice) : -x ∈ triLattice := by
  rcases hx with ⟨m, n, rfl⟩
  refine ⟨-m, -n, ?_⟩
  ext i
  fin_cases i
  · simp; ring
  · simp

/-- `triLattice` is closed under subtraction. -/
theorem sub_mem_triLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ triLattice) (hy : y ∈ triLattice) : x - y ∈ triLattice := by
  rw [sub_eq_add_neg]
  exact add_mem_triLattice hx (neg_mem_triLattice hy)

/-- Integer multiples of `2 • e₁` belong to `squareLattice`. -/
theorem two_mul_int_smul_e₁_mem_squareLattice (k : ℤ) :
    (2 * (k : ℝ)) • e₁ ∈ squareLattice := by
  refine ⟨k, 0, ?_⟩
  ext i
  fin_cases i <;> simp

/-- Integer multiples of `2 • e₁` belong to `triLattice`. -/
theorem two_mul_int_smul_e₁_mem_triLattice (k : ℤ) :
    (2 * (k : ℝ)) • e₁ ∈ triLattice := by
  refine ⟨k, 0, ?_⟩
  ext i
  fin_cases i <;> simp

/-- Distinct points of `squareLattice` are separated by distance at least `2`. -/
theorem two_le_dist_of_mem_squareLattice {y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : y₁ ∈ squareLattice) (h₂ : y₂ ∈ squareLattice) (hne : y₁ ≠ y₂) :
    2 ≤ dist y₁ y₂ := by
  rcases sub_mem_squareLattice h₁ h₂ with ⟨m, n, hmn⟩
  have hnz : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmn_nz : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    apply hnz
    rw [hmn, h.1, h.2]
    ext i
    fin_cases i <;> simp
  have hsq_int : (4 : ℤ) ≤ 4 * m ^ 2 + 4 * n ^ 2 := by
    rcases hmn_nz with hm | hn
    · have hm1 : 1 ≤ |m| := Int.one_le_abs hm
      have : (1 : ℤ) ≤ m ^ 2 := by nlinarith [sq_abs m]
      nlinarith [sq_nonneg n]
    · have hn1 : 1 ≤ |n| := Int.one_le_abs hn
      have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
      nlinarith [sq_nonneg m]
  have hsq : (4 : ℝ) ≤ dist y₁ y₂ ^ 2 := by
    rw [dist_eq_norm, hmn, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hcast : (4 : ℝ) ≤ 4 * (m : ℝ) ^ 2 + 4 * (n : ℝ) ^ 2 := by exact_mod_cast hsq_int
    linarith
  nlinarith [dist_nonneg (x := y₁) (y := y₂)]

/-- Distinct points of `triLattice` are separated by distance at least `2`. -/
theorem two_le_dist_of_mem_triLattice {y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : y₁ ∈ triLattice) (h₂ : y₂ ∈ triLattice) (hne : y₁ ≠ y₂) :
    2 ≤ dist y₁ y₂ := by
  rcases sub_mem_triLattice h₁ h₂ with ⟨m, n, hmn⟩
  have hnz : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmn_nz : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    apply hnz
    rw [hmn, h.1, h.2]
    ext i
    fin_cases i <;> simp
  have hsq_int : (4 : ℤ) ≤ (2 * m + n) ^ 2 + 3 * n ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hm : m ≠ 0 := hmn_nz.resolve_right (by simp)
      have hm1 : 1 ≤ |m| := Int.one_le_abs hm
      have hm2 : (1 : ℤ) ≤ m ^ 2 := by nlinarith [sq_abs m]
      nlinarith
    · rcases eq_or_lt_of_le (Int.one_le_abs hn) with hn1 | hn2
      · have hn_sq : n ^ 2 = 1 := by nlinarith [sq_abs n]
        have hodd : 2 * m + n ≠ 0 := by
          rcases abs_eq (zero_le_one' ℤ) |>.mp hn1.symm with rfl | rfl <;> omega
        have hodd_abs : 1 ≤ |2 * m + n| := Int.one_le_abs hodd
        have hodd_sq : (1 : ℤ) ≤ (2 * m + n) ^ 2 := by nlinarith [sq_abs (2 * m + n)]
        linarith
      · have hn_sq : (4 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
        nlinarith [sq_nonneg (2 * m + n)]
  have hsq : (4 : ℝ) ≤ dist y₁ y₂ ^ 2 := by
    rw [dist_eq_norm, hmn, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hcast : (4 : ℝ) ≤ (2 * (m : ℝ) + (n : ℝ)) ^ 2 + 3 * (n : ℝ) ^ 2 := by
      exact_mod_cast hsq_int
    linarith
  nlinarith [dist_nonneg (x := y₁) (y := y₂)]

/-- Distinct points in the `δ`-rescaled square or triangular lattice are separated by `2 * δ`. -/
theorem two_mul_le_dist_of_mem_smul_lattice {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {δ : ℝ} (hδ : 0 < δ)
    {y₁ y₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : y₁ ∈ δ • Λ) (h₂ : y₂ ∈ δ • Λ)
    (hne : y₁ ≠ y₂) : 2 * δ ≤ dist y₁ y₂ := by
  rcases Set.mem_smul_set.mp h₁ with ⟨z₁, hz₁, rfl⟩
  rcases Set.mem_smul_set.mp h₂ with ⟨z₂, hz₂, rfl⟩
  have hzne : z₁ ≠ z₂ := fun h ↦ hne (congrArg (δ • ·) h)
  have hdist : 2 ≤ dist z₁ z₂ := by
    rcases hΛ with rfl | rfl
    · exact two_le_dist_of_mem_squareLattice hz₁ hz₂ hzne
    · exact two_le_dist_of_mem_triLattice hz₁ hz₂ hzne
  rw [dist_smul₀, Real.norm_of_nonneg hδ.le]
  nlinarith

/-- Open balls of radius `δ` centered at distinct points of `δ • Λ` are pairwise disjoint. -/
theorem disjoint_ball_of_mem_smul_lattice {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {δ : ℝ} (hδ : 0 < δ)
    {y₁ y₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : y₁ ∈ δ • Λ) (h₂ : y₂ ∈ δ • Λ)
    (hne : y₁ ≠ y₂) : Disjoint (ball y₁ δ) (ball y₂ δ) :=
  Metric.ball_disjoint_ball (by linarith [two_mul_le_dist_of_mem_smul_lattice hΛ hδ h₁ h₂ hne])

/-! ### Full-space plasticity space, stress operator, energy change, and cascades -/

/-- The full-space plastic strain space `P = L²(ℝ²; ℝ²)`. -/
abbrev FullSpacePlasticity : Type :=
  Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))

/-- Localized ball plastic increment `γ₀ 1_{B_δ(y)} ν` in `FullSpacePlasticity`. -/
@[expose] def ballIncR2 (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) : FullSpacePlasticity :=
  indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ)) measure_ball_lt_top.ne (γ₀ • ν)

/-- Definitional expansion of `ballIncR2`. -/
theorem ballIncR2_def (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    ballIncR2 y ν γ₀ δ =
      indicatorConstLp 2 (measurableSet_ball (x := y) (ε := δ))
        measure_ball_lt_top.ne (γ₀ • ν) :=
  rfl

/-- Set of admissible localized plastic increments `I_{γ₀, δ}` on `δ • Λ`. -/
@[expose] def fullSpaceIncrements (Λ : Set (EuclideanSpace ℝ (Fin 2))) (γ₀ δ : ℝ) :
    Set FullSpacePlasticity :=
  {0} ∪ { q | ∃ ν y, ‖ν‖ = 1 ∧ y ∈ δ • Λ ∧ q = ballIncR2 y ν γ₀ δ }

/-- A `δ`-ball in `ℝ²` has positive finite volume when `0 < δ`. -/
theorem volume_ball_fin_two_pos {δ : ℝ} (hδ : 0 < δ) (y : EuclideanSpace ℝ (Fin 2)) :
    0 < (volume (ball y δ)).toReal := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul
    (pow_nonneg hδ.le 2), ENNReal.toReal_ofReal (by positivity)]
  exact mul_pos (pow_pos hδ 2) Real.pi_pos

/-- Exact `L²` norm of a localized ball increment `ballIncR2 y ν γ₀ δ`. -/
theorem norm_ballIncR2 (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    ‖ballIncR2 y ν γ₀ δ‖ = |γ₀| * ‖ν‖ * Real.sqrt (volume (ball y δ)).toReal := by
  rw [ballIncR2_def, norm_indicatorConstLp (by norm_num) (by norm_num),
    norm_smul, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div, Measure.real]

/-- A localized ball increment with `γ₀ ≠ 0`, `‖ν‖ = 1`, and `0 < δ` is nonzero in `L²`. -/
theorem ballIncR2_ne_zero (y : EuclideanSpace ℝ (Fin 2)) {ν : EuclideanSpace ℝ (Fin 2)}
    (hν : ‖ν‖ = 1) {γ₀ δ : ℝ} (hγ₀ : γ₀ ≠ 0) (hδ : 0 < δ) :
    ballIncR2 y ν γ₀ δ ≠ 0 := by
  intro h
  have hn : ‖ballIncR2 y ν γ₀ δ‖ = 0 := by rw [h, norm_zero]
  rw [norm_ballIncR2 y ν γ₀ δ, hν, mul_one] at hn
  have hpos : 0 < |γ₀| * Real.sqrt (volume (ball y δ)).toReal :=
    mul_pos (abs_pos.mpr hγ₀) (Real.sqrt_pos.mpr (volume_ball_fin_two_pos hδ y))
  linarith

/-- Average of a plastic strain field `p : FullSpacePlasticity` over `ball y δ`. -/
@[expose] def latticeCellAvg (δ : ℝ) (p : FullSpacePlasticity)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal⁻¹ • ∫ z in ball y δ, p z

private lemma integrableOn_ball_of_Lp (p : FullSpacePlasticity)
    (y : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    IntegrableOn (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ball y δ) volume :=
  ((Lp.memLp p).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall y δ) |>.mono_set ball_subset_closedBall

/-- Cell average of the zero plastic strain vanishes everywhere. -/
@[simp]
theorem latticeCellAvg_zero (δ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    latticeCellAvg δ 0 y = 0 := by
  simp only [latticeCellAvg]
  have hae : ∀ᵐ z ∂volume, z ∈ ball y δ → ((0 : FullSpacePlasticity) z) = 0 :=
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 volume).mono fun _ hz _ ↦ hz
  have h0 : ∫ z in ball y δ, ((0 : FullSpacePlasticity) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) z = 0 := by
    rw [setIntegral_congr_ae measurableSet_ball hae]
    simp
  rw [h0, smul_zero]

/-- Cell average is additive in the plastic strain field. -/
theorem latticeCellAvg_add (δ : ℝ) (p q : FullSpacePlasticity)
    (y : EuclideanSpace ℝ (Fin 2)) :
    latticeCellAvg δ (p + q) y = latticeCellAvg δ p y + latticeCellAvg δ q y := by
  simp only [latticeCellAvg]
  have hae : ∀ᵐ z ∂volume, z ∈ ball y δ → ((p + q : FullSpacePlasticity) z) = p z + q z :=
    (Lp.coeFn_add p q).mono fun _ hz _ ↦ hz
  have hint : ∫ z in ball y δ, (p + q : FullSpacePlasticity) z =
      (∫ z in ball y δ, p z) + ∫ z in ball y δ, q z := by
    rw [setIntegral_congr_ae measurableSet_ball hae]
    exact integral_add (integrableOn_ball_of_Lp p y δ) (integrableOn_ball_of_Lp q y δ)
  rw [hint, smul_add]

/-- Cell average commutes with finite sums of plastic strain fields. -/
theorem latticeCellAvg_sum {ι : Type*} (s : Finset ι) (δ : ℝ) (f : ι → FullSpacePlasticity)
    (y : EuclideanSpace ℝ (Fin 2)) :
    latticeCellAvg δ (∑ i ∈ s, f i) y = ∑ i ∈ s, latticeCellAvg δ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, latticeCellAvg_add, ih, Finset.sum_insert ha]

/-- Cell average of `ballIncR2 y ν c δ` over its own support ball equals `c • ν`. -/
theorem latticeCellAvg_ballIncR2_self {δ : ℝ} (hδ : 0 < δ)
    (y ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    latticeCellAvg δ (ballIncR2 y ν c δ) y = c • ν := by
  simp only [latticeCellAvg]
  have hae : ∀ᵐ z ∂volume, z ∈ ball y δ →
      (ballIncR2 y ν c δ) z = (ball y δ).indicator (fun _ ↦ c • ν) z := by
    rw [ballIncR2_def]
    exact indicatorConstLp_coeFn.mono fun _ hz _ ↦ hz
  have hint : ∫ z in ball y δ, (ballIncR2 y ν c δ) z = (volume (ball y δ)).toReal • (c • ν) := by
    rw [setIntegral_congr_ae measurableSet_ball hae]
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz ↦ indicator_of_mem hz _)]
    simp [Measure.real]
  have hvol_eq : volume (ball y δ) = volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ) := by
    simp [EuclideanSpace.volume_ball_fin_two]
  have hvol_pos : (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal ≠ 0 :=
    (volume_ball_fin_two_pos hδ 0).ne'
  rw [hint, hvol_eq, smul_smul, inv_mul_cancel₀ hvol_pos, one_smul]

/-- Cell average of `ballIncR2 y₁ ν c δ` over any disjoint ball `ball y₂ δ` is `0`. -/
theorem latticeCellAvg_ballIncR2_of_disjoint (δ : ℝ) {y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (hdisj : Disjoint (ball y₁ δ) (ball y₂ δ)) (ν : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    latticeCellAvg δ (ballIncR2 y₁ ν c δ) y₂ = 0 := by
  simp only [latticeCellAvg]
  have hae : ∀ᵐ z ∂volume, z ∈ ball y₂ δ →
      (ballIncR2 y₁ ν c δ) z = (ball y₁ δ).indicator (fun _ ↦ c • ν) z := by
    rw [ballIncR2_def]
    exact indicatorConstLp_coeFn.mono fun _ hz _ ↦ hz
  have hint : ∫ z in ball y₂ δ, (ballIncR2 y₁ ν c δ) z = 0 := by
    rw [setIntegral_congr_ae measurableSet_ball hae]
    have hzero : ∀ z ∈ ball y₂ δ, (ball y₁ δ).indicator (fun _ ↦ c • ν) z = 0 := by
      intro z hz
      exact indicator_of_notMem (Set.disjoint_right.mp hdisj hz) _
    rw [setIntegral_congr_fun measurableSet_ball hzero]
    simp
  rw [hint, smul_zero]

/-- Injectivity of `ballIncR2` in `(y, ν)` for unit vectors `ν` and lattice centers `y ∈ δ • Λ`.
-/
theorem ballIncR2_inj {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {γ₀ δ : ℝ} (hγ₀ : γ₀ ≠ 0) (hδ : 0 < δ)
    {y₁ y₂ : EuclideanSpace ℝ (Fin 2)} (hy₁ : y₁ ∈ δ • Λ) (hy₂ : y₂ ∈ δ • Λ)
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin 2)} (hν₁ : ‖ν₁‖ = 1)
    (heq : ballIncR2 y₁ ν₁ γ₀ δ = ballIncR2 y₂ ν₂ γ₀ δ) :
    y₁ = y₂ ∧ ν₁ = ν₂ := by
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    have hdisj := disjoint_ball_of_mem_smul_lattice hΛ hδ hy₂ hy₁ (Ne.symm hne)
    have havg := congrArg (fun p ↦ latticeCellAvg δ p y₁) heq
    rw [latticeCellAvg_ballIncR2_self hδ y₁ ν₁ γ₀,
      latticeCellAvg_ballIncR2_of_disjoint δ hdisj ν₂ γ₀] at havg
    have hnorm := congrArg norm havg
    rw [norm_smul, Real.norm_eq_abs, hν₁, mul_one, norm_zero] at hnorm
    exact hγ₀ (abs_eq_zero.mp hnorm)
  subst hy_eq
  refine ⟨rfl, ?_⟩
  have havg := congrArg (fun p ↦ latticeCellAvg δ p y₁) heq
  rw [latticeCellAvg_ballIncR2_self hδ y₁ ν₁ γ₀,
    latticeCellAvg_ballIncR2_self hδ y₁ ν₂ γ₀] at havg
  exact (smul_right_inj hγ₀).mp havg

/-- Full-space stress field `σ(p)(x)` associated to the boundary condition `g(x) = γ x₂` and
lattice-localized plastic increments on `δ • Λ`. -/
@[expose] def fullSpaceStress (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ γ δ : ℝ)
    (p : FullSpacePlasticity) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  μ • (γ • e₂ +
    ∑ᶠ y : ↑(δ • Λ),
      (eshelbyGrad δ (latticeCellAvg δ p y) (x - y) -
        (ball (y : EuclideanSpace ℝ (Fin 2)) δ).indicator
          (fun _ ↦ latticeCellAvg δ p y) x))

/-- Stress at zero plastic strain equals the uniform applied shear stress `μ • (γ • e₂)`. -/
@[simp]
theorem fullSpaceStress_zero (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ γ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fullSpaceStress Λ μ γ δ 0 x = μ • (γ • e₂) := by
  simp [fullSpaceStress]

/-- Explicit Eshelby superposition formula for `fullSpaceStress` on any finite sum of localized
increments centered in `δ • Λ`. -/
theorem fullSpaceStress_sum {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ δ • Λ)
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fullSpaceStress Λ μ γ δ (∑ y ∈ S, ballIncR2 y (ν y) (c y) δ) x =
      μ • (γ • e₂ +
        ∑ y ∈ S, (eshelbyGrad δ (c y • ν y) (x - y) -
          (ball y δ).indicator (fun _ ↦ c y • ν y) x)) := by
  classical
  let p : FullSpacePlasticity := ∑ y ∈ S, ballIncR2 y (ν y) (c y) δ
  have havg_mem : ∀ y ∈ S, latticeCellAvg δ p y = c y • ν y := by
    intro y hy
    rw [show p = ∑ s ∈ S, ballIncR2 s (ν s) (c s) δ from rfl, latticeCellAvg_sum]
    rw [← Finset.add_sum_erase S _ hy, latticeCellAvg_ballIncR2_self hδ]
    have hrest : ∑ s ∈ S.erase y, latticeCellAvg δ (ballIncR2 s (ν s) (c s) δ) y = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_erase] at hs
      exact latticeCellAvg_ballIncR2_of_disjoint δ
        (disjoint_ball_of_mem_smul_lattice hΛ hδ (hS hs.2) (hS hy) hs.1) _ _
    rw [hrest, add_zero]
  have havg_notMem : ∀ y ∈ δ • Λ, y ∉ S → latticeCellAvg δ p y = 0 := by
    intro y hy hynot
    rw [show p = ∑ s ∈ S, ballIncR2 s (ν s) (c s) δ from rfl, latticeCellAvg_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ y := fun h ↦ hynot (h ▸ hs)
    exact latticeCellAvg_ballIncR2_of_disjoint δ
      (disjoint_ball_of_mem_smul_lattice hΛ hδ (hS hs) hy hne) _ _
  let F : ↑(δ • Λ) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    eshelbyGrad δ (latticeCellAvg δ p y) (x - y) -
      (ball (y : EuclideanSpace ℝ (Fin 2)) δ).indicator (fun _ ↦ latticeCellAvg δ p y) x
  let T : Finset ↑(δ • Λ) := S.preimage Subtype.val Subtype.val_injective.injOn
  have hsupp : Function.support F ⊆ (T : Set ↑(δ • Λ)) := by
    intro y hy
    rw [Function.mem_support] at hy
    rw [Finset.mem_coe, Finset.mem_preimage]
    by_contra hnot
    apply hy
    simp [F, havg_notMem y.1 y.2 hnot]
  have hfin : ∑ᶠ y : ↑(δ • Λ), F y = ∑ y ∈ T, F y :=
    finsum_eq_sum_of_support_subset F hsupp
  have hsum_eq : ∑ y ∈ T, F y =
      ∑ y ∈ S, (eshelbyGrad δ (c y • ν y) (x - y) -
        (ball y δ).indicator (fun _ ↦ c y • ν y) x) := by
    refine Finset.sum_bij (fun y _ ↦ y.1)
      (fun y hy ↦ by simpa [T] using hy)
      (fun y₁ _ y₂ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, hS hy⟩, by simpa [T] using hy, rfl⟩)
      (fun y hy ↦ ?_)
    have hyS : (y : EuclideanSpace ℝ (Fin 2)) ∈ S := by simpa [T] using hy
    simp [F, havg_mem y.1 hyS]
  rw [fullSpaceStress, show (∑ y ∈ S, ballIncR2 y (ν y) (c y) δ) = p from rfl]
  change μ • (γ • e₂ + ∑ᶠ y : ↑(δ • Λ), F y) = _
  rw [hfin, hsum_eq]

/-- Superposition stress formula for an indexed horizontal shear band starting at `x₀ ∈ δ • Λ`. -/
theorem fullSpaceStress_band_eq {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hstep : ∀ j : ℕ, x₀ + (2 * (j : ℝ) * δ) • e₁ ∈ δ • Λ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fullSpaceStress Λ μ γ δ
        (∑ j ∈ Finset.range k, ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) x =
      μ • (γ • e₂ +
        γ₀ • ∑ j ∈ Finset.range k,
          (eshelbyGrad δ e₂ (x - (x₀ + (2 * (j : ℝ) * δ) • e₁)) -
            (ball (x₀ + (2 * (j : ℝ) * δ) • e₁) δ).indicator (fun _ ↦ e₂) x)) := by
  classical
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ x₀ + (2 * (j : ℝ) * δ) • e₁
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v - x₀) 0) h
    simp only [f, add_sub_cancel_left, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0
    have hcast : (j₁ : ℝ) = (j₂ : ℝ) := by
      have h2δ : 2 * δ ≠ 0 := by positivity
      exact mul_right_cancel₀ h2δ (by linarith)
    exact Nat.cast_injective hcast
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range k).image f
  have hS : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ δ • Λ := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    exact hstep j
  have hp : (∑ j ∈ Finset.range k, ballIncR2 (f j) e₂ γ₀ δ) =
      ∑ y ∈ S, ballIncR2 y e₂ γ₀ δ := by
    dsimp only [S]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
  have hstress := fullSpaceStress_sum hΛ μ γ hδ S hS (fun _ ↦ e₂) (fun _ ↦ γ₀) x
  rw [hp, hstress]
  congr 2
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eshelbyGrad_smul_dir]
  by_cases hx : x ∈ ball (f j) δ <;> simp [f, hx, smul_sub]

/-- Reduction of translated and `δ`-scaled band stress to the normalized band at `δ = 1, x₀ = 0`.
-/
theorem fullSpaceStress_band_translate_scale {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {x₀' x' : EuclideanSpace ℝ (Fin 2)}
    (hstep₁ : ∀ j : ℕ, (2 * (j : ℝ)) • e₁ ∈ Λ)
    (hstep_tr : ∀ j : ℕ, x₀' + (2 * (j : ℝ)) • e₁ ∈ Λ)
    (k : ℕ) :
    fullSpaceStress Λ μ γ δ
        (∑ j ∈ Finset.range k,
          ballIncR2 (δ • x₀' + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) (δ • x') =
      fullSpaceStress Λ μ γ 1
        (∑ j ∈ Finset.range k, ballIncR2 ((2 * (j : ℝ)) • e₁) e₂ γ₀ 1) (x' - x₀') := by
  have hstepδ : ∀ j : ℕ, δ • x₀' + (2 * (j : ℝ) * δ) • e₁ ∈ δ • Λ := by
    intro j
    rw [show δ • x₀' + (2 * (j : ℝ) * δ) • e₁ = δ • (x₀' + (2 * (j : ℝ)) • e₁) by module]
    exact Set.smul_mem_smul_set (hstep_tr j)
  have hstep1' : ∀ j : ℕ, 0 + (2 * (j : ℝ) * 1) • e₁ ∈ (1 : ℝ) • Λ := by
    intro j
    simpa using hstep₁ j
  have hsum_eq : (∑ j ∈ Finset.range k, ballIncR2 ((2 * (j : ℝ)) • e₁) e₂ γ₀ 1) =
      ∑ j ∈ Finset.range k, ballIncR2 (0 + (2 * (j : ℝ) * 1) • e₁) e₂ γ₀ 1 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [zero_add, mul_one]
  rw [fullSpaceStress_band_eq hΛ μ γ γ₀ hδ hstepδ k (δ • x'), hsum_eq,
    fullSpaceStress_band_eq hΛ μ γ γ₀ one_pos hstep1' k (x' - x₀')]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : δ • x' - (δ • x₀' + (2 * (j : ℝ) * δ) • e₁) =
      δ • ((x' - x₀') - (0 + (2 * (j : ℝ) * 1) • e₁)) := by module
  have hmem : δ • x' ∈ ball (δ • x₀' + (2 * (j : ℝ) * δ) • e₁) δ ↔
      x' - x₀' ∈ ball (0 + (2 * (j : ℝ) * 1) • e₁) 1 := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, harg, norm_smul,
      Real.norm_of_nonneg hδ.le]
    constructor <;> intro h <;> nlinarith
  rw [harg, eshelbyGrad_smul_arg hδ]
  congr 1
  by_cases h : x' - x₀' ∈ ball (0 + (2 * (j : ℝ) * 1) • e₁) 1
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

/-- Full-space energy-change functional `\Fcal_p(q)` (`\eqref{eq:fpr2}`), equal to `0` at `0`,
the localized Eshelby energy change on `fullSpaceIncrements`, and `⊤` outside `I`. -/
@[expose] def fullSpaceEnergyChange (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    (μ σ_c γ γ₀ δ : ℝ) (p q : FullSpacePlasticity) : EReal :=
  @ite _ (q = 0) (Classical.propDecidable _) 0
    (@dite _ (∃ y ∈ δ • Λ, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncR2 y ν γ₀ δ)
      (Classical.propDecidable _)
      (fun h ↦
        let y := h.choose
        let ν := h.choose_spec.2.choose
        (((-γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal *
          (⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ - σ_c - γ₀ * μ / 4)) : ℝ) : EReal))
      (fun _ ↦ ⊤))

/-- Energy change of the zero increment is `0`. -/
@[simp]
theorem fullSpaceEnergyChange_zero (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    (μ σ_c γ γ₀ δ : ℝ) (p : FullSpacePlasticity) :
    fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p 0 = 0 := by
  simp [fullSpaceEnergyChange]

/-- Explicit energy change evaluated at a localized increment `ballIncR2 y ν γ₀ δ`. -/
theorem fullSpaceEnergyChange_ballIncR2 {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ σ_c γ : ℝ) {γ₀ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (p : FullSpacePlasticity)
    {y ν : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ δ • Λ) (hν : ‖ν‖ = 1) :
    fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p (ballIncR2 y ν γ₀ δ) =
      (((-γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal *
        (⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ - σ_c - γ₀ * μ / 4)) : ℝ) : EReal) := by
  have hne : ballIncR2 y ν γ₀ δ ≠ 0 := ballIncR2_ne_zero y hν hγ₀.ne' hδ
  have hex : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧ ballIncR2 y ν γ₀ δ = ballIncR2 y' ν' γ₀ δ :=
    ⟨y, hy, ν, hν, rfl⟩
  simp only [fullSpaceEnergyChange, hne, ↓reduceIte, hex, ↓reduceDIte]
  have hinj := ballIncR2_inj hΛ hγ₀.ne' hδ hex.choose_spec.1 hy
    hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2.symm
  congr 2
  rw [hinj.2]
  congr 4
  exact hinj.1

/-- Set of global minimizers `argmin_P \Fcal_p` of the full-space energy-change functional. -/
@[expose] def fullSpaceArgmin (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ)
    (p : FullSpacePlasticity) : Set FullSpacePlasticity :=
  { q | ∀ q' : FullSpacePlasticity,
    fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p q ≤ fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p q' }

/-- Every minimizer of `fullSpaceEnergyChange` belongs to `fullSpaceIncrements`. -/
theorem mem_fullSpaceIncrements_of_mem_argmin {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    {μ σ_c γ γ₀ δ : ℝ} {p q : FullSpacePlasticity}
    (hq : q ∈ fullSpaceArgmin Λ μ σ_c γ γ₀ δ p) :
    q ∈ fullSpaceIncrements Λ γ₀ δ := by
  by_cases hq0 : q = 0
  · subst hq0; exact Or.inl rfl
  · by_cases hex : ∃ y ∈ δ • Λ, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncR2 y ν γ₀ δ
    · rcases hex with ⟨y, hy, ν, hν, rfl⟩
      exact Or.inr ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have htop : fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p q = ⊤ := by
        simp only [fullSpaceEnergyChange, hq0, ↓reduceIte, hex, ↓reduceDIte]
      have h0 := hq 0
      rw [htop, fullSpaceEnergyChange_zero] at h0
      exact not_lt_of_ge h0 (EReal.coe_lt_top 0)

/-- Characterization of `0 ∈ argmin \Fcal_p` (`\eqref{eq:minimizerschar}`). -/
theorem zero_mem_argmin_fullSpaceEnergyChange_iff {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (p : FullSpacePlasticity) :
    0 ∈ fullSpaceArgmin Λ μ σ_c γ γ₀ δ p ↔
      ∀ y' ∈ δ • Λ, ‖fullSpaceStress Λ μ γ δ p y'‖ ≤ σ_c + γ₀ * μ / 4 := by
  have hK : 0 < γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal :=
    mul_pos hγ₀ (volume_ball_fin_two_pos hδ 0)
  constructor
  · intro h0 y' hy'
    by_cases hs : fullSpaceStress Λ μ γ δ p y' = 0
    · have hle := h0 (ballIncR2 y' e₁ γ₀ δ)
      rw [fullSpaceEnergyChange_zero,
        fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' norm_e₁, hs, inner_zero_left,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
      rw [hs, norm_zero]
      nlinarith
    · set ν' : EuclideanSpace ℝ (Fin 2) :=
        ‖fullSpaceStress Λ μ γ δ p y'‖⁻¹ • fullSpaceStress Λ μ γ δ p y'
      have hν' : ‖ν'‖ = 1 := by
        simp only [ν', norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)
      have hle := h0 (ballIncR2 y' ν' γ₀ δ)
      rw [fullSpaceEnergyChange_zero,
        fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν', ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hle
      have hin : ⟪fullSpaceStress Λ μ γ δ p y', ν'⟫_ℝ = ‖fullSpaceStress Λ μ γ δ p y'‖ := by
        simp only [ν', real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hsn : ‖fullSpaceStress Λ μ γ δ p y'‖ ≠ 0 := norm_ne_zero_iff.mpr hs
        field_simp [hsn]
      rw [hin] at hle
      nlinarith
  · intro hbound q'
    by_cases hq0 : q' = 0
    · subst hq0; simp
    · by_cases hex : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧ q' = ballIncR2 y' ν' γ₀ δ
      · rcases hex with ⟨y', hy', ν', hν', rfl⟩
        rw [fullSpaceEnergyChange_zero,
          fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν', ← EReal.coe_zero,
          EReal.coe_le_coe_iff]
        have hcs : ⟪fullSpaceStress Λ μ γ δ p y', ν'⟫_ℝ ≤ ‖fullSpaceStress Λ μ γ δ p y'‖ := by
          calc ⟪fullSpaceStress Λ μ γ δ p y', ν'⟫_ℝ
              ≤ ‖fullSpaceStress Λ μ γ δ p y'‖ * ‖ν'‖ := real_inner_le_norm _ _
            _ = ‖fullSpaceStress Λ μ γ δ p y'‖ := by rw [hν', mul_one]
        have hle := hcs.trans (hbound y' hy')
        nlinarith
      · have htop : fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p q' = ⊤ := by
          simp only [fullSpaceEnergyChange, hq0, ↓reduceIte, hex, ↓reduceDIte]
        rw [htop]
        exact le_top

/-- Characterization of nonzero minimizers `ballIncR2 y ν γ₀ δ ∈ argmin \Fcal_p`
(`\eqref{eq:minimizerschar}`). -/
theorem mem_argmin_fullSpaceEnergyChange_iff {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (p : FullSpacePlasticity) {y ν : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ δ • Λ) (hν : ‖ν‖ = 1) :
    ballIncR2 y ν γ₀ δ ∈ fullSpaceArgmin Λ μ σ_c γ γ₀ δ p ↔
      ν = ‖fullSpaceStress Λ μ γ δ p y‖⁻¹ • fullSpaceStress Λ μ γ δ p y ∧
        (∀ y' ∈ δ • Λ, ‖fullSpaceStress Λ μ γ δ p y'‖ ≤ ‖fullSpaceStress Λ μ γ δ p y‖) ∧
        σ_c + γ₀ * μ / 4 ≤ ‖fullSpaceStress Λ μ γ δ p y‖ := by
  have hK : 0 < γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal :=
    mul_pos hγ₀ (volume_ball_fin_two_pos hδ 0)
  have hT : 0 < σ_c + γ₀ * μ / 4 := by positivity
  constructor
  · intro hmin
    have h0 := hmin 0
    rw [fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
      fullSpaceEnergyChange_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    have hT_le_in : σ_c + γ₀ * μ / 4 ≤ ⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ := by nlinarith
    have hin_le_norm : ⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ ≤ ‖fullSpaceStress Λ μ γ δ p y‖ := by
      calc ⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ
          ≤ ‖fullSpaceStress Λ μ γ δ p y‖ * ‖ν‖ := real_inner_le_norm _ _
        _ = ‖fullSpaceStress Λ μ γ δ p y‖ := by rw [hν, mul_one]
    have hT_le_norm : σ_c + γ₀ * μ / 4 ≤ ‖fullSpaceStress Λ μ γ δ p y‖ :=
      hT_le_in.trans hin_le_norm
    have hs_ne : fullSpaceStress Λ μ γ δ p y ≠ 0 := by
      rw [← norm_ne_zero_iff]
      linarith
    set ν₀ : EuclideanSpace ℝ (Fin 2) :=
      ‖fullSpaceStress Λ μ γ δ p y‖⁻¹ • fullSpaceStress Λ μ γ δ p y
    have hν₀ : ‖ν₀‖ = 1 := by
      simp only [ν₀, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne)
    have hin_ν₀ : ⟪fullSpaceStress Λ μ γ δ p y, ν₀⟫_ℝ = ‖fullSpaceStress Λ μ γ δ p y‖ := by
      simp only [ν₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsn : ‖fullSpaceStress Λ μ γ δ p y‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
      field_simp [hsn]
    have hself := hmin (ballIncR2 y ν₀ γ₀ δ)
    rw [fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
      fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν₀,
      EReal.coe_le_coe_iff, hin_ν₀] at hself
    have hnorm_le_in : ‖fullSpaceStress Λ μ γ δ p y‖ ≤ ⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ := by
      nlinarith
    have hin_eq : ⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ = ‖fullSpaceStress Λ μ γ δ p y‖ :=
      le_antisymm hin_le_norm hnorm_le_in
    have hν_eq : ν = ν₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      have hsq : ‖ν - ν₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hν, hν₀, real_inner_comm]
        have hsn : ‖fullSpaceStress Λ μ γ δ p y‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
        have hin' : ⟪ν₀, ν⟫_ℝ = 1 := by
          simp only [ν₀, real_inner_smul_left, hin_eq]
          field_simp [hsn]
        rw [hin']
        ring
      nlinarith [norm_nonneg (ν - ν₀)]
    refine ⟨hν_eq, ?_, hT_le_norm⟩
    intro y' hy'
    by_cases hs' : fullSpaceStress Λ μ γ δ p y' = 0
    · rw [hs', norm_zero]
      exact hT.le.trans hT_le_norm
    · set ν' : EuclideanSpace ℝ (Fin 2) :=
        ‖fullSpaceStress Λ μ γ δ p y'‖⁻¹ • fullSpaceStress Λ μ γ δ p y'
      have hν' : ‖ν'‖ = 1 := by
        simp only [ν', norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs')
      have hcomp := hmin (ballIncR2 y' ν' γ₀ δ)
      rw [fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
        fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν',
        EReal.coe_le_coe_iff, hin_eq] at hcomp
      have hin' : ⟪fullSpaceStress Λ μ γ δ p y', ν'⟫_ℝ = ‖fullSpaceStress Λ μ γ δ p y'‖ := by
        simp only [ν', real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hsn' : ‖fullSpaceStress Λ μ γ δ p y'‖ ≠ 0 := norm_ne_zero_iff.mpr hs'
        field_simp [hsn']
      rw [hin'] at hcomp
      nlinarith
  · rintro ⟨hν_eq, hmax, hthr⟩ q'
    have hs_ne : fullSpaceStress Λ μ γ δ p y ≠ 0 := by
      rw [← norm_ne_zero_iff]
      linarith
    have hin_eq : ⟪fullSpaceStress Λ μ γ δ p y, ν⟫_ℝ = ‖fullSpaceStress Λ μ γ δ p y‖ := by
      rw [hν_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsn : ‖fullSpaceStress Λ μ γ δ p y‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
      field_simp [hsn]
    by_cases hq0 : q' = 0
    · subst hq0
      rw [fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
        fullSpaceEnergyChange_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff, hin_eq]
      nlinarith
    · by_cases hex : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧ q' = ballIncR2 y' ν' γ₀ δ
      · rcases hex with ⟨y', hy', ν', hν', rfl⟩
        rw [fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy hν,
          fullSpaceEnergyChange_ballIncR2 hΛ μ σ_c γ hγ₀ hδ p hy' hν',
          EReal.coe_le_coe_iff, hin_eq]
        have hcs : ⟪fullSpaceStress Λ μ γ δ p y', ν'⟫_ℝ ≤ ‖fullSpaceStress Λ μ γ δ p y'‖ := by
          calc ⟪fullSpaceStress Λ μ γ δ p y', ν'⟫_ℝ
              ≤ ‖fullSpaceStress Λ μ γ δ p y'‖ * ‖ν'‖ := real_inner_le_norm _ _
            _ = ‖fullSpaceStress Λ μ γ δ p y'‖ := by rw [hν', mul_one]
        have hle := hcs.trans (hmax y' hy')
        nlinarith
      · have htop : fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p q' = ⊤ := by
          simp only [fullSpaceEnergyChange, hq0, ↓reduceIte, hex, ↓reduceDIte]
        rw [htop]
        exact le_top

/-- The set `\Bcal_k(p)` of states reachable from `p` in `k` strictly nontrivial minimizing steps
(`\eqref{eq:12}`). -/
@[expose] def fullSpaceBcal (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ) :
    ℕ → FullSpacePlasticity → Set FullSpacePlasticity
  | 0, p => {p}
  | k + 1, p =>
      ⋃ ptilde ∈ fullSpaceBcal Λ μ σ_c γ γ₀ δ k p,
        ((fun q ↦ ptilde + q) '' fullSpaceArgmin Λ μ σ_c γ γ₀ δ ptilde) \ {ptilde}

/-- Base case of `\Bcal_k(p)` at `k = 0`. -/
@[simp]
theorem fullSpaceBcal_zero (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ)
    (p : FullSpacePlasticity) :
    fullSpaceBcal Λ μ σ_c γ γ₀ δ 0 p = {p} := rfl

/-- Recursive step of `\Bcal_k(p)` at `k + 1`. -/
@[simp]
theorem fullSpaceBcal_succ (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ)
    (k : ℕ) (p : FullSpacePlasticity) :
    fullSpaceBcal Λ μ σ_c γ γ₀ δ (k + 1) p =
      ⋃ ptilde ∈ fullSpaceBcal Λ μ σ_c γ γ₀ δ k p,
        ((fun q ↦ ptilde + q) '' fullSpaceArgmin Λ μ σ_c γ γ₀ δ ptilde) \ {ptilde} := rfl

/-- The set `\Acal_k(p)` of states reachable from `p` in at most `k` steps (`\eqref{eq:Acal}`). -/
@[expose] def fullSpaceAcal (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ) :
    ℕ → FullSpacePlasticity → Set FullSpacePlasticity
  | 0, p => {p}
  | k + 1, p =>
      fullSpaceBcal Λ μ σ_c γ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ fullSpaceAcal Λ μ σ_c γ γ₀ δ k p,
          ((fun q ↦ ptilde + q) '' fullSpaceArgmin Λ μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}

/-- Base case of `\Acal_k(p)` at `k = 0`. -/
@[simp]
theorem fullSpaceAcal_zero (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ)
    (p : FullSpacePlasticity) :
    fullSpaceAcal Λ μ σ_c γ γ₀ δ 0 p = {p} := rfl

/-- Recursive step of `\Acal_k(p)` at `k + 1`. -/
@[simp]
theorem fullSpaceAcal_succ (Λ : Set (EuclideanSpace ℝ (Fin 2))) (μ σ_c γ γ₀ δ : ℝ)
    (k : ℕ) (p : FullSpacePlasticity) :
    fullSpaceAcal Λ μ σ_c γ γ₀ δ (k + 1) p =
      fullSpaceBcal Λ μ σ_c γ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ fullSpaceAcal Λ μ σ_c γ γ₀ δ k p,
          ((fun q ↦ ptilde + q) '' fullSpaceArgmin Λ μ σ_c γ γ₀ δ ptilde) ∩ {ptilde} := rfl

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
