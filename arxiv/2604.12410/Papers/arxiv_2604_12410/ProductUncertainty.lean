module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "Notes on some
   inequalities, resulting uncertainty relations and correlations", arXiv:2604.12410 (v3),
   https://arxiv.org/abs/2604.12410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12410.Defs
public import PaperLib.Analysis.InnerProductSpace.BuzanoInequality

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Generalized Product Uncertainty Relations and Intelligent-State Bounds

This module formalizes Section 3 of Krzysztof Urbanowski, *Notes on some inequalities, resulting
uncertainty relations and correlations* (`arXiv:2604.12410v3`),
deriving two-, three-, four-, and $N$-observable Robertson–Schrödinger and Heisenberg–Robertson
product uncertainty relations, Buzano-type and Lupu–Schwarz-type three-observable uncertainty
relations, and intelligent-state equality and constraint consequences, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.12410».rs_uncertainty_two`,
  `Papers.«arxiv-2604.12410».rs_uncertainty_two_sq`,
  `Papers.«arxiv-2604.12410».hr_uncertainty_two`: two-observable Robertson–Schrödinger and
  Heisenberg–Robertson uncertainty relations.
- `Papers.«arxiv-2604.12410».rs_uncertainty_three`,
  `Papers.«arxiv-2604.12410».rs_uncertainty_three_variance`,
  `Papers.«arxiv-2604.12410».hr_uncertainty_three`: three-observable Robertson–Schrödinger and
  Heisenberg–Robertson product uncertainty relations.
- `Papers.«arxiv-2604.12410».rs_uncertainty_four`,
  `Papers.«arxiv-2604.12410».rs_uncertainty_fin`,
  `Papers.«arxiv-2604.12410».hr_uncertainty_fin`,
  `Papers.«arxiv-2604.12410».hr_uncertainty_four`: four-observable (with sharp factor $1/16$) and
  general $n$-observable product uncertainty relations.
- `Papers.«arxiv-2604.12410».buzano_rs_uncertainty_three`,
  `Papers.«arxiv-2604.12410».weak_buzano_rs_uncertainty_three`,
  `Papers.«arxiv-2604.12410».weak_buzano_hr_uncertainty_three`,
  `Papers.«arxiv-2604.12410».symmetric_weak_buzano_rs_uncertainty_three`: Buzano-based
  three-observable uncertainty bounds and their cyclic symmetrization.
- `Papers.«arxiv-2604.12410».lupu_schwarz_rs_uncertainty_three`,
  `Papers.«arxiv-2604.12410».weak_lupu_schwarz_rs_uncertainty_three`,
  `Papers.«arxiv-2604.12410».weak_lupu_schwarz_hr_uncertainty_three`: Lupu–Schwarz
  three-observable uncertainty relations (including the corrected factor $1/12$ repair).
- `Papers.«arxiv-2604.12410».rs_uncertainty_two_eq_of_isIntelligentState`,
  `Papers.«arxiv-2604.12410».rs_uncertainty_two_eq_iff_isIntelligentState`,
  `Papers.«arxiv-2604.12410».buzano_intelligent_bound`,
  `Papers.«arxiv-2604.12410».buzano_intelligent_bound_of_isIntelligentState`,
  `Papers.«arxiv-2604.12410».lupu_schwarz_intelligent_sq_nonpos`,
  `Papers.«arxiv-2604.12410».lupu_schwarz_intelligent_eq`,
  `Papers.«arxiv-2604.12410».lupu_schwarz_intelligent_sq_nonpos_of_isIntelligentState`,
  `Papers.«arxiv-2604.12410».lupu_schwarz_intelligent_eq_of_isIntelligentState`:
  intelligent-state saturation characterization and three-observable consequences.

## Source correspondence

- `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`), Section 3:
  - `\label{RS2}`: `rs_uncertainty_two`, `rs_uncertainty_two_sq`.
  - `\label{HR2}`: `hr_uncertainty_two`.
  - `\label{RS3}`: `rs_uncertainty_three`, `rs_uncertainty_three_variance`.
  - `\label{HR3}`: `hr_uncertainty_three`.
  - `\label{RS4}` and `N ≥ 5`: `rs_uncertainty_four`, `rs_uncertainty_fin`, `hr_uncertainty_fin`.
  - `\label{HR4}`: `hr_uncertainty_four`.
  - `\label{B1a}`, `\label{B2a}`, `\label{B2b}`, cyclic symmetrization:
    `buzano_rs_uncertainty_three`, `weak_buzano_rs_uncertainty_three`,
    `weak_buzano_hr_uncertainty_three`, `symmetric_weak_buzano_rs_uncertainty_three`.
  - `\label{Lu1a}`, `\label{Lu2a}`, `\label{Lu2b}`:
    `lupu_schwarz_rs_uncertainty_three`, `weak_lupu_schwarz_rs_uncertainty_three`,
    `weak_lupu_schwarz_hr_uncertainty_three` (with constant `1 / 12`; see
    `README.md#formalization-notes` and `Papers/arxiv_2604_12410/Errata.lean`).
  - `\label{i1}`, `\label{B3a}`, `\label{Lu3a}`, `\label{Lu3b}`:
    `rs_uncertainty_two_eq_of_isIntelligentState`, `rs_uncertainty_two_eq_iff_isIntelligentState`,
    `buzano_intelligent_bound`, `lupu_schwarz_intelligent_sq_nonpos`,
    `lupu_schwarz_intelligent_eq`.
-/

public section

namespace Papers.arxiv_2604_12410

open scoped InnerProductSpace
open QuantumInformation

section StandardAndMultiObservable

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two-observable Robertson–Schrödinger uncertainty relation: the modulus of the complex quantum
covariance of two operators is bounded above by the product of their standard deviations. -/
theorem rs_uncertainty_two (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₂ φ‖ ≤ stdDev A₁ φ * stdDev A₂ φ := by
  rw [complexCovariance_apply, stdDev_apply, stdDev_apply]
  exact norm_inner_le_norm (deviationOp A₁ φ φ) (deviationOp A₂ φ φ)

/-- Variance form of the two-observable Robertson–Schrödinger uncertainty relation: the squared
modulus of the complex quantum covariance is at most the product of the two variances. -/
theorem rs_uncertainty_two_sq (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₂ φ‖ ^ 2 ≤ variance A₁ φ * variance A₂ φ := by
  calc
    ‖complexCovariance A₁ A₂ φ‖ ^ 2
        ≤ (stdDev A₁ φ * stdDev A₂ φ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (rs_uncertainty_two A₁ A₂ φ) 2
    _ = variance A₁ φ * variance A₂ φ := by rw [mul_pow, stdDev_sq, stdDev_sq]

/-- Two-observable Heisenberg–Robertson uncertainty relation for symmetric operators: half the
modulus of the commutator expectation is at most the product of the standard deviations. -/
theorem hr_uncertainty_two {A₁ A₂ : H →ₗ[ℂ] H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric) (φ : H) :
    (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ ≤ stdDev A₁ φ * stdDev A₂ φ :=
  (half_norm_commutatorOp_le_norm_complexCovariance hA₁ hA₂ φ).trans
    (rs_uncertainty_two A₁ A₂ φ)

/-- Three-observable Robertson–Schrödinger uncertainty relation: the product of the three pairwise
complex covariance moduli is at most the product of the squared standard deviations. -/
theorem rs_uncertainty_three (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₂ A₃ φ‖ *
        ‖complexCovariance A₁ A₃ φ‖ ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by
  simpa only [complexCovariance_apply, stdDev_apply] using
    InnerProductSpace.prod_norm_inner_three_le (𝕜 := ℂ)
      (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ)

/-- Variance form of the three-observable Robertson–Schrödinger uncertainty relation. -/
theorem rs_uncertainty_three_variance (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₂ A₃ φ‖ *
        ‖complexCovariance A₁ A₃ φ‖ ≤
      variance A₁ φ * variance A₂ φ * variance A₃ φ := by
  rw [← stdDev_sq A₁ φ, ← stdDev_sq A₂ φ, ← stdDev_sq A₃ φ]
  exact rs_uncertainty_three A₁ A₂ A₃ φ

/-- Three-observable Heisenberg–Robertson uncertainty relation for symmetric operators with
factor `1 / 8`. -/
theorem hr_uncertainty_three {A₁ A₂ A₃ : H →ₗ[ℂ] H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (φ : H) :
    (1 / 8 : ℝ) *
        (‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ *
          ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖) ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by
  have h12 := half_norm_commutatorOp_le_norm_complexCovariance hA₁ hA₂ φ
  have h23 := half_norm_commutatorOp_le_norm_complexCovariance hA₂ hA₃ φ
  have h13 := half_norm_commutatorOp_le_norm_complexCovariance hA₁ hA₃ φ
  have h0_12 : 0 ≤ (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ := by positivity
  have h0_23 : 0 ≤ (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ := by positivity
  have h0_13 : 0 ≤ (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ := by positivity
  have hmul :
      ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖) *
          ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖) *
          ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖) ≤
        ‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₂ A₃ φ‖ *
          ‖complexCovariance A₁ A₃ φ‖ := by
    gcongr
  have hrs := rs_uncertainty_three A₁ A₂ A₃ φ
  linarith

/-- Four-observable Robertson–Schrödinger uncertainty relation: the product of the six pairwise
complex covariance moduli is at most the product of the cubed standard deviations. -/
theorem rs_uncertainty_four (A₁ A₂ A₃ A₄ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₁ A₃ φ‖ *
        ‖complexCovariance A₁ A₄ φ‖ * ‖complexCovariance A₂ A₃ φ‖ *
        ‖complexCovariance A₂ A₄ φ‖ * ‖complexCovariance A₃ A₄ φ‖ ≤
      stdDev A₁ φ ^ 3 * stdDev A₂ φ ^ 3 * stdDev A₃ φ ^ 3 * stdDev A₄ φ ^ 3 := by
  simpa only [complexCovariance_apply, stdDev_apply] using
    InnerProductSpace.prod_norm_inner_four_le (𝕜 := ℂ)
      (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ) (deviationOp A₄ φ φ)

/-- General `n`-observable Robertson–Schrödinger product uncertainty relation. -/
theorem rs_uncertainty_fin {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (φ : H) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖complexCovariance (A i) (A j) φ‖) ≤
      ∏ i : Fin n, stdDev (A i) φ ^ (n - 1) := by
  simpa only [complexCovariance_apply, stdDev_apply] using
    InnerProductSpace.prod_norm_inner_le_pow (𝕜 := ℂ) (fun i ↦ deviationOp (A i) φ φ)

/-- General `n`-observable Heisenberg–Robertson product uncertainty relation for symmetric
operators. -/
theorem hr_uncertainty_fin {n : ℕ} {A : Fin n → H →ₗ[ℂ] H}
    (hA : ∀ i, (A i).IsSymmetric) (φ : H) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 / 2 : ℝ) * ‖⟪φ, commutatorOp (A i) (A j) φ⟫_ℂ‖) ≤
      ∏ i : Fin n, stdDev (A i) φ ^ (n - 1) := by
  refine (Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ by positivity)
    fun i _ ↦ ?_).trans (rs_uncertainty_fin A φ)
  exact Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
    fun j _ ↦ half_norm_commutatorOp_le_norm_complexCovariance (hA i) (hA j) φ

private lemma norm_inner_commutatorOp_eq_two_abs_im {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (φ : H) :
    ‖⟪φ, commutatorOp A B φ⟫_ℂ‖ =
      2 * |(⟪deviationOp A φ φ, deviationOp B φ φ⟫_ℂ).im| := by
  have him : (⟪φ, commutatorOp A B φ⟫_ℂ).im =
      2 * (⟪deviationOp A φ φ, deviationOp B φ φ⟫_ℂ).im := by
    linarith [im_inner_deviationOp_eq_half_im_commutatorOp hA hB φ]
  have hsq : ‖⟪φ, commutatorOp A B φ⟫_ℂ‖ ^ 2 =
      (2 * |(⟪deviationOp A φ φ, deviationOp B φ φ⟫_ℂ).im|) ^ 2 := by
    rw [norm_sq_inner_commutatorOp_eq_im_sq hA hB φ, him, mul_pow, mul_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Four-observable Heisenberg–Robertson uncertainty relation for symmetric operators with exact
constant `1 / 16` (obtained via the `1 / 4` four-vector imaginary-part bound). -/
theorem hr_uncertainty_four {A₁ A₂ A₃ A₄ : H →ₗ[ℂ] H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric)
    (hA₃ : A₃.IsSymmetric) (hA₄ : A₄.IsSymmetric) (φ : H) :
    (1 / 16 : ℝ) *
        (‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ *
          ‖⟪φ, commutatorOp A₁ A₄ φ⟫_ℂ‖ * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ *
          ‖⟪φ, commutatorOp A₂ A₄ φ⟫_ℂ‖ * ‖⟪φ, commutatorOp A₃ A₄ φ⟫_ℂ‖) ≤
      stdDev A₁ φ ^ 3 * stdDev A₂ φ ^ 3 * stdDev A₃ φ ^ 3 * stdDev A₄ φ ^ 3 := by
  rw [norm_inner_commutatorOp_eq_two_abs_im hA₁ hA₂ φ,
    norm_inner_commutatorOp_eq_two_abs_im hA₁ hA₃ φ,
    norm_inner_commutatorOp_eq_two_abs_im hA₁ hA₄ φ,
    norm_inner_commutatorOp_eq_two_abs_im hA₂ hA₃ φ,
    norm_inner_commutatorOp_eq_two_abs_im hA₂ hA₄ φ,
    norm_inner_commutatorOp_eq_two_abs_im hA₃ hA₄ φ]
  have him := InnerProductSpace.prod_im_inner_four_le
    (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ) (deviationOp A₄ φ φ)
  simp only [← stdDev_apply] at him
  have hprod :
      (1 / 16 : ℝ) *
          (2 * |(⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ).im| *
            (2 * |(⟪deviationOp A₁ φ φ, deviationOp A₃ φ φ⟫_ℂ).im|) *
            (2 * |(⟪deviationOp A₁ φ φ, deviationOp A₄ φ φ⟫_ℂ).im|) *
            (2 * |(⟪deviationOp A₂ φ φ, deviationOp A₃ φ φ⟫_ℂ).im|) *
            (2 * |(⟪deviationOp A₂ φ φ, deviationOp A₄ φ φ⟫_ℂ).im|) *
            (2 * |(⟪deviationOp A₃ φ φ, deviationOp A₄ φ φ⟫_ℂ).im|)) =
        4 * |(⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ).im *
          (⟪deviationOp A₁ φ φ, deviationOp A₃ φ φ⟫_ℂ).im *
          (⟪deviationOp A₁ φ φ, deviationOp A₄ φ φ⟫_ℂ).im *
          (⟪deviationOp A₂ φ φ, deviationOp A₃ φ φ⟫_ℂ).im *
          (⟪deviationOp A₂ φ φ, deviationOp A₄ φ φ⟫_ℂ).im *
          (⟪deviationOp A₃ φ φ, deviationOp A₄ φ φ⟫_ℂ).im| := by
    simp only [abs_mul]
    ring
  rw [hprod]
  linarith

end StandardAndMultiObservable

section BuzanoAndLupuSchwarz

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Buzano-type three-observable Robertson–Schrödinger uncertainty relation. -/
theorem buzano_rs_uncertainty_three (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    2 * ‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ ≤
      (stdDev A₁ φ * stdDev A₂ φ + ‖complexCovariance A₁ A₂ φ‖) * stdDev A₃ φ ^ 2 := by
  have hb := InnerProductSpace.buzano_inequality (𝕜 := ℂ)
    (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ)
  simp only [← complexCovariance_apply, ← stdDev_apply] at hb
  linarith

/-- Weakened Buzano-type three-observable Robertson–Schrödinger uncertainty relation. -/
theorem weak_buzano_rs_uncertainty_three (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ ≤
      stdDev A₁ φ * stdDev A₂ φ * stdDev A₃ φ ^ 2 := by
  simpa only [complexCovariance_apply, stdDev_apply] using
    InnerProductSpace.weak_buzano_inequality (𝕜 := ℂ)
      (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ)

/-- Weakened Buzano-type three-observable Heisenberg–Robertson uncertainty relation for symmetric
operators. -/
theorem weak_buzano_hr_uncertainty_three {A₁ A₂ A₃ : H →ₗ[ℂ] H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (φ : H) :
    (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ * ‖⟪φ, commutatorOp A₃ A₂ φ⟫_ℂ‖ ≤
      stdDev A₁ φ * stdDev A₂ φ * stdDev A₃ φ ^ 2 := by
  have h13 := half_norm_commutatorOp_le_norm_complexCovariance hA₁ hA₃ φ
  have h32 := half_norm_commutatorOp_le_norm_complexCovariance hA₃ hA₂ φ
  have h0_13 : 0 ≤ (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ := by positivity
  have h0_32 : 0 ≤ (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₃ A₂ φ⟫_ℂ‖ := by positivity
  have hmul :
      ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖) *
          ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₃ A₂ φ⟫_ℂ‖) ≤
        ‖complexCovariance A₁ A₃ φ‖ * ‖complexCovariance A₃ A₂ φ‖ := by
    gcongr
  rw [← norm_mul] at hmul
  have hb := weak_buzano_rs_uncertainty_three A₁ A₂ A₃ φ
  linarith

/-- Symmetrized product of the three cyclic permutations of the weakened Buzano-type
Robertson–Schrödinger uncertainty relation. -/
theorem symmetric_weak_buzano_rs_uncertainty_three (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    ‖complexCovariance A₁ A₂ φ‖ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 *
        ‖complexCovariance A₁ A₃ φ‖ ^ 2 ≤
      (stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2) ^ 2 := by
  have hb1 := weak_buzano_rs_uncertainty_three A₁ A₂ A₃ φ
  have hb2 := weak_buzano_rs_uncertainty_three A₁ A₃ A₂ φ
  have hb3 := weak_buzano_rs_uncertainty_three A₃ A₂ A₁ φ
  rw [norm_mul, norm_complexCovariance_comm A₃ A₂ φ] at hb1
  rw [norm_mul] at hb2
  rw [norm_mul, norm_complexCovariance_comm A₃ A₁ φ] at hb3
  have h01 : 0 ≤ ‖complexCovariance A₁ A₃ φ‖ * ‖complexCovariance A₂ A₃ φ‖ := by positivity
  have h02 : 0 ≤ ‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₂ A₃ φ‖ := by positivity
  have h03 : 0 ≤ ‖complexCovariance A₁ A₃ φ‖ * ‖complexCovariance A₁ A₂ φ‖ := by positivity
  have hs1 : 0 ≤ stdDev A₁ φ := stdDev_nonneg A₁ φ
  have hs2 : 0 ≤ stdDev A₂ φ := stdDev_nonneg A₂ φ
  have hs3 : 0 ≤ stdDev A₃ φ := stdDev_nonneg A₃ φ
  have hr1 : 0 ≤ stdDev A₁ φ * stdDev A₂ φ * stdDev A₃ φ ^ 2 := by positivity
  have hr2 : 0 ≤ stdDev A₁ φ * stdDev A₃ φ * stdDev A₂ φ ^ 2 := by positivity
  have hprod :
      (‖complexCovariance A₁ A₃ φ‖ * ‖complexCovariance A₂ A₃ φ‖) *
          (‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₂ A₃ φ‖) *
          (‖complexCovariance A₁ A₃ φ‖ * ‖complexCovariance A₁ A₂ φ‖) ≤
        (stdDev A₁ φ * stdDev A₂ φ * stdDev A₃ φ ^ 2) *
          (stdDev A₁ φ * stdDev A₃ φ * stdDev A₂ φ ^ 2) *
          (stdDev A₃ φ * stdDev A₂ φ * stdDev A₁ φ ^ 2) :=
    mul_le_mul (mul_le_mul hb1 hb2 h02 hr1) hb3 h03 (mul_nonneg hr1 hr2)
  linarith

/-- Lupu–Schwarz three-observable Robertson–Schrödinger uncertainty relation. -/
theorem lupu_schwarz_rs_uncertainty_three (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
        stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
        stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2 -
        2 * ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ *
          complexCovariance A₁ A₃ φ‖ ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by
  have hls := InnerProductSpace.lupu_schwarz_inequality (𝕜 := ℂ)
    (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ)
  simp only [← complexCovariance_apply, ← stdDev_apply] at hls
  have hcomm :
      ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ * complexCovariance A₃ A₁ φ‖ =
        ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ * complexCovariance A₁ A₃ φ‖ := by
    simp only [norm_mul, norm_complexCovariance_comm A₃ A₁ φ]
  rw [hcomm] at hls
  linarith

/-- Weakened Lupu–Schwarz three-observable Robertson–Schrödinger uncertainty relation. -/
theorem weak_lupu_schwarz_rs_uncertainty_three (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H) :
    (1 / 3 : ℝ) *
        (stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
          stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
          stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2) ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by
  have hw := InnerProductSpace.weak_lupu_schwarz_inequality (𝕜 := ℂ)
    (deviationOp A₁ φ φ) (deviationOp A₂ φ φ) (deviationOp A₃ φ φ)
  simp only [← complexCovariance_apply, ← stdDev_apply] at hw
  linarith

/-- Weakened Lupu–Schwarz three-observable Heisenberg–Robertson uncertainty relation for
symmetric operators, proved with the corrected constant `1 / 12` following from `\label{Lu2a}`
(correcting the printed `1 / 6`; see
`Papers.«arxiv-2604.12410».erratum_weak_lupu_schwarz_hr_factor_one_sixth`). -/
theorem weak_lupu_schwarz_hr_uncertainty_three {A₁ A₂ A₃ : H →ₗ[ℂ] H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric) (hA₃ : A₃.IsSymmetric) (φ : H) :
    (1 / 12 : ℝ) *
        (stdDev A₁ φ ^ 2 * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ ^ 2 +
          stdDev A₂ φ ^ 2 * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ ^ 2 +
          stdDev A₃ φ ^ 2 * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ ^ 2) ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by
  have h23 : (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ ^ 2 ≤
      ‖complexCovariance A₂ A₃ φ‖ ^ 2 := by
    calc
      (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ ^ 2
          = ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖) ^ 2 := by ring
      _ ≤ ‖complexCovariance A₂ A₃ φ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (half_norm_commutatorOp_le_norm_complexCovariance hA₂ hA₃ φ) 2
  have h13 : (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ ^ 2 ≤
      ‖complexCovariance A₃ A₁ φ‖ ^ 2 := by
    rw [norm_complexCovariance_comm A₃ A₁ φ]
    calc
      (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ ^ 2
          = ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖) ^ 2 := by ring
      _ ≤ ‖complexCovariance A₁ A₃ φ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (half_norm_commutatorOp_le_norm_complexCovariance hA₁ hA₃ φ) 2
  have h12 : (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ ^ 2 ≤
      ‖complexCovariance A₁ A₂ φ‖ ^ 2 := by
    calc
      (1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ ^ 2
          = ((1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖) ^ 2 := by ring
      _ ≤ ‖complexCovariance A₁ A₂ φ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (half_norm_commutatorOp_le_norm_complexCovariance hA₁ hA₂ φ) 2
  have ht1 : stdDev A₁ φ ^ 2 * ((1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₂ A₃ φ⟫_ℂ‖ ^ 2) ≤
      stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h23 (sq_nonneg _)
  have ht2 : stdDev A₂ φ ^ 2 * ((1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₃ φ⟫_ℂ‖ ^ 2) ≤
      stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h13 (sq_nonneg _)
  have ht3 : stdDev A₃ φ ^ 2 * ((1 / 4 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ ^ 2) ≤
      stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h12 (sq_nonneg _)
  have hrs := weak_lupu_schwarz_rs_uncertainty_three A₁ A₂ A₃ φ
  linarith

end BuzanoAndLupuSchwarz

section IntelligentStates

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every intelligent state saturates the two-observable Robertson–Schrödinger uncertainty
relation. -/
theorem rs_uncertainty_two_eq_of_isIntelligentState {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (h : IsIntelligentState A₁ A₂ φ) :
    ‖complexCovariance A₁ A₂ φ‖ = stdDev A₁ φ * stdDev A₂ φ := by
  obtain ⟨z, hz⟩ := (isIntelligentState_iff A₁ A₂ φ).mp h
  rw [complexCovariance_apply, stdDev_apply, stdDev_apply, hz, inner_smul_left, norm_mul,
    Complex.norm_conj, norm_smul]
  have hself : ‖⟪deviationOp A₂ φ φ, deviationOp A₂ φ φ⟫_ℂ‖ = ‖deviationOp A₂ φ φ‖ ^ 2 := by
    rw [← complexCovariance_apply, complexCovariance_self, variance_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hself]
  ring

/-- Buzano-type bound when `(A₁, A₂)` saturates the Robertson–Schrödinger inequality:
`‖C_φ(A₁, A₃) C_φ(A₃, A₂)‖ ≤ (Δ_φ A₃)² |C_φ(A₁, A₂)|`. -/
theorem buzano_intelligent_bound {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (heq : ‖complexCovariance A₁ A₂ φ‖ = stdDev A₁ φ * stdDev A₂ φ) :
    ‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ ≤
      stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ := by
  have hb := buzano_rs_uncertainty_three A₁ A₂ A₃ φ
  rw [← heq] at hb
  linarith

/-- Corollary of `buzano_intelligent_bound` for an intelligent state of `(A₁, A₂)`. -/
theorem buzano_intelligent_bound_of_isIntelligentState {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h : IsIntelligentState A₁ A₂ φ) :
    ‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ ≤
      stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ :=
  buzano_intelligent_bound (rs_uncertainty_two_eq_of_isIntelligentState h)

/-- Lupu–Schwarz nonpositive square constraint under Robertson–Schrödinger saturation of
`(A₁, A₂)`: `(Δ_φ A₁ |C_φ(A₂, A₃)| - Δ_φ A₂ |C_φ(A₁, A₃)|)² ≤ 0`. -/
theorem lupu_schwarz_intelligent_sq_nonpos {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (heq : ‖complexCovariance A₁ A₂ φ‖ = stdDev A₁ φ * stdDev A₂ φ) :
    (stdDev A₁ φ * ‖complexCovariance A₂ A₃ φ‖ -
        stdDev A₂ φ * ‖complexCovariance A₁ A₃ φ‖) ^ 2 ≤ 0 := by
  have hls := lupu_schwarz_rs_uncertainty_three A₁ A₂ A₃ φ
  rw [heq, norm_complexCovariance_comm A₃ A₁ φ, norm_mul, norm_mul, heq] at hls
  linarith

/-- Proportionality identity for covariance moduli under Robertson–Schrödinger saturation of
`(A₁, A₂)`: `Δ_φ A₁ |C_φ(A₂, A₃)| = Δ_φ A₂ |C_φ(A₁, A₃)|`. -/
theorem lupu_schwarz_intelligent_eq {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (heq : ‖complexCovariance A₁ A₂ φ‖ = stdDev A₁ φ * stdDev A₂ φ) :
    stdDev A₁ φ * ‖complexCovariance A₂ A₃ φ‖ =
      stdDev A₂ φ * ‖complexCovariance A₁ A₃ φ‖ := by
  have hle := lupu_schwarz_intelligent_sq_nonpos (A₃ := A₃) heq
  have hsq :
      (stdDev A₁ φ * ‖complexCovariance A₂ A₃ φ‖ -
        stdDev A₂ φ * ‖complexCovariance A₁ A₃ φ‖) ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Corollary of `lupu_schwarz_intelligent_sq_nonpos` for an intelligent state of `(A₁, A₂)`. -/
theorem lupu_schwarz_intelligent_sq_nonpos_of_isIntelligentState {A₁ A₂ A₃ : H →ₗ[ℂ] H}
    {φ : H} (h : IsIntelligentState A₁ A₂ φ) :
    (stdDev A₁ φ * ‖complexCovariance A₂ A₃ φ‖ -
        stdDev A₂ φ * ‖complexCovariance A₁ A₃ φ‖) ^ 2 ≤ 0 :=
  lupu_schwarz_intelligent_sq_nonpos (rs_uncertainty_two_eq_of_isIntelligentState h)

/-- Corollary of `lupu_schwarz_intelligent_eq` for an intelligent state of `(A₁, A₂)`. -/
theorem lupu_schwarz_intelligent_eq_of_isIntelligentState {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h : IsIntelligentState A₁ A₂ φ) :
    stdDev A₁ φ * ‖complexCovariance A₂ A₃ φ‖ =
      stdDev A₂ φ * ‖complexCovariance A₁ A₃ φ‖ :=
  lupu_schwarz_intelligent_eq (rs_uncertainty_two_eq_of_isIntelligentState h)

end Seminormed

section Normed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In a normed complex inner product space with positive standard deviations, equality holds in
the two-observable Robertson–Schrödinger uncertainty relation if and only if the state is an
intelligent state for `(A₁, A₂)`. -/
theorem rs_uncertainty_two_eq_iff_isIntelligentState {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) :
    ‖complexCovariance A₁ A₂ φ‖ = stdDev A₁ φ * stdDev A₂ φ ↔
      IsIntelligentState A₁ A₂ φ := by
  rw [← div_eq_one_iff_eq (mul_pos h₁ h₂).ne', ← quantumPearson_apply]
  exact quantumPearson_eq_one_iff_isIntelligentState h₁ h₂

end Normed

end IntelligentStates

end Papers.arxiv_2604_12410
