module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "A turnpike property in an
eigenvalue optimization problem", arXiv:2601.13756 (v1), https://arxiv.org/abs/2601.13756.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_13756.OptimalityAndSensitivities

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Universal Recursion, Hyperbolic Map, Monotonicity, and Sharp Exponential Bounds

Formalizes the transformation of the optimal spectral equation `B(λ̄) v̄ = σ̄ v̄` into the
one-parameter universal recursion `a_{i-1} + a_{i+1} = r̄ a_i^2`, its hyperbolic planar map
formulation `F_s(u, v) = (s u^2 - v, u)` with Jacobian eigenvalues `2 ± √3`, the non-circular
proof chain `a_i < q̄` -> strict concavity -> monotonicity of `λ̄` and `a_i`, uniform bounds on
`r̄` and `q̄`, the double-exponential-index growth lemma for `a_i`, entrywise bounds on `λ̄_i`, and
the repaired elementary exponential lower bound of `remT:Hartman`.

## Main declarations

- **Equal-sensitivity recursion quantities**: `optOmega`, `optMu`, `optMu_eq`, `optZ`,
  `optZ_pos`, `optZ_lt_one`, `optZExt`, `optKappa`, `optKappa_eq`, `optKappa_pos`,
  `optZExt_rec`, `optR`, `optR_eq`, `optR_cube_eq`, `optR_pos`, `optA`, `optA_zero`, `optA_one`,
  `optA_two`, `optA_top`, `optA_pos`, `optA_symm`, `optA_rec`, `optA_three`, `optA_four`,
  `optA_five`, `optR_two_poly`, `optR_three_eq`, `one_lt_optR`, `two_lt_optR_cube`,
  `optLambda_eq_mul_optA`.
- **Hyperbolic map and linearization**: `hyperbolicMap`, `hyperbolicMap_optA`,
  `hyperbolicMap_zero`, `hyperbolicMap_fixed_point`, `hyperbolicJacobian`,
  `hasFDerivAt_hyperbolicMap_fixed_point`, `hyperbolicJacobian_mulVec_stable`,
  `hyperbolicJacobian_mulVec_unstable`.
- **Non-circular monotonicity and parameter bounds**: `optQ`, `optQ_pos`,
  `optLambda_zero_eq_div_optQ_cube`, `four_div_sq_optSigma_eq`, `optA_lt_optQ`,
  `optA_sub_lt_sub`, `strictMonoOn_optA_half`, `optR_lt_sqrt_two`, `sqrt_two_lt_optQ`,
  `strictMono_optLambda_half`, `optLambda_le_mid`, `optLambda_odd_mid_eq`, `optA_mono_odd_even`,
  `optA_pred_lt_succ`, `optLambda_zero_lt_one`, `optR_lt_two_cos_rpow`, `optR_lt_two_rpow`,
  `optQ_gt_cubeRootTwo`, `optQ_le_twoPowTwoThirds`, `optQ_lt_twoPowTwoThirds`.
- **Growth, optimal rate bounds, and repaired Hartman bound**: `optA_growth`,
  `optA_growth_odd_mid`, `optLambda_lt_four_div_sq_sigma`, `optLambda_gt_interior`,
  `optLambda_gt_even_mid`, `optLambda_gt_odd_mid`, `hartman_const_lt`, `optA_hartman_bound`,
  `optA_hartman_zero_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.13756v1`):
- `\label{lemma:sense_eq}`, `\label{eq:all_mui_equal}`: `optOmega`, `optMu`,
  and `optMu_eq`.
- `\label{eq:def_z_i}`, `\label{eq:z_compa}`: `optZ`, `optZExt`, `optKappa`,
  and `optZExt_rec`.
- `\label{eq:simpt}`, and the `n = 2, 3`
  examples: `optR`, `optA`, `optA_symm`, `optA_rec`, `optA_three`, `optA_four`, `optA_five`,
  `optR_two_poly`, `optR_three_eq`, `one_lt_optR`, and `two_lt_optR_cube`.
- `\label{eq:lamb_as_ais}`,
  `\label{eq:uppr_r}`: `optLambda_eq_mul_optA`, `strictMono_optLambda_half`,
  `optA_mono_odd_even`, `optA_pred_lt_succ`, `optLambda_zero_lt_one`, `optR_lt_two_cos_rpow`,
  and `optR_lt_two_rpow`.
- `\label{eq:fmap}`, Jacobian and eigenvalues: `hyperbolicMap`,
  `hyperbolicMap_optA`, `hyperbolicMap_zero`, `hyperbolicMap_fixed_point`, `hyperbolicJacobian`,
  `hasFDerivAt_hyperbolicMap_fixed_point`, `hyperbolicJacobian_mulVec_stable`, and
  `hyperbolicJacobian_mulVec_unstable`.
- `\label{eq:def_qn}`, `\label{lemm:ofgth}`: `optQ`,
  `optA_lt_optQ`, `strictMonoOn_optA_half`, `optQ_gt_cubeRootTwo`, `optQ_lt_twoPowTwoThirds`,
  `optA_growth`, `optLambda_lt_four_div_sq_sigma`, and `optLambda_gt_*`.
- `\label{remT:Hartman}`: `hartman_const_lt`, `optA_hartman_bound`, and
  `optA_hartman_zero_counterexample`.

## Formalization Notes

- In `\label{remT:Hartman}` (`arXiv:2601.13756v1`), the elementary lower bound
  `q̄ > ā_i > q̄ - (2 q̄ ln q̄) (1/2)^i` is stated for `0 ≤ i ≤ ⌊(n+3)/2⌋`. At `i = 0`, we have
  `ā_0 = 0` whereas `q̄ - 2 q̄ ln q̄ = q̄ (1 - 2 ln q̄) ≥ q̄ (1 - (4/3) ln 2) > 0` for all `n ≥ 1`,
  so the lower inequality fails at `i = 0` (`optA_hartman_zero_counterexample`). The bound holds
  all `1 ≤ i ≤ ⌊(n+3)/2⌋` (`optA_hartman_bound`).
- Note also that the strict upper bound `q̄(n) < 2^(2/3)` in `\label{eq:ippet_bounq}` holds for
  `2 ≤ n` (`n > 1`), as stated there (`optQ_lt_twoPowTwoThirds`), with equality `q̄(1) = 2^(2/3)`
  at `n = 1`; the non-strict bound `q̄(n) ≤ 2^(2/3)` and `2 q̄(n) ln q̄(n) < 3/2` hold for all
  `n ≥ 1` (`optQ_le_twoPowTwoThirds`, `hartman_const_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2601_13756

open scoped BigOperators Matrix
open Matrix

/-! ### 1. Equal-Sensitivity Quantities and the Universal Recursion -/

section UniversalRecursionDefs

/-- Optimal inverse-square-root weights `ω̄_i := (λ̄_i)^{-1/2}` for `i : Fin (n + 1)`. -/
noncomputable def optOmega (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (Real.sqrt (optLambda n i))⁻¹

/-- Definitional expansion of `optOmega`. -/
theorem optOmega_def (n : ℕ) (i : Fin (n + 1)) :
    optOmega n i = (Real.sqrt (optLambda n i))⁻¹ := rfl

/-- Evaluation form of `optOmega`. -/
@[simp, grind =] theorem optOmega_apply (n : ℕ) (i : Fin (n + 1)) :
    optOmega n i = (Real.sqrt (optLambda n i))⁻¹ := rfl

/-- Positivity of `optOmega n i`. -/
theorem optOmega_pos (n : ℕ) (i : Fin (n + 1)) : 0 < optOmega n i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (optLambda_pos n i))

private lemma optOmega_eq_rpow (n : ℕ) (i : Fin (n + 1)) :
    optOmega n i = (optLambda n i) ^ (-(1 / 2 : ℝ)) := by
  rw [optOmega_apply, Real.sqrt_eq_rpow, ← Real.rpow_neg (optLambda_pos n i).le]

private lemma optOmega_cube_eq_rpow (n : ℕ) (i : Fin (n + 1)) :
    (optOmega n i) ^ 3 = (optLambda n i) ^ (-(3 / 2 : ℝ)) := by
  rw [optOmega_eq_rpow, ← Real.rpow_natCast ((optLambda n i) ^ (-(1 / 2 : ℝ))) 3,
    ← Real.rpow_mul (optLambda_pos n i).le]
  norm_num

/-- Equal-sensitivity quantity `μ̄_i := v̄_{i+1} v̄_{i+2} ω̄_i^3` (0-indexed). -/
noncomputable def optMu (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩ * (optOmega n i) ^ 3

/-- Definitional expansion of `optMu`. -/
theorem optMu_def (n : ℕ) (i : Fin (n + 1)) :
    optMu n i = optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩ *
      (optOmega n i) ^ 3 := rfl

/-- Positivity of `optMu n i`. -/
theorem optMu_pos (n : ℕ) (i : Fin (n + 1)) : 0 < optMu n i :=
  mul_pos (mul_pos (optPerronVec_pos n _) (optPerronVec_pos n _))
    (pow_pos (optOmega_pos n i) 3)

/-- All `optMu n i` are equal to `optSigma n * (optPerronVec n 0) ^ 2 / optLambda n 0`. -/
theorem optMu_eq (n : ℕ) (i : Fin (n + 1)) :
    optMu n i = optSigma n * (optPerronVec n 0) ^ 2 / optLambda n 0 := by
  have hlag := rfmRateSensitivity_optLambda_eq n i 0
  have hr_pos : 0 < rfmRate n (optLambda n) := rfmRate_pos (optLambda_pos n)
  have hcoeff_pos : 0 < 2 * (rfmRate n (optLambda n)) ^ ((3 : ℝ) / 2) :=
    mul_pos two_pos (Real.rpow_pos_of_pos hr_pos _)
  rw [rfmRateSensitivity_def, rfmRateSensitivity_def] at hlag
  have hmui : optMu n i = optMu n 0 := by
    have hmul : 2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) * optMu n i =
        2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) * optMu n 0 := by
      rw [optMu_def, optMu_def, optOmega_cube_eq_rpow, optOmega_cube_eq_rpow]
      have hlhs : 2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
          (optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩ *
            optLambda n i ^ (-(3 / 2 : ℝ))) =
          (2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
            optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩) *
            optLambda n i ^ (-(3 / 2 : ℝ)) := by ring
      have hrhs : 2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
          (optPerronVec n ⟨(0 : Fin (n + 1)).1, by omega⟩ *
            optPerronVec n ⟨(0 : Fin (n + 1)).1 + 1, by omega⟩ *
            optLambda n 0 ^ (-(3 / 2 : ℝ))) =
          (2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
            optPerronVec n ⟨(0 : Fin (n + 1)).1, by omega⟩ *
            optPerronVec n ⟨(0 : Fin (n + 1)).1 + 1, by omega⟩) *
            optLambda n 0 ^ (-(3 / 2 : ℝ)) := by ring
      change 2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
          (optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩ *
            optLambda n i ^ (-(3 / 2 : ℝ))) =
        2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
          (optPerronVec n ⟨(0 : Fin (n + 1)).1, by omega⟩ *
            optPerronVec n ⟨(0 : Fin (n + 1)).1 + 1, by omega⟩ *
            optLambda n 0 ^ (-(3 / 2 : ℝ)))
      rw [hlhs, hrhs]
      exact hlag
    exact mul_left_cancel₀ hcoeff_pos.ne' hmul
  rw [hmui, optMu_def]
  have hrow0 := mulVec_rfmMatrix_optLambda_apply_zero n
  have hs0 : Real.sqrt (optLambda n 0) ≠ 0 := (Real.sqrt_pos.mpr (optLambda_pos n 0)).ne'
  have hv1 : optPerronVec n ⟨1, by omega⟩ =
      optSigma n * optPerronVec n 0 * Real.sqrt (optLambda n 0) := by
    calc optPerronVec n ⟨1, by omega⟩
        = Real.sqrt (optLambda n 0) * ((Real.sqrt (optLambda n 0))⁻¹ *
            optPerronVec n ⟨1, by omega⟩) := by field_simp [hs0]
      _ = Real.sqrt (optLambda n 0) * (optSigma n * optPerronVec n 0) := by rw [hrow0]
      _ = optSigma n * optPerronVec n 0 * Real.sqrt (optLambda n 0) := by ring
  have h0_eq : (⟨(0 : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext rfl
  have h1_eq : (⟨(0 : Fin (n + 1)).1 + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := Fin.ext rfl
  rw [h0_eq, h1_eq, hv1, optOmega_apply]
  have hsq : Real.sqrt (optLambda n 0) * (Real.sqrt (optLambda n 0))⁻¹ = 1 :=
    mul_inv_cancel₀ hs0
  have hinv_sq : ((Real.sqrt (optLambda n 0))⁻¹) ^ 2 = (optLambda n 0)⁻¹ :=
    by rw [inv_pow, Real.sq_sqrt (optLambda_pos n 0).le]
  calc optPerronVec n 0 * (optSigma n * optPerronVec n 0 * Real.sqrt (optLambda n 0)) *
        ((Real.sqrt (optLambda n 0))⁻¹) ^ 3
      = optSigma n * (optPerronVec n 0) ^ 2 *
          (Real.sqrt (optLambda n 0) * (Real.sqrt (optLambda n 0))⁻¹) *
          ((Real.sqrt (optLambda n 0))⁻¹) ^ 2 := by ring
    _ = optSigma n * (optPerronVec n 0) ^ 2 * 1 * (optLambda n 0)⁻¹ := by rw [hsq, hinv_sq]
    _ = optSigma n * (optPerronVec n 0) ^ 2 / optLambda n 0 := by rw [mul_one, div_eq_mul_inv]

/-- Transformed eigenvector coordinates `z̄_i := v̄_{i-1}^{2/3}` (`i : Fin (n + 2)`). -/
noncomputable def optZ (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  (optPerronVec n i) ^ ((2 : ℝ) / 3)

/-- Definitional expansion of `optZ`. -/
theorem optZ_def (n : ℕ) (i : Fin (n + 2)) :
    optZ n i = (optPerronVec n i) ^ ((2 : ℝ) / 3) := rfl

/-- Strict positivity `0 < optZ n i`. -/
theorem optZ_pos (n : ℕ) (i : Fin (n + 2)) : 0 < optZ n i :=
  Real.rpow_pos_of_pos (optPerronVec_pos n i) _

/-- Strict upper bound `optZ n i < 1`, following from `v̄ ⬝ᵥ v̄ = 1`, `v̄_j > 0`, and `n + 2 ≥ 2`.
-/
theorem optZ_lt_one (n : ℕ) (i : Fin (n + 2)) : optZ n i < 1 := by
  have hj : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases hi : i.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h; change 1 = i.1 at hv; omega
    · exact ⟨0, fun h ↦ hi (congrArg Fin.val h).symm⟩
  obtain ⟨j, hji⟩ := hj
  have hdot : optPerronVec n ⬝ᵥ optPerronVec n = 1 := optPerronVec_dotProduct_self n
  have hsum_ge : (optPerronVec n i) ^ 2 + (optPerronVec n j) ^ 2 ≤
      optPerronVec n ⬝ᵥ optPerronVec n := by
    simp only [dotProduct]
    have hpair : ∑ k ∈ ({i, j} : Finset (Fin (n + 2))), optPerronVec n k * optPerronVec n k ≤
        ∑ k : Fin (n + 2), optPerronVec n k * optPerronVec n k :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_self_nonneg _
    rw [Finset.sum_pair hji.symm, ← sq, ← sq] at hpair; exact hpair
  have hvi_sq_lt : (optPerronVec n i) ^ 2 < 1 := by
    have hj_pos : 0 < (optPerronVec n j) ^ 2 := sq_pos_of_pos (optPerronVec_pos n j)
    linarith
  have hvi_lt : optPerronVec n i < 1 := by nlinarith [optPerronVec_pos n i]
  rw [optZ_def]
  exact Real.rpow_lt_one (optPerronVec_pos n i).le hvi_lt (by norm_num)

/-- Boundary-extended sequence `z̄_i` for `i : ℕ`, taking value `0` at `i = 0` and `i ≥ n + 3`
and `optZ n ⟨i - 1, _⟩` for `1 ≤ i ≤ n + 2`. -/
noncomputable def optZExt (n : ℕ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ n + 2 then optZ n ⟨i - 1, by omega⟩ else 0

/-- Definitional expansion of `optZExt`. -/
theorem optZExt_def (n : ℕ) (i : ℕ) :
    optZExt n i = if h : 1 ≤ i ∧ i ≤ n + 2 then optZ n ⟨i - 1, by omega⟩ else 0 := rfl

@[simp, grind =] theorem optZExt_zero (n : ℕ) : optZExt n 0 = 0 := by simp [optZExt_def]

@[simp, grind =] theorem optZExt_of_le {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) :
    optZExt n i = optZ n ⟨i - 1, by omega⟩ := by
  rw [optZExt_def]; exact dite_eq_left_of_eq_true (eq_true ⟨hi1, hi2⟩)

@[simp, grind =] theorem optZExt_of_gt {n i : ℕ} (hi : n + 3 ≤ i) : optZExt n i = 0 := by
  rw [optZExt_def]; exact dite_eq_right_of_eq_false (eq_false (by omega))

/-- Positivity of `optZExt n i` for `1 ≤ i ≤ n + 2`. -/
theorem optZExt_pos {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) : 0 < optZExt n i := by
  rw [optZExt_of_le hi1 hi2]; exact optZ_pos n _

/-- Strict upper bound `optZExt n i < 1` for all `i : ℕ`. -/
theorem optZExt_lt_one (n i : ℕ) : optZExt n i < 1 := by
  by_cases h : 1 ≤ i ∧ i ≤ n + 2
  · rw [optZExt_of_le h.1 h.2]; exact optZ_lt_one n _
  · rw [optZExt_def, dite_eq_right_of_eq_false (eq_false h)]; exact zero_lt_one

/-- Reflection symmetry `optZExt n (n + 3 - i) = optZExt n i` for `i ≤ n + 3`. -/
theorem optZExt_symm {n i : ℕ} (hi : i ≤ n + 3) : optZExt n (n + 3 - i) = optZExt n i := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hi_top : i = n + 3
    · subst hi_top; simp
    · rw [optZExt_of_le (by omega) (by omega), optZExt_of_le (by omega) (by omega),
        optZ_def, optZ_def]
      have hsub := optPerronVec_sub n ⟨i - 1, by omega⟩
      have heq : (⟨n + 1 - (i - 1), by omega⟩ : Fin (n + 2)) =
          ⟨n + 3 - i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq] at hsub
      rw [hsub]

/-- Recursion scale parameter `κ̄(n) := μ̄_0^{-1/3} * σ̄`. -/
noncomputable def optKappa (n : ℕ) : ℝ :=
  (optMu n 0) ^ (-(1 / 3 : ℝ)) * optSigma n

/-- Definitional expansion of `optKappa`. -/
theorem optKappa_def (n : ℕ) :
    optKappa n = (optMu n 0) ^ (-(1 / 3 : ℝ)) * optSigma n := rfl

/-- Explicit expression `optKappa n = σ̄^{2/3} λ̄_0^{1/3} v̄_0^{-2/3}`. -/
theorem optKappa_eq (n : ℕ) :
    optKappa n = (optSigma n) ^ ((2 : ℝ) / 3) * (optLambda n 0) ^ ((1 : ℝ) / 3) *
      (optPerronVec n 0) ^ (-(2 / 3 : ℝ)) := by
  have hσ := optSigma_pos n
  have hlam0 := optLambda_pos n 0
  have hv := optPerronVec_pos n 0
  rw [optKappa_def, optMu_eq n 0]
  have h1 : (optSigma n * (optPerronVec n 0) ^ 2 / optLambda n 0) ^ (-(1 / 3 : ℝ)) =
      (optSigma n) ^ (-(1 / 3 : ℝ)) * ((optPerronVec n 0) ^ 2) ^ (-(1 / 3 : ℝ)) *
        (optLambda n 0) ^ ((1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, Real.mul_rpow (mul_pos hσ (sq_pos_of_pos hv)).le (inv_pos.mpr hlam0).le,
      Real.mul_rpow hσ.le (sq_nonneg _), Real.inv_rpow hlam0.le,
      Real.rpow_neg hlam0.le, inv_inv]
  have h2 : ((optPerronVec n 0) ^ 2) ^ (-(1 / 3 : ℝ)) = (optPerronVec n 0) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast (optPerronVec n 0) 2, ← Real.rpow_mul hv.le]; norm_num
  have h3 : (optSigma n) ^ (-(1 / 3 : ℝ)) * optSigma n = (optSigma n) ^ ((2 : ℝ) / 3) := by
    conv_lhs => rhs; rw [← Real.rpow_one (optSigma n)]
    rw [← Real.rpow_add hσ]; norm_num
  rw [h1, h2]
  calc (optSigma n) ^ (-(1 / 3 : ℝ)) * (optPerronVec n 0) ^ (-(2 / 3 : ℝ)) *
        (optLambda n 0) ^ ((1 : ℝ) / 3) * optSigma n
      = ((optSigma n) ^ (-(1 / 3 : ℝ)) * optSigma n) * (optLambda n 0) ^ ((1 : ℝ) / 3) *
          (optPerronVec n 0) ^ (-(2 / 3 : ℝ)) := by ring
    _ = (optSigma n) ^ ((2 : ℝ) / 3) * (optLambda n 0) ^ ((1 : ℝ) / 3) *
          (optPerronVec n 0) ^ (-(2 / 3 : ℝ)) := by rw [h3]

/-- Positivity of `optKappa n`. -/
theorem optKappa_pos (n : ℕ) : 0 < optKappa n :=
  mul_pos (Real.rpow_pos_of_pos (optMu_pos n 0) _) (optSigma_pos n)

private lemma optOmega_eq_optMu_div_optZ (n : ℕ) (i : Fin (n + 1)) :
    optOmega n i = (optMu n 0) ^ ((1 : ℝ) / 3) /
      ((optZ n ⟨i.1, by omega⟩) ^ ((1 : ℝ) / 2) *
        (optZ n ⟨i.1 + 1, by omega⟩) ^ ((1 : ℝ) / 2)) := by
  have hμ : optMu n i = optMu n 0 := by rw [optMu_eq n i, optMu_eq n 0]
  have hv1 := optPerronVec_pos n ⟨i.1, by omega⟩
  have hv2 := optPerronVec_pos n ⟨i.1 + 1, by omega⟩
  have hω := optOmega_pos n i
  have hpow : (optOmega n i) ^ 3 = optMu n 0 /
      (optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩) := by
    rw [← hμ, optMu_def]
    have hne : optPerronVec n ⟨i.1, by omega⟩ * optPerronVec n ⟨i.1 + 1, by omega⟩ ≠ 0 :=
      (mul_pos hv1 hv2).ne'
    field_simp
  have hz1 : (optZ n ⟨i.1, by omega⟩) ^ ((1 : ℝ) / 2) =
      (optPerronVec n ⟨i.1, by omega⟩) ^ ((1 : ℝ) / 3) := by
    rw [optZ_def, ← Real.rpow_mul hv1.le]; norm_num
  have hz2 : (optZ n ⟨i.1 + 1, by omega⟩) ^ ((1 : ℝ) / 2) =
      (optPerronVec n ⟨i.1 + 1, by omega⟩) ^ ((1 : ℝ) / 3) := by
    rw [optZ_def, ← Real.rpow_mul hv2.le]; norm_num
  have hc1 : optOmega n i = ((optOmega n i) ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (optOmega n i) 3, ← Real.rpow_mul hω.le]; norm_num
  rw [hc1, hpow, Real.div_rpow (optMu_pos n 0).le (mul_pos hv1 hv2).le,
    Real.mul_rpow hv1.le hv2.le, hz1, hz2]

private lemma optZ_pow_three_halves (n : ℕ) (i : Fin (n + 2)) :
    (optZ n i) ^ ((3 : ℝ) / 2) = optPerronVec n i := by
  rw [optZ_def, ← Real.rpow_mul (optPerronVec_pos n i).le]; norm_num

private lemma optOmega_mul_optPerronVec_eq {n : ℕ} (k : Fin (n + 1)) :
    optOmega n k * optPerronVec n ⟨k.1, by omega⟩ =
      (optMu n 0) ^ ((1 : ℝ) / 3) * (optZ n ⟨k.1 + 1, by omega⟩) ^ (-(1 / 2 : ℝ)) *
        optZ n ⟨k.1, by omega⟩ := by
  rw [optOmega_eq_optMu_div_optZ n k, ← optZ_pow_three_halves n ⟨k.1, by omega⟩]
  set a := optZ n ⟨k.1, by omega⟩
  set b := optZ n ⟨k.1 + 1, by omega⟩
  have ha : 0 < a := optZ_pos n _
  have hb : 0 < b := optZ_pos n _
  have ha_pow : a ^ ((3 : ℝ) / 2) = a * a ^ ((1 : ℝ) / 2) := by
    conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have hb_inv : b ^ (-(1 / 2 : ℝ)) = (b ^ ((1 : ℝ) / 2))⁻¹ := Real.rpow_neg hb.le _
  rw [ha_pow, hb_inv]
  have ha_ne : a ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hb_ne : b ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  field_simp

private lemma optOmega_mul_optPerronVec_succ_eq {n : ℕ} (k : Fin (n + 1)) :
    optOmega n k * optPerronVec n ⟨k.1 + 1, by omega⟩ =
      (optMu n 0) ^ ((1 : ℝ) / 3) * (optZ n ⟨k.1, by omega⟩) ^ (-(1 / 2 : ℝ)) *
        optZ n ⟨k.1 + 1, by omega⟩ := by
  rw [optOmega_eq_optMu_div_optZ n k, ← optZ_pow_three_halves n ⟨k.1 + 1, by omega⟩]
  set a := optZ n ⟨k.1, by omega⟩
  set b := optZ n ⟨k.1 + 1, by omega⟩
  have ha : 0 < a := optZ_pos n _
  have hb : 0 < b := optZ_pos n _
  have hb_pow : b ^ ((3 : ℝ) / 2) = b * b ^ ((1 : ℝ) / 2) := by
    conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one]
  have ha_inv : a ^ (-(1 / 2 : ℝ)) = (a ^ ((1 : ℝ) / 2))⁻¹ := Real.rpow_neg ha.le _
  rw [hb_pow, ha_inv]
  have ha_ne : a ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hb_ne : b ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  field_simp

/-- Universal recursion in `z̄`-coordinates:
`optZExt n (i - 1) + optZExt n (i + 1) = (optZExt n i) ^ 2 * optKappa n` for `1 ≤ i ≤ n + 2`. -/
theorem optZExt_rec {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) :
    optZExt n (i - 1) + optZExt n (i + 1) = (optZExt n i) ^ 2 * optKappa n := by
  have hrow := mulVec_rfmMatrix_optLambda_apply n ⟨i - 1, by omega⟩
  have hμ_pos : 0 < optMu n 0 := optMu_pos n 0
  have hμ_rpow_ne : (optMu n 0) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hμ_pos _).ne'
  have hleft : (if h : 0 < (⟨i - 1, by omega⟩ : Fin (n + 2)).1 then
        (Real.sqrt (optLambda n ⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1 - 1, by omega⟩))⁻¹ *
          optPerronVec n ⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1 - 1, by omega⟩
        else 0) =
      (optMu n 0) ^ ((1 : ℝ) / 3) * (optZExt n i) ^ (-(1 / 2 : ℝ)) * optZExt n (i - 1) := by
    by_cases hi_one : i = 1
    · subst hi_one; simp [optZExt_zero]
    · have hi_gt : 0 < (⟨i - 1, by omega⟩ : Fin (n + 2)).1 := by dsimp; omega
      rw [dite_eq_left_of_eq_true (eq_true hi_gt), optZExt_of_le hi1 hi2]
      have h1 : (⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1 - 1, by omega⟩ : Fin (n + 1)) =
          ⟨i - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1 - 1, by omega⟩ : Fin (n + 2)) =
          ⟨(⟨i - 2, by omega⟩ : Fin (n + 1)).1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2]
      have hm := optOmega_mul_optPerronVec_eq (n := n) ⟨i - 2, by omega⟩
      have ha : (⟨(⟨i - 2, by omega⟩ : Fin (n + 1)).1 + 1, by omega⟩ : Fin (n + 2)) =
          ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb : (⟨(⟨i - 2, by omega⟩ : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) =
          ⟨i - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hb] at hm
      rw [optZExt_of_le (by omega) (by omega)]
      exact hm
  have hright : (if h : (⟨i - 1, by omega⟩ : Fin (n + 2)).1 + 1 < n + 2 then
        (Real.sqrt (optLambda n ⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1, by omega⟩))⁻¹ *
          optPerronVec n ⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1 + 1, h⟩
        else 0) =
      (optMu n 0) ^ ((1 : ℝ) / 3) * (optZExt n i) ^ (-(1 / 2 : ℝ)) * optZExt n (i + 1) := by
    by_cases hi_top : i = n + 2
    · subst hi_top
      have hnot : ¬ ((⟨n + 2 - 1, by omega⟩ : Fin (n + 2)).1 + 1 < n + 2) := by dsimp; omega
      rw [dite_eq_right_of_eq_false (eq_false hnot),
        optZExt_of_gt (n := n) (i := n + 2 + 1) (by omega)]
      ring
    · have hi_lt : (⟨i - 1, by omega⟩ : Fin (n + 2)).1 + 1 < n + 2 := by dsimp; omega
      rw [dite_eq_left_of_eq_true (eq_true hi_lt), optZExt_of_le hi1 hi2]
      have h1 : (⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1, by omega⟩ : Fin (n + 1)) =
          ⟨i - 1, by omega⟩ := Fin.ext rfl
      have h2 : (⟨(⟨i - 1, by omega⟩ : Fin (n + 2)).1 + 1, hi_lt⟩ : Fin (n + 2)) =
          ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2]
      have hm := optOmega_mul_optPerronVec_succ_eq (n := n) ⟨i - 1, by omega⟩
      have ha : (⟨(⟨i - 1, by omega⟩ : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) =
          ⟨i - 1, by omega⟩ := Fin.ext rfl
      have hb : (⟨(⟨i - 1, by omega⟩ : Fin (n + 1)).1 + 1, by omega⟩ : Fin (n + 2)) =
          ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hb] at hm
      rw [optZExt_of_le (by omega) (by omega), ← optOmega_apply]
      exact hm
  have hmid : optSigma n * optPerronVec n ⟨i - 1, by omega⟩ =
      (optMu n 0) ^ ((1 : ℝ) / 3) * (optZExt n i) ^ (-(1 / 2 : ℝ)) *
        ((optZExt n i) ^ 2 * optKappa n) := by
    rw [optZExt_of_le hi1 hi2, ← optZ_pow_three_halves n ⟨i - 1, by omega⟩, optKappa_def]
    set z := optZ n ⟨i - 1, by omega⟩
    have hz : 0 < z := optZ_pos n _
    have hpow : z ^ (-(1 / 2 : ℝ)) * z ^ 2 = z ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]; norm_num
    have hμ_inv : (optMu n 0) ^ ((1 : ℝ) / 3) * (optMu n 0) ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hμ_pos]; norm_num
    calc optSigma n * z ^ ((3 : ℝ) / 2)
        = ((optMu n 0) ^ ((1 : ℝ) / 3) * (optMu n 0) ^ (-(1 / 3 : ℝ))) * optSigma n *
            (z ^ (-(1 / 2 : ℝ)) * z ^ 2) := by rw [hμ_inv, hpow, one_mul]
      _ = (optMu n 0) ^ ((1 : ℝ) / 3) * z ^ (-(1 / 2 : ℝ)) *
            (z ^ 2 * ((optMu n 0) ^ (-(1 / 3 : ℝ)) * optSigma n)) := by ring
  rw [hleft, hright, ← mul_add, hmid] at hrow
  have hz_ne : (optZExt n i) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (optZExt_pos hi1 hi2) _).ne'
  exact mul_left_cancel₀ (mul_ne_zero hμ_rpow_ne hz_ne) hrow

/-- Universal recursion parameter `r̄(n) := κ̄(n) * z̄_1 = σ̄^{2/3} λ̄_0^{1/3}`. -/
noncomputable def optR (n : ℕ) : ℝ :=
  optKappa n * optZExt n 1

/-- Definitional expansion of `optR`. -/
theorem optR_def (n : ℕ) : optR n = optKappa n * optZExt n 1 := rfl

/-- Explicit formula `optR n = (optSigma n) ^ (2 / 3) * (optLambda n 0) ^ (1 / 3)`. -/
theorem optR_eq (n : ℕ) :
    optR n = (optSigma n) ^ ((2 : ℝ) / 3) * (optLambda n 0) ^ ((1 : ℝ) / 3) := by
  have hv := optPerronVec_pos n 0
  rw [optR_def, optKappa_eq, optZExt_of_le (by omega) (by omega), optZ_def]
  have h0 : (⟨1 - 1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext rfl
  rw [h0]
  have hcancel : (optPerronVec n 0) ^ (-(2 / 3 : ℝ)) * (optPerronVec n 0) ^ ((2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hv]; norm_num
  rw [mul_assoc, hcancel, mul_one]

/-- Cube identity `(optR n) ^ 3 = (optSigma n) ^ 2 * optLambda n 0`. -/
theorem optR_cube_eq (n : ℕ) : (optR n) ^ 3 = (optSigma n) ^ 2 * optLambda n 0 := by
  have hσ := optSigma_pos n
  have hlam0 := optLambda_pos n 0
  rw [optR_eq, mul_pow, ← Real.rpow_natCast ((optSigma n) ^ ((2 : ℝ) / 3)) 3,
    ← Real.rpow_natCast ((optLambda n 0) ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul hσ.le, ← Real.rpow_mul hlam0.le]
  norm_num [Real.rpow_one]

/-- Positivity of `optR n`. -/
theorem optR_pos (n : ℕ) : 0 < optR n :=
  mul_pos (optKappa_pos n) (optZExt_pos (by omega) (by omega))

/-- Normalized universal sequence `ā_i := z̄_i / z̄_1` for `i : ℕ`. -/
noncomputable def optA (n : ℕ) (i : ℕ) : ℝ :=
  optZExt n i / optZExt n 1

/-- Definitional expansion of `optA`. -/
theorem optA_def (n : ℕ) (i : ℕ) : optA n i = optZExt n i / optZExt n 1 := rfl

@[simp, grind =] theorem optA_zero (n : ℕ) : optA n 0 = 0 := by
  rw [optA_def, optZExt_zero, zero_div]

@[simp, grind =] theorem optA_one (n : ℕ) : optA n 1 = 1 := by
  rw [optA_def, div_self (optZExt_pos (by omega) (by omega)).ne']

@[simp, grind =] theorem optA_top (n : ℕ) : optA n (n + 3) = 0 := by
  rw [optA_def, optZExt_of_gt le_rfl, zero_div]

@[simp, grind =] theorem optA_of_gt {n i : ℕ} (hi : n + 3 ≤ i) : optA n i = 0 := by
  rw [optA_def, optZExt_of_gt hi, zero_div]

/-- Positivity of `optA n i` for `1 ≤ i ≤ n + 2`. -/
theorem optA_pos {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) : 0 < optA n i :=
  div_pos (optZExt_pos hi1 hi2) (optZExt_pos (by omega) (by omega))

/-- Nonnegativity of `optA n i` for all `i : ℕ`. -/
theorem optA_nonneg (n i : ℕ) : 0 ≤ optA n i := by
  by_cases h : 1 ≤ i ∧ i ≤ n + 2
  · exact (optA_pos h.1 h.2).le
  · rw [optA_def, optZExt_def, dite_eq_right_of_eq_false (eq_false h), zero_div]

/-- Reflection symmetry `optA n (n + 3 - i) = optA n i` for `i ≤ n + 3`. -/
theorem optA_symm {n i : ℕ} (hi : i ≤ n + 3) : optA n (n + 3 - i) = optA n i := by
  rw [optA_def, optA_def, optZExt_symm hi]

/-- Universal three-term recursion:
`optA n (i - 1) + optA n (i + 1) = optR n * (optA n i) ^ 2` for `1 ≤ i ≤ n + 2`. -/
theorem optA_rec {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) :
    optA n (i - 1) + optA n (i + 1) = optR n * (optA n i) ^ 2 := by
  have hz1_pos : 0 < optZExt n 1 := optZExt_pos (by omega) (by omega)
  have hrec := optZExt_rec hi1 hi2
  rw [optA_def, optA_def, optA_def, optR_def]
  have hdiv : (optZExt n (i - 1) + optZExt n (i + 1)) / optZExt n 1 =
      ((optZExt n i) ^ 2 * optKappa n) / optZExt n 1 := congrArg (· / optZExt n 1) hrec
  rw [add_div] at hdiv
  rw [hdiv]
  have hz1_ne : optZExt n 1 ≠ 0 := hz1_pos.ne'
  field_simp

@[simp, grind =] theorem optA_two (n : ℕ) : optA n 2 = optR n := by
  have h := optA_rec (n := n) (i := 1) (by omega) (by omega)
  rw [show (1 : ℕ) - 1 = 0 by rfl, optA_zero, zero_add, optA_one, one_pow, mul_one] at h
  exact h

/-- Explicit polynomial expression `optA n 3 = optR n ^ 3 - 1` for `1 ≤ n`. -/
theorem optA_three {n : ℕ} (hn : 1 ≤ n) : optA n 3 = (optR n) ^ 3 - 1 := by
  have h := optA_rec (n := n) (i := 2) (by omega) (by omega)
  rw [show (2 : ℕ) - 1 = 1 by rfl, optA_one, optA_two] at h; linarith

/-- Explicit polynomial expression `optA n 4 = optR n ^ 7 - 2 * optR n ^ 4` for `2 ≤ n`. -/
theorem optA_four {n : ℕ} (hn : 2 ≤ n) : optA n 4 = (optR n) ^ 7 - 2 * (optR n) ^ 4 := by
  have h := optA_rec (n := n) (i := 3) (by omega) (by omega)
  rw [show (3 : ℕ) - 1 = 2 by rfl, optA_two, optA_three (by omega)] at h; linarith

/-- Explicit polynomial expression
`optA n 5 = optR n ^ 15 - 4 * optR n ^ 12 + 4 * optR n ^ 9 - optR n ^ 3 + 1` for `3 ≤ n`. -/
theorem optA_five {n : ℕ} (hn : 3 ≤ n) :
    optA n 5 = (optR n) ^ 15 - 4 * (optR n) ^ 12 + 4 * (optR n) ^ 9 - (optR n) ^ 3 + 1 := by
  have h := optA_rec (n := n) (i := 4) (by omega) (by omega)
  rw [show (4 : ℕ) - 1 = 3 by rfl, optA_three (by omega), optA_four (by omega)] at h; linarith

/-- Exact cubic equation `optR 2 ^ 3 - optR 2 - 1 = 0` at `n = 2`. -/
theorem optR_two_poly : (optR 2) ^ 3 - optR 2 - 1 = 0 := by
  have hsym := optA_symm (n := 2) (i := 2) (by omega)
  rw [show 2 + 3 - 2 = 3 by rfl, optA_two, optA_three (by omega)] at hsym; linarith

/-- Strict lower bound `1 < optR n` for `1 ≤ n`. -/
theorem one_lt_optR {n : ℕ} (hn : 1 ≤ n) : 1 < optR n := by
  have hpos : 0 < optA n 3 := optA_pos (by omega) (by omega)
  rw [optA_three hn] at hpos
  nlinarith [sq_nonneg (optR n), optR_pos n]

/-- Exact closed form `optR 3 = (1 + √2) ^ (1 / 3)` at `n = 3`. -/
theorem optR_three_eq : optR 3 = (1 + Real.sqrt 2) ^ ((1 : ℝ) / 3) := by
  have hsym := optA_symm (n := 3) (i := 2) (by omega)
  rw [show 3 + 3 - 2 = 4 by rfl, optA_two, optA_four (by omega)] at hsym
  have hfac : optR 3 * ((optR 3) ^ 6 - 2 * (optR 3) ^ 3 - 1) = 0 := by linarith
  have hquad : (optR 3) ^ 6 - 2 * (optR 3) ^ 3 - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (optR_pos 3).ne'
  have hsq : ((optR 3) ^ 3 - 1) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; linarith
  have hpos_sub : 0 < (optR 3) ^ 3 - 1 := by
    have h1 := one_lt_optR (n := 3) (by omega); nlinarith [sq_nonneg (optR 3)]
  have heq_sub : (optR 3) ^ 3 - 1 = Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hcube : (optR 3) ^ 3 = 1 + Real.sqrt 2 := by linarith
  have hr_nonneg : 0 ≤ optR 3 := (optR_pos 3).le
  calc optR 3 = ((optR 3) ^ 3) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (optR 3) 3, ← Real.rpow_mul hr_nonneg]; norm_num
    _ = (1 + Real.sqrt 2) ^ ((1 : ℝ) / 3) := by rw [hcube]

/-- Strict lower bound `2 < (optR n) ^ 3` for `2 ≤ n`. -/
theorem two_lt_optR_cube {n : ℕ} (hn : 2 ≤ n) : 2 < (optR n) ^ 3 := by
  have hpos : 0 < optA n 4 := optA_pos (by omega) (by omega)
  rw [optA_four hn] at hpos
  have hpow4_pos : 0 < (optR n) ^ 4 := pow_pos (optR_pos n) 4
  have hsub : 0 < (optR n) ^ 3 - 2 := by
    have hfac : (optR n) ^ 4 * ((optR n) ^ 3 - 2) = (optR n) ^ 7 - 2 * (optR n) ^ 4 := by ring
    nlinarith
  linarith

/-- Reconstruction of the optimal rates `optLambda n i` from `optA`:
`optLambda n i = (optLambda n 0 / optSigma n) ^ (2 / 3) * optA n (i + 1) * optA n (i + 2)`. -/
theorem optLambda_eq_mul_optA (n : ℕ) (i : Fin (n + 1)) :
    optLambda n i = (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) *
      optA n (i.1 + 1) * optA n (i.1 + 2) := by
  have hlam := optLambda_pos n i
  have hlam0 := optLambda_pos n 0
  have hσ := optSigma_pos n
  have hv0 := optPerronVec_pos n 0
  have hz1_pos : 0 < optZExt n 1 := optZExt_pos (by omega) (by omega)
  have hω_sq : optLambda n i = (optOmega n i) ^ (-2 : ℤ) := by
    rw [optOmega_apply, _root_.inv_zpow, _root_.zpow_neg, zpow_two, inv_inv,
      ← sq, Real.sq_sqrt hlam.le]
  have hω_eq := optOmega_eq_optMu_div_optZ n i
  have hz1 : optZ n ⟨i.1, by omega⟩ = optZExt n (i.1 + 1) := by
    rw [optZExt_of_le (by omega) (by omega)]; rfl
  have hz2 : optZ n ⟨i.1 + 1, by omega⟩ = optZExt n (i.1 + 2) := by
    rw [optZExt_of_le (by omega) (by omega)]; rfl
  rw [hz1, hz2] at hω_eq
  have h1 : optLambda n i = ((optOmega n i)⁻¹) ^ 2 := by
    rw [hω_sq, _root_.zpow_neg, zpow_two, ← sq, inv_pow]
  have hinv_ω : (optOmega n i)⁻¹ =
      (optZExt n (i.1 + 1)) ^ ((1 : ℝ) / 2) * (optZExt n (i.1 + 2)) ^ ((1 : ℝ) / 2) /
        (optMu n 0) ^ ((1 : ℝ) / 3) := by rw [hω_eq, inv_div]
  have hz1_nonneg : 0 ≤ optZExt n (i.1 + 1) := (optZExt_pos (by omega) (by omega)).le
  have hz2_nonneg : 0 ≤ optZExt n (i.1 + 2) := (optZExt_pos (by omega) (by omega)).le
  have hμ_pos : 0 < optMu n 0 := optMu_pos n 0
  have hsq_z1 : ((optZExt n (i.1 + 1)) ^ ((1 : ℝ) / 2)) ^ 2 = optZExt n (i.1 + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz1_nonneg]; norm_num
  have hsq_z2 : ((optZExt n (i.1 + 2)) ^ ((1 : ℝ) / 2)) ^ 2 = optZExt n (i.1 + 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz2_nonneg]; norm_num
  have hsq_μ : ((optMu n 0) ^ ((1 : ℝ) / 3)) ^ 2 = (optMu n 0) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hμ_pos.le]; norm_num
  have hlam_z : optLambda n i =
      (optMu n 0) ^ (-(2 / 3 : ℝ)) * optZExt n (i.1 + 1) * optZExt n (i.1 + 2) := by
    rw [h1, hinv_ω, div_pow, mul_pow, hsq_z1, hsq_z2, hsq_μ, div_eq_mul_inv,
      ← Real.rpow_neg hμ_pos.le]
    ring
  have hz1_val : optZExt n 1 = (optPerronVec n 0) ^ ((2 : ℝ) / 3) := by
    rw [optZExt_of_le (by omega) (by omega), optZ_def]; rfl
  have hpref : (optMu n 0) ^ (-(2 / 3 : ℝ)) * (optZExt n 1) ^ 2 =
      (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) := by
    rw [optMu_eq n 0, hz1_val, ← Real.rpow_natCast ((optPerronVec n 0) ^ ((2 : ℝ) / 3)) 2,
      ← Real.rpow_mul hv0.le]
    have hpow43 : ((2 : ℝ) / 3) * (2 : ℕ) = (4 : ℝ) / 3 := by norm_num
    rw [hpow43]
    have hdiv_pos : 0 < optSigma n * (optPerronVec n 0) ^ 2 / optLambda n 0 :=
      div_pos (mul_pos hσ (sq_pos_of_pos hv0)) hlam0
    rw [Real.rpow_neg hdiv_pos.le, ← Real.inv_rpow hdiv_pos.le, inv_div,
      div_eq_mul_inv (optLambda n 0),
      Real.mul_rpow hlam0.le (inv_pos.mpr (mul_pos hσ (sq_pos_of_pos hv0))).le,
      Real.inv_rpow (mul_pos hσ (sq_pos_of_pos hv0)).le,
      Real.mul_rpow hσ.le (sq_nonneg _),
      ← Real.rpow_natCast (optPerronVec n 0) 2, ← Real.rpow_mul hv0.le,
      show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 3) = (4 : ℝ) / 3 by norm_num, mul_inv]
    have hv_ne : (optPerronVec n 0) ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    calc (optLambda n 0) ^ ((2 : ℝ) / 3) *
          (((optSigma n) ^ ((2 : ℝ) / 3))⁻¹ * ((optPerronVec n 0) ^ ((4 : ℝ) / 3))⁻¹) *
          (optPerronVec n 0) ^ ((4 : ℝ) / 3)
        = (optLambda n 0) ^ ((2 : ℝ) / 3) * ((optSigma n) ^ ((2 : ℝ) / 3))⁻¹ *
            (((optPerronVec n 0) ^ ((4 : ℝ) / 3))⁻¹ * (optPerronVec n 0) ^ ((4 : ℝ) / 3)) := by
            ring
      _ = (optLambda n 0) ^ ((2 : ℝ) / 3) * ((optSigma n) ^ ((2 : ℝ) / 3))⁻¹ * 1 := by
            rw [inv_mul_cancel₀ hv_ne]
      _ = (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) := by
            rw [mul_one, ← Real.inv_rpow hσ.le,
              ← Real.mul_rpow hlam0.le (inv_pos.mpr hσ).le, ← div_eq_mul_inv]
  rw [hlam_z, optA_def, optA_def, ← hpref]
  have hz1_ne : optZExt n 1 ≠ 0 := hz1_pos.ne'
  field_simp

end UniversalRecursionDefs

/-! ### 2. Hyperbolic Map Formulation and Linearization -/

section HyperbolicMap

/-- Planar hyperbolic map `F_s(u, v) := (s * u^2 - v, u)` encoding the universal recursion. -/
def hyperbolicMap (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s * p.1 ^ 2 - p.2, p.1)

/-- Definitional expansion of `hyperbolicMap`. -/
theorem hyperbolicMap_def (s : ℝ) (p : ℝ × ℝ) :
    hyperbolicMap s p = (s * p.1 ^ 2 - p.2, p.1) := rfl

/-- Component evaluation form of `hyperbolicMap`. -/
@[simp, grind =] theorem hyperbolicMap_apply (s u v : ℝ) :
    hyperbolicMap s (u, v) = (s * u ^ 2 - v, u) := rfl

/-- Discrete-time orbit identity for `optA`:
`hyperbolicMap (optR n) (optA n i, optA n (i - 1)) = (optA n (i + 1), optA n i)`
for `1 ≤ i ≤ n + 2`. -/
theorem hyperbolicMap_optA {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) :
    hyperbolicMap (optR n) (optA n i, optA n (i - 1)) = (optA n (i + 1), optA n i) := by
  rw [hyperbolicMap_apply]
  have h := optA_rec hi1 hi2
  ext <;> dsimp
  linarith

/-- Origin fixed point `hyperbolicMap s (0, 0) = (0, 0)`. -/
theorem hyperbolicMap_zero (s : ℝ) : hyperbolicMap s (0, 0) = (0, 0) := by
  simp [hyperbolicMap_apply]

/-- Nontrivial fixed point `hyperbolicMap s (2 / s, 2 / s) = (2 / s, 2 / s)` for `s ≠ 0`. -/
theorem hyperbolicMap_fixed_point {s : ℝ} (hs : s ≠ 0) :
    hyperbolicMap s (2 / s, 2 / s) = (2 / s, 2 / s) := by
  rw [hyperbolicMap_apply]
  ext <;> dsimp
  field_simp; ring

/-- Jacobian matrix `DF_s(2/s, 2/s) = [[4, -1], [1, 0]]` at the nontrivial fixed point. -/
def hyperbolicJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 4 else -1) else (if j = 0 then 1 else 0)

/-- Definitional expansion of `hyperbolicJacobian`. -/
theorem hyperbolicJacobian_def :
    hyperbolicJacobian = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (4 : ℝ) else -1) else (if j = 0 then 1 else 0) := rfl

/-- Entry evaluation lemma for `hyperbolicJacobian`. -/
@[simp, grind =] theorem hyperbolicJacobian_apply (i j : Fin 2) :
    hyperbolicJacobian i j =
      if i = 0 then (if j = 0 then (4 : ℝ) else -1) else (if j = 0 then 1 else 0) := rfl

/-- Action of `hyperbolicJacobian` on `(u, v)` equals `(4 * u - v, u)`. -/
theorem hyperbolicJacobian_mulVec_apply (u v : ℝ) :
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then u else v
    (hyperbolicJacobian *ᵥ w) 0 = 4 * u - v ∧ (hyperbolicJacobian *ᵥ w) 1 = u := by
  constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Fréchet derivative of `hyperbolicMap s` at the nontrivial fixed point `(2 / s, 2 / s)` for
`s ≠ 0`. -/
theorem hasFDerivAt_hyperbolicMap_fixed_point {s : ℝ} (hs : s ≠ 0) :
    HasFDerivAt (hyperbolicMap s)
      (((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (2 / s, 2 / s) := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (2 / s, 2 / s) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / s, 2 / s) :=
    hasFDerivAt_snd
  have hsq0 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      (((2 : ℕ) • (2 / s) ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (2 / s, 2 / s) :=
    hfst.pow 2
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((2 * (2 / s)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (2 / s, 2 / s) := by
    simpa [nsmul_eq_mul] using hsq0
  have hsmul : HasFDerivAt (fun p : ℝ × ℝ ↦ s * p.1 ^ 2)
      (s • ((2 * (2 / s)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (2 / s, 2 / s) :=
    hsq.const_smul s
  have hcoeff : s • ((2 * (2 / s)) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
      (4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [smul_smul]; congr 1; field_simp; norm_num
  rw [hcoeff] at hsmul
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ s * p.1 ^ 2 - p.2)
      ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (2 / s, 2 / s) :=
    hsmul.sub hsnd
  have hprod := hsub.prodMk hfst
  convert hprod using 1
  ext p <;> rfl

/-- Stable eigenvector of `hyperbolicJacobian` with eigenvalue `2 - √3`. -/
theorem hyperbolicJacobian_mulVec_stable :
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2 + Real.sqrt 3
    hyperbolicJacobian *ᵥ v = (2 - Real.sqrt 3) • v := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Unstable eigenvector of `hyperbolicJacobian` with eigenvalue `2 + √3`. -/
theorem hyperbolicJacobian_mulVec_unstable :
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2 - Real.sqrt 3
    hyperbolicJacobian *ᵥ v = (2 + Real.sqrt 3) • v := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end HyperbolicMap

/-! ### 3. Non-Circular Proof Chain: `a_i < q̄`, Concavity, Monotonicity, and Bounds -/

section NonCircularMonotonicityAndBounds

/-- Fixed-point coordinate `q̄(n) := 2 / r̄(n)`. -/
noncomputable def optQ (n : ℕ) : ℝ :=
  2 / optR n

/-- Definitional expansion of `optQ`. -/
theorem optQ_def (n : ℕ) : optQ n = 2 / optR n := rfl

/-- Positivity of `optQ n`. -/
theorem optQ_pos (n : ℕ) : 0 < optQ n :=
  div_pos two_pos (optR_pos n)

/-- Expression `optLambda n 0 = 8 / (optSigma n ^ 2 * optQ n ^ 3)`. -/
theorem optLambda_zero_eq_div_optQ_cube (n : ℕ) :
    optLambda n 0 = 8 / ((optSigma n) ^ 2 * (optQ n) ^ 3) := by
  have hσ := (optSigma_pos n).ne'
  have hr := (optR_pos n).ne'
  have hcube := optR_cube_eq n
  rw [optQ_def]; field_simp; nlinarith

/-- Identity `4 / optSigma n ^ 2 = (optLambda n 0 / optSigma n) ^ (2 / 3) * optQ n ^ 2`. -/
theorem four_div_sq_optSigma_eq (n : ℕ) :
    4 / (optSigma n) ^ 2 = (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) * (optQ n) ^ 2 := by
  have hσ := optSigma_pos n
  have hlam0 := optLambda_pos n 0
  have hq : optQ n = 2 / ((optSigma n) ^ ((2 : ℝ) / 3) * (optLambda n 0) ^ ((1 : ℝ) / 3)) := by
    rw [optQ_def, optR_eq]
  rw [hq, div_pow, mul_pow,
    ← Real.rpow_natCast ((optSigma n) ^ ((2 : ℝ) / 3)) 2,
    ← Real.rpow_natCast ((optLambda n 0) ^ ((1 : ℝ) / 3)) 2,
    ← Real.rpow_mul hσ.le, ← Real.rpow_mul hlam0.le]
  have h43 : ((2 : ℝ) / 3) * (2 : ℕ) = (4 : ℝ) / 3 := by norm_num
  have h23 : ((1 : ℝ) / 3) * (2 : ℕ) = (2 : ℝ) / 3 := by norm_num
  rw [h43, h23, Real.div_rpow hlam0.le hσ.le]
  have hσ43_ne : (optSigma n) ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  have hσ23_ne : (optSigma n) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  have hlam23_ne : (optLambda n 0) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  have hσ_pow : (optSigma n) ^ ((4 : ℝ) / 3) * (optSigma n) ^ ((2 : ℝ) / 3) = (optSigma n) ^ 2 := by
    rw [← Real.rpow_add hσ]; norm_num [Real.rpow_natCast]
  calc 4 / (optSigma n) ^ 2
      = 4 / ((optSigma n) ^ ((4 : ℝ) / 3) * (optSigma n) ^ ((2 : ℝ) / 3)) := by rw [hσ_pow]
    _ = ((optLambda n 0) ^ ((2 : ℝ) / 3) / (optSigma n) ^ ((2 : ℝ) / 3)) *
          ((2 : ℝ) ^ 2 / ((optSigma n) ^ ((4 : ℝ) / 3) * (optLambda n 0) ^ ((2 : ℝ) / 3))) := by
          field_simp [hσ43_ne, hσ23_ne, hlam23_ne]; ring

/-- Non-circular strict upper bound `optA n i < optQ n` for all `i ≤ n + 3`. -/
theorem optA_lt_optQ (n : ℕ) (i : ℕ) (hi : i ≤ n + 3) : optA n i < optQ n := by
  classical
  by_contra hnot
  have hex : ∃ m, optQ n ≤ optA n m ∧ m ≤ n + 3 := ⟨i, le_of_not_gt hnot, hi⟩
  let l : ℕ := Nat.find hex
  have hl_spec : optQ n ≤ optA n l ∧ l ≤ n + 3 := Nat.find_spec hex
  have hl_pos : 0 < l := by
    by_contra hl0
    have hl_eq : l = 0 := by omega
    have hq_le := hl_spec.1
    rw [hl_eq, optA_zero] at hq_le
    linarith [optQ_pos n]
  have hprev_lt : optA n (l - 1) < optQ n := by
    by_contra hge
    exact Nat.find_min hex (show l - 1 < l by omega) ⟨le_of_not_gt hge, by omega⟩
  have hstep : ∀ k, l ≤ k → k ≤ n + 3 → optQ n ≤ optA n k ∧ optA n (k - 1) < optA n k := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact ⟨hl_spec.1, hprev_lt.trans_le hl_spec.1⟩
    | succ m hm ih =>
      obtain ⟨hm_ge, _⟩ := ih (by omega)
      have hrec := optA_rec (n := n) (i := m) (by omega) (by omega)
      have hr_pos := optR_pos n
      have hqm : optR n * optQ n = 2 := by rw [optQ_def]; field_simp [hr_pos.ne']
      have hprod : 2 * optA n m ≤ optR n * (optA n m) ^ 2 := by
        calc 2 * optA n m = (optR n * optQ n) * optA n m := by rw [hqm]
          _ = optR n * (optQ n * optA n m) := by ring
          _ ≤ optR n * (optA n m * optA n m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_ge (optA_nonneg n m))
              hr_pos.le
          _ = optR n * (optA n m) ^ 2 := by ring
      have hnext_gt : optA n m < optA n (m + 1) := by linarith
      exact ⟨hm_ge.trans hnext_gt.le, by simpa using hnext_gt⟩
  have htop := hstep (n + 3) hl_spec.2 le_rfl
  rw [optA_top] at htop
  linarith [optQ_pos n, htop.1]

/-- Strict discrete concavity of `optA n`:
`optA n (i + 1) - optA n i < optA n i - optA n (i - 1)` for `1 ≤ i ≤ n + 2`. -/
theorem optA_sub_lt_sub {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 2) :
    optA n (i + 1) - optA n i < optA n i - optA n (i - 1) := by
  have hrec := optA_rec hi1 hi2
  have hlt_q : optA n i < optQ n := optA_lt_optQ n i (by omega)
  have hpos : 0 < optA n i := optA_pos hi1 hi2
  have hr_pos := optR_pos n
  have hrq : optR n * optQ n = 2 := by rw [optQ_def]; field_simp [hr_pos.ne']
  have hsq : optR n * (optA n i) ^ 2 < 2 * optA n i := by
    calc optR n * (optA n i) ^ 2 = optR n * (optA n i * optA n i) := by ring
      _ < optR n * (optQ n * optA n i) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt_q hpos) hr_pos
      _ = (optR n * optQ n) * optA n i := by ring
      _ = 2 * optA n i := by rw [hrq]
  linarith

/-- Strict monotonicity of `optA n` on `[0, (n + 3) / 2]` via strict concavity and reflection
symmetry. -/
theorem strictMonoOn_optA_half (n : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ (n + 3) / 2) :
    optA n i < optA n j := by
  have hstep : ∀ k, k < (n + 3) / 2 → optA n k < optA n (k + 1) := by
    have hmid_step : optA n ((n + 3) / 2 - 1) < optA n ((n + 3) / 2) := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [show (2 * m + 3) / 2 = m + 1 by omega]
        by_contra hnot
        have hle : optA (2 * m) (m + 1) ≤ optA (2 * m) m := le_of_not_gt hnot
        have hsym : optA (2 * m) (m + 2) = optA (2 * m) (m + 1) := by
          have hs := optA_symm (n := 2 * m) (i := m + 1) (by omega)
          rwa [show 2 * m + 3 - (m + 1) = m + 2 by omega] at hs
        have hsub := optA_sub_lt_sub (n := 2 * m) (i := m + 1) (by omega) (by omega)
        rw [hsym, show m + 1 - 1 = m by omega, sub_self] at hsub
        linarith
      · rw [show (2 * m + 1 + 3) / 2 = m + 2 by omega]
        by_contra hnot
        have hle : optA (2 * m + 1) (m + 2) ≤ optA (2 * m + 1) (m + 1) := le_of_not_gt hnot
        have hsym : optA (2 * m + 1) (m + 3) = optA (2 * m + 1) (m + 1) := by
          have hs := optA_symm (n := 2 * m + 1) (i := m + 1) (by omega)
          rwa [show 2 * m + 1 + 3 - (m + 1) = m + 3 by omega] at hs
        have hsub := optA_sub_lt_sub (n := 2 * m + 1) (i := m + 2) (by omega) (by omega)
        rw [hsym, show m + 2 - 1 = m + 1 by omega] at hsub
        linarith
    have hback : ∀ d, d ≤ (n + 3) / 2 - 1 →
        optA n ((n + 3) / 2 - 1 - d) < optA n ((n + 3) / 2 - d) := by
      intro d hd
      induction d with
      | zero => simpa using hmid_step
      | succ d ih =>
        have hnext := ih (by omega)
        set k := (n + 3) / 2 - 1 - d
        have hsub := optA_sub_lt_sub (n := n) (i := k) (by dsimp [k]; omega) (by dsimp [k]; omega)
        rw [show k + 1 = (n + 3) / 2 - d by dsimp [k]; omega] at hsub
        rw [← show k - 1 = (n + 3) / 2 - 1 - (d + 1) by dsimp [k]; omega,
          ← show k = (n + 3) / 2 - (d + 1) by dsimp [k]; omega]
        linarith
    intro k hk
    have h := hback ((n + 3) / 2 - 1 - k) (by omega)
    rwa [show (n + 3) / 2 - 1 - ((n + 3) / 2 - 1 - k) = k by omega,
      show (n + 3) / 2 - ((n + 3) / 2 - 1 - k) = k + 1 by omega] at h
  have hle_j : ∀ m, i < m → m ≤ (n + 3) / 2 → optA n i < optA n m := by
    intro m him hm
    induction m, him using Nat.le_induction with
    | base => exact hstep i (by omega)
    | succ m _ ih => exact (ih (by omega)).trans (hstep m (by omega))
  exact hle_j j hij hj

/-- Strict upper bound `optR n < √2` for `1 ≤ n`. -/
theorem optR_lt_sqrt_two {n : ℕ} (hn : 1 ≤ n) : optR n < Real.sqrt 2 := by
  have hlt := optA_lt_optQ n 2 (by omega)
  rw [optA_two, optQ_def] at hlt
  have hr_pos := optR_pos n
  have hsq : (optR n) ^ 2 < (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have := (lt_div_iff₀ hr_pos).mp hlt
    nlinarith
  nlinarith [Real.sqrt_nonneg 2]

/-- Strict lower bound `√2 < optQ n` for `1 ≤ n`. -/
theorem sqrt_two_lt_optQ {n : ℕ} (hn : 1 ≤ n) : Real.sqrt 2 < optQ n := by
  have hr_lt := optR_lt_sqrt_two hn
  have hr_pos := optR_pos n
  rw [optQ_def, lt_div_iff₀ hr_pos]
  calc Real.sqrt 2 * optR n < Real.sqrt 2 * Real.sqrt 2 :=
        mul_lt_mul_of_pos_left hr_lt (Real.sqrt_pos.mpr (by norm_num))
    _ = 2 := Real.mul_self_sqrt (by norm_num)

/-- Strict monotonicity of the optimal rates `optLambda n` on `[0, n / 2]`. -/
theorem strictMono_optLambda_half {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) (hj : j.1 ≤ n / 2) :
    optLambda n i < optLambda n j := by
  have hstep : ∀ (k : ℕ) (_ : k < n / 2),
      optLambda n ⟨k, by omega⟩ < optLambda n ⟨k + 1, by omega⟩ := by
    intro k hk
    have hk1 : k < n + 1 := by omega
    have hk2 : k + 1 < n + 1 := by omega
    rw [optLambda_eq_mul_optA n ⟨k, hk1⟩, optLambda_eq_mul_optA n ⟨k + 1, hk2⟩]
    change (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) * optA n (k + 1) * optA n (k + 2) <
      (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) * optA n (k + 1 + 1) * optA n (k + 1 + 2)
    have hcoeff : 0 < (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (div_pos (optLambda_pos n 0) (optSigma_pos n)) _
    have ha_pos : 0 < optA n (k + 2) := optA_pos (by omega) (by omega)
    have hlt : optA n (k + 1) < optA n (k + 3) := by
      by_cases hlast : k + 3 ≤ (n + 3) / 2
      · exact strictMonoOn_optA_half n (by omega) hlast
      · have hsym : optA n (k + 3) = optA n (k + 2) := by
          have hs := optA_symm (n := n) (i := k + 2) (by omega)
          rwa [show n + 3 - (k + 2) = k + 3 by omega] at hs
        rw [hsym]
        exact strictMonoOn_optA_half n (by omega) (by omega)
    calc (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) * optA n (k + 1) * optA n (k + 2)
        < (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) * optA n (k + 3) * optA n (k + 2) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hcoeff) ha_pos
      _ = (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) * optA n (k + 1 + 1) *
            optA n (k + 1 + 2) := by ring
  have hind : ∀ (d : ℕ) (_ : 0 < d) (_ : i.1 + d ≤ n / 2),
      optLambda n i < optLambda n ⟨i.1 + d, by omega⟩ := by
    intro d hpos hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        have h := hstep i.1 (by omega)
        rwa [show (⟨i.1, by omega⟩ : Fin (n + 1)) = i from rfl] at h
      · exact (ih (by omega) (by omega)).trans (hstep (i.1 + d) (by omega))
  have hij_val : i.1 < j.1 := hij
  have hj_le : j.1 ≤ n / 2 := hj
  have h := hind (j.1 - i.1) (by omega) (by omega)
  rwa [show (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 1)) = j from Fin.ext (by dsimp; omega)] at h

/-- Every optimal rate is at most the midpoint rate `optLambda n ⟨n / 2, _⟩`. -/
theorem optLambda_le_mid (n : ℕ) (i : Fin (n + 1)) :
    optLambda n i ≤ optLambda n ⟨n / 2, by omega⟩ := by
  by_cases hi : i.1 ≤ n / 2
  · rcases eq_or_lt_of_le hi with heq | hlt
    · rw [show i = ⟨n / 2, by omega⟩ from Fin.ext heq]
    · exact (strictMono_optLambda_half (i := i) (j := ⟨n / 2, by omega⟩) hlt le_rfl).le
  · rw [← optLambda_sub n i]
    have hsub_le : n - i.1 ≤ n / 2 := by omega
    rcases eq_or_lt_of_le hsub_le with heq | hlt
    · rw [show (⟨n - i.1, by omega⟩ : Fin (n + 1)) = ⟨n / 2, by omega⟩ from Fin.ext heq]
    · exact (strictMono_optLambda_half (i := ⟨n - i.1, by omega⟩) (j := ⟨n / 2, by omega⟩)
        hlt le_rfl).le

/-- Symmetry at the midpoint for odd `n = 2 * k + 1`. -/
theorem optLambda_odd_mid_eq (k : ℕ) :
    optLambda (2 * k + 1) ⟨k, by omega⟩ = optLambda (2 * k + 1) ⟨k + 1, by omega⟩ := by
  have h := optLambda_sub (2 * k + 1) ⟨k, by omega⟩
  rw [show (⟨2 * k + 1 - (⟨k, by omega⟩ : Fin (2 * k + 2)).1, by omega⟩ : Fin (2 * k + 2)) =
    ⟨k + 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  exact h.symm

/-- Monotonicity of `optA n` along odd and even index subsequences up to `n / 2 + 2`
(capturing both `n = 4k, 4k + 1` and `n = 4k + 2, 4k + 3`). -/
theorem optA_mono_odd_even (n : ℕ) {i j : ℕ} (hij : i < j)
    (hpar : i % 2 = j % 2) (hj : j ≤ n / 2 + 2) : optA n i < optA n j := by
  by_cases hj_half : j ≤ (n + 3) / 2
  · exact strictMonoOn_optA_half n hij hj_half
  · have hsym : optA n j = optA n (n / 2 + 1) := by
      have hs := optA_symm (n := n) (i := n / 2 + 1) (by omega)
      rwa [show n + 3 - (n / 2 + 1) = j by omega] at hs
    rw [hsym]
    exact strictMonoOn_optA_half n (by omega) (by omega)

/-- Strict inequality `optA n (i - 1) < optA n (i + 1)` for `1 ≤ i ≤ n / 2 + 1`. -/
theorem optA_pred_lt_succ {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n / 2 + 1) :
    optA n (i - 1) < optA n (i + 1) := by
  by_cases hi_one : i = 1
  · subst hi_one; rw [show (1 : ℕ) - 1 = 0 by rfl, optA_zero, optA_two]; exact optR_pos n
  · exact optA_mono_odd_even n (by omega) (by omega) (by omega)

/-- Strict upper bound `optLambda n 0 < 1` for `2 ≤ n`. -/
theorem optLambda_zero_lt_one {n : ℕ} (hn : 2 ≤ n) : optLambda n 0 < 1 := by
  by_contra hnot
  have hge : 1 ≤ optLambda n 0 := le_of_not_gt hnot
  have hall_ge : ∀ i : Fin (n + 1), 1 ≤ optLambda n i := by
    intro i
    by_cases hi : i.1 ≤ n / 2
    · by_cases hi0 : i.1 = 0
      · rwa [show i = 0 from Fin.ext hi0]
      · have hlt_i : (0 : Fin (n + 1)) < i := by
          change (0 : Fin (n + 1)).1 < i.1; rw [Fin.val_zero]; omega
        exact hge.trans (strictMono_optLambda_half (i := 0) (j := i) hlt_i hi).le
    · rw [← optLambda_sub n i]
      by_cases hsub0 : n - i.1 = 0
      · rwa [show (⟨n - i.1, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext hsub0]
      · have hlt_sub : (0 : Fin (n + 1)) < ⟨n - i.1, by omega⟩ := by
          change (0 : Fin (n + 1)).1 < n - i.1; rw [Fin.val_zero]; omega
        exact hge.trans (strictMono_optLambda_half (i := 0) (j := ⟨n - i.1, by omega⟩)
          hlt_sub (by dsimp; omega)).le
  have hsum : ∑ i : Fin (n + 1), optLambda n i = (n : ℝ) + 1 := sum_optLambda_eq n
  have hdiff_nn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ optLambda n i - 1 := fun i _ ↦
    sub_nonneg.mpr (hall_ge i)
  have hdiff_sum : ∑ i : Fin (n + 1), (optLambda n i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum
  have heq_ones : optLambda n = allOnesVec (n + 1) := by
    ext i; rw [allOnesVec_apply]; linarith [hzero i (Finset.mem_univ i)]
  exact allOnes_not_isOptimalLambda hn (heq_ones ▸ optLambda_spec n)

/-- Sharp upper bound `optR n < (2 * cos (π / (n + 3))) ^ (2 / 3)` for `2 ≤ n`. -/
theorem optR_lt_two_cos_rpow {n : ℕ} (hn : 2 ≤ n) :
    optR n < (2 * Real.cos (Real.pi / (n + 3))) ^ ((2 : ℝ) / 3) := by
  have hσ_pos := optSigma_pos n
  have hσ_lt := optSigma_lt_allOnes hn
  have hlam0_pos := optLambda_pos n 0
  have hlam0_lt := optLambda_zero_lt_one hn
  have hr_lt_σ : optR n < (optSigma n) ^ ((2 : ℝ) / 3) := by
    rw [optR_eq]
    exact mul_lt_of_lt_one_right (Real.rpow_pos_of_pos hσ_pos _)
      (Real.rpow_lt_one hlam0_pos.le hlam0_lt (by norm_num))
  exact hr_lt_σ.trans (Real.rpow_lt_rpow hσ_pos.le hσ_lt (by norm_num))

private lemma optR_one_eq : optR 1 = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [optR_eq, optSigma_one_eq, optLambda_one_eq, allOnesVec_apply, Real.one_rpow, mul_one,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Uniform upper bound `optR n < 2 ^ (2 / 3)` for `1 ≤ n`. -/
theorem optR_lt_two_rpow {n : ℕ} (hn : 1 ≤ n) : optR n < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  by_cases hn1 : n = 1
  · subst hn1; rw [optR_one_eq]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  · have hn2 : 2 ≤ n := by omega
    have hlt := optR_lt_two_cos_rpow hn2
    have hcos_lt : 2 * Real.cos (Real.pi / (n + 3)) < 2 := by
      have harg_pos : 0 < Real.pi / ((n : ℝ) + 3) := by positivity
      have harg_lt : Real.pi / ((n : ℝ) + 3) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]; exact lt_mul_of_one_lt_right Real.pi_pos (by linarith)
      have hcos : Real.cos (Real.pi / ((n : ℝ) + 3)) < 1 := by
        simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨harg_pos.le, harg_lt.le⟩ harg_pos
      linarith
    have hcos_pos : 0 < 2 * Real.cos (Real.pi / (n + 3)) :=
      (optSigma_pos n).trans (optSigma_lt_allOnes hn2)
    exact hlt.trans (Real.rpow_lt_rpow hcos_pos.le hcos_lt (by norm_num))

/-- Strict lower bound `2 ^ (1 / 3) < optQ n` for `2 ≤ n`. -/
theorem optQ_gt_cubeRootTwo {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ ((1 : ℝ) / 3) < optQ n := by
  have hr_lt := optR_lt_two_rpow (by omega : 1 ≤ n)
  have hr_pos := optR_pos n
  rw [optQ_def, lt_div_iff₀ hr_pos]
  calc (2 : ℝ) ^ ((1 : ℝ) / 3) * optR n
      < (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) :=
        mul_lt_mul_of_pos_left hr_lt (Real.rpow_pos_of_pos (by norm_num) _)
    _ = 2 := by rw [← Real.rpow_add (by norm_num)]; norm_num

/-- Exact value `optQ 1 = 2 ^ (2 / 3)` at `n = 1`. -/
theorem optQ_one_eq : optQ 1 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [optQ_def, optR_one_eq]
  have hprod : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hr_ne : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  exact (eq_div_of_mul_eq hr_ne hprod).symm

private lemma cubeRootTwo_lt_optR {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ ((1 : ℝ) / 3) < optR n := by
  have hr3 := two_lt_optR_cube hn
  have hr_pos := optR_pos n
  calc (2 : ℝ) ^ ((1 : ℝ) / 3) < ((optR n) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by norm_num) hr3 (by norm_num)
    _ = optR n := by
        rw [← Real.rpow_natCast (optR n) 3, ← Real.rpow_mul hr_pos.le]; norm_num

/-- Non-strict upper bound `optQ n ≤ 2 ^ (2 / 3)` for all `1 ≤ n`. -/
theorem optQ_le_twoPowTwoThirds {n : ℕ} (hn : 1 ≤ n) : optQ n ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  by_cases hn1 : n = 1
  · subst hn1; exact optQ_one_eq.le
  · have hr_gt := cubeRootTwo_lt_optR (by omega : 2 ≤ n)
    rw [optQ_def, div_le_iff₀ (optR_pos n)]
    calc (2 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * optR n :=
          mul_le_mul_of_nonneg_left hr_gt.le (Real.rpow_pos_of_pos (by norm_num) _).le

/-- Strict upper bound `optQ n < 2 ^ (2 / 3)` for `2 ≤ n`. -/
theorem optQ_lt_twoPowTwoThirds {n : ℕ} (hn : 2 ≤ n) : optQ n < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hr_gt := cubeRootTwo_lt_optR hn
  rw [optQ_def, div_lt_iff₀ (optR_pos n)]
  calc (2 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
    _ < (2 : ℝ) ^ ((2 : ℝ) / 3) * optR n :=
        mul_lt_mul_of_pos_left hr_gt (Real.rpow_pos_of_pos (by norm_num) _)

end NonCircularMonotonicityAndBounds

/-! ### 4. Growth Estimate, Optimal Rate Bounds, and Repaired Hartman Bound -/

section GrowthAndHartman

private lemma optQ_mul_optA_pred_lt_sq {n k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ n / 2 + 1) :
    optQ n * optA n (k - 1) < (optA n k) ^ 2 := by
  have hrec := optA_rec (n := n) (i := k) (by omega) (by omega)
  have hlt := optA_pred_lt_succ (n := n) (i := k) (by omega) hk2
  have hr_pos := optR_pos n
  have hrq : optR n * optQ n = 2 := by rw [optQ_def]; field_simp [hr_pos.ne']
  have h2a : 2 * optA n (k - 1) < optR n * (optA n k) ^ 2 := by linarith
  have h1 : optR n * (optQ n * optA n (k - 1)) < optR n * (optA n k) ^ 2 := by
    calc optR n * (optQ n * optA n (k - 1))
        = (optR n * optQ n) * optA n (k - 1) := by ring
      _ = 2 * optA n (k - 1) := by rw [hrq]
      _ < optR n * (optA n k) ^ 2 := h2a
  exact lt_of_mul_lt_mul_left h1 hr_pos.le

private lemma optA_growth_step_of_mul_lt {n j : ℕ} (hj2 : j ≤ n)
    (hih : (optQ n) ^ ((2 ^ j - 1 : ℝ) / 2 ^ j) < optA n (j + 1))
    (hmul : optQ n * optA n (j + 1) < (optA n (j + 2)) ^ 2) :
    (optQ n) ^ ((2 ^ (j + 1) - 1 : ℝ) / 2 ^ (j + 1)) < optA n (j + 2) := by
  have hq_pos := optQ_pos n
  have hpow_step : (optQ n) ^ ((2 ^ (j + 1) - 1 : ℝ) / 2 ^ j) < (optA n (j + 2)) ^ 2 := by
    have hexp : 1 + (2 ^ j - 1 : ℝ) / 2 ^ j = (2 ^ (j + 1) - 1 : ℝ) / 2 ^ j := by
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      rw [pow_succ]; field_simp; ring
    calc (optQ n) ^ ((2 ^ (j + 1) - 1 : ℝ) / 2 ^ j)
        = optQ n * (optQ n) ^ ((2 ^ j - 1 : ℝ) / 2 ^ j) := by
          rw [← hexp, Real.rpow_add hq_pos, Real.rpow_one]
      _ < optQ n * optA n (j + 1) := mul_lt_mul_of_pos_left hih hq_pos
      _ < (optA n (j + 2)) ^ 2 := hmul
  have ha_pos := optA_pos (n := n) (i := j + 2) (by omega) (by omega)
  calc (optQ n) ^ ((2 ^ (j + 1) - 1 : ℝ) / 2 ^ (j + 1))
      = ((optQ n) ^ ((2 ^ (j + 1) - 1 : ℝ) / 2 ^ j)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul hq_pos.le]; congr 1; rw [pow_succ]; ring
    _ < ((optA n (j + 2)) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hq_pos _).le hpow_step (by norm_num)
    _ = optA n (j + 2) := by
        rw [← Real.rpow_natCast (optA n (j + 2)) 2, ← Real.rpow_mul ha_pos.le]; norm_num

/-- Growth lower bound `optQ n ^ ((2 ^ i - 1) / 2 ^ i) < optA n (i + 1)` for `1 ≤ i ≤ n / 2`
(when `2 ≤ n`; vacuously true at `n = 1`). -/
theorem optA_growth {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n / 2) :
    (optQ n) ^ ((2 ^ i - 1 : ℝ) / 2 ^ i) < optA n (i + 1) := by
  have hn2 : 2 ≤ n := by omega
  have hq_pos := optQ_pos n
  induction i, hi1 using Nat.le_induction with
  | base =>
    rw [pow_one, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, optA_two]
    have hr3 := two_lt_optR_cube hn2
    have hr_pos := optR_pos n
    have hq_lt_r2 : optQ n < (optR n) ^ 2 := by
      rw [optQ_def, div_lt_iff₀ hr_pos]; linarith
    calc (optQ n) ^ ((1 : ℝ) / 2) < ((optR n) ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_lt_rpow hq_pos.le hq_lt_r2 (by norm_num)
      _ = optR n := by
          rw [← Real.rpow_natCast (optR n) 2, ← Real.rpow_mul hr_pos.le]; norm_num
  | succ m hm ih =>
    have hmul := optQ_mul_optA_pred_lt_sq (n := n) (k := m + 2) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hmul
    exact optA_growth_step_of_mul_lt (by omega) (ih (by omega)) hmul

/-- Odd-midpoint extension of `optA_growth`: for odd `2 ≤ n`,
`optQ n ^ ((2 ^ (n / 2 + 1) - 1) / 2 ^ (n / 2 + 1)) < optA n (n / 2 + 2)`. -/
theorem optA_growth_odd_mid {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2 + 1)) < optA n (n / 2 + 2) := by
  have hq_pos := optQ_pos n
  have hih := optA_growth (by omega : 1 ≤ n) (i := n / 2) (by omega) le_rfl
  have hsym : optA n (n / 2 + 3) = optA n (n / 2 + 1) := by
    have hs := optA_symm (n := n) (i := n / 2 + 1) (by omega)
    rwa [show n + 3 - (n / 2 + 1) = n / 2 + 3 by omega] at hs
  have hrec := optA_rec (n := n) (i := n / 2 + 2) (by omega) (by omega)
  rw [show n / 2 + 2 - 1 = n / 2 + 1 by omega, show n / 2 + 2 + 1 = n / 2 + 3 by omega,
    hsym] at hrec
  have hr_pos := optR_pos n
  have hq_mul : optQ n * optA n (n / 2 + 1) = (optA n (n / 2 + 2)) ^ 2 := by
    rw [optQ_def]
    have h2 : 2 * optA n (n / 2 + 1) = optR n * (optA n (n / 2 + 2)) ^ 2 := by linarith
    calc (2 / optR n) * optA n (n / 2 + 1)
        = (2 * optA n (n / 2 + 1)) / optR n := by ring
      _ = (optR n * (optA n (n / 2 + 2)) ^ 2) / optR n := by rw [h2]
      _ = (optA n (n / 2 + 2)) ^ 2 := by field_simp [hr_pos.ne']
  have hpow_step : (optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2)) <
      (optA n (n / 2 + 2)) ^ 2 := by
    have hexp : 1 + (2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2) =
        (2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2) := by
      have h2m_ne : (2 : ℝ) ^ (n / 2) ≠ 0 := by positivity
      rw [pow_succ]; field_simp; ring
    calc (optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2))
        = optQ n * (optQ n) ^ ((2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2)) := by
          rw [← hexp, Real.rpow_add hq_pos, Real.rpow_one]
      _ < optQ n * optA n (n / 2 + 1) := mul_lt_mul_of_pos_left hih hq_pos
      _ = (optA n (n / 2 + 2)) ^ 2 := hq_mul
  have ha_pos := optA_pos (n := n) (i := n / 2 + 2) (by omega) (by omega)
  calc (optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2 + 1))
      = ((optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2))) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul hq_pos.le]; congr 1; rw [pow_succ]; ring
    _ < ((optA n (n / 2 + 2)) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hq_pos _).le hpow_step (by norm_num)
    _ = optA n (n / 2 + 2) := by
        rw [← Real.rpow_natCast (optA n (n / 2 + 2)) 2, ← Real.rpow_mul ha_pos.le]; norm_num

/-- Uniform strict upper bound `optLambda n i < 4 / optSigma n ^ 2` for all `n` and `i`. -/
theorem optLambda_lt_four_div_sq_sigma (n : ℕ) (i : Fin (n + 1)) :
    optLambda n i < 4 / (optSigma n) ^ 2 := by
  rw [optLambda_eq_mul_optA, four_div_sq_optSigma_eq]
  have hcoeff : 0 < (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (div_pos (optLambda_pos n 0) (optSigma_pos n)) _
  have ha1 : optA n (i.1 + 1) < optQ n := optA_lt_optQ n (i.1 + 1) (by omega)
  have ha2 : optA n (i.1 + 2) < optQ n := optA_lt_optQ n (i.1 + 2) (by omega)
  have ha2_pos : 0 < optA n (i.1 + 2) := optA_pos (by omega) (by omega)
  have hprod : optA n (i.1 + 1) * optA n (i.1 + 2) < (optQ n) ^ 2 := by
    rw [sq]; exact mul_lt_mul ha1 ha2.le ha2_pos (optQ_pos n).le
  simpa [mul_assoc] using mul_lt_mul_of_pos_left hprod hcoeff

private lemma optLambda_gt_of_optQ_sq_lt {n : ℕ} {i : Fin (n + 1)} {c : ℝ}
    (hlt : (optQ n) ^ 2 * c < optA n (i.1 + 1) * optA n (i.1 + 2)) :
    (4 / (optSigma n) ^ 2) * c < optLambda n i := by
  have hcoeff : 0 < (optLambda n 0 / optSigma n) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (div_pos (optLambda_pos n 0) (optSigma_pos n)) _
  rw [optLambda_eq_mul_optA, four_div_sq_optSigma_eq, mul_assoc]
  simpa [mul_assoc] using mul_lt_mul_of_pos_left hlt hcoeff

/-- Lower bound `(4 / optSigma n ^ 2) * (optQ n) ^ (-3 / 2 ^ (i + 1)) < optLambda n i` for
`2 ≤ n` and `i < n / 2`. -/
theorem optLambda_gt_interior {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)} (hi : i.1 < n / 2) :
    (4 / (optSigma n) ^ 2) * (optQ n) ^ (-(3 : ℝ) / 2 ^ (i.1 + 1)) < optLambda n i := by
  have hq_pos := optQ_pos n
  refine optLambda_gt_of_optQ_sq_lt ?_
  by_cases hi0 : i.1 = 0
  · rw [hi0, zero_add, optA_one, one_mul, zero_add, pow_one, optA_two]
    have hq_lt : optQ n < (2 : ℝ) ^ ((2 : ℝ) / 3) := optQ_lt_twoPowTwoThirds hn
    have hq32_lt : (optQ n) ^ ((3 : ℝ) / 2) < 2 := by
      calc (optQ n) ^ ((3 : ℝ) / 2) < ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_lt_rpow hq_pos.le hq_lt (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hq_sq : (optQ n) ^ 2 * (optQ n) ^ (-(3 : ℝ) / 2) = (optQ n) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (optQ n) 2, ← Real.rpow_add hq_pos]; norm_num
    have hr_pos := optR_pos n
    have hrq : optR n * optQ n = 2 := by rw [optQ_def]; field_simp [hr_pos.ne']
    rw [hq_sq]
    have hmul_lt : (optQ n) ^ ((1 : ℝ) / 2) * optQ n < optR n * optQ n := by
      rw [hrq]
      conv_lhs => rhs; rw [← Real.rpow_one (optQ n)]
      rw [← Real.rpow_add hq_pos]
      norm_num at hq32_lt ⊢
      exact hq32_lt
    exact lt_of_mul_lt_mul_right hmul_lt hq_pos.le
  · have hg1 := optA_growth (by omega : 1 ≤ n) (i := i.1) (by omega) (by omega)
    have hg2 := optA_growth (by omega : 1 ≤ n) (i := i.1 + 1) (by omega) (by omega)
    have hprod_lt : (optQ n) ^ ((2 ^ i.1 - 1 : ℝ) / 2 ^ i.1) *
        (optQ n) ^ ((2 ^ (i.1 + 1) - 1 : ℝ) / 2 ^ (i.1 + 1)) <
        optA n (i.1 + 1) * optA n (i.1 + 2) :=
      mul_lt_mul'' hg1 hg2 (Real.rpow_pos_of_pos hq_pos _).le
        (Real.rpow_pos_of_pos hq_pos _).le
    have hexp : (optQ n) ^ 2 * (optQ n) ^ (-(3 : ℝ) / 2 ^ (i.1 + 1)) =
        (optQ n) ^ ((2 ^ i.1 - 1 : ℝ) / 2 ^ i.1) *
          (optQ n) ^ ((2 ^ (i.1 + 1) - 1 : ℝ) / 2 ^ (i.1 + 1)) := by
      rw [← Real.rpow_natCast (optQ n) 2, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; have h2i : (2 : ℝ) ^ i.1 ≠ 0 := by positivity
      rw [pow_succ]; field_simp; ring
    rwa [hexp]

/-- Even-midpoint lower bound
`(4 / optSigma n ^ 2) * (optQ n) ^ (-4 / 2 ^ (n / 2 + 1)) < optLambda n ⟨n / 2, _⟩`
for even `2 ≤ n`. -/
theorem optLambda_gt_even_mid {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (4 / (optSigma n) ^ 2) * (optQ n) ^ (-(4 : ℝ) / 2 ^ (n / 2 + 1)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hq_pos := optQ_pos n
  refine optLambda_gt_of_optQ_sq_lt ?_
  dsimp
  have hsym : optA n (n / 2 + 2) = optA n (n / 2 + 1) := by
    have hs := optA_symm (n := n) (i := n / 2 + 1) (by omega)
    rwa [show n + 3 - (n / 2 + 1) = n / 2 + 2 by omega] at hs
  rw [hsym]
  have hg := optA_growth (by omega : 1 ≤ n) (i := n / 2) (by omega) le_rfl
  have hsq_lt : ((optQ n) ^ ((2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2))) ^ 2 <
      optA n (n / 2 + 1) * optA n (n / 2 + 1) := by
    rw [sq]; exact mul_lt_mul'' hg hg (Real.rpow_pos_of_pos hq_pos _).le
      (Real.rpow_pos_of_pos hq_pos _).le
  have hexp : (optQ n) ^ 2 * (optQ n) ^ (-(4 : ℝ) / 2 ^ (n / 2 + 1)) =
      ((optQ n) ^ ((2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2))) ^ 2 := by
    rw [← Real.rpow_natCast (optQ n) 2, ← Real.rpow_add hq_pos,
      ← Real.rpow_natCast ((optQ n) ^ ((2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2))) 2,
      ← Real.rpow_mul hq_pos.le]
    congr 1; have h2m : (2 : ℝ) ^ (n / 2) ≠ 0 := by positivity
    rw [pow_succ]; field_simp; ring
  rwa [hexp]

/-- Odd-midpoint lower bound
`(4 / optSigma n ^ 2) * (optQ n) ^ (-3 / 2 ^ (n / 2 + 1)) < optLambda n ⟨n / 2, _⟩`
for odd `2 ≤ n`. -/
theorem optLambda_gt_odd_mid {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (4 / (optSigma n) ^ 2) * (optQ n) ^ (-(3 : ℝ) / 2 ^ (n / 2 + 1)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hq_pos := optQ_pos n
  refine optLambda_gt_of_optQ_sq_lt ?_
  dsimp
  have hg1 := optA_growth (by omega : 1 ≤ n) (i := n / 2) (by omega) le_rfl
  have hg2 := optA_growth_odd_mid hn hodd
  have hprod_lt : (optQ n) ^ ((2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2)) *
      (optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2 + 1)) <
      optA n (n / 2 + 1) * optA n (n / 2 + 2) :=
    mul_lt_mul'' hg1 hg2 (Real.rpow_pos_of_pos hq_pos _).le
      (Real.rpow_pos_of_pos hq_pos _).le
  have hexp : (optQ n) ^ 2 * (optQ n) ^ (-(3 : ℝ) / 2 ^ (n / 2 + 1)) =
      (optQ n) ^ ((2 ^ (n / 2) - 1 : ℝ) / 2 ^ (n / 2)) *
        (optQ n) ^ ((2 ^ (n / 2 + 1) - 1 : ℝ) / 2 ^ (n / 2 + 1)) := by
    rw [← Real.rpow_natCast (optQ n) 2, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; have h2m : (2 : ℝ) ^ (n / 2) ≠ 0 := by positivity
    rw [pow_succ]; field_simp; ring
  rwa [hexp]

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have h : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Uniform bound `2 * optQ n * Real.log (optQ n) < 3 / 2` for `1 ≤ n`. -/
theorem hartman_const_lt {n : ℕ} (hn : 1 ≤ n) :
    2 * optQ n * Real.log (optQ n) < 3 / 2 := by
  have hq_pos := optQ_pos n
  have hq_gt : 1 < optQ n := one_lt_sqrt_two.trans (sqrt_two_lt_optQ hn)
  have hq_le : optQ n ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := optQ_le_twoPowTwoThirds hn
  have hlog_le : Real.log (optQ n) ≤ (2 / 3 : ℝ) * Real.log 2 := by
    calc Real.log (optQ n) ≤ Real.log ((2 : ℝ) ^ ((2 : ℝ) / 3)) := Real.log_le_log hq_pos hq_le
      _ = (2 / 3 : ℝ) * Real.log 2 := Real.log_rpow (by norm_num) _
  have hprod_le : 2 * optQ n * Real.log (optQ n) ≤
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 := by
    have h1 : optQ n * Real.log (optQ n) ≤
        (2 : ℝ) ^ ((2 : ℝ) / 3) * ((2 / 3 : ℝ) * Real.log 2) :=
      mul_le_mul hq_le hlog_le (Real.log_pos hq_gt).le
        (Real.rpow_pos_of_pos (by norm_num) _).le
    linarith
  have hlog2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have h2pow_lt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 16 / 10 := by
    have hcube : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 < ((16 / 10 : ℝ)) ^ 3 := by
      have hl : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hl]; norm_num
    nlinarith [pow_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((2 : ℝ) / 3)) 2,
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((2 : ℝ) / 3)]
  have hbound : (4 / 3 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 < 3 / 2 := by
    have hmul : (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 < (16 / 10 : ℝ) * (7 / 10) :=
      mul_lt_mul h2pow_lt hlog2_lt.le (Real.log_pos (by norm_num)) (by norm_num)
    linarith
  exact hprod_le.trans_lt hbound

/-- Repaired elementary Hartman bound from `remT:Hartman`:
for `2 ≤ n` and `1 ≤ i ≤ (n + 3) / 2`,
`optQ n - (2 * optQ n * Real.log (optQ n)) * (1 / 2) ^ i < optA n i < optQ n`. -/
theorem optA_hartman_bound {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (n + 3) / 2) :
    optQ n - (2 * optQ n * Real.log (optQ n)) * (1 / 2 : ℝ) ^ i < optA n i ∧
      optA n i < optQ n := by
  have hq_pos := optQ_pos n
  have hq_gt : 1 < optQ n := one_lt_sqrt_two.trans (sqrt_two_lt_optQ (by omega))
  refine ⟨?_, optA_lt_optQ n i (by omega)⟩
  by_cases hi_one : i = 1
  · subst hi_one; rw [optA_one, pow_one]
    have hlog_lt : Real.log ((optQ n)⁻¹) < (optQ n)⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr hq_pos) (inv_ne_one.mpr hq_gt.ne')
    rw [Real.log_inv] at hlog_lt
    have h1 : 1 - Real.log (optQ n) < (optQ n)⁻¹ := by linarith
    have h2 : optQ n * (1 - Real.log (optQ n)) < 1 := by
      have := mul_lt_mul_of_pos_left h1 hq_pos; rwa [mul_inv_cancel₀ hq_pos.ne'] at this
    linarith
  · have hi_ge2 : 2 ≤ i := by omega
    have hgrowth : (optQ n) ^ ((2 ^ (i - 1) - 1 : ℝ) / 2 ^ (i - 1)) < optA n i := by
      by_cases hmid : i - 1 ≤ n / 2
      · have h := optA_growth (by omega : 1 ≤ n) (i := i - 1) (by omega) hmid
        rwa [show i - 1 + 1 = i by omega] at h
      · have hodd : n % 2 = 1 := by omega
        have hieq : i = n / 2 + 2 := by omega
        rw [hieq, show n / 2 + 2 - 1 = n / 2 + 1 by omega]
        exact optA_growth_odd_mid hn hodd
    have hexp_pos : 0 < Real.log (optQ n) / (2 : ℝ) ^ (i - 1) :=
      div_pos (Real.log_pos hq_gt) (by positivity)
    have hexp_lt : 1 - Real.log (optQ n) / (2 : ℝ) ^ (i - 1) <
        Real.exp (-(Real.log (optQ n) / (2 : ℝ) ^ (i - 1))) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hexp_pos.ne'); linarith
    have hrpow_eq : (optQ n) ^ ((2 ^ (i - 1) - 1 : ℝ) / 2 ^ (i - 1)) =
        optQ n * Real.exp (-(Real.log (optQ n) / (2 : ℝ) ^ (i - 1))) := by
      have h2ne : (2 : ℝ) ^ (i - 1) ≠ 0 := by positivity
      have hsplit : (2 ^ (i - 1) - 1 : ℝ) / 2 ^ (i - 1) = 1 - 1 / (2 : ℝ) ^ (i - 1) := by
        field_simp
      rw [hsplit, Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos,
        div_eq_mul_inv, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv]
      ring_nf
    have hpow_half : (2 : ℝ) * (1 / 2 : ℝ) ^ i = (1 : ℝ) / (2 : ℝ) ^ (i - 1) := by
      have hi_eq : i = (i - 1) + 1 := by omega
      conv_lhs => rhs; rw [hi_eq, pow_succ']
      rw [one_div, inv_pow]; ring
    calc optQ n - (2 * optQ n * Real.log (optQ n)) * (1 / 2 : ℝ) ^ i
        = optQ n - optQ n * Real.log (optQ n) * (2 * (1 / 2 : ℝ) ^ i) := by ring
      _ = optQ n * (1 - Real.log (optQ n) / (2 : ℝ) ^ (i - 1)) := by rw [hpow_half]; ring
      _ < optQ n * Real.exp (-(Real.log (optQ n) / (2 : ℝ) ^ (i - 1))) :=
          mul_lt_mul_of_pos_left hexp_lt hq_pos
      _ = (optQ n) ^ ((2 ^ (i - 1) - 1 : ℝ) / 2 ^ (i - 1)) := hrpow_eq.symm
      _ < optA n i := hgrowth

/-- Counterexample witnessing that the lower bound of `\label{remT:Hartman}` fails at `i = 0` for
every `1 ≤ n`. -/
theorem optA_hartman_zero_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ¬ (optQ n - (2 * optQ n * Real.log (optQ n)) * (1 / 2 : ℝ) ^ 0 < optA n 0) := by
  rw [optA_zero, pow_zero, mul_one, not_lt]
  have hq_pos := optQ_pos n
  have hlog_le : Real.log (optQ n) ≤ (2 / 3 : ℝ) * Real.log 2 := by
    calc Real.log (optQ n) ≤ Real.log ((2 : ℝ) ^ ((2 : ℝ) / 3)) :=
          Real.log_le_log hq_pos (optQ_le_twoPowTwoThirds hn)
      _ = (2 / 3 : ℝ) * Real.log 2 := Real.log_rpow (by norm_num) _
  have hlog2_lt : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have hcoeff_lt : 2 * Real.log (optQ n) < 1 := by linarith
  have hpos_diff : 0 < optQ n * (1 - 2 * Real.log (optQ n)) := mul_pos hq_pos (by linarith)
  linarith

end GrowthAndHartman

end Papers.arxiv_2601_13756
