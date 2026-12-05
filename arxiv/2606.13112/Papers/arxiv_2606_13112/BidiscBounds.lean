module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umar Raza, Mohsan Raza, Rashid Ali,
   "Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions",
   arXiv:2606.13112, https://arxiv.org/abs/2606.13112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff

/-!
# Carathéodory Bidisc Optimization and Piecewise Invariance Bounds

This module establishes the sharp two-sided extrema of the Ma–Minda Carathéodory bidisc functional
`‖(W / 6) * t₁ ^ 2 + ε * (B₁ / 6) * (1 - ‖t₁‖ ^ 2) * t₂‖ - (B₁ / 2) * ‖t₁‖` over `‖t₁‖, ‖t₂‖ ≤ 1`
for `B₁ > 0`, `W : ℂ`, and `‖ε‖ = 1`, together with explicit attainment witnesses in the
normalized Carathéodory class $\mathcal{P}$ and exact characterizations of upper- and lower-bound
invariance between the direct parameter `W = B₁ ^ 2 + B₂` and the inverse parameter
`W = 2 * B₁ ^ 2 - B₂`.

## Main declarations

- `Complex.maMindaDiffUpperAux`, `Complex.maMindaDiffLowerAux`: master piecewise upper and lower
  bound functions in `(B₁, W)`, with positivity `Complex.maMindaDiffUpperAux_pos` and negativity
  `Complex.maMindaDiffLowerAux_neg` for `0 < B₁`.
- `Complex.coeffDiffUpperBound`, `Complex.coeffDiffLowerBound`,
  `Complex.invCoeffDiffUpperBound`, `Complex.invCoeffDiffLowerBound`: direct (`W = B₁ ^ 2 + B₂`)
  and inverse (`W = 2 * B₁ ^ 2 - B₂`) coefficient-difference bound specializations and regime
  evaluation formulas.
- `Complex.maMindaBidiscFunctional`, `Complex.maMindaBidiscFunctional_le_upper`,
  `Complex.lower_le_maMindaBidiscFunctional`,
  `Complex.exists_isNormalizedCaratheodory_bidisc_eq_upper`,
  `Complex.exists_isNormalizedCaratheodory_bidisc_eq_lower`: bidisc extremal inequalities and sharp
  attainment in `Complex.IsNormalizedCaratheodory`.
- `Complex.norm_sq_add_eq_norm_two_sq_sub_iff`,
  `Complex.coeffDiffUpperBound_eq_invCoeffDiffUpperBound_of_max_lt`,
  `Complex.coeffDiffUpperBound_eq_invCoeffDiffUpperBound_iff`,
  `Complex.strictMono_maMindaDiffLowerAux_norm`, `Complex.maMindaDiffLowerAux_eq_iff`,
  `Complex.coeffDiffLowerBound_eq_invCoeffDiffLowerBound_of_eq_half_sq`,
  `Complex.coeffDiffLowerBound_eq_invCoeffDiffLowerBound_iff`,
  `Complex.coeffDiffLowerBound_eq_invCoeffDiffLowerBound_real_iff`: norm-equality characterization,
  strict norm monotonicity of the lower bound, and exact upper- and lower-bound invariance
  criteria.

## Source correspondence

In `Convex.tex`:
- `\label{lemma1}` (lines 296–316): second-order Carathéodory coefficient parameterization and
  extremal witnesses, invoked via `Complex.caratheodoryExtremalOne` and
  `Complex.caratheodoryExtremalTwo`.
- `\label{Th1}` (lines 321–592): `Complex.maMindaDiffUpperAux`, `Complex.maMindaDiffLowerAux`,
  `Complex.coeffDiffUpperBound`, `Complex.coeffDiffLowerBound`, `Complex.maMindaBidiscFunctional`,
  `Complex.maMindaBidiscFunctional_le_upper`, `Complex.lower_le_maMindaBidiscFunctional`,
  `Complex.exists_isNormalizedCaratheodory_bidisc_eq_upper`,
  `Complex.exists_isNormalizedCaratheodory_bidisc_eq_lower`.
- `\label{Th2}` (lines 596–859): `Complex.invCoeffDiffUpperBound`, `Complex.invCoeffDiffLowerBound`,
  `Complex.invCoeffDiffLowerBound_of_norm_four_le`,
  `Complex.invCoeffDiffLowerBound_of_five_le_norm_eight`,
  `Complex.invCoeffDiffLowerBound_of_between`.
- Remark 2.4 (lines 861–865): `Complex.coeffDiffUpperBound_eq_invCoeffDiffUpperBound_of_max_lt`,
  `Complex.coeffDiffUpperBound_eq_invCoeffDiffUpperBound_iff`.
- Remark 2.6 (lines 893–895): `Complex.norm_sq_add_eq_norm_two_sq_sub_iff`,
  `Complex.strictMono_maMindaDiffLowerAux_norm`, `Complex.maMindaDiffLowerAux_eq_iff`,
  `Complex.coeffDiffLowerBound_eq_invCoeffDiffLowerBound_of_eq_half_sq`,
  `Complex.coeffDiffLowerBound_eq_invCoeffDiffLowerBound_iff`,
  `Complex.coeffDiffLowerBound_eq_invCoeffDiffLowerBound_real_iff`.

-/

public section

namespace Papers.arxiv_2606_13112

open Complex

/-! ### Master piecewise bound functions and direct/inverse specializations -/

section Bounds

/-- Master piecewise upper bound for the Ma–Minda initial coefficient-difference functional
parameterized by `B₁ : ℝ` and `W : ℂ`. -/
noncomputable def maMindaDiffUpperAux (B₁ : ℝ) (W : ℂ) : ℝ :=
  if 4 * B₁ ≤ ‖W‖ then (‖W‖ - 3 * B₁) / 6 else B₁ / 6

/-- Definitional formula for `Complex.maMindaDiffUpperAux`. -/
theorem maMindaDiffUpperAux_def (B₁ : ℝ) (W : ℂ) :
    maMindaDiffUpperAux B₁ W = if 4 * B₁ ≤ ‖W‖ then (‖W‖ - 3 * B₁) / 6 else B₁ / 6 := by
  rfl

@[simp, grind =]
theorem maMindaDiffUpperAux_of_ge {B₁ : ℝ} {W : ℂ} (hW : 4 * B₁ ≤ ‖W‖) :
    maMindaDiffUpperAux B₁ W = (‖W‖ - 3 * B₁) / 6 := by
  simp [maMindaDiffUpperAux_def, hW]

@[simp, grind =]
theorem maMindaDiffUpperAux_of_lt {B₁ : ℝ} {W : ℂ} (hW : ‖W‖ < 4 * B₁) :
    maMindaDiffUpperAux B₁ W = B₁ / 6 := by
  simp [maMindaDiffUpperAux_def, not_le.mpr hW]

/-- For `0 < B₁`, `Complex.maMindaDiffUpperAux B₁ W` is strictly positive for every `W : ℂ`. -/
theorem maMindaDiffUpperAux_pos {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) :
    0 < maMindaDiffUpperAux B₁ W := by
  by_cases hW : 4 * B₁ ≤ ‖W‖
  · rw [maMindaDiffUpperAux_of_ge hW]
    linarith
  · rw [maMindaDiffUpperAux_of_lt (not_le.mp hW)]
    linarith

/-- Master three-branch piecewise lower bound for the Ma–Minda initial coefficient-difference
functional parameterized by `B₁ : ℝ` and `W : ℂ`. -/
noncomputable def maMindaDiffLowerAux (B₁ : ℝ) (W : ℂ) : ℝ :=
  if 2 * ‖W‖ ≤ B₁ then (‖W‖ - 3 * B₁) / 6
  else if 5 * B₁ ≤ 4 * ‖W‖ then -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖))
  else -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁)

/-- Definitional formula for `Complex.maMindaDiffLowerAux`. -/
theorem maMindaDiffLowerAux_def (B₁ : ℝ) (W : ℂ) :
    maMindaDiffLowerAux B₁ W =
      if 2 * ‖W‖ ≤ B₁ then (‖W‖ - 3 * B₁) / 6
      else if 5 * B₁ ≤ 4 * ‖W‖ then -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖))
      else -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁) := by
  rfl

@[simp, grind =]
theorem maMindaDiffLowerAux_of_two_mul_le {B₁ : ℝ} {W : ℂ} (hW : 2 * ‖W‖ ≤ B₁) :
    maMindaDiffLowerAux B₁ W = (‖W‖ - 3 * B₁) / 6 := by
  simp [maMindaDiffLowerAux_def, hW]

/-- Evaluation of `Complex.maMindaDiffLowerAux` in the large-modulus regime `5 * B₁ ≤ 4 * ‖W‖`
when `0 < B₁`. -/
theorem maMindaDiffLowerAux_of_five_le {B₁ : ℝ} {W : ℂ} (hB₁ : 0 < B₁) (hW : 5 * B₁ ≤ 4 * ‖W‖) :
    maMindaDiffLowerAux B₁ W = -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖)) := by
  have hnot : ¬ 2 * ‖W‖ ≤ B₁ := by linarith
  simp [maMindaDiffLowerAux_def, hnot, hW]

/-- Evaluation of `Complex.maMindaDiffLowerAux` in the intermediate regime `B₁ < 2 * ‖W‖` and
`4 * ‖W‖ < 5 * B₁`. -/
theorem maMindaDiffLowerAux_of_between {B₁ : ℝ} {W : ℂ} (hlo : B₁ < 2 * ‖W‖)
    (hhi : 4 * ‖W‖ < 5 * B₁) :
    maMindaDiffLowerAux B₁ W = -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁) := by
  simp [maMindaDiffLowerAux_def, not_le.mpr hlo, not_le.mpr hhi]

/-- For `0 < B₁`, `Complex.maMindaDiffLowerAux B₁ W` is strictly negative for every `W : ℂ`. -/
theorem maMindaDiffLowerAux_neg {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) :
    maMindaDiffLowerAux B₁ W < 0 := by
  have hW0 : 0 ≤ ‖W‖ := norm_nonneg W
  by_cases h2 : 2 * ‖W‖ ≤ B₁
  · rw [maMindaDiffLowerAux_of_two_mul_le h2]
    linarith
  · by_cases h5 : 5 * B₁ ≤ 4 * ‖W‖
    · rw [maMindaDiffLowerAux_of_five_le hB₁ h5]
      have hsqrt_pos : 0 < Real.sqrt (B₁ / (B₁ + ‖W‖)) :=
        Real.sqrt_pos.mpr (div_pos hB₁ (by linarith))
      nlinarith
    · rw [maMindaDiffLowerAux_of_between (not_le.mp h2) (not_le.mp h5)]
      have hdiv_pos : 0 < 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁) :=
        div_pos (by positivity) (by linarith)
      linarith

/-- Sharp upper bound on `‖a₃‖ - ‖a₂‖` for Ma–Minda convex functions with parameters `B₁ : ℝ` and
`B₂ : ℂ`. -/
noncomputable def coeffDiffUpperBound (B₁ : ℝ) (B₂ : ℂ) : ℝ :=
  maMindaDiffUpperAux B₁ ((B₁ : ℂ) ^ 2 + B₂)

/-- Definitional formula for `Complex.coeffDiffUpperBound`. -/
theorem coeffDiffUpperBound_def (B₁ : ℝ) (B₂ : ℂ) :
    coeffDiffUpperBound B₁ B₂ = maMindaDiffUpperAux B₁ ((B₁ : ℂ) ^ 2 + B₂) := by
  rfl

@[simp, grind =]
theorem coeffDiffUpperBound_of_ge {B₁ : ℝ} {B₂ : ℂ} (h : 4 * B₁ ≤ ‖(B₁ : ℂ) ^ 2 + B₂‖) :
    coeffDiffUpperBound B₁ B₂ = (‖(B₁ : ℂ) ^ 2 + B₂‖ - 3 * B₁) / 6 :=
  maMindaDiffUpperAux_of_ge h

@[simp, grind =]
theorem coeffDiffUpperBound_of_lt {B₁ : ℝ} {B₂ : ℂ} (h : ‖(B₁ : ℂ) ^ 2 + B₂‖ < 4 * B₁) :
    coeffDiffUpperBound B₁ B₂ = B₁ / 6 :=
  maMindaDiffUpperAux_of_lt h

/-- Sharp lower bound on `‖a₃‖ - ‖a₂‖` for Ma–Minda convex functions with parameters `B₁ : ℝ` and
`B₂ : ℂ`. -/
noncomputable def coeffDiffLowerBound (B₁ : ℝ) (B₂ : ℂ) : ℝ :=
  maMindaDiffLowerAux B₁ ((B₁ : ℂ) ^ 2 + B₂)

/-- Definitional formula for `Complex.coeffDiffLowerBound`. -/
theorem coeffDiffLowerBound_def (B₁ : ℝ) (B₂ : ℂ) :
    coeffDiffLowerBound B₁ B₂ = maMindaDiffLowerAux B₁ ((B₁ : ℂ) ^ 2 + B₂) := by
  rfl

@[simp, grind =]
theorem coeffDiffLowerBound_of_two_mul_le {B₁ : ℝ} {B₂ : ℂ} (h : 2 * ‖(B₁ : ℂ) ^ 2 + B₂‖ ≤ B₁) :
    coeffDiffLowerBound B₁ B₂ = (‖(B₁ : ℂ) ^ 2 + B₂‖ - 3 * B₁) / 6 :=
  maMindaDiffLowerAux_of_two_mul_le h

/-- Evaluation of `Complex.coeffDiffLowerBound` when `0 < B₁` and
`5 * B₁ ≤ 4 * ‖(B₁ : ℂ) ^ 2 + B₂‖`. -/
theorem coeffDiffLowerBound_of_five_le {B₁ : ℝ} {B₂ : ℂ} (hB₁ : 0 < B₁)
    (h : 5 * B₁ ≤ 4 * ‖(B₁ : ℂ) ^ 2 + B₂‖) :
    coeffDiffLowerBound B₁ B₂ =
      -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖(B₁ : ℂ) ^ 2 + B₂‖)) :=
  maMindaDiffLowerAux_of_five_le hB₁ h

/-- Evaluation of `Complex.coeffDiffLowerBound` when `B₁ < 2 * ‖(B₁ : ℂ) ^ 2 + B₂‖` and
`4 * ‖(B₁ : ℂ) ^ 2 + B₂‖ < 5 * B₁`. -/
theorem coeffDiffLowerBound_of_between {B₁ : ℝ} {B₂ : ℂ} (hlo : B₁ < 2 * ‖(B₁ : ℂ) ^ 2 + B₂‖)
    (hhi : 4 * ‖(B₁ : ℂ) ^ 2 + B₂‖ < 5 * B₁) :
    coeffDiffLowerBound B₁ B₂ =
      -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖(B₁ : ℂ) ^ 2 + B₂‖ + 8 * B₁) :=
  maMindaDiffLowerAux_of_between hlo hhi

/-- Sharp upper bound on the inverse coefficient difference `‖A₃‖ - ‖A₂‖` for Ma–Minda convex
functions with parameters `B₁ : ℝ` and `B₂ : ℂ`. -/
noncomputable def invCoeffDiffUpperBound (B₁ : ℝ) (B₂ : ℂ) : ℝ :=
  maMindaDiffUpperAux B₁ (2 * (B₁ : ℂ) ^ 2 - B₂)

/-- Definitional formula for `Complex.invCoeffDiffUpperBound`. -/
theorem invCoeffDiffUpperBound_def (B₁ : ℝ) (B₂ : ℂ) :
    invCoeffDiffUpperBound B₁ B₂ = maMindaDiffUpperAux B₁ (2 * (B₁ : ℂ) ^ 2 - B₂) := by
  rfl

@[simp, grind =]
theorem invCoeffDiffUpperBound_of_ge {B₁ : ℝ} {B₂ : ℂ} (h : 4 * B₁ ≤ ‖2 * (B₁ : ℂ) ^ 2 - B₂‖) :
    invCoeffDiffUpperBound B₁ B₂ = (‖2 * (B₁ : ℂ) ^ 2 - B₂‖ - 3 * B₁) / 6 :=
  maMindaDiffUpperAux_of_ge h

@[simp, grind =]
theorem invCoeffDiffUpperBound_of_lt {B₁ : ℝ} {B₂ : ℂ} (h : ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ < 4 * B₁) :
    invCoeffDiffUpperBound B₁ B₂ = B₁ / 6 :=
  maMindaDiffUpperAux_of_lt h

/-- Sharp lower bound on the inverse coefficient difference `‖A₃‖ - ‖A₂‖` for Ma–Minda convex
functions with parameters `B₁ : ℝ` and `B₂ : ℂ`. -/
noncomputable def invCoeffDiffLowerBound (B₁ : ℝ) (B₂ : ℂ) : ℝ :=
  maMindaDiffLowerAux B₁ (2 * (B₁ : ℂ) ^ 2 - B₂)

/-- Definitional formula for `Complex.invCoeffDiffLowerBound`. -/
theorem invCoeffDiffLowerBound_def (B₁ : ℝ) (B₂ : ℂ) :
    invCoeffDiffLowerBound B₁ B₂ = maMindaDiffLowerAux B₁ (2 * (B₁ : ℂ) ^ 2 - B₂) := by
  rfl

@[simp, grind =]
theorem invCoeffDiffLowerBound_of_two_mul_le {B₁ : ℝ} {B₂ : ℂ}
    (h : 2 * ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ ≤ B₁) :
    invCoeffDiffLowerBound B₁ B₂ = (‖2 * (B₁ : ℂ) ^ 2 - B₂‖ - 3 * B₁) / 6 :=
  maMindaDiffLowerAux_of_two_mul_le h

private lemma norm_four_sq_sub_two (B₁ : ℝ) (B₂ : ℂ) :
    ‖4 * (B₁ : ℂ) ^ 2 - 2 * B₂‖ = 2 * ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ := by
  rw [show 4 * (B₁ : ℂ) ^ 2 - 2 * B₂ = 2 * (2 * (B₁ : ℂ) ^ 2 - B₂) by ring, norm_mul,
    Complex.norm_ofNat]

private lemma norm_eight_sq_sub_four (B₁ : ℝ) (B₂ : ℂ) :
    ‖8 * (B₁ : ℂ) ^ 2 - 4 * B₂‖ = 4 * ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ := by
  rw [show 8 * (B₁ : ℂ) ^ 2 - 4 * B₂ = 4 * (2 * (B₁ : ℂ) ^ 2 - B₂) by ring, norm_mul,
    Complex.norm_ofNat]

/-- Evaluation of `Complex.invCoeffDiffLowerBound` when `‖4 * (B₁ : ℂ) ^ 2 - 2 * B₂‖ ≤ B₁`. -/
theorem invCoeffDiffLowerBound_of_norm_four_le {B₁ : ℝ} {B₂ : ℂ}
    (h : ‖4 * (B₁ : ℂ) ^ 2 - 2 * B₂‖ ≤ B₁) :
    invCoeffDiffLowerBound B₁ B₂ = (‖2 * (B₁ : ℂ) ^ 2 - B₂‖ - 3 * B₁) / 6 := by
  rw [norm_four_sq_sub_two] at h
  exact invCoeffDiffLowerBound_of_two_mul_le h

/-- Evaluation of `Complex.invCoeffDiffLowerBound` when `0 < B₁` and
`5 * B₁ ≤ 4 * ‖2 * (B₁ : ℂ) ^ 2 - B₂‖`. -/
theorem invCoeffDiffLowerBound_of_five_le {B₁ : ℝ} {B₂ : ℂ} (hB₁ : 0 < B₁)
    (h : 5 * B₁ ≤ 4 * ‖2 * (B₁ : ℂ) ^ 2 - B₂‖) :
    invCoeffDiffLowerBound B₁ B₂ =
      -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖2 * (B₁ : ℂ) ^ 2 - B₂‖)) :=
  maMindaDiffLowerAux_of_five_le hB₁ h

/-- Evaluation of `Complex.invCoeffDiffLowerBound` when `0 < B₁` and
`5 * B₁ ≤ ‖8 * (B₁ : ℂ) ^ 2 - 4 * B₂‖`. -/
theorem invCoeffDiffLowerBound_of_five_le_norm_eight {B₁ : ℝ} {B₂ : ℂ} (hB₁ : 0 < B₁)
    (h : 5 * B₁ ≤ ‖8 * (B₁ : ℂ) ^ 2 - 4 * B₂‖) :
    invCoeffDiffLowerBound B₁ B₂ =
      -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖2 * (B₁ : ℂ) ^ 2 - B₂‖)) := by
  rw [norm_eight_sq_sub_four] at h
  exact invCoeffDiffLowerBound_of_five_le hB₁ h

/-- Evaluation of `Complex.invCoeffDiffLowerBound` in the intermediate regime
`B₁ < ‖4 * (B₁ : ℂ) ^ 2 - 2 * B₂‖` and `‖8 * (B₁ : ℂ) ^ 2 - 4 * B₂‖ < 5 * B₁`. -/
theorem invCoeffDiffLowerBound_of_between {B₁ : ℝ} {B₂ : ℂ}
    (hlo : B₁ < ‖4 * (B₁ : ℂ) ^ 2 - 2 * B₂‖) (hhi : ‖8 * (B₁ : ℂ) ^ 2 - 4 * B₂‖ < 5 * B₁) :
    invCoeffDiffLowerBound B₁ B₂ =
      -B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ + 8 * B₁) := by
  rw [norm_four_sq_sub_two] at hlo
  rw [norm_eight_sq_sub_four] at hhi
  exact maMindaDiffLowerAux_of_between hlo hhi

end Bounds

/-! ### Master Carathéodory bidisc functional, inequalities, and sharp attainment -/

section BidiscExtremal

/-- Carathéodory bidisc functional governing both the direct initial coefficient difference
(`W = B₁ ^ 2 + B₂`, `ε = 1`) and the inverse initial coefficient difference
(`W = 2 * B₁ ^ 2 - B₂`, `ε = -1`). -/
noncomputable def maMindaBidiscFunctional (B₁ : ℝ) (W ε t₁ t₂ : ℂ) : ℝ :=
  ‖(W / 6) * t₁ ^ 2 + ε * ((B₁ : ℂ) / 6) * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ - (B₁ / 2) * ‖t₁‖

/-- Definitional formula for `Complex.maMindaBidiscFunctional`. -/
theorem maMindaBidiscFunctional_def (B₁ : ℝ) (W ε t₁ t₂ : ℂ) :
    maMindaBidiscFunctional B₁ W ε t₁ t₂ =
      ‖(W / 6) * t₁ ^ 2 + ε * ((B₁ : ℂ) / 6) * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂‖ -
        (B₁ / 2) * ‖t₁‖ := by
  rfl

/-- **Sharp upper inequality on the closed unit bidisc.** For `0 < B₁`, `W : ℂ`, `‖ε‖ = 1`, and
`‖t₁‖, ‖t₂‖ ≤ 1`, `maMindaBidiscFunctional B₁ W ε t₁ t₂ ≤ maMindaDiffUpperAux B₁ W`. -/
theorem maMindaBidiscFunctional_le_upper {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) {ε t₁ t₂ : ℂ}
    (hε : ‖ε‖ = 1) (ht₁ : ‖t₁‖ ≤ 1) (ht₂ : ‖t₂‖ ≤ 1) :
    maMindaBidiscFunctional B₁ W ε t₁ t₂ ≤ maMindaDiffUpperAux B₁ W := by
  set x : ℝ := ‖t₁‖
  have hx0 : 0 ≤ x := norm_nonneg t₁
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have htri :
      ‖(W / 6) * t₁ ^ 2 + ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂‖ ≤
        (‖W‖ / 6) * x ^ 2 + (B₁ / 6) * (1 - x ^ 2) := by
    calc ‖(W / 6) * t₁ ^ 2 + ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂‖
        ≤ ‖(W / 6) * t₁ ^ 2‖ + ‖ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂‖ :=
          norm_add_le _ _
      _ = (‖W‖ / 6) * x ^ 2 + (B₁ / 6) * (1 - x ^ 2) * ‖t₂‖ := by
          simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, hε, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hB₁.le, Real.norm_of_nonneg h1x, x]
      _ ≤ (‖W‖ / 6) * x ^ 2 + (B₁ / 6) * (1 - x ^ 2) * 1 := by gcongr
      _ = (‖W‖ / 6) * x ^ 2 + (B₁ / 6) * (1 - x ^ 2) := by ring
  have hquad :
      maMindaBidiscFunctional B₁ W ε t₁ t₂ ≤ ((‖W‖ - B₁) * x ^ 2 - 3 * B₁ * x + B₁) / 6 := by
    rw [maMindaBidiscFunctional_def]
    linarith
  by_cases h4 : 4 * B₁ ≤ ‖W‖
  · rw [maMindaDiffUpperAux_of_ge h4]
    have hdiff : ((‖W‖ - 3 * B₁) / 6) - ((‖W‖ - B₁) * x ^ 2 - 3 * B₁ * x + B₁) / 6 =
        ((1 - x) * ((‖W‖ - B₁) * (1 + x) - 3 * B₁)) / 6 := by ring
    have hnn : 0 ≤ (1 - x) * ((‖W‖ - B₁) * (1 + x) - 3 * B₁) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · rw [maMindaDiffUpperAux_of_lt (not_le.mp h4)]
    have hdiff : B₁ / 6 - ((‖W‖ - B₁) * x ^ 2 - 3 * B₁ * x + B₁) / 6 =
        (x * (3 * B₁ * (1 - x) + x * (4 * B₁ - ‖W‖))) / 6 := by ring
    have hnn : 0 ≤ x * (3 * B₁ * (1 - x) + x * (4 * B₁ - ‖W‖)) :=
      mul_nonneg hx0 (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg hx0 (by linarith)))
    linarith

private lemma maMindaDiffLowerAux_le_neg_sqrt {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) :
    maMindaDiffLowerAux B₁ W ≤ -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖)) := by
  have hw0 : 0 ≤ ‖W‖ := norm_nonneg W
  have hden : 0 < B₁ + ‖W‖ := by linarith
  have hsq : Real.sqrt (B₁ / (B₁ + ‖W‖)) ^ 2 = B₁ / (B₁ + ‖W‖) :=
    Real.sq_sqrt (div_nonneg hB₁.le hden.le)
  have hpow_eq : ((B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖))) ^ 2 = B₁ ^ 3 / (4 * (B₁ + ‖W‖)) := by
    rw [mul_pow, hsq]
    field_simp [hden.ne']
    ring
  have hrad_nn : 0 ≤ (B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖)) := by positivity
  by_cases h2 : 2 * ‖W‖ ≤ B₁
  · rw [maMindaDiffLowerAux_of_two_mul_le h2]
    have hsq_le :
        ((B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖))) ^ 2 ≤ ((3 * B₁ - ‖W‖) / 6) ^ 2 := by
      rw [hpow_eq, div_le_iff₀ (by positivity : 0 < 4 * (B₁ + ‖W‖))]
      have hid : ((3 * B₁ - ‖W‖) / 6) ^ 2 * (4 * (B₁ + ‖W‖)) - B₁ ^ 3 =
          (‖W‖ * (3 * B₁ ^ 2 - 5 * B₁ * ‖W‖ + ‖W‖ ^ 2)) / 9 := by ring
      have hpoly : 0 ≤ ‖W‖ * (3 * B₁ ^ 2 - 5 * B₁ * ‖W‖ + ‖W‖ ^ 2) :=
        mul_nonneg hw0 (by nlinarith)
      linarith
    nlinarith
  · by_cases h5 : 5 * B₁ ≤ 4 * ‖W‖
    · rw [maMindaDiffLowerAux_of_five_le hB₁ h5]
    · rw [maMindaDiffLowerAux_of_between (not_le.mp h2) (not_le.mp h5)]
      have hsq_le : ((B₁ / 2) * Real.sqrt (B₁ / (B₁ + ‖W‖))) ^ 2 ≤
          (B₁ / 6 + 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁)) ^ 2 := by
        have hcomb : B₁ / 6 + 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁) =
            B₁ * (4 * ‖W‖ + 13 * B₁) / (24 * (B₁ + ‖W‖)) := by
          rw [show 8 * ‖W‖ + 8 * B₁ = 8 * (B₁ + ‖W‖) by ring]
          field_simp [hden.ne']
          ring
        rw [hpow_eq, hcomb, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hid : (B₁ * (4 * ‖W‖ + 13 * B₁)) ^ 2 * (4 * (B₁ + ‖W‖)) -
            B₁ ^ 3 * (24 * (B₁ + ‖W‖)) ^ 2 =
            4 * B₁ ^ 2 * (B₁ + ‖W‖) * (4 * ‖W‖ - 5 * B₁) ^ 2 := by ring
        have hnn : 0 ≤ 4 * B₁ ^ 2 * (B₁ + ‖W‖) * (4 * ‖W‖ - 5 * B₁) ^ 2 := by positivity
        linarith
      have hrhs_nn : 0 ≤ B₁ / 6 + 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁) := by positivity
      nlinarith

/-- **Sharp lower inequality on the closed unit bidisc.** For `0 < B₁`, `W : ℂ`, `‖ε‖ = 1`, and
`‖t₁‖, ‖t₂‖ ≤ 1`, `maMindaDiffLowerAux B₁ W ≤ maMindaBidiscFunctional B₁ W ε t₁ t₂`. -/
theorem lower_le_maMindaBidiscFunctional {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) {ε t₁ t₂ : ℂ}
    (hε : ‖ε‖ = 1) (ht₁ : ‖t₁‖ ≤ 1) (ht₂ : ‖t₂‖ ≤ 1) :
    maMindaDiffLowerAux B₁ W ≤ maMindaBidiscFunctional B₁ W ε t₁ t₂ := by
  set x : ℝ := ‖t₁‖
  have hx0 : 0 ≤ x := norm_nonneg t₁
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hw0 : 0 ≤ ‖W‖ := norm_nonneg W
  have hden : 0 < B₁ + ‖W‖ := by linarith
  set x₀ : ℝ := Real.sqrt (B₁ / (B₁ + ‖W‖))
  have hx₀_sq : x₀ ^ 2 = B₁ / (B₁ + ‖W‖) := Real.sq_sqrt (div_nonneg hB₁.le hden.le)
  by_cases hle : x ≤ x₀
  · have htriv : -(B₁ / 2) * x ≤ maMindaBidiscFunctional B₁ W ε t₁ t₂ := by
      rw [maMindaBidiscFunctional_def]
      linarith [norm_nonneg ((W / 6) * t₁ ^ 2 + ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂)]
    exact (maMindaDiffLowerAux_le_neg_sqrt hB₁ W).trans (by nlinarith)
  · have hxgt : x₀ < x := not_le.mp hle
    have hrev : (‖W‖ / 6) * x ^ 2 - (B₁ / 6) * (1 - x ^ 2) ≤
        ‖(W / 6) * t₁ ^ 2 + ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂‖ := by
      have h1 := norm_sub_norm_le ((W / 6) * t₁ ^ 2)
        (-(ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂))
      rw [sub_neg_eq_add, norm_neg] at h1
      have hterm1 : ‖(W / 6) * t₁ ^ 2‖ = (‖W‖ / 6) * x ^ 2 := by
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, x]
      have hterm2 : ‖ε * ((B₁ : ℂ) / 6) * ((1 - x ^ 2 : ℝ) : ℂ) * t₂‖ =
          (B₁ / 6) * (1 - x ^ 2) * ‖t₂‖ := by
        simp only [norm_mul, norm_div, hε, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hB₁.le, Real.norm_of_nonneg h1x, Complex.norm_ofNat]
      rw [hterm1, hterm2] at h1
      have ht₂_le : (B₁ / 6) * (1 - x ^ 2) * ‖t₂‖ ≤ (B₁ / 6) * (1 - x ^ 2) * 1 := by gcongr
      linarith
    have hquad :
        ((B₁ + ‖W‖) * x ^ 2 - 3 * B₁ * x - B₁) / 6 ≤ maMindaBidiscFunctional B₁ W ε t₁ t₂ := by
      rw [maMindaBidiscFunctional_def]
      linarith
    by_cases h2 : 2 * ‖W‖ ≤ B₁
    · rw [maMindaDiffLowerAux_of_two_mul_le h2]
      have hdiff : ((B₁ + ‖W‖) * x ^ 2 - 3 * B₁ * x - B₁) / 6 - (‖W‖ - 3 * B₁) / 6 =
          ((1 - x) * ((B₁ - 2 * ‖W‖) + (B₁ + ‖W‖) * (1 - x))) / 6 := by ring
      have hnn : 0 ≤ (1 - x) * ((B₁ - 2 * ‖W‖) + (B₁ + ‖W‖) * (1 - x)) :=
        mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg hden.le (by linarith)))
      linarith
    · by_cases h5 : 5 * B₁ ≤ 4 * ‖W‖
      · rw [maMindaDiffLowerAux_of_five_le hB₁ h5]
        have hzero : (B₁ + ‖W‖) * x₀ ^ 2 - B₁ = 0 := by
          rw [hx₀_sq]
          field_simp [hden.ne']
          ring
        have hxv : 3 * B₁ ≤ 2 * (B₁ + ‖W‖) * x₀ := by
          have hsq' : (3 * B₁) ^ 2 ≤ (2 * (B₁ + ‖W‖) * x₀) ^ 2 := by
            rw [mul_pow (2 * (B₁ + ‖W‖)) x₀ 2, hx₀_sq]
            have heq : (2 * (B₁ + ‖W‖)) ^ 2 * (B₁ / (B₁ + ‖W‖)) = 4 * B₁ * (B₁ + ‖W‖) := by
              field_simp [hden.ne']
              ring
            rw [heq]
            nlinarith
          nlinarith [mul_nonneg hden.le (Real.sqrt_nonneg (B₁ / (B₁ + ‖W‖)))]
        have hdiff : ((B₁ + ‖W‖) * x ^ 2 - 3 * B₁ * x - B₁) / 6 - (-(B₁ / 2) * x₀) =
            ((x - x₀) * ((B₁ + ‖W‖) * (x + x₀) - 3 * B₁) + ((B₁ + ‖W‖) * x₀ ^ 2 - B₁)) / 6 := by
          ring
        rw [hzero, add_zero] at hdiff
        have hnn : 0 ≤ (x - x₀) * ((B₁ + ‖W‖) * (x + x₀) - 3 * B₁) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · rw [maMindaDiffLowerAux_of_between (not_le.mp h2) (not_le.mp h5)]
        have hdiff : ((B₁ + ‖W‖) * x ^ 2 - 3 * B₁ * x - B₁) / 6 -
            (-B₁ / 6 - 3 * B₁ ^ 2 / (8 * ‖W‖ + 8 * B₁)) =
            (2 * (B₁ + ‖W‖) * x - 3 * B₁) ^ 2 / (24 * (B₁ + ‖W‖)) := by
          rw [show 8 * ‖W‖ + 8 * B₁ = 8 * (B₁ + ‖W‖) by ring]
          field_simp [hden.ne']
          ring
        have hnn : 0 ≤ (2 * (B₁ + ‖W‖) * x - 3 * B₁) ^ 2 / (24 * (B₁ + ‖W‖)) := by positivity
        linarith

private lemma maMindaBidiscFunctional_one_zero (B₁ : ℝ) (W ε : ℂ) :
    maMindaBidiscFunctional B₁ W ε 1 0 = (‖W‖ - 3 * B₁) / 6 := by
  rw [maMindaBidiscFunctional_def]
  simp only [one_pow, norm_one, sub_self, ofReal_zero, mul_zero, add_zero, mul_one, norm_div,
    Complex.norm_ofNat]
  ring

private lemma maMindaBidiscFunctional_zero_one {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) {ε : ℂ}
    (hε : ‖ε‖ = 1) : maMindaBidiscFunctional B₁ W ε 0 1 = B₁ / 6 := by
  rw [maMindaBidiscFunctional_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_zero,
    sub_zero, ofReal_one, mul_one, zero_add, norm_mul, norm_div, hε, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hB₁.le, Complex.norm_ofNat]

private lemma maMindaBidiscFunctional_lower_witness_eval {B₁ : ℝ} {W ε : ℂ} (hε : ‖ε‖ = 1)
    (hW : W ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) :
    maMindaBidiscFunctional B₁ W ε (r : ℂ) (-(starRingEnd ℂ ε) * (W / (‖W‖ : ℂ))) =
      |(‖W‖ / 6) * r ^ 2 - (B₁ / 6) * (1 - r ^ 2)| - (B₁ / 2) * r := by
  rw [maMindaBidiscFunctional_def]
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hε_mul : ε * starRingEnd ℂ ε = 1 := by
    rw [mul_comm, Complex.conj_mul', hε, ofReal_one, one_pow]
  have hW_ne : (‖W‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hW)
  have hfactor :
      (W / 6) * (r : ℂ) ^ 2 +
          ε * ((B₁ : ℂ) / 6) * ((1 - ‖(r : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            (-(starRingEnd ℂ ε) * (W / (‖W‖ : ℂ))) =
        ((((‖W‖ / 6) * r ^ 2 - (B₁ / 6) * (1 - r ^ 2) : ℝ) : ℂ)) * (W / (‖W‖ : ℂ)) := by
    rw [hnorm_r]
    push_cast
    calc (W / 6) * (r : ℂ) ^ 2 +
            ε * ((B₁ : ℂ) / 6) * (1 - (r : ℂ) ^ 2) * (-(starRingEnd ℂ ε) * (W / (‖W‖ : ℂ)))
        = (W / (‖W‖ : ℂ)) * (((‖W‖ : ℂ) / 6) * (r : ℂ) ^ 2) -
            (ε * starRingEnd ℂ ε) * (((B₁ : ℂ) / 6) * (1 - (r : ℂ) ^ 2)) * (W / (‖W‖ : ℂ)) := by
          field_simp [hW_ne]
          ring
      _ = (((‖W‖ : ℂ) / 6) * (r : ℂ) ^ 2 - ((B₁ : ℂ) / 6) * (1 - (r : ℂ) ^ 2)) *
            (W / (‖W‖ : ℂ)) := by
          rw [hε_mul]
          ring
  rw [hfactor, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg W), div_self (norm_ne_zero_iff.mpr hW), mul_one,
    Real.norm_eq_abs, hnorm_r]

private lemma lower_witness_caratheodory {B₁ : ℝ} {W ε : ℂ} (hε : ‖ε‖ = 1) (hW : W ≠ 0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let t₂ : ℂ := -(starRingEnd ℂ ε) * (W / (‖W‖ : ℂ))
    IsNormalizedCaratheodory (caratheodoryExtremalTwo (r : ℂ) t₂) ∧
      ‖(r : ℂ)‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧
      deriv (caratheodoryExtremalTwo (r : ℂ) t₂) 0 = 2 * (r : ℂ) ∧
      iteratedDeriv 2 (caratheodoryExtremalTwo (r : ℂ) t₂) 0 / 2 =
        2 * (r : ℂ) ^ 2 + 2 * ((1 - ‖(r : ℂ)‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      maMindaBidiscFunctional B₁ W ε (r : ℂ) t₂ =
        |(‖W‖ / 6) * r ^ 2 - (B₁ / 6) * (1 - r ^ 2)| - (B₁ / 2) * r := by
  intro t₂
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have ht₂_norm : ‖t₂‖ = 1 := by
    simp only [t₂, norm_mul, norm_neg, Complex.norm_conj, hε, one_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hW_pos.le, div_self hW_pos.ne']
  have hnorm_r : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  exact ⟨isNormalizedCaratheodory_caratheodoryExtremalTwo hnorm_r ht₂_norm.le, hnorm_r.le,
    ht₂_norm.le, deriv_caratheodoryExtremalTwo_zero _ _,
    iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two _ _,
    maMindaBidiscFunctional_lower_witness_eval hε hW hr0⟩

/-- **Sharp Carathéodory attainment of the upper bound.** For `0 < B₁`, `W : ℂ`, and `‖ε‖ = 1`,
there exists a normalized Carathéodory function `p` whose second-order bidisc parameters `(t₁, t₂)`
attain `maMindaDiffUpperAux B₁ W`. -/
theorem exists_isNormalizedCaratheodory_bidisc_eq_upper {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) {ε : ℂ}
    (hε : ‖ε‖ = 1) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ∃ t₁ t₂ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ deriv p 0 = 2 * t₁ ∧
        iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
        maMindaBidiscFunctional B₁ W ε t₁ t₂ = maMindaDiffUpperAux B₁ W := by
  by_cases h4 : 4 * B₁ ≤ ‖W‖
  · refine ⟨caratheodoryExtremalOne 1, isNormalizedCaratheodory_caratheodoryExtremalOne_one,
      1, 0, by simp, by simp, deriv_caratheodoryExtremalOne_zero 1, ?_, ?_⟩
    · rw [iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two]
      simp
    · rw [maMindaDiffUpperAux_of_ge h4, maMindaBidiscFunctional_one_zero B₁ W ε]
  · refine ⟨caratheodoryExtremalTwo 0 1, isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one,
      0, 1, by simp, by simp, deriv_caratheodoryExtremalTwo_zero 0 1,
      iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two 0 1, ?_⟩
    rw [maMindaDiffUpperAux_of_lt (not_le.mp h4), maMindaBidiscFunctional_zero_one hB₁ W hε]

/-- **Sharp Carathéodory attainment of the lower bound.** For `0 < B₁`, `W : ℂ`, and `‖ε‖ = 1`,
there exists a normalized Carathéodory function `p` whose second-order bidisc parameters `(t₁, t₂)`
attain `maMindaDiffLowerAux B₁ W`. -/
theorem exists_isNormalizedCaratheodory_bidisc_eq_lower {B₁ : ℝ} (hB₁ : 0 < B₁) (W : ℂ) {ε : ℂ}
    (hε : ‖ε‖ = 1) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ∃ t₁ t₂ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ deriv p 0 = 2 * t₁ ∧
        iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
        maMindaBidiscFunctional B₁ W ε t₁ t₂ = maMindaDiffLowerAux B₁ W := by
  by_cases h2 : 2 * ‖W‖ ≤ B₁
  · refine ⟨caratheodoryExtremalOne 1, isNormalizedCaratheodory_caratheodoryExtremalOne_one,
      1, 0, by simp, by simp, deriv_caratheodoryExtremalOne_zero 1, ?_, ?_⟩
    · rw [iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two]
      simp
    · rw [maMindaDiffLowerAux_of_two_mul_le h2, maMindaBidiscFunctional_one_zero B₁ W ε]
  · have hW_ne : W ≠ 0 := norm_pos_iff.mp (by linarith)
    have hden : 0 < B₁ + ‖W‖ := by linarith
    by_cases h5 : 5 * B₁ ≤ 4 * ‖W‖
    · let r : ℝ := Real.sqrt (B₁ / (B₁ + ‖W‖))
      have hr_sq : r ^ 2 = B₁ / (B₁ + ‖W‖) := Real.sq_sqrt (div_nonneg hB₁.le hden.le)
      have hr_lt : r < 1 := by
        have hsq_lt : r ^ 2 < 1 := by
          rw [hr_sq, div_lt_one hden]
          linarith
        nlinarith [Real.sqrt_nonneg (B₁ / (B₁ + ‖W‖))]
      obtain ⟨hp, ht₁, ht₂, hp₁, hp₂, hev⟩ :=
        lower_witness_caratheodory (B₁ := B₁) hε hW_ne (Real.sqrt_nonneg _) hr_lt
      refine ⟨_, hp, (r : ℂ), _, ht₁, ht₂, hp₁, hp₂, ?_⟩
      rw [hev, maMindaDiffLowerAux_of_five_le hB₁ h5]
      have hzero : (‖W‖ / 6) * r ^ 2 - (B₁ / 6) * (1 - r ^ 2) = 0 := by
        rw [hr_sq]
        field_simp [hden.ne']
        ring
      rw [hzero, abs_zero, zero_sub]
      ring
    · let r : ℝ := 3 * B₁ / (2 * (B₁ + ‖W‖))
      obtain ⟨hp, ht₁, ht₂, hp₁, hp₂, hev⟩ :=
        lower_witness_caratheodory (B₁ := B₁) hε hW_ne (by positivity : 0 ≤ r)
          (by rw [div_lt_one (by positivity)]; linarith)
      refine ⟨_, hp, (r : ℂ), _, ht₁, ht₂, hp₁, hp₂, ?_⟩
      rw [hev, maMindaDiffLowerAux_of_between (not_le.mp h2) (not_le.mp h5)]
      have hval : (‖W‖ / 6) * r ^ 2 - (B₁ / 6) * (1 - r ^ 2) =
          (B₁ * (5 * B₁ - 4 * ‖W‖)) / (24 * (B₁ + ‖W‖)) := by
        dsimp only [r]
        field_simp [hden.ne']
        ring
      have hpos : 0 ≤ (‖W‖ / 6) * r ^ 2 - (B₁ / 6) * (1 - r ^ 2) := by
        rw [hval]
        exact div_nonneg (mul_nonneg hB₁.le (by linarith)) (by positivity)
      rw [abs_of_nonneg hpos, hval, show 8 * ‖W‖ + 8 * B₁ = 8 * (B₁ + ‖W‖) by ring]
      dsimp only [r]
      field_simp [hden.ne']
      ring

end BidiscExtremal

/-! ### Strict norm monotonicity and upper/lower bound invariance characterizations -/

section Invariance

/-- For `0 < B₁` and `B₂ : ℂ`, `‖(B₁ : ℂ) ^ 2 + B₂‖ = ‖2 * (B₁ : ℂ) ^ 2 - B₂‖` holds if and only
if `B₂.re = B₁ ^ 2 / 2`. -/
theorem norm_sq_add_eq_norm_two_sq_sub_iff {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) :
    ‖(B₁ : ℂ) ^ 2 + B₂‖ = ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ ↔ B₂.re = B₁ ^ 2 / 2 := by
  have hsq_iff : ‖(B₁ : ℂ) ^ 2 + B₂‖ = ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ ↔
      ‖(B₁ : ℂ) ^ 2 + B₂‖ ^ 2 = ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ ^ 2 := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    nlinarith [norm_nonneg ((B₁ : ℂ) ^ 2 + B₂), norm_nonneg (2 * (B₁ : ℂ) ^ 2 - B₂)]
  rw [hsq_iff, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  have hdiff : normSq (2 * (B₁ : ℂ) ^ 2 - B₂) - normSq ((B₁ : ℂ) ^ 2 + B₂) =
      6 * B₁ ^ 2 * (B₁ ^ 2 / 2 - B₂.re) := by
    simp only [normSq_apply, add_re, sub_re, mul_re, sq, ofReal_re, ofReal_im, mul_im, add_im,
      sub_im, re_ofNat, im_ofNat]
    ring
  have hB₁_sq : 0 < B₁ ^ 2 := sq_pos_of_pos hB₁
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> nlinarith

/-- **Upper-bound invariance in the small-modulus regime.** When
`max ‖(B₁ : ℂ) ^ 2 + B₂‖ ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ < 4 * B₁`, both `coeffDiffUpperBound B₁ B₂` and
`invCoeffDiffUpperBound B₁ B₂` equal `B₁ / 6`. -/
theorem coeffDiffUpperBound_eq_invCoeffDiffUpperBound_of_max_lt {B₁ : ℝ} {B₂ : ℂ}
    (hmax : max ‖(B₁ : ℂ) ^ 2 + B₂‖ ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ < 4 * B₁) :
    coeffDiffUpperBound B₁ B₂ = B₁ / 6 ∧ invCoeffDiffUpperBound B₁ B₂ = B₁ / 6 := by
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hmax
  exact ⟨coeffDiffUpperBound_of_lt h1, invCoeffDiffUpperBound_of_lt h2⟩

/-- **Exact characterization of upper-bound invariance.** For `0 < B₁` and `B₂ : ℂ`,
`coeffDiffUpperBound B₁ B₂ = invCoeffDiffUpperBound B₁ B₂` holds if and only if either both
`‖(B₁ : ℂ) ^ 2 + B₂‖ ≤ 4 * B₁` and `‖2 * (B₁ : ℂ) ^ 2 - B₂‖ ≤ 4 * B₁`, or `B₂.re = B₁ ^ 2 / 2`. -/
theorem coeffDiffUpperBound_eq_invCoeffDiffUpperBound_iff {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) :
    coeffDiffUpperBound B₁ B₂ = invCoeffDiffUpperBound B₁ B₂ ↔
      (‖(B₁ : ℂ) ^ 2 + B₂‖ ≤ 4 * B₁ ∧ ‖2 * (B₁ : ℂ) ^ 2 - B₂‖ ≤ 4 * B₁) ∨ B₂.re = B₁ ^ 2 / 2 := by
  rw [← norm_sq_add_eq_norm_two_sq_sub_iff hB₁ B₂]
  set a : ℝ := ‖(B₁ : ℂ) ^ 2 + B₂‖
  set b : ℝ := ‖2 * (B₁ : ℂ) ^ 2 - B₂‖
  rw [coeffDiffUpperBound_def, invCoeffDiffUpperBound_def, maMindaDiffUpperAux_def,
    maMindaDiffUpperAux_def]
  change (if 4 * B₁ ≤ a then (a - 3 * B₁) / 6 else B₁ / 6) =
      (if 4 * B₁ ≤ b then (b - 3 * B₁) / 6 else B₁ / 6) ↔
    (a ≤ 4 * B₁ ∧ b ≤ 4 * B₁) ∨ a = b
  by_cases ha : 4 * B₁ ≤ a <;> by_cases hb : 4 * B₁ ≤ b <;> simp only [ha, hb, ↓reduceIte]
  · refine ⟨fun h ↦ Or.inr (by linarith), ?_⟩
    rintro (⟨h1, h2⟩ | hab)
    · rw [le_antisymm h1 ha, le_antisymm h2 hb]
    · rw [hab]
  · refine ⟨fun h ↦ Or.inl ⟨by linarith, le_of_not_ge hb⟩, ?_⟩
    rintro (⟨h1, _⟩ | hab)
    · rw [le_antisymm h1 ha]
      ring
    · exact absurd (hab ▸ ha) hb
  · refine ⟨fun h ↦ Or.inl ⟨le_of_not_ge ha, by linarith⟩, ?_⟩
    rintro (⟨_, h2⟩ | hab)
    · rw [le_antisymm h2 hb]
      ring
    · exact absurd (hab.symm ▸ hb) ha
  · exact ⟨fun _ ↦ Or.inl ⟨le_of_not_ge ha, le_of_not_ge hb⟩, fun _ ↦ trivial⟩

private noncomputable def lowerAuxScalar (B₁ w : ℝ) : ℝ :=
  if 2 * w ≤ B₁ then (w - 3 * B₁) / 6
  else if 5 * B₁ ≤ 4 * w then -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + w))
  else -B₁ / 6 - 3 * B₁ ^ 2 / (8 * w + 8 * B₁)

private lemma lowerAuxScalar_junction_half {B₁ : ℝ} (hB₁ : 0 < B₁) :
    -B₁ / 6 - 3 * B₁ ^ 2 / (8 * (B₁ / 2) + 8 * B₁) = (B₁ / 2 - 3 * B₁) / 6 := by
  field_simp [hB₁.ne']
  ring

private lemma lowerAuxScalar_junction_five_fourths {B₁ : ℝ} (hB₁ : 0 < B₁) :
    -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + 5 * B₁ / 4)) =
      -B₁ / 6 - 3 * B₁ ^ 2 / (8 * (5 * B₁ / 4) + 8 * B₁) := by
  have hfrac : B₁ / (B₁ + 5 * B₁ / 4) = 4 / 9 := by
    field_simp [hB₁.ne']
    ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), hsqrt4, hsqrt9]
  rw [hfrac, hsqrt]
  field_simp [hB₁.ne']
  ring

private lemma strictMonoOn_lowerAuxScalar {B₁ : ℝ} (hB₁ : 0 < B₁) :
    StrictMonoOn (lowerAuxScalar B₁) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hseg2 : ∀ {x y : ℝ}, 0 ≤ x → x < y →
      -B₁ / 6 - 3 * B₁ ^ 2 / (8 * x + 8 * B₁) < -B₁ / 6 - 3 * B₁ ^ 2 / (8 * y + 8 * B₁) := by
    intro x y hx hxy
    have hdiv := div_lt_div_of_pos_left (by positivity : 0 < 3 * B₁ ^ 2)
      (by linarith : 0 < 8 * x + 8 * B₁) (by linarith : 8 * x + 8 * B₁ < 8 * y + 8 * B₁)
    linarith
  have hseg3 : ∀ {x y : ℝ}, 0 ≤ x → x < y →
      -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + x)) < -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + y)) := by
    intro x y hx hxy
    have hlt : B₁ / (B₁ + y) < B₁ / (B₁ + x) :=
      div_lt_div_of_pos_left hB₁ (by linarith) (by linarith)
    have hsqrt : Real.sqrt (B₁ / (B₁ + y)) < Real.sqrt (B₁ / (B₁ + x)) :=
      Real.sqrt_lt_sqrt (div_nonneg hB₁.le (by linarith)) hlt
    nlinarith
  have hto5 : ∀ {x : ℝ}, 0 ≤ x → 4 * x < 5 * B₁ → 5 * B₁ ≤ 4 * b →
      -B₁ / 6 - 3 * B₁ ^ 2 / (8 * x + 8 * B₁) < lowerAuxScalar B₁ b := fun {x} hx hx5 hb5 ↦ by
    have hb2 : ¬ 2 * b ≤ B₁ := by linarith
    have hb_ge : 5 * B₁ / 4 ≤ b := by linarith
    calc -B₁ / 6 - 3 * B₁ ^ 2 / (8 * x + 8 * B₁)
        < -B₁ / 6 - 3 * B₁ ^ 2 / (8 * (5 * B₁ / 4) + 8 * B₁) := hseg2 hx (by linarith)
      _ = -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + 5 * B₁ / 4)) :=
          (lowerAuxScalar_junction_five_fourths hB₁).symm
      _ ≤ -(B₁ / 2) * Real.sqrt (B₁ / (B₁ + b)) :=
          hb_ge.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hseg3 (by positivity) h).le)
      _ = lowerAuxScalar B₁ b := by simp [lowerAuxScalar, hb2, hb5]
  have hval_half : lowerAuxScalar B₁ (B₁ / 2) = (B₁ / 2 - 3 * B₁) / 6 := by
    have hle : 2 * (B₁ / 2) ≤ B₁ := by linarith
    simp [lowerAuxScalar, hle]
  by_cases ha2 : 2 * a ≤ B₁
  · by_cases hb2 : 2 * b ≤ B₁
    · simp only [lowerAuxScalar, ha2, hb2, ↓reduceIte]
      linarith
    · have h1 : lowerAuxScalar B₁ a ≤ lowerAuxScalar B₁ (B₁ / 2) := by
        have hle : 2 * (B₁ / 2) ≤ B₁ := by linarith
        simp only [lowerAuxScalar, ha2, hle, ↓reduceIte]
        linarith
      refine lt_of_le_of_lt h1 ?_
      rw [hval_half, ← lowerAuxScalar_junction_half hB₁]
      by_cases hb5 : 5 * B₁ ≤ 4 * b
      · exact hto5 (by positivity) (by linarith) hb5
      · simp only [lowerAuxScalar, hb2, hb5, ↓reduceIte]
        exact hseg2 (by positivity) (by linarith)
  · have hb2 : ¬ 2 * b ≤ B₁ := by linarith
    by_cases ha5 : 5 * B₁ ≤ 4 * a
    · have hb5 : 5 * B₁ ≤ 4 * b := by linarith
      simp only [lowerAuxScalar, ha2, ha5, hb2, hb5, ↓reduceIte]
      exact hseg3 ha0 hab
    · by_cases hb5 : 5 * B₁ ≤ 4 * b
      · simp only [lowerAuxScalar, ha2, ha5, ↓reduceIte]
        exact hto5 ha0 (not_le.mp ha5) hb5
      · simp only [lowerAuxScalar, ha2, ha5, hb2, hb5, ↓reduceIte]
        exact hseg2 ha0 hab

/-- **Strict norm monotonicity of `Complex.maMindaDiffLowerAux`.** For `0 < B₁` and `W₁, W₂ : ℂ`
with `‖W₁‖ < ‖W₂‖`, `maMindaDiffLowerAux B₁ W₁ < maMindaDiffLowerAux B₁ W₂`. -/
theorem strictMono_maMindaDiffLowerAux_norm {B₁ : ℝ} (hB₁ : 0 < B₁) {W₁ W₂ : ℂ}
    (hW : ‖W₁‖ < ‖W₂‖) : maMindaDiffLowerAux B₁ W₁ < maMindaDiffLowerAux B₁ W₂ :=
  strictMonoOn_lowerAuxScalar hB₁ (norm_nonneg W₁) (norm_nonneg W₂) hW

/-- For `0 < B₁` and `W₁, W₂ : ℂ`, `maMindaDiffLowerAux B₁ W₁ = maMindaDiffLowerAux B₁ W₂` holds if
and only if `‖W₁‖ = ‖W₂‖`. -/
theorem maMindaDiffLowerAux_eq_iff {B₁ : ℝ} (hB₁ : 0 < B₁) (W₁ W₂ : ℂ) :
    maMindaDiffLowerAux B₁ W₁ = maMindaDiffLowerAux B₁ W₂ ↔ ‖W₁‖ = ‖W₂‖ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [maMindaDiffLowerAux_def, h]⟩
  rcases lt_trichotomy ‖W₁‖ ‖W₂‖ with hlt | heq | hgt
  · exact absurd h (strictMono_maMindaDiffLowerAux_norm hB₁ hlt).ne
  · exact heq
  · exact absurd h.symm (strictMono_maMindaDiffLowerAux_norm hB₁ hgt).ne

/-- **Lower- and upper-bound invariance at `B₂ = B₁ ^ 2 / 2`.** For every `B₁ : ℝ`, both the lower
bounds and the upper bounds on direct and inverse initial coefficient differences coincide when
`B₂ = ((B₁ : ℂ) ^ 2) / 2`. -/
theorem coeffDiffLowerBound_eq_invCoeffDiffLowerBound_of_eq_half_sq (B₁ : ℝ) :
    coeffDiffLowerBound B₁ (((B₁ : ℂ) ^ 2) / 2) = invCoeffDiffLowerBound B₁ (((B₁ : ℂ) ^ 2) / 2) ∧
      coeffDiffUpperBound B₁ (((B₁ : ℂ) ^ 2) / 2) =
        invCoeffDiffUpperBound B₁ (((B₁ : ℂ) ^ 2) / 2) := by
  have heq : (B₁ : ℂ) ^ 2 + ((B₁ : ℂ) ^ 2) / 2 =
      2 * (B₁ : ℂ) ^ 2 - ((B₁ : ℂ) ^ 2) / 2 := by ring
  exact ⟨by rw [coeffDiffLowerBound_def, invCoeffDiffLowerBound_def, heq],
    by rw [coeffDiffUpperBound_def, invCoeffDiffUpperBound_def, heq]⟩

/-- **Exact characterization of lower-bound invariance for complex `B₂`.** For `0 < B₁` and
`B₂ : ℂ`, `coeffDiffLowerBound B₁ B₂ = invCoeffDiffLowerBound B₁ B₂` holds if and only if
`B₂.re = B₁ ^ 2 / 2`. -/
theorem coeffDiffLowerBound_eq_invCoeffDiffLowerBound_iff {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℂ) :
    coeffDiffLowerBound B₁ B₂ = invCoeffDiffLowerBound B₁ B₂ ↔ B₂.re = B₁ ^ 2 / 2 := by
  rw [coeffDiffLowerBound_def, invCoeffDiffLowerBound_def, maMindaDiffLowerAux_eq_iff hB₁,
    norm_sq_add_eq_norm_two_sq_sub_iff hB₁ B₂]

/-- **Exact characterization of lower-bound invariance for real `B₂`.** For `0 < B₁` and `B₂ : ℝ`,
`coeffDiffLowerBound B₁ (B₂ : ℂ) = invCoeffDiffLowerBound B₁ (B₂ : ℂ)` holds if and only if
`B₂ = B₁ ^ 2 / 2`. -/
theorem coeffDiffLowerBound_eq_invCoeffDiffLowerBound_real_iff {B₁ : ℝ} (hB₁ : 0 < B₁) (B₂ : ℝ) :
    coeffDiffLowerBound B₁ (B₂ : ℂ) = invCoeffDiffLowerBound B₁ (B₂ : ℂ) ↔ B₂ = B₁ ^ 2 / 2 := by
  simpa using coeffDiffLowerBound_eq_invCoeffDiffLowerBound_iff hB₁ (B₂ : ℂ)

end Invariance

end Papers.arxiv_2606_13112
