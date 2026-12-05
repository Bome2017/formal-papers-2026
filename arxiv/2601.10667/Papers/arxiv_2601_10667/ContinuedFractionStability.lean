module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuxing Zhou, "Stable
   evaluation of derivatives for barycentric and continued fraction representations of rational
   functions", arXiv:2601.10667 (v2), https://arxiv.org/abs/2601.10667, DOI:
   https://doi.org/10.1007/s40687-026-00655-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Cancellation
public import Papers.arxiv_2601_10667.ThieleContinuedFraction

import Mathlib.Tactic.Positivity

/-!
# Floating-Point Stability and Backward Error Analysis of Continued Fractions

Formalization of Theorem 1 and the floating-point stability analysis of continued fraction
evaluators from Tobin A. Driscoll and Yuxing Zhou, *Stable evaluation of derivatives for
barycentric and continued fraction representations of rational functions* (`arXiv:2601.10667v2`,
`main.tex`, Section 3 , compiled lines
199–230).

Whereas the source paper uses 1-based indexing for `n` terms `a_1, ..., a_n` and
`b_0, b_1, ..., b_n`, `Papers.arxiv_2601_10667.ThieleContinuedFraction` represents coefficients
on `Fin (n + 1) → 𝕜` with `a 0` unused. Under this indexing:

- The tail-ordered evaluator `Papers.arxiv_2601_10667.cfTailSeq` /
  `Papers.arxiv_2601_10667.cfTailEval` corresponds to the classic backward iteration in
  , and `Papers.arxiv_2601_10667.flCfTailSeq` /
  `Papers.arxiv_2601_10667.flCfTailEval` model its IEEE rounded execution.
- The single-division evaluator `Papers.arxiv_2601_10667.cfOneDivPair` /
  `Papers.arxiv_2601_10667.cfOneDivEval` corresponds to , and
  `Papers.arxiv_2601_10667.flCfOneDivPair` / `Papers.arxiv_2601_10667.flCfOneDivEval` model
  its IEEE rounded execution.

## Main declarations

- **IEEE relative rounding**: `Papers.arxiv_2601_10667.IsRelFloatRound`,
  `Papers.arxiv_2601_10667.isRelFloatRound_def`,
  `Papers.arxiv_2601_10667.isRelFloatRound_iff`,
  `Papers.arxiv_2601_10667.isRelFloatRound_real_iff`,
  `Papers.arxiv_2601_10667.isRelFloatRound_self`,
  `Papers.arxiv_2601_10667.IsRelFloatRound.norm_sub_le`,
  `Papers.arxiv_2601_10667.IsRelFloatRound.norm_le`,
  `Papers.arxiv_2601_10667.isRelFloatRound_one_add`,
  `Papers.arxiv_2601_10667.isRelFloatRound_mul_one_add`,
  `Papers.arxiv_2601_10667.isRelFloatRound_div_one_add`,
  `Papers.arxiv_2601_10667.isRelFloatRound_add_one_add`,
  `Papers.arxiv_2601_10667.exists_isRelFloatRound`,
  `Papers.arxiv_2601_10667.exists_not_isRelFloatRound`.
- **Operation conditioning**: `Papers.arxiv_2601_10667.norm_mul_one_add_left_sub`,
  `Papers.arxiv_2601_10667.norm_mul_one_add_right_sub`,
  `Papers.arxiv_2601_10667.norm_mul_one_add_sub_le`,
  `Papers.arxiv_2601_10667.norm_div_one_add_left_sub`,
  `Papers.arxiv_2601_10667.norm_div_one_add_right_sub_le`,
  `Papers.arxiv_2601_10667.relAddCondNum`, `Papers.arxiv_2601_10667.relAddCondNum_def`,
  `Papers.arxiv_2601_10667.relAddCondNum_comm`, `Papers.arxiv_2601_10667.relAddCondNum_nonneg`,
  `Papers.arxiv_2601_10667.one_le_relAddCondNum`,
  `Papers.arxiv_2601_10667.relAddCondNum_eq_zero_of_add_eq_zero`,
  `Papers.arxiv_2601_10667.norm_add_one_add_sub_div_le`,
  `Papers.arxiv_2601_10667.relAddCondNum_attained_real`,
  `Papers.arxiv_2601_10667.relAddCondNum_mul_left`,
  `Papers.arxiv_2601_10667.relAddCondNum_mul_right`,
  `Papers.arxiv_2601_10667.relAddCondNum_real_eq_inv_cancellationRatio`.
- **Theorem 1 condition-number equivalence**:
  `Papers.arxiv_2601_10667.relAddCondNum_cfOneDiv_eq_cfTail`,
  `Papers.arxiv_2601_10667.relAddCondNum_cfOneDiv_zero_eq_cfTail`,
  `Papers.arxiv_2601_10667.relAddCondNum_tcfOneDiv_eq_tcfTail`.
- **Rounded evaluators & backward stability**: `Papers.arxiv_2601_10667.flCfTailSeq`,
  `Papers.arxiv_2601_10667.flCfTailEval`, `Papers.arxiv_2601_10667.flCfOneDivPair`,
  `Papers.arxiv_2601_10667.flCfOneDivEval`,
  `Papers.arxiv_2601_10667.isRelFloatRound_flCfTailSeq_step`,
  `Papers.arxiv_2601_10667.isRelFloatRound_flCfTailEval`,
  `Papers.arxiv_2601_10667.isRelFloatRound_flCfOneDivPair_step`,
  `Papers.arxiv_2601_10667.isRelFloatRound_flCfOneDivPair_zero`,
  `Papers.arxiv_2601_10667.isRelFloatRound_flCfOneDivEval`,
  `Papers.arxiv_2601_10667.flCfTailEval_eq_cfTailEval_perturbed`,
  `Papers.arxiv_2601_10667.flCfOneDivEval_eq_cfTailEval_perturbed`,
  `Papers.arxiv_2601_10667.theorem1_same_stability`.
- **Concrete 3-node witnesses**: `Papers.arxiv_2601_10667.tcf_stability_three_node_witness`,
  `Papers.arxiv_2601_10667.tcf_stability_cancellation_witness`.

## Source correspondence

- `main.tex` (`arXiv:2601.10667v2`), Section 3 (,
  compiled lines 199–230):
  - Relative rounding & unit condition numbers: `Papers.arxiv_2601_10667.IsRelFloatRound`,
    `Papers.arxiv_2601_10667.isRelFloatRound_one_add`,
    `Papers.arxiv_2601_10667.isRelFloatRound_mul_one_add`,
    `Papers.arxiv_2601_10667.isRelFloatRound_div_one_add`,
    `Papers.arxiv_2601_10667.isRelFloatRound_add_one_add`,
    `Papers.arxiv_2601_10667.norm_mul_one_add_left_sub`,
    `Papers.arxiv_2601_10667.norm_mul_one_add_sub_le`,
    `Papers.arxiv_2601_10667.norm_div_one_add_left_sub`,
    `Papers.arxiv_2601_10667.norm_div_one_add_right_sub_le`.
  - Addition conditioning & scaling invariance: `Papers.arxiv_2601_10667.relAddCondNum`,
    `Papers.arxiv_2601_10667.norm_add_one_add_sub_div_le`,
    `Papers.arxiv_2601_10667.relAddCondNum_attained_real`,
    `Papers.arxiv_2601_10667.relAddCondNum_mul_left`,
    `Papers.arxiv_2601_10667.relAddCondNum_mul_right`,
    `Papers.arxiv_2601_10667.relAddCondNum_real_eq_inv_cancellationRatio`.
  - Theorem 1 and  (lines 218–230):
    `Papers.arxiv_2601_10667.relAddCondNum_cfOneDiv_eq_cfTail`,
    `Papers.arxiv_2601_10667.relAddCondNum_cfOneDiv_zero_eq_cfTail`,
    `Papers.arxiv_2601_10667.relAddCondNum_tcfOneDiv_eq_tcfTail`,
    `Papers.arxiv_2601_10667.theorem1_same_stability`.
  - Rounded  (lines 199–207) and
    (lines 208–217) backward stability and `IsRelFloatRound` step bridges:
    `Papers.arxiv_2601_10667.flCfTailSeq`, `Papers.arxiv_2601_10667.flCfTailEval`,
    `Papers.arxiv_2601_10667.flCfOneDivPair`, `Papers.arxiv_2601_10667.flCfOneDivEval`,
    `Papers.arxiv_2601_10667.isRelFloatRound_flCfTailSeq_step`,
    `Papers.arxiv_2601_10667.isRelFloatRound_flCfTailEval`,
    `Papers.arxiv_2601_10667.isRelFloatRound_flCfOneDivPair_step`,
    `Papers.arxiv_2601_10667.isRelFloatRound_flCfOneDivPair_zero`,
    `Papers.arxiv_2601_10667.isRelFloatRound_flCfOneDivEval`,
    `Papers.arxiv_2601_10667.flCfTailEval_eq_cfTailEval_perturbed`,
    `Papers.arxiv_2601_10667.flCfOneDivEval_eq_cfTailEval_perturbed`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10667

section RelFloatRound

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Standard IEEE-style relative floating-point rounding predicate in a normed field `𝕜`:
`xHat` rounds `x` within unit roundoff bound `u` if `xHat = x * (1 + δ)` for some `δ : 𝕜` with
`‖δ‖ ≤ u`. -/
def IsRelFloatRound (u : ℝ) (x xHat : 𝕜) : Prop :=
  ∃ δ : 𝕜, ‖δ‖ ≤ u ∧ xHat = x * (1 + δ)

/-- Definitional unfolding of `Papers.arxiv_2601_10667.IsRelFloatRound`. -/
theorem isRelFloatRound_def (u : ℝ) (x xHat : 𝕜) :
    IsRelFloatRound u x xHat = (∃ δ : 𝕜, ‖δ‖ ≤ u ∧ xHat = x * (1 + δ)) := by rfl

/-- Equational characterization of `Papers.arxiv_2601_10667.IsRelFloatRound`. -/
@[simp, grind =] theorem isRelFloatRound_iff (u : ℝ) (x xHat : 𝕜) :
    IsRelFloatRound u x xHat ↔ ∃ δ : 𝕜, ‖δ‖ ≤ u ∧ xHat = x * (1 + δ) := by rfl

/-- Equivalence between `Papers.arxiv_2601_10667.IsRelFloatRound` over `ℝ` and
`FloatingPoint.IsFloatRound`. -/
theorem isRelFloatRound_real_iff (u x xHat : ℝ) :
    IsRelFloatRound u x xHat ↔ FloatingPoint.IsFloatRound u x xHat := by
  rw [isRelFloatRound_iff, FloatingPoint.isFloatRound_iff]; simp only [Real.norm_eq_abs]

/-- Every element rounds to itself for any nonnegative error bound `u`. -/
theorem isRelFloatRound_self {u : ℝ} (hu : 0 ≤ u) (x : 𝕜) : IsRelFloatRound u x x :=
  ⟨0, by simpa using hu, by ring⟩

/-- Any rounding bound `u` realized by `Papers.arxiv_2601_10667.IsRelFloatRound` is
nonnegative. -/
theorem IsRelFloatRound.nonneg {u : ℝ} {x xHat : 𝕜} (h : IsRelFloatRound u x xHat) : 0 ≤ u := by
  rcases h with ⟨δ, hδ, _⟩; exact le_trans (norm_nonneg δ) hδ

/-- Monotonicity of `Papers.arxiv_2601_10667.IsRelFloatRound` in the error bound `u`. -/
theorem IsRelFloatRound.mono {u v : ℝ} {x xHat : 𝕜} (h : IsRelFloatRound u x xHat)
    (huv : u ≤ v) : IsRelFloatRound v x xHat := by
  rcases h with ⟨δ, hδ, hx⟩; exact ⟨δ, le_trans hδ huv, hx⟩

/-- Forward absolute error bound implied by `Papers.arxiv_2601_10667.IsRelFloatRound`:
`‖xHat - x‖ ≤ u * ‖x‖`. -/
theorem IsRelFloatRound.norm_sub_le {u : ℝ} {x xHat : 𝕜} (h : IsRelFloatRound u x xHat) :
    ‖xHat - x‖ ≤ u * ‖x‖ := by
  rcases h with ⟨δ, hδ, rfl⟩
  rw [show x * (1 + δ) - x = δ * x by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hδ (norm_nonneg x)

/-- Magnitude propagation bound implied by `Papers.arxiv_2601_10667.IsRelFloatRound`:
`‖xHat‖ ≤ (1 + u) * ‖x‖`. -/
theorem IsRelFloatRound.norm_le {u : ℝ} {x xHat : 𝕜} (h : IsRelFloatRound u x xHat) :
    ‖xHat‖ ≤ (1 + u) * ‖x‖ := by
  rcases h with ⟨δ, hδ, rfl⟩
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  calc ‖1 + δ‖ ≤ ‖(1 : 𝕜)‖ + ‖δ‖ := norm_add_le 1 δ
    _ ≤ 1 + u := by rw [norm_one]; linarith

/-- Non-tautology witness: in every normed field there exist `0 < u`, `x`, and `xHat` violating
`Papers.arxiv_2601_10667.IsRelFloatRound u x xHat`. -/
theorem exists_not_isRelFloatRound :
    ∃ (u : ℝ) (x xHat : 𝕜), 0 < u ∧ ¬ IsRelFloatRound u x xHat := by
  refine ⟨1 / 4, 1, 0, by norm_num, ?_⟩
  rintro ⟨δ, hδ, heq⟩
  have hδ1 : δ = -1 := eq_neg_of_add_eq_zero_right (by simpa using heq.symm)
  rw [hδ1, norm_neg, norm_one] at hδ; norm_num at hδ

/-- Any relative perturbation `x * (1 + δ)` with `‖δ‖ ≤ u` satisfies
`Papers.arxiv_2601_10667.IsRelFloatRound u x`. -/
theorem isRelFloatRound_one_add {u : ℝ} (x : 𝕜) {δ : 𝕜} (hδ : ‖δ‖ ≤ u) :
    IsRelFloatRound u x (x * (1 + δ)) :=
  ⟨δ, hδ, rfl⟩

/-- Elementary multiplication rounding: `x * y * (1 + δ)` satisfies
`Papers.arxiv_2601_10667.IsRelFloatRound u (x * y)` whenever `‖δ‖ ≤ u`. -/
theorem isRelFloatRound_mul_one_add {u : ℝ} (x y : 𝕜) {δ : 𝕜} (hδ : ‖δ‖ ≤ u) :
    IsRelFloatRound u (x * y) (x * y * (1 + δ)) :=
  ⟨δ, hδ, rfl⟩

/-- Elementary division rounding: `(x / y) * (1 + δ)` satisfies
`Papers.arxiv_2601_10667.IsRelFloatRound u (x / y)` whenever `‖δ‖ ≤ u`. -/
theorem isRelFloatRound_div_one_add {u : ℝ} (x y : 𝕜) {δ : 𝕜} (hδ : ‖δ‖ ≤ u) :
    IsRelFloatRound u (x / y) ((x / y) * (1 + δ)) :=
  ⟨δ, hδ, rfl⟩

/-- Elementary addition rounding: `(x + y) * (1 + δ)` satisfies
`Papers.arxiv_2601_10667.IsRelFloatRound u (x + y)` whenever `‖δ‖ ≤ u`. -/
theorem isRelFloatRound_add_one_add {u : ℝ} (x y : 𝕜) {δ : 𝕜} (hδ : ‖δ‖ ≤ u) :
    IsRelFloatRound u (x + y) ((x + y) * (1 + δ)) :=
  ⟨δ, hδ, rfl⟩

end RelFloatRound

section RelFloatRoundWitness

/-- Non-vacuity witness: in any nontrivially normed field there exist `0 < u`, `x ≠ 0`, and
`xHat ≠ x` satisfying `Papers.arxiv_2601_10667.IsRelFloatRound u x xHat`. -/
theorem exists_isRelFloatRound {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    ∃ (u : ℝ) (x xHat : 𝕜), 0 < u ∧ x ≠ 0 ∧ xHat ≠ x ∧ IsRelFloatRound u x xHat := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : c ≠ 0 := by intro h0; subst h0; norm_num at hc
  refine ⟨‖c⁻¹‖, 1, 1 + c⁻¹, norm_pos_iff.mpr (inv_ne_zero hc0), one_ne_zero, ?_,
    ⟨c⁻¹, le_rfl, (one_mul _).symm⟩⟩
  intro heq
  exact inv_ne_zero hc0 (by rw [show c⁻¹ = (1 + c⁻¹) - 1 by ring, heq, sub_self])

end RelFloatRoundWitness

section ElemCond

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Nonvanishing of `1 + δ` whenever `‖δ‖ < 1`. -/
theorem one_add_ne_zero_of_norm_lt_one {δ : 𝕜} (hδ : ‖δ‖ < 1) : (1 : 𝕜) + δ ≠ 0 := by
  intro h0
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hδ; exact lt_irrefl 1 hδ

/-- Lower norm bound `1 - ‖δ‖ ≤ ‖1 + δ‖` for any `δ : 𝕜`. -/
theorem one_sub_norm_le_norm_one_add (δ : 𝕜) : 1 - ‖δ‖ ≤ ‖(1 : 𝕜) + δ‖ := by
  have hle : ‖(1 + δ) - δ‖ ≤ ‖(1 : 𝕜) + δ‖ + ‖δ‖ := norm_sub_le _ _
  rw [show (1 + δ) - δ = (1 : 𝕜) by ring, norm_one] at hle; linarith

/-- Exact unit relative condition number for multiplication under a left operand perturbation:
`‖x * (1 + δ) * y - x * y‖ = ‖δ‖ * ‖x * y‖`. -/
theorem norm_mul_one_add_left_sub (x y δ : 𝕜) :
    ‖x * (1 + δ) * y - x * y‖ = ‖δ‖ * ‖x * y‖ := by
  rw [show x * (1 + δ) * y - x * y = δ * (x * y) by ring, norm_mul]

/-- Exact unit relative condition number for multiplication under a right operand perturbation:
`‖x * (y * (1 + δ)) - x * y‖ = ‖δ‖ * ‖x * y‖`. -/
theorem norm_mul_one_add_right_sub (x y δ : 𝕜) :
    ‖x * (y * (1 + δ)) - x * y‖ = ‖δ‖ * ‖x * y‖ := by
  rw [show x * (y * (1 + δ)) - x * y = δ * (x * y) by ring, norm_mul]

/-- Double-perturbation bound for multiplication: if `‖δ₁‖ ≤ u` and `‖δ₂‖ ≤ u`, then
`‖x * (1 + δ₁) * (y * (1 + δ₂)) - x * y‖ ≤ ((1 + u) ^ 2 - 1) * ‖x‖ * ‖y‖`. -/
theorem norm_mul_one_add_sub_le {u : ℝ} (x y δ₁ δ₂ : 𝕜)
    (hδ₁ : ‖δ₁‖ ≤ u) (hδ₂ : ‖δ₂‖ ≤ u) :
    ‖x * (1 + δ₁) * (y * (1 + δ₂)) - x * y‖ ≤ ((1 + u) ^ 2 - 1) * ‖x‖ * ‖y‖ := by
  have hu : 0 ≤ u := le_trans (norm_nonneg δ₁) hδ₁
  have hprod : ‖δ₁‖ * ‖δ₂‖ ≤ u * u := mul_le_mul hδ₁ hδ₂ (norm_nonneg δ₂) hu
  have hfac : ‖δ₁ + δ₂ + δ₁ * δ₂‖ ≤ (1 + u) ^ 2 - 1 := by
    calc ‖δ₁ + δ₂ + δ₁ * δ₂‖ ≤ ‖δ₁ + δ₂‖ + ‖δ₁ * δ₂‖ := norm_add_le _ _
      _ ≤ ‖δ₁‖ + ‖δ₂‖ + ‖δ₁‖ * ‖δ₂‖ := by rw [norm_mul]; linarith [norm_add_le δ₁ δ₂]
      _ ≤ (1 + u) ^ 2 - 1 := by linarith [show u + u + u * u = (1 + u) ^ 2 - 1 by ring]
  rw [show x * (1 + δ₁) * (y * (1 + δ₂)) - x * y = (δ₁ + δ₂ + δ₁ * δ₂) * (x * y) by ring,
    norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (norm_nonneg x)) (norm_nonneg y)

/-- Exact unit relative condition number for division under a numerator perturbation:
`‖(x * (1 + δ)) / y - x / y‖ = ‖δ‖ * ‖x / y‖`. -/
theorem norm_div_one_add_left_sub (x y δ : 𝕜) :
    ‖(x * (1 + δ)) / y - x / y‖ = ‖δ‖ * ‖x / y‖ := by
  rw [show (x * (1 + δ)) / y - x / y = δ * (x / y) by rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
    norm_mul]

/-- Relative error bound for division under a denominator perturbation `‖δ‖ < 1`:
`‖x / (y * (1 + δ)) - x / y‖ ≤ (‖δ‖ / (1 - ‖δ‖)) * ‖x / y‖`. -/
theorem norm_div_one_add_right_sub_le (x y : 𝕜) {δ : 𝕜} (hδ : ‖δ‖ < 1) :
    ‖x / (y * (1 + δ)) - x / y‖ ≤ (‖δ‖ / (1 - ‖δ‖)) * ‖x / y‖ := by
  have h1δ : (1 : 𝕜) + δ ≠ 0 := one_add_ne_zero_of_norm_lt_one hδ
  have hid : x / (y * (1 + δ)) - x / y = (-δ / (1 + δ)) * (x / y) := by
    by_cases hy : y = 0
    · simp [hy]
    · field_simp [hy, h1δ]; ring
  have hdiv : ‖δ‖ / ‖(1 : 𝕜) + δ‖ ≤ ‖δ‖ / (1 - ‖δ‖) :=
    div_le_div_of_nonneg_left (norm_nonneg δ) (sub_pos.mpr hδ) (one_sub_norm_le_norm_one_add δ)
  rw [hid, norm_mul, norm_div, norm_neg]
  exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)

/-- Relative condition number of scalar addition `(‖x‖ + ‖y‖) / ‖x + y‖` (returning `0` by total
division when `x + y = 0`). -/
noncomputable def relAddCondNum (x y : 𝕜) : ℝ :=
  (‖x‖ + ‖y‖) / ‖x + y‖

/-- Definitional unfolding of `Papers.arxiv_2601_10667.relAddCondNum`. -/
theorem relAddCondNum_def (x y : 𝕜) : relAddCondNum x y = (‖x‖ + ‖y‖) / ‖x + y‖ := by rfl

/-- Symmetry of `Papers.arxiv_2601_10667.relAddCondNum` in its two summands. -/
theorem relAddCondNum_comm (x y : 𝕜) : relAddCondNum x y = relAddCondNum y x := by
  rw [relAddCondNum_def, relAddCondNum_def, add_comm ‖x‖ ‖y‖, add_comm x y]

/-- Nonnegativity of `Papers.arxiv_2601_10667.relAddCondNum`. -/
theorem relAddCondNum_nonneg (x y : 𝕜) : 0 ≤ relAddCondNum x y := by
  rw [relAddCondNum_def]; positivity

/-- Totalized value of `Papers.arxiv_2601_10667.relAddCondNum` vanishes when `x + y = 0`. -/
theorem relAddCondNum_eq_zero_of_add_eq_zero {x y : 𝕜} (h : x + y = 0) :
    relAddCondNum x y = 0 := by
  rw [relAddCondNum_def, h, norm_zero, div_zero]

/-- Whenever `x + y ≠ 0`, the relative addition condition number satisfies
`1 ≤ relAddCondNum x y`. -/
theorem one_le_relAddCondNum {x y : 𝕜} (h : x + y ≠ 0) : 1 ≤ relAddCondNum x y := by
  rw [relAddCondNum_def]
  have hpos : 0 < ‖x + y‖ := norm_pos_iff.mpr h
  exact (one_le_div hpos).mpr (norm_add_le x y)

/-- Relative error bound for scalar addition under componentwise input perturbations:
when `x + y ≠ 0`, `‖δ₁‖ ≤ u`, and `‖δ₂‖ ≤ u`, the relative error is bounded by
`u * relAddCondNum x y`. -/
theorem norm_add_one_add_sub_div_le {u : ℝ} {x y δ₁ δ₂ : 𝕜} (hxy : x + y ≠ 0)
    (hδ₁ : ‖δ₁‖ ≤ u) (hδ₂ : ‖δ₂‖ ≤ u) :
    ‖(x * (1 + δ₁) + y * (1 + δ₂)) - (x + y)‖ / ‖x + y‖ ≤ u * relAddCondNum x y := by
  have hid : (x * (1 + δ₁) + y * (1 + δ₂)) - (x + y) = x * δ₁ + y * δ₂ := by ring
  have hnum : ‖x * δ₁ + y * δ₂‖ ≤ u * (‖x‖ + ‖y‖) := by
    calc ‖x * δ₁ + y * δ₂‖
        ≤ ‖x * δ₁‖ + ‖y * δ₂‖ := norm_add_le _ _
      _ = ‖x‖ * ‖δ₁‖ + ‖y‖ * ‖δ₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖x‖ * u + ‖y‖ * u := by
          gcongr
      _ = u * (‖x‖ + ‖y‖) := by ring
  have hpos : 0 < ‖x + y‖ := norm_pos_iff.mpr hxy
  rw [hid, relAddCondNum_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnum hpos.le

/-- Attainment of `Papers.arxiv_2601_10667.relAddCondNum` on `ℝ`: for any `x, y : ℝ` with
`x + y ≠ 0` and `0 ≤ u`, there exist perturbations `|δ₁| ≤ u` and `|δ₂| ≤ u` achieving equality
`‖(x * (1 + δ₁) + y * (1 + δ₂)) - (x + y)‖ / ‖x + y‖ = u * relAddCondNum x y`. -/
theorem relAddCondNum_attained_real {x y u : ℝ} (hxy : x + y ≠ 0) (hu : 0 ≤ u) :
    ∃ δ₁ δ₂ : ℝ, ‖δ₁‖ ≤ u ∧ ‖δ₂‖ ≤ u ∧
      ‖(x * (1 + δ₁) + y * (1 + δ₂)) - (x + y)‖ / ‖x + y‖ = u * relAddCondNum x y := by
  let δ₁ : ℝ := if 0 ≤ x then u else -u
  let δ₂ : ℝ := if 0 ≤ y then u else -u
  refine ⟨δ₁, δ₂, ?_, ?_, ?_⟩
  · dsimp [δ₁]
    split_ifs <;> simp [abs_of_nonneg hu]
  · dsimp [δ₂]
    split_ifs <;> simp [abs_of_nonneg hu]
  · have hxδ : x * δ₁ = u * |x| := by
      dsimp [δ₁]
      split_ifs with hx
      · rw [abs_of_nonneg hx, mul_comm]
      · rw [abs_of_neg (lt_of_not_ge hx)]; ring
    have hyδ : y * δ₂ = u * |y| := by
      dsimp [δ₂]
      split_ifs with hy
      · rw [abs_of_nonneg hy, mul_comm]
      · rw [abs_of_neg (lt_of_not_ge hy)]; ring
    have hid : (x * (1 + δ₁) + y * (1 + δ₂)) - (x + y) = u * (|x| + |y|) := by
      calc (x * (1 + δ₁) + y * (1 + δ₂)) - (x + y)
          = x * δ₁ + y * δ₂ := by ring
        _ = u * |x| + u * |y| := by rw [hxδ, hyδ]
        _ = u * (|x| + |y|) := by ring
    have hnonneg : 0 ≤ u * (|x| + |y|) := by positivity
    have hne : |x + y| ≠ 0 := abs_ne_zero.mpr hxy
    rw [hid, Real.norm_of_nonneg hnonneg, relAddCondNum_def, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    field_simp [hne]

/-- Unconditional left scaling invariance of `Papers.arxiv_2601_10667.relAddCondNum` for any
nonzero scalar `c : 𝕜` (holding even when `x + y = 0` by totalized `/ 0`). -/
theorem relAddCondNum_mul_left {c : 𝕜} (hc : c ≠ 0) (x y : 𝕜) :
    relAddCondNum (c * x) (c * y) = relAddCondNum x y := by
  rw [relAddCondNum_def, relAddCondNum_def, ← mul_add, norm_mul, norm_mul, norm_mul, ← mul_add]
  exact mul_div_mul_left (‖x‖ + ‖y‖) ‖x + y‖ (norm_ne_zero_iff.mpr hc)

/-- Unconditional right scaling invariance of `Papers.arxiv_2601_10667.relAddCondNum` for any
nonzero scalar `c : 𝕜` (holding even when `x + y = 0` by totalized `/ 0`). -/
theorem relAddCondNum_mul_right {c : 𝕜} (hc : c ≠ 0) (x y : 𝕜) :
    relAddCondNum (x * c) (y * c) = relAddCondNum x y := by
  rw [relAddCondNum_def, relAddCondNum_def, ← add_mul, norm_mul, norm_mul, norm_mul, ← add_mul]
  exact mul_div_mul_right (‖x‖ + ‖y‖) ‖x + y‖ (norm_ne_zero_iff.mpr hc)

/-- Over `ℝ`, the relative addition condition number `Papers.arxiv_2601_10667.relAddCondNum x y`
equals the inverse of `NumericalAnalysis.cancellationRatio x (-y)` (holding unconditionally,
including when `x + y = 0` by totalized `/ 0` and `0⁻¹`). -/
theorem relAddCondNum_real_eq_inv_cancellationRatio (x y : ℝ) :
    relAddCondNum x y = (NumericalAnalysis.cancellationRatio x (-y))⁻¹ := by
  rw [relAddCondNum_def, NumericalAnalysis.cancellationRatio_def, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add, abs_neg, inv_div]

end ElemCond

section Theorem1

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Exact equality of step-wise addition relative condition numbers for `1 ≤ k ≤ n` between the
single-division evaluator `Papers.arxiv_2601_10667.cfOneDivPair` and the tail-ordered evaluator
`Papers.arxiv_2601_10667.cfTailSeq`, via `q_{k+1} = u_{k+1} * p_{k+1}` and `p_{k+1} ≠ 0`. -/
theorem relAddCondNum_cfOneDiv_eq_cfTail {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      b ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq a b (j + 1) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    relAddCondNum
        (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1)
        (cfOneDivPair a b (k + 1)).2 =
      relAddCondNum (b ⟨k, Nat.lt_succ_of_le hkn⟩) (cfTailSeq a b (k + 1)) := by
  have hp : (cfOneDivPair a b (k + 1)).1 ≠ 0 :=
    cfOneDivPair_fst_ne_zero a b hden (by omega) (by omega)
  have hq :
      (cfOneDivPair a b (k + 1)).2 = cfTailSeq a b (k + 1) * (cfOneDivPair a b (k + 1)).1 :=
    (div_eq_iff hp).mp (cfOneDivPair_ratio_eq_cfTailSeq a b hden (by omega) (by omega))
  rw [hq]; exact relAddCondNum_mul_right hp _ _

/-- Exact equality of the final (`k = 0`) addition relative condition numbers between the
single-division evaluator `Papers.arxiv_2601_10667.cfOneDivPair` and the tail-ordered evaluator
`Papers.arxiv_2601_10667.cfTailSeq`. -/
theorem relAddCondNum_cfOneDiv_zero_eq_cfTail {n : ℕ} (a b : Fin (n + 1) → 𝕜)
    (hden : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      b ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq a b (j + 1) ≠ 0) :
    relAddCondNum (b 0 * (cfOneDivPair a b 1).1) (cfOneDivPair a b 1).2 =
      relAddCondNum (b 0) (cfTailSeq a b 1) := by
  have hp : (cfOneDivPair a b 1).1 ≠ 0 :=
    cfOneDivPair_fst_ne_zero a b hden (by omega) (by omega)
  have hq : (cfOneDivPair a b 1).2 = cfTailSeq a b 1 * (cfOneDivPair a b 1).1 :=
    (div_eq_iff hp).mp (cfOneDivPair_ratio_eq_cfTailSeq a b hden (by omega) (by omega))
  rw [hq]; exact relAddCondNum_mul_right hp _ _

/-- Specialization of step-wise addition condition-number equivalence to a Thiele continued
fraction embedded via `Papers.arxiv_2601_10667.tcfNumVec z ζ`. -/
theorem relAddCondNum_tcfOneDiv_eq_tcfTail {n : ℕ} (z w : Fin (n + 1) → 𝕜) (ζ : 𝕜)
    (hden : ∀ j : ℕ, 1 ≤ j → j ≤ n → tcfTailEval z w ζ j ≠ 0) :
    (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      relAddCondNum
          (w ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair (tcfNumVec z ζ) w (k + 1)).1)
          (cfOneDivPair (tcfNumVec z ζ) w (k + 1)).2 =
        relAddCondNum (w ⟨k, Nat.lt_succ_of_le hkn⟩) (cfTailSeq (tcfNumVec z ζ) w (k + 1))) ∧
      relAddCondNum (w 0 * (cfOneDivPair (tcfNumVec z ζ) w 1).1)
          (cfOneDivPair (tcfNumVec z ζ) w 1).2 =
        relAddCondNum (w 0) (cfTailSeq (tcfNumVec z ζ) w 1) := by
  have hcf : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      w ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq (tcfNumVec z ζ) w (j + 1) ≠ 0 := by
    intro j hj1 hjn
    have htail := cfTailSeq_add_eq_tcfTailEval z w ζ (n - j) j hjn (Nat.add_sub_of_le hjn)
    rw [tcfDenVec_def] at htail
    rw [htail]
    exact hden j hj1 hjn
  exact ⟨fun k hk1 hkn ↦ relAddCondNum_cfOneDiv_eq_cfTail (tcfNumVec z ζ) w hcf hk1 hkn,
    relAddCondNum_cfOneDiv_zero_eq_cfTail (tcfNumVec z ζ) w hcf⟩

end Theorem1

section PerturbedEvaluators

section

variable {𝕜 : Type*} [Field 𝕜]

/-- Finite-precision tail-ordered continued fraction remainder sequence `û_k` with addition
rounding errors `δₐ` and division rounding errors `δ_d`:
`û_{n+1} = 0` and `û_k = (a_k / ((b_k + û_{k+1}) * (1 + δₐ k))) * (1 + δ_d k)` for `1 ≤ k ≤ n`. -/
def flCfTailSeq {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) (k : ℕ) : 𝕜 :=
  if hk : 1 ≤ k ∧ k ≤ n then
    (a ⟨k, Nat.lt_succ_of_le hk.2⟩ /
        ((b ⟨k, Nat.lt_succ_of_le hk.2⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) *
          (1 + δₐ ⟨k, Nat.lt_succ_of_le hk.2⟩))) *
      (1 + δ_d ⟨k, Nat.lt_succ_of_le hk.2⟩)
  else 0
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.flCfTailSeq`. -/
theorem flCfTailSeq_def {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) (k : ℕ) :
    flCfTailSeq a b δₐ δ_d k =
      if hk : 1 ≤ k ∧ k ≤ n then
        (a ⟨k, Nat.lt_succ_of_le hk.2⟩ /
            ((b ⟨k, Nat.lt_succ_of_le hk.2⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) *
              (1 + δₐ ⟨k, Nat.lt_succ_of_le hk.2⟩))) *
          (1 + δ_d ⟨k, Nat.lt_succ_of_le hk.2⟩)
      else 0 := by rw [flCfTailSeq]

/-- `flCfTailSeq` vanishes at index `0`. -/
@[simp, grind =] theorem flCfTailSeq_zero {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) :
    flCfTailSeq a b δₐ δ_d 0 = 0 := by rw [flCfTailSeq_def]; simp

/-- Base case `û_{n+1} = 0` of `Papers.arxiv_2601_10667.flCfTailSeq`. -/
@[simp, grind =] theorem flCfTailSeq_succ {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) :
    flCfTailSeq a b δₐ δ_d (n + 1) = 0 := by rw [flCfTailSeq_def]; simp

/-- Out-of-bounds vanishing of `Papers.arxiv_2601_10667.flCfTailSeq` for `n < k`. -/
theorem flCfTailSeq_of_gt {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) {k : ℕ} (hk : n < k) :
    flCfTailSeq a b δₐ δ_d k = 0 := by
  rw [flCfTailSeq_def]; split_ifs <;> first | rfl | omega

/-- Backward recurrence step of `Papers.arxiv_2601_10667.flCfTailSeq` for `1 ≤ k < n + 1`. -/
theorem flCfTailSeq_of_lt {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n + 1) :
    flCfTailSeq a b δₐ δ_d k =
      (a ⟨k, hkn⟩ /
          ((b ⟨k, hkn⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) * (1 + δₐ ⟨k, hkn⟩))) *
        (1 + δ_d ⟨k, hkn⟩) := by
  rw [flCfTailSeq_def]; split_ifs <;> first | rfl | omega

/-- Exact agreement `flCfTailSeq a b 0 0 k = cfTailSeq a b k` at zero rounding errors. -/
@[simp, grind =] theorem flCfTailSeq_zero_pert {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) :
    flCfTailSeq a b 0 0 k = cfTailSeq a b k := by
  by_cases hkn : k ≤ n + 1
  · obtain ⟨d, hd⟩ : ∃ d, k + d = n + 1 := ⟨n + 1 - k, Nat.add_sub_of_le hkn⟩
    induction d generalizing k with
    | zero =>
      have hk_eq : k = n + 1 := by omega
      subst hk_eq; rw [flCfTailSeq_succ, cfTailSeq_succ]
    | succ d ih =>
      by_cases hk0 : k = 0
      · subst hk0; rw [flCfTailSeq_zero, cfTailSeq_zero]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_lt : k < n + 1 := by omega
        rw [flCfTailSeq_of_lt a b 0 0 hk1 hk_lt, cfTailSeq_of_lt a b hk1 hk_lt,
          ih (k + 1) (by omega) (by omega)]
        simp
  · rw [flCfTailSeq_of_gt a b 0 0 (by omega), cfTailSeq_of_gt a b (by omega)]

/-- Finite-precision tail-ordered generic continued fraction evaluator
`(b_0 + û_1) * (1 + δₐ 0)`. -/
def flCfTailEval {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) : 𝕜 :=
  (b 0 + flCfTailSeq a b δₐ δ_d 1) * (1 + δₐ 0)

/-- Definitional unfolding of `Papers.arxiv_2601_10667.flCfTailEval`. -/
theorem flCfTailEval_def {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) :
    flCfTailEval a b δₐ δ_d = (b 0 + flCfTailSeq a b δₐ δ_d 1) * (1 + δₐ 0) := by rfl

/-- Single-term evaluation of `Papers.arxiv_2601_10667.flCfTailEval`. -/
@[simp, grind =] theorem flCfTailEval_fin_one (a b δₐ δ_d : Fin 1 → 𝕜) :
    flCfTailEval a b δₐ δ_d = b 0 * (1 + δₐ 0) := by
  rw [flCfTailEval_def, flCfTailSeq_succ, add_zero]

/-- Exact agreement `flCfTailEval a b 0 0 = cfTailEval a b` at zero rounding errors. -/
@[simp, grind =] theorem flCfTailEval_zero_pert {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    flCfTailEval a b 0 0 = cfTailEval a b := by
  rw [flCfTailEval_def, flCfTailSeq_zero_pert, cfTailEval_def]; simp

/-- Finite-precision single-division continued fraction pair `(pHat_k, qHat_k)`, initialized at
`(1, 0)` for `k > n`, stepped by
`pHat_k = (b_k * pHat_{k+1} * (1 + δₘ k) + qHat_{k+1}) * (1 + δₐ k)` and
`qHat_k = a_k * pHat_{k+1} * (1 + δq k)` for `1 ≤ k ≤ n`, and closed by
`pHat_0 = (b_0 * pHat_1 * (1 + δₘ 0) + qHat_1) * (1 + δₐ 0)` and `qHat_0 = pHat_1`. -/
def flCfOneDivPair {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) (k : ℕ) : 𝕜 × 𝕜 :=
  if 1 ≤ k then
    if hkn : k ≤ n then
      ((b ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
            (1 + δₘ ⟨k, Nat.lt_succ_of_le hkn⟩) +
          (flCfOneDivPair a b δₘ δₐ δq (k + 1)).2) *
          (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩),
        a ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
          (1 + δq ⟨k, Nat.lt_succ_of_le hkn⟩))
    else (1, 0)
  else
    ((b 0 * (flCfOneDivPair a b δₘ δₐ δq 1).1 * (1 + δₘ 0) +
          (flCfOneDivPair a b δₘ δₐ δq 1).2) *
        (1 + δₐ 0),
      (flCfOneDivPair a b δₘ δₐ δq 1).1)
termination_by n + 1 - k

/-- Definitional unfolding of `Papers.arxiv_2601_10667.flCfOneDivPair`. -/
theorem flCfOneDivPair_def {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) (k : ℕ) :
    flCfOneDivPair a b δₘ δₐ δq k =
      if 1 ≤ k then
        if hkn : k ≤ n then
          ((b ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
                (1 + δₘ ⟨k, Nat.lt_succ_of_le hkn⟩) +
              (flCfOneDivPair a b δₘ δₐ δq (k + 1)).2) *
              (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩),
            a ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
              (1 + δq ⟨k, Nat.lt_succ_of_le hkn⟩))
        else (1, 0)
      else
        ((b 0 * (flCfOneDivPair a b δₘ δₐ δq 1).1 * (1 + δₘ 0) +
              (flCfOneDivPair a b δₘ δₐ δq 1).2) *
            (1 + δₐ 0),
          (flCfOneDivPair a b δₘ δₐ δq 1).1) := by
  rw [flCfOneDivPair]

/-- Initialization `(pHat_{n+1}, qHat_{n+1}) = (1, 0)` of
`Papers.arxiv_2601_10667.flCfOneDivPair`. -/
@[simp, grind =] theorem flCfOneDivPair_succ {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) :
    flCfOneDivPair a b δₘ δₐ δq (n + 1) = (1, 0) := by
  rw [flCfOneDivPair_def]; split_ifs <;> first | rfl | omega

/-- Out-of-bounds value of `Papers.arxiv_2601_10667.flCfOneDivPair` for `n < k`. -/
theorem flCfOneDivPair_of_gt {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) {k : ℕ} (hk : n < k) :
    flCfOneDivPair a b δₘ δₐ δq k = (1, 0) := by
  rw [flCfOneDivPair_def]; split_ifs <;> first | rfl | omega

/-- Backward recurrence step of `Papers.arxiv_2601_10667.flCfOneDivPair` for `1 ≤ k ≤ n`. -/
theorem flCfOneDivPair_of_one_le {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    flCfOneDivPair a b δₘ δₐ δq k =
      ((b ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
            (1 + δₘ ⟨k, Nat.lt_succ_of_le hkn⟩) +
          (flCfOneDivPair a b δₘ δₐ δq (k + 1)).2) *
          (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩),
        a ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
          (1 + δq ⟨k, Nat.lt_succ_of_le hkn⟩)) := by
  rw [flCfOneDivPair_def]; split_ifs; rfl

/-- Final pair `(pHat_0, qHat_0)` of `Papers.arxiv_2601_10667.flCfOneDivPair`. -/
theorem flCfOneDivPair_zero {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) :
    flCfOneDivPair a b δₘ δₐ δq 0 =
      ((b 0 * (flCfOneDivPair a b δₘ δₐ δq 1).1 * (1 + δₘ 0) +
            (flCfOneDivPair a b δₘ δₐ δq 1).2) *
          (1 + δₐ 0),
        (flCfOneDivPair a b δₘ δₐ δq 1).1) := by
  rw [flCfOneDivPair_def]; simp

/-- Exact agreement `flCfOneDivPair a b 0 0 0 k = cfOneDivPair a b k` at zero rounding errors. -/
@[simp, grind =] theorem flCfOneDivPair_zero_pert {n : ℕ} (a b : Fin (n + 1) → 𝕜) (k : ℕ) :
    flCfOneDivPair a b 0 0 0 k = cfOneDivPair a b k := by
  by_cases hkn : k ≤ n + 1
  · obtain ⟨d, hd⟩ : ∃ d, k + d = n + 1 := ⟨n + 1 - k, Nat.add_sub_of_le hkn⟩
    induction d generalizing k with
    | zero =>
      have hk_eq : k = n + 1 := by omega
      subst hk_eq; rw [flCfOneDivPair_succ, cfOneDivPair_succ]
    | succ d ih =>
      by_cases hk0 : k = 0
      · subst hk0; rw [flCfOneDivPair_zero, cfOneDivPair_zero, ih 1 (by omega) (by omega)]; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_le : k ≤ n := by omega
        rw [flCfOneDivPair_of_one_le a b 0 0 0 hk1 hk_le, cfOneDivPair_of_one_le a b hk1 hk_le,
          ih (k + 1) (by omega) (by omega)]
        simp
  · rw [flCfOneDivPair_of_gt a b 0 0 0 (by omega), cfOneDivPair_of_gt a b (by omega)]

/-- Finite-precision single-division generic continued fraction evaluator `(pHat_0 / qHat_0) *
(1 + δ₀)`. -/
def flCfOneDivEval {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) (δ₀ : 𝕜) : 𝕜 :=
  ((flCfOneDivPair a b δₘ δₐ δq 0).1 / (flCfOneDivPair a b δₘ δₐ δq 0).2) * (1 + δ₀)

/-- Definitional unfolding of `Papers.arxiv_2601_10667.flCfOneDivEval`. -/
theorem flCfOneDivEval_def {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) (δ₀ : 𝕜) :
    flCfOneDivEval a b δₘ δₐ δq δ₀ =
      ((flCfOneDivPair a b δₘ δₐ δq 0).1 / (flCfOneDivPair a b δₘ δₐ δq 0).2) * (1 + δ₀) := by
  rfl

/-- Single-term evaluation of `Papers.arxiv_2601_10667.flCfOneDivEval`. -/
@[simp, grind =] theorem flCfOneDivEval_fin_one (a b δₘ δₐ δq : Fin 1 → 𝕜) (δ₀ : 𝕜) :
    flCfOneDivEval a b δₘ δₐ δq δ₀ = b 0 * (1 + δₘ 0) * (1 + δₐ 0) * (1 + δ₀) := by
  rw [flCfOneDivEval_def, flCfOneDivPair_zero, flCfOneDivPair_succ]
  simp

/-- Exact agreement `flCfOneDivEval a b 0 0 0 0 = cfOneDivEval a b` at zero rounding errors. -/
@[simp, grind =] theorem flCfOneDivEval_zero_pert {n : ℕ} (a b : Fin (n + 1) → 𝕜) :
    flCfOneDivEval a b 0 0 0 0 = cfOneDivEval a b := by
  rw [flCfOneDivEval_def, flCfOneDivPair_zero_pert, cfOneDivEval_def]
  simp

end

section

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Step-wise IEEE rounding characterization of `Papers.arxiv_2601_10667.flCfTailSeq`: for
`1 ≤ k ≤ n`, if `‖δₐ k‖ ≤ u` and `‖δ_d k‖ ≤ u`, then the denominator
`(b_k + û_{k+1}) * (1 + δₐ k)` satisfies `IsRelFloatRound u (b_k + û_{k+1})` and `û_k`
satisfies `IsRelFloatRound u` relative to dividing `a_k` by that rounded denominator. -/
theorem isRelFloatRound_flCfTailSeq_step {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) {u : ℝ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hδa : ‖δₐ ⟨k, Nat.lt_succ_of_le hkn⟩‖ ≤ u)
    (hδd : ‖δ_d ⟨k, Nat.lt_succ_of_le hkn⟩‖ ≤ u) :
    IsRelFloatRound u (b ⟨k, Nat.lt_succ_of_le hkn⟩ + flCfTailSeq a b δₐ δ_d (k + 1))
        ((b ⟨k, Nat.lt_succ_of_le hkn⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) *
          (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩)) ∧
      IsRelFloatRound u
        (a ⟨k, Nat.lt_succ_of_le hkn⟩ /
          ((b ⟨k, Nat.lt_succ_of_le hkn⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) *
            (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩)))
        (flCfTailSeq a b δₐ δ_d k) := by
  refine ⟨isRelFloatRound_add_one_add _ _ hδa, ?_⟩
  rw [flCfTailSeq_of_lt a b δₐ δ_d hk1 (Nat.lt_succ_of_le hkn)]
  exact isRelFloatRound_div_one_add _ _ hδd

/-- Final-step IEEE rounding characterization of `Papers.arxiv_2601_10667.flCfTailEval`: when
`‖δₐ 0‖ ≤ u`, `flCfTailEval a b δₐ δ_d` satisfies
`IsRelFloatRound u (b 0 + flCfTailSeq a b δₐ δ_d 1)`. -/
theorem isRelFloatRound_flCfTailEval {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜) {u : ℝ}
    (hδa : ‖δₐ 0‖ ≤ u) :
    IsRelFloatRound u (b 0 + flCfTailSeq a b δₐ δ_d 1) (flCfTailEval a b δₐ δ_d) := by
  rw [flCfTailEval_def]
  exact isRelFloatRound_add_one_add _ _ hδa

/-- Step-wise IEEE rounding characterization of `Papers.arxiv_2601_10667.flCfOneDivPair`: for
`1 ≤ k ≤ n`, if `‖δₘ k‖ ≤ u`, `‖δₐ k‖ ≤ u`, and `‖δq k‖ ≤ u`, then the product
`b_k * pHat_{k+1} * (1 + δₘ k)` satisfies `IsRelFloatRound u (b_k * pHat_{k+1})`, the updated
denominator `(flCfOneDivPair ... k).1` satisfies `IsRelFloatRound u` relative to adding
`qHat_{k+1}`, and `(flCfOneDivPair ... k).2` satisfies `IsRelFloatRound u (a_k * pHat_{k+1})`. -/
theorem isRelFloatRound_flCfOneDivPair_step {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) {u : ℝ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hδm : ‖δₘ ⟨k, Nat.lt_succ_of_le hkn⟩‖ ≤ u)
    (hδa : ‖δₐ ⟨k, Nat.lt_succ_of_le hkn⟩‖ ≤ u)
    (hδq : ‖δq ⟨k, Nat.lt_succ_of_le hkn⟩‖ ≤ u) :
    IsRelFloatRound u
        (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1)
        (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
          (1 + δₘ ⟨k, Nat.lt_succ_of_le hkn⟩)) ∧
      IsRelFloatRound u
        (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 *
            (1 + δₘ ⟨k, Nat.lt_succ_of_le hkn⟩) +
          (flCfOneDivPair a b δₘ δₐ δq (k + 1)).2)
        (flCfOneDivPair a b δₘ δₐ δq k).1 ∧
      IsRelFloatRound u
        (a ⟨k, Nat.lt_succ_of_le hkn⟩ * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1)
        (flCfOneDivPair a b δₘ δₐ δq k).2 := by
  rw [flCfOneDivPair_of_one_le a b δₘ δₐ δq hk1 hkn]
  exact ⟨isRelFloatRound_mul_one_add _ _ hδm, isRelFloatRound_add_one_add _ _ hδa,
    isRelFloatRound_mul_one_add _ _ hδq⟩

/-- Final-pair (`k = 0`) IEEE rounding characterization of
`Papers.arxiv_2601_10667.flCfOneDivPair`: when `‖δₘ 0‖ ≤ u` and `‖δₐ 0‖ ≤ u`,
`b 0 * pHat_1 * (1 + δₘ 0)` satisfies `IsRelFloatRound u (b 0 * pHat_1)` and `pHat_0`
satisfies `IsRelFloatRound u` relative to adding `qHat_1`. -/
theorem isRelFloatRound_flCfOneDivPair_zero {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) {u : ℝ}
    (hδm : ‖δₘ 0‖ ≤ u) (hδa : ‖δₐ 0‖ ≤ u) :
    IsRelFloatRound u (b 0 * (flCfOneDivPair a b δₘ δₐ δq 1).1)
        (b 0 * (flCfOneDivPair a b δₘ δₐ δq 1).1 * (1 + δₘ 0)) ∧
      IsRelFloatRound u
        (b 0 * (flCfOneDivPair a b δₘ δₐ δq 1).1 * (1 + δₘ 0) +
          (flCfOneDivPair a b δₘ δₐ δq 1).2)
        (flCfOneDivPair a b δₘ δₐ δq 0).1 := by
  rw [flCfOneDivPair_zero]
  exact ⟨isRelFloatRound_mul_one_add _ _ hδm, isRelFloatRound_add_one_add _ _ hδa⟩

/-- Final-division IEEE rounding characterization of
`Papers.arxiv_2601_10667.flCfOneDivEval`: when `‖δ₀‖ ≤ u`,
`flCfOneDivEval a b δₘ δₐ δq δ₀` satisfies
`IsRelFloatRound u ((flCfOneDivPair a b δₘ δₐ δq 0).1 / (flCfOneDivPair a b δₘ δₐ δq 0).2)`. -/
theorem isRelFloatRound_flCfOneDivEval {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜) (δ₀ : 𝕜)
    {u : ℝ} (hδ0 : ‖δ₀‖ ≤ u) :
    IsRelFloatRound u
      ((flCfOneDivPair a b δₘ δₐ δq 0).1 / (flCfOneDivPair a b δₘ δₐ δq 0).2)
      (flCfOneDivEval a b δₘ δₐ δq δ₀) := by
  rw [flCfOneDivEval_def]
  exact isRelFloatRound_div_one_add _ _ hδ0

end

end PerturbedEvaluators

section BackwardStability

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_one_add_mul_sub_one_le {δ₁ δ₂ : 𝕜} {u : ℝ}
    (h1 : ‖δ₁‖ ≤ u) (h2 : ‖δ₂‖ ≤ u) : ‖(1 + δ₁) * (1 + δ₂) - 1‖ ≤ (1 + u) ^ 2 - 1 := by
  have hu : 0 ≤ u := le_trans (norm_nonneg δ₁) h1
  have hprod : ‖δ₁‖ * ‖δ₂‖ ≤ u * u := mul_le_mul h1 h2 (norm_nonneg δ₂) hu
  calc ‖(1 + δ₁) * (1 + δ₂) - 1‖ = ‖δ₁ + δ₂ + δ₁ * δ₂‖ := by ring_nf
    _ ≤ ‖δ₁ + δ₂‖ + ‖δ₁ * δ₂‖ := norm_add_le _ _
    _ ≤ ‖δ₁‖ + ‖δ₂‖ + ‖δ₁‖ * ‖δ₂‖ := by rw [norm_mul]; linarith [norm_add_le δ₁ δ₂]
    _ ≤ (1 + u) ^ 2 - 1 := by linarith [show u + u + u * u = (1 + u) ^ 2 - 1 by ring]

private lemma norm_one_add_mul3_sub_one_le {δ₁ δ₂ δ₃ : 𝕜} {u : ℝ}
    (h1 : ‖δ₁‖ ≤ u) (h2 : ‖δ₂‖ ≤ u) (h3 : ‖δ₃‖ ≤ u) :
    ‖(1 + δ₁) * (1 + δ₂) * (1 + δ₃) - 1‖ ≤ (1 + u) ^ 3 - 1 := by
  have hu : 0 ≤ u := le_trans (norm_nonneg δ₁) h1
  have h12 := norm_one_add_mul_sub_one_le h1 h2
  have h3_norm : ‖1 + δ₃‖ ≤ 1 + u := by
    calc ‖(1 : 𝕜) + δ₃‖ ≤ ‖(1 : 𝕜)‖ + ‖δ₃‖ := norm_add_le 1 δ₃
      _ ≤ 1 + u := by rw [norm_one]; linarith
  have hid : (1 + δ₁) * (1 + δ₂) * (1 + δ₃) - 1 =
      ((1 + δ₁) * (1 + δ₂) - 1) * (1 + δ₃) + δ₃ := by ring
  have hpow : 0 ≤ (1 + u) ^ 2 - 1 := by nlinarith
  calc ‖(1 + δ₁) * (1 + δ₂) * (1 + δ₃) - 1‖
      = ‖((1 + δ₁) * (1 + δ₂) - 1) * (1 + δ₃) + δ₃‖ := by rw [hid]
    _ ≤ ‖(1 + δ₁) * (1 + δ₂) - 1‖ * ‖1 + δ₃‖ + ‖δ₃‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ((1 + u) ^ 2 - 1) * (1 + u) + u := by gcongr
    _ = (1 + u) ^ 3 - 1 := by ring

private lemma norm_mul_div_one_add_sub_le (a m δ : 𝕜) {u : ℝ} (p : ℕ)
    (hu : u < 1) (hm : ‖m - 1‖ ≤ (1 + u) ^ p - 1) (hδ : ‖δ‖ ≤ u) :
    ‖a * m / (1 + δ) - a‖ ≤ ((1 + u) ^ p / (1 - u) - 1) * ‖a‖ := by
  have h1δ : (1 : 𝕜) + δ ≠ 0 := one_add_ne_zero_of_norm_lt_one (lt_of_le_of_lt hδ hu)
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have hlow : 1 - u ≤ ‖(1 : 𝕜) + δ‖ := by linarith [one_sub_norm_le_norm_one_add δ]
  have hid : m / (1 + δ) - 1 = ((m - 1) - δ) / (1 + δ) := by field_simp [h1δ]; ring
  have hdiv : ‖m / (1 + δ) - 1‖ ≤ ((1 + u) ^ p - 1 + u) / (1 - u) := by
    calc ‖m / (1 + δ) - 1‖ = ‖(m - 1) - δ‖ / ‖(1 : 𝕜) + δ‖ := by rw [hid, norm_div]
      _ ≤ (‖m - 1‖ + ‖δ‖) / (1 - u) := div_le_div₀ (by positivity) (norm_sub_le _ _) hpos hlow
      _ ≤ ((1 + u) ^ p - 1 + u) / (1 - u) := by gcongr
  have hident : ((1 + u) ^ p - 1 + u) / (1 - u) = (1 + u) ^ p / (1 - u) - 1 := by
    field_simp [ne_of_gt hpos]; ring
  have hsub : a * m / (1 + δ) - a = (m / (1 + δ) - 1) * a := by ring
  rw [hsub, norm_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)

private lemma norm_aHat_sub_le {n : ℕ} (a δₐ ε m₁ : Fin (n + 1) → 𝕜) (p : ℕ) (hp : 1 ≤ p)
    {u : ℝ} (hu : u < 1) (hm1 : ∀ k, ‖m₁ k - 1‖ ≤ (1 + u) ^ p - 1)
    (hε : ∀ k, ‖ε k‖ ≤ u) (hδ : ∀ k, ‖δₐ k‖ ≤ u) (k : Fin (n + 1)) :
    ‖(if k.1 = 0 then a k else if k.1 = 1 then a k * m₁ k / (1 + δₐ k)
        else a k * (1 + ε k) / (1 + δₐ k)) - a k‖ ≤
      ((1 + u) ^ p / (1 - u) - 1) * ‖a k‖ := by
  have hu0 : 0 ≤ u := le_trans (norm_nonneg (δₐ k)) (hδ k)
  have h1p : 1 + u ≤ (1 + u) ^ p :=
    calc 1 + u = (1 + u) ^ 1 := (pow_one (1 + u)).symm
      _ ≤ (1 + u) ^ p := pow_le_pow_right₀ (by linarith) hp
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, sub_self, norm_zero]
    have hcoeff : 0 ≤ (1 + u) ^ p / (1 - u) - 1 := by
      rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr hu)]; linarith
    exact mul_nonneg hcoeff (norm_nonneg _)
  · by_cases hk1 : k.1 = 1
    · simp only [↓reduceIte, hk1]
      exact norm_mul_div_one_add_sub_le (a k) (m₁ k) (δₐ k) p hu (hm1 k) (hδ k)
    · simp only [hk0, ↓reduceIte, hk1]
      have hnum : ‖(1 + ε k) - 1‖ ≤ (1 + u) ^ p - 1 := by
        rw [show (1 + ε k) - 1 = ε k by ring]; exact le_trans (hε k) (by linarith)
      exact norm_mul_div_one_add_sub_le (a k) (1 + ε k) (δₐ k) p hu hnum (hδ k)

/-- Depth-independent componentwise backward stability of the tail-ordered continued fraction
evaluator `Papers.arxiv_2601_10667.flCfTailEval`: whenever `u < 1`, all rounding errors satisfy
`‖δₐ k‖ ≤ u` and `‖δ_d k‖ ≤ u`, and all intermediate computed denominators are nonzero, the
computed output equals exact `Papers.arxiv_2601_10667.cfTailEval aHat bHat` for perturbed inputs
with `‖aHat k - a k‖ ≤ ((1 + u) ^ 2 / (1 - u) - 1) * ‖a k‖`, `‖bHat k - b k‖ ≤ u * ‖b k‖`, and
all perturbed tail denominators nonzero. -/
theorem flCfTailEval_eq_cfTailEval_perturbed {n : ℕ} (a b δₐ δ_d : Fin (n + 1) → 𝕜)
    {u : ℝ} (hu : u < 1)
    (hδa : ∀ k : Fin (n + 1), ‖δₐ k‖ ≤ u)
    (hδd : ∀ k : Fin (n + 1), ‖δ_d k‖ ≤ u)
    (hden : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) *
        (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩) ≠ 0) :
    ∃ aHat bHat : Fin (n + 1) → 𝕜,
      flCfTailEval a b δₐ δ_d = cfTailEval aHat bHat ∧
      (∀ k : Fin (n + 1), ‖aHat k - a k‖ ≤ ((1 + u) ^ 2 / (1 - u) - 1) * ‖a k‖) ∧
      (∀ k : Fin (n + 1), ‖bHat k - b k‖ ≤ u * ‖b k‖) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
        bHat ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat bHat (k + 1) ≠ 0) := by
  let bHat : Fin (n + 1) → 𝕜 := fun k ↦ if k.1 = 0 then b k * (1 + δₐ k) else b k
  let aHat : Fin (n + 1) → 𝕜 := fun k ↦
    if k.1 = 0 then a k
    else if k.1 = 1 then a k * ((1 + δ_d k) * (1 + δₐ 0)) / (1 + δₐ k)
    else a k * (1 + δ_d k) / (1 + δₐ k)
  have hu0 : 0 ≤ u := le_trans (norm_nonneg (δₐ 0)) (hδa 0)
  have h1δa : ∀ k : Fin (n + 1), 1 + δₐ k ≠ 0 :=
    fun k ↦ one_add_ne_zero_of_norm_lt_one (lt_of_le_of_lt (hδa k) hu)
  have htail_ge2 : ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 → 2 ≤ k → k ≤ n + 1 →
      cfTailSeq aHat bHat k = flCfTailSeq a b δₐ δ_d k := by
    intro d
    induction d with
    | zero =>
      intro k hk _ _
      have hk_eq : k = n + 1 := by omega
      subst hk_eq; rw [cfTailSeq_succ, flCfTailSeq_succ]
    | succ d ih =>
      intro k hk hk2 hkn1
      have hkn : k ≤ n := by omega
      have hlt : k < n + 1 := Nat.lt_succ_of_le hkn
      have ih_next := ih (k + 1) (by omega) (by omega) (by omega)
      rw [cfTailSeq_of_lt aHat bHat (by omega) hlt,
        flCfTailSeq_of_lt a b δₐ δ_d (by omega) hlt, ih_next]
      have hk0 : (⟨k, hlt⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp; omega
      have hk1 : (⟨k, hlt⟩ : Fin (n + 1)).1 ≠ 1 := by dsimp; omega
      have hb_eq : bHat ⟨k, hlt⟩ = b ⟨k, hlt⟩ := by dsimp [bHat]; simp [hk0]
      have ha_eq : aHat ⟨k, hlt⟩ = a ⟨k, hlt⟩ * (1 + δ_d ⟨k, hlt⟩) / (1 + δₐ ⟨k, hlt⟩) := by
        dsimp [aHat]; simp [hk0, hk1]
      have hsum_ne := left_ne_zero_of_mul (hden k (by omega) hkn)
      have hδ_ne := h1δa ⟨k, hlt⟩
      rw [hb_eq, ha_eq]; field_simp [hsum_ne, hδ_ne]
  have hden_hat : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      bHat ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat bHat (k + 1) ≠ 0 := by
    intro k hk1 hkn
    have hlt : k < n + 1 := Nat.lt_succ_of_le hkn
    have hk0 : (⟨k, hlt⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp; omega
    have hb_eq : bHat ⟨k, hlt⟩ = b ⟨k, hlt⟩ := by dsimp [bHat]; simp [hk0]
    rw [hb_eq, htail_ge2 (n + 1 - (k + 1)) (k + 1) (by omega) (by omega) (by omega)]
    exact left_ne_zero_of_mul (hden k hk1 hkn)
  have heval : flCfTailEval a b δₐ δ_d = cfTailEval aHat bHat := by
    rw [flCfTailEval_def, cfTailEval_def]
    have hb0 : bHat 0 = b 0 * (1 + δₐ 0) := by dsimp [bHat]
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · subst hn0; rw [flCfTailSeq_succ, cfTailSeq_succ, hb0, add_zero, add_zero]
    · have h1lt : 1 < n + 1 := by omega
      have htail2 := htail_ge2 (n - 1) 2 (by omega) (by omega) (by omega)
      have hb1 : bHat ⟨1, h1lt⟩ = b ⟨1, h1lt⟩ := by dsimp [bHat]
      have ha1 : aHat ⟨1, h1lt⟩ =
          a ⟨1, h1lt⟩ * ((1 + δ_d ⟨1, h1lt⟩) * (1 + δₐ 0)) / (1 + δₐ ⟨1, h1lt⟩) := by
        dsimp [aHat]
      have hsum1 := left_ne_zero_of_mul (hden 1 (by omega) hn_pos)
      have hδ1 := h1δa ⟨1, h1lt⟩
      have htail1 : cfTailSeq aHat bHat 1 = flCfTailSeq a b δₐ δ_d 1 * (1 + δₐ 0) := by
        rw [cfTailSeq_of_lt aHat bHat (by omega) h1lt,
          flCfTailSeq_of_lt a b δₐ δ_d (by omega) h1lt, htail2, hb1, ha1]
        field_simp [hsum1, hδ1]
      rw [hb0, htail1]; ring
  refine ⟨aHat, bHat, heval, ?_, ?_, hden_hat⟩
  · exact norm_aHat_sub_le a δₐ δ_d (fun j ↦ (1 + δ_d j) * (1 + δₐ 0)) 2 (by omega) hu
      (fun j ↦ norm_one_add_mul_sub_one_le (hδd j) (hδa 0)) hδd hδa
  · intro k
    by_cases hk0 : k.1 = 0
    · have hbk : bHat k = b k * (1 + δₐ k) := by dsimp [bHat]; simp [hk0]
      have hsub : bHat k - b k = δₐ k * b k := by rw [hbk]; ring
      rw [hsub, norm_mul]; exact mul_le_mul_of_nonneg_right (hδa k) (norm_nonneg _)
    · have hbk : bHat k = b k := by dsimp [bHat]; simp [hk0]
      rw [hbk, sub_self, norm_zero]; exact mul_nonneg hu0 (norm_nonneg _)

/-- Depth-independent componentwise backward stability of the single-division continued fraction
evaluator `Papers.arxiv_2601_10667.flCfOneDivEval`: whenever `u < 1`, all rounding errors have
norm at most `u`, and all intermediate computed denominators
`(flCfOneDivPair a b δₘ δₐ δq k).1` (`1 ≤ k ≤ n`) are nonzero, the computed output equals exact
`Papers.arxiv_2601_10667.cfTailEval aHat bHat` for perturbed inputs with
`‖aHat k - a k‖ ≤ ((1 + u) ^ 3 / (1 - u) - 1) * ‖a k‖`,
`‖bHat k - b k‖ ≤ ((1 + u) ^ 3 - 1) * ‖b k‖`, and all perturbed tail denominators nonzero. -/
theorem flCfOneDivEval_eq_cfTailEval_perturbed {n : ℕ} (a b δₘ δₐ δq : Fin (n + 1) → 𝕜)
    (δ₀ : 𝕜) {u : ℝ} (hu : u < 1)
    (hδm : ∀ k : Fin (n + 1), ‖δₘ k‖ ≤ u)
    (hδa : ∀ k : Fin (n + 1), ‖δₐ k‖ ≤ u)
    (hδq : ∀ k : Fin (n + 1), ‖δq k‖ ≤ u)
    (hδ0 : ‖δ₀‖ ≤ u)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ n → (flCfOneDivPair a b δₘ δₐ δq k).1 ≠ 0) :
    ∃ aHat bHat : Fin (n + 1) → 𝕜,
      flCfOneDivEval a b δₘ δₐ δq δ₀ = cfTailEval aHat bHat ∧
      (∀ k : Fin (n + 1), ‖aHat k - a k‖ ≤ ((1 + u) ^ 3 / (1 - u) - 1) * ‖a k‖) ∧
      (∀ k : Fin (n + 1), ‖bHat k - b k‖ ≤ ((1 + u) ^ 3 - 1) * ‖b k‖) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
        bHat ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat bHat (k + 1) ≠ 0) := by
  let bHat : Fin (n + 1) → 𝕜 := fun k ↦
    if k.1 = 0 then b k * (1 + δₘ k) * (1 + δₐ k) * (1 + δ₀) else b k * (1 + δₘ k)
  let aHat : Fin (n + 1) → 𝕜 := fun k ↦
    if k.1 = 0 then a k
    else if k.1 = 1 then a k * ((1 + δq k) * (1 + δₐ 0) * (1 + δ₀)) / (1 + δₐ k)
    else a k * (1 + δq k) / (1 + δₐ k)
  have hu0 : 0 ≤ u := le_trans (norm_nonneg δ₀) hδ0
  have h1δa : ∀ k : Fin (n + 1), 1 + δₐ k ≠ 0 :=
    fun k ↦ one_add_ne_zero_of_norm_lt_one (lt_of_le_of_lt (hδa k) hu)
  have hinv_ge2 : ∀ d : ℕ, ∀ k : ℕ, k + d = n + 1 → 2 ≤ k → k ≤ n + 1 →
      (flCfOneDivPair a b δₘ δₐ δq k).1 ≠ 0 ∧
      (flCfOneDivPair a b δₘ δₐ δq k).2 / (flCfOneDivPair a b δₘ δₐ δq k).1 =
        cfTailSeq aHat bHat k ∧
      (∀ hkn : k ≤ n, bHat ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat bHat (k + 1) ≠ 0) := by
    intro d
    induction d with
    | zero =>
      intro k hk _ _
      have hk_eq : k = n + 1 := by omega
      subst hk_eq; refine ⟨by simp, by simp, fun h ↦ by omega⟩
    | succ d ih =>
      intro k hk hk2 hkn1
      have hkn : k ≤ n := by omega
      have hlt : k < n + 1 := Nat.lt_succ_of_le hkn
      obtain ⟨hp_next, hratio_next, _⟩ := ih (k + 1) (by omega) (by omega) (by omega)
      have hq_next : (flCfOneDivPair a b δₘ δₐ δq (k + 1)).2 =
          cfTailSeq aHat bHat (k + 1) * (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 :=
        (div_eq_iff hp_next).mp hratio_next
      have hpair := flCfOneDivPair_of_one_le a b δₘ δₐ δq (by omega) hkn
      have hk0 : (⟨k, hlt⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp; omega
      have hk1 : (⟨k, hlt⟩ : Fin (n + 1)).1 ≠ 1 := by dsimp; omega
      have hb_eq : bHat ⟨k, hlt⟩ = b ⟨k, hlt⟩ * (1 + δₘ ⟨k, hlt⟩) := by dsimp [bHat]; simp [hk0]
      have ha_eq : aHat ⟨k, hlt⟩ = a ⟨k, hlt⟩ * (1 + δq ⟨k, hlt⟩) / (1 + δₐ ⟨k, hlt⟩) := by
        dsimp [aHat]; simp [hk0, hk1]
      have hp_eq : (flCfOneDivPair a b δₘ δₐ δq k).1 =
          (bHat ⟨k, hlt⟩ + cfTailSeq aHat bHat (k + 1)) *
            (flCfOneDivPair a b δₘ δₐ δq (k + 1)).1 * (1 + δₐ ⟨k, hlt⟩) := by
        rw [hpair, hq_next, hb_eq]; ring
      have hp_k : (flCfOneDivPair a b δₘ δₐ δq k).1 ≠ 0 := hp k (by omega) hkn
      have hden_k : bHat ⟨k, hlt⟩ + cfTailSeq aHat bHat (k + 1) ≠ 0 := by
        intro h0; apply hp_k; rw [hp_eq, h0, zero_mul, zero_mul]
      have hδ_ne := h1δa ⟨k, hlt⟩
      have hratio_k : (flCfOneDivPair a b δₘ δₐ δq k).2 / (flCfOneDivPair a b δₘ δₐ δq k).1 =
          cfTailSeq aHat bHat k := by
        rw [hp_eq, hpair, cfTailSeq_of_lt aHat bHat (by omega) hlt, ha_eq]
        field_simp [hp_next, hden_k, hδ_ne]
      exact ⟨hp_k, hratio_k, fun _ ↦ hden_k⟩
  have hstep1 : ∀ hn : 1 ≤ n,
      let h1lt : 1 < n + 1 := Nat.lt_succ_of_le hn
      bHat ⟨1, h1lt⟩ + cfTailSeq aHat bHat 2 ≠ 0 ∧
        ((flCfOneDivPair a b δₘ δₐ δq 1).2 / (flCfOneDivPair a b δₘ δₐ δq 1).1) *
            (1 + δₐ 0) * (1 + δ₀) =
          cfTailSeq aHat bHat 1 := by
    intro hn
    have h1lt : 1 < n + 1 := Nat.lt_succ_of_le hn
    obtain ⟨hp2, hratio2, _⟩ := hinv_ge2 (n - 1) 2 (by omega) (by omega) (by omega)
    have hq2 : (flCfOneDivPair a b δₘ δₐ δq 2).2 =
        cfTailSeq aHat bHat 2 * (flCfOneDivPair a b δₘ δₐ δq 2).1 :=
      (div_eq_iff hp2).mp hratio2
    have hpair1 := flCfOneDivPair_of_one_le a b δₘ δₐ δq (k := 1) (by omega) hn
    have hb1 : bHat ⟨1, h1lt⟩ = b ⟨1, h1lt⟩ * (1 + δₘ ⟨1, h1lt⟩) := by dsimp [bHat]
    have ha1 : aHat ⟨1, h1lt⟩ =
        a ⟨1, h1lt⟩ * ((1 + δq ⟨1, h1lt⟩) * (1 + δₐ 0) * (1 + δ₀)) / (1 + δₐ ⟨1, h1lt⟩) := by
      dsimp [aHat]
    have hp1_eq : (flCfOneDivPair a b δₘ δₐ δq 1).1 =
        (bHat ⟨1, h1lt⟩ + cfTailSeq aHat bHat 2) *
          (flCfOneDivPair a b δₘ δₐ δq 2).1 * (1 + δₐ ⟨1, h1lt⟩) := by
      rw [hpair1, hq2, hb1]; ring
    have hden1 : bHat ⟨1, h1lt⟩ + cfTailSeq aHat bHat 2 ≠ 0 := by
      intro h0; apply hp 1 (by omega) hn; rw [hp1_eq, h0, zero_mul, zero_mul]
    have hδ1 := h1δa ⟨1, h1lt⟩
    refine ⟨hden1, ?_⟩
    rw [cfTailSeq_of_lt aHat bHat (by omega) h1lt, hp1_eq, hpair1, ha1]
    field_simp [hp2, hden1, hδ1]
  have hden_hat : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      bHat ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat bHat (k + 1) ≠ 0 := by
    intro k hk1 hkn
    by_cases hk2 : 2 ≤ k
    · exact (hinv_ge2 (n + 1 - k) k (by omega) hk2 (by omega)).2.2 hkn
    · have hk_eq : k = 1 := by omega
      subst hk_eq; exact (hstep1 hkn).1
  have heval : flCfOneDivEval a b δₘ δₐ δq δ₀ = cfTailEval aHat bHat := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · subst hn0; rw [flCfOneDivEval_fin_one, cfTailEval_fin_one]; dsimp [bHat]
    · have hp1 := hp 1 (by omega) hn_pos
      have hb0 : bHat 0 = b 0 * (1 + δₘ 0) * (1 + δₐ 0) * (1 + δ₀) := by dsimp [bHat]
      rw [flCfOneDivEval_def, flCfOneDivPair_zero, cfTailEval_def, hb0, ← (hstep1 hn_pos).2]
      field_simp [hp1]
  refine ⟨aHat, bHat, heval, ?_, ?_, hden_hat⟩
  · exact norm_aHat_sub_le a δₐ δq (fun j ↦ (1 + δq j) * (1 + δₐ 0) * (1 + δ₀)) 3 (by omega) hu
      (fun j ↦ norm_one_add_mul3_sub_one_le (hδq j) (hδa 0) hδ0) hδq hδa
  · intro k
    by_cases hk0 : k.1 = 0
    · have hbk : bHat k = b k * ((1 + δₘ k) * (1 + δₐ k) * (1 + δ₀)) := by
        dsimp [bHat]; simp only [hk0, ↓reduceIte]; ring
      have hsub : bHat k - b k = ((1 + δₘ k) * (1 + δₐ k) * (1 + δ₀) - 1) * b k := by
        rw [hbk]; ring
      rw [hsub, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_one_add_mul3_sub_one_le (hδm k) (hδa k) hδ0)
        (norm_nonneg _)
    · have hbk : bHat k = b k * (1 + δₘ k) := by dsimp [bHat]; simp [hk0]
      have hsub : bHat k - b k = δₘ k * b k := by rw [hbk]; ring
      have hule : u ≤ (1 + u) ^ 3 - 1 := by nlinarith [sq_nonneg u]
      rw [hsub, norm_mul]; exact mul_le_mul_of_nonneg_right (le_trans (hδm k) hule) (norm_nonneg _)

/-- Unified Theorem 1 headline packaging the exact arithmetic equivalence, step-wise addition
relative condition-number equality (`1 ≤ k ≤ n` and `k = 0`), and depth-independent componentwise
backward stability of both the tail-ordered (`Papers.arxiv_2601_10667.flCfTailEval`) and
single-division (`Papers.arxiv_2601_10667.flCfOneDivEval`) continued fraction evaluators. -/
theorem theorem1_same_stability {n : ℕ} (a b δₘ δₐ δq δ_d : Fin (n + 1) → 𝕜) (δ₀ : 𝕜)
    {u : ℝ} (hu : u < 1)
    (hδm : ∀ k : Fin (n + 1), ‖δₘ k‖ ≤ u)
    (hδa : ∀ k : Fin (n + 1), ‖δₐ k‖ ≤ u)
    (hδq : ∀ k : Fin (n + 1), ‖δq k‖ ≤ u)
    (hδd : ∀ k : Fin (n + 1), ‖δ_d k‖ ≤ u)
    (hδ0 : ‖δ₀‖ ≤ u)
    (hden : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ n,
      b ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq a b (j + 1) ≠ 0)
    (hden_tail : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
      (b ⟨k, Nat.lt_succ_of_le hkn⟩ + flCfTailSeq a b δₐ δ_d (k + 1)) *
        (1 + δₐ ⟨k, Nat.lt_succ_of_le hkn⟩) ≠ 0)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ n → (flCfOneDivPair a b δₘ δₐ δq k).1 ≠ 0) :
    cfOneDivEval a b = cfTailEval a b ∧
      ((∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
        relAddCondNum
            (b ⟨k, Nat.lt_succ_of_le hkn⟩ * (cfOneDivPair a b (k + 1)).1)
            (cfOneDivPair a b (k + 1)).2 =
          relAddCondNum (b ⟨k, Nat.lt_succ_of_le hkn⟩) (cfTailSeq a b (k + 1))) ∧
        relAddCondNum (b 0 * (cfOneDivPair a b 1).1) (cfOneDivPair a b 1).2 =
          relAddCondNum (b 0) (cfTailSeq a b 1)) ∧
      (∃ aHat₁ bHat₁ : Fin (n + 1) → 𝕜,
        flCfTailEval a b δₐ δ_d = cfTailEval aHat₁ bHat₁ ∧
        (∀ k : Fin (n + 1), ‖aHat₁ k - a k‖ ≤ ((1 + u) ^ 2 / (1 - u) - 1) * ‖a k‖) ∧
        (∀ k : Fin (n + 1), ‖bHat₁ k - b k‖ ≤ u * ‖b k‖) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
          bHat₁ ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat₁ bHat₁ (k + 1) ≠ 0)) ∧
      (∃ aHat₂ bHat₂ : Fin (n + 1) → 𝕜,
        flCfOneDivEval a b δₘ δₐ δq δ₀ = cfTailEval aHat₂ bHat₂ ∧
        (∀ k : Fin (n + 1), ‖aHat₂ k - a k‖ ≤ ((1 + u) ^ 3 / (1 - u) - 1) * ‖a k‖) ∧
        (∀ k : Fin (n + 1), ‖bHat₂ k - b k‖ ≤ ((1 + u) ^ 3 - 1) * ‖b k‖) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
          bHat₂ ⟨k, Nat.lt_succ_of_le hkn⟩ + cfTailSeq aHat₂ bHat₂ (k + 1) ≠ 0)) :=
  ⟨cfOneDivEval_eq_cfTailEval a b hden,
    ⟨fun _ hk1 hkn ↦ relAddCondNum_cfOneDiv_eq_cfTail a b hden hk1 hkn,
      relAddCondNum_cfOneDiv_zero_eq_cfTail a b hden⟩,
    flCfTailEval_eq_cfTailEval_perturbed a b δₐ δ_d hu hδa hδd hden_tail,
    flCfOneDivEval_eq_cfTailEval_perturbed a b δₘ δₐ δq δ₀ hu hδm hδa hδq hδ0 hp⟩

end BackwardStability

section Witness

/-- Non-degenerate 3-node intended-domain witness (`z = ![0, 1, 2]`, `w = ![1, 1 / 2, 2 / 3]`,
`ζ = 3` over `ℝ`): verifies node injectivity, nonvanishing tail denominators, explicit addition
condition numbers and their step-wise scaling equality across both evaluators, and concrete
depth-independent backward error realization at unit roundoff `u = 1 / 16`. -/
theorem tcf_stability_three_node_witness :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let w : Fin 3 → ℝ := ![1, 1 / 2, 2 / 3]
    let a := tcfNumVec z 3
    let u : ℝ := 1 / 16
    let δₘ : Fin 3 → ℝ := ![1 / 16, -1 / 16, 1 / 32]
    let δₐ : Fin 3 → ℝ := ![-1 / 16, 1 / 32, -1 / 16]
    let δq : Fin 3 → ℝ := ![0, 1 / 16, -1 / 32]
    let δ_d : Fin 3 → ℝ := ![0, -1 / 16, 1 / 32]
    let δ₀ : ℝ := 1 / 32
    Function.Injective z ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0) ∧
      cfTailEval a w = 13 / 7 ∧
      cfOneDivEval a w = 13 / 7 ∧
      (relAddCondNum (w 2) (cfTailSeq a w 3) = 1 ∧
        relAddCondNum (w 1) (cfTailSeq a w 2) = 1 ∧
        relAddCondNum (w 0) (cfTailSeq a w 1) = 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hk2 : k ≤ 2,
        relAddCondNum (w ⟨k, Nat.lt_succ_of_le hk2⟩ * (cfOneDivPair a w (k + 1)).1)
            (cfOneDivPair a w (k + 1)).2 =
          relAddCondNum (w ⟨k, Nat.lt_succ_of_le hk2⟩) (cfTailSeq a w (k + 1))) ∧
      relAddCondNum (w 0 * (cfOneDivPair a w 1).1) (cfOneDivPair a w 1).2 =
        relAddCondNum (w 0) (cfTailSeq a w 1) ∧
      (∃ aHat₁ bHat₁ : Fin 3 → ℝ,
        flCfTailEval a w δₐ δ_d = cfTailEval aHat₁ bHat₁ ∧
        (∀ k : Fin 3, ‖aHat₁ k - a k‖ ≤ ((1 + u) ^ 2 / (1 - u) - 1) * ‖a k‖) ∧
        (∀ k : Fin 3, ‖bHat₁ k - w k‖ ≤ u * ‖w k‖) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ hk2 : k ≤ 2,
          bHat₁ ⟨k, Nat.lt_succ_of_le hk2⟩ + cfTailSeq aHat₁ bHat₁ (k + 1) ≠ 0)) ∧
      (∃ aHat₂ bHat₂ : Fin 3 → ℝ,
        flCfOneDivEval a w δₘ δₐ δq δ₀ = cfTailEval aHat₂ bHat₂ ∧
        (∀ k : Fin 3, ‖aHat₂ k - a k‖ ≤ ((1 + u) ^ 3 / (1 - u) - 1) * ‖a k‖) ∧
        (∀ k : Fin 3, ‖bHat₂ k - w k‖ ≤ ((1 + u) ^ 3 - 1) * ‖w k‖) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ hk2 : k ≤ 2,
          bHat₂ ⟨k, Nat.lt_succ_of_le hk2⟩ + cfTailSeq aHat₂ bHat₂ (k + 1) ≠ 0)) ∧
      flCfOneDivEval a w δₘ δₐ δq δ₀ ≠ cfOneDivEval a w := by
  intro z w a u δₘ δₐ δq δ_d δ₀
  have hz : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [z] at hij
  have ha1 : a 1 = 3 := by dsimp [a]; rw [tcfNumVec_def]; norm_num [z]
  have ha2 : a 2 = 2 := by dsimp [a]; rw [tcfNumVec_def]; norm_num [z]
  have htail2 : tcfTailEval z w 3 2 = 2 / 3 := by rw [tcfTailEval_last]; norm_num [w]
  have htail1 : tcfTailEval z w 3 1 = 7 / 2 := by
    rw [tcfTailEval_of_lt z w 3 (by omega), htail2]; norm_num [w, z]
  have hden_tcf : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w 3 j ≠ 0 := by
    intro j hj1 hj2
    interval_cases j <;> simp only [htail1, htail2] <;> norm_num
  have hcf3 : cfTailSeq a w 3 = 0 := cfTailSeq_succ a w
  have hcf2 : cfTailSeq a w 2 = 3 := by
    rw [cfTailSeq_of_lt a w (by omega) (by omega), hcf3]; norm_num [ha2, w]
  have hcf1 : cfTailSeq a w 1 = 6 / 7 := by
    rw [cfTailSeq_of_lt a w (by omega) (by omega), hcf2]; norm_num [ha1, w]
  have heval_tail : cfTailEval a w = 13 / 7 := by rw [cfTailEval_def, hcf1]; norm_num [w]
  have hcf_den : ∀ j : ℕ, 1 ≤ j → ∀ hjn : j ≤ 2,
      w ⟨j, Nat.lt_succ_of_le hjn⟩ + cfTailSeq a w (j + 1) ≠ 0 := by
    intro j hj1 hjn
    interval_cases j <;> simp only [hcf2, hcf3] <;> norm_num [w]
  have heval_one : cfOneDivEval a w = 13 / 7 := by
    rw [cfOneDivEval_eq_cfTailEval a w hcf_den, heval_tail]
  have hcond : relAddCondNum (w 2) (cfTailSeq a w 3) = 1 ∧
      relAddCondNum (w 1) (cfTailSeq a w 2) = 1 ∧
      relAddCondNum (w 0) (cfTailSeq a w 1) = 1 := by
    rw [relAddCondNum_def, relAddCondNum_def, relAddCondNum_def, hcf3, hcf2, hcf1]
    norm_num [w]
  have hthm1 := relAddCondNum_tcfOneDiv_eq_tcfTail z w 3 hden_tcf
  have hδm (k : Fin 3) : ‖δₘ k‖ ≤ u := by fin_cases k <;> norm_num [Real.norm_eq_abs, δₘ, u]
  have hδa (k : Fin 3) : ‖δₐ k‖ ≤ u := by fin_cases k <;> norm_num [Real.norm_eq_abs, δₐ, u]
  have hδq (k : Fin 3) : ‖δq k‖ ≤ u := by fin_cases k <;> norm_num [Real.norm_eq_abs, δq, u]
  have hδd (k : Fin 3) : ‖δ_d k‖ ≤ u := by fin_cases k <;> norm_num [Real.norm_eq_abs, δ_d, u]
  have hδ0 : ‖δ₀‖ ≤ u := by norm_num [Real.norm_eq_abs, δ₀, u]
  have hfl_u3 : flCfTailSeq a w δₐ δ_d 3 = 0 := flCfTailSeq_succ a w δₐ δ_d
  have hfl_u2 : flCfTailSeq a w δₐ δ_d 2 = 33 / 10 := by
    rw [flCfTailSeq_of_lt a w δₐ δ_d (by omega) (by omega), hfl_u3]; norm_num [ha2, w, δₐ, δ_d]
  have hden_fl_tail : ∀ k : ℕ, 1 ≤ k → ∀ hk2 : k ≤ 2,
      (w ⟨k, Nat.lt_succ_of_le hk2⟩ + flCfTailSeq a w δₐ δ_d (k + 1)) *
        (1 + δₐ ⟨k, Nat.lt_succ_of_le hk2⟩) ≠ 0 := by
    intro k hk1 hk2; interval_cases k <;> simp only [hfl_u2, hfl_u3] <;> norm_num [w, δₐ]
  have hp3 : flCfOneDivPair a w δₘ δₐ δq 3 = (1, 0) := flCfOneDivPair_succ a w δₘ δₐ δq
  have hp2 : flCfOneDivPair a w δₘ δₐ δq 2 = (165 / 256, 31 / 16) := by
    rw [flCfOneDivPair_of_one_le a w δₘ δₐ δq (by omega) (by omega), hp3]
    ext <;> norm_num [ha2, w, δₘ, δₐ, δq]
  have hp1 : flCfOneDivPair a w δₘ δₐ δq 1 = (605451 / 262144, 165 / 256 * 3 * (17 / 16)) := by
    rw [flCfOneDivPair_of_one_le a w δₘ δₐ δq (by omega) (by omega), hp2]
    ext <;> norm_num [ha1, w, δₘ, δₐ, δq]
  have hp_ne : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → (flCfOneDivPair a w δₘ δₐ δq k).1 ≠ 0 := by
    intro k hk1 hk2; interval_cases k <;> simp only [hp1, hp2] <;> norm_num
  have hbw_tail :=
    flCfTailEval_eq_cfTailEval_perturbed a w δₐ δ_d (by norm_num [u]) hδa hδd hden_fl_tail
  have hbw_one := flCfOneDivEval_eq_cfTailEval_perturbed a w δₘ δₐ δq δ₀ (by norm_num [u])
    hδm hδa hδq hδ0 hp_ne
  have hp0 := flCfOneDivPair_zero a w δₘ δₐ δq
  have hneq : flCfOneDivEval a w δₘ δₐ δq δ₀ ≠ cfOneDivEval a w := by
    rw [flCfOneDivEval_def, hp0, hp1, heval_one]; norm_num [w, δₘ, δₐ, δ₀]
  exact ⟨hz, hden_tcf, heval_tail, heval_one, hcond, hthm1.1, hthm1.2, hbw_tail, hbw_one, hneq⟩

/-- Cancellation and attainment witness on the same 3-node TCF (`z = ![0, 1, 2]`,
`w = ![1, 1 / 2, 2 / 3]`) evaluated at `ζ = 1 / 2` over `ℝ`, where opposite-signed tail terms yield
addition condition number `5 > 1`, matching the single-division step condition number and attained
at unit roundoff `u = 1 / 16`. -/
theorem tcf_stability_cancellation_witness :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let w : Fin 3 → ℝ := ![1, 1 / 2, 2 / 3]
    let a := tcfNumVec z (1 / 2)
    (∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w (1 / 2) j ≠ 0) ∧
      relAddCondNum (w 1) (cfTailSeq a w 2) = 5 ∧
      relAddCondNum (w 1 * (cfOneDivPair a w 2).1) (cfOneDivPair a w 2).2 = 5 ∧
      (∃ δ₁ δ₂ : ℝ, ‖δ₁‖ ≤ 1 / 16 ∧ ‖δ₂‖ ≤ 1 / 16 ∧
        ‖(w 1 * (1 + δ₁) + cfTailSeq a w 2 * (1 + δ₂)) - (w 1 + cfTailSeq a w 2)‖ /
            ‖w 1 + cfTailSeq a w 2‖ = (1 / 16 : ℝ) * 5) := by
  intro z w a
  have ha2 : a 2 = -1 / 2 := by dsimp [a]; rw [tcfNumVec_def]; norm_num [z]
  have htail2 : tcfTailEval z w (1 / 2) 2 = 2 / 3 := by rw [tcfTailEval_last]; norm_num [w]
  have htail1 : tcfTailEval z w (1 / 2) 1 = -1 / 4 := by
    rw [tcfTailEval_of_lt z w (1 / 2) (by omega), htail2]; norm_num [w, z]
  have hden_tcf : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → tcfTailEval z w (1 / 2) j ≠ 0 := by
    intro j hj1 hj2; interval_cases j <;> simp only [htail1, htail2] <;> norm_num
  have hcf3 : cfTailSeq a w 3 = 0 := cfTailSeq_succ a w
  have hcf2 : cfTailSeq a w 2 = -3 / 4 := by
    rw [cfTailSeq_of_lt a w (by omega) (by omega), hcf3]; norm_num [ha2, w]
  have hcond : relAddCondNum (w 1) (cfTailSeq a w 2) = 5 := by
    rw [relAddCondNum_def, hcf2]; norm_num [w]
  have hthm1 := (relAddCondNum_tcfOneDiv_eq_tcfTail z w (1 / 2) hden_tcf).1 1 (by omega) (by omega)
  have hcond_onediv : relAddCondNum (w 1 * (cfOneDivPair a w 2).1) (cfOneDivPair a w 2).2 = 5 := by
    dsimp [a]
    change relAddCondNum (w ⟨1, by omega⟩ * (cfOneDivPair (tcfNumVec z (1 / 2)) w (1 + 1)).1)
        (cfOneDivPair (tcfNumVec z (1 / 2)) w (1 + 1)).2 = 5
    rw [hthm1]; exact hcond
  have hsum_ne : w 1 + cfTailSeq a w 2 ≠ 0 := by norm_num [hcf2, w]
  obtain ⟨δ₁, δ₂, h1, h2, hatt⟩ :=
    relAddCondNum_attained_real hsum_ne (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [hcond] at hatt; exact ⟨hden_tcf, hcond, hcond_onediv, δ₁, δ₂, h1, h2, hatt⟩

end Witness

end Papers.arxiv_2601_10667
