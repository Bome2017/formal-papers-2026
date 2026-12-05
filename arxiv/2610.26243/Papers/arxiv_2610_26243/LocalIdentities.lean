module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion Probability and Local Drift Identities

Algebraic definitions and local one-step inequalities for the adaptive deletion probability
$p(r) = 2r / (1 + 3r)$, the conditional weight step factor $D(r) = (1 + r)^2 / (1 + 3r)$, and
the inverse-weight drift gap $\delta(r) = 1 - 1 / (2(1 + r)) - 1 / (2 D(r))$ from
`arXiv:2610.26243v1`.

## Main declarations

- `APIntersecting.delProb`, `APIntersecting.delProb_def`, `APIntersecting.delProb_nonneg`,
  `APIntersecting.delProb_le_half`, `APIntersecting.delProb_le_one`.
- `APIntersecting.weightStep`, `APIntersecting.weightStep_def`,
  `APIntersecting.weightStep_eq_one_sub_add`, `APIntersecting.weightStep_pos`,
  `APIntersecting.weightStep_le_one`.
- `APIntersecting.driftGap`, `APIntersecting.driftGap_def`, `APIntersecting.driftGap_eq`,
  `APIntersecting.driftGap_nonneg`, `APIntersecting.delProb_div_two_mul_weightStep_eq`,
  `APIntersecting.delProb_div_two_mul_weightStep_le`,
  `APIntersecting.delProb_sq_div_two_mul_weightStep_eq`,
  `APIntersecting.delProb_sq_div_two_mul_weightStep_le`,
  `APIntersecting.inv_one_add_add_inv_weightStep_div_two`.

## Source correspondence

Anchored to
`Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`):

-  (lines 281–283): `APIntersecting.delProb`,
  `APIntersecting.delProb_def`, `APIntersecting.delProb_nonneg`,
  `APIntersecting.delProb_le_half`, `APIntersecting.delProb_le_one`.
- ,  (lines 300–312):
  `APIntersecting.weightStep`, `APIntersecting.weightStep_def`,
  `APIntersecting.weightStep_eq_one_sub_add`, `APIntersecting.weightStep_pos`,
  `APIntersecting.weightStep_le_one`.
- , ,  (lines 365–384):
  `APIntersecting.driftGap`, `APIntersecting.driftGap_def`, `APIntersecting.driftGap_eq`,
  `APIntersecting.driftGap_nonneg`, `APIntersecting.delProb_div_two_mul_weightStep_eq`,
  `APIntersecting.delProb_div_two_mul_weightStep_le`,
  `APIntersecting.delProb_sq_div_two_mul_weightStep_eq`,
  `APIntersecting.delProb_sq_div_two_mul_weightStep_le`,
  `APIntersecting.inv_one_add_add_inv_weightStep_div_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

/-- Deletion probability `p(r) = 2 * r / (1 + 3 * r)` in terms of the relative gap `r`. -/
noncomputable def delProb (r : ℝ) : ℝ := 2 * r / (1 + 3 * r)

/-- Definitional unfolding of `APIntersecting.delProb`. -/
theorem delProb_def (r : ℝ) : delProb r = 2 * r / (1 + 3 * r) := rfl

/-- For `0 ≤ r`, the deletion probability `delProb r` is nonnegative. -/
theorem delProb_nonneg {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ delProb r := by
  rw [delProb_def]
  positivity

/-- For `0 ≤ r` and `r ≤ 1`, the deletion probability satisfies `delProb r ≤ 1 / 2`. -/
theorem delProb_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : delProb r ≤ 1 / 2 := by
  rw [delProb_def, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- For `0 ≤ r` and `r ≤ 1`, the deletion probability satisfies `delProb r ≤ 1`. -/
theorem delProb_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : delProb r ≤ 1 := by
  linarith [delProb_le_half hr0 hr1]

/-- Conditional weight step factor `D(r) = (1 + r) ^ 2 / (1 + 3 * r)`. -/
noncomputable def weightStep (r : ℝ) : ℝ := (1 + r) ^ 2 / (1 + 3 * r)

/-- Definitional unfolding of `APIntersecting.weightStep`. -/
theorem weightStep_def (r : ℝ) : weightStep r = (1 + r) ^ 2 / (1 + 3 * r) := rfl

/-- When `1 + 3 * r ≠ 0`, `weightStep r` equals `1 - r + 2 * r * delProb r`. -/
theorem weightStep_eq_one_sub_add {r : ℝ} (hr : 1 + 3 * r ≠ 0) :
    weightStep r = 1 - r + 2 * r * delProb r := by
  rw [weightStep_def, delProb_def]
  calc
    (1 + r) ^ 2 / (1 + 3 * r)
        = ((1 - r) * (1 + 3 * r) + 2 * r * (2 * r)) / (1 + 3 * r) := by ring
    _ = 1 - r + 2 * r * (2 * r / (1 + 3 * r)) := by
      rw [add_div, mul_div_cancel_right₀ _ hr, mul_div_assoc']

/-- For `0 ≤ r`, the weight step factor `weightStep r` is strictly positive. -/
theorem weightStep_pos {r : ℝ} (hr0 : 0 ≤ r) : 0 < weightStep r := by
  rw [weightStep_def]
  positivity

/-- For `0 ≤ r` and `r ≤ 1`, the weight step factor satisfies `weightStep r ≤ 1`. -/
theorem weightStep_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : weightStep r ≤ 1 := by
  rw [weightStep_def, div_le_one (by positivity)]
  have hdiff : 1 + 3 * r - (1 + r) ^ 2 = r * (1 - r) := by ring
  have hnonneg : 0 ≤ r * (1 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  linarith

/-- Local drift gap `δ(r) = 1 - 1 / (2 * (1 + r)) - 1 / (2 * weightStep r)`. -/
noncomputable def driftGap (r : ℝ) : ℝ :=
  1 - 1 / (2 * (1 + r)) - 1 / (2 * weightStep r)

/-- Definitional unfolding of `APIntersecting.driftGap`. -/
theorem driftGap_def (r : ℝ) :
    driftGap r = 1 - 1 / (2 * (1 + r)) - 1 / (2 * weightStep r) := rfl

/-- For `0 ≤ r`, the local drift gap satisfies `driftGap r = r ^ 2 / (1 + r) ^ 2`. -/
theorem driftGap_eq {r : ℝ} (hr0 : 0 ≤ r) : driftGap r = r ^ 2 / (1 + r) ^ 2 := by
  rw [driftGap_def, weightStep_def]
  field_simp
  ring

/-- For `0 ≤ r`, the local drift gap `driftGap r` is nonnegative. -/
theorem driftGap_nonneg {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ driftGap r := by
  rw [driftGap_eq hr0]
  positivity

/-- For `0 ≤ r`, the marked-cost ratio satisfies
`delProb r / (2 * weightStep r) = r / (1 + r) ^ 2`. -/
theorem delProb_div_two_mul_weightStep_eq {r : ℝ} (hr0 : 0 ≤ r) :
    delProb r / (2 * weightStep r) = r / (1 + r) ^ 2 := by
  rw [delProb_def, weightStep_def]
  field_simp

/-- For `0 ≤ r`, the marked-cost ratio satisfies
`delProb r / (2 * weightStep r) ≤ 1 / 4`. -/
theorem delProb_div_two_mul_weightStep_le {r : ℝ} (hr0 : 0 ≤ r) :
    delProb r / (2 * weightStep r) ≤ 1 / 4 := by
  rw [delProb_div_two_mul_weightStep_eq hr0, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ (1 - r) ^ 2 := sq_nonneg (1 - r)
  linarith

/-- For `0 ≤ r`, the energy-cost ratio satisfies
`delProb r ^ 2 / (2 * weightStep r) = 2 * r ^ 2 / ((1 + r) ^ 2 * (1 + 3 * r))`. -/
theorem delProb_sq_div_two_mul_weightStep_eq {r : ℝ} (hr0 : 0 ≤ r) :
    delProb r ^ 2 / (2 * weightStep r) = 2 * r ^ 2 / ((1 + r) ^ 2 * (1 + 3 * r)) := by
  rw [delProb_def, weightStep_def]
  field_simp

/-- For `0 ≤ r`, the energy-cost ratio satisfies
`delProb r ^ 2 / (2 * weightStep r) ≤ 2 * driftGap r`. -/
theorem delProb_sq_div_two_mul_weightStep_le {r : ℝ} (hr0 : 0 ≤ r) :
    delProb r ^ 2 / (2 * weightStep r) ≤ 2 * driftGap r := by
  rw [delProb_sq_div_two_mul_weightStep_eq hr0, driftGap_eq hr0,
    show 2 * (r ^ 2 / (1 + r) ^ 2) = 2 * r ^ 2 / (1 + r) ^ 2 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (by linarith)) (by positivity)

/-- For `0 ≤ r`, the sum of reciprocal branch weights satisfies
`1 / (2 * (1 + r)) + 1 / (2 * weightStep r) = 1 - driftGap r`. -/
theorem inv_one_add_add_inv_weightStep_div_two {r : ℝ} (hr0 : 0 ≤ r) :
    1 / (2 * (1 + r)) + 1 / (2 * weightStep r) = 1 - driftGap r := by
  rw [driftGap_eq hr0, weightStep_def]
  field_simp
  ring

end APIntersecting
