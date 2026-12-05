module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Pannunzio, Ashley Shaffer, Gregory
   Shaver, Shreyas Sundaram, "Optimal Strategies in a Sequential Contest with Failures",
   arXiv:2609.19706, https://arxiv.org/abs/2609.19706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19706.Model

/-!
# Root Analysis and Indifference Thresholds

Algebraic threshold comparisons, critical-boundary utility comparison, and quadratic root and sign
analysis for Player 2's Stackelberg optimization problem in *Optimal Strategies in a Sequential
Contest with Failures* (`arXiv:2609.19706`).

## Main declarations

- `Papers.arxiv_2609_19706.SequentialContest.uThreshCurve`,
  `Papers.arxiv_2609_19706.SequentialContest.uHatCurve`: normalized threshold-effort and
  interior-effort utility curves parametrized by the relative ability ratio `a`.
- `Papers.arxiv_2609_19706.SequentialContest.one_add_c1Bar_div_one_add_c2Bar_lt_one_div_iff`,
  `Papers.arxiv_2609_19706.SequentialContest.alphaCrit_lt_one_add_c1Bar_div`,
  `Papers.arxiv_2609_19706.SequentialContest.c2Bar_mul_alphaCrit_lt_one`: exact threshold
  orderings separating the normalized cost regimes.
- `Papers.arxiv_2609_19706.SequentialContest.uHatCurve_alphaCrit_le_uThreshCurve_alphaCrit`,
  `Papers.arxiv_2609_19706.SequentialContest.uHatCurve_alphaCrit_lt_uThreshCurve_alphaCrit_iff`:
  comparison of the threshold and interior utility curves at the critical boundary `alphaCrit`.
- `Papers.arxiv_2609_19706.SequentialContest.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar`,
  `Papers.arxiv_2609_19706.SequentialContest.alphaCrit_le_alphaStar`,
  `Papers.arxiv_2609_19706.SequentialContest.uHatCurve_lt_uThreshCurve_of_lt`,
  `Papers.arxiv_2609_19706.SequentialContest.uThreshCurve_lt_uHatCurve_of_lt`,
  `Papers.arxiv_2609_19706.SequentialContest.uThreshCurve_eq_uHatCurve_iff_of_gt`,
  `Papers.arxiv_2609_19706.SequentialContest.c2Bar_mul_alphaStar_lt_one_iff`,
  `Papers.arxiv_2609_19706.SequentialContest.alphaStar_le_one_add_c1Bar_div`: quadratic
  intersection, root ordering, and sign analysis on `[alphaCrit, ∞)`.

## Source correspondence

Anchored to `main.tex`:

- Lemma 3: `uThreshCurve_alphaStar_eq_uHatCurve_alphaStar`,
  `uThreshCurve_eq_uHatCurve_iff_of_gt`, `uThreshCurve_eq_uHatCurve_Ioc_iff`,
  `root_calculation_of_gt`, `alphaStar_eq_one_div_c2Bar_iff_ratio`.
- Section 3.2: threshold orderings
  `one_add_c1Bar_div_one_add_c2Bar_lt_one_div_iff`,
  `one_div_lt_one_add_c1Bar_div_one_add_c2Bar_iff`,
  `one_add_c1Bar_div_one_add_c2Bar_eq_one_div_iff`, `c2Bar_mul_alphaStar_lt_one_iff`,
  `alphaStar_lt_one_add_c1Bar_div`, `uHatCurve_lt_uThreshCurve_of_lt`,
  `uThreshCurve_lt_uHatCurve_of_lt`.
- Appendix:
  `uHatCurve_alphaCrit_le_uThreshCurve_alphaCrit`,
  `uHatCurve_alphaCrit_lt_uThreshCurve_alphaCrit_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19706

namespace SequentialContest

/-! ### Normalized Threshold and Interior Utility Curves -/

/-- Normalized utility curve for Player 2 at the deterrence threshold `xThreshold` as a function
of the relative ability ratio `a`. -/
noncomputable def uThreshCurve (G : SequentialContest) (a : ℝ) : ℝ :=
  1 - a * ((1 + G.c2Bar) / (1 + G.c1Bar))

/-- Definitional unfolding lemma for `uThreshCurve`. -/
theorem uThreshCurve_def (G : SequentialContest) (a : ℝ) :
    G.uThreshCurve a = 1 - a * ((1 + G.c2Bar) / (1 + G.c1Bar)) :=
  rfl

/-- Normalized utility curve for Player 2 at the interior critical effort `xHat` as a function
of the relative ability ratio `a` (for `a * c2Bar ≤ 1`). -/
noncomputable def uHatCurve (G : SequentialContest) (a : ℝ) : ℝ :=
  (1 / (4 * a)) * (1 - a * G.c2Bar) ^ 2

/-- Definitional unfolding lemma for `uHatCurve`. -/
theorem uHatCurve_def (G : SequentialContest) (a : ℝ) :
    G.uHatCurve a = (1 / (4 * a)) * (1 - a * G.c2Bar) ^ 2 :=
  rfl

/-- At `a = 0`, `uThreshCurve` evaluates to `1`. -/
@[simp]
theorem uThreshCurve_zero (G : SequentialContest) : G.uThreshCurve 0 = 1 := by
  simp [uThreshCurve_def]

/-- `uThreshCurve` is strictly decreasing on `ℝ`. -/
theorem strictAnti_uThreshCurve (G : SequentialContest) : StrictAnti G.uThreshCurve := by
  intro a b hab
  have hslope : 0 < (1 + G.c2Bar) / (1 + G.c1Bar) :=
    div_pos G.one_add_c2Bar_pos G.one_add_c1Bar_pos
  rw [uThreshCurve_def, uThreshCurve_def]
  have hmul : a * ((1 + G.c2Bar) / (1 + G.c1Bar)) < b * ((1 + G.c2Bar) / (1 + G.c1Bar)) :=
    mul_lt_mul_of_pos_right hab hslope
  linarith

/-- `uThreshCurve` vanishes at `(1 + c1Bar) / (1 + c2Bar)`. -/
theorem uThreshCurve_at_ratio (G : SequentialContest) :
    G.uThreshCurve ((1 + G.c1Bar) / (1 + G.c2Bar)) = 0 := by
  rw [uThreshCurve_def]
  field_simp [G.one_add_c1Bar_pos.ne', G.one_add_c2Bar_pos.ne']
  ring

/-- `0 < uThreshCurve a` holds if and only if `a < (1 + c1Bar) / (1 + c2Bar)`. -/
theorem uThreshCurve_pos_iff (G : SequentialContest) (a : ℝ) :
    0 < G.uThreshCurve a ↔ a < (1 + G.c1Bar) / (1 + G.c2Bar) := by
  have hslope : 0 < (1 + G.c2Bar) / (1 + G.c1Bar) :=
    div_pos G.one_add_c2Bar_pos G.one_add_c1Bar_pos
  rw [uThreshCurve_def, sub_pos, ← lt_div_iff₀ hslope, one_div_div]

/-- `0 ≤ uThreshCurve a` holds if and only if `a ≤ (1 + c1Bar) / (1 + c2Bar)`. -/
theorem uThreshCurve_nonneg_iff (G : SequentialContest) (a : ℝ) :
    0 ≤ G.uThreshCurve a ↔ a ≤ (1 + G.c1Bar) / (1 + G.c2Bar) := by
  have hslope : 0 < (1 + G.c2Bar) / (1 + G.c1Bar) :=
    div_pos G.one_add_c2Bar_pos G.one_add_c1Bar_pos
  rw [uThreshCurve_def, sub_nonneg, ← le_div_iff₀ hslope, one_div_div]

/-- `uThreshCurve a < 0` holds if and only if `(1 + c1Bar) / (1 + c2Bar) < a`. -/
theorem uThreshCurve_lt_zero_iff (G : SequentialContest) (a : ℝ) :
    G.uThreshCurve a < 0 ↔ (1 + G.c1Bar) / (1 + G.c2Bar) < a := by
  rw [← not_le, uThreshCurve_nonneg_iff, not_le]

/-- `uHatCurve a` is nonnegative whenever `0 ≤ a`. -/
theorem uHatCurve_nonneg (G : SequentialContest) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ G.uHatCurve a := by
  rw [uHatCurve_def]
  exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (by norm_num) ha)) (sq_nonneg _)

/-- `uHatCurve a` is strictly positive when `0 < a` and `a * c2Bar < 1`. -/
theorem uHatCurve_pos (G : SequentialContest) {a : ℝ} (ha : 0 < a) (hac : a * G.c2Bar < 1) :
    0 < G.uHatCurve a := by
  rw [uHatCurve_def]
  exact mul_pos (one_div_pos.mpr (mul_pos (by norm_num) ha)) (sq_pos_of_pos (sub_pos.mpr hac))

/-- For `c2Bar ≠ 0`, `uHatCurve` vanishes at `1 / c2Bar`. -/
theorem uHatCurve_at_one_div_c2Bar (G : SequentialContest) (hc2 : G.c2Bar ≠ 0) :
    G.uHatCurve (1 / G.c2Bar) = 0 := by
  rw [uHatCurve_def, one_div_mul_cancel hc2]
  norm_num

/-- Formula for `uThreshCurve (1 / c2Bar)` when `c2Bar ≠ 0`. -/
theorem uThreshCurve_at_one_div_c2Bar (G : SequentialContest) (hc2 : G.c2Bar ≠ 0) :
    G.uThreshCurve (1 / G.c2Bar) = (G.c1Bar * G.c2Bar - 1) / (G.c2Bar * (1 + G.c1Bar)) := by
  rw [uThreshCurve_def]
  field_simp [hc2, G.one_add_c1Bar_pos.ne']
  ring

/-- When `alpha ≤ 1 + c1Bar`, Player 2's threshold utility expression equals `uThreshCurve alpha`.
-/
theorem threshPayoff_eq_uThreshCurve (G : SequentialContest) (h : G.alpha ≤ 1 + G.c1Bar) :
    1 - G.f2 G.xThreshold - G.c2Bar * G.f2 G.xThreshold = G.uThreshCurve G.alpha := by
  have hle1 : G.alpha / (1 + G.c1Bar) ≤ 1 := (div_le_one G.one_add_c1Bar_pos).mpr h
  rw [G.f2_xThreshold, min_eq_left hle1, uThreshCurve_def]
  ring

/-- When `c2Bar * alpha < 1` and `alphaCrit ≤ alpha`, Player 2's interior utility expression
at `xHat` equals `uHatCurve alpha`. -/
theorem hatPayoff_eq_uHatCurve (G : SequentialContest) (h1 : G.c2Bar * G.alpha < 1)
    (h2 : G.alphaCrit ≤ G.alpha) :
    G.f1 G.xHat * (1 - G.f2 G.xHat) - G.c2Bar * G.f2 G.xHat = G.uHatCurve G.alpha := by
  rw [G.f1_xHat_of_lt h1 h2, G.f2_xHat_of_lt h1, uHatCurve_def]
  field_simp [G.alpha_pos.ne']
  ring

/-! ### Threshold Comparisons and Critical Bounds -/

/-- For `0 < c2Bar`, `(1 + c1Bar) / (1 + c2Bar) < 1 / c2Bar` holds iff `c1Bar * c2Bar < 1`. -/
theorem one_add_c1Bar_div_one_add_c2Bar_lt_one_div_iff (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) :
    (1 + G.c1Bar) / (1 + G.c2Bar) < 1 / G.c2Bar ↔ G.c1Bar * G.c2Bar < 1 := by
  rw [div_lt_div_iff₀ G.one_add_c2Bar_pos hc2]
  constructor <;> intro h <;> linarith

/-- For `0 < c2Bar`, `1 / c2Bar < (1 + c1Bar) / (1 + c2Bar)` holds iff `1 < c1Bar * c2Bar`. -/
theorem one_div_lt_one_add_c1Bar_div_one_add_c2Bar_iff (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) :
    1 / G.c2Bar < (1 + G.c1Bar) / (1 + G.c2Bar) ↔ 1 < G.c1Bar * G.c2Bar := by
  rw [div_lt_div_iff₀ hc2 G.one_add_c2Bar_pos]
  constructor <;> intro h <;> linarith

/-- For `0 < c2Bar`, `(1 + c1Bar) / (1 + c2Bar) = 1 / c2Bar` holds iff `c1Bar * c2Bar = 1`. -/
theorem one_add_c1Bar_div_one_add_c2Bar_eq_one_div_iff (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) :
    (1 + G.c1Bar) / (1 + G.c2Bar) = 1 / G.c2Bar ↔ G.c1Bar * G.c2Bar = 1 := by
  rw [div_eq_div_iff G.one_add_c2Bar_pos.ne' hc2.ne']
  constructor <;> intro h <;> linarith

/-- For `0 < c2Bar`, `(1 + c1Bar) / (1 + c2Bar) ≤ 1 / c2Bar` holds iff `c1Bar * c2Bar ≤ 1`. -/
theorem one_add_c1Bar_div_one_add_c2Bar_le_one_div_iff (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) :
    (1 + G.c1Bar) / (1 + G.c2Bar) ≤ 1 / G.c2Bar ↔ G.c1Bar * G.c2Bar ≤ 1 := by
  rw [div_le_div_iff₀ G.one_add_c2Bar_pos hc2]
  constructor <;> intro h <;> linarith

/-- For `0 < c2Bar`, `1 / c2Bar ≤ (1 + c1Bar) / (1 + c2Bar)` holds iff `1 ≤ c1Bar * c2Bar`. -/
theorem one_div_le_one_add_c1Bar_div_one_add_c2Bar_iff (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) :
    1 / G.c2Bar ≤ (1 + G.c1Bar) / (1 + G.c2Bar) ↔ 1 ≤ G.c1Bar * G.c2Bar := by
  rw [div_le_div_iff₀ hc2 G.one_add_c2Bar_pos]
  constructor <;> intro h <;> linarith

/-- Upper bound `(1 + c1Bar) / (1 + c2Bar) ≤ 1 + c1Bar`. -/
theorem one_add_c1Bar_div_one_add_c2Bar_le_one_add_c1Bar (G : SequentialContest) :
    (1 + G.c1Bar) / (1 + G.c2Bar) ≤ 1 + G.c1Bar := by
  apply div_le_self G.one_add_c1Bar_pos.le
  linarith [G.c2Bar_nonneg]

private theorem alphaCrit_denom2_pos (G : SequentialContest) :
    0 < 2 + G.c2Bar * (1 + G.c1Bar) := by
  have hprod : 0 ≤ G.c2Bar * (1 + G.c1Bar) :=
    mul_nonneg G.c2Bar_nonneg G.one_add_c1Bar_pos.le
  linarith

/-- Cleared-denominator representation of `alphaCrit`. -/
theorem alphaCrit_eq (G : SequentialContest) :
    G.alphaCrit = (1 + G.c1Bar) / (2 + G.c2Bar * (1 + G.c1Bar)) := by
  rw [alphaCrit_def]
  field_simp [G.one_add_c1Bar_pos.ne', G.alphaCrit_denom2_pos.ne']

/-- `alphaCrit` always lies strictly below `(1 + c1Bar) / (1 + c2Bar)`. -/
theorem alphaCrit_lt_one_add_c1Bar_div (G : SequentialContest) :
    G.alphaCrit < (1 + G.c1Bar) / (1 + G.c2Bar) := by
  rw [G.alphaCrit_eq]
  apply div_lt_div_of_pos_left G.one_add_c1Bar_pos G.one_add_c2Bar_pos
  have hprod : 0 ≤ G.c1Bar * G.c2Bar := mul_nonneg G.c1Bar_nonneg G.c2Bar_nonneg
  linarith

/-- The product `c2Bar * alphaCrit` is always strictly less than `1`. -/
theorem c2Bar_mul_alphaCrit_lt_one (G : SequentialContest) : G.c2Bar * G.alphaCrit < 1 := by
  rw [G.alphaCrit_eq, mul_div_assoc', div_lt_one G.alphaCrit_denom2_pos]
  linarith

/-- When `0 < c2Bar`, `alphaCrit` is strictly smaller than `1 / c2Bar`. -/
theorem alphaCrit_lt_one_div_c2Bar (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    G.alphaCrit < 1 / G.c2Bar := by
  rw [lt_div_iff₀ hc2, mul_comm]
  exact G.c2Bar_mul_alphaCrit_lt_one

/-! ### Comparison at the Critical Boundary `alphaCrit` -/

/-- Exact value of `uThreshCurve` at `alphaCrit`. -/
theorem uThreshCurve_alphaCrit_eq (G : SequentialContest) :
    G.uThreshCurve G.alphaCrit = (1 + G.c1Bar * G.c2Bar) / (2 + G.c2Bar * (1 + G.c1Bar)) := by
  have hc1 := G.c1Bar_nonneg
  have hc2 := G.c2Bar_nonneg
  rw [uThreshCurve_def, G.alphaCrit_eq]
  field_simp
  ring

/-- Exact value of `uHatCurve` at `alphaCrit`. -/
theorem uHatCurve_alphaCrit_eq (G : SequentialContest) :
    G.uHatCurve G.alphaCrit = 1 / ((1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar))) := by
  have hc1 := G.c1Bar_nonneg
  have hc2 := G.c2Bar_nonneg
  rw [uHatCurve_def, G.alphaCrit_eq]
  field_simp
  ring

/-- Closed-form difference `uThreshCurve alphaCrit - uHatCurve alphaCrit`. -/
theorem uThreshCurve_alphaCrit_sub_uHatCurve_alphaCrit (G : SequentialContest) :
    G.uThreshCurve G.alphaCrit - G.uHatCurve G.alphaCrit =
      G.c1Bar * (1 + G.c2Bar + G.c1Bar * G.c2Bar) /
        ((1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar))) := by
  rw [G.uThreshCurve_alphaCrit_eq, G.uHatCurve_alphaCrit_eq]
  field_simp [G.one_add_c1Bar_pos.ne', G.alphaCrit_denom2_pos.ne']
  ring

/-- At the boundary `alphaCrit`, `uHatCurve` never exceeds `uThreshCurve`. -/
theorem uHatCurve_alphaCrit_le_uThreshCurve_alphaCrit (G : SequentialContest) :
    G.uHatCurve G.alphaCrit ≤ G.uThreshCurve G.alphaCrit := by
  rw [← sub_nonneg, G.uThreshCurve_alphaCrit_sub_uHatCurve_alphaCrit]
  have hfac : 0 ≤ 1 + G.c2Bar + G.c1Bar * G.c2Bar := by
    have hp : 0 ≤ G.c1Bar * G.c2Bar := mul_nonneg G.c1Bar_nonneg G.c2Bar_nonneg
    linarith [G.c2Bar_nonneg]
  exact div_nonneg (mul_nonneg G.c1Bar_nonneg hfac)
    (mul_pos G.one_add_c1Bar_pos G.alphaCrit_denom2_pos).le

/-- At `alphaCrit`, `uHatCurve alphaCrit < uThreshCurve alphaCrit` holds iff `0 < c1Bar`. -/
theorem uHatCurve_alphaCrit_lt_uThreshCurve_alphaCrit_iff (G : SequentialContest) :
    G.uHatCurve G.alphaCrit < G.uThreshCurve G.alphaCrit ↔ 0 < G.c1Bar := by
  rw [← sub_pos, G.uThreshCurve_alphaCrit_sub_uHatCurve_alphaCrit]
  have hden : 0 < (1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar)) :=
    mul_pos G.one_add_c1Bar_pos G.alphaCrit_denom2_pos
  have hfac : 0 < 1 + G.c2Bar + G.c1Bar * G.c2Bar := by
    have hp : 0 ≤ G.c1Bar * G.c2Bar := mul_nonneg G.c1Bar_nonneg G.c2Bar_nonneg
    linarith [G.c2Bar_nonneg]
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_right hfac]

/-- At `alphaCrit`, `uHatCurve alphaCrit = uThreshCurve alphaCrit` holds iff `c1Bar = 0`. -/
theorem uHatCurve_alphaCrit_eq_uThreshCurve_alphaCrit_iff (G : SequentialContest) :
    G.uHatCurve G.alphaCrit = G.uThreshCurve G.alphaCrit ↔ G.c1Bar = 0 := by
  rw [eq_comm, ← sub_eq_zero, G.uThreshCurve_alphaCrit_sub_uHatCurve_alphaCrit]
  have hden : (1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar)) ≠ 0 :=
    (mul_pos G.one_add_c1Bar_pos G.alphaCrit_denom2_pos).ne'
  have hfac : 1 + G.c2Bar + G.c1Bar * G.c2Bar ≠ 0 := by
    have hp : 0 ≤ G.c1Bar * G.c2Bar := mul_nonneg G.c1Bar_nonneg G.c2Bar_nonneg
    linarith [G.c2Bar_nonneg]
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, or_iff_left hfac]

/-! ### Quadratic Factorization, Root Ordering, and Sign Analysis -/

private noncomputable def quadA (G : SequentialContest) : ℝ :=
  4 * ((1 + G.c2Bar) / (1 + G.c1Bar)) + G.c2Bar ^ 2

private noncomputable def discRad (G : SequentialContest) : ℝ :=
  G.c1Bar * (1 + G.c2Bar) / (1 + G.c1Bar)

private noncomputable def alphaMinus (G : SequentialContest) : ℝ :=
  (2 + G.c2Bar - 2 * Real.sqrt G.discRad) / G.quadA

private theorem quadA_pos (G : SequentialContest) : 0 < G.quadA := by
  have hfrac : 0 < (1 + G.c2Bar) / (1 + G.c1Bar) :=
    div_pos G.one_add_c2Bar_pos G.one_add_c1Bar_pos
  have hsq : 0 ≤ G.c2Bar ^ 2 := sq_nonneg G.c2Bar
  rw [quadA]
  linarith

private theorem discRad_nonneg (G : SequentialContest) : 0 ≤ G.discRad :=
  div_nonneg (mul_nonneg G.c1Bar_nonneg G.one_add_c2Bar_pos.le) G.one_add_c1Bar_pos.le

private theorem alphaStar_eq_div (G : SequentialContest) :
    G.alphaStar = (2 + G.c2Bar + 2 * Real.sqrt G.discRad) / G.quadA := by
  rw [alphaStar_def, quadA, discRad]

private theorem two_add_c2Bar_sq_sub_four_discRad (G : SequentialContest) :
    (2 + G.c2Bar) ^ 2 - 4 * G.discRad = G.quadA := by
  rw [quadA, discRad]
  field_simp [G.one_add_c1Bar_pos.ne']
  ring

private theorem alphaMinus_add_alphaStar (G : SequentialContest) :
    G.alphaMinus + G.alphaStar = 2 * (2 + G.c2Bar) / G.quadA := by
  rw [alphaMinus, G.alphaStar_eq_div]
  field_simp [G.quadA_pos.ne']
  ring

private theorem alphaMinus_mul_alphaStar (G : SequentialContest) :
    G.alphaMinus * G.alphaStar = 1 / G.quadA := by
  rw [alphaMinus, G.alphaStar_eq_div]
  have hsq : (Real.sqrt G.discRad) ^ 2 = G.discRad := Real.sq_sqrt G.discRad_nonneg
  have hnum :
      (2 + G.c2Bar - 2 * Real.sqrt G.discRad) * (2 + G.c2Bar + 2 * Real.sqrt G.discRad) =
        G.quadA := by
    calc
      (2 + G.c2Bar - 2 * Real.sqrt G.discRad) * (2 + G.c2Bar + 2 * Real.sqrt G.discRad)
        = (2 + G.c2Bar) ^ 2 - 4 * (Real.sqrt G.discRad) ^ 2 := by ring
      _ = (2 + G.c2Bar) ^ 2 - 4 * G.discRad := by rw [hsq]
      _ = G.quadA := G.two_add_c2Bar_sq_sub_four_discRad
  calc
    (2 + G.c2Bar - 2 * Real.sqrt G.discRad) / G.quadA *
        ((2 + G.c2Bar + 2 * Real.sqrt G.discRad) / G.quadA)
      = ((2 + G.c2Bar - 2 * Real.sqrt G.discRad) * (2 + G.c2Bar + 2 * Real.sqrt G.discRad)) /
          (G.quadA * G.quadA) := by ring
    _ = G.quadA / (G.quadA * G.quadA) := by rw [hnum]
    _ = 1 / G.quadA := by field_simp [G.quadA_pos.ne']

private theorem alphaMinus_le_alphaStar (G : SequentialContest) :
    G.alphaMinus ≤ G.alphaStar := by
  rw [alphaMinus, G.alphaStar_eq_div]
  apply div_le_div_of_nonneg_right _ G.quadA_pos.le
  linarith [Real.sqrt_nonneg G.discRad]

private theorem four_mul_sub_eq_quad (G : SequentialContest) {a : ℝ} (ha : a ≠ 0) :
    4 * a * (G.uHatCurve a - G.uThreshCurve a) =
      G.quadA * (a - G.alphaMinus) * (a - G.alphaStar) := by
  have hquad :
      G.quadA * (a - G.alphaMinus) * (a - G.alphaStar) =
        G.quadA * a ^ 2 - G.quadA * (G.alphaMinus + G.alphaStar) * a +
          G.quadA * (G.alphaMinus * G.alphaStar) := by
    ring
  rw [hquad, G.alphaMinus_add_alphaStar, G.alphaMinus_mul_alphaStar]
  have hsum : G.quadA * (2 * (2 + G.c2Bar) / G.quadA) = 2 * (2 + G.c2Bar) :=
    mul_div_cancel₀ _ G.quadA_pos.ne'
  have hprod : G.quadA * (1 / G.quadA) = 1 := by
    field_simp [G.quadA_pos.ne']
  rw [hsum, hprod, uHatCurve_def, uThreshCurve_def, quadA]
  field_simp [ha, G.one_add_c1Bar_pos.ne']
  ring

private theorem alphaCrit_product_nonpos (G : SequentialContest) :
    (G.alphaCrit - G.alphaMinus) * (G.alphaCrit - G.alphaStar) ≤ 0 := by
  have h1 : 4 * G.alphaCrit * (G.uHatCurve G.alphaCrit - G.uThreshCurve G.alphaCrit) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith [G.alphaCrit_pos])
    linarith [G.uHatCurve_alphaCrit_le_uThreshCurve_alphaCrit]
  rw [G.four_mul_sub_eq_quad G.alphaCrit_pos.ne', mul_assoc] at h1
  exact nonpos_of_mul_nonpos_right h1 G.quadA_pos

private theorem alphaCrit_product_neg_of_pos (G : SequentialContest) (hc1 : 0 < G.c1Bar) :
    (G.alphaCrit - G.alphaMinus) * (G.alphaCrit - G.alphaStar) < 0 := by
  have hlt : G.uHatCurve G.alphaCrit < G.uThreshCurve G.alphaCrit :=
    G.uHatCurve_alphaCrit_lt_uThreshCurve_alphaCrit_iff.mpr hc1
  have h1 : 4 * G.alphaCrit * (G.uHatCurve G.alphaCrit - G.uThreshCurve G.alphaCrit) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [G.alphaCrit_pos]) (sub_neg.mpr hlt)
  rw [G.four_mul_sub_eq_quad G.alphaCrit_pos.ne', mul_assoc] at h1
  exact neg_of_mul_neg_right h1 G.quadA_pos.le

private theorem alphaMinus_le_alphaCrit (G : SequentialContest) :
    G.alphaMinus ≤ G.alphaCrit := by
  by_contra hlt
  have hneg1 : G.alphaCrit - G.alphaMinus < 0 := sub_neg.mpr (lt_of_not_ge hlt)
  have hneg2 : G.alphaCrit - G.alphaStar < 0 :=
    sub_neg.mpr (lt_of_lt_of_le (lt_of_not_ge hlt) G.alphaMinus_le_alphaStar)
  have hpos : 0 < (G.alphaCrit - G.alphaMinus) * (G.alphaCrit - G.alphaStar) :=
    mul_pos_of_neg_of_neg hneg1 hneg2
  linarith [G.alphaCrit_product_nonpos]

/-- At `alphaStar`, `uThreshCurve` and `uHatCurve` intersect. -/
theorem uThreshCurve_alphaStar_eq_uHatCurve_alphaStar (G : SequentialContest) :
    G.uThreshCurve G.alphaStar = G.uHatCurve G.alphaStar := by
  have hq : 4 * G.alphaStar * (G.uHatCurve G.alphaStar - G.uThreshCurve G.alphaStar) = 0 := by
    rw [G.four_mul_sub_eq_quad G.alphaStar_pos.ne', sub_self, mul_zero]
  have h4a : (4 * G.alphaStar) ≠ 0 := (mul_pos (by norm_num) G.alphaStar_pos).ne'
  have hsub : G.uHatCurve G.alphaStar - G.uThreshCurve G.alphaStar = 0 :=
    (mul_eq_zero.mp hq).resolve_left h4a
  linarith

/-- Lower bound `alphaCrit ≤ alphaStar`. -/
theorem alphaCrit_le_alphaStar (G : SequentialContest) : G.alphaCrit ≤ G.alphaStar := by
  by_contra hlt
  have hgt : G.alphaStar < G.alphaCrit := lt_of_not_ge hlt
  have hpos1 : 0 < G.alphaCrit - G.alphaMinus :=
    sub_pos.mpr (lt_of_le_of_lt G.alphaMinus_le_alphaStar hgt)
  have hpos2 : 0 < G.alphaCrit - G.alphaStar := sub_pos.mpr hgt
  have hpos : 0 < (G.alphaCrit - G.alphaMinus) * (G.alphaCrit - G.alphaStar) :=
    mul_pos hpos1 hpos2
  linarith [G.alphaCrit_product_nonpos]

/-- `alphaCrit < alphaStar` holds if and only if `0 < c1Bar`. -/
theorem alphaCrit_lt_alphaStar_iff (G : SequentialContest) :
    G.alphaCrit < G.alphaStar ↔ 0 < G.c1Bar := by
  constructor
  · intro hlt
    by_contra hc1
    have hc1_eq : G.c1Bar = 0 := le_antisymm (le_of_not_gt hc1) G.c1Bar_nonneg
    have hprod : (G.alphaCrit - G.alphaStar) ^ 2 ≤ 0 := by
      have hsq0 : G.discRad = 0 := by simp [discRad, hc1_eq]
      have hm : G.alphaMinus = G.alphaStar := by
        rw [alphaMinus, G.alphaStar_eq_div, hsq0]
        simp
      have hp := G.alphaCrit_product_nonpos
      rw [hm] at hp
      simpa [sq] using hp
    have hsq0 : G.alphaCrit - G.alphaStar = 0 := by
      nlinarith [sq_nonneg (G.alphaCrit - G.alphaStar)]
    linarith
  · intro hc1
    by_contra hle
    have hge : G.alphaStar ≤ G.alphaCrit := le_of_not_gt hle
    have hnonneg : 0 ≤ (G.alphaCrit - G.alphaMinus) * (G.alphaCrit - G.alphaStar) :=
      mul_nonneg (sub_nonneg.mpr G.alphaMinus_le_alphaCrit) (sub_nonneg.mpr hge)
    linarith [G.alphaCrit_product_neg_of_pos hc1]

/-- When `c1Bar = 0`, `alphaStar` coincides with `alphaCrit`. -/
theorem alphaStar_eq_alphaCrit_of_c1Bar_eq_zero (G : SequentialContest) (h : G.c1Bar = 0) :
    G.alphaStar = G.alphaCrit := by
  apply le_antisymm _ G.alphaCrit_le_alphaStar
  by_contra hlt
  exact (lt_irrefl (0 : ℝ)) (h ▸ G.alphaCrit_lt_alphaStar_iff.mp (lt_of_not_ge hlt))

/-- For `alphaCrit ≤ a < alphaStar`, `uHatCurve a < uThreshCurve a`. -/
theorem uHatCurve_lt_uThreshCurve_of_lt (G : SequentialContest) {a : ℝ} (ha0 : G.alphaCrit ≤ a)
    (ha1 : a < G.alphaStar) : G.uHatCurve a < G.uThreshCurve a := by
  rcases ha0.eq_or_lt with rfl | hgt
  · exact G.uHatCurve_alphaCrit_lt_uThreshCurve_alphaCrit_iff.mpr
      (G.alphaCrit_lt_alphaStar_iff.mp ha1)
  · have ha_pos : 0 < a := lt_trans G.alphaCrit_pos hgt
    have ha_minus : G.alphaMinus < a := lt_of_le_of_lt G.alphaMinus_le_alphaCrit hgt
    have hneg : G.quadA * (a - G.alphaMinus) * (a - G.alphaStar) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos G.quadA_pos (sub_pos.mpr ha_minus)) (sub_neg.mpr ha1)
    rw [← G.four_mul_sub_eq_quad ha_pos.ne'] at hneg
    have hsub : G.uHatCurve a - G.uThreshCurve a < 0 := by
      have h4a : 0 < 4 * a := by linarith
      exact neg_of_mul_neg_right hneg h4a.le
    linarith

/-- For `alphaStar < a`, `uThreshCurve a < uHatCurve a`. -/
theorem uThreshCurve_lt_uHatCurve_of_lt (G : SequentialContest) {a : ℝ} (ha : G.alphaStar < a) :
    G.uThreshCurve a < G.uHatCurve a := by
  have hgt : G.alphaCrit < a := lt_of_le_of_lt G.alphaCrit_le_alphaStar ha
  have ha_pos : 0 < a := lt_trans G.alphaCrit_pos hgt
  have ha_minus : G.alphaMinus < a := lt_of_le_of_lt G.alphaMinus_le_alphaCrit hgt
  have hpos : 0 < G.quadA * (a - G.alphaMinus) * (a - G.alphaStar) :=
    mul_pos (mul_pos G.quadA_pos (sub_pos.mpr ha_minus)) (sub_pos.mpr ha)
  rw [← G.four_mul_sub_eq_quad ha_pos.ne'] at hpos
  have hsub : 0 < G.uHatCurve a - G.uThreshCurve a := by
    have h4a : 0 < 4 * a := by linarith
    exact pos_of_mul_pos_right hpos h4a.le
  linarith

/-- On `[alphaCrit, ∞)`, `uThreshCurve a = uHatCurve a` holds if and only if `a = alphaStar`. -/
theorem uThreshCurve_eq_uHatCurve_iff_of_ge (G : SequentialContest) {a : ℝ}
    (ha : G.alphaCrit ≤ a) :
    G.uThreshCurve a = G.uHatCurve a ↔ a = G.alphaStar := by
  constructor
  · intro heq
    rcases lt_trichotomy a G.alphaStar with hlt | rfl | hgt
    · exact absurd heq (G.uHatCurve_lt_uThreshCurve_of_lt ha hlt).ne'
    · rfl
    · exact absurd heq (G.uThreshCurve_lt_uHatCurve_of_lt hgt).ne
  · rintro rfl
    exact G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar

/-- On `(alphaCrit, ∞)`, `uThreshCurve a = uHatCurve a` holds if and only if `a = alphaStar`. -/
theorem uThreshCurve_eq_uHatCurve_iff_of_gt (G : SequentialContest) {a : ℝ}
    (ha : G.alphaCrit < a) :
    G.uThreshCurve a = G.uHatCurve a ↔ a = G.alphaStar :=
  G.uThreshCurve_eq_uHatCurve_iff_of_ge ha.le

/-- On `[alphaCrit, ∞)`, `uHatCurve a ≤ uThreshCurve a` holds if and only if `a ≤ alphaStar`. -/
theorem uHatCurve_le_uThreshCurve_iff_of_ge (G : SequentialContest) {a : ℝ}
    (ha : G.alphaCrit ≤ a) :
    G.uHatCurve a ≤ G.uThreshCurve a ↔ a ≤ G.alphaStar := by
  constructor
  · intro hle
    by_contra hgt
    exact absurd hle (not_le.mpr (G.uThreshCurve_lt_uHatCurve_of_lt (lt_of_not_ge hgt)))
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar.symm.le
    · exact (G.uHatCurve_lt_uThreshCurve_of_lt ha hlt).le

/-- On `[alphaCrit, ∞)`, `uThreshCurve a ≤ uHatCurve a` holds if and only if `alphaStar ≤ a`. -/
theorem uThreshCurve_le_uHatCurve_iff_of_ge (G : SequentialContest) {a : ℝ}
    (ha : G.alphaCrit ≤ a) :
    G.uThreshCurve a ≤ G.uHatCurve a ↔ G.alphaStar ≤ a := by
  constructor
  · intro hle
    by_contra hlt
    exact absurd hle (not_le.mpr (G.uHatCurve_lt_uThreshCurve_of_lt ha (lt_of_not_ge hlt)))
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar.le
    · exact (G.uThreshCurve_lt_uHatCurve_of_lt hlt).le

/-- On `[alphaCrit, ∞)`, `uHatCurve a < uThreshCurve a` holds if and only if `a < alphaStar`. -/
theorem uHatCurve_lt_uThreshCurve_iff_of_ge (G : SequentialContest) {a : ℝ}
    (ha : G.alphaCrit ≤ a) :
    G.uHatCurve a < G.uThreshCurve a ↔ a < G.alphaStar := by
  rw [← not_le, G.uThreshCurve_le_uHatCurve_iff_of_ge ha, not_le]

/-- On `[alphaCrit, ∞)`, `uThreshCurve a < uHatCurve a` holds if and only if `alphaStar < a`. -/
theorem uThreshCurve_lt_uHatCurve_iff_of_ge (G : SequentialContest) {a : ℝ}
    (ha : G.alphaCrit ≤ a) :
    G.uThreshCurve a < G.uHatCurve a ↔ G.alphaStar < a := by
  rw [← not_le, G.uHatCurve_le_uThreshCurve_iff_of_ge ha, not_le]

/-! ### Ordering of `alphaStar` Against Threshold Boundaries -/

/-- `alphaStar` never exceeds `(1 + c1Bar) / (1 + c2Bar)`. -/
theorem alphaStar_le_one_add_c1Bar_div (G : SequentialContest) :
    G.alphaStar ≤ (1 + G.c1Bar) / (1 + G.c2Bar) := by
  rw [← G.uThreshCurve_le_uHatCurve_iff_of_ge G.alphaCrit_lt_one_add_c1Bar_div.le,
    G.uThreshCurve_at_ratio]
  exact G.uHatCurve_nonneg (div_pos G.one_add_c1Bar_pos G.one_add_c2Bar_pos).le

/-- `alphaStar < (1 + c1Bar) / (1 + c2Bar)` holds if and only if `c1Bar * c2Bar ≠ 1`. -/
theorem alphaStar_lt_one_add_c1Bar_div_iff (G : SequentialContest) :
    G.alphaStar < (1 + G.c1Bar) / (1 + G.c2Bar) ↔ G.c1Bar * G.c2Bar ≠ 1 := by
  have hm_gt : G.alphaCrit < (1 + G.c1Bar) / (1 + G.c2Bar) := G.alphaCrit_lt_one_add_c1Bar_div
  have hm_pos : 0 < (1 + G.c1Bar) / (1 + G.c2Bar) :=
    div_pos G.one_add_c1Bar_pos G.one_add_c2Bar_pos
  have h1 :
      1 - ((1 + G.c1Bar) / (1 + G.c2Bar)) * G.c2Bar =
        (1 - G.c1Bar * G.c2Bar) / (1 + G.c2Bar) := by
    field_simp [G.one_add_c2Bar_pos.ne']
    ring
  constructor
  · intro hlt heq
    have hhat0 : G.uHatCurve ((1 + G.c1Bar) / (1 + G.c2Bar)) = 0 := by
      rw [uHatCurve_def, h1, heq]
      norm_num
    have hlt_u :
        G.uThreshCurve ((1 + G.c1Bar) / (1 + G.c2Bar)) <
          G.uHatCurve ((1 + G.c1Bar) / (1 + G.c2Bar)) :=
      G.uThreshCurve_lt_uHatCurve_of_lt hlt
    rw [G.uThreshCurve_at_ratio, hhat0] at hlt_u
    exact (lt_irrefl (0 : ℝ)) hlt_u
  · intro hne
    have hnz : 1 - ((1 + G.c1Bar) / (1 + G.c2Bar)) * G.c2Bar ≠ 0 := by
      rw [h1, div_ne_zero_iff]
      exact ⟨sub_ne_zero.mpr (Ne.symm hne), G.one_add_c2Bar_pos.ne'⟩
    have hhat_pos : 0 < G.uHatCurve ((1 + G.c1Bar) / (1 + G.c2Bar)) := by
      rw [uHatCurve_def]
      exact mul_pos (one_div_pos.mpr (mul_pos (by norm_num) hm_pos)) (sq_pos_of_ne_zero hnz)
    rw [← G.uThreshCurve_at_ratio] at hhat_pos
    by_contra hle
    have heq : G.alphaStar = (1 + G.c1Bar) / (1 + G.c2Bar) :=
      le_antisymm G.alphaStar_le_one_add_c1Bar_div (le_of_not_gt hle)
    rw [← heq, G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar] at hhat_pos
    exact (lt_irrefl _) hhat_pos

/-- When `c1Bar * c2Bar < 1`, `alphaStar < (1 + c1Bar) / (1 + c2Bar)` strictly. -/
theorem alphaStar_lt_one_add_c1Bar_div (G : SequentialContest) (h : G.c1Bar * G.c2Bar < 1) :
    G.alphaStar < (1 + G.c1Bar) / (1 + G.c2Bar) :=
  G.alphaStar_lt_one_add_c1Bar_div_iff.mpr h.ne

/-- `alphaStar = (1 + c1Bar) / (1 + c2Bar)` holds if and only if `c1Bar * c2Bar = 1`. -/
theorem alphaStar_eq_one_add_c1Bar_div_iff (G : SequentialContest) :
    G.alphaStar = (1 + G.c1Bar) / (1 + G.c2Bar) ↔ G.c1Bar * G.c2Bar = 1 := by
  constructor
  · intro heq
    by_contra hne
    exact absurd heq (G.alphaStar_lt_one_add_c1Bar_div_iff.mpr hne).ne
  · intro heq
    by_contra hne
    have hlt := lt_of_le_of_ne G.alphaStar_le_one_add_c1Bar_div hne
    exact absurd heq (G.alphaStar_lt_one_add_c1Bar_div_iff.mp hlt)

/-- `alphaStar` is always strictly less than `1 + c1Bar`. -/
theorem alphaStar_lt_one_add_c1Bar (G : SequentialContest) : G.alphaStar < 1 + G.c1Bar := by
  by_cases hc2 : G.c2Bar = 0
  · have hne : G.c1Bar * G.c2Bar ≠ 1 := by simp [hc2]
    exact lt_of_lt_of_le (G.alphaStar_lt_one_add_c1Bar_div_iff.mpr hne)
      G.one_add_c1Bar_div_one_add_c2Bar_le_one_add_c1Bar
  · have hc2_pos : 0 < G.c2Bar := lt_of_le_of_ne G.c2Bar_nonneg (Ne.symm hc2)
    have hlt : (1 + G.c1Bar) / (1 + G.c2Bar) < 1 + G.c1Bar := by
      rw [div_lt_iff₀ G.one_add_c2Bar_pos]
      nlinarith [G.one_add_c1Bar_pos]
    exact lt_of_le_of_lt G.alphaStar_le_one_add_c1Bar_div hlt

/-- For `0 < c2Bar`, `alphaStar < 1 / c2Bar` holds if and only if `c1Bar * c2Bar < 1`. -/
theorem alphaStar_lt_one_div_c2Bar_iff (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    G.alphaStar < 1 / G.c2Bar ↔ G.c1Bar * G.c2Bar < 1 := by
  have hgt : G.alphaCrit < 1 / G.c2Bar := G.alphaCrit_lt_one_div_c2Bar hc2
  have hden : 0 < G.c2Bar * (1 + G.c1Bar) := mul_pos hc2 G.one_add_c1Bar_pos
  constructor
  · intro hlt
    have hu : G.uThreshCurve (1 / G.c2Bar) < G.uHatCurve (1 / G.c2Bar) :=
      G.uThreshCurve_lt_uHatCurve_of_lt hlt
    rw [G.uThreshCurve_at_one_div_c2Bar hc2.ne', G.uHatCurve_at_one_div_c2Bar hc2.ne',
      div_neg_iff] at hu
    rcases hu with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith
  · intro hlt
    have hu : G.uThreshCurve (1 / G.c2Bar) < G.uHatCurve (1 / G.c2Bar) := by
      rw [G.uThreshCurve_at_one_div_c2Bar hc2.ne', G.uHatCurve_at_one_div_c2Bar hc2.ne']
      exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) hden
    by_contra hle
    have hle' : G.uHatCurve (1 / G.c2Bar) ≤ G.uThreshCurve (1 / G.c2Bar) :=
      (G.uHatCurve_le_uThreshCurve_iff_of_ge hgt.le).mpr (le_of_not_gt hle)
    linarith

/-- For `0 < c2Bar`, `alphaStar = 1 / c2Bar` holds if and only if `c1Bar * c2Bar = 1`. -/
theorem alphaStar_eq_one_div_c2Bar_iff (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    G.alphaStar = 1 / G.c2Bar ↔ G.c1Bar * G.c2Bar = 1 := by
  have hgt : G.alphaCrit < 1 / G.c2Bar := G.alphaCrit_lt_one_div_c2Bar hc2
  have hden : G.c2Bar * (1 + G.c1Bar) ≠ 0 := (mul_pos hc2 G.one_add_c1Bar_pos).ne'
  rw [eq_comm, ← G.uThreshCurve_eq_uHatCurve_iff_of_gt hgt, G.uThreshCurve_at_one_div_c2Bar hc2.ne',
    G.uHatCurve_at_one_div_c2Bar hc2.ne', div_eq_zero_iff, or_iff_left hden, sub_eq_zero]

/-- For `0 < c2Bar`, `1 / c2Bar < alphaStar` holds if and only if `1 < c1Bar * c2Bar`. -/
theorem one_div_c2Bar_lt_alphaStar_iff (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    1 / G.c2Bar < G.alphaStar ↔ 1 < G.c1Bar * G.c2Bar := by
  have hgt : G.alphaCrit < 1 / G.c2Bar := G.alphaCrit_lt_one_div_c2Bar hc2
  have hden : 0 < G.c2Bar * (1 + G.c1Bar) := mul_pos hc2 G.one_add_c1Bar_pos
  constructor
  · intro hlt
    have hu : G.uHatCurve (1 / G.c2Bar) < G.uThreshCurve (1 / G.c2Bar) :=
      G.uHatCurve_lt_uThreshCurve_of_lt hgt.le hlt
    rw [G.uThreshCurve_at_one_div_c2Bar hc2.ne', G.uHatCurve_at_one_div_c2Bar hc2.ne',
      div_pos_iff] at hu
    rcases hu with ⟨hnum, _⟩ | ⟨_, hneg⟩
    · linarith
    · linarith
  · intro hlt
    have hu : G.uHatCurve (1 / G.c2Bar) < G.uThreshCurve (1 / G.c2Bar) := by
      rw [G.uThreshCurve_at_one_div_c2Bar hc2.ne', G.uHatCurve_at_one_div_c2Bar hc2.ne']
      exact div_pos (sub_pos.mpr hlt) hden
    by_contra hle
    have hle' : G.uThreshCurve (1 / G.c2Bar) ≤ G.uHatCurve (1 / G.c2Bar) :=
      (G.uThreshCurve_le_uHatCurve_iff_of_ge hgt.le).mpr (le_of_not_gt hle)
    linarith

/-- For `0 < c2Bar`, `alphaStar ≤ 1 / c2Bar` holds if and only if `c1Bar * c2Bar ≤ 1`. -/
theorem alphaStar_le_one_div_c2Bar_iff (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    G.alphaStar ≤ 1 / G.c2Bar ↔ G.c1Bar * G.c2Bar ≤ 1 := by
  rw [← not_lt, G.one_div_c2Bar_lt_alphaStar_iff hc2, not_lt]

/-- For `0 < c2Bar`, `1 / c2Bar ≤ alphaStar` holds if and only if `1 ≤ c1Bar * c2Bar`. -/
theorem one_div_c2Bar_le_alphaStar_iff (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    1 / G.c2Bar ≤ G.alphaStar ↔ 1 ≤ G.c1Bar * G.c2Bar := by
  rw [← not_lt, G.alphaStar_lt_one_div_c2Bar_iff hc2, not_lt]

/-- For `0 < c2Bar`, `alphaStar = 1 / c2Bar` iff `(1 + c1Bar) / (1 + c2Bar) = 1 / c2Bar`. -/
theorem alphaStar_eq_one_div_c2Bar_iff_ratio (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    G.alphaStar = 1 / G.c2Bar ↔ (1 + G.c1Bar) / (1 + G.c2Bar) = 1 / G.c2Bar :=
  (G.alphaStar_eq_one_div_c2Bar_iff hc2).trans
    (G.one_add_c1Bar_div_one_add_c2Bar_eq_one_div_iff hc2).symm

/-- `c2Bar * alphaStar < 1` holds if and only if `c1Bar * c2Bar < 1` (valid even for
`c2Bar = 0`). -/
theorem c2Bar_mul_alphaStar_lt_one_iff (G : SequentialContest) :
    G.c2Bar * G.alphaStar < 1 ↔ G.c1Bar * G.c2Bar < 1 := by
  by_cases hc2 : G.c2Bar = 0
  · simp [hc2]
  · have hc2_pos : 0 < G.c2Bar := lt_of_le_of_ne G.c2Bar_nonneg (Ne.symm hc2)
    rw [mul_comm, ← lt_div_iff₀ hc2_pos]
    exact G.alphaStar_lt_one_div_c2Bar_iff hc2_pos

/-- `c2Bar * alphaStar ≤ 1` holds if and only if `c1Bar * c2Bar ≤ 1`. -/
theorem c2Bar_mul_alphaStar_le_one_iff (G : SequentialContest) :
    G.c2Bar * G.alphaStar ≤ 1 ↔ G.c1Bar * G.c2Bar ≤ 1 := by
  by_cases hc2 : G.c2Bar = 0
  · simp [hc2]
  · have hc2_pos : 0 < G.c2Bar := lt_of_le_of_ne G.c2Bar_nonneg (Ne.symm hc2)
    rw [mul_comm, ← le_div_iff₀ hc2_pos]
    exact G.alphaStar_le_one_div_c2Bar_iff hc2_pos

/-- `1 < c2Bar * alphaStar` holds if and only if `1 < c1Bar * c2Bar`. -/
theorem one_lt_c2Bar_mul_alphaStar_iff (G : SequentialContest) :
    1 < G.c2Bar * G.alphaStar ↔ 1 < G.c1Bar * G.c2Bar := by
  rw [← not_le, G.c2Bar_mul_alphaStar_le_one_iff, not_le]

/-- `1 ≤ c2Bar * alphaStar` holds if and only if `1 ≤ c1Bar * c2Bar`. -/
theorem one_le_c2Bar_mul_alphaStar_iff (G : SequentialContest) :
    1 ≤ G.c2Bar * G.alphaStar ↔ 1 ≤ G.c1Bar * G.c2Bar := by
  rw [← not_lt, G.c2Bar_mul_alphaStar_lt_one_iff, not_lt]

/-- `c2Bar * alphaStar = 1` holds if and only if `c1Bar * c2Bar = 1`. -/
theorem c2Bar_mul_alphaStar_eq_one_iff (G : SequentialContest) :
    G.c2Bar * G.alphaStar = 1 ↔ G.c1Bar * G.c2Bar = 1 := by
  by_cases hc2 : G.c2Bar = 0
  · simp [hc2]
  · have hc2_pos : 0 < G.c2Bar := lt_of_le_of_ne G.c2Bar_nonneg (Ne.symm hc2)
    rw [mul_comm, ← eq_div_iff hc2_pos.ne']
    exact G.alphaStar_eq_one_div_c2Bar_iff hc2_pos

/-- For `0 < c2Bar`, `alphaStar ≤ 1 / c2Bar` iff `(1 + c1Bar) / (1 + c2Bar) ≤ 1 / c2Bar`. -/
theorem alphaStar_le_one_div_c2Bar_iff_ratio (G : SequentialContest) (hc2 : 0 < G.c2Bar) :
    G.alphaStar ≤ 1 / G.c2Bar ↔ (1 + G.c1Bar) / (1 + G.c2Bar) ≤ 1 / G.c2Bar :=
  (G.alphaStar_le_one_div_c2Bar_iff hc2).trans
    (G.one_add_c1Bar_div_one_add_c2Bar_le_one_div_iff hc2).symm

/-- For `0 < c2Bar` and `a ∈ (alphaCrit, 1 / c2Bar]`, `uThreshCurve a = uHatCurve a` holds
if and only if `(1 + c1Bar) / (1 + c2Bar) ≤ 1 / c2Bar` and `a = alphaStar`. -/
theorem uThreshCurve_eq_uHatCurve_Ioc_iff (G : SequentialContest) (hc2 : 0 < G.c2Bar)
    {a : ℝ} (ha1 : G.alphaCrit < a) (ha2 : a ≤ 1 / G.c2Bar) :
    G.uThreshCurve a = G.uHatCurve a ↔
      (1 + G.c1Bar) / (1 + G.c2Bar) ≤ 1 / G.c2Bar ∧ a = G.alphaStar := by
  constructor
  · intro heq
    have hstar : a = G.alphaStar := (G.uThreshCurve_eq_uHatCurve_iff_of_gt ha1).mp heq
    have hle1 : G.alphaStar ≤ 1 / G.c2Bar := hstar ▸ ha2
    exact ⟨(G.alphaStar_le_one_div_c2Bar_iff_ratio hc2).mp hle1, hstar⟩
  · rintro ⟨_, rfl⟩
    exact G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar

/-- When `1 / c2Bar < (1 + c1Bar) / (1 + c2Bar)` (with `0 < c2Bar`), `uThreshCurve` and
`uHatCurve` never coincide on `(alphaCrit, 1 / c2Bar]`. -/
theorem root_calculation_of_gt (G : SequentialContest) (hc2 : 0 < G.c2Bar)
    (hlt : 1 / G.c2Bar < (1 + G.c1Bar) / (1 + G.c2Bar)) {a : ℝ} (ha1 : G.alphaCrit < a)
    (ha2 : a ≤ 1 / G.c2Bar) :
    G.uThreshCurve a ≠ G.uHatCurve a := by
  have hc1c2 : 1 < G.c1Bar * G.c2Bar :=
    (G.one_div_lt_one_add_c1Bar_div_one_add_c2Bar_iff hc2).mp hlt
  have hstar : 1 / G.c2Bar < G.alphaStar := (G.one_div_c2Bar_lt_alphaStar_iff hc2).mpr hc1c2
  exact (G.uHatCurve_lt_uThreshCurve_of_lt ha1.le (lt_of_le_of_lt ha2 hstar)).ne'

end SequentialContest

end Papers.arxiv_2609_19706
