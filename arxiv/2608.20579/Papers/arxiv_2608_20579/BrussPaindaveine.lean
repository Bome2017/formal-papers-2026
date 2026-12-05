module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Estimating Many Constants With a Coin", arXiv:2608.20579, https://arxiv.org/abs/2608.20579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_20579.FirstPassage

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Bruss–Paindaveine First-Passage Win-Rate Series, Integral Formula, and Recurrence

This module formalizes under standard Lean axioms the generalized first-passage coin-tossing
expectation studied by F. Thomas Bruss and Davy Paindaveine and analyzed via creative telescoping
by Shalosh B. Ekhad and Doron Zeilberger.

In this experiment, an independent coin with Heads probability `p ∈ [0, 1]` is tossed repeatedly
until the cumulative number of Heads exceeds the cumulative number of Tails by `d + 1`
(`firstPassageTime d`), at which moment one records the empirical win rate
`stoppedWinRate d = #H / (#H + #T)`.

We establish four interconnected results:

1. **Expectation series and comparison with the literal displayed sum**: we define both the
   true expected win-rate power series `brussPaindaveineSeries d p` (with fiber win-rate factor
   `(k + d + 1) / (2 * k + d + 1)`) and the literal displayed series
   `brussPaindaveineLiteralSeries d p` (with factor `(k + 1) / (2 * k + d + 1)`), prove
   convergence across `p ∈ [0, 1]`, identify `brussPaindaveineSeries d p` with the Bochner
   expectation `∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p`, and prove the exact affine identity
   `(d + 1) * brussPaindaveineLiteralSeries d p + (d - 1) * brussPaindaveineSeries d p =
     d * totalHittingProb d p`.
2. **Strict discrepancy for positive thresholds (`d ≥ 1`)**: for every `d ≥ 1` and `p ∈ (0, 1]`,
   `brussPaindaveineLiteralSeries d p < brussPaindaveineSeries d p`; hence the literal displayed
   series differs strictly from `∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p` throughout `(0, 1]`
   (and collapses to the constant `1 / 2` at `d = 1` for all `p ∈ [1 / 2, 1]`).
3. **Two-step identity and Zeilberger's fourth-order homogeneous linear recurrence**: we prove
   the exact two-step algebraic relation connecting `brussPaindaveineSeries d p`,
   `brussPaindaveineSeries (d + 2) p`, and `totalHittingProb d p`, combine it with the
   second-order homogeneous linear recurrence for `totalHittingProb`, and derive Zeilberger's
   fourth-order polynomial-coefficient homogeneous linear recurrence for `brussPaindaveineSeries`
   together with positivity of its leading coefficient for `p < 1`.
4. **Bruss–Paindaveine integral representation and closed-form specializations**: for all `d : ℕ`
   and `p ∈ [1 / 2, 1]`, we prove
   `brussPaindaveineSeries d p = (d + 1) * p * ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)`,
   deduce the loaded-coin logarithmic law `brussPaindaveineSeries 1 p = -p * log p / (1 - p)` for
   `p ∈ [1 / 2, 1)`, and evaluate the fair-coin constants `brussPaindaveineSeries 0 (1 / 2) = π / 4`
   and `brussPaindaveineSeries 1 (1 / 2) = log 2`.

## Main declarations

- `Papers.arxiv_2608_20579.brussPaindaveineTerm`,
  `Papers.arxiv_2608_20579.brussPaindaveineSeries`: summand and convergent series for the
  expected win rate upon first reaching net lead `d + 1`.
- `Papers.arxiv_2608_20579.brussPaindaveineLiteralTerm`,
  `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries`: summand and series for the literal
  displayed formula with numerator `k + 1`.
- `Papers.arxiv_2608_20579.integral_stoppedWinRate_eq_brussPaindaveineSeries`: Bochner
  expectation bridge `∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p = brussPaindaveineSeries d p`.
- `Papers.arxiv_2608_20579.brussPaindaveine_affine_rel`,
  `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries_lt_of_pos`,
  `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries_ne_integral`,
  `Papers.arxiv_2608_20579.brussPaindaveineLiteralSeries_one_of_ge_half`: affine relation and
  strict discrepancy between the literal displayed sum and the true expectation for `d ≥ 1`.
- `Papers.arxiv_2608_20579.brussPaindaveine_two_step_rel`,
  `Papers.arxiv_2608_20579.totalHittingProb_second_order_recurrence`,
  `Papers.arxiv_2608_20579.brussPaindaveineSeries_fourth_order_recurrence`,
  `Papers.arxiv_2608_20579.brussPaindaveineSeries_fourth_order_leading_coeff_pos`: two-step
  relation and Zeilberger's fourth-order homogeneous linear recurrence.
- `Papers.arxiv_2608_20579.brussPaindaveineSeries_eq_integral`,
  `Papers.arxiv_2608_20579.integral_stoppedWinRate_eq_intervalIntegral`,
  `Papers.arxiv_2608_20579.brussPaindaveineSeries_one_of_mem_Ico`,
  `Papers.arxiv_2608_20579.brussPaindaveineSeries_one_half`,
  `Papers.arxiv_2608_20579.brussPaindaveineSeries_zero_half`: Bruss–Paindaveine integral
  representation and closed-form evaluations.

## Source correspondence

Source file: `propp.tex`:
- Lines 139–149 ("The Bruss-Paindaveiene generalization"): `brussPaindaveineTerm`,
  `brussPaindaveineSeries`, `brussPaindaveineLiteralTerm`, `brussPaindaveineLiteralSeries`,
  `integral_stoppedWinRate_eq_brussPaindaveineSeries`, `brussPaindaveine_affine_rel`.
- Lines 151–152 (Bruss–Paindaveine integral representation): `brussPaindaveineSeries_eq_integral`,
  `integral_stoppedWinRate_eq_intervalIntegral`, `brussPaindaveineSeries_one_of_mem_Ico`,
  `brussPaindaveineSeries_one_half`, `brussPaindaveineSeries_zero_half`.
- Lines 152–158 (Zeilberger's fourth-order linear recurrence): `brussPaindaveine_two_step_rel`,
  `totalHittingProb_second_order_recurrence`, `brussPaindaveineSeries_fourth_order_recurrence`,
  `brussPaindaveineSeries_fourth_order_leading_coeff_pos`.

## Formalization Notes

In `propp.tex` line 144 (`arXiv:2608.20579v1`), the displayed formula for `B_d` writes the factor
`\frac{k+1}{2k+d+1}` instead of `\frac{k+d+1}{2k+d+1}`. On a trajectory stopping when `#H - #T =
d + 1` with `#T = k` Tails, the number of Heads is `#H = k + d + 1` and the total number of coin
tosses is `2k + d + 1`, so `#H / (#H + #T) = (k + d + 1) / (2k + d + 1)`. For `d = 0` the two
expressions coincide (`brussPaindaveineLiteralSeries_zero`), whereas for every `d ≥ 1` and
`p ∈ (0, 1]` the literal displayed series is strictly smaller than the actual expected win rate
(`brussPaindaveineLiteralSeries_lt_of_pos`, `brussPaindaveineLiteralSeries_ne_integral`). See
`README.md#formalization-notes` for details.
-/

public section

open Filter Interval MeasureTheory
open scoped Nat Topology

namespace Papers.arxiv_2608_20579

/-! ### 1. Repaired and Literal Bruss–Paindaveine Series -/

/-- The `k`-th summand of the Bruss–Paindaveine expected win-rate series for net lead `d + 1` and
Heads probability `p`:
`ballotCatalan k d * (1 - p) ^ k * p ^ (k + d + 1) * ((k + d + 1) / (2 * k + d + 1))`. -/
noncomputable def brussPaindaveineTerm (d : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) *
    (((k : ℝ) + (d : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1))

/-- Definitional expansion of `brussPaindaveineTerm`. -/
theorem brussPaindaveineTerm_def (d : ℕ) (p : ℝ) (k : ℕ) :
    brussPaindaveineTerm d p k =
      (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) *
        (((k : ℝ) + (d : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1)) := by
  rfl

/-- The Bruss–Paindaveine expected win-rate series `B_d(p) = ∑' k, brussPaindaveineTerm d p k`
for stopping when Heads first exceeds Tails by `d + 1`. -/
noncomputable def brussPaindaveineSeries (d : ℕ) (p : ℝ) : ℝ :=
  ∑' k : ℕ, brussPaindaveineTerm d p k

/-- Definitional expansion of `brussPaindaveineSeries`. -/
theorem brussPaindaveineSeries_def (d : ℕ) (p : ℝ) :
    brussPaindaveineSeries d p = ∑' k : ℕ, brussPaindaveineTerm d p k := by
  rfl

/-- The `k`-th summand of the literal displayed series with numerator `k + 1`:
`ballotCatalan k d * (1 - p) ^ k * p ^ (k + d + 1) * ((k + 1) / (2 * k + d + 1))`. -/
noncomputable def brussPaindaveineLiteralTerm (d : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) *
    (((k : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1))

/-- Definitional expansion of `brussPaindaveineLiteralTerm`. -/
theorem brussPaindaveineLiteralTerm_def (d : ℕ) (p : ℝ) (k : ℕ) :
    brussPaindaveineLiteralTerm d p k =
      (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) *
        (((k : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1)) := by
  rfl

/-- The infinite series `∑' k, brussPaindaveineLiteralTerm d p k` corresponding to the literal
displayed numerator `k + 1`. -/
noncomputable def brussPaindaveineLiteralSeries (d : ℕ) (p : ℝ) : ℝ :=
  ∑' k : ℕ, brussPaindaveineLiteralTerm d p k

/-- Definitional expansion of `brussPaindaveineLiteralSeries`. -/
theorem brussPaindaveineLiteralSeries_def (d : ℕ) (p : ℝ) :
    brussPaindaveineLiteralSeries d p = ∑' k : ℕ, brussPaindaveineLiteralTerm d p k := by
  rfl

/-- Nonnegativity of `brussPaindaveineTerm d p k` for `p ∈ [0, 1]`. -/
theorem brussPaindaveineTerm_nonneg (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ brussPaindaveineTerm d p k := by
  rw [brussPaindaveineTerm_def]
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  positivity

/-- Nonnegativity of `brussPaindaveineLiteralTerm d p k` for `p ∈ [0, 1]`. -/
theorem brussPaindaveineLiteralTerm_nonneg (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ brussPaindaveineLiteralTerm d p k := by
  rw [brussPaindaveineLiteralTerm_def]
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  positivity

/-- Pointwise comparison `brussPaindaveineLiteralTerm d p k ≤ brussPaindaveineTerm d p k` for all
`p ∈ [0, 1]` and `d, k : ℕ`. -/
theorem brussPaindaveineLiteralTerm_le_term (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    brussPaindaveineLiteralTerm d p k ≤ brussPaindaveineTerm d p k := by
  rw [brussPaindaveineLiteralTerm_def, brussPaindaveineTerm_def]
  have hw_nn : 0 ≤ (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) := by
    have hp0 : 0 ≤ p := hp.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    positivity
  have hden_pos : 0 < 2 * (k : ℝ) + (d : ℝ) + 1 := by positivity
  have hfrac : ((k : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1) ≤
      ((k : ℝ) + (d : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) hden_pos.le
  exact mul_le_mul_of_nonneg_left hfrac hw_nn

/-- Pointwise upper bound dominating `brussPaindaveineTerm d p k` by the first-passage hitting
probability `(ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1)` on `p ∈ [0, 1]`. -/
theorem brussPaindaveineTerm_le_prob (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    brussPaindaveineTerm d p k ≤
      (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) := by
  rw [brussPaindaveineTerm_def]
  have hw_nn : 0 ≤ (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) := by
    have hp0 : 0 ≤ p := hp.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    positivity
  have hden_pos : 0 < 2 * (k : ℝ) + (d : ℝ) + 1 := by positivity
  have hfrac_le : ((k : ℝ) + (d : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_le_of_le_one_right hw_nn hfrac_le

/-- Summability of `brussPaindaveineTerm d p` across the closed unit interval `p ∈ [0, 1]`. -/
theorem summable_brussPaindaveineTerm (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Summable (brussPaindaveineTerm d p) :=
  Summable.of_nonneg_of_le
    (brussPaindaveineTerm_nonneg d hp)
    (brussPaindaveineTerm_le_prob d hp)
    (summable_ballotCatalan_prob d hp)

/-- Summability of `brussPaindaveineLiteralTerm d p` across the closed unit interval
`p ∈ [0, 1]`. -/
theorem summable_brussPaindaveineLiteralTerm (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Summable (brussPaindaveineLiteralTerm d p) :=
  Summable.of_nonneg_of_le
    (brussPaindaveineLiteralTerm_nonneg d hp)
    (fun k ↦ (brussPaindaveineLiteralTerm_le_term d hp k).trans
      (brussPaindaveineTerm_le_prob d hp k))
    (summable_ballotCatalan_prob d hp)

/-- **Coin-Walk Expectation Bridge**: for every Heads probability `p : unitInterval` and threshold
`d : ℕ`, the expected stopped win rate under `coinWalkLaw p` equals
`brussPaindaveineSeries d p`. -/
theorem integral_stoppedWinRate_eq_brussPaindaveineSeries (p : unitInterval) (d : ℕ) :
    ∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p = brussPaindaveineSeries d (p : ℝ) := by
  rw [integral_stoppedWinRate_eq_tsum, brussPaindaveineSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [brussPaindaveineTerm_def]

/-- Nonnegativity of `brussPaindaveineSeries d p` for `p ∈ [0, 1]`. -/
theorem brussPaindaveineSeries_nonneg (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ brussPaindaveineSeries d p := by
  rw [brussPaindaveineSeries_def]
  exact tsum_nonneg (brussPaindaveineTerm_nonneg d hp)

/-- Upper bound `brussPaindaveineSeries d p ≤ totalHittingProb d p` for `p ∈ [0, 1]`. -/
theorem brussPaindaveineSeries_le_totalHittingProb (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    brussPaindaveineSeries d p ≤ totalHittingProb d p := by
  rw [brussPaindaveineSeries_def, totalHittingProb_def]
  exact (summable_brussPaindaveineTerm d hp).tsum_le_tsum
    (brussPaindaveineTerm_le_prob d hp) (summable_ballotCatalan_prob d hp)

/-- Upper bound `brussPaindaveineSeries d p ≤ 1` for `p ∈ [0, 1]`. -/
theorem brussPaindaveineSeries_le_one (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    brussPaindaveineSeries d p ≤ 1 := by
  let pu : unitInterval := ⟨p, hp⟩
  have heq : brussPaindaveineSeries d p = ∫ ω, stoppedWinRate d ω ∂ coinWalkLaw pu :=
    (integral_stoppedWinRate_eq_brussPaindaveineSeries pu d).symm
  rw [heq]
  calc
    ∫ ω, stoppedWinRate d ω ∂ coinWalkLaw pu
        ≤ ∫ _ω, (1 : ℝ) ∂ coinWalkLaw pu :=
          integral_mono_ae (integrable_stoppedWinRate pu d) (integrable_const 1)
            (ae_of_all _ (stoppedWinRate_le_one d))
    _ = 1 := by simp

/-- At `p = 0`, `brussPaindaveineSeries d 0 = 0` for every `d : ℕ`. -/
@[simp, grind =]
theorem brussPaindaveineSeries_at_zero (d : ℕ) :
    brussPaindaveineSeries d 0 = 0 := by
  have h0 : ∀ k, brussPaindaveineTerm d 0 k = 0 := fun k ↦ by
    rw [brussPaindaveineTerm_def, zero_pow (by omega : k + d + 1 ≠ 0)]
    ring
  simp_rw [brussPaindaveineSeries_def, h0, tsum_zero]

/-- At `p = 1`, `brussPaindaveineSeries d 1 = 1` for every `d : ℕ` (the walk reaches `d + 1` in
`d + 1` consecutive Heads with win rate `1`). -/
@[simp, grind =]
theorem brussPaindaveineSeries_at_one (d : ℕ) :
    brussPaindaveineSeries d 1 = 1 := by
  rw [brussPaindaveineSeries_def, tsum_eq_single 0]
  · rw [brussPaindaveineTerm_def, ballotCatalan_zero_left]
    have hden_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
    simp [hden_ne]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [brussPaindaveineTerm_def]
    simp

/-- At `d = 0`, the literal displayed summand coincides with `brussPaindaveineTerm 0 p k`. -/
@[simp, grind =]
theorem brussPaindaveineLiteralTerm_zero (p : ℝ) (k : ℕ) :
    brussPaindaveineLiteralTerm 0 p k = brussPaindaveineTerm 0 p k := by
  rw [brussPaindaveineLiteralTerm_def, brussPaindaveineTerm_def]
  simp

/-- At `d = 0`, the literal displayed series coincides with `brussPaindaveineSeries 0 p` for every
`p : ℝ`. -/
@[simp, grind =]
theorem brussPaindaveineLiteralSeries_zero (p : ℝ) :
    brussPaindaveineLiteralSeries 0 p = brussPaindaveineSeries 0 p := by
  rw [brussPaindaveineLiteralSeries_def, brussPaindaveineSeries_def]
  simp_rw [brussPaindaveineLiteralTerm_zero]

/-- Exact affine relation connecting `brussPaindaveineLiteralSeries d p`,
`brussPaindaveineSeries d p`, and `totalHittingProb d p` for all `d : ℕ` and `p ∈ [0, 1]`:
`(d + 1) * brussPaindaveineLiteralSeries d p + (d - 1) * brussPaindaveineSeries d p =
  d * totalHittingProb d p`. -/
theorem brussPaindaveine_affine_rel (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ((d : ℝ) + 1) * brussPaindaveineLiteralSeries d p +
      ((d : ℝ) - 1) * brussPaindaveineSeries d p =
      (d : ℝ) * totalHittingProb d p := by
  have hslit := (summable_brussPaindaveineLiteralTerm d hp).mul_left ((d : ℝ) + 1)
  have hsrep := (summable_brussPaindaveineTerm d hp).mul_left ((d : ℝ) - 1)
  rw [brussPaindaveineLiteralSeries_def, brussPaindaveineSeries_def, totalHittingProb_def,
    ← tsum_mul_left, ← tsum_mul_left, ← hslit.tsum_add hsrep, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [brussPaindaveineLiteralTerm_def, brussPaindaveineTerm_def]
  have hden_ne : 2 * (k : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden_ne]
  ring

/-! ### 2. Strict Discrepancy of the Literal Series for `d ≥ 1` -/

/-- For every positive threshold `0 < d` and every `p ∈ (0, 1]`, the literal displayed series is
strictly smaller than the true expected win-rate series:
`brussPaindaveineLiteralSeries d p < brussPaindaveineSeries d p`. -/
theorem brussPaindaveineLiteralSeries_lt_of_pos {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    brussPaindaveineLiteralSeries d p < brussPaindaveineSeries d p := by
  have hp01 : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2⟩
  rw [brussPaindaveineLiteralSeries_def, brussPaindaveineSeries_def]
  refine Summable.tsum_lt_tsum (i := 0) (brussPaindaveineLiteralTerm_le_term d hp01) ?_
    (summable_brussPaindaveineLiteralTerm d hp01) (summable_brussPaindaveineTerm d hp01)
  rw [brussPaindaveineLiteralTerm_def, brussPaindaveineTerm_def, ballotCatalan_zero_left]
  simp only [Nat.cast_one, Nat.cast_zero, pow_zero, one_mul, zero_add, mul_zero]
  have hp_pow : 0 < p ^ (d + 1) := pow_pos hp.1 (d + 1)
  have hden_pos : 0 < (d : ℝ) + 1 := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfrac_lt : (1 : ℝ) / ((d : ℝ) + 1) < ((d : ℝ) + 1) / ((d : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) hden_pos
  exact mul_lt_mul_of_pos_left hfrac_lt hp_pow

/-- For every `0 < d` and every `p : unitInterval` with `0 < p` (in particular across the entire
standing regime `1 / 2 ≤ p`), the literal displayed series does not equal the expected stopped win
rate `∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p`. -/
theorem brussPaindaveineLiteralSeries_ne_integral {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    brussPaindaveineLiteralSeries d (p : ℝ) ≠
      ∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p := by
  rw [integral_stoppedWinRate_eq_brussPaindaveineSeries]
  exact (brussPaindaveineLiteralSeries_lt_of_pos hd ⟨hp, p.2.2⟩).ne

/-- At `d = 1`, the literal displayed series collapses to the constant `1 / 2` across the entire
regime `p ∈ [1 / 2, 1]`, independent of `p`. -/
theorem brussPaindaveineLiteralSeries_one_of_ge_half {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    brussPaindaveineLiteralSeries 1 p = 1 / 2 := by
  have hp01 : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], hp.2⟩
  have haff := brussPaindaveine_affine_rel 1 hp01
  rw [totalHittingProb_eq_one 1 hp] at haff
  norm_num at haff
  linarith

/-! ### 3. Two-Step Identity and Zeilberger's Fourth-Order Homogeneous Recurrence -/

/-- Factorial simplification of `brussPaindaveineTerm d p m` cancelling `m + d + 1` against
`(m + d + 1)!`:
`brussPaindaveineTerm d p m =
  ((d + 1) * (2 * m + d)! / (m! * (m + d)! * (2 * m + d + 1))) * (1 - p) ^ m * p ^ (m + d + 1)`. -/
private lemma brussPaindaveineTerm_eq_factorial_div (d : ℕ) (p : ℝ) (m : ℕ) :
    brussPaindaveineTerm d p m =
      (((d : ℝ) + 1) * ((2 * m + d)! : ℝ) /
        ((m ! : ℝ) * ((m + d)! : ℝ) * (2 * (m : ℝ) + (d : ℝ) + 1))) *
        (1 - p) ^ m * p ^ (m + d + 1) := by
  rw [brussPaindaveineTerm_def, ballotCatalan_cast_real,
    show m + d + 1 = (m + d) + 1 by omega, Nat.factorial_succ (m + d)]
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hmd_ne : ((m + d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + d).factorial_ne_zero
  have hmd1_ne : (m : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
  have hden_ne : 2 * (m : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hm_ne, hmd_ne, hmd1_ne, hden_ne]

/-- Termwise cancellation underlying the two-step identity at index `m = k + 1`. -/
private lemma brussPaindaveineTerm_two_step_summand (d : ℕ) (p : ℝ) (k : ℕ) :
    p * brussPaindaveineTerm d p (k + 1) +
      (((d : ℝ) + 1) / ((d : ℝ) + 3)) * (1 - p) * brussPaindaveineTerm (d + 2) p k =
      p * ((ballotCatalan (k + 1) d : ℝ) * (1 - p) ^ (k + 1) * p ^ ((k + 1) + d + 1)) := by
  rw [brussPaindaveineTerm_eq_factorial_div d p (k + 1),
    brussPaindaveineTerm_eq_factorial_div (d + 2) p k,
    ballotCatalan_cast_real (k + 1) d]
  have htop1 : 2 * (k + 1) + d = 2 * k + d + 2 := by omega
  have htop2 : 2 * k + (d + 2) = 2 * k + d + 2 := by omega
  have hbot1 : (k + 1) + d = k + d + 1 := by omega
  have hbot2 : k + (d + 2) = (k + d + 1) + 1 := by omega
  rw [htop1, htop2, hbot1, hbot2]
  rw [Nat.factorial_succ k, Nat.factorial_succ (k + d + 1)]
  rw [show (k + d + 1) + 1 = k + d + 2 by omega,
    pow_succ p (k + d + 2), pow_succ (1 - p) k]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkd1_ne : ((k + d + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + d + 1).factorial_ne_zero
  have hkd2_ne : (k : ℝ) + (d : ℝ) + 2 ≠ 0 := by positivity
  have hd3_ne : (d : ℝ) + 3 ≠ 0 := by positivity
  have h2k3_ne : 2 * (k : ℝ) + (d : ℝ) + 3 ≠ 0 := by positivity
  have h2k1_eq : 2 * ((k + 1 : ℕ) : ℝ) + (d : ℝ) + 1 = 2 * (k : ℝ) + (d : ℝ) + 3 := by
    push_cast; ring
  have h2k2_eq : 2 * (k : ℝ) + ((d + 2 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + (d : ℝ) + 3 := by
    push_cast; ring
  have hd2_eq : ((d + 2 : ℕ) : ℝ) + 1 = (d : ℝ) + 3 := by push_cast; ring
  rw [h2k1_eq, h2k2_eq, hd2_eq]
  push_cast
  field_simp [hk_ne, hk1_ne, hkd1_ne, hkd2_ne, hd3_ne, h2k3_ne]
  ring

/-- **Two-Step Relation for `brussPaindaveineSeries`**: for all `d : ℕ` and `p ∈ [0, 1]`,
`p * brussPaindaveineSeries d p + ((d + 1) / (d + 3)) * (1 - p) * brussPaindaveineSeries (d + 2) p
  = p * totalHittingProb d p`. -/
theorem brussPaindaveine_two_step_rel (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p * brussPaindaveineSeries d p +
      (((d : ℝ) + 1) / ((d : ℝ) + 3)) * (1 - p) * brussPaindaveineSeries (d + 2) p =
      p * totalHittingProb d p := by
  have hs_d := summable_brussPaindaveineTerm d hp
  have hs_d_shift : Summable (fun k ↦ p * brussPaindaveineTerm d p (k + 1)) :=
    ((summable_nat_add_iff 1).mpr hs_d).mul_left p
  have hs_d2 : Summable (fun k ↦
      (((d : ℝ) + 1) / ((d : ℝ) + 3)) * (1 - p) * brussPaindaveineTerm (d + 2) p k) :=
    (summable_brussPaindaveineTerm (d + 2) hp).mul_left
      ((((d : ℝ) + 1) / ((d : ℝ) + 3)) * (1 - p))
  have hs_prob := summable_ballotCatalan_prob d hp
  rw [brussPaindaveineSeries_def d p, hs_d.tsum_eq_zero_add, mul_add, add_assoc]
  rw [← tsum_mul_left, brussPaindaveineSeries_def (d + 2) p, ← tsum_mul_left,
    ← hs_d_shift.tsum_add hs_d2]
  simp_rw [brussPaindaveineTerm_two_step_summand]
  rw [tsum_mul_left]
  have h0 : brussPaindaveineTerm d p 0 =
      (ballotCatalan 0 d : ℝ) * (1 - p) ^ 0 * p ^ (0 + d + 1) := by
    rw [brussPaindaveineTerm_def]
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    simp [hd1_ne]
  rw [h0, ← mul_add, ← hs_prob.tsum_eq_zero_add, ← totalHittingProb_def]

/-- **Second-Order Homogeneous Linear Recurrence for `totalHittingProb`**: for all `d : ℕ` and
`p ∈ [0, 1]`,
`(1 - p) * totalHittingProb (d + 2) p - totalHittingProb (d + 1) p + p * totalHittingProb d p =
  0`. -/
theorem totalHittingProb_second_order_recurrence (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1 - p) * totalHittingProb (d + 2) p - totalHittingProb (d + 1) p +
      p * totalHittingProb d p = 0 := by
  by_cases hge : (1 / 2 : ℝ) ≤ p
  · have hp_ge : p ∈ Set.Icc (1 / 2) 1 := ⟨hge, hp.2⟩
    rw [totalHittingProb_eq_one d hp_ge, totalHittingProb_eq_one (d + 1) hp_ge,
      totalHittingProb_eq_one (d + 2) hp_ge]
    ring
  · push Not at hge
    have hp_lt : p ∈ Set.Ico 0 (1 / 2) := ⟨hp.1, hge⟩
    have h1p_ne : 1 - p ≠ 0 := by linarith
    rw [totalHittingProb_eq_pow_div d hp_lt, totalHittingProb_eq_pow_div (d + 1) hp_lt,
      totalHittingProb_eq_pow_div (d + 2) hp_lt, div_pow, div_pow, div_pow]
    field_simp [h1p_ne]
    ring

/-- **Zeilberger's Fourth-Order Homogeneous Linear Recurrence for `brussPaindaveineSeries`**:
for every threshold `d : ℕ` and every `p ∈ [0, 1]`, the sequence `d ↦ brussPaindaveineSeries d p`
satisfies the fourth-order polynomial-coefficient homogeneous linear recurrence:
`(d + 3)(d + 4)(d + 5) p^2 B_d - (d + 3)(d + 4)(d + 5) p B_{d + 1}
  + 2 (d + 2)(d + 4)(d + 5) p (1 - p) B_{d + 2} - (d + 2)(d + 3)(d + 5) (1 - p) B_{d + 3}
  + (d + 3)^2 (d + 4) (1 - p)^2 B_{d + 4} = 0`. -/
theorem brussPaindaveineSeries_fourth_order_recurrence (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ((d : ℝ) + 3) * ((d : ℝ) + 4) * ((d : ℝ) + 5) * p ^ 2 * brussPaindaveineSeries d p -
      ((d : ℝ) + 3) * ((d : ℝ) + 4) * ((d : ℝ) + 5) * p * brussPaindaveineSeries (d + 1) p +
      2 * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 5) * p * (1 - p) *
        brussPaindaveineSeries (d + 2) p -
      ((d : ℝ) + 2) * ((d : ℝ) + 3) * ((d : ℝ) + 5) * (1 - p) *
        brussPaindaveineSeries (d + 3) p +
      ((d : ℝ) + 3) ^ 2 * ((d : ℝ) + 4) * (1 - p) ^ 2 *
        brussPaindaveineSeries (d + 4) p = 0 := by
  have h0 := brussPaindaveine_two_step_rel d hp
  have h1 := brussPaindaveine_two_step_rel (d + 1) hp
  have h2 := brussPaindaveine_two_step_rel (d + 2) hp
  have hH := totalHittingProb_second_order_recurrence d hp
  push_cast at h1 h2
  have hd3_ne : (d : ℝ) + 3 ≠ 0 := by positivity
  have hd4_ne : (d : ℝ) + 4 ≠ 0 := by positivity
  have hd5_ne : (d : ℝ) + 5 ≠ 0 := by positivity
  have h0' : ((d : ℝ) + 3) * p * brussPaindaveineSeries d p +
      ((d : ℝ) + 1) * (1 - p) * brussPaindaveineSeries (d + 2) p =
      ((d : ℝ) + 3) * (p * totalHittingProb d p) := by
    have := congrArg (((d : ℝ) + 3) * ·) h0
    field_simp [hd3_ne] at this ⊢
    linarith
  have h1' : ((d : ℝ) + 4) * p * brussPaindaveineSeries (d + 1) p +
      ((d : ℝ) + 2) * (1 - p) * brussPaindaveineSeries (d + 3) p =
      ((d : ℝ) + 4) * (p * totalHittingProb (d + 1) p) := by
    have hc1 : (d : ℝ) + 1 + 1 = (d : ℝ) + 2 := by ring
    have hc2 : (d : ℝ) + 1 + 3 = (d : ℝ) + 4 := by ring
    rw [hc1, hc2] at h1
    have := congrArg (((d : ℝ) + 4) * ·) h1
    field_simp [hd4_ne] at this ⊢
    linarith
  have h2' : ((d : ℝ) + 5) * p * brussPaindaveineSeries (d + 2) p +
      ((d : ℝ) + 3) * (1 - p) * brussPaindaveineSeries (d + 4) p =
      ((d : ℝ) + 5) * (p * totalHittingProb (d + 2) p) := by
    have hc1 : (d : ℝ) + 2 + 1 = (d : ℝ) + 3 := by ring
    have hc2 : (d : ℝ) + 2 + 3 = (d : ℝ) + 5 := by ring
    rw [hc1, hc2] at h2
    have := congrArg (((d : ℝ) + 5) * ·) h2
    field_simp [hd5_ne] at this ⊢
    linarith
  linear_combination
    ((d : ℝ) + 4) * ((d : ℝ) + 5) * p * h0' -
    ((d : ℝ) + 3) * ((d : ℝ) + 5) * h1' +
    ((d : ℝ) + 3) * ((d : ℝ) + 4) * (1 - p) * h2' +
    ((d : ℝ) + 3) * ((d : ℝ) + 4) * ((d : ℝ) + 5) * p * hH

/-- Strict positivity of the leading `d + 4` coefficient of Zeilberger's fourth-order recurrence
for every `d : ℕ` and `p < 1`, certifying that `brussPaindaveineSeries (d + 4) p` is uniquely
determined by the four preceding values whenever `p < 1`. -/
theorem brussPaindaveineSeries_fourth_order_leading_coeff_pos (d : ℕ) {p : ℝ} (hp : p < 1) :
    0 < ((d : ℝ) + 3) ^ 2 * ((d : ℝ) + 4) * (1 - p) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  positivity

/-- Nonvanishing of the leading `d + 4` coefficient of Zeilberger's fourth-order recurrence for
`p < 1`. -/
theorem brussPaindaveineSeries_fourth_order_leading_coeff_ne_zero (d : ℕ) {p : ℝ} (hp : p < 1) :
    ((d : ℝ) + 3) ^ 2 * ((d : ℝ) + 4) * (1 - p) ^ 2 ≠ 0 :=
  (brussPaindaveineSeries_fourth_order_leading_coeff_pos d hp).ne'

/-! ### 4. Bruss–Paindaveine Integral Formula and Closed-Form Evaluations -/

/-- Auxiliary normalized integral `p * ∫ v in 0..1, v ^ d / (p + (1 - p) * v ^ 2)`. -/
private noncomputable def bpAuxIntegral (d : ℕ) (p : ℝ) : ℝ :=
  p * ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)

/-- Auxiliary normalized series `brussPaindaveineSeries d p / (d + 1)`. -/
private noncomputable def bpAuxSeries (d : ℕ) (p : ℝ) : ℝ :=
  brussPaindaveineSeries d p / ((d : ℝ) + 1)

/-- Uniform lower bound `1 / 2 ≤ p + (1 - p) * v ^ 2` for `p ∈ [1 / 2, 1]` and `v : ℝ`. -/
private lemma half_le_denom {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (v : ℝ) :
    (1 / 2 : ℝ) ≤ p + (1 - p) * v ^ 2 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  nlinarith [hp.1, mul_nonneg h1p hv2]

/-- Continuity of `v ↦ v ^ d / (p + (1 - p) * v ^ 2)` on `[0, 1]` for `p ∈ [1 / 2, 1]`. -/
private lemma continuousOn_bpIntegrand (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    ContinuousOn (fun v : ℝ ↦ v ^ d / (p + (1 - p) * v ^ 2)) (Set.Icc 0 1) := by
  refine ContinuousOn.div (continuous_pow d).continuousOn
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn ?_
  intro v _
  linarith [half_le_denom hp v]

/-- Interval integrability of `v ↦ v ^ d / (p + (1 - p) * v ^ 2)` on `0..1` for `p ∈ [1 / 2, 1]`. -/
private lemma intervalIntegrable_bpIntegrand (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ d / (p + (1 - p) * v ^ 2)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact continuousOn_bpIntegrand d hp

/-- Bounds `0 ≤ bpAuxIntegral d p ≤ 1` for `p ∈ [1 / 2, 1]`. -/
private lemma bpAuxIntegral_bounds (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    0 ≤ bpAuxIntegral d p ∧ bpAuxIntegral d p ≤ 1 := by
  have hp_pos : 0 < p := by linarith [hp.1]
  have hint_nn : 0 ≤ ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ ?_
    exact div_nonneg (pow_nonneg hv.1 d) (by linarith [half_le_denom hp v])
  have hint_le : ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2) ≤ 1 / p := by
    have hle : ∀ v ∈ Set.Icc (0 : ℝ) 1, v ^ d / (p + (1 - p) * v ^ 2) ≤ 1 / p := by
      intro v hv
      have hvd_le : v ^ d ≤ 1 := pow_le_one₀ hv.1 hv.2
      have hden_ge : p ≤ p + (1 - p) * v ^ 2 := by
        have : 0 ≤ (1 - p) * v ^ 2 := mul_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg v)
        linarith
      exact (div_le_div_of_nonneg_right hvd_le (by linarith)).trans
        (div_le_div_of_nonneg_left zero_le_one hp_pos hden_ge)
    calc
      ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)
          ≤ ∫ _v in (0 : ℝ)..1, (1 / p : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (intervalIntegrable_bpIntegrand d hp) intervalIntegrable_const hle
      _ = 1 / p := by simp
  refine ⟨mul_nonneg hp_pos.le hint_nn, ?_⟩
  calc
    bpAuxIntegral d p ≤ p * (1 / p) := mul_le_mul_of_nonneg_left hint_le hp_pos.le
    _ = 1 := mul_one_div_cancel hp_pos.ne'

/-- Two-step linear relation for `bpAuxIntegral`: for all `d : ℕ` and `p ∈ [1 / 2, 1]`,
`p * bpAuxIntegral d p + (1 - p) * bpAuxIntegral (d + 2) p = p / (d + 1)`. -/
private lemma bpAuxIntegral_two_step_rel (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    p * bpAuxIntegral d p + (1 - p) * bpAuxIntegral (d + 2) p = p / ((d : ℝ) + 1) := by
  have hi0 := (intervalIntegrable_bpIntegrand d hp).const_mul p
  have hi2 := (intervalIntegrable_bpIntegrand (d + 2) hp).const_mul (1 - p)
  have hcomb : p * (∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)) +
      (1 - p) * (∫ v in (0 : ℝ)..1, v ^ (d + 2) / (p + (1 - p) * v ^ 2)) =
      ∫ v in (0 : ℝ)..1, v ^ d := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi0 hi2]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hden_ne : p + (1 - p) * v ^ 2 ≠ 0 := by linarith [half_le_denom hp v]
    rw [pow_add v d 2]
    field_simp [hden_ne]
  calc
    p * bpAuxIntegral d p + (1 - p) * bpAuxIntegral (d + 2) p
        = p * (p * (∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)) +
            (1 - p) * (∫ v in (0 : ℝ)..1, v ^ (d + 2) / (p + (1 - p) * v ^ 2))) := by
          simp only [bpAuxIntegral]; ring
    _ = p * ∫ v in (0 : ℝ)..1, v ^ d := by rw [hcomb]
    _ = p * (1 / ((d : ℝ) + 1)) := by
          rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
    _ = p / ((d : ℝ) + 1) := mul_one_div p ((d : ℝ) + 1)

/-- Bounds `0 ≤ bpAuxSeries d p ≤ 1` for `p ∈ [0, 1]`. -/
private lemma bpAuxSeries_bounds (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ bpAuxSeries d p ∧ bpAuxSeries d p ≤ 1 := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine ⟨div_nonneg (brussPaindaveineSeries_nonneg d hp) hd1_pos.le, ?_⟩
  rw [bpAuxSeries, div_le_one hd1_pos]
  linarith [brussPaindaveineSeries_le_one d hp, Nat.cast_nonneg (α := ℝ) d]

/-- Two-step linear relation for `bpAuxSeries`: for all `d : ℕ` and `p ∈ [1 / 2, 1]`,
`p * bpAuxSeries d p + (1 - p) * bpAuxSeries (d + 2) p = p / (d + 1)`. -/
private lemma bpAuxSeries_two_step_rel (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    p * bpAuxSeries d p + (1 - p) * bpAuxSeries (d + 2) p = p / ((d : ℝ) + 1) := by
  have hp01 : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], hp.2⟩
  have hrel := brussPaindaveine_two_step_rel d hp01
  rw [totalHittingProb_eq_one d hp, mul_one] at hrel
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd3_ne : (d : ℝ) + 3 ≠ 0 := by positivity
  have hd2_eq : ((d + 2 : ℕ) : ℝ) + 1 = (d : ℝ) + 3 := by push_cast; ring
  rw [bpAuxSeries, bpAuxSeries, hd2_eq]
  field_simp [hd1_ne, hd3_ne] at hrel ⊢
  linarith

/-- Iterated contraction estimate for `|bpAuxSeries d p - bpAuxIntegral d p|` on
`p ∈ [1 / 2, 1]`. -/
private lemma abs_bpAuxSeries_sub_bpAuxIntegral_le_pow (d : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (1 / 2) 1) (m : ℕ) :
    |bpAuxSeries d p - bpAuxIntegral d p| ≤ ((1 - p) / p) ^ m := by
  have hp_pos : 0 < p := by linarith [hp.1]
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hstep : ∀ n : ℕ,
      |bpAuxSeries n p - bpAuxIntegral n p| =
        ((1 - p) / p) * |bpAuxSeries (n + 2) p - bpAuxIntegral (n + 2) p| := by
    intro n
    have hs := bpAuxSeries_two_step_rel n hp
    have hi := bpAuxIntegral_two_step_rel n hp
    have hdiff : p * (bpAuxSeries n p - bpAuxIntegral n p) =
        -(1 - p) * (bpAuxSeries (n + 2) p - bpAuxIntegral (n + 2) p) := by linarith
    have hdiv : bpAuxSeries n p - bpAuxIntegral n p =
        -((1 - p) / p) * (bpAuxSeries (n + 2) p - bpAuxIntegral (n + 2) p) := by
      field_simp [hp_pos.ne']
      linarith
    rw [hdiv, abs_mul, abs_neg, abs_of_nonneg (div_nonneg h1p_nn hp_pos.le)]
  have hiter : ∀ k : ℕ,
      |bpAuxSeries d p - bpAuxIntegral d p| =
        ((1 - p) / p) ^ k * |bpAuxSeries (d + 2 * k) p - bpAuxIntegral (d + 2 * k) p| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega, hstep (d + 2 * k), pow_succ]
      ring
  rw [hiter m]
  have hbs := bpAuxSeries_bounds (d + 2 * m) ⟨by linarith [hp.1], hp.2⟩
  have hbi := bpAuxIntegral_bounds (d + 2 * m) hp
  have habs_le : |bpAuxSeries (d + 2 * m) p - bpAuxIntegral (d + 2 * m) p| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right (pow_nonneg (div_nonneg h1p_nn hp_pos.le) m) habs_le

/-- Proof of the Bruss–Paindaveine integral representation on the half-open interval
`p ∈ (1 / 2, 1]`. -/
private lemma brussPaindaveineSeries_eq_integral_of_gt_half (d : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioc (1 / 2) 1) :
    brussPaindaveineSeries d p =
      ((d : ℝ) + 1) * p * ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2) := by
  have hp_icc : p ∈ Set.Icc (1 / 2) 1 := ⟨hp.1.le, hp.2⟩
  have hp_pos : 0 < p := by linarith [hp.1]
  have hr_nn : 0 ≤ (1 - p) / p := div_nonneg (sub_nonneg.mpr hp.2) hp_pos.le
  have hr_lt : (1 - p) / p < 1 := (div_lt_one hp_pos).mpr (by linarith [hp.1])
  have htend : Tendsto (fun m : ℕ ↦ ((1 - p) / p) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  have hle_zero : |bpAuxSeries d p - bpAuxIntegral d p| ≤ 0 :=
    ge_of_tendsto' htend (abs_bpAuxSeries_sub_bpAuxIntegral_le_pow d hp_icc)
  have heq : bpAuxSeries d p = bpAuxIntegral d p :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle_zero (abs_nonneg _)))
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [bpAuxSeries, bpAuxIntegral, div_eq_iff hd1_ne] at heq
  linarith

/-- Uniform summable dominator for `brussPaindaveineTerm d q k` across all `q ∈ [0, 1]`, built from
the fair-coin hitting probability series `summable_ballotCatalan_prob d` at `p = 1 / 2`. -/
private lemma norm_brussPaindaveineTerm_le_fair_bound (d : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (k : ℕ) :
    ‖brussPaindaveineTerm d q k‖ ≤
      (2 : ℝ) ^ (d + 1) *
        ((ballotCatalan k d : ℝ) * (1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + d + 1)) := by
  rw [Real.norm_of_nonneg (brussPaindaveineTerm_nonneg d hq k)]
  have hle1 := brussPaindaveineTerm_le_prob d hq k
  have hqd_le : q ^ (d + 1) ≤ 1 := pow_le_one₀ hq.1 hq.2
  have hqq_le : q * (1 - q) ≤ 1 / 4 := by
    have hsq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg (q - 1 / 2)
    nlinarith
  have hpow_le : (1 - q) ^ k * q ^ (k + d + 1) ≤
      (2 : ℝ) ^ (d + 1) * ((1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + d + 1)) := by
    calc
      (1 - q) ^ k * q ^ (k + d + 1)
          = q ^ (d + 1) * (q * (1 - q)) ^ k := by
              rw [show k + d + 1 = k + (d + 1) by omega, pow_add, mul_pow]
              ring
      _ ≤ 1 * (1 / 4 : ℝ) ^ k :=
            mul_le_mul hqd_le
              (pow_le_pow_left₀ (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) hqq_le k)
              (pow_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)) k) zero_le_one
      _ = (2 : ℝ) ^ (d + 1) * ((1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + d + 1)) := by
            rw [one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
              show k + d + 1 = k + (d + 1) by omega, pow_add (1 / 2 : ℝ) k (d + 1)]
            have h2half : (2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1) = 1 := by
              rw [← mul_pow]; norm_num
            have h4 : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            calc
              (1 / 4 : ℝ) ^ k = 1 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by rw [one_mul, h4]
              _ = ((2 : ℝ) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1)) *
                    ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by rw [h2half]
              _ = (2 : ℝ) ^ (d + 1) *
                    ((1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (d + 1))) := by ring
  refine hle1.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg (ballotCatalan k d))
  linarith

/-- Continuity of `p ↦ brussPaindaveineSeries d p` across the entire closed unit interval
`[0, 1]`. -/
theorem continuousOn_brussPaindaveineSeries (d : ℕ) :
    ContinuousOn (brussPaindaveineSeries d) (Set.Icc 0 1) := by
  intro p hp
  rw [ContinuousWithinAt, brussPaindaveineSeries_def]
  have hsum_bound : Summable (fun k : ℕ ↦
      (2 : ℝ) ^ (d + 1) *
        ((ballotCatalan k d : ℝ) * (1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + d + 1))) :=
    (summable_ballotCatalan_prob d (by norm_num)).mul_left ((2 : ℝ) ^ (d + 1))
  refine tendsto_tsum_of_dominated_convergence hsum_bound (fun k ↦ ?_) ?_
  · have hcont : Continuous (fun q : ℝ ↦ brussPaindaveineTerm d q k) := by
      simp_rw [brussPaindaveineTerm_def]
      fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq k
    exact norm_brussPaindaveineTerm_le_fair_bound d hq k

/-- Continuity of the Bruss–Paindaveine parameter integral
`p ↦ ∫ v in 0..1, v ^ d / (p + (1 - p) * v ^ 2)` on `[1 / 2, 1]`. -/
private lemma continuousOn_bpParamIntegral (d : ℕ) :
    ContinuousOn (fun p : ℝ ↦ ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2))
      (Set.Icc (1 / 2) 1) := by
  intro p hp
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hδ_pos : 0 < ε / 4 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ_pos)] with q hq hq_ball
  rw [Metric.mem_ball, Real.dist_eq] at hq_ball
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (intervalIntegrable_bpIntegrand d hq)
    (intervalIntegrable_bpIntegrand d hp)]
  have hpt : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
      ‖v ^ d / (q + (1 - q) * v ^ 2) - v ^ d / (p + (1 - p) * v ^ 2)‖ ≤ 4 * |q - p| := by
    intro v hv
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    have hv0 : 0 ≤ v := hv.1.le
    have hv1 : v ≤ 1 := hv.2
    have hDq : (1 / 2 : ℝ) ≤ q + (1 - q) * v ^ 2 := half_le_denom hq v
    have hDp : (1 / 2 : ℝ) ≤ p + (1 - p) * v ^ 2 := half_le_denom hp v
    have hDq_pos : 0 < q + (1 - q) * v ^ 2 := by linarith
    have hDp_pos : 0 < p + (1 - p) * v ^ 2 := by linarith
    have hsub_eq : v ^ d / (q + (1 - q) * v ^ 2) - v ^ d / (p + (1 - p) * v ^ 2) =
        (v ^ d * (1 - v ^ 2) * (p - q)) /
          ((q + (1 - q) * v ^ 2) * (p + (1 - p) * v ^ 2)) := by
      rw [div_sub_div _ _ hDq_pos.ne' hDp_pos.ne']
      congr 1
      ring
    rw [Real.norm_eq_abs, hsub_eq, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hv0 d),
      abs_of_nonneg (by nlinarith : 0 ≤ 1 - v ^ 2),
      abs_sub_comm p q,
      abs_of_pos (mul_pos hDq_pos hDp_pos)]
    have hnum_le : v ^ d * (1 - v ^ 2) * |q - p| ≤ |q - p| := by
      have h1 : v ^ d ≤ 1 := pow_le_one₀ hv0 hv1
      have h2 : 1 - v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
      have hprod_le : v ^ d * (1 - v ^ 2) ≤ 1 :=
        (mul_le_of_le_one_right (pow_nonneg hv0 d) h2).trans h1
      exact mul_le_of_le_one_left (abs_nonneg _) hprod_le
    have hden_ge : (1 / 4 : ℝ) ≤ (q + (1 - q) * v ^ 2) * (p + (1 - p) * v ^ 2) := by
      nlinarith
    calc
      v ^ d * (1 - v ^ 2) * |q - p| / ((q + (1 - q) * v ^ 2) * (p + (1 - p) * v ^ 2))
          ≤ |q - p| / ((q + (1 - q) * v ^ 2) * (p + (1 - p) * v ^ 2)) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hDq_pos hDp_pos).le
      _ ≤ |q - p| / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_ge
      _ = 4 * |q - p| := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hnorm
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hnorm
  linarith

/-- **Bruss–Paindaveine Integral Representation**: for every threshold `d : ℕ` and every Heads
probability `p ∈ [1 / 2, 1]`,
`brussPaindaveineSeries d p = (d + 1) * p * ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)`. -/
theorem brussPaindaveineSeries_eq_integral (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    brussPaindaveineSeries d p =
      ((d : ℝ) + 1) * p * ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_gt
  · let pSeq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 2)
    have hpSeq_ioc : ∀ n : ℕ, pSeq n ∈ Set.Ioc (1 / 2) 1 := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
      have hn_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by dsimp [pSeq]; linarith, by dsimp [pSeq]; linarith⟩
    have hpSeq_tend : Tendsto pSeq atTop (𝓝 (1 / 2 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        suffices Tendsto (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) by simpa
        exact (tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_atTop_nhds_zero_nat
      simpa [pSeq] using tendsto_const_nhds.add h0
    have hpSeq_nhds_01 : Tendsto pSeq atTop (𝓝[Set.Icc 0 1] (1 / 2 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within pSeq hpSeq_tend
        (Eventually.of_forall fun n ↦ ⟨by linarith [(hpSeq_ioc n).1], (hpSeq_ioc n).2⟩)
    have hpSeq_nhds_half : Tendsto pSeq atTop (𝓝[Set.Icc (1 / 2) 1] (1 / 2 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within pSeq hpSeq_tend
        (Eventually.of_forall fun n ↦ ⟨(hpSeq_ioc n).1.le, (hpSeq_ioc n).2⟩)
    have hL : Tendsto (fun n ↦ brussPaindaveineSeries d (pSeq n)) atTop
        (𝓝 (brussPaindaveineSeries d (1 / 2))) :=
      ((continuousOn_brussPaindaveineSeries d) (1 / 2) (by norm_num)).tendsto.comp hpSeq_nhds_01
    have hR_int : Tendsto
        (fun n ↦ ∫ v in (0 : ℝ)..1, v ^ d / (pSeq n + (1 - pSeq n) * v ^ 2)) atTop
        (𝓝 (∫ v in (0 : ℝ)..1, v ^ d / ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * v ^ 2))) :=
      ((continuousOn_bpParamIntegral d) (1 / 2) (by norm_num)).tendsto.comp hpSeq_nhds_half
    have hR : Tendsto
        (fun n ↦ ((d : ℝ) + 1) * pSeq n *
          ∫ v in (0 : ℝ)..1, v ^ d / (pSeq n + (1 - pSeq n) * v ^ 2)) atTop
        (𝓝 (((d : ℝ) + 1) * (1 / 2 : ℝ) *
          ∫ v in (0 : ℝ)..1, v ^ d / ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * v ^ 2))) :=
      (hpSeq_tend.const_mul ((d : ℝ) + 1)).mul hR_int
    have heq_seq : (fun n ↦ brussPaindaveineSeries d (pSeq n)) =
        fun n ↦ ((d : ℝ) + 1) * pSeq n *
          ∫ v in (0 : ℝ)..1, v ^ d / (pSeq n + (1 - pSeq n) * v ^ 2) := by
      ext n
      exact brussPaindaveineSeries_eq_integral_of_gt_half d (hpSeq_ioc n)
    rw [heq_seq] at hL
    exact tendsto_nhds_unique hL hR
  · exact brussPaindaveineSeries_eq_integral_of_gt_half d ⟨hp_gt, hp.2⟩

/-- **Expected Win-Rate Integral Theorem**: for every `d : ℕ` and `p : unitInterval` with
`1 / 2 ≤ p`, the Bochner expectation of `stoppedWinRate d` under `coinWalkLaw p` equals
`(d + 1) * p * ∫ v in (0 : ℝ)..1, v ^ d / (p + (1 - p) * v ^ 2)`. -/
theorem integral_stoppedWinRate_eq_intervalIntegral (d : ℕ) {p : unitInterval}
    (hp : (1 / 2 : ℝ) ≤ (p : ℝ)) :
    ∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p =
      ((d : ℝ) + 1) * (p : ℝ) *
        ∫ v in (0 : ℝ)..1, v ^ d / ((p : ℝ) + (1 - (p : ℝ)) * v ^ 2) := by
  rw [integral_stoppedWinRate_eq_brussPaindaveineSeries,
    brussPaindaveineSeries_eq_integral d ⟨hp, p.2.2⟩]

/-- Closed-form logarithmic evaluation at `d = 1` across `p ∈ [1 / 2, 1)`:
`brussPaindaveineSeries 1 p = -p * Real.log p / (1 - p)`. -/
theorem brussPaindaveineSeries_one_of_mem_Ico {p : ℝ} (hp : p ∈ Set.Ico (1 / 2) 1) :
    brussPaindaveineSeries 1 p = -p * Real.log p / (1 - p) := by
  have hp_icc : p ∈ Set.Icc (1 / 2) 1 := ⟨hp.1, hp.2.le⟩
  have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  rw [brussPaindaveineSeries_eq_integral 1 hp_icc]
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.log (p + (1 - p) * x ^ 2) / (2 * (1 - p)))
        (v ^ 1 / (p + (1 - p) * v ^ 2)) v := by
    intro v _
    have hden_pos : 0 < p + (1 - p) * v ^ 2 := by linarith [half_le_denom hp_icc v]
    have hinner : HasDerivAt (fun x : ℝ ↦ p + (1 - p) * x ^ 2) ((1 - p) * (2 * v)) v := by
      simpa using ((hasDerivAt_pow 2 v).const_mul (1 - p)).const_add p
    have hdiv := (hinner.log hden_pos.ne').div_const (2 * (1 - p))
    refine hdiv.congr_deriv ?_
    field_simp [hden_pos.ne', h1p_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_bpIntegrand 1 hp_icc)]
  have h1 : p + (1 - p) * (1 : ℝ) ^ 2 = 1 := by ring
  have h0 : p + (1 - p) * (0 : ℝ) ^ 2 = p := by ring
  rw [h1, h0, Real.log_one]
  push_cast
  field_simp [h1p_ne]
  ring

/-- **Fair-Coin Threshold-Two Win-Rate Identity**: at `d = 1` (stopping when Heads first exceeds
Tails by `2`) and `p = 1 / 2`, `brussPaindaveineSeries 1 (1 / 2) = Real.log 2`. -/
theorem brussPaindaveineSeries_one_half :
    brussPaindaveineSeries 1 (1 / 2) = Real.log 2 := by
  rw [brussPaindaveineSeries_one_of_mem_Ico ⟨le_rfl, by norm_num⟩]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Coin-walk expectation corollary at `d = 1` for a fair coin:
`∫ ω, stoppedWinRate 1 ω ∂ coinWalkLaw ⟨1 / 2, _⟩ = Real.log 2`. -/
theorem integral_stoppedWinRate_one_fair :
    ∫ ω, stoppedWinRate 1 ω ∂ coinWalkLaw ⟨1 / 2, by norm_num⟩ = Real.log 2 := by
  rw [integral_stoppedWinRate_eq_brussPaindaveineSeries]
  exact brussPaindaveineSeries_one_half

/-- **Fair-Coin Threshold-One Integral Evaluation**: at `d = 0` and `p = 1 / 2`, evaluating the
Bruss–Paindaveine integral via `Real.arctan` recovers Propp's constant
`brussPaindaveineSeries 0 (1 / 2) = π / 4`. -/
theorem brussPaindaveineSeries_zero_half :
    brussPaindaveineSeries 0 (1 / 2) = Real.pi / 4 := by
  rw [brussPaindaveineSeries_eq_integral 0 (by norm_num)]
  have hrew : (∫ v in (0 : ℝ)..1, v ^ 0 / ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * v ^ 2)) =
      2 * ∫ v in (0 : ℝ)..1, (1 : ℝ) / (1 + v ^ 2) := by
    have hcongr : (∫ v in (0 : ℝ)..1, v ^ 0 / ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * v ^ 2)) =
        ∫ v in (0 : ℝ)..1, (2 : ℝ) * ((1 : ℝ) / (1 + v ^ 2)) := by
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hden_ne : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
      field_simp [hden_ne]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hrew]
  have hint : IntervalIntegrable (fun v : ℝ ↦ (1 : ℝ) / (1 + v ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (continuous_const.add (continuous_pow 2)) fun v ↦ ?_
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ Real.hasDerivAt_arctan v) hint,
    Real.arctan_one, Real.arctan_zero]
  push_cast
  ring

end Papers.arxiv_2608_20579
