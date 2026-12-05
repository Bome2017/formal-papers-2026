module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "The Continuous Rank
   Probability Score of a Generalized Beta-Prime Distribution and Some Special Cases",
   arXiv:2603.13622 (v1), https://arxiv.org/abs/2603.13622. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2603_13622.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Papers.arxiv_2603_13622.GeneralCrps
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Counterexamples and Source Discrepancy Witnesses (`arXiv:2603.13622v1`)

Formal counterexamples on genuine generalized Beta-Prime and Singh--Maddala measures satisfying
all standing positivity, finite-mean (`1 < β * p`), and nonnegativity (`0 ≤ y`) assumptions of
Matthew LeDuc, *"The Continuous Rank Probability Score of a Generalized Beta-Prime Distribution and
Some Special Cases"* (`arXiv:2603.13622v1`), documenting the statement discrepancies and
intermediate-step slips in Sections 2 and 3.1:

1. **Omitted `α + β ≠ 1` hypothesis in `prop:gbp_crps_prop` / `eq:gbp_crps` (lines 105–113)**:
   the literal right-hand side `gbpCrpsLiteral` contains the factor `y / (α + β - 1)`, which is
   singular at `α + β = 1` (and evaluates to `0` under real division). At
   `(α, β, p, q, y) = (1 / 2, 1 / 2, 3, 1, 1)` (where `0 < 1/2`, `0 < 3`, `0 < 1`,
   `1 < (1 / 2) * 3`, `0 ≤ 1`, and `α + β = 1`), the true CRPS is strictly smaller than
   `gbpCrpsLiteral` (`gbp_crps_lt_literal_at_half_half`, `gbp_crps_literal_ne_at_half_half`).
2. **Omitted `(α + β - 1)⁻¹` factor in `eq:gbp_crps_firstpart` (line 149)**: the displayed formula
   for $\mathbb{E}[|X - y|]$ drops the factor `(α + β - 1)⁻¹` from line 142. At
   `(α, β, p, q, y) = (1, 2, 2, 1, 1)` (where `α + β = 3 ≠ 1` and `1 < 2 * 2`), `gbpAbsSubLiteral`
   is strictly smaller than `∫ x, |x - 1| ∂generalizedBetaPrimeMeasure 1 2 2 1`
   (`gbp_abs_sub_literal_lt`, `gbp_abs_sub_literal_ne`).
3. **Omitted factor `2` in intermediate `2 E[X F(X)]` formulas (lines 154, 158, 162, 166)**: the
   four intermediate displays for `2 E[X F(X)]` evaluate `E[X F(X)]` instead, omitting the
   factor `2` (later restored in `eq:gbp_crps`). At `(α, β, p, q) = (1, 2, 2, 1)`,
   `gbpTwoExpCdfLiteral` is strictly smaller than `2 * ∫ x, x * cdf μ x ∂μ`
   (`gbp_two_exp_cdf_literal_lt`, `gbp_two_exp_cdf_literal_ne`).
4. **Singh--Maddala factor omission (lines 207, 216, 220) and compensating cancellation
   (line 233), plus `eq:crps_sm` syntax typo (line 196)**:
   - Setting `α = 1` in `eq:gbp_crps` yields `2 * q / B(1, β)^2 = 2 * q * β^2`, whereas lines
     207, 216 (`eq:sm_no_y_terms`), and 220 write `2 * q * β`. At `(β, p, q) = (2, 2, 1)`,
     `smNoYLiteral 2 2 1` strictly exceeds the true constant term
     (`sm_no_y_repaired_lt_literal`, `sm_no_y_literal_ne`).
   - In line 233, substituting line 227 into line 220 produces a `β⁻¹` factor on the second term
     that is omitted in line 233, cancelling the missing `β` from lines 207, 216, and 220 so that
     line 233 agrees with the true Gamma expression of line 235 (`sm_line233_cancellation`,
     `sm_no_y_repaired_eq`, `sm_no_y_repaired_eq_line233`).
   - Separately, `corr:sm_crps` (`eq:crps_sm`, line 196) contains a syntactic typo writing
     `_2F_1(1, β, 1; 1 + 1/p; ...)` with a spurious third upper parameter `, 1`, corrected in the
     proof at lines 206 and 212 (`_2F_1(1, β; 1 + p⁻¹; ...)`).

## Main declarations

- `Papers.arxiv_2603_13622.gbpCrpsLiteral`, `Papers.arxiv_2603_13622.gbpCrpsLiteral_def`,
  `Papers.arxiv_2603_13622.gbp_crps_lt_literal_at_half_half`,
  `Papers.arxiv_2603_13622.gbp_crps_literal_ne_at_half_half`.
- `Papers.arxiv_2603_13622.gbpAbsSubLiteral`, `Papers.arxiv_2603_13622.gbpAbsSubLiteral_def`,
  `Papers.arxiv_2603_13622.gbp_abs_sub_literal_lt`,
  `Papers.arxiv_2603_13622.gbp_abs_sub_literal_ne`.
- `Papers.arxiv_2603_13622.gbpTwoExpCdfLiteral`,
  `Papers.arxiv_2603_13622.gbpTwoExpCdfLiteral_def`,
  `Papers.arxiv_2603_13622.gbp_two_exp_cdf_literal_lt`,
  `Papers.arxiv_2603_13622.gbp_two_exp_cdf_literal_ne`.
- `Papers.arxiv_2603_13622.smNoYLiteral`, `Papers.arxiv_2603_13622.smNoYLiteral_def`,
  `Papers.arxiv_2603_13622.sm_line220_eq_smNoYLiteral`,
  `Papers.arxiv_2603_13622.sm_line233_cancellation`,
  `Papers.arxiv_2603_13622.sm_no_y_repaired_eq`,
  `Papers.arxiv_2603_13622.sm_no_y_repaired_eq_line233`,
  `Papers.arxiv_2603_13622.sm_no_y_literal_sub_repaired`,
  `Papers.arxiv_2603_13622.sm_no_y_repaired_lt_literal`,
  `Papers.arxiv_2603_13622.sm_no_y_literal_ne`.

## Source correspondence

From `main.tex` (`arXiv:2603.13622v1`):

- `prop:gbp_crps_prop` / `eq:gbp_crps` (lines 105–113): `gbpCrpsLiteral`,
  `gbp_crps_lt_literal_at_half_half`, `gbp_crps_literal_ne_at_half_half`.
- `eq:gbp_crps_firstpart` (line 149): `gbpAbsSubLiteral`, `gbp_abs_sub_literal_lt`,
  `gbp_abs_sub_literal_ne`.
- Intermediate `2 E[X F(X)]` formulas (lines 154, 158, 162, 166): `gbpTwoExpCdfLiteral`,
  `gbp_two_exp_cdf_literal_lt`, `gbp_two_exp_cdf_literal_ne`.
- `corr:sm_crps` / `eq:crps_sm` (line 196) and proof (lines 206–238): `smNoYLiteral`,
  `sm_line220_eq_smNoYLiteral`, `sm_line233_cancellation`, `sm_no_y_repaired_eq`,
  `sm_no_y_repaired_eq_line233`, `sm_no_y_literal_sub_repaired`, `sm_no_y_repaired_lt_literal`,
  `sm_no_y_literal_ne`.

## Formalization notes

All four items above and the `corr:sm_crps` syntactic typo are formally documented and witnessed
here and in `Papers/arxiv_2603_13622/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Statistics

namespace Papers.arxiv_2603_13622

section Helpers

private lemma one_le_ordinaryHypergeometric {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ ordinaryHypergeometric a b c x := by
  have hx_norm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have hs := hasSum_ordinaryHypergeometric a b c hx_norm
  have hnn : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n * x ^ n := fun n ↦ by
    have hpa := (ascPochhammer_pos n a ha).le
    have hpb := (ascPochhammer_pos n b hb).le
    have hpc := (ascPochhammer_pos n c hc).le
    dsimp only [ordinaryHypergeometricCoefficient]
    positivity
  have h0 : ordinaryHypergeometricCoefficient a b c 0 * x ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  calc
    (1 : ℝ) = ordinaryHypergeometricCoefficient a b c 0 * x ^ 0 := h0.symm
    _ ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * x ^ n :=
      hs.summable.le_tsum 0 fun n _ ↦ hnn n
    _ = ordinaryHypergeometric a b c x := hs.tsum_eq

private lemma ordinaryHypergeometric_one_two_three_halves_half_gt_one :
    1 < ordinaryHypergeometric (1 : ℝ) 2 (3 / 2) (1 / 2 : ℝ) := by
  have hx_norm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs := hasSum_ordinaryHypergeometric (1 : ℝ) 2 (3 / 2) hx_norm
  have hnn : ∀ n : ℕ,
      0 ≤ ordinaryHypergeometricCoefficient (1 : ℝ) 2 (3 / 2) n * (1 / 2 : ℝ) ^ n := by
    intro n
    have hpa := (ascPochhammer_pos n (1 : ℝ) one_pos).le
    have hpb := (ascPochhammer_pos n (2 : ℝ) two_pos).le
    have hpc := (ascPochhammer_pos n (3 / 2 : ℝ) (by norm_num)).le
    dsimp only [ordinaryHypergeometricCoefficient]
    positivity
  have hsum2 : ∑ n ∈ Finset.range 2,
      ordinaryHypergeometricCoefficient (1 : ℝ) 2 (3 / 2) n * (1 / 2 : ℝ) ^ n ≤
      ordinaryHypergeometric (1 : ℝ) 2 (3 / 2) (1 / 2 : ℝ) := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ hnn n
  have hval : ∑ n ∈ Finset.range 2,
      ordinaryHypergeometricCoefficient (1 : ℝ) 2 (3 / 2) n * (1 / 2 : ℝ) ^ n = 5 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
      ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero, Nat.factorial_one,
      ascPochhammer_one, Polynomial.eval_X, pow_one]
    norm_num
  linarith

private lemma one_le_generalized_three_two_one_two {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hcab : 0 < c - a - b) :
    1 ≤ Hypergeometric.generalized ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) := by
  have hs := Hypergeometric.hasSum_generalized_three_two_one_two ha.ne' hb.ne'
    (fun n ↦ by positivity) hcab
  have hnn : ∀ k : ℕ,
      0 ≤ Hypergeometric.generalizedCoeff ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) k := by
    intro k
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hp0 := (ascPochhammer_pos k (a + 1) (by positivity)).le
    have hp1 := (ascPochhammer_pos k (1 : ℝ) one_pos).le
    have hp2 := (ascPochhammer_pos k (b + 1) (by positivity)).le
    have hq0 := (ascPochhammer_pos k (2 : ℝ) two_pos).le
    have hq1 := (ascPochhammer_pos k (c + 1) (by positivity)).le
    positivity
  have h0 : Hypergeometric.generalizedCoeff ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) 0 = 1 :=
    Hypergeometric.generalizedCoeff_zero _ _ _
  calc
    (1 : ℝ) = Hypergeometric.generalizedCoeff ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) 0 := h0.symm
    _ ≤ ∑' k : ℕ, Hypergeometric.generalizedCoeff ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) k :=
      hs.summable.le_tsum 0 fun k _ ↦ hnn k
    _ = Hypergeometric.generalized ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) := by
      rw [Hypergeometric.generalized_def]

end Helpers

/-! ### 1. Pole-Exclusion Omission in the General GB2 CRPS Formula -/

/-- Literal right-hand side of the general generalized Beta-Prime CRPS formula with `μ` as the
first moment and `w = y ^ p / (q ^ p + y ^ p)`, retaining the unguarded `(α + β - 1)⁻¹`
factor. -/
def gbpCrpsLiteral (α β p q y : ℝ) : ℝ :=
  let μ := generalizedBetaPrimeMeasure α β p q
  let w := y ^ p / (q ^ p + y ^ p)
  2 * (∫ x, x ∂μ) - y +
    (2 / beta α β) * (y * incompleteBeta w α β +
      (y / (α + β - 1)) * w ^ (α - 1) * (1 - w) ^ β *
        (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w)) -
    (2 * q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
      Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1

/-- Definitional expansion of `gbpCrpsLiteral`. -/
theorem gbpCrpsLiteral_def (α β p q y : ℝ) :
    gbpCrpsLiteral α β p q y =
      let μ := generalizedBetaPrimeMeasure α β p q
      let w := y ^ p / (q ^ p + y ^ p)
      2 * (∫ x, x ∂μ) - y +
        (2 / beta α β) * (y * incompleteBeta w α β +
          (y / (α + β - 1)) * w ^ (α - 1) * (1 - w) ^ β *
            (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w)) -
        (2 * q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1 :=
  rfl

/-- Strict inequality witnessing that the literal GB2 CRPS formula exceeds the true CRPS at
`(α, β, p, q, y) = (1 / 2, 1 / 2, 3, 1, 1)`, where all positivity and finite-mean hypotheses
(`1 < (1 / 2) * 3`, `0 ≤ 1`) hold while `α + β = 1`. -/
theorem gbp_crps_lt_literal_at_half_half :
    crps (generalizedBetaPrimeMeasure (1 / 2) (1 / 2) 3 1) 1 <
      gbpCrpsLiteral (1 / 2) (1 / 2) 3 1 1 := by
  have hcrps := gbp_crps_poleFree (α := 1 / 2) (β := 1 / 2) (p := 3) (q := 1) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) + 1 / 2 - 1 = 0 := by norm_num
  have hw : (1 : ℝ) ^ (3 : ℝ) / ((1 : ℝ) ^ (3 : ℝ) + (1 : ℝ) ^ (3 : ℝ)) = 1 / 2 := by norm_num
  have hkill :
      ((1 : ℝ) / ((1 / 2 : ℝ) + 1 / 2 - 1)) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) - 1) *
          (1 - (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (1 - ordinaryHypergeometric (1 : ℝ) ((1 / 2 : ℝ) + 1 / 2 - 1) ((1 / 2 : ℝ) + 3⁻¹)
            (1 / 2 : ℝ)) =
        0 := by
    rw [hzero, div_zero, zero_mul, zero_mul, zero_mul]
  have hdiff :
      gbpCrpsLiteral (1 / 2) (1 / 2) 3 1 1 -
          crps (generalizedBetaPrimeMeasure (1 / 2) (1 / 2) 3 1) 1 =
        (2 / beta (1 / 2 : ℝ) (1 / 2)) *
          ((1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 + 3⁻¹)) *
            ordinaryHypergeometric ((1 / 2 : ℝ) + 1 / 2) (1 : ℝ) ((1 / 2 : ℝ) + 3⁻¹ + 1)
              (1 / 2 : ℝ)) := by
    rw [hcrps, gbpCrpsLiteral_def]
    dsimp only
    rw [hw, hkill, add_zero]
    ring
  have hbeta_pos : 0 < beta (1 / 2 : ℝ) (1 / 2) := beta_pos (by norm_num) (by norm_num)
  have hr1 : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hr2 : 0 < (1 - 1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hhg :
      1 ≤ ordinaryHypergeometric ((1 / 2 : ℝ) + 1 / 2) (1 : ℝ) ((1 / 2 : ℝ) + 3⁻¹ + 1)
        (1 / 2 : ℝ) :=
    one_le_ordinaryHypergeometric (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
  have hpos :
      0 < gbpCrpsLiteral (1 / 2) (1 / 2) 3 1 1 -
        crps (generalizedBetaPrimeMeasure (1 / 2) (1 / 2) 3 1) 1 := by
    rw [hdiff]
    positivity
  linarith

/-- Non-equality counterexample showing that the literal GB2 CRPS formula fails at
`(α, β, p, q, y) = (1 / 2, 1 / 2, 3, 1, 1)` when `α + β ≠ 1` is omitted. -/
theorem gbp_crps_literal_ne_at_half_half :
    crps (generalizedBetaPrimeMeasure (1 / 2) (1 / 2) 3 1) 1 ≠
      gbpCrpsLiteral (1 / 2) (1 / 2) 3 1 1 :=
  gbp_crps_lt_literal_at_half_half.ne

/-! ### 2. Omitted Contiguous Denominator Factor in the First-Moment Deviation Formula -/

/-- Literal right-hand side of the contiguous formula for $\mathbb{E}[|X - y|]$, omitting the
factor `(α + β - 1)⁻¹`. -/
def gbpAbsSubLiteral (α β p q y : ℝ) : ℝ :=
  let μ := generalizedBetaPrimeMeasure α β p q
  let w := y ^ p / (q ^ p + y ^ p)
  (∫ x, x ∂μ) - y + (2 / beta α β) * (y * incompleteBeta w α β +
    y * w ^ (α - 1) * (1 - w) ^ β *
      (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w))

/-- Definitional expansion of `gbpAbsSubLiteral`. -/
theorem gbpAbsSubLiteral_def (α β p q y : ℝ) :
    gbpAbsSubLiteral α β p q y =
      let μ := generalizedBetaPrimeMeasure α β p q
      let w := y ^ p / (q ^ p + y ^ p)
      (∫ x, x ∂μ) - y + (2 / beta α β) * (y * incompleteBeta w α β +
        y * w ^ (α - 1) * (1 - w) ^ β *
          (1 - ordinaryHypergeometric 1 (α + β - 1) (α + p⁻¹) w)) :=
  rfl

/-- Strict inequality witnessing that `gbpAbsSubLiteral 1 2 2 1 1` is strictly smaller than
`∫ x, |x - 1| ∂generalizedBetaPrimeMeasure 1 2 2 1` (even though `α + β = 3 ≠ 1` and
`1 < 2 * 2`). -/
theorem gbp_abs_sub_literal_lt :
    gbpAbsSubLiteral 1 2 2 1 1 <
      ∫ x, |x - 1| ∂generalizedBetaPrimeMeasure 1 2 2 1 := by
  have htrue := gbp_abs_sub_expectation (α := 1) (β := 2) (p := 2) (q := 1) (y := 1)
    one_pos two_pos one_pos (by norm_num) (by norm_num) (by norm_num)
  have hw : (1 : ℝ) ^ (2 : ℝ) / ((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ)) = 1 / 2 := by norm_num
  have h12 : (1 : ℝ) + 2 - 1 = 2 := by norm_num
  have h1p : (1 : ℝ) + (2 : ℝ)⁻¹ = 3 / 2 := by norm_num
  have hpow0 : (1 / 2 : ℝ) ^ ((1 : ℝ) - 1) = 1 := by norm_num
  have hpow2 : (1 - 1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
  have hdiff :
      (∫ x, |x - 1| ∂generalizedBetaPrimeMeasure 1 2 2 1) - gbpAbsSubLiteral 1 2 2 1 1 =
        (2 / beta (1 : ℝ) 2) * (1 / 8) *
          (ordinaryHypergeometric (1 : ℝ) 2 (3 / 2) (1 / 2 : ℝ) - 1) := by
    rw [htrue, gbpAbsSubLiteral_def]
    dsimp only
    rw [hw, h12, h1p, hpow0, hpow2]
    ring
  have hbeta_pos : 0 < beta (1 : ℝ) 2 := beta_pos one_pos two_pos
  have hgt : 0 < ordinaryHypergeometric (1 : ℝ) 2 (3 / 2) (1 / 2 : ℝ) - 1 :=
    sub_pos.mpr ordinaryHypergeometric_one_two_three_halves_half_gt_one
  have hpos :
      0 < (∫ x, |x - 1| ∂generalizedBetaPrimeMeasure 1 2 2 1) - gbpAbsSubLiteral 1 2 2 1 1 := by
    rw [hdiff]
    positivity
  linarith

/-- Non-equality counterexample showing that the literal formula for $\mathbb{E}[|X - y|]$
omitting `(α + β - 1)⁻¹` fails at `(α, β, p, q, y) = (1, 2, 2, 1, 1)`. -/
theorem gbp_abs_sub_literal_ne :
    gbpAbsSubLiteral 1 2 2 1 1 ≠
      ∫ x, |x - 1| ∂generalizedBetaPrimeMeasure 1 2 2 1 :=
  gbp_abs_sub_literal_lt.ne

/-! ### 3. Omitted Factor of Two in the Double-Expectation Derivation -/

/-- Literal `₃F₂(1)` expression from the intermediate double-expectation evaluation, omitting the
factor `2` on `2 E[X F(X)]`. -/
def gbpTwoExpCdfLiteral (α β p q : ℝ) : ℝ :=
  (q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
    Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1

/-- Definitional expansion of `gbpTwoExpCdfLiteral`. -/
theorem gbpTwoExpCdfLiteral_def (α β p q : ℝ) :
    gbpTwoExpCdfLiteral α β p q =
      (q / (α * beta α β ^ 2)) * beta (2 * α + p⁻¹) (2 * β - p⁻¹) *
        Hypergeometric.generalized ![α + β, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * β] 1 :=
  rfl

/-- Strict inequality witnessing that `gbpTwoExpCdfLiteral 1 2 2 1` is strictly less than
`2 * ∫ x, x * cdf μ x ∂μ` (specifically, half of it). -/
theorem gbp_two_exp_cdf_literal_lt :
    gbpTwoExpCdfLiteral 1 2 2 1 <
      2 * ∫ x, x * cdf (generalizedBetaPrimeMeasure 1 2 2 1) x
        ∂generalizedBetaPrimeMeasure 1 2 2 1 := by
  have htrue := gbp_two_mul_expectation_mul_cdf (α := 1) (β := 2) (p := 2) (q := 1)
    one_pos two_pos one_pos (by norm_num)
  have h2eq :
      2 * ∫ x, x * cdf (generalizedBetaPrimeMeasure 1 2 2 1) x
          ∂generalizedBetaPrimeMeasure 1 2 2 1 =
        2 * gbpTwoExpCdfLiteral 1 2 2 1 := by
    rw [htrue, gbpTwoExpCdfLiteral_def]
    ring
  have hbeta1 : 0 < beta (1 : ℝ) 2 := beta_pos one_pos two_pos
  have hbeta2 : 0 < beta (2 * (1 : ℝ) + 2⁻¹) (2 * 2 - 2⁻¹) :=
    beta_pos (by norm_num) (by norm_num)
  have ha_arr : ![(2 : ℝ) + 1, 1, 3 / 2 + 1] = ![1 + 2, 1, 2 * 1 + 2⁻¹] := by
    funext i
    fin_cases i <;> norm_num
  have hb_arr : ![(2 : ℝ), 5 + 1] = ![1 + 1, 2 * 1 + 2 * 2] := by
    funext j
    fin_cases j <;> norm_num
  have hhg : 1 ≤ Hypergeometric.generalized ![1 + 2, 1, 2 * 1 + 2⁻¹] ![1 + 1, 2 * 1 + 2 * 2]
      (1 : ℝ) := by
    rw [← ha_arr, ← hb_arr]
    exact one_le_generalized_three_two_one_two (a := 2) (b := 3 / 2) (c := 5)
      two_pos (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < gbpTwoExpCdfLiteral 1 2 2 1 := by
    rw [gbpTwoExpCdfLiteral_def]
    positivity
  linarith

/-- Non-equality counterexample showing that omitting the factor `2` in the intermediate
`2 E[X F(X)]` expressions fails at `(α, β, p, q) = (1, 2, 2, 1)`. -/
theorem gbp_two_exp_cdf_literal_ne :
    gbpTwoExpCdfLiteral 1 2 2 1 ≠
      2 * ∫ x, x * cdf (generalizedBetaPrimeMeasure 1 2 2 1) x
        ∂generalizedBetaPrimeMeasure 1 2 2 1 :=
  gbp_two_exp_cdf_literal_lt.ne

/-! ### 4. Singh–Maddala Constant-Term Factor Omission and Self-Cancelling Slip -/

/-- Literal `y`-independent term in the Singh--Maddala specialization proof, omitting a factor
of `β` in the second term (`2 * q * β` instead of `2 * q * β ^ 2`). -/
def smNoYLiteral (β p q : ℝ) : ℝ :=
  2 * (∫ x, x ∂singhMaddalaMeasure β p q) -
    2 * q * β * beta (2 + p⁻¹) (2 * β - p⁻¹) *
      Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] 1

/-- Definitional expansion of `smNoYLiteral`. -/
theorem smNoYLiteral_def (β p q : ℝ) :
    smNoYLiteral β p q =
      2 * (∫ x, x ∂singhMaddalaMeasure β p q) -
        2 * q * β * beta (2 + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] 1 :=
  rfl

/-- Equivalence between the Beta-factored `y`-independent expression with missing `β` and
`smNoYLiteral`. -/
theorem sm_line220_eq_smNoYLiteral {β p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p) :
    2 * q * β *
        (beta (1 + p⁻¹) (β - p⁻¹) -
          beta (2 + p⁻¹) (2 * β - p⁻¹) *
            Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] 1) =
      smNoYLiteral β p q := by
  rw [smNoYLiteral_def, integral_id_singhMaddalaMeasure hp hq hβp]
  ring

/-- Algebraic cancellation in the Gamma expansion of the Singh--Maddala proof: the omitted `β⁻¹`
factor in the second term cancels the omitted `β` factor from earlier lines, recovering
`q * (Γ(1 + p⁻¹) * Γ(2 * β - p⁻¹) / Γ(2 * β))`. -/
theorem sm_line233_cancellation {β p : ℝ} (q : ℝ) (hp : 0 < p) (hβp : 1 < β * p) :
    2 * q * β *
        (Real.Gamma (1 + p⁻¹) * Real.Gamma (β - p⁻¹) / Real.Gamma (β + 1) -
          (Real.Gamma (1 + p⁻¹) * Real.Gamma (2 * β - p⁻¹) / Real.Gamma (2 * β + 1)) *
            (Real.Gamma (2 * β + 1) * Real.Gamma (β - p⁻¹) /
              (Real.Gamma (β + 1) * Real.Gamma (2 * β - p⁻¹)) - 1)) =
      q * (Real.Gamma (1 + p⁻¹) * Real.Gamma (2 * β - p⁻¹) / Real.Gamma (2 * β)) := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have hpβ : p⁻¹ < β := (inv_lt_iff_one_lt_mul₀ hp).mpr hβp
  have h2β : 0 < 2 * β := by positivity
  have hG2β1_eq : Real.Gamma (2 * β + 1) = 2 * β * Real.Gamma (2 * β) :=
    Real.Gamma_add_one h2β.ne'
  set G1 : ℝ := Real.Gamma (1 + p⁻¹)
  set G2 : ℝ := Real.Gamma (β - p⁻¹)
  set G3 : ℝ := Real.Gamma (β + 1)
  set G4 : ℝ := Real.Gamma (2 * β - p⁻¹)
  set G5 : ℝ := Real.Gamma (2 * β)
  have hG3 : G3 ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG4 : G4 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG5 : G5 ≠ 0 := (Real.Gamma_pos_of_pos h2β).ne'
  rw [hG2β1_eq]
  field_simp [hβ.ne', hG3, hG4, hG5]
  ring

/-- Repaired `y`-independent Singh--Maddala constant identity with the true `2 * q * β ^ 2`
coefficient, matching `q * (Γ(1 + p⁻¹) * Γ(2 * β - p⁻¹) / Γ(2 * β))`. -/
theorem sm_no_y_repaired_eq {β p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p) :
    2 * (∫ x, x ∂singhMaddalaMeasure β p q) -
        2 * q * β ^ 2 * beta (2 + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] 1 =
      q * (Real.Gamma (1 + p⁻¹) * Real.Gamma (2 * β - p⁻¹) / Real.Gamma (2 * β)) := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have hpβ : p⁻¹ < β := (inv_lt_iff_one_lt_mul₀ hp).mpr hβp
  have h1p : 0 < 1 + p⁻¹ := by positivity
  have h2β : 0 < 2 * β := by positivity
  have h2β1 : 0 < 2 * β + 1 := by positivity
  have ha_arr : ![β + 1, 1, (1 + p⁻¹) + 1] = ![1 + β, 1, 2 + p⁻¹] := by
    funext i
    fin_cases i <;> dsimp <;> ring
  have hb_arr : ![(2 : ℝ), (2 * β + 1) + 1] = ![2, 2 * β + 2] := by
    funext j
    fin_cases j <;> dsimp; ring
  have h3f2 :
      Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] (1 : ℝ) =
        ((2 * β + 1) / (β * (1 + p⁻¹))) *
          (Real.Gamma (2 * β + 1) * Real.Gamma (β - p⁻¹) /
            (Real.Gamma (β + 1) * Real.Gamma (2 * β - p⁻¹)) - 1) := by
    have h3f2_raw := Hypergeometric.generalized_three_two_one_two_eq (a := β) (b := 1 + p⁻¹)
      (c := 2 * β + 1) hβ.ne' h1p.ne' (fun n ↦ by positivity) (by linarith)
    rw [ha_arr, hb_arr,
      show 2 * β + 1 - β - (1 + p⁻¹) = β - p⁻¹ by ring,
      show 2 * β + 1 - β = β + 1 by ring,
      show 2 * β + 1 - (1 + p⁻¹) = 2 * β - p⁻¹ by ring] at h3f2_raw
    exact h3f2_raw
  have hbeta :
      beta (2 + p⁻¹) (2 * β - p⁻¹) =
        ((1 + p⁻¹) * Real.Gamma (1 + p⁻¹)) * Real.Gamma (2 * β - p⁻¹) /
          ((2 * β + 1) * Real.Gamma (2 * β + 1)) := by
    have hsum : (2 + p⁻¹) + (2 * β - p⁻¹) = (2 * β + 1) + 1 := by ring
    have h2p : 2 + p⁻¹ = (1 + p⁻¹) + 1 := by ring
    rw [ProbabilityTheory.beta, hsum, h2p, Real.Gamma_add_one h1p.ne',
      Real.Gamma_add_one h2β1.ne']
  have hmean :
      ∫ x, x ∂singhMaddalaMeasure β p q =
        q * β * (Real.Gamma (1 + p⁻¹) * Real.Gamma (β - p⁻¹) / Real.Gamma (β + 1)) := by
    rw [integral_id_singhMaddalaMeasure_eq_Gamma hp hq hβp, Real.Gamma_add_one hβ.ne']
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    field_simp [hβ.ne', hGβ]
  rw [hmean, hbeta, h3f2, Real.Gamma_add_one h2β.ne']
  set G1 : ℝ := Real.Gamma (1 + p⁻¹)
  set G2 : ℝ := Real.Gamma (β - p⁻¹)
  set G3 : ℝ := Real.Gamma (β + 1)
  set G4 : ℝ := Real.Gamma (2 * β - p⁻¹)
  set G5 : ℝ := Real.Gamma (2 * β)
  have hG3 : G3 ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG4 : G4 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG5 : G5 ≠ 0 := (Real.Gamma_pos_of_pos h2β).ne'
  field_simp [hβ.ne', h1p.ne', h2β1.ne', hG3, hG4, hG5]
  ring

/-- Equality between the repaired Singh--Maddala constant expression (with `2 * q * β ^ 2`) and
the literal Gamma expression obtained after the self-cancelling omission of `β⁻¹`. -/
theorem sm_no_y_repaired_eq_line233 {β p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p) :
    2 * (∫ x, x ∂singhMaddalaMeasure β p q) -
        2 * q * β ^ 2 * beta (2 + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] 1 =
      2 * q * β *
        (Real.Gamma (1 + p⁻¹) * Real.Gamma (β - p⁻¹) / Real.Gamma (β + 1) -
          (Real.Gamma (1 + p⁻¹) * Real.Gamma (2 * β - p⁻¹) / Real.Gamma (2 * β + 1)) *
            (Real.Gamma (2 * β + 1) * Real.Gamma (β - p⁻¹) /
              (Real.Gamma (β + 1) * Real.Gamma (2 * β - p⁻¹)) - 1)) :=
  (sm_no_y_repaired_eq hp hq hβp).trans (sm_line233_cancellation q hp hβp).symm

/-- Exact discrepancy between `smNoYLiteral` and the true Singh--Maddala constant term for any
valid parameter tuple `0 < p, 0 < q, 1 < β * p`. -/
theorem sm_no_y_literal_sub_repaired {β p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p) :
    smNoYLiteral β p q -
        q * (Real.Gamma (1 + p⁻¹) * Real.Gamma (2 * β - p⁻¹) / Real.Gamma (2 * β)) =
      2 * q * β * (β - 1) * beta (2 + p⁻¹) (2 * β - p⁻¹) *
        Hypergeometric.generalized ![1 + β, 1, 2 + p⁻¹] ![2, 2 * β + 2] 1 := by
  rw [smNoYLiteral_def, ← sm_no_y_repaired_eq hp hq hβp]
  ring

/-- Strict inequality witnessing that `smNoYLiteral 2 2 1` strictly exceeds the true constant
term of the Singh--Maddala CRPS at `(β, p, q) = (2, 2, 1)`. -/
theorem sm_no_y_repaired_lt_literal :
    Real.Gamma (2 * 2 - 2⁻¹) * Real.Gamma (1 + 2⁻¹) / Real.Gamma (2 * 2) <
      smNoYLiteral 2 2 1 := by
  have hsub := sm_no_y_literal_sub_repaired (β := 2) (p := 2) (q := 1)
    two_pos one_pos (by norm_num)
  have hbeta : 0 < beta ((2 : ℝ) + 2⁻¹) (2 * 2 - 2⁻¹) :=
    beta_pos (by norm_num) (by norm_num)
  have ha_arr : ![(2 : ℝ) + 1, 1, (1 + 2⁻¹) + 1] = ![1 + 2, 1, 2 + 2⁻¹] := by
    funext i
    fin_cases i <;> norm_num
  have hb_arr : ![(2 : ℝ), (2 * 2 + 1) + 1] = ![2, 2 * 2 + 2] := by
    funext j
    fin_cases j <;> norm_num
  have hhg : 1 ≤ Hypergeometric.generalized ![1 + 2, 1, 2 + 2⁻¹] ![2, 2 * 2 + 2] (1 : ℝ) := by
    rw [← ha_arr, ← hb_arr]
    exact one_le_generalized_three_two_one_two (a := 2) (b := 1 + 2⁻¹) (c := 2 * 2 + 1)
      two_pos (by norm_num) (by norm_num) (by norm_num)
  have hpos :
      0 < smNoYLiteral 2 2 1 -
        1 * (Real.Gamma (1 + 2⁻¹) * Real.Gamma (2 * 2 - 2⁻¹) / Real.Gamma (2 * 2)) := by
    rw [hsub]
    have hcoeff : (0 : ℝ) < 2 * 1 * 2 * (2 - 1) := by norm_num
    positivity
  have heq :
      1 * (Real.Gamma (1 + 2⁻¹) * Real.Gamma (2 * 2 - 2⁻¹) / Real.Gamma (2 * 2)) =
        Real.Gamma (2 * 2 - 2⁻¹) * Real.Gamma (1 + 2⁻¹) / Real.Gamma (2 * 2) := by
    ring
  linarith

/-- Non-equality counterexample showing that the literal `y`-independent expression with `2 * q * β`
in Section 3.1 differs from the true Singh--Maddala constant term at `(β, p, q) = (2, 2, 1)`. -/
theorem sm_no_y_literal_ne :
    Real.Gamma (2 * 2 - 2⁻¹) * Real.Gamma (1 + 2⁻¹) / Real.Gamma (2 * 2) ≠
      smNoYLiteral 2 2 1 :=
  sm_no_y_repaired_lt_literal.ne

end Papers.arxiv_2603_13622

end
