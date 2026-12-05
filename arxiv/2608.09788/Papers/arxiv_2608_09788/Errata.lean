module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason LaRuez, Brendan Rooney, "Preferential
   Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs", arXiv:2608.09788,
   https://arxiv.org/abs/2608.09788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2608_09788.DegreeDistribution

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Source Erratum: Shifted Stirling Exponent in Appendix A

This module formalizes the mathematical analysis of a minor typographical discrepancy in Appendix A
("Power-law tail") of LaRuez and Rooney (*Preferential Attachment as a Simpliciality-Enforcing
Mechanism in Hypergraphs*, `arXiv:2608.09788`), under standard Lean axioms.

In Appendix A (`\label{a:derivation}`, lines 465–471), the paper writes Stirling's approximation for
Euler's Gamma function as
$$\Gamma(z) \approx \sqrt{2\pi}\,z^{z + 1/2} e^{-z}$$
and applies this formula to both `\Gamma(d_H)` and `\Gamma(\tfrac{1}{1-p} + d_H + 1)` with
exponents `d_H + 1/2` and `\tfrac{1}{1-p} + d_H + 3/2`. The exponent `z + 1/2` is the exponent
of Stirling's formula for `z! = \Gamma(z + 1)` rather than `\Gamma(z)`, whose true asymptotic has
exponent `z - 1/2`:
$$\Gamma(z) \sim \sqrt{2\pi}\,z^{z - 1/2} e^{-z}.$$

Consequently, the paper's stated formula `stirlingShiftedApprox z` overestimates `\Gamma(z)` by a
multiplicative factor of `z`:
1. `Real.Gamma z / stirlingShiftedApprox z → 0` as `z → ∞` (not `1`), with strict inequality
   `Real.Gamma z < stirlingShiftedApprox z` for all `z ≥ 2` (in particular at `z = 2` and at
   every integer `n + 1` with `n ≥ 1`), and `Real.Gamma z < (1 / 2) * stirlingShiftedApprox z`
   for all `z ≥ 4`.
2. For the standard Stirling formula `stirlingCorrectApprox z`,
   `Real.Gamma z / stirlingCorrectApprox z ∈ (1, exp (1 / (12 * z)))` for all `z > 0`, whence
   `Real.Gamma z / stirlingCorrectApprox z → 1` as `z → ∞` (and equivalently
   `Real.Gamma (z + 1) / stirlingShiftedApprox z → 1`).
3. Because both numerator and denominator of `\Gamma(z) / \Gamma(z + a)` receive the same `+1`
   shift in exponent, the extra factor `z / (z + a)` tends to `1` as `z → ∞`. Hence the shifted
   ratio matches both the true Stirling ratio and the true Gamma ratio asymptotically, leaving the
   power-law tail exponent `\gamma = 1 / (1 - p) + 1` of Theorem 1 intact.

## Main declarations

* `stirlingCorrectApprox`, `stirlingShiftedApprox`: true and shifted Stirling formulas, with `_def`
  lemmas and the shift identity `stirlingShiftedApprox_eq_mul_stirlingCorrectApprox`.
* `stirling_correct_ratio_tendsto_one`, `Gamma_add_one_div_stirlingShiftedApprox_tendsto_one`,
  `log_factorial_sub_log_stirlingCorrectApprox_tendsto_zero`,
  `factorial_div_stirlingShiftedApprox_tendsto_one`: repaired Stirling asymptotics for `\Gamma(z)`,
  `\Gamma(z + 1)`, and `n!`.
* `stirling_shifted_ratio_tendsto_zero`, `stirling_shifted_ratio_ne_tendsto_one`,
  `Gamma_lt_stirlingShiftedApprox_of_two_le`, `Gamma_two_lt_stirlingShiftedApprox`,
  `Gamma_nat_add_one_lt_stirlingShiftedApprox`, `Gamma_lt_half_stirlingShiftedApprox_of_four_le`,
  `Gamma_four_lt_half_stirlingShiftedApprox`: asymptotic disproof and concrete finite witnesses for
  the shifted Stirling formula.
* `stirling_shifted_quotient_asymptotic`, `Gamma_quotient_div_stirlingShifted_quotient_tendsto_one`,
  `stationaryDist_div_stirlingShifted_approx_tendsto_one`,
  `stirlingShifted_quotient_div_rpow_tendsto_one`: cancellation of the `+1` exponent shift in
  ratios and invariance of the stationary hyperdegree power-law tail.

## Source correspondence

* `Simpliciality_Hypergraphs.tex`:
  Appendix A (`\label{a:derivation}`, "Power-law tail", lines 465–477) and Theorem 1.
-/

public section

noncomputable section

open Real Filter Set Topology

namespace Papers.arxiv_2608_09788

/-! ### Stirling approximations and the exponent-shift identity -/

/-- The standard Stirling approximation for `\Gamma(z)` (`z > 0`):
`\sqrt{2\pi}\, z^{z - 1/2} e^{-z}`. -/
@[expose] def stirlingCorrectApprox (z : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z)

/-- Definitional unfolding of `stirlingCorrectApprox`. -/
theorem stirlingCorrectApprox_def (z : ℝ) :
    stirlingCorrectApprox z = Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z) := rfl

/-- The shifted Stirling expression appearing in the source appendix:
`\sqrt{2\pi}\, z^{z + 1/2} e^{-z}`. -/
@[expose] def stirlingShiftedApprox (z : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * z ^ (z + 1 / 2) * Real.exp (-z)

/-- Definitional unfolding of `stirlingShiftedApprox`. -/
theorem stirlingShiftedApprox_def (z : ℝ) :
    stirlingShiftedApprox z = Real.sqrt (2 * Real.pi) * z ^ (z + 1 / 2) * Real.exp (-z) := rfl

/-- Positivity of `stirlingCorrectApprox z` for `0 < z`. -/
theorem stirlingCorrectApprox_pos {z : ℝ} (hz : 0 < z) : 0 < stirlingCorrectApprox z := by
  rw [stirlingCorrectApprox_def]
  positivity

/-- Nonvanishing of `stirlingCorrectApprox z` for `0 < z`. -/
theorem stirlingCorrectApprox_ne_zero {z : ℝ} (hz : 0 < z) : stirlingCorrectApprox z ≠ 0 :=
  (stirlingCorrectApprox_pos hz).ne'

/-- Positivity of `stirlingShiftedApprox z` for `0 < z`. -/
theorem stirlingShiftedApprox_pos {z : ℝ} (hz : 0 < z) : 0 < stirlingShiftedApprox z := by
  rw [stirlingShiftedApprox_def]
  positivity

/-- Nonvanishing of `stirlingShiftedApprox z` for `0 < z`. -/
theorem stirlingShiftedApprox_ne_zero {z : ℝ} (hz : 0 < z) : stirlingShiftedApprox z ≠ 0 :=
  (stirlingShiftedApprox_pos hz).ne'

/-- The shifted Stirling expression exceeds the standard Stirling approximation by a factor of `z`
on `(0, \infty)`. -/
theorem stirlingShiftedApprox_eq_mul_stirlingCorrectApprox {z : ℝ} (hz : 0 < z) :
    stirlingShiftedApprox z = z * stirlingCorrectApprox z := by
  rw [stirlingShiftedApprox_def, stirlingCorrectApprox_def]
  have hrpow : z ^ (z + 1 / 2) = z ^ (z - 1 / 2) * z := by
    rw [show z + 1 / 2 = (z - 1 / 2) + 1 by ring, Real.rpow_add hz, Real.rpow_one]
  rw [hrpow]
  ring

/-- Dividing `\Gamma(z + 1)` by `stirlingShiftedApprox z` equals dividing `\Gamma(z)` by
`stirlingCorrectApprox z` for `0 < z`. -/
theorem Gamma_add_one_div_stirlingShiftedApprox_eq {z : ℝ} (hz : 0 < z) :
    Real.Gamma (z + 1) / stirlingShiftedApprox z = Real.Gamma z / stirlingCorrectApprox z := by
  rw [Real.Gamma_add_one hz.ne', stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hz,
    mul_div_mul_left _ _ hz.ne']

/-! ### Repaired Stirling asymptotic for `\Gamma(z)`, `\Gamma(z + 1)`, and `n!` -/

/-- Strict continuous Stirling lower bound: `stirlingCorrectApprox z < Real.Gamma z` for `0 < z`. -/
theorem stirlingCorrectApprox_lt_Gamma {z : ℝ} (hz : 0 < z) :
    stirlingCorrectApprox z < Real.Gamma z := by
  rw [stirlingCorrectApprox_def]
  exact Real.sqrt_two_pi_mul_rpow_lt_Gamma hz

/-- Strict continuous Stirling upper bound:
`Real.Gamma z < stirlingCorrectApprox z * Real.exp (1 / (12 * z))` for `0 < z`. -/
theorem Gamma_lt_stirlingCorrectApprox_mul_exp {z : ℝ} (hz : 0 < z) :
    Real.Gamma z < stirlingCorrectApprox z * Real.exp (1 / (12 * z)) := by
  rw [stirlingCorrectApprox_def]
  exact Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hz

/-- Strict unit lower bound on the Stirling ratio for `0 < z`. -/
theorem one_lt_Gamma_div_stirlingCorrectApprox {z : ℝ} (hz : 0 < z) :
    1 < Real.Gamma z / stirlingCorrectApprox z :=
  (one_lt_div (stirlingCorrectApprox_pos hz)).mpr (stirlingCorrectApprox_lt_Gamma hz)

/-- Strict exponential upper bound on the Stirling ratio for `0 < z`. -/
theorem Gamma_div_stirlingCorrectApprox_lt_exp {z : ℝ} (hz : 0 < z) :
    Real.Gamma z / stirlingCorrectApprox z < Real.exp (1 / (12 * z)) := by
  rw [div_lt_iff₀ (stirlingCorrectApprox_pos hz), mul_comm]
  exact Gamma_lt_stirlingCorrectApprox_mul_exp hz

/-- Repaired Stirling asymptotic for `\Gamma(z)`:
`Real.Gamma z / stirlingCorrectApprox z → 1` as `z → \infty`. -/
theorem stirling_correct_ratio_tendsto_one :
    Tendsto (fun z : ℝ ↦ Real.Gamma z / stirlingCorrectApprox z) atTop (𝓝 1) := by
  have h12 : Tendsto (fun z : ℝ ↦ 12 * z) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
  have harg : Tendsto (fun z : ℝ ↦ 1 / (12 * z)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h12
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (1 / (12 * z))) atTop (𝓝 1) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp harg
    simpa [Function.comp_def, Real.exp_zero] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (one_lt_Gamma_div_stirlingCorrectApprox hz).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (Gamma_div_stirlingCorrectApprox_lt_exp hz).le

/-- The shifted Stirling expression is the true asymptotic of `\Gamma(z + 1)`:
`Real.Gamma (z + 1) / stirlingShiftedApprox z → 1` as `z → \infty`. -/
theorem Gamma_add_one_div_stirlingShiftedApprox_tendsto_one :
    Tendsto (fun z : ℝ ↦ Real.Gamma (z + 1) / stirlingShiftedApprox z) atTop (𝓝 1) := by
  refine stirling_correct_ratio_tendsto_one.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact (Gamma_add_one_div_stirlingShiftedApprox_eq hz).symm

/-- Agreement with the logarithmic factorial asymptotic of
`Stirling.tendsto_log_factorial_sub_stirling`:
`\log(n!) - \log(\mathrm{stirlingCorrectApprox}(n + 1)) → 0` as `n → \infty`. -/
theorem log_factorial_sub_log_stirlingCorrectApprox_tendsto_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ) -
      Real.log (stirlingCorrectApprox ((n : ℝ) + 1))) atTop (𝓝 0) := by
  refine Stirling.tendsto_log_factorial_sub_stirling.congr fun n ↦ ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [stirlingCorrectApprox_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.rpow_pos_of_pos hn1 _).ne',
    Real.log_sqrt (by positivity), Real.log_rpow hn1, Real.log_exp]
  ring_nf

/-- Multiplicative Stirling asymptotic for `n!`:
`n! / stirlingShiftedApprox n → 1` as `n → \infty`. -/
theorem factorial_div_stirlingShiftedApprox_tendsto_one :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) / stirlingShiftedApprox n) atTop (𝓝 1) := by
  have hcomp := Gamma_add_one_div_stirlingShiftedApprox_tendsto_one.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr fun n ↦ ?_
  simp [Function.comp_apply, Real.Gamma_nat_eq_factorial]

/-! ### Disproof of the shifted Stirling formula for `\Gamma(z)` and finite witnesses -/

/-- Explicit upper bound on the shifted Stirling ratio for `0 < z`:
`Real.Gamma z / stirlingShiftedApprox z < Real.exp (1 / (12 * z)) / z`. -/
theorem Gamma_div_stirlingShiftedApprox_lt {z : ℝ} (hz : 0 < z) :
    Real.Gamma z / stirlingShiftedApprox z < Real.exp (1 / (12 * z)) / z := by
  rw [stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hz, mul_comm z, ← div_div]
  exact div_lt_div_of_pos_right (Gamma_div_stirlingCorrectApprox_lt_exp hz) hz

/-- Disproof of the shifted Stirling asymptotic for `\Gamma(z)`:
`Real.Gamma z / stirlingShiftedApprox z → 0` as `z → \infty`. -/
theorem stirling_shifted_ratio_tendsto_zero :
    Tendsto (fun z : ℝ ↦ Real.Gamma z / stirlingShiftedApprox z) atTop (𝓝 0) := by
  have hprod :
      Tendsto (fun z : ℝ ↦ (Real.Gamma z / stirlingCorrectApprox z) * z⁻¹) atTop (𝓝 (1 * 0)) :=
    stirling_correct_ratio_tendsto_one.mul tendsto_inv_atTop_zero
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hz]
  ring

/-- The ratio `Real.Gamma z / stirlingShiftedApprox z` does not converge to `1` as `z → \infty`. -/
theorem stirling_shifted_ratio_ne_tendsto_one :
    ¬ Tendsto (fun z : ℝ ↦ Real.Gamma z / stirlingShiftedApprox z) atTop (𝓝 1) := by
  intro h1
  exact zero_ne_one (tendsto_nhds_unique stirling_shifted_ratio_tendsto_zero h1)

private theorem exp_one_div_twelve_mul_lt_two {z : ℝ} (hz : 2 ≤ z) :
    Real.exp (1 / (12 * z)) < 2 := by
  have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hle : 1 / (12 * z) ≤ (1 / 2 : ℝ) := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    linarith
  exact (Real.exp_le_exp.mpr hle).trans_lt hhalf

/-- For every real `z ≥ 2`, `Real.Gamma z` is strictly smaller than `stirlingShiftedApprox z`. -/
theorem Gamma_lt_stirlingShiftedApprox_of_two_le {z : ℝ} (hz : 2 ≤ z) :
    Real.Gamma z < stirlingShiftedApprox z := by
  have hz_pos : 0 < z := by linarith
  have hexp_lt : Real.exp (1 / (12 * z)) < z :=
    (exp_one_div_twelve_mul_lt_two hz).trans_le hz
  have hst_pos : 0 < stirlingCorrectApprox z := stirlingCorrectApprox_pos hz_pos
  rw [stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hz_pos]
  calc
    Real.Gamma z < stirlingCorrectApprox z * Real.exp (1 / (12 * z)) :=
      Gamma_lt_stirlingCorrectApprox_mul_exp hz_pos
    _ < stirlingCorrectApprox z * z := mul_lt_mul_of_pos_left hexp_lt hst_pos
    _ = z * stirlingCorrectApprox z := mul_comm _ _

/-- Exact value of Euler's Gamma function at `z = 2`: `Real.Gamma 2 = 1`. -/
theorem Gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

/-- Concrete finite witness at `z = 2`: `Real.Gamma 2 < stirlingShiftedApprox 2`. -/
theorem Gamma_two_lt_stirlingShiftedApprox : Real.Gamma 2 < stirlingShiftedApprox 2 :=
  Gamma_lt_stirlingShiftedApprox_of_two_le (le_refl 2)

/-- Integer witness: `Real.Gamma (n + 1) < stirlingShiftedApprox (n + 1)` for every `n ≥ 1`. -/
theorem Gamma_nat_add_one_lt_stirlingShiftedApprox {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) + 1) < stirlingShiftedApprox ((n : ℝ) + 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact Gamma_lt_stirlingShiftedApprox_of_two_le hn2

/-- For every real `z ≥ 4`, `Real.Gamma z` is strictly less than half of
`stirlingShiftedApprox z`. -/
theorem Gamma_lt_half_stirlingShiftedApprox_of_four_le {z : ℝ} (hz : 4 ≤ z) :
    Real.Gamma z < (1 / 2) * stirlingShiftedApprox z := by
  have hz_pos : 0 < z := by linarith
  have hexp_lt : Real.exp (1 / (12 * z)) < (1 / 2) * z :=
    (exp_one_div_twelve_mul_lt_two (by linarith)).trans_le (by linarith)
  have hst_pos : 0 < stirlingCorrectApprox z := stirlingCorrectApprox_pos hz_pos
  rw [stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hz_pos]
  calc
    Real.Gamma z < stirlingCorrectApprox z * Real.exp (1 / (12 * z)) :=
      Gamma_lt_stirlingCorrectApprox_mul_exp hz_pos
    _ < stirlingCorrectApprox z * ((1 / 2) * z) := mul_lt_mul_of_pos_left hexp_lt hst_pos
    _ = (1 / 2) * (z * stirlingCorrectApprox z) := by ring

/-- Concrete finite half-bound witness at `z = 4`:
`Real.Gamma 4 < (1 / 2) * stirlingShiftedApprox 4`. -/
theorem Gamma_four_lt_half_stirlingShiftedApprox :
    Real.Gamma 4 < (1 / 2) * stirlingShiftedApprox 4 :=
  Gamma_lt_half_stirlingShiftedApprox_of_four_le (le_refl 4)

/-! ### Cancellation of the shift in Gamma ratios and power-law invariance -/

private theorem eventually_pos_and_add_pos (a : ℝ) :
    ∀ᶠ z : ℝ in atTop, 0 < z ∧ 0 < z + a := by
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with z hz
  exact ⟨lt_of_le_of_lt (le_max_left 0 (-a)) hz,
    by have : -a < z := lt_of_le_of_lt (le_max_right 0 (-a)) hz; linarith⟩

/-- Exact cancellation formula for the shifted Stirling quotient:
`stirlingShiftedApprox z / stirlingShiftedApprox (z + a)` cancels `\sqrt{2\pi}` and matches the
explicit exponential-power ratio in the power-law tail derivation. -/
theorem stirlingShiftedApprox_quotient_eq (z a : ℝ) :
    stirlingShiftedApprox z / stirlingShiftedApprox (z + a) =
      (z ^ (z + 1 / 2) * Real.exp (-z)) /
        ((z + a) ^ ((z + a) + 1 / 2) * Real.exp (-(z + a))) := by
  rw [stirlingShiftedApprox_def, stirlingShiftedApprox_def]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 :
      Real.sqrt (2 * Real.pi) * z ^ (z + 1 / 2) * Real.exp (-z) =
        Real.sqrt (2 * Real.pi) * (z ^ (z + 1 / 2) * Real.exp (-z)) := by ring
  have h2 :
      Real.sqrt (2 * Real.pi) * (z + a) ^ (z + a + 1 / 2) * Real.exp (-(z + a)) =
        Real.sqrt (2 * Real.pi) * ((z + a) ^ (z + a + 1 / 2) * Real.exp (-(z + a))) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hpi]

/-- Exact quotient comparison: for `z > 0` and `z + a > 0`, the ratio of the shifted Stirling
quotient to the correct Stirling quotient equals `z / (z + a)`. -/
theorem stirling_shifted_quotient_eq_div {a z : ℝ} (hz : 0 < z) (hza : 0 < z + a) :
    (stirlingShiftedApprox z / stirlingShiftedApprox (z + a)) /
        (stirlingCorrectApprox z / stirlingCorrectApprox (z + a)) =
      z / (z + a) := by
  rw [stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hz,
    stirlingShiftedApprox_eq_mul_stirlingCorrectApprox hza]
  have hcz : stirlingCorrectApprox z ≠ 0 := stirlingCorrectApprox_ne_zero hz
  have hcza : stirlingCorrectApprox (z + a) ≠ 0 := stirlingCorrectApprox_ne_zero hza
  field_simp [hcz, hcza, hza.ne']

/-- **Cancellation theorem**: for any `a : ℝ`, the shifted Stirling quotient is asymptotically
equivalent to the correct Stirling quotient as `z → \infty`. -/
theorem stirling_shifted_quotient_asymptotic (a : ℝ) :
    Tendsto
      (fun z : ℝ ↦
        (stirlingShiftedApprox z / stirlingShiftedApprox (z + a)) /
          (stirlingCorrectApprox z / stirlingCorrectApprox (z + a)))
      atTop (𝓝 1) := by
  have hdiv : Tendsto (fun z : ℝ ↦ z / (z + a)) atTop (𝓝 1) := by
    have hdenom : Tendsto (fun z : ℝ ↦ 1 + a / z) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hdenom
    have hinv : Tendsto (fun z : ℝ ↦ 1 / (1 + a / z)) atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div hdenom one_ne_zero
    rw [div_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_pos_and_add_pos a] with z ⟨hz_pos, hza_pos⟩
    field_simp [hz_pos.ne', hza_pos.ne']
  refine hdiv.congr' ?_
  filter_upwards [eventually_pos_and_add_pos a] with z ⟨hz_pos, hza_pos⟩
  exact (stirling_shifted_quotient_eq_div hz_pos hza_pos).symm

/-- Asymptotic equivalence of `\Gamma(z) / \Gamma(z + a)` and the correct Stirling quotient as
`z → \infty`. -/
theorem Gamma_quotient_div_stirlingCorrect_quotient_tendsto_one (a : ℝ) :
    Tendsto
      (fun z : ℝ ↦
        (Real.Gamma z / Real.Gamma (z + a)) /
          (stirlingCorrectApprox z / stirlingCorrectApprox (z + a)))
      atTop (𝓝 1) := by
  have hshift : Tendsto (fun z : ℝ ↦ Real.Gamma (z + a) / stirlingCorrectApprox (z + a))
      atTop (𝓝 1) :=
    stirling_correct_ratio_tendsto_one.comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have hdiv := stirling_correct_ratio_tendsto_one.div hshift one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_pos_and_add_pos a] with z ⟨hz_pos, hza_pos⟩
  have hGz : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz_pos).ne'
  have hGza : Real.Gamma (z + a) ≠ 0 := (Real.Gamma_pos_of_pos hza_pos).ne'
  have hcz : stirlingCorrectApprox z ≠ 0 := stirlingCorrectApprox_ne_zero hz_pos
  have hcza : stirlingCorrectApprox (z + a) ≠ 0 := stirlingCorrectApprox_ne_zero hza_pos
  change (Real.Gamma z / stirlingCorrectApprox z) /
      (Real.Gamma (z + a) / stirlingCorrectApprox (z + a)) =
    (Real.Gamma z / Real.Gamma (z + a)) /
      (stirlingCorrectApprox z / stirlingCorrectApprox (z + a))
  field_simp [hGz, hGza, hcz, hcza]

/-- Asymptotic equivalence of `\Gamma(z) / \Gamma(z + a)` and the shifted Stirling quotient as
`z → \infty`. -/
theorem Gamma_quotient_div_stirlingShifted_quotient_tendsto_one (a : ℝ) :
    Tendsto
      (fun z : ℝ ↦
        (Real.Gamma z / Real.Gamma (z + a)) /
          (stirlingShiftedApprox z / stirlingShiftedApprox (z + a)))
      atTop (𝓝 1) := by
  have hdiv :=
    (Gamma_quotient_div_stirlingCorrect_quotient_tendsto_one a).div
      (stirling_shifted_quotient_asymptotic a) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_pos_and_add_pos a] with z ⟨hz_pos, hza_pos⟩
  have hGza : Real.Gamma (z + a) ≠ 0 := (Real.Gamma_pos_of_pos hza_pos).ne'
  have hcz : stirlingCorrectApprox z ≠ 0 := stirlingCorrectApprox_ne_zero hz_pos
  have hcza : stirlingCorrectApprox (z + a) ≠ 0 := stirlingCorrectApprox_ne_zero hza_pos
  have hsz : stirlingShiftedApprox z ≠ 0 := stirlingShiftedApprox_ne_zero hz_pos
  have hsza : stirlingShiftedApprox (z + a) ≠ 0 := stirlingShiftedApprox_ne_zero hza_pos
  change ((Real.Gamma z / Real.Gamma (z + a)) /
        (stirlingCorrectApprox z / stirlingCorrectApprox (z + a))) /
      ((stirlingShiftedApprox z / stirlingShiftedApprox (z + a)) /
        (stirlingCorrectApprox z / stirlingCorrectApprox (z + a))) =
    (Real.Gamma z / Real.Gamma (z + a)) /
      (stirlingShiftedApprox z / stirlingShiftedApprox (z + a))
  field_simp [hGza, hcz, hcza, hsz, hsza]

/-- For `p < 1`, the stationary hyperdegree distribution `stationaryDist p d` is asymptotically
equivalent as `d → \infty` to the shifted-Stirling expression in the power-law tail derivation. -/
theorem stationaryDist_div_stirlingShifted_approx_tendsto_one {p : ℝ} (hp : p < 1) :
    Tendsto
      (fun d : ℕ ↦
        stationaryDist p d /
          ((Real.Gamma (1 / (1 - p) + 1) / (1 - p)) *
            (stirlingShiftedApprox (d : ℝ) /
              stirlingShiftedApprox (1 / (1 - p) + (d : ℝ) + 1))))
      atTop (𝓝 1) := by
  have hcont :=
    (Gamma_quotient_div_stirlingShifted_quotient_tendsto_one (1 / (1 - p) + 1)).comp
      tendsto_natCast_atTop_atTop
  refine hcont.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_ne : d ≠ 0 := by omega
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp
  have hxi_pos : 0 < 1 / (1 - p) + 1 := by positivity
  have hGxi_ne : Real.Gamma (1 / (1 - p) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hxi_pos).ne'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hda_pos : 0 < (d : ℝ) + (1 / (1 - p) + 1) := by positivity
  have hGda_ne : Real.Gamma ((d : ℝ) + (1 / (1 - p) + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos hda_pos).ne'
  have hsd_ne : stirlingShiftedApprox (d : ℝ) ≠ 0 := stirlingShiftedApprox_ne_zero hd_pos
  have hsda_ne : stirlingShiftedApprox ((d : ℝ) + (1 / (1 - p) + 1)) ≠ 0 :=
    stirlingShiftedApprox_ne_zero hda_pos
  have hadd : (d : ℝ) + (1 / (1 - p) + 1) = 1 / (1 - p) + (d : ℝ) + 1 := by ring
  rw [Function.comp_apply, stationaryDist_of_ne_zero p hd_ne, ← hadd]
  field_simp [h1p_pos.ne', hGxi_ne, hGda_ne, hsd_ne, hsda_ne]

/-- For `p < 1`, the shifted Stirling ratio still exhibits the exact power-law tail
`d ^ (-powerLawExponent p)` as `d → \infty`. -/
theorem stirlingShifted_quotient_div_rpow_tendsto_one {p : ℝ} (hp : p < 1) :
    Tendsto
      (fun d : ℕ ↦
        (stirlingShiftedApprox (d : ℝ) /
            stirlingShiftedApprox (1 / (1 - p) + (d : ℝ) + 1)) /
          (d : ℝ) ^ (-powerLawExponent p))
      atTop (𝓝 1) := by
  have hgam := tendsto_real_Gamma_nat_div_Gamma_add_mul_rpow 0 (1 / (1 - p) + 1)
  have hratio :=
    (Gamma_quotient_div_stirlingShifted_quotient_tendsto_one (1 / (1 - p) + 1)).comp
      tendsto_natCast_atTop_atTop
  have hdiv := hgam.div hratio one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hda_pos : 0 < (d : ℝ) + (1 / (1 - p) + 1) := by positivity
  have hGd_ne : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hGda_ne : Real.Gamma ((d : ℝ) + (1 / (1 - p) + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos hda_pos).ne'
  have hsd_ne : stirlingShiftedApprox (d : ℝ) ≠ 0 := stirlingShiftedApprox_ne_zero hd_pos
  have hsda_ne : stirlingShiftedApprox ((d : ℝ) + (1 / (1 - p) + 1)) ≠ 0 :=
    stirlingShiftedApprox_ne_zero hda_pos
  have hpow_ne : (d : ℝ) ^ (-powerLawExponent p) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hadd0 : (d : ℝ) + 0 = (d : ℝ) := add_zero _
  have hexp : (0 : ℝ) - (1 / (1 - p) + 1) = -powerLawExponent p := by
    rw [powerLawExponent_def]
    ring
  have hadd : (d : ℝ) + (1 / (1 - p) + 1) = 1 / (1 - p) + (d : ℝ) + 1 := by ring
  change (Real.Gamma ((d : ℝ) + 0) / Real.Gamma ((d : ℝ) + (1 / (1 - p) + 1)) /
        (d : ℝ) ^ ((0 : ℝ) - (1 / (1 - p) + 1))) /
      (Real.Gamma (d : ℝ) / Real.Gamma ((d : ℝ) + (1 / (1 - p) + 1)) /
        (stirlingShiftedApprox (d : ℝ) /
          stirlingShiftedApprox ((d : ℝ) + (1 / (1 - p) + 1)))) =
    (stirlingShiftedApprox (d : ℝ) / stirlingShiftedApprox (1 / (1 - p) + (d : ℝ) + 1)) /
      (d : ℝ) ^ (-powerLawExponent p)
  rw [hadd0, hexp, hadd]
  have heq :
      (Real.Gamma (d : ℝ) / Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) /
          (d : ℝ) ^ (-powerLawExponent p)) /
          (Real.Gamma (d : ℝ) / Real.Gamma (1 / (1 - p) + (d : ℝ) + 1) /
            (stirlingShiftedApprox (d : ℝ) /
              stirlingShiftedApprox (1 / (1 - p) + (d : ℝ) + 1))) =
        (stirlingShiftedApprox (d : ℝ) / stirlingShiftedApprox (1 / (1 - p) + (d : ℝ) + 1)) /
          (d : ℝ) ^ (-powerLawExponent p) := by
    rw [← hadd]
    field_simp [hGd_ne, hGda_ne, hsd_ne, hsda_ne, hpow_ne]
  exact heq

/-- Normalized power-law asymptotic of the shifted-Stirling distribution approximation: for `p < 1`,
dividing by `d ^ (-powerLawExponent p)` converges to the same prefactor
`\Gamma(1 / (1 - p) + 1) / (1 - p)` as `stationaryDist p d`. -/
theorem stirlingShifted_dist_div_rpow_tendsto {p : ℝ} (hp : p < 1) :
    Tendsto
      (fun d : ℕ ↦
        ((Real.Gamma (1 / (1 - p) + 1) / (1 - p)) *
            (stirlingShiftedApprox (d : ℝ) /
              stirlingShiftedApprox (1 / (1 - p) + (d : ℝ) + 1))) /
          (d : ℝ) ^ (-powerLawExponent p))
      atTop (𝓝 (Real.Gamma (1 / (1 - p) + 1) / (1 - p))) := by
  have hmul :=
    (tendsto_const_nhds (x := Real.Gamma (1 / (1 - p) + 1) / (1 - p))).mul
      (stirlingShifted_quotient_div_rpow_tendsto_one hp)
  rw [mul_one] at hmul
  refine hmul.congr fun d ↦ ?_
  ring

end Papers.arxiv_2608_09788
