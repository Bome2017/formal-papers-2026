module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian
   Zhou, "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes",
   arXiv:2605.06152 (v5), https://arxiv.org/abs/2605.06152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.SpecialFunctions.Log.SumExp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Absorption, Log-Sum-Exp, Softmax Collapse, and Cross-Entropy Gradients

This module formalizes the floating-point arithmetic, Log-Sum-Exp, Softmax Collapse, exact
cross-entropy calculus, and scalar Adam mitigation results from
"Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes" (`arXiv:2605.06152v5`)
under standard Lean axioms:

1. **Floating-point absorption error and numerical underflow**:
   - Radix-2 mantissa absorption threshold `FloatingPoint.machineEps p = 2 ^ (1 - p)`, IEEE-754
     `float32` ($p = 24$, $2^{-23} \in (1.19 \times 10^{-7}, 1.20 \times 10^{-7})$) and `float64`
     (`FloatingPoint.binary64MachineEps`, $p = 53$,
     $2^{-52} \in (2.22 \times 10^{-16}, 2.23 \times 10^{-16})$) enclosures.
   - Genuine radix-2 round-toward-zero binade truncation `truncBinade` proving absorption
     `truncBinade p (2 ^ e + b) = 2 ^ e` for `0 ≤ b < 2 ^ e * machineEps p`, alongside IEEE-754
     round-to-nearest ties-to-even `FloatingPoint.rnBinade` proving
     `rnBinade p (1 + δ) = 1` for `0 ≤ δ ≤ unitRoundoff p`.
   - Critical logit margin threshold `(p - 1) * ln 2` and exponent underflow threshold
     `2 ^ (-(p - 1 + 2 ^ (E - 1) - 2))` (`149 * ln 2` for `float32`).
2. **Log-Sum-Exp trick, Softmax Collapse derivation, and Cross-Entropy calculus**:
   - Exact Log-Sum-Exp identity `Finset.univ.logSumExp z = z m + log (∑ k, exp (z k - z m))`.
   - Direct derivation of Softmax Collapse (`Z = z r`) from genuine floating-point rounding
     (`rnLogSumExp` and `truncLogSumExp`), yielding zero computed loss (`scLoss = 0`), vanishing
     correct-class gradient (`scLogitGrad z r r = 0`), strictly positive incorrect-class gradients
     (`scLogitGrad z r k = exp (z k - z r) > 0`), and total gradient sum equal to residual mass
     `ε = ∑_{k ≠ r} ŷ_k`.
   - Cross-entropy loss `crossEntropyLoss y z = Finset.univ.logSumExp z - ∑ k, y k * z k`,
     equality with `-∑ k, y k * log (Finset.univ.softmax z k)` on unit-sum targets, Fréchet
     differentiability `hasFDerivAt_crossEntropyLoss` recovering `∇_z L = softmax z - y`, and
     exact zero-sum logit gradient conservation.
3. **Zero-sum projection and Adam spike calculation**:
   - Zero-sum logit-gradient projection `zeroSumProj`, Adam effective learning rate upper bound
     `η / (sqrt v + ε) ≤ η / ε`, and verified scalar Adam spike update enclosure
     (`≈ 4 × 10⁻⁴`).

## Main declarations

- `Papers.arxiv_2605_06152.float32Precision`,
  `Papers.arxiv_2605_06152.machineEps_float32_bounds`,
  `Papers.arxiv_2605_06152.binary64MachineEps_bounds`,
  `Papers.arxiv_2605_06152.IsAbsorptionError`,
  `Papers.arxiv_2605_06152.truncBinade`,
  `Papers.arxiv_2605_06152.truncBinade_one_add_eq_one_of_lt`,
  `Papers.arxiv_2605_06152.truncBinade_zpow_two_add_eq_self_of_lt`,
  `Papers.arxiv_2605_06152.logitMarginThreshold`,
  `Papers.arxiv_2605_06152.exp_sub_lt_machineEps_iff`,
  `Papers.arxiv_2605_06152.underflowBitShift`,
  `Papers.arxiv_2605_06152.underflowThreshold`,
  `Papers.arxiv_2605_06152.exp_sub_lt_underflowThreshold_iff`.
- `Papers.arxiv_2605_06152.logSumExp_eq_add_log_sum_exp_sub`,
  `Papers.arxiv_2605_06152.rnLogSumExp`,
  `Papers.arxiv_2605_06152.rnLogSumExp_eq_of_residualMass_le`,
  `Papers.arxiv_2605_06152.truncLogSumExp`,
  `Papers.arxiv_2605_06152.truncLogSumExp_eq_of_residualMass_lt`,
  `Papers.arxiv_2605_06152.scProb`, `Papers.arxiv_2605_06152.scLoss`,
  `Papers.arxiv_2605_06152.scLogitGrad`, `Papers.arxiv_2605_06152.residualMass`,
  `Papers.arxiv_2605_06152.scGradCoeff`.
- `Papers.arxiv_2605_06152.crossEntropyLoss`,
  `Papers.arxiv_2605_06152.crossEntropyLoss_eq_neg_sum_mul_log_softmax`,
  `Papers.arxiv_2605_06152.hasFDerivAt_logSumExp`,
  `Papers.arxiv_2605_06152.hasFDerivAt_crossEntropyLoss`,
  `Papers.arxiv_2605_06152.sum_exactLogitGrad_eq_zero`.
- `Papers.arxiv_2605_06152.zeroSumProj`, `Papers.arxiv_2605_06152.sum_zeroSumProj_eq_zero`,
  `Papers.arxiv_2605_06152.adamEffLR`, `Papers.arxiv_2605_06152.adamEffLR_le_div`,
  `Papers.arxiv_2605_06152.adamStep`, `Papers.arxiv_2605_06152.adamStep_spike_example_bounds`.

## Source correspondence

- Section 3.1, Definition 3.1 (Absorption Error) and lines 354–360, Section 4.2 line 678:
  `float32Precision`, `machineEps_float32`, `machineEps_float32_bounds`,
  `binary64MachineEps_bounds`, `IsAbsorptionError`, `truncBinade`,
  `truncBinade_one_add_eq_one_of_lt`, `truncBinade_zpow_two_add_eq_self_of_lt`.
- Section 3.1, Equation (1) and lines 363–370: `logitMarginThreshold`,
  `exp_sub_lt_machineEps_iff`, `logSumExp_eq_add_log_sum_exp_sub`, `rnLogSumExp`,
  `rnLogSumExp_eq_of_residualMass_le`, `truncLogSumExp`, `truncLogSumExp_eq_of_residualMass_lt`.
- Section 3.1, Definition 3.2 (Softmax Collapse) and Equation (2): `scProb`, `scLoss`,
  `scLoss_eq_zero`, `scLogitGrad`, `scLogitGrad_self`, `scLogitGrad_of_ne`,
  `scLogitGrad_pos_of_ne`, `scLogitGrad_ne_zero_of_ne`, `residualMass`, `scGradCoeff`.
- Section 3.2, Equation (4) and Appendix C.1.2: `crossEntropyLoss`, `hasFDerivAt_crossEntropyLoss`,
  `sum_exactLogitGrad_eq_zero`.
- Section 4.1 (lines 576–601) and Section 4.2 (lines 691–694): `zeroSumProj`,
  `sum_zeroSumProj_eq_zero`, `adamEffLR`, `adamEffLR_le_div`, `adamFirstMoment_spike_example`,
  `adamSecondMoment_spike_example_bounds`, `adamStep_spike_example_bounds`.
- Appendix A.1.4, Equation (11) and lines 944–960: `underflowBitShift`,
  `underflowBitShift_float32`, `underflowThreshold`, `exp_sub_lt_underflowThreshold_iff`.
-/

public section

namespace Papers.arxiv_2605_06152

/-! ### 1. Floating-Point Absorption Error, Binade Truncation, and Numerical Underflow -/

/-- Significand precision `p = 24` of IEEE-754 single precision (`float32`). -/
def float32Precision : ℕ := 24

theorem float32Precision_def : float32Precision = 24 := by rfl

/-- For `float32` (`p = 24`), the absorption threshold `FloatingPoint.machineEps 24` is
`2 ^ (-23)`. -/
theorem machineEps_float32 :
    FloatingPoint.machineEps float32Precision = (2 : ℝ) ^ (-23 : ℤ) := by
  rw [float32Precision_def, FloatingPoint.machineEps_def]; norm_num

/-- Tight decimal bounds `1.19 × 10⁻⁷ < 2⁻²³ < 1.20 × 10⁻⁷` for the `float32` absorption
threshold. -/
theorem machineEps_float32_bounds :
    (1.19 : ℝ) * 10 ^ (-7 : ℤ) < FloatingPoint.machineEps float32Precision ∧
      FloatingPoint.machineEps float32Precision < (1.20 : ℝ) * 10 ^ (-7 : ℤ) := by
  rw [machineEps_float32]; norm_num

/-- Tight decimal bounds `2.22 × 10⁻¹⁶ < 2⁻⁵² < 2.23 × 10⁻¹⁶` for the `float64` absorption
threshold `FloatingPoint.binary64MachineEps`. -/
theorem binary64MachineEps_bounds :
    (2.22 : ℝ) * 10 ^ (-16 : ℤ) < FloatingPoint.binary64MachineEps ∧
      FloatingPoint.binary64MachineEps < (2.23 : ℝ) * 10 ^ (-16 : ℤ) := by
  rw [FloatingPoint.binary64MachineEps_eq]; norm_num

/-- Floating-point absorption error condition for adding two nonzero numbers `a` and `b` with
`|b| ≤ |a|` at precision `p`: `|b| / |a| < FloatingPoint.machineEps p = 2 ^ (1 - p)`. -/
def IsAbsorptionError (p : ℕ) (a b : ℝ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ |b| ≤ |a| ∧ |b| / |a| < FloatingPoint.machineEps p

theorem isAbsorptionError_def (p : ℕ) (a b : ℝ) :
    IsAbsorptionError p a b =
      (a ≠ 0 ∧ b ≠ 0 ∧ |b| ≤ |a| ∧ |b| / |a| < FloatingPoint.machineEps p) := by rfl

@[simp, grind =]
theorem isAbsorptionError_iff (p : ℕ) (a b : ℝ) :
    IsAbsorptionError p a b ↔
      a ≠ 0 ∧ b ≠ 0 ∧ |b| ≤ |a| ∧ |b| / |a| < FloatingPoint.machineEps p := by rfl

/-- Radix-2 precision-`p` binade truncation (round toward zero): maps `0` to `0`, positive `x` to
`⌊x / binadeUlp p x⌋ * binadeUlp p x`, and negative `x` to `⌈x / binadeUlp p x⌉ * binadeUlp p x`. -/
noncomputable def truncBinade (p : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0
  else if 0 ≤ x then (⌊x / FloatingPoint.binadeUlp p x⌋ : ℝ) * FloatingPoint.binadeUlp p x
  else (⌈x / FloatingPoint.binadeUlp p x⌉ : ℝ) * FloatingPoint.binadeUlp p x

theorem truncBinade_def (p : ℕ) (x : ℝ) :
    truncBinade p x =
      if x = 0 then 0
      else if 0 ≤ x then (⌊x / FloatingPoint.binadeUlp p x⌋ : ℝ) * FloatingPoint.binadeUlp p x
      else (⌈x / FloatingPoint.binadeUlp p x⌉ : ℝ) * FloatingPoint.binadeUlp p x := by
  rfl

@[simp, grind =]
theorem truncBinade_zero (p : ℕ) : truncBinade p 0 = 0 := by
  simp [truncBinade_def]

/-- Scaling invariance of `truncBinade` by powers of two:
`truncBinade p (x * 2 ^ k) = truncBinade p x * 2 ^ k`. -/
theorem truncBinade_mul_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    truncBinade p (x * (2 : ℝ) ^ k) = truncBinade p x * (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  by_cases hx : x = 0
  · simp [hx]
  · have hxk : x * (2 : ℝ) ^ k ≠ 0 := mul_ne_zero hx hkpos.ne'
    have hsign : (0 ≤ x * (2 : ℝ) ^ k) ↔ (0 ≤ x) := mul_nonneg_iff_of_pos_right hkpos
    by_cases hnn : 0 ≤ x
    · have hnnk : 0 ≤ x * (2 : ℝ) ^ k := hsign.mpr hnn
      simp only [truncBinade_def, hxk, hx, hnnk, hnn, ↓reduceIte,
        FloatingPoint.binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne', mul_assoc]
    · have hnnk : ¬ 0 ≤ x * (2 : ℝ) ^ k := fun h ↦ hnn (hsign.mp h)
      simp only [truncBinade_def, hxk, hx, hnnk, hnn, ↓reduceIte,
        FloatingPoint.binadeUlp_mul_zpow_two, mul_div_mul_right _ _ hkpos.ne', mul_assoc]

/-- Under radix-2 precision-`p` truncation (`1 ≤ p`), any nonnegative increment `δ < 2 ^ (1 - p)`
is absorbed into `1`: `truncBinade p (1 + δ) = 1`. -/
theorem truncBinade_one_add_eq_one_of_lt {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (h0 : 0 ≤ δ) (hδ : δ < FloatingPoint.machineEps p) :
    truncBinade p (1 + δ) = 1 := by
  have h1pos : 0 < 1 + δ := by linarith
  have hlt1 : δ < 1 := lt_of_lt_of_le hδ (FloatingPoint.machineEps_le_one hp)
  have heps_pos : 0 < FloatingPoint.machineEps p := FloatingPoint.machineEps_pos p
  have hexp : FloatingPoint.binadeExponent (1 + δ) = 0 := by
    rw [FloatingPoint.binadeExponent_eq_iff h1pos.ne', abs_of_pos h1pos]
    norm_num
    constructor <;> linarith
  have hulp : FloatingPoint.binadeUlp p (1 + δ) = FloatingPoint.machineEps p := by
    rw [FloatingPoint.binadeUlp_of_ne_zero p h1pos.ne', hexp, zero_add,
      FloatingPoint.machineEps_def]
  have hpow_mul : ((2 ^ (p - 1) : ℤ) : ℝ) * FloatingPoint.machineEps p = 1 := by
    rw [FloatingPoint.machineEps_def]
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    push_cast
    rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hdiv : (1 + δ) / FloatingPoint.machineEps p =
      ((2 ^ (p - 1) : ℤ) : ℝ) + δ / FloatingPoint.machineEps p := by
    rw [add_div]
    congr 1
    rw [div_eq_iff heps_pos.ne', hpow_mul]
  have hfrac_nn : 0 ≤ δ / FloatingPoint.machineEps p := div_nonneg h0 heps_pos.le
  have hfrac_lt : δ / FloatingPoint.machineEps p < 1 := (div_lt_one heps_pos).mpr hδ
  have hfloor : ⌊(1 + δ) / FloatingPoint.machineEps p⌋ = (2 ^ (p - 1) : ℤ) := by
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> linarith
  simp only [truncBinade_def, h1pos.ne', h1pos.le, ↓reduceIte, hulp, hfloor, hpow_mul]

/-- Under radix-2 precision-`p` truncation (`1 ≤ p`), adding a positive `b` satisfying
`IsAbsorptionError p (2 ^ e) b` (i.e. `b / 2 ^ e < 2 ^ (1 - p)`) absorbs `b` into `2 ^ e`:
`truncBinade p (2 ^ e + b) = 2 ^ e`. -/
theorem truncBinade_zpow_two_add_eq_self_of_lt {p : ℕ} (hp : 1 ≤ p) (e : ℤ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b / (2 : ℝ) ^ e < FloatingPoint.machineEps p) :
    truncBinade p ((2 : ℝ) ^ e + b) = (2 : ℝ) ^ e := by
  have hepos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  rw [show (2 : ℝ) ^ e + b = (1 + b / (2 : ℝ) ^ e) * (2 : ℝ) ^ e by field_simp [hepos.ne'],
    truncBinade_mul_zpow_two,
    truncBinade_one_add_eq_one_of_lt hp (div_nonneg hb0 hepos.le) hb, one_mul]

/-- Critical logit margin threshold `(p - 1) * ln 2` above which `exp(z_k - z_m)` falls below the
mantissa absorption threshold `FloatingPoint.machineEps p = 2 ^ (1 - p)`. -/
noncomputable def logitMarginThreshold (p : ℕ) : ℝ := ((p : ℝ) - 1) * Real.log 2

theorem logitMarginThreshold_def (p : ℕ) :
    logitMarginThreshold p = ((p : ℝ) - 1) * Real.log 2 := by rfl

/-- Exponential identity `exp(-logitMarginThreshold p) = FloatingPoint.machineEps p`. -/
theorem exp_neg_logitMarginThreshold (p : ℕ) :
    Real.exp (-logitMarginThreshold p) = FloatingPoint.machineEps p := by
  rw [logitMarginThreshold_def, FloatingPoint.machineEps_def]
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_intCast (2 : ℝ) (1 - (p : ℤ)), Real.rpow_def_of_pos h2]
  push_cast
  congr 1
  ring

/-- The shifted exponential `exp(zk - zm)` is strictly below `FloatingPoint.machineEps p` if and
only if the logit margin `zm - zk` exceeds `logitMarginThreshold p = (p - 1) * ln 2`. -/
theorem exp_sub_lt_machineEps_iff (p : ℕ) (zm zk : ℝ) :
    Real.exp (zk - zm) < FloatingPoint.machineEps p ↔ logitMarginThreshold p < zm - zk := by
  rw [← exp_neg_logitMarginThreshold p, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- Under IEEE-754 round-to-nearest ties-to-even, `exp(zk - zm) ≤ FloatingPoint.unitRoundoff p`
if and only if `p * ln 2 ≤ zm - zk`. -/
theorem exp_sub_le_unitRoundoff_iff (p : ℕ) (zm zk : ℝ) :
    Real.exp (zk - zm) ≤ FloatingPoint.unitRoundoff p ↔ (p : ℝ) * Real.log 2 ≤ zm - zk := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hexp : Real.exp (-((p : ℝ) * Real.log 2)) = FloatingPoint.unitRoundoff p := by
    rw [FloatingPoint.unitRoundoff_def, ← Real.rpow_intCast (2 : ℝ) (-(p : ℤ)),
      Real.rpow_def_of_pos h2]
    push_cast
    congr 1
    ring
  rw [← hexp, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Exponent bit-shift `p - 1 + 2 ^ (E - 1) - 2` governing floating-point underflow of
`exp(z_min - z_max)` for a format with `p` mantissa bits and `E` exponent bits. -/
def underflowBitShift (p E : ℕ) : ℕ := p - 1 + 2 ^ (E - 1) - 2

theorem underflowBitShift_def (p E : ℕ) :
    underflowBitShift p E = p - 1 + 2 ^ (E - 1) - 2 := by rfl

/-- For IEEE-754 `float32` (`p = 24` mantissa bits, `E = 8` exponent bits), the underflow
bit-shift is `24 - 1 + 2 ^ 7 - 2 = 149`. -/
theorem underflowBitShift_float32 : underflowBitShift 24 8 = 149 := by
  decide

/-- Numerical underflow threshold `2 ^ (-(p - 1 + 2 ^ (E - 1) - 2))` for `p` mantissa bits and
`E` exponent bits. -/
noncomputable def underflowThreshold (p E : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(underflowBitShift p E : ℤ))

theorem underflowThreshold_def (p E : ℕ) :
    underflowThreshold p E = (2 : ℝ) ^ (-(underflowBitShift p E : ℤ)) := by rfl

/-- `underflowThreshold p E` is strictly positive. -/
theorem underflowThreshold_pos (p E : ℕ) : 0 < underflowThreshold p E := by
  rw [underflowThreshold_def]; positivity

/-- Numerical underflow cutoff: `exp(zmin - zmax) < 2 ^ (-(p - 1 + 2 ^ (E - 1) - 2))` if and only
if `(p - 1 + 2 ^ (E - 1) - 2) * ln 2 < zmax - zmin`. -/
theorem exp_sub_lt_underflowThreshold_iff (p E : ℕ) (zmax zmin : ℝ) :
    Real.exp (zmin - zmax) < underflowThreshold p E ↔
      (underflowBitShift p E : ℝ) * Real.log 2 < zmax - zmin := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hexp : Real.exp (-((underflowBitShift p E : ℝ) * Real.log 2)) =
      underflowThreshold p E := by
    rw [underflowThreshold_def, ← Real.rpow_intCast (2 : ℝ) (-(underflowBitShift p E : ℤ)),
      Real.rpow_def_of_pos h2]
    push_cast
    congr 1
    ring
  rw [← hexp, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-! ### 2. Log-Sum-Exp, Rounded Softmax Collapse, and Exact Cross-Entropy Calculus -/

/-- **Log-Sum-Exp shift identity** on canonical `Finset.logSumExp`: for any anchor index `m : Fin K`
(in particular `z m = max_k z k`),
`Finset.univ.logSumExp z = z m + Real.log (∑ k, Real.exp (z k - z m))`. -/
theorem logSumExp_eq_add_log_sum_exp_sub {K : ℕ} [NeZero K] (z : Fin K → ℝ) (m : Fin K) :
    Finset.univ.logSumExp z = z m + Real.log (∑ k : Fin K, Real.exp (z k - z m)) := by
  rw [Finset.logSumExp_def]
  exact Finset.log_sum_exp_eq_add_log_sum_exp_sub Finset.univ Finset.univ_nonempty z (z m)

/-- Softmax probability `ŷ_k = exp(z_k - z_r)` under Softmax Collapse, where mantissa absorption
in the Log-Sum-Exp denominator yields `Z = z_r` for the correct class `r`. -/
noncomputable def scProb {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) : ℝ :=
  Real.exp (z k - z r)

theorem scProb_def {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) :
    scProb z r k = Real.exp (z k - z r) := by rfl

@[simp, grind =]
theorem scProb_self {K : ℕ} (z : Fin K → ℝ) (r : Fin K) : scProb z r r = 1 := by
  rw [scProb_def, sub_self, Real.exp_zero]

/-- Under Softmax Collapse, every class probability `scProb z r k = exp(z_k - z_r)` is strictly
positive. -/
theorem scProb_pos {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) : 0 < scProb z r k :=
  Real.exp_pos _

/-- Residual probability mass `ε = ∑_{k ≠ r} ŷ_k` assigned to incorrect classes `k ≠ r`. -/
noncomputable def residualMass {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) : ℝ :=
  ∑ k ∈ Finset.univ.erase r, yHat k

theorem residualMass_def {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) :
    residualMass yHat r = ∑ k ∈ Finset.univ.erase r, yHat k := by rfl

/-- If `K ≥ 2` and `yHat k > 0` for all `k ≠ r`, then `residualMass yHat r > 0`. -/
theorem residualMass_pos_of_pos {K : ℕ} (hK : 2 ≤ K) (yHat : Fin K → ℝ) (r : Fin K)
    (hpos : ∀ k ≠ r, 0 < yHat k) : 0 < residualMass yHat r := by
  rw [residualMass_def]
  have hcard : 0 < (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  exact Finset.sum_pos (fun k hk ↦ hpos k (Finset.ne_of_mem_erase hk))
    (Finset.card_pos.mp hcard)

/-- Splitting the shifted exponential sum around anchor `r` into
`1 + residualMass (scProb z r) r`. -/
private lemma sum_exp_sub_eq_one_add_residualMass {K : ℕ} (z : Fin K → ℝ) (r : Fin K) :
    (∑ k : Fin K, Real.exp (z k - z r)) = 1 + residualMass (scProb z r) r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), sub_self, Real.exp_zero, residualMass_def]
  rfl

/-- Log-Sum-Exp denominator evaluated with IEEE-754 round-to-nearest ties-to-even
(`FloatingPoint.rnBinade`) applied to the shifted exponential sum `∑ k, exp (z k - z r)`. -/
noncomputable def rnLogSumExp {K : ℕ} (p : ℕ) (z : Fin K → ℝ) (r : Fin K) : ℝ :=
  z r + Real.log (FloatingPoint.rnBinade p (∑ k : Fin K, Real.exp (z k - z r)))

theorem rnLogSumExp_def {K : ℕ} (p : ℕ) (z : Fin K → ℝ) (r : Fin K) :
    rnLogSumExp p z r =
      z r + Real.log (FloatingPoint.rnBinade p (∑ k : Fin K, Real.exp (z k - z r))) := by rfl

/-- **Derivation of Softmax Collapse under IEEE-754 round-to-nearest**: for `2 ≤ p`, whenever
the total incorrect-class residual mass `∑_{k ≠ r} exp(z_k - z_r)` does not exceed
`FloatingPoint.unitRoundoff p = 2 ^ (-p)`, the rounded Log-Sum-Exp denominator collapses exactly
to `z r`. -/
theorem rnLogSumExp_eq_of_residualMass_le {K : ℕ} {p : ℕ} (hp : 2 ≤ p) (z : Fin K → ℝ)
    (r : Fin K) (hε : residualMass (scProb z r) r ≤ FloatingPoint.unitRoundoff p) :
    rnLogSumExp p z r = z r := by
  rw [rnLogSumExp_def, sum_exp_sub_eq_one_add_residualMass]
  have hnn : 0 ≤ residualMass (scProb z r) r :=
    Finset.sum_nonneg fun k _ ↦ (scProb_pos z r k).le
  rw [FloatingPoint.rnBinade_one_add_eq_one_of_le hp hnn hε, Real.log_one, add_zero]

/-- Log-Sum-Exp denominator evaluated with radix-2 binade truncation (`truncBinade`) applied to
the shifted exponential sum `∑ k, exp (z k - z r)`. -/
noncomputable def truncLogSumExp {K : ℕ} (p : ℕ) (z : Fin K → ℝ) (r : Fin K) : ℝ :=
  z r + Real.log (truncBinade p (∑ k : Fin K, Real.exp (z k - z r)))

theorem truncLogSumExp_def {K : ℕ} (p : ℕ) (z : Fin K → ℝ) (r : Fin K) :
    truncLogSumExp p z r =
      z r + Real.log (truncBinade p (∑ k : Fin K, Real.exp (z k - z r))) := by rfl

/-- **Derivation of Softmax Collapse under radix-2 truncation**: for `1 ≤ p`, whenever the total
incorrect-class residual mass `∑_{k ≠ r} exp(z_k - z_r)` is strictly less than
`FloatingPoint.machineEps p = 2 ^ (1 - p)`, the truncated Log-Sum-Exp denominator collapses
exactly to `z r`. -/
theorem truncLogSumExp_eq_of_residualMass_lt {K : ℕ} {p : ℕ} (hp : 1 ≤ p) (z : Fin K → ℝ)
    (r : Fin K) (hε : residualMass (scProb z r) r < FloatingPoint.machineEps p) :
    truncLogSumExp p z r = z r := by
  rw [truncLogSumExp_def, sum_exp_sub_eq_one_add_residualMass]
  have hnn : 0 ≤ residualMass (scProb z r) r :=
    Finset.sum_nonneg fun k _ ↦ (scProb_pos z r k).le
  rw [truncBinade_one_add_eq_one_of_lt hp hnn hε, Real.log_one, add_zero]

/-- Sequential floating-point fold of a list of nonnegative terms onto `1`: if every term `x`
satisfies `round (1 + x) = 1`, the sequential sum stays identically `1`. This explains how the
per-class logit margin condition `z_r - max_{k ≠ r} z_k > (p - 1) ln 2` absorbs every term in
sequential accumulation. -/
theorem foldl_round_add_eq_one (round : ℝ → ℝ) (xs : List ℝ)
    (habs : ∀ x ∈ xs, round (1 + x) = 1) :
    xs.foldl (fun acc x ↦ round (acc + x)) 1 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [habs x List.mem_cons_self]
    exact ih fun y hy ↦ habs y (List.mem_cons_of_mem x hy)

/-- Cross-entropy loss `-log(ŷ_r)` evaluated in the Softmax Collapse regime (`Z = z_r`). -/
noncomputable def scLoss {K : ℕ} (z : Fin K → ℝ) (r : Fin K) : ℝ :=
  -Real.log (scProb z r r)

theorem scLoss_def {K : ℕ} (z : Fin K → ℝ) (r : Fin K) :
    scLoss z r = -Real.log (scProb z r r) := by rfl

/-- Under Softmax Collapse (`Z = z_r`), the evaluated cross-entropy loss `-log(ŷ_r)` is zero. -/
@[simp, grind =]
theorem scLoss_eq_zero {K : ℕ} (z : Fin K → ℝ) (r : Fin K) : scLoss z r = 0 := by
  rw [scLoss_def, scProb_self, Real.log_one, neg_zero]

/-- Logit gradient `g_k = ŷ_k - y_k` evaluated under Softmax Collapse (`Z = z_r`), using Mathlib's
canonical one-hot vector `Pi.single r 1`. -/
noncomputable def scLogitGrad {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) : ℝ :=
  scProb z r k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k

theorem scLogitGrad_def {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) :
    scLogitGrad z r k = scProb z r k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k := by rfl

/-- **Softmax Collapse correct-class gradient vanishing**: under absorption error (`Z = z_r`),
the logit gradient for the correct class `r` is strictly zero:
`g_r = e^{z_r - z_r} - 1 = 0`. -/
@[simp, grind =]
theorem scLogitGrad_self {K : ℕ} (z : Fin K → ℝ) (r : Fin K) :
    scLogitGrad z r r = 0 := by
  rw [scLogitGrad_def, scProb_self, Pi.single_eq_same, sub_self]

/-- Under Softmax Collapse (`Z = z_r`), the logit gradient for any incorrect class `k ≠ r` is
`g_k = exp(z_k - z_r)`. -/
theorem scLogitGrad_of_ne {K : ℕ} (z : Fin K → ℝ) {r k : Fin K} (hkr : k ≠ r) :
    scLogitGrad z r k = Real.exp (z k - z r) := by
  rw [scLogitGrad_def, scProb_def, Pi.single_eq_of_ne hkr, sub_zero]

/-- Under Softmax Collapse, the logit gradient for every incorrect class `k ≠ r` is strictly
positive (`g_k > 0`). -/
theorem scLogitGrad_pos_of_ne {K : ℕ} (z : Fin K → ℝ) {r k : Fin K} (hkr : k ≠ r) :
    0 < scLogitGrad z r k := by
  rw [scLogitGrad_of_ne z hkr]
  exact Real.exp_pos _

/-- Under Softmax Collapse, the logit gradient for every incorrect class `k ≠ r` is non-zero. -/
theorem scLogitGrad_ne_zero_of_ne {K : ℕ} (z : Fin K → ℝ) {r k : Fin K} (hkr : k ≠ r) :
    scLogitGrad z r k ≠ 0 :=
  (scLogitGrad_pos_of_ne z hkr).ne'

/-- Under Softmax Collapse, the sum of all logit gradients equals the residual probability mass
`ε = ∑_{k ≠ r} exp(z_k - z_r)`, breaking the zero-sum constraint. -/
theorem sum_scLogitGrad_eq_residualMass {K : ℕ} (z : Fin K → ℝ) (r : Fin K) :
    ∑ k : Fin K, scLogitGrad z r k = residualMass (scProb z r) r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), scLogitGrad_self, zero_add,
    residualMass_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [scLogitGrad_of_ne z (Finset.ne_of_mem_erase hk), scProb_def]

/-- Softmax Collapse logit-gradient coefficient `0` for `k = r` and `ŷ_k` for `k ≠ r`. -/
def scGradCoeff {K : ℕ} (yHat : Fin K → ℝ) (r k : Fin K) : ℝ :=
  if k = r then 0 else yHat k

theorem scGradCoeff_def {K : ℕ} (yHat : Fin K → ℝ) (r k : Fin K) :
    scGradCoeff yHat r k = if k = r then 0 else yHat k := by rfl

@[simp, grind =]
theorem scGradCoeff_self {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) :
    scGradCoeff yHat r r = 0 := by
  simp [scGradCoeff_def]

theorem scGradCoeff_of_ne {K : ℕ} (yHat : Fin K → ℝ) {r k : Fin K} (hkr : k ≠ r) :
    scGradCoeff yHat r k = yHat k := by
  simp [scGradCoeff_def, hkr]

/-- When `yHat = scProb z r`, `scGradCoeff` agrees identically with `scLogitGrad z r`. -/
theorem scGradCoeff_scProb_eq_scLogitGrad {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) :
    scGradCoeff (scProb z r) r k = scLogitGrad z r k := by
  by_cases hkr : k = r
  · subst hkr; simp
  · rw [scGradCoeff_of_ne _ hkr, scLogitGrad_of_ne z hkr, scProb_def]

/-- The sum of Softmax Collapse gradient coefficients equals `residualMass yHat r`. -/
@[simp, grind =]
theorem sum_scGradCoeff_eq_residualMass {K : ℕ} (yHat : Fin K → ℝ) (r : Fin K) :
    ∑ k : Fin K, scGradCoeff yHat r k = residualMass yHat r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), scGradCoeff_self, zero_add,
    residualMass_def]
  exact Finset.sum_congr rfl fun k hk ↦ scGradCoeff_of_ne yHat (Finset.ne_of_mem_erase hk)

/-- Cross-entropy loss `L(z, y) = Finset.univ.logSumExp z - ∑ k, y k * z k` for target
distribution `y : Fin K → ℝ` and logit vector `z : Fin K → ℝ`. -/
noncomputable def crossEntropyLoss {K : ℕ} (y z : Fin K → ℝ) : ℝ :=
  Finset.univ.logSumExp z - ∑ k : Fin K, y k * z k

theorem crossEntropyLoss_def {K : ℕ} (y z : Fin K → ℝ) :
    crossEntropyLoss y z = Finset.univ.logSumExp z - ∑ k : Fin K, y k * z k := by rfl

/-- For any target `y` with `∑ k, y k = 1`, `crossEntropyLoss y z` equals the standard
cross-entropy `-∑ k, y k * Real.log (Finset.univ.softmax z k)`. -/
theorem crossEntropyLoss_eq_neg_sum_mul_log_softmax {K : ℕ} [NeZero K]
    {y : Fin K → ℝ} (hy : ∑ k : Fin K, y k = 1) (z : Fin K → ℝ) :
    crossEntropyLoss y z = -∑ k : Fin K, y k * Real.log (Finset.univ.softmax z k) := by
  have hlog : ∀ k : Fin K,
      y k * Real.log (Finset.univ.softmax z k) =
        y k * z k - y k * Finset.univ.logSumExp z := by
    intro k
    rw [Finset.log_softmax Finset.univ_nonempty z k, mul_sub]
  simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul, crossEntropyLoss_def]
  ring

/-- For a one-hot label `Pi.single r 1`, `crossEntropyLoss (Pi.single r 1) z` equals
`-Real.log (Finset.univ.softmax z r)`. -/
theorem crossEntropyLoss_oneHot_eq_neg_log_softmax {K : ℕ} [NeZero K]
    (r : Fin K) (z : Fin K → ℝ) :
    crossEntropyLoss (Pi.single r (1 : ℝ)) z = -Real.log (Finset.univ.softmax z r) := by
  have hsum : ∑ k : Fin K, (Pi.single r (1 : ℝ) : Fin K → ℝ) k = 1 := by simp
  rw [crossEntropyLoss_eq_neg_sum_mul_log_softmax hsum]
  simp [Pi.single_apply]

/-- Exact cross-entropy logit gradient `g_k = Finset.univ.softmax z k - Pi.single r 1 k`. -/
noncomputable def exactLogitGrad {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) : ℝ :=
  Finset.univ.softmax z k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k

theorem exactLogitGrad_def {K : ℕ} (z : Fin K → ℝ) (r k : Fin K) :
    exactLogitGrad z r k = Finset.univ.softmax z k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k := by rfl

/-- Exact logit gradients satisfy the strict zero-sum constraint `∑ k, (ŷ_k - y_k) = 0`. -/
theorem sum_exactLogitGrad_eq_zero {K : ℕ} [NeZero K] (z : Fin K → ℝ) (r : Fin K) :
    ∑ k : Fin K, exactLogitGrad z r k = 0 := by
  simp_rw [exactLogitGrad_def, Finset.sum_sub_distrib,
    Finset.sum_softmax Finset.univ_nonempty z]
  simp

/-- Fréchet derivative of `Finset.univ.logSumExp : (Fin K → ℝ) → ℝ`: at any logit vector `z`,
`D (logSumExp) z v = ∑ k, Finset.univ.softmax z k * v k`. -/
theorem hasFDerivAt_logSumExp {K : ℕ} [NeZero K] (z : Fin K → ℝ) :
    HasFDerivAt (fun x : Fin K → ℝ ↦ Finset.univ.logSumExp x)
      (∑ k : Fin K,
        Finset.univ.softmax z k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
  have hsum_pos : 0 < ∑ k : Fin K, Real.exp (z k) :=
    Finset.sum_exp_pos Finset.univ_nonempty z
  have hexp_sum : HasFDerivAt (fun x : Fin K → ℝ ↦ ∑ k : Fin K, Real.exp (x k))
      (∑ k : Fin K,
        Real.exp (z k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasFDerivAt (fun x : Fin K → ℝ ↦ Real.exp (x k))
          (Real.exp (z k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
      intro k _
      have hproj : HasFDerivAt (fun x : Fin K → ℝ ↦ x k)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt
      exact hproj.exp
    simpa using HasFDerivAt.fun_sum hterm
  have hlog : HasFDerivAt (fun x : Fin K → ℝ ↦ Real.log (∑ k : Fin K, Real.exp (x k)))
      ((∑ k : Fin K, Real.exp (z k))⁻¹ •
        ∑ k : Fin K,
          Real.exp (z k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z :=
    hexp_sum.log hsum_pos.ne'
  refine hlog.congr_fderiv ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, Finset.softmax_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Fréchet derivative of `crossEntropyLoss y : (Fin K → ℝ) → ℝ`: at any logit vector `z`,
`D (crossEntropyLoss y) z v = ∑ k, (Finset.univ.softmax z k - y k) * v k`. -/
theorem hasFDerivAt_crossEntropyLoss {K : ℕ} [NeZero K] (y z : Fin K → ℝ) :
    HasFDerivAt (crossEntropyLoss y)
      (∑ k : Fin K,
        (Finset.univ.softmax z k - y k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
  have hlin : HasFDerivAt (fun x : Fin K → ℝ ↦ ∑ k : Fin K, y k * x k)
      (∑ k : Fin K,
        y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasFDerivAt (fun x : Fin K → ℝ ↦ y k * x k)
          (y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
      intro k _
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt).const_mul
        (y k)
    simpa using HasFDerivAt.fun_sum hterm
  have hsub := (hasFDerivAt_logSumExp z).sub hlin
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The `k`-th partial derivative of `crossEntropyLoss (Pi.single r 1)` at `z` equals
`exactLogitGrad z r k = Finset.univ.softmax z k - Pi.single r 1 k`. -/
theorem fderiv_crossEntropyLoss_oneHot_single {K : ℕ} [NeZero K]
    (r : Fin K) (z : Fin K → ℝ) (k : Fin K) :
    fderiv ℝ (crossEntropyLoss (Pi.single r (1 : ℝ))) z (Pi.single k 1) =
      exactLogitGrad z r k := by
  rw [(hasFDerivAt_crossEntropyLoss (Pi.single r (1 : ℝ)) z).fderiv]
  simp [exactLogitGrad_def, Pi.single_apply]

/-! ### 3. Zero-Sum Logit Projection and Scalar Adam Spike Estimates (Sections 4.1–4.2) -/

/-- Zero-sum logit-gradient projection `g_k ↦ g_k - K⁻¹ * ∑ j, g_j` restoring the zero-sum
constraint on every sample. -/
noncomputable def zeroSumProj {K : ℕ} (g : Fin K → ℝ) (k : Fin K) : ℝ :=
  g k - (K : ℝ)⁻¹ * ∑ j : Fin K, g j

theorem zeroSumProj_def {K : ℕ} (g : Fin K → ℝ) (k : Fin K) :
    zeroSumProj g k = g k - (K : ℝ)⁻¹ * ∑ j : Fin K, g j := by rfl

/-- The projected logit gradient `zeroSumProj g` sums to zero across all `K` classes. -/
theorem sum_zeroSumProj_eq_zero {K : ℕ} [NeZero K] (g : Fin K → ℝ) :
    ∑ k : Fin K, zeroSumProj g k = 0 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp_rw [zeroSumProj_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hK, one_mul, sub_self]

/-- Replacing the logit gradient by `zeroSumProj g` restores the zero-sum constraint on classifier
weight updates: `∑ k, zeroSumProj g k • h = 0`. -/
theorem sum_zeroSumProj_smul_eq_zero {K : ℕ} [NeZero K]
    {E : Type*} [AddCommGroup E] [Module ℝ E] (g : Fin K → ℝ) (h : E) :
    ∑ k : Fin K, zeroSumProj g k • h = 0 := by
  rw [← Finset.sum_smul, sum_zeroSumProj_eq_zero, zero_smul]

/-- Adam effective learning rate `η / (sqrt v + ε)` for global learning rate `η`, second-moment
estimate `v`, and stabilizer `ε`. -/
noncomputable def adamEffLR (η v ε : ℝ) : ℝ :=
  η / (Real.sqrt v + ε)

theorem adamEffLR_def (η v ε : ℝ) :
    adamEffLR η v ε = η / (Real.sqrt v + ε) := by rfl

/-- The Adam effective learning rate `η / (sqrt v + ε)` is bounded above by its theoretical
maximum `η / ε` whenever `0 ≤ η` and `0 < ε`. -/
theorem adamEffLR_le_div {η v ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) :
    adamEffLR η v ε ≤ η / ε := by
  rw [adamEffLR_def]
  exact div_le_div_of_nonneg_left hη hε (by linarith [Real.sqrt_nonneg v])

@[simp, grind =]
theorem adamEffLR_zero_right (η ε : ℝ) : adamEffLR η 0 ε = η / ε := by
  rw [adamEffLR_def, Real.sqrt_zero, zero_add]

/-- Single-step Adam first-moment update `m_t = β₁ * m_{t-1} + (1 - β₁) * g_t`. -/
def adamFirstMoment (β₁ mPrev g : ℝ) : ℝ :=
  β₁ * mPrev + (1 - β₁) * g

theorem adamFirstMoment_def (β₁ mPrev g : ℝ) :
    adamFirstMoment β₁ mPrev g = β₁ * mPrev + (1 - β₁) * g := by rfl

/-- Single-step Adam second-moment update `v_t = β₂ * v_{t-1} + (1 - β₂) * g_t ^ 2`. -/
def adamSecondMoment (β₂ vPrev g : ℝ) : ℝ :=
  β₂ * vPrev + (1 - β₂) * g ^ 2

theorem adamSecondMoment_def (β₂ vPrev g : ℝ) :
    adamSecondMoment β₂ vPrev g = β₂ * vPrev + (1 - β₂) * g ^ 2 := by rfl

/-- Single-step Adam parameter update magnitude `η * m_t / (sqrt v_t + ε)`. -/
noncomputable def adamStep (η β₁ β₂ ε mPrev vPrev g : ℝ) : ℝ :=
  η * adamFirstMoment β₁ mPrev g / (Real.sqrt (adamSecondMoment β₂ vPrev g) + ε)

theorem adamStep_def (η β₁ β₂ ε mPrev vPrev g : ℝ) :
    adamStep η β₁ β₂ ε mPrev vPrev g =
      η * adamFirstMoment β₁ mPrev g / (Real.sqrt (adamSecondMoment β₂ vPrev g) + ε) := by rfl

/-- Verification of the scalar Adam first-moment calculation at gradient re-emergence
(`β₁ = 0.9`, `m_{t-1} = 3 × 10⁻⁹`, `g_t = 1.19 × 10⁻⁷`): `m_t = 1.46 × 10⁻⁸`. -/
theorem adamFirstMoment_spike_example :
    adamFirstMoment 0.9 (3 * 10 ^ (-9 : ℤ)) (1.19 * 10 ^ (-7 : ℤ)) =
      (1.46 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [adamFirstMoment_def]; norm_num

/-- Verification of the scalar Adam second-moment root `sqrt v_t ≈ 2.7 × 10⁻⁸` at gradient
re-emergence (`β₂ = 0.95`, `v_{t-1} = 9 × 10⁻¹⁸`, `g_t = 1.19 × 10⁻⁷`):
`2.67 × 10⁻⁸ < sqrt v_t < 2.68 × 10⁻⁸`. -/
theorem adamSecondMoment_spike_example_bounds :
    (2.67 : ℝ) * 10 ^ (-8 : ℤ) <
        Real.sqrt (adamSecondMoment 0.95 (9 * 10 ^ (-18 : ℤ)) (1.19 * 10 ^ (-7 : ℤ))) ∧
      Real.sqrt (adamSecondMoment 0.95 (9 * 10 ^ (-18 : ℤ)) (1.19 * 10 ^ (-7 : ℤ))) <
        (2.68 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [adamSecondMoment_def]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2.67 : ℝ) * 10 ^ (-8 : ℤ))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2.68 : ℝ) * 10 ^ (-8 : ℤ))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Verification of the scalar Adam update magnitude `≈ 4 × 10⁻⁴` at gradient re-emergence
(`η = 10⁻³`, `β₁ = 0.9`, `β₂ = 0.95`, `ε = 10⁻⁸`, `m_{t-1} = 3 × 10⁻⁹`, `v_{t-1} = 9 × 10⁻¹⁸`,
`g_t = 1.19 × 10⁻⁷`): `3.9 × 10⁻⁴ < adamStep ... < 4.1 × 10⁻⁴`. -/
theorem adamStep_spike_example_bounds :
    (3.9 : ℝ) * 10 ^ (-4 : ℤ) <
        adamStep (10 ^ (-3 : ℤ)) 0.9 0.95 (10 ^ (-8 : ℤ))
          (3 * 10 ^ (-9 : ℤ)) (9 * 10 ^ (-18 : ℤ)) (1.19 * 10 ^ (-7 : ℤ)) ∧
      adamStep (10 ^ (-3 : ℤ)) 0.9 0.95 (10 ^ (-8 : ℤ))
          (3 * 10 ^ (-9 : ℤ)) (9 * 10 ^ (-18 : ℤ)) (1.19 * 10 ^ (-7 : ℤ)) <
        (4.1 : ℝ) * 10 ^ (-4 : ℤ) := by
  rcases adamSecondMoment_spike_example_bounds with ⟨hlo, hhi⟩
  rw [adamStep_def, adamFirstMoment_spike_example]
  set s := Real.sqrt (adamSecondMoment 0.95 (9 * 10 ^ (-18 : ℤ)) (1.19 * 10 ^ (-7 : ℤ)))
  have hs_pos : 0 < s + (10 : ℝ) ^ (-8 : ℤ) :=
    lt_trans (by norm_num : (0 : ℝ) < (2.67 : ℝ) * 10 ^ (-8 : ℤ) + (10 : ℝ) ^ (-8 : ℤ))
      (by linarith)
  constructor
  · rw [lt_div_iff₀ hs_pos]
    have : (3.9 : ℝ) * 10 ^ (-4 : ℤ) * (s + (10 : ℝ) ^ (-8 : ℤ)) <
        (3.9 : ℝ) * 10 ^ (-4 : ℤ) * ((2.68 : ℝ) * 10 ^ (-8 : ℤ) + (10 : ℝ) ^ (-8 : ℤ)) :=
      mul_lt_mul_of_pos_left (by linarith) (by norm_num)
    exact lt_trans this (by norm_num)
  · rw [div_lt_iff₀ hs_pos]
    have : (4.1 : ℝ) * 10 ^ (-4 : ℤ) * ((2.67 : ℝ) * 10 ^ (-8 : ℤ) + (10 : ℝ) ^ (-8 : ℤ)) <
        (4.1 : ℝ) * 10 ^ (-4 : ℤ) * (s + (10 : ℝ) ^ (-8 : ℤ)) :=
      mul_lt_mul_of_pos_left (by linarith) (by norm_num)
    exact lt_trans (by norm_num) this

end Papers.arxiv_2605_06152
