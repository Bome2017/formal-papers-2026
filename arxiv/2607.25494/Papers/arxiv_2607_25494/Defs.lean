module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v4, 2026-11-04), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Cestac
public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRoundingExt

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Floating-Point Formats, Stochastic Representations, and Structured Diagnostics

This module defines the foundational data structures, floating-point format parameters,
sample-wise lifted operators, and structured diagnostic report types for Xinye Chen,
*Automated Numerical Stability Analysis of Deep Learning Operators* (`arXiv:2607.25494v4`):

1. **Floating-point formats**: `FloatFormat`, unit roundoff, machine epsilon, decimal significant
   digits `(p : ℝ) * log₁₀ 2`, the five concrete formats (`bf16Format`, `fp16Format`,
   `tf32Format`, `fp32Format`, `fp64Format`), elementary rational bounds on `Real.logb 10 2`, and
   verified decimal enclosures.
2. **Stochastic scalar and tensor representations**: `NFloat s`, `StochasticTensor s ι`,
   representative sample mean `repValue`, sample standard deviation `stdDev`, CESTAC significant
   digits `digits` and elementwise `digitField`, exceptional digit conventions, sample-wise
   directed-rounded scalar lifting `liftSampleOp`, and operator-boundary tensor lifting
   `liftOpBoundary`.
3. **Structured operator reports and iteration traces**: `ExecutionPhase`, `AggregateStat`,
   `KernelReport`, `KernelReport.ofDigitsWith`, `KernelReport.ofDigits`, `KernelReport.ofTensor`,
   ordering `minDigits ≤ avgDigits ≤ maxDigits`, stability threshold characterizations,
   `IterationEntry`, `IterationTrace`, and `recordEpochIter`.

## Main declarations

- `Papers.arxiv_2607_25494.FloatFormat`, `Papers.arxiv_2607_25494.FloatFormat.unitRoundoff`,
  `Papers.arxiv_2607_25494.FloatFormat.machineEps`,
  `Papers.arxiv_2607_25494.FloatFormat.decimalDigits`,
  `Papers.arxiv_2607_25494.bf16Format`, `Papers.arxiv_2607_25494.fp16Format`,
  `Papers.arxiv_2607_25494.tf32Format`, `Papers.arxiv_2607_25494.fp32Format`,
  `Papers.arxiv_2607_25494.fp64Format`, `Papers.arxiv_2607_25494.logb_ten_two_bounds`,
  `Papers.arxiv_2607_25494.bf16Format_table_bounds`,
  `Papers.arxiv_2607_25494.fp16Format_table_bounds`,
  `Papers.arxiv_2607_25494.tf32Format_table_bounds`,
  `Papers.arxiv_2607_25494.fp32Format_table_bounds`,
  `Papers.arxiv_2607_25494.fp64Format_table_bounds`.
- `Papers.arxiv_2607_25494.NFloat`, `Papers.arxiv_2607_25494.NFloat.ofReal`,
  `Papers.arxiv_2607_25494.NFloat.repValue`, `Papers.arxiv_2607_25494.NFloat.stdDev`,
  `Papers.arxiv_2607_25494.NFloat.digits`, `Papers.arxiv_2607_25494.StochasticTensor`,
  `Papers.arxiv_2607_25494.StochasticTensor.digitField`,
  `Papers.arxiv_2607_25494.liftSampleOp`, `Papers.arxiv_2607_25494.liftOpBoundary`.
- `Papers.arxiv_2607_25494.ExecutionPhase`, `Papers.arxiv_2607_25494.AggregateStat`,
  `Papers.arxiv_2607_25494.KernelReport`, `Papers.arxiv_2607_25494.KernelReport.ofDigitsWith`,
  `Papers.arxiv_2607_25494.KernelReport.ofDigitsWith_stable_iff`,
  `Papers.arxiv_2607_25494.KernelReport.ofDigits`,
  `Papers.arxiv_2607_25494.KernelReport.ofTensor`,
  `Papers.arxiv_2607_25494.KernelReport.ofDigits_min_le_avg_le_max`,
  `Papers.arxiv_2607_25494.KernelReport.ofDigits_stable_iff`,
  `Papers.arxiv_2607_25494.KernelReport.ofDigits_stable_of_le_minDigits`,
  `Papers.arxiv_2607_25494.IterationEntry`, `Papers.arxiv_2607_25494.IterationTrace`,
  `Papers.arxiv_2607_25494.recordEpochIter`.

## Source correspondence

- `main.tex` (`arXiv:2607.25494v4`):
  - Table 1: `FloatFormat`, concrete format constants, unit-roundoff
    identities, `logb_ten_two_bounds`, and decimal-digit enclosures.
  - Section 3.1 (Eqs. (4)–(8)):
    `NFloat`, `StochasticTensor`, `liftSampleOp`, `liftOpBoundary`, and exceptional-case lemmas.
  - Section 3.3 and Section 3.5: `ExecutionPhase`, `KernelReport`, `IterationEntry`,
    `IterationTrace`, and `recordEpochIter`.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint

/-! ### 1. Floating-Point Formats -/

section FloatFormats

/-- Radix-2 floating-point format specification recording total bitwidth, exponent bitwidth `e`,
and significand precision `p` (`sigBits`, including the implicit leading bit for normals). -/
@[ext]
structure FloatFormat where
  /-- Total storage bitwidth of the floating-point representation. -/
  totalBits : ℕ
  /-- Number of exponent bits `e`. -/
  expBits : ℕ
  /-- Significand precision `p` including the implicit leading bit. -/
  sigBits : ℕ
  deriving DecidableEq, Repr

namespace FloatFormat

/-- Unit roundoff `u = 2 ^ (-p)` associated with `fmt.sigBits`. -/
noncomputable def unitRoundoff (fmt : FloatFormat) : ℝ := FloatingPoint.unitRoundoff fmt.sigBits

/-- Definitional expansion of `FloatFormat.unitRoundoff`. -/
theorem unitRoundoff_def (fmt : FloatFormat) :
    fmt.unitRoundoff = FloatingPoint.unitRoundoff fmt.sigBits := by rfl

/-- Machine epsilon `ε_mach = 2 ^ (1 - p)` associated with `fmt.sigBits`. -/
noncomputable def machineEps (fmt : FloatFormat) : ℝ := FloatingPoint.machineEps fmt.sigBits

/-- Definitional expansion of `FloatFormat.machineEps`. -/
theorem machineEps_def (fmt : FloatFormat) :
    fmt.machineEps = FloatingPoint.machineEps fmt.sigBits := by rfl

/-- Decimal significant digits `p * log₁₀ 2` associated with `fmt.sigBits`. -/
noncomputable def decimalDigits (fmt : FloatFormat) : ℝ := (fmt.sigBits : ℝ) * Real.logb 10 2

/-- Definitional expansion of `FloatFormat.decimalDigits`. -/
theorem decimalDigits_def (fmt : FloatFormat) :
    fmt.decimalDigits = (fmt.sigBits : ℝ) * Real.logb 10 2 := by rfl

/-- Unit roundoff is strictly positive for any floating-point format. -/
theorem unitRoundoff_pos (fmt : FloatFormat) : 0 < fmt.unitRoundoff := by
  rw [unitRoundoff_def]
  exact FloatingPoint.unitRoundoff_pos fmt.sigBits

/-- Machine epsilon equals twice the unit roundoff. -/
theorem machineEps_eq_two_mul_unitRoundoff (fmt : FloatFormat) :
    fmt.machineEps = 2 * fmt.unitRoundoff := by
  rw [machineEps_def, unitRoundoff_def]
  exact FloatingPoint.machineEps_eq_two_mul_unitRoundoff fmt.sigBits

end FloatFormat

/-- Google bfloat16 format: `(16, 8, 8)`. -/
def bf16Format : FloatFormat := ⟨16, 8, 8⟩

/-- IEEE-754 binary16 (half precision) format: `(16, 5, 11)`. -/
def fp16Format : FloatFormat := ⟨16, 5, 11⟩

/-- NVIDIA TensorFloat-32 format: `(19, 8, 11)`. -/
def tf32Format : FloatFormat := ⟨19, 8, 11⟩

/-- IEEE-754 binary32 (single precision) format: `(32, 8, 24)`. -/
def fp32Format : FloatFormat := ⟨32, 8, 24⟩

/-- IEEE-754 binary64 (double precision) format: `(64, 11, 53)`. -/
def fp64Format : FloatFormat := ⟨64, 11, 53⟩

@[simp, grind =] theorem bf16Format_totalBits : bf16Format.totalBits = 16 := by rfl
@[simp, grind =] theorem bf16Format_expBits : bf16Format.expBits = 8 := by rfl
@[simp, grind =] theorem bf16Format_sigBits : bf16Format.sigBits = 8 := by rfl
@[simp, grind =] theorem fp16Format_totalBits : fp16Format.totalBits = 16 := by rfl
@[simp, grind =] theorem fp16Format_expBits : fp16Format.expBits = 5 := by rfl
@[simp, grind =] theorem fp16Format_sigBits : fp16Format.sigBits = 11 := by rfl
@[simp, grind =] theorem tf32Format_totalBits : tf32Format.totalBits = 19 := by rfl
@[simp, grind =] theorem tf32Format_expBits : tf32Format.expBits = 8 := by rfl
@[simp, grind =] theorem tf32Format_sigBits : tf32Format.sigBits = 11 := by rfl
@[simp, grind =] theorem fp32Format_totalBits : fp32Format.totalBits = 32 := by rfl
@[simp, grind =] theorem fp32Format_expBits : fp32Format.expBits = 8 := by rfl
@[simp, grind =] theorem fp32Format_sigBits : fp32Format.sigBits = 24 := by rfl
@[simp, grind =] theorem fp64Format_totalBits : fp64Format.totalBits = 64 := by rfl
@[simp, grind =] theorem fp64Format_expBits : fp64Format.expBits = 11 := by rfl
@[simp, grind =] theorem fp64Format_sigBits : fp64Format.sigBits = 53 := by rfl

/-- Algebraic tight bounds `0.301 < log₁₀ 2 < 146 / 485` (where `146 / 485 < 0.301031`), proved
from `10 ^ 301 < 2 ^ 1000` and `2 ^ 485 < 10 ^ 146`. -/
theorem logb_ten_two_bounds :
    (0.301 : ℝ) < Real.logb 10 2 ∧ Real.logb 10 2 < (146 / 485 : ℝ) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [Real.lt_logb_iff_rpow_lt h10 h2pos]
    have hstep1 : (10 : ℝ) ^ 30 * (126 / 100 : ℝ) < (2 : ℝ) ^ 100 := by norm_num
    have hstep2 : (10 : ℝ) < (126 / 100 : ℝ) ^ 10 := by norm_num
    have hpow := pow_lt_pow_left₀ hstep1 (by positivity) (by norm_num : 10 ≠ 0)
    have h10_lt : (10 : ℝ) ^ 301 < (2 : ℝ) ^ 1000 := by
      rw [show (301 : ℕ) = 30 * 10 + 1 by norm_num, pow_add, pow_one, pow_mul,
        show (1000 : ℕ) = 100 * 10 by norm_num, pow_mul]
      calc ((10 : ℝ) ^ 30) ^ 10 * 10
          < ((10 : ℝ) ^ 30) ^ 10 * (126 / 100 : ℝ) ^ 10 :=
            mul_lt_mul_of_pos_left hstep2 (by positivity)
        _ = ((10 : ℝ) ^ 30 * (126 / 100 : ℝ)) ^ 10 := (mul_pow _ _ _).symm
        _ < ((2 : ℝ) ^ 100) ^ 10 := hpow
    by_contra hle
    push Not at hle
    have hpow_le : (2 : ℝ) ^ 1000 ≤ ((10 : ℝ) ^ (0.301 : ℝ)) ^ 1000 :=
      pow_le_pow_left₀ (by norm_num) hle 1000
    have hrpow : ((10 : ℝ) ^ (0.301 : ℝ)) ^ 1000 = (10 : ℝ) ^ 301 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (0.301 : ℝ) * (1000 : ℕ) = (301 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hrpow] at hpow_le
    exact absurd (lt_of_lt_of_le h10_lt hpow_le) (lt_irrefl _)
  · rw [Real.logb_lt_iff_lt_rpow h10 h2pos]
    have hstep1 : (2 : ℝ) ^ 97 < (15846 / 10000 : ℝ) * (10 : ℝ) ^ 29 := by norm_num
    have hstep2 : (15846 / 10000 : ℝ) ^ 5 < (10 : ℝ) := by norm_num
    have hpow := pow_lt_pow_left₀ hstep1 (by positivity) (by norm_num : 5 ≠ 0)
    have h2_lt : (2 : ℝ) ^ 485 < (10 : ℝ) ^ 146 := by
      rw [show (485 : ℕ) = 97 * 5 by norm_num, pow_mul,
        show (146 : ℕ) = 29 * 5 + 1 by norm_num, pow_add, pow_one, pow_mul]
      calc ((2 : ℝ) ^ 97) ^ 5
          < ((15846 / 10000 : ℝ) * (10 : ℝ) ^ 29) ^ 5 := hpow
        _ = (15846 / 10000 : ℝ) ^ 5 * ((10 : ℝ) ^ 29) ^ 5 := mul_pow _ _ _
        _ < (10 : ℝ) * ((10 : ℝ) ^ 29) ^ 5 := mul_lt_mul_of_pos_right hstep2 (by positivity)
        _ = ((10 : ℝ) ^ 29) ^ 5 * 10 := mul_comm _ _
    by_contra hle
    push Not at hle
    have hpow_le : ((10 : ℝ) ^ (146 / 485 : ℝ)) ^ 485 ≤ (2 : ℝ) ^ 485 :=
      pow_le_pow_left₀ (by positivity) hle 485
    have hrpow : ((10 : ℝ) ^ (146 / 485 : ℝ)) ^ 485 = (10 : ℝ) ^ 146 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (146 / 485 : ℝ) * (485 : ℕ) = (146 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hrpow] at hpow_le
    exact absurd (lt_of_lt_of_le h2_lt hpow_le) (lt_irrefl _)

/-- Decimal significant digits are strictly positive whenever `0 < fmt.sigBits`. -/
theorem FloatFormat.decimalDigits_pos {fmt : FloatFormat} (hp : 0 < fmt.sigBits) :
    0 < fmt.decimalDigits := by
  rw [FloatFormat.decimalDigits_def]
  exact mul_pos (Nat.cast_pos.mpr hp) (lt_trans (by norm_num) logb_ten_two_bounds.1)

private lemma decimalDigits_enclosure (fmt : FloatFormat) (lo hi : ℝ)
    (hp : 0 < fmt.sigBits)
    (hlo : lo ≤ (fmt.sigBits : ℝ) * (0.301 : ℝ))
    (hhi : (fmt.sigBits : ℝ) * (146 / 485 : ℝ) ≤ hi) :
    lo < fmt.decimalDigits ∧ fmt.decimalDigits < hi := by
  have hp_pos : (0 : ℝ) < fmt.sigBits := Nat.cast_pos.mpr hp
  obtain ⟨hl, hu⟩ := logb_ten_two_bounds
  rw [FloatFormat.decimalDigits_def]
  exact ⟨lt_of_le_of_lt hlo (mul_lt_mul_of_pos_left hl hp_pos),
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hu hp_pos) hhi⟩

/-- Exact BF16 unit roundoff `2 ^ (-8)`. -/
theorem bf16Format_unitRoundoff_eq : bf16Format.unitRoundoff = (2 : ℝ) ^ (-8 : ℤ) := by
  rw [FloatFormat.unitRoundoff_def, FloatingPoint.unitRoundoff_def, bf16Format_sigBits]; norm_num

/-- Decimal enclosures for BF16: unit roundoff in `(3.90 × 10⁻³, 3.91 × 10⁻³)` and decimal
digits in `(2.405, 2.415)`. -/
theorem bf16Format_table_bounds :
    (3.90 : ℝ) * 10 ^ (-3 : ℤ) < bf16Format.unitRoundoff ∧
      bf16Format.unitRoundoff < (3.91 : ℝ) * 10 ^ (-3 : ℤ) ∧
      (2.405 : ℝ) < bf16Format.decimalDigits ∧ bf16Format.decimalDigits < (2.415 : ℝ) := by
  have hdec := decimalDigits_enclosure bf16Format 2.405 2.415 (by decide)
    (by simp; norm_num) (by simp; norm_num)
  rw [bf16Format_unitRoundoff_eq]
  exact ⟨by norm_num, by norm_num, hdec.1, hdec.2⟩

/-- Exact FP16 unit roundoff `2 ^ (-11)`. -/
theorem fp16Format_unitRoundoff_eq : fp16Format.unitRoundoff = (2 : ℝ) ^ (-11 : ℤ) := by
  rw [FloatFormat.unitRoundoff_def, FloatingPoint.unitRoundoff_def, fp16Format_sigBits]; norm_num

/-- Decimal enclosures for FP16: unit roundoff in `(4.88 × 10⁻⁴, 4.89 × 10⁻⁴)` and decimal
digits in `(3.31, 3.315)`. -/
theorem fp16Format_table_bounds :
    (4.88 : ℝ) * 10 ^ (-4 : ℤ) < fp16Format.unitRoundoff ∧
      fp16Format.unitRoundoff < (4.89 : ℝ) * 10 ^ (-4 : ℤ) ∧
      (3.31 : ℝ) < fp16Format.decimalDigits ∧ fp16Format.decimalDigits < (3.315 : ℝ) := by
  have hdec := decimalDigits_enclosure fp16Format 3.31 3.315 (by decide)
    (by simp; norm_num) (by simp; norm_num)
  rw [fp16Format_unitRoundoff_eq]
  exact ⟨by norm_num, by norm_num, hdec.1, hdec.2⟩

/-- Exact TF32 unit roundoff `2 ^ (-11)`, matching FP16 precision (`p = 11`). -/
theorem tf32Format_unitRoundoff_eq : tf32Format.unitRoundoff = (2 : ℝ) ^ (-11 : ℤ) := by
  rw [FloatFormat.unitRoundoff_def, FloatingPoint.unitRoundoff_def, tf32Format_sigBits]; norm_num

/-- Decimal enclosures for TF32: unit roundoff and decimal digits coincide with FP16. -/
theorem tf32Format_table_bounds :
    tf32Format.unitRoundoff = fp16Format.unitRoundoff ∧
      tf32Format.decimalDigits = fp16Format.decimalDigits ∧
      (4.88 : ℝ) * 10 ^ (-4 : ℤ) < tf32Format.unitRoundoff ∧
      tf32Format.unitRoundoff < (4.89 : ℝ) * 10 ^ (-4 : ℤ) ∧
      (3.31 : ℝ) < tf32Format.decimalDigits ∧ tf32Format.decimalDigits < (3.315 : ℝ) := by
  have hu : tf32Format.unitRoundoff = fp16Format.unitRoundoff := by
    rw [tf32Format_unitRoundoff_eq, fp16Format_unitRoundoff_eq]
  have hd : tf32Format.decimalDigits = fp16Format.decimalDigits := by
    simp [FloatFormat.decimalDigits_def]
  rw [hu, hd]
  exact ⟨rfl, rfl, fp16Format_table_bounds⟩

/-- Exact FP32 unit roundoff `2 ^ (-24)`. -/
theorem fp32Format_unitRoundoff_eq : fp32Format.unitRoundoff = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [FloatFormat.unitRoundoff_def, FloatingPoint.unitRoundoff_def, fp32Format_sigBits]; norm_num

/-- Decimal enclosures for FP32: unit roundoff in `(5.96 × 10⁻⁸, 5.97 × 10⁻⁸)` and decimal
digits in `(7.22, 7.225)`. -/
theorem fp32Format_table_bounds :
    (5.96 : ℝ) * 10 ^ (-8 : ℤ) < fp32Format.unitRoundoff ∧
      fp32Format.unitRoundoff < (5.97 : ℝ) * 10 ^ (-8 : ℤ) ∧
      (7.22 : ℝ) < fp32Format.decimalDigits ∧ fp32Format.decimalDigits < (7.225 : ℝ) := by
  have hdec := decimalDigits_enclosure fp32Format 7.22 7.225 (by decide)
    (by simp; norm_num) (by simp; norm_num)
  rw [fp32Format_unitRoundoff_eq]
  exact ⟨by norm_num, by norm_num, hdec.1, hdec.2⟩

/-- Exact FP64 unit roundoff `2 ^ (-53)`. -/
theorem fp64Format_unitRoundoff_eq : fp64Format.unitRoundoff = (2 : ℝ) ^ (-53 : ℤ) := by
  rw [FloatFormat.unitRoundoff_def, FloatingPoint.unitRoundoff_def, fp64Format_sigBits]; norm_num

/-- Decimal enclosures for FP64: unit roundoff in `(1.11 × 10⁻¹⁶, 1.12 × 10⁻¹⁶)` and decimal
digits in `(15.95, 15.955)`. -/
theorem fp64Format_table_bounds :
    (1.11 : ℝ) * 10 ^ (-16 : ℤ) < fp64Format.unitRoundoff ∧
      fp64Format.unitRoundoff < (1.12 : ℝ) * 10 ^ (-16 : ℤ) ∧
      (15.95 : ℝ) < fp64Format.decimalDigits ∧ fp64Format.decimalDigits < (15.955 : ℝ) := by
  have hdec := decimalDigits_enclosure fp64Format 15.95 15.955 (by decide)
    (by simp; norm_num) (by simp; norm_num)
  have hb := FloatingPoint.binary64UnitRoundoff_bounds
  rw [FloatingPoint.binary64UnitRoundoff_def] at hb
  have heq : fp64Format.unitRoundoff = FloatingPoint.unitRoundoff 53 := by
    rw [FloatFormat.unitRoundoff_def, fp64Format_sigBits]
  rw [heq]
  exact ⟨hb.1, hb.2, hdec.1, hdec.2⟩

end FloatFormats

/-! ### 2. Stochastic Representation, Lifted Operators, and Significant Digits -/

section StochasticRepresentation

/-- Stochastic scalar representation `X = (x^{(1)}, ..., x^{(s)})` carrying `s` synchronous
floating-point realizations. -/
@[ext]
structure NFloat (s : ℕ) where
  /-- Tuple of `s` synchronous real-valued sample realizations. -/
  samples : Fin s → ℝ

namespace NFloat

/-- Constant deterministic embedding of `x : ℝ` as an `s`-sample `NFloat`. -/
def ofReal (s : ℕ) (x : ℝ) : NFloat s where
  samples := fun _ ↦ x

/-- Definitional expansion of `NFloat.ofReal`. -/
theorem ofReal_def (s : ℕ) (x : ℝ) : (ofReal s x).samples = fun _ ↦ x := by rfl

@[simp, grind =]
theorem ofReal_samples (s : ℕ) (x : ℝ) (i : Fin s) : (ofReal s x).samples i = x := by rfl

/-- Representative value `X̄ = (1 / s) ∑_{i=1}^s x^{(i)}`. -/
noncomputable def repValue {s : ℕ} (X : NFloat s) : ℝ :=
  ProbabilityTheory.finsetSampleMean Finset.univ X.samples

/-- Definitional expansion of `NFloat.repValue`. -/
theorem repValue_def {s : ℕ} (X : NFloat s) :
    X.repValue = ProbabilityTheory.finsetSampleMean Finset.univ X.samples := by rfl

/-- Bessel-corrected sample standard deviation `σ_X` of the stochastic samples. -/
noncomputable def stdDev {s : ℕ} (X : NFloat s) : ℝ :=
  sampleStdDev Finset.univ X.samples

/-- Definitional expansion of `NFloat.stdDev`. -/
theorem stdDev_def {s : ℕ} (X : NFloat s) : X.stdDev = sampleStdDev Finset.univ X.samples := by rfl

/-- Estimated number of CESTAC significant decimal digits `log₁₀(√s |X̄| / (τ σ_X))`. -/
noncomputable def digits {s : ℕ} (τ : ℝ) (X : NFloat s) : ℝ :=
  cestacDigits Finset.univ τ X.samples

/-- Definitional expansion of `NFloat.digits`. -/
theorem digits_def {s : ℕ} (τ : ℝ) (X : NFloat s) :
    X.digits τ = cestacDigits Finset.univ τ X.samples := by rfl

/-- Exceptional digit convention: when `τ = 0`, `NFloat.digits` evaluates to `0`. -/
@[simp, grind =]
theorem digits_zero_tau {s : ℕ} (X : NFloat s) : X.digits 0 = 0 := by
  rw [digits_def, cestacDigits_zero_tau]

/-- Exceptional digit convention: when `stdDev = 0` (for example on identical samples), `digits`
evaluates to `0` under real division and logarithm conventions. -/
theorem digits_eq_zero_of_stdDev_eq_zero {s : ℕ} (τ : ℝ) {X : NFloat s}
    (hstd : X.stdDev = 0) : X.digits τ = 0 := by
  rw [digits_def, cestacDigits_def]; rw [stdDev_def] at hstd; simp [hstd]

/-- Constant deterministic embeddings have zero sample standard deviation. -/
@[simp, grind =]
theorem stdDev_ofReal (s : ℕ) (c : ℝ) : (ofReal s c).stdDev = 0 := by
  rw [stdDev_def, ofReal_def]; exact sampleStdDev_const Finset.univ c

/-- Constant deterministic embeddings evaluate to `digits = 0` under the raw formula. -/
@[simp, grind =]
theorem digits_ofReal (s : ℕ) (τ c : ℝ) : (ofReal s c).digits τ = 0 :=
  digits_eq_zero_of_stdDev_eq_zero τ (stdDev_ofReal s c)

/-- Exceptional digit convention: zero representative mean yields `digits = 0` (noise floor). -/
theorem digits_eq_zero_of_repValue_eq_zero {s : ℕ} (τ : ℝ) {X : NFloat s}
    (hmean : X.repValue = 0) : X.digits τ = 0 := by
  rw [digits_def, cestacDigits_def]; rw [repValue_def] at hmean; rw [hmean]; simp

/-- When `s ≤ 1`, sample spread vanishes and `digits = 0`. -/
theorem digits_eq_zero_of_le_one {s : ℕ} (hs : s ≤ 1) (τ : ℝ) (X : NFloat s) :
    X.digits τ = 0 := by
  refine digits_eq_zero_of_stdDev_eq_zero τ ?_
  rw [stdDev_def]; exact sampleStdDev_eq_zero_of_card_le_one (by simpa using hs) X.samples

end NFloat

/-- Stochastic tensor representation `X = (x^{(1)}, ..., x^{(s)})` indexed by `ι` across `s`
synchronous realizations. -/
@[ext]
structure StochasticTensor (s : ℕ) (ι : Type*) where
  /-- Sample-indexed tensor realizations `i ↦ x^{(i)} : ι → ℝ`. -/
  samples : Fin s → ι → ℝ

namespace StochasticTensor

/-- Constant deterministic embedding of `x : ι → ℝ` as an `s`-sample `StochasticTensor`. -/
def ofFun (s : ℕ) {ι : Type*} (x : ι → ℝ) : StochasticTensor s ι where
  samples := fun _ ↦ x

/-- Definitional expansion of `StochasticTensor.ofFun`. -/
theorem ofFun_def (s : ℕ) {ι : Type*} (x : ι → ℝ) : (ofFun s x).samples = fun _ ↦ x := by rfl

@[simp, grind =]
theorem ofFun_samples (s : ℕ) {ι : Type*} (x : ι → ℝ) (i : Fin s) (j : ι) :
    (ofFun s x).samples i j = x j := by rfl

/-- Extract the scalar stochastic representation `NFloat s` at coordinate `j : ι`. -/
def coord {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) : NFloat s where
  samples := fun i ↦ X.samples i j

/-- Definitional expansion of `StochasticTensor.coord`. -/
theorem coord_def {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) :
    (X.coord j).samples = fun i ↦ X.samples i j := by rfl

@[simp, grind =]
theorem coord_samples {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) (i : Fin s) :
    (X.coord j).samples i = X.samples i j := by rfl

/-- Elementwise representative value `Ȳ_j` of a stochastic tensor. -/
noncomputable def repValue {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) : ℝ :=
  (X.coord j).repValue

/-- Definitional expansion of `StochasticTensor.repValue`. -/
theorem repValue_def {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) :
    X.repValue j = (X.coord j).repValue := by rfl

/-- Elementwise sample standard deviation `σ_{Y, j}` of a stochastic tensor. -/
noncomputable def stdDev {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) : ℝ :=
  (X.coord j).stdDev

/-- Definitional expansion of `StochasticTensor.stdDev`. -/
theorem stdDev_def {s : ℕ} {ι : Type*} (X : StochasticTensor s ι) (j : ι) :
    X.stdDev j = (X.coord j).stdDev := by rfl

/-- Elementwise significant-digit field `D_Y = C_{Ȳ} ∈ ℝ^ι`. -/
noncomputable def digitField {s : ℕ} {ι : Type*} (τ : ℝ) (X : StochasticTensor s ι)
    (j : ι) : ℝ :=
  (X.coord j).digits τ

/-- Definitional expansion of `StochasticTensor.digitField`. -/
theorem digitField_def {s : ℕ} {ι : Type*} (τ : ℝ) (X : StochasticTensor s ι) (j : ι) :
    X.digitField τ j = (X.coord j).digits τ := by rfl

end StochasticTensor

/-- Sample-wise lifted `m`-ary scalar operator with radix-2 precision-`p` directed rounding
`Q_r(f(x_1^{(i)}, ..., x_m^{(i)}))` along rounding directions `dir : Fin s → Bool`. -/
noncomputable def liftSampleOp {s m : ℕ} (p : ℕ) (dir : Fin s → Bool)
    (f : (Fin m → ℝ) → ℝ) (X : Fin m → NFloat s) : NFloat s where
  samples := fun i ↦ FloatingPoint.directedRound p (dir i) (f fun k ↦ (X k).samples i)

/-- Definitional expansion of `liftSampleOp`. -/
theorem liftSampleOp_def {s m : ℕ} (p : ℕ) (dir : Fin s → Bool)
    (f : (Fin m → ℝ) → ℝ) (X : Fin m → NFloat s) (i : Fin s) :
    (liftSampleOp p dir f X).samples i =
      FloatingPoint.directedRound p (dir i) (f fun k ↦ (X k).samples i) := by rfl

@[simp, grind =]
theorem liftSampleOp_samples {s m : ℕ} (p : ℕ) (dir : Fin s → Bool)
    (f : (Fin m → ℝ) → ℝ) (X : Fin m → NFloat s) (i : Fin s) :
    (liftSampleOp p dir f X).samples i =
      FloatingPoint.directedRound p (dir i) (f fun k ↦ (X k).samples i) := by rfl

/-- Operator-boundary lifted tensor operator evaluating `f` independently on each sample and
applying elementwise directed rounding only at the operator output boundary. -/
noncomputable def liftOpBoundary {s : ℕ} {ι κ : Type*} (p : ℕ) (dir : Fin s → κ → Bool)
    (f : (ι → ℝ) → (κ → ℝ)) (X : StochasticTensor s ι) : StochasticTensor s κ where
  samples := fun i j ↦ FloatingPoint.directedRound p (dir i j) (f (X.samples i) j)

/-- Definitional expansion of `liftOpBoundary`. -/
theorem liftOpBoundary_def {s : ℕ} {ι κ : Type*} (p : ℕ) (dir : Fin s → κ → Bool)
    (f : (ι → ℝ) → (κ → ℝ)) (X : StochasticTensor s ι) (i : Fin s) (j : κ) :
    (liftOpBoundary p dir f X).samples i j =
      FloatingPoint.directedRound p (dir i j) (f (X.samples i) j) := by rfl

@[simp, grind =]
theorem liftOpBoundary_samples {s : ℕ} {ι κ : Type*} (p : ℕ) (dir : Fin s → κ → Bool)
    (f : (ι → ℝ) → (κ → ℝ)) (X : StochasticTensor s ι) (i : Fin s) (j : κ) :
    (liftOpBoundary p dir f X).samples i j =
      FloatingPoint.directedRound p (dir i j) (f (X.samples i) j) := by rfl

end StochasticRepresentation

/-! ### 3. Structured Operator Reports and Iteration Traces -/

section DiagnosticsAndTrace

/-- Execution phase recorded on instrumented operator reports. -/
inductive ExecutionPhase
  /-- Model training phase. -/
  | training
  /-- Model validation phase. -/
  | validation
  /-- Model inference phase. -/
  | inference
  deriving DecidableEq, Repr

/-- Aggregate digit statistic selected for `KernelReport.stable` threshold evaluation (`avg`,
`min`, or `max`). -/
inductive AggregateStat
  /-- Arithmetic mean significant digits `avg(D_v)`. -/
  | avg
  /-- Minimum significant digits `min(D_v)`. -/
  | min
  /-- Maximum significant digits `max(D_v)`. -/
  | max
  deriving DecidableEq, Repr

/-- Select the configured aggregate digit summary from `(avgD, minD, maxD)`. -/
def AggregateStat.select : AggregateStat → ℝ → ℝ → ℝ → ℝ
  | .avg, avgD, _, _ => avgD
  | .min, _, minD, _ => minD
  | .max, _, _, maxD => maxD

/-- Structured per-operator numerical stability report emitted during instrumented execution. -/
@[ext]
structure KernelReport where
  /-- Recorded operator name. -/
  operatorName : String
  /-- Execution phase (`training`, `validation`, or `inference`). -/
  phase : ExecutionPhase
  /-- Global or epoch-local iteration index `t`. -/
  iteration : ℕ
  /-- Mean significant digits `avg(D_v)` across tensor elements. -/
  avgDigits : ℝ
  /-- Minimum significant digits `min(D_v)` across tensor elements. -/
  minDigits : ℝ
  /-- Maximum significant digits `max(D_v)` across tensor elements. -/
  maxDigits : ℝ
  /-- Number of tensor elements in `D_v`. -/
  numElements : ℕ
  /-- Whether all stochastic output elements are finite. -/
  allFinite : Bool
  /-- Stability flag against the configured digit threshold `d_min`. -/
  stable : Bool

namespace KernelReport

/-- Construct a `KernelReport` from a nonempty `m`-element digit field `D : Fin m → ℝ`,
configured aggregate statistic `agg`, threshold `dMin`, finiteness flag `allFinite`, and
exceptional-value absence flag `noExceptional`. -/
noncomputable def ofDigitsWith (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (agg : AggregateStat) (dMin : ℝ) (allFinite : Bool)
    (noExceptional : Bool := true) : KernelReport :=
  let avgD := ProbabilityTheory.finsetSampleMean Finset.univ D
  let minD := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ D
  let maxD := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ D
  { operatorName := operatorName
    phase := phase
    iteration := iteration
    avgDigits := avgD
    minDigits := minD
    maxDigits := maxD
    numElements := m
    allFinite := allFinite
    stable := by
      classical
      exact allFinite && noExceptional && decide (dMin ≤ agg.select avgD minD maxD) }

/-- Exact characterization of `(KernelReport.ofDigitsWith ... agg ...).stable = true`: all values
are finite, no exceptional value is present, and `dMin ≤ agg.select avgDigits minDigits maxDigits`.
-/
theorem ofDigitsWith_stable_iff (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (agg : AggregateStat) (dMin : ℝ)
    (allFinite noExceptional : Bool) :
    (ofDigitsWith operatorName phase iteration hm D agg dMin allFinite noExceptional).stable =
        true ↔
      allFinite = true ∧ noExceptional = true ∧
        let r := ofDigitsWith operatorName phase iteration hm D agg dMin allFinite noExceptional
        dMin ≤ agg.select r.avgDigits r.minDigits r.maxDigits := by
  classical
  simp [ofDigitsWith, Bool.and_eq_true, and_assoc]

/-- Construct a `KernelReport` from a nonempty `m`-element digit field `D : Fin m → ℝ`,
threshold `dMin`, finiteness flag `allFinite`, and exceptional-value absence flag
`noExceptional`, defaulting the aggregate statistic to `avgDigits`. -/
noncomputable def ofDigits (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ) (allFinite : Bool)
    (noExceptional : Bool := true) : KernelReport :=
  ofDigitsWith operatorName phase iteration hm D .avg dMin allFinite noExceptional

/-- Construct a `KernelReport` directly from a nonempty `StochasticTensor s (Fin m)`. -/
noncomputable def ofTensor (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {s m : ℕ} (hm : 0 < m) (τ : ℝ) (X : StochasticTensor s (Fin m)) (dMin : ℝ)
    (allFinite : Bool) (noExceptional : Bool := true) : KernelReport :=
  ofDigits operatorName phase iteration hm (X.digitField τ) dMin allFinite noExceptional

/-- Definitional expansion of `KernelReport.ofTensor`. -/
theorem ofTensor_def (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {s m : ℕ} (hm : 0 < m) (τ : ℝ) (X : StochasticTensor s (Fin m)) (dMin : ℝ)
    (allFinite noExceptional : Bool) :
    ofTensor operatorName phase iteration hm τ X dMin allFinite noExceptional =
      ofDigits operatorName phase iteration hm (X.digitField τ) dMin allFinite noExceptional := by
  rfl

@[simp, grind =]
theorem ofDigits_avgDigits (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ) (allFinite noExceptional : Bool) :
    (ofDigits operatorName phase iteration hm D dMin allFinite noExceptional).avgDigits =
      ProbabilityTheory.finsetSampleMean Finset.univ D := by rfl

@[simp, grind =]
theorem ofDigits_minDigits (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ) (allFinite noExceptional : Bool) :
    (ofDigits operatorName phase iteration hm D dMin allFinite noExceptional).minDigits =
      (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ D := by rfl

@[simp, grind =]
theorem ofDigits_maxDigits (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ) (allFinite noExceptional : Bool) :
    (ofDigits operatorName phase iteration hm D dMin allFinite noExceptional).maxDigits =
      (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ D := by rfl

/-- Summary ordering guarantee for `KernelReport.ofDigits`: `minDigits ≤ avgDigits ≤ maxDigits`. -/
theorem ofDigits_min_le_avg_le_max (operatorName : String) (phase : ExecutionPhase)
    (iteration : ℕ) {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ)
    (allFinite noExceptional : Bool) :
    let r := ofDigits operatorName phase iteration hm D dMin allFinite noExceptional
    r.minDigits ≤ r.avgDigits ∧ r.avgDigits ≤ r.maxDigits := by
  intro r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_lo : (m : ℝ) * r.minDigits ≤ ∑ i : Fin m, D i := by
    calc (m : ℝ) * r.minDigits = ∑ _ : Fin m, r.minDigits := by simp
      _ ≤ ∑ i : Fin m, D i := Finset.sum_le_sum fun i _ ↦ Finset.inf'_le D (Finset.mem_univ i)
  have hsum_hi : ∑ i : Fin m, D i ≤ (m : ℝ) * r.maxDigits := by
    calc ∑ i : Fin m, D i ≤ ∑ _ : Fin m, r.maxDigits :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' D (Finset.mem_univ i)
      _ = (m : ℝ) * r.maxDigits := by simp
  have havg_def : r.avgDigits = (∑ i : Fin m, D i) / (m : ℝ) := by
    simp [r, ofDigits, ofDigitsWith, ProbabilityTheory.finsetSampleMean_apply]
  rw [havg_def]
  exact ⟨(le_div_iff₀ hm_pos).mpr (by simpa [mul_comm] using hsum_lo),
    (div_le_iff₀ hm_pos).mpr (by simpa [mul_comm] using hsum_hi)⟩

/-- Exact characterization of `KernelReport.ofDigits.stable = true`: all values are finite, no
exceptional value is present, and `dMin ≤ avgDigits`. -/
theorem ofDigits_stable_iff (operatorName : String) (phase : ExecutionPhase) (iteration : ℕ)
    {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ) (allFinite noExceptional : Bool) :
    (ofDigits operatorName phase iteration hm D dMin allFinite noExceptional).stable = true ↔
      allFinite = true ∧ noExceptional = true ∧
        dMin ≤
          (ofDigits operatorName phase iteration hm D dMin allFinite noExceptional).avgDigits := by
  classical
  simp [ofDigits, ofDigitsWith, AggregateStat.select, Bool.and_eq_true, and_assoc]

/-- Sufficient min-digit stability condition: if `allFinite`, `noExceptional`, and
`dMin ≤ r.minDigits`, then `r.stable = true`. -/
theorem ofDigits_stable_of_le_minDigits (operatorName : String) (phase : ExecutionPhase)
    (iteration : ℕ) {m : ℕ} (hm : 0 < m) (D : Fin m → ℝ) (dMin : ℝ)
    (hfin : dMin ≤ (ofDigits operatorName phase iteration hm D dMin true true).minDigits) :
    (ofDigits operatorName phase iteration hm D dMin true true).stable = true := by
  rw [ofDigits_stable_iff]
  exact ⟨rfl, rfl, le_trans hfin
    (ofDigits_min_le_avg_le_max operatorName phase iteration hm D dMin true true).1⟩

end KernelReport

/-- Iteration-level diagnostic entry `H_{e,t}` collecting the operator reports emitted at epoch `e`
and iteration `t`. -/
@[ext]
structure IterationEntry where
  /-- Epoch index `e`. -/
  epoch : ℕ
  /-- Iteration index `t` within epoch `e`. -/
  iteration : ℕ
  /-- Operator reports recorded at `(e, t)`. -/
  reports : List KernelReport

/-- Time series of epoch-iteration report bundles `(H_{0,0}, H_{0,1}, ...)`. -/
abbrev IterationTrace := List IterationEntry

/-- Append an epoch-iteration report entry `H_{e,t}` to an `IterationTrace`. -/
def recordEpochIter (trace : IterationTrace) (epoch iteration : ℕ)
    (reports : List KernelReport) : IterationTrace :=
  trace ++ [⟨epoch, iteration, reports⟩]

/-- Definitional expansion of `recordEpochIter`. -/
theorem recordEpochIter_def (trace : IterationTrace) (epoch iteration : ℕ)
    (reports : List KernelReport) :
    recordEpochIter trace epoch iteration reports = trace ++ [⟨epoch, iteration, reports⟩] := by rfl

@[simp, grind =]
theorem length_recordEpochIter (trace : IterationTrace) (epoch iteration : ℕ)
    (reports : List KernelReport) :
    (recordEpochIter trace epoch iteration reports).length = trace.length + 1 := by
  simp [recordEpochIter_def]

/-- Membership characterization for `recordEpochIter`. -/
theorem mem_recordEpochIter_iff (trace : IterationTrace) (epoch iteration : ℕ)
    (reports : List KernelReport) (entry : IterationEntry) :
    entry ∈ recordEpochIter trace epoch iteration reports ↔
      entry ∈ trace ∨ entry = ⟨epoch, iteration, reports⟩ := by
  simp [recordEpochIter_def]

end DiagnosticsAndTrace

end Papers.arxiv_2607_25494
