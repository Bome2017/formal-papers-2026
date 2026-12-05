module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Papers.arxiv_2609_27766.RungTwo

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Counterexample at `p = 1` and Rung `2''` (Two-Sided Second Moment)

This module formalizes Proposition `prp:p1-fails`, Hypothesis `hyp:crash2`, Corollary
`cor:rung2pp`, and Remark `rem:rung2pp` from Section 4.2 (`sec:rung2`) and Appendix A.6
(`app:rung2`) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail
Hypotheses* (`arXiv:2609.27766v1`):

1. **Failure of `p = 1` and sharpness of `q = p / (p - 1)`** (`prp:p1-fails`): explicit three-point
   family `Fin 3` parameterized by `ε ∈ (0, 1/2]` showing that `p = 1` admits uniformly bounded
   first moments `M_1 = (1 - ε) Δ ≤ Δ` while `γ_1(α) = 1 - ε → 1`, whereas for `p ∈ (1, 2]` the
   exact exponent `-log γ_1(α) = -log(1 - ε)` is asymptotically equivalent to `Δ^q / M_p^{q - 1}`
   as `ε ↓ 0`.
2. **Rung `2''`: crash tail and two-sided second moment** (`hyp:crash2`, `cor:rung2pp`,
   `rem:rung2pp`): majorant `ψ_n(s) = w_{0,n} s^2 / 2 + K_n (s / a)^3 / (1 - s / a)` on `[0, a)`,
   power-series identity `∑_{k ≥ 3} (s / a)^k = (s / a)^3 / (1 - s / a)`, unique interior
   optimizing tilt `s* = a u*`, small-gap bound (`Δ ≤ a w_0 / 2`), large-gap bound (`a Δ > K`),
   and sub-gamma pointwise domination `Ψ^{(t)}(s) ≤ w s^2 / (2 (1 - s / a))` with
   `w = max w_0 (2 K / a^2)`.

Rung `2'` (`rem:rung2prime`) and the optional crash-only majorant (`rem:optional`) live in
`Papers.«arxiv-2609.27766».RungTwoPrime`.

## Main declarations

* `Papers.«arxiv-2609.27766».p1FailsBet`, `Papers.«arxiv-2609.27766».p1FailsP1`,
  `Papers.«arxiv-2609.27766».p1FailsP0`, `Papers.«arxiv-2609.27766».p1FailsFiltration`,
  `Papers.«arxiv-2609.27766».p1FailsSeq`, `Papers.«arxiv-2609.27766».p1_fails_part_i`,
  `Papers.«arxiv-2609.27766».p1_fails_part_ii` (`prp:p1-fails`).
* `Papers.«arxiv-2609.27766».IsCrashTwoHyp`, `Papers.«arxiv-2609.27766».rung2ppMajorant`,
  `Papers.«arxiv-2609.27766».isMajorant_rung2pp`, `Papers.«arxiv-2609.27766».rung2ppAggregate`,
  `Papers.«arxiv-2609.27766».rung2pp_typeII_bound`,
  `Papers.«arxiv-2609.27766».rung2pp_optimising_tilt_exists_unique`,
  `Papers.«arxiv-2609.27766».rung2pp_small_gap_le`,
  `Papers.«arxiv-2609.27766».rung2pp_large_gap_le`,
  `Papers.«arxiv-2609.27766».rung2ppAggregate_le_subGamma`,
  `Papers.«arxiv-2609.27766».rung2pp_subGamma_rate_bounds` (`hyp:crash2`, `cor:rung2pp`,
  `rem:rung2pp`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### 1. Counterexample at `p = 1` and sharpness of `q = p / (p - 1)` (`prp:p1-fails`) -/

section P1Fails

/-- Three-point e-variable `E` of `prp:p1-fails` on `Fin 3`:
`E(0) = 0`, `E(1) = exp(c - Δ)`, `E(2) = exp(c + (1 - ε) Δ / ε)`. -/
noncomputable def p1FailsBet (c Δ ε : ℝ) : Fin 3 → ℝ≥0∞
  | 0 => 0
  | 1 => ENNReal.ofReal (Real.exp (c - Δ))
  | 2 => ENNReal.ofReal (Real.exp (c + (1 - ε) * Δ / ε))

/-- Atomic weights `(0, 1 - ε, ε)` of the alternative measure `P₁` in `prp:p1-fails`. -/
noncomputable def p1FailsWeight1 (ε : ℝ) : Fin 3 → ℝ≥0∞
  | 0 => 0
  | 1 => ENNReal.ofReal (1 - ε)
  | 2 => ENNReal.ofReal ε

/-- Atomic weights `(1 - w₁ - w₂, w₁, w₂)` of the null measure `P₀` in `prp:p1-fails`, with
`w₁ = 1/4 * exp(-(c - Δ))` and `w₂ = 1/4 * exp(-(c + (1 - ε) Δ / ε))`. -/
noncomputable def p1FailsWeight0 (c Δ ε : ℝ) : Fin 3 → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 - 1 / 4 * Real.exp (-(c - Δ)) -
      1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε)))
  | 1 => ENNReal.ofReal (1 / 4 * Real.exp (-(c - Δ)))
  | 2 => ENNReal.ofReal (1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε)))

/-- Alternative measure `P₁` on `Fin 3` in `prp:p1-fails`. -/
noncomputable def p1FailsP1 (ε : ℝ) : Measure (Fin 3) :=
  Measure.sum fun i : Fin 3 ↦ p1FailsWeight1 ε i • Measure.dirac i

/-- Null measure `P₀` on `Fin 3` in `prp:p1-fails`. -/
noncomputable def p1FailsP0 (c Δ ε : ℝ) : Measure (Fin 3) :=
  Measure.sum fun i : Fin 3 ↦ p1FailsWeight0 c Δ ε i • Measure.dirac i

/-- Discrete filtration on `Fin 3` (`ℱ 0 = ⊥`, `ℱ (n + 1) = ⊤`). -/
def p1FailsFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3)) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact le_rfl
  le' t := by
    cases t with
    | zero => exact bot_le
    | succ t => exact le_rfl

/-- Betting sequence on `Fin 3` placing `p1FailsBet c Δ ε` at step `0` and `1` thereafter. -/
noncomputable def p1FailsSeq (c Δ ε : ℝ) : ℕ → Fin 3 → ℝ≥0∞
  | 0 => p1FailsBet c Δ ε
  | _ + 1 => 1

private lemma lintegral_p1FailsP1 (ε : ℝ) (f : Fin 3 → ℝ≥0∞) :
    ∫⁻ i, f i ∂p1FailsP1 ε =
      ENNReal.ofReal (1 - ε) * f 1 + ENNReal.ofReal ε * f 2 := by
  rw [p1FailsP1, lintegral_sum_measure]
  simp [Fin.sum_univ_three, p1FailsWeight1, lintegral_smul_measure, lintegral_dirac]

private lemma integral_p1FailsP1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (f : Fin 3 → ℝ) :
    ∫ i, f i ∂p1FailsP1 ε = (1 - ε) * f 1 + ε * f 2 := by
  have h1 : 0 ≤ 1 - ε := by linarith
  have hi0 : Integrable f (p1FailsWeight1 ε 0 • Measure.dirac 0) := by
    simp [p1FailsWeight1]
  have hi1 : Integrable f (p1FailsWeight1 ε 1 • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure (by simp [p1FailsWeight1, ENNReal.ofReal_ne_top])
  have hi2 : Integrable f (p1FailsWeight1 ε 2 • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure (by simp [p1FailsWeight1, ENNReal.ofReal_ne_top])
  rw [p1FailsP1, Measure.sum_fintype, Fin.sum_univ_three,
    integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1]
  simp [p1FailsWeight1, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal hε0.le]

/-- `p1FailsP1 ε` is a probability measure for `ε ∈ (0, 1/2]`. -/
theorem isProbabilityMeasure_p1FailsP1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    IsProbabilityMeasure (p1FailsP1 ε) := by
  refine ⟨?_⟩
  have h := lintegral_p1FailsP1 ε 1
  simp only [Pi.one_apply, mul_one, lintegral_one] at h
  rw [h, ← ENNReal.ofReal_add (by linarith) hε0.le]
  simp

private lemma p1FailsWeight0_zero_pos {c Δ ε : ℝ} (hΔ : 0 < Δ) (hc : Δ < c)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < 1 - 1 / 4 * Real.exp (-(c - Δ)) - 1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε)) := by
  have h1 : Real.exp (-(c - Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos2 : 0 ≤ (1 - ε) * Δ / ε := div_nonneg (mul_nonneg (by linarith) hΔ.le) hε0.le
  have h2 : Real.exp (-(c + (1 - ε) * Δ / ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- `p1FailsP0 c Δ ε` is a probability measure for `0 < Δ < c` and `ε ∈ (0, 1/2]`. -/
theorem isProbabilityMeasure_p1FailsP0 {c Δ ε : ℝ} (hΔ : 0 < Δ) (hc : Δ < c)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    IsProbabilityMeasure (p1FailsP0 c Δ ε) := by
  refine ⟨?_⟩
  have hw0 := p1FailsWeight0_zero_pos hΔ hc hε0 hε1
  rw [p1FailsP0, Measure.sum_fintype]
  simp only [Fin.sum_univ_three, FunLike.coe_add, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), Pi.add_apply, smul_eq_mul, mul_one, p1FailsWeight0]
  rw [← ENNReal.ofReal_add hw0.le (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : 1 - 1 / 4 * Real.exp (-(c - Δ)) - 1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε)) +
      1 / 4 * Real.exp (-(c - Δ)) + 1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε)) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- `p1FailsP1 ε` is locally absolutely continuous with respect to `p1FailsP0 c Δ ε`. -/
theorem isLocallyAbsCont_p1Fails (c Δ ε : ℝ) :
    IsLocallyAbsCont (p1FailsP1 ε) (p1FailsP0 c Δ ε) p1FailsFiltration := by
  refine isLocallyAbsCont_of_ac (Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_)
  rw [p1FailsP0, Measure.sum_fintype] at hs0
  rw [p1FailsP1, Measure.sum_fintype]
  simp only [Fin.sum_univ_three, FunLike.coe_add, smul_apply, Pi.add_apply,
    smul_eq_mul, p1FailsWeight0, p1FailsWeight1] at hs0 ⊢
  have hzero1 : ENNReal.ofReal (1 / 4 * Real.exp (-(c - Δ))) * Measure.dirac 1 s = 0 :=
    le_antisymm (le_trans le_add_self (le_trans le_self_add hs0.le)) bot_le
  have hzero2 : ENNReal.ofReal (1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε))) *
      Measure.dirac 2 s = 0 :=
    le_antisymm (le_trans le_add_self hs0.le) bot_le
  have hd1 : Measure.dirac (1 : Fin 3) s = 0 :=
    (mul_eq_zero.mp hzero1).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hd2 : Measure.dirac (2 : Fin 3) s = 0 :=
    (mul_eq_zero.mp hzero2).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  simp [hd1, hd2]

/-- `p1FailsSeq c Δ ε` is a betting sequence under `p1FailsP0 c Δ ε`. -/
theorem isBettingSequence_p1Fails {c Δ ε : ℝ} (hΔ : 0 < Δ) (hc : Δ < c)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    IsBettingSequence (p1FailsSeq c Δ ε) p1FailsFiltration (p1FailsP0 c Δ ε) := by
  have hP0 : IsProbabilityMeasure (p1FailsP0 c Δ ε) := isProbabilityMeasure_p1FailsP0 hΔ hc hε0 hε1
  refine isBettingSequence_iff.mpr ⟨fun _ _ _ ↦ trivial, fun n ↦ ?_⟩
  cases n with
  | zero =>
    have hle : ∫⁻ i, p1FailsSeq c Δ ε 0 i ∂p1FailsP0 c Δ ε ≤ 1 := by
      rw [p1FailsP0, Measure.sum_fintype, Fin.sum_univ_three,
        lintegral_add_measure, lintegral_add_measure]
      simp only [p1FailsSeq, p1FailsBet, p1FailsWeight0,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h1 : 1 / 4 * Real.exp (-(c - Δ)) * Real.exp (c - Δ) = 1 / 4 := by
        rw [mul_assoc, ← Real.exp_add]; simp
      have h2 : 1 / 4 * Real.exp (-(c + (1 - ε) * Δ / ε)) *
          Real.exp (c + (1 - ε) * Δ / ε) = 1 / 4 := by
        rw [mul_assoc, ← Real.exp_add]; simp
      rw [h1, h2]
      norm_num
    refine ae_of_all _ fun ω ↦ ?_
    have hbot : (p1FailsP0 c Δ ε)⁻[p1FailsSeq c Δ ε 0 | p1FailsFiltration 0] ω =
        ∫⁻ i, p1FailsSeq c Δ ε 0 i ∂p1FailsP0 c Δ ε := by
      change (p1FailsP0 c Δ ε)⁻[p1FailsSeq c Δ ε 0 | ⊥] ω = _
      rw [condLExp_bot]
    rw [hbot]
    exact hle
  | succ n =>
    have hone : p1FailsSeq c Δ ε (n + 1) = 1 := rfl
    rw [hone, condLExp_one (p1FailsFiltration.le (n + 1)) (p1FailsP0 c Δ ε)]

/-- Accumulated wealth at `t = 1` equals `p1FailsBet c Δ ε`. -/
@[simp]
theorem wealth_p1FailsSeq_one (c Δ ε : ℝ) :
    wealth (p1FailsSeq c Δ ε) 1 = p1FailsBet c Δ ε := by
  ext ω
  simp [wealth_def, p1FailsSeq]

private lemma logIncrementReal_p1FailsSeq_zero_one (c Δ ε : ℝ) :
    logIncrementReal (p1FailsSeq c Δ ε) 0 1 = c - Δ := by
  rw [logIncrementReal_def, p1FailsSeq, p1FailsBet]
  simp [ENNReal.log_ofReal_of_pos (Real.exp_pos _)]
  rfl

private lemma logIncrementReal_p1FailsSeq_zero_two (c Δ ε : ℝ) :
    logIncrementReal (p1FailsSeq c Δ ε) 0 2 = c + (1 - ε) * Δ / ε := by
  rw [logIncrementReal_def, p1FailsSeq, p1FailsBet]
  simp [ENNReal.log_ofReal_of_pos (Real.exp_pos _)]
  rfl

/-- Step `0` has `P₁`-expected log-increment `c`, and uniform exponential crash tail
`K = exp(a Δ)` for all `ε ∈ (0, 1/2]` along the 1-step drift profile
`n ↦ if n = 0 then c else 0`. -/
theorem p1Fails_drift_and_crashTail {a c Δ ε : ℝ} (ha : 0 < a) (hΔ : 0 < Δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∫ i, logIncrementReal (p1FailsSeq c Δ ε) 0 i ∂p1FailsP1 ε = c ∧
      IsCrashTail (p1FailsSeq c Δ ε) (fun n _ ↦ if n = 0 then c else 0) a
        (fun _ _ ↦ Real.exp (a * Δ)) p1FailsFiltration (p1FailsP1 ε) := by
  have hP1 : IsProbabilityMeasure (p1FailsP1 ε) := isProbabilityMeasure_p1FailsP1 hε0 hε1
  refine ⟨?_, ?_⟩
  · rw [integral_p1FailsP1 hε0 hε1, logIncrementReal_p1FailsSeq_zero_one,
      logIncrementReal_p1FailsSeq_zero_two]
    field_simp [hε0.ne']
    ring
  · refine isCrashTail_iff.mpr ⟨ha, fun _ ↦ measurable_const, fun _ _ ↦ (Real.exp_pos _).le,
      fun n x hx ↦ ?_⟩
    cases n with
    | zero =>
      refine ae_of_all _ fun ω ↦ ?_
      have hbot : (p1FailsP1 ε)⁻[({i | logIncrement (p1FailsSeq c Δ ε) 0 i ≤
            (((if (0 : ℕ) = 0 then c else 0) - x : ℝ) : EReal)}).indicator
              (1 : Fin 3 → ℝ≥0∞) | p1FailsFiltration 0] ω =
          ∫⁻ i, ({i | logIncrement (p1FailsSeq c Δ ε) 0 i ≤
            (((if (0 : ℕ) = 0 then c else 0) - x : ℝ) : EReal)}).indicator
              (1 : Fin 3 → ℝ≥0∞) i ∂p1FailsP1 ε := by
        change (p1FailsP1 ε)⁻[_ | ⊥] ω = _
        rw [condLExp_bot]
      rw [hbot, lintegral_p1FailsP1]
      simp only [↓reduceIte]
      have h2_not : (2 : Fin 3) ∉ {i | logIncrement (p1FailsSeq c Δ ε) 0 i ≤
          ((c - x : ℝ) : EReal)} := by
        simp only [mem_ofPred_eq, logIncrement_def, p1FailsSeq, p1FailsBet,
          ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
          EReal.coe_le_coe_iff, not_le]
        have hpos2 : 0 < (1 - ε) * Δ / ε := div_pos (mul_pos (by linarith) hΔ) hε0
        linarith
      simp only [indicator_of_notMem h2_not, mul_zero, add_zero]
      rcases le_or_gt x Δ with hxΔ | hxΔ
      · have h1_mem : (1 : Fin 3) ∈ {i | logIncrement (p1FailsSeq c Δ ε) 0 i ≤
            ((c - x : ℝ) : EReal)} := by
          simp only [mem_ofPred_eq, logIncrement_def, p1FailsSeq, p1FailsBet,
            ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_le_coe_iff]
          linarith
        simp only [indicator_of_mem h1_mem, Pi.one_apply, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp1 : 1 ≤ Real.exp (a * Δ) * Real.exp (-a * x) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        linarith
      · have h1_not : (1 : Fin 3) ∉ {i | logIncrement (p1FailsSeq c Δ ε) 0 i ≤
            ((c - x : ℝ) : EReal)} := by
          simp only [mem_ofPred_eq, logIncrement_def, p1FailsSeq, p1FailsBet,
            ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
            EReal.coe_le_coe_iff, not_le]
          linarith
        simp only [indicator_of_notMem h1_not, mul_zero]
        exact bot_le
    | succ n =>
      have hconst : ({i | logIncrement (p1FailsSeq c Δ ε) (n + 1) i ≤
            (((if n + 1 = 0 then c else 0) - x : ℝ) : EReal)}).indicator
              (1 : Fin 3 → ℝ≥0∞) =
          fun _ ↦ ({i : Fin 3 | (0 : EReal) ≤ ((-x : ℝ) : EReal)}).indicator
            (1 : Fin 3 → ℝ≥0∞) 0 := by
        ext i
        simp only [logIncrement_def, p1FailsSeq, Pi.one_apply, ENNReal.log_one,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub]
        rfl
      rw [hconst, condLExp_const (p1FailsFiltration.le (n + 1))]
      refine ae_of_all _ fun _ ↦ ?_
      by_cases hmem : (0 : Fin 3) ∈ {i : Fin 3 | (0 : EReal) ≤ ((-x : ℝ) : EReal)}
      · have hx0 : x = 0 := by
          have : (0 : ℝ) ≤ -x := by
            simpa only [mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] using hmem
          linarith
        simp only [indicator_of_mem hmem, Pi.one_apply]
        rw [hx0]
        simp only [mul_zero, Real.exp_zero, mul_one]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg ha.le hΔ.le))
      · simp only [indicator_of_notMem hmem]
        exact bot_le

/-- Exact fixed-horizon type-II error `γ_1(α) = 1 - ε` at `α = exp(-(c - Δ))` (`prp:p1-fails`). -/
theorem p1Fails_fixedHorizonTypeII {c Δ ε : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    fixedHorizonTypeII (p1FailsP1 ε) (p1FailsSeq c Δ ε) 1 (Real.exp (-(c - Δ))) = 1 - ε := by
  rw [fixedHorizonTypeII_def, wealth_p1FailsSeq_one, measureReal_def, p1FailsP1,
    Measure.sum_fintype]
  have h1_inv : 1 / Real.exp (-(c - Δ)) = Real.exp (c - Δ) := by
    rw [one_div, ← Real.exp_neg, neg_neg]
  rw [h1_inv]
  have h1_mem : (1 : Fin 3) ∈ {i | p1FailsBet c Δ ε i ≤ ENNReal.ofReal (Real.exp (c - Δ))} := by
    simp [p1FailsBet]
  have h2_not : (2 : Fin 3) ∉ {i | p1FailsBet c Δ ε i ≤ ENNReal.ofReal (Real.exp (c - Δ))} := by
    simp only [mem_ofPred_eq, p1FailsBet, not_le]
    refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr ?_
    rw [Real.exp_lt_exp]
    have hpos2 : 0 < (1 - ε) * Δ / ε := div_pos (mul_pos (by linarith) hΔ) hε0
    linarith
  simp [Fin.sum_univ_three, smul_apply, p1FailsWeight1,
    Measure.dirac_apply', h1_mem, h2_not, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε)]

/-- **Proposition `prp:p1-fails`, part (i)**: for `p = 1`, the first winning-side moment is
`M_1 = (1 - ε) Δ ≤ Δ`, whereas `γ_1(α) = 1 - ε → 1` as `ε ↓ 0`. -/
theorem p1_fails_part_i {c Δ : ℝ} (hΔ : 0 < Δ) :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∫ i, max (logIncrementReal (p1FailsSeq c Δ ε) 0 i - c) 0 ∂p1FailsP1 ε = (1 - ε) * Δ ∧
        ∫ i, max (logIncrementReal (p1FailsSeq c Δ ε) 0 i - c) 0 ∂p1FailsP1 ε ≤ Δ) ∧
      Tendsto (fun ε ↦ fixedHorizonTypeII (p1FailsP1 ε) (p1FailsSeq c Δ ε) 1
        (Real.exp (-(c - Δ)))) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun ε hε0 hε1 ↦ ?_, ?_⟩
  · have hM1 : ∫ i, max (logIncrementReal (p1FailsSeq c Δ ε) 0 i - c) 0 ∂p1FailsP1 ε =
        (1 - ε) * Δ := by
      rw [integral_p1FailsP1 hε0 hε1, logIncrementReal_p1FailsSeq_zero_one,
        logIncrementReal_p1FailsSeq_zero_two]
      rw [show c - Δ - c = -Δ by ring, max_eq_right (neg_nonpos.mpr hΔ.le), mul_zero, zero_add,
        show c + (1 - ε) * Δ / ε - c = (1 - ε) * Δ / ε by ring,
        max_eq_left (div_nonneg (mul_nonneg (by linarith) hΔ.le) hε0.le)]
      field_simp [hε0.ne']
    exact ⟨hM1, by nlinarith⟩
  · have hlim : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have h0 : (1 : ℝ) - 0 = 1 := sub_zero 1
      rw [ContinuousAt, h0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (p1Fails_fixedHorizonTypeII hΔ hε.1 hε.2.le).symm

/-- **Proposition `prp:p1-fails`, part (ii)**: for `p ∈ (1, 2]` and `q = p / (p - 1)`,
`M_p = ε^{1 - p} (1 - ε)^p Δ^p`, `Δ^q / M_p^{q - 1} = ε (1 - ε)^{-q}`, and
`(-log γ_1(α)) / (Δ^q / M_p^{q - 1}) → 1` as `ε ↓ 0`. -/
theorem p1_fails_part_ii {c Δ p : ℝ} (hΔ : 0 < Δ) (hp1 : 1 < p) :
    let q : ℝ := p / (p - 1)
    let Mp : ℝ → ℝ := fun ε ↦
      ∫ i, (max (logIncrementReal (p1FailsSeq c Δ ε) 0 i - c) 0) ^ p ∂p1FailsP1 ε
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Mp ε = ε ^ (1 - p) * (1 - ε) ^ p * Δ ^ p ∧
        Δ ^ q / (Mp ε) ^ (q - 1) = ε * (1 - ε) ^ (-q)) ∧
      Tendsto (fun ε ↦
        (-Real.log (fixedHorizonTypeII (p1FailsP1 ε) (p1FailsSeq c Δ ε) 1
          (Real.exp (-(c - Δ))))) / (Δ ^ q / (Mp ε) ^ (q - 1))) (𝓝[>] 0) (𝓝 1) := by
  intro q Mp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hp_pos : 0 < p := by linarith
  have hMp_form : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Mp ε = ε ^ (1 - p) * (1 - ε) ^ p * Δ ^ p ∧
        Δ ^ q / (Mp ε) ^ (q - 1) = ε * (1 - ε) ^ (-q) := by
    intro ε hε0 hε1
    have h1ε : 0 < 1 - ε := by linarith
    have hMp_eq : Mp ε = ε ^ (1 - p) * (1 - ε) ^ p * Δ ^ p := by
      dsimp [Mp]
      rw [integral_p1FailsP1 hε0 hε1, logIncrementReal_p1FailsSeq_zero_one,
        logIncrementReal_p1FailsSeq_zero_two]
      rw [show c - Δ - c = -Δ by ring, max_eq_right (neg_nonpos.mpr hΔ.le),
        Real.zero_rpow hp_pos.ne', mul_zero, zero_add,
        show c + (1 - ε) * Δ / ε - c = (1 - ε) * Δ / ε by ring,
        max_eq_left (div_nonneg (mul_nonneg h1ε.le hΔ.le) hε0.le)]
      rw [Real.div_rpow (mul_nonneg h1ε.le hΔ.le) hε0.le, Real.mul_rpow h1ε.le hΔ.le]
      have hε_pow : ε * (1 / ε ^ p) = ε ^ (1 - p) := by
        rw [show 1 - p = 1 + -p by ring, Real.rpow_add hε0, Real.rpow_one,
          Real.rpow_neg hε0.le, one_div]
      calc
        ε * ((1 - ε) ^ p * Δ ^ p / ε ^ p)
            = (ε * (1 / ε ^ p)) * ((1 - ε) ^ p * Δ ^ p) := by ring
        _ = ε ^ (1 - p) * (1 - ε) ^ p * Δ ^ p := by rw [hε_pow]; ring
    refine ⟨hMp_eq, ?_⟩
    rw [hMp_eq]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg h1ε.le _))
        (Real.rpow_nonneg hΔ.le _),
      Real.mul_rpow (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg h1ε.le _),
      ← Real.rpow_mul hε0.le, ← Real.rpow_mul h1ε.le, ← Real.rpow_mul hΔ.le]
    have h1 : (1 - p) * (q - 1) = -1 := by
      dsimp [q]; field_simp [hp1_pos.ne']; ring
    have h2 : p * (q - 1) = q := by
      dsimp [q]; field_simp [hp1_pos.ne']; ring
    rw [h1, h2, Real.rpow_neg_one, Real.rpow_neg h1ε.le]
    have hΔq_ne : Δ ^ q ≠ 0 := (Real.rpow_pos_of_pos hΔ q).ne'
    field_simp [hε0.ne', hΔq_ne]
  refine ⟨hMp_form, ?_⟩
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 hsub
    simpa [Pi.neg_def] using hlog.neg
  have hlog_lim : Tendsto (fun ε : ℝ ↦ (-Real.log (1 - ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ hx.ne'
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hlog_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) hsub)
    refine h0.congr fun ε ↦ ?_
    simp [slope, sub_zero, div_eq_inv_mul]
  have hpow_lim : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ q) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ q) 0 :=
      ((continuous_const.sub continuous_id).continuousAt (x := 0)).rpow_const
        (Or.inr (div_nonneg hp_pos.le hp1_pos.le))
    have h0 : (1 - (0 : ℝ)) ^ q = 1 := by simp
    rw [ContinuousAt, h0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ ↦ ((-Real.log (1 - ε)) / ε) * (1 - ε) ^ q) (𝓝[>] 0) (𝓝 1) := by
    simpa using hlog_lim.mul hpow_lim
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  rw [p1Fails_fixedHorizonTypeII hΔ hε.1 hε.2.le, (hMp_form ε hε.1 hε.2.le).2,
    Real.rpow_neg h1ε.le]
  field_simp [hε.1.ne']

end P1Fails

/-! ### 2. Rung `2''`: crash tail and two-sided second moment (`hyp:crash2`, `cor:rung2pp`) -/

section Rung2DoublePrime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Rung `2''` hypothesis: crash tail and two-sided second moment** (`hyp:crash2`, `eq:h2`,
`eq:h2c`): `IsCrashTail E c a K ℱ P₁` and predictable `w_{0,n} ≥ 0` satisfying
`E_{P₁}[(L_n - c_n)^2 | ℱ_n] ≤ w_{0,n}` `P₁`-a.s. -/
def IsCrashTwoHyp (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a : ℝ) (K w0 : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) : Prop :=
  IsCrashTail E c a K ℱ P₁ ∧
    (∀ n : ℕ, Measurable[ℱ n] (w0 n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w0 n ω) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n]
      ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (w0 n ω))

/-- Definitional unfolding of `IsCrashTwoHyp`. -/
theorem isCrashTwoHyp_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a : ℝ) (K w0 : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) :
    IsCrashTwoHyp E c a K w0 ℱ P₁ =
      (IsCrashTail E c a K ℱ P₁ ∧
        (∀ n : ℕ, Measurable[ℱ n] (w0 n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w0 n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (w0 n ω))) := by
  rfl

/-- Characterization of `IsCrashTwoHyp`. -/
@[simp]
theorem isCrashTwoHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K w0 : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsCrashTwoHyp E c a K w0 ℱ P₁ ↔
      IsCrashTail E c a K ℱ P₁ ∧
        (∀ n : ℕ, Measurable[ℱ n] (w0 n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w0 n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (w0 n ω)) := by
  rfl

/-- Rung `2''` majorant (`eq:maj-rung2pp`):
`ψ_n(s) = w_{0,n} s^2 / 2 + K_n (s / a)^3 / (1 - s / a)` on `[0, a)`. -/
noncomputable def rung2ppMajorant (a : ℝ) (K w0 : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (w0 n ω * s ^ 2 / 2 + K n ω * (s / a) ^ 3 / (1 - s / a))

/-- Definitional unfolding of `rung2ppMajorant`. -/
theorem rung2ppMajorant_def (a : ℝ) (K w0 : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung2ppMajorant a K w0 n s ω =
      ENNReal.ofReal (w0 n ω * s ^ 2 / 2 + K n ω * (s / a) ^ 3 / (1 - s / a)) := by
  rfl

/-- Geometric tail series identity `∑' k : ℕ, (s / a) ^ (k + 3) = (s / a) ^ 3 / (1 - s / a)`
appearing in `eq:maj-rung2pp` for `0 ≤ s < a`. -/
theorem tsum_rpow_ge_three {a s : ℝ} (hs0 : 0 ≤ s) (hsa : s < a) :
    ∑' k : ℕ, (s / a) ^ (k + 3) = (s / a) ^ 3 / (1 - s / a) := by
  have ha0 : 0 < a := lt_of_le_of_lt hs0 hsa
  have h1 : 0 ≤ s / a := div_nonneg hs0 ha0.le
  have h2 : s / a < 1 := (div_lt_one ha0).mpr hsa
  have hfun : (fun k : ℕ ↦ (s / a) ^ (k + 3)) = fun k : ℕ ↦ (s / a) ^ 3 * (s / a) ^ k := by
    ext k; rw [pow_add, mul_comm]
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one h1 h2, ← div_eq_mul_inv]

/-- Exponential first-moment integral `∫ x in Ioi 0, x * Real.exp (-a * x) = 1 / a ^ 2`
for `a > 0`. -/
theorem integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), x * Real.exp (-a * x) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ -(a * x + 1) / a ^ 2 * Real.exp (-a * x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x * Real.exp (-a * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(a * t + 1) / a ^ 2) (-a / a ^ 2) x := by
      have ha1 : HasDerivAt (fun t : ℝ ↦ a * t + 1) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const 1
      convert ha1.neg.div_const (a ^ 2) using 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-a)).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']; ring
  have htend_ax : Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have htend1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htend_ax
    have h1 : Tendsto (fun x : ℝ ↦ (1 / a) * ((a * x) ^ 1 * Real.exp (-(a * x))))
        atTop (𝓝 0) := by
      simpa using h0.const_mul (1 / a)
    refine h1.congr fun x ↦ ?_
    simp only [pow_one, neg_mul]
    field_simp [ha.ne']
  have htend2 : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)))
  have htendF : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ -(1 / a) * (x * Real.exp (-a * x)) -
        (1 / a ^ 2) * Real.exp (-a * x)) atTop (𝓝 (-(1 / a) * 0 - (1 / a ^ 2) * 0)) :=
      (htend1.const_mul (-(1 / a))).sub (htend2.const_mul (1 / a ^ 2))
    simp only [mul_zero, sub_zero] at hlin
    refine hlin.congr fun x ↦ ?_
    dsimp [F]; field_simp [ha.ne']; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) htendF
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htendF
  refine ⟨hint, ?_⟩
  rw [hval]
  dsimp [F]
  simp
  ring

/-- Cubic crash-side integral `∫ x in Ioi 0, s * (exp (s x) - 1 - s x) * exp (-a x) =
(s / a)^3 / (1 - s / a)` for `0 ≤ s < a`. -/
theorem integral_crash_rung2pp {a s : ℝ} (hs0 : 0 ≤ s) (hsa : s < a) :
    IntegrableOn (fun x : ℝ ↦ s * (Real.exp (s * x) - 1 - s * x) * Real.exp (-a * x))
        (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), s * (Real.exp (s * x) - 1 - s * x) * Real.exp (-a * x) =
        (s / a) ^ 3 / (1 - s / a) := by
  have ha0 : 0 < a := lt_of_le_of_lt hs0 hsa
  have has : 0 < a - s := sub_pos.mpr hsa
  have ⟨hi1, hv1⟩ := integral_crash_rung2 hs0 hsa
  have ⟨hi2, hv2⟩ := integral_Ioi_mul_exp_neg_mul ha0
  have hfun : (fun x : ℝ ↦ s * (Real.exp (s * x) - 1 - s * x) * Real.exp (-a * x)) =
      fun x : ℝ ↦ s * (Real.exp (s * x) - 1) * Real.exp (-a * x) -
        s ^ 2 * (x * Real.exp (-a * x)) := by
    ext x; ring
  rw [hfun]
  refine ⟨hi1.sub (hi2.const_mul (s ^ 2)), ?_⟩
  rw [integral_sub hi1 (hi2.const_mul (s ^ 2)), integral_const_mul, hv1, hv2]
  field_simp [ha0.ne', has.ne']; ring

/-- **Majorant for rung `2''`** (`cor:rung2pp`, `eq:maj-rung2pp`): under `IsDriftCertificate` and
`IsCrashTwoHyp`, `rung2ppMajorant a K w0` is a predictable majorant on `sMax = ENNReal.ofReal a`. -/
theorem isMajorant_rung2pp {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K w0 : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (h : IsCrashTwoHyp E c a K w0 ℱ P₁) :
    IsMajorant E c (ENNReal.ofReal a) (rung2ppMajorant a K w0) ℱ P₁ := by
  obtain ⟨hcrash, hw0m, hw0nn, hw0bd⟩ := h
  have ha0 : 0 < a := hcrash.a_pos
  refine isMajorant_of_anchoredCondMGF_le (ENNReal.ofReal_pos.mpr ha0)
    (fun n s _ _ ↦ ?_) (fun n ω ↦ ?_) (fun n s hs0 hsa_enn ↦ ?_)
  · have hEq : rung2ppMajorant a K w0 n s =
        fun ω ↦ ENNReal.ofReal (w0 n ω * s ^ 2 / 2 + K n ω * (s / a) ^ 3 / (1 - s / a)) := by
      ext ω; exact rung2ppMajorant_def a K w0 n s ω
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp
      (((hw0m n).mul_const _).div_const _ |>.add
        (((hcrash.measurable_K n).mul_const _).div_const _))
  · simp [rung2ppMajorant_def]
  · have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hsa_enn
    have has : 0 < a - s := sub_pos.mpr hsa
    let Y : Ω → ℝ := fun ω ↦ c n ω - logIncrementReal E n ω
    let g : ℝ → ℝ := fun x ↦ s * (Real.exp (s * x) - 1 - s * x)
    have hL_eq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal := by
      ext ω; exact logIncrementReal_def E n ω
    have hL_meas : Measurable (logIncrementReal E n) :=
      hL_eq ▸ measurable_ereal_toReal.comp (ENNReal.measurable_log.comp (hEmeas n))
    have hY_meas : Measurable Y := ((hc.measurable_pred n).mono (ℱ.le n) le_rfl).sub hL_meas
    have hint_eq : ∀ ω, ∫ x in (0 : ℝ)..(max (Y ω) 0), g x =
        Real.exp (s * max (Y ω) 0) - 1 - s * max (Y ω) 0 -
          (s * max (Y ω) 0) ^ 2 / 2 := fun ω ↦ by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (max (Y ω) 0),
          HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) - 1 - s * t - (s * t) ^ 2 / 2)
            (g x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (s * t)) (s * Real.exp (s * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
        have h2 : HasDerivAt (fun t : ℝ ↦ s * t) s x := by
          simpa using (hasDerivAt_id x).const_mul s
        have h3 : HasDerivAt (fun t : ℝ ↦ (s * t) ^ 2 / 2) (s ^ 2 * x) x := by
          have hsq : HasDerivAt (fun t : ℝ ↦ (s * t) ^ 2) (2 * (s * x) * s) x := by
            simpa [Function.comp_def, pow_one] using (hasDerivAt_pow 2 (s * x)).comp x h2
          convert hsq.div_const 2 using 1
          ring
        convert ((h1.sub_const 1).sub h2).sub h3 using 1; dsimp [g]; ring
      have hcont : Continuous g := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp
    have hC_meas : Measurable (fun ω ↦ ENNReal.ofReal
        (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      simp_rw [hint_eq]
      have hYpos_meas : Measurable (fun ω ↦ max (Y ω) 0) := hY_meas.max measurable_const
      exact ENNReal.measurable_ofReal.comp
        ((((Real.measurable_exp.comp (measurable_const.mul hYpos_meas)).sub measurable_const).sub
          (measurable_const.mul hYpos_meas)).sub
            (((measurable_const.mul hYpos_meas).pow_const 2).div_const 2))
    have hsplit_pt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * Y ω) - 1 - s * Y ω)) ≤ᵐ[P₁]
        (fun ω ↦ ENNReal.ofReal (s ^ 2 / 2 * (logIncrementReal E n ω - c n ω) ^ 2) +
          ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      refine ae_of_all P₁ fun ω ↦ ?_
      dsimp only
      rw [hint_eq]
      have hsq_eq : (logIncrementReal E n ω - c n ω) ^ 2 = Y ω ^ 2 := by dsimp [Y]; ring
      rw [hsq_eq]
      rcases le_total (Y ω) 0 with hY0 | hY0
      · have hC_eq : max (Y ω) 0 = 0 := max_eq_right hY0
        rw [hC_eq]
        simp only [mul_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, ENNReal.ofReal_zero, add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have hq := exp_neg_sub_one_add_le_sq_div_two (mul_nonneg hs0 (neg_nonneg.mpr hY0))
        rw [show -(s * -Y ω) = s * Y ω by ring] at hq
        linarith [show (s * -Y ω) ^ 2 / 2 = s ^ 2 / 2 * Y ω ^ 2 by ring]
      · have hC_eq : max (Y ω) 0 = Y ω := max_eq_left hY0
        have hrem_nn : 0 ≤ Real.exp (s * Y ω) - 1 - s * Y ω - (s * Y ω) ^ 2 / 2 := by
          rw [← hC_eq, ← hint_eq]
          exact intervalIntegral.integral_nonneg (le_max_right (Y ω) 0) fun x hx ↦ by
            dsimp [g]; have := Real.add_one_le_exp (s * x); nlinarith [hx.1]
        rw [hC_eq, ← ENNReal.ofReal_add (by positivity) hrem_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [show s ^ 2 / 2 * Y ω ^ 2 = (s * Y ω) ^ 2 / 2 by ring]
    have hsplit_cond := condLExp_mono (mΩ := ℱ n) hsplit_pt
    have hadd_cond := condLExp_add_right
      (fun ω ↦ ENNReal.ofReal (s ^ 2 / 2 * (logIncrementReal E n ω - c n ω) ^ 2))
      hC_meas.aemeasurable (mΩ := ℱ n) (P := P₁)
    have hvar_cond : P₁⁻[fun ω ↦ ENNReal.ofReal
          (s ^ 2 / 2 * (logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (w0 n ω * s ^ 2 / 2) := by
      have hfactor : (fun ω ↦ ENNReal.ofReal
            (s ^ 2 / 2 * (logIncrementReal E n ω - c n ω) ^ 2)) =
          fun ω ↦ ENNReal.ofReal (s ^ 2 / 2) *
            ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) := by
        ext ω; rw [ENNReal.ofReal_mul (by positivity)]
      rw [hfactor]
      have hsm := condLExp_smul (P := P₁) (mΩ := ℱ n)
        (fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2))
        (ENNReal.measurable_ofReal.comp
          ((hL_meas.sub ((hc.measurable_pred n).mono (ℱ.le n) le_rfl)).pow_const 2)).aemeasurable
        (ENNReal.ofReal (s ^ 2 / 2))
      filter_upwards [hsm, hw0bd n] with ω hsmω hw0ω
      calc
        P₁⁻[fun ω' ↦ ENNReal.ofReal (s ^ 2 / 2) *
              ENNReal.ofReal ((logIncrementReal E n ω' - c n ω') ^ 2) | ℱ n] ω
            = ENNReal.ofReal (s ^ 2 / 2) *
                P₁⁻[fun ω' ↦ ENNReal.ofReal ((logIncrementReal E n ω' - c n ω') ^ 2) | ℱ n] ω :=
              hsmω
        _ ≤ ENNReal.ofReal (s ^ 2 / 2) * ENNReal.ofReal (w0 n ω) := mul_le_mul_right hw0ω _
        _ = ENNReal.ofReal (w0 n ω * s ^ 2 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have ⟨hg_exp, hg_val⟩ := integral_crash_rung2pp hs0 hsa
    have hg_cont : Continuous g := by fun_prop
    have hcrash_cond := condLExp_layercake_le_of_crashTail hEmeas hc.measurable_pred
      (fun k ↦ hc.ae_pos hEmeas k) hE_lt hcrash n
      hg_cont.measurable
      (fun x hx ↦ by
        dsimp [g]
        have := Real.add_one_le_exp (s * x)
        nlinarith [hx])
      (fun y _ ↦ hg_cont.intervalIntegrable 0 y) hg_exp
    have hmgf := anchoredCondMGF_le_one_add_condLExp_rem hEmeas hE_lt hc n hs0
    filter_upwards [hmgf, hsplit_cond, hadd_cond, hvar_cond, hcrash_cond] with
        ω h1 h2 h3 h4 h5
    have h2' : P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * Y ω') - 1 - s * Y ω') | ℱ n] ω ≤
        ENNReal.ofReal (w0 n ω * s ^ 2 / 2) +
          ENNReal.ofReal (K n ω * ((s / a) ^ 3 / (1 - s / a))) := by
      have h3' : P₁⁻[fun ω' ↦ ENNReal.ofReal
            (s ^ 2 / 2 * (logIncrementReal E n ω' - c n ω') ^ 2) +
          ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω =
        P₁⁻[fun ω' ↦ ENNReal.ofReal
            (s ^ 2 / 2 * (logIncrementReal E n ω' - c n ω') ^ 2) | ℱ n] ω +
          P₁⁻[fun ω' ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω := h3
      rw [← hg_val]
      exact (h2.trans_eq h3').trans (add_le_add h4 h5)
    have h1sa : 0 < 1 - s / a := sub_pos.mpr ((div_lt_one ha0).mpr hsa)
    have hnn1 : 0 ≤ w0 n ω * s ^ 2 / 2 :=
      div_nonneg (mul_nonneg (hw0nn n ω) (sq_nonneg s)) (by norm_num)
    have hnn2 : 0 ≤ K n ω * (s / a) ^ 3 / (1 - s / a) :=
      div_nonneg (mul_nonneg (hcrash.K_nonneg n ω) (pow_nonneg (div_nonneg hs0 ha0.le) 3)) h1sa.le
    have hpsi_val : EReal.exp (rung2ppMajorant a K w0 n s ω : EReal) =
        ENNReal.ofReal (Real.exp (w0 n ω * s ^ 2 / 2 + K n ω * (s / a) ^ 3 / (1 - s / a))) := by
      rw [rung2ppMajorant_def, EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg hnn1 hnn2),
        EReal.exp_coe]
    rw [hpsi_val]
    calc
      anchoredCondMGF P₁ ℱ E c n s ω
          ≤ 1 + P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * Y ω') - 1 - s * Y ω') | ℱ n] ω := h1
      _ ≤ 1 + (ENNReal.ofReal (w0 n ω * s ^ 2 / 2) +
            ENNReal.ofReal (K n ω * ((s / a) ^ 3 / (1 - s / a)))) := add_le_add_right h2' 1
      _ = ENNReal.ofReal (1 + (w0 n ω * s ^ 2 / 2 + K n ω * (s / a) ^ 3 / (1 - s / a))) := by
            rw [← mul_div_assoc, ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (add_nonneg hnn1 hnn2)]
      _ ≤ ENNReal.ofReal (Real.exp (w0 n ω * s ^ 2 / 2 +
            K n ω * (s / a) ^ 3 / (1 - s / a))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp_le := Real.add_one_le_exp
              (w0 n ω * s ^ 2 / 2 + K n ω * (s / a) ^ 3 / (1 - s / a))
            linarith

/-- Rung `2''` deterministic aggregate `Ψ(s) = w_0 s^2 / 2 + K (s / a)^3 / (1 - s / a)`
on `[0, a)`. -/
noncomputable def rung2ppAggregate (a K w0 : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (w0 * s ^ 2 / 2 + K * (s / a) ^ 3 / (1 - s / a))

/-- Definitional unfolding of `rung2ppAggregate`. -/
theorem rung2ppAggregate_def (a K w0 s : ℝ) :
    rung2ppAggregate a K w0 s =
      ENNReal.ofReal (w0 * s ^ 2 / 2 + K * (s / a) ^ 3 / (1 - s / a)) := by
  rfl

/-- **Rung `2''` type-II error bound** (`cor:rung2pp`, `eq:bound-rung2pp`): under
`IsDriftCertificate` and `IsCrashTwoHyp`, for deterministic aggregates `C`,
`K_tot ≥ ∑_{k < t} K_k`, and `W0_tot ≥ ∑_{k < t} w_{0,k}`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-Ψ^⋆(Δ_t))`. -/
theorem rung2pp_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K w0 : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (h : IsCrashTwoHyp E c a K w0 ℱ P₁)
    {C Ktot W0tot : ℕ → ℝ} (hC0 : C 0 = 0) (hK0 : Ktot 0 = 0) (hW0 : W0tot 0 = 0)
    (hC_le : ∀ t, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    (hK_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, K k ω ≤ Ktot t)
    (hW_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, w0 k ω ≤ W0tot t)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate (rateFun (ENNReal.ofReal a) (rung2ppAggregate a (Ktot t) (W0tot t))
          (deviation C α t)) := by
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  have hm := isMajorant_rung2pp hEmeas hE_lt hc h
  obtain ⟨hcrash, _, hw0nn, _⟩ := h
  have ha0 : 0 < a := hcrash.a_pos
  have hagg : IsAggregate c (ENNReal.ofReal a) (rung2ppMajorant a K w0) C
      (fun k ↦ rung2ppAggregate a (Ktot k) (W0tot k)) P₁ := by
    refine isAggregate_iff.mpr ⟨hC0, fun s ↦ by simp [rung2ppAggregate_def, hK0, hW0],
      fun k ↦ by simp [rung2ppAggregate_def], hC_le, fun k s hs0 hsa_enn ↦ ?_⟩
    have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hsa_enn
    have h1sa : 0 < 1 - s / a := sub_pos.mpr ((div_lt_one ha0).mpr hsa)
    filter_upwards [hK_le k, hW_le k] with ω hKω hWω
    have hsum_eq : ∑ j ∈ Finset.range k, rung2ppMajorant a K w0 j s ω =
        ENNReal.ofReal (∑ j ∈ Finset.range k,
          (w0 j ω * s ^ 2 / 2 + K j ω * (s / a) ^ 3 / (1 - s / a))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · rfl
      · intro j _
        exact add_nonneg (div_nonneg (mul_nonneg (hw0nn j ω) (sq_nonneg s)) (by norm_num))
          (div_nonneg (mul_nonneg (hcrash.K_nonneg j ω) (pow_nonneg (div_nonneg hs0 ha0.le) 3))
            h1sa.le)
    rw [hsum_eq, rung2ppAggregate_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range k, w0 j ω * s ^ 2 / 2 =
        (∑ j ∈ Finset.range k, w0 j ω) * s ^ 2 / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    have h2 : ∑ j ∈ Finset.range k, K j ω * (s / a) ^ 3 / (1 - s / a) =
        (∑ j ∈ Finset.range k, K j ω) * (s / a) ^ 3 / (1 - s / a) := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [h1, h2]
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWω (sq_nonneg s)) (by norm_num))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKω (pow_nonneg (div_nonneg hs0 ha0.le) 3)) h1sa.le)
  exact master_typeII_bound_of_combined hE hE_lt hc.measurable_pred hm
    hagg.isCombinedAggregate t hα0 hα1

/-- **Unique optimizing tilt for rung `2''`** (`cor:rung2pp`, `eq:sstar-rung2pp`): when `a > 0`,
`K > 0`, `w_0 ≥ 0`, and `Δ > 0`, there is a unique `u* ∈ (0, 1)` solving
`a w_0 u* + K / a * (u*^2 (3 - 2 u*) / (1 - u*)^2) = Δ`, and `s* = a u* ∈ (0, a)` uniquely attains
`rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ`. -/
theorem rung2pp_optimising_tilt_exists_unique {a K w0 Δ : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hw0 : 0 ≤ w0) (hΔ : 0 < Δ) :
    ∃! uStar : ℝ, 0 < uStar ∧ uStar < 1 ∧
      a * w0 * uStar + K / a * (uStar ^ 2 * (3 - 2 * uStar) / (1 - uStar) ^ 2) = Δ ∧
      rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ =
        ENNReal.ofReal ((a * uStar) * Δ - (rung2ppAggregate a K w0 (a * uStar)).toReal) := by
  let φ : ℝ → ℝ := fun s ↦ w0 * s ^ 2 / 2 + K * (s / a) ^ 3 / (1 - s / a)
  let φ' : ℝ → ℝ := fun s ↦
    a * w0 * (s / a) + K / a * ((s / a) ^ 2 * (3 - 2 * (s / a)) / (1 - s / a) ^ 2)
  have hφ_eq : ∀ s, 0 ≤ s → s < a → (rung2ppAggregate a K w0 s).toReal = φ s := fun s hs0 hsa ↦ by
    rw [rung2ppAggregate_def, ENNReal.toReal_ofReal]
    have h1sa : 0 < 1 - s / a := sub_pos.mpr ((div_lt_one ha).mpr hsa)
    exact add_nonneg (div_nonneg (mul_nonneg hw0 (sq_nonneg s)) (by norm_num))
      (div_nonneg (mul_nonneg hK.le (pow_nonneg (div_nonneg hs0 ha.le) 3)) h1sa.le)
  have hhasDeriv : ∀ s ∈ Ioo 0 a, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have h1sa : 1 - s / a ≠ 0 := (sub_pos.mpr ((div_lt_one ha).mpr hs.2)).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ w0 * t ^ 2 / 2) (w0 * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul w0).div_const 2 using 1; ring
    have hu : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) s := by
      simpa using (hasDerivAt_id s).div_const a
    have hnum : HasDerivAt (fun t : ℝ ↦ K * (t / a) ^ 3) (3 * K / a * (s / a) ^ 2) s := by
      have hcube : HasDerivAt (fun t : ℝ ↦ (t / a) ^ 3) ((3 : ℕ) * (s / a) ^ 2 * (1 / a)) s := by
        simpa [Function.comp_def] using (hasDerivAt_pow 3 (s / a)).comp s hu
      convert hcube.const_mul K using 1
      push_cast; ring
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t / a) (-1 / a) s := by
      convert hu.const_sub 1 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ K * (t / a) ^ 3 / (1 - t / a))
        (K / a * ((s / a) ^ 2 * (3 - 2 * (s / a)) / (1 - s / a) ^ 2)) s := by
      convert hnum.div hden h1sa using 1
      field_simp [ha.ne', h1sa]; ring
    convert h1.add h2 using 1; dsimp [φ']; field_simp [ha.ne']
  have hderiv_toReal : ∀ s ∈ Ioo 0 a,
      HasDerivAt (fun t ↦ (rung2ppAggregate a K w0 t).toReal) (φ' s) s := fun s hs ↦ by
    refine (hhasDeriv s hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact hφ_eq t ht.1.le ht.2
  have hφ'_mono : StrictMonoOn φ' (Ico 0 a) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    dsimp [φ']
    have hu1 : 0 ≤ s₁ / a := div_nonneg hs₁.1 ha.le
    have hu2 : s₂ / a < 1 := (div_lt_one ha).mpr hs₂.2
    have hult : s₁ / a < s₂ / a := div_lt_div_of_pos_right hlt ha
    have h1 : a * w0 * (s₁ / a) ≤ a * w0 * (s₂ / a) :=
      mul_le_mul_of_nonneg_left hult.le (by positivity)
    have h2 : K / a * ((s₁ / a) ^ 2 * (3 - 2 * (s₁ / a)) / (1 - s₁ / a) ^ 2) <
        K / a * ((s₂ / a) ^ 2 * (3 - 2 * (s₂ / a)) / (1 - s₂ / a) ^ 2) := by
      refine mul_lt_mul_of_pos_left ?_ (div_pos hK ha)
      have hid : ∀ u : ℝ, u ≠ 1 →
          u ^ 2 * (3 - 2 * u) / (1 - u) ^ 2 =
            u ^ 2 * (1 / (1 - u) ^ 2 + 2 / (1 - u)) := fun u hu ↦ by
        have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
        field_simp [h1u]; ring
      rw [hid (s₁ / a) (lt_trans hult hu2).ne, hid (s₂ / a) hu2.ne]
      have h1u1 : 0 < 1 - s₁ / a := sub_pos.mpr (lt_trans hult hu2)
      have h1u2 : 0 < 1 - s₂ / a := sub_pos.mpr hu2
      have h1u_lt : 1 - s₂ / a < 1 - s₁ / a := by linarith
      have ht1 : 1 / (1 - s₁ / a) ^ 2 < 1 / (1 - s₂ / a) ^ 2 :=
        div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos h1u2)
          (sq_lt_sq' (by linarith) h1u_lt)
      have ht2 : 2 / (1 - s₁ / a) < 2 / (1 - s₂ / a) :=
        div_lt_div_of_pos_left (by norm_num) h1u2 h1u_lt
      have hsq_le : (s₁ / a) ^ 2 < (s₂ / a) ^ 2 :=
        sq_lt_sq' (by linarith) hult
      exact mul_lt_mul'' hsq_le (add_lt_add ht1 ht2) (sq_nonneg _) (by positivity)
    linarith
  have hφ'_cont : ContinuousOn φ' (Ico 0 a) := by
    refine ContinuousOn.add (by fun_prop) ?_
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    exact pow_ne_zero 2 (sub_pos.mpr ((div_lt_one ha).mpr hs.2)).ne'
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  -- Find `b ∈ (0, a)` with `Δ < φ' b`.
  set δ : ℝ := min (1 / 2) (1 / (2 * (1 + Real.sqrt (a * Δ / K))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set b : ℝ := a * (1 - δ)
  have hb0 : 0 < b := mul_pos ha (sub_pos.mpr hδ_lt)
  have hba : b < a := by nlinarith
  have hφ'b : Δ < φ' b := by
    have hub : b / a = 1 - δ := mul_div_cancel_left₀ (1 - δ) ha.ne'
    have h1 : 0 ≤ a * w0 * (b / a) := by positivity
    have h2 : Δ < K / a * ((b / a) ^ 2 * (3 - 2 * (b / a)) / (1 - b / a) ^ 2) := by
      rw [hub, show 1 - (1 - δ) = δ by ring]
      have hnum_ge : 1 / 4 ≤ (1 - δ) ^ 2 * (3 - 2 * (1 - δ)) := by
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        nlinarith
      have hδ_bound : δ ≤ 1 / (2 * (1 + Real.sqrt (a * Δ / K))) := min_le_right _ _
      have hden_pos : 0 < 2 * (1 + Real.sqrt (a * Δ / K)) := by positivity
      have hinv_ge : 2 * (1 + Real.sqrt (a * Δ / K)) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ_pos]
        have := (le_div_iff₀ hden_pos).mp hδ_bound
        linarith
      have hsq : 4 * (a * Δ / K) < 1 / δ ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt (a * Δ / K) := Real.sqrt_nonneg _
        have hsq1 : (2 * (1 + Real.sqrt (a * Δ / K))) ^ 2 ≤ (1 / δ) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hinv_ge 2
        have hexp : (2 * (1 + Real.sqrt (a * Δ / K))) ^ 2 =
            4 + 8 * Real.sqrt (a * Δ / K) + 4 * (a * Δ / K) := by
          nlinarith [Real.sq_sqrt (div_nonneg (mul_pos ha hΔ).le hK.le)]
        have hpos_val : 0 < a * Δ / K := by positivity
        rw [one_div_pow] at hsq1
        nlinarith
      have hdiv_ge : a * Δ / K < (1 / 4) / δ ^ 2 := by
        rw [div_div, lt_div_iff₀ (by positivity)]
        have : 4 * (a * Δ / K) * δ ^ 2 < 1 := by
          have hmul := mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hδ_pos)
          rwa [div_mul_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'] at hmul
        linarith
      have hquot_lt : a * Δ / K < (1 - δ) ^ 2 * (3 - 2 * (1 - δ)) / δ ^ 2 :=
        lt_of_lt_of_le hdiv_ge (div_le_div_of_nonneg_right hnum_ge (sq_nonneg δ))
      calc
        Δ = K / a * (a * Δ / K) := by field_simp [ha.ne', hK.ne']
        _ < K / a * ((1 - δ) ^ 2 * (3 - 2 * (1 - δ)) / δ ^ 2) :=
              mul_lt_mul_of_pos_left hquot_lt (div_pos hK ha)
    dsimp [φ']; linarith
  have hmem : Δ ∈ Icc (φ' 0) (φ' b) := ⟨by linarith [hφ'0], hφ'b.le⟩
  obtain ⟨sStar, hsStar_Icc, hsStar_eq⟩ :=
    intermediate_value_Icc hb0.le (hφ'_cont.mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hba⟩) hmem
  have hsStar0 : 0 < sStar := by
    rcases eq_or_lt_of_le hsStar_Icc.1 with h0 | hpos
    · rw [← h0, hφ'0] at hsStar_eq; linarith
    · exact hpos
  have hsStar_lt : sStar < a := lt_of_le_of_lt hsStar_Icc.2 hba
  have hS_eq : {s : ℝ | 0 < s ∧ ENNReal.ofReal s < ENNReal.ofReal a} = Ioo 0 a := by
    ext s; simp only [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff ha]
  have hconv : StrictConvexOn ℝ {s : ℝ | 0 < s ∧ ENNReal.ofReal s < ENNReal.ofReal a}
      (fun t ↦ (rung2ppAggregate a K w0 t).toReal) := by
    rw [hS_eq]
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 a)
      (fun s hs ↦ (hderiv_toReal s hs).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioo]
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [(hderiv_toReal s₁ hs₁).deriv, (hderiv_toReal s₂ hs₂).deriv]
    exact hφ'_mono ⟨hs₁.1.le, hs₁.2⟩ ⟨hs₂.1.le, hs₂.2⟩ hlt
  have hcont0 : ContinuousWithinAt (fun t ↦ (rung2ppAggregate a K w0 t).toReal) (Ici 0) 0 := by
    have hφ_cont : ContinuousWithinAt φ (Ici 0) 0 := by
      refine ContinuousWithinAt.add (by fun_prop) ?_
      refine ContinuousWithinAt.div (by fun_prop) (by fun_prop) ?_
      simp
    refine hφ_cont.congr_of_eventuallyEq ?_ (hφ_eq 0 le_rfl ha)
    filter_upwards [Ico_mem_nhdsGE ha] with t ht
    exact hφ_eq t ht.1 ht.2
  have hmaster := master_optimising_tilt_interior
    (sMax := ENNReal.ofReal a) (Ψ := rung2ppAggregate a K w0) (Δ := Δ) (sStar := sStar)
    (by simp [rung2ppAggregate_def]) (fun s _ _ ↦ by simp [rung2ppAggregate_def]) hcont0
    (fun s hs0 hsa_e ↦
      (hderiv_toReal s ⟨hs0, (ENNReal.ofReal_lt_ofReal_iff ha).mp hsa_e⟩).differentiableAt)
    hconv hsStar0 ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hsStar_lt)
    ((hderiv_toReal sStar ⟨hsStar0, hsStar_lt⟩).deriv.trans hsStar_eq)
  refine ⟨sStar / a, ⟨div_pos hsStar0 ha, (div_lt_one ha).mpr hsStar_lt, ?_, ?_⟩, ?_⟩
  · exact hsStar_eq
  · rw [mul_div_cancel₀ _ ha.ne']; exact hmaster.2.2.2
  · rintro u ⟨hu0, hu1, hcrit, _⟩
    have hs_eq := hmaster.1 (a * u) (mul_pos ha hu0)
      ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by nlinarith))
      ((hderiv_toReal (a * u) ⟨mul_pos ha hu0, by nlinarith⟩).deriv.trans (by
        dsimp [φ']; rw [mul_div_cancel_left₀ u ha.ne']; exact hcrit))
    rw [← hs_eq, mul_div_cancel_left₀ u ha.ne']

/-- **Small-gap bound for rung `2''`** (`cor:rung2pp`, `eq:rung2pp-small`): when `a > 0`, `K ≥ 0`,
`w_0 > 0`, and `0 ≤ Δ ≤ a w_0 / 2`,
`ENNReal.ofReal (Δ^2 / (2 w_0) * (1 - 4 K Δ / (a^3 w_0^2))) ≤
  rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ`. -/
theorem rung2pp_small_gap_le {a K w0 Δ : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hw0 : 0 < w0)
    (hΔ0 : 0 ≤ Δ) (hΔ_small : Δ ≤ a * w0 / 2) :
    ENNReal.ofReal (Δ ^ 2 / (2 * w0) * (1 - 4 * K * Δ / (a ^ 3 * w0 ^ 2))) ≤
      rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ := by
  set s : ℝ := Δ / w0
  have hs0 : 0 ≤ s := div_nonneg hΔ0 hw0.le
  have hs_half : s ≤ a / 2 := (div_le_iff₀ hw0).mpr (by linarith)
  have hsa : s < a := lt_of_le_of_lt hs_half (half_lt_self ha)
  have h1sa : 1 / 2 ≤ 1 - s / a := by
    have : s / a ≤ 1 / 2 := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  have hΨ_tr : (rung2ppAggregate a K w0 s).toReal =
      w0 * s ^ 2 / 2 + K * (s / a) ^ 3 / (1 - s / a) := by
    rw [rung2ppAggregate_def, ENNReal.toReal_ofReal]
    exact add_nonneg (div_nonneg (mul_nonneg hw0.le (sq_nonneg s)) (by norm_num))
      (div_nonneg (mul_nonneg hK (pow_nonneg (div_nonneg hs0 ha.le) 3)) (by linarith))
  have hle_rf := le_rateFun (sMax := ENNReal.ofReal a) (Ψ := rung2ppAggregate a K w0) (x := Δ)
    hs0 ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hsa) (by simp [rung2ppAggregate_def])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle_rf
  rw [hΨ_tr]
  have hrem : K * (s / a) ^ 3 / (1 - s / a) ≤
      Δ ^ 2 / (2 * w0) * (4 * K * Δ / (a ^ 3 * w0 ^ 2)) := by
    have hdiv : K * (s / a) ^ 3 / (1 - s / a) ≤ K * (s / a) ^ 3 / (1 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hK (pow_nonneg (div_nonneg hs0 ha.le) 3))
        (by norm_num) h1sa
    have heq : K * (s / a) ^ 3 / (1 / 2) =
        Δ ^ 2 / (2 * w0) * (4 * K * Δ / (a ^ 3 * w0 ^ 2)) := by
      dsimp [s]; field_simp [ha.ne', hw0.ne']; ring
    rwa [heq] at hdiv
  have hquad : s * Δ - w0 * s ^ 2 / 2 = Δ ^ 2 / (2 * w0) := by
    dsimp [s]; field_simp [hw0.ne']; ring
  linarith

/-- **Large-gap bound for rung `2''`** (`cor:rung2pp`, `eq:rung2pp-large`): when `a > 0`, `K > 0`,
`w_0 ≥ 0`, and `a Δ > K`,
`ENNReal.ofReal (a Δ - 2 √(K a Δ) - a^2 w_0 / 2) ≤
  rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ`. -/
theorem rung2pp_large_gap_le {a K w0 Δ : ℝ} (ha : 0 < a) (hK : 0 < K) (hw0 : 0 ≤ w0)
    (hΔ_large : K < a * Δ) :
    ENNReal.ofReal (a * Δ - 2 * Real.sqrt (K * a * Δ) - a ^ 2 * w0 / 2) ≤
      rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ := by
  have haΔ : 0 < a * Δ := lt_trans hK hΔ_large
  have hΔ : 0 < Δ := pos_of_mul_pos_right haΔ ha.le
  set r : ℝ := Real.sqrt (K / (a * Δ))
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hK haΔ)
  have hr1 : r < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one haΔ]
    exact hΔ_large
  set s : ℝ := a * (1 - r)
  have hs0 : 0 ≤ s := mul_nonneg ha.le (sub_nonneg.mpr hr1.le)
  have hsa : s < a := by nlinarith
  have h1sa : 1 - s / a = r := by
    dsimp [s]; rw [mul_div_cancel_left₀ _ ha.ne']; ring
  have hΨ_tr : (rung2ppAggregate a K w0 s).toReal =
      w0 * s ^ 2 / 2 + K * (s / a) ^ 3 / (1 - s / a) := by
    rw [rung2ppAggregate_def, ENNReal.toReal_ofReal]
    rw [h1sa]
    exact add_nonneg (div_nonneg (mul_nonneg hw0 (sq_nonneg s)) (by norm_num))
      (div_nonneg (mul_nonneg hK.le (pow_nonneg (div_nonneg hs0 ha.le) 3)) hr0.le)
  have hle_rf := le_rateFun (sMax := ENNReal.ofReal a) (Ψ := rung2ppAggregate a K w0) (x := Δ)
    hs0 ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hsa) (by simp [rung2ppAggregate_def])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle_rf
  rw [hΨ_tr, h1sa]
  have hr_mul_Δ : r * Δ = Real.sqrt (K * a * Δ) / a := by
    have hsq : (Real.sqrt (K / (a * Δ)) * Δ) ^ 2 = (Real.sqrt (K * a * Δ) / a) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hK.le haΔ.le),
        Real.sq_sqrt (by positivity)]
      field_simp [ha.ne', hΔ.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hK_div_r : K / r = Real.sqrt (K * a * Δ) := by
    have hsq : (K / Real.sqrt (K / (a * Δ))) ^ 2 = (Real.sqrt (K * a * Δ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (div_nonneg hK.le haΔ.le), Real.sq_sqrt (by positivity)]
      field_simp [hK.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hsΔ : s * Δ = a * Δ - Real.sqrt (K * a * Δ) := by
    calc
      s * Δ = a * Δ - a * (r * Δ) := by dsimp [s]; ring
      _ = a * Δ - a * (Real.sqrt (K * a * Δ) / a) := by rw [hr_mul_Δ]
      _ = a * Δ - Real.sqrt (K * a * Δ) := by
            rw [mul_div_cancel₀ (Real.sqrt (K * a * Δ)) ha.ne']
  have hquad : w0 * s ^ 2 / 2 ≤ a ^ 2 * w0 / 2 := by
    have hs_sq : s ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hsa.le
    nlinarith
  have hcube : K * (s / a) ^ 3 / r ≤ Real.sqrt (K * a * Δ) := by
    have hsu1 : s / a ≤ 1 := (div_le_one ha).mpr hsa.le
    have hsu3 : (s / a) ^ 3 ≤ 1 := pow_le_one₀ (div_nonneg hs0 ha.le) hsu1
    calc
      K * (s / a) ^ 3 / r ≤ K * 1 / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsu3 hK.le) hr0.le
      _ = K / r := by ring
      _ = Real.sqrt (K * a * Δ) := hK_div_r
  linarith

/-- **Sub-gamma pointwise domination** (`rem:rung2pp`): for `a > 0`, `w_0 ≥ 0`, and
`0 ≤ s < a`, with `w = max w_0 (2 K / a^2)`,
`rung2ppAggregate a K w0 s ≤ ENNReal.ofReal (w * s ^ 2 / (2 * (1 - s / a)))`. -/
theorem rung2ppAggregate_le_subGamma {a K w0 s : ℝ} (ha : 0 < a) (hw0 : 0 ≤ w0)
    (hs0 : 0 ≤ s) (hsa : s < a) :
    rung2ppAggregate a K w0 s ≤
      ENNReal.ofReal (max w0 (2 * K / a ^ 2) * s ^ 2 / (2 * (1 - s / a))) := by
  rw [rung2ppAggregate_def]
  refine ENNReal.ofReal_le_ofReal ?_
  set w : ℝ := max w0 (2 * K / a ^ 2)
  set u : ℝ := s / a
  have hu0 : 0 ≤ u := div_nonneg hs0 ha.le
  have hu1 : u < 1 := (div_lt_one ha).mpr hsa
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hw_ge0 : w0 ≤ w := le_max_left _ _
  have hw_geK : 2 * K / a ^ 2 ≤ w := le_max_right _ _
  have hw_nn : 0 ≤ w := le_trans hw0 hw_ge0
  have hs_eq : s = a * u := (mul_div_cancel₀ s ha.ne').symm
  have hstep1 : K * u ^ 3 / (1 - u) ≤ a ^ 2 * u ^ 2 / 2 * (w * u / (1 - u)) := by
    have h2K : 2 * K ≤ w * a ^ 2 := (div_le_iff₀ (sq_pos_of_pos ha)).mp hw_geK
    have hK_le : K ≤ a ^ 2 * w / 2 := by linarith
    calc
      K * u ^ 3 / (1 - u) ≤ (a ^ 2 * w / 2) * u ^ 3 / (1 - u) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (pow_nonneg hu0 3)) h1u.le
      _ = a ^ 2 * u ^ 2 / 2 * (w * u / (1 - u)) := by ring
  have hstep2 : a ^ 2 * u ^ 2 / 2 * (w * u / (1 - u)) ≤
      a ^ 2 * u ^ 2 / 2 * (w / (1 - u) - w0) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : w * u / (1 - u) = w / (1 - u) - w := by field_simp [h1u.ne']; ring
    linarith
  have hstep3 : w0 * s ^ 2 / 2 + a ^ 2 * u ^ 2 / 2 * (w / (1 - u) - w0) =
      w * s ^ 2 / (2 * (1 - u)) := by
    rw [hs_eq]; field_simp [h1u.ne']; ring
  linarith

/-- **Sub-gamma closed-form bounds and optimizer** (`rem:rung2pp`): for `a > 0`, `Δ ≥ 0`, and
`w > 0` with `max w_0 (2 K / a^2) ≤ w`, the rung-`2''` rate function is bounded below by both
`w a^2 h_1(Δ / (w a))` and `Δ^2 / (2 (w + Δ / a))`, and the sub-gamma tilt
`s* = a (1 - (1 + 2 Δ / (w a))^{-1/2})` lies in `[0, a)` and attains `w a^2 h_1(Δ / (w a))`. -/
theorem rung2pp_subGamma_rate_bounds {a K w0 w Δ : ℝ} (ha : 0 < a) (hw0 : 0 ≤ w0)
    (hw : 0 < w) (hw_ge : max w0 (2 * K / a ^ 2) ≤ w) (hΔ : 0 ≤ Δ) :
    ENNReal.ofReal (w * a ^ 2 * ProbabilityTheory.subGammaRate (Δ / (w * a))) ≤
        rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ ∧
      ENNReal.ofReal (Δ ^ 2 / (2 * (w + Δ / a))) ≤
        rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ ∧
      let sStar : ℝ := a * (1 - (1 + 2 * Δ / (w * a)) ^ (-(1 / 2 : ℝ)))
      0 ≤ sStar ∧ sStar < a ∧
        sStar * Δ - w * sStar ^ 2 / (2 * (1 - sStar / a)) =
          w * a ^ 2 * ProbabilityTheory.subGammaRate (Δ / (w * a)) := by
  let vNN : ℝ≥0 := ⟨w, hw.le⟩
  let cNN : ℝ≥0 := ⟨1 / a, by positivity⟩
  have hv_eq : (vNN : ℝ) = w := rfl
  have hc_eq : (cNN : ℝ) = 1 / a := rfl
  have hv_pos : 0 < vNN := hw
  have hc_pos : 0 < cNN := by change (0 : ℝ) < 1 / a; positivity
  let sOpt : ℝ := ProbabilityTheory.subGammaOptTilt vNN cNN Δ
  have hsOpt_eq : sOpt = a * (1 - (1 + 2 * Δ / (w * a)) ^ (-(1 / 2 : ℝ))) := by
    dsimp [sOpt]
    rw [ProbabilityTheory.subGammaOptTilt_def, hv_eq, hc_eq]
    have harg : 1 + 2 * (1 / a) * Δ / w = 1 + 2 * Δ / (w * a) := by
      field_simp [ha.ne', hw.ne']
    rw [harg, Real.sqrt_eq_rpow,
      Real.rpow_neg (by positivity : 0 ≤ 1 + 2 * Δ / (w * a)), one_div]
    field_simp [ha.ne']
  have hs0 : 0 ≤ sOpt := ProbabilityTheory.subGammaOptTilt_nonneg hv_pos hc_pos hΔ
  have hcs_lt : (cNN : ℝ) * sOpt < 1 :=
    ProbabilityTheory.mul_subGammaOptTilt_lt_one hv_pos hc_pos hΔ
  have hsa : sOpt < a := by
    rw [hc_eq, one_div_mul_eq_div, div_lt_one ha] at hcs_lt
    exact hcs_lt
  have hleg := ProbabilityTheory.subGammaOptTilt_legendre_eq hv_pos hc_pos hΔ
  rw [hv_eq, hc_eq] at hleg
  have hleg_rw : sOpt * Δ - w * sOpt ^ 2 / (2 * (1 - sOpt / a)) =
      w * a ^ 2 * ProbabilityTheory.subGammaRate (Δ / (w * a)) := by
    have h1 : w * sOpt ^ 2 / (2 * (1 - sOpt / a)) = w * sOpt ^ 2 / (2 * (1 - 1 / a * sOpt)) := by
      rw [one_div_mul_eq_div]
    have h2 : w * a ^ 2 = w / (1 / a) ^ 2 := by field_simp [ha.ne']
    have h3 : Δ / (w * a) = 1 / a * Δ / w := by field_simp [ha.ne', hw.ne']
    rw [h1, h2, h3]
    exact hleg
  have h1sa : 0 < 1 - sOpt / a := sub_pos.mpr ((div_lt_one ha).mpr hsa)
  have hΨ_le : (rung2ppAggregate a K w0 sOpt).toReal ≤
      w * sOpt ^ 2 / (2 * (1 - sOpt / a)) := by
    have hdom := rung2ppAggregate_le_subGamma (K := K) ha hw0 hs0 hsa
    have hmon := mul_le_mul_of_nonneg_right hw_ge
      (div_nonneg (sq_nonneg sOpt) (mul_pos (by norm_num : (0 : ℝ) < 2) h1sa).le)
    have htr := (ENNReal.toReal_le_toReal
      (by simp [rung2ppAggregate_def]) ENNReal.ofReal_ne_top).mpr hdom
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    calc
      (rung2ppAggregate a K w0 sOpt).toReal ≤
          max w0 (2 * K / a ^ 2) * sOpt ^ 2 / (2 * (1 - sOpt / a)) := htr
      _ = max w0 (2 * K / a ^ 2) * (sOpt ^ 2 / (2 * (1 - sOpt / a))) := by ring
      _ ≤ w * (sOpt ^ 2 / (2 * (1 - sOpt / a))) := hmon
      _ = w * sOpt ^ 2 / (2 * (1 - sOpt / a)) := by ring
  have hrf_ge : ENNReal.ofReal (w * a ^ 2 * ProbabilityTheory.subGammaRate (Δ / (w * a))) ≤
      rateFun (ENNReal.ofReal a) (rung2ppAggregate a K w0) Δ := by
    have hle_rf := le_rateFun (sMax := ENNReal.ofReal a) (Ψ := rung2ppAggregate a K w0) (x := Δ)
      hs0 ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hsa) (by simp [rung2ppAggregate_def])
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle_rf
    linarith
  have hbern := ProbabilityTheory.div_le_mul_subGammaRate hv_pos hc_pos hΔ
  rw [hv_eq, hc_eq] at hbern
  have hbern_rw : Δ ^ 2 / (2 * (w + Δ / a)) ≤
      w * a ^ 2 * ProbabilityTheory.subGammaRate (Δ / (w * a)) := by
    have h1 : Δ ^ 2 / (2 * (w + Δ / a)) = Δ ^ 2 / (2 * (w + 1 / a * Δ)) := by
      rw [one_div_mul_eq_div]
    have h2 : w * a ^ 2 = w / (1 / a) ^ 2 := by field_simp [ha.ne']
    have h3 : Δ / (w * a) = 1 / a * Δ / w := by field_simp [ha.ne', hw.ne']
    rw [h1, h2, h3]
    exact hbern
  refine ⟨hrf_ge, le_trans (ENNReal.ofReal_le_ofReal hbern_rw) hrf_ge, ?_⟩
  dsimp only
  rw [← hsOpt_eq]
  exact ⟨hs0, hsa, hleg_rw⟩

end Rung2DoublePrime

end Papers.arxiv_2609_27766
