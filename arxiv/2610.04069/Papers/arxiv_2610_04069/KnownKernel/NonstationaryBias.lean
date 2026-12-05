module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.MarkovChain.StochasticOperator
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_04069.KnownKernel.CLTAndSummability
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.HasLawExists
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Known-Kernel Look-Ahead Estimators: Non-Stationary Bias Analysis

Formalizes the non-stationary bias formulas and monotonicity/negligibility results of
Subsection 2.3 (`subsec:known-kernel-non-stationary`) and Appendices 1.5–1.7 of
`arXiv:2610.04069v1`:

* **Non-stationary bias formulas (`eq:formula:bias:markov`, Appendix 1.5)**:
  `integral_lookAheadEst_eq_of_isIidScheme_nonstationary`,
  `pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme`,
  `pointwiseBias_lookAheadEst_eq_of_isIidScheme`,
  `summable_sq_pointwiseBias_lookAheadEst_of_isIidScheme`,
  `integral_lookAheadEst_eq_of_isMarkovScheme_nonstationary`,
  `pointwiseBias_lookAheadEst_eq_of_isMarkovScheme`,
  `pointwiseBias_lookAheadEst_eq_tsum_of_isMarkovScheme`, and
  `summable_sq_pointwiseBias_lookAheadEst_of_isMarkovScheme`.
* **Proposition 2.4 (`prop:bias-decreasing-iid`)**: `prop_2_4_bias_decreasing` and 3-state
  counterexample `biasCounterKernel` (`prop_2_4_reversible_bias_increase_counterexample`).
* **Proposition 2.6 (`prop:bias-negligible`) & Remark 2.2 (bias uniformity)**:
  `totalSqBias_pow_avg_le_of_tvDist`, `totalSqBias_lookAheadEst_le_of_tvDist`,
  `rem_2_2_uniform_bias_bound`, and `prop_2_6_bias_negligible`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 0. Shared Measure, Kernel, and Summability Helpers -/

section Helpers

section PureReal

/-- Product of two reals in `[0, ∞) × (-∞, 1]` with the first `≤ 1` is at most `1`. -/
lemma mul_le_one_of_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_right ha0 hb1).trans ha1

/-- Difference of two numbers in `[0, 1]` has absolute value at most `1`. -/
lemma abs_sub_le_one_of_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : |a - b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Reindexing `∑ i ∈ Icc 1 n, f (i - 1) = ∑ m ∈ range n, f m`. -/
lemma sum_Icc_sub_one_eq_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, f (i - 1) = ∑ m ∈ Finset.range n, f m :=
  Finset.sum_nbij' (· - 1) (· + 1) (fun _ h ↦ Finset.mem_range.mpr (by
    have := Finset.mem_Icc.mp h; omega)) (fun _ h ↦ Finset.mem_Icc.mpr (by
    rw [Finset.mem_range] at h; omega)) (fun _ h ↦ by have := Finset.mem_Icc.mp h; omega)
    (fun m _ ↦ Nat.add_sub_cancel m 1) fun _ _ ↦ rfl

end PureReal

section MeasHelpers
variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

private lemma abs_measureReal_sub_le_one (μ ν : Measure 𝒳) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A B : Set 𝒳) : |μ.real A - ν.real B| ≤ 1 :=
  abs_sub_le_one_of_unit measureReal_nonneg measureReal_le_one
    measureReal_nonneg measureReal_le_one

/-- Pointwise bound `|lookAheadContrib P k x y| ≤ 1` for a Markov kernel `P`. -/
lemma abs_lookAheadContrib_le_one (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (k : ℕ) (x y : 𝒳) : |lookAheadContrib P k x y| ≤ 1 :=
  (abs_of_nonneg (lookAheadContrib_nonneg P k x y)).trans_le (lookAheadContrib_le_one P k x y)

/-- Associativity identity `(P ^ b) ∘ₘ ((P ^ a) ∘ₘ μ) = (P ^ (a + b)) ∘ₘ μ`. -/
lemma pow_comp_pow_comp (P : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (a b : ℕ) :
    (P ^ b : Kernel 𝒳 𝒳) ∘ₘ ((P ^ a : Kernel 𝒳 𝒳) ∘ₘ μ) =
      (P ^ (a + b) : Kernel 𝒳 𝒳) ∘ₘ μ := by
  rw [Measure.comp_assoc, ← Kernel.pow_add, add_comm]

/-- `lookAheadContrib P k x` belongs to `L²(μ)` for any finite measure `μ`. -/
lemma memLp_lookAheadContrib_mu [MeasurableSingletonClass 𝒳] {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] (k : ℕ) (x : 𝒳) (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    MemLp (lookAheadContrib P k x) 2 μ :=
  MemLp.of_bound (measurable_lookAheadContrib P k x).aestronglyMeasurable 1
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_lookAheadContrib_le_one P k x y)

/-- The `0`-sample look-ahead estimator `lookAheadEst P X k 0 x` vanishes identically. -/
lemma lookAheadEst_zero {Ω : Type*} (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (k : ℕ)
    (x : 𝒳) : lookAheadEst P X k 0 x = (0 : Ω → ℝ) := by ext ω; simp [lookAheadEst_def]

/-- Uniform TV contraction of kernel powers applied to an arbitrary probability measure `μ`. -/
lemma tvDist_pow_comp_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (htv : ∀ (j : ℕ) (y : 𝒳), tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (j : ℕ) :
    tvDist ((P ^ j : Kernel 𝒳 𝒳) ∘ₘ μ) π ≤ C * ρ ^ j := by
  suffices h : tvDist ((P ^ j : Kernel 𝒳 𝒳) ∘ₘ μ) π / 2 ≤ C * ρ ^ j / 2 by linarith
  rw [tvDist_div_two_le_iff (by simp) (div_nonneg (mul_nonneg hC (pow_nonneg hρ0 j)) zero_le_two)]
  intro A hA
  have hint : Integrable (fun x ↦ ((P ^ j) x).real A) μ := Integrable.of_bound
    (((P ^ j).measurable_coe hA).ennreal_toReal).aestronglyMeasurable 1 (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [show ((P ^ j : Kernel 𝒳 𝒳) ∘ₘ μ).real A = ∫ x, ((P ^ j) x).real A ∂μ from by
      simpa only [Measure.bind] using Measure.bind_apply_real (μ := μ) (P ^ j).aemeasurable hA
        (.of_forall fun x ↦ measure_ne_top ((P ^ j) x) A),
    show π.real A = ∫ _ : 𝒳, π.real A ∂μ by simp [integral_const, probReal_univ],
    ← integral_sub hint (integrable_const _)]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hint.sub (integrable_const _)).abs
    (integrable_const (C * ρ ^ j / 2)) fun x ↦ (abs_measureReal_sub_le_tvDist_div_two
      (by simp) hA).trans (by linarith [htv j x])).trans_eq (by simp [probReal_univ]))
end MeasHelpers

section CountableHelpers
variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma tsum_apply_singleton_univ {μ : Measure 𝒳} : ∑' x : 𝒳, μ {x} = μ Set.univ := by
  conv_rhs => rw [← Measure.sum_smul_dirac μ, Measure.sum_apply _ MeasurableSet.univ]
  exact (tsum_congr fun _ ↦ by simp).symm

/-- Summability of singleton masses `x ↦ μ.real {x}` for a finite measure `μ` on a countable
space. -/
lemma summable_singleton_real (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    Summable fun x : 𝒳 ↦ μ.real {x} := by
  simpa only [Measure.real] using ENNReal.summable_toReal (f := fun x : 𝒳 ↦ μ {x})
    (by rw [tsum_apply_singleton_univ]; exact measure_ne_top μ univ)

/-- Singleton probabilities sum to `1` for a probability measure on a countable space. -/
lemma tsum_singleton_real_of_prob {μ : Measure 𝒳} [IsProbabilityMeasure μ] :
    ∑' x : 𝒳, μ.real {x} = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun x : 𝒳 ↦ measure_ne_top μ {x})
  rw [tsum_apply_singleton_univ, measure_univ, ENNReal.toReal_one] at h
  simpa only [Measure.real] using h.symm

/-- Summability of `y ↦ μ.real {y} * f y` when `|f y| ≤ 1` for a finite measure `μ`. -/
lemma summable_measureReal_mul_bdd (μ : Measure 𝒳) [IsFiniteMeasure μ] {f : 𝒳 → ℝ}
    (hf : ∀ y, |f y| ≤ 1) : Summable fun y : 𝒳 ↦ μ.real {y} * f y :=
  (summable_singleton_real μ).of_norm_bounded fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right measureReal_nonneg (hf y)

/-- Splitting `∑' y, (ν.real {y} - π.real {y}) * f y` when `|f y| ≤ 1`. -/
lemma tsum_sub_measureReal_mul (ν π : Measure 𝒳) [IsFiniteMeasure ν] [IsFiniteMeasure π]
    {f : 𝒳 → ℝ} (hf : ∀ y, |f y| ≤ 1) : ∑' y : 𝒳, (ν.real {y} - π.real {y}) * f y =
      (∑' y : 𝒳, ν.real {y} * f y) - ∑' y : 𝒳, π.real {y} * f y :=
  (tsum_congr fun _ ↦ sub_mul _ _ _).trans
    ((summable_measureReal_mul_bdd ν hf).tsum_sub (summable_measureReal_mul_bdd π hf))

/-- Summability of squared singleton masses `x ↦ π.real {x} ^ 2` for a finite measure `π`. -/
lemma summable_measureReal_sq (π : Measure 𝒳) [IsFiniteMeasure π] :
    Summable fun x : 𝒳 ↦ π.real {x} ^ 2 :=
  ((summable_singleton_real π).mul_left (π.real Set.univ)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    fun x ↦ (sq (π.real {x})).symm ▸ mul_le_mul_of_nonneg_right
      (measureReal_mono (Set.subset_univ _) (measure_ne_top π univ)) measureReal_nonneg

/-- Countable expansion `(κ ∘ₘ μ).real {x} = ∑' y, μ.real {y} * (κ y).real {x}`. -/
lemma bind_apply_singleton_real {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] (x : 𝒳) :
    (κ ∘ₘ μ).real {x} = ∑' y : 𝒳, μ.real {y} * (κ y).real {x} := by
  rw [Measure.real, Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable,
    lintegral_countable', ENNReal.tsum_toReal_eq fun y ↦
      ENNReal.mul_ne_top (measure_ne_top (κ y) {x}) (measure_ne_top μ {y})]
  exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl

/-- Expectation of `lookAheadContrib P k x` under `μ` equals `((P ^ k) ∘ₘ μ).real {x}`. -/
lemma integral_lookAheadContrib_eq_bind {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    (μ : Measure 𝒳) [IsFiniteMeasure μ] (k : ℕ) (x : 𝒳) :
    ∫ y, lookAheadContrib P k x y ∂μ = ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} := by
  rw [integral_countable ((memLp_lookAheadContrib_mu k x μ).integrable one_le_two),
    bind_apply_singleton_real]; exact tsum_congr fun _ ↦ by simp [lookAheadContrib_def]

/-- Invariance identity `∑' y, π.real {y} * lookAheadContrib P k x y = π.real {x}`. -/
lemma tsum_lookAheadContrib_pi {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : 𝒳) :
    ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y = π.real {x} := by
  have h1 := integral_lookAheadContrib_eq hπ k x
  rw [integral_countable ((memLp_lookAheadContrib_mu k x π).integrable one_le_two)] at h1
  simpa only [smul_eq_mul] using h1

private lemma tsum_sub_mul_lookAheadContrib_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (ν : Measure 𝒳) [IsFiniteMeasure ν] (k : ℕ) (x : 𝒳) :
    ∑' y : 𝒳, (ν.real {y} - π.real {y}) * lookAheadContrib P k x y =
      ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ ν).real {x} - π.real {x} := by
  rw [tsum_sub_measureReal_mul ν π (abs_lookAheadContrib_le_one P k x),
    tsum_lookAheadContrib_pi hπ k x, bind_apply_singleton_real]; simp_rw [lookAheadContrib_def]

private lemma summable_prob_sub_sq {μ π : Measure 𝒳} [IsProbabilityMeasure μ]
    [IsFiniteMeasure π] : Summable fun x : 𝒳 ↦ (μ.real {x} - π.real {x}) ^ 2 :=
  ((summable_abs_measureReal_singleton_sub (μ := μ) (ν := π)).mul_left
    (1 + π.real Set.univ)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := μ) (s := {x}), measureReal_nonneg (μ := π) (s := {x}),
          measureReal_nonneg (μ := π) (s := univ)],
        by linarith [measureReal_mono (Set.subset_univ {x}) (measure_ne_top π univ),
          measureReal_nonneg (μ := μ) (s := {x})]⟩) (abs_nonneg _)
end CountableHelpers

end Helpers

/-! ### 1. Non-Stationary Bias Formulas (`eq:formula:bias:markov`, Appendix 1.5) -/

section BiasFormulas

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

/-- Expectation of `lookAheadContrib P k x (X i ·)` under non-stationary `IsMarkovScheme`. -/
lemma integral_lookAheadContrib_X_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) (x : 𝒳) :
    ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = ((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} := by
  have hc := (hX.hasLaw_of_one_le hi).integral_comp (f := lookAheadContrib P k x)
    (measurable_lookAheadContrib P k x).aestronglyMeasurable
  change ∫ ω, lookAheadContrib P k x (X i ω) ∂Q =
    ∫ y, lookAheadContrib P k x y ∂((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ) at hc
  rw [hc, integral_lookAheadContrib_eq_bind (P := P), pow_comp_pow_comp]

/-- Expectation of `lookAheadEst` under non-stationary `IsIidScheme X μ Q` (`0 < n`). -/
theorem integral_lookAheadEst_eq_of_isIidScheme_nonstationary {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) :
    ∫ ω, lookAheadEst P X k n x ω ∂Q = ∑' y : 𝒳, μ.real {y} * lookAheadContrib P k x y := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hXi (i : ℕ) (hi1 : 1 ≤ i) := (isIidScheme_iff.mp hX).1 i hi1
  have hi (i : ℕ) (hi1 : 1 ≤ i) :
      ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = ∑' y, μ.real {y} * lookAheadContrib P k x y := by
    have hc := (hXi i hi1).integral_comp (f := lookAheadContrib P k x)
      (measurable_lookAheadContrib P k x).aestronglyMeasurable
    change ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = ∫ y, lookAheadContrib P k x y ∂μ at hc
    rw [hc, integral_countable ((memLp_lookAheadContrib_mu k x μ).integrable one_le_two)]
    exact tsum_congr fun _ ↦ smul_eq_mul _ _
  have hint (i : ℕ) (hi1 : 1 ≤ i) : Integrable (fun ω ↦ lookAheadContrib P k x (X i ω)) Q :=
    (hXi i hi1).integrable_comp ((memLp_lookAheadContrib_mu k x μ).integrable one_le_two)
  simp_rw [lookAheadEst_def, integral_const_mul]
  rw [integral_finsetSum _ fun i hm ↦ hint i (Finset.mem_Icc.mp hm).1,
    Finset.sum_congr rfl fun i hm ↦ hi i (Finset.mem_Icc.mp hm).1, Finset.sum_const,
    Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Pointwise bias under `IsIidScheme X μ Q` (`0 < n`) expressed as `(μ P^k)(x) - π(x)`. -/
theorem pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (π : Measure 𝒳) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X μ Q) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) :
    pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q =
      ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x} := by
  rw [pointwiseBias_def, integral_lookAheadEst_eq_of_isIidScheme_nonstationary hX k hn x,
    bind_apply_singleton_real]; simp_rw [lookAheadContrib_def]

/-- Pointwise bias formula under non-stationary `IsIidScheme X μ Q` (`0 < n`):
`Bias(\hat{π}_n^k(x)) = ∑_y (μ(y) - π(y)) P^k(x | y)`. -/
theorem pointwiseBias_lookAheadEst_eq_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ π : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsIidScheme X μ Q) (k : ℕ) {n : ℕ} (hn : 0 < n)
    (x : 𝒳) :
    pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q =
      ∑' y : 𝒳, (μ.real {y} - π.real {y}) * lookAheadContrib P k x y := by
  rw [pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme π hX k hn x,
    tsum_sub_mul_lookAheadContrib_eq hπ μ k x]

/-- Summability of `x ↦ pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q ^ 2` under
`IsIidScheme X μ Q` for every `n : ℕ`. -/
theorem summable_sq_pointwiseBias_lookAheadEst_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ π : Measure 𝒳} [IsProbabilityMeasure μ] [IsFiniteMeasure π] {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsIidScheme X μ Q) (k n : ℕ) :
    Summable fun x : 𝒳 ↦ (pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [pointwiseBias_def, lookAheadEst_zero, Pi.zero_apply, integral_zero, zero_sub, neg_sq]
    exact summable_measureReal_sq π
  · simp_rw [pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme π hX k hn]
    exact summable_prob_sub_sq

/-- Expectation of `lookAheadEst` under non-stationary `IsMarkovScheme X μ P Q`. -/
theorem integral_lookAheadEst_eq_of_isMarkovScheme_nonstationary {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k n : ℕ) (x : 𝒳) :
    ∫ ω, lookAheadEst P X k n x ω ∂Q =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hint (i : ℕ) (hi1 : 1 ≤ i) : Integrable (fun ω ↦ lookAheadContrib P k x (X i ω)) Q :=
    (hX.hasLaw_of_one_le hi1).integrable_comp
      ((memLp_lookAheadContrib_mu k x _).integrable one_le_two)
  simp_rw [lookAheadEst_def, integral_const_mul]
  rw [integral_finsetSum _ fun i hm ↦ hint i (Finset.mem_Icc.mp hm).1]
  congr 1; exact Finset.sum_congr rfl fun i hm ↦
    integral_lookAheadContrib_X_of_isMarkovScheme hX k (Finset.mem_Icc.mp hm).1 x

/-- Pointwise bias formula under non-stationary `IsMarkovScheme X μ P Q` (`0 < n`,
`eq:formula:bias:markov`):
`Bias(\hat{π}_n^k(x)) = n⁻¹ ∑_{i=1}^n ((μ P^{i-1+k})(x) - π(x))`. -/
theorem pointwiseBias_lookAheadEst_eq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (π : Measure 𝒳) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) :
    pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
        (((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x}) := by
  rw [pointwiseBias_def, integral_lookAheadEst_eq_of_isMarkovScheme_nonstationary hX k n x,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Pointwise bias under non-stationary `IsMarkovScheme X μ P Q` (`0 < n`, `P.Invariant π`)
expressed via `lookAheadContrib P k x y`. -/
theorem pointwiseBias_lookAheadEst_eq_tsum_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ π : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k : ℕ) {n : ℕ} (hn : 0 < n)
    (x : 𝒳) :
    pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∑' y : 𝒳,
        (((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ).real {y} - π.real {y}) *
          lookAheadContrib P k x y := by
  rw [pointwiseBias_lookAheadEst_eq_of_isMarkovScheme π hX k hn x]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [tsum_sub_mul_lookAheadContrib_eq hπ ((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ) k x,
      pow_comp_pow_comp]

/-- Summability of `x ↦ pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q ^ 2` under
`IsMarkovScheme X μ P Q` for every `n : ℕ`. -/
theorem summable_sq_pointwiseBias_lookAheadEst_of_isMarkovScheme {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ π : Measure 𝒳} [IsProbabilityMeasure μ] [IsFiniteMeasure π]
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X μ P Q) (k n : ℕ) :
    Summable fun x : 𝒳 ↦ (pointwiseBias (lookAheadEst P X k n x) (π.real {x}) Q) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [pointwiseBias_def, lookAheadEst_zero, Pi.zero_apply, integral_zero, zero_sub, neg_sq]
    exact summable_measureReal_sq π
  · simp_rw [pointwiseBias_lookAheadEst_eq_of_isMarkovScheme π hX k hn]
    refine ((summable_sum (s := Finset.Icc 1 n) fun i _ ↦ summable_prob_sub_sq
        (μ := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ) (π := π)).mul_left (n : ℝ)⁻¹).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun x ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n)
      (fun i ↦ ((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x}) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
      nsmul_eq_mul, mul_comm _ (n : ℝ)] at hcs
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr hn.ne'])

end BiasFormulas

/-! ### 2. Proposition 2.4: Monotonicity of Bias and Reversible Counterexample -/

section Proposition2_4

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma tsum_sq_tsum_mul_kernel_le_of_isDoublyStochastic {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] (hds : P.IsDoublyStochastic) {D : 𝒳 → ℝ}
    (hD_bdd : ∀ z : 𝒳, |D z| ≤ 1) (hD_sum : Summable fun z : 𝒳 ↦ |D z|) :
    ∑' x : 𝒳, (∑' z : 𝒳, D z * (P z).real {x}) ^ 2 ≤ ∑' z : 𝒳, D z ^ 2 := by
  have hcol (z : 𝒳) : Summable fun x : 𝒳 ↦ D z ^ 2 * (P z).real {x} :=
    (summable_singleton_real (P z)).mul_left _
  have hcol_tsum (z : 𝒳) : ∑' x : 𝒳, D z ^ 2 * (P z).real {x} = D z ^ 2 := by
    rw [tsum_mul_left, tsum_singleton_real_of_prob, mul_one]
  have hprod : Summable (Function.uncurry fun z x : 𝒳 ↦ D z ^ 2 * (P z).real {x}) :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg).mpr ⟨hcol, by
      simpa only [hcol_tsum] using hD_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        fun z ↦ by rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg _) (hD_bdd z)⟩
  have hrow (x : 𝒳) : Summable fun z : 𝒳 ↦ D z ^ 2 * (P z).real {x} :=
    hprod.prod_symm.prod_factor x
  have hcs (x : 𝒳) :
      (∑' z : 𝒳, D z * (P z).real {x}) ^ 2 ≤ ∑' z : 𝒳, D z ^ 2 * (P z).real {x} := by
    have hs1 : Summable fun z : 𝒳 ↦ D z * (P z).real {x} := hD_sum.of_norm_bounded fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
    have hds_has : HasSum (fun z : 𝒳 ↦ (P z).real {x}) 1 := by
      simpa only [Measure.real, hds.tsum_toReal_eq_one x] using (hds.summable_toReal x).hasSum
    refine le_of_tendsto_of_tendsto' (hs1.hasSum.pow 2)
      (by simpa only [mul_one] using Tendsto.mul (hrow x).hasSum hds_has) fun s ↦ ?_
    simpa only [mul_assoc, Real.mul_self_sqrt measureReal_nonneg, mul_pow,
      Real.sq_sqrt measureReal_nonneg] using Finset.sum_mul_sq_le_sq_mul_sq s
      (fun z ↦ D z * Real.sqrt ((P z).real {x})) (fun z ↦ Real.sqrt ((P z).real {x}))
  exact ((hprod.prod_symm.prod.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcs).tsum_le_tsum hcs
    hprod.prod_symm.prod).trans_eq ((hprod.tsum_comm' hcol hrow).trans (tsum_congr hcol_tsum))

/-- **Proposition 2.4 (`prop:bias-decreasing-iid`), first claim**: if `P` is doubly stochastic,
then in both non-stationary observation schemes (`IsIidScheme X μ Q` and `IsMarkovScheme X μ P Q`)
the total squared bias is non-increasing in the look-ahead order `k`. -/
theorem prop_2_4_bias_decreasing [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (hds : P.IsDoublyStochastic) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X μ Q ∨ IsMarkovScheme X μ P Q) (k n : ℕ) :
    totalSqBias (lookAheadEst P X (k + 1) n) π Q ≤
      totalSqBias (lookAheadEst P X k n) π Q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [totalSqBias_def, pointwiseBias_def, lookAheadEst_zero, Pi.zero_apply, integral_zero]
    rfl
  have hdiff_step (ν : Measure 𝒳) [IsProbabilityMeasure ν] (x : 𝒳) :
      (P ∘ₘ ν).real {x} - π.real {x} =
        ∑' z : 𝒳, (ν.real {z} - π.real {z}) * (P z).real {x} := by
    simpa only [pow_one, lookAheadContrib_def] using
      (tsum_sub_mul_lookAheadContrib_eq hπ ν 1 x).symm
  rw [totalSqBias_def, totalSqBias_def]
  rcases hscheme with hiid | hmc
  · simp_rw [pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme π hiid (k + 1) hn,
      ← pow_comp_pow_comp, pow_one, hdiff_step,
      pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme π hiid k hn]
    exact tsum_sq_tsum_mul_kernel_le_of_isDoublyStochastic hds
      (fun _ ↦ abs_measureReal_sub_le_one _ π _ _) summable_abs_measureReal_singleton_sub
  · let D : 𝒳 → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {z} - π.real {z})
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hD_bdd (z : 𝒳) : |D z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun _ _ ↦ abs_measureReal_sub_le_one _ π _ _)) (by positivity)).trans_eq
        (by simp [Nat.card_Icc, show n + 1 - 1 = n by omega, hn_pos.ne'])
    have hD_sum : Summable fun z : 𝒳 ↦ |D z| :=
      ((summable_sum (s := Finset.Icc 1 n) fun i _ ↦ summable_abs_measureReal_singleton_sub
        (μ := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ) (ν := π)).mul_left (n : ℝ)⁻¹).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) fun z ↦ by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hstep (x : 𝒳) (i : ℕ) :
        (((P ^ (i - 1 + (k + 1)) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x}) =
          ∑' z : 𝒳, (((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {z} - π.real {z}) *
            (P z).real {x} := by
      rw [show i - 1 + (k + 1) = (i - 1 + k) + 1 by omega, ← pow_comp_pow_comp, pow_one]
      exact hdiff_step _ x
    have hk1 (x : 𝒳) : pointwiseBias (lookAheadEst P X (k + 1) n x) (π.real {x}) Q =
        ∑' z : 𝒳, D z * (P z).real {x} := by
      rw [pointwiseBias_lookAheadEst_eq_of_isMarkovScheme π hmc (k + 1) hn x]
      simp_rw [hstep x]
      rw [← Summable.tsum_finsetSum fun i _ ↦ (summable_abs_measureReal_singleton_sub
          (μ := (P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ) (ν := π)).of_norm_bounded fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by dsimp only [D]; rw [mul_assoc, Finset.sum_mul]
    simp_rw [hk1, pointwiseBias_lookAheadEst_eq_of_isMarkovScheme π hmc k hn]
    exact tsum_sq_tsum_mul_kernel_le_of_isDoublyStochastic hds hD_bdd hD_sum

/-! #### 3-State Reversible Counterexample for Proposition 2.4 (`appendix1.tex:724-736`) -/

/-- Transition matrix entries for the 3-state reversible counterexample (`appendix1.tex:724-729`).
Row `y` gives the transition probabilities `P(x | y)` from state `y` to state `x`. -/
def biasCounterEntry (y x : Fin 3) : ℝ≥0 :=
  match y, x with
  | 0, 0 => 1 / 100 | 0, 1 => 1 / 100 | 0, 2 => 98 / 100
  | 1, 0 => 1 / 100 | 1, 1 => 98 / 100 | 1, 2 => 1 / 100
  | 2, 0 => 98 / 9800 | 2, 1 => 1 / 9800 | 2, 2 => 9701 / 9800

private def biasCounterStochastic : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨Matrix.of biasCounterEntry, Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ bot_le,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, biasCounterEntry] <;> norm_num⟩⟩

/-- Concrete 3-state reversible transition kernel from `appendix1.tex:724-729`. -/
def biasCounterKernel : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel biasCounterStochastic

instance : IsMarkovKernel biasCounterKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel biasCounterStochastic))

@[simp] theorem biasCounterKernel_apply_singleton (y x : Fin 3) :
    biasCounterKernel y {x} = (biasCounterEntry y x : ℝ≥0∞) :=
  (Matrix.rowStochastic.toKernel_apply_singleton biasCounterStochastic y x).trans rfl

@[simp] theorem biasCounterKernel_apply_singleton_real (y x : Fin 3) :
    (biasCounterKernel y).real {x} = (biasCounterEntry y x : ℝ) := by
  rw [Measure.real, biasCounterKernel_apply_singleton, ENNReal.coe_toReal]

private def fin3PMF (w : Fin 3 → ℝ≥0) (hw : ∑ x, w x = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun x ↦ (w x : ℝ≥0∞)) (by norm_cast)

/-- Stationary weights `(1/100, 1/100, 98/100)` of `biasCounterKernel`. -/
def biasCounterPiWeight : Fin 3 → ℝ≥0
  | 0 => 1 / 100 | 1 => 1 / 100 | 2 => 98 / 100

/-- Stationary distribution `π = (1/100, 1/100, 98/100)` of `biasCounterKernel`. -/
def biasCounterPi : Measure (Fin 3) :=
  (fin3PMF biasCounterPiWeight
    (by rw [Fin.sum_univ_three]; norm_num [biasCounterPiWeight])).toMeasure

instance : IsProbabilityMeasure biasCounterPi := PMF.toMeasure.isProbabilityMeasure _

@[simp] theorem biasCounterPi_singleton (x : Fin 3) :
    biasCounterPi {x} = (biasCounterPiWeight x : ℝ≥0∞) :=
  (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)).trans rfl

@[simp] theorem biasCounterPi_singleton_real (x : Fin 3) :
    biasCounterPi.real {x} = (biasCounterPiWeight x : ℝ) := by
  rw [Measure.real, biasCounterPi_singleton, ENNReal.coe_toReal]

/-- Non-stationary initial weights `(5/1000, 28/1000, 967/1000)` (`appendix1.tex:732`). -/
def biasCounterMuWeight : Fin 3 → ℝ≥0
  | 0 => 5 / 1000 | 1 => 28 / 1000 | 2 => 967 / 1000

/-- Non-stationary initial distribution `μ = (5/1000, 28/1000, 967/1000)`. -/
def biasCounterMu : Measure (Fin 3) :=
  (fin3PMF biasCounterMuWeight
    (by rw [Fin.sum_univ_three]; norm_num [biasCounterMuWeight])).toMeasure

instance : IsProbabilityMeasure biasCounterMu := PMF.toMeasure.isProbabilityMeasure _

@[simp] theorem biasCounterMu_singleton (x : Fin 3) :
    biasCounterMu {x} = (biasCounterMuWeight x : ℝ≥0∞) :=
  (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)).trans rfl

@[simp] theorem biasCounterMu_singleton_real (x : Fin 3) :
    biasCounterMu.real {x} = (biasCounterMuWeight x : ℝ) := by
  rw [Measure.real, biasCounterMu_singleton, ENNReal.coe_toReal]

/-- `biasCounterKernel` is irreducible with respect to counting measure on `Fin 3`. -/
theorem isIrreducible_biasCounterKernel : biasCounterKernel.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  refine fun x y ↦ Kernel.reaches_of_pos ?_
  rw [biasCounterKernel_apply_singleton, ENNReal.coe_pos]
  fin_cases x <;> fin_cases y <;> norm_num [biasCounterEntry]

/-- `biasCounterKernel` is aperiodic on `Fin 3`. -/
theorem isAperiodic_biasCounterKernel : biasCounterKernel.IsAperiodic := by
  rw [Kernel.isAperiodic_iff]; refine fun x ↦ Kernel.period_eq_one_of_pos_apply ?_
  rw [biasCounterKernel_apply_singleton, ENNReal.coe_pos]
  fin_cases x <;> norm_num [biasCounterEntry]

/-- Every state of `biasCounterKernel` is positive recurrent. -/
theorem isPositiveRecurrent_biasCounterKernel (x : Fin 3) :
    biasCounterKernel.IsPositiveRecurrent x :=
  have := isIrreducible_biasCounterKernel; biasCounterKernel.isPositiveRecurrent_of_finite x

/-- `biasCounterKernel` is reversible with respect to `biasCounterPi`. -/
theorem isReversible_biasCounterKernel : biasCounterKernel.IsReversible biasCounterPi := by
  rw [Kernel.isReversible_iff_singleton]; intro x y
  simp only [biasCounterPi_singleton, biasCounterKernel_apply_singleton, ← ENNReal.coe_mul,
    ENNReal.coe_inj, ← NNReal.coe_inj]; push_cast
  fin_cases x <;> fin_cases y <;> simp [biasCounterPiWeight, biasCounterEntry] <;> norm_num

/-- `biasCounterPi` is invariant under `biasCounterKernel`. -/
theorem invariant_biasCounterKernel : biasCounterKernel.Invariant biasCounterPi :=
  isReversible_biasCounterKernel.invariant

/-- `biasCounterKernel` is uniformly ergodic with respect to `biasCounterPi`. -/
theorem isUniformlyErgodic_biasCounterKernel :
    IsUniformlyErgodic biasCounterKernel biasCounterPi := by
  have hD : IsDoeblinMinorized (biasCounterKernel ^ 1) (1 / 100 : ℝ) (Measure.dirac 0) := by
    refine isDoeblinMinorized_iff.mpr ⟨by norm_num, inferInstance, fun x B hB ↦ ?_⟩
    rw [pow_one, Measure.dirac_apply' _ hB]
    by_cases h0 : (0 : Fin 3) ∈ B
    · simp only [h0, Set.indicator_of_mem, Pi.one_apply, mul_one]
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
      refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr h0))
      rw [biasCounterKernel_apply_singleton, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast; fin_cases x <;> norm_num [biasCounterEntry]
    · simp [h0]
  exact isUniformlyErgodic_of_isDoeblinMinorized hD one_pos (by norm_num)
    invariant_biasCounterKernel

/-- `biasCounterKernel` is not doubly stochastic. -/
theorem not_isDoublyStochastic_biasCounterKernel : ¬ biasCounterKernel.IsDoublyStochastic := by
  intro hds; have h0 := hds.tsum_toReal_eq_one 0
  rw [tsum_fintype, Fin.sum_univ_three] at h0
  simp_rw [biasCounterKernel_apply_singleton, ENNReal.coe_toReal] at h0
  norm_num [biasCounterEntry] at h0

/-- The initial distribution `biasCounterMu` differs from `biasCounterPi`. -/
theorem biasCounterMu_ne_biasCounterPi : biasCounterMu ≠ biasCounterPi := fun h ↦ by
  have h0 := congrArg (fun ν : Measure (Fin 3) ↦ ν.real {0}) h
  simp [biasCounterMuWeight, biasCounterPiWeight] at h0
  norm_num at h0

private lemma biasCounter_sq_bias_lt :
    (∑ x : Fin 3, (biasCounterMu.real {x} - biasCounterPi.real {x}) ^ 2) <
      ∑ x : Fin 3, ((biasCounterKernel ∘ₘ biasCounterMu).real {x} -
        biasCounterPi.real {x}) ^ 2 := by
  simp_rw [show ∀ x : Fin 3, (biasCounterKernel ∘ₘ biasCounterMu).real {x} =
      ∑ y : Fin 3, biasCounterMu.real {y} * (biasCounterKernel y).real {x} from
    fun x ↦ by rw [bind_apply_singleton_real, tsum_fintype], Fin.sum_univ_three,
    biasCounterMu_singleton_real, biasCounterPi_singleton_real,
    biasCounterKernel_apply_singleton_real]
  norm_num [biasCounterMuWeight, biasCounterPiWeight, biasCounterEntry]

/-- **Proposition 2.4 (`prop:bias-decreasing-iid`), counterexample claim**: `biasCounterKernel`
on `Fin 3` satisfies irreducibility, aperiodicity, positive recurrence, uniform ergodicity,
invariance, and reversibility with respect to `biasCounterPi`, fails to be doubly stochastic, and
with non-stationary `biasCounterMu ≠ biasCounterPi` admits concrete i.i.d. and Markovian data
models `(Ω, Q, X)` whose total squared bias strictly increases from `k = 0` to `k = 1`. -/
theorem prop_2_4_reversible_bias_increase_counterexample :
    IsMarkovKernel biasCounterKernel ∧
      biasCounterKernel.IsIrreducible Measure.count ∧
      biasCounterKernel.IsAperiodic ∧
      (∀ x : Fin 3, biasCounterKernel.IsPositiveRecurrent x) ∧
      IsUniformlyErgodic biasCounterKernel biasCounterPi ∧
      biasCounterKernel.Invariant biasCounterPi ∧
      biasCounterKernel.IsReversible biasCounterPi ∧
      ¬ biasCounterKernel.IsDoublyStochastic ∧
      biasCounterMu ≠ biasCounterPi ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : ℕ → Ω → Fin 3),
        IsIidScheme X biasCounterMu Q ∧
          ∀ n : ℕ, 0 < n →
            totalSqBias (lookAheadEst biasCounterKernel X 0 n) biasCounterPi Q <
              totalSqBias (lookAheadEst biasCounterKernel X 1 n) biasCounterPi Q) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : ℕ → Ω → Fin 3),
        IsMarkovScheme X biasCounterMu biasCounterKernel Q ∧
          totalSqBias (lookAheadEst biasCounterKernel X 0 1) biasCounterPi Q <
            totalSqBias (lookAheadEst biasCounterKernel X 1 1) biasCounterPi Q) := by
  refine ⟨inferInstance, isIrreducible_biasCounterKernel, isAperiodic_biasCounterKernel,
    isPositiveRecurrent_biasCounterKernel, isUniformlyErgodic_biasCounterKernel,
    invariant_biasCounterKernel, isReversible_biasCounterKernel,
    not_isDoublyStochastic_biasCounterKernel, biasCounterMu_ne_biasCounterPi, ?_, ?_⟩
  · obtain ⟨Ω, _, Q, Y, _, hY_law, hY_indep, _⟩ := ProbabilityTheory.exists_iid ℕ biasCounterMu
    have hiid : IsIidScheme (fun m ω ↦ Y (m - 1) ω) biasCounterMu Q :=
      isIidScheme_iff.mpr ⟨fun i _ ↦ hY_law (i - 1), by simpa using hY_indep⟩
    refine ⟨Ω, inferInstance, Q, _, hiid, fun n hn ↦ ?_⟩
    rw [totalSqBias_def, totalSqBias_def, tsum_fintype, tsum_fintype]
    simp_rw [pointwiseBias_lookAheadEst_eq_bind_sub_of_isIidScheme biasCounterPi hiid _ hn,
      pow_zero, Kernel.one_def, Measure.id_comp, pow_one]; exact biasCounter_sq_bias_lt
  · have hmc : IsMarkovScheme (fun m (ω : ℕ → Fin 3) ↦ ω (m - 1)) biasCounterMu
        biasCounterKernel (markovChainLaw biasCounterMu biasCounterKernel) :=
      isMarkovScheme_iff.mpr ProbabilityTheory.HasLaw.id
    refine ⟨ℕ → Fin 3, inferInstance, _, _, hmc, ?_⟩
    rw [totalSqBias_def, totalSqBias_def, tsum_fintype, tsum_fintype]
    simp_rw [pointwiseBias_lookAheadEst_eq_of_isMarkovScheme biasCounterPi hmc _ one_pos,
      Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, tsub_self, zero_add,
      pow_zero, Kernel.one_def, Measure.id_comp, pow_one]; exact biasCounter_sq_bias_lt

end Proposition2_4

/-! ### 3. Proposition 2.6 & Remark 2.2: Negligibility and Uniformity of Markov Bias -/

section Proposition2_6

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

/-- Explicit uniform-in-`μ` bias bound (`appendix1.tex:864-882`, Remark 2.2). -/
theorem totalSqBias_pow_avg_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htv : ∀ (j : ℕ) (y : 𝒳), tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (k n : ℕ) :
    ∑' x : 𝒳, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x})) ^ 2 ≤
        (C * ρ ^ k / (1 - ρ)) ^ 2 / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · simp
  let a : 𝒳 → ℝ := fun x ↦ ∑ i ∈ Finset.Icc 1 n,
    |((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x}|
  have ha_nn (x : 𝒳) : 0 ≤ a x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha_sum : Summable a := summable_sum fun i _ ↦ summable_abs_measureReal_singleton_sub
  have ha_sq_sum : Summable fun x : 𝒳 ↦ a x ^ 2 :=
    (ha_sum.mul_left (∑' y : 𝒳, a y)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun x ↦ (sq (a x)).symm ▸ mul_le_mul_of_nonneg_right
        (ha_sum.le_tsum x fun _ _ ↦ ha_nn _) (ha_nn x)
  have ha_sq_le : ∑' x : 𝒳, a x ^ 2 ≤ (∑' x : 𝒳, a x) ^ 2 := le_of_tendsto ha_sq_sum.hasSum
    (Eventually.of_forall fun s ↦ (Finset.sum_sq_le_sq_sum_of_nonneg fun x _ ↦ ha_nn x).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ ↦ ha_nn x)
        (ha_sum.sum_le_tsum s fun x _ ↦ ha_nn x) 2))
  have ha_tsum_le : ∑' x : 𝒳, a x ≤ C * ρ ^ k / (1 - ρ) := by
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_abs_measureReal_singleton_sub]
    simp_rw [← tvDist_eq_tsum_abs_singleton]
    refine (Finset.sum_le_sum fun i _ ↦ tvDist_pow_comp_le_of_tvDist hC hρ0 htv μ _).trans ?_
    rw [show ∑ i ∈ Finset.Icc 1 n, C * ρ ^ (i - 1 + k) =
        C * ρ ^ k * ∑ m ∈ Finset.range n, ρ ^ m from by
      rw [← sum_Icc_sub_one_eq_range n (fun m ↦ ρ ^ m), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum
      (Finset.range n) fun _ _ ↦ pow_nonneg hρ0 _).trans_eq
      (tsum_geometric_of_lt_one hρ0 hρ1)) (mul_nonneg hC (pow_nonneg hρ0 k))
  have hpt_le (x : 𝒳) : ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (((P ^ (i - 1 + k) : Kernel 𝒳 𝒳) ∘ₘ μ).real {x} - π.real {x})) ^ 2 ≤
        (n : ℝ)⁻¹ ^ 2 * a x ^ 2 := by
    rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs, ← sq_abs (a x)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (abs_of_nonneg (ha_nn x)).symm) 2
  refine (((ha_sq_sum.mul_left ((n : ℝ)⁻¹ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    hpt_le).tsum_le_tsum hpt_le (ha_sq_sum.mul_left _)).trans ?_
  rw [tsum_mul_left, show (C * ρ ^ k / (1 - ρ)) ^ 2 / (n : ℝ) ^ 2 =
    (n : ℝ)⁻¹ ^ 2 * (C * ρ ^ k / (1 - ρ)) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left
    (ha_sq_le.trans (pow_le_pow_left₀ (tsum_nonneg ha_nn) ha_tsum_le 2)) (sq_nonneg _)

/-- Explicit uniform-in-`μ` squared-bias bound for `lookAheadEst P X k n` under
`IsMarkovScheme`. -/
theorem totalSqBias_lookAheadEst_le_of_tvDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htv : ∀ (j : ℕ) (y : 𝒳), tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    totalSqBias (lookAheadEst P X k n) π Q ≤ (C * ρ ^ k / (1 - ρ)) ^ 2 / (n : ℝ) ^ 2 := by
  rw [totalSqBias_def]; simp_rw [pointwiseBias_lookAheadEst_eq_of_isMarkovScheme π hX k hn]
  exact totalSqBias_pow_avg_le_of_tvDist hC hρ0 hρ1 htv μ k n

/-- **Remark 2.2 (`rem:uniformity-initial-distribution`), bias part**: under uniform ergodicity,
there exists `B ≥ 0` independent of `μ, Ω, X, Q` bounding `totalSqBias` by `B / n ^ 2`. -/
theorem rem_2_2_uniform_bias_bound {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
      {X : ℕ → Ω → 𝒳} {Q : Measure Ω}, IsMarkovScheme X μ P Q →
        ∀ n : ℕ, 0 < n → totalSqBias (lookAheadEst P X k n) π Q ≤ B / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  exact ⟨(C * ρ ^ k / (1 - ρ)) ^ 2, sq_nonneg _, fun {_} _ {_} _ {_} {_} hX n hn ↦
    totalSqBias_lookAheadEst_le_of_tvDist hC.le hρ0 hρ1 htv hX k hn⟩

/-- **Proposition 2.6 (`prop:bias-negligible`)**: under uniform ergodicity and non-stationary
Markovian data `IsMarkovScheme X μ P Q`, the total squared bias is `O(n⁻²)`. -/
theorem prop_2_6_bias_negligible {Ω : Type*} [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X μ P Q) (k : ℕ) :
    (fun n : ℕ ↦ totalSqBias (lookAheadEst P X k n) π Q) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2 := by
  obtain ⟨B, _, hbd⟩ := rem_2_2_uniform_bias_bound hP k
  refine Asymptotics.isBigO_iff.mpr ⟨B, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (by rw [totalSqBias_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _), inv_pow, ← div_eq_mul_inv]
  exact hbd hX n hn

end Proposition2_6

end Papers.arxiv_2610_04069
