module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2601_17175.MartingaleFamilies
public import Papers.arxiv_2601_17175.StoppedExpectation
public import Papers.arxiv_2601_17175.StoppingCounterexamples
public import Papers.arxiv_2601_17175.StoppingFiniteness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases

/-!
# Genuine-Carrier Witnesses and Almost-Sure Finiteness for Martingale Families (Section 3.3)

This module constructs explicit genuine-carrier probability spaces and i.i.d. partial-sum
martingales witnessing the families $F_1$, $F(2, p)$, and $F(3, a)$ of Klass and de la Peña,
*Beyond Wald's Equation and the Optional Sampling Theorem* (`arXiv:2601.17175 (v2)`, Section 3.3,
`arXiv.tex:154-166`), and establishes almost-sure finiteness $P(T_h < \infty) = 1$ via Theorem 4.1
under standard Lean axioms.

## Main Definitions and Results

* `Papers.arxiv_2601_17175.c2StepMeasure`,
  `Papers.arxiv_2601_17175.stoppedExpectation_ne_v2_formula_of_memF2`, and
  `Papers.arxiv_2601_17175.exists_memF2_stoppedExpectation_ne_v2_formula`: genuine-carrier
  $C(2, 1/3)$ / $F(2, 1/3)$ martingale witness on
  `(ℕ → ℤ, Measure.infinitePi (fun _ ↦ c2StepMeasure))` and refutation of the `v2` printed
  $F(2, p)$ overshoot formula $([h] + p / (1 - p)) P(T_h < \infty)$.
* `Papers.arxiv_2601_17175.c3StepMeasure` and `Papers.arxiv_2601_17175.exists_memF3_witness`:
  genuine-carrier $C(3, 1)$ / $F(3, 1)$ martingale witness on `ℕ → ℝ`.
* `Papers.arxiv_2601_17175.hasAsymptoticWobble_partialSum_of_iIndepFun_of_prob_abs_pos`,
  `Papers.arxiv_2601_17175.ae_firstExceedTime_lt_top_of_memF1_of_wobble`,
  `Papers.arxiv_2601_17175.ae_firstExceedTime_lt_top_of_memF2_of_wobble`,
  `Papers.arxiv_2601_17175.ae_firstExceedTime_lt_top_of_memF3_of_wobble`, and the i.i.d.
  partial-sum corollaries `ae_firstExceedTime_lt_top_of_iid_memC1`,
  `ae_firstExceedTime_lt_top_of_iid_memC2`, `ae_firstExceedTime_lt_top_of_iid_memC3`: almost-sure
  finiteness $P(T_h < \infty) = 1$ and exact stopped expectations for all three families.
* `Papers.arxiv_2601_17175.memC1_counterexample1Step`,
  `Papers.arxiv_2601_17175.memF1_counterexample1Walk`, and
  `Papers.arxiv_2601_17175.exists_memF1_not_ae_firstExceedTime_lt_top`: demonstration via
  `counterexample1Walk` that conditional $C_1$ increments without asymptotic wobble can have
  $P(T_0 = \infty) > 0$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_17175

/-! ### 1. Family $C(2, 1/3)$ / $F(2, 1/3)$ Discrete Step Measure and Witness -/

/-- Explicit discrete step distribution on `ℤ` for the $C(2, 1/3)$ witness: point masses
`1 / 2` at `-1` and `1 / 6` at `0`, together with geometric positive-integer weights
`(2 / 3) * (1 / 3) ^ (k + 1)` at `k + 1` for `k : ℕ`. -/
noncomputable def c2StepMeasure : Measure ℤ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
    (1 / 6 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
    Measure.sum (fun k : ℕ ↦
      ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) • Measure.dirac ((k + 1 : ℕ) : ℤ))

/-- Definitional unfolding of `c2StepMeasure`. -/
theorem c2StepMeasure_def :
    c2StepMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 6 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
        Measure.sum (fun k : ℕ ↦
          ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) •
            Measure.dirac ((k + 1 : ℕ) : ℤ)) := by
  rfl

private theorem c2Weight_nonneg (k : ℕ) :
    0 ≤ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1) := by
  positivity

private theorem hasSum_c2Weight :
    HasSum (fun k : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) (1 / 3 : ℝ) := by
  have h := hasSum_c2_tail_prob (p := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 1 0
  convert h using 1
  · ext k
    rw [show 0 + 1 + k = k + 1 by omega]
    ring
  · norm_num

private theorem hasSum_c2Weight_mul_nat :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1))) (1 / 2 : ℝ) := by
  have h := hasSum_c2_overshoot (p := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 1
    (m := (0 : ℤ)) (h := (0 : ℕ)) le_rfl
  convert h using 1
  · ext k
    have hidx : (((0 : ℕ) : ℤ) - (0 : ℤ)).toNat + 1 + k = k + 1 := by omega
    rw [hidx]
    simp only [Int.cast_zero, zero_add]
    ring
  · norm_num

/-- `c2StepMeasure` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_c2StepMeasure : IsProbabilityMeasure c2StepMeasure := by
  refine ⟨?_⟩
  rw [c2StepMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    Measure.sum_apply _ MeasurableSet.univ]
  have htsum :
      (∑' k : ℕ, ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1))) = (1 / 3 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg c2Weight_nonneg hasSum_c2Weight.summable,
      hasSum_c2Weight.tsum_eq]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [htsum]
  have h1 : (1 / 2 : ℝ≥0∞) + 1 / 6 + 1 / 3 = ENNReal.ofReal (1 / 2 + 1 / 6 + 1 / 3) := by
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h1]
  norm_num

/-- For every integer `k ≥ 1`, `c2StepMeasure` assigns mass `(2 / 3) * (1 / 3) ^ k` to `{k}`. -/
theorem c2StepMeasure_real_singleton_pos {k : ℕ} (hk : 1 ≤ k) :
    c2StepMeasure.real {(k : ℤ)} = 1 * (1 - 1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
  have hk_ne_neg1 : (-1 : ℤ) ≠ (k : ℤ) := by omega
  have hk_ne_zero : (0 : ℤ) ≠ (k : ℤ) := by omega
  have hmeas : c2StepMeasure {(k : ℤ)} = ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k) := by
    rw [c2StepMeasure_def]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.sum_apply _ (measurableSet_singleton _)]
    have hneg1 : Set.indicator {(k : ℤ)} (1 : ℤ → ℝ≥0∞) (-1 : ℤ) = 0 := by
      simp [Set.indicator_of_notMem, hk_ne_neg1]
    have hzero : Set.indicator {(k : ℤ)} (1 : ℤ → ℝ≥0∞) (0 : ℤ) = 0 := by
      simp [Set.indicator_of_notMem, hk_ne_zero]
    rw [hneg1, hzero, mul_zero, mul_zero, zero_add, zero_add]
    rw [tsum_eq_single (k - 1)]
    · have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
      simp [hsub]
    · intro j hj
      have hnotmem : ((j + 1 : ℕ) : ℤ) ∉ ({(k : ℤ)} : Set ℤ) := by
        simp only [Set.mem_singleton_iff]
        omega
      rw [Set.indicator_of_notMem hnotmem, mul_zero]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem integrable_coe_c2StepMeasure_sum :
    Integrable (fun z : ℤ ↦ (z : ℝ))
      (Measure.sum (fun k : ℕ ↦
        ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) •
          Measure.dirac ((k + 1 : ℕ) : ℤ))) := by
  refine integrable_sum_measure ?_ ?_
  · intro k
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · have hfun :
        (fun k : ℕ ↦ ∫ z : ℤ, ‖(z : ℝ)‖ ∂(ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) •
          Measure.dirac ((k + 1 : ℕ) : ℤ))) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) := by
      ext k
      rw [integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (c2Weight_nonneg k)]
      simp only [Int.cast_natCast, Real.norm_natCast, mul_comm]
    rw [hfun]
    exact hasSum_c2Weight_mul_nat.summable

/-- The coercion `ℤ → ℝ` is integrable with respect to `c2StepMeasure`. -/
theorem integrable_coe_c2StepMeasure :
    Integrable (fun z : ℤ ↦ (z : ℝ)) c2StepMeasure := by
  rw [c2StepMeasure_def]
  have h1 : Integrable (fun z : ℤ ↦ (z : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable (fun z : ℤ ↦ (z : ℝ)) ((1 / 6 : ℝ≥0∞) • Measure.dirac (0 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  exact (h1.add_measure h2).add_measure integrable_coe_c2StepMeasure_sum

/-- The coercion `ℤ → ℝ` has mean zero with respect to `c2StepMeasure`. -/
theorem integral_coe_c2StepMeasure :
    ∫ z : ℤ, (z : ℝ) ∂c2StepMeasure = 0 := by
  have h1 : Integrable (fun z : ℤ ↦ (z : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable (fun z : ℤ ↦ (z : ℝ)) ((1 / 6 : ℝ≥0∞) • Measure.dirac (0 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h3 := integrable_coe_c2StepMeasure_sum
  rw [c2StepMeasure_def, integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2, integral_sum_measure h3]
  have hi1 : ∫ z : ℤ, (z : ℝ) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ)) = -1 / 2 := by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_div]
    norm_num
  have hi2 : ∫ z : ℤ, (z : ℝ) ∂((1 / 6 : ℝ≥0∞) • Measure.dirac (0 : ℤ)) = 0 := by
    rw [integral_smul_measure, integral_dirac]
    simp
  have hi3 :
      (∑' k : ℕ, ∫ z : ℤ, (z : ℝ) ∂(ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) •
        Measure.dirac ((k + 1 : ℕ) : ℤ))) = 1 / 2 := by
    have hfun :
        (fun k : ℕ ↦ ∫ z : ℤ, (z : ℝ) ∂(ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) •
          Measure.dirac ((k + 1 : ℕ) : ℤ))) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) := by
      ext k
      rw [integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (c2Weight_nonneg k)]
      simp only [Int.cast_natCast, mul_comm]
    rw [hfun, hasSum_c2Weight_mul_nat.tsum_eq]
  rw [hi1, hi2, hi3]
  norm_num

/-- General refutation of the formula `([h] + p / (1 - p)) * P(T_h < ∞)` for Family $F(2, p)$:
for any martingale `M` in `MemF2 p`, any `h ≥ 0` with `M 0 ≤ h` a.s., and positive crossing
probability `P(T_h < ∞) > 0`, the stopped expectation equals `([h] + 1 / (1 - p)) * P(T_h < ∞)`
and strictly differs from `([h] + p / (1 - p)) * P(T_h < ∞)`. -/
theorem stoppedExpectation_ne_v2_formula_of_memF2 {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p h : ℝ}
    (hF2 : MemF2 p M ℱ μ) (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h)
    (hpos : 0 < μ.real {ω | firstExceedTime M h ω < ⊤}) :
    stoppedExpectation μ M (firstExceedTime M h) =
        ((Nat.floor h : ℝ) + 1 / (1 - p)) * μ.real {ω | firstExceedTime M h ω < ⊤} ∧
      stoppedExpectation μ M (firstExceedTime M h) ≠
        ((Nat.floor h : ℝ) + p / (1 - p)) * μ.real {ω | firstExceedTime M h ω < ⊤} := by
  have heq : stoppedExpectation μ M (firstExceedTime M h) =
      ((Nat.floor h : ℝ) + 1 / (1 - p)) * μ.real {ω | firstExceedTime M h ω < ⊤} := by
    rw [stoppedExpectation_def]
    exact (integral_stoppedValue_firstExceedTime_real_of_memF2 hF2 hh hM0).2
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have h1 : (Nat.floor h : ℝ) + 1 / (1 - p) = (Nat.floor h : ℝ) + p / (1 - p) :=
    mul_right_cancel₀ hpos.ne' hcontra
  rw [MemF2_def] at hF2
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hF2.2.1.ne'
  have hdiff : ((Nat.floor h : ℝ) + 1 / (1 - p)) - ((Nat.floor h : ℝ) + p / (1 - p)) = 1 := by
    field_simp
    ring
  linarith

/-- Explicit genuine-carrier witness on `(ℕ → ℤ, Measure.infinitePi (fun _ ↦ c2StepMeasure))`
(`p = 1 / 3`, `h = 0`) refuting the formula `([h] + p / (1 - p)) * P(T_h < ∞)` for $F(2, p)$. -/
theorem exists_memF2_stoppedExpectation_ne_v2_formula :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ),
      MemF2 (1 / 3) M ℱ μ ∧
      (∀ ω, M 0 ω = 0) ∧
      0 < μ.real {ω | firstExceedTime M (0 : ℝ) ω < ⊤} ∧
      stoppedExpectation μ M (firstExceedTime M (0 : ℝ)) =
        ((Nat.floor (0 : ℝ) : ℝ) + 1 / (1 - (1 / 3 : ℝ))) *
          μ.real {ω | firstExceedTime M (0 : ℝ) ω < ⊤} ∧
      stoppedExpectation μ M (firstExceedTime M (0 : ℝ)) ≠
        ((Nat.floor (0 : ℝ) : ℝ) + (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) *
          μ.real {ω | firstExceedTime M (0 : ℝ) ω < ⊤} := by
  have hprob_step : IsProbabilityMeasure c2StepMeasure := isProbabilityMeasure_c2StepMeasure
  let μ : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ c2StepMeasure)
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  let X : ℕ → (ℕ → ℤ) → ℝ := fun n ω ↦ (ω n : ℝ)
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦
    measurable_from_top.comp (measurable_pi_apply k)
  let ℱ : Filtration ℕ inferInstance := seqNaturalFiltration X hX_meas
  let M : ℕ → (ℕ → ℤ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ c2StepMeasure) (X := fun _ (z : ℤ) ↦ (z : ℝ))
      (fun _ ↦ measurable_from_top)
  have hmp : ∀ k : ℕ, MeasurePreserving (Function.eval k) μ c2StepMeasure :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ c2StepMeasure) k
  have hC2 : ∀ k : ℕ, MemC2 (1 / 3) (X k) μ := by
    intro k
    have hmap : μ.map (Function.eval k) = c2StepMeasure := (hmp k).map_eq
    have hint_k : Integrable (X k) μ := by
      have h1 : Integrable (fun z : ℤ ↦ (z : ℝ)) (μ.map (Function.eval k)) := by
        rw [hmap]
        exact integrable_coe_c2StepMeasure
      exact (integrable_map_measure h1.aestronglyMeasurable
        (measurable_pi_apply k).aemeasurable).mp h1
    have hmean_k : ∫ ω, X k ω ∂μ = 0 := by
      have hmeas_coe : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_from_top
      have h1 := integral_map (μ := μ) (φ := (Function.eval k : (ℕ → ℤ) → ℤ))
        (measurable_pi_apply k).aemeasurable hmeas_coe.aestronglyMeasurable
      rw [hmap, integral_coe_c2StepMeasure] at h1
      simpa [X] using h1.symm
    have htail_k : ∀ m : ℕ, 1 ≤ m →
        μ.real {ω | X k ω = (m : ℝ)} = 1 * (1 - 1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by
      intro m hm
      have hpre : {ω : ℕ → ℤ | X k ω = (m : ℝ)} =
          (Function.eval k : (ℕ → ℤ) → ℤ) ⁻¹' {(m : ℤ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Function.eval, X]
        exact_mod_cast Iff.rfl
      rw [hpre, Measure.real,
        (hmp k).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
        ← Measure.real, c2StepMeasure_real_singleton_pos hm]
    rw [memC2_iff]
    refine ⟨by norm_num, by norm_num, hint_k, hmean_k,
      Eventually.of_forall (fun ω ↦ ⟨ω k, rfl⟩),
      1, by norm_num, by norm_num, htail_k⟩
  have hF2 : MemF2 (1 / 3) M ℱ μ := memF2_partialSum_of_memC2 hX_meas hindep hC2
  have hM0 : ∀ ω, M 0 ω = 0 := fun _ ↦ by simp [M]
  have hpos_prob : 0 < μ.real {ω | firstExceedTime M (0 : ℝ) ω < ⊤} := by
    have hsub : {ω : ℕ → ℤ | X 0 ω = (1 : ℝ)} ⊆ {ω | firstExceedTime M (0 : ℝ) ω < ⊤} := by
      intro ω hω
      change X 0 ω = (1 : ℝ) at hω
      have hM1 : M 1 ω ∈ Set.Ioi (0 : ℝ) := by
        simp only [M, Finset.sum_range_one, Set.mem_Ioi]
        linarith
      have hle : firstExceedTime M (0 : ℝ) ω ≤ (1 : WithTop ℕ) := by
        rw [firstExceedTime_apply]
        exact hittingAfter_le_of_mem le_rfl hM1
      exact lt_of_le_of_lt hle (WithTop.coe_lt_top 1)
    have hval : μ.real {ω : ℕ → ℤ | X 0 ω = (1 : ℝ)} = 2 / 9 := by
      have hpre : {ω : ℕ → ℤ | X 0 ω = (1 : ℝ)} =
          (Function.eval 0 : (ℕ → ℤ) → ℤ) ⁻¹' {(1 : ℤ)} := by
        ext ω
        simp [X]
      rw [hpre, Measure.real,
        (hmp 0).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
        ← Measure.real]
      have hc := c2StepMeasure_real_singleton_pos (k := 1) le_rfl
      norm_num at hc ⊢
      exact hc
    have hmono : μ.real {ω : ℕ → ℤ | X 0 ω = (1 : ℝ)} ≤
        μ.real {ω | firstExceedTime M (0 : ℝ) ω < ⊤} :=
      measureReal_mono hsub (measure_ne_top μ _)
    linarith
  obtain ⟨heq, hne⟩ := stoppedExpectation_ne_v2_formula_of_memF2 hF2 le_rfl
    (Eventually.of_forall fun ω ↦ (hM0 ω).le) hpos_prob
  exact ⟨ℕ → ℤ, inferInstance, μ, hprob_μ, ℱ, M, hF2, hM0, hpos_prob, heq, hne⟩

/-! ### 2. Family $C(3, 1)$ / $F(3, 1)$ Step Measure and Non-Vacuity Witness -/

/-- Explicit step distribution on `ℝ` for the $C(3, 1)$ witness: point mass `1 / 2` at `-1` plus
the half-exponential density `(1 / 2) * exp(-x)` on `(0, ∞)`. -/
noncomputable def c3StepMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x)))

/-- Definitional unfolding of `c3StepMeasure`. -/
theorem c3StepMeasure_def :
    c3StepMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x))) := by
  rfl

private theorem measurable_c3Density :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x))) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.continuous_exp.measurable.comp measurable_neg))

private theorem integrableOn_c3Density (y₀ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x)) (Set.Ioi y₀) volume := by
  have h := (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) y₀).const_mul (1 / 2 : ℝ)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp

private theorem lintegral_c3Density_Ioi (y₀ : ℝ) :
    (∫⁻ x in Set.Ioi y₀, ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x))) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-y₀)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_c3Density y₀)
    (Eventually.of_forall fun _ ↦ by positivity)]
  congr 1
  have h := integral_c3_tail_density (a := (1 : ℝ)) one_pos (1 / 2 : ℝ) y₀
  simpa only [mul_one, neg_one_mul] using h

/-- `c3StepMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_c3StepMeasure : IsProbabilityMeasure c3StepMeasure := by
  refine ⟨?_⟩
  rw [c3StepMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_c3Density_Ioi 0]
  simp only [neg_zero, Real.exp_zero, mul_one]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
  exact ENNReal.inv_two_add_inv_two

/-- For every `y ≥ 0`, `c3StepMeasure` assigns right-tail probability `(1 / 2) * exp(-y)` to
`Set.Ioi y`. -/
theorem c3StepMeasure_real_Ioi {y : ℝ} (hy : 0 ≤ y) :
    c3StepMeasure.real (Set.Ioi y) = (1 / 2 : ℝ) * Real.exp (-1 * y) := by
  have hnotmem : (-1 : ℝ) ∉ Set.Ioi y := by
    simp only [Set.mem_Ioi, not_lt]
    linarith
  have hsub : Set.Ioi y ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hy
  have hmeas : c3StepMeasure (Set.Ioi y) = ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-y)) := by
    rw [c3StepMeasure_def]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem hnotmem, mul_zero, zero_add,
      withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]
    exact lintegral_c3Density_Ioi y
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by positivity), neg_one_mul]

private theorem integrableOn_id_mul_c3Density :
    IntegrableOn (fun x : ℝ ↦ x * ((1 / 2 : ℝ) * Real.exp (-x))) (Set.Ioi (0 : ℝ)) volume := by
  have h1 := (integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
    (by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ)
  refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
  simp only [Real.rpow_one]
  ring

/-- The identity `ℝ → ℝ` is integrable with respect to `c3StepMeasure`. -/
theorem integrable_id_c3StepMeasure :
    Integrable (fun x : ℝ ↦ x) c3StepMeasure := by
  rw [c3StepMeasure_def]
  refine ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure ?_
  rw [integrable_withDensity_iff measurable_c3Density
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun :
      (fun x : ℝ ↦ x * (ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x))).toReal) =
      fun x : ℝ ↦ x * ((1 / 2 : ℝ) * Real.exp (-x)) := by
    ext x
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [hfun]
  exact integrableOn_id_mul_c3Density

/-- The identity `ℝ → ℝ` has mean zero with respect to `c3StepMeasure`. -/
theorem integral_id_c3StepMeasure :
    ∫ x : ℝ, x ∂c3StepMeasure = 0 := by
  have h1 : Integrable (fun x : ℝ ↦ x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable (fun x : ℝ ↦ x)
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x)))) := by
    rw [integrable_withDensity_iff measurable_c3Density
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun :
        (fun x : ℝ ↦ x * (ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x))).toReal) =
        fun x : ℝ ↦ x * ((1 / 2 : ℝ) * Real.exp (-x)) := by
      ext x
      rw [ENNReal.toReal_ofReal (by positivity)]
    rw [hfun]
    exact integrableOn_id_mul_c3Density
  rw [c3StepMeasure_def, integral_add_measure h1 h2]
  have hi1 : ∫ x : ℝ, x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) = -1 / 2 := by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_div]
    norm_num
  have hi2 :
      ∫ x : ℝ, x ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x)))) = 1 / 2 := by
    rw [integral_withDensity_eq_integral_toReal_smul measurable_c3Density
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun :
        (fun x : ℝ ↦ (ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-x))).toReal • x) =
        fun x : ℝ ↦ (0 + x) * ((1 / 2 : ℝ) * 1 * Real.exp (-1 * x)) := by
      ext x
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, neg_one_mul]
      ring
    rw [hfun]
    have h := integral_c3_overshoot_density (a := (1 : ℝ)) (c := (1 / 2 : ℝ))
      (m := (0 : ℝ)) (h := (0 : ℝ)) one_pos (by norm_num) le_rfl
    simpa only [sub_zero, zero_add, div_one, mul_zero, Real.exp_zero, mul_one, one_mul] using h
  rw [hi1, hi2]
  norm_num

/-- Genuine-carrier non-vacuity witness for Family $F(3, 1)$: there exists a probability space,
filtration, and martingale `M` in `MemF3 1` with `M 0 = 0`, strictly positive crossing
probability `P(T_0 < ∞) > 0`, and exact stopped expectation `(0 + 1 / 1) * P(T_0 < ∞)`. -/
theorem exists_memF3_witness :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ),
      MemF3 1 M ℱ μ ∧
      (∀ ω, M 0 ω = 0) ∧
      0 < μ.real {ω | firstExceedTime M 0 ω < ⊤} ∧
      stoppedExpectation μ M (firstExceedTime M 0) =
        (0 + 1 / (1 : ℝ)) * μ.real {ω | firstExceedTime M 0 ω < ⊤} := by
  have hprob_step : IsProbabilityMeasure c3StepMeasure := isProbabilityMeasure_c3StepMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ c3StepMeasure)
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ measurable_pi_apply k
  let ℱ : Filtration ℕ inferInstance := seqNaturalFiltration X hX_meas
  let M : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ c3StepMeasure) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
  have hmp : ∀ k : ℕ, MeasurePreserving (Function.eval k) μ c3StepMeasure :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ c3StepMeasure) k
  have hC3 : ∀ k : ℕ, MemC3 1 (X k) μ := by
    intro k
    have hmap : μ.map (Function.eval k) = c3StepMeasure := (hmp k).map_eq
    have hint_k : Integrable (X k) μ := by
      have h1 : Integrable (fun x : ℝ ↦ x) (μ.map (Function.eval k)) := by
        rw [hmap]
        exact integrable_id_c3StepMeasure
      exact (integrable_map_measure h1.aestronglyMeasurable
        (measurable_pi_apply k).aemeasurable).mp h1
    have hmean_k : ∫ ω, X k ω ∂μ = 0 := by
      have hmeas_id : Measurable (fun x : ℝ ↦ x) := measurable_id
      have h1 := integral_map (μ := μ) (φ := (Function.eval k : (ℕ → ℝ) → ℝ))
        (measurable_pi_apply k).aemeasurable hmeas_id.aestronglyMeasurable
      rw [hmap, integral_id_c3StepMeasure] at h1
      simpa [X] using h1.symm
    have htail_k : ∀ y : ℝ, 0 < y →
        μ.real {ω | y < X k ω} = (1 / 2 : ℝ) * Real.exp (-1 * y) := by
      intro y hy
      have hpre : {ω : ℕ → ℝ | y < X k ω} =
          (Function.eval k : (ℕ → ℝ) → ℝ) ⁻¹' Set.Ioi y := rfl
      rw [hpre, Measure.real, (hmp k).measure_preimage measurableSet_Ioi.nullMeasurableSet,
        ← Measure.real, c3StepMeasure_real_Ioi hy.le]
    rw [memC3_iff]
    refine ⟨one_pos, hint_k, hmean_k, 1 / 2, by norm_num, by norm_num, htail_k⟩
  have hF3 : MemF3 1 M ℱ μ := memF3_partialSum_of_memC3 hX_meas hindep hC3
  have hM0 : ∀ ω, M 0 ω = 0 := fun _ ↦ by simp [M]
  have hpos_prob : 0 < μ.real {ω | firstExceedTime M 0 ω < ⊤} := by
    have hsub : {ω : ℕ → ℝ | (0 : ℝ) < X 0 ω} ⊆ {ω | firstExceedTime M 0 ω < ⊤} := by
      intro ω hω
      have hM1 : M 1 ω ∈ Set.Ioi (0 : ℝ) := by
        simpa [M] using hω
      have hle : firstExceedTime M 0 ω ≤ (1 : WithTop ℕ) := by
        rw [firstExceedTime_apply]
        exact hittingAfter_le_of_mem le_rfl hM1
      exact lt_of_le_of_lt hle (WithTop.coe_lt_top 1)
    have hval : μ.real {ω : ℕ → ℝ | (0 : ℝ) < X 0 ω} = 1 / 2 := by
      have hpre : {ω : ℕ → ℝ | (0 : ℝ) < X 0 ω} =
          (Function.eval 0 : (ℕ → ℝ) → ℝ) ⁻¹' Set.Ioi (0 : ℝ) := rfl
      rw [hpre, Measure.real, (hmp 0).measure_preimage measurableSet_Ioi.nullMeasurableSet,
        ← Measure.real, c3StepMeasure_real_Ioi le_rfl]
      simp
    have hmono : μ.real {ω : ℕ → ℝ | (0 : ℝ) < X 0 ω} ≤
        μ.real {ω | firstExceedTime M 0 ω < ⊤} :=
      measureReal_mono hsub (measure_ne_top μ _)
    linarith
  have heq : stoppedExpectation μ M (firstExceedTime M 0) =
      (0 + 1 / (1 : ℝ)) * μ.real {ω | firstExceedTime M 0 ω < ⊤} := by
    rw [stoppedExpectation_def]
    exact (integral_stoppedValue_firstExceedTime_of_memF3 hF3 le_rfl
      (Eventually.of_forall fun ω ↦ by simp [hM0 ω])).2
  exact ⟨ℕ → ℝ, inferInstance, μ, hprob_μ, ℱ, M, hF3, hM0, hpos_prob, heq⟩

/-! ### 3. Almost-Sure Finiteness $P(T_h < \infty) = 1$ for $F_1$, $F(2, p)$, $F(3, a)$ -/

/-- Independent random variables `X k` with uniformly positive tail probability
`p₀ ≤ μ.real {ω | δ < |X k ω|}` (`δ > 0`, `p₀ > 0`) generate a partial-sum process satisfying
`HasAsymptoticWobble`. -/
theorem hasAsymptoticWobble_partialSum_of_iIndepFun_of_prob_abs_pos
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    {δ p₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p₀)
    (htail : ∀ k : ℕ, p₀ ≤ μ.real {ω | δ < |X k ω|}) :
    HasAsymptoticWobble μ (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
  have hM_meas : ∀ n : ℕ, Measurable (M n) := fun n ↦
    Finset.measurable_sum (Finset.range n) fun j _ ↦ hX j
  have hp₀_le : p₀ ≤ 1 := (htail 0).trans measureReal_le_one
  rw [hasAsymptoticWobble_iff]
  refine tendsto_const_nhds.congr' ?_
  change ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (1 : ℝ) = Filter.limsup (fun k : ℕ ↦
      μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}) atTop
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ / 2, half_pos hδ, fun ε hε_dist hε_pos ↦ ?_⟩
  have hε_lt : ε < δ / 2 := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist
  have hprob_one : ∀ k : ℕ, μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|} = 1 := fun k ↦ by
    let W : Set Ω := {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}
    have hW_eq : W = ⋃ m : ℕ, {ω | ε < |M (k + m) ω - M k ω|} := by
      ext ω; simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨n, hn, hlt⟩ ↦ ⟨n - k, by rwa [Nat.add_sub_of_le hn]⟩,
        fun ⟨m, hlt⟩ ↦ ⟨k + m, Nat.le_add_right k m, hlt⟩⟩
    have hW_meas : MeasurableSet W := by
      rw [hW_eq]
      exact MeasurableSet.iUnion fun m ↦
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((hM_meas (k + m)).sub (hM_meas k)))
    have hcompl_le : ∀ N : ℕ, 1 - μ.real W ≤ (1 - p₀) ^ N := fun N ↦ by
      let B : Set Ω := ⋂ m ∈ Finset.Ico k (k + N), X m ⁻¹' Set.Icc (-δ) δ
      have hsub : Wᶜ ⊆ B := by
        intro ω hω
        simp only [B, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, ← abs_le]
        intro m hm
        have hkm : k ≤ m := (Finset.mem_Ico.mp hm).1
        have hnot : ∀ n ≥ k, |M n ω - M k ω| ≤ ε := fun n hn ↦
          not_lt.mp fun hlt ↦ hω ⟨n, hn, hlt⟩
        have hdiff : X m ω = (M (m + 1) ω - M k ω) - (M m ω - M k ω) := by
          simp [M, Finset.sum_range_succ]
        have h1 := hnot (m + 1) (by omega)
        have h2 := hnot m hkm
        have htri : |X m ω| ≤ |M (m + 1) ω - M k ω| + |M m ω - M k ω| := by
          rw [hdiff]; exact abs_sub _ _
        linarith
      have hB_meas : μ.real B =
          ∏ m ∈ Finset.Ico k (k + N), μ.real (X m ⁻¹' Set.Icc (-δ) δ) := by
        rw [Measure.real,
          (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
            (Finset.Ico k (k + N)) (sets := fun _ ↦ Set.Icc (-δ) δ) (fun _ _ ↦ measurableSet_Icc),
          ENNReal.toReal_prod]
        rfl
      have hfac_le : ∀ m ∈ Finset.Ico k (k + N),
          μ.real (X m ⁻¹' Set.Icc (-δ) δ) ≤ 1 - p₀ := fun m _ ↦ by
        have heq : X m ⁻¹' Set.Icc (-δ) δ = {ω | δ < |X m ω|}ᶜ := by
          ext ω; simp [Set.mem_Icc, abs_le, not_lt]
        have hmeas_m : MeasurableSet {ω | δ < |X m ω|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX m))
        rw [heq, probReal_compl_eq_one_sub hmeas_m]
        linarith [htail m]
      have hprod_le : μ.real B ≤ (1 - p₀) ^ N := by
        rw [hB_meas]
        calc ∏ m ∈ Finset.Ico k (k + N), μ.real (X m ⁻¹' Set.Icc (-δ) δ)
            ≤ ∏ _m ∈ Finset.Ico k (k + N), (1 - p₀) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) hfac_le
          _ = (1 - p₀) ^ N := by
              rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
      calc 1 - μ.real W = μ.real Wᶜ := (probReal_compl_eq_one_sub hW_meas).symm
        _ ≤ μ.real B := measureReal_mono hsub
        _ ≤ (1 - p₀) ^ N := hprod_le
    have hpow : Tendsto (fun N : ℕ ↦ (1 - p₀) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have hle0 : 1 - μ.real W ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hpow hcompl_le
    exact le_antisymm measureReal_le_one (by linarith)
  simp [hprob_one, limsup_const]

private theorem ae_le_floor_of_int_w {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {h : ℝ} (hZ : ∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ))
    (hle : ∀ᵐ ω ∂μ, X ω ≤ h) : ∀ᵐ ω ∂μ, X ω ≤ ((Nat.floor h : ℕ) : ℝ) := by
  filter_upwards [hZ, hle] with ω ⟨k, hk⟩ hleω
  rw [hk] at hleω ⊢
  have hlt_z : k < (Nat.floor h : ℤ) + 1 := by
    exact_mod_cast lt_of_le_of_lt hleω (Nat.lt_floor_add_one h)
  exact_mod_cast (show k ≤ (Nat.floor h : ℤ) by omega)

private theorem setIntegral_firstExceedTime_congr_floor
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {M : ℕ → Ω → ℝ} {h C : ℝ}
    (hZ : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) (hh : 0 ≤ h) {n : ℕ}
    (hfl : ∫ ω in {ω | firstExceedTime M ((Nat.floor h : ℕ) : ℝ) ω = (n : WithTop ℕ)}, M n ω ∂μ =
      C * μ.real {ω | firstExceedTime M ((Nat.floor h : ℕ) : ℝ) ω = (n : WithTop ℕ)}) :
    ∫ ω in {ω | firstExceedTime M h ω = (n : WithTop ℕ)}, M n ω ∂μ =
      C * μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)} := by
  have hset : ({ω | firstExceedTime M h ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ]
      {ω | firstExceedTime M ((Nat.floor h : ℕ) : ℝ) ω = (n : WithTop ℕ)} := by
    filter_upwards [firstExceedTime_ae_eq_floor_of_int hZ hh] with ω hω using by simp [hω]
  rw [setIntegral_congr_set hset, measureReal_congr hset, hfl]

/-- Almost-sure finiteness $P(T_h < \infty) = 1$ and exact stopped expectation for Family $F_1$
under `HasAsymptoticWobble`. -/
theorem ae_firstExceedTime_lt_top_of_memF1_of_wobble
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hF1 : MemF1 M ℱ μ)
    {h : ℝ} (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) (hwobble : HasAsymptoticWobble μ M) :
    μ.real {ω | firstExceedTime M h ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M h ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M h)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M h) ω ∂μ = (Nat.floor h : ℝ) + 1 := by
  obtain ⟨hM, hM0_int, hZ, -⟩ := memF1_iff.mp hF1
  have hB : HasBoundedOvershootAt μ M h 1 := by
    rw [hasBoundedOvershootAt_iff]
    intro n hn
    have heq := setIntegral_firstExceedTime_congr_floor hZ hh
      (setIntegral_firstExceedTime_eq_of_memF1 hF1 (ae_le_floor_of_int_w (hZ 0) hM0) hn)
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le hh]) measureReal_nonneg
  obtain ⟨hprob, hae, hint, -, -⟩ := theorem_4_1_at hM hM0_int hh hwobble hB
  have hstop := (integral_stoppedValue_firstExceedTime_real_of_memF1 hF1 hh hM0).2
  rw [Measure.restrict_eq_self_of_ae_mem hae, hprob, mul_one] at hstop
  exact ⟨hprob, hae, hint, hstop⟩

/-- Almost-sure finiteness $P(T_h < \infty) = 1$ and exact stopped expectation for Family $F(2, p)$
under `HasAsymptoticWobble`. -/
theorem ae_firstExceedTime_lt_top_of_memF2_of_wobble
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ} (hF2 : MemF2 p M ℱ μ)
    {h : ℝ} (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) (hwobble : HasAsymptoticWobble μ M) :
    μ.real {ω | firstExceedTime M h ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M h ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M h)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M h) ω ∂μ = (Nat.floor h : ℝ) + 1 / (1 - p) := by
  have hF2' := hF2
  rw [MemF2_def] at hF2'
  obtain ⟨-, -, hM, hM0_int, hZ, -⟩ := hF2'
  have hB : HasBoundedOvershootAt μ M h (1 / (1 - p)) := by
    rw [hasBoundedOvershootAt_iff]
    intro n hn
    have heq := setIntegral_firstExceedTime_congr_floor hZ hh
      (setIntegral_firstExceedTime_eq_of_memF2 hF2 (ae_le_floor_of_int_w (hZ 0) hM0) hn)
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le hh]) measureReal_nonneg
  obtain ⟨hprob, hae, hint, -, -⟩ := theorem_4_1_at hM hM0_int hh hwobble hB
  have hstop := (integral_stoppedValue_firstExceedTime_real_of_memF2 hF2 hh hM0).2
  rw [Measure.restrict_eq_self_of_ae_mem hae, hprob, mul_one] at hstop
  exact ⟨hprob, hae, hint, hstop⟩

/-- Almost-sure finiteness $P(T_h < \infty) = 1$ and exact stopped expectation for Family $F(3, a)$
under `HasAsymptoticWobble`. -/
theorem ae_firstExceedTime_lt_top_of_memF3_of_wobble
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {a : ℝ} (hF3 : MemF3 a M ℱ μ)
    {h : ℝ} (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) (hwobble : HasAsymptoticWobble μ M) :
    μ.real {ω | firstExceedTime M h ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M h ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M h)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M h) ω ∂μ = h + 1 / a := by
  have hF3' := hF3
  rw [MemF3_def] at hF3'
  obtain ⟨-, hM, hM0_int, -⟩ := hF3'
  have hB : HasBoundedOvershootAt μ M h (1 / a) :=
    hasBoundedOvershootAt_iff.mpr fun n hn ↦ (setIntegral_firstExceedTime_eq_of_memF3 hF3 hM0 hn).le
  obtain ⟨hprob, hae, hint, -, -⟩ := theorem_4_1_at hM hM0_int hh hwobble hB
  have hstop := (integral_stoppedValue_firstExceedTime_of_memF3 hF3 hh hM0).2
  rw [Measure.restrict_eq_self_of_ae_mem hae, hprob, mul_one] at hstop
  exact ⟨hprob, hae, hint, hstop⟩

private theorem measure_preimage_eq_of_map_eq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hmap : μ.map X = μ.map Y)
    {s : Set ℝ} (hs : MeasurableSet s) : μ (X ⁻¹' s) = μ (Y ⁻¹' s) := by
  rw [← Measure.map_apply hX hs, hmap, Measure.map_apply hY hs]

private theorem integrable_and_integral_eq_of_map_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hmap : μ.map X = μ.map Y)
    (hintY : Integrable Y μ) : Integrable X μ ∧ ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ := by
  have hint_id : Integrable (fun x : ℝ ↦ x) (μ.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hintY
  have hintX : Integrable X μ := by
    rw [← hmap] at hint_id
    exact (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp hint_id
  have heq : ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ := by
    have h1 := integral_map (μ := μ) hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    have h2 := integral_map (μ := μ) hY.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [hmap] at h1
    exact h1.symm.trans h2
  exact ⟨hintX, heq⟩

private theorem ae_int_of_map_eq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hmap : μ.map X = μ.map Y)
    (hZ : ∀ᵐ ω ∂μ, ∃ k : ℤ, Y ω = (k : ℝ)) : ∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ) := by
  have hs : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  rw [ae_iff] at hZ ⊢
  have hpre : ∀ f : Ω → ℝ, {ω | ¬ ∃ k : ℤ, f ω = (k : ℝ)} =
      f ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := fun f ↦ by
    ext ω; simp [Set.mem_range, eq_comm]
  rw [hpre X, measure_preimage_eq_of_map_eq hX hY hmap hs, ← hpre Y, hZ]

/-- Almost-sure finiteness $P(T_h < \infty) = 1$ and exact stopped expectation for partial sums
of i.i.d. increments in $C_1$. -/
theorem ae_firstExceedTime_lt_top_of_iid_memC1
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hid : ∀ k, μ.map (X k) = μ.map (X 0)) (hC1 : MemC1 (X 0) μ) {h : ℝ} (hh : 0 ≤ h) :
    let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
    μ.real {ω | firstExceedTime M h ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M h ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M h)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M h) ω ∂μ = (Nat.floor h : ℝ) + 1 := by
  obtain ⟨hint0, hmean0, hZ0, hle0, hpos0⟩ := memC1_iff.mp hC1
  have hC1_all : ∀ k : ℕ, MemC1 (X k) μ := fun k ↦ by
    obtain ⟨hintk, hmeank⟩ := integrable_and_integral_eq_of_map_eq (hX k) (hX 0) (hid k) hint0
    have hlek : ∀ᵐ ω ∂μ, X k ω ≤ 1 := by
      rw [ae_iff] at hle0 ⊢
      have hpre : ∀ f : Ω → ℝ, {ω | ¬ f ω ≤ 1} = f ⁻¹' Set.Ioi (1 : ℝ) := fun f ↦ by
        ext ω; simp [not_le]
      rw [hpre (X k), measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) measurableSet_Ioi,
        ← hpre (X 0), hle0]
    have hposk : 0 < μ.real {ω | X k ω = 1} := by
      have h1 : μ {ω | X k ω = 1} = μ {ω | X 0 ω = 1} :=
        measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) (measurableSet_singleton 1)
      simpa [Measure.real, h1] using hpos0
    exact memC1_iff.mpr
      ⟨hintk, hmeank.trans hmean0, ae_int_of_map_eq (hX k) (hX 0) (hid k) hZ0, hlek, hposk⟩
  have hF1 := memF1_partialSum_of_memC1 hX hindep hC1_all
  have hwobble : HasAsymptoticWobble μ (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) := by
    refine hasAsymptoticWobble_partialSum_of_iIndepFun_of_prob_abs_pos hX hindep
      (δ := 1 / 2) (by norm_num) hpos0 fun k ↦ ?_
    have h1 : μ {ω | X k ω = 1} = μ {ω | X 0 ω = 1} :=
      measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) (measurableSet_singleton 1)
    rw [Measure.real, ← h1, ← Measure.real]
    exact measureReal_mono fun ω (hω : X k ω = 1) ↦ by
      change (1 / 2 : ℝ) < |X k ω|; rw [hω]; norm_num
  exact ae_firstExceedTime_lt_top_of_memF1_of_wobble hF1 hh
    (Eventually.of_forall fun _ ↦ by simpa using hh) hwobble

/-- Almost-sure finiteness $P(T_h < \infty) = 1$ and exact stopped expectation for partial sums
of i.i.d. increments in $C(2, p)$. -/
theorem ae_firstExceedTime_lt_top_of_iid_memC2
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hid : ∀ k, μ.map (X k) = μ.map (X 0)) (hC2 : MemC2 p (X 0) μ) {h : ℝ} (hh : 0 ≤ h) :
    let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
    μ.real {ω | firstExceedTime M h ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M h ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M h)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M h) ω ∂μ = (Nat.floor h : ℝ) + 1 / (1 - p) := by
  obtain ⟨hp0, hp1, hint0, hmean0, hZ0, c, hc0, hc1, htail0⟩ := memC2_iff.mp hC2
  have hC2_all : ∀ k : ℕ, MemC2 p (X k) μ := fun k ↦ by
    obtain ⟨hintk, hmeank⟩ := integrable_and_integral_eq_of_map_eq (hX k) (hX 0) (hid k) hint0
    rw [memC2_iff]
    refine ⟨hp0, hp1, hintk, hmeank.trans hmean0,
      ae_int_of_map_eq (hX k) (hX 0) (hid k) hZ0, c, hc0, hc1, fun m hm ↦ ?_⟩
    have hm_eq : μ {ω | X k ω = (m : ℝ)} = μ {ω | X 0 ω = (m : ℝ)} :=
      measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) (measurableSet_singleton _)
    simpa [Measure.real, hm_eq] using htail0 m hm
  have hF2 := memF2_partialSum_of_memC2 hX hindep hC2_all
  have hwobble : HasAsymptoticWobble μ (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) := by
    have hp0_pos : 0 < c * (1 - p) * p ^ 1 := by
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    refine hasAsymptoticWobble_partialSum_of_iIndepFun_of_prob_abs_pos hX hindep
      (δ := 1 / 2) (by norm_num) hp0_pos fun k ↦ ?_
    have h_eq1 : μ.real {ω | X k ω = (1 : ℝ)} = c * (1 - p) * p ^ 1 := by
      have hm_eq : μ {ω | X k ω = (1 : ℝ)} = μ {ω | X 0 ω = (1 : ℝ)} :=
        measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) (measurableSet_singleton _)
      simpa [Measure.real, hm_eq] using htail0 1 le_rfl
    rw [← h_eq1]
    exact measureReal_mono fun ω (hω : X k ω = (1 : ℝ)) ↦ by
      change (1 / 2 : ℝ) < |X k ω|; rw [hω]; norm_num
  exact ae_firstExceedTime_lt_top_of_memF2_of_wobble hF2 hh
    (Eventually.of_forall fun _ ↦ by simpa using hh) hwobble

/-- Almost-sure finiteness $P(T_h < \infty) = 1$ and exact stopped expectation for partial sums
of i.i.d. increments in $C(3, a)$. -/
theorem ae_firstExceedTime_lt_top_of_iid_memC3
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hid : ∀ k, μ.map (X k) = μ.map (X 0)) (hC3 : MemC3 a (X 0) μ) {h : ℝ} (hh : 0 ≤ h) :
    let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, X j ω
    μ.real {ω | firstExceedTime M h ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂μ, firstExceedTime M h ω < ⊤) ∧
      Integrable (stoppedValue M (firstExceedTime M h)) μ ∧
      ∫ ω, stoppedValue M (firstExceedTime M h) ω ∂μ = h + 1 / a := by
  obtain ⟨ha, hint0, hmean0, c, hc0, hc1, htail0⟩ := memC3_iff.mp hC3
  have hC3_all : ∀ k : ℕ, MemC3 a (X k) μ := fun k ↦ by
    obtain ⟨hintk, hmeank⟩ := integrable_and_integral_eq_of_map_eq (hX k) (hX 0) (hid k) hint0
    rw [memC3_iff]
    refine ⟨ha, hintk, hmeank.trans hmean0, c, hc0, hc1, fun y hy ↦ ?_⟩
    have hy_eq : μ {ω | y < X k ω} = μ {ω | y < X 0 ω} :=
      measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) measurableSet_Ioi
    simpa [Measure.real, hy_eq] using htail0 y hy
  have hF3 := memF3_partialSum_of_memC3 hX hindep hC3_all
  have hwobble : HasAsymptoticWobble μ (fun n ω ↦ ∑ j ∈ Finset.range n, X j ω) := by
    have hp0_pos : 0 < c * Real.exp (-a * 1) := by positivity
    refine hasAsymptoticWobble_partialSum_of_iIndepFun_of_prob_abs_pos hX hindep
      (δ := 1) one_pos hp0_pos fun k ↦ ?_
    have h_eq1 : μ.real {ω | (1 : ℝ) < X k ω} = c * Real.exp (-a * 1) := by
      have hy_eq : μ {ω | (1 : ℝ) < X k ω} = μ {ω | (1 : ℝ) < X 0 ω} :=
        measure_preimage_eq_of_map_eq (hX k) (hX 0) (hid k) measurableSet_Ioi
      simpa [Measure.real, hy_eq] using htail0 1 one_pos
    rw [← h_eq1]
    exact measureReal_mono fun ω (hω : (1 : ℝ) < X k ω) ↦
      lt_of_lt_of_le hω (le_abs_self _)
  exact ae_firstExceedTime_lt_top_of_memF3_of_wobble hF3 hh
    (Eventually.of_forall fun _ ↦ by simpa using hh) hwobble

/-! ### 4. Necessity of Asymptotic Wobble for Conditional $F_1$ Martingales -/

/-- Each increment `counterexample1Step k` of `counterexample1Walk` belongs to `MemC1`. -/
theorem memC1_counterexample1Step (k : ℕ) :
    MemC1 (counterexample1Step k) counterexample1Measure := by
  have hint : Integrable (counterexample1Step k) counterexample1Measure := by
    refine Integrable.of_bound (measurable_counterexample1Step k).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [counterexample1Step_def, Real.norm_eq_abs]
    generalize ω k = x
    fin_cases x <;> norm_num [counterexample1Val_def]
  have hZ : ∀ᵐ ω ∂counterexample1Measure, ∃ z : ℤ, counterexample1Step k ω = (z : ℝ) :=
    Eventually.of_forall fun ω ↦ by
      rw [counterexample1Step_def]
      generalize ω k = x
      fin_cases x
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
  have hle : ∀ᵐ ω ∂counterexample1Measure, counterexample1Step k ω ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      rw [counterexample1Step_def]
      generalize ω k = x
      fin_cases x <;> norm_num [counterexample1Val_def]
  have hpos : 0 < counterexample1Measure.real {ω | counterexample1Step k ω = 1} := by
    have hset : {ω : ℕ → Fin 3 | counterexample1Step k ω = 1} =
        Function.eval k ⁻¹' ({1} : Set (Fin 3)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Function.eval,
        counterexample1Step_def]
      generalize ω k = x
      fin_cases x <;> norm_num [counterexample1Val_def]
    have hmp := measurePreserving_eval_infinitePi counterexample1CoordLaw k
    have h01 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
    have h21 : (2 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
    have hlaw : counterexample1CoordLaw k ({1} : Set (Fin 3)) =
        (2⁻¹ : ℝ≥0∞) * counterexample1Prob k := by
      simp [counterexample1CoordLaw_def, h01, h21]
    rw [Measure.real, hset, counterexample1Measure_def,
      hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, hlaw,
      counterexample1Prob_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    positivity
  exact memC1_iff.mpr ⟨hint, integral_counterexample1Step k, hZ, hle, hpos⟩

/-- The non-stationary walk `counterexample1Walk` belongs to `MemF1`. -/
theorem memF1_counterexample1Walk :
    MemF1 counterexample1Walk counterexample1Filtration counterexample1Measure := by
  rw [memF1_iff]
  refine ⟨martingale_counterexample1Walk, by simp [counterexample1Walk_zero],
    fun n ↦ Eventually.of_forall fun ω ↦ counterexample1Walk_eq_intCast n ω,
    fun n ↦ Eventually.of_forall fun ω ↦ ?_⟩
  rw [counterexample1Walk_succ, add_sub_cancel_left, counterexample1Step_def]
  generalize ω n = x
  fin_cases x <;> norm_num [counterexample1Val_def]

/-- Without asymptotic wobble or stationarity, a martingale in `MemF1` (with every increment
individually in `MemC1`) can satisfy `P(T_0 = ∞) > 0`, as witnessed by `counterexample1Walk`. -/
theorem exists_memF1_not_ae_firstExceedTime_lt_top :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ),
      MemF1 M ℱ μ ∧
      (∀ ω, M 0 ω = 0) ∧
      0 < μ.real {ω | firstExceedTime M 0 ω = ⊤} ∧
      ¬ (∀ᵐ ω ∂μ, firstExceedTime M 0 ω < ⊤) := by
  have hpos : 0 < counterexample1Measure.real {ω | firstExceedTime counterexample1Walk 0 ω =
    ⊤} := by
    rw [firstExceedTime_zero]
    exact lt_of_lt_of_le (by norm_num)
      one_fourth_le_counterexample1Measure_real_firstPositiveTimePos_eq_top
  have hnot_ae : ¬ (∀ᵐ ω ∂counterexample1Measure, firstExceedTime counterexample1Walk 0 ω < ⊤) := by
    intro hae
    have hcompl : {ω | firstExceedTime counterexample1Walk 0 ω = ⊤} =
        {ω | ¬ firstExceedTime counterexample1Walk 0 ω < ⊤} := by
      ext ω; simp [lt_top_iff_ne_top]
    rw [ae_iff] at hae
    rw [Measure.real, hcompl, hae, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨ℕ → Fin 3, inferInstance, counterexample1Measure, inferInstance, counterexample1Filtration,
    counterexample1Walk, memF1_counterexample1Walk, counterexample1Walk_zero, hpos, hnot_ae⟩

end Papers.arxiv_2601_17175
