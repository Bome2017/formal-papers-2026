module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Tools (`arXiv:2605.06899`, Section 2.1 and Appendix A)

Formalizes Markov's inequality (Theorem 2.1, `main.tex:163-168`), the weighted Chernoff upper-
and lower-tail bounds (Theorem 2.2, `main.tex:177-184`, and Appendix Theorem A.1,
`main.tex:493-553`), and the independent uniform `[0, 1]` product probability space used by the
randomized rounding algorithms of Sections 3 and 4.

## Main definitions

* `uniform01`: Lebesgue probability measure restricted to `[0, 1]`.
* `thresholdMeasure`: product of `uniform01` over a finite index type `ι`.

## Main results

* `markov_inequality`: Theorem 2.1 (`main.tex:163-168`).
* `weighted_chernoff_upper`, `weighted_chernoff_lower`: Theorem 2.2 / Theorem A.1
  (`main.tex:177-184`, `493-553`).
* `weighted_chernoff_upper_of_mean_le`: upper-tail variant for a bound `μ̂ ≥ 𝔼[X]`.
* `thresholdMeasure_forall_gt`: product bound for independent uniform threshold exceedances.
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory

section MarkovAndChernoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Theorem 2.1 (Markov's Inequality)** (`main.tex:163-168`): for a nonnegative integrable random
variable `X` and `a > 0`, `Pr[X ≥ a] ≤ 𝔼[X] / a`. -/
theorem markov_inequality {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂μ) / a := by
  rw [le_div_iff₀' ha]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX_nonneg) hX_int a

/-- Convexity of `y ↦ exp (t * y)` on `[0, 1]`: `exp (t * y) ≤ 1 + (exp t - 1) * y`
(`main.tex:513-515`). -/
private theorem exp_mul_le_one_add_exp_sub_one_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℝ) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hy1) hy0
    (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm y t] at h
  linarith

/-- Moment generating function bound for a single `[0, 1]`-valued random variable:
`mgf Y μ t ≤ exp ((exp t - 1) * 𝔼[Y])` (`main.tex:518-519`). -/
private theorem mgf_le_exp_of_mem_Icc [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_range : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf Y μ t ≤ Real.exp ((Real.exp t - 1) * ∫ ω, Y ω ∂μ) := by
  have hY_int : Integrable Y μ := by
    refine Integrable.of_bound hY_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hY_range ω).1]
    exact (hY_range ω).2
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := by
    refine Integrable.of_bound (hY_meas.const_mul t |>.exp).aestronglyMeasurable
      (Real.exp |t|) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * Y ω ≤ |t| * Y ω :=
          mul_le_mul_of_nonneg_right (le_abs_self t) (hY_range ω).1
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (hY_range ω).2 (abs_nonneg t)
      _ = |t| := mul_one _
  have hlin_int : Integrable (fun ω ↦ 1 + (Real.exp t - 1) * Y ω) μ :=
    (integrable_const (1 : ℝ)).add (hY_int.const_mul _)
  have hpt : ∀ ω, Real.exp (t * Y ω) ≤ 1 + (Real.exp t - 1) * Y ω := fun ω ↦
    exp_mul_le_one_add_exp_sub_one_mul (hY_range ω).1 (hY_range ω).2 t
  calc mgf Y μ t = ∫ ω, Real.exp (t * Y ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + (Real.exp t - 1) * Y ω) ∂μ :=
        integral_mono hexp_int hlin_int hpt
    _ = 1 + (Real.exp t - 1) * ∫ ω, Y ω ∂μ := by
        rw [integral_add (integrable_const 1) (hY_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ Real.exp ((Real.exp t - 1) * ∫ ω, Y ω ∂μ) := by
        linarith [Real.add_one_le_exp ((Real.exp t - 1) * ∫ ω, Y ω ∂μ)]

/-- Product MGF bound for a weighted sum of independent `[0, 1]`-valued random variables
(`main.tex:523-524`). -/
private theorem mgf_weighted_sum_le [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {w : ι → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i, w i * X i ω) μ t ≤
      Real.exp ((Real.exp t - 1) * ∫ ω, (∑ i, w i * X i ω) ∂μ) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ w i * X i ω
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hmeas i).const_mul (w i)
  have hY_range : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦
    ⟨mul_nonneg (hw i).1 (hX i ω).1, by
      calc w i * X i ω ≤ 1 * 1 := mul_le_mul (hw i).2 (hX i ω).2 (hX i ω).1 zero_le_one
        _ = 1 := one_mul 1⟩
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun i x ↦ w i * x) (fun i ↦ measurable_const.mul measurable_id)
  have hY_int : ∀ i, Integrable (Y i) μ := fun i ↦
    Integrable.of_bound (hY_meas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_range i ω).1]
      exact (hY_range i ω).2)
  have hsum_eq : (fun ω ↦ ∑ i, w i * X i ω) = ∑ i : ι, Y i := by
    funext ω; simp [Y]
  have hint_sum : ∫ ω, (∑ i, w i * X i ω) ∂μ = ∑ i, ∫ ω, Y i ω ∂μ :=
    integral_finsetSum Finset.univ fun i _ ↦ hY_int i
  rw [hint_sum, hsum_eq, hY_indep.mgf_sum hY_meas Finset.univ, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦
    mgf_le_exp_of_mem_Icc (hY_meas i) (hY_range i) t

/-- Integrability of `exp (t * ∑ i, w i * X i ω)` when `w i, X i ω ∈ [0, 1]`. -/
private theorem integrable_exp_weighted_sum [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {w : ι → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i, w i * X i ω)) μ := by
  have hsum_meas : Measurable (fun ω ↦ ∑ i : ι, w i * X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hmeas i).const_mul (w i)
  refine Integrable.of_bound ((hsum_meas.const_mul t).exp).aestronglyMeasurable
    (Real.exp (|t| * (Fintype.card ι : ℝ))) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hsum0 : 0 ≤ ∑ i : ι, w i * X i ω :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hX i ω).1
  have hsum_le : ∑ i : ι, w i * X i ω ≤ Fintype.card ι := by
    calc ∑ i : ι, w i * X i ω ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by
            calc w i * X i ω ≤ 1 * 1 := mul_le_mul (hw i).2 (hX i ω).2 (hX i ω).1 zero_le_one
              _ = 1 := one_mul 1
      _ = Fintype.card ι := by simp
  calc t * ∑ i, w i * X i ω ≤ |t| * ∑ i, w i * X i ω :=
        mul_le_mul_of_nonneg_right (le_abs_self t) hsum0
    _ ≤ |t| * Fintype.card ι := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

/-- **Upper-tail Weighted Chernoff Bound** with an upper bound `μ̂ ≥ 𝔼[X]` (generalizes Theorem 2.2
/ Theorem A.1, `main.tex:177-184`, `493-533`). -/
theorem weighted_chernoff_upper_of_mean_le [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {w : ι → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {μhat δ₁ : ℝ}
    (hmean : ∫ ω, (∑ i, w i * X i ω) ∂μ ≤ μhat) (hδ₁ : 0 < δ₁) :
    μ.real {ω | (1 + δ₁) * μhat ≤ ∑ i, w i * X i ω} ≤
      (Real.exp δ₁ / (1 + δ₁) ^ (1 + δ₁)) ^ μhat := by
  have h1δ : 0 < 1 + δ₁ := by linarith
  have hlam : 0 ≤ Real.log (1 + δ₁) := Real.log_nonneg (by linarith)
  have hbase_pos : 0 < Real.exp δ₁ / (1 + δ₁) ^ (1 + δ₁) :=
    div_pos (Real.exp_pos δ₁) (Real.rpow_pos_of_pos h1δ _)
  have hrhs_eq : (Real.exp δ₁ / (1 + δ₁) ^ (1 + δ₁)) ^ μhat =
      Real.exp (μhat * (δ₁ - (1 + δ₁) * Real.log (1 + δ₁))) := by
    rw [Real.rpow_def_of_pos hbase_pos, Real.log_div (Real.exp_pos _).ne'
      (Real.rpow_pos_of_pos h1δ _).ne', Real.log_exp, Real.log_rpow h1δ]
    congr 1
    ring
  rw [hrhs_eq]
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i, w i * X i ω)
    ((1 + δ₁) * μhat) hlam (integrable_exp_weighted_sum hmeas hX hw _)
  have hmgf := mgf_weighted_sum_le hindep hmeas hX hw (Real.log (1 + δ₁))
  calc μ.real {ω | (1 + δ₁) * μhat ≤ ∑ i, w i * X i ω}
      ≤ Real.exp (-Real.log (1 + δ₁) * ((1 + δ₁) * μhat)) *
          Real.exp ((Real.exp (Real.log (1 + δ₁)) - 1) * ∫ ω, (∑ i, w i * X i ω) ∂μ) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (-Real.log (1 + δ₁) * ((1 + δ₁) * μhat) +
          δ₁ * ∫ ω, (∑ i, w i * X i ω) ∂μ) := by
        rw [← Real.exp_add, Real.exp_log h1δ, add_sub_cancel_left]
    _ ≤ Real.exp (μhat * (δ₁ - (1 + δ₁) * Real.log (1 + δ₁))) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith

/-- **Theorem 2.2 / Theorem A.1 (Weighted Chernoff Bound, upper tail)** (`main.tex:177-184`,
`493-533`). -/
theorem weighted_chernoff_upper [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {w : ι → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    let mean := ∫ ω, (∑ i, w i * X i ω) ∂μ
    μ.real {ω | (1 + δ₁) * mean ≤ ∑ i, w i * X i ω} ≤
      (Real.exp δ₁ / (1 + δ₁) ^ (1 + δ₁)) ^ mean :=
  weighted_chernoff_upper_of_mean_le hindep hmeas hX hw le_rfl hδ₁

/-- **Theorem 2.2 / Theorem A.1 (Weighted Chernoff Bound, lower tail)** (`main.tex:177-184`,
`493-553`). -/
theorem weighted_chernoff_lower [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {w : ι → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {δ₂ : ℝ} (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1) :
    let mean := ∫ ω, (∑ i, w i * X i ω) ∂μ
    μ.real {ω | ∑ i, w i * X i ω ≤ (1 - δ₂) * mean} ≤
      (Real.exp (-δ₂) / (1 - δ₂) ^ (1 - δ₂)) ^ mean := by
  intro mean
  have h1δ : 0 < 1 - δ₂ := by linarith
  have hlam : Real.log (1 - δ₂) ≤ 0 := Real.log_nonpos h1δ.le (by linarith)
  have hbase_pos : 0 < Real.exp (-δ₂) / (1 - δ₂) ^ (1 - δ₂) :=
    div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1δ _)
  have hrhs_eq : (Real.exp (-δ₂) / (1 - δ₂) ^ (1 - δ₂)) ^ mean =
      Real.exp (mean * (-δ₂ - (1 - δ₂) * Real.log (1 - δ₂))) := by
    rw [Real.rpow_def_of_pos hbase_pos, Real.log_div (Real.exp_pos _).ne'
      (Real.rpow_pos_of_pos h1δ _).ne', Real.log_exp, Real.log_rpow h1δ]
    congr 1
    ring
  rw [hrhs_eq]
  have hmarkov := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i, w i * X i ω)
    ((1 - δ₂) * mean) hlam (integrable_exp_weighted_sum hmeas hX hw _)
  have hmgf := mgf_weighted_sum_le hindep hmeas hX hw (Real.log (1 - δ₂))
  calc μ.real {ω | ∑ i, w i * X i ω ≤ (1 - δ₂) * mean}
      ≤ Real.exp (-Real.log (1 - δ₂) * ((1 - δ₂) * mean)) *
          Real.exp ((Real.exp (Real.log (1 - δ₂)) - 1) * mean) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (mean * (-δ₂ - (1 - δ₂) * Real.log (1 - δ₂))) := by
        rw [← Real.exp_add, Real.exp_log h1δ]
        congr 1
        ring

/-- Numerical bound used in Lemmas 3.4 and 4.6 (`main.tex:326`, `464`): `e² / 27 ≤ e⁻¹`. -/
theorem exp_two_div_twentyseven_le_exp_neg_one :
    Real.exp 2 / (27 : ℝ) ≤ Real.exp (-1) := by
  have hexp1 : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  have hexp3 : Real.exp 3 ≤ 27 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 27)]
  have hmul : Real.exp (-1) * 27 = 27 / Real.exp 1 := by
    rw [Real.exp_neg, inv_mul_eq_div]
  rw [hmul, le_div_iff₀ (Real.exp_pos 1)]
  have h21 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by
    rw [← Real.exp_add]; norm_num
  linarith

/-- Specialization of the weighted Chernoff upper tail at `δ₁ = 2` (`main.tex:324-328`,
`462-466`): `Pr[X ≥ 3 μ̂] ≤ exp (-μ̂)`. -/
theorem weighted_chernoff_three_mul_le_exp [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {w : ι → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {μhat : ℝ} (hμhat : 0 ≤ μhat)
    (hmean : ∫ ω, (∑ i, w i * X i ω) ∂μ ≤ μhat) :
    μ.real {ω | 3 * μhat ≤ ∑ i, w i * X i ω} ≤ Real.exp (-μhat) := by
  have h := weighted_chernoff_upper_of_mean_le hindep hmeas hX hw hmean (by norm_num : (0 : ℝ) < 2)
  have h3 : (1 + (2 : ℝ)) = 3 := by norm_num
  rw [h3] at h
  have hpow : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hpow] at h
  refine h.trans ?_
  have hbase := exp_two_div_twentyseven_le_exp_neg_one
  have hmono := Real.rpow_le_rpow (by positivity) hbase hμhat
  refine hmono.trans ?_
  rw [← Real.exp_mul]
  exact Real.exp_le_exp.mpr (by linarith)

end MarkovAndChernoff

section UniformThreshold

/-- The uniform probability measure on `[0, 1]`, realized as Lebesgue measure restricted to
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def uniform01 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `uniform01` is a probability measure. -/
instance instIsProbabilityMeasureUniform01 : IsProbabilityMeasure uniform01 := by
  refine ⟨?_⟩
  simp [uniform01, Real.volume_Icc]

/-- `uniform01` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_uniform01 : IsProbabilityMeasure uniform01 :=
  instIsProbabilityMeasureUniform01

/-- Probability that a `uniform01` draw is at most `a` (for `a ≥ 0`) equals `min 1 a`. -/
theorem uniform01_real_Iic {a : ℝ} (ha : 0 ≤ a) :
    uniform01.real {t : ℝ | t ≤ a} = min 1 a := by
  have hset : {t : ℝ | t ≤ a} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min 1 a) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    tauto
  rw [measureReal_def, uniform01, Measure.restrict_apply' measurableSet_Icc, hset, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal (le_min zero_le_one ha)]

/-- Probability that a `uniform01` draw strictly exceeds `a` (for `a ≥ 0`) equals
`max 0 (1 - a)`. -/
theorem uniform01_real_Ioi {a : ℝ} (ha : 0 ≤ a) :
    uniform01.real {t : ℝ | a < t} = max 0 (1 - a) := by
  have hcompl : {t : ℝ | a < t} = {t : ℝ | t ≤ a}ᶜ := by
    ext t; simp [not_le]
  have hm : MeasurableSet {t : ℝ | t ≤ a} := measurableSet_Iic
  rw [hcompl, probReal_compl_eq_one_sub hm, uniform01_real_Iic ha]
  rcases le_total 1 a with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), sub_self]
  · rw [min_eq_right h, max_eq_right (by linarith)]

/-- For any `a ≥ 0`, `uniform01.real {t | a < t} ≤ exp (-a)`. -/
theorem uniform01_real_Ioi_le_exp {a : ℝ} (ha : 0 ≤ a) :
    uniform01.real {t : ℝ | a < t} ≤ Real.exp (-a) := by
  rw [uniform01_real_Ioi ha]
  refine max_le (Real.exp_pos _).le ?_
  linarith [Real.add_one_le_exp (-a)]

/-- Integral of the indicator `1_{t ≤ a}` under `uniform01` equals `min 1 a` (for `a ≥ 0`). -/
theorem integral_indicator_Iic_uniform01 {a : ℝ} (ha : 0 ≤ a) :
    ∫ t, (Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) t ∂uniform01 = min 1 a := by
  rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]
  exact uniform01_real_Iic ha

/-- Independent uniform `[0, 1]` product probability measure on `ι → ℝ`. -/
noncomputable def thresholdMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ uniform01

/-- Product expansion of `thresholdMeasure`. -/
theorem thresholdMeasure_eq_pi (ι : Type*) [Fintype ι] :
    thresholdMeasure ι = Measure.pi fun _ : ι ↦ uniform01 := by
  rfl

/-- `thresholdMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureThresholdMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (thresholdMeasure ι) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `thresholdMeasure ι` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_thresholdMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (thresholdMeasure ι) :=
  instIsProbabilityMeasureThresholdMeasure ι

/-- Coordinates under `thresholdMeasure ι` are mutually independent. -/
theorem iIndepFun_thresholdCoord (ι : Type*) [Fintype ι] :
    iIndepFun (fun (i : ι) (t : ι → ℝ) ↦ t i) (thresholdMeasure ι) :=
  iIndepFun_pi (μ := fun _ : ι ↦ uniform01) (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable

/-- Product formula for the probability that `t i > a i` for all `i ∈ S` under
`thresholdMeasure ι`. -/
theorem thresholdMeasure_real_forall_gt {ι : Type*} [Fintype ι] (S : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    (thresholdMeasure ι).real {t : ι → ℝ | ∀ i ∈ S, a i < t i} =
      ∏ i ∈ S, max 0 (1 - a i) := by
  have : IsProbabilityMeasure (thresholdMeasure ι) := isProbabilityMeasure_thresholdMeasure ι
  have hset : {t : ι → ℝ | ∀ i ∈ S, a i < t i} =
      (S : Set ι).pi fun i ↦ {x : ℝ | a i < x} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
  rw [hset, measureReal_def, thresholdMeasure, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i hi ↦ uniform01_real_Ioi (ha i hi)

/-- Exponential upper bound for the probability that `t i > a i` for all `i ∈ S`. -/
theorem thresholdMeasure_real_forall_gt_le_exp {ι : Type*} [Fintype ι] (S : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    (thresholdMeasure ι).real {t : ι → ℝ | ∀ i ∈ S, a i < t i} ≤
      Real.exp (-∑ i ∈ S, a i) := by
  rw [thresholdMeasure_real_forall_gt S ha, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ le_max_left (0 : ℝ) (1 - a i)) fun i hi ↦ by
    rw [← uniform01_real_Ioi (ha i hi)]
    exact uniform01_real_Ioi_le_exp (ha i hi)

/-- Product formula for the probability that `t i ≤ a i` for all `i ∈ S` under
`thresholdMeasure ι`. -/
theorem thresholdMeasure_real_forall_le {ι : Type*} [Fintype ι] (S : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    (thresholdMeasure ι).real {t : ι → ℝ | ∀ i ∈ S, t i ≤ a i} =
      ∏ i ∈ S, min 1 (a i) := by
  have hset : {t : ι → ℝ | ∀ i ∈ S, t i ≤ a i} =
      (S : Set ι).pi fun i ↦ {x : ℝ | x ≤ a i} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
  rw [hset, measureReal_def, thresholdMeasure, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i hi ↦ uniform01_real_Iic (ha i hi)

/-- Integrability of the indicator `1_{t i ≤ a}` under `thresholdMeasure ι`. -/
theorem integrable_threshold_indicator_le {ι : Type*} [Fintype ι] (i : ι) (a : ℝ) :
    Integrable (fun t : ι → ℝ ↦ if t i ≤ a then (1 : ℝ) else 0) (thresholdMeasure ι) := by
  have hmeas : Measurable (fun t : ι → ℝ ↦ if t i ≤ a then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_Iic.preimage (measurable_pi_apply i)) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ ?_)
  split_ifs <;> norm_num

/-- Expectation of the indicator `1_{t i ≤ a}` under `thresholdMeasure ι` equals `min 1 a`. -/
theorem integral_threshold_indicator_le {ι : Type*} [Fintype ι] (i : ι) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t, (if t i ≤ a then (1 : ℝ) else 0) ∂(thresholdMeasure ι) = min 1 a := by
  have hfun : (fun t : ι → ℝ ↦ if t i ≤ a then (1 : ℝ) else 0) =
      {t : ι → ℝ | t i ≤ a}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext t
    simp [Set.indicator]
  have hmeas : MeasurableSet {t : ι → ℝ | t i ≤ a} :=
    measurableSet_Iic.preimage (measurable_pi_apply i)
  rw [hfun]
  change ∫ t, {t : ι → ℝ | t i ≤ a}.indicator (fun _ ↦ (1 : ℝ)) t ∂(thresholdMeasure ι) = min 1 a
  rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  have hset : {t : ι → ℝ | t i ≤ a} = (({i} : Finset ι) : Set ι).pi fun _ ↦ {x : ℝ | x ≤ a} := by
    ext t
    simp
  rw [hset, measureReal_def, thresholdMeasure, Measure.pi_pi_finset]
  simp only [Finset.prod_singleton]
  exact uniform01_real_Iic ha

/-- Central binomial lower bound: `4 ^ r ≤ (2 * r + 1) * Nat.choose (2 * r) r`. -/
theorem four_pow_le_mul_centralBinom (r : ℕ) :
    (4 : ℝ) ^ r ≤ ((2 * r + 1 : ℕ) : ℝ) * ((Nat.choose (2 * r) r : ℕ) : ℝ) := by
  have hnat : 4 ^ r ≤ (2 * r + 1) * Nat.choose (2 * r) r := by
    have h4 : 4 ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
    rw [h4, ← Nat.sum_range_choose (2 * r)]
    calc ∑ i ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) i
        ≤ ∑ _i ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) r := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmid := Nat.choose_le_middle i (2 * r)
          have hdiv : 2 * r / 2 = r := by omega
          rwa [hdiv] at hmid
      _ = (2 * r + 1) * Nat.choose (2 * r) r := by simp
  exact_mod_cast hnat

/-- Exact binomial probability lower bound on `thresholdMeasure (Fin (2 * r))`: for `p ∈ [0, 1]`,
the probability that at least `r` of `2 * r` independent uniform draws are `≤ p` is at least
`Nat.choose (2 * r) r * (p * (1 - p)) ^ r`. -/
theorem thresholdMeasure_card_le_ge_centralBinom {r : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((Nat.choose (2 * r) r : ℕ) : ℝ) * (p * (1 - p)) ^ r ≤
      (thresholdMeasure (Fin (2 * r))).real
        {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} := by
  classical
  let sets : Finset (Finset (Fin (2 * r))) := Finset.powersetCard r Finset.univ
  let E (A : Finset (Fin (2 * r))) : Set (Fin (2 * r) → ℝ) :=
    Set.pi Set.univ fun a ↦ if a ∈ A then {x : ℝ | x ≤ p} else {x : ℝ | p < x}
  have hE_meas : ∀ A ∈ sets, MeasurableSet (E A) := fun A _ ↦
    MeasurableSet.univ_pi fun a ↦ by
      split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Ioi
  have hE_disj : (sets : Set (Finset (Fin (2 * r)))).PairwiseDisjoint E := by
    intro A _ B _ hAB
    rw [Function.onFun, Set.disjoint_left]
    intro u huA huB
    apply hAB
    ext a
    have haA := huA a (Set.mem_univ a)
    have haB := huB a (Set.mem_univ a)
    by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ B <;>
      simp only [h1, h2, ↓reduceIte, Set.mem_ofPred_eq] at haA haB ⊢
    · exact absurd haB (not_lt.mpr haA)
    · exact absurd haA (not_lt.mpr haB)
  have hE_sub : (⋃ A ∈ sets, E A) ⊆
      {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} := by
    intro u hu
    simp only [Set.mem_iUnion, exists_prop] at hu
    obtain ⟨A, hA, huA⟩ := hu
    have hcardA : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hAsub : A ⊆ Finset.univ.filter fun a ↦ u a ≤ p := by
      intro a ha
      rw [Finset.mem_filter]
      have hua := huA a (Set.mem_univ a)
      simp only [ha, ↓reduceIte, Set.mem_ofPred_eq] at hua
      exact ⟨Finset.mem_univ a, hua⟩
    simp only [Set.mem_ofPred_eq]
    calc r = A.card := hcardA.symm
      _ ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card := Finset.card_le_card hAsub
  have hE_prob : ∀ A ∈ sets, (thresholdMeasure (Fin (2 * r))).real (E A) = (p * (1 - p)) ^ r := by
    intro A hA
    have hcardA : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hcardAc : Aᶜ.card = r := by
      have := Finset.card_compl A
      simp only [Fintype.card_fin] at this
      omega
    rw [measureReal_def, thresholdMeasure_eq_pi, Measure.pi_pi, ENNReal.toReal_prod]
    have hsplit : ∏ a : Fin (2 * r),
          (uniform01 (if a ∈ A then {x : ℝ | x ≤ p} else {x : ℝ | p < x})).toReal =
        (∏ a ∈ A, (uniform01 {x : ℝ | x ≤ p}).toReal) *
          (∏ a ∈ Aᶜ, (uniform01 {x : ℝ | p < x}).toReal) := by
      have hu : (Finset.univ : Finset (Fin (2 * r))) = A ∪ Aᶜ := (Finset.union_compl A).symm
      rw [hu, Finset.prod_union disjoint_compl_right]
      congr 1
      · exact Finset.prod_congr rfl fun a ha ↦ by simp [ha]
      · exact Finset.prod_congr rfl fun a ha ↦ by simp [Finset.mem_compl.mp ha]
    rw [hsplit]
    have hp_eq : (uniform01 {x : ℝ | x ≤ p}).toReal = p := by
      rw [← measureReal_def, uniform01_real_Iic hp0, min_eq_right hp1]
    have hq_eq : (uniform01 {x : ℝ | p < x}).toReal = 1 - p := by
      rw [← measureReal_def, uniform01_real_Ioi hp0, max_eq_right (by linarith)]
    simp only [hp_eq, hq_eq, Finset.prod_const, hcardA, hcardAc, mul_pow]
  have hunion_eq : (thresholdMeasure (Fin (2 * r))).real (⋃ A ∈ sets, E A) =
      ∑ A ∈ sets, (thresholdMeasure (Fin (2 * r))).real (E A) :=
    measureReal_biUnion_finset hE_disj hE_meas
  calc ((Nat.choose (2 * r) r : ℕ) : ℝ) * (p * (1 - p)) ^ r
      = (sets.card : ℝ) * (p * (1 - p)) ^ r := by
        simp [sets]
    _ = ∑ A ∈ sets, (thresholdMeasure (Fin (2 * r))).real (E A) := by
        rw [Finset.sum_congr rfl hE_prob, Finset.sum_const, nsmul_eq_mul]
    _ = (thresholdMeasure (Fin (2 * r))).real (⋃ A ∈ sets, E A) := hunion_eq.symm
    _ ≤ (thresholdMeasure (Fin (2 * r))).real
          {u : Fin (2 * r) → ℝ | r ≤ (Finset.univ.filter fun a ↦ u a ≤ p).card} :=
        measureReal_mono hE_sub

end UniformThreshold

end Papers.arxiv_2605_06899
