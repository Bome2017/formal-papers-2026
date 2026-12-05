module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Diadie Ba, "Bias-Corrected
   Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete
   Bivariate Case: Theory and an Application to Motor Insurance", arXiv:2610.02558,
   https://arxiv.org/abs/2610.02558. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02558.Defs
public import Papers.arxiv_2610_02558.Bias
public import Papers.arxiv_2610_02558.Asymptotics
public import Papers.arxiv_2610_02558.IndependenceWilks
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Actuarial Motor Insurance Portfolio and Simulation Witnesses

This module formalizes Section 5 of Amadou Diadié Bâ (*Bias-Corrected
Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete
Bivariate Case: Theory and an Application to Motor Insurance*, `arXiv:2610.02558`):

1. **Actuarial motor insurance portfolio (§5.3)**: `portfolioTable` and `portfolioPMF` on `Fin 3
× Fin 4` (driver's
   age class × claim severity class), marginal row/column totals, strict dependence
   (`0 < bivarMutualInfo portfolioPMF`), rigorous rational bounds matching
   `H(p_{(X,Y)}) ≈ 1.9777`, `H(p_{Y|X}) ≈ 1.0798`, and `I(p_{X:Y}) ≈ 0.0097`, exact `n = 100`
   bias magnitudes (`0.055`, `0.045`, `0.03 > 3 * I(X;Y)`), and an active `Measure.infinitePi`
   non-vacuity witness (`portfolioMeasure`) establishing finite-sample `O(n⁻²)` bias bounds, SLLN
   consistency, and Gaussian CLT for all six estimators.
2. **Independence simulation and `2 × 2` Wilks witness (§5.5–§5.6)**: general `uniformJointPMF`
with vanishing mutual information,
   closed-form entropies, and `O(n⁻²)` positive vs zero-centered MI bias under independence;
   finite-sample variance identity between `corrWilksStat` and `wilksStat`; and the active `2 × 2`
   (`Fin 2 × Fin 2`) uniform Wilks witness on `Measure.infinitePi` (`df = 1`) with χ²₁ weak
   convergence, limiting moments (`mean = 1, var = 2` and `mean = 0, var = 2`), expectation
   convergence (`E[Λ_n] → 1`, `E[Λ_n^{(corr)}] → 0`), and level-`α` calibration.
-/

public section

namespace Papers.arxiv_2610_02558

open scoped BigOperators ENNReal NNReal Topology
open Asymptotics Filter MeasureTheory ProbabilityTheory TauCeti.Probability InformationTheory

/-! ### Private Infinite-Product Helpers -/

section PrivateInfinitePiHelpers

private lemma infinitePi_pmf_eval_spec {δ : Type*} [MeasurableSpace δ] (p : PMF δ) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) ∧
      iIndepFun (fun k (ω : ℕ → δ) ↦ ω k) (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) ∧
      ∀ k, HasLaw (fun ω : ℕ → δ ↦ ω k) p.toMeasure
        (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) :=
  ⟨inferInstance,
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ p.toMeasure,
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ p.toMeasure) k⟩⟩

private lemma infinitePi_pmf_fin_iid {δ : Type*} [MeasurableSpace δ] (p : PMF δ) (n : ℕ) :
    iIndepFun (fun k : Fin n ↦ fun ω : ℕ → δ ↦ ω k.val)
      (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) ∧
      ∀ k : Fin n, HasLaw (fun ω : ℕ → δ ↦ ω k.val) p.toMeasure
        (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) :=
  let ⟨_, hindep, hlaw⟩ := infinitePi_pmf_eval_spec p
  ⟨hindep.precomp Fin.val_injective, fun k ↦ hlaw k.val⟩

end PrivateInfinitePiHelpers

/-! ### §5.3 Actuarial Application: Motor Insurance Portfolio -/

noncomputable section MotorInsurancePortfolio

/-- Joint probability matrix of the motor insurance portfolio,
indexed by driver's age class `Fin 3` (`0 = Young (<25)`, `1 = Adult (25–60)`, `2 = Senior (>60)`)
and claim severity class `Fin 4` (`0 = No claim`, `1 = Minor`, `2 = Moderate`, `3 = Severe`). -/
@[expose] def portfolioTable : Fin 3 → Fin 4 → ℝ≥0 :=
  ![![15 / 100, 10 / 100, 3 / 100, 2 / 100],
    ![35 / 100, 15 / 100, 8 / 100, 2 / 100],
    ![5 / 100, 3 / 100, 1 / 100, 1 / 100]]

/-- Definitional unfolding of `portfolioTable`. -/
lemma portfolioTable_def :
    portfolioTable =
      ![![15 / 100, 10 / 100, 3 / 100, 2 / 100],
        ![35 / 100, 15 / 100, 8 / 100, 2 / 100],
        ![5 / 100, 3 / 100, 1 / 100, 1 / 100]] := rfl

/-- The entries of `portfolioTable` sum to `1`. -/
lemma portfolioTable_sum_one :
    ∑ z : Fin 3 × Fin 4, (portfolioTable z.1 z.2 : ℝ≥0∞) = 1 := by
  have h : ∑ z : Fin 3 × Fin 4, (portfolioTable z.1 z.2 : ℝ) = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, portfolioTable_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hnn : ∑ z : Fin 3 × Fin 4, portfolioTable z.1 z.2 = 1 := by exact_mod_cast h
  rw [← ENNReal.ofNNReal_finsetSum, hnn, ENNReal.coe_one]

/-- Joint probability mass function `p_{(X,Y)}` of the motor insurance portfolio on
`Fin 3 × Fin 4`. -/
@[expose] def portfolioPMF : PMF (Fin 3 × Fin 4) :=
  PMF.ofFintype (fun z : Fin 3 × Fin 4 ↦ (portfolioTable z.1 z.2 : ℝ≥0∞)) portfolioTable_sum_one

/-- Definitional unfolding of `portfolioPMF`. -/
lemma portfolioPMF_def :
    portfolioPMF =
      PMF.ofFintype (fun z : Fin 3 × Fin 4 ↦ (portfolioTable z.1 z.2 : ℝ≥0∞))
        portfolioTable_sum_one := rfl

/-- Pointwise evaluation of `portfolioPMF`. -/
@[simp] lemma portfolioPMF_apply (z : Fin 3 × Fin 4) :
    portfolioPMF z = (portfolioTable z.1 z.2 : ℝ≥0∞) := rfl

/-- Real-valued pointwise evaluation of `portfolioPMF`. -/
lemma toReal_portfolioPMF_apply (z : Fin 3 × Fin 4) :
    (portfolioPMF z).toReal = (portfolioTable z.1 z.2 : ℝ) := by
  rw [portfolioPMF_apply, ENNReal.coe_toReal]

/-- Every cell of the motor insurance portfolio has strictly positive probability. -/
theorem portfolioPMF_pos (z : Fin 3 × Fin 4) : 0 < portfolioPMF z := by
  rcases z with ⟨i, j⟩
  rw [portfolioPMF_apply, ENNReal.coe_pos]
  fin_cases i <;> fin_cases j <;> simp [portfolioTable_def]

/-- Row marginal totals `(0.30, 0.60, 0.10)` of driver's age class in Table 1. -/
theorem toReal_marginalFst_portfolioPMF :
    (marginalFst portfolioPMF 0).toReal = 3 / 10 ∧
    (marginalFst portfolioPMF 1).toReal = 3 / 5 ∧
    (marginalFst portfolioPMF 2).toReal = 1 / 10 := by
  simp only [toReal_marginalFst_apply, Fin.sum_univ_four, toReal_portfolioPMF_apply,
    portfolioTable_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, NNReal.coe_div,
    NNReal.coe_ofNat]
  norm_num

/-- Column marginal totals `(0.55, 0.28, 0.12, 0.05)` of claim severity in Table 1. -/
theorem toReal_marginalSnd_portfolioPMF :
    (marginalSnd portfolioPMF 0).toReal = 55 / 100 ∧
    (marginalSnd portfolioPMF 1).toReal = 28 / 100 ∧
    (marginalSnd portfolioPMF 2).toReal = 12 / 100 ∧
    (marginalSnd portfolioPMF 3).toReal = 5 / 100 := by
  simp only [toReal_marginalSnd_apply, Fin.sum_univ_three, toReal_portfolioPMF_apply,
    portfolioTable_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, NNReal.coe_div,
    NNReal.coe_ofNat]
  norm_num

/-- Strict statistical dependence in the motor insurance portfolio:
`p_{(0,0)} = 0.15 ≠ 0.30 × 0.55`, so
`portfolioPMF ≠ (marginalFst portfolioPMF).prod (marginalSnd portfolioPMF)`. -/
theorem portfolioPMF_ne_prod :
    portfolioPMF ≠ (marginalFst portfolioPMF).prod (marginalSnd portfolioPMF) := by
  intro h
  have h00 := congrArg (fun q : PMF (Fin 3 × Fin 4) ↦ (q (0, 0)).toReal) h
  rw [toReal_portfolioPMF_apply, PMF.prod_apply, ENNReal.toReal_mul] at h00
  obtain ⟨hf0, _, _⟩ := toReal_marginalFst_portfolioPMF
  obtain ⟨hs0, _, _, _⟩ := toReal_marginalSnd_portfolioPMF
  rw [hf0, hs0] at h00
  simp only [portfolioTable_def, Matrix.cons_val_zero, Fin.isValue, NNReal.coe_div,
    NNReal.coe_ofNat] at h00
  norm_num at h00

/-- Strict positivity of mutual information `0 < bivarMutualInfo portfolioPMF` (`§5.3`). -/
theorem bivarMutualInfo_portfolioPMF_pos : 0 < bivarMutualInfo portfolioPMF :=
  lt_of_le_of_ne (bivarMutualInfo_nonneg portfolioPMF)
    (Ne.symm ((bivarMutualInfo_eq_zero_iff portfolioPMF).not.mpr portfolioPMF_ne_prod))

end MotorInsurancePortfolio

/-! ### Exact Log Reductions and Rigorous Benchmark Bounds (`§5.3`, L968–972) -/

noncomputable section PortfolioBenchmarks

private lemma log_one_add_mem_Icc {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (x + 2) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x :=
  ⟨Real.le_log_one_add_of_nonneg hx,
    (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)⟩

private lemma log_seven_mem_Icc :
    19459101 / 10 ^ 7 ≤ Real.log 7 ∧ Real.log 7 ≤ 19459102 / 10 ^ 7 := by
  have hpow : (7 : ℝ) ^ 4 = (2 ^ 5 * 3 * 5 ^ 2) * (1 + 1 / 2400) := by norm_num
  have hlog := congrArg Real.log hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow] at hlog
  obtain ⟨hlo, hhi⟩ := log_one_add_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2400)
  obtain ⟨h2l, h2u⟩ := abs_le.mp Real.log_two_near_10
  obtain ⟨h3l, h3u⟩ := abs_le.mp Real.log_three_near_10
  obtain ⟨h5l, h5u⟩ := abs_le.mp Real.log_five_near_10
  push_cast at hlog
  exact ⟨by linarith, by linarith⟩

private lemma log_eleven_mem_Icc :
    23978952 / 10 ^ 7 ≤ Real.log 11 ∧ Real.log 11 ≤ 23978954 / 10 ^ 7 := by
  have hpow : (5 : ℝ) ^ 2 * (11 : ℝ) ^ 2 = (2 ^ 4 * 3 ^ 3 * 7) * (1 + 1 / 3024) := by norm_num
  have hlog := congrArg Real.log hpow
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog
  obtain ⟨hlo, hhi⟩ := log_one_add_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3024)
  obtain ⟨h2l, h2u⟩ := abs_le.mp Real.log_two_near_10
  obtain ⟨h3l, h3u⟩ := abs_le.mp Real.log_three_near_10
  obtain ⟨h5l, h5u⟩ := abs_le.mp Real.log_five_near_10
  obtain ⟨h7l, h7u⟩ := log_seven_mem_Icc
  push_cast at hlog
  exact ⟨by linarith, by linarith⟩

private lemma log_prime_bounds :
    (287209 / 414355 - 1 / 10 ^ 10 ≤ Real.log 2 ∧
      Real.log 2 ≤ 287209 / 414355 + 1 / 10 ^ 10) ∧
    (109861228867 / 100000000000 - 1 / 10 ^ 10 ≤ Real.log 3 ∧
      Real.log 3 ≤ 109861228867 / 100000000000 + 1 / 10 ^ 10) ∧
    (160943791243 / 100000000000 - 1 / 10 ^ 10 ≤ Real.log 5 ∧
      Real.log 5 ≤ 160943791243 / 100000000000 + 1 / 10 ^ 10) ∧
    (19459101 / 10 ^ 7 ≤ Real.log 7 ∧ Real.log 7 ≤ 19459102 / 10 ^ 7) ∧
    (23978952 / 10 ^ 7 ≤ Real.log 11 ∧ Real.log 11 ≤ 23978954 / 10 ^ 7) :=
  ⟨⟨by linarith [abs_le.mp Real.log_two_near_10], by linarith [abs_le.mp Real.log_two_near_10]⟩,
   ⟨by linarith [abs_le.mp Real.log_three_near_10],
     by linarith [abs_le.mp Real.log_three_near_10]⟩,
   ⟨by linarith [abs_le.mp Real.log_five_near_10], by linarith [abs_le.mp Real.log_five_near_10]⟩,
   log_seven_mem_Icc, log_eleven_mem_Icc⟩

private lemma log_nat_div_hundred {n : ℝ} (a b c d e : ℕ)
    (hn : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) :
    Real.log (n / 100) =
      ((a : ℝ) - 2) * Real.log 2 + (b : ℝ) * Real.log 3 + ((c : ℝ) - 2) * Real.log 5 +
        (d : ℝ) * Real.log 7 + (e : ℝ) * Real.log 11 := by
  have h100 : (100 : ℝ) = 2 ^ 2 * 5 ^ 2 := by norm_num
  have hpos : (0 : ℝ) < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e := by positivity
  rw [hn, Real.log_div hpos.ne' (by norm_num), h100]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  ring

/-- Exact prime-logarithm representation of `jointEntropy portfolioPMF`. -/
theorem jointEntropy_portfolioPMF_eq :
    jointEntropy portfolioPMF =
      (81 / 50 : ℝ) * Real.log 2 - (9 / 25 : ℝ) * Real.log 3 +
        (6 / 5 : ℝ) * Real.log 5 - (7 / 20 : ℝ) * Real.log 7 := by
  rw [jointEntropy_eq_neg_sum]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, toReal_portfolioPMF_apply, portfolioTable_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, NNReal.coe_div, NNReal.coe_ofNat,
    NNReal.coe_one]
  rw [log_nat_div_hundred (n := 15) 0 1 1 0 0 (by norm_num),
    log_nat_div_hundred (n := 10) 1 0 1 0 0 (by norm_num),
    log_nat_div_hundred (n := 3) 0 1 0 0 0 (by norm_num),
    log_nat_div_hundred (n := 2) 1 0 0 0 0 (by norm_num),
    log_nat_div_hundred (n := 35) 0 0 1 1 0 (by norm_num),
    log_nat_div_hundred (n := 8) 3 0 0 0 0 (by norm_num),
    log_nat_div_hundred (n := 5) 0 0 1 0 0 (by norm_num),
    log_nat_div_hundred (n := 1) 0 0 0 0 0 (by norm_num)]
  ring

/-- Exact prime-logarithm representation of `pmfShannonEntropyReal (marginalFst portfolioPMF)`. -/
theorem pmfShannonEntropyReal_marginalFst_portfolioPMF_eq :
    pmfShannonEntropyReal (marginalFst portfolioPMF) =
      (2 / 5 : ℝ) * Real.log 2 - (9 / 10 : ℝ) * Real.log 3 + Real.log 5 := by
  obtain ⟨h0, h1, h2⟩ := toReal_marginalFst_portfolioPMF
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_three, h0, h1, h2]
  simp only [Real.negMulLog]
  rw [show (3 / 10 : ℝ) = 30 / 100 by norm_num, show (3 / 5 : ℝ) = 60 / 100 by norm_num,
    show (1 / 10 : ℝ) = 10 / 100 by norm_num,
    log_nat_div_hundred (n := 30) 1 1 1 0 0 (by norm_num),
    log_nat_div_hundred (n := 60) 2 1 1 0 0 (by norm_num),
    log_nat_div_hundred (n := 10) 1 0 1 0 0 (by norm_num)]
  ring

/-- Exact prime-logarithm representation of `pmfShannonEntropyReal (marginalSnd portfolioPMF)`. -/
theorem pmfShannonEntropyReal_marginalSnd_portfolioPMF_eq :
    pmfShannonEntropyReal (marginalSnd portfolioPMF) =
      (6 / 5 : ℝ) * Real.log 2 - (3 / 25 : ℝ) * Real.log 3 + (7 / 5 : ℝ) * Real.log 5 -
        (7 / 25 : ℝ) * Real.log 7 - (11 / 20 : ℝ) * Real.log 11 := by
  obtain ⟨h0, h1, h2, h3⟩ := toReal_marginalSnd_portfolioPMF
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_four, h0, h1, h2, h3]
  simp only [Real.negMulLog]
  rw [log_nat_div_hundred (n := 55) 0 0 1 0 1 (by norm_num),
    log_nat_div_hundred (n := 28) 2 0 0 1 0 (by norm_num),
    log_nat_div_hundred (n := 12) 2 1 0 0 0 (by norm_num),
    log_nat_div_hundred (n := 5) 0 0 1 0 0 (by norm_num)]
  ring

/-- Exact prime-logarithm representation of `condEntropy portfolioPMF`. -/
theorem condEntropy_portfolioPMF_eq :
    condEntropy portfolioPMF =
      (61 / 50 : ℝ) * Real.log 2 + (27 / 50 : ℝ) * Real.log 3 +
        (1 / 5 : ℝ) * Real.log 5 - (7 / 20 : ℝ) * Real.log 7 := by
  rw [condEntropy_eq_jointEntropy_sub_marginalFst, jointEntropy_portfolioPMF_eq,
    pmfShannonEntropyReal_marginalFst_portfolioPMF_eq]
  ring

/-- Exact prime-logarithm representation of `bivarMutualInfo portfolioPMF`. -/
theorem bivarMutualInfo_portfolioPMF_eq :
    bivarMutualInfo portfolioPMF =
      -(1 / 50 : ℝ) * Real.log 2 - (33 / 50 : ℝ) * Real.log 3 + (6 / 5 : ℝ) * Real.log 5 +
        (7 / 100 : ℝ) * Real.log 7 - (11 / 20 : ℝ) * Real.log 11 := by
  rw [bivarMutualInfo_eq_add_sub_jointEntropy, pmfShannonEntropyReal_marginalFst_portfolioPMF_eq,
    pmfShannonEntropyReal_marginalSnd_portfolioPMF_eq, jointEntropy_portfolioPMF_eq]
  ring

/-- Rigorous numerical enclosure for `jointEntropy portfolioPMF` (`1.9776 < H(X,Y) < 1.9777`,
matching `H(p_{(X,Y)}) ≈ 1.9777` nats in §5.3). -/
theorem jointEntropy_portfolioPMF_bounds :
    |jointEntropy portfolioPMF - 19777 / 10000| < 1 / 10000 ∧
    (19776 / 10000 < jointEntropy portfolioPMF ∧ jointEntropy portfolioPMF < 19777 / 10000) := by
  obtain ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h5l, h5u⟩, ⟨h7l, h7u⟩, _⟩ := log_prime_bounds
  rw [jointEntropy_portfolioPMF_eq]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Rigorous numerical enclosure for `condEntropy portfolioPMF` (`1.0797 < H(Y|X) < 1.0798`,
matching `H(p_{Y|X}) ≈ 1.0798` nats in §5.3). -/
theorem condEntropy_portfolioPMF_bounds :
    |condEntropy portfolioPMF - 10798 / 10000| < 1 / 10000 ∧
    (10797 / 10000 < condEntropy portfolioPMF ∧ condEntropy portfolioPMF < 10798 / 10000) := by
  obtain ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h5l, h5u⟩, ⟨h7l, h7u⟩, _⟩ := log_prime_bounds
  rw [condEntropy_portfolioPMF_eq]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Rigorous numerical enclosure for `bivarMutualInfo portfolioPMF` (`0.0097 < I(X;Y) < 0.0098`,
matching `I(p_{X:Y}) ≈ 0.0097` nats in §5.3 and confirming `0 < I(X;Y)` numerically). -/
theorem bivarMutualInfo_portfolioPMF_bounds :
    |bivarMutualInfo portfolioPMF - 97 / 10000| < 1 / 10000 ∧
    (97 / 10000 < bivarMutualInfo portfolioPMF ∧ bivarMutualInfo portfolioPMF < 98 / 10000) := by
  obtain ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h5l, h5u⟩, ⟨h7l, h7u⟩, ⟨h11l, h11u⟩⟩ := log_prime_bounds
  rw [bivarMutualInfo_portfolioPMF_eq]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end PortfolioBenchmarks

/-! ### Exact `n = 100` Bias Magnitudes and `Measure.infinitePi` Portfolio Witness -/

noncomputable section PortfolioBiasAndWitness

/-- Exact `n = 100` joint-entropy correction magnitude `(3 * 4 - 1) / (2 * 100) = 11 / 200`
(`0.055`) for any `100`-observation portfolio sample (`§5.3`). -/
theorem portfolio_corrJointEntropy_sub_plugIn_n100 (xy : Fin 100 → Fin 3 × Fin 4) :
    corrJointEntropy xy - plugInJointEntropy xy = 11 / 200 := by
  rw [corrJointEntropy_sub_plugIn]
  norm_num

/-- Exact `n = 100` conditional-entropy correction magnitude `3 * (4 - 1) / (2 * 100) = 9 / 200`
(`0.045`) for any `100`-observation portfolio sample (`§5.3`). -/
theorem portfolio_corrCondEntropy_sub_plugIn_n100 (xy : Fin 100 → Fin 3 × Fin 4) :
    corrCondEntropy xy - plugInCondEntropy xy = 9 / 200 := by
  rw [corrCondEntropy_sub_plugIn]
  norm_num

/-- Exact `n = 100` mutual-information leading bias magnitude
`(3 - 1) * (4 - 1) / (2 * 100) = 3 / 100` (`0.03`) for any `100`-observation portfolio sample
(`§5.3`, L985–988). -/
theorem portfolio_plugInMutualInfo_sub_corr_n100 (xy : Fin 100 → Fin 3 × Fin 4) :
    plugInMutualInfo xy - corrMutualInfo xy = 3 / 100 := by
  have h := corrMutualInfo_sub_plugIn xy
  norm_num at h
  linarith

/-- At `n = 100`, the leading mutual-information plug-in bias `3 / 100` (`0.03`) exceeds three
times the true portfolio mutual information `I(p_{X:Y})` (`§5.3`, L986). -/
theorem portfolio_n100_mi_bias_gt_three_mul_true :
    3 * bivarMutualInfo portfolioPMF < 3 / 100 ∧
    3 * (98 / 10000 : ℝ) < 3 / 100 := by
  obtain ⟨_, _, hhi⟩ := bivarMutualInfo_portfolioPMF_bounds
  exact ⟨by linarith, by norm_num⟩

/-- Infinite i.i.d. product probability measure on `ℕ → Fin 3 × Fin 4` with marginal law
`portfolioPMF.toMeasure`. -/
@[expose] def portfolioMeasure : Measure (ℕ → Fin 3 × Fin 4) :=
  Measure.infinitePi fun _ : ℕ ↦ portfolioPMF.toMeasure

/-- Definitional unfolding of `portfolioMeasure`. -/
lemma portfolioMeasure_def :
    portfolioMeasure = Measure.infinitePi fun _ : ℕ ↦ portfolioPMF.toMeasure := rfl

/-- `portfolioMeasure` is a probability measure. -/
theorem isProbabilityMeasure_portfolioMeasure : IsProbabilityMeasure portfolioMeasure :=
  (infinitePi_pmf_eval_spec portfolioPMF).1

scoped instance instIsProbabilityMeasurePortfolioMeasure :
    IsProbabilityMeasure portfolioMeasure :=
  isProbabilityMeasure_portfolioMeasure

/-- Coordinate projections under `portfolioMeasure` are mutually independent. -/
theorem iIndepFun_portfolioMeasure :
    iIndepFun (fun k (ω : ℕ → Fin 3 × Fin 4) ↦ ω k) portfolioMeasure :=
  (infinitePi_pmf_eval_spec portfolioPMF).2.1

/-- Every coordinate projection under `portfolioMeasure` has law `portfolioPMF.toMeasure`. -/
theorem hasLaw_portfolioMeasure (k : ℕ) :
    HasLaw (fun ω : ℕ → Fin 3 × Fin 4 ↦ ω k) portfolioPMF.toMeasure portfolioMeasure :=
  (infinitePi_pmf_eval_spec portfolioPMF).2.2 k

/-- Under `portfolioMeasure`, driver's age class and claim severity are strictly dependent at
every index `k`. -/
theorem not_indepFun_portfolioMeasure (k : ℕ) :
    ¬ IndepFun (fun ω : ℕ → Fin 3 × Fin 4 ↦ (ω k).1)
      (fun ω : ℕ → Fin 3 × Fin 4 ↦ (ω k).2) portfolioMeasure := by
  rw [← bivarMutualInfo_eq_zero_iff_indep portfolioPMF (hasLaw_portfolioMeasure k)]
  exact bivarMutualInfo_portfolioPMF_pos.ne'

/-- Active finite-sample `O(n⁻²)` bias bounds for all six plug-in and bias-corrected estimators on
`portfolioMeasure`, establishing joint non-vacuity of `Bias` on the `3 × 4` dependent model. -/
theorem portfolioMeasure_finite_sample_bias_bounds :
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, plugInJointEntropy (fun k : Fin n ↦ ω k.val) ∂portfolioMeasure -
        (jointEntropy portfolioPMF - 11 / (2 * (n : ℝ)))| ≤ C / (n : ℝ) ^ 2) ∧
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, corrJointEntropy (fun k : Fin n ↦ ω k.val) ∂portfolioMeasure -
        jointEntropy portfolioPMF| ≤ C / (n : ℝ) ^ 2) ∧
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, plugInCondEntropy (fun k : Fin n ↦ ω k.val) ∂portfolioMeasure -
        (condEntropy portfolioPMF - 9 / (2 * (n : ℝ)))| ≤ C / (n : ℝ) ^ 2) ∧
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, corrCondEntropy (fun k : Fin n ↦ ω k.val) ∂portfolioMeasure -
        condEntropy portfolioPMF| ≤ C / (n : ℝ) ^ 2) ∧
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, plugInMutualInfo (fun k : Fin n ↦ ω k.val) ∂portfolioMeasure -
        (bivarMutualInfo portfolioPMF + 3 / (n : ℝ))| ≤ C / (n : ℝ) ^ 2) ∧
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, corrMutualInfo (fun k : Fin n ↦ ω k.val) ∂portfolioMeasure -
        bivarMutualInfo portfolioPMF| ≤ C / (n : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_bound_integral_plugInJointEntropy_sub_of_pos (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_bound_integral_corrJointEntropy_sub_of_pos (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_bound_integral_plugInCondEntropy_sub_of_pos (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos
  obtain ⟨C₄, hC₄0, hC₄⟩ :=
    exists_bound_integral_corrCondEntropy_sub_of_pos (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos
  obtain ⟨C₅, hC₅0, hC₅⟩ :=
    exists_bound_integral_plugInMutualInfo_sub_of_pos (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos
  obtain ⟨C₆, hC₆0, hC₆⟩ :=
    exists_bound_integral_corrMutualInfo_sub_of_pos (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos
  have hf (n : ℕ) := infinitePi_pmf_fin_iid portfolioPMF n
  refine ⟨⟨C₁, hC₁0, fun n _ ↦ ?_⟩, ⟨C₂, hC₂0, fun n _ ↦ ?_⟩, ⟨C₃, hC₃0, fun n _ ↦ ?_⟩,
    ⟨C₄, hC₄0, fun n _ ↦ ?_⟩, ⟨C₅, hC₅0, fun n _ ↦ ?_⟩, ⟨C₆, hC₆0, fun n _ ↦ ?_⟩⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat, show ((3 : ℝ) * 4 - 1) = 11 by norm_num] using
      hC₁ n _ (hf n).1 (hf n).2
  · exact hC₂ n _ (hf n).1 (hf n).2
  · simpa only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) * (4 - 1) = 9 by norm_num] using
      hC₃ n _ (hf n).1 (hf n).2
  · exact hC₄ n _ (hf n).1 (hf n).2
  · have h := hC₅ n _ (hf n).1 (hf n).2
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    rwa [show ((3 : ℝ) - 1) * (4 - 1) / (2 * (n : ℝ)) = 3 / (n : ℝ) by ring] at h
  · exact hC₆ n _ (hf n).1 (hf n).2

/-- Almost sure strong-law consistency of all six estimators under `portfolioMeasure`. -/
theorem portfolioMeasure_ae_tendsto :
    (∀ᵐ ω ∂portfolioMeasure, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; plugInJointEntropy (fun k : Fin n ↦ ω k.val))
      atTop (𝓝 (jointEntropy portfolioPMF))) ∧
    (∀ᵐ ω ∂portfolioMeasure, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; corrJointEntropy (fun k : Fin n ↦ ω k.val))
      atTop (𝓝 (jointEntropy portfolioPMF))) ∧
    (∀ᵐ ω ∂portfolioMeasure, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; plugInCondEntropy (fun k : Fin n ↦ ω k.val))
      atTop (𝓝 (condEntropy portfolioPMF))) ∧
    (∀ᵐ ω ∂portfolioMeasure, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; corrCondEntropy (fun k : Fin n ↦ ω k.val))
      atTop (𝓝 (condEntropy portfolioPMF))) ∧
    (∀ᵐ ω ∂portfolioMeasure, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; plugInMutualInfo (fun k : Fin n ↦ ω k.val))
      atTop (𝓝 (bivarMutualInfo portfolioPMF))) ∧
    (∀ᵐ ω ∂portfolioMeasure, Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩; corrMutualInfo (fun k : Fin n ↦ ω k.val))
      atTop (𝓝 (bivarMutualInfo portfolioPMF))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ae_tendsto_plugInJointEntropy (P := portfolioMeasure)
      portfolioPMF iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
    simpa only using h
  · have h := ae_tendsto_corrJointEntropy (P := portfolioMeasure)
      portfolioPMF iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
    simpa only using h
  · have h := ae_tendsto_plugInCondEntropy (P := portfolioMeasure)
      portfolioPMF iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
    simpa only using h
  · have h := ae_tendsto_corrCondEntropy (P := portfolioMeasure)
      portfolioPMF iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
    simpa only using h
  · have h := ae_tendsto_plugInMutualInfo (P := portfolioMeasure)
      portfolioPMF iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
    simpa only using h
  · have h := ae_tendsto_corrMutualInfo (P := portfolioMeasure)
      portfolioPMF iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
    simpa only using h

/-- Gaussian CLT for all six plug-in and bias-corrected estimators under `portfolioMeasure`,
establishing joint non-vacuity of `Asymptotics` on the `3 × 4` dependent portfolio. -/
theorem portfolioMeasure_clt :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3 × Fin 4) ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (plugInJointEntropy (fun k : Fin n ↦ ω k.val) - jointEntropy portfolioPMF))
      atTop (id : ℝ → ℝ) (fun _ ↦ portfolioMeasure)
      (gaussianReal 0
        (NNReal.mk (asympVarJoint portfolioPMF) (asympVarJoint_nonneg portfolioPMF))) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3 × Fin 4) ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (corrJointEntropy (fun k : Fin n ↦ ω k.val) - jointEntropy portfolioPMF))
      atTop (id : ℝ → ℝ) (fun _ ↦ portfolioMeasure)
      (gaussianReal 0
        (NNReal.mk (asympVarJoint portfolioPMF) (asympVarJoint_nonneg portfolioPMF))) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3 × Fin 4) ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (plugInCondEntropy (fun k : Fin n ↦ ω k.val) - condEntropy portfolioPMF))
      atTop (id : ℝ → ℝ) (fun _ ↦ portfolioMeasure)
      (gaussianReal 0
        (NNReal.mk (asympVarCond portfolioPMF) (asympVarCond_nonneg portfolioPMF))) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3 × Fin 4) ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (corrCondEntropy (fun k : Fin n ↦ ω k.val) - condEntropy portfolioPMF))
      atTop (id : ℝ → ℝ) (fun _ ↦ portfolioMeasure)
      (gaussianReal 0
        (NNReal.mk (asympVarCond portfolioPMF) (asympVarCond_nonneg portfolioPMF))) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3 × Fin 4) ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (plugInMutualInfo (fun k : Fin n ↦ ω k.val) - bivarMutualInfo portfolioPMF))
      atTop (id : ℝ → ℝ) (fun _ ↦ portfolioMeasure)
      (gaussianReal 0
        (NNReal.mk (asympVarMutual portfolioPMF) (asympVarMutual_nonneg portfolioPMF))) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Fin 3 × Fin 4) ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      √(n : ℝ) * (corrMutualInfo (fun k : Fin n ↦ ω k.val) - bivarMutualInfo portfolioPMF))
      atTop (id : ℝ → ℝ) (fun _ ↦ portfolioMeasure)
      (gaussianReal 0
        (NNReal.mk (asympVarMutual portfolioPMF) (asympVarMutual_nonneg portfolioPMF))) :=
  ⟨tendstoInDistribution_sqrt_mul_plugInJointEntropy_sub (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
      (HasLaw.id (μ := gaussianReal 0
        (NNReal.mk (asympVarJoint portfolioPMF) (asympVarJoint_nonneg portfolioPMF)))),
   tendstoInDistribution_sqrt_mul_corrJointEntropy_sub (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
      (HasLaw.id (μ := gaussianReal 0
        (NNReal.mk (asympVarJoint portfolioPMF) (asympVarJoint_nonneg portfolioPMF)))),
   tendstoInDistribution_sqrt_mul_plugInCondEntropy_sub (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
      (HasLaw.id (μ := gaussianReal 0
        (NNReal.mk (asympVarCond portfolioPMF) (asympVarCond_nonneg portfolioPMF)))),
   tendstoInDistribution_sqrt_mul_corrCondEntropy_sub (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
      (HasLaw.id (μ := gaussianReal 0
        (NNReal.mk (asympVarCond portfolioPMF) (asympVarCond_nonneg portfolioPMF)))),
   tendstoInDistribution_sqrt_mul_plugInMutualInfo_sub (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
      (HasLaw.id (μ := gaussianReal 0
        (NNReal.mk (asympVarMutual portfolioPMF) (asympVarMutual_nonneg portfolioPMF)))),
   tendstoInDistribution_sqrt_mul_corrMutualInfo_sub (P := portfolioMeasure)
      portfolioPMF portfolioPMF_pos iIndepFun_portfolioMeasure hasLaw_portfolioMeasure
      (HasLaw.id (μ := gaussianReal 0
        (NNReal.mk (asympVarMutual portfolioPMF) (asympVarMutual_nonneg portfolioPMF))))⟩

end PortfolioBiasAndWitness

/-! ### §5.5–§5.6 Independence Model and `2 × 2` Uniform Wilks Witness -/

noncomputable section IndependenceAndUniformWilks

section UniformJointModel

/-- Uniform independent joint distribution `(PMF.uniformFintype α).prod (PMF.uniformFintype β)` on
`α × β` (`§5.5`). -/
@[expose] def uniformJointPMF (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    PMF (α × β) :=
  (PMF.uniformFintype α).prod (PMF.uniformFintype β)

/-- Definitional unfolding of `uniformJointPMF`. -/
lemma uniformJointPMF_def (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    uniformJointPMF α β = (PMF.uniformFintype α).prod (PMF.uniformFintype β) := rfl

/-- Pointwise evaluation `uniformJointPMF α β (i, j) = (|α| * |β|)⁻¹` (`§5.5`). -/
@[simp] lemma uniformJointPMF_apply (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (z : α × β) :
    uniformJointPMF α β z = ((Fintype.card α : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞))⁻¹ := by
  rw [uniformJointPMF_def, PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

/-- Real-valued pointwise evaluation of `uniformJointPMF`. -/
lemma toReal_uniformJointPMF_apply (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (z : α × β) :
    (uniformJointPMF α β z).toReal = ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ := by
  rw [uniformJointPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- `uniformJointPMF α β` coincides with `PMF.uniformFintype (α × β)` (`p_{i,j} = 1 / (rs)`). -/
lemma uniformJointPMF_eq_uniformFintype (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    uniformJointPMF α β = PMF.uniformFintype (α × β) := by
  ext z
  rw [uniformJointPMF_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul]

/-- Every cell of `uniformJointPMF α β` has strictly positive probability. -/
theorem uniformJointPMF_pos (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (z : α × β) :
    0 < uniformJointPMF α β z := by
  rw [uniformJointPMF_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.natCast_ne_top _))

/-- First marginal of `uniformJointPMF α β` is `PMF.uniformFintype α`. -/
@[simp] lemma marginalFst_uniformJointPMF (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    marginalFst (uniformJointPMF α β) = PMF.uniformFintype α := by
  rw [marginalFst_def, uniformJointPMF_def]
  ext i
  rw [PMF.map_fst_apply_fintype]
  have hsum : (∑ j : β, PMF.uniformFintype β j) = 1 :=
    (tsum_fintype fun j ↦ PMF.uniformFintype β j).symm.trans (PMF.uniformFintype β).tsum_coe
  simp only [PMF.prod_apply, ← Finset.mul_sum, hsum, mul_one]

/-- Second marginal of `uniformJointPMF α β` is `PMF.uniformFintype β`. -/
@[simp] lemma marginalSnd_uniformJointPMF (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    marginalSnd (uniformJointPMF α β) = PMF.uniformFintype β := by
  rw [marginalSnd_def, uniformJointPMF_def]
  ext j
  rw [PMF.map_snd_apply_fintype]
  have hsum : (∑ i : α, PMF.uniformFintype α i) = 1 :=
    (tsum_fintype fun i ↦ PMF.uniformFintype α i).symm.trans (PMF.uniformFintype α).tsum_coe
  simp only [PMF.prod_apply, ← Finset.sum_mul, hsum, one_mul]

/-- `uniformJointPMF α β` factorizes as the product of its marginals. -/
lemma uniformJointPMF_eq_prod (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    uniformJointPMF α β =
      (marginalFst (uniformJointPMF α β)).prod (marginalSnd (uniformJointPMF α β)) := by
  rw [marginalFst_uniformJointPMF, marginalSnd_uniformJointPMF, uniformJointPMF_def]

/-- Vanishing true mutual information `bivarMutualInfo (uniformJointPMF α β) = 0` (`§5.5`). -/
theorem bivarMutualInfo_uniformJointPMF (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    bivarMutualInfo (uniformJointPMF α β) = 0 :=
  bivarMutualInfo_eq_zero_of_eq_prod (uniformJointPMF_eq_prod α β)

/-- Closed-form joint entropy `jointEntropy (uniformJointPMF α β) = log (|α| * |β|)` (`§5.5`). -/
theorem jointEntropy_uniformJointPMF (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    jointEntropy (uniformJointPMF α β) = Real.log ((Fintype.card α : ℝ) * Fintype.card β) := by
  rw [jointEntropy_def, uniformJointPMF_eq_uniformFintype,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (α × β))).mpr rfl,
    Fintype.card_prod, Nat.cast_mul]

/-- Closed-form conditional entropy `condEntropy (uniformJointPMF α β) = log |β|` (`§5.5`). -/
theorem condEntropy_uniformJointPMF (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    condEntropy (uniformJointPMF α β) = Real.log (Fintype.card β : ℝ) := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [condEntropy_eq_jointEntropy_sub_marginalFst, jointEntropy_uniformJointPMF,
    marginalFst_uniformJointPMF,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl,
    Real.log_mul ha hb]
  ring

/-- Infinite i.i.d. product probability measure on `ℕ → α × β` for `uniformJointPMF α β`
(`§5.5`). -/
@[expose] def uniformJointMeasure (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] : Measure (ℕ → α × β) :=
  Measure.infinitePi fun _ : ℕ ↦ (uniformJointPMF α β).toMeasure

/-- Definitional unfolding of `uniformJointMeasure`. -/
lemma uniformJointMeasure_def (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] :
    uniformJointMeasure α β =
      Measure.infinitePi fun _ : ℕ ↦ (uniformJointPMF α β).toMeasure := rfl

scoped instance instIsProbabilityMeasureUniformJointMeasure (α β : Type*) [Fintype α]
    [Fintype β] [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β] :
    IsProbabilityMeasure (uniformJointMeasure α β) :=
  (infinitePi_pmf_eval_spec (uniformJointPMF α β)).1

/-- Coordinate projections under `uniformJointMeasure α β` are mutually independent. -/
theorem iIndepFun_uniformJointMeasure (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β] :
    iIndepFun (fun k (ω : ℕ → α × β) ↦ ω k) (uniformJointMeasure α β) :=
  (infinitePi_pmf_eval_spec (uniformJointPMF α β)).2.1

/-- Every coordinate projection under `uniformJointMeasure α β` has law
`(uniformJointPMF α β).toMeasure`. -/
theorem hasLaw_uniformJointMeasure (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β] (k : ℕ) :
    HasLaw (fun ω : ℕ → α × β ↦ ω k) (uniformJointPMF α β).toMeasure
      (uniformJointMeasure α β) :=
  (infinitePi_pmf_eval_spec (uniformJointPMF α β)).2.2 k

/-- Active `Measure.infinitePi` independence simulation witness for general `r × s` uniform tables
(`2 ≤ |α|, 2 ≤ |β|`, `§5.5`): the plug-in estimator has `O(n⁻²)` error
around the positive leading bias `(|α| - 1)(|β| - 1) / (2n)`, `corrMutualInfo` has `O(n⁻²)`
error around `0`, and `|E[I^{(corr)}]| < E[I]` eventually. -/
theorem uniformJointMeasure_indep_bias (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β) :
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, plugInMutualInfo (fun k : Fin n ↦ ω k.val) ∂uniformJointMeasure α β -
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))| ≤
        C / (n : ℝ) ^ 2) ∧
    (∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n],
      |∫ ω, corrMutualInfo (fun k : Fin n ↦ ω k.val) ∂uniformJointMeasure α β| ≤
        C / (n : ℝ) ^ 2) ∧
    (∀ᶠ n : ℕ in atTop, ∃ (_ : NeZero n),
      |∫ ω, corrMutualInfo (fun k : Fin n ↦ ω k.val) ∂uniformJointMeasure α β| <
        ∫ ω, plugInMutualInfo (fun k : Fin n ↦ ω k.val) ∂uniformJointMeasure α β) := by
  have hindep := iIndepFun_uniformJointMeasure α β
  have hlaw := hasLaw_uniformJointMeasure α β
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_integral_plugInMutualInfo_sub_of_indep
    (P := uniformJointMeasure α β) (uniformJointPMF α β)
    (uniformJointPMF_pos α β) (uniformJointPMF_eq_prod α β)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_bound_integral_corrMutualInfo_of_indep
    (P := uniformJointMeasure α β) (uniformJointPMF α β)
    (uniformJointPMF_pos α β) (uniformJointPMF_eq_prod α β)
  have hmi := eventually_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo hα hβ
    (uniformJointPMF α β) (uniformJointPMF_pos α β) (uniformJointPMF_eq_prod α β) hindep hlaw
  exact ⟨⟨C₁, hC₁0, fun n _ ↦ hC₁ n _ (hindep.precomp Fin.val_injective) fun k ↦ hlaw k.val⟩,
    ⟨C₂, hC₂0, fun n _ ↦ hC₂ n _ (hindep.precomp Fin.val_injective) fun k ↦ hlaw k.val⟩, hmi⟩

end UniformJointModel

section TwoByTwoWilksWitness

/-- Exact finite-sample variance identity `Var(Λ_n^{(corr)}) = Var(Λ_n)` (`\label{sec:wilks_sim}`,
observation 2). -/
theorem variance_corrWilksStat_eq_wilksStat {Ω α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β}
    (hXY : AEMeasurable (fun ω ↦ wilksStat (fun k ↦ XY k ω)) P) :
    variance (fun ω ↦ corrWilksStat (fun k ↦ XY k ω)) P =
      variance (fun ω ↦ wilksStat (fun k ↦ XY k ω)) P := by
  simp_rw [corrWilksStat_eq_sub]
  exact variance_sub_const hXY.aestronglyMeasurable _

/-- Limiting theoretical mean (`= 1`) and variance (`= 2`) of `chiSquaredMeasure 1` and of its
shifted law `fun x ↦ x - 1` (`\label{tab:wilks_summary}`, `df = 1`). -/
theorem chiSquaredMeasure_one_moments :
    ∫ x : ℝ, x ∂chiSquaredMeasure 1 = 1 ∧
    variance id (chiSquaredMeasure 1) = 2 ∧
    ∫ x : ℝ, (x - 1) ∂chiSquaredMeasure 1 = 0 ∧
    variance (fun x : ℝ ↦ x - 1) (chiSquaredMeasure 1) = 2 := by
  have h1 : (((Fintype.card (Fin 2) - 1) * (Fintype.card (Fin 2) - 1) : ℕ) : ℝ) = 1 := by
    norm_num
  have hm := integral_id_chiSquaredMeasure_df (Fin 2) (Fin 2)
  have hv := variance_id_chiSquaredMeasure_df (Fin 2) (Fin 2)
  have hms := integral_sub_df_chiSquaredMeasure (Fin 2) (Fin 2)
  have hvs := variance_sub_df_chiSquaredMeasure (Fin 2) (Fin 2)
  rw [h1] at hm hv hms hvs
  refine ⟨hm, ?_, hms, ?_⟩
  · simpa only [mul_one] using hv
  · simpa only [mul_one] using hvs

/-- Infinite i.i.d. product probability measure on `ℕ → Fin 2 × Fin 2` for the `2 × 2` uniform
contingency table. -/
@[expose] def uniformTwoByTwoMeasure : Measure (ℕ → Fin 2 × Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦ (uniformJointPMF (Fin 2) (Fin 2)).toMeasure

/-- Definitional unfolding of `uniformTwoByTwoMeasure`. -/
lemma uniformTwoByTwoMeasure_def :
    uniformTwoByTwoMeasure =
      Measure.infinitePi fun _ : ℕ ↦ (uniformJointPMF (Fin 2) (Fin 2)).toMeasure := rfl

/-- `uniformTwoByTwoMeasure` is a probability measure. -/
theorem isProbabilityMeasure_uniformTwoByTwoMeasure :
    IsProbabilityMeasure uniformTwoByTwoMeasure :=
  (infinitePi_pmf_eval_spec (uniformJointPMF (Fin 2) (Fin 2))).1

scoped instance instIsProbabilityMeasureUniformTwoByTwoMeasure :
    IsProbabilityMeasure uniformTwoByTwoMeasure :=
  isProbabilityMeasure_uniformTwoByTwoMeasure

/-- Coordinate projections under `uniformTwoByTwoMeasure` are mutually independent. -/
theorem iIndepFun_uniformTwoByTwoMeasure :
    iIndepFun (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ ω k) uniformTwoByTwoMeasure :=
  (infinitePi_pmf_eval_spec (uniformJointPMF (Fin 2) (Fin 2))).2.1

/-- Every coordinate projection under `uniformTwoByTwoMeasure` has law
`(uniformJointPMF (Fin 2) (Fin 2)).toMeasure`. -/
theorem hasLaw_uniformTwoByTwoMeasure (k : ℕ) :
    HasLaw (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω k)
      (uniformJointPMF (Fin 2) (Fin 2)).toMeasure uniformTwoByTwoMeasure :=
  (infinitePi_pmf_eval_spec (uniformJointPMF (Fin 2) (Fin 2))).2.2 k

/-- Active `2 × 2` uniform Wilks weak-convergence witness on `uniformTwoByTwoMeasure`:
`wilksStat →_d χ²₁` and `corrWilksStat →_d χ²₁ - 1`. -/
theorem uniformTwoByTwoMeasure_wilks_tendstoInDistribution :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Fin 2 × Fin 2) ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        wilksStat (fun k : Fin n ↦ ω k.val))
      atTop (id : ℝ → ℝ) (fun _ ↦ uniformTwoByTwoMeasure) (chiSquaredMeasure 1) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Fin 2 × Fin 2) ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        corrWilksStat (fun k : Fin n ↦ ω k.val))
      atTop (fun x : ℝ ↦ x - 1) (fun _ ↦ uniformTwoByTwoMeasure) (chiSquaredMeasure 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have h1 : (((Fintype.card (Fin 2) - 1) * (Fintype.card (Fin 2) - 1) : ℕ) : ℝ) = 1 := by
    norm_num
  have hW : HasLaw (id : ℝ → ℝ)
      (chiSquaredMeasure (((Fintype.card (Fin 2) - 1) * (Fintype.card (Fin 2) - 1) : ℕ) : ℝ))
      (chiSquaredMeasure 1) := by
    rw [h1]
    exact HasLaw.id
  have hw := tendstoInDistribution_wilksStat_chiSquared
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure hW
  have hc := tendstoInDistribution_corrWilksStat_sub_chiSquared
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure hW
  rw [h1] at hc
  exact ⟨hw, hc⟩

/-- Active `2 × 2` uniform Wilks expectation convergence (`E[Λ_n] → 1` and `E[Λ_n^{(corr)}] → 0`),
finite-sample bias bounds for mutual information, and exact variance equality
(`§5.5`). -/
theorem uniformTwoByTwoMeasure_wilks_moments_and_bias :
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, wilksStat (fun k : Fin n ↦ ω k.val) ∂uniformTwoByTwoMeasure) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrWilksStat (fun k : Fin n ↦ ω k.val) ∂uniformTwoByTwoMeasure) atTop (𝓝 0) ∧
    (∀ (n : ℕ) [NeZero n],
      variance (fun ω : ℕ → Fin 2 × Fin 2 ↦ corrWilksStat (fun k : Fin n ↦ ω k.val))
        uniformTwoByTwoMeasure =
      variance (fun ω : ℕ → Fin 2 × Fin 2 ↦ wilksStat (fun k : Fin n ↦ ω k.val))
        uniformTwoByTwoMeasure) ∧
    (∀ᶠ n : ℕ in atTop, ∃ (_ : NeZero n),
      |∫ ω, corrMutualInfo (fun k : Fin n ↦ ω k.val) ∂uniformTwoByTwoMeasure| <
        ∫ ω, plugInMutualInfo (fun k : Fin n ↦ ω k.val) ∂uniformTwoByTwoMeasure) := by
  have h1 : (((Fintype.card (Fin 2) - 1) * (Fintype.card (Fin 2) - 1) : ℕ) : ℝ) = 1 := by
    norm_num
  have hw := tendsto_integral_wilksStat (uniformJointPMF (Fin 2) (Fin 2))
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure
  rw [h1] at hw
  have hc := tendsto_integral_corrWilksStat (uniformJointPMF (Fin 2) (Fin 2))
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure
  have hvar : ∀ (n : ℕ) [NeZero n],
      variance (fun ω : ℕ → Fin 2 × Fin 2 ↦ corrWilksStat (fun k : Fin n ↦ ω k.val))
        uniformTwoByTwoMeasure =
      variance (fun ω : ℕ → Fin 2 × Fin 2 ↦ wilksStat (fun k : Fin n ↦ ω k.val))
        uniformTwoByTwoMeasure := fun n _ ↦ by
    refine variance_corrWilksStat_eq_wilksStat uniformTwoByTwoMeasure ?_
    exact (Measurable.of_discrete (f := fun xy : Fin n → Fin 2 × Fin 2 ↦
      wilksStat xy)).comp_aemeasurable (aemeasurable_pi_iff.mpr fun k ↦
        (hasLaw_uniformTwoByTwoMeasure k.val).aemeasurable)
  have hmi := eventually_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo
    (by decide : 2 ≤ Fintype.card (Fin 2)) (by decide : 2 ≤ Fintype.card (Fin 2))
    (uniformJointPMF (Fin 2) (Fin 2)) (uniformJointPMF_pos (Fin 2) (Fin 2))
    (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure
  exact ⟨hw, hc, hvar, hmi⟩

/-- Asymptotic level-`α` calibration (`α ∈ (0, 1)`) for both `wilksStat` and shifted
`corrWilksStat` under the `2 × 2` uniform independence model `uniformTwoByTwoMeasure`. -/
theorem uniformTwoByTwoMeasure_wilks_calibration {α_sig : ℝ} (hα : α_sig ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ uniformTwoByTwoMeasure.real {ω |
      (chiSquaredMeasure 1).quantile (1 - α_sig) <
        if hn : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn⟩
          wilksStat (fun k : Fin n ↦ ω k.val)}) atTop (𝓝 α_sig) ∧
    Tendsto (fun n : ℕ ↦ uniformTwoByTwoMeasure.real {ω |
      (chiSquaredMeasure 1).quantile (1 - α_sig) - 1 <
        if hn : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn⟩
          corrWilksStat (fun k : Fin n ↦ ω k.val)}) atTop (𝓝 α_sig) ∧
    Tendsto (fun n : ℕ ↦ uniformTwoByTwoMeasure.real {ω |
      (if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        wilksStat (fun k : Fin n ↦ ω k.val)) ≤
      (chiSquaredMeasure 1).quantile (1 - α_sig)}) atTop (𝓝 (1 - α_sig)) ∧
    Tendsto (fun n : ℕ ↦ uniformTwoByTwoMeasure.real {ω |
      (if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        corrWilksStat (fun k : Fin n ↦ ω k.val)) ≤
      (chiSquaredMeasure 1).quantile (1 - α_sig) - 1}) atTop (𝓝 (1 - α_sig)) := by
  have h1 : (((Fintype.card (Fin 2) - 1) * (Fintype.card (Fin 2) - 1) : ℕ) : ℝ) = 1 := by
    norm_num
  have hr1 := tendsto_measureReal_gt_wilksStat
    (by decide : 2 ≤ Fintype.card (Fin 2)) (by decide : 2 ≤ Fintype.card (Fin 2))
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure hα.1 hα.2
  have hr2 := tendsto_measureReal_gt_corrWilksStat
    (by decide : 2 ≤ Fintype.card (Fin 2)) (by decide : 2 ≤ Fintype.card (Fin 2))
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure hα.1 hα.2
  have ha1 := tendsto_measureReal_le_wilksStat
    (by decide : 2 ≤ Fintype.card (Fin 2)) (by decide : 2 ≤ Fintype.card (Fin 2))
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure hα.1 hα.2
  have ha2 := tendsto_measureReal_le_corrWilksStat
    (by decide : 2 ≤ Fintype.card (Fin 2)) (by decide : 2 ≤ Fintype.card (Fin 2))
    (uniformJointPMF_pos (Fin 2) (Fin 2)) (uniformJointPMF_eq_prod (Fin 2) (Fin 2))
    iIndepFun_uniformTwoByTwoMeasure hasLaw_uniformTwoByTwoMeasure hα.1 hα.2
  rw [h1] at hr1 hr2 ha1 ha2
  exact ⟨hr1, hr2, ha1, ha2⟩

end TwoByTwoWilksWitness

end IndependenceAndUniformWilks

end Papers.arxiv_2610_02558
