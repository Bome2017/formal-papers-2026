module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2608_29152.BinaryModel

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Matching Minimax and High-Probability Deviation Lower Bounds

Two-point minimax lower bounds in expectation and tail probability for Sinkhorn potential
estimation in the quotient supremum metric over the bounded weak-interaction regime, formalized
from Section 6.3 (`sec:minimax-lower-bound`) and Appendix A of Denis Belomestny, *Uniform
Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence
on the Regularization Parameter* (`arXiv:2608.29152v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29152».BinarySampleSpace`, `Papers.«arxiv-2608.29152».binarySampleLaw`,
  `Papers.«arxiv-2608.29152».MeasurableBinaryEstimator`, `Papers.«arxiv-2608.29152».binaryRisk`:
  two-sample observation space `X^n × Y^n`, product law `μ^⊗n ⊗ ν_t^⊗n`, Borel-measurable
  estimator class, and worst-case expected quotient risk `R_{n,ε}(f̂)`.
- `Papers.«arxiv-2608.29152».klDiv_binaryTiltedMeasure_neg_le`,
  `Papers.«arxiv-2608.29152».klDiv_binarySampleLaw_neg_le`:
  KL divergence bounds `KL(ν_t ‖ ν_{-t}) ≤ 4 t^2` and `KL(P_t^(n) ‖ P_{-t}^(n)) ≤ 4 n t^2`.
- `Papers.«arxiv-2608.29152».binaryMinimaxConst`,
  `Papers.«arxiv-2608.29152».binaryMinimaxSampleThreshold`,
  `Papers.«arxiv-2608.29152».matching_minimax_prob_lower_bound`,
  `Papers.«arxiv-2608.29152».matching_minimax_expected_lower_bound`,
  `Papers.«arxiv-2608.29152».matching_minimax_lower_bound`:
  minimax constant-probability and expected-risk `Ω(ε / √n)` lower bounds over all measurable
  estimators.
- `Papers.«arxiv-2608.29152».binaryDeviationConst`,
  `Papers.«arxiv-2608.29152».matching_deviation_lower_bound`,
  `Papers.«arxiv-2608.29152».polyInteractionClass_minimax_lower_bound`,
  `Papers.«arxiv-2608.29152».polyInteractionClass_deviation_lower_bound`:
  high-probability `Ω(ε n^{-1/2} (1 + √(log(1 / δ))))` minimax lower bound via the
  Bretagnolle–Huber inequality and transfer of both minimax and deviation lower bounds to any
  bounded-interaction class containing `M_ε^{bin}(κ)`.

## Source correspondence

- Section 6.1 (`sec:minimax-lower-bound`, equations for `P_t^(n)` and `R_{n,ε}`):
  `BinarySampleSpace`, `binarySampleLaw`, `MeasurableBinaryEstimator`, `binaryRisk`.
- Theorem 6.3 (`thm:matching-minimax-lower-bound`): `binaryMinimaxConst`,
  `binaryMinimaxSampleThreshold`, `matching_minimax_prob_lower_bound`,
  `matching_minimax_expected_lower_bound`, `matching_minimax_lower_bound`.
- Theorem 6.4 (`thm:matching-deviation-lower-bound`): `binaryDeviationConst`,
  `matching_deviation_lower_bound`.
- Remark 6.5 (`rem:lower-bound-consequence`): `polyInteractionClass_minimax_lower_bound`,
  `polyInteractionClass_deviation_lower_bound`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Two-Sample Binary Experiment and KL Divergence Bounds -/

section SampleExperiment

/-- Two-sample observation space `X^n × Y^n` for the binary Sinkhorn experiment. -/
abbrev BinarySampleSpace (n : ℕ) : Type :=
  (Fin n → BinaryEndpoint) × (Fin n → BinaryEndpoint)

/-- Product observation law `P_t^(n) := μ^⊗n ⊗ ν_t^⊗n` on `BinarySampleSpace n`. -/
def binarySampleLaw (n : ℕ) (t : ℝ) : Measure (BinarySampleSpace n) :=
  (Measure.pi fun _ : Fin n ↦ binaryUnifMeasure).prod
    (Measure.pi fun _ : Fin n ↦ binaryTiltedMeasure t)

/-- Definitional expansion of `binarySampleLaw`. -/
theorem binarySampleLaw_def (n : ℕ) (t : ℝ) :
    binarySampleLaw n t =
      (Measure.pi fun _ : Fin n ↦ binaryUnifMeasure).prod
        (Measure.pi fun _ : Fin n ↦ binaryTiltedMeasure t) := by
  rfl

/-- For `|t| ≤ 1`, `binarySampleLaw n t` is a probability measure. -/
theorem isProbabilityMeasure_binarySampleLaw (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    IsProbabilityMeasure (binarySampleLaw n t) := by
  have : IsProbabilityMeasure (binaryTiltedMeasure t) :=
    isProbabilityMeasure_binaryTiltedMeasure ht
  rw [binarySampleLaw_def]
  infer_instance

/-- Class of Borel-measurable estimators
`f̂ : BinarySampleSpace n → PotentialQuotient BinaryEndpoint`. -/
def MeasurableBinaryEstimator (n : ℕ) :
    Set (BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :=
  {fhat | @Measurable _ _ _ (borel (PotentialQuotient BinaryEndpoint)) fhat}

/-- Definitional expansion of `MeasurableBinaryEstimator`. -/
theorem measurableBinaryEstimator_def (n : ℕ) :
    MeasurableBinaryEstimator n =
      {fhat | @Measurable _ _ _ (borel (PotentialQuotient BinaryEndpoint)) fhat} := by
  rfl

/-- Every function on the finite discrete space `BinarySampleSpace n` is Borel-measurable into
`PotentialQuotient BinaryEndpoint`. -/
theorem mem_measurableBinaryEstimator (n : ℕ)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    fhat ∈ MeasurableBinaryEstimator n := by
  rw [measurableBinaryEstimator_def]
  intro s _
  exact (Set.to_countable (fhat ⁻¹' s)).measurableSet

/-- Nonemptiness of `MeasurableBinaryEstimator n`. -/
theorem nonempty_measurableBinaryEstimator (n : ℕ) :
    (MeasurableBinaryEstimator n).Nonempty :=
  ⟨0, mem_measurableBinaryEstimator n 0⟩

/-- Worst-case expected quotient risk `R_{n,ε}(f̂) := sup_{|t| ≤ 1/4} E_t d_∞([f̂], [f_{ε,t}])`. -/
def binaryRisk (n : ℕ) (ε κ : ℝ)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) : ℝ :=
  ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
    ∫ ω, dist (fhat ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1

/-- Definitional expansion of `binaryRisk`. -/
theorem binaryRisk_def (n : ℕ) (ε κ : ℝ)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    binaryRisk n ε κ fhat =
      ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
        ∫ ω, dist (fhat ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1 := by
  rfl

/-- Scoped nonemptiness instance for the tilt parameter interval `[-1 / 4, 1 / 4]`. -/
scoped instance instNonemptyBinaryTiltIcc : Nonempty (Set.Icc (-1 / 4 : ℝ) (1 / 4)) :=
  ⟨⟨0, by norm_num⟩⟩

private lemma abs_coe_le_quarter (t : Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    |t.1| ≤ 1 / 4 :=
  abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩

private lemma isProbabilityMeasure_binarySampleLaw_coe (n : ℕ)
    (t : Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    IsProbabilityMeasure (binarySampleLaw n t.1) :=
  isProbabilityMeasure_binarySampleLaw n ((abs_coe_le_quarter t).trans (by norm_num))

private lemma bddAbove_range_binaryTailProb (n : ℕ) (ε κ s : ℝ)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    BddAbove (Set.range fun t : Set.Icc (-1 / 4 : ℝ) (1 / 4) ↦
      (binarySampleLaw n t.1).real
        {ω | s ≤ dist (fhat ω) (binaryPotentialQuot ε κ t.1)}) :=
  ⟨1, by
    rintro _ ⟨t, rfl⟩
    have : IsProbabilityMeasure (binarySampleLaw n t.1) :=
      isProbabilityMeasure_binarySampleLaw_coe n t
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

private lemma bddBelow_range_binaryTailProb (n : ℕ) (ε κ s : ℝ) :
    BddBelow (Set.range fun fhat : MeasurableBinaryEstimator n ↦
      ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
        (binarySampleLaw n t.1).real
          {ω | s ≤ dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)}) :=
  ⟨0, by
    rintro _ ⟨fhat, rfl⟩
    exact le_ciSup_of_le (bddAbove_range_binaryTailProb n ε κ s fhat.1)
      ⟨0, by norm_num⟩ measureReal_nonneg⟩

/-- Boundedness above of the expected quotient risk over `t ∈ [-1 / 4, 1 / 4]` for any estimator
`fhat` on `BinarySampleSpace n`. -/
theorem bddAbove_range_binaryExpectedRisk (n : ℕ) (ε κ : ℝ)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    BddAbove (Set.range fun t : Set.Icc (-1 / 4 : ℝ) (1 / 4) ↦
      ∫ ω, dist (fhat ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1) := by
  let Mf : ℝ := ∑ ω : BinarySampleSpace n, ‖fhat ω‖
  let S : ℝ := |Real.sinh (2 * κ)|
  let Mp : ℝ := |ε| * Real.log (S + √(1 + S ^ 2))
  refine ⟨Mf + Mp, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht1 : |t.1| ≤ 1 := (abs_coe_le_quarter t).trans (by norm_num)
  have : IsProbabilityMeasure (binarySampleLaw n t.1) :=
    isProbabilityMeasure_binarySampleLaw n ht1
  have hnorm_fhat : ∀ ω : BinarySampleSpace n, ‖fhat ω‖ ≤ Mf := fun ω ↦
    Finset.single_le_sum (fun z _ ↦ norm_nonneg (fhat z)) (Finset.mem_univ ω)
  have hnorm_pot : ‖binaryPotentialQuot ε κ t.1‖ ≤ Mp := by
    have h0 : (0 : PotentialQuotient BinaryEndpoint) =
        Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) 0 := rfl
    rw [← dist_zero_right, h0, binaryPotentialQuot_def, dist_mkQ_binaryEndpoint_eq]
    simp only [binaryPotentialF_pos, binaryPotentialF_neg, ContinuousMap.zero_apply, sub_zero]
    have habs_phi : |binaryPhi κ t.1| ≤ Real.log (S + √(1 + S ^ 2)) := by
      have hu_le : |Real.sinh (2 * κ) * t.1| ≤ S := by
        rw [abs_mul]
        calc |Real.sinh (2 * κ)| * |t.1|
            ≤ S * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
          _ = S := mul_one S
      rcases le_total 0 (Real.sinh (2 * κ) * t.1) with hnn | hnp
      · have hge1 : 1 ≤ Real.sinh (2 * κ) * t.1 + √(1 + (Real.sinh (2 * κ) * t.1) ^ 2) := by
          have : 1 ≤ √(1 + (Real.sinh (2 * κ) * t.1) ^ 2) := by
            calc (1 : ℝ) = √1 := Real.sqrt_one.symm
              _ ≤ √(1 + (Real.sinh (2 * κ) * t.1) ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sinh (2 * κ) * t.1)])
          linarith
        rw [binaryPhi_def, abs_neg, abs_of_nonneg (Real.log_nonneg hge1)]
        refine Real.log_le_log (by linarith) ?_
        have h1 : Real.sinh (2 * κ) * t.1 ≤ S := (le_abs_self _).trans hu_le
        have h2 : √(1 + (Real.sinh (2 * κ) * t.1) ^ 2) ≤ √(1 + S ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hsq : (Real.sinh (2 * κ) * t.1) ^ 2 ≤ S ^ 2 := by
            nlinarith [abs_nonneg (Real.sinh (2 * κ) * t.1), hu_le,
              sq_abs (Real.sinh (2 * κ) * t.1)]
          linarith
        linarith
      · have hge1 : 1 ≤ Real.sinh (2 * κ) * (-t.1) + √(1 + (Real.sinh (2 * κ) * (-t.1)) ^ 2) := by
          have hnn' : 0 ≤ Real.sinh (2 * κ) * (-t.1) := by linarith
          have : 1 ≤ √(1 + (Real.sinh (2 * κ) * (-t.1)) ^ 2) := by
            calc (1 : ℝ) = √1 := Real.sqrt_one.symm
              _ ≤ √(1 + (Real.sinh (2 * κ) * (-t.1)) ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sinh (2 * κ) * (-t.1))])
          linarith
        rw [← abs_neg (binaryPhi κ t.1), ← binaryPhi_neg, binaryPhi_def, abs_neg,
          abs_of_nonneg (Real.log_nonneg hge1)]
        refine Real.log_le_log (by linarith) ?_
        have h1 : Real.sinh (2 * κ) * (-t.1) ≤ S := by
          have : Real.sinh (2 * κ) * (-t.1) = -(Real.sinh (2 * κ) * t.1) := by ring
          rw [this, ← abs_of_nonpos hnp]
          exact hu_le
        have h2 : √(1 + (Real.sinh (2 * κ) * (-t.1)) ^ 2) ≤ √(1 + S ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hsq : (Real.sinh (2 * κ) * (-t.1)) ^ 2 ≤ S ^ 2 := by
            have : (Real.sinh (2 * κ) * (-t.1)) ^ 2 = |Real.sinh (2 * κ) * t.1| ^ 2 := by
              rw [sq_abs]; ring
            rw [this]
            nlinarith [abs_nonneg (Real.sinh (2 * κ) * t.1), hu_le]
          linarith
        linarith
    rw [abs_mul]
    have hnn_prod : 0 ≤ |ε| * |binaryPhi κ t.1| := mul_nonneg (abs_nonneg ε) (abs_nonneg _)
    have hprod : |ε| * |binaryPhi κ t.1| ≤ Mp :=
      mul_le_mul_of_nonneg_left habs_phi (abs_nonneg ε)
    linarith
  have hpt : ∀ ω : BinarySampleSpace n,
      dist (fhat ω) (binaryPotentialQuot ε κ t.1) ≤ Mf + Mp := fun ω ↦ by
    calc dist (fhat ω) (binaryPotentialQuot ε κ t.1)
        = ‖fhat ω - binaryPotentialQuot ε κ t.1‖ := dist_eq_norm _ _
      _ ≤ ‖fhat ω‖ + ‖binaryPotentialQuot ε κ t.1‖ := norm_sub_le _ _
      _ ≤ Mf + Mp := add_le_add (hnorm_fhat ω) hnorm_pot
  calc ∫ ω, dist (fhat ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1
      ≤ ∫ _, (Mf + Mp) ∂binarySampleLaw n t.1 :=
        integral_mono (Integrable.of_finite) (integrable_const _) hpt
    _ = Mf + Mp := by simp

/-- KL divergence bound `KL(ν_t ‖ ν_{-t}) ≤ 4 t^2` for `|t| ≤ 1 / 2`. -/
theorem klDiv_binaryTiltedMeasure_neg_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    klDiv (binaryTiltedMeasure t) (binaryTiltedMeasure (-t)) ≤ ENNReal.ofReal (4 * t ^ 2) := by
  have ht1 : |t| ≤ 1 := ht.trans (by norm_num)
  have hnt1 : |-t| ≤ 1 := (abs_neg t).trans_le ht1
  have : IsProbabilityMeasure (binaryTiltedMeasure t) :=
    isProbabilityMeasure_binaryTiltedMeasure ht1
  have : IsProbabilityMeasure (binaryTiltedMeasure (-t)) :=
    isProbabilityMeasure_binaryTiltedMeasure hnt1
  have ht_bd := abs_le.mp ht
  have hν_ne : ∀ y : BinaryEndpoint, binaryTiltedMeasure (-t) {y} ≠ 0 := by
    intro y hzero
    have hreal : (binaryTiltedMeasure (-t)).real {y} = 0 := by simp [Measure.real, hzero]
    rw [binaryTiltedMeasure_real_singleton hnt1] at hreal
    rcases binaryEndpoint_eq_neg_or_pos y with rfl | rfl
    · rw [binaryTiltedWeight_neg] at hreal; linarith
    · rw [binaryTiltedWeight_pos] at hreal; linarith
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne, sum_binaryEndpoint,
    probReal_univ, probReal_univ,
    binaryTiltedMeasure_real_singleton ht1 binaryPos,
    binaryTiltedMeasure_real_singleton ht1 binaryNeg,
    binaryTiltedMeasure_real_singleton hnt1 binaryPos,
    binaryTiltedMeasure_real_singleton hnt1 binaryNeg,
    binaryTiltedWeight_pos, binaryTiltedWeight_neg,
    binaryTiltedWeight_pos, binaryTiltedWeight_neg]
  have h1t_pos : 0 < 1 + t := by linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  have hdiv1 : ((1 + t) / 2) / ((1 + -t) / 2) = (1 + t) / (1 - t) := by
    have hne : (1 + -t) / 2 ≠ 0 := by linarith
    rw [show (1 + -t) / 2 = (1 - t) / 2 by ring] at hne ⊢
    field_simp [h1mt_pos.ne']
  have hdiv2 : ((1 - t) / 2) / ((1 - -t) / 2) = ((1 + t) / (1 - t))⁻¹ := by
    rw [inv_div, show (1 - -t) / 2 = (1 + t) / 2 by ring]
    field_simp [h1t_pos.ne']
  rw [hdiv1, hdiv2, Real.log_inv]
  have hsum_eq : (1 + t) / 2 * Real.log ((1 + t) / (1 - t)) +
      (1 - t) / 2 * -Real.log ((1 + t) / (1 - t)) + 1 - 1 =
      t * Real.log ((1 + t) / (1 - t)) := by
    ring
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt 0 t with ht0 | ht0
  · have hlog_le : Real.log ((1 + t) / (1 - t)) ≤ 4 * t := by
      have hl1 := Real.log_le_sub_one_of_pos (div_pos h1t_pos h1mt_pos)
      have hsub : (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) := by field_simp; ring
      have hden : 2 * t / (1 - t) ≤ 4 * t := by
        rw [div_le_iff₀ h1mt_pos]
        nlinarith
      linarith
    nlinarith
  · have hnt_pos : 0 < -t := by linarith
    have hinv_eq : (1 + t) / (1 - t) = ((1 - t) / (1 + t))⁻¹ := (inv_div _ _).symm
    rw [hinv_eq, Real.log_inv]
    have hprod_eq : t * -Real.log ((1 - t) / (1 + t)) =
        (-t) * Real.log ((1 - t) / (1 + t)) := by ring
    rw [hprod_eq]
    have hlog_le : Real.log ((1 - t) / (1 + t)) ≤ 4 * (-t) := by
      have hl1 := Real.log_le_sub_one_of_pos (div_pos h1mt_pos h1t_pos)
      have hsub : (1 - t) / (1 + t) - 1 = 2 * (-t) / (1 + t) := by field_simp; ring
      have hden : 2 * (-t) / (1 + t) ≤ 4 * (-t) := by
        rw [div_le_iff₀ h1t_pos]
        nlinarith
      linarith
    nlinarith

/-- Tensorized KL divergence bound `KL(P_t^(n) ‖ P_{-t}^(n)) ≤ 4 n t^2` for `|t| ≤ 1 / 2`. -/
theorem klDiv_binarySampleLaw_neg_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    klDiv (binarySampleLaw n t) (binarySampleLaw n (-t)) ≤
      ENNReal.ofReal (4 * (n : ℝ) * t ^ 2) := by
  have ht1 : |t| ≤ 1 := ht.trans (by norm_num)
  have hnt1 : |-t| ≤ 1 := (abs_neg t).trans_le ht1
  have : IsProbabilityMeasure (binaryTiltedMeasure t) :=
    isProbabilityMeasure_binaryTiltedMeasure ht1
  have : IsProbabilityMeasure (binaryTiltedMeasure (-t)) :=
    isProbabilityMeasure_binaryTiltedMeasure hnt1
  rw [binarySampleLaw_def, binarySampleLaw_def,
    MeasureTheory.Measure.klDiv_prod_right, measure_univ, one_mul,
    InformationTheory.klDiv_pi_const, Fintype.card_fin]
  calc (n : ℝ≥0∞) * klDiv (binaryTiltedMeasure t) (binaryTiltedMeasure (-t))
      ≤ (n : ℝ≥0∞) * ENNReal.ofReal (4 * t ^ 2) := by
        gcongr
        exact klDiv_binaryTiltedMeasure_neg_le ht
    _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (4 * t ^ 2) := by
        rw [ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (4 * (n : ℝ) * t ^ 2) := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        ring_nf

end SampleExperiment

/-! ### 2. Matching Minimax Lower Bounds in Probability and Expectation -/

section MinimaxBounds

/-- Minimax rate constant `c_κ := 3 * binarySepSlope κ / 128` for the binary bounded-interaction
submodel. -/
def binaryMinimaxConst (κ : ℝ) : ℝ :=
  3 * binarySepSlope κ / 128

/-- Definitional expansion of `binaryMinimaxConst`. -/
theorem binaryMinimaxConst_def (κ : ℝ) :
    binaryMinimaxConst κ = 3 * binarySepSlope κ / 128 := by
  rfl

/-- Strict positivity `0 < binaryMinimaxConst κ` when `0 < κ`. -/
theorem binaryMinimaxConst_pos {κ : ℝ} (hκ : 0 < κ) : 0 < binaryMinimaxConst κ := by
  rw [binaryMinimaxConst_def]
  have hm := binarySepSlope_pos hκ
  positivity

/-- Sample-size threshold `n_κ := max 1 ⌈(8 * binaryTBar κ)⁻¹ ^ 2⌉₊` above which
`t_n = (8 * √n)⁻¹ ≤ binaryTBar κ`. -/
def binaryMinimaxSampleThreshold (κ : ℝ) : ℕ :=
  max 1 ⌈(8 * binaryTBar κ)⁻¹ ^ 2⌉₊

/-- Definitional expansion of `binaryMinimaxSampleThreshold`. -/
theorem binaryMinimaxSampleThreshold_def (κ : ℝ) :
    binaryMinimaxSampleThreshold κ = max 1 ⌈(8 * binaryTBar κ)⁻¹ ^ 2⌉₊ := by
  rfl

private lemma exists_tilt_minimax_step_prob_ge {κ ε : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hε : 0 < ε) (hn : binaryMinimaxSampleThreshold κ ≤ n)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    ∃ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
      (3 / 8 : ℝ) ≤
        (binarySampleLaw n t.1).real
          {ω | (binarySepSlope κ / 16) * (ε / √(n : ℝ)) ≤
            dist (fhat ω) (binaryPotentialQuot ε κ t.1)} := by
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1))
  obtain ⟨htbar_pos, htbar_le⟩ := binaryTBar_mem_Ioc hκ
  set tn : ℝ := (8 * √(n : ℝ))⁻¹
  have htn_pos : 0 < tn := by dsimp [tn]; positivity
  have htn_tbar : tn ≤ binaryTBar κ := by
    have hceil : ⌈(8 * binaryTBar κ)⁻¹ ^ 2⌉₊ ≤ n := (le_max_right _ _).trans hn
    have hle_n : (8 * binaryTBar κ)⁻¹ ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hinv_le : (8 * binaryTBar κ)⁻¹ ≤ √(n : ℝ) := by
      have h := Real.sqrt_le_sqrt hle_n
      rwa [Real.sqrt_sq (by positivity)] at h
    have htbar_inv_le : (binaryTBar κ)⁻¹ ≤ 8 * √(n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 8)
      have hcancel : 8 * (8 * binaryTBar κ)⁻¹ = (binaryTBar κ)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
      rwa [hcancel] at hmul
    dsimp [tn]
    exact (inv_le_comm₀ htbar_pos (by positivity)).mp htbar_inv_le
  have htn_q : tn ≤ 1 / 4 := htn_tbar.trans htbar_le
  have hθ₀_mem : -tn ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  have hθ₁_mem : tn ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, htn_q⟩
  set s : ℝ := (binarySepSlope κ / 16) * (ε / √(n : ℝ))
  have hsep : 2 * s ≤ dist (binaryPotentialQuot ε κ (-tn)) (binaryPotentialQuot ε κ tn) := by
    rw [dist_comm]
    have habs_tn : |tn| ≤ binaryTBar κ := by rw [abs_of_pos htn_pos]; exact htn_tbar
    have hge := dist_binaryPotentialQuot_neg_ge hκ hε habs_tn
    rw [abs_of_pos htn_pos] at hge
    have hs_eq : 2 * s = binarySepSlope κ * ε * tn := by
      dsimp [s, tn]
      field_simp
      ring
    rwa [hs_eq]
  have hkl : klDiv (binarySampleLaw n tn) (binarySampleLaw n (-tn)) ≤
      ENNReal.ofReal (1 / 16) := by
    have hht : |tn| ≤ 1 / 2 := by rw [abs_of_pos htn_pos]; linarith
    refine (klDiv_binarySampleLaw_neg_le n hht).trans ?_
    have heq : 4 * (n : ℝ) * tn ^ 2 = 1 / 16 := by
      dsimp [tn]
      rw [inv_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp
      ring
    rw [heq]
  have : IsProbabilityMeasure (binarySampleLaw n (-tn)) :=
    isProbabilityMeasure_binarySampleLaw n (by rw [abs_neg, abs_of_pos htn_pos]; linarith)
  have : IsProbabilityMeasure (binarySampleLaw n tn) :=
    isProbabilityMeasure_binarySampleLaw n (by rw [abs_of_pos htn_pos]; linarith)
  have hfin : klDiv (binarySampleLaw n tn) (binarySampleLaw n (-tn)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have htoReal : (klDiv (binarySampleLaw n tn) (binarySampleLaw n (-tn))).toReal ≤ 1 / 16 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hkl
  have hpinsker := ProbabilityTheory.two_hypotheses_pinsker_lower_bound
    (binarySampleLaw n (-tn)) (binarySampleLaw n tn)
    hsep hfin fhat (Set.to_countable _).measurableSet
  have hnum : (3 / 8 : ℝ) ≤
      (1 - √((klDiv (binarySampleLaw n tn) (binarySampleLaw n (-tn))).toReal / 2)) / 2 := by
    have hsq : √((klDiv (binarySampleLaw n tn) (binarySampleLaw n (-tn))).toReal / 2) ≤ 1 / 4 := by
      calc √((klDiv (binarySampleLaw n tn) (binarySampleLaw n (-tn))).toReal / 2)
          ≤ √((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    linarith
  rcases le_max_iff.mp (hnum.trans hpinsker) with hleft | hright
  · exact ⟨⟨-tn, hθ₀_mem⟩, hleft⟩
  · exact ⟨⟨tn, hθ₁_mem⟩, hright⟩

private lemma binaryMinimax_step_prob_ge {κ ε : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hε : 0 < ε) (hn : binaryMinimaxSampleThreshold κ ≤ n) :
    (3 / 8 : ℝ) ≤
      ⨅ fhat : MeasurableBinaryEstimator n,
        ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
          (binarySampleLaw n t.1).real
            {ω | (binarySepSlope κ / 16) * (ε / √(n : ℝ)) ≤
              dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)} := by
  have : Nonempty (MeasurableBinaryEstimator n) :=
    (nonempty_measurableBinaryEstimator n).to_subtype
  refine le_ciInf fun fhat ↦ ?_
  obtain ⟨t, ht⟩ := exists_tilt_minimax_step_prob_ge hκ hε hn fhat.1
  exact ht.trans (le_ciSup (bddAbove_range_binaryTailProb n ε κ _ fhat.1) t)

/-- Minimax constant-probability `Ω(ε / √n)` lower bound over all measurable estimators on the
binary bounded-interaction submodel. -/
theorem matching_minimax_prob_lower_bound {κ ε : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hε : 0 < ε) (hn : binaryMinimaxSampleThreshold κ ≤ n) :
    (3 / 8 : ℝ) ≤
      ⨅ fhat : MeasurableBinaryEstimator n,
        ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
          (binarySampleLaw n t.1).real
            {ω | binaryMinimaxConst κ * (ε / √(n : ℝ)) ≤
              dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)} := by
  refine (binaryMinimax_step_prob_ge hκ hε hn).trans ?_
  have : Nonempty (MeasurableBinaryEstimator n) :=
    (nonempty_measurableBinaryEstimator n).to_subtype
  refine le_ciInf fun fhat ↦
    (ciInf_le (bddBelow_range_binaryTailProb n ε κ
      ((binarySepSlope κ / 16) * (ε / √(n : ℝ)))) fhat).trans ?_
  refine ciSup_le fun t ↦
    le_ciSup_of_le (bddAbove_range_binaryTailProb n ε κ
      (binaryMinimaxConst κ * (ε / √(n : ℝ))) fhat.1) t ?_
  have : IsProbabilityMeasure (binarySampleLaw n t.1) :=
    isProbabilityMeasure_binarySampleLaw_coe n t
  refine measureReal_mono fun ω hω ↦ ?_
  have hm_pos : 0 < binarySepSlope κ := binarySepSlope_pos hκ
  have hle_c : binaryMinimaxConst κ ≤ binarySepSlope κ / 16 := by
    rw [binaryMinimaxConst_def]
    linarith
  exact (mul_le_mul_of_nonneg_right hle_c (by positivity)).trans hω

/-- Minimax expected-risk `Ω(ε / √n)` lower bound over all measurable estimators on the binary
bounded-interaction submodel. -/
theorem matching_minimax_expected_lower_bound {κ ε : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hε : 0 < ε) (hn : binaryMinimaxSampleThreshold κ ≤ n) :
    binaryMinimaxConst κ * (ε / √(n : ℝ)) ≤
      ⨅ fhat : MeasurableBinaryEstimator n, binaryRisk n ε κ fhat.1 := by
  have : Nonempty (MeasurableBinaryEstimator n) :=
    (nonempty_measurableBinaryEstimator n).to_subtype
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1))
  have hm_pos : 0 < binarySepSlope κ := binarySepSlope_pos hκ
  set s : ℝ := (binarySepSlope κ / 16) * (ε / √(n : ℝ))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  refine le_ciInf fun fhat ↦ ?_
  obtain ⟨t, ht⟩ := exists_tilt_minimax_step_prob_ge hκ hε hn fhat.1
  have : IsProbabilityMeasure (binarySampleLaw n t.1) :=
    isProbabilityMeasure_binarySampleLaw_coe n t
  have hmarkov : s * (binarySampleLaw n t.1).real
      {ω | s ≤ dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)} ≤
      ∫ ω, dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1 :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ dist_nonneg)
      (Integrable.of_finite) s
  have hlhs : binaryMinimaxConst κ * (ε / √(n : ℝ)) = s * (3 / 8) := by
    rw [binaryMinimaxConst_def]; dsimp [s]; ring
  calc binaryMinimaxConst κ * (ε / √(n : ℝ))
      = s * (3 / 8) := hlhs
    _ ≤ s * (binarySampleLaw n t.1).real
          {ω | s ≤ dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)} :=
        mul_le_mul_of_nonneg_left ht hs_pos.le
    _ ≤ ∫ ω, dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1 := hmarkov
    _ ≤ binaryRisk n ε κ fhat.1 :=
        le_ciSup (bddAbove_range_binaryExpectedRisk n ε κ fhat.1) t

/-- Combined minimax expected-risk and constant-probability lower bounds on the binary
bounded-interaction submodel `M_ε^{bin}(binaryKappa A₀ L₀)` for `A₀, L₀ > 0` and
`n ≥ binaryMinimaxSampleThreshold (binaryKappa A₀ L₀)`. -/
theorem matching_minimax_lower_bound {A₀ L₀ ε : ℝ} {n : ℕ}
    (hA₀ : 0 < A₀) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hn : binaryMinimaxSampleThreshold (binaryKappa A₀ L₀) ≤ n) :
    let κ := binaryKappa A₀ L₀
    binaryMinimaxConst κ * (ε / √(n : ℝ)) ≤
        (⨅ fhat : MeasurableBinaryEstimator n, binaryRisk n ε κ fhat.1) ∧
      (3 / 8 : ℝ) ≤
        ⨅ fhat : MeasurableBinaryEstimator n,
          ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
            (binarySampleLaw n t.1).real
              {ω | binaryMinimaxConst κ * (ε / √(n : ℝ)) ≤
                dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)} := by
  have hκ : 0 < binaryKappa A₀ L₀ := binaryKappa_pos hA₀ hL₀
  exact ⟨matching_minimax_expected_lower_bound hκ hε hn,
    matching_minimax_prob_lower_bound hκ hε hn⟩

end MinimaxBounds

/-! ### 3. High-Probability Deviation Lower Bound and Class Consequences -/

section DeviationLowerBound

/-- High-probability deviation constant `c_κ^{dev} := binarySepSlope κ / 32`. -/
def binaryDeviationConst (κ : ℝ) : ℝ :=
  binarySepSlope κ / 32

/-- Definitional expansion of `binaryDeviationConst`. -/
theorem binaryDeviationConst_def (κ : ℝ) :
    binaryDeviationConst κ = binarySepSlope κ / 32 := by
  rfl

/-- Strict positivity `0 < binaryDeviationConst κ` for `0 < κ`. -/
theorem binaryDeviationConst_pos {κ : ℝ} (hκ : 0 < κ) : 0 < binaryDeviationConst κ := by
  rw [binaryDeviationConst_def]
  have hm := binarySepSlope_pos hκ
  positivity

private lemma delta_le_quarter_exp_neg_kl_bound {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    δ ≤ (1 / 4 : ℝ) * Real.exp (-((1 + Real.log (1 / δ)) / 32)) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 : (1 : ℝ) ≤ Real.log 4 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp1
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
      ring
    linarith
  have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 * (2 * 2) by norm_num,
      Real.log_mul two_ne_zero (by norm_num), Real.log_mul two_ne_zero two_ne_zero]
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
    ring
  have hlogδ_le : Real.log δ ≤ -3 * Real.log 2 :=
    (Real.log_le_log hδ hδ8).trans_eq hlog8
  have hlog_ineq : Real.log (4 * δ) ≤ -((1 + Real.log (1 / δ)) / 32) := by
    rw [Real.log_mul four_ne_zero hδ.ne', one_div, Real.log_inv, hlog4]
    linarith
  have h4δ_le : 4 * δ ≤ Real.exp (-((1 + Real.log (1 / δ)) / 32)) := by
    calc 4 * δ = Real.exp (Real.log (4 * δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (-((1 + Real.log (1 / δ)) / 32)) := Real.exp_le_exp.mpr hlog_ineq
  linarith

private lemma exists_tilt_deviation_prob_ge {κ ε δ : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hε : 0 < ε) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hn : (1 + √(Real.log (1 / δ))) ^ 2 / (256 * binaryTBar κ ^ 2) ≤ (n : ℝ))
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    ∃ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
      δ ≤
        (binarySampleLaw n t.1).real
          {ω | binaryDeviationConst κ * (ε / √(n : ℝ)) * (1 + √(Real.log (1 / δ))) ≤
            dist (fhat ω) (binaryPotentialQuot ε κ t.1)} := by
  obtain ⟨htbar_pos, htbar_le⟩ := binaryTBar_mem_Ioc hκ
  set sδ : ℝ := 1 + √(Real.log (1 / δ))
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (hδ8.trans (by norm_num)))
  have hsδ_pos : 0 < sδ := by dsimp [sδ]; positivity
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  set tnd : ℝ := sδ / (16 * √(n : ℝ))
  have htnd_pos : 0 < tnd := by dsimp [tnd]; positivity
  have htnd_tbar : tnd ≤ binaryTBar κ := by
    have hsq_le : tnd ^ 2 ≤ binaryTBar κ ^ 2 := by
      dsimp [tnd]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      have hmul := (div_le_iff₀ (by positivity : 0 < 256 * binaryTBar κ ^ 2)).mp hn
      rw [div_le_iff₀ (by positivity : 0 < (16 : ℝ) ^ 2 * (n : ℝ))]
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq htnd_pos.le, Real.sqrt_sq htbar_pos.le] at hle
  have htnd_q : tnd ≤ 1 / 4 := htnd_tbar.trans htbar_le
  have hθ₀_mem : -tnd ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  have hθ₁_mem : tnd ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, htnd_q⟩
  set s : ℝ := binaryDeviationConst κ * (ε / √(n : ℝ)) * sδ
  have hsep : 2 * s ≤ dist (binaryPotentialQuot ε κ (-tnd)) (binaryPotentialQuot ε κ tnd) := by
    rw [dist_comm]
    have habs : |tnd| ≤ binaryTBar κ := by rw [abs_of_pos htnd_pos]; exact htnd_tbar
    have hge := dist_binaryPotentialQuot_neg_ge hκ hε habs
    rw [abs_of_pos htnd_pos] at hge
    have hs_eq : 2 * s = binarySepSlope κ * ε * tnd := by
      dsimp [s, tnd]
      rw [binaryDeviationConst_def]
      field_simp
      ring
    rwa [hs_eq]
  set α : ℝ := (1 + Real.log (1 / δ)) / 32
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hkl : klDiv (binarySampleLaw n tnd) (binarySampleLaw n (-tnd)) ≤ ENNReal.ofReal α := by
    have hht : |tnd| ≤ 1 / 2 := by rw [abs_of_pos htnd_pos]; linarith
    refine (klDiv_binarySampleLaw_neg_le n hht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4nt : 4 * (n : ℝ) * tnd ^ 2 = sδ ^ 2 / 64 := by
      dsimp [tnd]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp
      ring
    have hsδ_sq : sδ ^ 2 ≤ 2 * (1 + Real.log (1 / δ)) := by
      dsimp [sδ]
      have hsq : √(Real.log (1 / δ)) ^ 2 = Real.log (1 / δ) := Real.sq_sqrt hlog_nn
      have h0 : 0 ≤ (√(Real.log (1 / δ)) - 1) ^ 2 := sq_nonneg _
      nlinarith
    rw [h4nt]
    dsimp [α]
    linarith
  have : IsProbabilityMeasure (binarySampleLaw n (-tnd)) :=
    isProbabilityMeasure_binarySampleLaw n (by rw [abs_neg, abs_of_pos htnd_pos]; linarith)
  have : IsProbabilityMeasure (binarySampleLaw n tnd) :=
    isProbabilityMeasure_binarySampleLaw n (by rw [abs_of_pos htnd_pos]; linarith)
  have hfin : klDiv (binarySampleLaw n tnd) (binarySampleLaw n (-tnd)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have htoReal : (klDiv (binarySampleLaw n tnd) (binarySampleLaw n (-tnd))).toReal ≤ α :=
    ENNReal.toReal_le_of_le_ofReal hα_nn hkl
  have hbh := ProbabilityTheory.two_hypotheses_bretagnolleHuber_lower_bound
    (binarySampleLaw n (-tnd)) (binarySampleLaw n tnd)
    hsep hfin fhat (Set.to_countable _).measurableSet
  have hδ_le : δ ≤
      (1 / 4 : ℝ) * Real.exp (-(klDiv (binarySampleLaw n tnd) (binarySampleLaw n (-tnd))).toReal) :=
    (delta_le_quarter_exp_neg_kl_bound hδ hδ8).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htoReal)) (by norm_num))
  rcases le_max_iff.mp (hδ_le.trans hbh) with hleft | hright
  · exact ⟨⟨-tnd, hθ₀_mem⟩, hleft⟩
  · exact ⟨⟨tnd, hθ₁_mem⟩, hright⟩

/-- High-probability minimax deviation lower bound: for `0 < κ`, `0 < ε`, `0 < δ ≤ 1 / 8`, and
`n ≥ (1 + √(log(1 / δ)))^2 / (256 * binaryTBar κ^2)`, every measurable estimator incurs quotient
error at least `binaryDeviationConst κ * (ε / √n) * (1 + √(log(1 / δ)))` with probability at least
`δ` at some `t ∈ [-1 / 4, 1 / 4]`. -/
theorem matching_deviation_lower_bound {κ ε δ : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hε : 0 < ε) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hn : (1 + √(Real.log (1 / δ))) ^ 2 / (256 * binaryTBar κ ^ 2) ≤ (n : ℝ)) :
    δ ≤
      ⨅ fhat : MeasurableBinaryEstimator n,
        ⨆ t : Set.Icc (-1 / 4 : ℝ) (1 / 4),
          (binarySampleLaw n t.1).real
            {ω | binaryDeviationConst κ * (ε / √(n : ℝ)) * (1 + √(Real.log (1 / δ))) ≤
              dist (fhat.1 ω) (binaryPotentialQuot ε κ t.1)} := by
  have : Nonempty (MeasurableBinaryEstimator n) :=
    (nonempty_measurableBinaryEstimator n).to_subtype
  refine le_ciInf fun fhat ↦ ?_
  obtain ⟨t, ht⟩ := exists_tilt_deviation_prob_ge hκ hε hδ hδ8 hn fhat.1
  exact ht.trans (le_ciSup (bddAbove_range_binaryTailProb n ε κ _ fhat.1) t)

/-- Expected-risk and constant-probability minimax consequence for any bounded-interaction model
subclass `M` (`γ_osc = q = 0`) on `BinaryEndpoint` containing `M_ε^{bin}(binaryKappa A₀ L₀)`:
every estimator `fhat` has a member `(μ, ν, c)` of `M` — itself verified in
`IsPolyInteractionModel` — on which the expected quotient error is at least
`binaryMinimaxConst (binaryKappa A₀ L₀) * (ε / √n)` and the error exceeds that rate with
probability at least `3 / 8`. -/
theorem polyInteractionClass_minimax_lower_bound
    {M : Measure BinaryEndpoint → Measure BinaryEndpoint →
      (BinaryEndpoint × BinaryEndpoint → ℝ) → Prop}
    {A₀ L₀ ε : ℝ} {n : ℕ}
    (hA₀ : 0 < A₀) (hL₀ : 0 < L₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : binaryMinimaxSampleThreshold (binaryKappa A₀ L₀) ≤ n)
    (hsub : ∀ μ ν c, IsBinaryBoundedModel μ ν c ε (binaryKappa A₀ L₀) → M μ ν c)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    ∃ (μ ν : Measure BinaryEndpoint) (c : BinaryEndpoint × BinaryEndpoint → ℝ)
      (f g : C(BinaryEndpoint, ℝ)),
      M μ ν c ∧
      IsPolyInteractionModel μ ν c ε A₀ L₀ 1 1 0 0 1 1 ∧
      IsSchrodingerPair c ε μ ν f g ∧
      binaryMinimaxConst (binaryKappa A₀ L₀) * (ε / √(n : ℝ)) ≤
        ∫ ω, dist (fhat ω) (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) f)
          ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) ∧
      (3 / 8 : ℝ) ≤
        ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
          {ω | binaryMinimaxConst (binaryKappa A₀ L₀) * (ε / √(n : ℝ)) ≤
            dist (fhat ω) (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) f)} := by
  set κ := binaryKappa A₀ L₀
  have hκ : 0 < κ := binaryKappa_pos hA₀ hL₀
  obtain ⟨t, ht⟩ := exists_tilt_minimax_step_prob_ge hκ hε hn fhat
  have ht_abs : |t.1| ≤ 1 / 4 := abs_coe_le_quarter t
  have ht_lt1 : |t.1| < 1 := lt_of_le_of_lt ht_abs (by norm_num)
  have hbin : IsBinaryBoundedModel binaryUnifMeasure (binaryTiltedMeasure t.1)
      (binaryCost ε κ) ε κ :=
    isBinaryBoundedModel_iff.mpr ⟨t.1, ht_abs, rfl, rfl, rfl⟩
  have : IsProbabilityMeasure (binarySampleLaw n t.1) :=
    isProbabilityMeasure_binarySampleLaw_coe n t
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1))
  have hm_pos : 0 < binarySepSlope κ := binarySepSlope_pos hκ
  set s : ℝ := (binarySepSlope κ / 16) * (ε / √(n : ℝ))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hexp : binaryMinimaxConst κ * (ε / √(n : ℝ)) ≤
      ∫ ω, dist (fhat ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1 := by
    have hmarkov : s * (binarySampleLaw n t.1).real
        {ω | s ≤ dist (fhat ω) (binaryPotentialQuot ε κ t.1)} ≤
        ∫ ω, dist (fhat ω) (binaryPotentialQuot ε κ t.1) ∂binarySampleLaw n t.1 :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ dist_nonneg)
        (Integrable.of_finite) s
    have hlhs : binaryMinimaxConst κ * (ε / √(n : ℝ)) = s * (3 / 8) := by
      rw [binaryMinimaxConst_def]; dsimp [s]; ring
    exact (hlhs.trans_le (mul_le_mul_of_nonneg_left ht hs_pos.le)).trans hmarkov
  have hprob : (3 / 8 : ℝ) ≤
      (binarySampleLaw n t.1).real
        {ω | binaryMinimaxConst κ * (ε / √(n : ℝ)) ≤
          dist (fhat ω) (binaryPotentialQuot ε κ t.1)} := by
    refine ht.trans (measureReal_mono fun ω hω ↦ ?_)
    have hle_c : binaryMinimaxConst κ ≤ binarySepSlope κ / 16 := by
      rw [binaryMinimaxConst_def]
      linarith
    exact (mul_le_mul_of_nonneg_right hle_c (by positivity)).trans hω
  refine ⟨binaryUnifMeasure, binaryTiltedMeasure t.1, binaryCost ε κ,
    binaryPotentialF ε κ t.1, binaryPotentialG ε κ t.1,
    hsub _ _ _ hbin,
    isPolyInteractionModel_binary hA₀ hL₀ hε hε1 ht_abs,
    isSchrodingerPair_binaryPotential hε κ ht_lt1, ?_, ?_⟩
  · rwa [← binarySampleLaw_def, ← binaryPotentialQuot_def]
  · rwa [← binarySampleLaw_def, ← binaryPotentialQuot_def]

/-- High-probability deviation consequence for any bounded-interaction model subclass `M`
(`γ_osc = q = 0`) on `BinaryEndpoint` containing `M_ε^{bin}(binaryKappa A₀ L₀)`: every estimator
`fhat` has a member `(μ, ν, c)` of `M` — itself verified in `IsPolyInteractionModel` — on which the
quotient estimation error exceeds
`binaryDeviationConst (binaryKappa A₀ L₀) * (ε / √n) * (1 + √(log(1 / δ)))` with probability at
least `δ`. -/
theorem polyInteractionClass_deviation_lower_bound
    {M : Measure BinaryEndpoint → Measure BinaryEndpoint →
      (BinaryEndpoint × BinaryEndpoint → ℝ) → Prop}
    {A₀ L₀ ε δ : ℝ} {n : ℕ}
    (hA₀ : 0 < A₀) (hL₀ : 0 < L₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hn : (1 + √(Real.log (1 / δ))) ^ 2 /
      (256 * binaryTBar (binaryKappa A₀ L₀) ^ 2) ≤ (n : ℝ))
    (hsub : ∀ μ ν c, IsBinaryBoundedModel μ ν c ε (binaryKappa A₀ L₀) → M μ ν c)
    (fhat : BinarySampleSpace n → PotentialQuotient BinaryEndpoint) :
    ∃ (μ ν : Measure BinaryEndpoint) (c : BinaryEndpoint × BinaryEndpoint → ℝ)
      (f g : C(BinaryEndpoint, ℝ)),
      M μ ν c ∧
      IsPolyInteractionModel μ ν c ε A₀ L₀ 1 1 0 0 1 1 ∧
      IsSchrodingerPair c ε μ ν f g ∧
      δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
        {ω | binaryDeviationConst (binaryKappa A₀ L₀) * (ε / √(n : ℝ)) *
            (1 + √(Real.log (1 / δ))) ≤
          dist (fhat ω) (Submodule.Quotient.mk (p := constSubmodule BinaryEndpoint) f)} := by
  set κ := binaryKappa A₀ L₀
  have hκ : 0 < κ := binaryKappa_pos hA₀ hL₀
  obtain ⟨t, ht⟩ := exists_tilt_deviation_prob_ge hκ hε hδ hδ8 hn fhat
  have ht_abs : |t.1| ≤ 1 / 4 := abs_coe_le_quarter t
  have ht_lt1 : |t.1| < 1 := lt_of_le_of_lt ht_abs (by norm_num)
  have hbin : IsBinaryBoundedModel binaryUnifMeasure (binaryTiltedMeasure t.1)
      (binaryCost ε κ) ε κ :=
    isBinaryBoundedModel_iff.mpr ⟨t.1, ht_abs, rfl, rfl, rfl⟩
  refine ⟨binaryUnifMeasure, binaryTiltedMeasure t.1, binaryCost ε κ,
    binaryPotentialF ε κ t.1, binaryPotentialG ε κ t.1,
    hsub _ _ _ hbin,
    isPolyInteractionModel_binary hA₀ hL₀ hε hε1 ht_abs,
    isSchrodingerPair_binaryPotential hε κ ht_lt1, ?_⟩
  rwa [← binarySampleLaw_def, ← binaryPotentialQuot_def]

end DeviationLowerBound

end Papers.arxiv_2608_29152
