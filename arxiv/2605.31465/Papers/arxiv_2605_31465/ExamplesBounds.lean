module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import Papers.arxiv_2605_31465.OptimalPolicy
public import Papers.arxiv_2605_31465.ExamplesModels
public import Papers.arxiv_2605_31465.LimitedRandomness

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Nonparametric Kiefer–Weiss Problem: Binary-Pinsker Budget Bound and `m*(1) = 1`

This module formalizes the finite-horizon KL data-processing + binary-Pinsker lower bound on
`stoppingCost P₀ P₁ 1 ψ` and proves `m*(1) = 1` in both Section 7 models (`manuscript.tex:568` and
`638`) from Fauss, Poor, and Zoubir (`arXiv:2605.31465v1`), under standard Lean axioms.

## Source correspondence

* Binary-Pinsker budget lower bound: `stoppingCost_one_ge_one_sub_sqrt`,
  `minimalStoppingCost_one_ge_one_sub_sqrt`.
* Section 7.2–7.3 (`m*(1) = 1`): `unlimitedRandGain_bernoulliThird_one_one`,
  `mStar_bernoulliThird_one`, `unlimitedRandGain_stdGaussian_one_one`, `mStar_stdGaussian_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Binary-Pinsker Budget Lower Bound and `m*(1) = 1` in Both Examples -/

section PinskerAndMStarOne

private lemma integrable_log_stepLR_coord {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] (hlog : Integrable (fun y ↦ Real.log (stepLR P₀ P₁ y)) P₀)
    (n : ℕ) :
    Integrable (fun x : ℕ → X ↦ -Real.log (stepLR P₀ P₁ (x n))) (iidSeqMeasure P₀) := by
  have hmap : (iidSeqMeasure P₀).map (fun x : ℕ → X ↦ x n) = P₀ := by
    have hcomp : (fun x : ℕ → X ↦ x n) =
        (fun u : Fin (n + 1) → X ↦ u (Fin.last n)) ∘ seqPrefix (n + 1) := by
      ext x; simp [Function.comp_apply, seqPrefix_apply]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (Fin.last n)) (measurable_seqPrefix (n + 1)),
      iidSeqMeasure_map_seqPrefix,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P₀) (Fin.last n)).map_eq]
  have hlog' : Integrable (fun y ↦ -Real.log (stepLR P₀ P₁ y))
      ((iidSeqMeasure P₀).map (fun x : ℕ → X ↦ x n)) := hmap.symm ▸ hlog.neg
  exact (integrable_map_measure hlog'.aestronglyMeasurable
    (measurable_pi_apply n).aemeasurable).mp hlog'

private lemma integral_neg_log_stepLR_nonneg {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁)
    (hlog : Integrable (fun y ↦ Real.log (stepLR P₀ P₁ y)) P₀) :
    0 ≤ -∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀ := by
  have hle : ∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀ ≤ ∫ y, (stepLR P₀ P₁ y - 1) ∂P₀ :=
    integral_mono_ae hlog ((integrable_stepLR P₀ P₁).sub (integrable_const 1))
      (ae_stepLR_pos_of_ac hP₀ |>.mono fun _ hy ↦ Real.log_le_sub_one_of_pos hy)
  rw [integral_sub (integrable_stepLR P₀ P₁) (integrable_const 1), integral_stepLR_eq_one hP,
    integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self] at hle
  linarith

private lemma integral_survivalProb_mul_neg_log_stepLR {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] (ψ : StoppingPolicy X) (n : ℕ) :
    ∫ x, survivalProb ψ (n + 1) x * (-Real.log (stepLR P₀ P₁ (x n))) ∂(iidSeqMeasure P₀) =
      (∫ x, survivalProb ψ (n + 1) x ∂(iidSeqMeasure P₀)) *
        (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) := by
  let S_n : (Fin n → X) → ℝ := fun v ↦
    ∏ k : Fin (n + 1),
      (1 - ψ.prob k.1 (fun j : Fin k.1 ↦ v ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩))
  have hS_eq : ∀ (y : X) (v : Fin n → X),
      prefixSurvivalProb ψ (n + 1) (Fin.insertNth (Fin.last n) y v) = S_n v := by
    intro y v; rw [prefixSurvivalProb_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; ext j
    let j' : Fin n := ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩
    have hidx : (⟨j.1, lt_trans j.2 k.2⟩ : Fin (n + 1)) = (Fin.last n).succAbove j' := by
      ext; simp [j']
    rw [hidx, Fin.insertNth_apply_succAbove]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P₀) (Fin.last n)).symm
  have hf_meas : Measurable (fun u : Fin (n + 1) → X ↦
      prefixSurvivalProb ψ (n + 1) u * (-Real.log (stepLR P₀ P₁ (u (Fin.last n))))) :=
    (measurable_prefixSurvivalProb ψ (n + 1)).mul
      ((Real.measurable_log.comp (measurable_stepLR P₀ P₁)).comp
        (measurable_pi_apply (Fin.last n))).neg
  have hleft :
      ∫ x, survivalProb ψ (n + 1) x * (-Real.log (stepLR P₀ P₁ (x n))) ∂(iidSeqMeasure P₀) =
        (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) *
          ∫ v, S_n v ∂(Measure.pi fun _ : Fin n ↦ P₀) := by
    have hpre :
        (fun x : ℕ → X ↦ survivalProb ψ (n + 1) x * (-Real.log (stepLR P₀ P₁ (x n)))) =
          fun x ↦ prefixSurvivalProb ψ (n + 1) (seqPrefix (n + 1) x) *
            (-Real.log (stepLR P₀ P₁ ((seqPrefix (n + 1) x) (Fin.last n)))) := by
      ext x; rw [prefixSurvivalProb_seqPrefix, seqPrefix_apply]; rfl
    rw [hpre, integral_seqPrefix_iidSeqMeasure P₀ (n + 1) hf_meas.aestronglyMeasurable,
      ← hmp.integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_apply_same]
    rw [show (fun p : X × (Fin n → X) ↦
        prefixSurvivalProb ψ (n + 1) (Fin.insertNth (Fin.last n) p.1 p.2) *
          (-Real.log (stepLR P₀ P₁ p.1))) =
        fun p ↦ (-Real.log (stepLR P₀ P₁ p.1)) * S_n p.2 from
        funext fun ⟨y, v⟩ ↦ by rw [hS_eq y v, mul_comm],
      integral_prod_mul (fun y ↦ -Real.log (stepLR P₀ P₁ y)) S_n, integral_neg]
  have hright :
      ∫ x, survivalProb ψ (n + 1) x ∂(iidSeqMeasure P₀) =
        ∫ v, S_n v ∂(Measure.pi fun _ : Fin n ↦ P₀) := by
    have hpre : (fun x : ℕ → X ↦ survivalProb ψ (n + 1) x) =
        fun x ↦ prefixSurvivalProb ψ (n + 1) (seqPrefix (n + 1) x) :=
      funext fun x ↦ (prefixSurvivalProb_seqPrefix ψ (n + 1) x).symm
    rw [hpre, integral_seqPrefix_iidSeqMeasure P₀ (n + 1)
      (measurable_prefixSurvivalProb ψ (n + 1)).aestronglyMeasurable, ← hmp.integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    rw [show (fun p : X × (Fin n → X) ↦
        prefixSurvivalProb ψ (n + 1) (Fin.insertNth (Fin.last n) p.1 p.2)) =
        fun p ↦ (1 : ℝ) * S_n p.2 from funext fun ⟨y, v⟩ ↦ by rw [hS_eq y v, one_mul],
      integral_prod_mul (fun _ : X ↦ (1 : ℝ)) S_n, integral_const, probReal_univ,
      smul_eq_mul, mul_one, one_mul]
  rw [hleft, hright, mul_comm]

private lemma truncate_sum_stopMass_eq_one {X : Type*} [MeasurableSpace X]
    (ψ : StoppingPolicy X) (K : ℕ) (x : ℕ → X) :
    ∑ t ∈ Finset.range (K + 1), stopMass (truncateStoppingPolicy ψ K) t x = 1 := by
  rw [sum_stopMass_range, survivalProb_truncateStoppingPolicy]; simp

private lemma truncate_tail_sum_stopMass_eq {X : Type*} [MeasurableSpace X]
    (ψ : StoppingPolicy X) {K n : ℕ} (hn : n ∈ Finset.range K) (x : ℕ → X) :
    ∑ t ∈ Finset.range (K + 1),
        (if n < t then stopMass (truncateStoppingPolicy ψ K) t x else 0) =
      survivalProb (truncateStoppingPolicy ψ K) (n + 1) x := by
  let ψK := truncateStoppingPolicy ψ K
  have hK : n < K := Finset.mem_range.mp hn
  have hsplit : K + 1 = (n + 1) + (K - n) := by omega
  have hsum : ∑ t ∈ Finset.range (K + 1), (if n < t then stopMass ψK t x else 0) =
      ∑ k ∈ Finset.range (K - n), stopMass ψK (n + 1 + k) x := by
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have htot := truncate_sum_stopMass_eq_one ψ K x
  conv_lhs at htot => rw [hsplit, Finset.sum_range_add]
  rw [sum_stopMass_range] at htot
  rw [hsum]; linarith

private lemma sum_range_ite_lt {K t : ℕ} (ht : t ≤ K) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range K, (if n < t then f n else 0) = ∑ n ∈ Finset.range t, f n := by
  conv_lhs => rw [show K = t + (K - t) by omega, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun n hn ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_range.mp hn) h),
    Finset.sum_eq_zero (fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)), add_zero]

private lemma term_kl_ineq {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    {t : ℕ} {W : (ℕ → X) → ℝ} (hW_icc : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hW_int : Integrable W (iidSeqMeasure P₀))
    (hW_lr : Integrable (fun x ↦ W x * seqLR P₀ P₁ t x) (iidSeqMeasure P₀))
    (hW_log : Integrable (fun x ↦ W x * (-Real.log (seqLR P₀ P₁ t x))) (iidSeqMeasure P₀))
    (hae_pos : ∀ᵐ x ∂(iidSeqMeasure P₀), 0 < seqLR P₀ P₁ t x) {q : ℝ} (hq : 0 < q) :
    Real.log q * ∫ x, W x ∂(iidSeqMeasure P₀) ≤
      q * ∫ x, W x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) - ∫ x, W x ∂(iidSeqMeasure P₀) +
        ∫ x, W x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀) := by
  have hsub_int : Integrable (fun x ↦ W x * (q * seqLR P₀ P₁ t x - 1)) (iidSeqMeasure P₀) :=
    ((hW_lr.const_mul q).sub hW_int).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have h1 : Real.log q * ∫ x, W x ∂(iidSeqMeasure P₀) =
      ∫ x, W x * Real.log q ∂(iidSeqMeasure P₀) := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  have h2 : q * ∫ x, W x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) -
        ∫ x, W x ∂(iidSeqMeasure P₀) +
          ∫ x, W x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀) =
      ∫ x, (W x * (q * seqLR P₀ P₁ t x - 1) + W x * (-Real.log (seqLR P₀ P₁ t x)))
        ∂(iidSeqMeasure P₀) := by
    rw [← integral_const_mul, ← integral_sub (hW_lr.const_mul q) hW_int,
      integral_add hsub_int hW_log]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [h1, h2]
  refine integral_mono_ae (hW_int.mul_const _) (hsub_int.add hW_log) ?_
  filter_upwards [hae_pos] with x hx
  have hlog_ineq := Real.log_le_sub_one_of_pos (mul_pos hq hx)
  rw [Real.log_mul hq.ne' hx.ne'] at hlog_ineq
  nlinarith [(hW_icc x).1]

private lemma kl_branch_bound {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    {K : ℕ} {W : ℕ → (ℕ → X) → ℝ}
    (hW_int : ∀ t, Integrable (W t) (iidSeqMeasure P₀))
    (hW_icc : ∀ t x, W t x ∈ Set.Icc (0 : ℝ) 1)
    (hW_lr : ∀ t, Integrable (fun x ↦ W t x * seqLR P₀ P₁ t x) (iidSeqMeasure P₀))
    (hW_log : ∀ t, Integrable (fun x ↦ W t x * (-Real.log (seqLR P₀ P₁ t x)))
      (iidSeqMeasure P₀))
    (hae_pos : ∀ᵐ x ∂(iidSeqMeasure P₀), ∀ t : ℕ, 0 < seqLR P₀ P₁ t x)
    {A B : ℝ}
    (hA_def : A = ∑ t ∈ Finset.range (K + 1), ∫ x, W t x ∂(iidSeqMeasure P₀))
    (hB_def : B = ∑ t ∈ Finset.range (K + 1),
      ∫ x, W t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀))
    (hA : 0 < A) (hB : 0 < B) :
    A * Real.log (A / B) ≤
      ∑ t ∈ Finset.range (K + 1),
        ∫ x, W t x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀) := by
  have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (K + 1)) ↦
    term_kl_ineq (hW_icc t) (hW_int t) (hW_lr t) (hW_log t)
      (hae_pos.mono fun x hx ↦ hx t) (div_pos hA hB)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hs
  rw [← hA_def, ← hB_def, div_mul_cancel₀ _ hB.ne', sub_self, zero_add, mul_comm] at hs
  exact hs

private lemma neg_log_seqLR_ae_eq_sum {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    (hae_pos : ∀ᵐ x ∂(iidSeqMeasure P₀), ∀ t : ℕ, 0 < seqLR P₀ P₁ t x) (t : ℕ) :
    ∀ᵐ x ∂(iidSeqMeasure P₀),
      -Real.log (seqLR P₀ P₁ t x) = ∑ n ∈ Finset.range t, -Real.log (stepLR P₀ P₁ (x n)) := by
  filter_upwards [hae_pos] with x hx
  have hpos_i : ∀ i ∈ (Finset.univ : Finset (Fin t)), stepLR P₀ P₁ (x i.1) ≠ 0 := by
    intro i _ h0
    exact (hx t).ne' (by
      rw [seqLR_apply, prefixLR_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [seqPrefix_apply] using h0))
  rw [seqLR_apply, prefixLR_apply]
  simp_rw [seqPrefix_apply]
  rw [Real.log_prod hpos_i, Fin.sum_univ_eq_sum_range (fun n ↦ Real.log (stepLR P₀ P₁ (x n))) t,
    ← Finset.sum_neg_distrib]

private lemma stoppingCost_one_truncate_ge {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁)
    (hlog : Integrable (fun y ↦ Real.log (stepLR P₀ P₁ y)) P₀) {c : ℝ} (hc : 0 ≤ c)
    {ψ : StoppingPolicy X} (hψ : ψ ∈ feasibleStoppingPolicies X c) {K : ℕ} :
    1 - Real.sqrt (c * (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) / 2) ≤
      stoppingCost P₀ P₁ 1 (truncateStoppingPolicy ψ K) := by
  let ψK := truncateStoppingPolicy ψ K
  let δ := optLRDecisionPolicy P₀ P₁ 1
  let αK := typeIError P₀ ψK δ
  let βK := typeIIError P₁ ψK δ
  have hψK : ψK ∈ feasibleStoppingPolicies X c :=
    truncateStoppingPolicy_mem_feasibleStoppingPolicies hψ K
  have hwe : αK + βK = stoppingCost P₀ P₁ 1 ψK := by
    have h := weightedError_eq_stoppingCost_of_isOptimalLRDecisionPolicy hP zero_le_one ψK
      (optLRDecisionPolicy_isOptimalLRDecisionPolicy P₀ P₁ 1)
    rwa [weightedError_def, one_mul] at h
  rw [← hwe]
  have hkl_nn : 0 ≤ -∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀ :=
    integral_neg_log_stepLR_nonneg hP hP₀ hlog
  by_cases hcmp : 1 - βK ≤ αK
  · have hsqrt_nn : 0 ≤ Real.sqrt (c * (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) / 2) :=
      Real.sqrt_nonneg _
    linarith
  · have hlt : αK < 1 - βK := lt_of_not_ge hcmp
    let U : ℕ → (ℕ → X) → ℝ := fun t x ↦ δ.decide t (seqPrefix t x) * stopMass ψK t x
    let V : ℕ → (ℕ → X) → ℝ := fun t x ↦ (1 - δ.decide t (seqPrefix t x)) * stopMass ψK t x
    have hU_meas : ∀ t, Measurable (U t) := fun t ↦
      (δ.measurable_decide_seq t).mul (measurable_stopMass ψK t)
    have hV_meas : ∀ t, Measurable (V t) := fun t ↦
      (measurable_const.sub (δ.measurable_decide_seq t)).mul (measurable_stopMass ψK t)
    have hU_icc : ∀ t x, U t x ∈ Set.Icc (0 : ℝ) 1 := fun t x ↦
      ⟨mul_nonneg (δ.decide_nonneg t _) (stopMass_nonneg ψK t x),
        (mul_le_of_le_one_left (stopMass_nonneg ψK t x) (δ.decide_le_one t _)).trans
          (stopMass_le_one ψK t x)⟩
    have hV_icc : ∀ t x, V t x ∈ Set.Icc (0 : ℝ) 1 := fun t x ↦
      ⟨mul_nonneg (δ.one_sub_decide_nonneg t _) (stopMass_nonneg ψK t x),
        (mul_le_of_le_one_left (stopMass_nonneg ψK t x) (δ.one_sub_decide_le_one t _)).trans
          (stopMass_le_one ψK t x)⟩
    have hae_pos : ∀ᵐ x ∂(iidSeqMeasure P₀), ∀ t : ℕ, 0 < seqLR P₀ P₁ t x := by
      rw [ae_all_iff]; intro t
      have hae_pi : ∀ᵐ u ∂(Measure.pi fun _ : Fin t ↦ P₀),
          ∀ i : Fin t, 0 < stepLR P₀ P₁ (u i) := by
        rw [eventually_all]; intro i
        exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin t ↦ P₀) (i := i)).eventually
          (ae_stepLR_pos_of_ac hP₀)
      have hae_map : ∀ᵐ u ∂((iidSeqMeasure P₀).map (seqPrefix t)),
          ∀ i : Fin t, 0 < stepLR P₀ P₁ (u i) := (iidSeqMeasure_map_seqPrefix P₀ t).symm ▸ hae_pi
      filter_upwards [ae_of_ae_map (measurable_seqPrefix t).aemeasurable hae_map] with x hx
      rw [seqLR_apply, prefixLR_apply]; exact Finset.prod_pos fun i _ ↦ hx i
    have hlog_seq_int : ∀ t : ℕ,
        Integrable (fun x ↦ -Real.log (seqLR P₀ P₁ t x)) (iidSeqMeasure P₀) := fun t ↦
      (integrable_finsetSum Finset.univ fun i : Fin t ↦ fun _ ↦
        integrable_log_stepLR_coord hlog i.1).congr (by
        filter_upwards [neg_log_seqLR_ae_eq_sum hae_pos t] with x hx
        rw [hx, Fin.sum_univ_eq_sum_range (fun n ↦ -Real.log (stepLR P₀ P₁ (x n))) t])
    have hmk_int : ∀ W : ℕ → (ℕ → X) → ℝ, (∀ t, Measurable (W t)) →
        (∀ t x, W t x ∈ Set.Icc (0 : ℝ) 1) →
        (∀ t, Integrable (W t) (iidSeqMeasure P₀)) ∧
          (∀ t, Integrable (fun x ↦ W t x * seqLR P₀ P₁ t x) (iidSeqMeasure P₀)) ∧
          (∀ t, Integrable (fun x ↦ W t x * (-Real.log (seqLR P₀ P₁ t x)))
            (iidSeqMeasure P₀)) := fun W hm hicc ↦
      ⟨fun t ↦ Integrable.of_mem_Icc 0 1 (hm t).aemeasurable (Eventually.of_forall (hicc t)),
        fun t ↦ (integrable_seqLR P₀ P₁ t).bdd_mul (c := 1) (hm t).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hicc t x).1]; exact (hicc t x).2),
        fun t ↦ (hlog_seq_int t).bdd_mul (c := 1) (hm t).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hicc t x).1]; exact (hicc t x).2)⟩
    obtain ⟨hU_int0, hU_lr_int0, hU_log_int⟩ := hmk_int U hU_meas hU_icc
    obtain ⟨hV_int0, hV_lr_int0, hV_log_int⟩ := hmk_int V hV_meas hV_icc
    have hsm_gt : ∀ t ∉ Finset.range (K + 1), ∀ x, stopMass ψK t x = 0 := fun t ht x ↦ by
      have hgt : K < t := Nat.lt_of_not_ge (by simpa [Finset.mem_range] using ht)
      rw [stopMass_truncateStoppingPolicy, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    have hαK_sum : αK = ∑ t ∈ Finset.range (K + 1), ∫ x, U t x ∂(iidSeqMeasure P₀) := by
      dsimp only [αK]; rw [typeIError_def]
      exact tsum_eq_sum fun t ht ↦ by simp [hsm_gt t ht]
    have hβK_sum :
        βK = ∑ t ∈ Finset.range (K + 1), ∫ x, V t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) := by
      dsimp only [βK]
      rw [typeIIError_def, tsum_eq_sum fun t ht ↦ by simp [hsm_gt t ht]]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      let g : (Fin t → X) → ℝ := fun u ↦ (1 - δ.decide t u) * prefixStopMass ψK t u
      have hg : Measurable g :=
        (measurable_const.sub (δ.measurable_decide t)).mul (measurable_prefixStopMass ψK t)
      simpa only [g, prefixStopMass_seqPrefix, V] using
        integral_seqPrefix_eq_integral_mul_seqLR hP t hg
    have hsum_UV : ∀ t x, U t x + V t x = stopMass ψK t x := fun t x ↦ by
      dsimp only [U, V]; ring
    have htot1 : ∀ x, ∑ t ∈ Finset.range (K + 1), stopMass ψK t x = 1 :=
      truncate_sum_stopMass_eq_one ψ K
    have h1αK_sum :
        1 - αK = ∑ t ∈ Finset.range (K + 1), ∫ x, V t x ∂(iidSeqMeasure P₀) := by
      have hadd : αK + ∑ t ∈ Finset.range (K + 1), ∫ x, V t x ∂(iidSeqMeasure P₀) = 1 := by
        rw [hαK_sum, ← Finset.sum_add_distrib]
        have hfg : ∀ t, ∫ x, U t x ∂(iidSeqMeasure P₀) + ∫ x, V t x ∂(iidSeqMeasure P₀) =
            ∫ x, stopMass ψK t x ∂(iidSeqMeasure P₀) := fun t ↦ by
          rw [← integral_add (hU_int0 t) (hV_int0 t)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ hsum_UV t x)
        have hsm_int : ∀ t, Integrable (stopMass ψK t) (iidSeqMeasure P₀) := fun t ↦
          Integrable.of_mem_Icc 0 1 (measurable_stopMass ψK t).aemeasurable
            (Eventually.of_forall fun x ↦ ⟨stopMass_nonneg ψK t x, stopMass_le_one ψK t x⟩)
        simp_rw [hfg]
        rw [← integral_finsetSum _ fun t _ ↦ hsm_int t]
        simp_rw [htot1, integral_const, probReal_univ, smul_eq_mul, mul_one]
      linarith
    have h1βK_sum :
        1 - βK =
          ∑ t ∈ Finset.range (K + 1), ∫ x, U t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) := by
      have hadd :
          (∑ t ∈ Finset.range (K + 1), ∫ x, U t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀)) + βK =
            1 := by
        rw [hβK_sum, ← Finset.sum_add_distrib]
        have hch : ∀ t, ∫ x, U t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) +
              ∫ x, V t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) =
            ∫ x, stopMass ψK t x ∂(iidSeqMeasure P₁) := fun t ↦ by
          rw [← integral_add (hU_lr_int0 t) (hV_lr_int0 t)]
          have h1 : ∫ x, (U t x * seqLR P₀ P₁ t x + V t x * seqLR P₀ P₁ t x)
                ∂(iidSeqMeasure P₀) =
              ∫ x, prefixStopMass ψK t (seqPrefix t x) * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by
              dsimp only; rw [← add_mul, hsum_UV t x, prefixStopMass_seqPrefix])
          rw [h1, ← integral_seqPrefix_eq_integral_mul_seqLR hP t (measurable_prefixStopMass ψK t)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [prefixStopMass_seqPrefix])
        have hsm_int1 : ∀ t, Integrable (stopMass ψK t) (iidSeqMeasure P₁) := fun t ↦
          Integrable.of_mem_Icc 0 1 (measurable_stopMass ψK t).aemeasurable
            (Eventually.of_forall fun x ↦ ⟨stopMass_nonneg ψK t x, stopMass_le_one ψK t x⟩)
        simp_rw [hch]
        rw [← integral_finsetSum _ fun t _ ↦ hsm_int1 t]
        simp_rw [htot1, integral_const, probReal_univ, smul_eq_mul, mul_one]
      linarith
    have hα0 : 0 ≤ αK := typeIError_nonneg P₀ ψK δ
    have hα1 : αK ≤ 1 := typeIError_le_one P₀ ψK δ
    have hβ0 : 0 ≤ βK := typeIIError_nonneg P₁ ψK δ
    have h1β_pos : 0 < 1 - βK := lt_of_le_of_lt hα0 hlt
    have hα_lt1 : αK < 1 := lt_of_lt_of_le hlt (sub_le_self 1 hβ0)
    have hα_pos : 0 < αK := by
      by_contra hle
      have hαeq0 : αK = 0 := le_antisymm (not_lt.mp hle) hα0
      rw [hαK_sum, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        integral_nonneg fun x ↦ (hU_icc t x).1] at hαeq0
      have hU_lr0 : ∀ t ∈ Finset.range (K + 1),
          ∫ x, U t x * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) = 0 := fun t ht ↦ by
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x ↦ (hU_icc t x).1) (hU_int0 t)).mp (hαeq0 t ht)
        exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
      rw [h1βK_sum, Finset.sum_eq_zero hU_lr0] at h1β_pos
      exact lt_irrefl 0 h1β_pos
    have hβ_pos : 0 < βK := by
      by_contra hle
      have hβeq0 : βK = 0 := le_antisymm (not_lt.mp hle) hβ0
      rw [hβK_sum, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        integral_nonneg fun x ↦ mul_nonneg (hV_icc t x).1 (seqLR_nonneg P₀ P₁ t x)] at hβeq0
      have hV0 : ∀ t ∈ Finset.range (K + 1), ∫ x, V t x ∂(iidSeqMeasure P₀) = 0 := fun t ht ↦ by
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x ↦ mul_nonneg (hV_icc t x).1 (seqLR_nonneg P₀ P₁ t x))
          (hV_lr_int0 t)).mp (hβeq0 t ht)
        exact integral_eq_zero_of_ae (by
          filter_upwards [hae, hae_pos] with x hx hlr
          exact (mul_eq_zero.mp hx).resolve_right (hlr t).ne')
      have hα1' : 1 - αK = 0 := by rw [h1αK_sum, Finset.sum_eq_zero hV0]
      linarith
    have h1β_lt1 : 1 - βK < 1 := by linarith
    have hsum_U := kl_branch_bound hU_int0 hU_icc hU_lr_int0 hU_log_int hae_pos
      hαK_sum h1βK_sum hα_pos h1β_pos
    have hsum_V := kl_branch_bound hV_int0 hV_icc hV_lr_int0 hV_log_int hae_pos
      h1αK_sum hβK_sum (sub_pos.mpr hα_lt1) hβ_pos
    have hkl_sum :
        αK * Real.log (αK / (1 - βK)) + (1 - αK) * Real.log ((1 - αK) / βK) ≤
          ∑ t ∈ Finset.range (K + 1),
            ∫ x, stopMass ψK t x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀) := by
      refine (add_le_add hsum_U hsum_V).trans_eq ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← integral_add (hU_log_int t) (hV_log_int t)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [U, V]; ring
    have hint_if : ∀ t n, Integrable
        (fun x ↦ if n < t then stopMass ψK t x * (-Real.log (stepLR P₀ P₁ (x n))) else 0)
        (iidSeqMeasure P₀) := fun t n ↦ by
      by_cases hnt : n < t
      · simp only [hnt, ↓reduceIte]
        exact (integrable_log_stepLR_coord hlog n).bdd_mul (c := 1)
          (measurable_stopMass ψK t).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (stopMass_nonneg ψK t x)]; exact stopMass_le_one ψK t x)
      · simp only [hnt, ↓reduceIte]; exact integrable_zero _ _ _
    have hrhs_bound :
        ∑ t ∈ Finset.range (K + 1),
            ∫ x, stopMass ψK t x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀) ≤
          c * (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) := by
      have hterm_sm : ∀ t ∈ Finset.range (K + 1),
          ∫ x, stopMass ψK t x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀) =
            ∑ n ∈ Finset.range K,
              ∫ x, (if n < t then stopMass ψK t x * (-Real.log (stepLR P₀ P₁ (x n))) else 0)
                ∂(iidSeqMeasure P₀) := fun t ht ↦ by
        have ht_le : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [← integral_finsetSum _ fun n _ ↦ hint_if t n]
        refine integral_congr_ae ?_
        filter_upwards [neg_log_seqLR_ae_eq_sum hae_pos t] with x hx
        rw [hx, ← sum_range_ite_lt ht_le (fun n ↦ -Real.log (stepLR P₀ P₁ (x n))), Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
      calc
        ∑ t ∈ Finset.range (K + 1),
            ∫ x, stopMass ψK t x * (-Real.log (seqLR P₀ P₁ t x)) ∂(iidSeqMeasure P₀)
          = ∑ t ∈ Finset.range (K + 1), ∑ n ∈ Finset.range K,
              ∫ x, (if n < t then stopMass ψK t x * (-Real.log (stepLR P₀ P₁ (x n))) else 0)
                ∂(iidSeqMeasure P₀) := Finset.sum_congr rfl hterm_sm
        _ = ∑ n ∈ Finset.range K, ∑ t ∈ Finset.range (K + 1),
              ∫ x, (if n < t then stopMass ψK t x * (-Real.log (stepLR P₀ P₁ (x n))) else 0)
                ∂(iidSeqMeasure P₀) := Finset.sum_comm
        _ = ∑ n ∈ Finset.range K,
              ∫ x, survivalProb ψK (n + 1) x * (-Real.log (stepLR P₀ P₁ (x n)))
                ∂(iidSeqMeasure P₀) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [← integral_finsetSum _ fun t _ ↦ hint_if t n]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            have hpt : (∑ t ∈ Finset.range (K + 1),
                (if n < t then stopMass ψK t x * (-Real.log (stepLR P₀ P₁ (x n))) else 0)) =
                (∑ t ∈ Finset.range (K + 1), (if n < t then stopMass ψK t x else 0)) *
                  (-Real.log (stepLR P₀ P₁ (x n))) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
            dsimp only
            rw [hpt, truncate_tail_sum_stopMass_eq ψ hn x]
        _ = (∑ n ∈ Finset.range K, ∫ x, survivalProb ψK (n + 1) x ∂(iidSeqMeasure P₀)) *
              (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) := by
            simp_rw [integral_survivalProb_mul_neg_log_stepLR, ← Finset.sum_mul]
        _ ≤ c * (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) := by
            refine mul_le_mul_of_nonneg_right ?_ hkl_nn
            have hint_s : ∀ n ∈ Finset.range K,
                Integrable (fun x ↦ survivalProb ψK (n + 1) x) (iidSeqMeasure P₀) :=
              fun n _ ↦ Integrable.of_mem_Icc 0 1 (measurable_survivalProb ψK (n + 1)).aemeasurable
                (Eventually.of_forall fun x ↦
                  ⟨survivalProb_nonneg ψK (n + 1) x, survivalProb_le_one ψK (n + 1) x⟩)
            rw [← integral_finsetSum _ hint_s]
            refine (integral_mono (integrable_finsetSum _ hint_s) (integrable_const c) fun x ↦ ?_
              ).trans_eq (by simp)
            have hsum_enn :
                ENNReal.ofReal (∑ n ∈ Finset.range K, survivalProb ψK (n + 1) x) ≤
                  ENNReal.ofReal c := by
              rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ survivalProb_nonneg ψK (n + 1) x]
              have hfeas := mem_feasibleStoppingPolicies_iff.mp hψK x
              rw [condExpectedSampleSize_def] at hfeas
              exact (sum_le_tsum (Finset.range K)).trans hfeas
            exact (ENNReal.ofReal_le_ofReal_iff hc).mp hsum_enn
    let p : unitInterval := ⟨αK, hα0, hα1⟩
    let q : unitInterval := ⟨1 - βK, h1β_pos.le, h1β_lt1.le⟩
    have hpinsker := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL p q
    rw [InformationTheory.binaryKL_of_pos_of_lt_one p h1β_pos h1β_lt1] at hpinsker
    simp only [p, q, sub_sub_cancel] at hpinsker
    have hrhs_nn : 0 ≤ αK * Real.log (αK / (1 - βK)) + (1 - αK) * Real.log ((1 - αK) / βK) := by
      by_contra hneg
      have h0 : ENNReal.ofReal
          (αK * Real.log (αK / (1 - βK)) + (1 - αK) * Real.log ((1 - αK) / βK)) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (not_le.mp hneg).le
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hpinsker
      have hsq_pos : 0 < 2 * (αK - (1 - βK)) ^ 2 :=
        mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))
      linarith
    have hpinsker_real := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hpinsker
    have hsq : (1 - βK - αK) ^ 2 ≤ c * (-∫ y, Real.log (stepLR P₀ P₁ y) ∂P₀) / 2 := by
      have h2 := hpinsker_real.trans (hkl_sum.trans hrhs_bound)
      rw [show (1 - βK - αK) ^ 2 = (αK - (1 - βK)) ^ 2 by ring]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (sub_nonneg.mpr hlt.le)] at hsqrt
    linarith

/-- **Finite-horizon KL data-processing + Pinsker budget lower bound**: under mutual absolute
continuity and `Integrable (fun x ↦ Real.log (stepLR P₀ P₁ x)) P₀`, any feasible policy
`ψ ∈ feasibleStoppingPolicies X c` (`0 ≤ c`) satisfies
`1 - √(c * (-∫ log (stepLR P₀ P₁) ∂P₀) / 2) ≤ stoppingCost P₀ P₁ 1 ψ`. -/
theorem stoppingCost_one_ge_one_sub_sqrt {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁)
    (hlog : Integrable (fun x ↦ Real.log (stepLR P₀ P₁ x)) P₀) {c : ℝ} (hc : 0 ≤ c)
    {ψ : StoppingPolicy X} (hψ : ψ ∈ feasibleStoppingPolicies X c) :
    1 - Real.sqrt (c * (-∫ x, Real.log (stepLR P₀ P₁ x) ∂P₀) / 2) ≤
      stoppingCost P₀ P₁ 1 ψ := by
  have hlim : Tendsto (fun K : ℕ ↦ stoppingCost P₀ P₁ 1 ψ + c / (K : ℝ)) atTop
      (𝓝 (stoppingCost P₀ P₁ 1 ψ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := stoppingCost P₀ P₁ 1 ψ)).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun K hK ↦ ?_)
  have h1 := stoppingCost_one_truncate_ge hP hP₀ hlog hc hψ (K := K)
  have h2 := (le_abs_self _).trans (stoppingCost_truncateStoppingPolicy_sub_le P₀ P₁ zero_le_one
    hc hψ hK)
  linarith

/-- Binary-Pinsker budget lower bound on `minimalStoppingCost P₀ P₁ 1 c`. -/
theorem minimalStoppingCost_one_ge_one_sub_sqrt {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀)
    (hP₀ : P₀ ≪ P₁) (hlog : Integrable (fun x ↦ Real.log (stepLR P₀ P₁ x)) P₀) {c : ℝ}
    (hc : 0 ≤ c) :
    1 - Real.sqrt (c * (-∫ x, Real.log (stepLR P₀ P₁ x) ∂P₀) / 2) ≤
      minimalStoppingCost P₀ P₁ 1 c := by
  rw [minimalStoppingCost_def]
  refine le_csInf ((nonempty_feasibleStoppingPolicies hc).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact stoppingCost_one_ge_one_sub_sqrt hP hP₀ hlog hc hψ

/-- Exact evaluation `r(1, 1) = 1 / 3` in the Bernoulli(`1/3` vs `2/3`) model. -/
theorem unlimitedRandGain_bernoulliThird_one_one :
    unlimitedRandGain bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 1 = 1 / 3 := by
  rw [unlimitedRandGain_apply, sub_self, kwCap_one, div_one]
  simp_rw [one_mul, minimalStoppingCost_zero_right]
  rw [integral_bernoulliThirdMeasure, stepLR_bernoulliThird_true, stepLR_bernoulliThird_false,
    kwCap_of_one_le (by norm_num), kwCap_of_le_one (by norm_num)]
  simp only [smul_eq_mul]; norm_num

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have h27 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow := pow_lt_pow_left₀ h27 (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢; linarith
  have hlog := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma integrable_log_stepLR_bernoulliThird :
    Integrable (fun x ↦ Real.log (stepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure x))
      bernoulliThirdMeasure :=
  Integrable.of_finite

/-- **`m*(1) = 1` in the Bernoulli(`1/3` vs `2/3`) model**: `b = 1` strictly maximizes
`r(1, m)` over all integers `m ≥ 1`. -/
theorem mStar_bernoulliThird_one :
    mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 = 1 := by
  have hbound : ∀ m : ℕ, 1 ≤ m →
      unlimitedRandGain bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (m : ℝ) ≤
        Real.sqrt ((m : ℝ) * (1 / 3 * Real.log 2) / 2) / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbell := minimalStoppingCost_bellman bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
      zero_le_one hm_pos
    rw [max_eq_right hm_one, kwCap_one] at hbell
    have hle := (unlimitedRandGain_le_supUnlimitedRandGain bernoulliThirdMeasure
      bernoulliTwoThirdsMeasure zero_le_one hm_one (Set.mem_Ici.mpr le_rfl)).trans_eq hbell.symm
    have hpin := minimalStoppingCost_one_ge_one_sub_sqrt
      bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
      bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure
      integrable_log_stepLR_bernoulliThird (c := (m : ℝ)) hm_pos.le
    rw [integral_log_stepLR_bernoulliThird, neg_neg] at hpin
    exact hle.trans (div_le_div_of_nonneg_right (by linarith) hm_pos.le)
  have hstrict : ∀ m : ℕ, 2 ≤ m →
      unlimitedRandGain bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (m : ℝ) <
        unlimitedRandGain bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 1 := by
    intro m hm
    rw [unlimitedRandGain_bernoulliThird_one_one]
    by_cases hm2 : m = 2
    · have hb := hbound 2 (by norm_num)
      have hsqrt_lt : Real.sqrt (((2 : ℕ) : ℝ) * (1 / 3 * Real.log 2) / 2) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith [log_two_lt_three_fourths]
      rw [hm2]; norm_num at hb hsqrt_lt ⊢; linarith
    · by_cases hm3 : m = 3
      · have hb := hbound 3 (by norm_num)
        have hsqrt_lt : Real.sqrt (((3 : ℕ) : ℝ) * (1 / 3 * Real.log 2) / 2) < 1 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith [log_two_lt_three_fourths]
        rw [hm3]; norm_num at hb hsqrt_lt ⊢; linarith
      · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        have hinv := unlimitedRandGain_le_inv bernoulliThirdMeasure bernoulliTwoThirdsMeasure
          zero_le_one (by linarith : (0 : ℝ) < (m : ℝ))
        have hdiv : (1 : ℝ) / (m : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one
          (by norm_num) hm4
        linarith
  by_contra hne
  have hm_ge2 : 2 ≤ mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 := by
    have h1 := one_le_mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
    omega
  have hlt := hstrict _ hm_ge2
  have heq := unlimitedRandGain_mStar_eq_supUnlimitedRandGain
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure zero_le_one
  have hle := unlimitedRandGain_le_supUnlimitedRandGain bernoulliThirdMeasure
    bernoulliTwoThirdsMeasure zero_le_one le_rfl (Set.mem_Ici.mpr le_rfl)
  linarith

/-- Lower bound `1 / 5 < ρ(1, 5)` in the Bernoulli(`1/3` vs `2/3`) model. -/
theorem minimalStoppingCost_bernoulli_one_five_gt :
    1 / 5 < minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 5 := by
  have hpin := minimalStoppingCost_one_ge_one_sub_sqrt
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure
    integrable_log_stepLR_bernoulliThird (c := 5) (by norm_num)
  rw [integral_log_stepLR_bernoulliThird, neg_neg] at hpin
  have hsqrt : Real.sqrt (5 * (-( -(1 / 3 * Real.log 2))) / 2) < 4 / 5 := by
    rw [neg_neg, Real.sqrt_lt' (by norm_num)]
    linarith [log_two_lt_three_fourths]
  rw [neg_neg] at hsqrt
  linarith

/-- Lower bound `1 / 9 < ρ(1, 6)` in the Bernoulli(`1/3` vs `2/3`) model. -/
theorem minimalStoppingCost_bernoulli_one_six_gt :
    1 / 9 < minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 6 := by
  have hpin := minimalStoppingCost_one_ge_one_sub_sqrt
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure
    integrable_log_stepLR_bernoulliThird (c := 6) (by norm_num)
  rw [integral_log_stepLR_bernoulliThird, neg_neg] at hpin
  have hsqrt : Real.sqrt (6 * (1 / 3 * Real.log 2) / 2) < 8 / 9 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [log_two_lt_three_fourths]
  linarith

private lemma stoppingCost_fixedSampleStoppingPolicy_one {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] {z : ℝ} (hz : 0 ≤ z) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X 1) =
      ∫ x₀, kwCap (z * stepLR P₀ P₁ x₀) ∂P₀ := by
  rw [stoppingCost_eq_one_step P₀ P₁ hz (fixedSampleStoppingPolicy X 1)]
  have hp0 : (fixedSampleStoppingPolicy X 1).prob 0 Fin.elim0 = 0 := by simp
  have hshift : ∀ x₀ : X,
      shiftStoppingPolicy (fixedSampleStoppingPolicy X 1) x₀ = fixedSampleStoppingPolicy X 0 :=
    fun x₀ ↦ by ext t u; simp [shiftStoppingPolicy_prob, fixedSampleStoppingPolicy_prob]
  rw [hp0, zero_mul, sub_zero, one_mul, zero_add]
  refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [hshift x₀, stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero P₀ P₁ _
    (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies Nat.cast_zero.le)]

/-- Exact evaluation `r(1, 1) = 1 - 2 * Φ(-1/2)` in the Gaussian `N(0, 1)` vs `N(1, 1)` model. -/
theorem unlimitedRandGain_stdGaussian_one_one :
    unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure 1 1 =
      1 - 2 * cdf (gaussianReal 0 1) (-1 / 2) := by
  rw [unlimitedRandGain_apply, sub_self, kwCap_one, div_one]
  simp_rw [one_mul, minimalStoppingCost_zero_right]
  have h1 : ∫ x₀, kwCap (stepLR stdGaussianMeasure unitMeanGaussianMeasure x₀)
        ∂stdGaussianMeasure =
      stoppingCost stdGaussianMeasure unitMeanGaussianMeasure 1
        (fixedSampleStoppingPolicy ℝ 1) := by
    rw [stoppingCost_fixedSampleStoppingPolicy_one stdGaussianMeasure unitMeanGaussianMeasure
      zero_le_one]
    simp_rw [one_mul]
  rw [h1, stoppingCost_stdGaussian_fixedSampleStoppingPolicy zero_lt_one le_rfl,
    normalFSSTCostApprox_apply]
  norm_num; ring

private lemma integrable_log_stepLR_stdGaussian :
    Integrable (fun x ↦ Real.log (stepLR stdGaussianMeasure unitMeanGaussianMeasure x))
      stdGaussianMeasure := by
  have hint : Integrable (fun x : ℝ ↦ x - 1 / 2) stdGaussianMeasure := by
    rw [stdGaussianMeasure_def]
    exact ((memLp_id_gaussianReal 2).integrable one_le_two).sub (integrable_const _)
  exact hint.congr log_stepLR_stdGaussian_ae.symm

private lemma unlimitedRandGain_stdGaussian_one_one_gt :
    115 / 312 < unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure 1 1 := by
  rw [unlimitedRandGain_stdGaussian_one_one, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
    ← gaussianQ_eq_cdf_neg (1 / 2), gaussianQ_eq_half_sub_intervalIntegral]
  have hmul_eq :
      1 - 2 * (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2)) =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) := by
    ring
  rw [hmul_eq]
  have hmono : (23 / 48 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) := by
    have hftc : ∫ u in (0 : ℝ)..(1 / 2), (1 - u ^ 2 / 2 : ℝ) = 23 / 48 := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6) (1 - u ^ 2 / 2) u := fun u _ ↦ by
        rw [show (1 - u ^ 2 / 2 : ℝ) = 1 - ↑3 * u ^ (3 - 1) / 6 by ring]
        exact (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2 / 2).intervalIntegrable 0 (1 / 2))]
      norm_num
    rw [← hftc]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2 / 2).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable 0 (1 / 2))
      fun u _ ↦ by linarith [Real.add_one_le_exp (-u ^ 2 / 2)]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 13 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
  calc
    (115 / 312 : ℝ) = 2 * (13 / 5 : ℝ)⁻¹ * (23 / 48) := by norm_num
    _ < 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (23 / 48) := by gcongr
    _ ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) := by
        gcongr

/-- **`m*(1) = 1` in the Gaussian `N(0, 1)` vs `N(1, 1)` model**: `b = 1` strictly maximizes
`r(1, m)` over all integers `m ≥ 1`. -/
theorem mStar_stdGaussian_one :
    mStar stdGaussianMeasure unitMeanGaussianMeasure 1 = 1 := by
  have hr1 := unlimitedRandGain_stdGaussian_one_one_gt
  have hstrict : ∀ m : ℕ, 2 ≤ m →
      unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure 1 (m : ℝ) <
        unlimitedRandGain stdGaussianMeasure unitMeanGaussianMeasure 1 1 := by
    intro m hm
    by_cases hm2 : m = 2
    · have hbell := minimalStoppingCost_bellman unitMeanGaussianMeasure_ac_stdGaussianMeasure
        zero_le_one (by norm_num : (0 : ℝ) < 2)
      rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), kwCap_one] at hbell
      have hle := (unlimitedRandGain_le_supUnlimitedRandGain stdGaussianMeasure
        unitMeanGaussianMeasure zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
        (Set.mem_Ici.mpr le_rfl)).trans_eq hbell.symm
      have hpin := minimalStoppingCost_one_ge_one_sub_sqrt
        unitMeanGaussianMeasure_ac_stdGaussianMeasure
        stdGaussianMeasure_ac_unitMeanGaussianMeasure
        integrable_log_stepLR_stdGaussian (c := 2) (by norm_num)
      rw [integral_log_stepLR_stdGaussian] at hpin
      norm_num at hpin
      have h2_gt : (156 / 115 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 156 / 115) h2_gt
      norm_num at hinv
      rw [hm2, Nat.cast_ofNat]
      linarith
    · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
      have hinv := unlimitedRandGain_le_inv stdGaussianMeasure unitMeanGaussianMeasure
        zero_le_one (by linarith : (0 : ℝ) < (m : ℝ))
      have hdiv : (1 : ℝ) / (m : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one
        (by norm_num) hm3
      linarith
  by_contra hne
  have hm_ge2 : 2 ≤ mStar stdGaussianMeasure unitMeanGaussianMeasure 1 := by
    have h1 := one_le_mStar stdGaussianMeasure unitMeanGaussianMeasure 1
    omega
  have hlt := hstrict _ hm_ge2
  have heq := unlimitedRandGain_mStar_eq_supUnlimitedRandGain
    unitMeanGaussianMeasure_ac_stdGaussianMeasure zero_le_one
  have hle := unlimitedRandGain_le_supUnlimitedRandGain stdGaussianMeasure
    unitMeanGaussianMeasure zero_le_one le_rfl (Set.mem_Ici.mpr le_rfl)
  linarith

end PinskerAndMStarOne

end Papers.arxiv_2605_31465
