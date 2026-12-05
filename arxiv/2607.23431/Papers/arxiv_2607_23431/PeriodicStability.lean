module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.LinearEstimates
public import Papers.arxiv_2607_23431.Multilinear
public import Papers.arxiv_2607_23431.KimKwak
public import Papers.arxiv_2607_23431.MildSolutions
public import Papers.arxiv_2607_23431.NonlinearWellPosedness
public import Papers.arxiv_2607_23431.IOperator
public import Papers.arxiv_2607_23431.LinearizedDecay

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Periodic Solutions, Asymptotic Periodicity, and Repaired Section 5 Estimates for Damped BBM

This module completes the main stability, asymptotic periodicity, periodic solution, and repaired
$I$-method analysis for the damped Benjamin–Bona–Mahony (BBM) equation and its generalized
$p$-nonlinear family on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, proved under standard Lean axioms.

## Main declarations

* Repaired Section 5 $I$-operator estimates: `lemma5_3_iOp_remainder`,
  `lemma5_4_iOp_global_remainder`, `lemma5_5_linearized_iOp_decay`,
  `lemma5_5_linearized_iOp_decay_uniform`.
* Theorem 1.4 and Remark 5.6 Item (2) (asymptotic periodicity):
  `remark5_6_item2_asymptotic_periodicity`, `theorem1_4_asymptotic_periodicity`,
  `theorem1_4_asymptotic_periodicity_HPer`.
* Theorem 1.5 and Remark 5.6 Item (3) (existence, small-ball uniqueness, real-valuedness, and
  local exponential stability of $\theta$-periodic solutions):
  `remark5_6_item3_periodic_solution`, `theorem1_5_periodic_solution`,
  `theorem1_5_periodic_solution_HPer`.
-/

public section

namespace Papers.arxiv_2607_23431

open MeasureTheory Set Filter Topology
open scoped NNReal

/-! ### Section 1: Repaired Section 5 $I$-Operator Remainder and Error Estimates -/

section Section5IOperatorLemmas

private theorem iOpZero_symm_apply (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (U : HPerZero 1) :
    iOpZero N hN ℓ hℓ0 hℓ1 ((iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm U) = U := by
  rw [← iOpZeroEquiv_apply]
  exact (iOpZeroEquiv N hN ℓ hℓ0 hℓ1).apply_symm_apply U

private theorem iOpZeroEquiv_symm_iOpZero (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (u : HPerZero ℓ) :
    (iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm (iOpZero N hN ℓ hℓ0 hℓ1 u) = u := by
  rw [← iOpZeroEquiv_apply]
  exact (iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm_apply_apply u

private theorem iOpZero_duhamelInt (N : ℝ) (hN : 1 ≤ N) (β γ ℓ : ℝ)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {τ t : ℝ} (hτt : τ ≤ t) {g : ℝ → HPerZero ℓ}
    (hg : ContinuousOn g (Set.Icc τ t)) :
    iOpZero N hN ℓ hℓ0 hℓ1 (duhamelInt β γ ℓ τ g t) =
      duhamelInt β γ 1 τ (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (g s)) t := by
  have hint : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (g s)) volume τ t :=
    ((((continuous_bbmSemigroupOp β γ ℓ).comp
      (continuous_const.sub continuous_id)).continuousOn).clm_apply hg).intervalIntegrable_of_Icc
        hτt
  rw [duhamelInt_def, duhamelInt_def,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (iOpZero N hN ℓ hℓ0 hℓ1) hint]
  congr 1; funext s
  exact iOpZero_comm_bbmSemigroupOp N hN β γ ℓ (t - s) hℓ0 hℓ1 (g s)

private theorem iOpZero_bbmBilin (N : ℝ) (hN : 1 ≤ N) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPerZero ℓ) :
    iOpZero N hN ℓ hℓ0 hℓ1 (bbmBilin hℓ0 u v) = iOpBilin N hN ℓ hℓ0 hℓ1 u.1 v.1 := by
  refine HPerZero.ext fun k ↦ ?_
  rw [iOpZero_coeff, bbmBilin_def, bbmMultilin_coeff, iOpBilin_coeff_eq_fourierCoeff]
  have hprod : (fun x : UnitAddCircle ↦
      ∏ j : Fin 2, (hPerToL2 (nonneg_of_kimKwak_exp le_rfl (kimKwakExp_two_le hℓ0))
        (![u.1, v.1] j) : UnitAddCircle → ℂ) x) =
      (fun x : UnitAddCircle ↦
        (hPerToL2 hℓ0 u.1 : UnitAddCircle → ℂ) x * (hPerToL2 hℓ0 v.1 : UnitAddCircle → ℂ) x) := by
    funext x; rw [Fin.prod_univ_two]; rfl
  rw [hprod]; ring

private theorem iOpZero_bbmNonlin_two (N : ℝ) (hN : 1 ≤ N) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPerZero ℓ) :
    iOpZero N hN ℓ hℓ0 hℓ1 (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) u) =
      ((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 u.1 u.1 := by
  rw [bbmNonlin_two_eq_half_bbmBilin hℓ0 u, map_smul, iOpZero_bbmBilin]

private theorem yNorm_of_pointwise_mul_aux {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] {C τ T : ℝ} (hC : 0 ≤ C)
    {u : ℝ → E₁} {v : ℝ → E₂} {g : ℝ → E₃}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    (hg : ContinuousOn g (Set.Icc τ (τ + T)))
    (hpt : ∀ r ∈ Set.Icc τ (τ + T), ‖g r‖ ≤ C * ‖u r‖ * ‖v r‖) :
    yNorm τ T g ≤ 2 * C * yNorm τ T u * yNorm τ T v := by
  have hsup : supNormIcc τ T g ≤ C * yNorm τ T u * yNorm τ T v := by
    refine supNormIcc_le
      (mul_nonneg (mul_nonneg hC (yNorm_nonneg _ _ _)) (yNorm_nonneg _ _ _)) fun r hr ↦ ?_
    exact (hpt r hr).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_le_yNorm hu hr) hC)
      (norm_le_yNorm hv hr) (norm_nonneg _) (mul_nonneg hC (yNorm_nonneg _ _ _))
  have hl2 : l2NormIcc τ T g ≤ C * yNorm τ T u * yNorm τ T v := by
    by_cases hT : 0 ≤ T
    · have hsq : l2NormIcc τ T g ^ 2 ≤ (C * supNormIcc τ T u * l2NormIcc τ T v) ^ 2 := by
        rw [l2NormIcc_sq_eq_intervalIntegral hT, mul_pow, l2NormIcc_sq_eq_intervalIntegral hT,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hg.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
          (((hv.norm.pow 2).const_mul _).intervalIntegrable_of_Icc (by linarith)) fun r hr ↦ ?_
        have h1 : ‖g r‖ ≤ (C * supNormIcc τ T u) * ‖v r‖ :=
          (hpt r hr).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_le_supNormIcc hu hr) hC) (norm_nonneg _))
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2 := (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _)
        (mul_nonneg (mul_nonneg hC (supNormIcc_nonneg _ _ _)) (l2NormIcc_nonneg _ _ _))
        two_ne_zero).1 hsq
      exact h2.trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left (supNormIcc_le_yNorm _ _ _) hC)
        (l2NormIcc_le_yNorm _ _ _) (l2NormIcc_nonneg _ _ _) (mul_nonneg hC (yNorm_nonneg _ _ _))
    · rw [l2NormIcc_of_neg (not_le.1 hT)]
      exact mul_nonneg (mul_nonneg hC (yNorm_nonneg _ _ _)) (yNorm_nonneg _ _ _)
  rw [yNorm_def]; linarith

private theorem yNorm_pointwise_scale_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {C τ T : ℝ} (hC : 0 ≤ C) {u : ℝ → E₁} {v : ℝ → E₂}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    (hpt : ∀ r ∈ Set.Icc τ (τ + T), ‖u r‖ ≤ C * ‖v r‖) :
    yNorm τ T u ≤ C * yNorm τ T v := by
  have hsup : supNormIcc τ T u ≤ C * supNormIcc τ T v :=
    supNormIcc_le (mul_nonneg hC (supNormIcc_nonneg _ _ _)) fun r hr ↦
      (hpt r hr).trans (mul_le_mul_of_nonneg_left (norm_le_supNormIcc hv hr) hC)
  have hl2 : l2NormIcc τ T u ≤ C * l2NormIcc τ T v := by
    by_cases hT : 0 ≤ T
    · have hsq : l2NormIcc τ T u ^ 2 ≤ (C * l2NormIcc τ T v) ^ 2 := by
        rw [l2NormIcc_sq_eq_intervalIntegral hT, mul_pow, l2NormIcc_sq_eq_intervalIntegral hT,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hu.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
          (((hv.norm.pow 2).const_mul _).intervalIntegrable_of_Icc (by linarith)) fun r hr ↦ ?_
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpt r hr) 2
      exact (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _)
        (mul_nonneg hC (l2NormIcc_nonneg _ _ _)) two_ne_zero).1 hsq
    · rw [l2NormIcc_of_neg (not_le.1 hT)]; exact mul_nonneg hC (l2NormIcc_nonneg _ _ _)
  rw [yNorm_def, yNorm_def, mul_add]; exact add_le_add hsup hl2

private noncomputable def iOpNonlin (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (U : HPerZero 1) : HPerZero 1 :=
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  ((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (e.symm U).1 (e.symm U).1

private theorem iOpNonlin_apply_iOpZero (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPerZero ℓ) :
    iOpNonlin N hN ℓ hℓ0 hℓ1 (iOpZero N hN ℓ hℓ0 hℓ1 u) =
      iOpZero N hN ℓ hℓ0 hℓ1 (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) u) := by
  dsimp only [iOpNonlin]
  rw [iOpZeroEquiv_symm_iOpZero, iOpZero_bbmNonlin_two]

private theorem continuous_iOpNonlin (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    Continuous (iOpNonlin N hN ℓ hℓ0 hℓ1) := by
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  have hf : Continuous (fun U : HPerZero 1 ↦ (e.symm U).1) :=
    continuous_subtype_val.comp e.symm.continuous
  exact (((iOpBilin N hN ℓ hℓ0 hℓ1).continuous₂.comp (hf.prodMk hf)).const_smul ((2 : ℂ)⁻¹))

private theorem iOpNonlin_sub_eq (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (U₁ U₂ : HPerZero 1) :
    iOpNonlin N hN ℓ hℓ0 hℓ1 U₁ - iOpNonlin N hN ℓ hℓ0 hℓ1 U₂ =
      ((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1
        ((iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm (U₁ + U₂)).1
        ((iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm (U₁ - U₂)).1 := by
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  set u₁ := e.symm U₁; set u₂ := e.symm U₂
  have h1 : iOpNonlin N hN ℓ hℓ0 hℓ1 U₁ = iOpZero N hN ℓ hℓ0 hℓ1
      (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) u₁) := by
    rw [← iOpNonlin_apply_iOpZero, iOpZero_symm_apply]
  have h2 : iOpNonlin N hN ℓ hℓ0 hℓ1 U₂ = iOpZero N hN ℓ hℓ0 hℓ1
      (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) u₂) := by
    rw [← iOpNonlin_apply_iOpZero, iOpZero_symm_apply]
  rw [h1, h2, ← map_sub, bbmNonlin_two_sub_eq_bbmBilin hℓ0 u₁ u₂, bbmBilin_smul_left, map_smul,
    iOpZero_bbmBilin, map_add, map_sub]

private theorem norm_iOpNonlin_le (N : ℝ) (hN : 1 ≤ N) {ℓ C_bi : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hbi : ∀ (u v : HPer ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 u v‖ ≤ C_bi * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖)
    (U : HPerZero 1) :
    ‖iOpNonlin N hN ℓ hℓ0 hℓ1 U‖ ≤ (C_bi / 2) * ‖U‖ * ‖U‖ := by
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  dsimp only [iOpNonlin]
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have h1 := hbi (e.symm U).1 (e.symm U).1
  have h2 : ‖iOp N hN ℓ hℓ0 hℓ1 (e.symm U).1‖ = ‖U‖ := by
    rw [← iOpZero_coe, ← HPerZero.norm_eq, iOpZero_symm_apply]
  rw [h2] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

private theorem norm_iOpNonlin_sub_le (N : ℝ) (hN : 1 ≤ N) {ℓ C_bi : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1)
    (hbi : ∀ (u v : HPer ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 u v‖ ≤ C_bi * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖)
    (U₁ U₂ : HPerZero 1) :
    ‖iOpNonlin N hN ℓ hℓ0 hℓ1 U₁ - iOpNonlin N hN ℓ hℓ0 hℓ1 U₂‖ ≤
      (C_bi / 2) * ‖U₁ + U₂‖ * ‖U₁ - U₂‖ := by
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  rw [iOpNonlin_sub_eq, norm_smul, norm_inv, Complex.norm_ofNat]
  have h1 := hbi (e.symm (U₁ + U₂)).1 (e.symm (U₁ - U₂)).1
  have ha : ‖iOp N hN ℓ hℓ0 hℓ1 (e.symm (U₁ + U₂)).1‖ = ‖U₁ + U₂‖ := by
    rw [← iOpZero_coe, ← HPerZero.norm_eq, iOpZero_symm_apply]
  have hb : ‖iOp N hN ℓ hℓ0 hℓ1 (e.symm (U₁ - U₂)).1‖ = ‖U₁ - U₂‖ := by
    rw [← iOpZero_coe, ← HPerZero.norm_eq, iOpZero_symm_apply]
  rw [ha, hb] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

private theorem exists_iOp_remainder_ball {β γ ℓ τ T R : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    {C_bi : ℝ} (hCbi_pos : 0 < C_bi)
    (hbi : ∀ (N : ℝ) (hN : 1 ≤ N) (u v : HPer ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 u v‖ ≤ C_bi * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖)
    (N : ℝ) (hN : 1 ≤ N) (z₀ : HPerZero ℓ) {v : ℝ → HPerZero ℓ}
    (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    (hself : bbmSemigroupConst β γ * ‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ +
      ((1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi) *
        (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R) ^ 2 ≤ R)
    (hcontr : 2 * ((1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi) *
      (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R) ≤ 1 / 2) :
    ∃ z : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z ∧
      (∀ z', IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z' → ∀ t ∈ Set.Icc τ (τ + T), z' t = z t) ∧
      yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)) ≤ R := by
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  let V : ℝ → HPerZero 1 := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)
  let Z₀ : HPerZero 1 := iOpZero N hN ℓ hℓ0 hℓ1 z₀
  have hV_c : ContinuousOn V (Set.Icc τ (τ + T)) :=
    (iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn hv
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set C_D : ℝ := 1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ
  have hCD_pos : 0 < C_D := by dsimp only [C_D]; positivity
  set C_I : ℝ := C_D * C_bi
  have hCI_pos : 0 < C_I := mul_pos hCD_pos hCbi_pos
  have hsum_c (q : YSpace τ T (HPerZero 1)) :
      ContinuousOn (fun s ↦ V s + q.extend s) (Set.Icc τ (τ + T)) :=
    hV_c.add q.continuousOn_extend
  have hN_c (q : YSpace τ T (HPerZero 1)) :
      ContinuousOn (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + q.extend s))
        (Set.Icc τ (τ + T)) :=
    (continuous_iOpNonlin N hN ℓ hℓ0 hℓ1).comp_continuousOn (hsum_c q)
  let ΦFun (q : YSpace τ T (HPerZero 1)) (t : ℝ) : HPerZero 1 :=
    bbmSemigroupOp β γ 1 (t - τ) Z₀ -
      duhamelInt β γ 1 τ (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + q.extend s)) t
  have hΦ_c (q : YSpace τ T (HPerZero 1)) : ContinuousOn (ΦFun q) (Set.Icc τ (τ + T)) :=
    (continuousOn_semigroup_sub Z₀).sub (duhamelInt_continuousOn hT (hN_c q))
  let Φ (q : YSpace τ T (HPerZero 1)) : YSpace τ T (HPerZero 1) :=
    YSpace.ofContinuousOn (hΦ_c q)
  set s := Metric.closedBall (0 : YSpace τ T (HPerZero 1)) R
  have hmap : MapsTo Φ s s := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢; rw [YSpace.norm_ofContinuousOn]
    have hsum_le : yNorm τ T (fun r ↦ V r + q.extend r) ≤ yNorm τ T V + R :=
      (yNorm_add_le hV_c q.continuousOn_extend).trans
        (add_le_add le_rfl (by rw [← YSpace.norm_eq q]; exact hq))
    have hNy : yNorm τ T (fun r ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + q.extend r)) ≤
        C_bi * yNorm τ T (fun r ↦ V r + q.extend r) ^ 2 := by
      have h1 := yNorm_of_pointwise_mul_aux (by positivity : 0 ≤ C_bi / 2)
        (hsum_c q) (hsum_c q) (hN_c q) fun r _ ↦ norm_iOpNonlin_le N hN hℓ0 hℓ1 (hbi N hN) _
      exact h1.trans_eq (by ring)
    have hdu : yNorm τ T (duhamelInt β γ 1 τ
        (fun r ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + q.extend r))) ≤
        C_I * (yNorm τ T V + R) ^ 2 := by
      calc _ ≤ C_D * l2NormIcc τ T (fun r ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + q.extend r)) :=
            yNorm_duhamelInt_le hγ hT (hN_c q)
        _ ≤ C_D * (C_bi * yNorm τ T (fun r ↦ V r + q.extend r) ^ 2) :=
            mul_le_mul_of_nonneg_left ((l2NormIcc_le_yNorm _ _ _).trans hNy) hCD_pos.le
        _ ≤ C_I * (yNorm τ T V + R) ^ 2 := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (yNorm_nonneg _ _ _) hsum_le 2) hCI_pos.le
    exact ((yNorm_sub_le (continuousOn_semigroup_sub Z₀)
      (duhamelInt_continuousOn hT (hN_c q))).trans
      (add_le_add (yNorm_semigroup_le hγ τ hT Z₀) hdu)).trans hself
  have hcw : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict Φ s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (Φ x.1) (Φ y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
    have hx : ‖x.1‖ ≤ R := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using x.2
    have hy : ‖y.1‖ ≤ R := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using y.2
    have hext : ∀ t ∈ Set.Icc τ (τ + T), (Φ x.1 - Φ y.1).extend t =
        duhamelInt β γ 1 τ (fun r ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + y.1.extend r) -
          iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + x.1.extend r)) t := fun t ht ↦ by
      rw [YSpace.extend_of_mem _ ht, YSpace.toContinuousMap_sub, ContinuousMap.sub_apply]
      dsimp only [Φ]; rw [YSpace.ofContinuousOn_apply, YSpace.ofContinuousOn_apply]
      dsimp only [ΦFun]
      rw [sub_sub_sub_cancel_left, ← duhamelInt_sub ht.1
        ((hN_c y.1).mono (Set.Icc_subset_Icc_right ht.2))
        ((hN_c x.1).mono (Set.Icc_subset_Icc_right ht.2))]
    rw [dist_eq_norm, dist_eq_norm, YSpace.norm_eq, yNorm_congr hext,
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have hdiff_c : ContinuousOn (fun r ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + y.1.extend r) -
        iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + x.1.extend r)) (Set.Icc τ (τ + T)) :=
      (hN_c y.1).sub (hN_c x.1)
    have hadd_c : ContinuousOn (fun r ↦ (V r + y.1.extend r) + (V r + x.1.extend r))
        (Set.Icc τ (τ + T)) := (hsum_c y.1).add (hsum_c x.1)
    have hsub_c : ContinuousOn (fun r ↦ (V r + y.1.extend r) - (V r + x.1.extend r))
        (Set.Icc τ (τ + T)) := (hsum_c y.1).sub (hsum_c x.1)
    have hdu := yNorm_duhamelInt_le (β := β) (γ := γ) hγ hT hdiff_c
    have hmul := yNorm_of_pointwise_mul_aux (by positivity : 0 ≤ C_bi / 2)
      hadd_c hsub_c hdiff_c fun r _ ↦ norm_iOpNonlin_sub_le N hN hℓ0 hℓ1 (hbi N hN) _ _
    have hadd_le : yNorm τ T (fun r ↦ (V r + y.1.extend r) + (V r + x.1.extend r)) ≤
        2 * (yNorm τ T V + R) := by
      have h1 := yNorm_add_le (hsum_c y.1) (hsum_c x.1)
      have h2 : yNorm τ T (fun r ↦ V r + y.1.extend r) ≤ yNorm τ T V + R :=
        (yNorm_add_le hV_c y.1.continuousOn_extend).trans
          (add_le_add le_rfl (by rw [← YSpace.norm_eq y.1]; exact hy))
      have h3 : yNorm τ T (fun r ↦ V r + x.1.extend r) ≤ yNorm τ T V + R :=
        (yNorm_add_le hV_c x.1.continuousOn_extend).trans
          (add_le_add le_rfl (by rw [← YSpace.norm_eq x.1]; exact hx))
      linarith
    have hsub_eq : yNorm τ T (fun r ↦ (V r + y.1.extend r) - (V r + x.1.extend r)) =
        ‖x.1 - y.1‖ := by
      rw [norm_sub_rev, YSpace.norm_eq]
      exact yNorm_congr fun r hr ↦ by
        rw [add_sub_add_left_eq_sub, YSpace.extend_of_mem y.1 hr, YSpace.extend_of_mem x.1 hr,
          YSpace.extend_of_mem (y.1 - x.1) hr, YSpace.toContinuousMap_sub, ContinuousMap.sub_apply]
    rw [hsub_eq] at hmul
    calc yNorm τ T (duhamelInt β γ 1 τ (fun r ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + y.1.extend r) -
            iOpNonlin N hN ℓ hℓ0 hℓ1 (V r + x.1.extend r)))
        ≤ C_D * (2 * (C_bi / 2) *
            yNorm τ T (fun r ↦ (V r + y.1.extend r) + (V r + x.1.extend r)) * ‖x.1 - y.1‖) :=
          hdu.trans (mul_le_mul_of_nonneg_left ((l2NormIcc_le_yNorm _ _ _).trans hmul) hCD_pos.le)
      _ ≤ C_D * (C_bi * (2 * (yNorm τ T V + R)) * ‖x.1 - y.1‖) := by
          have : 2 * (C_bi / 2) = C_bi := by ring
          rw [this]; gcongr
      _ = (2 * C_I * (yNorm τ T V + R)) * ‖x.1 - y.1‖ := by dsimp only [C_I]; ring
      _ ≤ (1 / 2) * ‖x.1 - y.1‖ := mul_le_mul_of_nonneg_right hcontr (norm_nonneg _)
  obtain ⟨q, hqs, hfix, _, _⟩ := hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmap (Metric.mem_closedBall_self hR) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hqs
  let z : ℝ → HPerZero ℓ := fun t ↦ e.symm (q.extend t)
  have hz_c : ContinuousOn z (Set.Icc τ (τ + T)) := e.symm.continuous.comp_continuousOn
    q.continuousOn_extend
  have hIz : ∀ t : ℝ, iOpZero N hN ℓ hℓ0 hℓ1 (z t) = q.extend t :=
    fun t ↦ iOpZero_symm_apply N hN ℓ hℓ0 hℓ1 (q.extend t)
  have hz_sol : IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z := by
    refine (isRemainderMildSolOn_iff ..).2 ⟨hz_c, fun t ht ↦ ?_⟩
    have hqt := congrArg (fun u : YSpace τ T (HPerZero 1) ↦ u.toContinuousMap ⟨t, ht⟩) hfix.symm
    rw [YSpace.ofContinuousOn_apply] at hqt
    have hqeq : q.extend t = bbmSemigroupOp β γ 1 (t - τ) Z₀ -
        duhamelInt β γ 1 τ (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + q.extend s)) t := by
      rw [YSpace.extend_of_mem q ht]; exact hqt
    have hnonlin_c : ContinuousOn
        (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s + z s)) (Set.Icc τ t) :=
      continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0)
        ((hv.add hz_c).mono (Set.Icc_subset_Icc_right ht.2))
    apply e.injective
    rw [iOpZeroEquiv_apply, iOpZeroEquiv_apply, hIz, hqeq, map_sub, iOpZero_comm_bbmSemigroupOp,
      iOpZero_duhamelInt N hN β γ ℓ hℓ0 hℓ1 ht.1 hnonlin_c]
    congr 1
    exact duhamelInt_congr ht.1 fun s _ ↦ by
      rw [← iOpNonlin_apply_iOpZero, map_add, hIz]
  refine ⟨z, hz_sol, fun z' hz' ↦ isRemainderMildSolOn_unique hT hv hz' hz_sol, ?_⟩
  rw [yNorm_congr fun t _ ↦ hIz t, ← YSpace.norm_eq q]; exact hqs

/-- Repaired Lemma 5.3: $N$-uniform local remainder estimates in
the $I_N$-space $Y^1_{\tau,T}$ for $0 \le \ell \le 1$, $\gamma > \max(0, -\beta / (4\pi^2))$, and
$T > 0$, both on $[0, T]$ with zero initial remainder and on shifted windows $[\tau, \tau + T]$
with arbitrary small initial remainder $z_0$. -/
theorem lemma5_3_iOp_remainder {β γ ℓ T : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ η > 0, ∃ C > 0, ∃ K > 0,
      (∀ (N : ℝ) (hN : 1 ≤ N) (v : ℝ → HPerZero ℓ),
        ContinuousOn v (Set.Icc 0 T) →
        yNorm 0 T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) ≤ η →
          ∃ z : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ0 β γ 0 T 0 v z ∧
            (∀ z', IsRemainderMildSolOn hℓ0 β γ 0 T 0 v z' → ∀ t ∈ Set.Icc 0 T, z' t = z t) ∧
            yNorm 0 T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)) ≤
              C * yNorm 0 T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s))) ∧
      (∀ (N : ℝ) (hN : 1 ≤ N) (τ : ℝ), 0 ≤ τ → ∀ (z₀ : HPerZero ℓ) (v : ℝ → HPerZero ℓ),
        ContinuousOn v (Set.Icc τ (τ + T)) →
        ‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ + yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) ≤ η →
          ∃ z : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z ∧
            (∀ z', IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z' →
              ∀ t ∈ Set.Icc τ (τ + T), z' t = z t) ∧
            yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)) ≤
              K * (‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ +
                yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)))) := by
  obtain ⟨C_bi, hCbi_pos, hbi⟩ := lemma5_1_bilinear hℓ0 hℓ1
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_gt : 1 < C_S := bbmSemigroupConst_gt_one hγ
  set C_I : ℝ := (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi
  have hCI_pos : 0 < C_I := by dsimp only [C_I]; positivity
  set K : ℝ := 2 * C_S
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have h1K_pos : 0 < 1 + K := by linarith
  set η : ℝ := min (1 / (8 * C_I))
    (min (C_S / (C_I * (1 + K) ^ 2)) (1 / (4 * C_I * (1 + K))))
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact lt_min (by positivity) (lt_min (div_pos (by linarith) (by positivity)) (by positivity))
  refine ⟨η, hη_pos, 1, zero_lt_one, K, hK_pos,
    fun N hN v hv hsmall ↦ ?_, fun N hN τ _hτ z₀ v hv hsmall ↦ ?_⟩
  · set Vn : ℝ := yNorm 0 T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s))
    have hVn_nn : 0 ≤ Vn := yNorm_nonneg _ _ _
    have hVn_le : Vn ≤ 1 / (8 * C_I) := hsmall.trans (min_le_left _ _)
    have hself : C_S * ‖iOpZero N hN ℓ hℓ0 hℓ1 0‖ + C_I * (Vn + Vn) ^ 2 ≤ Vn := by
      rw [map_zero, norm_zero, mul_zero, zero_add]
      have h1 : 4 * C_I * Vn ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hVn_le (by positivity)).trans_eq
          (by field_simp [hCI_pos.ne']; ring)
      calc C_I * (Vn + Vn) ^ 2 = (4 * C_I * Vn) * Vn := by ring
        _ ≤ (1 / 2) * Vn := mul_le_mul_of_nonneg_right h1 hVn_nn
        _ ≤ Vn := by linarith
    have hcontr : 2 * C_I * (Vn + Vn) ≤ 1 / 2 :=
      (show 2 * C_I * (Vn + Vn) = 4 * C_I * Vn by ring).le.trans <|
        (mul_le_mul_of_nonneg_left hVn_le (by positivity)).trans_eq
          (by field_simp [hCI_pos.ne']; ring)
    obtain ⟨z, hz_sol, hz_uniq, hz_bd⟩ := exists_iOp_remainder_ball hℓ0 hℓ1 hγ hT.le hVn_nn
      hCbi_pos hbi N hN 0 (by rwa [zero_add]) hself hcontr
    exact ⟨z, hz_sol, fun z' hz' t ht ↦ hz_uniq z' hz' t (by rwa [zero_add]), by rwa [one_mul]⟩
  · set E : ℝ := ‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ +
      yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s))
    have hE_nn : 0 ≤ E := add_nonneg (norm_nonneg _) (yNorm_nonneg _ _ _)
    set R : ℝ := K * E
    have hR_nn : 0 ≤ R := mul_nonneg hK_pos.le hE_nn
    have hE1 : E ≤ C_S / (C_I * (1 + K) ^ 2) :=
      (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hE2 : E ≤ 1 / (4 * C_I * (1 + K)) :=
      (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hself : C_S * ‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ +
        C_I * (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R) ^ 2 ≤ R := by
      have h1 : C_S * ‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ ≤ C_S * E :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (yNorm_nonneg _ _ _)) (by linarith)
      have h2 : C_I * (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R) ^ 2 ≤ C_S * E := by
        have hsum : yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R ≤ (1 + K) * E := by
          dsimp only [R, E]; linarith [norm_nonneg (iOpZero N hN ℓ hℓ0 hℓ1 z₀)]
        calc C_I * (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R) ^ 2
            ≤ C_I * ((1 + K) * E) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (add_nonneg (yNorm_nonneg _ _ _) hR_nn) hsum 2) hCI_pos.le
          _ = (C_I * (1 + K) ^ 2 * E) * E := by ring
          _ ≤ (C_I * (1 + K) ^ 2 * (C_S / (C_I * (1 + K) ^ 2))) * E :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 (by positivity)) hE_nn
          _ = C_S * E := by field_simp [hCI_pos.ne', h1K_pos.ne']
      dsimp only [R, K]; linarith
    have hcontr : 2 * C_I * (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R) ≤ 1 / 2 := by
      have hsum : yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R ≤ (1 + K) * E := by
        dsimp only [R, E]; linarith [norm_nonneg (iOpZero N hN ℓ hℓ0 hℓ1 z₀)]
      calc 2 * C_I * (yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) + R)
          ≤ 2 * C_I * ((1 + K) * E) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 2 * C_I * ((1 + K) * (1 / (4 * C_I * (1 + K)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE2 h1K_pos.le) (by positivity)
        _ = 1 / 2 := by field_simp [hCI_pos.ne', h1K_pos.ne']; ring
    exact exists_iOp_remainder_ball hℓ0 hℓ1 hγ hT.le hR_nn hCbi_pos hbi N hN z₀ hv hself hcontr

private theorem lemma5_4_grid_step {β γ ℓ T C_bi η₅₃ K C₀ M_v : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T)
    (hCbi_pos : 0 < C_bi) (hK_pos : 0 < K) (hMv_nn : 0 ≤ M_v)
    (hbi : ∀ (N : ℝ) (hN : 1 ≤ N) (u v : HPer ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 u v‖ ≤ C_bi * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖)
    (h53 : ∀ (N : ℝ) (hN : 1 ≤ N) (τ : ℝ), 0 ≤ τ → ∀ (z₀ : HPerZero ℓ) (v : ℝ → HPerZero ℓ),
      ContinuousOn v (Set.Icc τ (τ + T)) →
      ‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ + yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) ≤ η₅₃ →
        ∃ z : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z ∧
          (∀ z', IsRemainderMildSolOn hℓ0 β γ τ T z₀ v z' →
            ∀ t ∈ Set.Icc τ (τ + T), z' t = z t) ∧
          yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)) ≤
            K * (‖iOpZero N hN ℓ hℓ0 hℓ1 z₀‖ +
              yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s))))
    (N : ℝ) (hN : 1 ≤ N) {v : ℝ → HPerZero ℓ} (hv : ContinuousOn v (Set.Ici 0))
    (hv_bd : ∀ t : ℝ, 0 ≤ t → yNorm t T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) ≤ M_v)
    (hMv_η₅₃ : 2 * M_v ≤ η₅₃) (hC₀Mv : C₀ * M_v ≤ 1)
    (hquad_contr : 2 * ((1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi) *
      K ^ 2 * (C₀ * M_v ^ 2) ≤ (1 + Real.exp (-bbmDecayRate β γ * T)) / 2 -
        Real.exp (-bbmDecayRate β γ * T))
    (hξ_eq : ((1 + Real.exp (-bbmDecayRate β γ * T)) / 2) * C₀ +
      2 * ((1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi) * (1 + K) ^ 2 =
        C₀)
    (k : ℕ) (Z₀ : HPerZero 1) (hZ₀ : ‖Z₀‖ ≤ C₀ * M_v ^ 2) :
    let C_I := (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi
    let C_grid := bbmSemigroupConst β γ * C₀ + 2 * C_I * (1 + 2 * K) ^ 2
    let V := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)
    ∃ Z_loc : ℝ → HPerZero 1,
      ContinuousOn Z_loc (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) ∧
      (∀ t ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T),
        Z_loc t = bbmSemigroupOp β γ 1 (t - (k : ℝ) * T) Z₀ +
          duhamelInt β γ 1 ((k : ℝ) * T)
            (fun s ↦ -iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s)) t) ∧
      yNorm ((k : ℝ) * T) T Z_loc ≤ C_grid * M_v ^ 2 ∧
      ‖Z_loc (((k + 1 : ℕ) : ℝ) * T)‖ ≤ C₀ * M_v ^ 2 ∧
      (Z₀.IsReal → False →
        ∀ t ∈ Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T), (Z_loc t).IsReal) := by
  intro C_I C_grid V
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set C_D : ℝ := 1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ
  have hCD_pos : 0 < C_D := by dsimp only [C_D]; positivity
  have hCI_pos : 0 < C_I := mul_pos hCD_pos hCbi_pos
  have hCS_pos : 0 < bbmSemigroupConst β γ := by linarith [bbmSemigroupConst_gt_one hγ]
  have hkT : 0 ≤ (k : ℝ) * T := by positivity
  have hgrid_end : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
  have hV_c : ContinuousOn V (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
    (iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn (hv.mono fun _ hs ↦ hkT.trans hs.1)
  have hZ₀_le_Mv : ‖Z₀‖ ≤ M_v :=
    hZ₀.trans <| (show C₀ * M_v ^ 2 = (C₀ * M_v) * M_v by ring).le.trans <|
      (mul_le_mul_of_nonneg_right hC₀Mv hMv_nn).trans_eq (one_mul M_v)
  have hV_k : yNorm ((k : ℝ) * T) T V ≤ M_v := hv_bd ((k : ℝ) * T) hkT
  have hE_le : ‖iOpZero N hN ℓ hℓ0 hℓ1 (e.symm Z₀)‖ + yNorm ((k : ℝ) * T) T V ≤ η₅₃ := by
    rw [iOpZero_symm_apply]; linarith
  have hv_kc : ContinuousOn v (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
    hv.mono fun _ hs ↦ hkT.trans hs.1
  obtain ⟨z_loc, hz_sol, _, hIz_bd⟩ := h53 N hN ((k : ℝ) * T) hkT (e.symm Z₀) v hv_kc hE_le
  obtain ⟨hzloc_c, hzloc_eq⟩ := (isRemainderMildSolOn_iff ..).1 hz_sol
  let Z_loc : ℝ → HPerZero 1 := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z_loc s)
  have hZloc_c : ContinuousOn Z_loc (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
    (iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn hzloc_c
  have hZloc_eq : ∀ t ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T),
      Z_loc t = bbmSemigroupOp β γ 1 (t - (k : ℝ) * T) Z₀ -
        duhamelInt β γ 1 ((k : ℝ) * T)
          (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s)) t := fun t ht ↦ by
    dsimp only [Z_loc]
    have hnonlin_c : ContinuousOn
        (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s + z_loc s))
        (Set.Icc ((k : ℝ) * T) t) :=
      continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0)
        ((hv_kc.add hzloc_c).mono (Set.Icc_subset_Icc_right ht.2))
    rw [hzloc_eq t ht, map_sub, iOpZero_comm_bbmSemigroupOp, iOpZero_symm_apply,
      iOpZero_duhamelInt N hN β γ ℓ hℓ0 hℓ1 ht.1 hnonlin_c]
    congr 1
    exact duhamelInt_congr ht.1 fun s _ ↦ by
      rw [← iOpNonlin_apply_iOpZero, map_add]
  have hVloc_c : ContinuousOn (fun s ↦ V s + Z_loc s)
      (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) := hV_c.add hZloc_c
  have hN_c : ContinuousOn (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s))
      (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
    (continuous_iOpNonlin N hN ℓ hℓ0 hℓ1).comp_continuousOn hVloc_c
  have hZloc_bd : yNorm ((k : ℝ) * T) T Z_loc ≤ K * (‖Z₀‖ + M_v) := by
    rw [iOpZero_symm_apply] at hIz_bd
    exact hIz_bd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hV_k) hK_pos.le)
  have hsum_bd : yNorm ((k : ℝ) * T) T (fun s ↦ V s + Z_loc s) ≤
      K * ‖Z₀‖ + (1 + K) * M_v := by
    have htri := yNorm_add_le hV_c hZloc_c
    linarith
  have hN_y : yNorm ((k : ℝ) * T) T (duhamelInt β γ 1 ((k : ℝ) * T)
      (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s))) ≤
      2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2 := by
    have h1 := yNorm_duhamelInt_le (β := β) (γ := γ) hγ hT.le hN_c
    have h2 := yNorm_of_pointwise_mul_aux (by positivity : 0 ≤ C_bi / 2)
      hVloc_c hVloc_c hN_c fun r _ ↦ norm_iOpNonlin_le N hN hℓ0 hℓ1 (hbi N hN) _
    have hsq : (K * ‖Z₀‖ + (1 + K) * M_v) ^ 2 ≤
        2 * (K ^ 2 * ‖Z₀‖ ^ 2 + (1 + K) ^ 2 * M_v ^ 2) := by
      nlinarith [sq_nonneg (K * ‖Z₀‖ - (1 + K) * M_v)]
    calc _ ≤ C_D * (C_bi * yNorm ((k : ℝ) * T) T (fun s ↦ V s + Z_loc s) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left ((l2NormIcc_le_yNorm _ _ _).trans
            (h2.trans_eq (by ring))) hCD_pos.le)
      _ ≤ C_I * (K * ‖Z₀‖ + (1 + K) * M_v) ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (yNorm_nonneg _ _ _) hsum_bd 2) hCI_pos.le
      _ ≤ C_I * (2 * (K ^ 2 * ‖Z₀‖ ^ 2 + (1 + K) ^ 2 * M_v ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hCI_pos.le
      _ = 2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2 := by ring
  have hc2 := duhamelInt_continuousOn (β := β) (γ := γ) hT.le hN_c
  have hy_grid : yNorm ((k : ℝ) * T) T Z_loc ≤ C_grid * M_v ^ 2 := by
    rw [yNorm_congr hZloc_eq]
    have htri := (yNorm_sub_le (continuousOn_semigroup_sub Z₀) hc2).trans
      (add_le_add (yNorm_semigroup_le hγ ((k : ℝ) * T) hT.le Z₀) hN_y)
    have h1 : bbmSemigroupConst β γ * ‖Z₀‖ ≤ bbmSemigroupConst β γ * (C₀ * M_v ^ 2) :=
      mul_le_mul_of_nonneg_left hZ₀ hCS_pos.le
    have h2 : 2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 ≤ 2 * C_I * K ^ 2 * M_v ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ₀_le_Mv 2) (by positivity)
    have h4 : 2 * C_I * K ^ 2 * M_v ^ 2 + 2 * C_I * (1 + K) ^ 2 * M_v ^ 2 ≤
        2 * C_I * (1 + 2 * K) ^ 2 * M_v ^ 2 := by
      have h3 : K ^ 2 + (1 + K) ^ 2 ≤ (1 + 2 * K) ^ 2 := by nlinarith
      calc 2 * C_I * K ^ 2 * M_v ^ 2 + 2 * C_I * (1 + K) ^ 2 * M_v ^ 2
          = (2 * C_I * M_v ^ 2) * (K ^ 2 + (1 + K) ^ 2) := by ring
        _ ≤ (2 * C_I * M_v ^ 2) * (1 + 2 * K) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * C_I * (1 + 2 * K) ^ 2 * M_v ^ 2 := by ring
    dsimp only [C_grid]; linarith
  have hend : ‖Z_loc (((k + 1 : ℕ) : ℝ) * T)‖ ≤ C₀ * M_v ^ 2 := by
    set eT : ℝ := Real.exp (-bbmDecayRate β γ * T)
    set ξ : ℝ := (1 + eT) / 2
    have hξ_nn : 0 ≤ ξ := by dsimp only [ξ, eT]; positivity
    have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := by
      rw [hgrid_end]; exact ⟨by linarith, le_rfl⟩
    rw [hZloc_eq _ hmem, show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by linarith]
    have h1 : ‖bbmSemigroupOp β γ 1 T Z₀‖ ≤ eT * ‖Z₀‖ :=
      norm_bbmSemigroupOp_apply_le β γ 1 hT.le Z₀
    have h2 : ‖duhamelInt β γ 1 ((k : ℝ) * T)
        (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s)) (((k + 1 : ℕ) : ℝ) * T)‖ ≤
        2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2 :=
      (norm_le_yNorm hc2 hmem).trans hN_y
    have h3 : 2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 ≤ (ξ - eT) * ‖Z₀‖ :=
      (show 2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 = (2 * C_I * K ^ 2 * ‖Z₀‖) * ‖Z₀‖ by ring).le.trans <|
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hZ₀ (by positivity)).trans hquad_contr) (norm_nonneg _)
    have h5 : ξ * ‖Z₀‖ ≤ ξ * (C₀ * M_v ^ 2) := mul_le_mul_of_nonneg_left hZ₀ hξ_nn
    have h6 : ξ * (C₀ * M_v ^ 2) + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2 = C₀ * M_v ^ 2 := by
      calc _ = (ξ * C₀ + 2 * C_I * (1 + K) ^ 2) * M_v ^ 2 := by ring
        _ = C₀ * M_v ^ 2 := by rw [hξ_eq]
    calc ‖bbmSemigroupOp β γ 1 T Z₀ - duhamelInt β γ 1 ((k : ℝ) * T)
            (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s)) (((k + 1 : ℕ) : ℝ) * T)‖
        ≤ ‖bbmSemigroupOp β γ 1 T Z₀‖ + ‖duhamelInt β γ 1 ((k : ℝ) * T)
            (fun s ↦ iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z_loc s)) (((k + 1 : ℕ) : ℝ) * T)‖ :=
          norm_sub_le _ _
      _ ≤ eT * ‖Z₀‖ + (2 * C_I * K ^ 2 * ‖Z₀‖ ^ 2 + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2) :=
          add_le_add h1 h2
      _ ≤ eT * ‖Z₀‖ + ((ξ - eT) * ‖Z₀‖ + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2) :=
          add_le_add le_rfl (add_le_add h3 le_rfl)
      _ = ξ * ‖Z₀‖ + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2 := by ring
      _ ≤ ξ * (C₀ * M_v ^ 2) + (2 * C_I * (1 + K) ^ 2) * M_v ^ 2 := add_le_add h5 le_rfl
      _ = C₀ * M_v ^ 2 := h6
  exact ⟨Z_loc, hZloc_c, fun t ht ↦ by rw [duhamelInt_neg, ← sub_eq_add_neg]; exact hZloc_eq t ht,
    hy_grid, hend, fun _ hFalse _ _ ↦ False.elim hFalse⟩

/-- Repaired Lemma 5.4: $N$-uniform global remainder existence and space-time
estimate in $Y^1_{\tau,T}$ under uniform smallness of $\sup_{t \ge 0} \|I_N v\|_{Y^1_{t,T}}$. -/
theorem lemma5_4_iOp_global_remainder {β γ ℓ T : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ δ' > 0, ∃ C > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (v : ℝ → HPerZero ℓ) (M_v : ℝ),
      0 ≤ M_v → M_v ≤ δ' → ContinuousOn v (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → yNorm t T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)) ≤ M_v) →
        ∃ z : ℝ → HPerZero ℓ, IsRemainderMildSol hℓ0 β γ v z ∧
          (∀ z', IsRemainderMildSol hℓ0 β γ v z' → ∀ t : ℝ, 0 ≤ t → z' t = z t) ∧
          (∀ τ : ℝ, 0 ≤ τ →
            yNorm τ T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)) ≤ C * M_v) := by
  obtain ⟨C_bi, hCbi_pos, hbi⟩ := lemma5_1_bilinear hℓ0 hℓ1
  obtain ⟨η₅₃, hη₅₃_pos, _, _, K, hK_pos, _, h53⟩ := lemma5_3_iOp_remainder hℓ0 hℓ1 hγ hT
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set eT : ℝ := Real.exp (-bbmDecayRate β γ * T)
  have heT_lt1 : eT < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set ξ : ℝ := (1 + eT) / 2
  have h1_sub_ξ : 0 < 1 - ξ := by dsimp only [ξ]; linarith
  have heT_lt_ξ : 0 < ξ - eT := by dsimp only [ξ]; linarith
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_pos : 0 < C_S := by linarith [bbmSemigroupConst_gt_one hγ]
  set C_I : ℝ := (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * C_bi
  have hCI_pos : 0 < C_I := by dsimp only [C_I]; positivity
  set A₂ : ℝ := 2 * C_I * (1 + K) ^ 2
  set C₀ : ℝ := A₂ / (1 - ξ)
  have hC₀_pos : 0 < C₀ := div_pos (by dsimp only [A₂]; positivity) h1_sub_ξ
  set C_grid : ℝ := C_S * C₀ + 2 * C_I * (1 + 2 * K) ^ 2
  have hCgrid_pos : 0 < C_grid := by dsimp only [C_grid]; positivity
  set δ' : ℝ := min (min 1 (min (η₅₃ / 2) (1 / C₀)))
    ((ξ - eT) / (2 * C_I * K ^ 2 * C₀))
  have hδ'_pos : 0 < δ' := by
    dsimp only [δ']
    exact lt_min (lt_min zero_lt_one (lt_min (half_pos hη₅₃_pos) (by positivity)))
      (div_pos heT_lt_ξ (by positivity))
  refine ⟨δ', hδ'_pos, 3 * C_grid, by positivity,
    fun N hN v M_v hMv_nn hMv_le hv hv_bd ↦ ?_⟩
  let e := iOpZeroEquiv N hN ℓ hℓ0 hℓ1
  let V : ℝ → HPerZero 1 := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (v s)
  have hV_c : ContinuousOn V (Set.Ici 0) :=
    (iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn hv
  have hMv_le1 : M_v ≤ 1 := (hMv_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hMv_η₅₃ : 2 * M_v ≤ η₅₃ := by
    linarith [((hMv_le.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)]
  have hC₀Mv : C₀ * M_v ≤ 1 :=
    (mul_le_mul_of_nonneg_left (((hMv_le.trans (min_le_left _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)) hC₀_pos.le).trans_eq (mul_one_div_cancel hC₀_pos.ne')
  have hquad_contr : 2 * C_I * K ^ 2 * (C₀ * M_v ^ 2) ≤ ξ - eT := by
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith : M_v ^ 2 ≤ M_v)
      (show 0 ≤ 2 * C_I * K ^ 2 * C₀ by positivity)
    have h2 : (2 * C_I * K ^ 2 * C₀) * M_v ≤ ξ - eT :=
      (mul_le_mul_of_nonneg_left (hMv_le.trans (min_le_right _ _)) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    calc 2 * C_I * K ^ 2 * (C₀ * M_v ^ 2) = (2 * C_I * K ^ 2 * C₀) * M_v ^ 2 := by ring
      _ ≤ (2 * C_I * K ^ 2 * C₀) * M_v := h1
      _ ≤ ξ - eT := h2
  have hξ_eq : ξ * C₀ + A₂ = C₀ := by
    dsimp only [C₀]; field_simp [h1_sub_ξ.ne']; ring
  have hG_cont : ∀ {a b : ℝ} {Z : ℝ → HPerZero 1}, 0 ≤ a → ContinuousOn Z (Set.Icc a b) →
      ContinuousOn (fun s ↦ -iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Z s)) (Set.Icc a b) :=
    fun {a b Z} ha hZ ↦ by
      have hV_sub : ContinuousOn V (Set.Icc a b) := hV_c.mono fun _ hs ↦ ha.trans hs.1
      exact ((continuous_iOpNonlin N hN ℓ hℓ0 hℓ1).comp_continuousOn (hV_sub.add hZ)).neg
  obtain ⟨Z, hZ_c, hZ_eq, hZ_y_all, _⟩ := stitch_grid_duhamel (β := β) (γ := γ) (ℓ := 1)
    (B := C_grid * M_v ^ 2) hT (by positivity) (fun Z₀ ↦ ‖Z₀‖ ≤ C₀ * M_v ^ 2)
    False 0 (by rw [norm_zero]; positivity)
    (fun s Zs ↦ -iOpNonlin N hN ℓ hℓ0 hℓ1 (V s + Zs)) hG_cont fun k Z₀ hZ₀ ↦
      lemma5_4_grid_step hℓ0 hℓ1 hγ hT hCbi_pos hK_pos hMv_nn hbi h53 N hN hv hv_bd
        hMv_η₅₃ hC₀Mv hquad_contr hξ_eq k Z₀ hZ₀
  let z : ℝ → HPerZero ℓ := fun t ↦ e.symm (Z t)
  have hz_c : ContinuousOn z (Set.Ici 0) := e.symm.continuous.comp_continuousOn hZ_c
  have hIz : ∀ t : ℝ, iOpZero N hN ℓ hℓ0 hℓ1 (z t) = Z t :=
    fun t ↦ iOpZero_symm_apply N hN ℓ hℓ0 hℓ1 (Z t)
  have hz_sol : IsRemainderMildSol hℓ0 β γ v z := by
    refine (isRemainderMildSol_iff ..).2 ⟨hz_c, fun t ht ↦ ?_⟩
    have hnonlin_c : ContinuousOn
        (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s + z s)) (Set.Icc 0 t) :=
      continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0)
        ((hv.add hz_c).mono fun _ hs ↦ hs.1)
    apply e.injective
    rw [iOpZeroEquiv_apply, iOpZeroEquiv_apply, hIz, map_neg,
      iOpZero_duhamelInt N hN β γ ℓ hℓ0 hℓ1 ht hnonlin_c]
    have hZt := hZ_eq t ht
    rw [map_zero, zero_add, duhamelInt_neg] at hZt
    rw [hZt]; congr 1
    exact duhamelInt_congr ht fun s _ ↦ by
      rw [← iOpNonlin_apply_iOpZero, map_add, hIz]
  refine ⟨z, hz_sol, fun z' hz' ↦ isRemainderMildSol_unique hv hz' hz_sol, fun τ hτ ↦ ?_⟩
  rw [yNorm_congr fun t _ ↦ hIz t]
  exact (hZ_y_all τ hτ).trans <| by
    have hsq : M_v ^ 2 ≤ M_v := by nlinarith
    calc 3 * (C_grid * M_v ^ 2) = (3 * C_grid) * M_v ^ 2 := by ring
      _ ≤ (3 * C_grid) * M_v := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 3 * C_grid * M_v := by ring

/-- Repaired Lemma 5.5: for $0 \le \ell \le 1$,
$\gamma > \max(0, -\beta / (4\pi^2))$, and $T > 0$, under uniform smallness
$\sup_{t \ge 0} \|a\|_{Y^\ell_{t,T}} \le \eta$ (sharply repairing the refuted mere-boundedness
hypothesis), every linearized mild solution $w$ and its smoothing $I_N w$ decay exponentially in
$Y^\ell_{\tau,T}$ and $Y^1_{\tau,T}$. -/
theorem lemma5_5_linearized_iOp_decay {β γ ℓ T : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ η > 0, ∃ C > 0, ∃ γ₀ > 0, ∀ (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ),
      ContinuousOn a (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → yNorm t T a ≤ η) →
      IsLinearizedBBMMildSol hℓ0 β γ ψ a w →
        (∀ τ : ℝ, 0 ≤ τ → yNorm τ T w ≤ C * Real.exp (-2 * γ₀ * τ) * ‖ψ‖) ∧
        (∀ (N : ℝ) (hN : 1 ≤ N) (τ : ℝ), 0 ≤ τ →
          yNorm τ T (fun t ↦ iOpZero N hN ℓ hℓ0 hℓ1 (w t)) ≤
            C * Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) *
              Real.exp (-2 * γ₀ * τ) * ‖ψ‖) := by
  obtain ⟨η, hη_pos, C, hC_pos, ρ, hρ_pos, hdec⟩ := linearizedBBM_exp_decay hℓ0 hγ hT
  refine ⟨η, hη_pos, C, hC_pos, ρ / 2, half_pos hρ_pos, fun ψ a w ha ha_bd hw ↦ ?_⟩
  have hw_c : ContinuousOn w (Set.Ici 0) := ((isLinearizedBBMMildSol_iff ..).1 hw).1
  have h2γ : -2 * (ρ / 2) = -ρ := by ring
  obtain ⟨_, hy_dec⟩ := hdec ψ a w ha ha_bd hw
  refine ⟨fun τ hτ ↦ by rw [h2γ]; exact hy_dec τ hτ, fun N hN τ hτ ↦ ?_⟩
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hKN_nn : 0 ≤ Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) := by positivity
  have hw_sub : ContinuousOn w (Set.Icc τ (τ + T)) := hw_c.mono fun _ hs ↦ hτ.trans hs.1
  have hsc := yNorm_pointwise_scale_le (τ := τ) (T := T) hKN_nn
    ((iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn hw_sub) hw_sub
    fun r _ ↦ (lemma5_1_norm_equiv_zero N hN ℓ hℓ0 hℓ1 (w r)).2
  calc yNorm τ T (fun t ↦ iOpZero N hN ℓ hℓ0 hℓ1 (w t))
      ≤ (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ)) * yNorm τ T w := hsc
    _ ≤ (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ)) * (C * Real.exp (-ρ * τ) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (hy_dec τ hτ) hKN_nn
    _ = C * Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) *
        Real.exp (-2 * (ρ / 2) * τ) * ‖ψ‖ := by rw [h2γ]; ring

/-- $N$-uniform companion to `lemma5_5_linearized_iOp_decay`: under smallness of
$\sup_{t \ge 0} \|I_N a\|_{Y^1_{t,T}} \le \eta$ (with $\eta, C, \gamma_0 > 0$ independent of
$N \ge 1$), $\|I_N w\|_{Y^1_{\tau,T}} \le C e^{-2\gamma_0 \tau} \|I_N \psi\|_{H^1}$. -/
theorem lemma5_5_linearized_iOp_decay_uniform {β γ ℓ T : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ η > 0, ∃ C > 0, ∃ γ₀ > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (ψ : HPerZero ℓ)
      (a w : ℝ → HPerZero ℓ), ContinuousOn a (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → yNorm t T (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (a s)) ≤ η) →
      IsLinearizedBBMMildSol hℓ0 β γ ψ a w →
        ∀ τ : ℝ, 0 ≤ τ →
          yNorm τ T (fun t ↦ iOpZero N hN ℓ hℓ0 hℓ1 (w t)) ≤
            C * Real.exp (-2 * γ₀ * τ) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ψ‖ := by
  obtain ⟨C_bi, hCbi_pos, hbi⟩ := lemma5_1_bilinear hℓ0 hℓ1
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_gt : 1 < C_S := bbmSemigroupConst_gt_one hγ
  set C_D : ℝ := 1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ
  have hCD_pos : 0 < C_D := by dsimp only [C_D]; positivity
  set C_B : ℝ := 2 * C_D * C_bi
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  set eT : ℝ := Real.exp (-bbmDecayRate β γ * T)
  have heT_lt1 : eT < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set μ : ℝ := (1 + eT) / 2
  have hμ0 : 0 < μ := by dsimp only [μ, eT]; positivity
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  set η : ℝ := min (1 / (2 * C_B)) ((1 - eT) / (4 * C_S * C_B))
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact lt_min (by positivity) (div_pos (by linarith) (by positivity))
  set γ₀ : ℝ := (-Real.log μ / T) / 2
  have hγ₀_pos : 0 < γ₀ := half_pos (div_pos (by linarith [Real.log_neg hμ0 hμ1]) hT)
  set C : ℝ := (2 * C_S) ^ 2 / μ
  refine ⟨η, hη_pos, C, div_pos (by positivity) hμ0, γ₀, hγ₀_pos,
    fun N hN ψ a w ha ha_bd hw ↦ ?_⟩
  have hw_c : ContinuousOn w (Set.Ici 0) := ((isLinearizedBBMMildSol_iff ..).1 hw).1
  let A : ℝ → HPerZero 1 := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (a s)
  let W : ℝ → HPerZero 1 := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (w s)
  have hA_c : ContinuousOn A (Set.Ici 0) :=
    (iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn ha
  have hW_c : ContinuousOn W (Set.Ici 0) :=
    (iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn hw_c
  have hW_eq : ∀ τ : ℝ, 0 ≤ τ → ∀ t ∈ Set.Icc τ (τ + T),
      W t = bbmSemigroupOp β γ 1 (t - τ) (W τ) -
        duhamelInt β γ 1 τ (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1) t :=
    fun τ hτ t ht ↦ by
      dsimp only [W]
      have hon := ((isLinearizedBBMMildSolOn_iff ..).1 (hw.toOn (τ := τ) (T := T) ha hτ)).2
      rw [hon t ht, map_sub, iOpZero_comm_bbmSemigroupOp,
        iOpZero_duhamelInt N hN β γ ℓ hℓ0 hℓ1 ht.1
          (continuousOn_bbmBilin hℓ0 (ha.mono fun _ hs ↦ hτ.trans hs.1)
            (hw_c.mono fun _ hs ↦ hτ.trans hs.1))]
      congr 1; exact duhamelInt_congr ht.1 fun s _ ↦ iOpZero_bbmBilin N hN hℓ0 hℓ1 (a s) (w s)
  have hdu_bd : ∀ τ : ℝ, 0 ≤ τ →
      yNorm τ T (duhamelInt β γ 1 τ (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1)) ≤
        C_B * yNorm τ T A * yNorm τ T W := fun τ hτ ↦ by
    have ha_sub : ContinuousOn a (Set.Icc τ (τ + T)) := ha.mono fun _ hs ↦ hτ.trans hs.1
    have hw_sub : ContinuousOn w (Set.Icc τ (τ + T)) := hw_c.mono fun _ hs ↦ hτ.trans hs.1
    have hA_sub : ContinuousOn A (Set.Icc τ (τ + T)) := hA_c.mono fun _ hs ↦ hτ.trans hs.1
    have hW_sub : ContinuousOn W (Set.Icc τ (τ + T)) := hW_c.mono fun _ hs ↦ hτ.trans hs.1
    have hg_c : ContinuousOn (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1)
        (Set.Icc τ (τ + T)) :=
      (iOpBilin N hN ℓ hℓ0 hℓ1).continuous₂.comp_continuousOn
        ((continuous_subtype_val.comp_continuousOn ha_sub).prodMk
          (continuous_subtype_val.comp_continuousOn hw_sub))
    have hmul := yNorm_of_pointwise_mul_aux hCbi_pos.le hA_sub hW_sub hg_c fun r _ ↦ by
      simpa only [← iOpZero_coe, ← HPerZero.norm_eq] using hbi N hN (a r).1 (w r).1
    exact ((yNorm_duhamelInt_le hγ hT.le hg_c).trans
      (mul_le_mul_of_nonneg_left ((l2NormIcc_le_yNorm _ _ _).trans hmul) hCD_pos.le)).trans_eq
      (by dsimp only [C_B]; ring)
  have hy : ∀ τ : ℝ, 0 ≤ τ → yNorm τ T W ≤ (2 * C_S) * ‖W τ‖ := fun τ hτ ↦ by
    have ha_sub : ContinuousOn a (Set.Icc τ (τ + T)) := ha.mono fun _ hs ↦ hτ.trans hs.1
    have hw_sub : ContinuousOn w (Set.Icc τ (τ + T)) := hw_c.mono fun _ hs ↦ hτ.trans hs.1
    have hg_c : ContinuousOn (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1)
        (Set.Icc τ (τ + T)) :=
      (iOpBilin N hN ℓ hℓ0 hℓ1).continuous₂.comp_continuousOn
        ((continuous_subtype_val.comp_continuousOn ha_sub).prodMk
          (continuous_subtype_val.comp_continuousOn hw_sub))
    have hCa : C_B * yNorm τ T A ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((ha_bd τ hτ).trans (min_le_left _ _)) hCB_pos.le).trans_eq
        (by field_simp [hCB_pos.ne'])
    have hle : yNorm τ T W ≤ C_S * ‖W τ‖ + (1 / 2) * yNorm τ T W := by
      calc yNorm τ T W
          = yNorm τ T (fun t ↦ bbmSemigroupOp β γ 1 (t - τ) (W τ) -
              duhamelInt β γ 1 τ (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1) t) :=
            yNorm_congr (hW_eq τ hτ)
        _ ≤ C_S * ‖W τ‖ + C_B * yNorm τ T A * yNorm τ T W :=
            (yNorm_sub_le (continuousOn_semigroup_sub (W τ))
              (duhamelInt_continuousOn hT.le hg_c)).trans
              (add_le_add (yNorm_semigroup_le hγ τ hT.le (W τ)) (hdu_bd τ hτ))
        _ ≤ C_S * ‖W τ‖ + (1 / 2) * yNorm τ T W :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hCa (yNorm_nonneg _ _ _))
    linarith
  have hstep : ∀ k : ℕ, ‖W (((k + 1 : ℕ) : ℝ) * T)‖ ≤ μ * ‖W ((k : ℝ) * T)‖ := fun k ↦ by
    have hkT : 0 ≤ (k : ℝ) * T := by positivity
    have hgrid : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
    have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := by
      rw [hgrid]; exact ⟨by linarith, le_rfl⟩
    have ha_k : ContinuousOn a (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
      ha.mono fun _ hs ↦ hkT.trans hs.1
    have hw_k : ContinuousOn w (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
      hw_c.mono fun _ hs ↦ hkT.trans hs.1
    have hg_c : ContinuousOn (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1)
        (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
      (iOpBilin N hN ℓ hℓ0 hℓ1).continuous₂.comp_continuousOn
        ((continuous_subtype_val.comp_continuousOn ha_k).prodMk
          (continuous_subtype_val.comp_continuousOn hw_k))
    rw [hW_eq ((k : ℝ) * T) hkT _ hmem, show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by linarith]
    have h1 := norm_bbmSemigroupOp_apply_le β γ 1 hT.le (W ((k : ℝ) * T))
    have h2 : ‖duhamelInt β γ 1 ((k : ℝ) * T)
        (fun s ↦ iOpBilin N hN ℓ hℓ0 hℓ1 (a s).1 (w s).1) (((k + 1 : ℕ) : ℝ) * T)‖ ≤
        C_B * η * ((2 * C_S) * ‖W ((k : ℝ) * T)‖) :=
      ((norm_le_yNorm (duhamelInt_continuousOn hT.le hg_c) hmem).trans (hdu_bd _ hkT)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (ha_bd _ hkT) hCB_pos.le) (hy _ hkT)
          (yNorm_nonneg _ _ _) (by positivity))
    have hcoef : C_B * η * (2 * C_S) ≤ (1 - eT) / 2 := by
      have hη2 : η ≤ (1 - eT) / (4 * C_S * C_B) := min_le_right _ _
      calc C_B * η * (2 * C_S) ≤ C_B * ((1 - eT) / (4 * C_S * C_B)) * (2 * C_S) := by gcongr
        _ = (1 - eT) / 2 := by field_simp [hCB_pos.ne', (show 0 < C_S by linarith).ne']; ring
    exact (norm_sub_le _ _).trans <| by
      dsimp only [μ, eT] at *; nlinarith [norm_nonneg (W ((k : ℝ) * T))]
  obtain ⟨_, _, _, hy_dec⟩ := exp_decay_of_step_bound hT (by linarith : 1 ≤ 2 * C_S) hμ0 hμ1
    hW_c hy hstep
  intro τ hτ
  have h2γ : -2 * γ₀ = -(-Real.log μ / T) := by dsimp only [γ₀]; ring
  have hW0 : W 0 = iOpZero N hN ℓ hℓ0 hℓ1 ψ := by dsimp only [W]; rw [hw.at_zero]
  rw [h2γ, ← hW0]; exact hy_dec τ hτ

end Section5IOperatorLemmas

/-! ### Section 2: Theorem 1.4 and Remark 5.6 Item (2) — Asymptotic Periodicity -/

section AsymptoticPeriodicity

private theorem periodic_add_nat_mul {E : Type*} {θ : ℝ} (hθ : 0 ≤ θ) {f : ℝ → E}
    (hf : ∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → f (t + (n : ℝ) * θ) = f t := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hf (t + (n : ℝ) * θ) (by positivity),
      ih t ht]

private theorem isGenBBMMildSol_shift_periodic {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ θ : ℝ} (hθ : 0 ≤ θ)
    {ϕ : HPerZero ℓ} {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hf : ContinuousOn f (Set.Ici 0)) (hf_per : ∀ t : ℝ, 0 ≤ t → f (t + θ) = f t)
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) (n : ℕ) :
    IsGenBBMMildSol p hp hℓ β γ (u ((n : ℝ) * θ)) f (fun t ↦ u (t + (n : ℝ) * θ)) := by
  obtain ⟨hsh_c, hsh_eq⟩ := (isGenBBMMildSol_iff ..).1 (hu.shift (τ := (n : ℝ) * θ) hf
    (by positivity))
  refine (isGenBBMMildSol_iff ..).2 ⟨hsh_c, fun t ht ↦ ?_⟩
  rw [hsh_eq t ht]; congr 1
  exact duhamelInt_congr ht fun s hs ↦ by rw [periodic_add_nat_mul hθ hf_per n s hs.1]

/-- Remark 5.6 Item (2): asymptotic $\theta$-periodicity for the generalized damped BBM equation
for every integer $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
theorem remark5_6_item2_asymptotic_periodicity (p : ℕ) (hp : 2 ≤ p) {β γ ℓ θ T : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∃ ρ > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
      ‖ϕ‖ + M_f ≤ δ →
        ∃ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
          (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
          (∀ t : ℝ, 0 ≤ t → ‖u (t + θ) - u t‖ ≤ C * Real.exp (-ρ * t) * ‖u θ - ϕ‖) ∧
          (∀ τ : ℝ, 0 ≤ τ →
            yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C * Real.exp (-ρ * τ) * ‖u θ - ϕ‖) ∧
          (∀ τ : ℝ, 0 ≤ τ → yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C * Real.exp (-ρ * τ)) := by
  obtain ⟨δ₁, hδ₁_pos, C₁, hC₁_pos, hwp⟩ := remark5_6_item1_well_posedness p hp hℓ hγ hT
  obtain ⟨η, hη_pos, C, hC_pos, ρ, hρ_pos, hdec⟩ := genBBM_diff_exp_decay p hp hℓ hγ hT
  set δ : ℝ := min δ₁ (min (η / C₁) (1 / (C₁ + 1)))
  refine ⟨δ, by dsimp only [δ]; positivity, C, hC_pos, ρ, hρ_pos,
    fun ϕ f M_f hMf_nn hf hf_per hf_bd hsmall ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_uniq, hu_bd, _⟩ := hwp ϕ f M_f hMf_nn hf hf_bd
    (hsmall.trans (min_le_left _ _))
  have hu_c : ContinuousOn u (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu_sol).1
  have hu_η : ∀ t : ℝ, 0 ≤ t → yNorm t T u ≤ η := fun t ht ↦
    (hu_bd t ht).trans <| (mul_le_mul_of_nonneg_left
      ((hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)) hC₁_pos.le).trans_eq
      (mul_div_cancel₀ _ hC₁_pos.ne')
  have hu_sh_sol : IsGenBBMMildSol p hp hℓ β γ (u θ) f (fun t ↦ u (t + θ)) := by
    simpa only [Nat.cast_one, one_mul] using
      isGenBBMMildSol_shift_periodic hθ.le hf hf_per hu_sol 1
  have hsmall_pair : ∀ t : ℝ, 0 ≤ t → yNorm t T (fun s ↦ u (s + θ)) ≤ η ∧ yNorm t T u ≤ η :=
    fun t ht ↦ ⟨by rw [← yNorm_shift]; exact hu_η (t + θ) (by linarith), hu_η t ht⟩
  obtain ⟨hpt, hy⟩ := hdec (u θ) ϕ f (fun t ↦ u (t + θ)) u hf hu_sh_sol hu_sol hsmall_pair
  simp only [zero_add, hu_sol.at_zero] at hpt hy
  have hdiff_le1 : ‖u θ - ϕ‖ ≤ 1 := by
    have huθ : ‖u θ‖ ≤ C₁ * (‖ϕ‖ + M_f) :=
      (norm_le_yNorm (hu_c.mono fun _ hs ↦ hθ.le.trans hs.1)
        ⟨le_rfl, by linarith⟩).trans (hu_bd θ hθ.le)
    have hϕ_le : ‖ϕ‖ ≤ ‖ϕ‖ + M_f := le_add_of_nonneg_right hMf_nn
    calc ‖u θ - ϕ‖ ≤ ‖u θ‖ + ‖ϕ‖ := norm_sub_le _ _
      _ ≤ (C₁ + 1) * (‖ϕ‖ + M_f) := by linarith
      _ ≤ (C₁ + 1) * (1 / (C₁ + 1)) :=
          mul_le_mul_of_nonneg_left ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _))
            (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  refine ⟨u, hu_sol, hu_uniq, hpt, hy, fun τ hτ ↦ (hy τ hτ).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hdiff_le1 (by positivity)).trans_eq (mul_one _)

/-- Theorem 1.4: asymptotic $\theta$-periodicity of small global damped BBM mild
solutions for all $\ell \ge 0$, $\gamma > \max(0, -\beta / (4\pi^2))$, $\theta > 0$, and $T > 0$,
with $H^{\ell-2}_{\mathrm{per},0}$-valued forcing. -/
theorem theorem1_4_asymptotic_periodicity {β γ ℓ θ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∃ ρ > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
      ‖ϕ‖ + M_f ≤ δ →
        ∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u ∧
          (∀ u', IsBBMMildSol hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
          (∀ t : ℝ, 0 ≤ t → ‖u (t + θ) - u t‖ ≤ C * Real.exp (-ρ * t) * ‖u θ - ϕ‖) ∧
          (∀ τ : ℝ, 0 ≤ τ →
            yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C * Real.exp (-ρ * τ) * ‖u θ - ϕ‖) ∧
          (∀ τ : ℝ, 0 ≤ τ → yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C * Real.exp (-ρ * τ)) :=
  remark5_6_item2_asymptotic_periodicity 2 le_rfl (kimKwakExp_two_le hℓ) hγ hθ hT

/-- Theorem 1.4 stated directly with $H^\ell_{\mathrm{per},0}$-valued forcing
$f$, matching the hypothesis $\|\phi\|_{H^\ell} + \|f\|_{L^\infty([0,\infty); H^\ell)} \le \delta$.
-/
theorem theorem1_4_asymptotic_periodicity_HPer {β γ ℓ θ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∃ ρ > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero ℓ) (M_f : ℝ),
      0 ≤ M_f → ContinuousOn f (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
      ‖ϕ‖ + M_f ≤ δ →
        ∃ u : ℝ → HPerZero ℓ,
          IsBBMMildSol hℓ β γ ϕ
            (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)) u ∧
          (∀ u', IsBBMMildSol hℓ β γ ϕ
              (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)) u' →
            ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
          (∀ t : ℝ, 0 ≤ t → ‖u (t + θ) - u t‖ ≤ C * Real.exp (-ρ * t) * ‖u θ - ϕ‖) ∧
          (∀ τ : ℝ, 0 ≤ τ →
            yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C * Real.exp (-ρ * τ) * ‖u θ - ϕ‖) ∧
          (∀ τ : ℝ, 0 ≤ τ → yNorm τ T (fun t ↦ u (t + θ) - u t) ≤ C * Real.exp (-ρ * τ)) := by
  obtain ⟨δ, hδ_pos, C, hC_pos, ρ, hρ_pos, h14⟩ := theorem1_4_asymptotic_periodicity hℓ hγ hθ hT
  refine ⟨δ, hδ_pos, C, hC_pos, ρ, hρ_pos, fun ϕ f M_f hMf_nn hf hf_per hf_bd hsmall ↦ ?_⟩
  exact h14 ϕ (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)) M_f hMf_nn
    ((HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ)).continuous.comp_continuousOn hf)
    (fun t ht ↦ by rw [hf_per t ht])
    (fun t ht ↦ (HPerZero.norm_inclusion_le _ (f t)).trans (hf_bd t ht)) hsmall

end AsymptoticPeriodicity

/-! ### Section 3: Theorem 1.5 and Remark 5.6 Item (3) — Periodic Solutions & Local Stability -/

section PeriodicSolutionAndStability

private theorem tendsto_exp_neg_mul_zero {C ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-ρ * t)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -ρ * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa only [mul_zero] using h2.const_mul C

/-- Remark 5.6 Item (3): existence, small-ball uniqueness, real-valuedness, and local exponential
stability of a $\theta$-periodic mild solution for the generalized damped BBM equation for every
integer $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
theorem remark5_6_item3_periodic_solution (p : ℕ) (hp : 2 ≤ p) {β γ ℓ θ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) :
    ∃ δ_f > 0, ∃ δ_loc > 0, ∃ C_per > 0, ∃ C_stab > 0, ∃ ρ > 0,
      ∀ (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
        0 ≤ M_f → M_f ≤ δ_f → ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
          ∃ (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
            IsGenBBMMildSol p hp hℓ β γ ϕTilde f uTilde ∧
            (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
            ‖ϕTilde‖ ≤ C_per * M_f ∧
            (∀ t : ℝ, 0 ≤ t → ‖uTilde t‖ ≤ C_per * M_f) ∧
            ((∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
              ϕTilde.IsReal ∧ ∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
            (∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
              IsGenBBMMildSol p hp hℓ β γ ϕ' f u' →
              (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) → ‖ϕ'‖ ≤ δ_loc →
                ∀ t : ℝ, 0 ≤ t → u' t = uTilde t) ∧
            IsLocallyStable (fun u₀ u ↦ IsGenBBMMildSol p hp hℓ β γ u₀ f u) uTilde ∧
            (∀ ϕ : HPerZero ℓ, ‖ϕ‖ ≤ δ_loc →
              (∃ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u) ∧
              ∀ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u →
                ∀ t : ℝ, 0 ≤ t →
                  ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖) ∧
            (∀ ϕ : HPerZero ℓ, ‖ϕ - ϕTilde‖ ≤ δ_loc →
              (∃ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u) ∧
              ∀ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u →
                ∀ t : ℝ, 0 ≤ t →
                  ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖) := by
  obtain ⟨δ₁, hδ₁_pos, C₁, hC₁_pos, hwp⟩ := remark5_6_item1_well_posedness p hp hℓ hγ hθ
  obtain ⟨η, hη_pos, C_d, hCd_pos, ρ, hρ_pos, hdec⟩ := genBBM_diff_exp_decay p hp hℓ hγ hθ
  set δ₀ : ℝ := min δ₁ (η / C₁)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  set δ_f : ℝ := δ₀ / (2 * (C₁ + 1))
  have hδf_pos : 0 < δ_f := by dsimp only [δ_f]; positivity
  set δ_loc : ℝ := δ₀ / 2
  have hδloc_pos : 0 < δ_loc := half_pos hδ₀_pos
  set C_per : ℝ := C₁ * (C₁ + 1)
  have hCper_pos : 0 < C_per := by dsimp only [C_per]; positivity
  refine ⟨δ_f, hδf_pos, δ_loc, hδloc_pos, C_per, hCper_pos, C_d, hCd_pos, ρ, hρ_pos,
    fun f M_f hMf_nn hMf_le hf hf_per hf_bd ↦ ?_⟩
  have hMf_δ₀ : M_f ≤ δ₀ / 2 := by
    have h1 : (C₁ + 1) * M_f ≤ δ₀ / 2 := by
      calc (C₁ + 1) * M_f ≤ (C₁ + 1) * (δ₀ / (2 * (C₁ + 1))) :=
            mul_le_mul_of_nonneg_left hMf_le (by positivity)
        _ = δ₀ / 2 := by field_simp [(show 0 < C₁ + 1 by linarith).ne']
    nlinarith
  have hwp_small : ∀ ϕ : HPerZero ℓ, ‖ϕ‖ + M_f ≤ δ₀ →
      ∃ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
        (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t : ℝ, 0 ≤ t → u' t = u t) ∧
        (∀ τ : ℝ, 0 ≤ τ → yNorm τ θ u ≤ C₁ * (‖ϕ‖ + M_f)) ∧
        (∀ τ : ℝ, 0 ≤ τ → yNorm τ θ u ≤ η) := fun ϕ hϕ ↦ by
    obtain ⟨u, h1, h2, h3, _⟩ := hwp ϕ f M_f hMf_nn hf hf_bd (hϕ.trans (min_le_left _ _))
    exact ⟨u, h1, h2, h3, fun τ hτ ↦ (h3 τ hτ).trans <|
      (mul_le_mul_of_nonneg_left (hϕ.trans (min_le_right _ _)) hC₁_pos.le).trans_eq
        (mul_div_cancel₀ _ hC₁_pos.ne')⟩
  obtain ⟨u₀, hu₀_sol, _, hu₀_bd, hu₀_η⟩ := hwp_small 0 (by rw [norm_zero, zero_add]; linarith)
  have hu₀_c : ContinuousOn u₀ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₀_sol).1
  have hu₀_sh_sol : IsGenBBMMildSol p hp hℓ β γ (u₀ θ) f (fun t ↦ u₀ (t + θ)) := by
    simpa only [Nat.cast_one, one_mul] using
      isGenBBMMildSol_shift_periodic hθ.le hf hf_per hu₀_sol 1
  obtain ⟨hpt_step, _⟩ := hdec (u₀ θ) 0 f (fun t ↦ u₀ (t + θ)) u₀ hf hu₀_sh_sol hu₀_sol
    fun t ht ↦ ⟨by rw [← yNorm_shift]; exact hu₀_η (t + θ) (by linarith), hu₀_η t ht⟩
  simp only [zero_add, hu₀_sol.at_zero, sub_zero] at hpt_step
  let seq : ℕ → HPerZero ℓ := fun k ↦ u₀ ((k : ℝ) * θ)
  have hseq_cauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric (Real.exp (-ρ * θ)) (C_d * ‖u₀ θ‖)
      (Real.exp_lt_one_iff.2 (by nlinarith)) fun k ↦ ?_
    rw [dist_eq_norm']
    have hidx : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    dsimp only [seq]; rw [hidx]
    have hpow : Real.exp (-ρ * ((k : ℝ) * θ)) = Real.exp (-ρ * θ) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc ‖u₀ ((k : ℝ) * θ + θ) - u₀ ((k : ℝ) * θ)‖
        ≤ C_d * Real.exp (-ρ * ((k : ℝ) * θ)) * ‖u₀ θ‖ := hpt_step ((k : ℝ) * θ) (by positivity)
      _ = (C_d * ‖u₀ θ‖) * Real.exp (-ρ * θ) ^ k := by rw [hpow]; ring
  obtain ⟨ϕTilde, hϕTilde_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hseq_bd : ∀ k : ℕ, ‖seq k‖ ≤ C₁ * M_f := fun k ↦ by
    have hkθ : 0 ≤ (k : ℝ) * θ := by positivity
    have h1 := norm_le_yNorm (hu₀_c.mono fun _ hs ↦ hkθ.trans hs.1)
      (⟨le_rfl, by linarith⟩ : (k : ℝ) * θ ∈ Set.Icc ((k : ℝ) * θ) ((k : ℝ) * θ + θ))
    simpa only [norm_zero, zero_add] using h1.trans (hu₀_bd ((k : ℝ) * θ) hkθ)
  have hϕTilde_bd : ‖ϕTilde‖ ≤ C₁ * M_f :=
    le_of_tendsto hϕTilde_lim.norm (Filter.Eventually.of_forall hseq_bd)
  have hϕTilde_sum : ‖ϕTilde‖ + M_f ≤ δ₀ / 2 := by
    calc ‖ϕTilde‖ + M_f ≤ (C₁ + 1) * M_f := by linarith
      _ ≤ (C₁ + 1) * (δ₀ / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hMf_le (by positivity)
      _ = δ₀ / 2 := by field_simp [(show 0 < C₁ + 1 by linarith).ne']
  obtain ⟨uTilde, huTilde_sol, _, huTilde_bd, huTilde_η⟩ :=
    hwp_small ϕTilde (by linarith)
  have huTilde_c : ContinuousOn uTilde (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 huTilde_sol).1
  have huTilde_θ_eq : uTilde θ = ϕTilde := by
    have hstep_n : ∀ n : ℕ, ‖uTilde θ - seq (n + 1)‖ ≤
        (C_d * Real.exp (-ρ * θ)) * ‖ϕTilde - seq n‖ := fun n ↦ by
      have hvn := isGenBBMMildSol_shift_periodic hθ.le hf hf_per hu₀_sol n
      obtain ⟨hpt_n, _⟩ := hdec ϕTilde (seq n) f uTilde (fun t ↦ u₀ (t + (n : ℝ) * θ)) hf
        huTilde_sol hvn fun t ht ↦
          ⟨huTilde_η t ht, by rw [← yNorm_shift]; exact hu₀_η (t + (n : ℝ) * θ) (by positivity)⟩
      have h1 := hpt_n θ hθ.le
      rw [huTilde_sol.at_zero, zero_add,
        show θ + (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ by push_cast; ring] at h1
      exact h1
    have hlim_sub : Tendsto (fun n : ℕ ↦ ‖ϕTilde - seq n‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ϕTilde - seq n) atTop (nhds (ϕTilde - ϕTilde)) :=
        tendsto_const_nhds.sub hϕTilde_lim
      rw [sub_self] at h1; simpa only [norm_zero] using h1.norm
    have hlim_next : Tendsto (fun n : ℕ ↦ ‖seq (n + 1) - ϕTilde‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ seq (n + 1) - ϕTilde) atTop (nhds (ϕTilde - ϕTilde)) :=
        (hϕTilde_lim.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
      rw [sub_self] at h1; simpa only [norm_zero] using h1.norm
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ (C_d * Real.exp (-ρ * θ)) * ‖ϕTilde - seq n‖ + ‖seq (n + 1) - ϕTilde‖)
        atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using
        (hlim_sub.const_mul (C_d * Real.exp (-ρ * θ))).add hlim_next
    have hle_zero : ‖uTilde θ - ϕTilde‖ ≤ 0 :=
      ge_of_tendsto hlim_rhs <| Filter.Eventually.of_forall fun n ↦
        (norm_sub_le_norm_sub_add_norm_sub (uTilde θ) (seq (n + 1)) ϕTilde).trans
          (add_le_add (hstep_n n) le_rfl)
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle_zero (norm_nonneg _)))
  have huTilde_per : ∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t := by
    have hsh : IsGenBBMMildSol p hp hℓ β γ ϕTilde f (fun t ↦ uTilde (t + θ)) := by
      have h := isGenBBMMildSol_shift_periodic hθ.le hf hf_per huTilde_sol 1
      simpa only [Nat.cast_one, one_mul, huTilde_θ_eq] using h
    exact isGenBBMMildSol_unique hf hsh huTilde_sol
  have huTilde_pt_bd : ∀ t : ℝ, 0 ≤ t → ‖uTilde t‖ ≤ C_per * M_f := fun t ht ↦ by
    have h1 := (norm_le_yNorm (huTilde_c.mono fun _ hs ↦ ht.trans hs.1)
      (⟨le_rfl, by linarith⟩ : t ∈ Set.Icc t (t + θ))).trans (huTilde_bd t ht)
    exact h1.trans <| (mul_le_mul_of_nonneg_left (by linarith : ‖ϕTilde‖ + M_f ≤ (C₁ + 1) * M_f)
      hC₁_pos.le).trans_eq (by dsimp only [C_per]; ring)
  have hϕTilde_per_bd : ‖ϕTilde‖ ≤ C_per * M_f := by
    rw [← huTilde_sol.at_zero]; exact huTilde_pt_bd 0 le_rfl
  have hreal : (∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
      ϕTilde.IsReal ∧ ∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal := fun hf_r ↦ by
    have hu₀_r := hu₀_sol.isReal hf HPerZero.isReal_zero hf_r
    have hϕ_r : ϕTilde.IsReal :=
      (isClosed_isReal ℓ).mem_of_tendsto hϕTilde_lim
        (Filter.Eventually.of_forall fun k ↦ hu₀_r ((k : ℝ) * θ) (by positivity))
    exact ⟨hϕ_r, huTilde_sol.isReal hf hϕ_r hf_r⟩
  have hstab_of_small : ∀ ϕ : HPerZero ℓ, ‖ϕ‖ + M_f ≤ δ₀ →
      (∃ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u) ∧
      ∀ u : ℝ → HPerZero ℓ, IsGenBBMMildSol p hp hℓ β γ ϕ f u →
        ∀ t : ℝ, 0 ≤ t → ‖u t - uTilde t‖ ≤ C_d * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖ :=
    fun ϕ hϕ ↦ by
      obtain ⟨u_ex, hu_ex_sol, hu_ex_uniq, _, hu_ex_η⟩ := hwp_small ϕ hϕ
      refine ⟨⟨u_ex, hu_ex_sol⟩, fun u hu_sol ↦ ?_⟩
      have hu_η : ∀ τ : ℝ, 0 ≤ τ → yNorm τ θ u ≤ η := fun τ hτ ↦ by
        rw [yNorm_congr fun s hs ↦ hu_ex_uniq u hu_sol s (hτ.trans hs.1)]
        exact hu_ex_η τ hτ
      obtain ⟨hpt, _⟩ := hdec ϕ ϕTilde f u uTilde hf hu_sol huTilde_sol
        fun τ hτ ↦ ⟨hu_η τ hτ, huTilde_η τ hτ⟩
      simpa only [hu_sol.at_zero, huTilde_sol.at_zero] using hpt
  have hball_loc : ∀ ϕ : HPerZero ℓ, ‖ϕ‖ ≤ δ_loc → ‖ϕ‖ + M_f ≤ δ₀ := fun ϕ hϕ ↦ by
    dsimp only [δ_loc] at hϕ; linarith
  have hnbhd_loc : ∀ ϕ : HPerZero ℓ, ‖ϕ - ϕTilde‖ ≤ δ_loc → ‖ϕ‖ + M_f ≤ δ₀ := fun ϕ hϕ ↦ by
    have htri : ‖ϕ‖ ≤ ‖ϕ - ϕTilde‖ + ‖ϕTilde‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ϕ - ϕTilde) ϕTilde
    dsimp only [δ_loc] at hϕ; linarith
  have huniq : ∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
      IsGenBBMMildSol p hp hℓ β γ ϕ' f u' →
      (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) → ‖ϕ'‖ ≤ δ_loc →
        ∀ t : ℝ, 0 ≤ t → u' t = uTilde t := fun ϕ' u' hu'_sol hu'_per hϕ'_le ↦ by
    have hdec' := (hstab_of_small ϕ' (hball_loc ϕ' hϕ'_le)).2 u' hu'_sol
    have hper_diff : ∀ n : ℕ, ‖ϕ' - ϕTilde‖ ≤
        (C_d * ‖ϕ' - ϕTilde‖) * Real.exp (-ρ * ((n : ℝ) * θ)) := fun n ↦ by
      have h1 := periodic_add_nat_mul hθ.le hu'_per n 0 le_rfl
      have h2 := periodic_add_nat_mul hθ.le huTilde_per n 0 le_rfl
      rw [zero_add, hu'_sol.at_zero] at h1
      rw [zero_add, huTilde_sol.at_zero] at h2
      calc ‖ϕ' - ϕTilde‖ = ‖u' ((n : ℝ) * θ) - uTilde ((n : ℝ) * θ)‖ := by rw [h1, h2]
        _ ≤ C_d * Real.exp (-ρ * ((n : ℝ) * θ)) * ‖ϕ' - ϕTilde‖ :=
            hdec' ((n : ℝ) * θ) (by positivity)
        _ = (C_d * ‖ϕ' - ϕTilde‖) * Real.exp (-ρ * ((n : ℝ) * θ)) := by ring
    have hlim : Tendsto (fun n : ℕ ↦ (C_d * ‖ϕ' - ϕTilde‖) * Real.exp (-ρ * ((n : ℝ) * θ)))
        atTop (nhds 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ (n : ℝ) * θ) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hθ
      exact (tendsto_exp_neg_mul_zero (C := C_d * ‖ϕ' - ϕTilde‖) hρ_pos).comp hcomp
    have hϕ'_eq : ϕ' = ϕTilde := sub_eq_zero.1 <| norm_eq_zero.1 <|
      le_antisymm (ge_of_tendsto hlim (Filter.Eventually.of_forall hper_diff)) (norm_nonneg _)
    rw [hϕ'_eq] at hu'_sol
    exact isGenBBMMildSol_unique hf hu'_sol huTilde_sol
  have hloc_stab : IsLocallyStable (fun u₀ u ↦ IsGenBBMMildSol p hp hℓ β γ u₀ f u) uTilde := by
    refine (isLocallyStable_iff ..).2 ⟨δ_loc, hδloc_pos, fun u₀ u hu₀ hu_sol ↦ ?_⟩
    rw [huTilde_sol.at_zero] at hu₀
    have hdec_u := (hstab_of_small u₀ (hnbhd_loc u₀ hu₀)).2 u hu_sol
    refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hdec_u t ht).trans_eq (by ring))
      (tendsto_exp_neg_mul_zero (C := C_d * ‖u₀ - ϕTilde‖) hρ_pos)
  exact ⟨ϕTilde, uTilde, huTilde_sol, huTilde_per, hϕTilde_per_bd, huTilde_pt_bd, hreal, huniq,
    hloc_stab, fun ϕ hϕ ↦ hstab_of_small ϕ (hball_loc ϕ hϕ),
    fun ϕ hϕ ↦ hstab_of_small ϕ (hnbhd_loc ϕ hϕ)⟩

/-- Theorem 1.5: existence, small-ball uniqueness, real-valuedness, and local
exponential stability of a $\theta$-periodic mild solution for the damped BBM equation for all
$\ell \ge 0$, $\gamma > \max(0, -\beta / (4\pi^2))$, and $\theta > 0$, with
$H^{\ell-2}_{\mathrm{per},0}$-valued forcing. -/
theorem theorem1_5_periodic_solution {β γ ℓ θ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) :
    ∃ δ_f > 0, ∃ δ_loc > 0, ∃ C_per > 0, ∃ C_stab > 0, ∃ ρ > 0,
      ∀ (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
        0 ≤ M_f → M_f ≤ δ_f → ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
          ∃ (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
            IsBBMMildSol hℓ β γ ϕTilde f uTilde ∧
            (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
            ‖ϕTilde‖ ≤ C_per * M_f ∧
            (∀ t : ℝ, 0 ≤ t → ‖uTilde t‖ ≤ C_per * M_f) ∧
            ((∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
              ϕTilde.IsReal ∧ ∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
            (∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
              IsBBMMildSol hℓ β γ ϕ' f u' →
              (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) → ‖ϕ'‖ ≤ δ_loc →
                ∀ t : ℝ, 0 ≤ t → u' t = uTilde t) ∧
            IsLocallyStable (fun u₀ u ↦ IsBBMMildSol hℓ β γ u₀ f u) uTilde ∧
            (∀ ϕ : HPerZero ℓ, ‖ϕ‖ ≤ δ_loc →
              (∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u) ∧
              ∀ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u →
                ∀ t : ℝ, 0 ≤ t →
                  ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖) ∧
            (∀ ϕ : HPerZero ℓ, ‖ϕ - ϕTilde‖ ≤ δ_loc →
              (∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u) ∧
              ∀ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f u →
                ∀ t : ℝ, 0 ≤ t →
                  ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖) :=
  remark5_6_item3_periodic_solution 2 le_rfl (kimKwakExp_two_le hℓ) hγ hθ

/-- Theorem 1.5 stated directly with $H^\ell_{\mathrm{per},0}$-valued forcing
$f$, mapped into $H^{\ell-2}_{\mathrm{per},0}$ via `HPerZero.inclusion`. -/
theorem theorem1_5_periodic_solution_HPer {β γ ℓ θ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hθ : 0 < θ) :
    ∃ δ_f > 0, ∃ δ_loc > 0, ∃ C_per > 0, ∃ C_stab > 0, ∃ ρ > 0,
      ∀ (f : ℝ → HPerZero ℓ) (M_f : ℝ),
        0 ≤ M_f → M_f ≤ δ_f → ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → f (t + θ) = f t) → (∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M_f) →
          let f₂ := fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)
          ∃ (ϕTilde : HPerZero ℓ) (uTilde : ℝ → HPerZero ℓ),
            IsBBMMildSol hℓ β γ ϕTilde f₂ uTilde ∧
            (∀ t : ℝ, 0 ≤ t → uTilde (t + θ) = uTilde t) ∧
            ‖ϕTilde‖ ≤ C_per * M_f ∧
            (∀ t : ℝ, 0 ≤ t → ‖uTilde t‖ ≤ C_per * M_f) ∧
            ((∀ t : ℝ, 0 ≤ t → (f t).IsReal) →
              ϕTilde.IsReal ∧ ∀ t : ℝ, 0 ≤ t → (uTilde t).IsReal) ∧
            (∀ (ϕ' : HPerZero ℓ) (u' : ℝ → HPerZero ℓ),
              IsBBMMildSol hℓ β γ ϕ' f₂ u' →
              (∀ t : ℝ, 0 ≤ t → u' (t + θ) = u' t) → ‖ϕ'‖ ≤ δ_loc →
                ∀ t : ℝ, 0 ≤ t → u' t = uTilde t) ∧
            IsLocallyStable (fun u₀ u ↦ IsBBMMildSol hℓ β γ u₀ f₂ u) uTilde ∧
            (∀ ϕ : HPerZero ℓ, ‖ϕ‖ ≤ δ_loc →
              (∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f₂ u) ∧
              ∀ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f₂ u →
                ∀ t : ℝ, 0 ≤ t →
                  ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖) ∧
            (∀ ϕ : HPerZero ℓ, ‖ϕ - ϕTilde‖ ≤ δ_loc →
              (∃ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f₂ u) ∧
              ∀ u : ℝ → HPerZero ℓ, IsBBMMildSol hℓ β γ ϕ f₂ u →
                ∀ t : ℝ, 0 ≤ t →
                  ‖u t - uTilde t‖ ≤ C_stab * Real.exp (-ρ * t) * ‖ϕ - ϕTilde‖) := by
  obtain ⟨δ_f, hδf, δ_loc, hδloc, C_per, hCper, C_stab, hCstab, ρ, hρ, h15⟩ :=
    theorem1_5_periodic_solution hℓ hγ hθ
  refine ⟨δ_f, hδf, δ_loc, hδloc, C_per, hCper, C_stab, hCstab, ρ, hρ,
    fun f M_f hMf_nn hMf_le hf hf_per hf_bd ↦ ?_⟩
  obtain ⟨ϕTilde, uTilde, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    h15 (fun t ↦ HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ) (f t)) M_f hMf_nn hMf_le
      ((HPerZero.inclusion (by linarith : ℓ - 2 ≤ ℓ)).continuous.comp_continuousOn hf)
      (fun t ht ↦ by rw [hf_per t ht])
      (fun t ht ↦ (HPerZero.norm_inclusion_le _ (f t)).trans (hf_bd t ht))
  exact ⟨ϕTilde, uTilde, h1, h2, h3, h4,
    fun hf_r ↦ h5 fun t ht ↦ HPerZero.inclusion_isReal _ (hf_r t ht), h6, h7, h8, h9⟩

end PeriodicSolutionAndStability

end Papers.arxiv_2607_23431
