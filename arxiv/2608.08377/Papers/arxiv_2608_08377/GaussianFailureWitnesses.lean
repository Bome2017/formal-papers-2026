module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08377.DecisionRules
public import Papers.arxiv_2608_08377.PhysicalAsset

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Non-Gaussian Failure Witnesses for Linear Shrinkage Plug-In Policies

This module formalizes the Section VI.C and Section VI.H non-Gaussian failure witnesses on the
exclusion storage asset `physicalStorageSetWithExclusion (n := 2) 1 1 2 1 1 1` of Brieuc Le
Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision Rules in Storage Bidding*
(`arXiv:2608.08377v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08377.exists_gaussian_nonmonotone_revenue_witness`: concrete
  `Bool × Fin 10` mixture price model with isotropic AWGN at three strictly ordered noise scales
  $0 < \sigma_1 < \sigma_2 < \sigma_3$ and strictly reverse-ordered conditional mutual information
  $0 < I(S_3; \Pi \mid C) < I(S_2; \Pi \mid C) < I(S_1; \Pi \mid C)$, demonstrating
  non-monotonicity of Gaussian heteroscedastic shrinkage plug-in revenue in both $\sigma$ and
  $I(S; \Pi \mid C)$ (Section VI.C, lines 489–526 and 563–570).
* `Papers.arxiv_2608_08377.exists_misspecified_shrinkage_loss_witness`: concrete misspecified
  mixture witness at $\sigma = 150$ where Gaussian shrinkage plug-in revenue falls strictly below
  both the naive plug-in rule and climatological baseline $V_0 \le V(S \mid C)$
  (Section VI.C, lines 449–452 and 519–521; Section VI.H, lines 687–688).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2608_08377

section NonmonotoneAndMisspecified

private abbrev Ω2 := (Bool × Fin 10) × (Fin 2 → ℝ)

private noncomputable abbrev νZ2 : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1

private local instance instProbNuZ2 : IsProbabilityMeasure νZ2 := by
  dsimp [νZ2]; infer_instance

private abbrev X2 : Set (Fin 2 → ℝ) :=
  physicalStorageSetWithExclusion (n := 2) 1 1 2 1 1 1

private lemma isCompact_X2 : IsCompact X2 :=
  isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _

private lemma X2_nonempty : X2.Nonempty :=
  physicalStorageSetWithExclusion_nonempty (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma X2_eq_span {x : Fin 2 → ℝ} (hx : x ∈ X2) : x 1 = -x 0 ∧ |x 0| ≤ 1 := by
  rw [mem_physicalStorageSetWithExclusion_iff] at hx
  rcases hx with ⟨c, d, rfl, hc, hd, hex, _, _, hbal⟩
  rw [socTrajectory_last_eq_init_iff, Fin.sum_univ_two, Fin.sum_univ_two] at hbal
  simp only [one_mul, div_one, Pi.sub_apply] at hbal ⊢
  refine ⟨by linarith, ?_⟩
  rcases hex 0 with h0 | h0
  · rw [h0, sub_zero, abs_of_nonneg (hd 0).1]; linarith [(hd 0).2]
  · rw [h0, zero_sub, abs_neg, abs_of_nonneg (hc 0).1]; linarith [(hc 0).2]

private lemma pos_mem_X2 : (![1, -1] : Fin 2 → ℝ) ∈ X2 :=
  mem_physicalStorageSetWithExclusion_iff.mpr
    ⟨![0, 1], ![1, 0], by ext t; fin_cases t <;> norm_num,
      fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
      fun t ↦ by fin_cases t <;> simp,
      fun k ↦ by fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_two],
      by rw [Fin.sum_univ_two]; norm_num, by rw [socTrajectory_last, Fin.sum_univ_two]; norm_num⟩

private lemma neg_mem_X2 : (![-1, 1] : Fin 2 → ℝ) ∈ X2 :=
  mem_physicalStorageSetWithExclusion_iff.mpr
    ⟨![1, 0], ![0, 1], by ext t; fin_cases t <;> norm_num,
      fun t ↦ by fin_cases t <;> norm_num, fun t ↦ by fin_cases t <;> norm_num,
      fun t ↦ by fin_cases t <;> simp,
      fun k ↦ by fin_cases k <;> simp [socTrajectory_apply, Fin.sum_univ_two]; norm_num,
      by rw [Fin.sum_univ_two]; norm_num, by rw [socTrajectory_last, Fin.sum_univ_two]; norm_num⟩

private lemma revenue_eq_mul_diff_X2 {x p : Fin 2 → ℝ} (hx : x ∈ X2) :
    revenue x p = x 0 * (p 0 - p 1) := by
  rw [revenue_eq_sum, Fin.sum_univ_two, (X2_eq_span hx).1]; ring

private lemma supportFun_X2_eq_abs_sub (p : Fin 2 → ℝ) :
    supportFun X2 p = |p 0 - p 1| := by
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff isCompact_X2 X2_nonempty]; intro x hx
    rw [revenue_eq_mul_diff_X2 hx]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_right (X2_eq_span hx).2 (abs_nonneg _)).trans_eq (one_mul _)))
  · rcases le_total (p 1) (p 0) with h | h
    · simpa [revenue_eq_mul_diff_X2 pos_mem_X2, abs_of_nonneg (sub_nonneg.mpr h)] using
        revenue_le_supportFun isCompact_X2 pos_mem_X2 p
    · simpa [revenue_eq_mul_diff_X2 neg_mem_X2, abs_of_nonpos (sub_nonpos.mpr h)] using
        revenue_le_supportFun isCompact_X2 neg_mem_X2 p

private lemma optSchedule_X2_eq_pos {q : Fin 2 → ℝ} (hq : q 1 < q 0) :
    optSchedule X2 q = ![1, -1] := by
  have hm := optSchedule_mem isCompact_X2 X2_nonempty q
  have hr := revenue_optSchedule isCompact_X2 X2_nonempty q
  rw [revenue_eq_mul_diff_X2 hm, supportFun_X2_eq_abs_sub, abs_of_pos (sub_pos.mpr hq)] at hr
  have hx0 : optSchedule X2 q 0 = 1 := by nlinarith [sub_pos.mpr hq]
  ext t; fin_cases t <;> [exact hx0; exact (X2_eq_span hm).1.trans (by simp [hx0])]

private lemma optSchedule_X2_eq_neg {q : Fin 2 → ℝ} (hq : q 0 < q 1) :
    optSchedule X2 q = ![-1, 1] := by
  have hm := optSchedule_mem isCompact_X2 X2_nonempty q
  have hr := revenue_optSchedule isCompact_X2 X2_nonempty q
  rw [revenue_eq_mul_diff_X2 hm, supportFun_X2_eq_abs_sub, abs_of_neg (sub_neg.mpr hq)] at hr
  have hx0 : optSchedule X2 q 0 = -1 := by nlinarith [sub_neg.mpr hq]
  ext t; fin_cases t <;> [exact hx0; exact (X2_eq_span hm).1.trans (by rw [hx0]; norm_num)]

private lemma abs_revenue_optSchedule_X2_le (q p : Fin 2 → ℝ) :
    |revenue (optSchedule X2 q) p| ≤ |p 0 - p 1| := by
  have hm := optSchedule_mem isCompact_X2 X2_nonempty q
  rw [revenue_eq_mul_diff_X2 hm, abs_mul]
  exact (mul_le_mul_of_nonneg_right (X2_eq_span hm).2 (abs_nonneg _)).trans_eq (one_mul _)

private lemma gaussianReal_zero_Iio_eq_Ioi (v : ℝ≥0) :
    (gaussianReal 0 v).real (Iio 0) = (gaussianReal 0 v).real (Ioi 0) := by
  have hneg : (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  conv_lhs => rw [← hneg]
  rw [Measure.real, Measure.map_apply measurable_neg measurableSet_Iio]
  congr 2; ext x; simp

private lemma gaussianReal_zero_Ioi_half {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Ioi 0) = 1 / 2 := by
  have h0 : (gaussianReal 0 v).real {0} = 0 := by
    have _ := nullSingletonClass_gaussianReal (μ := 0) hv; simp [Measure.real]
  have hIic : (gaussianReal 0 v).real (Iic 0) = (gaussianReal 0 v).real (Ioi 0) := by
    rw [← Iio_union_right, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl 0))
      (MeasurableSet.singleton 0) (measure_ne_top _ _) (measure_ne_top _ _), h0, add_zero,
      gaussianReal_zero_Iio_eq_Ioi]
  have hcompl : (gaussianReal 0 v).real (Ioi 0) = 1 - (gaussianReal 0 v).real (Iic 0) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

private lemma hasSubgaussianMGF_gaussianReal_zero {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} {X : Ω' → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF X v μ := by
  refine (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp ?_; rw [hX.map_eq]
  exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

private lemma gaussianReal_zero_Ioi_tail {v : ℝ≥0} {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 v).real (Ioi u) ≤ Real.exp (-u ^ 2 / (2 * (v : ℝ))) :=
  (measureReal_mono Ioi_subset_Ici_self (measure_ne_top _ _)).trans
    ((hasSubgaussianMGF_gaussianReal_zero (μ := gaussianReal 0 v) (X := id)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩).measure_ge_le hu)

private lemma hasLaw_linear2_pi_gaussianReal {a b : ℝ} :
    HasLaw (fun z : Fin 2 → ℝ ↦ a * z 0 + b * z 1)
      (gaussianReal 0 (NNReal.mk (a ^ 2 + b ^ 2) (by positivity))) νZ2 := by
  have hc : ∀ i : Fin 2, HasLaw (fun z : Fin 2 → ℝ ↦ z i) (gaussianReal 0 1) νZ2 := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hmul : ∀ (c : ℝ) (i : Fin 2), HasLaw (fun z : Fin 2 → ℝ ↦ c * z i)
      (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))) νZ2 := fun c i ↦
    ⟨(measurable_const.mul (measurable_pi_apply i)).aemeasurable, by
      change νZ2.map ((fun x : ℝ ↦ c * x) ∘ fun z : Fin 2 → ℝ ↦ z i) = _
      rw [← Measure.map_map (measurable_const_mul c) (measurable_pi_apply i), (hc i).map_eq,
        ProbabilityTheory.gaussianReal_map_const_mul]; simp⟩
  have hind : IndepFun (fun z : Fin 2 → ℝ ↦ z 0) (fun z : Fin 2 → ℝ ↦ z 1) νZ2 :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp (measurable_const_mul a) (measurable_const_mul b)) (hmul a 0) (hmul b 1)
  refine ⟨(hmul a 0).aemeasurable.add (hmul b 1).aemeasurable, ?_⟩
  change νZ2.map (((fun x ↦ a * x) ∘ fun z : Fin 2 → ℝ ↦ z 0) +
    ((fun x ↦ b * x) ∘ fun z : Fin 2 → ℝ ↦ z 1)) = _
  refine hadd.trans ?_
  rw [zero_add, show NNReal.mk (a ^ 2) (sq_nonneg a) + NNReal.mk (b ^ 2) (sq_nonneg b) =
    NNReal.mk (a ^ 2 + b ^ 2) (by positivity) from NNReal.eq (by simp)]

private lemma nnreal_sq_sum_ne_zero {w : Fin 2 → ℝ} (hw : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    NNReal.mk (w 0 ^ 2 + w 1 ^ 2) (by positivity) ≠ 0 := by
  rw [← NNReal.coe_ne_zero]
  rcases hw with h | h
  exacts [(add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h) (sq_nonneg _)).ne',
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h)).ne']

private lemma integral_optSchedule_X2_eq (c w p : Fin 2 → ℝ) (hw : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (fun t ↦ c t + w t * z t)) p ∂νZ2 =
      (p 0 - p 1) * (2 * (gaussianReal 0 (NNReal.mk (w 0 ^ 2 + w 1 ^ 2)
        (by positivity))).real (Ioi (-(c 0 - c 1))) - 1) := by
  let m : ℝ := c 0 - c 1; let d : ℝ := p 0 - p 1
  let U : (Fin 2 → ℝ) → ℝ := fun z ↦ w 0 * z 0 + (-w 1) * z 1
  let vab : ℝ≥0 := NNReal.mk (w 0 ^ 2 + w 1 ^ 2) (by positivity)
  have hU : Measurable U := (measurable_const.mul (measurable_pi_apply 0)).add
    (measurable_const.mul (measurable_pi_apply 1))
  have hlaw : HasLaw U (gaussianReal 0 vab) νZ2 := by
    simpa [U, vab, neg_sq] using hasLaw_linear2_pi_gaussianReal (a := w 0) (b := -w 1)
  have hnull : νZ2 {z : Fin 2 → ℝ | ¬ m + U z ≠ 0} = 0 := by
    rw [show {z : Fin 2 → ℝ | ¬ m + U z ≠ 0} = U ⁻¹' {-m} by
        ext z; simp [add_eq_zero_iff_eq_neg'],
      ← Measure.map_apply hU (MeasurableSet.singleton (-m)), hlaw.map_eq]
    exact (nullSingletonClass_gaussianReal (nnreal_sq_sum_ne_zero hw)).measure_singleton (-m)
  let E : Set (Fin 2 → ℝ) := U ⁻¹' Ioi (-m); have hE : MeasurableSet E := hU measurableSet_Ioi
  have hae : (fun z : Fin 2 → ℝ ↦ revenue (optSchedule X2 (fun t ↦ c t + w t * z t)) p) =ᵐ[νZ2]
      fun z ↦ -d + E.indicator (fun _ ↦ 2 * d) z := by
    filter_upwards [ae_iff.mpr hnull] with z hz
    have hdiff : (c 0 + w 0 * z 0) - (c 1 + w 1 * z 1) = m + U z := by dsimp [m, U]; ring
    by_cases hmem : z ∈ E
    · have hlt : (c 1 + w 1 * z 1) < (c 0 + w 0 * z 0) := by have : -m < U z := hmem; linarith
      rw [optSchedule_X2_eq_pos hlt, indicator_of_mem hmem, revenue_eq_mul_diff_X2 pos_mem_X2]
      dsimp [d]; ring
    · have hle : U z ≤ -m := not_lt.mp hmem
      have hlt : (c 0 + w 0 * z 0) < (c 1 + w 1 * z 1) := by
        have : m + U z < 0 := lt_of_le_of_ne (by linarith) hz; linarith
      rw [optSchedule_X2_eq_neg hlt, indicator_of_notMem hmem, revenue_eq_mul_diff_X2 neg_mem_X2]
      dsimp [d]; ring
  rw [integral_congr_ae hae, integral_add (integrable_const _)
    ((integrable_const _).indicator hE), integral_const, integral_indicator_const _ hE,
    probReal_univ, one_smul, smul_eq_mul,
    show νZ2.real E = (gaussianReal 0 vab).real (Ioi (-m)) by
      rw [Measure.real, Measure.real, ← Measure.map_apply hU measurableSet_Ioi, hlaw.map_eq]]
  ring

private lemma integral_optSchedule_X2_le_zero_of_opp_sign (c w p : Fin 2 → ℝ)
    (hw : w 0 ≠ 0 ∨ w 1 ≠ 0)
    (hopp : (0 ≤ p 0 - p 1 ∧ c 0 - c 1 ≤ 0) ∨ (p 0 - p 1 ≤ 0 ∧ 0 ≤ c 0 - c 1)) :
    ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (fun t ↦ c t + w t * z t)) p ∂νZ2 ≤ 0 := by
  rw [integral_optSchedule_X2_eq c w p hw]
  let vab : ℝ≥0 := NNReal.mk (w 0 ^ 2 + w 1 ^ 2) (by positivity)
  have hhalf := gaussianReal_zero_Ioi_half (nnreal_sq_sum_ne_zero hw)
  rcases hopp with ⟨hd, hm⟩ | ⟨hd, hm⟩
  · have hle := measureReal_mono (μ := gaussianReal 0 vab)
      (s₁ := Ioi (-(c 0 - c 1))) (s₂ := Ioi 0)
      (fun _ (hx : -(c 0 - c 1) < _) ↦ (neg_nonneg.mpr hm).trans_lt hx) (measure_ne_top _ _)
    exact mul_nonpos_of_nonneg_of_nonpos hd (by linarith)
  · have hge := measureReal_mono (μ := gaussianReal 0 vab)
      (s₁ := Ioi 0) (s₂ := Ioi (-(c 0 - c 1)))
      (fun _ (hx : 0 < _) ↦ (neg_nonpos.mpr hm).trans_lt hx) (measure_ne_top _ _)
    exact mul_nonpos_of_nonpos_of_nonneg hd (by linarith)

private lemma integral_optSchedule_X2_ge_of_pos (c w p : Fin 2 → ℝ)
    (hw : w 0 ≠ 0 ∨ w 1 ≠ 0) (hd : 0 ≤ p 0 - p 1) (hm : 0 < c 0 - c 1) :
    (p 0 - p 1) * (1 - 2 * Real.exp (-(c 0 - c 1) ^ 2 / (2 * (w 0 ^ 2 + w 1 ^ 2)))) ≤
      ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (fun t ↦ c t + w t * z t)) p ∂νZ2 := by
  rw [integral_optSchedule_X2_eq c w p hw]
  let vab : ℝ≥0 := NNReal.mk (w 0 ^ 2 + w 1 ^ 2) (by positivity)
  have hsubg := hasSubgaussianMGF_gaussianReal_zero (μ := gaussianReal 0 vab)
    (X := fun x : ℝ ↦ -x)
    ⟨measurable_neg.aemeasurable, by simpa using gaussianReal_map_neg (μ := 0) (v := vab)⟩
  have htail : (gaussianReal 0 vab).real (Iic (-(c 0 - c 1))) ≤
      Real.exp (-(c 0 - c 1) ^ 2 / (2 * (w 0 ^ 2 + w 1 ^ 2))) := by
    rw [show Iic (-(c 0 - c 1)) = {x : ℝ | c 0 - c 1 ≤ -x} from Set.ext fun _ ↦ le_neg]
    exact hsubg.measure_ge_le hm.le
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  exact mul_le_mul_of_nonneg_left (by linarith) hd

private lemma integral_optSchedule_X2_ge_of_neg (c w p : Fin 2 → ℝ)
    (hw : w 0 ≠ 0 ∨ w 1 ≠ 0) (hd : p 0 - p 1 ≤ 0) (hm : c 0 - c 1 < 0) :
    (-(p 0 - p 1)) * (1 - 2 * Real.exp (-(c 0 - c 1) ^ 2 / (2 * (w 0 ^ 2 + w 1 ^ 2)))) ≤
      ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (fun t ↦ c t + w t * z t)) p ∂νZ2 := by
  rw [integral_optSchedule_X2_eq c w p hw]
  have htail := gaussianReal_zero_Ioi_tail
    (v := NNReal.mk (w 0 ^ 2 + w 1 ^ 2) (by positivity)) (show 0 ≤ -(c 0 - c 1) by linarith)
  rw [NNReal.coe_mk, neg_sq] at htail
  nlinarith

private lemma exp_neg_le_inv_two_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ 1 / (2 : ℝ) ^ k := by
  have hexp : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul]; simp]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hexp

private lemma gaussianReal_Ioc_ge {v : ℝ≥0} (hv : v ≠ 0) {a b B e p : ℝ} (hab : a ≤ b)
    (hsqrt : √(2 * Real.pi * v) ≤ B)
    (he : ∀ x ∈ Ioc a b, e ≤ Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))))
    (hp : p ≤ B⁻¹ * e) (he0 : 0 ≤ e) :
    (b - a) * p ≤ (gaussianReal 0 v).real (Ioc a b) := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hinv : B⁻¹ ≤ (√(2 * Real.pi * v))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])) hsqrt
  have hmono := setIntegral_mono_on
    (integrableOn_const (s := Ioc a b) (μ := volume) (C := p)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Ioc fun x hx ↦ by
      rw [gaussianPDFReal]; exact hp.trans (mul_le_mul hinv (he x hx) he0 (by positivity))
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at hmono

private lemma gaussianReal_45000_Ioc_ge {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ x ∈ Ioc a b, x ^ 2 ≤ 100) :
    (b - a) * (1 / 550 : ℝ) ≤ (gaussianReal 0 (45000 : ℝ≥0)).real (Ioc a b) := by
  refine gaussianReal_Ioc_ge (v := (45000 : ℝ≥0)) (by norm_num) hab (B := 540) (e := 899 / 900)
    (p := 1 / 550) ?_ (fun x hx ↦ ?_) (by norm_num) (by norm_num)
  · rw [Real.sqrt_le_iff]; have hpi := Real.pi_lt_d2
    exact ⟨by norm_num, by norm_num at hpi ⊢; nlinarith⟩
  · have := hbound x hx; have hle := Real.add_one_le_exp (-(1 / 900 : ℝ)); norm_num at hle
    exact hle.trans (Real.exp_le_exp.mpr (by norm_num; linarith))

private lemma gaussianReal_one_Ioc_ge {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    b / 6 ≤ (gaussianReal 0 (1 : ℝ≥0)).real (Ioc 0 b) := by
  have h := gaussianReal_Ioc_ge (v := (1 : ℝ≥0)) one_ne_zero hb0 (B := 3) (e := 1 / 2)
    (p := 1 / 6) ?_ (fun x hx ↦ ?_) (by norm_num) (by norm_num)
  · linarith
  · rw [Real.sqrt_le_iff]; have hpi := Real.pi_lt_d2
    exact ⟨by norm_num, by norm_num at hpi ⊢; linarith⟩
  · have hx2 : x ^ 2 ≤ 1 := by have hxb : x ≤ 1 := hx.2.trans hb1; nlinarith [hx.1]
    have hle := Real.add_one_le_exp (-(1 / 2 : ℝ)); norm_num at hle
    exact hle.trans (Real.exp_le_exp.mpr (by norm_num; linarith))

private lemma integral_optSchedule_X2_naive150_ten_ge (p : Fin 2 → ℝ)
    (hp : p 0 - p 1 = 10 ∨ p 0 - p 1 = -10) :
    (4 / 11 : ℝ) ≤
      ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (fun t ↦ p t + 150 * z t)) p ∂νZ2 := by
  rw [integral_optSchedule_X2_eq p (fun _ ↦ 150) p (Or.inl (by norm_num)),
    show NNReal.mk ((150 : ℝ) ^ 2 + (150 : ℝ) ^ 2) (by positivity) = 45000 from
      NNReal.eq (by norm_num)]
  have hhalf := gaussianReal_zero_Ioi_half (v := (45000 : ℝ≥0)) (by norm_num)
  have hsplit : ∀ {u v : ℝ}, u ≤ v → (gaussianReal 0 (45000 : ℝ≥0)).real (Ioi u) =
      (gaussianReal 0 (45000 : ℝ≥0)).real (Ioc u v) +
        (gaussianReal 0 (45000 : ℝ≥0)).real (Ioi v) := fun huv ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi huv, measureReal_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith)
      measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _)]
  rcases hp with h | h <;> rw [h]
  · have hIoc := gaussianReal_45000_Ioc_ge (a := -10) (b := 0) (by norm_num) fun _ h1 ↦ by
      simp only [mem_Ioc] at h1; nlinarith
    have hm := hsplit (by norm_num : (-10 : ℝ) ≤ 0); linarith
  · have hIoc := gaussianReal_45000_Ioc_ge (a := 0) (b := 10) (by norm_num) fun _ h1 ↦ by
      simp only [mem_Ioc] at h1; nlinarith
    have hm := hsplit (by norm_num : (0 : ℝ) ≤ 10); norm_num at hIoc hhalf hm ⊢; linarith

private def bimodalBase : Fin 10 → Fin 2 → ℝ :=
  ![ ![10, 0], ![11, 1], ![12, 2], ![103, 113], ![104, 114],
     ![105, 115], ![106, 116], ![107, 117], ![108, 118], ![-1200, 0] ]

private noncomputable def bimodalPts (b : Bool) (i : Fin 10) : Fin 2 → ℝ :=
  if b then bimodalBase i else bimodalBase i + ![1 / 2, 1 / 2]

private noncomputable def bimodalMean (b : Bool) : Fin 2 → ℝ :=
  if b then ![-267 / 5, 348 / 5] else ![-267 / 5 + 1 / 2, 348 / 5 + 1 / 2]

private noncomputable def bimodalVar (_ : Bool) : Fin 2 → ℝ := ![3696621 / 25, 79056 / 25]

private lemma bimodalPts_sub_eq (b : Bool) (i : Fin 10) :
    bimodalPts b i 0 - bimodalPts b i 1 = bimodalBase i 0 - bimodalBase i 1 := by
  cases b <;> simp [bimodalPts]

private lemma bimodalPts_sub_mean (b : Bool) (i : Fin 10) (t : Fin 2) :
    bimodalPts b i t - bimodalMean b t = bimodalBase i t - bimodalMean true t := by
  cases b <;> fin_cases t <;> simp [bimodalPts, bimodalMean]

private lemma bimodalMean_eq_sum (b : Bool) :
    bimodalMean b = (10 : ℝ)⁻¹ • ∑ i : Fin 10, bimodalPts b i := by
  ext t; cases b <;> fin_cases t <;>
    simp [bimodalMean, bimodalPts, bimodalBase, Fin.sum_univ_succ] <;> norm_num

private lemma bimodalVar_eq_sum (b : Bool) (t : Fin 2) :
    bimodalVar b t = (10 : ℝ)⁻¹ * ∑ i : Fin 10, (bimodalPts b i t - bimodalMean b t) ^ 2 := by
  cases b <;> fin_cases t <;>
    simp [bimodalVar, bimodalMean, bimodalPts, bimodalBase, Fin.sum_univ_succ] <;> norm_num

private lemma bimodalBase_diff_pos {i : Fin 10} (hi : i.val < 3) :
    bimodalBase i 0 - bimodalBase i 1 = 10 := by
  fin_cases i <;> dsimp at hi ⊢ <;> first | omega | norm_num [bimodalBase]

private lemma bimodalBase_diff_neg {i : Fin 10} (hi3 : 3 ≤ i.val) (hi9 : i ≠ 9) :
    bimodalBase i 0 - bimodalBase i 1 = -10 := by
  have hlt : i.val < 9 := by have := i.isLt; have := Fin.val_ne_of_ne hi9; omega
  fin_cases i <;> dsimp at hi3 hlt ⊢ <;> first | omega | norm_num [bimodalBase]

private lemma bimodalPts_ge_ten {b : Bool} {i : Fin 10} (hi : i ≠ 9) :
    10 ≤ bimodalPts b i 0 := by
  have hlt : i.val < 9 := by have := i.isLt; have := Fin.val_ne_of_ne hi; omega
  cases b <;> fin_cases i <;> dsimp at hlt ⊢ <;>
    first | omega | norm_num [bimodalPts, bimodalBase]

private noncomputable def bimodalBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private local instance instProbBimodalBool : IsProbabilityMeasure bimodalBool :=
  ⟨by simp [bimodalBool, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def bimodalIdx : Measure (Fin 10) :=
  Measure.sum fun i : Fin 10 ↦ (10 : ℝ≥0∞)⁻¹ • Measure.dirac i

private local instance instProbBimodalIdx : IsProbabilityMeasure bimodalIdx :=
  ⟨by simp [bimodalIdx, ENNReal.mul_inv_cancel]⟩

private noncomputable def bimodalP : Measure Ω2 :=
  (bimodalBool.prod bimodalIdx).prod νZ2

private local instance instProbBimodalP : IsProbabilityMeasure bimodalP := by
  dsimp [bimodalP]; infer_instance

private lemma integral_bimodalBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂bimodalBool = (2 : ℝ)⁻¹ • (f true + f false) := by
  rw [bimodalBool, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add]

private lemma integral_bimodalIdx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Fin 10 → E) :
    ∫ i, f i ∂bimodalIdx = (10 : ℝ)⁻¹ • ∑ i : Fin 10, f i := by
  rw [bimodalIdx, integral_sum_dirac (fun _ ↦ by simp), tsum_fintype]; simp [Finset.smul_sum]

private lemma integral_bimodalP_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Bool × Fin 10 → E) :
    ∫ ω : Ω2, f ω.1 ∂bimodalP =
      (2 : ℝ)⁻¹ • ∑ b : Bool, (10 : ℝ)⁻¹ • ∑ i : Fin 10, f (b, i) := by
  change ∫ ω : Ω2, f ω.1 ∂((bimodalBool.prod bimodalIdx).prod _) = _
  rw [integral_prod _ (Integrable.of_finite.comp_fst _)]
  simp only [integral_const, probReal_univ, one_smul]
  change ∫ q : Bool × Fin 10, f q ∂(bimodalBool.prod bimodalIdx) = _
  rw [integral_prod _ Integrable.of_finite, integral_bimodalBool]
  simp_rw [integral_bimodalIdx]; rw [Fintype.sum_bool]

private lemma bimodalP_map_C : bimodalP.map (fun ω ↦ ω.1.1) = bimodalBool := by
  rw [show (fun ω : Ω2 ↦ ω.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst]; simp [bimodalP]

private lemma measurable_bimodalPts_pair :
    Measurable fun q : Bool × Fin 10 ↦ bimodalPts q.1 q.2 := Measurable.of_discrete

private lemma bimodalP_hasIsotropicAWGN (σ : ℝ) (hσ : 0 < σ) :
    HasIsotropicAWGN (fun ω : Ω2 ↦ ω.1.1)
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + σ • ω.2)
      (fun ω ↦ σ • ω.2) σ bimodalP := by
  have hε : Measurable (fun ω : Ω2 ↦ σ • ω.2) := measurable_snd.const_smul σ
  refine (hasIsotropicAWGN_iff _ _ _ _ _ _).mpr ⟨hσ, measurable_fst.comp measurable_fst,
    measurable_bimodalPts_pair.comp measurable_fst, hε, rfl, ⟨hε.aemeasurable, ?_⟩, ?_⟩
  · rw [show (fun ω : Ω2 ↦ σ • ω.2) = (fun z : Fin 2 → ℝ ↦ σ • z) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_const_smul σ) measurable_snd]
    dsimp [bimodalP]; rw [Measure.map_snd_prod, measure_univ, one_smul]
    change νZ2.map (fun z t ↦ (σ * ·) (z t)) = _
    rw [Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ).aemeasurable]
    congr 1; funext t; rw [ProbabilityTheory.gaussianReal_map_const_mul]; simp
  · exact (indepFun_prod measurable_id measurable_id).comp
      (Measurable.of_discrete : Measurable fun q : Bool × Fin 10 ↦ (q.1, bimodalPts q.1 q.2))
      (measurable_const_smul σ)

private lemma bimodalP_condExp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (h : Bool × Fin 10 → E) (g : Bool → E)
    (hg : ∀ b : Bool, g b = (10 : ℝ)⁻¹ • ∑ i : Fin 10, h (b, i)) :
    bimodalP[fun ω ↦ h ω.1 | sigmaContext fun ω ↦ ω.1.1] =ᵐ[bimodalP]
      fun ω ↦ g ω.1.1 := by
  have hC : Measurable (fun ω : Ω2 ↦ ω.1.1) := measurable_fst.comp measurable_fst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sigmaContext_le hC)
    ((Integrable.of_finite : Integrable h (bimodalBool.prod bimodalIdx)).comp_fst _)
    (fun s _ _ ↦ ((Integrable.of_finite : Integrable (fun q : Bool × Fin 10 ↦ g q.1)
      (bimodalBool.prod bimodalIdx)).comp_fst _).integrableOn) (fun s hs _ ↦ ?_)
    ((continuous_of_discreteTopology.stronglyMeasurable.comp_measurable
      (measurable_context_sigmaContext (fun ω : Ω2 ↦ ω.1.1))).aestronglyMeasurable)).symm
  rw [sigmaContext_def, MeasurableSpace.measurableSet_comap] at hs
  rcases hs with ⟨B, _, rfl⟩
  have hS : MeasurableSet ((fun ω : Ω2 ↦ ω.1.1) ⁻¹' B) := hC MeasurableSet.of_discrete
  rw [← integral_indicator hS, ← integral_indicator hS]
  let f1 : Bool × Fin 10 → E := (Prod.fst ⁻¹' B).indicator h
  let g1 : Bool × Fin 10 → E := (Prod.fst ⁻¹' B).indicator (fun q ↦ g q.1)
  rw [show ((fun ω : Ω2 ↦ ω.1.1) ⁻¹' B).indicator (fun ω ↦ h ω.1) = fun ω ↦ f1 ω.1 by
      ext ω; by_cases hm : ω.1.1 ∈ B <;> simp [f1, hm],
    show ((fun ω : Ω2 ↦ ω.1.1) ⁻¹' B).indicator (fun ω ↦ g ω.1.1) = fun ω ↦ g1 ω.1 by
      ext ω; by_cases hm : ω.1.1 ∈ B <;> simp [g1, hm]]
  change ∫ ω : Ω2, g1 ω.1 ∂bimodalP = ∫ ω : Ω2, f1 ω.1 ∂bimodalP
  rw [integral_bimodalP_fst, integral_bimodalP_fst]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ B
  · have hbg : ∀ x : Fin 10, g1 (b, x) = g b := fun _ ↦ by simp [g1, hb]
    have hbf : ∀ x : Fin 10, f1 (b, x) = h (b, x) := fun _ ↦ by simp [f1, hb]
    simp only [hbg, hbf, hg, Finset.sum_const, Finset.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  · simp [f1, g1, hb]

private lemma bimodalP_condExp_mean :
    bimodalP[fun ω : Ω2 ↦ bimodalPts ω.1.1 ω.1.2 | sigmaContext fun ω : Ω2 ↦ ω.1.1] =ᵐ[bimodalP]
      fun ω ↦ bimodalMean ω.1.1 :=
  bimodalP_condExp_eq (fun q ↦ bimodalPts q.1 q.2) bimodalMean bimodalMean_eq_sum

private lemma bimodalP_condExp_var (t : Fin 2) :
    bimodalP[fun ω : Ω2 ↦ (bimodalPts ω.1.1 ω.1.2 t - bimodalMean ω.1.1 t) ^ 2 |
        sigmaContext fun ω : Ω2 ↦ ω.1.1] =ᵐ[bimodalP]
      fun ω ↦ bimodalVar ω.1.1 t :=
  bimodalP_condExp_eq (fun q ↦ (bimodalPts q.1 q.2 t - bimodalMean q.1 t) ^ 2)
    (fun b ↦ bimodalVar b t) (fun b ↦ bimodalVar_eq_sum b t)

private lemma bimodalP_var_le (t : Fin 2) :
    ∫ ω, (bimodalPts ω.1.1 ω.1.2 t -
      bimodalP[fun ω ↦ bimodalPts ω.1.1 ω.1.2 | sigmaContext fun ω ↦ ω.1.1] ω t) ^ 2
        ∂bimodalP ≤ bimodalVar true t := by
  have hc : ∫ ω, (bimodalPts ω.1.1 ω.1.2 t -
      bimodalP[fun ω ↦ bimodalPts ω.1.1 ω.1.2 | sigmaContext fun ω ↦ ω.1.1] ω t) ^ 2
        ∂bimodalP =
      ∫ ω, (bimodalPts ω.1.1 ω.1.2 t - bimodalMean ω.1.1 t) ^ 2 ∂bimodalP :=
    integral_congr_ae (by filter_upwards [bimodalP_condExp_mean] with ω hω; rw [hω])
  rw [hc, integral_bimodalP_fst (fun q ↦ (bimodalPts q.1 q.2 t - bimodalMean q.1 t) ^ 2)]
  simp_rw [smul_eq_mul, ← bimodalVar_eq_sum, bimodalVar, Fintype.sum_bool]
  fin_cases t <;> norm_num

private lemma bimodalP_condDistrib_eq {δ : Type*} [MeasurableSpace δ] [StandardBorelSpace δ]
    [Nonempty δ] {h : Ω2 → δ} (hh : Measurable h) :
    condDistrib h (fun ω ↦ ω.1.1) bimodalP =ᵐ[bimodalP.map (fun ω ↦ ω.1.1)]
      fun b ↦ (bimodalIdx.prod νZ2).map (fun p ↦ h ((b, p.1), p.2)) := by
  have hC : Measurable (fun ω : Ω2 ↦ ω.1.1) := measurable_fst.comp measurable_fst
  let κ : Kernel Bool δ :=
    ⟨fun b ↦ (bimodalIdx.prod νZ2).map (fun p ↦ h ((b, p.1), p.2)), Measurable.of_discrete⟩
  have _ : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := κ) hC.aemeasurable hh.aemeasurable ?_
  rw [bimodalP_map_C]; ext s hs; rw [Measure.compProd_apply hs]
  have hassoc : bimodalP.map (fun ω ↦ (ω.1.1, h ω)) =
      (bimodalBool.prod (bimodalIdx.prod νZ2)).map
        (fun q : Bool × (Fin 10 × (Fin 2 → ℝ)) ↦ (q.1, h ((q.1, q.2.1), q.2.2))) := by
    change bimodalP.map ((fun q : Bool × (Fin 10 × (Fin 2 → ℝ)) ↦
      (q.1, h ((q.1, q.2.1), q.2.2))) ∘ MeasurableEquiv.prodAssoc) = _
    rw [← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
    congr 1; exact Measure.prodAssoc_prod
  rw [hassoc, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((by fun_prop : Measurable fun q : Bool × (Fin 10 × (Fin 2 → ℝ)) ↦
      (q.1, h ((q.1, q.2.1), q.2.2))) hs)]
  refine lintegral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  dsimp [κ]
  exact (Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)).symm

private lemma bimodalIdx_prod_real {S : Set (Fin 10 × (Fin 2 → ℝ))} (hS : MeasurableSet S) :
    (bimodalIdx.prod νZ2).real S = (10 : ℝ)⁻¹ * ∑ i : Fin 10, νZ2.real (Prod.mk i ⁻¹' S) := by
  rw [Measure.real, Measure.prod_apply hS]; dsimp [bimodalIdx]; rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.of_discrete : Measurable _),
    smul_eq_mul, tsum_fintype, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp [Measure.real]

private lemma bimodalIdx_singleton (x : Fin 10) : bimodalIdx {x} = (10 : ℝ≥0∞)⁻¹ := by
  rw [bimodalIdx, Measure.sum_apply _ (MeasurableSet.singleton x), tsum_fintype]
  simp [← Finset.mul_sum]

private lemma bimodalP_mi_lower_of_comp {δ : Type*} [MeasurableSpace δ] [StandardBorelSpace δ]
    [Nonempty δ] {σ : ℝ} (f g : (Fin 2 → ℝ) → δ) (hf : Measurable f) (hg : Measurable g)
    (E : Set (δ × δ)) (hE : MeasurableSet E) (d : ℝ) (hd : 0 ≤ d)
    (hdiff : ∀ b : Bool,
      let ρ := (bimodalIdx.prod νZ2).map
        (fun p ↦ (f (bimodalPts b p.1 + σ • p.2), g (bimodalPts b p.1)))
      d ≤ |ρ.real E - (ρ.fst.prod ρ.snd).real E|) :
    ENNReal.ofReal (2 * d ^ 2) ≤
      condMutualInfoRV (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + σ • ω.2)
        (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ ω.1.1) bimodalP := by
  let C : Ω2 → Bool := fun ω ↦ ω.1.1
  let π : Ω2 → Fin 2 → ℝ := fun ω ↦ bimodalPts ω.1.1 ω.1.2
  let S : Ω2 → Fin 2 → ℝ := fun ω ↦ π ω + σ • ω.2
  have hC : Measurable C := measurable_fst.comp measurable_fst
  have hπ : Measurable π := measurable_bimodalPts_pair.comp measurable_fst
  have hS : Measurable S := hπ.add (measurable_snd.const_smul σ)
  refine le_trans ?_
    (condMutualInfoRV_comp_le hS.aemeasurable hπ.aemeasurable hC.aemeasurable hf hg)
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (hf.comp hS).aemeasurable
    (hg.comp hπ).aemeasurable hC.aemeasurable]
  have hle_ae : (fun _ : Bool ↦ ENNReal.ofReal (2 * d ^ 2)) ≤ᵐ[bimodalP.map C]
      sampleCondMutualInfo (f ∘ S) (g ∘ π) C bimodalP := by
    filter_upwards [bimodalP_condDistrib_eq ((hf.comp hS).prodMk (hg.comp hπ))] with b hb
    rw [sampleCondMutualInfo_def, hb, mutualInfo_def]
    let ρ := (bimodalIdx.prod νZ2).map
      (fun p ↦ (f (bimodalPts b p.1 + σ • p.2), g (bimodalPts b p.1)))
    have hρ_prob : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
    have hsq : 2 * d ^ 2 ≤ 2 * (ρ.real E - (ρ.fst.prod ρ.snd).real E) ^ 2 := by
      have h1 := pow_le_pow_left₀ hd (hdiff b) 2; rw [sq_abs] at h1; linarith
    exact (ENNReal.ofReal_le_ofReal hsq).trans
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := ρ) (ν := ρ.fst.prod ρ.snd) hE)
  refine le_trans ?_ (lintegral_mono_ae hle_ae)
  rw [lintegral_const, bimodalP_map_C, measure_univ, mul_one]

private def bin10Int (k : ℤ) : Fin 10 := match k with
  | -1200 => 9 | 10 => 0 | 11 => 1 | 12 => 2 | 103 => 3
  | 104 => 4 | 105 => 5 | 106 => 6 | 107 => 7 | 108 => 8 | _ => 0

private noncomputable def bin10 (s : Fin 2 → ℝ) : Fin 10 := bin10Int ⌊s 0 + 1 / 4⌋

private lemma measurable_bin10 : Measurable bin10 := Measurable.of_discrete.comp
  (Int.floor_mono.measurable.comp ((measurable_pi_apply 0).add measurable_const))

private lemma bin10_ball {b : Bool} {i : Fin 10} {s : Fin 2 → ℝ}
    (hs : |s 0 - bimodalPts b i 0| < 1 / 4) : bin10 s = i := by
  have hfl : ⌊s 0 + 1 / 4⌋ = (match i with
      | 0 => 10 | 1 => 11 | 2 => 12 | 3 => 103 | 4 => 104
      | 5 => 105 | 6 => 106 | 7 => 107 | 8 => 108 | 9 => -1200) := by
    rw [abs_lt] at hs; rw [Int.floor_eq_iff]
    cases b <;> fin_cases i <;>
      simp [bimodalPts, bimodalBase] at hs ⊢ <;> constructor <;> linarith
  rw [bin10, hfl]; fin_cases i <;> rfl

private lemma bin10_bimodalPts (b : Bool) (i : Fin 10) : bin10 (bimodalPts b i) = i :=
  bin10_ball (b := b) (i := i) (by cases b <;> fin_cases i <;> norm_num [bimodalPts, bimodalBase])

private lemma pi_gaussian_abs_ge_le (r : ℝ) (hr : 0 ≤ r) :
    νZ2.real {z : Fin 2 → ℝ | r ≤ |z 0|} ≤ 2 * Real.exp (-r ^ 2 / 2) := by
  have hz0 : HasLaw (fun z : Fin 2 → ℝ ↦ z 0) (gaussianReal 0 1) νZ2 :=
    ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval _ 0).map_eq⟩
  have h1 := (hasSubgaussianMGF_gaussianReal_zero hz0).measure_ge_le hr
  have h2 := (hasSubgaussianMGF_gaussianReal_zero (μ := νZ2) (X := fun z : Fin 2 → ℝ ↦ -z 0)
    ⟨(measurable_pi_apply 0).neg.aemeasurable, by
      have hm := Measure.map_map (μ := νZ2) measurable_neg (measurable_pi_apply 0)
      rw [show (fun z : Fin 2 → ℝ ↦ -z 0) = Neg.neg ∘ fun z ↦ z 0 from rfl, ← hm, hz0.map_eq]
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩).measure_ge_le hr
  have hsub : {z : Fin 2 → ℝ | r ≤ |z 0|} ⊆
      {z : Fin 2 → ℝ | r ≤ z 0} ∪ {z : Fin 2 → ℝ | r ≤ -z 0} := fun z hz ↦ by
    rcases le_total 0 (z 0) with h | h
    · left; simpa [abs_of_nonneg h] using hz
    · right; simpa [abs_of_nonpos h] using hz
  have hm := (measureReal_mono (μ := νZ2) hsub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  norm_num at h1 h2; linarith

private lemma pi_gaussian_compl_abs_ge {r : ℝ} :
    νZ2.real {z : Fin 2 → ℝ | r ≤ |z 0|}ᶜ = 1 - νZ2.real {z : Fin 2 → ℝ | r ≤ |z 0|} := by
  simpa only [Real.norm_eq_abs] using probReal_compl_eq_one_sub (μ := νZ2)
    (measurableSet_le (measurable_const (a := r)) (measurable_pi_apply 0).norm)

private lemma bimodalP_expectedRevenue_rule_eq {r : Bool → (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hr : Measurable (Function.uncurry r)) (σ : ℝ) :
    expectedRevenue bimodalP
      (fun ω ↦ optSchedule X2 (r ω.1.1 (bimodalPts ω.1.1 ω.1.2 + σ • ω.2)))
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) =
      (20 : ℝ)⁻¹ * ∑ b : Bool, ∑ i : Fin 10,
        ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (r b (bimodalPts b i + σ • z))) (bimodalPts b i)
          ∂νZ2 := by
  let g : Ω2 → Fin 2 → ℝ := fun ω ↦ optSchedule X2 (r ω.1.1 (bimodalPts ω.1.1 ω.1.2 + σ • ω.2))
  let π : Ω2 → Fin 2 → ℝ := fun ω ↦ bimodalPts ω.1.1 ω.1.2
  have hg : Measurable g := (measurable_optSchedule isCompact_X2 X2_nonempty).comp
    (hr.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_bimodalPts_pair.comp measurable_fst).add (measurable_snd.const_smul σ))))
  have hrev := integrable_revenue_of_mem_isCompact (P := bimodalP) isCompact_X2
    hg.aestronglyMeasurable (fun _ ↦ optSchedule_mem isCompact_X2 X2_nonempty _)
    ((Integrable.of_finite : Integrable (fun q : Bool × Fin 10 ↦ bimodalPts q.1 q.2)
      (bimodalBool.prod bimodalIdx)).comp_fst _)
  rw [expectedRevenue_def]
  change ∫ ω, revenue (g ω) (π ω) ∂((bimodalBool.prod bimodalIdx).prod _) = _
  rw [integral_prod _ hrev, integral_prod _ (Integrable.of_finite : Integrable
    (fun q : Bool × Fin 10 ↦ ∫ z, revenue (g (q, z)) (π (q, z)) ∂νZ2)
    (bimodalBool.prod bimodalIdx)), integral_bimodalBool]
  simp_rw [integral_bimodalIdx, smul_eq_mul, Fintype.sum_bool]; ring

private lemma bimodalP_baselineValue_eq :
    baselineValue X2 bimodalP (fun ω ↦ ω.1.1) (fun ω ↦ bimodalPts ω.1.1 ω.1.2) = 123 := by
  rw [baselineValue_def, integral_congr_ae (bimodalP_condExp_mean.mono fun ω hω ↦ by rw [hω])]
  simp_rw [supportFun_X2_eq_abs_sub]
  rw [integral_bimodalP_fst (fun q ↦ |bimodalMean q.1 0 - bimodalMean q.1 1|)]
  simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_eq_mul, Fintype.sum_bool]
  norm_num [bimodalMean]

private noncomputable def bimodalC (i : Fin 10) (σ2 : ℝ) (t : Fin 2) : ℝ :=
  bimodalMean true t + (bimodalVar true t / (bimodalVar true t + σ2)) *
    (bimodalBase i t - bimodalMean true t)

private noncomputable def bimodalW (σ : ℝ) (t : Fin 2) : ℝ :=
  (bimodalVar true t / (bimodalVar true t + σ ^ 2)) * σ

private lemma bimodalW_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : bimodalW σ 0 ≠ 0 ∨ bimodalW σ 1 ≠ 0 := by
  refine Or.inl (mul_ne_zero (div_ne_zero (by norm_num [bimodalVar]) ?_) hσ)
  have h0 : 0 < bimodalVar true 0 := by norm_num [bimodalVar]
  linarith [sq_nonneg σ]

private noncomputable def shrinkInt (σ : ℝ) (i : Fin 10) : ℝ :=
  ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (fun t ↦ bimodalC i (σ ^ 2) t + bimodalW σ t * z t))
    (bimodalBase i) ∂νZ2

private lemma bimodalP_shrink_eq_sum {σ : ℝ} (hσ : σ ≠ 0) :
    expectedRevenue bimodalP (fun ω ↦ optSchedule X2 (heteroscedasticShrinkageBid
        (bimodalMean ω.1.1) (bimodalVar ω.1.1) (σ ^ 2)
        (bimodalPts ω.1.1 ω.1.2 + σ • ω.2)))
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) =
      (10 : ℝ)⁻¹ * ∑ i : Fin 10, shrinkInt σ i := by
  have hr : Measurable (Function.uncurry fun b : Bool ↦
      heteroscedasticShrinkageBid (bimodalMean b) (bimodalVar b) (σ ^ 2)) :=
    measurable_heteroscedasticShrinkageBid_pair Measurable.of_discrete Measurable.of_discrete _
  rw [bimodalP_expectedRevenue_rule_eq hr σ]
  have hterm : ∀ b : Bool, ∀ i : Fin 10,
      ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (heteroscedasticShrinkageBid (bimodalMean b)
          (bimodalVar b) (σ ^ 2) (bimodalPts b i + σ • z))) (bimodalPts b i) ∂νZ2 =
        shrinkInt σ i := fun b i ↦ by
    let c : Fin 2 → ℝ := fun t ↦ bimodalMean b t +
      (bimodalVar b t / (bimodalVar b t + σ ^ 2)) * (bimodalPts b i t - bimodalMean b t)
    have hfun : ∀ z : Fin 2 → ℝ, heteroscedasticShrinkageBid (bimodalMean b) (bimodalVar b)
        (σ ^ 2) (bimodalPts b i + σ • z) = fun t ↦ c t + bimodalW σ t * z t := fun z ↦ by
      ext t; simp only [heteroscedasticShrinkageBid_apply, c, bimodalW, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, bimodalVar]; ring
    simp_rw [hfun, shrinkInt]
    rw [integral_optSchedule_X2_eq c (bimodalW σ) (bimodalPts b i) (bimodalW_ne_zero hσ),
      integral_optSchedule_X2_eq (bimodalC i (σ ^ 2)) (bimodalW σ) (bimodalBase i)
        (bimodalW_ne_zero hσ), bimodalPts_sub_eq,
      show c 0 - c 1 = bimodalC i (σ ^ 2) 0 - bimodalC i (σ ^ 2) 1 by
        have hm : bimodalMean b 0 - bimodalMean b 1 =
            bimodalMean true 0 - bimodalMean true 1 := by cases b <;> simp [bimodalMean]
        simp only [c, bimodalC, bimodalPts_sub_mean, bimodalVar]; linarith]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; ring

private lemma bimodalP_shrink_150_le :
    expectedRevenue bimodalP (fun ω ↦ optSchedule X2 (heteroscedasticShrinkageBid
        (bimodalMean ω.1.1) (bimodalVar ω.1.1) (150 ^ 2)
        (bimodalPts ω.1.1 ω.1.2 + (150 : ℝ) • ω.2)))
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) ≤ 120 := by
  rw [bimodalP_shrink_eq_sum (by norm_num : (150 : ℝ) ≠ 0)]
  have hterm : ∀ i : Fin 10, i ≠ 9 → shrinkInt 150 i ≤ 0 := fun i hi ↦ by
    refine integral_optSchedule_X2_le_zero_of_opp_sign (bimodalC i (150 ^ 2)) (bimodalW 150)
      (bimodalBase i) (bimodalW_ne_zero (by norm_num)) ?_
    fin_cases i <;> first | exact absurd rfl hi |
      (refine Or.inl ⟨?_, ?_⟩ <;>
        norm_num [bimodalBase, bimodalC, bimodalMean, bimodalVar] <;> done) |
      (refine Or.inr ⟨?_, ?_⟩ <;> norm_num [bimodalBase, bimodalC, bimodalMean, bimodalVar])
  have h9 : shrinkInt 150 9 ≤ 1200 := by
    have hm : Measurable fun z : Fin 2 → ℝ ↦
        fun t ↦ bimodalC 9 (150 ^ 2) t + bimodalW 150 t * z t :=
      measurable_pi_iff.mpr fun t ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply t))
    have hint := integrable_revenue_of_mem_isCompact isCompact_X2
      ((measurable_optSchedule isCompact_X2 X2_nonempty).comp hm).aestronglyMeasurable
      (fun _ ↦ optSchedule_mem isCompact_X2 X2_nonempty _)
      (integrable_const (μ := νZ2) (bimodalBase 9))
    exact (integral_mono hint (integrable_const (μ := νZ2) (1200 : ℝ)) fun z ↦
      (le_abs_self _).trans ((abs_revenue_optSchedule_X2_le _ _).trans_eq
        (by norm_num [bimodalBase]))).trans (by simp)
  have hsum : ∑ i : Fin 10, shrinkInt 150 i ≤ 1200 := by
    rw [← Finset.add_sum_erase Finset.univ (shrinkInt 150) (Finset.mem_univ (9 : Fin 10))]
    linarith [Finset.sum_nonpos fun i (hi : i ∈ Finset.univ.erase (9 : Fin 10)) ↦
      hterm i (Finset.ne_of_mem_erase hi)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by norm_num)

private lemma bimodalC_inv20_exp_le (i : Fin 10)
    (hsq : (81 : ℝ) ≤ (bimodalC i ((1 / 20 : ℝ) ^ 2) 0 - bimodalC i ((1 / 20 : ℝ) ^ 2) 1) ^ 2) :
    2 * Real.exp (-(bimodalC i ((1 / 20 : ℝ) ^ 2) 0 - bimodalC i ((1 / 20 : ℝ) ^ 2) 1) ^ 2 /
      (2 * (bimodalW (1 / 20) 0 ^ 2 + bimodalW (1 / 20) 1 ^ 2))) ≤ 1 / 1000 := by
  have hexp_b : 2 * Real.exp (-(20 : ℝ)) ≤ 1 / 1000 := by
    have h1 := exp_neg_le_inv_two_pow 20; norm_num at h1 ⊢; linarith
  have hexp_i : -(bimodalC i ((1 / 20 : ℝ) ^ 2) 0 - bimodalC i ((1 / 20 : ℝ) ^ 2) 1) ^ 2 /
      (2 * (bimodalW (1 / 20) 0 ^ 2 + bimodalW (1 / 20) 1 ^ 2)) ≤ -20 := by
    rw [neg_div, neg_le_neg_iff]
    exact (by norm_num : (20 : ℝ) ≤ 81 / (1 / 100)).trans (div_le_div₀ (sq_nonneg _) hsq
      (by norm_num [bimodalW, bimodalVar]) (by norm_num [bimodalW, bimodalVar]))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_i) (by norm_num)).trans hexp_b

private lemma bimodalP_shrink_inv20_ge :
    (125 : ℝ) ≤ expectedRevenue bimodalP (fun ω ↦ optSchedule X2 (heteroscedasticShrinkageBid
        (bimodalMean ω.1.1) (bimodalVar ω.1.1) ((1 / 20 : ℝ) ^ 2)
        (bimodalPts ω.1.1 ω.1.2 + (1 / 20 : ℝ) • ω.2)))
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) := by
  rw [bimodalP_shrink_eq_sum (by norm_num : (1 / 20 : ℝ) ≠ 0)]
  have hother : ∀ i : Fin 10, i ≠ 9 → (9 : ℝ) ≤ shrinkInt (1 / 20) i := fun i hi ↦ by
    rcases lt_or_ge i.val 3 with h3 | h3
    · have hm : 9 < bimodalC i ((1 / 20 : ℝ) ^ 2) 0 - bimodalC i ((1 / 20 : ℝ) ^ 2) 1 := by
        fin_cases i <;> first | exact absurd h3 (by decide) |
          norm_num [bimodalBase, bimodalC, bimodalMean, bimodalVar]
      have hge := integral_optSchedule_X2_ge_of_pos (bimodalC i ((1 / 20 : ℝ) ^ 2))
        (bimodalW (1 / 20)) (bimodalBase i) (bimodalW_ne_zero (by norm_num))
        (by rw [bimodalBase_diff_pos h3]; norm_num) (by linarith)
      rw [bimodalBase_diff_pos h3] at hge
      have h2e := bimodalC_inv20_exp_le i (by nlinarith); dsimp [shrinkInt]; linarith
    · have hlt : i.val < 9 := by have := i.isLt; have := Fin.val_ne_of_ne hi; omega
      have hm : bimodalC i ((1 / 20 : ℝ) ^ 2) 0 - bimodalC i ((1 / 20 : ℝ) ^ 2) 1 < -9 := by
        fin_cases i <;> first | exact absurd h3 (by decide) | exact absurd hlt (by decide) |
          norm_num [bimodalBase, bimodalC, bimodalMean, bimodalVar]
      have hge := integral_optSchedule_X2_ge_of_neg (bimodalC i ((1 / 20 : ℝ) ^ 2))
        (bimodalW (1 / 20)) (bimodalBase i) (bimodalW_ne_zero (by norm_num))
        (by rw [bimodalBase_diff_neg h3 hi]; norm_num) (by linarith)
      rw [bimodalBase_diff_neg h3 hi] at hge
      have h2e := bimodalC_inv20_exp_le i (by nlinarith); dsimp [shrinkInt]; linarith
  have h9 : (1198 : ℝ) ≤ shrinkInt (1 / 20) 9 := by
    have hge := integral_optSchedule_X2_ge_of_neg (bimodalC 9 ((1 / 20 : ℝ) ^ 2))
      (bimodalW (1 / 20)) (bimodalBase 9) (bimodalW_ne_zero (by norm_num))
      (by norm_num [bimodalBase]) (by norm_num [bimodalBase, bimodalC, bimodalMean, bimodalVar])
    have h2e := bimodalC_inv20_exp_le 9
      (by norm_num [bimodalBase, bimodalC, bimodalMean, bimodalVar])
    rw [show bimodalBase 9 0 - bimodalBase 9 1 = -1200 by norm_num [bimodalBase]] at hge
    dsimp [shrinkInt]; linarith
  have hsum : (1250 : ℝ) ≤ ∑ i : Fin 10, shrinkInt (1 / 20) i := by
    rw [← Finset.add_sum_erase Finset.univ (shrinkInt (1 / 20)) (Finset.mem_univ (9 : Fin 10))]
    have hle : ∑ _ ∈ Finset.univ.erase (9 : Fin 10), (9 : ℝ) ≤
        ∑ i ∈ Finset.univ.erase (9 : Fin 10), shrinkInt (1 / 20) i :=
      Finset.sum_le_sum fun i hi ↦ hother i (Finset.ne_of_mem_erase hi)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (9 : Fin 10)),
      Finset.card_fin, nsmul_eq_mul] at hle; linarith
  exact (by norm_num : (125 : ℝ) ≤ (10 : ℝ)⁻¹ * 1250).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

private lemma bimodalP_mi_inv20_ge :
    ENNReal.ofReal (2 * (4 / 5 : ℝ) ^ 2) ≤
      condMutualInfoRV (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + (1 / 20 : ℝ) • ω.2)
        (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ ω.1.1) bimodalP := by
  let E : Set (Fin 10 × Fin 10) := {q | q.1 = q.2}
  refine bimodalP_mi_lower_of_comp bin10 bin10 measurable_bin10 measurable_bin10 E
    MeasurableSet.of_discrete (4 / 5) (by norm_num) fun b ↦ ?_
  let πb : Fin 10 × (Fin 2 → ℝ) → Fin 2 → ℝ := fun p ↦ bimodalPts b p.1
  have hπb : Measurable πb :=
    measurable_bimodalPts_pair.comp (measurable_const.prodMk measurable_fst)
  let φ : Fin 10 × (Fin 2 → ℝ) → Fin 10 × Fin 10 :=
    fun p ↦ (bin10 (πb p + (1 / 20 : ℝ) • p.2), bin10 (πb p))
  have hφ : Measurable φ :=
    (measurable_bin10.comp (hπb.add (measurable_snd.const_smul (1 / 20 : ℝ)))).prodMk
      (measurable_bin10.comp hπb)
  let ρ := (bimodalIdx.prod νZ2).map φ
  have htail : νZ2.real {z : Fin 2 → ℝ | (5 : ℝ) ≤ |z 0|} ≤ 1 / 100 := by
    have h1 := pi_gaussian_abs_ge_le 5 (by norm_num)
    have h2 := (Real.exp_le_exp.mpr (by norm_num : -(5 : ℝ) ^ 2 / 2 ≤ -((12 : ℕ) : ℝ))).trans
      (exp_neg_le_inv_two_pow 12)
    norm_num at h1 h2 ⊢; linarith
  have hterm : ∀ i : Fin 10, (99 / 100 : ℝ) ≤
      νZ2.real {z : Fin 2 → ℝ | bin10 (bimodalPts b i + (1 / 20 : ℝ) • z) = i} := fun i ↦ by
    have hm := measureReal_mono (μ := νZ2)
      (s₁ := {z : Fin 2 → ℝ | (5 : ℝ) ≤ |z 0|}ᶜ)
      (s₂ := {z : Fin 2 → ℝ | bin10 (bimodalPts b i + (1 / 20 : ℝ) • z) = i})
      (fun z hz ↦ bin10_ball (b := b) (i := i) (by
        have hz5 : |z 0| < 5 := lt_of_not_ge hz
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
        linarith)) (measure_ne_top _ _)
    rw [pi_gaussian_compl_abs_ge] at hm; linarith
  have hρE : (99 / 100 : ℝ) ≤ ρ.real E := by
    let S : Set (Fin 10 × (Fin 2 → ℝ)) := {p | bin10 (πb p + (1 / 20 : ℝ) • p.2) = p.1}
    have hS : MeasurableSet S := measurableSet_eq_fun
      (measurable_bin10.comp (hπb.add (measurable_snd.const_smul (1 / 20 : ℝ)))) measurable_fst
    rw [Measure.real, Measure.map_apply hφ MeasurableSet.of_discrete,
      show φ ⁻¹' E = S by ext p; simp [φ, E, S, πb, bin10_bimodalPts]]
    change (99 / 100 : ℝ) ≤ (bimodalIdx.prod νZ2).real S; rw [bimodalIdx_prod_real hS]
    have hsum : (10 * (99 / 100 : ℝ)) ≤ ∑ i : Fin 10, νZ2.real (Prod.mk i ⁻¹' S) := by
      simpa [S, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hterm i
    linarith
  have hprodE : (ρ.fst.prod ρ.snd).real E = 1 / 10 := by
    have hsnd : ∀ x : Fin 10, ρ.snd {x} = (10 : ℝ≥0∞)⁻¹ := fun x ↦ by
      rw [Measure.snd_apply (MeasurableSet.singleton x),
        Measure.map_apply hφ (measurable_snd (MeasurableSet.singleton x)),
        show φ ⁻¹' (Prod.snd ⁻¹' {x}) = ({x} : Set (Fin 10)) ×ˢ univ by
          ext p; simp [φ, πb, bin10_bimodalPts],
        Measure.prod_prod, measure_univ, mul_one, bimodalIdx_singleton]
    rw [Measure.real, Measure.prod_apply MeasurableSet.of_discrete,
      show (fun x : Fin 10 ↦ ρ.snd (Prod.mk x ⁻¹' E)) = fun _ ↦ (10 : ℝ≥0∞)⁻¹ from
        funext fun x ↦ by rw [show Prod.mk x ⁻¹' E = {x} by ext y; simp [E, eq_comm], hsnd x],
      lintegral_const, measure_univ, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  dsimp only; rw [hprodE]; exact (le_abs_self _).trans' (by linarith)

private lemma bimodalP_mi_150_le :
    condMutualInfoRV (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + (150 : ℝ) • ω.2)
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ ω.1.1) bimodalP ≤ ENNReal.ofReal (6 / 5) := by
  have hawgn := bimodalP_hasIsotropicAWGN 150 (by norm_num)
  have hmem : ∀ t : Fin 2, MemLp (fun ω ↦ bimodalPts ω.1.1 ω.1.2 t) 2 bimodalP := fun t ↦
    (memLp_two_iff_integrable_sq
      ((measurable_pi_apply t).comp hawgn.measurable_price).aestronglyMeasurable).mpr
      ((Integrable.of_finite : Integrable (fun q : Bool × Fin 10 ↦ (bimodalPts q.1 q.2 t) ^ 2)
        _).comp_fst _)
  refine (condMutualInfoRV_awgn_heteroscedastic_le hawgn hmem bimodalP_var_le).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Fin.sum_univ_two]
  have h0 : Real.log (1 + bimodalVar true 0 / 150 ^ 2) ≤ 3 * Real.log 2 :=
    (Real.log_le_log (by norm_num [bimodalVar])
      (by norm_num [bimodalVar] : 1 + bimodalVar true 0 / 150 ^ 2 ≤ 8)).trans_eq
      (by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num)
  have h1 : Real.log (1 + bimodalVar true 1 / 150 ^ 2) ≤ bimodalVar true 1 / 150 ^ 2 :=
    (Real.log_le_sub_one_of_pos (by norm_num [bimodalVar])).trans (by ring_nf; rfl)
  linarith [Real.log_two_lt_d9, (by norm_num [bimodalVar] : bimodalVar true 1 / 150 ^ 2 < 3 / 20)]

private lemma bimodalP_mi_pos_of_threshold {σ : ℝ} (_hσ : 0 < σ) (d : ℝ) (hd : 0 ≤ d)
    (hbound : ∀ b : Bool,
      let A (i : Fin 10) : Set (Fin 2 → ℝ) := {z | bimodalPts b i 0 + σ * z 0 < -590}
      d ≤ |(10 : ℝ)⁻¹ * νZ2.real (A 9) -
        ((10 : ℝ)⁻¹ * ∑ i : Fin 10, νZ2.real (A i)) * (10 : ℝ)⁻¹|) :
    ENNReal.ofReal (2 * d ^ 2) ≤
      condMutualInfoRV (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + σ • ω.2)
        (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ ω.1.1) bimodalP := by
  let f : (Fin 2 → ℝ) → Bool := fun s ↦ if s 0 < -590 then true else false
  have hf : Measurable f := Measurable.ite
    (measurableSet_lt (measurable_pi_apply 0) measurable_const) measurable_const measurable_const
  let E : Set (Bool × Bool) := {(true, true)}
  refine bimodalP_mi_lower_of_comp f f hf hf E MeasurableSet.of_discrete d hd fun b ↦ ?_
  let πb : Fin 10 × (Fin 2 → ℝ) → Fin 2 → ℝ := fun p ↦ bimodalPts b p.1
  have hπb : Measurable πb :=
    measurable_bimodalPts_pair.comp (measurable_const.prodMk measurable_fst)
  let φ : Fin 10 × (Fin 2 → ℝ) → Bool × Bool := fun p ↦ (f (πb p + σ • p.2), f (πb p))
  have hφ : Measurable φ :=
    (hf.comp (hπb.add (measurable_snd.const_smul σ))).prodMk (hf.comp hπb)
  let ρ := (bimodalIdx.prod νZ2).map φ
  have hg_iff : ∀ i : Fin 10, f (bimodalPts b i) = true ↔ i = 9 := fun i ↦ by
    cases b <;> fin_cases i <;> simp [f, bimodalPts, bimodalBase] <;> norm_num
  have hf_iff (i : Fin 10) (z : Fin 2 → ℝ) :
      f (bimodalPts b i + σ • z) = true ↔ bimodalPts b i 0 + σ * z 0 < -590 := by simp [f]
  let S9 : Set (Fin 10 × (Fin 2 → ℝ)) := {p | p.1 = 9 ∧ bimodalPts b 9 0 + σ * p.2 0 < -590}
  let S : Set (Fin 10 × (Fin 2 → ℝ)) := {p | bimodalPts b p.1 0 + σ * p.2 0 < -590}
  have hρE : ρ.real E =
      (10 : ℝ)⁻¹ * νZ2.real {z : Fin 2 → ℝ | bimodalPts b 9 0 + σ * z 0 < -590} := by
    have hS9 : MeasurableSet S9 := (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply 0).comp measurable_snd))) measurable_const)
    rw [Measure.real, Measure.map_apply hφ MeasurableSet.of_discrete, show φ ⁻¹' E = S9 by
      ext p; simp only [mem_preimage, φ, E, S9, πb, mem_singleton_iff, Prod.ext_iff,
        mem_ofPred_eq, hg_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hf_iff 9 p.2).mp (by simpa [h2] using h1)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hf_iff p.1 p.2).mpr (by simpa [h1] using h2), h1⟩⟩]
    change (bimodalIdx.prod νZ2).real S9 = _
    rw [bimodalIdx_prod_real hS9, Finset.sum_eq_single 9
      (fun i _ hi ↦ by simp [show Prod.mk i ⁻¹' S9 = ∅ by ext z; simp [S9, hi]]) (by simp)]
    congr 2; ext z; simp [S9]
  have hfst : ρ.fst.real {true} = (10 : ℝ)⁻¹ *
      ∑ i : Fin 10, νZ2.real {z : Fin 2 → ℝ | bimodalPts b i 0 + σ * z 0 < -590} := by
    have hS : MeasurableSet S := measurableSet_lt (((measurable_pi_apply 0).comp hπb).add
      (measurable_const.mul ((measurable_pi_apply 0).comp measurable_snd))) measurable_const
    rw [Measure.real, Measure.fst, Measure.map_map measurable_fst hφ,
      Measure.map_apply (measurable_fst.comp hφ) (MeasurableSet.singleton true),
      show (Prod.fst ∘ φ) ⁻¹' {true} = S by ext p; simp [φ, S, πb, hf_iff]]
    change (bimodalIdx.prod νZ2).real S = _; rw [bimodalIdx_prod_real hS]; rfl
  have hsnd : ρ.snd.real {true} = (10 : ℝ)⁻¹ := by
    rw [Measure.real, Measure.snd_apply (MeasurableSet.singleton true),
      Measure.map_apply hφ (measurable_snd (MeasurableSet.singleton true)),
      show φ ⁻¹' (Prod.snd ⁻¹' {true}) = ({9} : Set (Fin 10)) ×ˢ univ by
        ext p; simp [φ, πb, hg_iff],
      Measure.prod_prod, measure_univ, mul_one, bimodalIdx_singleton,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hprod : (ρ.fst.prod ρ.snd).real E = ρ.fst.real {true} * ρ.snd.real {true} := by
    rw [show E = ({true} : Set Bool) ×ˢ {true} by ext q; simp [E],
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  dsimp only; rw [hρE, hprod, hfst, hsnd]; exact hbound b

private lemma bimodalP_mi_150_ge :
    ENNReal.ofReal (2 * (1 / 12 : ℝ) ^ 2) ≤
      condMutualInfoRV (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + (150 : ℝ) • ω.2)
        (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ ω.1.1) bimodalP := by
  refine bimodalP_mi_pos_of_threshold (by norm_num) (1 / 12) (by norm_num) fun b ↦ ?_
  let A (i : Fin 10) : Set (Fin 2 → ℝ) := {z | bimodalPts b i 0 + 150 * z 0 < -590}
  have htail : νZ2.real {z : Fin 2 → ℝ | (4 : ℝ) ≤ |z 0|} ≤ 1 / 128 := by
    have h1 := pi_gaussian_abs_ge_le 4 (by norm_num)
    have h2 := (Real.exp_le_exp.mpr (by norm_num : -(4 : ℝ) ^ 2 / 2 ≤ -((8 : ℕ) : ℝ))).trans
      (exp_neg_le_inv_two_pow 8)
    norm_num at h1 h2 ⊢; linarith
  have hA9 : (127 / 128 : ℝ) ≤ νZ2.real (A 9) := by
    have hm := measureReal_mono (μ := νZ2) (s₁ := {z : Fin 2 → ℝ | (4 : ℝ) ≤ |z 0|}ᶜ)
      (s₂ := A 9) (fun z hz ↦ by
        have hzl : z 0 < 4 := (le_abs_self _).trans_lt (lt_of_not_ge hz)
        have hb9 : bimodalPts b 9 0 ≤ -1199.5 := by cases b <;> norm_num [bimodalPts, bimodalBase]
        change bimodalPts b 9 0 + 150 * z 0 < -590; linarith) (measure_ne_top _ _)
    rw [pi_gaussian_compl_abs_ge] at hm; linarith
  have hAother : ∀ i : Fin 10, i ≠ 9 → νZ2.real (A i) ≤ 1 / 128 := fun i hi ↦
    (measureReal_mono (s₁ := A i) (s₂ := {z : Fin 2 → ℝ | (4 : ℝ) ≤ |z 0|})
      (fun z (hz : bimodalPts b i 0 + 150 * z 0 < -590) ↦ (by
        linarith [bimodalPts_ge_ten (b := b) hi] : (4 : ℝ) ≤ -z 0).trans (neg_le_abs (z 0)))
      (measure_ne_top _ _)).trans htail
  have hA9_le : νZ2.real (A 9) ≤ 1 :=
    (measureReal_mono (μ := νZ2) (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hsum_le : ∑ i : Fin 10, νZ2.real (A i) ≤ 1 + 9 * (1 / 128) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ νZ2.real (A i))
      (Finset.mem_univ (9 : Fin 10))]
    have h : ∑ i ∈ Finset.univ.erase (9 : Fin 10), νZ2.real (A i) ≤
        ∑ _ ∈ Finset.univ.erase (9 : Fin 10), (1 / 128 : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ hAother i (Finset.ne_of_mem_erase hi)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (9 : Fin 10)),
      Finset.card_fin, nsmul_eq_mul] at h; linarith
  exact (le_abs_self _).trans' (by linarith)

private lemma bimodalP_mi_pos_of_gt {σ : ℝ} (hσ : 0 < σ) :
    0 < condMutualInfoRV (fun ω ↦ bimodalPts ω.1.1 ω.1.2 + σ • ω.2)
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) (fun ω ↦ ω.1.1) bimodalP := by
  let δ : ℝ := min 1 (609 / (2 * σ))
  have hδp : 0 < δ := lt_min zero_lt_one (div_pos (by norm_num) (by linarith))
  have hδl : δ < 609 / σ := (min_le_right _ _).trans_lt
    ((by ring : (609 : ℝ) / (2 * σ) = (609 / σ) / 2) ▸ half_lt_self (div_pos (by norm_num) hσ))
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
    (bimodalP_mi_pos_of_threshold hσ ((3 / 200 : ℝ) * δ) (by positivity) fun b ↦ ?_)
  let A (i : Fin 10) : Set (Fin 2 → ℝ) := {z | bimodalPts b i 0 + σ * z 0 < -590}
  let T0 : Set (Fin 2 → ℝ) := {z | z 0 < 0}
  let Tδ : Set (Fin 2 → ℝ) := {z | z 0 ∈ Ioc 0 δ}
  have hz0 : MeasurePreserving (fun z : Fin 2 → ℝ ↦ z 0) νZ2 (gaussianReal 0 1) :=
    measurePreserving_eval _ 0
  have hIio : νZ2.real T0 = 1 / 2 := by
    rw [show T0 = (fun z : Fin 2 → ℝ ↦ z 0) ⁻¹' Iio 0 from rfl, Measure.real,
      hz0.measure_preimage measurableSet_Iio.nullMeasurableSet]
    change (gaussianReal 0 1).real (Iio 0) = 1 / 2
    rw [gaussianReal_zero_Iio_eq_Ioi]; exact gaussianReal_zero_Ioi_half one_ne_zero
  have hIoc : δ / 6 ≤ νZ2.real Tδ := by
    rw [show Tδ = (fun z : Fin 2 → ℝ ↦ z 0) ⁻¹' Ioc 0 δ from rfl, Measure.real,
      hz0.measure_preimage measurableSet_Ioc.nullMeasurableSet]
    exact gaussianReal_one_Ioc_ge hδp.le (min_le_left _ _)
  have hA9 : 1 / 2 + δ / 6 ≤ νZ2.real (A 9) := by
    have hb9 : bimodalPts b 9 0 ≤ -1199.5 := by cases b <;> norm_num [bimodalPts, bimodalBase]
    have hsub : T0 ∪ Tδ ⊆ A 9 := by
      rintro z (hz | hz)
      · have := mul_neg_of_pos_of_neg hσ hz; change bimodalPts b 9 0 + σ * z 0 < -590; linarith
      · have hσz : σ * z 0 < 609 := (mul_le_mul_of_nonneg_left hz.2 hσ.le).trans_lt
          ((mul_lt_mul_of_pos_left hδl hσ).trans_eq (mul_div_cancel₀ _ hσ.ne'))
        change bimodalPts b 9 0 + σ * z 0 < -590; linarith
    have hd : Disjoint T0 Tδ := Set.disjoint_left.mpr fun z h1 h2 ↦ by
      change z 0 < 0 at h1; linarith [h2.1]
    have hm := measureReal_mono (μ := νZ2) hsub (measure_ne_top _ _)
    rw [measureReal_union hd (measurableSet_Ioc.preimage (measurable_pi_apply 0))
      (measure_ne_top _ _) (measure_ne_top _ _), hIio] at hm; linarith
  have hAother : ∀ i : Fin 10, i ≠ 9 → νZ2.real (A i) ≤ 1 / 2 := fun i hi ↦ by
    have := bimodalPts_ge_ten (b := b) hi
    exact (measureReal_mono (s₁ := A i) (s₂ := T0)
      (fun z (hz : bimodalPts b i 0 + σ * z 0 < -590) ↦
        neg_of_mul_neg_right (by linarith) hσ.le) (measure_ne_top _ _)).trans hIio.le
  have hsum_le : ∑ i : Fin 10, νZ2.real (A i) ≤ νZ2.real (A 9) + 9 * (1 / 2) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ νZ2.real (A i))
      (Finset.mem_univ (9 : Fin 10))]
    have he : ∑ i ∈ Finset.univ.erase (9 : Fin 10), νZ2.real (A i) ≤
        ∑ _ ∈ Finset.univ.erase (9 : Fin 10), (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ hAother i (Finset.ne_of_mem_erase hi)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (9 : Fin 10)),
      Finset.card_fin, nsmul_eq_mul] at he; linarith
  exact (by linarith : (3 / 200 : ℝ) * δ ≤ (10 : ℝ)⁻¹ * νZ2.real (A 9) -
    ((10 : ℝ)⁻¹ * ∑ i : Fin 10, νZ2.real (A i)) * (10 : ℝ)⁻¹).trans (le_abs_self _)

private lemma bimodalP_naive_150_ge :
    (120 + 1 / 5 : ℝ) ≤ expectedRevenue bimodalP
      (fun ω : Ω2 ↦ optSchedule X2 (naiveBid (bimodalPts ω.1.1 ω.1.2 + (150 : ℝ) • ω.2)))
      (fun ω ↦ bimodalPts ω.1.1 ω.1.2) := by
  have hr : Measurable (Function.uncurry fun (_ : Bool) ↦
      (naiveBid : (Fin 2 → ℝ) → Fin 2 → ℝ)) := by
    simp_rw [Function.uncurry_def, naiveBid_def]; exact measurable_snd
  rw [bimodalP_expectedRevenue_rule_eq hr 150]
  have hnf (b : Bool) (i : Fin 10) (z : Fin 2 → ℝ) :
      naiveBid (bimodalPts b i + (150 : ℝ) • z) = fun t ↦ bimodalPts b i t + 150 * z t :=
    funext fun _ ↦ by simp [naiveBid_apply]
  have htb : ∀ b : Bool, (36 / 11 + 1199 : ℝ) ≤ ∑ i : Fin 10,
      ∫ z : Fin 2 → ℝ, revenue (optSchedule X2 (naiveBid (bimodalPts b i + (150 : ℝ) • z)))
        (bimodalPts b i) ∂νZ2 := fun b ↦ by
    let f (i : Fin 10) : ℝ := ∫ z : Fin 2 → ℝ,
      revenue (optSchedule X2 (naiveBid (bimodalPts b i + (150 : ℝ) • z))) (bimodalPts b i) ∂νZ2
    have hten : ∀ i : Fin 10, i ≠ 9 → (4 / 11 : ℝ) ≤ f i := fun i hi ↦ by
      have hp : bimodalPts b i 0 - bimodalPts b i 1 = 10 ∨
          bimodalPts b i 0 - bimodalPts b i 1 = -10 := by
        rw [bimodalPts_sub_eq]; rcases lt_or_ge i.val 3 with h3 | h3
        exacts [Or.inl (bimodalBase_diff_pos h3), Or.inr (bimodalBase_diff_neg h3 hi)]
      dsimp [f]; simp_rw [hnf]; exact integral_optSchedule_X2_naive150_ten_ge (bimodalPts b i) hp
    have h9 : (1199 : ℝ) ≤ f 9 := by
      have hsub9 : bimodalPts b 9 0 - bimodalPts b 9 1 = -1200 := by
        rw [bimodalPts_sub_eq]; norm_num [bimodalBase]
      have hge := integral_optSchedule_X2_ge_of_neg (bimodalPts b 9) (fun _ ↦ 150)
        (bimodalPts b 9) (Or.inl (by norm_num)) (by linarith) (by linarith)
      rw [hsub9] at hge
      have hexp : Real.exp (-16) ≤ 1 / (2 : ℝ) ^ 16 := by simpa using exp_neg_le_inv_two_pow 16
      rw [show -(-1200 : ℝ) ^ 2 / (2 * ((150 : ℝ) ^ 2 + (150 : ℝ) ^ 2)) = -16 by norm_num] at hge
      dsimp [f]; simp_rw [hnf]; norm_num at hexp; linarith
    change (36 / 11 + 1199 : ℝ) ≤ ∑ i : Fin 10, f i
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (9 : Fin 10))]
    have he : ∑ _ ∈ Finset.univ.erase (9 : Fin 10), (4 / 11 : ℝ) ≤
        ∑ i ∈ Finset.univ.erase (9 : Fin 10), f i :=
      Finset.sum_le_sum fun i hi ↦ hten i (Finset.ne_of_mem_erase hi)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (9 : Fin 10)),
      Finset.card_fin, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat] at he
    linarith
  rw [Fintype.sum_bool]; linarith [htb true, htb false]

/-- **Section VI.C & VI.H non-monotonicity of Gaussian shrinkage plug-in revenue**: exhibits a
concrete non-Gaussian `Bool × Fin 10` mixture price law on `physicalStorageSetWithExclusion`, a
common Gaussian noise direction `Z`, and three strictly ordered noise levels
`0 < σ₁ < σ₂ < σ₃` inducing strictly reverse-ordered conditional mutual information
`0 < I(S₃; Π | C) < I(S₂; Π | C) < I(S₁; Π | C)` while heteroscedastic Gaussian shrinkage
plug-in revenue dips strictly below climatology at the middle noise level (`rev₂ < V₀ < rev₁` and
`rev₂ < rev₃`), demonstrating non-monotonicity in both `σ` and `I(S; Π | C)`. -/
theorem exists_gaussian_nonmonotone_revenue_witness :
    let Ω := (Bool × Fin 10) × (Fin 2 → ℝ)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Ω → Bool) (π Z : Ω → Fin 2 → ℝ)
      (μ₀ v : Bool → Fin 2 → ℝ) (X : Set (Fin 2 → ℝ))
      (σ₁ σ₂ σ₃ : ℝ),
      X = physicalStorageSetWithExclusion (n := 2) 1 1 2 1 1 1 ∧
      0 < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < σ₃ ∧
      (∃ ω₁ ω₂, C ω₁ ≠ C ω₂) ∧
      (let S₁ := fun ω ↦ π ω + σ₁ • Z ω
       let S₂ := fun ω ↦ π ω + σ₂ • Z ω
       let S₃ := fun ω ↦ π ω + σ₃ • Z ω
       let ε₁ := fun ω ↦ σ₁ • Z ω
       let ε₂ := fun ω ↦ σ₂ • Z ω
       let ε₃ := fun ω ↦ σ₃ • Z ω
       HasIsotropicAWGN C π S₁ ε₁ σ₁ P ∧
       HasIsotropicAWGN C π S₂ ε₂ σ₂ P ∧
       HasIsotropicAWGN C π S₃ ε₃ σ₃ P ∧
       (fun ω ↦ μ₀ (C ω)) =ᵐ[P] P[π | sigmaContext C] ∧
       (∀ t : Fin 2, P[fun ω ↦ (π ω t - μ₀ (C ω) t) ^ 2 | sigmaContext C] =ᵐ[P]
         fun ω ↦ v (C ω) t) ∧
       0 < InformationTheory.condMutualInfoRV S₃ π C P ∧
       InformationTheory.condMutualInfoRV S₃ π C P <
         InformationTheory.condMutualInfoRV S₂ π C P ∧
       InformationTheory.condMutualInfoRV S₂ π C P <
         InformationTheory.condMutualInfoRV S₁ π C P ∧
       let rev₁ := expectedRevenue P (fun ω ↦ optSchedule X
         (heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (σ₁ ^ 2) (S₁ ω))) π
       let rev₂ := expectedRevenue P (fun ω ↦ optSchedule X
         (heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (σ₂ ^ 2) (S₂ ω))) π
       let rev₃ := expectedRevenue P (fun ω ↦ optSchedule X
         (heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (σ₃ ^ 2) (S₃ ω))) π
       rev₂ < baselineValue X P C π ∧
       baselineValue X P C π < rev₁ ∧
       rev₂ < rev₃ ∧
       rev₁ ≤ bayesValue X P C S₁ π) := by
  dsimp only
  let C : Ω2 → Bool := fun ω ↦ ω.1.1
  let π : Ω2 → Fin 2 → ℝ := fun ω ↦ bimodalPts ω.1.1 ω.1.2
  let Z : Ω2 → Fin 2 → ℝ := fun ω ↦ ω.2
  have hC : Measurable C := measurable_fst.comp measurable_fst
  have hπ_int : Integrable π bimodalP :=
    (Integrable.of_finite : Integrable (fun q : Bool × Fin 10 ↦ bimodalPts q.1 q.2)
      (bimodalBool.prod bimodalIdx)).comp_fst _
  have hZ_law : HasLaw Z νZ2 bimodalP :=
    ⟨measurable_snd.aemeasurable, by change bimodalP.map Prod.snd = _; simp [bimodalP]⟩
  have hIndep : IndepFun (fun ω ↦ (C ω, π ω)) Z bimodalP :=
    (indepFun_prod measurable_id measurable_id).comp
      (Measurable.of_discrete : Measurable fun q : Bool × Fin 10 ↦ (q.1, bimodalPts q.1 q.2))
      measurable_id
  have htend := tendsto_expectedRevenue_shrinkage_eq_baselineValue isCompact_X2 X2_nonempty
    hC hπ_int measurable_snd hZ_law hIndep (v := bimodalVar)
    Measurable.of_discrete Measurable.of_discrete bimodalP_condExp_mean.symm
  rw [bimodalP_baselineValue_eq] at htend
  have hcap_tend : Tendsto (fun σ : ℝ ↦
      ∑ t : Fin 2, 2⁻¹ * Real.log (1 + bimodalVar true t / σ ^ 2)) atTop (𝓝 0) := by
    have hterm (t : Fin 2) : Tendsto
        (fun σ : ℝ ↦ 2⁻¹ * Real.log (1 + bimodalVar true t / σ ^ 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun σ : ℝ ↦ 1 + bimodalVar true t / σ ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := bimodalVar true t)).div_atTop
            (tendsto_pow_atTop (by decide : 2 ≠ 0)))
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      simpa using (tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hlog
    simpa [Fin.sum_univ_two] using (hterm 0).add (hterm 1)
  obtain ⟨σ₃, hσ₃_gt, hrev₃_gt, hcap₃_lt⟩ := ((eventually_gt_atTop (150 : ℝ)).and
    ((htend.eventually (Ioi_mem_nhds (a := (122 : ℝ)) (by norm_num))).and
      (hcap_tend.eventually (Iio_mem_nhds (a := 2 * (1 / 12 : ℝ) ^ 2) (by norm_num))))).exists
  have hσ₃_pos : 0 < σ₃ := by linarith
  have hawgn1 := bimodalP_hasIsotropicAWGN (1 / 20) (by norm_num)
  have hawgn2 := bimodalP_hasIsotropicAWGN 150 (by norm_num)
  have hawgn3 := bimodalP_hasIsotropicAWGN σ₃ hσ₃_pos
  have hmem : ∀ t : Fin 2, MemLp (fun ω ↦ π ω t) 2 bimodalP := fun t ↦
    (memLp_two_iff_integrable_sq
      ((measurable_pi_apply t).comp hawgn3.measurable_price).aestronglyMeasurable).mpr
      ((Integrable.of_finite : Integrable (fun q : Bool × Fin 10 ↦ (bimodalPts q.1 q.2 t) ^ 2)
        _).comp_fst _)
  refine ⟨bimodalP, inferInstance, C, π, Z, bimodalMean, bimodalVar, X2,
    1 / 20, 150, σ₃, rfl, by norm_num, by norm_num, hσ₃_gt,
    ⟨((false, 0), 0), ((true, 0), 0), by decide⟩,
    hawgn1, hawgn2, hawgn3, bimodalP_condExp_mean.symm, bimodalP_condExp_var,
    bimodalP_mi_pos_of_gt hσ₃_pos,
    (condMutualInfoRV_awgn_heteroscedastic_le hawgn3 hmem bimodalP_var_le).trans_lt
      (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hcap₃_lt).trans_le bimodalP_mi_150_ge),
    bimodalP_mi_150_le.trans_lt
      (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)).trans_le
        bimodalP_mi_inv20_ge),
    ?_, ?_, ?_,
    expectedRevenue_rule_le_bayesValue isCompact_X2 hC hawgn1.measurable_signal
      (measurable_optSchedule_heteroscedasticShrinkageBid isCompact_X2 X2_nonempty
        Measurable.of_discrete Measurable.of_discrete ((1 / 20 : ℝ) ^ 2))
      (fun _ ↦ optSchedule_mem isCompact_X2 X2_nonempty _) hπ_int⟩
  · rw [bimodalP_baselineValue_eq]; exact lt_of_le_of_lt bimodalP_shrink_150_le (by norm_num)
  · rw [bimodalP_baselineValue_eq]; exact lt_of_lt_of_le (by norm_num) bimodalP_shrink_inv20_ge
  · exact lt_of_le_of_lt bimodalP_shrink_150_le (by linarith)

/-- **Section VI.C & VI.H misspecified Gaussian shrinkage loss witness**: exhibits a concrete
`Bool × Fin 10` mixture price law on `physicalStorageSetWithExclusion` with isotropic AWGN at
$\sigma = 150$ where the heteroscedastic Gaussian shrinkage plug-in rule achieves revenue at most
`120`, strictly below both the naive plug-in rule (at least `120 + 1/5`) and the climatological
baseline `123 = V₀ ≤ V(S | C)`. -/
theorem exists_misspecified_shrinkage_loss_witness :
    let Ω := (Bool × Fin 10) × (Fin 2 → ℝ)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Ω → Bool) (π S ε : Ω → Fin 2 → ℝ)
      (μ₀ v : Bool → Fin 2 → ℝ) (X : Set (Fin 2 → ℝ)),
      X = physicalStorageSetWithExclusion (n := 2) 1 1 2 1 1 1 ∧
      (∃ ω₁ ω₂, C ω₁ ≠ C ω₂) ∧
      HasIsotropicAWGN C π S ε 150 P ∧
      (fun ω ↦ μ₀ (C ω)) =ᵐ[P] P[π | sigmaContext C] ∧
      (∀ t : Fin 2, P[fun ω ↦ (π ω t - μ₀ (C ω) t) ^ 2 | sigmaContext C] =ᵐ[P]
        fun ω ↦ v (C ω) t) ∧
      (let shrinkRev := expectedRevenue P (fun ω ↦ optSchedule X
         (heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (150 ^ 2) (S ω))) π
       let naiveRev := expectedRevenue P (fun ω ↦ optSchedule X (naiveBid (S ω))) π
       shrinkRev ≤ 120 ∧
       120 + 1 / 5 ≤ naiveRev ∧
       shrinkRev < naiveRev ∧
       shrinkRev < baselineValue X P C π ∧
       baselineValue X P C π ≤ bayesValue X P C S π) := by
  dsimp only
  let C : Ω2 → Bool := fun ω ↦ ω.1.1
  let π : Ω2 → Fin 2 → ℝ := fun ω ↦ bimodalPts ω.1.1 ω.1.2
  have hawgn := bimodalP_hasIsotropicAWGN 150 (by norm_num)
  refine ⟨bimodalP, inferInstance, C, π, fun ω ↦ π ω + (150 : ℝ) • ω.2,
    fun ω ↦ (150 : ℝ) • ω.2, bimodalMean, bimodalVar, X2, rfl,
    ⟨((false, 0), 0), ((true, 0), 0), by decide⟩, hawgn, bimodalP_condExp_mean.symm,
    bimodalP_condExp_var, bimodalP_shrink_150_le, bimodalP_naive_150_ge, ?_, ?_,
    baselineValue_le_bayesValue isCompact_X2 X2_nonempty (P := bimodalP)
      (measurable_fst.comp measurable_fst) hawgn.measurable_signal π⟩
  · linarith [bimodalP_shrink_150_le, bimodalP_naive_150_ge]
  · rw [bimodalP_baselineValue_eq]; linarith [bimodalP_shrink_150_le]

end NonmonotoneAndMisspecified

end Papers.arxiv_2608_08377
