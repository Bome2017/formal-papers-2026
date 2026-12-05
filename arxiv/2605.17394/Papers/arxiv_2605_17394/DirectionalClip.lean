module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Directional Weak-`L_p` Tail Transfer, Clipping Moments, and Clipping Bias

This module formalizes the scalar-clipping moment and bias analysis for the shared-randomness
two-point directional estimator from El Bakkali, Chayti, Zhang, Rahali, and Saadi
(`arXiv:2605.17394v1`).

## Main declarations

* **Abstract clipping bounds**: `clipping_bias_abstract`, `integrable_scalarClip_sq`,
  `clipped_second_moment_le`.
* **Directional tail transfer**: `directional_noise_tail_le`,
  `directional_noise_tail_le_of_hasLaw`, `directional_signal_tail_le`,
  `directional_total_tail_le`, `directional_total_tail_ge_le`,
  `directional_total_tail_ge_le_of_hasLaw`.
* **Integrability, FKM identity, and clipping bias**: `twoPointSample_integrable`,
  `twoPointSample_smul_integrable`, `integral_twoPointSample_smul_eq_gradient`,
  `clipping_bias_le`, `rscZoEstimator_integrable`, `integral_rscZoEstimator_eq`,
  `rscZoEstimator_bias_le`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{lem:hp-shared-clipped-bias-abstract}`: `clipping_bias_abstract`.
* `\label{lem:hp-shared-clipped-second-moment}`: `clipped_second_moment_le`.
* `\label{lem:hp-shared-directional-tail}`: `directional_noise_tail_le`,
  `directional_noise_tail_le_of_hasLaw`.
* `\label{lem:hp-shared-directional-signal-tail}`: `directional_signal_tail_le`.
* `\label{lem:hp-shared-directional-total-tail}`: `directional_total_tail_le`,
  `directional_total_tail_ge_le`, `directional_total_tail_ge_le_of_hasLaw`.
* `\label{lem:hp-shared-clipping-bias}`: `twoPointSample_integrable`,
  `twoPointSample_smul_integrable`, `integral_twoPointSample_smul_eq_gradient`,
  `clipping_bias_le`, `rscZoEstimator_integrable`, `integral_rscZoEstimator_eq`,
  `rscZoEstimator_bias_le`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti.Probability Topology PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Abstract Clipping Bias and Clipped Second Moment Under Weak-`L_p` Control -/

section AbstractClipping

private lemma integral_Ioi_zero_add_rpow {p τ : ℝ} (hp : 1 < p) (hτ : 0 < τ) :
    ∫ u : ℝ in Ioi 0, (u + τ) ^ (-p) = τ ^ (1 - p) / (p - 1) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t ↦ (t + τ) ^ (-p + 1) / (-p + 1)) ((x + τ) ^ (-p)) x := fun x hx ↦ by
    have hpos : 0 < x + τ := by linarith [mem_Ici.mp hx]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t + τ) ^ (-p + 1))
        ((-p + 1) * (x + τ) ^ (-p + 1 - 1)) x := by
      simpa using ((hasDerivAt_id x).add_const τ).rpow_const (p := -p + 1) (Or.inl hpos.ne')
    have hne : -p + 1 ≠ 0 := by linarith
    convert hpow.div_const (-p + 1) using 1
    field_simp [hne]; ring_nf
  have htend : Tendsto (fun t : ℝ ↦ (t + τ) ^ (-p + 1) / (-p + 1)) atTop
      (𝓝 (0 / (-p + 1))) :=
    Tendsto.div_const (by
      simpa only [neg_neg, Function.comp_def, id_eq] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(-p + 1))).comp
          (tendsto_atTop_add_const_right atTop τ tendsto_id)) (-p + 1)
  have hint := integrableOn_add_rpow_Ioi_of_lt (a := -p) (c := 0) (m := τ)
    (by linarith) (by linarith)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [zero_add, zero_div, zero_sub] at hval
  rw [hval, show -p + 1 = 1 - p by ring]
  have hne1 : p - 1 ≠ 0 := by linarith
  have hne2 : 1 - p ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

/-- Abstract clipping bias bound under weak-$L_p$ tail decay: for `p > 1`, `S > 0`, and `τ ≥ 4S`,
if `P(|Z| > t) ≤ 2^(2p + 1) S^p t^(-p)` for all `t ≥ 4S`, then `|Z - ψ_τ(Z)|` is integrable with
expectation at most `(2^(2p + 1) / (p - 1)) * S^p * τ^(1 - p)`. -/
theorem clipping_bias_abstract {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {p S τ : ℝ} (hp : 1 < p)
    (hS : 0 < S) (hτ : 4 * S ≤ τ)
    (htail : ∀ t, 4 * S ≤ t → P.real {ω | t < |Z ω|} ≤ 2 ^ (2 * p + 1) * S ^ p * t ^ (-p)) :
    Integrable (fun ω ↦ |Z ω - scalarClip τ (Z ω)|) P ∧
      ∫ ω, |Z ω - scalarClip τ (Z ω)| ∂P ≤ 2 ^ (2 * p + 1) / (p - 1) * S ^ p * τ ^ (1 - p) := by
  have hτ_pos : 0 < τ := by linarith
  let f : Ω → ℝ := fun ω ↦ max (|Z ω| - τ) 0
  have hf_eq : (fun ω ↦ |Z ω - scalarClip τ (Z ω)|) = f :=
    funext fun ω ↦ abs_sub_scalarClip hτ_pos.le (Z ω)
  have hf_nn : 0 ≤ᵐ[P] f := ae_of_all P fun ω ↦ le_max_right _ _
  have hf_mble : AEMeasurable f P :=
    ((continuous_abs.sub continuous_const).max continuous_const).measurable.comp_aemeasurable hZ
  let C : ℝ := 2 ^ (2 * p + 1) * S ^ p
  let g : ℝ → ℝ := fun u ↦ C * (u + τ) ^ (-p)
  have hg_int : IntegrableOn g (Ioi 0) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (a := -p) (c := 0) (m := τ)
      (by linarith) (by linarith)).const_mul C
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hu]) (-p))
  have hbound_lint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ∫⁻ u in Ioi 0, ENNReal.ofReal (g u) := by
    rw [lintegral_eq_lintegral_meas_lt P hf_nn hf_mble]
    refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
    have hset : P {ω | u < f ω} = P {ω | u + τ < |Z ω|} := by
      congr 1; ext ω
      simp only [f, mem_ofPred_eq, lt_max_iff, (mem_Ioi.mp hu).not_gt, or_false,
        lt_sub_iff_add_lt]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (htail (u + τ) (by linarith [mem_Ioi.mp hu]))
  have hg_eq_lint : ∫⁻ u in Ioi 0, ENNReal.ofReal (g u) = ENNReal.ofReal (∫ u in Ioi 0, g u) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  have hf_int : Integrable f P := by
    refine ⟨hf_mble.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) from
        funext fun ω ↦ Real.eNorm_of_nonneg (le_max_right _ _)]
    exact hbound_lint.trans_lt (by rw [hg_eq_lint]; exact ENNReal.ofReal_lt_top)
  have hint_le : ∫ ω, f ω ∂P ≤ ∫ u in Ioi 0, g u := by
    rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_mble.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hbound_lint.trans_eq hg_eq_lint)).trans_eq
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn))
  have hg_val : ∫ u in Ioi 0, g u = 2 ^ (2 * p + 1) / (p - 1) * S ^ p * τ ^ (1 - p) := by
    rw [show (∫ u in Ioi 0, g u) = C * ∫ u in Ioi 0, (u + τ) ^ (-p) from integral_const_mul C _,
      integral_Ioi_zero_add_rpow hp hτ_pos]
    dsimp [C]; ring
  rw [hf_eq]; exact ⟨hf_int, hint_le.trans_eq hg_val⟩

/-- Boundedness and integrability of the squared clipped random variable `scalarClip τ (Z ω) ^ 2`
on any finite measure space for `0 ≤ τ`. -/
theorem integrable_scalarClip_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun ω ↦ scalarClip τ (Z ω) ^ 2) P := by
  have hm : AEMeasurable (fun ω ↦ scalarClip τ (Z ω) ^ 2) P :=
    ((continuous_scalarClip hτ).pow 2).measurable.comp_aemeasurable hZ
  refine Integrable.of_bound hm.aestronglyMeasurable (τ ^ 2) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_scalarClip_le hτ (Z ω)) 2

/-- Clipped second-moment bound under weak-$L_p$ tail control: for `p ≤ 2`, `S > 0`, and
`τ ≥ 4S`, `∫ (ψ_τ(Z))^2 ≤ 64 * S^p * τ^(2 - p) * (1 + log(τ / S))`. -/
theorem clipped_second_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {p S τ : ℝ}
    (hp2 : p ≤ 2) (hS : 0 < S) (hτ : 4 * S ≤ τ)
    (htail : ∀ t, 4 * S ≤ t → P.real {ω | t < |Z ω|} ≤ 2 ^ (2 * p + 1) * S ^ p * t ^ (-p)) :
    ∫ ω, scalarClip τ (Z ω) ^ 2 ∂P ≤ 64 * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S)) := by
  have hτ_pos : 0 < τ := by linarith
  have hτ0 : 0 ≤ τ := hτ_pos.le
  let Y : Ω → ℝ := fun ω ↦ min |Z ω| τ
  have hY_sq : (fun ω ↦ scalarClip τ (Z ω) ^ 2) = fun ω ↦ Y ω ^ 2 := funext fun ω ↦ by
    rw [← sq_abs (scalarClip τ (Z ω)), abs_scalarClip_eq_min hτ0 (Z ω)]
  have hY_nn : 0 ≤ᵐ[P] Y := ae_of_all P fun ω ↦ le_min (abs_nonneg _) hτ0
  have hY_mble : AEMeasurable Y P :=
    (continuous_abs.min continuous_const).measurable.comp_aemeasurable hZ
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P hY_nn hY_mble (g := fun t : ℝ ↦ 2 * t)
    (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg zero_le_two (mem_Ioi.mp ht).le)
  simp_rw [show ∀ ω, ∫ t in (0 : ℝ)..(Y ω), 2 * t = Y ω ^ 2 from fun ω ↦ by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring] at hlayer
  let F : ℝ → ℝ≥0∞ := fun t ↦ P {ω | t < Y ω} * ENNReal.ofReal (2 * t)
  have hsplit_top : ∫⁻ t in Ioi 0, F t = ∫⁻ t in Ioo 0 τ, F t := by
    rw [← Ioo_union_Ici_eq_Ioi hτ_pos, lintegral_union measurableSet_Ici
      (disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge (mem_Ici.mp ht2) (mem_Ioo.mp ht1).2)]
    have hzero : ∫⁻ t in Ici τ, F t = 0 :=
      (setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
        have hempty : {ω | t < Y ω} = ∅ := by
          ext ω; simp only [Y, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (min_le_right _ _).trans (mem_Ici.mp ht)
        dsimp only [F]; rw [hempty, measure_empty, zero_mul]).trans lintegral_zero
    rw [hzero, add_zero]
  let I₁ : Set ℝ := Ioo 0 τ ∩ Iic (4 * S)
  let I₂ : Set ℝ := Ioo (4 * S) τ
  have hI_union : Ioo 0 τ = I₁ ∪ I₂ := by
    ext t; simp only [I₁, I₂, mem_union, mem_inter_iff, mem_Ioo, mem_Iic]
    exact ⟨fun ht ↦ (le_or_gt t (4 * S)).imp (⟨ht, ·⟩) (⟨·, ht.2⟩),
      Or.rec And.left fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
  have hF_I₁ : ∫⁻ t in I₁, F t ≤ ENNReal.ofReal (16 * S ^ 2) := by
    have hle1 : ∫⁻ t in I₁, F t ≤ ∫⁻ t in Ioc 0 (4 * S), ENNReal.ofReal (2 * t) := by
      refine (setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Iic) fun t ht ↦ ?_).trans
        (lintegral_mono_set fun t ht ↦ ⟨ht.1.1, ht.2⟩)
      calc P {ω | t < Y ω} * ENNReal.ofReal (2 * t)
          ≤ 1 * ENNReal.ofReal (2 * t) := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal (2 * t) := one_mul _
    have hint1 : IntegrableOn (fun t : ℝ ↦ 2 * t) (Ioc 0 (4 * S)) volume :=
      (continuous_const.mul continuous_id : Continuous fun t : ℝ ↦ 2 * t).integrableOn_Ioc
    refine hle1.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        mul_nonneg zero_le_two (mem_Ioc.mp ht).1.le),
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 4 * S),
      intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  let K : ℝ := 2 ^ (2 * p + 2) * S ^ p * τ ^ (2 - p)
  have hK_nn : 0 ≤ K := by positivity
  have hF_I₂ : ∫⁻ t in I₂, F t ≤ ENNReal.ofReal (K * Real.log (τ / (4 * S))) := by
    have hle2 : ∫⁻ t in I₂, F t ≤ ∫⁻ t in Ioc (4 * S) τ, ENNReal.ofReal (K * t⁻¹) := by
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
        (lintegral_mono_set Ioo_subset_Ioc_self)
      obtain ⟨ht1, ht2⟩ := mem_Ioo.mp ht
      have ht_pos : 0 < t := by linarith
      have hP : P {ω | t < Y ω} ≤ ENNReal.ofReal (2 ^ (2 * p + 1) * S ^ p * t ^ (-p)) := by
        rw [show {ω | t < Y ω} = {ω | t < |Z ω|} from by ext ω; simp [Y, ht2],
          ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (htail t ht1.le)
      have hmul : P {ω | t < Y ω} * ENNReal.ofReal (2 * t) ≤
          ENNReal.ofReal (2 ^ (2 * p + 1) * S ^ p * t ^ (-p) * (2 * t)) :=
        (mul_le_mul_of_nonneg_right hP zero_le).trans_eq
          (ENNReal.ofReal_mul (by positivity : 0 ≤ 2 ^ (2 * p + 1) * S ^ p * t ^ (-p))).symm
      refine hmul.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : (2 : ℝ) ^ (2 * p + 1) * 2 = 2 ^ (2 * p + 2) := by
        calc (2 : ℝ) ^ (2 * p + 1) * 2 = 2 ^ (2 * p + 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = 2 ^ (2 * p + 1 + 1) := (Real.rpow_add zero_lt_two _ _).symm
          _ = 2 ^ (2 * p + 2) := by ring_nf
      have htp : t ^ (-p) * t = t⁻¹ * t ^ (2 - p) := by
        calc t ^ (-p) * t = t ^ (-p) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((-1 : ℝ) + (2 - p)) := by rw [← Real.rpow_add ht_pos]; ring_nf
          _ = t⁻¹ * t ^ (2 - p) := by rw [Real.rpow_add ht_pos, Real.rpow_neg_one]
      have htτ : t ^ (2 - p) ≤ τ ^ (2 - p) := Real.rpow_le_rpow ht_pos.le ht2.le (by linarith)
      calc 2 ^ (2 * p + 1) * S ^ p * t ^ (-p) * (2 * t)
          = (2 ^ (2 * p + 1) * 2) * S ^ p * (t ^ (-p) * t) := by ring
        _ = 2 ^ (2 * p + 2) * S ^ p * (t⁻¹ * t ^ (2 - p)) := by rw [h2, htp]
        _ ≤ 2 ^ (2 * p + 2) * S ^ p * (t⁻¹ * τ ^ (2 - p)) := by gcongr
        _ = K * t⁻¹ := by dsimp [K]; ring
    have hint2 : IntegrableOn (fun t : ℝ ↦ K * t⁻¹) (Ioc (4 * S) τ) volume :=
      ((ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ continuousOn_id fun t ht ↦
        ((by linarith : 0 < 4 * S).trans_le (mem_Icc.mp ht).1).ne')).mono_set
          Ioc_subset_Icc_self).const_mul K
    have hnn2 : 0 ≤ᵐ[volume.restrict (Ioc (4 * S) τ)] fun t : ℝ ↦ K * t⁻¹ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        mul_nonneg hK_nn (inv_nonneg.mpr (by linarith [(mem_Ioc.mp ht).1]))
    have h0_notMem : (0 : ℝ) ∉ uIcc (4 * S) τ := by
      rw [uIcc_of_le hτ]; exact fun h0 ↦ by linarith [h0.1]
    refine hle2.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2, ← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_const_mul, integral_inv h0_notMem]
  have hlog_nn : 0 ≤ Real.log (τ / (4 * S)) :=
    Real.log_nonneg ((one_le_div (by linarith : 0 < 4 * S)).mpr hτ)
  have hI_disj : Disjoint I₁ I₂ := by
    rw [disjoint_left]; intro t ht1 ht2
    exact not_lt_of_ge (mem_Iic.mp ht1.2) (mem_Ioo.mp ht2).1
  have hlint_bound : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤
      ENNReal.ofReal (16 * S ^ 2 + K * Real.log (τ / (4 * S))) := by
    calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P
        = (∫⁻ t in I₁, F t) + ∫⁻ t in I₂, F t := by
          rw [hlayer, hsplit_top, hI_union, lintegral_union measurableSet_Ioo hI_disj]
      _ ≤ ENNReal.ofReal (16 * S ^ 2) + ENNReal.ofReal (K * Real.log (τ / (4 * S))) :=
          add_le_add hF_I₁ hF_I₂
      _ = ENNReal.ofReal (16 * S ^ 2 + K * Real.log (τ / (4 * S))) :=
          (ENNReal.ofReal_add (by positivity) (mul_nonneg hK_nn hlog_nn)).symm
  have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    rw [← hY_sq]; exact integrable_scalarClip_sq hZ hτ0
  have hbochner : ∫ ω, scalarClip τ (Z ω) ^ 2 ∂P ≤ 16 * S ^ 2 + K * Real.log (τ / (4 * S)) := by
    rw [hY_sq, integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
      hY_sq_int.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_bound).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (by positivity) (mul_nonneg hK_nn hlog_nn)))
  have hS_sq : S ^ 2 ≤ S ^ p * τ ^ (2 - p) := by
    calc S ^ 2 = S ^ (p + (2 - p)) := by rw [← Real.rpow_two]; ring_nf
      _ = S ^ p * S ^ (2 - p) := Real.rpow_add hS p (2 - p)
      _ ≤ S ^ p * τ ^ (2 - p) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hS.le (by linarith) (by linarith)) (Real.rpow_nonneg hS.le p)
  have hlog_le : Real.log (τ / (4 * S)) ≤ Real.log (τ / S) :=
    Real.log_le_log (div_pos hτ_pos (by linarith))
      (by rw [div_le_div_iff₀ (by linarith : 0 < 4 * S) hS]; nlinarith)
  have hlog_pos : 0 ≤ Real.log (τ / S) := Real.log_nonneg ((one_le_div hS).mpr (by linarith))
  have hK_le : K ≤ 64 * S ^ p * τ ^ (2 - p) := by
    have h2pow : (2 : ℝ) ^ (2 * p + 2) ≤ 64 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * p + 2 ≤ 6)).trans_eq
        (by norm_num)
    dsimp [K]; gcongr
  calc ∫ ω, scalarClip τ (Z ω) ^ 2 ∂P
      ≤ 16 * S ^ 2 + K * Real.log (τ / (4 * S)) := hbochner
    _ ≤ 16 * (S ^ p * τ ^ (2 - p)) + (64 * S ^ p * τ ^ (2 - p)) * Real.log (τ / S) := by gcongr
    _ ≤ 64 * S ^ p * τ ^ (2 - p) + 64 * S ^ p * τ ^ (2 - p) * Real.log (τ / S) := by
        have : 0 ≤ S ^ p * τ ^ (2 - p) :=
          mul_nonneg (Real.rpow_nonneg hS.le p) (Real.rpow_nonneg hτ0 (2 - p))
        nlinarith
    _ = 64 * S ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S)) := by ring

end AbstractClipping

/-! ### 2. Directional Weak-`L_p` Tail Transfer -/

section DirectionalTails

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h; simp at this⟩⟩

private lemma measurable_twoPointSample_at {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
      twoPointSample μ F x q.1 q.2) :=
  (hF.measurable_twoPointSample μ).comp (measurable_const.prodMk measurable_id)

/-- Weak-$L_p$ tail bound for the stochastic deviation of the shared-randomness two-point
directional estimate around `twoPointDiff μ (popObj ℙ F) x u`. -/
theorem directional_noise_tail_le {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 1 ≤ s) :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ).real
        {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ |
          (σ / Real.sqrt d + L * μ) * s <
            |twoPointSample μ F x q.1 q.2 -
              Optimization.twoPointDiff μ (popObj ℙ F) x
                (q.1 : EuclideanSpace ℝ (Fin d))|} ≤
      s ^ (-p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  let E := EuclideanSpace ℝ (Fin d); let μS := uniformSphereMeasure E; let ν := μS.prod ℙ
  let ζ : Ξ → E := fun ξ ↦ gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x
  have hζ_meas : Measurable ζ := (hF.measurable_gradient x).sub measurable_const
  let A : Set (Metric.sphere (0 : E) 1 × Ξ) :=
    {q | (σ / Real.sqrt d + L * μ) * s <
      |twoPointSample μ F x q.1 q.2 - Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E)|}
  let r : ℝ := (σ / Real.sqrt d) * s
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hr : 0 < r := mul_pos (div_pos hN.sigma_pos hd_pos) (zero_lt_one.trans_le hs)
  let B : Set (Metric.sphere (0 : E) 1 × Ξ) := {q | r < |⟪ζ q.2, (q.1 : E)⟫_ℝ|}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const <|
    continuous_abs.measurable.comp (continuous_inner.measurable.comp
      ((hζ_meas.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)))
  let N : Set Ξ := {ξ | ¬ Optimization.IsGradSmooth L (fun y ↦ F y ξ)}
  have hAN_sub : A ⊆ B ∪ univ ×ˢ N := fun q hq ↦ by
    by_cases hqN : q.2 ∈ N
    · exact Or.inr ⟨mem_univ _, hqN⟩
    · refine Or.inl ?_
      have hrem := Optimization.abs_twoPointDiff_sub_twoPointDiff_sub_inner_le (not_not.mp hqN)
        hF.isGradSmooth_popObj hμ x (norm_eq_of_mem_sphere q.1)
      have hadd := abs_add_le (Optimization.twoPointDiff μ (fun y ↦ F y q.2) x (q.1 : E) -
        Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E) - ⟪ζ q.2, (q.1 : E)⟫_ℝ)
        ⟪ζ q.2, (q.1 : E)⟫_ℝ
      rw [sub_add_cancel] at hadd
      have hLμ : L * μ ≤ L * μ * s := le_mul_of_one_le_right (mul_nonneg hF.nonneg hμ.le) hs
      simp only [B, mem_ofPred_eq]; simp only [A, mem_ofPred_eq] at hq
      rw [twoPointSample_def] at hq; linarith
  have hν_AB : ν A ≤ ν B := (measure_mono hAN_sub).trans <| (measure_union_le _ _).trans_eq <| by
    dsimp only [ν]; rw [Measure.prod_prod, ae_iff.mp hF.ae_isGradSmooth, mul_zero, add_zero]
  let e₀ : Metric.sphere (0 : E) 1 :=
    ⟨(EuclideanSpace.single (0 : Fin d) (1 : ℝ) : E),
      mem_sphere_zero_iff_norm.mpr (by dsimp [E]; simp)⟩
  let B' : Set (Metric.sphere (0 : E) 1 × Ξ) := {q | r < ‖ζ q.2‖ * |⟪(e₀ : E), (q.1 : E)⟫_ℝ|}
  have hB'_meas : MeasurableSet B' := measurableSet_lt measurable_const <|
    (hζ_meas.comp measurable_snd).norm.mul
      ((continuous_const.inner continuous_subtype_val).abs.measurable.comp measurable_fst)
  have hrot : ∀ ξ : Ξ, μS ((fun u ↦ (u, ξ)) ⁻¹' B) = μS ((fun u ↦ (u, ξ)) ⁻¹' B') := fun ξ ↦ by
    have happ := congr_arg (fun m : Measure ℝ ↦ m (Ioi r))
      (Optimization.map_abs_inner_uniformSphereMeasure_eq (ζ ξ) e₀)
    have hm1 : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ |⟪ζ ξ, (u : E)⟫_ℝ|) :=
      (by fun_prop : Continuous fun u : Metric.sphere (0 : E) 1 ↦ |⟪ζ ξ, (u : E)⟫_ℝ|).measurable
    have hm2 : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ ‖ζ ξ‖ * |⟪(e₀ : E), (u : E)⟫_ℝ|) :=
      (by fun_prop : Continuous
        fun u : Metric.sphere (0 : E) 1 ↦ ‖ζ ξ‖ * |⟪(e₀ : E), (u : E)⟫_ℝ|).measurable
    rwa [Measure.map_apply hm1 measurableSet_Ioi, Measure.map_apply hm2 measurableSet_Ioi] at happ
  have hν_B : ν B = ∫⁻ u : Metric.sphere (0 : E) 1, ℙ (Prod.mk u ⁻¹' B') ∂μS := by
    calc ν B = ∫⁻ ξ : Ξ, μS ((fun u ↦ (u, ξ)) ⁻¹' B) ∂ℙ := Measure.prod_apply_symm hB_meas
      _ = ∫⁻ ξ : Ξ, μS ((fun u ↦ (u, ξ)) ⁻¹' B') ∂ℙ := lintegral_congr hrot
      _ = ν B' := (Measure.prod_apply_symm hB'_meas).symm
      _ = ∫⁻ u : Metric.sphere (0 : E) 1, ℙ (Prod.mk u ⁻¹' B') ∂μS := Measure.prod_apply hB'_meas
  have hp0 : 0 < p := zero_lt_one.trans hN.one_lt_p
  have hu_bound : ∀ u : Metric.sphere (0 : E) 1,
      ℙ (Prod.mk u ⁻¹' B') ≤ ENNReal.ofReal ((σ / r) ^ p * |⟪(e₀ : E), (u : E)⟫_ℝ| ^ p) := by
    intro u; let a : ℝ := |⟪(e₀ : E), (u : E)⟫_ℝ|
    rcases (abs_nonneg ⟪(e₀ : E), (u : E)⟫_ℝ).eq_or_lt with ha0 | ha_pos
    · have hempty : Prod.mk u ⁻¹' B' = ∅ := by
        ext ξ; simp only [B', preimage_ofPred_eq, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_lt]
        change ‖ζ ξ‖ * a ≤ r; dsimp [a]; rw [← ha0, mul_zero]; exact hr.le
      rw [hempty, measure_empty]; exact bot_le
    · have ha_pos' : 0 < a := ha_pos
      have hsub : Prod.mk u ⁻¹' B' = {ξ | r / a < ‖ζ ξ‖} := by
        ext ξ; simp only [B', preimage_ofPred_eq, mem_ofPred_eq, div_lt_iff₀ ha_pos']; rfl
      rw [hsub, ← ENNReal.ofReal_toReal (measure_ne_top ℙ _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ((hN.tail_le x (div_pos hr ha_pos')).trans_eq ?_)
      rw [div_div_eq_mul_div, mul_div_right_comm,
        Real.mul_rpow (div_nonneg hN.sigma_pos.le hr.le) (abs_nonneg _)]
  let g : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ (σ / r) ^ p * |⟪(e₀ : E), (u : E)⟫_ℝ| ^ p
  have hg_cont : Continuous g := continuous_const.mul
    (((continuous_const.inner continuous_subtype_val).abs).rpow_const fun _ ↦ Or.inr hp0.le)
  have hg_int : Integrable g μS :=
    let ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp
      (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hg_cont.continuousOn
    Integrable.of_bound hg_cont.aestronglyMeasurable C (ae_of_all _ fun u ↦ hC u trivial)
  have hg_nn : 0 ≤ᵐ[μS] g := ae_of_all _ fun u ↦
    mul_nonneg (Real.rpow_nonneg (div_nonneg hN.sigma_pos.le hr.le) p)
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hmom : ∫ u, g u ∂μS ≤ s ^ (-p) := by
    have hint_mom := Optimization.integral_abs_inner_rpow_uniformSphereMeasure_le hp0 hN.p_le_two
      (e₀ : E)
    rw [norm_eq_of_mem_sphere e₀, finrank_euclideanSpace_fin] at hint_mom
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    calc ∫ u, g u ∂μS
        = (σ / r) ^ p * ∫ u, |⟪(e₀ : E), (u : E)⟫_ℝ| ^ p ∂μS := integral_const_mul _ _
      _ ≤ (σ / r) ^ p * (1 / Real.sqrt d) ^ p := mul_le_mul_of_nonneg_left hint_mom
          (Real.rpow_nonneg (div_nonneg hN.sigma_pos.le hr.le) p)
      _ = (σ / r * (1 / Real.sqrt d)) ^ p :=
          (Real.mul_rpow (div_nonneg hN.sigma_pos.le hr.le) (by positivity)).symm
      _ = s ^ (-p) := by
          rw [show σ / r * (1 / Real.sqrt d) = s⁻¹ by
            dsimp [r]; field_simp [hN.sigma_pos.ne', hd_pos.ne', hs_pos.ne'],
            Real.inv_rpow hs_pos.le, Real.rpow_neg hs_pos.le]
  calc ν.real A ≤ (ν B).toReal := ENNReal.toReal_mono (measure_ne_top ν B) hν_AB
    _ ≤ (ENNReal.ofReal (∫ u, g u ∂μS)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
        rw [hν_B, ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]; exact lintegral_mono hu_bound
    _ = ∫ u, g u ∂μS := ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)
    _ ≤ s ^ (-p) := hmom

/-- Pushforward version of `directional_noise_tail_le` for any pair `(U, Ξ_)` whose joint law
under `P` equals `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ`. -/
theorem directional_noise_tail_le_of_hasLaw {d : ℕ} [NeZero d] {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {Ξ_ : Ω → Ξ}
    (hU : AEMeasurable U P) (hΞ : AEMeasurable Ξ_ P)
    (hlaw : P.map (fun ω ↦ (U ω, Ξ_ ω)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 1 ≤ s) :
    P.real {ω | (σ / Real.sqrt d + L * μ) * s <
        |twoPointSample μ F x (U ω) (Ξ_ ω) -
          Optimization.twoPointDiff μ (popObj ℙ F) x (U ω : EuclideanSpace ℝ (Fin d))|} ≤
      s ^ (-p) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set (Metric.sphere (0 : E) 1 × Ξ) :=
    {q | (σ / Real.sqrt d + L * μ) * s <
      |twoPointSample μ F x q.1 q.2 - Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E)|}
  have hc := hF.isGradSmooth_popObj.differentiable.continuous
  have hD_meas : Measurable (fun q : Metric.sphere (0 : E) 1 × Ξ ↦
      Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E)) := by
    have hcont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
        Optimization.twoPointDiff μ (popObj ℙ F) x (u : E)) := by
      simp_rw [Optimization.twoPointDiff_def]
      exact ((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))).div_const (2 * μ)
    exact hcont.measurable.comp measurable_fst
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const <|
    continuous_abs.measurable.comp ((measurable_twoPointSample_at hF μ x).sub hD_meas)
  rw [show {ω | (σ / Real.sqrt d + L * μ) * s <
      |twoPointSample μ F x (U ω) (Ξ_ ω) -
        Optimization.twoPointDiff μ (popObj ℙ F) x (U ω : E)|} =
      (fun ω ↦ (U ω, Ξ_ ω)) ⁻¹' A from rfl,
    measureReal_def, ← Measure.map_apply₀ (hU.prodMk hΞ) hA_meas.nullMeasurableSet, hlaw]
  exact directional_noise_tail_le hF hN hμ x hs

/-- Localized weak-$L_p$ tail bound for the noiseless two-point directional signal `D_μ f(x, u)`
at any point `x` with `f x - fStar f ≤ 4 * smoothedGap f x₀ L μ`. -/
theorem directional_signal_tail_le {d : ℕ} [NeZero d] {L p μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Optimization.IsGradSmooth L f)
    (hbdd : BddBelow (Set.range f)) (hp0 : 0 < p) (hp2 : p ≤ 2) (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : f x - fStar f ≤ 4 * smoothedGap f x₀ L μ)
    {s : ℝ} (hs : 1 ≤ s) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (Real.sqrt (8 * L * smoothedGap f x₀ L μ) / Real.sqrt d + L * μ) * s <
            |Optimization.twoPointDiff μ f x (u : EuclideanSpace ℝ (Fin d))|} ≤
      s ^ (-p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  let E := EuclideanSpace ℝ (Fin d); let μS := uniformSphereMeasure E; let g := gradient f x
  have hg_sq : ‖g‖ ^ 2 ≤ 8 * L * smoothedGap f x₀ L μ := by
    calc ‖g‖ ^ 2 ≤ 2 * L * (f x - fStar f) := norm_gradient_sq_le_two_mul_sub_fStar hf hbdd x
      _ ≤ 2 * L * (4 * smoothedGap f x₀ L μ) :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg zero_le_two hf.nonneg)
      _ = 8 * L * smoothedGap f x₀ L μ := by ring
  have hg_le : ‖g‖ ≤ Real.sqrt (8 * L * smoothedGap f x₀ L μ) := Real.le_sqrt_of_sq_le hg_sq
  have hdiff_bound : ∀ u : Metric.sphere (0 : E) 1,
      |Optimization.twoPointDiff μ f x (u : E)| ≤ |⟪g, (u : E)⟫_ℝ| + L * μ / 2 := fun u ↦ by
    have hrem := hf.abs_twoPointDiff_sub_inner_gradient_le_of_norm_eq_one hμ x
      (norm_eq_of_mem_sphere u)
    linarith [abs_sub_abs_le_abs_sub (Optimization.twoPointDiff μ f x (u : E)) ⟪g, (u : E)⟫_ℝ]
  have hLμ_le : L * μ / 2 ≤ L * μ * s :=
    (by linarith [mul_nonneg hf.nonneg hμ.le] : L * μ / 2 ≤ L * μ).trans
      (le_mul_of_one_le_right (mul_nonneg hf.nonneg hμ.le) hs)
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  rcases (Real.sqrt_nonneg (8 * L * smoothedGap f x₀ L μ)).eq_or_lt with hsq0 | hsq_pos
  · have hg0 : g = 0 := norm_eq_zero.mp (le_antisymm (hg_le.trans_eq hsq0.symm) (norm_nonneg _))
    have hempty : {u : Metric.sphere (0 : E) 1 |
        (Real.sqrt (8 * L * smoothedGap f x₀ L μ) / Real.sqrt d + L * μ) * s <
          |Optimization.twoPointDiff μ f x (u : E)|} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, ← hsq0, zero_div,
        zero_add]
      have hdu := hdiff_bound u; simp only [hg0, inner_zero_left, abs_zero, zero_add] at hdu
      exact hdu.trans hLμ_le
    rw [hempty, measureReal_empty]; exact Real.rpow_nonneg hs_pos.le (-p)
  · have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
    let r : ℝ := Real.sqrt (8 * L * smoothedGap f x₀ L μ) / Real.sqrt d * s
    have hr : 0 < r := mul_pos (div_pos hsq_pos hd_pos) hs_pos
    have hsub : {u : Metric.sphere (0 : E) 1 |
        (Real.sqrt (8 * L * smoothedGap f x₀ L μ) / Real.sqrt d + L * μ) * s <
          |Optimization.twoPointDiff μ f x (u : E)|} ⊆
        {u : Metric.sphere (0 : E) 1 | r < |⟪g, (u : E)⟫_ℝ|} := fun u hu ↦ by
      simp only [mem_ofPred_eq] at hu ⊢; dsimp [r]; linarith [hdiff_bound u]
    have hmarkov := Optimization.measureReal_abs_inner_uniformSphereMeasure_gt_le
      (E := E) hp0 hp2 hr g
    rw [finrank_euclideanSpace_fin] at hmarkov
    have hratio : ‖g‖ / (r * Real.sqrt d) ≤ s⁻¹ := by
      rw [show r * Real.sqrt d = Real.sqrt (8 * L * smoothedGap f x₀ L μ) * s by
        dsimp [r]; field_simp [hd_pos.ne'], div_mul_eq_div_div, div_le_iff₀ hs_pos,
        inv_mul_cancel₀ hs_pos.ne']
      exact (div_le_one hsq_pos).mpr hg_le
    calc μS.real {u : Metric.sphere (0 : E) 1 |
            (Real.sqrt (8 * L * smoothedGap f x₀ L μ) / Real.sqrt d + L * μ) * s <
              |Optimization.twoPointDiff μ f x (u : E)|}
        ≤ μS.real {u : Metric.sphere (0 : E) 1 | r < |⟪g, (u : E)⟫_ℝ|} := measureReal_mono hsub
      _ ≤ (‖g‖ / (r * Real.sqrt d)) ^ p := hmarkov
      _ ≤ (s⁻¹) ^ p :=
          Real.rpow_le_rpow (div_nonneg (norm_nonneg g) (mul_pos hr hd_pos).le) hratio hp0.le
      _ = s ^ (-p) := by rw [Real.inv_rpow hs_pos.le, Real.rpow_neg hs_pos.le]

/-- Localized weak-$L_p$ tail bound for the unclipped two-point directional sample
`Y = twoPointSample` in scaled form `P(|Y| > 4 * S_μ * s) ≤ 2 * s^(-p)` for `s ≥ 1`. -/
theorem directional_total_tail_le {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    {s : ℝ} (hs : 1 ≤ s) :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ).real
        {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ |
          4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ * s <
            |twoPointSample μ F x q.1 q.2|} ≤
      2 * s ^ (-p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  let E := EuclideanSpace ℝ (Fin d); let μS := uniformSphereMeasure E; let ν := μS.prod ℙ
  let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ; let S_μ := dirScale d L Δbar₀ σ μ
  let S_sig := Real.sqrt (8 * L * Δbar₀) / Real.sqrt d + L * μ
  let S_noise := σ / Real.sqrt d + L * μ
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hsig_le : S_sig ≤ 3 * S_μ := by
    have h8_le : Real.sqrt (8 * L * Δbar₀) ≤ 3 * Real.sqrt (L * Δbar₀) := by
      have h9 : Real.sqrt (9 * (L * Δbar₀)) = 3 * Real.sqrt (L * Δbar₀) := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq
          (by norm_num)]
      rw [← h9]
      exact Real.sqrt_le_sqrt
        (by linarith [mul_nonneg hF.nonneg (smoothedGap_nonneg hbdd hF.nonneg x₀ μ)])
    dsimp [S_sig, S_μ]; rw [dirScale_def]
    have hdiv : Real.sqrt (8 * L * Δbar₀) / Real.sqrt d ≤
        3 * ((Real.sqrt (L * Δbar₀) + σ) / Real.sqrt d) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith [hN.sigma_pos]) hd_pos.le
    linarith [mul_nonneg hF.nonneg hμ.le]
  have hnoise_le : S_noise ≤ S_μ := by
    dsimp [S_noise, S_μ]; rw [dirScale_def]; gcongr; linarith [Real.sqrt_nonneg (L * Δbar₀)]
  let A_sig : Set (Metric.sphere (0 : E) 1 × Ξ) :=
    {q | S_sig * s < |Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E)|}
  let A_noise : Set (Metric.sphere (0 : E) 1 × Ξ) :=
    {q | S_noise * s <
      |twoPointSample μ F x q.1 q.2 - Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E)|}
  have hsub : {q : Metric.sphere (0 : E) 1 × Ξ | 4 * S_μ * s < |twoPointSample μ F x q.1 q.2|} ⊆
      A_sig ∪ A_noise := fun q hq ↦ by
    by_contra hnot
    simp only [mem_union, A_sig, A_noise, mem_ofPred_eq, not_or, not_lt] at hnot
    simp only [mem_ofPred_eq] at hq
    have htri := abs_add_le
      (twoPointSample μ F x q.1 q.2 - Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E))
      (Optimization.twoPointDiff μ (popObj ℙ F) x (q.1 : E))
    rw [sub_add_cancel] at htri
    nlinarith [zero_le_one.trans hs]
  have hA_sig_eq : ν.real A_sig = μS.real {u : Metric.sphere (0 : E) 1 |
      S_sig * s < |Optimization.twoPointDiff μ (popObj ℙ F) x (u : E)|} := by
    have hprod_set : A_sig = {u : Metric.sphere (0 : E) 1 |
        S_sig * s < |Optimization.twoPointDiff μ (popObj ℙ F) x (u : E)|} ×ˢ univ := by
      ext q; simp [A_sig]
    rw [hprod_set, measureReal_def, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hsig_tail := directional_signal_tail_le hF.isGradSmooth_popObj hbdd
    (zero_lt_one.trans hN.one_lt_p) hN.p_le_two hμ hx hs
  calc ν.real {q : Metric.sphere (0 : E) 1 × Ξ | 4 * S_μ * s < |twoPointSample μ F x q.1 q.2|}
      ≤ ν.real (A_sig ∪ A_noise) := measureReal_mono hsub
    _ ≤ ν.real A_sig + ν.real A_noise := measureReal_union_le _ _
    _ ≤ s ^ (-p) + s ^ (-p) :=
        add_le_add (hA_sig_eq ▸ hsig_tail) (directional_noise_tail_le hF hN hμ x hs)
    _ = 2 * s ^ (-p) := (two_mul _).symm

/-- Unscaled weak-$L_p$ tail bound for the unclipped two-point directional sample `Y`:
for every `t ≥ 4 * S_μ`, `P(|Y| > t) ≤ 2^(2p + 1) * S_μ^p * t^(-p)`. -/
theorem directional_total_tail_ge_le {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    {t : ℝ} (ht : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ t) :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ).real
        {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ |
          t < |twoPointSample μ F x q.1 q.2|} ≤
      2 ^ (2 * p + 1) * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * t ^ (-p) := by
  let S_μ := dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ
  have hS_pos : 0 < S_μ := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have h4S_pos : 0 < 4 * S_μ := by linarith
  have ht_pos : 0 < t := h4S_pos.trans_le ht
  have htail := directional_total_tail_le hF hbdd hN hμ hx ((one_le_div h4S_pos).mpr ht)
  rw [mul_div_cancel₀ t h4S_pos.ne'] at htail
  refine htail.trans_eq ?_
  calc 2 * (t / (4 * S_μ)) ^ (-p)
      = 2 * ((4 * S_μ) / t) ^ p := by
        rw [Real.rpow_neg (div_nonneg ht_pos.le h4S_pos.le),
          ← Real.inv_rpow (div_nonneg ht_pos.le h4S_pos.le), inv_div]
    _ = 2 * ((4 * S_μ) ^ p * t ^ (-p)) := by
        rw [Real.div_rpow h4S_pos.le ht_pos.le, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
    _ = (2 ^ (1 : ℝ) * (2 ^ (2 : ℝ)) ^ p) * S_μ ^ p * t ^ (-p) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.mul_rpow (by norm_num) hS_pos.le,
          Real.rpow_one]; ring
    _ = 2 ^ (2 * p + 1) * S_μ ^ p * t ^ (-p) := by
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]; ring_nf

/-- Pushforward version of `directional_total_tail_ge_le` for any pair `(U, Ξ_)` whose joint law
under `P` equals `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ`. -/
theorem directional_total_tail_ge_le_of_hasLaw {d : ℕ} [NeZero d] {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    {U : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {Ξ_ : Ω → Ξ}
    (hU : AEMeasurable U P) (hΞ : AEMeasurable Ξ_ P)
    (hlaw : P.map (fun ω ↦ (U ω, Ξ_ ω)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    {t : ℝ} (ht : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ t) :
    P.real {ω | t < |twoPointSample μ F x (U ω) (Ξ_ ω)|} ≤
      2 ^ (2 * p + 1) * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * t ^ (-p) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set (Metric.sphere (0 : E) 1 × Ξ) := {q | t < |twoPointSample μ F x q.1 q.2|}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_twoPointSample_at hF μ x))
  rw [show {ω | t < |twoPointSample μ F x (U ω) (Ξ_ ω)|} = (fun ω ↦ (U ω, Ξ_ ω)) ⁻¹' A from rfl,
    measureReal_def, ← Measure.map_apply₀ (hU.prodMk hΞ) hA_meas.nullMeasurableSet, hlaw]
  exact directional_total_tail_ge_le hF hbdd hN hμ hx ht

end DirectionalTails

/-! ### 3. Integrability, FKM Identity, and Clipping Bias -/

section ClippingBias

/-- Under `IsSampleSmooth`, the two-point directional sample `(u, ξ) ↦ twoPointSample μ F x u ξ`
is integrable with respect to `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ`. -/
theorem twoPointSample_integrable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
        twoPointSample μ F x q.1 q.2)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) := by
  let E := EuclideanSpace ℝ (Fin d); let μS := uniformSphereMeasure E
  obtain ⟨x_ref, hint_F, hint_grad⟩ := hF.exists_integrable_ref
  let R : ℝ := ‖x - x_ref‖ + |μ|
  let B : Ξ → ℝ := fun ξ ↦
    (|F x_ref ξ| + ‖gradient (fun z ↦ F z ξ) x_ref‖ * R + L / 2 * R ^ 2) / |μ|
  have hB_int : Integrable B ℙ :=
    ((hint_F.norm.add (hint_grad.mul_const R)).add (integrable_const (L / 2 * R ^ 2))).div_const
      |μ|
  refine (hB_int.comp_snd μS).mono' (measurable_twoPointSample_at hF μ x).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hF.ae_isGradSmooth] with q hξ
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp [twoPointSample_eq, B]
  · have hbound_pt : ∀ y : E, ‖y - x_ref‖ ≤ R →
        |F y q.2| ≤ |F x_ref q.2| + ‖gradient (fun z ↦ F z q.2) x_ref‖ * R + L / 2 * R ^ 2 := by
      intro y hy
      have hquad := abs_le.mp (hξ.abs_sub_sub_inner_gradient_le x_ref y)
      have hcs := abs_le.mp
        (abs_real_inner_le_norm (gradient (fun z ↦ F z q.2) x_ref) (y - x_ref))
      have hnorm_mul : ‖gradient (fun z ↦ F z q.2) x_ref‖ * ‖y - x_ref‖ ≤
          ‖gradient (fun z ↦ F z q.2) x_ref‖ * R := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      have hsq : L / 2 * ‖y - x_ref‖ ^ 2 ≤ L / 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
          (div_nonneg hξ.nonneg zero_le_two)
      exact abs_le.mpr ⟨by linarith [hquad.1, hcs.1, neg_le_abs (F x_ref q.2)],
        by linarith [hquad.2, hcs.2, le_abs_self (F x_ref q.2)]⟩
    have hplus : ‖(x + μ • (q.1 : E)) - x_ref‖ ≤ R := by
      rw [show (x + μ • (q.1 : E)) - x_ref = (x - x_ref) + μ • (q.1 : E) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs]
    have hminus : ‖(x - μ • (q.1 : E)) - x_ref‖ ≤ R := by
      rw [show (x - μ • (q.1 : E)) - x_ref = (x - x_ref) - μ • (q.1 : E) by abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, twoPointSample_eq, abs_div,
      show |2 * μ| = 2 * |μ| by rw [abs_mul, abs_of_pos zero_lt_two]]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (hbound_pt _ hplus) (hbound_pt _ hminus))) (by positivity)).trans_eq
      (by dsimp [B]; ring)

/-- Product integrability of the vector-valued directional estimator
`twoPointSample μ F x u ξ • u` w.r.t.
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ`. -/
theorem twoPointSample_smul_integrable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ ↦
        twoPointSample μ F x q.1 q.2 • (q.1 : EuclideanSpace ℝ (Fin d)))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm : Measurable (fun q : Metric.sphere (0 : E) 1 × Ξ ↦
      twoPointSample μ F x q.1 q.2 • (q.1 : E)) :=
    (measurable_twoPointSample_at hF μ x).smul (measurable_subtype_coe.comp measurable_fst)
  refine (twoPointSample_integrable hF μ x).norm.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one]

/-- **Shared-randomness FKM unbiasedness identity**: `d • 𝔼_{u,ξ}[twoPointSample μ F x u ξ • u]`
equals `gradient (sphericalSmooth μ (popObj ℙ F)) x`. -/
theorem integral_twoPointSample_smul_eq_gradient {d : ℕ} [NeZero d] {Ξ : Type*}
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) • ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ,
        twoPointSample μ F x q.1 q.2 • (q.1 : EuclideanSpace ℝ (Fin d))
        ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) =
      gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  let E := EuclideanSpace ℝ (Fin d)
  rw [integral_prod _ (twoPointSample_smul_integrable hF μ x)]
  simp_rw [show ∀ u : Metric.sphere (0 : E) 1,
      ∫ ξ, twoPointSample μ F x u ξ • (u : E) ∂ℙ =
        Optimization.twoPointDiff μ (popObj ℙ F) x (u : E) • (u : E) from fun u ↦ by
    rw [integral_smul_const, hF.integral_twoPointSample_eq_twoPointDiff_popObj μ x u]]
  have hfkm := hF.isGradSmooth_popObj.gradient_sphericalSmooth_eq_smul_integral_twoPointDiff hμ x
  rw [finrank_euclideanSpace_fin] at hfkm; exact hfkm.symm

/-- **Clipping bias bound** for the single-sample directionally clipped estimator: for `τ ≥ 4 S_μ`
and `x` satisfying `f(x) - f_* ≤ 4 Δ̄₀`,
`‖d • 𝔼[ψ_τ(Y) u] - ∇ f_μ(x)‖ ≤ (2^(2p + 1) / (p - 1)) * d * S_μ^p * τ^(1 - p)`. -/
theorem clipping_bias_le {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ τ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ τ) :
    ‖(d : ℝ) • ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ,
          scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : EuclideanSpace ℝ (Fin d))
          ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) -
        gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x‖ ≤
      2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) *
        dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * τ ^ (1 - p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  let E := EuclideanSpace ℝ (Fin d); let ν := (uniformSphereMeasure E).prod ℙ
  let S_μ := dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ
  have hS_pos : 0 < S_μ := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have hτ0 : 0 ≤ τ := (mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).le.trans hτ
  let Y : Metric.sphere (0 : E) 1 × Ξ → ℝ := fun q ↦ twoPointSample μ F x q.1 q.2
  have hY_meas : Measurable Y := measurable_twoPointSample_at hF μ x
  have hclip_int : Integrable
      (fun q : Metric.sphere (0 : E) 1 × Ξ ↦ scalarClip τ (Y q) • (q.1 : E)) ν := by
    refine Integrable.of_bound (((measurable_scalarClip τ).comp hY_meas).smul
      (measurable_subtype_coe.comp measurable_fst)).aestronglyMeasurable τ
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs]
    exact abs_scalarClip_le hτ0 (Y q)
  rw [← integral_twoPointSample_smul_eq_gradient hF hμ x, ← smul_sub,
    ← integral_sub hclip_int (twoPointSample_smul_integrable hF μ x),
    show (fun q : Metric.sphere (0 : E) 1 × Ξ ↦
      scalarClip τ (Y q) • (q.1 : E) - Y q • (q.1 : E)) =
        fun q ↦ (scalarClip τ (Y q) - Y q) • (q.1 : E) from funext fun q ↦ by rw [sub_smul],
    norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d)]
  have hbias := clipping_bias_abstract (P := ν) hY_meas.aemeasurable hN.one_lt_p hS_pos hτ
    (fun t ht ↦ directional_total_tail_ge_le hF hbdd hN hμ hx ht)
  have hnorm_int : ‖∫ q, (scalarClip τ (Y q) - Y q) • (q.1 : E) ∂ν‖ ≤
      ∫ q, |Y q - scalarClip τ (Y q)| ∂ν :=
    (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <| ae_of_all _ fun q ↦ by
      dsimp only
      rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs, abs_sub_comm]
  calc (d : ℝ) * ‖∫ q, (scalarClip τ (Y q) - Y q) • (q.1 : E) ∂ν‖
      ≤ (d : ℝ) * ∫ q, |Y q - scalarClip τ (Y q)| ∂ν :=
        mul_le_mul_of_nonneg_left hnorm_int (Nat.cast_nonneg d)
    _ ≤ (d : ℝ) * (2 ^ (2 * p + 1) / (p - 1) * S_μ ^ p * τ ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left hbias.2 (Nat.cast_nonneg d)
    _ = 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S_μ ^ p * τ ^ (1 - p) := by ring

/-- Integrability of the batched scalar-clipped estimator `rscZoEstimator μ τ F x (b ω)` on any
finite measure space for `0 ≤ τ` and measurable batch components. -/
theorem rscZoEstimator_integrable {d M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsFiniteMeasure P] {ℙ : Measure Ξ} {L μ τ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hτ : 0 ≤ τ)
    {b : Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hb : ∀ ℓ : Fin M, AEMeasurable (fun ω ↦ b ω ℓ) P) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ rscZoEstimator μ τ F x (b ω)) P :=
  Integrable.of_bound
    ((hF.stronglyMeasurable_rscZoEstimator μ τ).aestronglyMeasurable.comp_aemeasurable
      (aemeasurable_const.prodMk (aemeasurable_pi_iff.mpr hb)))
    ((d : ℝ) * τ) (ae_of_all P fun ω ↦ norm_rscZoEstimator_le hτ μ F x (b ω))

/-- Expectation reduction for `rscZoEstimator μ τ F x (b ω)` when `M > 0` and each batch entry
`b · ℓ` has marginal law `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ`. -/
theorem integral_rscZoEstimator_eq {d M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ} {L μ τ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hM : 0 < M)
    (hτ : 0 ≤ τ) {b : Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hb : ∀ ℓ : Fin M, AEMeasurable (fun ω ↦ b ω ℓ) P)
    (hlaw : ∀ ℓ : Fin M, P.map (fun ω ↦ b ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, rscZoEstimator μ τ F x (b ω) ∂P =
      (d : ℝ) • ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ,
        scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : EuclideanSpace ℝ (Fin d))
        ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ) := by
  let E := EuclideanSpace ℝ (Fin d); let ν := (uniformSphereMeasure E).prod ℙ
  let φ : Metric.sphere (0 : E) 1 × Ξ → E :=
    fun q ↦ scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : E)
  have hφ_meas : Measurable φ :=
    ((measurable_scalarClip τ).comp (measurable_twoPointSample_at hF μ x)).smul
      (measurable_subtype_coe.comp measurable_fst)
  have hφ_comp_int : ∀ ℓ : Fin M, Integrable (fun ω ↦ φ (b ω ℓ)) P := fun ℓ ↦
    Integrable.of_bound (hφ_meas.aestronglyMeasurable.comp_aemeasurable (hb ℓ)) τ
      (ae_of_all P fun ω ↦ by
        dsimp [φ]; rw [norm_smul, norm_eq_of_mem_sphere (b ω ℓ).1, mul_one, Real.norm_eq_abs]
        exact abs_scalarClip_le hτ _)
  have hterm : ∀ ℓ : Fin M, ∫ ω, φ (b ω ℓ) ∂P = ∫ q, φ q ∂ν := fun ℓ ↦ by
    rw [← integral_map (hb ℓ) hφ_meas.aestronglyMeasurable, hlaw ℓ]
  simp_rw [rscZoEstimator_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun ℓ _ ↦ hφ_comp_int ℓ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ M _, smul_smul]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- **Batched clipping bias bound**: for any mini-batch `b` of size `M > 0` whose entries each
have marginal law `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ`, if `τ ≥ 4 S_μ` and
`f(x) - f_* ≤ 4 Δ̄₀`, then `‖𝔼[rscZoEstimator μ τ F x (b ·)] - ∇ f_μ(x)‖ ≤
(2^(2p + 1) / (p - 1)) * d * S_μ^p * τ^(1 - p)`. -/
theorem rscZoEstimator_bias_le {d M : ℕ} [NeZero d] {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    [IsProbabilityMeasure ℙ] {L p σ μ τ : ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hbdd : BddBelow (Set.range (popObj ℙ F)))
    (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ) (hM : 0 < M)
    {b : Ω → Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ξ}
    (hb : ∀ ℓ : Fin M, AEMeasurable (fun ω ↦ b ω ℓ) P)
    (hlaw : ∀ ℓ : Fin M, P.map (fun ω ↦ b ω ℓ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod ℙ)
    {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : popObj ℙ F x - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ)
    (hτ : 4 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ≤ τ) :
    ‖(∫ ω, rscZoEstimator μ τ F x (b ω) ∂P) -
        gradient (Optimization.sphericalSmooth μ (popObj ℙ F)) x‖ ≤
      2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) *
        dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ ^ p * τ ^ (1 - p) := by
  have hS_pos : 0 < dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ :=
    dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  rw [integral_rscZoEstimator_eq hF hM ((mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).le.trans hτ)
    hb hlaw x]
  exact clipping_bias_le hF hbdd hN hμ hx hτ

end ClippingBias

end Papers.arxiv_2605_17394
