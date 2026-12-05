module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_21863.Model

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# Symmetric Identifiability of the Graded Two-Component Gaussian Mixture Model

This module formalizes symmetric-model identifiability (`lem:mgf-sym` and `prop:ident-sym`) in
Section 3 (`\label{sec:ident}`) and Appendix A (`\label{app:ident}`) of Dharmawan and Chin,
*When Is Membership Graded? Identifiability and Resolution Limits of a Graded Gaussian Mixture
Model* (`arXiv:2611.21863v1`).

## Main declarations

* `Papers.arxiv_2611_21863.tendsto_log_mgf_symG2M2Measure`: asymptotic tail of `log M_θ(z)` in the
  symmetric model (`lem:mgf-sym`).
* `Papers.arxiv_2611_21863.symG2M2Measure_eq_iff` and
  `Papers.arxiv_2611_21863.symG2M2Density_eq_iff`: identifiability of `(|s|, r, t)` in the symmetric
  model, including `s = 0` (`prop:ident-sym`).

## Source correspondence

* `sections/appendix_proofs.tex`, lines 1–75 (`lem:mgf-sym`,
  `prop:ident-sym`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2611_21863

/-! ### Elementary Gamma and exponential tail estimates -/

private lemma integrableOn_exp_neg_mul_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-c * τ) * τ ^ (s - 1)) (Ioi 0) := by
  have hconv := Real.GammaIntegral_convergent hs
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ (s - 1))
    0 hc).mpr (by simpa [mul_zero] using hconv)
  have heq : IntegrableOn (fun τ : ℝ ↦ Real.exp (-c * τ) * (c * τ) ^ (s - 1)) (Ioi 0) := by
    simpa [mul_comm, neg_mul] using h
  refine IntegrableOn.congr_fun (heq.const_mul (c ^ (-(s - 1)))) ?_ measurableSet_Ioi
  intro τ (hτ : 0 < τ)
  dsimp only
  rw [Real.mul_rpow hc.le hτ.le]
  have hcan : c ^ (-(s - 1)) * c ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  linear_combination (Real.exp (-c * τ) * τ ^ (s - 1)) * hcan

private lemma isLittleO_exp_neg_mul_atTop_rpow {c : ℝ} (hc : 0 < c) (p : ℝ) :
    (fun z : ℝ ↦ Real.exp (-c * z)) =o[atTop] fun z ↦ z ^ p := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) c hc
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.rpow_neg hz.le, inv_mul_eq_div]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz hp0
    exact absurd hp0 (Real.rpow_pos_of_pos hz p).ne'

private lemma tendsto_rpow_mul_exp_neg_sq_atTop {c : ℝ} (hc : 0 < c) (p : ℝ) :
    Tendsto (fun z : ℝ ↦ z ^ p * Real.exp (-c * z ^ 2)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / 2) c hc).comp
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Real.rpow_two]

/-! ### Symmetric model MGF asymptotics (`lem:mgf-sym`) -/

private noncomputable def symJ (s r t z : ℝ) : ℝ :=
  ∫ y in Ioc (0 : ℝ) 2, Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
    (y * (2 - y)) ^ (r - 1)

private lemma integrableOn_sym_kernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ (y * (2 - y)) ^ (r - 1)) (Ioc (0 : ℝ) 2) := by
  have h0 : IntegrableOn (fun w : ℝ ↦ (1 - w ^ 2) ^ (r - 1)) (Ioc (-1 : ℝ) 1) :=
    (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hr).congr_set_ae Ioo_ae_eq_Ioc.symm
  have h1 : IntervalIntegrable (fun w : ℝ ↦ (1 - w ^ 2) ^ (r - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 h0
  have h2 := h1.comp_sub_left 1
  simp only [sub_neg_eq_add] at h2
  norm_num at h2
  have h3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).1 h2.symm
  refine h3.congr_fun (fun y _ ↦ ?_) measurableSet_Ioc
  ring

private lemma integrableOn_symJ_integrand {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 < r) {z : ℝ}
    (hz : 0 ≤ z) :
    IntegrableOn (fun y : ℝ ↦
      Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1))
      (Ioc (0 : ℝ) 2) := by
  refine (integrableOn_sym_kernel hr).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun y : ℝ ↦
      Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
        (y * (2 - y)) ^ (r - 1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 ≤ y := hy.1.le
    have hy2 : 0 ≤ 2 - y := sub_nonneg.mpr hy.2
    have hprod : 0 ≤ y * (2 - y) := mul_nonneg hy0 hy2
    have h1 : 0 ≤ s * z * y := mul_nonneg (mul_nonneg hs hz) hy0
    have h2 : 0 ≤ t ^ 2 * z ^ 2 * (y * (2 - y)) :=
      mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg z)) hprod
    have hexp : Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hprod _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hprod _) hexp

private lemma mgf_symG2M2Measure_eq {s r t : ℝ} (hr : 0 < r) (z : ℝ) :
    mgf id (symG2M2Measure s r t) z =
      (ProbabilityTheory.beta (1 / 2) r)⁻¹ * Real.exp (s * z + t ^ 2 * z ^ 2 / 2) *
        symJ s r t z := by
  rw [mgf_symG2M2Measure hr z, TauCeti.Probability.betaMeasure_map_centered_eq_withDensity]
  let ρ : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator fun w ↦
    (1 - w ^ 2) ^ (r - 1) / ProbabilityTheory.beta (1 / 2) r
  have hdens : ((Ioo (-1 : ℝ) 1).indicator fun w ↦
      ENNReal.ofReal ((1 - w ^ 2) ^ (r - 1) / ProbabilityTheory.beta (1 / 2) r)) =
      fun w ↦ ENNReal.ofReal (ρ w) := by
    funext w
    by_cases hw : w ∈ Ioo (-1 : ℝ) 1 <;> simp [ρ, hw]
  have hρ_meas : AEMeasurable ρ volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Ioo).aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume] ρ := by
    filter_upwards with w
    change 0 ≤ ρ w
    by_cases hw : w ∈ Ioo (-1 : ℝ) 1
    · dsimp only [ρ]
      rw [indicator_of_mem hw]
      have h1w : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      exact div_nonneg (Real.rpow_nonneg h1w _) (beta_pos (by norm_num) hr).le
    · dsimp only [ρ]
      rw [indicator_of_notMem hw]
  rw [hdens, TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
  simp_rw [smul_eq_mul]
  have hind : (fun x : ℝ ↦ ρ x * Real.exp (s * z * x + t ^ 2 * z ^ 2 * (1 + x ^ 2) / 4)) =
      (Ioo (-1 : ℝ) 1).indicator (fun w ↦
        ((1 - w ^ 2) ^ (r - 1) / ProbabilityTheory.beta (1 / 2) r) *
          Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4)) := by
    funext w
    dsimp only [ρ]
    rw [indicator_mul_left]
  rw [hind, integral_indicator measurableSet_Ioo]
  have hIoc :
      (∫ w in Ioo (-1 : ℝ) 1,
        ((1 - w ^ 2) ^ (r - 1) / ProbabilityTheory.beta (1 / 2) r) *
          Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4)) =
      (ProbabilityTheory.beta (1 / 2) r)⁻¹ *
        ∫ w in (-1 : ℝ)..1,
          Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4) * (1 - w ^ 2) ^ (r - 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    ring
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun w : ℝ ↦ Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4) *
      (1 - w ^ 2) ^ (r - 1)) (a := 0) (b := 2) 1
  norm_num at hsub
  rw [hIoc]
  change (ProbabilityTheory.beta (1 / 2) r)⁻¹ *
      (∫ w in (-1 : ℝ)..1,
        Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4) * (1 - w ^ 2) ^ (r - 1)) = _
  rw [← hsub]
  have hsymJ :
      (∫ y in (0 : ℝ)..2,
        Real.exp (s * z * (1 - y) + t ^ 2 * z ^ 2 * (1 + (1 - y) ^ 2) / 4) *
          (1 - (1 - y) ^ 2) ^ (r - 1)) =
      Real.exp (s * z + t ^ 2 * z ^ 2 / 2) * symJ s r t z := by
    rw [symJ, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    have hexp : s * z * (1 - y) + t ^ 2 * z ^ 2 * (1 + (1 - y) ^ 2) / 4 =
        (s * z + t ^ 2 * z ^ 2 / 2) + (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) := by
      ring
    have hpoly : 1 - (1 - y) ^ 2 = y * (2 - y) := by ring
    rw [hexp, Real.exp_add, hpoly]
    ring
  rw [hsymJ]
  ring

private lemma symJ_eq_split {s r t z δ : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hz : 0 ≤ z)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    symJ s r t z =
      (∫ y in Ioc 0 δ,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1)) +
      (∫ y in Ioc δ (2 - δ),
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1)) +
      (∫ y in Ioc (2 - δ) 2,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1)) := by
  have hint := integrableOn_symJ_integrand hs hr (t := t) hz
  have h1 : Ioc (0 : ℝ) δ ∪ Ioc δ (2 - δ) = Ioc 0 (2 - δ) :=
    Ioc_union_Ioc_eq_Ioc hδ0.le (by linarith)
  have h2 : Ioc (0 : ℝ) (2 - δ) ∪ Ioc (2 - δ) 2 = Ioc 0 2 :=
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hint12 : IntegrableOn (fun y : ℝ ↦
      Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1))
      (Ioc 0 (2 - δ)) := hint.mono_set (Ioc_subset_Ioc_right (by linarith))
  have hint3 : IntegrableOn (fun y : ℝ ↦
      Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1))
      (Ioc (2 - δ) 2) := hint.mono_set (Ioc_subset_Ioc_left (by linarith))
  rw [symJ, ← h2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint12 hint3,
    ← h1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint12.mono_set (Ioc_subset_Ioc_right (by linarith)))
      (hint12.mono_set (Ioc_subset_Ioc_left (by linarith)))]

private lemma tendsto_symJ_mid {s r t δ : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (ht : 0 < t)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun z ↦ (s * z + t ^ 2 * z ^ 2 / 2) ^ r *
      ∫ y in Ioc δ (2 - δ),
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1))
      atTop (𝓝 0) := by
  let M : ℝ := ∫ y in Ioc (0 : ℝ) 2, (y * (2 - y)) ^ (r - 1)
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun y hy ↦
    Real.rpow_nonneg (mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)) _
  have hle : ∀ᶠ z in atTop,
      ‖(s * z + t ^ 2 * z ^ 2 / 2) ^ r *
        ∫ y in Ioc δ (2 - δ),
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)‖ ≤
        (s + t ^ 2 / 2) ^ r * M * (z ^ (2 * r) * Real.exp (-(t ^ 2 * δ / 4) * z ^ 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : 0 ≤ z := by linarith
    have hA_nn : 0 ≤ s * z + t ^ 2 * z ^ 2 / 2 := by positivity
    have hsz_le : s * z ≤ s * z ^ 2 := by nlinarith [mul_nonneg hs hz0]
    have hA_le : s * z + t ^ 2 * z ^ 2 / 2 ≤ (s + t ^ 2 / 2) * z ^ 2 := by linarith
    have hAr : (s * z + t ^ 2 * z ^ 2 / 2) ^ r ≤ (s + t ^ 2 / 2) ^ r * z ^ (2 * r) := by
      calc
        (s * z + t ^ 2 * z ^ 2 / 2) ^ r ≤ ((s + t ^ 2 / 2) * z ^ 2) ^ r :=
          Real.rpow_le_rpow hA_nn hA_le hr.le
        _ = (s + t ^ 2 / 2) ^ r * (z ^ 2) ^ r := Real.mul_rpow (by positivity) (sq_nonneg z)
        _ = (s + t ^ 2 / 2) ^ r * z ^ (2 * r) := by
          rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz0, Nat.cast_ofNat]
    have hker_int : IntegrableOn (fun y : ℝ ↦
        Real.exp (-(t ^ 2 * δ / 4) * z ^ 2) * (y * (2 - y)) ^ (r - 1)) (Ioc δ (2 - δ)) :=
      ((integrableOn_sym_kernel hr).mono_set (Ioc_subset_Ioc hδ0.le (by linarith))).const_mul _
    have hint_J : IntegrableOn (fun y : ℝ ↦
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1)) (Ioc δ (2 - δ)) :=
      (integrableOn_symJ_integrand hs hr hz0).mono_set (Ioc_subset_Ioc hδ0.le (by linarith))
    have hmono :
        (∫ y in Ioc δ (2 - δ),
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)) ≤
        ∫ y in Ioc δ (2 - δ),
          Real.exp (-(t ^ 2 * δ / 4) * z ^ 2) * (y * (2 - y)) ^ (r - 1) := by
      refine setIntegral_mono_on hint_J hker_int measurableSet_Ioc fun y hy ↦ ?_
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hy2 : 0 ≤ 2 - y := by linarith [hy.2]
      have hprod : δ ≤ y * (2 - y) := by nlinarith [hy.1, hy.2]
      have htz : t ^ 2 * z ^ 2 * δ ≤ t ^ 2 * z ^ 2 * (y * (2 - y)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      have hexp : -(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 ≤ -(t ^ 2 * δ / 4) * z ^ 2 := by
        linarith [mul_nonneg hs (mul_nonneg hz0 hy0)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp)
        (Real.rpow_nonneg (mul_nonneg hy0 hy2) _)
    have hsub : (∫ y in Ioc δ (2 - δ), (y * (2 - y)) ^ (r - 1)) ≤ M := by
      refine setIntegral_mono_set (integrableOn_sym_kernel hr) ?_
        (Eventually.of_forall (Ioc_subset_Ioc hδ0.le (by linarith)))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact Real.rpow_nonneg (mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)) _
    have hint_pos : 0 ≤ ∫ y in Ioc δ (2 - δ),
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1) :=
      setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg (by linarith [hy.1])
          (by linarith [hy.2])) _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn _) hint_pos)]
    calc
      (s * z + t ^ 2 * z ^ 2 / 2) ^ r *
          ∫ y in Ioc δ (2 - δ),
            Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
              (y * (2 - y)) ^ (r - 1)
        ≤ ((s + t ^ 2 / 2) ^ r * z ^ (2 * r)) *
            (Real.exp (-(t ^ 2 * δ / 4) * z ^ 2) * M) := by
          gcongr
          rw [integral_const_mul] at hmono
          exact hmono.trans (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le)
      _ = (s + t ^ 2 / 2) ^ r * M * (z ^ (2 * r) * Real.exp (-(t ^ 2 * δ / 4) * z ^ 2)) := by
          ring
  have hlim : Tendsto
      (fun z ↦ (s + t ^ 2 / 2) ^ r * M * (z ^ (2 * r) * Real.exp (-(t ^ 2 * δ / 4) * z ^ 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_sq_atTop (by positivity : 0 < t ^ 2 * δ / 4)
      (2 * r)).const_mul ((s + t ^ 2 / 2) ^ r * M)
  exact squeeze_zero_norm' hle hlim

private lemma integral_Ioc_exp_neg_mul_rpow {B δ r : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    (∫ y in Ioc 0 δ, Real.exp (-B * y) * y ^ (r - 1)) =
      B ^ (-r) * ∫ u in Ioc 0 (B * δ), Real.exp (-u) * u ^ (r - 1) := by
  have h1 := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ Real.exp (-u) * (u / B) ^ (r - 1)) (a := 0) (b := δ) hB.ne'
  rw [mul_zero, smul_eq_mul] at h1
  have h2 :
      (∫ x in (0 : ℝ)..δ, Real.exp (-(B * x)) * (B * x / B) ^ (r - 1)) =
        ∫ y in (0 : ℝ)..δ, Real.exp (-B * y) * y ^ (r - 1) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [mul_div_cancel_left₀ y hB.ne', neg_mul]
  rw [h2] at h1
  have h3 : B * (∫ y in (0 : ℝ)..δ, Real.exp (-B * y) * y ^ (r - 1)) =
      ∫ u in (0 : ℝ)..(B * δ), Real.exp (-u) * (u / B) ^ (r - 1) := by
    simpa [mul_inv_cancel_left₀ hB.ne'] using congrArg (B * ·) h1
  have h4 :
      (∫ u in (0 : ℝ)..(B * δ), Real.exp (-u) * (u / B) ^ (r - 1)) =
        B ^ (1 - r) * ∫ u in (0 : ℝ)..(B * δ), Real.exp (-u) * u ^ (r - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (mul_pos hB hδ).le,
      intervalIntegral.integral_of_le (mul_pos hB hδ).le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [Real.div_rpow hu.1.le hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le, neg_sub]
    ring
  rw [h4] at h3
  have h5 : (∫ y in (0 : ℝ)..δ, Real.exp (-B * y) * y ^ (r - 1)) =
      B⁻¹ * (B ^ (1 - r) * ∫ u in (0 : ℝ)..(B * δ), Real.exp (-u) * u ^ (r - 1)) := by
    have := congrArg (B⁻¹ * ·) h3
    simpa [inv_mul_cancel_left₀ hB.ne'] using this
  rw [intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le (mul_pos hB hδ).le]
    at h5
  rw [h5, ← mul_assoc, ← Real.rpow_neg_one B, ← Real.rpow_add hB]
  congr 2
  ring

private lemma tendsto_Ioc_exp_neg_mul_rpow {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    {B : ℝ → ℝ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun z ↦ B z ^ r * ∫ y in Ioc 0 δ, Real.exp (-B z * y) * y ^ (r - 1))
      atTop (𝓝 (Real.Gamma r)) := by
  have hlim : Tendsto (fun z ↦ ∫ u in Ioc 0 (B z * δ), Real.exp (-u) * u ^ (r - 1))
      atTop (𝓝 (Real.Gamma r)) := by
    rw [Real.Gamma_eq_integral hr]
    have hBδ : Tendsto (fun z ↦ B z * δ) atTop atTop :=
      hB.atTop_mul_const hδ
    have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (Real.GammaIntegral_convergent hr) hBδ
    refine ht.congr' ?_
    filter_upwards [hBδ.eventually_ge_atTop 0] with z hz
    rw [intervalIntegral.integral_of_le hz]
  refine hlim.congr' ?_
  filter_upwards [hB.eventually_gt_atTop 0] with z hz
  rw [integral_Ioc_exp_neg_mul_rpow hz hδ, ← mul_assoc, ← Real.rpow_add hz, add_neg_cancel,
    Real.rpow_zero, one_mul]

private lemma symJ_left_bounds {s r t δ z : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hz : 0 ≤ z)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let A := s * z + t ^ 2 * z ^ 2 / 2
    min ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) *
        (∫ y in Ioc 0 δ, Real.exp (-A * y) * y ^ (r - 1)) ≤
      (∫ y in Ioc 0 δ,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1)) ∧
    (∫ y in Ioc 0 δ,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1)) ≤
      max ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) *
        (∫ y in Ioc 0 δ, Real.exp (-((1 - δ / 2) * A) * y) * y ^ (r - 1)) := by
  intro A
  have hint_main : IntegrableOn (fun y : ℝ ↦
      Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1))
      (Ioc 0 δ) :=
    (integrableOn_symJ_integrand hs hr hz).mono_set (Ioc_subset_Ioc_right (by linarith))
  have hint_exp (B : ℝ) : IntegrableOn (fun y : ℝ ↦ Real.exp (-B * y) * y ^ (r - 1)) (Ioc 0 δ) := by
    have hker : IntegrableOn (fun y : ℝ ↦ y ^ (r - 1)) (Ioc 0 δ) := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le).1 ?_
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine (hker.const_mul (Real.exp (|B| * δ))).mono'
      (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-B * y) * y ^ (r - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 ≤ y := hy.1.le
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hy0 _))]
    have hle : Real.exp (-B * y) ≤ Real.exp (|B| * δ) :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_abs B, le_abs_self B, hy.1, hy.2])
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hy0 _)
  have hint_const (c B : ℝ) :
      IntegrableOn (fun y : ℝ ↦ c * (Real.exp (-B * y) * y ^ (r - 1))) (Ioc 0 δ) :=
    (hint_exp B).const_mul c
  have h1m : 0 < 1 - δ / 2 := by linarith
  have hmM_bound : ∀ y ∈ Ioc (0 : ℝ) δ,
      min ((1 - δ / 2) ^ (r - 1)) 1 ≤ (1 - y / 2) ^ (r - 1) ∧
        (1 - y / 2) ^ (r - 1) ≤ max ((1 - δ / 2) ^ (r - 1)) 1 := by
    intro y hy
    have hy1 : 1 - δ / 2 ≤ 1 - y / 2 := by linarith [hy.2]
    have hy2 : 1 - y / 2 ≤ 1 := by linarith [hy.1]
    have hy0 : 0 < 1 - y / 2 := by linarith
    rcases le_or_gt (r - 1) 0 with hr1 | hr1
    · have hge1 : 1 ≤ (1 - y / 2) ^ (r - 1) := by
        simpa using Real.rpow_le_rpow_of_nonpos hy0 hy2 hr1
      exact ⟨le_trans (min_le_right _ _) hge1,
        le_trans (Real.rpow_le_rpow_of_nonpos h1m hy1 hr1) (le_max_left _ _)⟩
    · have hle1 : (1 - y / 2) ^ (r - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow hy0.le hy2 hr1.le
      exact ⟨le_trans (min_le_left _ _) (Real.rpow_le_rpow h1m.le hy1 hr1.le),
        le_trans hle1 (le_max_right _ _)⟩
  have hfactor : ∀ y ∈ Ioc (0 : ℝ) δ,
      (y * (2 - y)) ^ (r - 1) = 2 ^ (r - 1) * y ^ (r - 1) * (1 - y / 2) ^ (r - 1) := by
    intro y hy
    have heq : y * (2 - y) = (2 * y) * (1 - y / 2) := by ring
    rw [heq, Real.mul_rpow (by linarith [hy.1]) (by linarith [hy.2]),
      Real.mul_rpow two_pos.le hy.1.le]
  constructor
  · rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_const _ _) hint_main measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have hexp : -A * y ≤ -(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 := by
      have hsq : y * (2 - y) ≤ 2 * y := by nlinarith [hy.1]
      have htz : t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 ≤ t ^ 2 * z ^ 2 * (2 * y) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
      dsimp only [A]
      linarith
    have hpow := (hmM_bound y hy).1
    rw [hfactor y hy]
    have hexp_le : Real.exp (-A * y) ≤
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) := Real.exp_le_exp.mpr hexp
    calc
      min ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) * (Real.exp (-A * y) * y ^ (r - 1))
        = Real.exp (-A * y) * (2 ^ (r - 1) * y ^ (r - 1) * min ((1 - δ / 2) ^ (r - 1)) 1) := by
          ring
      _ ≤ Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (2 ^ (r - 1) * y ^ (r - 1) * (1 - y / 2) ^ (r - 1)) := by
          gcongr
  · rw [← integral_const_mul]
    refine setIntegral_mono_on hint_main (hint_const _ _) measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have hexp : -(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 ≤ -((1 - δ / 2) * A) * y := by
      have hprod : 2 * (1 - δ / 2) * y ≤ y * (2 - y) := by nlinarith [hy.1, hy.2]
      have htz : t ^ 2 * z ^ 2 * (2 * (1 - δ / 2) * y) / 4 ≤
          t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) (by norm_num)
      have hsz : (1 - δ / 2) * (s * z * y) ≤ s * z * y := by
        nlinarith [mul_nonneg hs (mul_nonneg hz hy0.le)]
      dsimp only [A]
      linarith
    have hpow := (hmM_bound y hy).2
    rw [hfactor y hy]
    have hexp_le : Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) ≤
        Real.exp (-((1 - δ / 2) * A) * y) := Real.exp_le_exp.mpr hexp
    have hpos_prod : 0 ≤ 2 ^ (r - 1) * y ^ (r - 1) * (1 - y / 2) ^ (r - 1) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hy0.le _))
        (Real.rpow_nonneg (by linarith [hy.2]) _)
    calc
      Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (2 ^ (r - 1) * y ^ (r - 1) * (1 - y / 2) ^ (r - 1))
        ≤ Real.exp (-((1 - δ / 2) * A) * y) *
            (2 ^ (r - 1) * y ^ (r - 1) * max ((1 - δ / 2) ^ (r - 1)) 1) := by
          gcongr
      _ = max ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) *
            (Real.exp (-((1 - δ / 2) * A) * y) * y ^ (r - 1)) := by ring

private lemma symJ_right_eq_left_of_zero {r t δ z : ℝ} (hδ0 : 0 < δ) :
    (∫ y in Ioc (2 - δ) 2,
      Real.exp (-(0 * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1)) =
    ∫ y in Ioc 0 δ,
      Real.exp (-(0 * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1) := by
  rw [← intervalIntegral.integral_of_le (by linarith : 2 - δ ≤ 2),
    ← intervalIntegral.integral_of_le hδ0.le]
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ ↦ Real.exp (-(0 * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
      (y * (2 - y)) ^ (r - 1)) (a := 0) (b := δ) 2
  rw [sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hpoly : (2 - u) * (2 - (2 - u)) = u * (2 - u) := by ring
  simp only [zero_mul, neg_zero, zero_sub, hpoly]

private lemma tendsto_symJ_right_pos {s r t δ : ℝ} (hs : 0 < s) (hr : 0 < r) (ht : 0 < t)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun z ↦ (s * z + t ^ 2 * z ^ 2 / 2) ^ r *
      ∫ y in Ioc (2 - δ) 2,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1))
      atTop (𝓝 0) := by
  let M : ℝ := ∫ y in Ioc (0 : ℝ) 2, (y * (2 - y)) ^ (r - 1)
  have hle : ∀ᶠ z in atTop,
      ‖(s * z + t ^ 2 * z ^ 2 / 2) ^ r *
        ∫ y in Ioc (2 - δ) 2,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)‖ ≤
        (s + t ^ 2 / 2) ^ r * M * (z ^ (2 * r) * Real.exp (-(2 * s) * z)) := by
    let Z : ℝ := max 1 (4 * s / (t ^ 2 * (2 - δ)))
    filter_upwards [eventually_ge_atTop Z] with z hz
    have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
    have hz0 : 0 ≤ z := by linarith
    have hZ2 : 4 * s / (t ^ 2 * (2 - δ)) ≤ z := (le_max_right _ _).trans hz
    have h2δ : 0 < 2 - δ := by linarith
    have hz_ineq : s * z ≤ t ^ 2 * z ^ 2 * (2 - δ) / 4 := by
      have hmul := (div_le_iff₀ (by positivity : 0 < t ^ 2 * (2 - δ))).mp hZ2
      nlinarith
    have hA_nn : 0 ≤ s * z + t ^ 2 * z ^ 2 / 2 := by positivity
    have hsz_le : s * z ≤ s * z ^ 2 := by nlinarith [mul_nonneg hs.le hz0]
    have hA_le : s * z + t ^ 2 * z ^ 2 / 2 ≤ (s + t ^ 2 / 2) * z ^ 2 := by linarith
    have hAr : (s * z + t ^ 2 * z ^ 2 / 2) ^ r ≤ (s + t ^ 2 / 2) ^ r * z ^ (2 * r) := by
      calc
        (s * z + t ^ 2 * z ^ 2 / 2) ^ r ≤ ((s + t ^ 2 / 2) * z ^ 2) ^ r :=
          Real.rpow_le_rpow hA_nn hA_le hr.le
        _ = (s + t ^ 2 / 2) ^ r * (z ^ 2) ^ r := Real.mul_rpow (by positivity) (sq_nonneg z)
        _ = (s + t ^ 2 / 2) ^ r * z ^ (2 * r) := by
          rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz0, Nat.cast_ofNat]
    have hker_int : IntegrableOn (fun y : ℝ ↦
        Real.exp (-(2 * s) * z) * (y * (2 - y)) ^ (r - 1)) (Ioc (2 - δ) 2) :=
      ((integrableOn_sym_kernel hr).mono_set (Ioc_subset_Ioc_left (by linarith))).const_mul _
    have hint_J : IntegrableOn (fun y : ℝ ↦
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1)) (Ioc (2 - δ) 2) :=
      (integrableOn_symJ_integrand hs.le hr hz0).mono_set (Ioc_subset_Ioc_left (by linarith))
    have hmono :
        (∫ y in Ioc (2 - δ) 2,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)) ≤
        ∫ y in Ioc (2 - δ) 2,
          Real.exp (-(2 * s) * z) * (y * (2 - y)) ^ (r - 1) := by
      refine setIntegral_mono_on hint_J hker_int measurableSet_Ioc fun y hy ↦ ?_
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hy2 : 0 ≤ 2 - y := by linarith [hy.2]
      have hexp : -(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 ≤ -(2 * s) * z := by
        have hy_ge : 2 - δ ≤ y := hy.1.le
        have ht_ge : s * z * (2 - y) ≤ t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 := by
          calc
            s * z * (2 - y) ≤ (t ^ 2 * z ^ 2 * (2 - δ) / 4) * (2 - y) := by gcongr
            _ ≤ (t ^ 2 * z ^ 2 * y / 4) * (2 - y) := by gcongr
            _ = t ^ 2 * z ^ 2 * (y * (2 - y)) / 4 := by ring
        linarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp)
        (Real.rpow_nonneg (mul_nonneg hy0 hy2) _)
    have hsub : (∫ y in Ioc (2 - δ) 2, (y * (2 - y)) ^ (r - 1)) ≤ M := by
      refine setIntegral_mono_set (integrableOn_sym_kernel hr) ?_
        (Eventually.of_forall (Ioc_subset_Ioc_left (by linarith)))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact Real.rpow_nonneg (mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)) _
    have hint_pos : 0 ≤ ∫ y in Ioc (2 - δ) 2,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) * (y * (2 - y)) ^ (r - 1) :=
      setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg (by linarith [hy.1])
          (by linarith [hy.2])) _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn _) hint_pos)]
    calc
      (s * z + t ^ 2 * z ^ 2 / 2) ^ r *
          ∫ y in Ioc (2 - δ) 2,
            Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
              (y * (2 - y)) ^ (r - 1)
        ≤ ((s + t ^ 2 / 2) ^ r * z ^ (2 * r)) * (Real.exp (-(2 * s) * z) * M) := by
          gcongr
          rw [integral_const_mul] at hmono
          exact hmono.trans (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le)
      _ = (s + t ^ 2 / 2) ^ r * M * (z ^ (2 * r) * Real.exp (-(2 * s) * z)) := by ring
  have hlim : Tendsto
      (fun z ↦ (s + t ^ 2 / 2) ^ r * M * (z ^ (2 * r) * Real.exp (-(2 * s) * z)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * r) (2 * s)
      (by positivity)).const_mul ((s + t ^ 2 / 2) ^ r * M)
  exact squeeze_zero_norm' hle hlim

private lemma tendsto_rpow_mul_symJ {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (ht : 0 < t) :
    Tendsto (fun z ↦ (s * z + t ^ 2 * z ^ 2 / 2) ^ r * symJ s r t z) atTop
      (𝓝 (2 ^ (r - 1) * Real.Gamma r * (if s = 0 then 2 else 1))) := by
  let A : ℝ → ℝ := fun z ↦ s * z + t ^ 2 * z ^ 2 / 2
  have hA_top : Tendsto A atTop atTop := by
    have h1 : Tendsto (fun z : ℝ ↦ t ^ 2 * z ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop
        (by positivity)).atTop_div_const two_pos
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    dsimp only [A]
    linarith [mul_nonneg hs hz]
  let c : ℝ := if s = 0 then 2 else 1
  let L : ℝ := 2 ^ (r - 1) * Real.Gamma r * c
  let lo : ℝ → ℝ := fun δ ↦ min ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) * Real.Gamma r * c
  let hi : ℝ → ℝ := fun δ ↦ max ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) *
    (1 - δ / 2) ^ (-r) * Real.Gamma r * c
  have h1d : Tendsto (fun δ : ℝ ↦ 1 - δ / 2) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_id.div_const 2) : Tendsto (fun δ : ℝ ↦ 1 - δ / 2)
      (𝓝 0) (𝓝 (1 - 0 / 2)))
  have hlo_lim : Tendsto lo (𝓝 0) (𝓝 L) := by
    have hpow : Tendsto (fun δ : ℝ ↦ (1 - δ / 2) ^ (r - 1)) (𝓝 0) (𝓝 1) := by
      simpa using h1d.rpow_const (Or.inl one_ne_zero)
    have hmin : Tendsto (fun δ : ℝ ↦ min ((1 - δ / 2) ^ (r - 1)) 1) (𝓝 0) (𝓝 1) := by
      simpa using hpow.min (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [lo, L, mul_assoc] using
      (((hmin.mul_const (2 ^ (r - 1))).mul_const (Real.Gamma r)).mul_const c)
  have hhi_lim : Tendsto hi (𝓝 0) (𝓝 L) := by
    have hpow1 : Tendsto (fun δ : ℝ ↦ (1 - δ / 2) ^ (r - 1)) (𝓝 0) (𝓝 1) := by
      simpa using h1d.rpow_const (Or.inl one_ne_zero)
    have hmax : Tendsto (fun δ : ℝ ↦ max ((1 - δ / 2) ^ (r - 1)) 1) (𝓝 0) (𝓝 1) := by
      simpa using hpow1.max (tendsto_const_nhds (x := (1 : ℝ)))
    have hpow2 : Tendsto (fun δ : ℝ ↦ (1 - δ / 2) ^ (-r)) (𝓝 0) (𝓝 1) := by
      simpa using h1d.rpow_const (Or.inl one_ne_zero)
    simpa [hi, L, mul_assoc] using
      ((((hmax.mul_const (2 ^ (r - 1))).mul hpow2).mul_const (Real.Gamma r)).mul_const c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnhds : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ ∈ Ioo (0 : ℝ) 1 ∧ L - ε / 2 < lo δ ∧ hi δ < L + ε / 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
      (((hlo_lim.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by linarith))).and
        ((hhi_lim.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by linarith))))
  obtain ⟨δ, hδIoo, hlo_lt, hhi_lt⟩ := hnhds.exists
  have hδ0 : 0 < δ := hδIoo.1
  have hδ1 : δ < 1 := hδIoo.2
  have hleft_lo : Tendsto (fun z ↦ A z ^ r *
      ∫ y in Ioc 0 δ, Real.exp (-A z * y) * y ^ (r - 1)) atTop (𝓝 (Real.Gamma r)) :=
    tendsto_Ioc_exp_neg_mul_rpow hδ0 hr hA_top
  have hleft_hi : Tendsto (fun z ↦ A z ^ r *
      ∫ y in Ioc 0 δ, Real.exp (-((1 - δ / 2) * A z) * y) * y ^ (r - 1))
      atTop (𝓝 ((1 - δ / 2) ^ (-r) * Real.Gamma r)) := by
    have hB2 : Tendsto (fun z ↦ (1 - δ / 2) * A z) atTop atTop :=
      hA_top.const_mul_atTop (by linarith)
    have hbase := tendsto_Ioc_exp_neg_mul_rpow hδ0 hr hB2
    have hscaled := hbase.const_mul ((1 - δ / 2) ^ (-r))
    refine hscaled.congr' ?_
    filter_upwards [hA_top.eventually_gt_atTop 0] with z hz
    rw [Real.mul_rpow (by linarith) hz.le]
    have hcan : (1 - δ / 2) ^ (-r) * (1 - δ / 2) ^ r = 1 := by
      rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    linear_combination (A z ^ r * ∫ y in Ioc 0 δ, Real.exp (-((1 - δ / 2) * A z) * y) *
      y ^ (r - 1)) * hcan
  have hmid := tendsto_symJ_mid hs hr ht hδ0 hδ1
  have hJL_lo : ∀ᶠ z in atTop,
      lo δ - ε / 4 <
        c * (A z ^ r * ∫ y in Ioc 0 δ,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)) := by
    have ht1 : Tendsto (fun z ↦ c * (min ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) *
        (A z ^ r * ∫ y in Ioc 0 δ, Real.exp (-A z * y) * y ^ (r - 1)))) atTop (𝓝 (lo δ)) := by
      have ht1' := ((hleft_lo.const_mul (2 ^ (r - 1))).const_mul
        (min ((1 - δ / 2) ^ (r - 1)) 1)).const_mul c
      rw [show c * (min ((1 - δ / 2) ^ (r - 1)) 1 * (2 ^ (r - 1) * Real.Gamma r)) = lo δ by
        dsimp [lo]; ring] at ht1'
      refine ht1'.congr fun z ↦ by ring
    filter_upwards [ht1.eventually (Ioi_mem_nhds (by linarith : lo δ - ε / 4 < lo δ)),
      eventually_ge_atTop (0 : ℝ), hA_top.eventually_gt_atTop 0] with z hz1 hz0 hAz
    have hbd := (symJ_left_bounds hs hr hz0 hδ0 hδ1 (t := t)).1
    have hhc : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hAz.le r)) hhc
    linarith
  have hJL_hi : ∀ᶠ z in atTop,
      c * (A z ^ r * ∫ y in Ioc 0 δ,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)) < hi δ + ε / 4 := by
    have ht2 : Tendsto (fun z ↦ c * (max ((1 - δ / 2) ^ (r - 1)) 1 * 2 ^ (r - 1) *
        (A z ^ r * ∫ y in Ioc 0 δ, Real.exp (-((1 - δ / 2) * A z) * y) * y ^ (r - 1))))
        atTop (𝓝 (hi δ)) := by
      have ht2' := ((hleft_hi.const_mul (2 ^ (r - 1))).const_mul
        (max ((1 - δ / 2) ^ (r - 1)) 1)).const_mul c
      rw [show c * (max ((1 - δ / 2) ^ (r - 1)) 1 * (2 ^ (r - 1) *
        ((1 - δ / 2) ^ (-r) * Real.Gamma r))) = hi δ by dsimp [hi]; ring] at ht2'
      refine ht2'.congr fun z ↦ by ring
    filter_upwards [ht2.eventually (Iio_mem_nhds (by linarith : hi δ < hi δ + ε / 4)),
      eventually_ge_atTop (0 : ℝ), hA_top.eventually_gt_atTop 0] with z hz2 hz0 hAz
    have hbd := (symJ_left_bounds hs hr hz0 hδ0 hδ1 (t := t)).2
    have hhc : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hAz.le r)) hhc
    linarith
  have hmid_small : ∀ᶠ z in atTop,
      |A z ^ r * ∫ y in Ioc δ (2 - δ),
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1)| < ε / 8 := by
    filter_upwards [hmid.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 8))] with z hz
    simpa [Real.dist_eq, A] using hz
  have hsplit_ev : ∀ᶠ z in atTop,
      A z ^ r * symJ s r t z =
        c * (A z ^ r * (∫ y in Ioc 0 δ,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1))) +
        A z ^ r * (∫ y in Ioc δ (2 - δ),
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)) +
        (if s = 0 then 0 else
          A z ^ r * (∫ y in Ioc (2 - δ) 2,
            Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
              (y * (2 - y)) ^ (r - 1))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [symJ_eq_split hs hr hz hδ0 hδ1]
    rcases eq_or_lt_of_le hs with rfl | hspos
    · have hceq : c = 2 := by simp [c]
      have h0 := symJ_right_eq_left_of_zero (r := r) (t := t) (z := z) hδ0
      rw [hceq]
      simp only [↓reduceIte]
      linear_combination A z ^ r * h0
    · have hceq : c = 1 := by simp [c, hspos.ne']
      rw [hceq]
      simp only [hspos.ne', ↓reduceIte]
      ring
  have hright_small : ∀ᶠ z in atTop,
      |(if s = 0 then 0 else
        A z ^ r * (∫ y in Ioc (2 - δ) 2,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1)))| < ε / 8 := by
    rcases eq_or_lt_of_le hs with rfl | hspos
    · filter_upwards with _
      simp only [↓reduceIte, abs_zero]
      linarith
    · have hR := tendsto_symJ_right_pos hspos hr ht hδ0 hδ1
      filter_upwards [hR.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 8))] with z hz
      simp only [hspos.ne', ↓reduceIte]
      simpa [Real.dist_eq, A] using hz
  have hall := (hsplit_ev.and (hJL_lo.and hJL_hi)).and (hmid_small.and hright_small)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hall
  refine ⟨Z, fun z hz ↦ ?_⟩
  obtain ⟨⟨hsp, hloz, hhiz⟩, hm, hr_bd⟩ := hZ z hz
  rw [Real.dist_eq, hsp]
  obtain ⟨hm1, hm2⟩ := abs_lt.mp hm
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hr_bd
  dsimp only [L, c] at hlo_lt hhi_lt
  rw [abs_lt]
  have hL_lt : (2 ^ (r - 1) * Real.Gamma r * (if s = 0 then 2 else 1)) - ε <
      c * (A z ^ r * (∫ y in Ioc 0 δ,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1))) +
      A z ^ r * (∫ y in Ioc δ (2 - δ),
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1)) +
      (if s = 0 then 0 else A z ^ r * (∫ y in Ioc (2 - δ) 2,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1))) := by
    have h1 : (2 ^ (r - 1) * Real.Gamma r * (if s = 0 then 2 else 1)) - 3 * ε / 4 <
        c * (A z ^ r * (∫ y in Ioc 0 δ,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1))) := by
      linarith only [hlo_lt, hloz]
    linarith only [h1, hm1, hr1]
  have hR_lt :
      c * (A z ^ r * (∫ y in Ioc 0 δ,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1))) +
      A z ^ r * (∫ y in Ioc δ (2 - δ),
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1)) +
      (if s = 0 then 0 else A z ^ r * (∫ y in Ioc (2 - δ) 2,
        Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
          (y * (2 - y)) ^ (r - 1))) <
      (2 ^ (r - 1) * Real.Gamma r * (if s = 0 then 2 else 1)) + ε := by
    have h1 :
        c * (A z ^ r * (∫ y in Ioc 0 δ,
          Real.exp (-(s * z * y) - t ^ 2 * z ^ 2 * (y * (2 - y)) / 4) *
            (y * (2 - y)) ^ (r - 1))) <
        (2 ^ (r - 1) * Real.Gamma r * (if s = 0 then 2 else 1)) + 3 * ε / 4 := by
      linarith only [hhi_lt, hhiz]
    linarith only [h1, hm2, hr2]
  exact ⟨by linarith only [hL_lt], by linarith only [hR_lt]⟩

/-- **Asymptotic tail of the symmetric-model MGF (`lem:mgf-sym`):** for `s ≥ 0` and `r, t > 0`,
`log M_θ(z) - (s z + t² z² / 2 - r log(s z + t² z² / 2) + log(Γ(2r) / (2^r Γ(r))) + 1_{s=0} log 2)`
tends to `0` as `z → +∞`. -/
theorem tendsto_log_mgf_symG2M2Measure {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (ht : 0 < t) :
    Tendsto (fun z ↦ Real.log (mgf id (symG2M2Measure s r t) z) -
      (s * z + t ^ 2 * z ^ 2 / 2 - r * Real.log (s * z + t ^ 2 * z ^ 2 / 2) +
        Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
        (if s = 0 then Real.log 2 else 0))) atTop (𝓝 0) := by
  let A : ℝ → ℝ := fun z ↦ s * z + t ^ 2 * z ^ 2 / 2
  let c : ℝ := if s = 0 then 2 else 1
  let L : ℝ := 2 ^ (r - 1) * Real.Gamma r * c
  have hL_pos : 0 < L := by
    have hc : 0 < c := by dsimp [c]; split_ifs <;> norm_num
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hr)) hc
  have hbeta_eq : (ProbabilityTheory.beta (1 / 2) r)⁻¹ =
      Real.Gamma (2 * r) / (2 ^ (2 * r - 1) * (Real.Gamma r) ^ 2) := by
    rw [ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self, ProbabilityTheory.beta,
      ← two_mul r, mul_inv, inv_div, ← sq]
    ring
  have hconst_eq : (ProbabilityTheory.beta (1 / 2) r)⁻¹ * L =
      (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) * c := by
    rw [hbeta_eq]
    dsimp [L]
    have h2 : (2 : ℝ) ^ (2 * r - 1) = (2 : ℝ) ^ r * (2 : ℝ) ^ (r - 1) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    have hΓr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
    have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h2rm : (2 : ℝ) ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [h2]
    field_simp
  have hJ_lim := tendsto_rpow_mul_symJ hs hr ht
  have hlog_lim : Tendsto (fun z ↦ Real.log ((ProbabilityTheory.beta (1 / 2) r)⁻¹ *
      (A z ^ r * symJ s r t z))) atTop
      (𝓝 (Real.log ((Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) * c))) := by
    have hpos : (ProbabilityTheory.beta (1 / 2) r)⁻¹ * L ≠ 0 :=
      mul_ne_zero (inv_ne_zero (beta_pos (by norm_num) hr).ne') hL_pos.ne'
    have hlog := (Real.continuousAt_log hpos).tendsto.comp (hJ_lim.const_mul _)
    rw [hconst_eq] at hlog
    exact hlog
  have hlog_rhs : Real.log ((Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) * c) =
      Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
        (if s = 0 then Real.log 2 else 0) := by
    have h1 : 0 < Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r) :=
      div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hr))
    by_cases hs0 : s = 0
    · simp only [c, hs0, ↓reduceIte]
      rw [Real.log_mul h1.ne' two_ne_zero]
    · simp only [c, hs0, ↓reduceIte, mul_one, add_zero]
  rw [hlog_rhs] at hlog_lim
  have hA_top : Tendsto A atTop atTop := by
    have h1 : Tendsto (fun z : ℝ ↦ t ^ 2 * z ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop
        (by positivity)).atTop_div_const two_pos
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    dsimp only [A]
    linarith [mul_nonneg hs hz]
  have hsub := hlog_lim.sub_const
    (Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) + (if s = 0 then Real.log 2 else 0))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [hA_top.eventually_gt_atTop 0,
    hJ_lim.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))] with z hAz hJL
  have hAr : 0 < A z ^ r := Real.rpow_pos_of_pos hAz r
  have hJ_pos : 0 < symJ s r t z := by
    have : 0 < A z ^ r * symJ s r t z := by linarith
    exact (mul_pos_iff_of_pos_left hAr).mp this
  rw [mgf_symG2M2Measure_eq hr z]
  have hbeta_pos : 0 < (ProbabilityTheory.beta (1 / 2) r)⁻¹ :=
    inv_pos.mpr (beta_pos (by norm_num) hr)
  have harg : (ProbabilityTheory.beta (1 / 2) r)⁻¹ * Real.exp (A z) * symJ s r t z =
      Real.exp (A z) * A z ^ (-r) *
        ((ProbabilityTheory.beta (1 / 2) r)⁻¹ * (A z ^ r * symJ s r t z)) := by
    have hcan : A z ^ (-r) * A z ^ r = 1 := by
      rw [← Real.rpow_add hAz, neg_add_cancel, Real.rpow_zero]
    linear_combination ((ProbabilityTheory.beta (1 / 2) r)⁻¹ * Real.exp (A z) * symJ s r t z) *
      hcan.symm
  change Real.log ((ProbabilityTheory.beta (1 / 2) r)⁻¹ * (A z ^ r * symJ s r t z)) - _ =
    Real.log ((ProbabilityTheory.beta (1 / 2) r)⁻¹ * Real.exp (A z) * symJ s r t z) - _
  rw [harg, Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hAz _)).ne'
      (mul_pos hbeta_pos (mul_pos hAr hJ_pos)).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hAz _).ne',
    Real.log_exp, Real.log_rpow hAz]
  ring

private lemma symG2M2Measure_abs_s (s r t : ℝ) :
    symG2M2Measure |s| r t = symG2M2Measure s r t := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, symG2M2Measure_neg_s]

private lemma symG2M2Density_abs_s (s r t : ℝ) :
    symG2M2Density |s| r t = symG2M2Density s r t := by
  funext x
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, symG2M2Density_neg_s]

private lemma tendsto_log_A_div_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Tendsto (fun z ↦ Real.log (s * z + t ^ 2 * z ^ 2 / 2) / z ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ Real.log (s * z + t ^ 2 * z ^ 2 / 2) / (s * z + t ^ 2 * z ^ 2 / 2))
      atTop (𝓝 0) := by
    have ht_log : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
    have hA_top : Tendsto (fun z : ℝ ↦ s * z + t ^ 2 * z ^ 2 / 2) atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun z hz ↦ by
        linarith [mul_nonneg hs hz])
        (((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop
          (by positivity)).atTop_div_const two_pos)
    exact ht_log.comp hA_top
  have h2 : Tendsto (fun z : ℝ ↦ (s * z + t ^ 2 * z ^ 2 / 2) / z ^ 2) atTop (𝓝 (t ^ 2 / 2)) := by
    have hz : Tendsto (fun z : ℝ ↦ s / z + t ^ 2 / 2) atTop (𝓝 (0 + t ^ 2 / 2)) :=
      ((tendsto_const_nhds (x := s)).div_atTop tendsto_id).add
        (tendsto_const_nhds (x := t ^ 2 / 2))
    rw [zero_add] at hz
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hzp
    have hzp' : z ≠ 0 := hzp.ne'
    field_simp [hzp']
  simpa [div_mul_div_cancel₀] using (h1.mul h2).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hzp
    have hAz : s * z + t ^ 2 * z ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hAz])

private lemma tendsto_log_A_div_id {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Tendsto (fun z ↦ Real.log (s * z + t ^ 2 * z ^ 2 / 2) / z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ Real.log (z ^ 2 * (s / z + t ^ 2 / 2)) / z) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun z : ℝ ↦ 2 * (Real.log z / z)) atTop (𝓝 0) := by
      have ht_log : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      simpa using ht_log.const_mul 2
    have hlog2 : Tendsto (fun z : ℝ ↦ Real.log (s / z + t ^ 2 / 2) / z) atTop (𝓝 0) := by
      have harg : Tendsto (fun z : ℝ ↦ s / z + t ^ 2 / 2) atTop (𝓝 (t ^ 2 / 2)) := by
        simpa using ((tendsto_const_nhds (x := s)).div_atTop tendsto_id).add
          (tendsto_const_nhds (x := t ^ 2 / 2))
      have hL := (Real.continuousAt_log (by positivity : t ^ 2 / 2 ≠ 0)).tendsto.comp harg
      simpa using hL.div_atTop tendsto_id
    have hadd := hlog1.add hlog2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.log_mul (pow_pos hz 2).ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    ring
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  congr 2
  have hz' : z ≠ 0 := hz.ne'
  field_simp [hz']

private lemma tendsto_log_A_div_log {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Tendsto (fun z ↦ Real.log (s * z + t ^ 2 * z ^ 2 / 2) / Real.log z) atTop (𝓝 2) := by
  have harg : Tendsto (fun z : ℝ ↦ Real.log (s / z + t ^ 2 / 2) / Real.log z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ s / z + t ^ 2 / 2) atTop (𝓝 (t ^ 2 / 2)) := by
      simpa using ((tendsto_const_nhds (x := s)).div_atTop tendsto_id).add
        (tendsto_const_nhds (x := t ^ 2 / 2))
    have hL := (Real.continuousAt_log (by positivity : t ^ 2 / 2 ≠ 0)).tendsto.comp h1
    simpa using hL.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun z : ℝ ↦ (2 : ℝ) + Real.log (s / z + t ^ 2 / 2) / Real.log z)
      atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add harg
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz1
  have hz0 : 0 < z := by linarith
  have hlogz : Real.log z ≠ 0 := (Real.log_pos hz1).ne'
  have heq : s * z + t ^ 2 * z ^ 2 / 2 = z ^ 2 * (s / z + t ^ 2 / 2) := by
    have hz' : z ≠ 0 := hz0.ne'
    field_simp [hz']
  rw [heq, Real.log_mul (pow_pos hz0 2).ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
  field_simp [hlogz]

/-- **Identifiability in the symmetric model, measure form (`prop:ident-sym`):** for positive shape
`r, r'` and scale `t, t'`, `symG2M2Measure s r t = symG2M2Measure s' r' t'` holds if and only if
`(|s|, r, t) = (|s'|, r', t')` (including the pure scale-mixture case `s = 0`). -/
theorem symG2M2Measure_eq_iff {s r t s' r' t' : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hr' : 0 < r') (ht' : 0 < t') :
    symG2M2Measure s r t = symG2M2Measure s' r' t' ↔ |s| = |s'| ∧ r = r' ∧ t = t' := by
  constructor
  · intro heq
    rw [← symG2M2Measure_abs_s s r t, ← symG2M2Measure_abs_s s' r' t'] at heq
    have hs0 : 0 ≤ |s| := abs_nonneg s
    have hs0' : 0 ≤ |s'| := abs_nonneg s'
    have hM : ∀ z, mgf id (symG2M2Measure |s| r t) z = mgf id (symG2M2Measure |s'| r' t') z :=
      fun z ↦ by rw [heq]
    have h1 := tendsto_log_mgf_symG2M2Measure hs0 hr ht
    have h2 := tendsto_log_mgf_symG2M2Measure hs0' hr' ht'
    have ht_eq : t = t' := by
      have hdiv1 : Tendsto (fun z ↦ Real.log (mgf id (symG2M2Measure |s| r t) z) / z ^ 2)
          atTop (𝓝 (t ^ 2 / 2)) := by
        have hrem := h1.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
        have hmain : Tendsto (fun z : ℝ ↦
            (|s| * z + t ^ 2 * z ^ 2 / 2 - r * Real.log (|s| * z + t ^ 2 * z ^ 2 / 2) +
              Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
              (if |s| = 0 then Real.log 2 else 0)) / z ^ 2) atTop (𝓝 (t ^ 2 / 2)) := by
          have hz1 : Tendsto (fun z : ℝ ↦ |s| / z + t ^ 2 / 2) atTop (𝓝 (t ^ 2 / 2)) := by
            simpa using ((tendsto_const_nhds (x := |s|)).div_atTop tendsto_id).add
              (tendsto_const_nhds (x := t ^ 2 / 2))
          have hz2 : Tendsto (fun z : ℝ ↦ r * (Real.log (|s| * z + t ^ 2 * z ^ 2 / 2) / z ^ 2))
              atTop (𝓝 0) := by
            simpa using (tendsto_log_A_div_sq hs0 ht).const_mul r
          have hz3 : Tendsto (fun z : ℝ ↦
              (Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
                (if |s| = 0 then Real.log 2 else 0)) / z ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
          have hcomb := (hz1.sub hz2).add hz3
          rw [sub_zero, add_zero] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
          have hz' : z ≠ 0 := hz.ne'
          field_simp [hz']
          ring
        simpa using (hrem.add hmain).congr' (by filter_upwards with z; ring)
      have hdiv2 : Tendsto (fun z ↦ Real.log (mgf id (symG2M2Measure |s'| r' t') z) / z ^ 2)
          atTop (𝓝 (t' ^ 2 / 2)) := by
        have hrem := h2.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
        have hmain : Tendsto (fun z : ℝ ↦
            (|s'| * z + t' ^ 2 * z ^ 2 / 2 - r' * Real.log (|s'| * z + t' ^ 2 * z ^ 2 / 2) +
              Real.log (Real.Gamma (2 * r') / (2 ^ r' * Real.Gamma r')) +
              (if |s'| = 0 then Real.log 2 else 0)) / z ^ 2) atTop (𝓝 (t' ^ 2 / 2)) := by
          have hz1 : Tendsto (fun z : ℝ ↦ |s'| / z + t' ^ 2 / 2) atTop (𝓝 (t' ^ 2 / 2)) := by
            simpa using ((tendsto_const_nhds (x := |s'|)).div_atTop tendsto_id).add
              (tendsto_const_nhds (x := t' ^ 2 / 2))
          have hz2 : Tendsto (fun z : ℝ ↦ r' * (Real.log (|s'| * z + t' ^ 2 * z ^ 2 / 2) / z ^ 2))
              atTop (𝓝 0) := by
            simpa using (tendsto_log_A_div_sq hs0' ht').const_mul r'
          have hz3 : Tendsto (fun z : ℝ ↦
              (Real.log (Real.Gamma (2 * r') / (2 ^ r' * Real.Gamma r')) +
                (if |s'| = 0 then Real.log 2 else 0)) / z ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
          have hcomb := (hz1.sub hz2).add hz3
          rw [sub_zero, add_zero] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
          have hz' : z ≠ 0 := hz.ne'
          field_simp [hz']
          ring
        simpa using (hrem.add hmain).congr' (by filter_upwards with z; ring)
      simp_rw [hM] at hdiv1
      have hsq : t ^ 2 = t' ^ 2 := by
        have := tendsto_nhds_unique hdiv1 hdiv2
        linarith
      nlinarith
    subst ht_eq
    have hs_eq : |s| = |s'| := by
      have hdiv1 : Tendsto
          (fun z ↦ (Real.log (mgf id (symG2M2Measure |s| r t) z) - t ^ 2 * z ^ 2 / 2) / z)
          atTop (𝓝 |s|) := by
        have hrem := h1.div_atTop tendsto_id
        have hmain : Tendsto (fun z : ℝ ↦
            (|s| * z - r * Real.log (|s| * z + t ^ 2 * z ^ 2 / 2) +
              Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
              (if |s| = 0 then Real.log 2 else 0)) / z) atTop (𝓝 |s|) := by
          have hz2 : Tendsto (fun z : ℝ ↦ r * (Real.log (|s| * z + t ^ 2 * z ^ 2 / 2) / z))
              atTop (𝓝 0) := by
            simpa using (tendsto_log_A_div_id hs0 ht).const_mul r
          have hz3 : Tendsto (fun z : ℝ ↦
              (Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
                (if |s| = 0 then Real.log 2 else 0)) / z) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hcomb := ((tendsto_const_nhds (x := |s|)).sub hz2).add hz3
          rw [sub_zero, add_zero] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
          have hz' : z ≠ 0 := hz.ne'
          field_simp [hz']
          ring
        have hsum := hrem.add hmain
        rw [zero_add] at hsum
        refine hsum.congr' ?_
        filter_upwards with z
        change (Real.log (mgf id (symG2M2Measure |s| r t) z) - _) / z + _ / z = _
        ring
      have hdiv2 : Tendsto
          (fun z ↦ (Real.log (mgf id (symG2M2Measure |s'| r' t) z) - t ^ 2 * z ^ 2 / 2) / z)
          atTop (𝓝 |s'|) := by
        have hrem := h2.div_atTop tendsto_id
        have hmain : Tendsto (fun z : ℝ ↦
            (|s'| * z - r' * Real.log (|s'| * z + t ^ 2 * z ^ 2 / 2) +
              Real.log (Real.Gamma (2 * r') / (2 ^ r' * Real.Gamma r')) +
              (if |s'| = 0 then Real.log 2 else 0)) / z) atTop (𝓝 |s'|) := by
          have hz2 : Tendsto (fun z : ℝ ↦ r' * (Real.log (|s'| * z + t ^ 2 * z ^ 2 / 2) / z))
              atTop (𝓝 0) := by
            simpa using (tendsto_log_A_div_id hs0' ht).const_mul r'
          have hz3 : Tendsto (fun z : ℝ ↦
              (Real.log (Real.Gamma (2 * r') / (2 ^ r' * Real.Gamma r')) +
                (if |s'| = 0 then Real.log 2 else 0)) / z) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hcomb := ((tendsto_const_nhds (x := |s'|)).sub hz2).add hz3
          rw [sub_zero, add_zero] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
          have hz' : z ≠ 0 := hz.ne'
          field_simp [hz']
          ring
        have hsum := hrem.add hmain
        rw [zero_add] at hsum
        refine hsum.congr' ?_
        filter_upwards with z
        change (Real.log (mgf id (symG2M2Measure |s'| r' t) z) - _) / z + _ / z = _
        ring
      simp_rw [hM] at hdiv1
      exact tendsto_nhds_unique hdiv1 hdiv2
    have hr_eq : r = r' := by
      have hdiv1 : Tendsto (fun z ↦
          (Real.log (mgf id (symG2M2Measure |s| r t) z) - (|s| * z + t ^ 2 * z ^ 2 / 2)) /
            Real.log z) atTop (𝓝 (-2 * r)) := by
        have hrem := h1.div_atTop Real.tendsto_log_atTop
        have hmain : Tendsto (fun z : ℝ ↦
            (-r * Real.log (|s| * z + t ^ 2 * z ^ 2 / 2) +
              Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
              (if |s| = 0 then Real.log 2 else 0)) / Real.log z) atTop (𝓝 (-2 * r)) := by
          have hz2 : Tendsto (fun z : ℝ ↦
              -r * (Real.log (|s| * z + t ^ 2 * z ^ 2 / 2) / Real.log z))
              atTop (𝓝 (-r * 2)) :=
            (tendsto_log_A_div_log hs0 ht).const_mul (-r)
          have hz3 : Tendsto (fun z : ℝ ↦
              (Real.log (Real.Gamma (2 * r) / (2 ^ r * Real.Gamma r)) +
                (if |s| = 0 then Real.log 2 else 0)) / Real.log z) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
          have hcomb := hz2.add hz3
          rw [add_zero, show -r * 2 = -2 * r by ring] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
          have := (Real.log_pos hz).ne'
          ring
        simpa using (hrem.add hmain).congr' (by filter_upwards with z; ring)
      have hdiv2 : Tendsto (fun z ↦
          (Real.log (mgf id (symG2M2Measure |s'| r' t) z) - (|s'| * z + t ^ 2 * z ^ 2 / 2)) /
            Real.log z) atTop (𝓝 (-2 * r')) := by
        have hrem := h2.div_atTop Real.tendsto_log_atTop
        have hmain : Tendsto (fun z : ℝ ↦
            (-r' * Real.log (|s'| * z + t ^ 2 * z ^ 2 / 2) +
              Real.log (Real.Gamma (2 * r') / (2 ^ r' * Real.Gamma r')) +
              (if |s'| = 0 then Real.log 2 else 0)) / Real.log z) atTop (𝓝 (-2 * r')) := by
          have hz2 : Tendsto (fun z : ℝ ↦
              -r' * (Real.log (|s'| * z + t ^ 2 * z ^ 2 / 2) / Real.log z))
              atTop (𝓝 (-r' * 2)) :=
            (tendsto_log_A_div_log hs0' ht).const_mul (-r')
          have hz3 : Tendsto (fun z : ℝ ↦
              (Real.log (Real.Gamma (2 * r') / (2 ^ r' * Real.Gamma r')) +
                (if |s'| = 0 then Real.log 2 else 0)) / Real.log z) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
          have hcomb := hz2.add hz3
          rw [add_zero, show -r' * 2 = -2 * r' by ring] at hcomb
          refine hcomb.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
          have := (Real.log_pos hz).ne'
          ring
        have hsum := hrem.add hmain
        rw [zero_add] at hsum
        refine hsum.congr' ?_
        filter_upwards with z
        ring
      simp_rw [hM, hs_eq] at hdiv1
      have hneg := tendsto_nhds_unique hdiv1 hdiv2
      linarith
    exact ⟨hs_eq, hr_eq, rfl⟩
  · rintro ⟨hs_eq, rfl, rfl⟩
    rw [← symG2M2Measure_abs_s s r t, ← symG2M2Measure_abs_s s' r t, hs_eq]

/-- **Identifiability in the symmetric model, density form (`prop:ident-sym`):** for positive
shape `r, r'` and scale `t, t'`, `symG2M2Density s r t = symG2M2Density s' r' t'` holds if and only
if `(|s|, r, t) = (|s'|, r', t')`. -/
theorem symG2M2Density_eq_iff {s r t s' r' t' : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hr' : 0 < r') (ht' : 0 < t') :
    symG2M2Density s r t = symG2M2Density s' r' t' ↔ |s| = |s'| ∧ r = r' ∧ t = t' := by
  rw [← symG2M2Measure_eq_iff hr ht hr' ht',
    symG2M2Measure_eq_withDensity hr ht, symG2M2Measure_eq_withDensity hr' ht',
    withDensity_eq_iff_of_sigmaFinite
      (continuous_symG2M2Density hr ht).measurable.ennreal_ofReal.aemeasurable
      (continuous_symG2M2Density hr' ht').measurable.ennreal_ofReal.aemeasurable]
  have hae : (fun x ↦ ENNReal.ofReal (symG2M2Density s r t x)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (symG2M2Density s' r' t' x)) ↔
      symG2M2Density s r t =ᵐ[volume] symG2M2Density s' r' t' := by
    constructor <;> intro h <;> filter_upwards [h] with x hx
    · exact (ENNReal.ofReal_eq_ofReal_iff (symG2M2Density_nonneg _ _ _ x)
        (symG2M2Density_nonneg _ _ _ x)).mp hx
    · exact congrArg ENNReal.ofReal hx
  rw [hae, (continuous_symG2M2Density hr ht).ae_eq_iff_eq (μ := volume)
    (continuous_symG2M2Density hr' ht')]


end Papers.arxiv_2611_21863

end
