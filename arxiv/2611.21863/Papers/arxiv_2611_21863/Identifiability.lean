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
public import Papers.arxiv_2611_21863.SymIdentifiability
public import Papers.arxiv_2611_21863.MGFAsymptotics

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# Identifiability of the Graded Two-Component Gaussian Mixture Model

This module formalizes Section 3 (`\label{sec:ident}`) and Appendix A (`\label{app:ident}`) of
Dharmawan and Chin, *When Is Membership Graded? Identifiability and Resolution Limits of a Graded
Gaussian Mixture Model* (`arXiv:2611.21863v1`), building on `SymIdentifiability` (`lem:mgf-sym`,
`prop:ident-sym`) and `MGFAsymptotics` (`lem:mgf2`).

## Main declarations

* `Papers.arxiv_2611_21863.strictAntiOn_beta_left`: strict antitonicity of `a ↦ B(a, b)` on
  `(0, ∞)`.
* `Papers.arxiv_2611_21863.g2m2Measure_eq_iff` and `Papers.arxiv_2611_21863.g2m2Density_eq_iff`:
  identifiability of `(μ₁, μ₂, σ₁, σ₂, a, b)` up to label swap when `(μ₁, σ₁) ≠ (μ₂, σ₂)`
  (`prop:ident`), together with identification of `c = a + b` and `π = a / (a + b)` up to `1 - π`
  (`Papers.arxiv_2611_21863.g2m2Measure_eq_concentration_pi`).

## Source correspondence

* `sections/identifiability.tex` (`lem:mgf2`, `prop:ident`).
* `sections/appendix_proofs.tex`, lines 1–75 (`lem:mgf-sym`,
  `prop:ident-sym`, proofs of `lem:mgf2` and `prop:ident`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2611_21863

/-! ### General two-type identifiability (`prop:ident`) -/

/-- Strict antitonicity of `a ↦ B(a, b)` on `(0, ∞)` for fixed `b > 0` (`app:ident`). -/
theorem strictAntiOn_beta_left {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun a ↦ ProbabilityTheory.beta a b) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have h1 : ProbabilityTheory.beta a₁ b =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (a₁ - 1) * (1 - u) ^ (b - 1) := by
    let _ := isProbabilityMeasureBeta ha₁ hb
    have h := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha₁ hb (fun _ ↦ (1 : ℝ))
    have huniv : ∫ _, (1 : ℝ) ∂betaMeasure a₁ b = 1 := by simp [probReal_univ]
    rw [huniv] at h
    simp only [smul_eq_mul, mul_one, one_div] at h
    have hpos := (beta_pos ha₁ hb).ne'
    calc ProbabilityTheory.beta a₁ b
      = ProbabilityTheory.beta a₁ b * 1 := (mul_one _).symm
      _ = ProbabilityTheory.beta a₁ b * ((ProbabilityTheory.beta a₁ b)⁻¹ *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (a₁ - 1) * (1 - u) ^ (b - 1)) := by rw [← h]
      _ = ∫ u in Ioo (0 : ℝ) 1, u ^ (a₁ - 1) * (1 - u) ^ (b - 1) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  have h2 : ProbabilityTheory.beta a₂ b =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (a₂ - 1) * (1 - u) ^ (b - 1) := by
    let _ := isProbabilityMeasureBeta ha₂ hb
    have h := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha₂ hb (fun _ ↦ (1 : ℝ))
    have huniv : ∫ _, (1 : ℝ) ∂betaMeasure a₂ b = 1 := by simp [probReal_univ]
    rw [huniv] at h
    simp only [smul_eq_mul, mul_one, one_div] at h
    have hpos := (beta_pos ha₂ hb).ne'
    calc ProbabilityTheory.beta a₂ b
      = ProbabilityTheory.beta a₂ b * 1 := (mul_one _).symm
      _ = ProbabilityTheory.beta a₂ b * ((ProbabilityTheory.beta a₂ b)⁻¹ *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (a₂ - 1) * (1 - u) ^ (b - 1)) := by rw [← h]
      _ = ∫ u in Ioo (0 : ℝ) 1, u ^ (a₂ - 1) * (1 - u) ^ (b - 1) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (a₁ - 1) * (1 - u) ^ (b - 1)) (Ioo (0 : ℝ) 1) := by
    simpa [mul_comm] using integrableOn_betaKernel_Ioo hb ha₁
  have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (a₂ - 1) * (1 - u) ^ (b - 1)) (Ioo (0 : ℝ) 1) := by
    simpa [mul_comm] using integrableOn_betaKernel_Ioo hb ha₂
  have hpos_diff : 0 < ∫ u in Ioo (0 : ℝ) 1,
      (u ^ (a₁ - 1) * (1 - u) ^ (b - 1) - u ^ (a₂ - 1) * (1 - u) ^ (b - 1)) := by
    have hpos_mem : ∀ u ∈ Ioo (0 : ℝ) 1,
        0 < u ^ (a₁ - 1) * (1 - u) ^ (b - 1) - u ^ (a₂ - 1) * (1 - u) ^ (b - 1) := by
      intro u hu
      have hpow : u ^ (a₂ - 1) < u ^ (a₁ - 1) :=
        Real.rpow_lt_rpow_of_exponent_gt hu.1 hu.2 (by linarith)
      have hbpow : 0 < (1 - u) ^ (b - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _
      exact sub_pos.mpr (mul_lt_mul_of_pos_right hpow hbpow)
    have hnn : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
        0 ≤ u ^ (a₁ - 1) * (1 - u) ^ (b - 1) - u ^ (a₂ - 1) * (1 - u) ^ (b - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hpos_mem u hu).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hint1.sub hint2)]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun u ↦ u ^ (a₁ - 1) * (1 - u) ^ (b - 1) -
          u ^ (a₂ - 1) * (1 - u) ^ (b - 1)) ∩ Ioo (0 : ℝ) 1 :=
      fun u hu ↦ ⟨ne_of_gt (hpos_mem u hu), hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub hint1 hint2, ← h1, ← h2] at hpos_diff
  linarith

private lemma g2m2_ordered_ident {μ₁ μ₂ σ₁ σ₂ a b μ₁' μ₂' σ₁' σ₂' a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ha' : 0 < a') (hb' : 0 < b') (hσ₁' : 0 < σ₁') (hσ₂' : 0 < σ₂')
    (hlex : σ₂ < σ₁ ∨ (σ₁ = σ₂ ∧ μ₂ < μ₁))
    (hlex' : σ₂' < σ₁' ∨ (σ₁' = σ₂' ∧ μ₂' < μ₁'))
    (heq : g2m2Measure μ₁ μ₂ σ₁ σ₂ a b = g2m2Measure μ₁' μ₂' σ₁' σ₂' a' b') :
    μ₁ = μ₁' ∧ μ₂ = μ₂' ∧ σ₁ = σ₁' ∧ σ₂ = σ₂' ∧ a = a' ∧ b = b' := by
  have h1 := isBigO_log_mgf_g2m2Measure ha hb hσ₁ hσ₂ hlex
  have h2 := isBigO_log_mgf_g2m2Measure ha' hb' hσ₁' hσ₂' hlex'
  have hM : ∀ z, Real.log (mgf id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) z) =
      Real.log (mgf id (g2m2Measure μ₁' μ₂' σ₁' σ₂' a' b') z) := fun z ↦ by rw [heq]
  let C₀ := Real.log (Real.Gamma b / ProbabilityTheory.beta a b) - b * Real.log (σ₁ ^ 2)
  let C₀' := Real.log (Real.Gamma b' / ProbabilityTheory.beta a' b') - b' * Real.log (σ₁' ^ 2)
  let C₁ := -b * (μ₁ - μ₂) / σ₁ ^ 2
  let C₁' := -b' * (μ₁' - μ₂') / σ₁' ^ 2
  let C₂ := b * (μ₁ - μ₂) ^ 2 / (2 * σ₁ ^ 4) +
    b * (b + 1) * (σ₁ ^ 2 + σ₂ ^ 2) / (2 * σ₁ ^ 4) - (a - 1) * b / σ₁ ^ 2
  let C₂' := b' * (μ₁' - μ₂') ^ 2 / (2 * σ₁' ^ 4) +
    b' * (b' + 1) * (σ₁' ^ 2 + σ₂' ^ 2) / (2 * σ₁' ^ 4) - (a' - 1) * b' / σ₁' ^ 2
  have hdiff : (fun z : ℝ ↦
      ((σ₁' ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁' - μ₁) * z - 2 * (b' - b) * Real.log z +
        (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
    have hsub := h1.sub h2
    refine hsub.congr_left fun z ↦ ?_
    rw [hM z]
    dsimp only [C₀, C₀', C₁, C₁', C₂, C₂']
    ring
  have hσ₁_eq : σ₁ = σ₁' := by
    have hm := (isBigO_refl (fun z : ℝ ↦ z ^ (-2 : ℝ)) atTop).mul hdiff
    have hlim0 : Tendsto (fun z : ℝ ↦ z ^ (-2 : ℝ) *
        (((σ₁' ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁' - μ₁) * z - 2 * (b' - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 0) := by
      refine hm.trans_tendsto ?_
      have h5 : Tendsto (fun z : ℝ ↦ z ^ (-5 : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5)
      refine h5.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← Real.rpow_add hz]
      norm_num
    have hlim_c : Tendsto (fun z : ℝ ↦ z ^ (-2 : ℝ) *
        (((σ₁' ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁' - μ₁) * z - 2 * (b' - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2))
        atTop (𝓝 ((σ₁' ^ 2 - σ₁ ^ 2) / 2)) := by
      have hlog : Tendsto (fun z : ℝ ↦ Real.log z / z ^ 2) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := (2 : ℝ)) two_pos).tendsto_div_nhds_zero
      have hz1 : Tendsto (fun z : ℝ ↦ (μ₁' - μ₁) / z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hz2 : Tendsto (fun z : ℝ ↦ (C₀' - C₀) / z ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
      have hz3 : Tendsto (fun z : ℝ ↦ (C₁' - C₁) / z ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0))
      have hz4 : Tendsto (fun z : ℝ ↦ (C₂' - C₂) / z ^ 4) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0))
      have hcomb := ((((tendsto_const_nhds (x := (σ₁' ^ 2 - σ₁ ^ 2) / 2)).add hz1).sub
        (hlog.const_mul (2 * (b' - b)))).add hz2).add (hz3.add hz4)
      simp only [add_zero, mul_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [Real.rpow_neg hz.le, ← Real.rpow_natCast z 2, Nat.cast_ofNat, Real.rpow_two]
      have hz' : z ≠ 0 := hz.ne'
      field_simp [hz']
      ring
    have hsq := tendsto_nhds_unique hlim_c hlim0
    nlinarith
  subst hσ₁_eq
  have hμ₁_eq : μ₁ = μ₁' := by
    have hm := (isBigO_refl (fun z : ℝ ↦ z ^ (-1 : ℝ)) atTop).mul hdiff
    have hlim0 : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℝ) *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁' - μ₁) * z - 2 * (b' - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 0) := by
      refine hm.trans_tendsto ?_
      have h4 : Tendsto (fun z : ℝ ↦ z ^ (-4 : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← Real.rpow_add hz]
      norm_num
    have hlim_c : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℝ) *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁' - μ₁) * z - 2 * (b' - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 (μ₁' - μ₁)) := by
      have hlog : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero
      have hz1 : Tendsto (fun z : ℝ ↦ (C₀' - C₀) / z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hz2 : Tendsto (fun z : ℝ ↦ (C₁' - C₁) / z ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
      have hz3 : Tendsto (fun z : ℝ ↦ (C₂' - C₂) / z ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0))
      have hcomb := (((tendsto_const_nhds (x := μ₁' - μ₁)).sub
        (hlog.const_mul (2 * (b' - b)))).add hz1).add (hz2.add hz3)
      simp only [add_zero, mul_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [Real.rpow_neg hz.le, Real.rpow_one]
      have hz' : z ≠ 0 := hz.ne'
      field_simp [hz']
      ring
    linarith [tendsto_nhds_unique hlim_c hlim0]
  subst hμ₁_eq
  have hb_eq : b = b' := by
    have hlog_inv : (fun z : ℝ ↦ (Real.log z)⁻¹) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with z hz
      have h1 : 1 ≤ Real.log z := by
        simpa using Real.log_le_log (Real.exp_pos 1) hz
      rw [one_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), norm_one]
      exact inv_le_one_of_one_le₀ h1
    have hm := hlog_inv.mul hdiff
    have hlim0 : Tendsto (fun z : ℝ ↦ (Real.log z)⁻¹ *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b' - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 0) :=
      hm.trans_tendsto (by simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3))
    have hlim_c : Tendsto (fun z : ℝ ↦ (Real.log z)⁻¹ *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b' - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2))
        atTop (𝓝 (-2 * (b' - b))) := by
      have hz0 : Tendsto (fun z : ℝ ↦ (C₀' - C₀) / Real.log z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have hz1 : Tendsto (fun z : ℝ ↦ (C₁' - C₁) / (z * Real.log z)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
      have hz2 : Tendsto (fun z : ℝ ↦ (C₂' - C₂) / (z ^ 2 * Real.log z)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_mul_atTop₀
            Real.tendsto_log_atTop)
      have hcomb := ((tendsto_const_nhds (x := -2 * (b' - b))).add hz0).add (hz1.add hz2)
      simp only [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
      have hlogz : Real.log z ≠ 0 := (Real.log_pos hz).ne'
      have hz' : z ≠ 0 := (by linarith : (0 : ℝ) < z).ne'
      field_simp [hlogz, hz']
      ring
    linarith [tendsto_nhds_unique hlim_c hlim0]
  subst hb_eq
  have hC₀_eq : C₀' = C₀ := by
    have hlim0 : Tendsto (fun z : ℝ ↦
        ((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2) atTop (𝓝 0) :=
      hdiff.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3))
    have hlim_c : Tendsto (fun z : ℝ ↦
        ((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2) atTop (𝓝 (C₀' - C₀)) := by
      have hz1 : Tendsto (fun z : ℝ ↦ (C₁' - C₁) / z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hz2 : Tendsto (fun z : ℝ ↦ (C₂' - C₂) / z ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
      have hcomb := (tendsto_const_nhds (x := C₀' - C₀)).add (hz1.add hz2)
      simp only [add_zero] at hcomb
      refine hcomb.congr fun z ↦ by ring
    linarith [tendsto_nhds_unique hlim_c hlim0]
  have ha_eq : a = a' := by
    have hlog_eq : Real.log (Real.Gamma b / ProbabilityTheory.beta a' b) =
        Real.log (Real.Gamma b / ProbabilityTheory.beta a b) := by
      dsimp only [C₀, C₀'] at hC₀_eq
      linarith
    have hfrac_eq : Real.Gamma b / ProbabilityTheory.beta a' b =
        Real.Gamma b / ProbabilityTheory.beta a b :=
      Real.log_injOn_pos
        (div_pos (Real.Gamma_pos_of_pos hb) (beta_pos ha' hb))
        (div_pos (Real.Gamma_pos_of_pos hb) (beta_pos ha hb))
        hlog_eq
    have hβ_eq : ProbabilityTheory.beta a b = ProbabilityTheory.beta a' b := by
      have hΓ : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
      have h1 : (ProbabilityTheory.beta a' b)⁻¹ = (ProbabilityTheory.beta a b)⁻¹ := by
        simpa [div_eq_mul_inv] using mul_left_cancel₀ hΓ hfrac_eq
      exact (inv_inj.mp h1).symm
    exact (strictAntiOn_beta_left hb).injOn ha ha' hβ_eq
  subst ha_eq
  have hC₁_eq : C₁' = C₁ := by
    have hm := (isBigO_refl (fun z : ℝ ↦ z) atTop).mul hdiff
    have hlim0 : Tendsto (fun z : ℝ ↦ z *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 0) := by
      refine hm.trans_tendsto ?_
      have h2 : Tendsto (fun z : ℝ ↦ z ^ (-2 : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      conv_rhs => lhs; rw [← Real.rpow_one z]
      rw [← Real.rpow_add hz]
      norm_num
    have hlim_c : Tendsto (fun z : ℝ ↦ z *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 (C₁' - C₁)) := by
      have hz2 : Tendsto (fun z : ℝ ↦ (C₂' - C₂) / z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hcomb := (tendsto_const_nhds (x := C₁' - C₁)).add hz2
      rw [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hz' : z ≠ 0 := hz.ne'
      rw [hC₀_eq]
      field_simp [hz']
      ring
    linarith [tendsto_nhds_unique hlim_c hlim0]
  have hμ₂_eq : μ₂ = μ₂' := by
    dsimp only [C₁, C₁'] at hC₁_eq
    have hcoef : -b / σ₁ ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb.ne') (sq_pos_of_pos hσ₁).ne'
    have h1 : (-b / σ₁ ^ 2) * (μ₁ - μ₂') = (-b / σ₁ ^ 2) * (μ₁ - μ₂) := by
      linear_combination hC₁_eq
    linarith [mul_left_cancel₀ hcoef h1]
  subst hμ₂_eq
  have hC₂_eq : C₂' = C₂ := by
    have hm := (isBigO_refl (fun z : ℝ ↦ z ^ (2 : ℝ)) atTop).mul hdiff
    have hlim0 : Tendsto (fun z : ℝ ↦ z ^ (2 : ℝ) *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 0) := by
      refine hm.trans_tendsto ?_
      have h1 : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℝ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop one_pos
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← Real.rpow_add hz]
      norm_num
    have hlim_c : Tendsto (fun z : ℝ ↦ z ^ (2 : ℝ) *
        (((σ₁ ^ 2 - σ₁ ^ 2) / 2) * z ^ 2 + (μ₁ - μ₁) * z - 2 * (b - b) * Real.log z +
          (C₀' - C₀) + (C₁' - C₁) / z + (C₂' - C₂) / z ^ 2)) atTop (𝓝 (C₂' - C₂)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hz' : z ≠ 0 := hz.ne'
      rw [hC₀_eq, hC₁_eq, Real.rpow_two]
      field_simp [hz']
      ring
    linarith [tendsto_nhds_unique hlim_c hlim0]
  have hσ₂_eq : σ₂ = σ₂' := by
    dsimp only [C₂, C₂'] at hC₂_eq
    have hcoef : b * (b + 1) / (2 * σ₁ ^ 4) ≠ 0 := by positivity
    have h1 : (b * (b + 1) / (2 * σ₁ ^ 4)) * σ₂' ^ 2 =
        (b * (b + 1) / (2 * σ₁ ^ 4)) * σ₂ ^ 2 := by
      linear_combination hC₂_eq
    have hsq := mul_left_cancel₀ hcoef h1
    nlinarith
  exact ⟨rfl, rfl, rfl, hσ₂_eq, rfl, rfl⟩

/-- **Identifiability in the general two-type model, measure form (`prop:ident`):**
Among parameters with `(μ₁, σ₁) ≠ (μ₂, σ₂)` and `a, b, σ₁, σ₂ > 0`, `g2m2Measure` determines
`(μ₁, μ₂, σ₁, σ₂, a, b)` uniquely up to the label swap
`(μ₁, μ₂, σ₁, σ₂, a, b) ↦ (μ₂, μ₁, σ₂, σ₁, b, a)`. -/
theorem g2m2Measure_eq_iff {μ₁ μ₂ σ₁ σ₂ a b μ₁' μ₂' σ₁' σ₂' a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ha' : 0 < a') (hb' : 0 < b') (hσ₁' : 0 < σ₁') (hσ₂' : 0 < σ₂')
    (hne : (μ₁, σ₁) ≠ (μ₂, σ₂)) (hne' : (μ₁', σ₁') ≠ (μ₂', σ₂')) :
    g2m2Measure μ₁ μ₂ σ₁ σ₂ a b = g2m2Measure μ₁' μ₂' σ₁' σ₂' a' b' ↔
      (μ₁ = μ₁' ∧ μ₂ = μ₂' ∧ σ₁ = σ₁' ∧ σ₂ = σ₂' ∧ a = a' ∧ b = b') ∨
      (μ₁ = μ₂' ∧ μ₂ = μ₁' ∧ σ₁ = σ₂' ∧ σ₂ = σ₁' ∧ a = b' ∧ b = a') := by
  constructor
  · intro heq
    have htri : ∀ x₁ y₁ x₂ y₂ : ℝ, (x₁, y₁) ≠ (x₂, y₂) →
        (y₂ < y₁ ∨ (y₁ = y₂ ∧ x₂ < x₁)) ∨ (y₁ < y₂ ∨ (y₂ = y₁ ∧ x₁ < x₂)) := by
      intro x₁ y₁ x₂ y₂ hne_xy
      rcases lt_trichotomy y₁ y₂ with h | rfl | h
      · exact Or.inr (Or.inl h)
      · rcases lt_trichotomy x₁ x₂ with hx | rfl | hx
        · exact Or.inr (Or.inr ⟨rfl, hx⟩)
        · exact absurd rfl hne_xy
        · exact Or.inl (Or.inr ⟨rfl, hx⟩)
      · exact Or.inl (Or.inl h)
    rcases htri μ₁ σ₁ μ₂ σ₂ hne with hlex | hlex <;>
      rcases htri μ₁' σ₁' μ₂' σ₂' hne' with hlex' | hlex'
    · exact Or.inl (g2m2_ordered_ident ha hb hσ₁ hσ₂ ha' hb' hσ₁' hσ₂' hlex hlex' heq)
    · rw [g2m2Measure_swap μ₁' μ₂' σ₁' σ₂' a' b'] at heq
      have h := g2m2_ordered_ident ha hb hσ₁ hσ₂ hb' ha' hσ₂' hσ₁' hlex hlex' heq
      exact Or.inr h
    · rw [g2m2Measure_swap μ₁ μ₂ σ₁ σ₂ a b] at heq
      have h := g2m2_ordered_ident hb ha hσ₂ hσ₁ ha' hb' hσ₁' hσ₂' hlex hlex' heq
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [g2m2Measure_swap μ₁ μ₂ σ₁ σ₂ a b, g2m2Measure_swap μ₁' μ₂' σ₁' σ₂' a' b'] at heq
      have h := g2m2_ordered_ident hb ha hσ₂ hσ₁ hb' ha' hσ₂' hσ₁' hlex hlex' heq
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rfl
    · exact g2m2Measure_swap μ₁ μ₂ σ₁ σ₂ a b

/-- **Identifiability in the general two-type model, density form (`prop:ident`):**
Among parameters with `(μ₁, σ₁) ≠ (μ₂, σ₂)` and `a, b, σ₁, σ₂ > 0`, `g2m2Density` determines
`(μ₁, μ₂, σ₁, σ₂, a, b)` uniquely up to the label swap. -/
theorem g2m2Density_eq_iff {μ₁ μ₂ σ₁ σ₂ a b μ₁' μ₂' σ₁' σ₂' a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ha' : 0 < a') (hb' : 0 < b') (hσ₁' : 0 < σ₁') (hσ₂' : 0 < σ₂')
    (hne : (μ₁, σ₁) ≠ (μ₂, σ₂)) (hne' : (μ₁', σ₁') ≠ (μ₂', σ₂')) :
    g2m2Density μ₁ μ₂ σ₁ σ₂ a b = g2m2Density μ₁' μ₂' σ₁' σ₂' a' b' ↔
      (μ₁ = μ₁' ∧ μ₂ = μ₂' ∧ σ₁ = σ₁' ∧ σ₂ = σ₂' ∧ a = a' ∧ b = b') ∨
      (μ₁ = μ₂' ∧ μ₂ = μ₁' ∧ σ₁ = σ₂' ∧ σ₂ = σ₁' ∧ a = b' ∧ b = a') := by
  rw [← g2m2Measure_eq_iff ha hb hσ₁ hσ₂ ha' hb' hσ₁' hσ₂' hne hne',
    g2m2Measure_eq_withDensity ha hb hσ₁ hσ₂, g2m2Measure_eq_withDensity ha' hb' hσ₁' hσ₂',
    withDensity_eq_iff_of_sigmaFinite
      (continuous_g2m2Density ha hb hσ₁ hσ₂).measurable.ennreal_ofReal.aemeasurable
      (continuous_g2m2Density ha' hb' hσ₁' hσ₂').measurable.ennreal_ofReal.aemeasurable]
  have hae : (fun x ↦ ENNReal.ofReal (g2m2Density μ₁ μ₂ σ₁ σ₂ a b x)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (g2m2Density μ₁' μ₂' σ₁' σ₂' a' b' x)) ↔
      g2m2Density μ₁ μ₂ σ₁ σ₂ a b =ᵐ[volume] g2m2Density μ₁' μ₂' σ₁' σ₂' a' b' := by
    constructor <;> intro h <;> filter_upwards [h] with x hx
    · exact (ENNReal.ofReal_eq_ofReal_iff (g2m2Density_nonneg _ _ _ _ _ _ x)
        (g2m2Density_nonneg _ _ _ _ _ _ x)).mp hx
    · exact congrArg ENNReal.ofReal hx
  rw [hae, (continuous_g2m2Density ha hb hσ₁ hσ₂).ae_eq_iff_eq (μ := volume)
    (continuous_g2m2Density ha' hb' hσ₁' hσ₂')]

/-- **Identifiability of concentration `c` and prior mean membership `π` (`prop:ident`):**
Under the hypotheses of `g2m2Measure_eq_iff`, equality of laws forces `a + b = a' + b'` and
`a / (a + b) = a' / (a' + b')` or `a / (a + b) = 1 - a' / (a' + b')`. -/
theorem g2m2Measure_eq_concentration_pi {μ₁ μ₂ σ₁ σ₂ a b μ₁' μ₂' σ₁' σ₂' a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ha' : 0 < a') (hb' : 0 < b') (hσ₁' : 0 < σ₁') (hσ₂' : 0 < σ₂')
    (hne : (μ₁, σ₁) ≠ (μ₂, σ₂)) (hne' : (μ₁', σ₁') ≠ (μ₂', σ₂'))
    (heq : g2m2Measure μ₁ μ₂ σ₁ σ₂ a b = g2m2Measure μ₁' μ₂' σ₁' σ₂' a' b') :
    a + b = a' + b' ∧
      (a / (a + b) = a' / (a' + b') ∨ a / (a + b) = 1 - a' / (a' + b')) := by
  have h := (g2m2Measure_eq_iff ha hb hσ₁ hσ₂ ha' hb' hσ₁' hσ₂' hne hne').mp heq
  rcases h with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, ha_eq, hb_eq⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · rw [ha_eq, hb_eq]
    refine ⟨add_comm _ _, Or.inr ?_⟩
    have hab : b' + a' ≠ 0 := (add_pos hb' ha').ne'
    field_simp [hab]
    ring

end Papers.arxiv_2611_21863

end
