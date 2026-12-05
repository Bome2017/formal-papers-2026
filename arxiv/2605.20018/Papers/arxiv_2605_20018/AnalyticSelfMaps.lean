module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.AnalyticSelfMapsCore
public import Papers.arxiv_2605_20018.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Analytic Self-Maps of the Unit Disc for Corollary 1.4 and Remark 5.1

This module establishes the $\mathcal{B}_{\psi,\varepsilon}$ membership, integral approximation,
and sharp logarithmic square-function bounds for analytic self-maps of the unit disc needed for
Corollary 1.4 and Remark 5.1 of Llorente and Nicolau (arXiv:2605.20018).
-/

public section

namespace Papers.arxiv_2605_20018

open Complex Metric Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Laplacian

private lemma norm_grad_laplacian_pulledBackPotential_le {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖fderiv ℝ (Δ (pulledBackPotential f)) ζ‖ ≤
      40 * Real.exp (-2 * ζ.im) / (1 - Real.exp (-2 * ζ.im)) ^ 3 := by
  have hz : expCover ζ ∈ ball (0 : ℂ) 1 := expCover_mem_ball hζ
  have hfz : ‖f (expCover ζ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  have hden_fz_pos : 0 < 1 - ‖f (expCover ζ)‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz
  have hz_norm : ‖expCover ζ‖ = Real.exp (-ζ.im) := norm_expCover ζ
  have hden_z_pos : 0 < 1 - Real.exp (-2 * ζ.im) := by
    have hsq : Real.exp (-2 * ζ.im) = Real.exp (-ζ.im) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hsq, ← hz_norm]
    exact TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_ev : Δ (pulledBackPotential f) =ᶠ[𝓝 ζ]
      fun w ↦ 4 * Real.exp (-2 * w.im) * ‖deriv f (expCover w)‖ ^ 2 /
        (1 - ‖f (expCover w)‖ ^ 2) ^ 2 := by
    filter_upwards [hopen.mem_nhds hζ] with w hw
    exact laplacian_pulledBackPotential hf_diff hf_maps hw
  rw [h_ev.fderiv_eq]
  let A : ℂ → ℝ := fun w ↦ 4 * Real.exp (-2 * w.im)
  let B : ℂ → ℝ := fun w ↦ ‖deriv f (expCover w)‖ ^ 2 / (1 - ‖f (expCover w)‖ ^ 2) ^ 2
  have hA_fderiv : HasFDerivAt A
      ((-8 * Real.exp (-2 * ζ.im)) • Complex.imCLM) ζ := by
    have him : HasFDerivAt (fun w : ℂ ↦ -2 * w.im) ((-2 : ℝ) • Complex.imCLM) ζ :=
      Complex.imCLM.hasFDerivAt.const_mul (-2 : ℝ)
    have hexp := him.exp
    have hmul := hexp.const_mul (4 : ℝ)
    convert hmul using 1
    ext v
    simp
    ring
  have hdf_holo : DifferentiableOn ℂ (deriv f) (ball 0 1) :=
    (hf_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hf_at : DifferentiableAt ℂ f (expCover ζ) :=
    hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdf_at : DifferentiableAt ℂ (deriv f) (expCover ζ) :=
    hdf_holo.differentiableAt (isOpen_ball.mem_nhds hz)
  have hf_comp_real : HasFDerivAt (fun w ↦ f (expCover w))
      ((deriv f (expCover ζ) * Complex.I * expCover ζ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h0 : HasDerivAt (fun w ↦ f (expCover w))
        (deriv f (expCover ζ) * (Complex.I * expCover ζ)) ζ :=
      hf_at.hasDerivAt.comp ζ (hasDerivAt_expCover ζ)
    refine (h0.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hdf_comp_real : HasFDerivAt (fun w ↦ deriv f (expCover w))
      ((deriv (deriv f) (expCover ζ) * Complex.I * expCover ζ) •
        ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h0 : HasDerivAt (fun w ↦ deriv f (expCover w))
        (deriv (deriv f) (expCover ζ) * (Complex.I * expCover ζ)) ζ :=
      hdf_at.hasDerivAt.comp ζ (hasDerivAt_expCover ζ)
    refine (h0.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  set z₀ := expCover ζ
  set f₀ := f z₀
  set df₀ := deriv f z₀
  set ddf₀ := deriv (deriv f) z₀
  set D := 1 - ‖f₀‖ ^ 2
  have hD_pos : 0 < D := hden_fz_pos
  have hnum_fderiv : HasFDerivAt (fun w ↦ ‖deriv f (expCover w)‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ df₀).comp
        ((ddf₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ)) ζ := by
    simpa [two_smul] using hdf_comp_real.norm_sq
  have hden_fderiv : HasFDerivAt (fun w ↦ 1 - ‖f (expCover w)‖ ^ 2)
      (-((2 : ℝ) • (innerSL ℝ f₀).comp
        ((df₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ))) ζ := by
    simpa [two_smul] using hf_comp_real.norm_sq.const_sub 1
  have hden2_fderiv : HasFDerivAt (fun w ↦ (1 - ‖f (expCover w)‖ ^ 2) ^ 2)
      (((2 : ℝ) * D ^ (2 - 1 : ℕ)) •
        (-((2 : ℝ) • (innerSL ℝ f₀).comp
          ((df₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ)))) ζ := by
    refine (hden_fderiv.pow 2).congr_fderiv ?_
    ext v
    simp [D, f₀, z₀, smul_apply, smul_eq_mul]
  have hinv_den2 : HasFDerivAt (fun w ↦ ((1 - ‖f (expCover w)‖ ^ 2) ^ 2)⁻¹)
      ((-((D ^ 2) ^ 2)⁻¹) •
        (((2 : ℝ) * D ^ (2 - 1 : ℕ)) •
          (-((2 : ℝ) • (innerSL ℝ f₀).comp
            ((df₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ))))) ζ :=
    (hasDerivAt_inv (pow_ne_zero 2 hD_pos.ne')).comp_hasFDerivAt ζ hden2_fderiv
  have hB_fderiv : HasFDerivAt B
      (‖df₀‖ ^ 2 • ((-((D ^ 2) ^ 2)⁻¹) •
        (((2 : ℝ) * D ^ (2 - 1 : ℕ)) •
          (-((2 : ℝ) • (innerSL ℝ f₀).comp
            ((df₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ))))) +
       (D ^ 2)⁻¹ • ((2 : ℝ) • (innerSL ℝ df₀).comp
          ((ddf₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ))) ζ :=
    hnum_fderiv.mul hinv_den2
  have hAB_fderiv := (hA_fderiv.mul hB_fderiv).fderiv
  have hfn_eq : (fun w ↦ 4 * Real.exp (-2 * w.im) * ‖deriv f (expCover w)‖ ^ 2 /
      (1 - ‖f (expCover w)‖ ^ 2) ^ 2) = A * B := by
    ext w; simp [A, B]; ring
  rw [hfn_eq, hAB_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hSP1 : ‖df₀‖ / D ≤ 1 / (1 - Real.exp (-2 * ζ.im)) := by
    have hle := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hf_maps hz
    have hsq : 1 - ‖z₀‖ ^ 2 = 1 - Real.exp (-2 * ζ.im) := by
      rw [hz_norm, ← Real.exp_nat_mul]; ring_nf
    rwa [hsq] at hle
  have hSP2 : (1 - Real.exp (-2 * ζ.im)) ^ 2 *
      ‖ddf₀ / (D : ℂ) + 2 * starRingEnd ℂ f₀ * df₀ ^ 2 / (D : ℂ) ^ 2‖ ≤ 4 := by
    have hle := norm_second_combo_le hf_diff hf_maps hz
    have hsq : 1 - ‖z₀‖ ^ 2 = 1 - Real.exp (-2 * ζ.im) := by
      rw [hz_norm, ← Real.exp_nat_mul]; ring_nf
    rwa [hsq] at hle
  have hval : (A ζ • (‖df₀‖ ^ 2 • ((-((D ^ 2) ^ 2)⁻¹) •
        (((2 : ℝ) * D ^ (2 - 1 : ℕ)) •
          (-((2 : ℝ) • (innerSL ℝ f₀).comp
            ((df₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ))))) +
       (D ^ 2)⁻¹ • ((2 : ℝ) • (innerSL ℝ df₀).comp
          ((ddf₀ * Complex.I * z₀) • ContinuousLinearMap.id ℝ ℂ))) +
     B ζ • ((-8 * Real.exp (-2 * ζ.im)) • Complex.imCLM)) v =
    8 * Real.exp (-2 * ζ.im) *
      ((starRingEnd ℂ df₀ * (ddf₀ / (D : ℂ) +
          2 * starRingEnd ℂ f₀ * df₀ ^ 2 / (D : ℂ) ^ 2) *
        (Complex.I * z₀ * v)).re / D -
       (‖df₀‖ ^ 2 / D ^ 2) * v.im) := by
    simp only [add_apply, smul_apply,
      neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply,
      Complex.imCLM_apply, A, B]
    have h1 : inner ℝ df₀ (ddf₀ * Complex.I * z₀ * v) =
        (starRingEnd ℂ df₀ * ddf₀ * (Complex.I * z₀ * v)).re := by
      rw [Complex.inner]
      congr 1
      ring
    have h2 : inner ℝ f₀ (df₀ * Complex.I * z₀ * v) =
        (starRingEnd ℂ f₀ * df₀ * (Complex.I * z₀ * v)).re := by
      rw [Complex.inner]
      congr 1
      ring
    rw [h1, h2]
    have hnorm_df : ((‖df₀‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ df₀ * df₀ := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hcombo_re : (starRingEnd ℂ df₀ * (ddf₀ / (D : ℂ) +
        2 * starRingEnd ℂ f₀ * df₀ ^ 2 / (D : ℂ) ^ 2) * (Complex.I * z₀ * v)).re =
        (starRingEnd ℂ df₀ * ddf₀ * (Complex.I * z₀ * v)).re / D +
        2 * ‖df₀‖ ^ 2 / D ^ 2 * (starRingEnd ℂ f₀ * df₀ * (Complex.I * z₀ * v)).re := by
      have hid : starRingEnd ℂ df₀ * (ddf₀ / (D : ℂ) +
          2 * starRingEnd ℂ f₀ * df₀ ^ 2 / (D : ℂ) ^ 2) * (Complex.I * z₀ * v) =
          (starRingEnd ℂ df₀ * ddf₀ * (Complex.I * z₀ * v)) / (D : ℂ) +
          ((2 * ‖df₀‖ ^ 2 / D ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ f₀ * df₀ * (Complex.I * z₀ * v)) := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hnorm_df,
          Complex.ofReal_pow]
        field_simp [Complex.ofReal_ne_zero.mpr hD_pos.ne']
      rw [hid, Complex.add_re, Complex.div_ofReal_re, Complex.re_ofReal_mul]
    rw [hcombo_re]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hB_eq : ‖deriv f (expCover ζ)‖ ^ 2 / (1 - ‖f (expCover ζ)‖ ^ 2) ^ 2 =
        ‖df₀‖ ^ 2 / D ^ 2 := rfl
    rw [hB_eq]
    field_simp [hD_ne]
    simp only [Nat.reduceSub, pow_one]
    ring
  rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  set W := ddf₀ / (D : ℂ) + 2 * starRingEnd ℂ f₀ * df₀ ^ 2 / (D : ℂ) ^ 2
  have hterm1 : |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re / D| ≤
      (‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) * ‖v‖ := by
    rw [abs_div, abs_of_pos hD_pos]
    have hre : |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re| ≤
        ‖df₀‖ * ‖W‖ * Real.exp (-ζ.im) * ‖v‖ := by
      calc |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re|
        _ ≤ ‖starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)‖ := Complex.abs_re_le_norm _
        _ = ‖df₀‖ * ‖W‖ * Real.exp (-ζ.im) * ‖v‖ := by
            simp [Complex.norm_I, hz_norm]; ring
    rw [div_le_iff₀ hD_pos]
    calc |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re|
      _ ≤ ‖df₀‖ * ‖W‖ * Real.exp (-ζ.im) * ‖v‖ := hre
      _ = ((‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) * ‖v‖) * D := by
          field_simp [hD_pos.ne']
  have hterm2 : |(‖df₀‖ ^ 2 / D ^ 2) * v.im| ≤ (‖df₀‖ / D) ^ 2 * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have him : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
    have hsq : ‖df₀‖ ^ 2 / D ^ 2 = (‖df₀‖ / D) ^ 2 := (div_pow ‖df₀‖ D 2).symm
    rw [hsq]
    exact mul_le_mul_of_nonneg_left him (sq_nonneg _)
  have htri : |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re / D -
      (‖df₀‖ ^ 2 / D ^ 2) * v.im| ≤
      ((‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) + (‖df₀‖ / D) ^ 2) * ‖v‖ := by
    calc |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re / D -
          (‖df₀‖ ^ 2 / D ^ 2) * v.im|
      _ ≤ |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re / D| +
          |(‖df₀‖ ^ 2 / D ^ 2) * v.im| := abs_sub _ _
      _ ≤ (‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) * ‖v‖ + (‖df₀‖ / D) ^ 2 * ‖v‖ :=
          add_le_add hterm1 hterm2
      _ = ((‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) + (‖df₀‖ / D) ^ 2) * ‖v‖ := by ring
  set E := 1 - Real.exp (-2 * ζ.im)
  have hW_le : ‖W‖ ≤ 4 / E ^ 2 := (le_div_iff₀' (sq_pos_of_pos hden_z_pos)).mpr hSP2
  have hexp_le_one : Real.exp (-ζ.im) ≤ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hζ)).le
  have hcombo_bound : (‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) + (‖df₀‖ / D) ^ 2 ≤ 5 / E ^ 3 := by
    have h1 : (‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) ≤ (1 / E) * (4 / E ^ 2) * 1 := by
      gcongr
    have h2 : (‖df₀‖ / D) ^ 2 ≤ (1 / E) ^ 2 := by
      gcongr
    have h3 : (1 / E) ^ 2 ≤ 1 / E ^ 3 := by
      have hE_le_one : E ≤ 1 := by
        have hpos : 0 < Real.exp (-2 * ζ.im) := Real.exp_pos _
        linarith
      rw [one_div_pow, div_le_div_iff₀ (sq_pos_of_pos hden_z_pos) (pow_pos hden_z_pos 3)]
      nlinarith [sq_pos_of_pos hden_z_pos]
    calc (‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) + (‖df₀‖ / D) ^ 2
      _ ≤ (1 / E) * (4 / E ^ 2) * 1 + (1 / E) ^ 2 := add_le_add h1 h2
      _ ≤ (1 / E) * (4 / E ^ 2) * 1 + 1 / E ^ 3 := add_le_add_right h3 _
      _ = 5 / E ^ 3 := by
        have hE : E ≠ 0 := hden_z_pos.ne'
        field_simp
        ring
  calc 8 * Real.exp (-2 * ζ.im) *
        |(starRingEnd ℂ df₀ * W * (Complex.I * z₀ * v)).re / D -
          (‖df₀‖ ^ 2 / D ^ 2) * v.im|
    _ ≤ 8 * Real.exp (-2 * ζ.im) *
          (((‖df₀‖ / D) * ‖W‖ * Real.exp (-ζ.im) + (‖df₀‖ / D) ^ 2) * ‖v‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ 8 * Real.exp (-2 * ζ.im) * ((5 / E ^ 3) * ‖v‖) := by
        gcongr
    _ = (40 * Real.exp (-2 * ζ.im) / (1 - Real.exp (-2 * ζ.im)) ^ 3) * ‖v‖ := by
        ring

/-- Membership of `liftedSelfMapPotential f` in $\mathcal{B}_{B_1, C_1}$ with universal constants
$B_1 = 15$ and $C_1 = 15$. -/
theorem liftedSelfMapPotential_inBEClass :
    ∃ B₁ C₁ : ℝ, 0 < B₁ ∧ 0 < C₁ ∧ C₁ ≤ B₁ ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
        Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) →
          InBEClass (fun _ ↦ B₁) (fun _ ↦ C₁) (liftedSelfMapPotential f) := by
  refine ⟨15, 15, by norm_num, by norm_num, le_rfl, fun f hf_diff hf_maps ↦ ?_⟩
  have hC3 : ContDiffOn ℝ 3 (liftedSelfMapPotential f) (UpperHalfSpaceRd 1) :=
    liftedSelfMapPotential_contDiffOn hf_diff hf_maps
  have hC1 : ContDiffOn ℝ 1 (liftedSelfMapPotential f) (UpperHalfSpaceRd 1) :=
    hC3.of_le (by norm_num)
  have hB : InBClass (fun _ ↦ (15 : ℝ)) (liftedSelfMapPotential f) := by
    rw [inBClass_iff]
    refine ⟨hC1, fun x y hy ↦ ?_⟩
    rw [gradNormHalfSpace_liftedSelfMapPotential hf_diff hf_maps hy.1]
    set z := expHalfSpaceToDisk (x, y)
    have hz : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_expHalfSpaceToDisk (mem_upperHalfSpaceRd.mpr hy.1)
    have hfz_lt : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
    have hden_fz_pos : 0 < 1 - ‖f z‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz_lt
    have hz_norm : ‖z‖ = Real.exp (-y) := norm_expHalfSpaceToDisk (x, y)
    have hSP : ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - Real.exp (-2 * y)) := by
      have hle := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hf_maps hz
      have hsq : 1 - ‖z‖ ^ 2 = 1 - Real.exp (-2 * y) := by
        rw [hz_norm, ← Real.exp_nat_mul]; ring_nf
      rwa [hsq] at hle
    have hmul_eq : y * (2 * Real.exp (-y) * ‖f z‖ * ‖deriv f z‖ / (1 - ‖f z‖ ^ 2)) =
        y * (2 * Real.exp (-y)) * (‖f z‖ * (‖deriv f z‖ / (1 - ‖f z‖ ^ 2))) := by
      ring
    rw [hmul_eq]
    have hy0 : 0 < y := hy.1
    have hfz_sp : ‖f z‖ * (‖deriv f z‖ / (1 - ‖f z‖ ^ 2)) ≤ 1 * (1 / (1 - Real.exp (-2 * y))) :=
      mul_le_mul hfz_lt.le hSP (by positivity) zero_le_one
    have h1 : y * (2 * Real.exp (-y)) * (‖f z‖ * (‖deriv f z‖ / (1 - ‖f z‖ ^ 2))) ≤
        y * (2 * Real.exp (-y)) * (1 * (1 / (1 - Real.exp (-2 * y)))) :=
      mul_le_mul_of_nonneg_left hfz_sp (by positivity)
    have h2 : y * (2 * Real.exp (-y)) * (1 * (1 / (1 - Real.exp (-2 * y)))) =
        y * (2 * Real.exp (-y) / (1 - Real.exp (-2 * y))) := by
      ring
    have h3 := mul_le_mul_of_nonneg_left (two_mul_exp_neg_div_one_sub_sq_le_one hy.1) hy.1.le
    rw [mul_one_div_cancel hy.1.ne'] at h3
    exact h1.trans (h2 ▸ h3.trans (by norm_num))
  rw [inBEClass_iff]
  refine ⟨hC3, hB, fun x y hy ↦ ?_⟩
  rw [gradLaplacianNormHalfSpace_def, liftHalfSpace_liftedSelfMapPotential]
  have hlap_eq : Δ (pulledBackPotential f ∘ euclideanTwoToComplexLIE) =
      (Δ (pulledBackPotential f)) ∘ euclideanTwoToComplexLIE :=
    TauCeti.laplacian_comp_linearIsometryEquiv_right euclideanTwoToComplexLIE
      (pulledBackPotential f)
  rw [hlap_eq]
  have him : 0 < ((x 0 : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy.1]
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff_lap : DifferentiableAt ℝ (Δ (pulledBackPotential f))
      (euclideanTwoToComplexLIE (halfSpaceEquiv 1 (x, y))) := by
    rw [euclideanTwoToComplexLIE_halfSpaceEquiv]
    set ζ : ℂ := (x 0 : ℂ) + (y : ℂ) * Complex.I
    have h_ev : Δ (pulledBackPotential f) =ᶠ[𝓝 ζ]
        fun w ↦ 4 * Real.exp (-2 * w.im) * ‖deriv f (expCover w)‖ ^ 2 /
          (1 - ‖f (expCover w)‖ ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds him] with w hw
      exact laplacian_pulledBackPotential hf_diff hf_maps hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h_ev
    have hz : expCover ζ ∈ ball (0 : ℂ) 1 := expCover_mem_ball him
    have hfz : ‖f (expCover ζ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
    have hden_ne : (1 - ‖f (expCover ζ)‖ ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz).ne'
    have hexp_at : DifferentiableAt ℝ expCover ζ :=
      (hasDerivAt_expCover ζ).differentiableAt.restrictScalars ℝ
    have hf_at : DifferentiableAt ℝ (fun w ↦ f (expCover w)) ζ :=
      ((hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ).comp ζ hexp_at
    have hdf_at : DifferentiableAt ℝ (fun w ↦ deriv f (expCover w)) ζ :=
      (((hf_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).restrictScalars ℝ).comp ζ hexp_at
    have hA_at : DifferentiableAt ℝ (fun w : ℂ ↦ 4 * Real.exp (-2 * w.im)) ζ :=
      (Complex.imCLM.differentiableAt.const_mul (-2 : ℝ)).exp.const_mul 4
    have hnum_at : DifferentiableAt ℝ
        (fun w ↦ 4 * Real.exp (-2 * w.im) * ‖deriv f (expCover w)‖ ^ 2) ζ :=
      hA_at.mul (hdf_at.norm_sq (𝕜 := ℝ))
    have hden_at : DifferentiableAt ℝ (fun w ↦ (1 - ‖f (expCover w)‖ ^ 2) ^ 2) ζ :=
      ((differentiableAt_const (1 : ℝ)).sub (hf_at.norm_sq (𝕜 := ℝ))).pow 2
    exact hnum_at.mul (hden_at.inv hden_ne)
  have hcomp : fderiv ℝ ((Δ (pulledBackPotential f)) ∘ euclideanTwoToComplexLIE)
      (halfSpaceEquiv 1 (x, y)) =
      (fderiv ℝ (Δ (pulledBackPotential f))
        (euclideanTwoToComplexLIE (halfSpaceEquiv 1 (x, y)))).comp
        (euclideanTwoToComplexLIE : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    (hdiff_lap.hasFDerivAt.comp (halfSpaceEquiv 1 (x, y))
      euclideanTwoToComplexLIE.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    euclideanTwoToComplexLIE_halfSpaceEquiv]
  have hbound := norm_grad_laplacian_pulledBackPotential_le hf_diff hf_maps him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hbound
  have hexp_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy.1)
  have hsq : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hden_pos : 0 < 1 - Real.exp (-2 * y) := by
    have hsq_lt : Real.exp (-y) ^ 2 < 1 := by nlinarith [Real.exp_pos (-y)]
    linarith
  have hratio : y * (2 * Real.exp (-y) / (1 - Real.exp (-2 * y))) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (two_mul_exp_neg_div_one_sub_sq_le_one hy.1) hy.1.le
    rwa [mul_one_div_cancel hy.1.ne'] at h
  have hpow3 : (y * (2 * Real.exp (-y) / (1 - Real.exp (-2 * y)))) ^ 3 ≤ 1 :=
    pow_le_one₀ (mul_nonneg hy.1.le (div_nonneg (by positivity) hden_pos.le)) hratio
  have hexp_y : Real.exp y ≤ 3 :=
    (Real.exp_le_exp.mpr hy.2).trans Real.exp_one_lt_three.le
  have hid : y ^ 3 * (40 * Real.exp (-2 * y) / (1 - Real.exp (-2 * y)) ^ 3) =
      5 * (y * (2 * Real.exp (-y) / (1 - Real.exp (-2 * y)))) ^ 3 * Real.exp y := by
    have h2 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hsq]
    have hden_ne : 1 - Real.exp (-y) ^ 2 ≠ 0 := (hsq ▸ hden_pos).ne'
    field_simp [hden_ne]
    calc y ^ 3 * 40
      _ = y ^ 3 * (Real.exp (-y) * Real.exp y) * 5 * 2 ^ 3 := by rw [h2]; ring
      _ = y ^ 3 * Real.exp (-y) * 5 * 2 ^ 3 * Real.exp y := by ring
  calc y ^ 3 * ‖fderiv ℝ (Δ (pulledBackPotential f)) ((x 0 : ℂ) + (y : ℂ) * Complex.I)‖
    _ ≤ y ^ 3 * (40 * Real.exp (-2 * y) / (1 - Real.exp (-2 * y)) ^ 3) :=
        mul_le_mul_of_nonneg_left hbound (by positivity [hy.1])
    _ = 5 * (y * (2 * Real.exp (-y) / (1 - Real.exp (-2 * y)))) ^ 3 * Real.exp y := hid
    _ ≤ 5 * 1 * 3 := by
        have h1 : 5 * (y * (2 * Real.exp (-y) / (1 - Real.exp (-2 * y)))) ^ 3 ≤ 5 * 1 :=
          mul_le_mul_of_nonneg_left hpow3 (by norm_num)
        exact mul_le_mul h1 hexp_y (Real.exp_pos y).le (by norm_num)
    _ = 15 := by norm_num

section IntegralEstimates

open scoped Interval

private noncomputable def selfMapIntegrand (f : ℂ → ℂ) (ξ : ℂ) (t : ℝ) : ℝ :=
  4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2

private lemma selfMapIntegrand_bounds {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ selfMapIntegrand f ξ t ∧
      selfMapIntegrand f ξ t ≤ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by
  have htz_norm : ‖(t : ℂ) * ξ‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hξ, mul_one]
  have htz_mem : (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, htz_norm]
    exact ht.2
  have hfz_lt : ‖f ((t : ℂ) * ξ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps htz_mem)
  have hden_fz : 0 < 1 - ‖f ((t : ℂ) * ξ)‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz_lt
  have hSP := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hf_maps htz_mem
  rw [htz_norm] at hSP
  have hSP_sq : (‖deriv f ((t : ℂ) * ξ)‖ / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2)) ^ 2 ≤
      (1 / (1 - t ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hSP 2
  have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht.1).mpr ht.2.le)
  refine ⟨by unfold selfMapIntegrand; positivity, ?_⟩
  have h1 : selfMapIntegrand f ξ t =
      4 * Real.log (1 / t) * (‖deriv f ((t : ℂ) * ξ)‖ / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2)) ^ 2 := by
    unfold selfMapIntegrand; rw [div_pow]; ring
  have h2 : 4 * Real.log (1 / t) * (1 / (1 - t ^ 2)) ^ 2 =
      4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by
    rw [div_pow]; ring
  exact h1 ▸ (mul_le_mul_of_nonneg_left hSP_sq (by positivity)).trans_eq h2

private lemma continuousOn_selfMapIntegrand_Ioc {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {b : ℝ} (hb : b < 1) :
    ContinuousOn (selfMapIntegrand f ξ) (Ioc 0 b) := by
  intro t ht
  have ht_pos : 0 < t := ht.1
  have ht_lt : t < 1 := ht.2.trans_lt hb
  have htz_norm : ‖(t : ℂ) * ξ‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hξ, mul_one]
  have htz_mem : (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, htz_norm]
    exact ht_lt
  have hfz_lt : ‖f ((t : ℂ) * ξ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps htz_mem)
  have hden_fz : (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz_lt).ne'
  have hline : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * ξ) t :=
    (Complex.continuous_ofReal.mul continuous_const).continuousAt
  have hf_cont : ContinuousAt (fun s : ℝ ↦ f ((s : ℂ) * ξ)) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * ξ) (g := f)
      (hf_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds htz_mem)) hline
  have hdf_cont : ContinuousAt (fun s : ℝ ↦ deriv f ((s : ℂ) * ξ)) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * ξ) (g := deriv f)
      ((hf_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt
        (isOpen_ball.mem_nhds htz_mem)) hline
  have hlog_cont : ContinuousAt (fun s : ℝ ↦ 4 * Real.log (1 / s)) t :=
    continuousAt_const.mul ((Real.continuousAt_log (one_div_ne_zero ht_pos.ne')).comp
      (continuousAt_const.div continuousAt_id ht_pos.ne'))
  exact ((hlog_cont.mul (hdf_cont.norm.pow 2)).div
    ((continuousAt_const.sub (hf_cont.norm.pow 2)).pow 2) hden_fz).continuousWithinAt

private lemma continuousOn_selfMapIntegrand {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (selfMapIntegrand f ξ) (Icc a b) :=
  (continuousOn_selfMapIntegrand_Ioc hf_diff hf_maps hξ hb).mono fun _ ht ↦
    ⟨ha.trans_le ht.1, ht.2⟩

private lemma integral_zero_exp_neg_one_log_div_one_sub_sq :
    IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2) volume
      0 (Real.exp (-1)) ∧
    0 ≤ ∫ t in (0 : ℝ)..(Real.exp (-1)), 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
  have hbound : ∀ t ∈ Ioc (0 : ℝ) (Real.exp (-1)),
      ‖4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2‖ ≤ 8 * (-Real.log t) := by
    intro t ht
    have ht_lt : t < 1 / 2 := ht.2.trans_lt he_lt
    have hlog_neg : Real.log t < 0 := Real.log_neg ht.1 (by linarith)
    have hlog_eq : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    have hden_ge : (3 / 4 : ℝ) ^ 2 ≤ (1 - t ^ 2) ^ 2 := by
      have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1]
      have h1 : 3 / 4 ≤ 1 - t ^ 2 := by linarith
      nlinarith
    have hden_pos : 0 < (1 - t ^ 2) ^ 2 := by positivity
    rw [hlog_eq, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_mul,
      abs_of_pos (by norm_num), abs_of_pos (neg_pos.mpr hlog_neg), div_le_iff₀ hden_pos]
    calc 4 * -Real.log t
      _ = 8 * -Real.log t * (1 / 2) := by ring
      _ ≤ 8 * -Real.log t * (3 / 4) ^ 2 := by
          gcongr
          · linarith [neg_pos.mpr hlog_neg]
          · norm_num
      _ ≤ 8 * -Real.log t * (1 - t ^ 2) ^ 2 := by
          gcongr; linarith [neg_pos.mpr hlog_neg]
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ 8 * (-Real.log t)) volume 0 (Real.exp (-1)) :=
    (intervalIntegral.intervalIntegrable_log'.neg).const_mul 8
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2)
      (volume.restrict (Ι 0 (Real.exp (-1)))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [uIoc_of_le he_pos.le]
    intro t ht
    have ht_lt : t < 1 / 2 := ht.2.trans_lt he_lt
    have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1]
    have h1 : ContinuousAt (fun s : ℝ ↦ 4 * Real.log (1 / s)) t :=
      continuousAt_const.mul ((Real.continuousAt_log (one_div_ne_zero ht.1.ne')).comp
        (continuousAt_const.div continuousAt_id ht.1.ne'))
    have h2 : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) t :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).pow 2
    have hden_ne : (1 - t ^ 2) ^ 2 ≠ 0 := by nlinarith
    exact (h1.div h2 hden_ne).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2)
      volume 0 (Real.exp (-1)) := by
    refine hint_log.mono_fun' hmeas ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le he_pos.le] at ht
    exact hbound t ht
  refine ⟨hint, intervalIntegral.integral_nonneg he_pos.le fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have ht_lt : t < 1 := ht.2.trans_lt (he_lt.trans (by norm_num))
    have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div ht_pos).mpr ht_lt.le)
    positivity

private lemma intervalIntegrable_selfMapIntegrand {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntervalIntegrable (selfMapIntegrand f ξ) volume 0 b := by
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hint_zero : ∀ c : ℝ, 0 ≤ c → c ≤ Real.exp (-1) →
      IntervalIntegrable (selfMapIntegrand f ξ) volume 0 c := by
    intro c hc0 hce
    have hmeas : AEStronglyMeasurable (selfMapIntegrand f ξ) (volume.restrict (Ι 0 c)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      rw [uIoc_of_le hc0]
      exact continuousOn_selfMapIntegrand_Ioc hf_diff hf_maps hξ (hce.trans_lt he_lt)
    have hsub_int : IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2)
        volume 0 c :=
      integral_zero_exp_neg_one_log_div_one_sub_sq.1.mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le he_pos.le ▸ ⟨hc0, hce⟩))
    refine hsub_int.mono_fun' hmeas ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le hc0] at ht
    have hsp := selfMapIntegrand_bounds hf_diff hf_maps hξ
      ⟨ht.1, ht.2.trans_lt (hce.trans_lt he_lt)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hsp.1]
    exact hsp.2
  by_cases hb_le : b ≤ Real.exp (-1)
  · exact hint_zero b hb0 hb_le
  · push Not at hb_le
    exact (hint_zero (Real.exp (-1)) he_pos.le le_rfl).trans
      ((continuousOn_selfMapIntegrand hf_diff hf_maps hξ he_pos hb1).intervalIntegrable_of_Icc
        hb_le.le)

private lemma intervalIntegrable_one_div_one_sub {a b : ℝ} (hab : a ≤ b) (hb1 : b < 1) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (1 - t)) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab fun t ht ↦ ?_
  have ht_lt : t < 1 := ht.2.trans_lt hb1
  have h1 : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) t := continuousAt_const
  have h2 : ContinuousAt (fun s : ℝ ↦ 1 - s) t := continuousAt_const.sub continuousAt_id
  exact (h1.div h2 (sub_ne_zero.mpr ht_lt.ne')).continuousWithinAt

/-- Integral approximation relating $\int_y^1 h \Delta u(x, h) \, dh$ and
$A^2(f)(e^{ix_0}, e^{-y})$ up to a universal constant $C_2 > 0$. -/
theorem abs_integral_laplacian_sub_squareFuncSelfMap_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) →
        Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) →
        ∀ (x : EuclideanSpace ℝ (Fin 1)) {y : ℝ}, y ∈ Set.Ioc (0 : ℝ) 1 →
          |(∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h) -
            squareFuncSelfMap f (Complex.exp (Complex.I * (x 0 : ℂ))) (Real.exp (-y))| ≤ C₂ := by
  let C₀ := ∫ t in (0 : ℝ)..(Real.exp (-1)), 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2
  refine ⟨C₀ + 4 * Real.exp 1, by positivity [integral_zero_exp_neg_one_log_div_one_sub_sq.2],
    fun f hf_diff hf_maps x y hy ↦ ?_⟩
  set ξ : ℂ := Complex.exp (Complex.I * (x 0 : ℂ))
  have hξ_norm : ‖ξ‖ = 1 := by
    have hmul : Complex.I * (x 0 : ℂ) = (x 0 : ℂ) * Complex.I := mul_comm _ _
    rw [← Complex.norm_exp_ofReal_mul_I (x 0), ← hmul]
  let g : ℝ → ℝ := selfMapIntegrand f ξ
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hey_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy.1)
  have he_le_ey : Real.exp (-1) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (neg_le_neg hy.2)
  have hg_cont : ContinuousOn g (Icc (Real.exp (-1)) (Real.exp (-y))) :=
    continuousOn_selfMapIntegrand hf_diff hf_maps hξ_norm he_pos hey_lt
  have hint_g_sub : IntervalIntegrable g volume (Real.exp (-1)) (Real.exp (-y)) :=
    hg_cont.intervalIntegrable_of_Icc he_le_ey
  have hint_g_zero : IntervalIntegrable g volume 0 (Real.exp (-1)) :=
    intervalIntegrable_selfMapIntegrand hf_diff hf_maps hξ_norm he_pos.le he_lt
  have hint_tg_sub : IntervalIntegrable (fun t : ℝ ↦ t * g t)
      volume (Real.exp (-1)) (Real.exp (-y)) :=
    (continuous_id.continuousOn.mul hg_cont).intervalIntegrable_of_Icc he_le_ey
  have hcov : ∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h =
      ∫ t in (Real.exp (-1))..(Real.exp (-y)), t * g t := by
    have hcongr_lhs : ∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h =
        ∫ h in y..1, ((fun t : ℝ ↦ t * g t) (Real.exp (-h))) * Real.exp (-h) := by
      refine intervalIntegral.integral_congr fun h hh ↦ ?_
      rw [uIcc_of_le hy.2] at hh
      have hh_pos : 0 < h := hy.1.trans_le hh.1
      rw [laplacianHalfSpace_liftedSelfMapPotential hf_diff hf_maps x hh_pos]
      have hexp_disk : expHalfSpaceToDisk (x, h) = ((Real.exp (-h) : ℝ) : ℂ) * ξ := by
        rw [expHalfSpaceToDisk_apply, sub_eq_add_neg, Complex.exp_add,
          ← Complex.ofReal_neg, Complex.ofReal_exp, mul_comm]
      have hlog_exp : Real.log (1 / Real.exp (-h)) = h := by
        rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have hexp_mul : Real.exp (-h) * Real.exp (-h) = Real.exp (-2 * h) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_disk]
      simp only [g, selfMapIntegrand, hlog_exp]
      calc h * (4 * Real.exp (-2 * h) * ‖deriv f (↑(Real.exp (-h)) * ξ)‖ ^ 2 /
            (1 - ‖f (↑(Real.exp (-h)) * ξ)‖ ^ 2) ^ 2)
        _ = (Real.exp (-h) * (4 * h * ‖deriv f (↑(Real.exp (-h)) * ξ)‖ ^ 2 /
              (1 - ‖f (↑(Real.exp (-h)) * ξ)‖ ^ 2) ^ 2)) * Real.exp (-h) := by
            rw [← hexp_mul]; ring
    rw [hcongr_lhs]
    have hderiv_phi : ∀ h ∈ uIcc y 1, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-h)) h :=
      fun h _ ↦ by simpa using (hasDerivAt_neg h).exp
    have hcont_phi' : ContinuousOn (fun s : ℝ ↦ -Real.exp (-s)) (uIcc y 1) :=
      (Real.continuous_exp.comp continuous_neg).neg.continuousOn
    have hcont_tg : ContinuousOn (fun t : ℝ ↦ t * g t)
        ((fun s : ℝ ↦ Real.exp (-s)) '' uIcc y 1) := by
      refine (continuous_id.continuousOn.mul hg_cont).mono ?_
      rintro t ⟨h, hh, rfl⟩
      rw [uIcc_of_le hy.2] at hh
      exact ⟨Real.exp_le_exp.mpr (neg_le_neg hh.2), Real.exp_le_exp.mpr (neg_le_neg hh.1)⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv_phi hcont_phi' hcont_tg
    simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at hcomp
    have hsymm := intervalIntegral.integral_symm (μ := volume) (Real.exp (-y)) (Real.exp (-1))
      (f := fun t : ℝ ↦ t * g t)
    linarith
  have hsplit : squareFuncSelfMap f ξ (Real.exp (-y)) =
      (∫ t in (0 : ℝ)..(Real.exp (-1)), g t) +
        (∫ t in (Real.exp (-1))..(Real.exp (-y)), g t) := by
    rw [squareFuncSelfMap_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_g_zero hint_g_sub).symm
  have hsub_int : (∫ t in (Real.exp (-1))..(Real.exp (-y)), t * g t) -
      ((∫ t in (0 : ℝ)..(Real.exp (-1)), g t) +
        (∫ t in (Real.exp (-1))..(Real.exp (-y)), g t)) =
      -(∫ t in (0 : ℝ)..(Real.exp (-1)), g t) -
        (∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t) := by
    have hsub := intervalIntegral.integral_sub hint_g_sub hint_tg_sub
    have hcongr : ∫ t in (Real.exp (-1))..(Real.exp (-y)), (g t - t * g t) =
        ∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr] at hsub
    linarith
  have hpiece1 : |∫ t in (0 : ℝ)..(Real.exp (-1)), g t| ≤ C₀ := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(Real.exp (-1)), g t := by
      refine intervalIntegral.integral_nonneg he_pos.le fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [g, selfMapIntegrand]
      · exact (selfMapIntegrand_bounds hf_diff hf_maps hξ_norm ⟨ht_pos, ht.2.trans_lt he_lt⟩).1
    rw [abs_of_nonneg hnn]
    refine intervalIntegral.integral_mono_on_of_le_Ioo he_pos.le
      hint_g_zero integral_zero_exp_neg_one_log_div_one_sub_sq.1 fun t ht ↦ ?_
    exact (selfMapIntegrand_bounds hf_diff hf_maps hξ_norm ⟨ht.1, ht.2.trans he_lt⟩).2
  have hpiece2 : |∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t| ≤ 4 * Real.exp 1 := by
    have hpt : ∀ t ∈ Icc (Real.exp (-1)) (Real.exp (-y)), |(1 - t) * g t| ≤ 4 * Real.exp 1 := by
      intro t ht
      have ht_pos : 0 < t := he_pos.trans_le ht.1
      have ht_lt : t < 1 := ht.2.trans_lt hey_lt
      have hsp := selfMapIntegrand_bounds hf_diff hf_maps hξ_norm ⟨ht_pos, ht_lt⟩
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
      rw [abs_of_nonneg (mul_nonneg h1t_pos.le hsp.1)]
      have hlog_le : Real.log (1 / t) ≤ 1 / t - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)
      have h1t_eq : 1 / t - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
      have hden_eq : (1 - t ^ 2) ^ 2 = (1 - t) ^ 2 * (1 + t) ^ 2 := by ring
      have hbound1 : (1 - t) * (4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2) ≤ 4 / t := by
        rw [hden_eq]
        have hstep1 : (1 - t) * (4 * Real.log (1 / t) / ((1 - t) ^ 2 * (1 + t) ^ 2)) ≤
            (1 - t) * (4 * ((1 - t) / t) / ((1 - t) ^ 2 * (1 + t) ^ 2)) := by
          gcongr; rw [← h1t_eq]; exact hlog_le
        have hsimp : (1 - t) * (4 * ((1 - t) / t) / ((1 - t) ^ 2 * (1 + t) ^ 2)) =
            4 / (t * (1 + t) ^ 2) := by field_simp [ht_pos.ne', h1t_pos.ne']
        have hstep2 : 4 / (t * (1 + t) ^ 2) ≤ 4 / t := by
          have h1p : 1 ≤ (1 + t) ^ 2 := by nlinarith
          exact div_le_div_of_nonneg_left (by norm_num) ht_pos
            (le_mul_of_one_le_right ht_pos.le h1p)
        exact hstep1.trans (hsimp ▸ hstep2)
      have hinv_t : 4 / t ≤ 4 * Real.exp 1 := by
        have hle : (Real.exp 1)⁻¹ ≤ t := by rw [← Real.exp_neg]; exact ht.1
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ (Real.exp_pos 1) hle) (by norm_num)
      calc (1 - t) * g t
        _ ≤ (1 - t) * (4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsp.2 h1t_pos.le
        _ ≤ 4 / t := hbound1
        _ ≤ 4 * Real.exp 1 := hinv_t
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * g t)
        volume (Real.exp (-1)) (Real.exp (-y)) :=
      ((continuousOn_const.sub continuousOn_id).mul hg_cont).intervalIntegrable_of_Icc he_le_ey
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) he_le_ey
      (f := fun t : ℝ ↦ (1 - t) * g t)
    have hconst : ∫ t in (Real.exp (-1))..(Real.exp (-y)), |(1 - t) * g t| ≤
        ∫ _ in (Real.exp (-1))..(Real.exp (-y)), (4 * Real.exp 1 : ℝ) :=
      intervalIntegral.integral_mono_on he_le_ey hint2.abs intervalIntegrable_const hpt
    have heval : ∫ _ in (Real.exp (-1))..(Real.exp (-y)), (4 * Real.exp 1 : ℝ) =
        (Real.exp (-y) - Real.exp (-1)) * (4 * Real.exp 1) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlen : (Real.exp (-y) - Real.exp (-1)) * (4 * Real.exp 1) ≤ 4 * Real.exp 1 := by
      have h1 : Real.exp (-y) - Real.exp (-1) ≤ 1 := by linarith [hey_lt, he_pos]
      nlinarith [Real.exp_pos 1]
    exact hle.trans (hconst.trans (heval ▸ hlen))
  have hgoal_eq : (∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h) -
      squareFuncSelfMap f ξ (Real.exp (-y)) =
      -(∫ t in (0 : ℝ)..(Real.exp (-1)), g t) -
        (∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t) :=
    (congrArg₂ (· - ·) hcov hsplit).trans hsub_int
  change |(∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h) -
      squareFuncSelfMap f ξ (Real.exp (-y))| ≤ C₀ + 4 * Real.exp 1
  rw [hgoal_eq]
  calc |-(∫ t in (0 : ℝ)..(Real.exp (-1)), g t) -
          (∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t)|
    _ ≤ |-(∫ t in (0 : ℝ)..(Real.exp (-1)), g t)| +
          |∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t| := abs_sub _ _
    _ = |∫ t in (0 : ℝ)..(Real.exp (-1)), g t| +
          |∫ t in (Real.exp (-1))..(Real.exp (-y)), (1 - t) * g t| := by rw [abs_neg]
    _ ≤ C₀ + 4 * Real.exp 1 := add_le_add hpiece1 hpiece2

/-! ### Remark 5.1: Sharpness for Blaschke products and the identity map -/

/-- Upper bound $A^2(f)(\xi, r) \leq C_0 + \log \frac{1}{1 - r}$ for any analytic self-map
$f : \mathbb{D} \to \mathbb{D}$, $\xi \in \partial \mathbb{D}$, and $0 < r < 1$. -/
theorem squareFuncSelfMap_le_add_log :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) →
        Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) →
        ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ∀ {r : ℝ}, 0 < r → r < 1 →
          squareFuncSelfMap f ξ r ≤ C₀ + Real.log (1 / (1 - r)) := by
  let C₀ := ∫ t in (0 : ℝ)..(Real.exp (-1)), 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2
  refine ⟨C₀ + 8 * Real.exp 1, by positivity [integral_zero_exp_neg_one_log_div_one_sub_sq.2],
    fun f hf_diff hf_maps ξ hξ r hr0 hr1 ↦ ?_⟩
  let g : ℝ → ℝ := selfMapIntegrand f ξ
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  by_cases hr_le : r ≤ Real.exp (-1)
  · have hint_g_r : IntervalIntegrable g volume 0 r :=
      intervalIntegrable_selfMapIntegrand hf_diff hf_maps hξ hr0.le hr1
    have hle_C0 : squareFuncSelfMap f ξ r ≤ C₀ := by
      rw [squareFuncSelfMap_def]
      calc ∫ t in (0 : ℝ)..r, g t
        _ ≤ ∫ t in (0 : ℝ)..r, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo hr0.le hint_g_r
              (integral_zero_exp_neg_one_log_div_one_sub_sq.1.mono_set
                (uIcc_subset_uIcc_left (uIcc_of_le he_pos.le ▸ ⟨hr0.le, hr_le⟩))) fun t ht ↦ ?_
            exact (selfMapIntegrand_bounds hf_diff hf_maps hξ ⟨ht.1, ht.2.trans hr1⟩).2
        _ ≤ C₀ := by
            refine intervalIntegral.integral_mono_interval le_rfl hr0.le hr_le ?_
              integral_zero_exp_neg_one_log_div_one_sub_sq.1
            rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
            refine ae_of_all _ fun t ht ↦ ?_
            have ht_lt : t < 1 := ht.2.trans_lt he_lt
            have hlog_nn : 0 ≤ Real.log (1 / t) :=
              Real.log_nonneg ((one_le_div ht.1).mpr ht_lt.le)
            positivity
    have hlog_nn : 0 ≤ Real.log (1 / (1 - r)) :=
      Real.log_nonneg ((one_le_div (sub_pos.mpr hr1)).mpr (by linarith))
    linarith [Real.exp_pos 1]
  · push Not at hr_le
    have hint_g_zero : IntervalIntegrable g volume 0 (Real.exp (-1)) :=
      intervalIntegrable_selfMapIntegrand hf_diff hf_maps hξ he_pos.le he_lt
    have hint_g_sub : IntervalIntegrable g volume (Real.exp (-1)) r :=
      (continuousOn_selfMapIntegrand hf_diff hf_maps hξ he_pos hr1).intervalIntegrable_of_Icc
        hr_le.le
    have hsplit : squareFuncSelfMap f ξ r =
        (∫ t in (0 : ℝ)..(Real.exp (-1)), g t) + (∫ t in (Real.exp (-1))..r, g t) := by
      rw [squareFuncSelfMap_def]
      exact (intervalIntegral.integral_add_adjacent_intervals hint_g_zero hint_g_sub).symm
    have hpiece1 : ∫ t in (0 : ℝ)..(Real.exp (-1)), g t ≤ C₀ := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo he_pos.le hint_g_zero
        integral_zero_exp_neg_one_log_div_one_sub_sq.1 fun t ht ↦ ?_
      exact (selfMapIntegrand_bounds hf_diff hf_maps hξ ⟨ht.1, ht.2.trans he_lt⟩).2
    have hpiece2 : ∫ t in (Real.exp (-1))..r, g t ≤ 8 * Real.exp 1 + Real.log (1 / (1 - r)) := by
      have hpt : ∀ t ∈ Icc (Real.exp (-1)) r, g t ≤ 8 * Real.exp 1 + 1 / (1 - t) := by
        intro t ht
        have ht_pos : 0 < t := he_pos.trans_le ht.1
        have ht_lt : t < 1 := ht.2.trans_lt hr1
        have hsp := selfMapIntegrand_bounds hf_diff hf_maps hξ ⟨ht_pos, ht_lt⟩
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
        have hlog_le : Real.log (1 / t) ≤ 1 / t - 1 :=
          Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)
        have h1t_eq : 1 / t - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
        have hden_eq : (1 - t ^ 2) ^ 2 = (1 - t) ^ 2 * (1 + t) ^ 2 := by ring
        have h1 : 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 ≤ 4 / (t * (1 + t) ^ 2 * (1 - t)) := by
          rw [hden_eq]
          have hs1 : 4 * Real.log (1 / t) / ((1 - t) ^ 2 * (1 + t) ^ 2) ≤
              4 * ((1 - t) / t) / ((1 - t) ^ 2 * (1 + t) ^ 2) := by
            gcongr; rw [← h1t_eq]; exact hlog_le
          have hs2 : 4 * ((1 - t) / t) / ((1 - t) ^ 2 * (1 + t) ^ 2) =
              4 / (t * (1 + t) ^ 2 * (1 - t)) := by field_simp [ht_pos.ne', h1t_pos.ne']
          exact hs1.trans_eq hs2
        have hdiff_id : 4 / (t * (1 + t) ^ 2 * (1 - t)) - 1 / (1 - t) =
            (4 + 3 * t + t ^ 2) / (t * (1 + t) ^ 2) := by
          have h1p_ne : 1 + t ≠ 0 := by linarith
          field_simp [ht_pos.ne', h1t_pos.ne', h1p_ne]; ring
        have hdiff_le : (4 + 3 * t + t ^ 2) / (t * (1 + t) ^ 2) ≤ 8 * Real.exp 1 := by
          have hnum : 4 + 3 * t + t ^ 2 ≤ 8 := by nlinarith
          have hden : Real.exp (-1) ≤ t * (1 + t) ^ 2 := by
            have h1p : 1 ≤ (1 + t) ^ 2 := by nlinarith
            calc Real.exp (-1) ≤ t := ht.1
              _ = t * 1 := (mul_one t).symm
              _ ≤ t * (1 + t) ^ 2 := mul_le_mul_of_nonneg_left h1p ht_pos.le
          have hdiv1 : (4 + 3 * t + t ^ 2) / (t * (1 + t) ^ 2) ≤ 8 / Real.exp (-1) :=
            div_le_div₀ (by positivity) hnum he_pos hden
          have hdiv2 : 8 / Real.exp (-1) = 8 * Real.exp 1 := by
            rw [Real.exp_neg, div_inv_eq_mul]
          exact hdiv1.trans_eq hdiv2
        linarith [hsp.2]
      have hint_inv := intervalIntegrable_one_div_one_sub hr_le.le hr1
      have hmono := intervalIntegral.integral_mono_on hr_le.le hint_g_sub
        (intervalIntegrable_const.add hint_inv) hpt
      have hadd := intervalIntegral.integral_add
        (intervalIntegrable_const (c := 8 * Real.exp 1) (a := Real.exp (-1)) (b := r)) hint_inv
      have hconst : ∫ _ in (Real.exp (-1))..r, (8 * Real.exp 1 : ℝ) =
          (r - Real.exp (-1)) * (8 * Real.exp 1) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hconst_le : (r - Real.exp (-1)) * (8 * Real.exp 1) ≤ 8 * Real.exp 1 := by
        have h1 : r - Real.exp (-1) ≤ 1 := by linarith
        nlinarith [Real.exp_pos 1]
      have hlog_int : ∫ t in (Real.exp (-1))..r, 1 / (1 - t) ≤ Real.log (1 / (1 - r)) := by
        have hcov := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 / u) 1
          (a := Real.exp (-1)) (b := r)
        simp only [one_div] at hcov ⊢
        rw [hcov]
        have hpos_sub : 0 < 1 - r := sub_pos.mpr hr1
        rw [integral_inv_of_pos hpos_sub (by linarith)]
        refine Real.log_le_log (div_pos (by linarith) hpos_sub) ?_
        rw [← one_div, div_le_div_iff₀ hpos_sub hpos_sub]
        nlinarith
      linarith
    linarith

/-- Strict lower bound for the identity map:
$\log \frac{1}{1 - r} < A^2(\mathrm{id})(\xi, r)$ for $\|\xi\| = 1$ and $0 < r < 1$, witnessing that
Remark 5.1's unshifted bound requires an additive constant $C_0$. -/
theorem squareFuncSelfMap_id_gt_log {ξ : ℂ} (hξ : ‖ξ‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (1 / (1 - r)) < squareFuncSelfMap id ξ r := by
  have hint_rhs := intervalIntegrable_one_div_one_sub hr0.le hr1
  have hcongr_id : squareFuncSelfMap id ξ r =
      ∫ t in (0 : ℝ)..r, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by
    rw [squareFuncSelfMap_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr0.le] at ht
    have hnorm : ‖((t : ℂ) * ξ)‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hξ, mul_one]
    have hderiv : deriv id ((t : ℂ) * ξ) = 1 := by simp
    change 4 * Real.log (1 / t) * ‖deriv id ((t : ℂ) * ξ)‖ ^ 2 /
        (1 - ‖(t : ℂ) * ξ‖ ^ 2) ^ 2 =
      4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2
    rw [hderiv, norm_one, one_pow, mul_one, hnorm]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2)
      volume 0 r := by
    by_cases hr_le : r ≤ Real.exp (-1)
    · exact integral_zero_exp_neg_one_log_div_one_sub_sq.1.mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le (Real.exp_pos (-1)).le ▸ ⟨hr0.le, hr_le⟩))
    · push Not at hr_le
      refine integral_zero_exp_neg_one_log_div_one_sub_sq.1.trans ?_
      refine ContinuousOn.intervalIntegrable_of_Icc hr_le.le fun t ht ↦ ?_
      have ht_pos : 0 < t := (Real.exp_pos (-1)).trans_le ht.1
      have ht_lt : t < 1 := ht.2.trans_lt hr1
      have h1 : ContinuousAt (fun s : ℝ ↦ 4 * Real.log (1 / s)) t :=
        continuousAt_const.mul ((Real.continuousAt_log (one_div_ne_zero ht_pos.ne')).comp
          (continuousAt_const.div continuousAt_id ht_pos.ne'))
      have h2 : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) t :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).pow 2
      have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
      exact (h1.div h2 (pow_ne_zero 2 hden_pos.ne')).continuousWithinAt
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / (1 - t) ≤ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog_ge : 1 - t ≤ Real.log (1 / t) := by
      have h := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr ht0)
      have hinv : (1 / t)⁻¹ = t := by simp
      rwa [hinv] at h
    have hden_eq : (1 - t ^ 2) ^ 2 = (1 - t) ^ 2 * (1 + t) ^ 2 := by ring
    have hden_le : (1 - t ^ 2) ^ 2 ≤ 4 * (1 - t) ^ 2 := by
      rw [hden_eq]
      have h1p : (1 + t) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (1 - t)]
    have hden_pos : 0 < (1 - t ^ 2) ^ 2 := by rw [hden_eq]; positivity
    calc 1 / (1 - t)
      _ = 4 * (1 - t) / (4 * (1 - t) ^ 2) := by field_simp [h1t_pos.ne']
      _ ≤ 4 * Real.log (1 / t) / (4 * (1 - t) ^ 2) := by gcongr
      _ ≤ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 := by gcongr; linarith
  set m : ℝ := r / 2
  have hm0 : 0 < m := half_pos hr0
  have hmr : m < r := half_lt_self hr0
  have hm1 : m < 1 := hmr.trans hr1
  have hint_rhs1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 - t)) volume 0 m :=
    hint_rhs.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hr0.le ▸ ⟨hm0.le, hmr.le⟩))
  have hint_rhs2 : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 - t)) volume m r :=
    hint_rhs.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hr0.le ▸ ⟨hm0.le, hmr.le⟩))
  have hint_lhs1 : IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2)
      volume 0 m :=
    hint_lhs.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hr0.le ▸ ⟨hm0.le, hmr.le⟩))
  have hint_lhs2 : IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2)
      volume m r :=
    hint_lhs.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hr0.le ▸ ⟨hm0.le, hmr.le⟩))
  have hle1 : ∫ t in (0 : ℝ)..m, 1 / (1 - t) ≤
      ∫ t in (0 : ℝ)..m, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 :=
    intervalIntegral.integral_mono_on_of_le_Ioo hm0.le hint_rhs1 hint_lhs1 fun t ht ↦
      hpt t ⟨ht.1, ht.2.trans hm1⟩
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ 1 / (1 - t)) (Icc m r) := fun t ht ↦ by
    have ht_lt : t < 1 := ht.2.trans_lt hr1
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr ht_lt.ne')).continuousWithinAt
  have hcont_lhs : ContinuousOn (fun t : ℝ ↦ 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2) (Icc m r) :=
    fun t ht ↦ by
      have ht_pos : 0 < t := hm0.trans_le ht.1
      have ht_lt : t < 1 := ht.2.trans_lt hr1
      have h1 : ContinuousAt (fun s : ℝ ↦ 4 * Real.log (1 / s)) t :=
        continuousAt_const.mul ((Real.continuousAt_log (one_div_ne_zero ht_pos.ne')).comp
          (continuousAt_const.div continuousAt_id ht_pos.ne'))
      have h2 : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) t :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).pow 2
      have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
      exact (h1.div h2 (pow_ne_zero 2 hden_pos.ne')).continuousWithinAt
  have hstrict_m : 1 / (1 - m) < 4 * Real.log (1 / m) / (1 - m ^ 2) ^ 2 := by
    have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
    have hlog_ge : 1 - m ≤ Real.log (1 / m) := by
      have h := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hm0)
      have hinv : (1 / m)⁻¹ = m := by simp
      rwa [hinv] at h
    have hlog_pos : 0 < 4 * Real.log (1 / m) := by linarith
    have hden_eq : (1 - m ^ 2) ^ 2 = (1 - m) ^ 2 * (1 + m) ^ 2 := by ring
    have hden_lt : (1 - m ^ 2) ^ 2 < 4 * (1 - m) ^ 2 := by
      rw [hden_eq]
      have h1p : (1 + m) ^ 2 < 4 := by nlinarith
      nlinarith [sq_pos_of_pos h1m_pos]
    have hden_pos : 0 < (1 - m ^ 2) ^ 2 := by rw [hden_eq]; positivity
    calc 1 / (1 - m)
      _ = 4 * (1 - m) / (4 * (1 - m) ^ 2) := by field_simp [h1m_pos.ne']
      _ ≤ 4 * Real.log (1 / m) / (4 * (1 - m) ^ 2) := by gcongr
      _ < 4 * Real.log (1 / m) / (1 - m ^ 2) ^ 2 :=
          div_lt_div_of_pos_left hlog_pos hden_pos hden_lt
  have hlt2 : ∫ t in m..r, 1 / (1 - t) <
      ∫ t in m..r, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hmr
      hcont_rhs hcont_lhs (fun t ht ↦ hpt t ⟨hm0.trans ht.1, ht.2.trans_lt hr1⟩)
      ⟨m, ⟨le_rfl, hmr.le⟩, hstrict_m⟩
  have hsplit_rhs : ∫ t in (0 : ℝ)..r, 1 / (1 - t) =
      (∫ t in (0 : ℝ)..m, 1 / (1 - t)) + ∫ t in m..r, 1 / (1 - t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_rhs1 hint_rhs2).symm
  have hsplit_lhs : ∫ t in (0 : ℝ)..r, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 =
      (∫ t in (0 : ℝ)..m, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2) +
        ∫ t in m..r, 4 * Real.log (1 / t) / (1 - t ^ 2) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals hint_lhs1 hint_lhs2).symm
  have heval : ∫ t in (0 : ℝ)..r, 1 / (1 - t) = Real.log (1 / (1 - r)) := by
    have hcov := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 / u) 1 (a := 0) (b := r)
    simp only [one_div, sub_zero] at hcov ⊢
    rw [hcov, integral_inv_of_pos (sub_pos.mpr hr1) (by linarith)]
    simp only [one_div]
  linarith [hcongr_id, hsplit_rhs, hsplit_lhs, hle1, hlt2, heval]

/-- Converse lower bound for the identity map:
$\log \frac{1}{1 - r} \leq A^2(\mathrm{id})(\xi, r)$ for $\|\xi\| = 1$ and $0 < r < 1$. -/
theorem squareFuncSelfMap_id_ge_log {ξ : ℂ} (hξ : ‖ξ‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log (1 / (1 - r)) ≤ squareFuncSelfMap id ξ r :=
  (squareFuncSelfMap_id_gt_log hξ hr0 hr1).le

end IntegralEstimates

end Papers.arxiv_2605_20018
