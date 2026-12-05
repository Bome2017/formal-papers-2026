module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import Papers.arxiv_2603_19907.AffineConstraints

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Fréchet Differentiability and Almost-Sure Regularity of `hiSRDEstimator`

This module formalizes Proposition 3.3 (`hasFDerivAt_hiSRDEstimator`, explicit gradient
`\eqref{Eq:GradDis}`) and Proposition 3.4 (`ae_isRegularHiSRDSample_of_r2cq`, almost-sure sample
regularity under the rank-2 constraint qualification `\eqref{Eq:R2CQ}`) from `arXiv:2603.19907v1`
(Section 3.3).

## Main declarations

- **Fréchet differentiability and explicit gradient (Proposition 3.3)**:
  `affineConstraintFDeriv`, `hasFDerivAt_affineConstraint`,
  `hasFDerivAt_extendedChiCDF_rayExitDist_of_neg`,
  `hasFDerivAt_extendedChiCDF_rayEntryDist_of_pos`,
  `hasFDerivAt_extendedChiCDF_modRayExitDist`,
  `hasFDerivAt_extendedChiCDF_modRayEntryDist`,
  `hiSRDEstimatorGrad`, `hasFDerivAt_hiSRDEstimator`.
- **Almost-sure regularity under R2CQ (Proposition 3.4)**:
  `ae_isRegularHiSRDPair_of_r2cq`, `ae_isRegularHiSRDSample_of_r2cq`.

## Source correspondence

- `\label{Prop:differentiability}`, `\eqref{Eq:GradDis}` (Proposition 3.3):
  `hiSRDEstimatorGrad`, `hasFDerivAt_hiSRDEstimator`.
- `\label{Eq:R2CQ}` (Proposition 3.4):
  `ae_isRegularHiSRDPair_of_r2cq`, `ae_isRegularHiSRDSample_of_r2cq`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

/-! ### 1. Fréchet Differentiability and Explicit Gradient of `hiSRDEstimator` (Proposition 3.3) -/

section Differentiability

variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Fréchet derivative `∇_u g_j(u, ξ) = du ↦ da du ξ + db du` of an affine constraint
`g_j(u, ξ) = a u ξ + b u` with respect to `u` at fixed `ξ`. -/
noncomputable def affineConstraintFDeriv (da : U →L[ℝ] (H →L[ℝ] ℝ)) (db : U →L[ℝ] ℝ)
    (ξ : H) : U →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ ξ).comp da + db

theorem affineConstraintFDeriv_def (da : U →L[ℝ] (H →L[ℝ] ℝ)) (db : U →L[ℝ] ℝ) (ξ : H) :
    affineConstraintFDeriv da db ξ = (ContinuousLinearMap.apply ℝ ℝ ξ).comp da + db := by rfl

@[simp, grind =] theorem affineConstraintFDeriv_apply (da : U →L[ℝ] (H →L[ℝ] ℝ))
    (db : U →L[ℝ] ℝ) (ξ : H) (du : U) :
    affineConstraintFDeriv da db ξ du = da du ξ + db du := by rfl

/-- Fréchet differentiability of `u' ↦ affineConstraint a b u' ξ` at fixed `ξ`. -/
theorem hasFDerivAt_affineConstraint {a : U → H →L[ℝ] ℝ} {b : U → ℝ}
    {da : U →L[ℝ] (H →L[ℝ] ℝ)} {db : U →L[ℝ] ℝ} {u : U}
    (ha : HasFDerivAt a da u) (hb : HasFDerivAt b db u) (ξ : H) :
    HasFDerivAt (fun u' ↦ affineConstraint a b u' ξ) (affineConstraintFDeriv da db ξ) u := by
  have heq : (fun u' ↦ affineConstraint a b u' ξ) =
      ⇑(ContinuousLinearMap.apply ℝ ℝ ξ) ∘ a + b := by
    ext u'
    simp [affineConstraint_apply]
  rw [heq]
  exact (((ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt).comp u ha).add hb

private lemma nontrivial_euclideanSpace_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    Nontrivial (EuclideanSpace ℝ (Fin K)) :=
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp⟩
  ⟨⟨e₀.1, 0, ne_zero_of_mem_sphere one_ne_zero e₀⟩⟩

private lemma chiMeasure_one_sub_cdf_le_fourth_moment {K : ℕ} (hK : 1 ≤ K) {R : ℝ} (hR : 0 < R) :
    1 - cdf (chiMeasure K 1) R ≤ (∫ r : ℝ, r ^ 4 ∂(chiMeasure K 1)) / R ^ 4 := by
  have := nontrivial_euclideanSpace_of_one_le hK
  have : IsProbabilityMeasure (chiMeasure K 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg K) one_pos
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) : ℝ) = K := by simp
  have hpolar : (stdGaussian (EuclideanSpace ℝ (Fin K))).map
      (fun x ↦ (sphereDirection e₀ x, ‖x‖)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod (chiMeasure K 1) := by
    simpa [hfin] using stdGaussian_map_sphereDirection_prod_norm e₀
  have hchi_eq : chiMeasure K 1 = (stdGaussian (EuclideanSpace ℝ (Fin K))).map norm := by
    have hsnd := congrArg (Measure.map Prod.snd) hpolar
    rw [Measure.map_map measurable_snd ((measurable_sphereDirection e₀).prodMk measurable_norm),
      Measure.map_snd_prod, measure_univ, one_smul] at hsnd
    exact hsnd.symm
  have hmem4 : MemLp (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) 4
      (stdGaussian (EuclideanSpace ℝ (Fin K))) :=
    IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin K))) 4 ENNReal.ofNat_ne_top
  have hint_norm4 : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
    simpa using hmem4.integrable_norm_pow (by norm_num)
  have hint4 : Integrable (fun r : ℝ ↦ r ^ 4) (chiMeasure K 1) := by
    rw [hchi_eq]
    exact (integrable_map_measure (by fun_prop) measurable_norm.aemeasurable).2 hint_norm4
  have htail_eq : 1 - cdf (chiMeasure K 1) R = (chiMeasure K 1).real (Ioi R) :=
    (Measure.measureReal_Ioi_eq_one_sub_cdf (chiMeasure K 1) R).symm
  have hbound : R ^ 4 * (chiMeasure K 1).real (Ioi R) ≤ ∫ r : ℝ, r ^ 4 ∂(chiMeasure K 1) := by
    calc R ^ 4 * (chiMeasure K 1).real (Ioi R)
        = ∫ _ in Ioi R, R ^ 4 ∂(chiMeasure K 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in Ioi R, r ^ 4 ∂(chiMeasure K 1) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint4.integrableOn measurableSet_Ioi fun r hr ↦ ?_
          exact pow_le_pow_left₀ hR.le (mem_Ioi.1 hr).le 4
      _ ≤ ∫ r : ℝ, r ^ 4 ∂(chiMeasure K 1) :=
          setIntegral_le_integral hint4 (ae_of_all _ fun r ↦ by positivity)
  rw [htail_eq, le_div_iff₀ (pow_pos hR 4)]
  linarith

/-- **Single-constraint exit-CDF Fréchet differentiability (`\eqref{Eq:gradient_j}`).**
When `1 ≤ K` and `g_j(u, ξ_bar + z₀) < 0`, the map
`u' ↦ extendedChiCDF K (rayExitDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀)` is Fréchet
differentiable at `u` with derivative
`-(extendedChiDensity K r_out / a u (L_K v₀.1)) •
  affineConstraintFDeriv da db (ξ_bar + z₀ + r_out.toReal • L_K v₀.1)`. -/
theorem hasFDerivAt_extendedChiCDF_rayExitDist_of_neg {K : ℕ} (hK : 1 ≤ K)
    {a : U → H →L[ℝ] ℝ} {b : U → ℝ} {da : U →L[ℝ] (H →L[ℝ] ℝ)} {db : U →L[ℝ] ℝ}
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {u : U}
    (ha : HasFDerivAt a da u) (hb : HasFDerivAt b db u)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (hg₀ : affineConstraint a b u (ξ_bar + z₀) < 0) :
    let r_out := rayExitDist (affineConstraint a b) ξ_bar L_K u v₀ z₀
    HasFDerivAt (fun u' ↦ extendedChiCDF K (rayExitDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀))
      (-(extendedChiDensity K r_out / a u (L_K v₀.1)) •
        affineConstraintFDeriv da db (ξ_bar + z₀ + r_out.toReal • L_K v₀.1)) u := by
  intro r_out
  set ξ₀ := ξ_bar + z₀
  set w₀ := L_K v₀.1
  set s₀ := a u w₀
  have h_g_fderiv : HasFDerivAt (fun u' ↦ affineConstraint a b u' ξ₀)
      (affineConstraintFDeriv da db ξ₀) u := hasFDerivAt_affineConstraint ha hb ξ₀
  have h_s_fderiv : HasFDerivAt (fun u' ↦ a u' w₀)
      ((ContinuousLinearMap.apply ℝ ℝ w₀).comp da) u :=
    ((ContinuousLinearMap.apply ℝ ℝ w₀).hasFDerivAt).comp u ha
  have hev_g_neg : ∀ᶠ u' in 𝓝 u, affineConstraint a b u' ξ₀ < 0 :=
    h_g_fderiv.continuousAt.eventually (Iio_mem_nhds hg₀)
  rcases lt_trichotomy s₀ 0 with hs_neg | hs_zero | hs_pos
  · have hev_s_neg : ∀ᶠ u' in 𝓝 u, a u' w₀ < 0 :=
      h_s_fderiv.continuousAt.eventually (Iio_mem_nhds hs_neg)
    have hconst :
        (fun u' ↦ extendedChiCDF K (rayExitDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀))
          =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hev_g_neg, hev_s_neg] with u' hgu' hsu'
      rw [rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u' v₀ z₀ hgu',
        ite_eq_right_iff.mpr fun hpos ↦ False.elim (hs_neg.not_gt (by linarith)),
        extendedChiCDF_top]
    have hr_top : r_out = ⊤ := by
      rw [show r_out = rayExitDist (affineConstraint a b) ξ_bar L_K u v₀ z₀ from rfl,
        rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u v₀ z₀ hg₀]
      exact ite_eq_right_iff.mpr fun hpos ↦ False.elim (hs_neg.not_gt hpos)
    rw [hr_top, extendedChiDensity_top, zero_div, neg_zero, zero_smul]
    exact (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hconst
  · have hr_top : r_out = ⊤ := by
      rw [show r_out = rayExitDist (affineConstraint a b) ξ_bar L_K u v₀ z₀ from rfl,
        rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u v₀ z₀ hg₀]
      exact ite_eq_right_iff.mpr fun hpos ↦ False.elim ((hpos.ne' hs_zero).elim)
    rw [hr_top, extendedChiDensity_top, zero_div, neg_zero, zero_smul, hasFDerivAt_iff_isLittleO]
    set c : ℝ := -affineConstraint a b u ξ₀ / 2
    have hc_pos : 0 < c := by simp only [c]; linarith
    have hev_c : ∀ᶠ u' in 𝓝 u, c ≤ -affineConstraint a b u' ξ₀ := by
      have hev_lt : ∀ᶠ u' in 𝓝 u, affineConstraint a b u' ξ₀ < affineConstraint a b u ξ₀ / 2 :=
        h_g_fderiv.continuousAt.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hev_lt] with u' hu'
      simp only [c]; linarith
    obtain ⟨C, hC_pos, hev_lip⟩ := h_s_fderiv.isBigO_sub.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hev_lip
    set M₄ : ℝ := max 0 (∫ r : ℝ, r ^ 4 ∂(chiMeasure K 1))
    set K₀ : ℝ := M₄ * (C / c) ^ 4
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hev_small : ∀ᶠ u' in 𝓝 u, K₀ * ‖u' - u‖ ^ 3 ≤ ε := by
      have hcont0 : ContinuousAt (fun u' : U ↦ K₀ * ‖u' - u‖ ^ 3) u := by fun_prop
      have hval0 : K₀ * ‖u - u‖ ^ 3 < ε := by simpa using hε
      filter_upwards [hcont0.eventually (Iio_mem_nhds hval0)] with u' hu'
      exact hu'.le
    filter_upwards [hev_g_neg, hev_c, hev_lip, hev_small] with u' hgu' hcu' hsu' hsm'
    have hfu : extendedChiCDF K (rayExitDist (affineConstraint a b) ξ_bar L_K u v₀ z₀) = 1 := by
      change extendedChiCDF K r_out = 1; rw [hr_top, extendedChiCDF_top]
    rw [hfu, zero_apply, sub_zero, Real.norm_eq_abs]
    rw [rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u' v₀ z₀ hgu']
    split_ifs with hsp
    · set R : ℝ := -affineConstraint a b u' ξ₀ / a u' w₀
      have hR_pos : 0 < R := div_pos (neg_pos.2 hgu') hsp
      have hfu' : extendedChiCDF K (ENNReal.ofReal R) = cdf (chiMeasure K 1) R :=
        extendedChiCDF_ofReal K hR_pos.le
      rw [hfu', abs_of_nonpos (sub_nonpos.2 (cdf_le_one (μ := chiMeasure K 1) R)), neg_sub]
      have hnorm_s : ‖a u' w₀ - a u w₀‖ ≤ C * ‖u' - u‖ := hsu'
      rw [show a u w₀ = s₀ from rfl, hs_zero, sub_zero, Real.norm_of_nonneg hsp.le] at hnorm_s
      have hu'_ne : u' ≠ u := by
        rintro rfl; rw [sub_self, norm_zero, mul_zero] at hnorm_s; linarith
      have hnorm_pos : 0 < ‖u' - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hu'_ne)
      have hR_lower : c / (C * ‖u' - u‖) ≤ R := by
        rw [div_le_div_iff₀ (mul_pos hC_pos hnorm_pos) hsp]
        exact mul_le_mul hcu' hnorm_s hsp.le (by linarith)
      have htail := chiMeasure_one_sub_cdf_le_fourth_moment hK hR_pos
      have hM₄ : (∫ r : ℝ, r ^ 4 ∂(chiMeasure K 1)) / R ^ 4 ≤ M₄ / (c / (C * ‖u' - u‖)) ^ 4 :=
        div_le_div₀ (le_max_left _ _) (le_max_right _ _)
          (pow_pos (div_pos hc_pos (mul_pos hC_pos hnorm_pos)) 4)
          (pow_le_pow_left₀ (by positivity) hR_lower 4)
      have halg : M₄ / (c / (C * ‖u' - u‖)) ^ 4 = (K₀ * ‖u' - u‖ ^ 3) * ‖u' - u‖ := by
        simp only [K₀]
        field_simp [hC_pos.ne', hc_pos.ne', hnorm_pos.ne']
      calc 1 - cdf (chiMeasure K 1) R
          ≤ (∫ r : ℝ, r ^ 4 ∂(chiMeasure K 1)) / R ^ 4 := htail
        _ ≤ M₄ / (c / (C * ‖u' - u‖)) ^ 4 := hM₄
        _ = (K₀ * ‖u' - u‖ ^ 3) * ‖u' - u‖ := halg
        _ ≤ ε * ‖u' - u‖ := mul_le_mul_of_nonneg_right hsm' (norm_nonneg _)
    · rw [extendedChiCDF_top, sub_self, abs_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
  · have hev_s_pos : ∀ᶠ u' in 𝓝 u, 0 < a u' w₀ :=
      h_s_fderiv.continuousAt.eventually (Ioi_mem_nhds hs_pos)
    set r₀ : ℝ := -affineConstraint a b u ξ₀ / s₀
    have hr₀_pos : 0 < r₀ := div_pos (neg_pos.2 hg₀) hs_pos
    have hr_eq : r_out = ENNReal.ofReal r₀ := by
      rw [show r_out = rayExitDist (affineConstraint a b) ξ_bar L_K u v₀ z₀ from rfl,
        rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u v₀ z₀ hg₀]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs_pos)
    have hlocal :
        (fun u' ↦ extendedChiCDF K (rayExitDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀))
          =ᶠ[𝓝 u] fun u' ↦ cdf (chiMeasure K 1) (-affineConstraint a b u' ξ₀ / a u' w₀) := by
      filter_upwards [hev_g_neg, hev_s_pos] with u' hgu' hsu'
      rw [rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u' v₀ z₀ hgu',
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hsu'),
        extendedChiCDF_ofReal K (div_nonneg (neg_nonneg.2 hgu'.le) hsu'.le)]
    have hquot : HasFDerivAt (fun u' ↦ -affineConstraint a b u' ξ₀ / a u' w₀)
        (-(s₀⁻¹ • affineConstraintFDeriv da db (ξ₀ + r₀ • w₀))) u := by
      have h_inv : HasFDerivAt (fun u' ↦ (a u' w₀)⁻¹)
          ((-(s₀ ^ 2)⁻¹) • ((ContinuousLinearMap.apply ℝ ℝ w₀).comp da)) u := by
        have hc := (hasFDerivAt_inv hs_pos.ne').comp u h_s_fderiv
        refine hc.congr_fderiv ?_
        ext du
        simp [smul_eq_mul, s₀, mul_comm]
      have hraw := h_g_fderiv.neg.mul h_inv
      have hfun_eq : (fun u' ↦ -affineConstraint a b u' ξ₀ / a u' w₀) =
          ((-fun u' ↦ affineConstraint a b u' ξ₀) * fun u' ↦ (a u' w₀)⁻¹) := by
        ext u'
        simp [div_eq_mul_inv]
      rw [hfun_eq]
      refine hraw.congr_fderiv ?_
      ext du
      simp only [add_apply, neg_apply, Pi.neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, affineConstraintFDeriv_apply, map_add, map_smul,
        smul_eq_mul, r₀, s₀]
      have hs_ne : a u w₀ ≠ 0 := hs_pos.ne'
      field_simp [hs_ne]
      ring
    have hcomp := (hasStrictDerivAt_cdf_chiMeasure hK hr₀_pos).hasDerivAt.comp_hasFDerivAt u hquot
    refine hcomp.congr_fderiv ?_ |>.congr_of_eventuallyEq hlocal
    ext du
    rw [hr_eq, extendedChiDensity_ofReal K hr₀_pos.le, chiDensity_eq_chiPDFReal_of_pos hK hr₀_pos,
      ENNReal.toReal_ofReal hr₀_pos.le]
    simp only [smul_apply, neg_apply, smul_eq_mul]
    field_simp [hs_pos.ne']

/-- **Single-constraint entry-CDF Fréchet differentiability.** When `1 ≤ K` and
`0 < g_j(u, ξ_bar + z₀)`, the map
`u' ↦ extendedChiCDF K (rayEntryDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀)` is Fréchet
differentiable at `u` with derivative
`-(extendedChiDensity K r_in / a u (L_K v₀.1)) •
  affineConstraintFDeriv da db (ξ_bar + z₀ + r_in.toReal • L_K v₀.1)`. -/
theorem hasFDerivAt_extendedChiCDF_rayEntryDist_of_pos {K : ℕ} (hK : 1 ≤ K)
    {a : U → H →L[ℝ] ℝ} {b : U → ℝ} {da : U →L[ℝ] (H →L[ℝ] ℝ)} {db : U →L[ℝ] ℝ}
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {u : U}
    (ha : HasFDerivAt a da u) (hb : HasFDerivAt b db u)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (hg₀ : 0 < affineConstraint a b u (ξ_bar + z₀)) :
    let r_in := rayEntryDist (affineConstraint a b) ξ_bar L_K u v₀ z₀
    HasFDerivAt (fun u' ↦ extendedChiCDF K (rayEntryDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀))
      (-(extendedChiDensity K r_in / a u (L_K v₀.1)) •
        affineConstraintFDeriv da db (ξ_bar + z₀ + r_in.toReal • L_K v₀.1)) u := by
  intro r_in
  have hneg₀ : affineConstraint (-a) (-b) u (ξ_bar + z₀) < 0 := by
    simp only [affineConstraint_apply, Pi.neg_apply, neg_apply] at hg₀ ⊢; linarith
  have hev_pos : ∀ᶠ u' in 𝓝 u, 0 < affineConstraint a b u' (ξ_bar + z₀) :=
    (hasFDerivAt_affineConstraint ha hb (ξ_bar + z₀)).continuousAt.eventually (Ioi_mem_nhds hg₀)
  have hlocal :
      (fun u' ↦ extendedChiCDF K (rayEntryDist (affineConstraint a b) ξ_bar L_K u' v₀ z₀))
        =ᶠ[𝓝 u] fun u' ↦
          extendedChiCDF K (rayExitDist (affineConstraint (-a) (-b)) ξ_bar L_K u' v₀ z₀) := by
    filter_upwards [hev_pos] with u' hu'
    rw [rayEntryDist_affineConstraint_eq_rayExitDist_neg a b ξ_bar L_K u' v₀ z₀ hu']
  have h_exit :=
    hasFDerivAt_extendedChiCDF_rayExitDist_of_neg hK ξ_bar L_K ha.neg hb.neg v₀ z₀ hneg₀
  have hr_eq : rayExitDist (affineConstraint (-a) (-b)) ξ_bar L_K u v₀ z₀ = r_in :=
    (rayEntryDist_affineConstraint_eq_rayExitDist_neg a b ξ_bar L_K u v₀ z₀ hg₀).symm
  refine (h_exit.congr_fderiv ?_).congr_of_eventuallyEq hlocal
  rw [hr_eq]
  ext du
  simp only [smul_apply, neg_apply, affineConstraintFDeriv_apply, Pi.neg_apply, smul_eq_mul,
    div_neg, neg_neg]
  ring

private lemma eventually_constraintSets_eq {M : ℕ} {a : Fin M → U → H →L[ℝ] ℝ}
    {b : Fin M → U → ℝ} {da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)} {db : Fin M → U →L[ℝ] ℝ}
    (ξ_bar : H) {u : U} (ha : ∀ j : Fin M, HasFDerivAt (a j) (da j) u)
    (hb : ∀ j : Fin M, HasFDerivAt (b j) (db j) u) (z₀ : H)
    (h_ne : ∀ j : Fin M, affineConstraint (a j) (b j) u (ξ_bar + z₀) ≠ 0) :
    ∀ᶠ u' in 𝓝 u,
      insideConstraintSet a b ξ_bar u' z₀ = insideConstraintSet a b ξ_bar u z₀ ∧
      outsideConstraintSet a b ξ_bar u' z₀ = outsideConstraintSet a b ξ_bar u z₀ := by
  have hev_j (j : Fin M) : ∀ᶠ u' in 𝓝 u,
      (affineConstraint (a j) (b j) u' (ξ_bar + z₀) < 0 ↔
        affineConstraint (a j) (b j) u (ξ_bar + z₀) < 0) ∧
      (0 < affineConstraint (a j) (b j) u' (ξ_bar + z₀) ↔
        0 < affineConstraint (a j) (b j) u (ξ_bar + z₀)) := by
    have hcont := (hasFDerivAt_affineConstraint (ha j) (hb j) (ξ_bar + z₀)).continuousAt
    rcases lt_or_gt_of_ne (h_ne j) with hlt | hgt
    · filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with u' hu'
      exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hu'⟩,
        ⟨fun h ↦ False.elim (hu'.not_gt h), fun h ↦ False.elim (hlt.not_gt h)⟩⟩
    · filter_upwards [hcont.eventually (Ioi_mem_nhds hgt)] with u' hu'
      exact ⟨⟨fun h ↦ False.elim (hu'.not_gt h), fun h ↦ False.elim (hgt.not_gt h)⟩,
        ⟨fun _ ↦ hgt, fun _ ↦ hu'⟩⟩
  have hev_all : ∀ᶠ u' in 𝓝 u, ∀ j : Fin M,
      (affineConstraint (a j) (b j) u' (ξ_bar + z₀) < 0 ↔
        affineConstraint (a j) (b j) u (ξ_bar + z₀) < 0) ∧
      (0 < affineConstraint (a j) (b j) u' (ξ_bar + z₀) ↔
        0 < affineConstraint (a j) (b j) u (ξ_bar + z₀)) :=
    eventually_all.2 hev_j
  filter_upwards [hev_all] with u' hall
  refine ⟨Set.ext fun j ↦ ?_, Set.ext fun j ↦ ?_⟩
  · rw [mem_insideConstraintSet_iff, mem_insideConstraintSet_iff]; exact (hall j).1
  · rw [mem_outsideConstraintSet_iff, mem_outsideConstraintSet_iff]; exact (hall j).2

/-- **Modified exit-CDF Fréchet differentiability.** Under `1 ≤ K`, `[NeZero M]`, and single-pair
regularity `IsRegularHiSRDPair`, `u' ↦ extendedChiCDF K (modRayExitDist ...)` is Fréchet
differentiable at `u` with derivative matching the `j₂ = modExitIdx` term in `\eqref{Eq:GradDis}`.
-/
theorem hasFDerivAt_extendedChiCDF_modRayExitDist {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    {a : Fin M → U → H →L[ℝ] ℝ} {b : Fin M → U → ℝ}
    {da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)} {db : Fin M → U →L[ℝ] ℝ}
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {u : U}
    (ha : ∀ j : Fin M, HasFDerivAt (a j) (da j) u)
    (hb : ∀ j : Fin M, HasFDerivAt (b j) (db j) u)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (h_reg : IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀) :
    let r_out := modRayExitDist a b ξ_bar L_K u v₀ z₀
    let j₂ := modExitIdx a b ξ_bar L_K u v₀ z₀
    HasFDerivAt (fun u' ↦ extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀))
      (-(extendedChiDensity K r_out / a j₂ u (L_K v₀.1)) •
        affineConstraintFDeriv (da j₂) (db j₂) (ξ_bar + z₀ + r_out.toReal • L_K v₀.1)) u := by
  intro r_out j₂
  have h_reg' := (isRegularHiSRDPair_iff).1 h_reg
  have h_ne : ∀ j : Fin M, affineConstraint (a j) (b j) u (ξ_bar + z₀) ≠ 0 :=
    (union_inside_outside_eq_univ_iff a b ξ_bar u z₀).1 h_reg'.1
  have hev_sets := eventually_constraintSets_eq ξ_bar ha hb z₀ h_ne
  set J_i := insideConstraintSet a b ξ_bar u z₀
  by_cases htop : r_out = ⊤
  · rw [htop, extendedChiDensity_top, zero_div, neg_zero, zero_smul]
    rcases J_i.eq_empty_or_nonempty with hempty | hne
    · have hconst : (fun u' ↦ extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀))
          =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hev_sets] with u' ⟨hJi, _⟩
        rw [modRayExitDist_def, hJi, hempty, iInf_emptyset, extendedChiCDF_top]
      exact (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hconst
    · have hj_top (j : Fin M) (hj : j ∈ J_i) :
          rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ = ⊤ := by
        rw [eq_top_iff, show r_out = modRayExitDist a b ξ_bar L_K u v₀ z₀ from rfl] at htop
        rw [eq_top_iff]
        refine htop.trans ?_
        rw [modRayExitDist_def]
        exact iInf₂_le (f := fun k (_ : k ∈ J_i) ↦
          rayExitDist (affineConstraint (a k) (b k)) ξ_bar L_K u v₀ z₀) j hj
      have hj_der (j : Fin M) (hj : j ∈ J_i) :
          HasFDerivAt (fun u' ↦ extendedChiCDF K
            (rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀))
            (0 : U →L[ℝ] ℝ) u := by
        have h1 := hasFDerivAt_extendedChiCDF_rayExitDist_of_neg hK ξ_bar L_K (ha j) (hb j) v₀ z₀
          (mem_insideConstraintSet_iff.1 hj)
        dsimp only at h1
        rw [hj_top j hj, extendedChiDensity_top, zero_div, neg_zero, zero_smul] at h1
        exact h1
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      let S_fin : Finset (Fin M) := (Set.toFinite J_i).toFinset
      have hS_pos : 0 < (S_fin.card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 ((Set.Finite.toFinset_nonempty _).2 hne))
      have hev_j (j : S_fin) : ∀ᶠ u' in 𝓝 u,
          ‖extendedChiCDF K (rayExitDist (affineConstraint (a j.1) (b j.1)) ξ_bar L_K u' v₀ z₀) - 1‖
            ≤ (ε / S_fin.card) * ‖u' - u‖ := by
        have hlo := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1
          (hj_der j.1 ((Set.Finite.mem_toFinset _).1 j.2))) (div_pos hε hS_pos)
        filter_upwards [hlo] with u' hu'
        simpa [hj_top j.1 ((Set.Finite.mem_toFinset _).1 j.2)] using hu'
      rw [← eventually_all] at hev_j
      filter_upwards [hev_sets, hev_j] with u' ⟨hJi, _⟩ hall
      have hfu : extendedChiCDF K (modRayExitDist a b ξ_bar L_K u v₀ z₀) = 1 := by
        change extendedChiCDF K r_out = 1; rw [htop, extendedChiCDF_top]
      rw [hfu, zero_apply, sub_zero]
      obtain ⟨j_star, hj_mem, hmin⟩ := Finset.exists_min_image S_fin
        (fun j ↦ rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀)
        ((Set.Finite.toFinset_nonempty _).2 hne)
      have hmod_eq : modRayExitDist a b ξ_bar L_K u' v₀ z₀ =
          rayExitDist (affineConstraint (a j_star) (b j_star)) ξ_bar L_K u' v₀ z₀ := by
        rw [modRayExitDist_def, hJi]
        refine le_antisymm ?_ ?_
        · exact iInf₂_le (f := fun j (_ : j ∈ J_i) ↦
            rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) j_star
            ((Set.Finite.mem_toFinset _).1 hj_mem)
        · rw [le_iInf₂_iff]
          intro j hj
          exact hmin j ((Set.Finite.mem_toFinset _).2 hj)
      rw [hmod_eq]
      calc ‖extendedChiCDF K
              (rayExitDist (affineConstraint (a j_star) (b j_star)) ξ_bar L_K u' v₀ z₀) - 1‖
          ≤ ∑ j ∈ S_fin, ‖extendedChiCDF K
              (rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) - 1‖ :=
            Finset.single_le_sum
              (f := fun j ↦ ‖extendedChiCDF K
                (rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) - 1‖)
              (fun _ _ ↦ norm_nonneg _) hj_mem
        _ ≤ ∑ _ ∈ S_fin, (ε / S_fin.card) * ‖u' - u‖ :=
            Finset.sum_le_sum fun j hj ↦ hall ⟨j, hj⟩
        _ = ε * ‖u' - u‖ := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
  · have hlt : r_out < ⊤ := lt_top_iff_ne_top.2 htop
    obtain ⟨hj₂_in, hj₂_eq⟩ := modExitIdx_spec a b ξ_bar L_K u v₀ z₀ hlt
    have hj₂_neg : affineConstraint (a j₂) (b j₂) u (ξ_bar + z₀) < 0 :=
      mem_insideConstraintSet_iff.1 hj₂_in
    have huniq := h_reg'.2.2.2 hlt
    let S_att : Set (Fin M) :=
      {j ∈ J_i | r_out = rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}
    have hj₂_att : j₂ ∈ S_att := ⟨hj₂_in, hj₂_eq.symm⟩
    have hstrict (j : Fin M) (hj : j ∈ J_i) (hne_j : j ≠ j₂) :
        extendedChiCDF K (rayExitDist (affineConstraint (a j₂) (b j₂)) ξ_bar L_K u v₀ z₀) <
          extendedChiCDF K (rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀) := by
      refine strictMono_extendedChiCDF hK ?_
      rw [hj₂_eq]
      have hle : r_out ≤ rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ := by
        rw [show r_out = modRayExitDist a b ξ_bar L_K u v₀ z₀ from rfl, modRayExitDist_def]
        exact iInf₂_le (f := fun k (_ : k ∈ J_i) ↦
          rayExitDist (affineConstraint (a k) (b k)) ξ_bar L_K u v₀ z₀) j hj
      refine lt_of_le_of_ne hle fun heq ↦ hne_j ?_
      have hj_att : j ∈ S_att := ⟨hj, heq⟩
      have hcard_le : ({j, j₂} : Set (Fin M)).ncard ≤ S_att.ncard :=
        Set.ncard_le_ncard (Set.pair_subset hj_att hj₂_att) (Set.toFinite S_att)
      by_contra hne_pair
      rw [Set.ncard_pair hne_pair, huniq] at hcard_le
      omega
    have hev_lt_j (j : Fin M) : ∀ᶠ u' in 𝓝 u, j ∈ J_i → j ≠ j₂ →
        extendedChiCDF K (rayExitDist (affineConstraint (a j₂) (b j₂)) ξ_bar L_K u' v₀ z₀) <
          extendedChiCDF K (rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) := by
      by_cases hcond : j ∈ J_i ∧ j ≠ j₂
      · have hc₂ := (hasFDerivAt_extendedChiCDF_rayExitDist_of_neg hK ξ_bar L_K
          (ha j₂) (hb j₂) v₀ z₀ hj₂_neg).continuousAt
        have hcj := (hasFDerivAt_extendedChiCDF_rayExitDist_of_neg hK ξ_bar L_K
          (ha j) (hb j) v₀ z₀ (mem_insideConstraintSet_iff.1 hcond.1)).continuousAt
        filter_upwards [ContinuousAt.eventually_lt hc₂ hcj (hstrict j hcond.1 hcond.2)] with
          u' hu' _ _
        exact hu'
      · filter_upwards with u' hj hne_j
        exact False.elim (hcond ⟨hj, hne_j⟩)
    have hev_lt_all : ∀ᶠ u' in 𝓝 u, ∀ j : Fin M, j ∈ J_i → j ≠ j₂ →
        extendedChiCDF K (rayExitDist (affineConstraint (a j₂) (b j₂)) ξ_bar L_K u' v₀ z₀) <
          extendedChiCDF K (rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) :=
      eventually_all.2 hev_lt_j
    have hlocal : (fun u' ↦ extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀))
        =ᶠ[𝓝 u] fun u' ↦ extendedChiCDF K
          (rayExitDist (affineConstraint (a j₂) (b j₂)) ξ_bar L_K u' v₀ z₀) := by
      filter_upwards [hev_sets, hev_lt_all] with u' ⟨hJi, _⟩ hlt_all
      congr 1
      rw [modRayExitDist_def, hJi]
      refine le_antisymm ?_ ?_
      · exact iInf₂_le (f := fun j (_ : j ∈ J_i) ↦
          rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) j₂ hj₂_in
      · rw [le_iInf₂_iff]
        intro j hj
        by_cases hjj₂ : j = j₂
        · subst hjj₂; exact le_rfl
        · exact ((strictMono_extendedChiCDF hK).lt_iff_lt.1 (hlt_all j hj hjj₂)).le
    have h_j₂ := hasFDerivAt_extendedChiCDF_rayExitDist_of_neg hK ξ_bar L_K
      (ha j₂) (hb j₂) v₀ z₀ hj₂_neg
    rw [hj₂_eq] at h_j₂
    exact h_j₂.congr_of_eventuallyEq hlocal

/-- **Modified entry-CDF Fréchet differentiability.** Under `1 ≤ K`, `[NeZero M]`, and
single-pair regularity `IsRegularHiSRDPair`, `u' ↦ extendedChiCDF K (modRayEntryDist ...)` is
Fréchet differentiable at `u` with derivative matching the `j₁ = modEntryIdx` term in
`\eqref{Eq:GradDis}`. -/
theorem hasFDerivAt_extendedChiCDF_modRayEntryDist {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    {a : Fin M → U → H →L[ℝ] ℝ} {b : Fin M → U → ℝ}
    {da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)} {db : Fin M → U →L[ℝ] ℝ}
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {u : U}
    (ha : ∀ j : Fin M, HasFDerivAt (a j) (da j) u)
    (hb : ∀ j : Fin M, HasFDerivAt (b j) (db j) u)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (h_reg : IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀) :
    let r_in := modRayEntryDist a b ξ_bar L_K u v₀ z₀
    let j₁ := modEntryIdx a b ξ_bar L_K u v₀ z₀
    HasFDerivAt (fun u' ↦ extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))
      (if 0 < r_in then
        -(extendedChiDensity K r_in / a j₁ u (L_K v₀.1)) •
          affineConstraintFDeriv (da j₁) (db j₁) (ξ_bar + z₀ + r_in.toReal • L_K v₀.1)
      else 0) u := by
  intro r_in j₁
  have h_reg' := (isRegularHiSRDPair_iff).1 h_reg
  have h_ne : ∀ j : Fin M, affineConstraint (a j) (b j) u (ξ_bar + z₀) ≠ 0 :=
    (union_inside_outside_eq_univ_iff a b ξ_bar u z₀).1 h_reg'.1
  have hev_sets := eventually_constraintSets_eq ξ_bar ha hb z₀ h_ne
  set J_o := outsideConstraintSet a b ξ_bar u z₀
  by_cases hzero : r_in = 0
  · rw [ite_eq_right_iff.mpr fun hpos ↦ False.elim ((hpos.ne' hzero).elim)]
    have hJo_empty : J_o = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj ↦ ?_
      have hj_pos : 0 < affineConstraint (a j) (b j) u (ξ_bar + z₀) :=
        mem_outsideConstraintSet_iff.1 hj
      have hle : rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ ≤ 0 := by
        rw [show (0 : ℝ≥0∞) = r_in from hzero.symm,
          show r_in = modRayEntryDist a b ξ_bar L_K u v₀ z₀ from rfl, modRayEntryDist_def]
        exact le_iSup₂ (f := fun k (_ : k ∈ J_o) ↦
          rayEntryDist (affineConstraint (a k) (b k)) ξ_bar L_K u v₀ z₀) j hj
      rw [rayEntryDist_affineConstraint_of_pos (a j) (b j) ξ_bar L_K u v₀ z₀ hj_pos] at hle
      split_ifs at hle with hs
      · have hpos : 0 < ENNReal.ofReal
            (-affineConstraint (a j) (b j) u (ξ_bar + z₀) / a j u (L_K v₀.1)) :=
          ENNReal.ofReal_pos.2 (div_pos_of_neg_of_neg (neg_lt_zero.2 hj_pos) hs)
        exact hpos.not_ge hle
      · exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.1 hle)
    have hconst : (fun u' ↦ extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))
        =ᶠ[𝓝 u] fun _ ↦ extendedChiCDF K 0 := by
      filter_upwards [hev_sets] with u' ⟨_, hJo⟩
      rw [modRayEntryDist_def, hJo, hJo_empty, iSup_emptyset, bot_eq_zero]
    exact (hasFDerivAt_const (extendedChiCDF K 0) u).congr_of_eventuallyEq hconst
  · have hpos : 0 < r_in := pos_iff_ne_zero.2 hzero
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos)]
    obtain ⟨hj₁_out, hj₁_eq⟩ := modEntryIdx_spec a b ξ_bar L_K u v₀ z₀ hpos
    have hj₁_pos : 0 < affineConstraint (a j₁) (b j₁) u (ξ_bar + z₀) :=
      mem_outsideConstraintSet_iff.1 hj₁_out
    by_cases htop : r_in = ⊤
    · rw [htop, extendedChiDensity_top, zero_div, neg_zero, zero_smul]
      have h_j₁ := hasFDerivAt_extendedChiCDF_rayEntryDist_of_pos hK ξ_bar L_K
        (ha j₁) (hb j₁) v₀ z₀ hj₁_pos
      have h_j₁_top : HasFDerivAt (fun u' ↦ extendedChiCDF K
          (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u' v₀ z₀))
          (0 : U →L[ℝ] ℝ) u := by
        have hc := h_j₁
        change HasFDerivAt (fun u' ↦ extendedChiCDF K
            (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u' v₀ z₀))
          (-(extendedChiDensity K (rayEntryDist (affineConstraint (a j₁) (b j₁))
            ξ_bar L_K u v₀ z₀) / a j₁ u (L_K v₀.1)) •
            affineConstraintFDeriv (da j₁) (db j₁) (ξ_bar + z₀ + (rayEntryDist
              (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u v₀ z₀).toReal • L_K v₀.1)) u at hc
        rw [hj₁_eq, show modRayEntryDist a b ξ_bar L_K u v₀ z₀ = r_in from rfl, htop,
          extendedChiDensity_top, zero_div, neg_zero, zero_smul] at hc
        exact hc
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hlo := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 h_j₁_top) hε
      filter_upwards [hev_sets, hlo] with u' ⟨_, hJo⟩ hu'
      have hfu : extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u v₀ z₀) = 1 := by
        change extendedChiCDF K r_in = 1; rw [htop, extendedChiCDF_top]
      have hfj₁ : extendedChiCDF K
          (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u v₀ z₀) = 1 := by
        rw [hj₁_eq, show modRayEntryDist a b ξ_bar L_K u v₀ z₀ = r_in from rfl, htop,
          extendedChiCDF_top]
      rw [hfj₁, zero_apply, sub_zero, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 (extendedChiCDF_le_one K _)), neg_sub] at hu'
      rw [hfu, zero_apply, sub_zero, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 (extendedChiCDF_le_one K _)), neg_sub]
      have hle_dist : rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u' v₀ z₀ ≤
          modRayEntryDist a b ξ_bar L_K u' v₀ z₀ := by
        rw [modRayEntryDist_def, hJo]
        exact le_iSup₂ (f := fun j (_ : j ∈ J_o) ↦
          rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) j₁ hj₁_out
      have hle_cdf := monotone_extendedChiCDF K hle_dist
      linarith
    · have hlt : r_in < ⊤ := lt_top_iff_ne_top.2 htop
      have huniq := h_reg'.2.2.1 ⟨hpos, hlt⟩
      let S_att : Set (Fin M) :=
        {j ∈ J_o | r_in = rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀}
      have hj₁_att : j₁ ∈ S_att := ⟨hj₁_out, hj₁_eq.symm⟩
      have hstrict (j : Fin M) (hj : j ∈ J_o) (hne_j : j ≠ j₁) :
          extendedChiCDF K (rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀) <
            extendedChiCDF K (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u v₀ z₀) := by
        refine strictMono_extendedChiCDF hK ?_
        rw [hj₁_eq]
        have hle : rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u v₀ z₀ ≤ r_in := by
          rw [show r_in = modRayEntryDist a b ξ_bar L_K u v₀ z₀ from rfl, modRayEntryDist_def]
          exact le_iSup₂ (f := fun k (_ : k ∈ J_o) ↦
            rayEntryDist (affineConstraint (a k) (b k)) ξ_bar L_K u v₀ z₀) j hj
        refine lt_of_le_of_ne hle fun heq ↦ hne_j ?_
        have hj_att : j ∈ S_att := ⟨hj, heq.symm⟩
        have hcard_le : ({j, j₁} : Set (Fin M)).ncard ≤ S_att.ncard :=
          Set.ncard_le_ncard (Set.pair_subset hj_att hj₁_att) (Set.toFinite S_att)
        by_contra hne_pair
        rw [Set.ncard_pair hne_pair, huniq] at hcard_le
        omega
      have hev_lt_j (j : Fin M) : ∀ᶠ u' in 𝓝 u, j ∈ J_o → j ≠ j₁ →
          extendedChiCDF K (rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) <
            extendedChiCDF K
              (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u' v₀ z₀) := by
        by_cases hcond : j ∈ J_o ∧ j ≠ j₁
        · have hcj := (hasFDerivAt_extendedChiCDF_rayEntryDist_of_pos hK ξ_bar L_K
            (ha j) (hb j) v₀ z₀ (mem_outsideConstraintSet_iff.1 hcond.1)).continuousAt
          have hc₁ := (hasFDerivAt_extendedChiCDF_rayEntryDist_of_pos hK ξ_bar L_K
            (ha j₁) (hb j₁) v₀ z₀ hj₁_pos).continuousAt
          filter_upwards [ContinuousAt.eventually_lt hcj hc₁ (hstrict j hcond.1 hcond.2)] with
            u' hu' _ _
          exact hu'
        · filter_upwards with u' hj hne_j
          exact False.elim (hcond ⟨hj, hne_j⟩)
      have hev_lt_all : ∀ᶠ u' in 𝓝 u, ∀ j : Fin M, j ∈ J_o → j ≠ j₁ →
          extendedChiCDF K (rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) <
            extendedChiCDF K
              (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u' v₀ z₀) :=
        eventually_all.2 hev_lt_j
      have hlocal : (fun u' ↦ extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))
          =ᶠ[𝓝 u] fun u' ↦ extendedChiCDF K
            (rayEntryDist (affineConstraint (a j₁) (b j₁)) ξ_bar L_K u' v₀ z₀) := by
        filter_upwards [hev_sets, hev_lt_all] with u' ⟨_, hJo⟩ hlt_all
        congr 1
        rw [modRayEntryDist_def, hJo]
        refine le_antisymm ?_ ?_
        · rw [iSup₂_le_iff]
          intro j hj
          by_cases hjj₁ : j = j₁
          · subst hjj₁; exact le_rfl
          · exact ((strictMono_extendedChiCDF hK).lt_iff_lt.1 (hlt_all j hj hjj₁)).le
        · exact le_iSup₂ (f := fun j (_ : j ∈ J_o) ↦
            rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u' v₀ z₀) j₁ hj₁_out
      have h_j₁ := hasFDerivAt_extendedChiCDF_rayEntryDist_of_pos hK ξ_bar L_K
        (ha j₁) (hb j₁) v₀ z₀ hj₁_pos
      rw [hj₁_eq] at h_j₁
      exact h_j₁.congr_of_eventuallyEq hlocal

private lemma hasFDerivAt_max_extendedChiCDF_modRay {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    {a : Fin M → U → H →L[ℝ] ℝ} {b : Fin M → U → ℝ}
    {da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)} {db : Fin M → U →L[ℝ] ℝ}
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {u : U}
    (ha : ∀ j : Fin M, HasFDerivAt (a j) (da j) u)
    (hb : ∀ j : Fin M, HasFDerivAt (b j) (db j) u)
    (v₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z₀ : H)
    (h_reg : IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀) :
    let r_in := modRayEntryDist a b ξ_bar L_K u v₀ z₀
    let r_out := modRayExitDist a b ξ_bar L_K u v₀ z₀
    let j₁ := modEntryIdx a b ξ_bar L_K u v₀ z₀
    let j₂ := modExitIdx a b ξ_bar L_K u v₀ z₀
    let term_out :=
      -(extendedChiDensity K r_out / a j₂ u (L_K v₀.1)) •
        affineConstraintFDeriv (da j₂) (db j₂) (ξ_bar + z₀ + r_out.toReal • L_K v₀.1)
    let term_in :=
      if 0 < r_in then
        (extendedChiDensity K r_in / a j₁ u (L_K v₀.1)) •
          affineConstraintFDeriv (da j₁) (db j₁) (ξ_bar + z₀ + r_in.toReal • L_K v₀.1)
      else 0
    HasFDerivAt (fun u' ↦ max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀) -
      extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀)))
      (if r_in < r_out then term_out + term_in else 0) u := by
  intro r_in r_out j₁ j₂ term_out term_in
  have h_reg' := (isRegularHiSRDPair_iff).1 h_reg
  have hd_out := hasFDerivAt_extendedChiCDF_modRayExitDist hK ξ_bar L_K ha hb v₀ z₀ h_reg
  have hd_in := hasFDerivAt_extendedChiCDF_modRayEntryDist hK ξ_bar L_K ha hb v₀ z₀ h_reg
  have hd_diff := hd_out.sub hd_in
  rcases lt_trichotomy r_in r_out with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
    have hcdf_lt : extendedChiCDF K r_in < extendedChiCDF K r_out :=
      strictMono_extendedChiCDF hK hlt
    have hev_pos : ∀ᶠ u' in 𝓝 u, 0 < extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀) -
        extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀) := by
      filter_upwards
        [ContinuousAt.eventually_lt hd_in.continuousAt hd_out.continuousAt hcdf_lt] with u' hu'
      linarith
    have hlocal : (fun u' ↦ max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀) -
        extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))) =ᶠ[𝓝 u]
        fun u' ↦ extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀) -
          extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀) := by
      filter_upwards [hev_pos] with u' hu'; exact max_eq_right hu'.le
    refine (hd_diff.congr_fderiv ?_).congr_of_eventuallyEq hlocal
    ext du
    simp only [term_out, term_in, r_in, r_out, j₁, j₂, sub_apply, add_apply, smul_apply,
      smul_eq_mul]
    split_ifs <;> simp [sub_eq_add_neg, neg_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h.ne heq)]
    have htop : r_in = ⊤ ∧ r_out = ⊤ := by
      by_contra hnot
      push Not at hnot
      have hfin : r_in < ⊤ ∨ r_out < ⊤ := by
        by_cases hrin_t : r_in = ⊤
        · exact Or.inr (lt_top_iff_ne_top.2 (hnot hrin_t))
        · exact Or.inl (lt_top_iff_ne_top.2 hrin_t)
      exact h_reg'.2.1 hfin heq
    have hd_in_zero : HasFDerivAt
        (fun u' ↦ extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))
        (0 : U →L[ℝ] ℝ) u := by
      have h_in_copy := hd_in
      change HasFDerivAt (fun u' ↦ extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))
        (if 0 < r_in then -(extendedChiDensity K r_in / a j₁ u (L_K v₀.1)) •
          affineConstraintFDeriv (da j₁) (db j₁) (ξ_bar + z₀ + r_in.toReal • L_K v₀.1)
        else 0) u at h_in_copy
      rwa [htop.1, extendedChiDensity_top, zero_div, neg_zero, zero_smul, ite_self] at h_in_copy
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hlo := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hd_in_zero) hε
    filter_upwards [hlo] with u' hu'
    have hfu : max 0 (extendedChiCDF K r_out - extendedChiCDF K r_in) = 0 := by
      rw [htop.1, htop.2, sub_self, max_eq_left le_rfl]
    rw [hfu, zero_apply, sub_zero, sub_zero, Real.norm_of_nonneg (le_max_left _ _)]
    rw [zero_apply, sub_zero, Real.norm_eq_abs,
      show modRayEntryDist a b ξ_bar L_K u v₀ z₀ = r_in from rfl, htop.1, extendedChiCDF_top,
      abs_of_nonpos (sub_nonpos.2 (extendedChiCDF_le_one K _)), neg_sub] at hu'
    have hle_max : max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀) -
        extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀)) ≤
        1 - extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀) :=
      max_le (sub_nonneg.2 (extendedChiCDF_le_one K _))
        (sub_le_sub_right (extendedChiCDF_le_one K _) _)
    exact hle_max.trans hu'
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.not_gt h)]
    have hcdf_lt : extendedChiCDF K r_out < extendedChiCDF K r_in :=
      strictMono_extendedChiCDF hK hgt
    have hconst : (fun u' ↦ max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' v₀ z₀) -
        extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' v₀ z₀))) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [ContinuousAt.eventually_lt hd_out.continuousAt hd_in.continuousAt hcdf_lt] with u' hu'
      exact max_eq_left (sub_nonpos.2 hu'.le)
    exact (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hconst

/-- **Explicit Fréchet derivative of `hiSRDEstimator` (`\eqref{Eq:GradDis}`).** -/
noncomputable def hiSRDEstimatorGrad {K M : ℕ} [NeZero M]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)) (db : Fin M → U →L[ℝ] ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U) : U →L[ℝ] ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N,
    let r_in := modRayEntryDist a b ξ_bar L_K u (v i) (z i)
    let r_out := modRayExitDist a b ξ_bar L_K u (v i) (z i)
    let j₁ := modEntryIdx a b ξ_bar L_K u (v i) (z i)
    let j₂ := modExitIdx a b ξ_bar L_K u (v i) (z i)
    let w_i := L_K (v i).1
    let ξ_i := ξ_bar + z i
    let term_out :=
      -(extendedChiDensity K r_out / a j₂ u w_i) •
        affineConstraintFDeriv (da j₂) (db j₂) (ξ_i + r_out.toReal • w_i)
    let term_in :=
      if 0 < r_in then
        (extendedChiDensity K r_in / a j₁ u w_i) •
          affineConstraintFDeriv (da j₁) (db j₁) (ξ_i + r_in.toReal • w_i)
      else 0
    if r_in < r_out then term_out + term_in else 0

theorem hiSRDEstimatorGrad_def {K M : ℕ} [NeZero M]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ)
    (da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)) (db : Fin M → U →L[ℝ] ℝ)
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) (u : U) :
    hiSRDEstimatorGrad a b da db ξ_bar L_K N v z u =
      (N : ℝ)⁻¹ • ∑ i : Fin N,
        let r_in := modRayEntryDist a b ξ_bar L_K u (v i) (z i)
        let r_out := modRayExitDist a b ξ_bar L_K u (v i) (z i)
        let j₁ := modEntryIdx a b ξ_bar L_K u (v i) (z i)
        let j₂ := modExitIdx a b ξ_bar L_K u (v i) (z i)
        let w_i := L_K (v i).1
        let ξ_i := ξ_bar + z i
        let term_out :=
          -(extendedChiDensity K r_out / a j₂ u w_i) •
            affineConstraintFDeriv (da j₂) (db j₂) (ξ_i + r_out.toReal • w_i)
        let term_in :=
          if 0 < r_in then
            (extendedChiDensity K r_in / a j₁ u w_i) •
              affineConstraintFDeriv (da j₁) (db j₁) (ξ_i + r_in.toReal • w_i)
          else 0
        if r_in < r_out then term_out + term_in else 0 := by rfl

/-- **Proposition 3.3 (`\label{Prop:differentiability}`, `\eqref{Eq:GradDis}`).**
When `1 ≤ K`, `[NeZero M]`, `a j` and `b j` are Fréchet differentiable at `u` for all `j`, and
`IsRegularHiSRDSample a b ξ_bar L_K N v z u` holds, `hiSRDEstimator (maxAffineConstraint a b)` is
Fréchet differentiable at `u` with Fréchet derivative
`hiSRDEstimatorGrad a b da db ξ_bar L_K N v z u`. -/
theorem hasFDerivAt_hiSRDEstimator {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    {a : Fin M → U → H →L[ℝ] ℝ} {b : Fin M → U → ℝ}
    {da : Fin M → U →L[ℝ] (H →L[ℝ] ℝ)} {db : Fin M → U →L[ℝ] ℝ}
    (ξ_bar : H) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (z : Fin N → H) {u : U}
    (ha : ∀ j : Fin M, HasFDerivAt (a j) (da j) u)
    (hb : ∀ j : Fin M, HasFDerivAt (b j) (db j) u)
    (h_reg : IsRegularHiSRDSample a b ξ_bar L_K N v z u) :
    HasFDerivAt (hiSRDEstimator (maxAffineConstraint a b) ξ_bar L_K N v z)
      (hiSRDEstimatorGrad a b da db ξ_bar L_K N v z u) u := by
  have h_reg' := (isRegularHiSRDSample_iff).1 h_reg
  have hev_sets : ∀ᶠ u' in 𝓝 u, ∀ i : Fin N,
      insideConstraintSet a b ξ_bar u' (z i) = insideConstraintSet a b ξ_bar u (z i) ∧
      outsideConstraintSet a b ξ_bar u' (z i) = outsideConstraintSet a b ξ_bar u (z i) :=
    eventually_all.2 fun i ↦ eventually_constraintSets_eq ξ_bar ha hb (z i)
      ((union_inside_outside_eq_univ_iff a b ξ_bar u (z i)).1
        ((isRegularHiSRDPair_iff).1 (h_reg' i)).1)
  have hlocal : hiSRDEstimator (maxAffineConstraint a b) ξ_bar L_K N v z =ᶠ[𝓝 u]
      fun u' ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' (v i) (z i)) -
          extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' (v i) (z i))) := by
    filter_upwards [hev_sets] with u' hall
    refine hiSRDEstimator_maxAffine_eq_mod a b ξ_bar L_K N v z u' fun i ↦ ?_
    rw [← union_inside_outside_eq_univ_iff, (hall i).1, (hall i).2]
    exact ((isRegularHiSRDPair_iff).1 (h_reg' i)).1
  have hsum : HasFDerivAt
      (fun u' ↦ ∑ i : Fin N, max 0 (extendedChiCDF K (modRayExitDist a b ξ_bar L_K u' (v i) (z i)) -
        extendedChiCDF K (modRayEntryDist a b ξ_bar L_K u' (v i) (z i))))
      (∑ i : Fin N,
        let r_in := modRayEntryDist a b ξ_bar L_K u (v i) (z i)
        let r_out := modRayExitDist a b ξ_bar L_K u (v i) (z i)
        let j₁ := modEntryIdx a b ξ_bar L_K u (v i) (z i)
        let j₂ := modExitIdx a b ξ_bar L_K u (v i) (z i)
        let w_i := L_K (v i).1
        let ξ_i := ξ_bar + z i
        let term_out :=
          -(extendedChiDensity K r_out / a j₂ u w_i) •
            affineConstraintFDeriv (da j₂) (db j₂) (ξ_i + r_out.toReal • w_i)
        let term_in :=
          if 0 < r_in then
            (extendedChiDensity K r_in / a j₁ u w_i) •
              affineConstraintFDeriv (da j₁) (db j₁) (ξ_i + r_in.toReal • w_i)
          else 0
        if r_in < r_out then term_out + term_in else 0) u :=
    HasFDerivAt.fun_sum fun i _ ↦
      hasFDerivAt_max_extendedChiCDF_modRay hK ξ_bar L_K ha hb (v i) (z i) (h_reg' i)
  exact (hsum.const_smul (N : ℝ)⁻¹).congr_of_eventuallyEq hlocal

end Differentiability

/-! ### 2. Almost-Sure Sample Regularity under R2CQ (Proposition 3.4) -/

section R2CQ

variable {U H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma measurable_rayEntryDist_affine {K : ℕ} [MeasurableSpace H] [BorelSpace H]
    (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      rayEntryDist (affineConstraint a b) ξ_bar L_K u p.1 p.2) := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ affineConstraint a b u (ξ_bar + p.2)
  let s : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ := fun p ↦ a u (L_K p.1.1)
  have hg : Measurable g :=
    ((continuous_affineConstraint a b u).comp (continuous_const.add continuous_snd)).measurable
  have hs : Measurable s :=
    ((a u).continuous.comp (L_K.continuous.comp
      (continuous_subtype_val.comp continuous_fst))).measurable
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      rayEntryDist (affineConstraint a b) ξ_bar L_K u p.1 p.2) =
      fun p ↦ if 0 < g p then (if s p < 0 then ENNReal.ofReal (-g p / s p) else ⊤) else 0 := by
    ext p
    rcases lt_trichotomy (g p) 0 with hlt | heq0 | hgt
    · rw [rayEntryDist_affineConstraint_of_neg a b ξ_bar L_K u p.1 p.2 hlt,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hlt.not_gt h)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (heq0.not_gt h), rayEntryDist_def]
      refine le_antisymm (sInf_le ⟨ENNReal.zero_ne_top, ?_⟩) zero_le
      rw [affineConstraint_ray_eval]; change g p + (0 : ℝ≥0∞).toReal * s p ≤ 0
      simp [heq0]
    · rw [rayEntryDist_affineConstraint_of_pos a b ξ_bar L_K u p.1 p.2 hgt,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const hg)
    (Measurable.ite (measurableSet_lt hs measurable_const)
      (ENNReal.measurable_ofReal.comp (hg.neg.div hs)) measurable_const)
    measurable_const

private lemma measurable_rayExitDist_affine {K : ℕ} [MeasurableSpace H] [BorelSpace H]
    (a : U → H →L[ℝ] ℝ) (b : U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      rayExitDist (affineConstraint a b) ξ_bar L_K u p.1 p.2) := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ affineConstraint a b u (ξ_bar + p.2)
  let s : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ := fun p ↦ a u (L_K p.1.1)
  have hg : Measurable g :=
    ((continuous_affineConstraint a b u).comp (continuous_const.add continuous_snd)).measurable
  have hs : Measurable s :=
    ((a u).continuous.comp (L_K.continuous.comp
      (continuous_subtype_val.comp continuous_fst))).measurable
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      rayExitDist (affineConstraint a b) ξ_bar L_K u p.1 p.2) =
      fun p ↦ if g p < 0 then (if 0 < s p then ENNReal.ofReal (-g p / s p) else ⊤)
        else if g p = 0 then (if s p ≤ 0 then ⊤ else 0)
        else (if s p < 0 then ⊤ else 0) := by
    ext p
    rcases lt_trichotomy (g p) 0 with hlt | heq0 | hgt
    · rw [rayExitDist_affineConstraint_of_neg a b ξ_bar L_K u p.1 p.2 hlt,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (heq0.not_lt h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h heq0), rayExitDist_def]
      split_ifs with hs_le
      · refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
        have hmem : (n : ℝ≥0∞) ∈
            {t : ℝ≥0∞ | t ≠ ⊤ ∧
              affineConstraint a b u (ξ_bar + p.2 + t.toReal • L_K p.1.1) ≤ 0} := by
          refine ⟨ENNReal.natCast_ne_top n, ?_⟩
          rw [affineConstraint_ray_eval, ENNReal.toReal_natCast]
          change g p + (n : ℝ) * s p ≤ 0
          rw [heq0, zero_add]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hs_le
        calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
          _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn.le
          _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
          _ ≤ sSup _ := le_sSup hmem
      · push Not at hs_le
        refine le_antisymm (sSup_le fun t ht ↦ ?_) zero_le
        have hle0 : g p + t.toReal * s p ≤ 0 := by
          have ht2 := ht.2
          rw [affineConstraint_ray_eval] at ht2
          exact ht2
        rw [heq0, zero_add] at hle0
        have ht0 : t.toReal = 0 := le_antisymm
          ((mul_nonpos_iff.1 hle0).resolve_left (fun h ↦ hs_le.not_ge h.2)).1
          ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_toReal ht.1, ht0, ENNReal.ofReal_zero]
    · rw [rayExitDist_affineConstraint_of_pos a b ξ_bar L_K u p.1 p.2 hgt,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.not_gt h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.ne' h)]
  rw [heq]
  exact Measurable.ite (measurableSet_lt hg measurable_const)
    (Measurable.ite (measurableSet_lt measurable_const hs)
      (ENNReal.measurable_ofReal.comp (hg.neg.div hs)) measurable_const)
    (Measurable.ite (measurableSet_eq_fun hg measurable_const)
      (Measurable.ite (measurableSet_le hs measurable_const) measurable_const measurable_const)
      (Measurable.ite (measurableSet_lt hs measurable_const) measurable_const measurable_const))

private lemma measurable_finset_sup_ennreal {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup fun i ↦ f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ (insert a s).sup fun i ↦ f i x) =
        fun x ↦ max (f a x) (s.sup fun i ↦ f i x) := by
      ext x; rw [Finset.sup_insert]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_finset_inf_ennreal {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.inf fun i ↦ f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ (insert a s).inf fun i ↦ f i x) =
        fun x ↦ min (f a x) (s.inf fun i ↦ f i x) := by
      ext x; rw [Finset.inf_insert]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_modRayEntryDist {K M : ℕ} [MeasurableSpace H] [BorelSpace H]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      modRayEntryDist a b ξ_bar L_K u p.1 p.2) := by
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      modRayEntryDist a b ξ_bar L_K u p.1 p.2) =
      fun p ↦ Finset.univ.sup fun j : Fin M ↦
        if 0 < affineConstraint (a j) (b j) u (ξ_bar + p.2) then
          rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2
        else 0 := by
    ext p
    rw [modRayEntryDist_def, Finset.sup_eq_iSup]
    refine iSup_congr fun j ↦ ?_
    by_cases hj : 0 < affineConstraint (a j) (b j) u (ξ_bar + p.2)
    · have hj_mem : j ∈ outsideConstraintSet a b ξ_bar u p.2 :=
        mem_outsideConstraintSet_iff.2 hj
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj), iSup_pos hj_mem]
      simp
    · have hj_nmem : j ∉ outsideConstraintSet a b ξ_bar u p.2 :=
        fun h ↦ hj (mem_outsideConstraintSet_iff.1 h)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), iSup_neg hj_nmem, bot_eq_zero]
      simp
  rw [heq]
  refine measurable_finset_sup_ennreal Finset.univ _ fun j _ ↦ ?_
  have hg : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      affineConstraint (a j) (b j) u (ξ_bar + p.2)) :=
    ((continuous_affineConstraint (a j) (b j) u).comp
      (continuous_const.add continuous_snd)).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hg)
    (measurable_rayEntryDist_affine (a j) (b j) ξ_bar L_K u) measurable_const

private lemma measurable_modRayExitDist {K M : ℕ} [MeasurableSpace H] [BorelSpace H]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      modRayExitDist a b ξ_bar L_K u p.1 p.2) := by
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      modRayExitDist a b ξ_bar L_K u p.1 p.2) =
      fun p ↦ Finset.univ.inf fun j : Fin M ↦
        if affineConstraint (a j) (b j) u (ξ_bar + p.2) < 0 then
          rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2
        else ⊤ := by
    ext p
    rw [modRayExitDist_def, Finset.inf_eq_iInf]
    refine iInf_congr fun j ↦ ?_
    by_cases hj : affineConstraint (a j) (b j) u (ξ_bar + p.2) < 0
    · have hj_mem : j ∈ insideConstraintSet a b ξ_bar u p.2 :=
        mem_insideConstraintSet_iff.2 hj
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj), iInf_pos hj_mem]
      simp
    · have hj_nmem : j ∉ insideConstraintSet a b ξ_bar u p.2 :=
        fun h ↦ hj (mem_insideConstraintSet_iff.1 h)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), iInf_neg hj_nmem]
      simp
  rw [heq]
  refine measurable_finset_inf_ennreal Finset.univ _ fun j _ ↦ ?_
  have hg : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      affineConstraint (a j) (b j) u (ξ_bar + p.2)) :=
    ((continuous_affineConstraint (a j) (b j) u).comp
      (continuous_const.add continuous_snd)).measurable
  exact Measurable.ite (measurableSet_lt hg measurable_const)
    (measurable_rayExitDist_affine (a j) (b j) ξ_bar L_K u) measurable_const

private lemma measurableSet_ncard_eq_one {α : Type*} [MeasurableSpace α] {M : ℕ}
    {P : Fin M → α → Prop} (hP : ∀ j : Fin M, MeasurableSet {x | P j x}) :
    MeasurableSet {x : α | {j : Fin M | P j x}.ncard = 1} := by
  have heq : {x : α | {j : Fin M | P j x}.ncard = 1} =
      ⋃ j : Fin M, ({x : α | P j x} ∩
        ⋂ k ∈ (Finset.univ.erase j : Finset (Fin M)), {x : α | ¬ P k x}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    rw [Set.ncard_eq_one]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_, fun k hk hPk ↦ ?_⟩, fun ⟨j, hj, hrest⟩ ↦ ⟨j, ?_⟩⟩
    · have : j ∈ ({j} : Set (Fin M)) := mem_singleton j
      rw [← hj] at this; exact this
    · have : k ∈ ({j} : Set (Fin M)) := by rw [← hj]; exact hPk
      exact hk (mem_singleton_iff.1 this)
    · ext k
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hPk ↦ ?_, fun hkj ↦ hkj ▸ hj⟩
      by_contra hkj
      exact hrest k hkj hPk
  rw [heq]
  refine MeasurableSet.iUnion fun j ↦ (hP j).inter ?_
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.univ.erase j))
    fun k _ ↦ (hP k).compl

private lemma measurableSet_isRegularHiSRDPair {K M : ℕ} [MeasurableSpace H] [BorelSpace H]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) (u : U) :
    MeasurableSet {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
      IsRegularHiSRDPair a b ξ_bar L_K u p.1 p.2} := by
  let g (j : Fin M) : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H → ℝ :=
    fun p ↦ affineConstraint (a j) (b j) u (ξ_bar + p.2)
  have hg (j : Fin M) : Measurable (g j) :=
    ((continuous_affineConstraint (a j) (b j) u).comp
      (continuous_const.add continuous_snd)).measurable
  have hrin : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      modRayEntryDist a b ξ_bar L_K u p.1 p.2) := measurable_modRayEntryDist a b ξ_bar L_K u
  have hrout : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H ↦
      modRayExitDist a b ξ_bar L_K u p.1 p.2) := measurable_modRayExitDist a b ξ_bar L_K u
  have hs1 : MeasurableSet {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
      insideConstraintSet a b ξ_bar u p.2 ∪ outsideConstraintSet a b ξ_bar u p.2 = univ} := by
    have heq : {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
        insideConstraintSet a b ξ_bar u p.2 ∪ outsideConstraintSet a b ξ_bar u p.2 = univ} =
        ⋂ j : Fin M, {p | g j p ≠ 0} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, g]
      exact union_inside_outside_eq_univ_iff a b ξ_bar u p.2
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (measurableSet_eq_fun (hg j) measurable_const).compl
  have hs2 : MeasurableSet {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
      (modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤ ∨
        modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤) →
      modRayEntryDist a b ξ_bar L_K u p.1 p.2 ≠ modRayExitDist a b ξ_bar L_K u p.1 p.2} := by
    have heq : {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
        (modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤ ∨
          modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤) →
        modRayEntryDist a b ξ_bar L_K u p.1 p.2 ≠ modRayExitDist a b ξ_bar L_K u p.1 p.2} =
        (({p | modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤} ∪
          {p | modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤})ᶜ ∪
        {p | modRayEntryDist a b ξ_bar L_K u p.1 p.2 =
          modRayExitDist a b ξ_bar L_K u p.1 p.2}ᶜ) := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; exact imp_iff_not_or
    rw [heq]
    exact ((measurableSet_lt hrin measurable_const).union
      (measurableSet_lt hrout measurable_const)).compl.union
      (measurableSet_eq_fun hrin hrout).compl
  have hs3 : MeasurableSet {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
      (0 < modRayEntryDist a b ξ_bar L_K u p.1 p.2 ∧
        modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤) →
      {j ∈ outsideConstraintSet a b ξ_bar u p.2 |
        modRayEntryDist a b ξ_bar L_K u p.1 p.2 =
          rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} := by
    have heq : {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
        (0 < modRayEntryDist a b ξ_bar L_K u p.1 p.2 ∧
          modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤) →
        {j ∈ outsideConstraintSet a b ξ_bar u p.2 |
          modRayEntryDist a b ξ_bar L_K u p.1 p.2 =
            rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} =
        ({p | 0 < modRayEntryDist a b ξ_bar L_K u p.1 p.2} ∩
          {p | modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤})ᶜ ∪
        {p | {j : Fin M | 0 < g j p ∧ modRayEntryDist a b ξ_bar L_K u p.1 p.2 =
          rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, g,
        mem_outsideConstraintSet_iff]; exact imp_iff_not_or
    rw [heq]
    refine ((measurableSet_lt measurable_const hrin).inter
      (measurableSet_lt hrin measurable_const)).compl.union ?_
    exact measurableSet_ncard_eq_one fun j ↦ (measurableSet_lt measurable_const (hg j)).inter
      (measurableSet_eq_fun hrin (measurable_rayEntryDist_affine (a j) (b j) ξ_bar L_K u))
  have hs4 : MeasurableSet {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
      modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤ →
      {j ∈ insideConstraintSet a b ξ_bar u p.2 |
        modRayExitDist a b ξ_bar L_K u p.1 p.2 =
          rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} := by
    have heq : {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
        modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤ →
        {j ∈ insideConstraintSet a b ξ_bar u p.2 |
          modRayExitDist a b ξ_bar L_K u p.1 p.2 =
            rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} =
        {p | modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤}ᶜ ∪
        {p | {j : Fin M | g j p < 0 ∧ modRayExitDist a b ξ_bar L_K u p.1 p.2 =
          rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, g,
        mem_insideConstraintSet_iff]; exact imp_iff_not_or
    rw [heq]
    refine (measurableSet_lt hrout measurable_const).compl.union ?_
    exact measurableSet_ncard_eq_one fun j ↦ (measurableSet_lt (hg j) measurable_const).inter
      (measurableSet_eq_fun hrout (measurable_rayExitDist_affine (a j) (b j) ξ_bar L_K u))
  have hfull : {p : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × H |
      IsRegularHiSRDPair a b ξ_bar L_K u p.1 p.2} =
      {p | insideConstraintSet a b ξ_bar u p.2 ∪ outsideConstraintSet a b ξ_bar u p.2 = univ} ∩
      ({p | (modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤ ∨
          modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤) →
        modRayEntryDist a b ξ_bar L_K u p.1 p.2 ≠ modRayExitDist a b ξ_bar L_K u p.1 p.2} ∩
      ({p | (0 < modRayEntryDist a b ξ_bar L_K u p.1 p.2 ∧
          modRayEntryDist a b ξ_bar L_K u p.1 p.2 < ⊤) →
        {j ∈ outsideConstraintSet a b ξ_bar u p.2 |
          modRayEntryDist a b ξ_bar L_K u p.1 p.2 =
            rayEntryDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1} ∩
      {p | modRayExitDist a b ξ_bar L_K u p.1 p.2 < ⊤ →
        {j ∈ insideConstraintSet a b ξ_bar u p.2 |
          modRayExitDist a b ξ_bar L_K u p.1 p.2 =
            rayExitDist (affineConstraint (a j) (b j)) ξ_bar L_K u p.1 p.2}.ncard = 1})) := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, isRegularHiSRDPair_iff]
  rw [hfull]
  exact hs1.inter (hs2.inter (hs3.inter hs4))

private lemma uniformSphereMeasure_ker_eq_zero {K : ℕ} (hK : 1 ≤ K)
    {ψ : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ} (hψ : ψ ≠ 0) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin K))
      {v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 | ψ v.1 = 0} = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hK
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp⟩
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin K))).map (sphereDirection e₀) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin K)) :=
    stdGaussian_map_sphereDirection e₀
  have hpre₀ : {v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 | ψ v.1 = 0} =
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 ↦ ψ v.1) ⁻¹' {0} := rfl
  rw [← hmap, Measure.map_apply (measurable_sphereDirection e₀)
    (hpre₀ ▸ (measurableSet_singleton 0).preimage
      (ψ.continuous.comp continuous_subtype_val).measurable)]
  let v_ψ : ℝ≥0 := (‖ψ‖ ^ 2).toNNReal
  have hv_ne : v_ψ ≠ 0 :=
    (Real.toNNReal_pos.2 (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hψ))).ne'
  have : NullSingletonClass (gaussianReal 0 v_ψ) := nullSingletonClass_gaussianReal hv_ne
  have hmap_ψ : (stdGaussian (EuclideanSpace ℝ (Fin K))).map ψ = gaussianReal 0 v_ψ := by
    have hm := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin K))) ψ
    rwa [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hm
  have hker_null : (stdGaussian (EuclideanSpace ℝ (Fin K))) {x | ψ x = 0} = 0 := by
    have hpre : {x : EuclideanSpace ℝ (Fin K) | ψ x = 0} = ψ ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply ψ.continuous.measurable (measurableSet_singleton 0), hmap_ψ]
    exact measure_singleton 0
  refine measure_mono_null (fun x hx ↦ ?_) hker_null
  simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hnorm : ‖x‖ • (sphereDirection e₀ x).1 = x := norm_smul_sphereDirection e₀ x
    calc ψ x = ψ (‖x‖ • (sphereDirection e₀ x).1) := by rw [hnorm]
      _ = ‖x‖ * ψ (sphereDirection e₀ x).1 := by rw [map_smul, smul_eq_mul]
      _ = 0 := by rw [hx, mul_zero]

/-- **Proposition 3.4 (single-sample almost-sure regularity under R2CQ, `\label{Eq:R2CQ}`).**
When `1 ≤ K`, `[NeZero M]`, `g_j(u, ξ_bar) < 0` for all `j` (`\eqref{Eq:neg_gj}`), `μ_R` is a
centered Gaussian measure on `H`, and `SatisfiesPullbackR2CQ a b L_K u` holds,
`IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀` holds for
`((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R)`-almost every `(v₀, z₀)`. -/
theorem ae_isRegularHiSRDPair_of_r2cq {K M : ℕ} (hK : 1 ≤ K) [NeZero M]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {μ_R : Measure H} [IsGaussian μ_R]
    (h_mean : ∫ z : H, z ∂μ_R = 0) (u : U)
    (h_neg : ∀ j : Fin M, affineConstraint (a j) (b j) u ξ_bar < 0)
    (h_r2cq : SatisfiesPullbackR2CQ a b L_K u) :
    ∀ᵐ p ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R),
      IsRegularHiSRDPair a b ξ_bar L_K u p.1 p.2 := by
  have := nontrivial_euclideanSpace_of_one_le hK
  let μ_U := uniformSphereMeasure (EuclideanSpace ℝ (Fin K))
  have hmeas := measurableSet_isRegularHiSRDPair a b ξ_bar L_K u
  have h_r2cq' := (satisfiesPullbackR2CQ_iff).1 h_r2cq
  have hae_z : ∀ᵐ z₀ ∂μ_R, ∀ j : Fin M, affineConstraint (a j) (b j) u (ξ_bar + z₀) ≠ 0 := by
    rw [ae_all_iff]
    intro j
    let ℓ : StrongDual ℝ H := a j u
    let v_j : ℝ≥0 := (Var[ℓ; μ_R]).toNNReal
    have hmean_ℓ : μ_R[ℓ] = 0 := by
      have hint_id : Integrable (id : H → H) μ_R :=
        (IsGaussian.memLp_id μ_R 1 ENNReal.one_ne_top).integrable le_rfl
      rw [ℓ.integral_comp_id_comm hint_id, h_mean, map_zero]
    have hmap_ℓ : μ_R.map ℓ = gaussianReal 0 v_j := by
      have hm := IsGaussian.map_eq_gaussianReal (μ := μ_R) ℓ
      rwa [hmean_ℓ] at hm
    have h_eq_eval (z₀ : H) : affineConstraint (a j) (b j) u (ξ_bar + z₀) = 0 ↔
        ℓ z₀ = -affineConstraint (a j) (b j) u ξ_bar := by
      simp only [affineConstraint_apply, map_add, ℓ]
      constructor <;> intro h <;> linarith
    simp_rw [ne_eq, h_eq_eval]
    rw [ae_iff]
    have hpre : {z₀ : H | ¬ℓ z₀ ≠ -affineConstraint (a j) (b j) u ξ_bar} =
        ℓ ⁻¹' {-affineConstraint (a j) (b j) u ξ_bar} := by ext; simp
    rw [hpre, ← Measure.map_apply ℓ.continuous.measurable (measurableSet_singleton _), hmap_ℓ]
    by_cases hv0 : v_j = 0
    · rw [hv0, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton _),
        indicator_of_notMem]
      simp only [mem_singleton_iff]
      linarith [h_neg j]
    · have : NullSingletonClass (gaussianReal 0 v_j) := nullSingletonClass_gaussianReal hv0
      exact measure_singleton _
  have hae_swap : ∀ᵐ z₀ ∂μ_R, ∀ᵐ v₀ ∂μ_U, IsRegularHiSRDPair a b ξ_bar L_K u v₀ z₀ := by
    refine hae_z.mono fun z₀ hz₀ ↦ ?_
    have hae_pair : ∀ᵐ v₀ ∂μ_U,
        ∀ (i j : Fin M), i ≠ j →
          ¬ ∃ r : ℝ, 0 < r ∧
            affineConstraint (a i) (b i) u (ξ_bar + z₀ + r • L_K v₀.1) = 0 ∧
            affineConstraint (a j) (b j) u (ξ_bar + z₀ + r • L_K v₀.1) = 0 := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ hne ↦ False.elim (hne hij)
      · set g_i₀ := affineConstraint (a i) (b i) u (ξ_bar + z₀)
        set g_j₀ := affineConstraint (a j) (b j) u (ξ_bar + z₀)
        let ψ : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
          g_j₀ • ((a i u).comp L_K) - g_i₀ • ((a j u).comp L_K)
        by_cases h_inter : ∃ ξ : H,
            affineConstraint (a i) (b i) u ξ = 0 ∧ affineConstraint (a j) (b j) u ξ = 0
        · have hli := h_r2cq' hij h_inter
          have hψ_ne : ψ ≠ 0 := by
            intro hψ0
            rw [Fintype.linearIndependent_iff] at hli
            have h0 := hli ![g_j₀, -g_i₀] (by
              simpa [ψ, Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using hψ0) 0
            exact hz₀ j h0
          have hnull : μ_U {v | ψ v.1 = 0} = 0 := uniformSphereMeasure_ker_eq_zero hK hψ_ne
          rw [ae_iff]
          refine measure_mono_null (fun v₀ hv₀ ↦ ?_) hnull
          simp only [mem_ofPred_eq, not_forall, not_not] at hv₀ ⊢
          obtain ⟨_, r, hr_pos, hri, hrj⟩ := hv₀
          rw [affineConstraint_ray_eval] at hri hrj
          simp only [ψ, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
            g_i₀, g_j₀]
          have h1 : r * a i u (L_K v₀.1) = -affineConstraint (a i) (b i) u (ξ_bar + z₀) := by
            linarith
          have h2 : r * a j u (L_K v₀.1) = -affineConstraint (a j) (b j) u (ξ_bar + z₀) := by
            linarith
          apply mul_left_cancel₀ hr_pos.ne'
          calc r * (affineConstraint (a j) (b j) u (ξ_bar + z₀) * a i u (L_K v₀.1) -
                  affineConstraint (a i) (b i) u (ξ_bar + z₀) * a j u (L_K v₀.1))
              = affineConstraint (a j) (b j) u (ξ_bar + z₀) * (r * a i u (L_K v₀.1)) -
                  affineConstraint (a i) (b i) u (ξ_bar + z₀) * (r * a j u (L_K v₀.1)) := by ring
            _ = 0 := by rw [h1, h2]; ring
            _ = r * 0 := (mul_zero r).symm
        · refine ae_of_all _ fun v₀ _ ⟨r, _, hri, hrj⟩ ↦
            h_inter ⟨ξ_bar + z₀ + r • L_K v₀.1, hri, hrj⟩
    refine hae_pair.mono fun v₀ hno_hit ↦ ?_
    rw [isRegularHiSRDPair_iff]
    refine ⟨(union_inside_outside_eq_univ_iff a b ξ_bar u z₀).2 hz₀, ?_, ?_, ?_⟩
    · intro hfin heq
      set r₀ := modRayEntryDist a b ξ_bar L_K u v₀ z₀
      have hr₀_lt : r₀ < ⊤ := by
        rcases hfin with h1 | h2
        · exact h1
        · rwa [heq]
      have hr₀_pos : 0 < r₀ := by
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        have hout0 : modRayExitDist a b ξ_bar L_K u v₀ z₀ = 0 := heq.symm.trans h0
        have hout_lt : modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤ := by
          rw [hout0]; exact ENNReal.zero_lt_top
        obtain ⟨hj₂_in, hj₂_eq⟩ := modExitIdx_spec a b ξ_bar L_K u v₀ z₀ hout_lt
        have hj₂_neg : affineConstraint (a (modExitIdx a b ξ_bar L_K u v₀ z₀))
            (b (modExitIdx a b ξ_bar L_K u v₀ z₀)) u (ξ_bar + z₀) < 0 :=
          mem_insideConstraintSet_iff.1 hj₂_in
        rw [hout0, rayExitDist_affineConstraint_of_neg _ _ _ _ _ _ _ hj₂_neg] at hj₂_eq
        split_ifs at hj₂_eq with hs
        · have hpos := ENNReal.ofReal_pos.2 (div_pos (neg_pos.2 hj₂_neg) hs)
          exact hpos.ne' hj₂_eq
        · exact ENNReal.top_ne_zero hj₂_eq
      set j₁ := modEntryIdx a b ξ_bar L_K u v₀ z₀
      obtain ⟨hj₁_out, hj₁_eq⟩ := modEntryIdx_spec a b ξ_bar L_K u v₀ z₀ hr₀_pos
      have hj₁_pos : 0 < affineConstraint (a j₁) (b j₁) u (ξ_bar + z₀) :=
        mem_outsideConstraintSet_iff.1 hj₁_out
      have hrout_lt : modRayExitDist a b ξ_bar L_K u v₀ z₀ < ⊤ := by
        rw [← heq]; exact hr₀_lt
      set j₂ := modExitIdx a b ξ_bar L_K u v₀ z₀
      obtain ⟨hj₂_in, hj₂_eq⟩ := modExitIdx_spec a b ξ_bar L_K u v₀ z₀ hrout_lt
      have hj₂_neg : affineConstraint (a j₂) (b j₂) u (ξ_bar + z₀) < 0 :=
        mem_insideConstraintSet_iff.1 hj₂_in
      have hij_ne : j₁ ≠ j₂ := fun h_id ↦
        (lt_asymm (h_id ▸ hj₁_pos) hj₂_neg)
      have hj₁_val := hj₁_eq
      rw [rayEntryDist_affineConstraint_of_pos _ _ _ _ _ _ _ hj₁_pos] at hj₁_val
      split_ifs at hj₁_val with hs₁
      swap; · exact hr₀_lt.ne hj₁_val.symm
      have hj₂_val := hj₂_eq
      rw [rayExitDist_affineConstraint_of_neg _ _ _ _ _ _ _ hj₂_neg] at hj₂_val
      split_ifs at hj₂_val with hs₂
      swap; · exact hrout_lt.ne hj₂_val.symm
      have hr_toReal : r₀.toReal =
          -affineConstraint (a j₁) (b j₁) u (ξ_bar + z₀) / a j₁ u (L_K v₀.1) := by
        change (modRayEntryDist a b ξ_bar L_K u v₀ z₀).toReal = _
        rw [← hj₁_val,
          ENNReal.toReal_ofReal (div_nonneg_of_nonpos (neg_nonpos_of_nonneg hj₁_pos.le) hs₁.le)]
      have hr_toReal₂ : r₀.toReal =
          -affineConstraint (a j₂) (b j₂) u (ξ_bar + z₀) / a j₂ u (L_K v₀.1) := by
        rw [heq, ← hj₂_val,
          ENNReal.toReal_ofReal (div_nonneg (neg_nonneg.2 hj₂_neg.le) hs₂.le)]
      refine hno_hit j₁ j₂ hij_ne ⟨r₀.toReal, (ENNReal.toReal_pos hr₀_pos.ne' hr₀_lt.ne), ?_, ?_⟩
      · rw [affineConstraint_ray_eval, hr_toReal, div_mul_cancel₀ _ hs₁.ne]; ring
      · rw [affineConstraint_ray_eval, hr_toReal₂, div_mul_cancel₀ _ hs₂.ne']; ring
    · rintro ⟨hpos, hlt⟩
      set j₁ := modEntryIdx a b ξ_bar L_K u v₀ z₀
      obtain ⟨hj₁_out, hj₁_eq⟩ := modEntryIdx_spec a b ξ_bar L_K u v₀ z₀ hpos
      have hj₁_pos : 0 < affineConstraint (a j₁) (b j₁) u (ξ_bar + z₀) :=
        mem_outsideConstraintSet_iff.1 hj₁_out
      rw [Set.ncard_eq_one]
      refine ⟨j₁, ?_⟩
      ext j
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hj_out, hj_eq⟩ ↦ ?_, fun h_id ↦ h_id ▸ ⟨hj₁_out, hj₁_eq.symm⟩⟩
      by_contra hne
      have hj_pos : 0 < affineConstraint (a j) (b j) u (ξ_bar + z₀) :=
        mem_outsideConstraintSet_iff.1 hj_out
      have hj₁_val := hj₁_eq
      rw [rayEntryDist_affineConstraint_of_pos _ _ _ _ _ _ _ hj₁_pos] at hj₁_val
      split_ifs at hj₁_val with hs₁
      swap; · exact hlt.ne hj₁_val.symm
      have hj_val := hj_eq.symm
      rw [rayEntryDist_affineConstraint_of_pos _ _ _ _ _ _ _ hj_pos] at hj_val
      split_ifs at hj_val with hs
      swap; · exact hlt.ne hj_val.symm
      set r₀ := modRayEntryDist a b ξ_bar L_K u v₀ z₀
      have hr₁ : r₀.toReal =
          -affineConstraint (a j₁) (b j₁) u (ξ_bar + z₀) / a j₁ u (L_K v₀.1) := by
        rw [← hj₁_val,
          ENNReal.toReal_ofReal (div_nonneg_of_nonpos (neg_nonpos_of_nonneg hj₁_pos.le) hs₁.le)]
      have hr₂ : r₀.toReal =
          -affineConstraint (a j) (b j) u (ξ_bar + z₀) / a j u (L_K v₀.1) := by
        rw [← hj_val,
          ENNReal.toReal_ofReal (div_nonneg_of_nonpos (neg_nonpos_of_nonneg hj_pos.le) hs.le)]
      refine hno_hit j₁ j (Ne.symm hne) ⟨r₀.toReal, ENNReal.toReal_pos hpos.ne' hlt.ne, ?_, ?_⟩
      · rw [affineConstraint_ray_eval, hr₁, div_mul_cancel₀ _ hs₁.ne]; ring
      · rw [affineConstraint_ray_eval, hr₂, div_mul_cancel₀ _ hs.ne]; ring
    · intro hlt
      set j₂ := modExitIdx a b ξ_bar L_K u v₀ z₀
      obtain ⟨hj₂_in, hj₂_eq⟩ := modExitIdx_spec a b ξ_bar L_K u v₀ z₀ hlt
      have hj₂_neg : affineConstraint (a j₂) (b j₂) u (ξ_bar + z₀) < 0 :=
        mem_insideConstraintSet_iff.1 hj₂_in
      rw [Set.ncard_eq_one]
      refine ⟨j₂, ?_⟩
      ext j
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hj_in, hj_eq⟩ ↦ ?_, fun h_id ↦ h_id ▸ ⟨hj₂_in, hj₂_eq.symm⟩⟩
      by_contra hne
      have hj_neg : affineConstraint (a j) (b j) u (ξ_bar + z₀) < 0 :=
        mem_insideConstraintSet_iff.1 hj_in
      have hj₂_val := hj₂_eq
      rw [rayExitDist_affineConstraint_of_neg _ _ _ _ _ _ _ hj₂_neg] at hj₂_val
      split_ifs at hj₂_val with hs₂
      swap; · exact hlt.ne hj₂_val.symm
      have hj_val := hj_eq.symm
      rw [rayExitDist_affineConstraint_of_neg _ _ _ _ _ _ _ hj_neg] at hj_val
      split_ifs at hj_val with hs
      swap; · exact hlt.ne hj_val.symm
      set r₀ := modRayExitDist a b ξ_bar L_K u v₀ z₀
      have hr₁ : r₀.toReal =
          -affineConstraint (a j₂) (b j₂) u (ξ_bar + z₀) / a j₂ u (L_K v₀.1) := by
        rw [← hj₂_val, ENNReal.toReal_ofReal (div_nonneg (neg_nonneg.2 hj₂_neg.le) hs₂.le)]
      have hr₂ : r₀.toReal =
          -affineConstraint (a j) (b j) u (ξ_bar + z₀) / a j u (L_K v₀.1) := by
        rw [← hj_val, ENNReal.toReal_ofReal (div_nonneg (neg_nonneg.2 hj_neg.le) hs.le)]
      have hr₀_pos : 0 < r₀ := by
        rw [← hj₂_val]
        exact ENNReal.ofReal_pos.2 (div_pos (neg_pos.2 hj₂_neg) hs₂)
      refine hno_hit j₂ j (Ne.symm hne) ⟨r₀.toReal, ENNReal.toReal_pos hr₀_pos.ne' hlt.ne, ?_, ?_⟩
      · rw [affineConstraint_ray_eval, hr₁, div_mul_cancel₀ _ hs₂.ne']; ring
      · rw [affineConstraint_ray_eval, hr₂, div_mul_cancel₀ _ hs.ne']; ring
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  exact (Measure.ae_ae_comm hmeas).2 hae_swap

/-- **Proposition 3.4 (`\label{Eq:R2CQ}`): Almost-sure sample regularity under R2CQ.**
When `1 ≤ K`, `[NeZero M]`, `g_j(u, ξ_bar) < 0` for all `j` (`\eqref{Eq:neg_gj}`), `μ_R` is a
centered Gaussian measure on `H`, `SatisfiesPullbackR2CQ a b L_K u` holds, and each sample pair
`(v i, z i)` has joint law `(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R`,
`IsRegularHiSRDSample a b ξ_bar L_K N (fun i ↦ v i ω) (fun i ↦ z i ω) u` holds for `P`-almost
every `ω`. -/
theorem ae_isRegularHiSRDSample_of_r2cq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K M : ℕ} (hK : 1 ≤ K) [NeZero M] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (a : Fin M → U → H →L[ℝ] ℝ) (b : Fin M → U → ℝ) (ξ_bar : H)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H) {μ_R : Measure H} [IsGaussian μ_R]
    (h_mean : ∫ z : H, z ∂μ_R = 0) (u : U)
    (h_neg : ∀ j : Fin M, affineConstraint (a j) (b j) u ξ_bar < 0)
    (h_r2cq : SatisfiesPullbackR2CQ a b L_K u)
    {v : Fin N → Ω → sphere (0 : EuclideanSpace ℝ (Fin K)) 1} {z : Fin N → Ω → H}
    (h_law : ∀ i : Fin N, HasLaw (fun ω ↦ (v i ω, z i ω))
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod μ_R) P) :
    ∀ᵐ ω ∂P, IsRegularHiSRDSample a b ξ_bar L_K N (fun i ↦ v i ω) (fun i ↦ z i ω) u := by
  have hae := ae_isRegularHiSRDPair_of_r2cq hK a b ξ_bar L_K h_mean u h_neg h_r2cq
  simp_rw [isRegularHiSRDSample_iff]
  rw [ae_all_iff]
  intro i
  exact (h_law i).ae_iff
    (measurable_mem.2 (measurableSet_isRegularHiSRDPair a b ξ_bar L_K u)) |>.2 hae

end R2CQ

end Papers.arxiv_2603_19907
