module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.GeneralConsequences

/-!
# Maximal Admissible Size of the Terminal Angular Cutoff (`prop:maximal-cutoff-general`)

This module formalizes Section 3.3 (`30_direct_general_RGM-EN.tex:401-467`) of `arXiv:2609.20643`,
together with the subarc constant-amplitude dual-rectangle lower bound reused in Section 3.4:

- `ConvexPlanarCurve.subarcTestFn` and `ConvexPlanarCurve.subarc_constant_test_lower_bound`:
  constant-amplitude test datum on any subarc `[a, b]` achieving
  `|E_Γ f|^4 ≥ (|I| μ₀)^2 / 16` throughout the rotated dual rectangle of dimensions
  `≍ |I|⁻¹ × δ⁻¹`.
- `ConvexPlanarCurve.localCutoffEnergy`, `localCutoffEnergy_antitone`, and
  `localCutoffEnergy_le_mass_sq_div`: local constant-cutoff Riesz energy on $\mathcal{N}(I)^2$,
  its monotonicity under decreasing $\widehat{\rho}_I$, and its diagonal mass bound.
- `ConvexPlanarCurve.maximal_cutoff_general` (Proposition `prop:maximal-cutoff-general`): any local
  cutoff $\widehat{\rho}_I$ dominating the $L^4(B(0, c R))$ norm uniformly satisfies
  $\widehat{\rho}_I \lesssim_{\Gamma, D, c, C} (R |I|)^{-1} \asymp_{\Gamma, D} \alpha_I$.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-- Elimination principle for membership in `rotatedRect θ₀ I₁ I₂`. -/
lemma mem_rotatedRect_elim {θ₀ : ℝ} {I₁ I₂ : Set ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rotatedRect θ₀ I₁ I₂) :
    ∃ u ∈ I₁, ∃ v ∈ I₂, x = rotatedLinMap θ₀ (planeVec u v) := by
  rw [rotatedRect_eq_setOf, Set.mem_ofPred_eq] at hx
  refine ⟨⟪x, unitVec θ₀⟫_ℝ, hx.1, ⟪x, normalVec θ₀⟫_ℝ, hx.2, ?_⟩
  rw [rotatedLinMap_apply, planeVec_zero, planeVec_one]
  ext i
  fin_cases i
  · change x 0 = (⟪x, unitVec θ₀⟫_ℝ • unitVec θ₀ + ⟪x, normalVec θ₀⟫_ℝ • normalVec θ₀) 0
    simp only [unitVec_def, normalVec_def, inner_fin2, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, planeVec_zero, planeVec_one]
    have hsc := Real.sin_sq_add_cos_sq θ₀
    linear_combination -(x 0) * hsc
  · change x 1 = (⟪x, unitVec θ₀⟫_ℝ • unitVec θ₀ + ⟪x, normalVec θ₀⟫_ℝ • normalVec θ₀) 1
    simp only [unitVec_def, normalVec_def, inner_fin2, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, planeVec_zero, planeVec_one]
    have hsc := Real.sin_sq_add_cos_sq θ₀
    linear_combination -(x 1) * hsc

namespace ConvexPlanarCurve

/-- Constant-amplitude test datum
$f_{[a, b]} = (\mu_0 / (b - a))^{1/2}\,\mathbf{1}_{\gamma((a, b))}$ supported on the subarc
$\gamma([a, b])$ with exact $L^2(\mathrm{d}\sigma)$ mass $\mu_0$. -/
noncomputable def subarcTestFn (Γ : ConvexPlanarCurve) (a b μ₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  Set.indicator (Γ.pos '' (Set.Icc a b ∩ Set.Ioo 0 Γ.length))
    (fun _ ↦ ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ))

/-- Basic measurability, support, $L^2$-mass, and dual-rectangle lower bound for `subarcTestFn`. -/
theorem subarc_constant_test_lower_bound (Γ : ConvexPlanarCurve) {a b δ C₁ μ₀ : ℝ}
    (hab : a < b) (hIcc : Set.Icc a b ⊆ Set.Icc 0 Γ.length)
    (hδ : 0 < δ) (_hC₁ : 0 ≤ C₁) (hμ₀ : 0 ≤ μ₀)
    (hprod : (b - a) * (Γ.angle b - Γ.angle a) ≤ C₁ * δ) :
    let f_I := Γ.subarcTestFn a b μ₀
    let A := max 1 (C₁ / 2)
    let t₀ := (a + b) / 2
    Integrable f_I Γ.surfaceMeasure ∧
      (∀ ξ, ξ ∉ Γ.pos '' Set.Icc a b → f_I ξ = 0) ∧
      (∫⁻ ξ, ENNReal.ofReal (‖f_I ξ‖ ^ 2) ∂Γ.surfaceMeasure = ENNReal.ofReal μ₀) ∧
      (∀ u v : ℝ, |u| ≤ (24 * A)⁻¹ * (b - a)⁻¹ → |v| ≤ (24 * A)⁻¹ * δ⁻¹ →
        ((b - a) * μ₀) ^ 2 / 16 ≤
          ‖Γ.extensionOp f_I (rotatedLinMap (Γ.angle t₀) (planeVec u v))‖ ^ 4) := by
  dsimp only
  set f_I := Γ.subarcTestFn a b μ₀
  set A := max 1 (C₁ / 2)
  set t₀ := (a + b) / 2
  have hL_pos : 0 < b - a := sub_pos.mpr hab
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let U : Set ℝ := Set.Ioo 0 Γ.length
  have hU_fund : U ⊆ Γ.fundDomain := fun t ht ↦ by
    rw [fundDomain_def]; split_ifs
    · exact ⟨ht.1.le, ht.2⟩
    · exact ⟨ht.1.le, ht.2.le⟩
  have hpos_inj_U : Set.InjOn Γ.pos U := Γ.injOn_pos_fundDomain.mono hU_fund
  have hpos_cont_U : ContinuousOn Γ.pos U :=
    Γ.continuousOn_pos.mono (Set.Ioo_subset_Icc_self.trans Γ.Icc_subset_paramDomain)
  let S_I : Set (EuclideanSpace ℝ (Fin 2)) := Γ.pos '' (Set.Icc a b ∩ U)
  have hSI_meas : MeasurableSet S_I :=
    (measurableSet_Icc.inter measurableSet_Ioo).image_of_continuousOn_injOn
      (hpos_cont_U.mono Set.inter_subset_right) (hpos_inj_U.mono Set.inter_subset_right)
  have hf_int : Integrable f_I Γ.surfaceMeasure := by
    have : IsFiniteMeasure Γ.surfaceMeasure := Γ.isFiniteMeasure_surfaceMeasure
    exact (integrable_const _).indicator hSI_meas
  have hf_supp : ∀ ξ, ξ ∉ Γ.pos '' Set.Icc a b → f_I ξ = 0 := by
    intro ξ hnot
    have hnotS : ξ ∉ S_I := by
      rintro ⟨t, ⟨htc, _⟩, rfl⟩
      exact hnot ⟨t, htc, rfl⟩
    exact Set.indicator_of_notMem hnotS _
  have hae_Ioo : ∀ᵐ t ∂Γ.arcLengthMeasure, t ∈ U := by
    rw [arcLengthMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hae_val : (fun t ↦ f_I (Γ.pos t)) =ᵐ[Γ.arcLengthMeasure]
      (Set.Icc a b).indicator (fun _ ↦ ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ)) := by
    filter_upwards [hae_Ioo] with t htU
    change S_I.indicator (fun _ ↦ ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ)) (Γ.pos t) = _
    by_cases htc : t ∈ Set.Icc a b
    · have hm : Γ.pos t ∈ S_I := ⟨t, ⟨htc, htU⟩, rfl⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem htc]
    · have hnm : Γ.pos t ∉ S_I := by
        rintro ⟨s, ⟨hsc, hsU⟩, hst⟩
        exact htc (hpos_inj_U hsU htU hst ▸ hsc)
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem htc]
  have hf_mass : ∫⁻ ξ, ENNReal.ofReal (‖f_I ξ‖ ^ 2) ∂Γ.surfaceMeasure = ENNReal.ofReal μ₀ := by
    have hae_sq : (fun t ↦ ENNReal.ofReal (‖f_I (Γ.pos t)‖ ^ 2)) =ᵐ[Γ.arcLengthMeasure]
        (Set.Icc a b).indicator (fun _ ↦ ENNReal.ofReal (μ₀ / (b - a))) := by
      filter_upwards [hae_val] with t ht
      rw [ht]
      by_cases htc : t ∈ Set.Icc a b
      · simp [Set.indicator_of_mem htc, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg hμ₀ hL_pos.le)]
      · simp [Set.indicator_of_notMem htc]
    have hm_ind : AEMeasurable
        ((Set.Icc a b).indicator (fun _ : ℝ ↦ ENNReal.ofReal (μ₀ / (b - a))))
        Γ.arcLengthMeasure := measurable_const.indicator measurableSet_Icc |>.aemeasurable
    rw [Γ.lintegral_surfaceMeasure_eq (hm_ind.congr hae_sq.symm),
      ← Γ.arcLengthMeasure_def, lintegral_congr_ae hae_sq,
      lintegral_indicator measurableSet_Icc, arcLengthMeasure_def,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hIcc,
      lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      ← ENNReal.ofReal_mul (div_nonneg hμ₀ hL_pos.le), div_mul_cancel₀ _ hL_pos.ne']
  refine ⟨hf_int, hf_supp, hf_mass, fun u v hu hv ↦ ?_⟩
  set w := rotatedLinMap (Γ.angle t₀) (planeVec u v)
  have hext_eq := Γ.extensionOp_eq_integral_of_support measurableSet_Icc hIcc
    hf_int.aestronglyMeasurable hf_supp w
  set z₀ : ℂ := Complex.exp (((-2 * Real.pi * ⟪w, Γ.pos t₀⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp [z₀]
    rw [show ((-2 * Real.pi * ⟪w, Γ.pos t₀⟫_ℝ : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * ⟪w, Γ.pos t₀⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hae_sub : (fun t ↦ f_I (Γ.pos t)) =ᵐ[volume.restrict (Set.Icc a b)]
      fun _ ↦ ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ) := by
    have hr := ae_restrict_of_ae_restrict_of_subset hIcc
      (by rwa [arcLengthMeasure_def] at hae_val)
    filter_upwards [hr, ae_restrict_mem measurableSet_Icc] with t ht htc
    simpa [Set.indicator_of_mem htc] using ht
  have hint_prod : IntegrableOn
      (fun t ↦ z₀ * (Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ))) (Set.Icc a b) volume := by
    have hc : ContinuousOn
        (fun t ↦ z₀ * (Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ))) (Set.Icc a b) := by
      refine continuousOn_const.mul ((Complex.continuous_exp.comp_continuousOn ?_).mul
        continuousOn_const)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.inner
          (Γ.continuousOn_pos.mono (hIcc.trans Γ.Icc_subset_paramDomain))))).mul continuousOn_const
    exact hc.integrableOn_Icc
  have hre_eq : (z₀ * Γ.extensionOp f_I w).re =
      ∫ t in Set.Icc a b,
        Real.cos (2 * Real.pi * ⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ) * Real.sqrt (μ₀ / (b - a)) := by
    rw [hext_eq, ← integral_const_mul]
    have hcongr1 : (fun t ↦ z₀ *
          (Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f_I (Γ.pos t)))
        =ᵐ[volume.restrict (Set.Icc a b)]
        fun t ↦ z₀ * (Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ)) := by
      filter_upwards [hae_sub] with t ht; rw [ht]
    rw [integral_congr_ae hcongr1]
    change Complex.reCLM
      (∫ t in Set.Icc a b, z₀ *
        (Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ))) = _
    rw [← Complex.reCLM.integral_comp_comm hint_prod]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    change (z₀ * (Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      ((Real.sqrt (μ₀ / (b - a)) : ℝ) : ℂ))).re = _
    have hexp_mul : z₀ * Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * ⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      dsimp [z₀]
      rw [← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      push_cast; ring
    rw [← mul_assoc, hexp_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hcos_lo : ∀ t ∈ Set.Icc a b,
      (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ) := by
    intro t ht
    have hrect := Γ.subarc_subset_tangentialRect (hIcc.trans Γ.Icc_subset_paramDomain)
      hab.le hδ.le hprod ⟨t, ht, rfl⟩
    rw [tangentialRect_def, Set.mem_ofPred_eq] at hrect
    obtain ⟨x_t, y_t, hx_t, hy_t, hpos_t⟩ := hrect
    have hdiff : Γ.pos t - Γ.pos t₀ =
        x_t • unitVec (Γ.angle t₀) + y_t • normalVec (Γ.angle t₀) := by
      rw [hpos_t, tangent_def, normal_def]
      abel
    have hw_def : w = u • unitVec (Γ.angle t₀) + v • normalVec (Γ.angle t₀) := by
      simp [w, rotatedLinMap_apply]
    have hinner : ⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ = u * x_t + v * y_t := by
      rw [hw_def, hdiff, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_unitVec, real_inner_self_eq_norm_sq, norm_normalVec,
        inner_unitVec_normalVec, inner_normalVec_unitVec]
      norm_num
    have habs_in : |⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ| ≤ 1 / 6 := by
      rw [hinner]
      have hux : |u * x_t| ≤ 1 / 12 := by
        rw [abs_mul]
        calc |u| * |x_t|
            ≤ ((24 * A)⁻¹ * (b - a)⁻¹) * (2 * A * (b - a)) :=
              mul_le_mul hu hx_t (abs_nonneg _) (by positivity)
          _ = 1 / 12 := by field_simp; ring
      have hvy : |v * y_t| ≤ 1 / 12 := by
        rw [abs_mul]
        calc |v| * |y_t|
            ≤ ((24 * A)⁻¹ * δ⁻¹) * (2 * A * δ) :=
              mul_le_mul hv hy_t (abs_nonneg _) (by positivity)
          _ = 1 / 12 := by field_simp; ring
      calc |u * x_t + v * y_t| ≤ |u * x_t| + |v * y_t| := abs_add_le _ _
        _ ≤ 1 / 12 + 1 / 12 := add_le_add hux hvy
        _ = 1 / 6 := by norm_num
    set φ := 2 * Real.pi * ⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ
    have habs_φ : |φ| ≤ Real.pi / 3 := by
      dsimp [φ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hm := mul_le_mul_of_nonneg_left habs_in (by positivity : 0 ≤ 2 * Real.pi)
      linarith [Real.pi_pos]
    have hcos_abs : Real.cos φ = Real.cos |φ| := by
      rcases le_or_gt 0 φ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    rw [hcos_abs, ← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_φ
  have hre_lo : (1 / 2 : ℝ) * Real.sqrt ((b - a) * μ₀) ≤ (z₀ * Γ.extensionOp f_I w).re := by
    rw [hre_eq]
    have hint_cos : IntegrableOn
        (fun t ↦ Real.cos (2 * Real.pi * ⟪w, Γ.pos t - Γ.pos t₀⟫_ℝ) * Real.sqrt (μ₀ / (b - a)))
        (Set.Icc a b) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact (Real.continuous_cos.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.inner
          ((Γ.continuousOn_pos.mono (hIcc.trans Γ.Icc_subset_paramDomain)).sub
            continuousOn_const)))).mul continuousOn_const
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_cos measurableSet_Icc fun t ht ↦
        mul_le_mul_of_nonneg_right (hcos_lo t ht) (Real.sqrt_nonneg _)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal hL_pos.le] at hmono
    have halg : (b - a) * ((1 / 2 : ℝ) * Real.sqrt (μ₀ / (b - a))) =
        (1 / 2 : ℝ) * Real.sqrt ((b - a) * μ₀) := by
      rw [Real.sqrt_div hμ₀, Real.sqrt_mul hL_pos.le]
      have hsq : b - a = Real.sqrt (b - a) * Real.sqrt (b - a) :=
        (Real.mul_self_sqrt hL_pos.le).symm
      have hsq_ne : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      calc (b - a) * ((1 / 2 : ℝ) * (Real.sqrt μ₀ / Real.sqrt (b - a)))
          = (1 / 2 : ℝ) * ((Real.sqrt (b - a) * Real.sqrt (b - a)) *
              (Real.sqrt μ₀ / Real.sqrt (b - a))) := by rw [← hsq]; ring
        _ = (1 / 2 : ℝ) * (Real.sqrt (b - a) * Real.sqrt μ₀) := by field_simp
    linarith
  have hnorm_lo : (1 / 2 : ℝ) * Real.sqrt ((b - a) * μ₀) ≤ ‖Γ.extensionOp f_I w‖ := by
    have h1 : (z₀ * Γ.extensionOp f_I w).re ≤ ‖z₀ * Γ.extensionOp f_I w‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [norm_mul, hz₀_norm, one_mul] at h1
    exact hre_lo.trans h1
  have hsq_lo : ((b - a) * μ₀) / 4 ≤ ‖Γ.extensionOp f_I w‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((b - a) * μ₀) := by positivity
    have hsq := pow_le_pow_left₀ hnn hnorm_lo 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hL_pos.le hμ₀),
      show (1 / 2 : ℝ) ^ 2 * ((b - a) * μ₀) = ((b - a) * μ₀) / 4 by ring] at hsq
  have h4 := pow_le_pow_left₀ (by positivity) hsq_lo 2
  calc ((b - a) * μ₀) ^ 2 / 16 = (((b - a) * μ₀) / 4) ^ 2 := by ring
    _ ≤ (‖Γ.extensionOp f_I w‖ ^ 2) ^ 2 := h4
    _ = ‖Γ.extensionOp f_I w‖ ^ 4 := by ring

/-- Local constant-cutoff Riesz energy
$\iint_{\mathcal{N}(I)^2} (|\omega - \omega'| + \widehat{\rho}_I)^{-1}\,\mathrm{d}\nu_f(\omega)
\mathrm{d}\nu_f(\omega')$ from Proposition `prop:maximal-cutoff-general`. -/
noncomputable def localCutoffEnergy (Γ : ConvexPlanarCurve)
    (N_set : Set (EuclideanSpace ℝ (Fin 2))) (ρ_hat : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ω in N_set, ∫⁻ ω' in N_set,
    ENNReal.ofReal ((‖ω - ω'‖ + ρ_hat)⁻¹) ∂Γ.pushforwardMeasure f ∂Γ.pushforwardMeasure f

/-- Decreasing the cutoff $\widehat{\rho}_I$ increases `localCutoffEnergy` pointwise
(`30_direct_general_RGM-EN.tex:466`). -/
lemma localCutoffEnergy_antitone (Γ : ConvexPlanarCurve)
    (N_set : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    Γ.localCutoffEnergy N_set ρ₂ f ≤ Γ.localCutoffEnergy N_set ρ₁ f := by
  unfold localCutoffEnergy
  refine lintegral_mono fun ω ↦ lintegral_mono fun ω' ↦ ENNReal.ofReal_le_ofReal ?_
  exact inv_anti₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) hρ₁) (by linarith)

/-- Universal diagonal upper bound `localCutoffEnergy ≤ ‖f‖_{L^2(dσ)}^4 / ρ_hat`
(`30_direct_general_RGM-EN.tex:448-454`). -/
lemma localCutoffEnergy_le_mass_sq_div (Γ : ConvexPlanarCurve)
    (N_set : Set (EuclideanSpace ℝ (Fin 2))) {ρ_hat : ℝ} (hρ : 0 < ρ_hat)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Γ.localCutoffEnergy N_set ρ_hat f ≤
      ENNReal.ofReal ρ_hat⁻¹ *
        (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure) ^ 2 := by
  have hae_gauss : AEMeasurable Γ.gaussMap
      (Γ.surfaceMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (‖f ξ‖ ^ 2))) := by
    have hae_arc : AEMeasurable (fun t ↦ Γ.gaussMap (Γ.pos t)) Γ.arcLengthMeasure := by
      have hae_eq : (fun t ↦ Γ.gaussMap (Γ.pos t)) =ᵐ[Γ.arcLengthMeasure] Γ.normal := by
        rw [arcLengthMeasure_def]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact Γ.gaussMap_pos ht
      have hnorm_ae : AEMeasurable Γ.normal Γ.arcLengthMeasure := by
        rw [arcLengthMeasure_def]
        exact (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).aemeasurable measurableSet_Icc
      exact hnorm_ae.congr hae_eq.symm
    exact (Γ.aemeasurable_surfaceMeasure_of_comp_pos hae_arc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hnu_univ : Γ.pushforwardMeasure f Set.univ =
      ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure := by
    rw [pushforwardMeasure_def, Measure.map_apply_of_aemeasurable hae_gauss MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc Γ.localCutoffEnergy N_set ρ_hat f
      ≤ ∫⁻ _ω, ∫⁻ _ω', ENNReal.ofReal ρ_hat⁻¹
          ∂Γ.pushforwardMeasure f ∂Γ.pushforwardMeasure f := by
        unfold localCutoffEnergy
        refine (lintegral_mono fun ω ↦ (lintegral_mono fun ω' ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)).trans (setLIntegral_le_lintegral _ _)
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hρ (le_add_of_nonneg_left (norm_nonneg _)))
    _ = ENNReal.ofReal ρ_hat⁻¹ * (Γ.pushforwardMeasure f Set.univ) ^ 2 := by
        simp only [lintegral_const, sq]; ring
    _ = ENNReal.ofReal ρ_hat⁻¹ *
          (∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) ∂Γ.surfaceMeasure) ^ 2 := by
        rw [hnu_univ]

/-- Proposition `prop:maximal-cutoff-general`: for any admissible terminal partition on a working
subarc `[a₀, b₀] ⊆ [0, L]`, if a local cutoff `ρ_hat` uniformly dominates the ball $L^4$ norm on
$B(0, c R)$ with constant $C$, then
$\widehat{\rho}_I \lesssim_{\Gamma, D, c, C} (R |I|)^{-1} \asymp_{\Gamma, D} \alpha_I$. -/
theorem maximal_cutoff_general (Γ : ConvexPlanarCurve) {a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hab_Icc : Set.Icc a₀ b₀ ⊆ Set.Icc 0 Γ.length)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ C_max > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n, ∀ {ρ_hat : ℝ}, 0 < ρ_hat →
      (∀ {f_I : EuclideanSpace ℝ (Fin 2) → ℂ},
        AEStronglyMeasurable f_I Γ.surfaceMeasure →
        (∀ ξ, ξ ∉ Γ.pos '' (P R).capIcc j → f_I ξ = 0) →
        ∫⁻ x in Metric.ball 0 (c * R), ENNReal.ofReal (‖Γ.extensionOp f_I x‖ ^ 4) ≤
          ENNReal.ofReal C *
            Γ.localCutoffEnergy (Γ.gaussMap '' (Γ.pos '' (P R).capIcc j)) ρ_hat f_I) →
      ρ_hat ≤ C_max * (R * (P R).capLen j)⁻¹ ∧
        ρ_hat ≤ (C_max / adm.c_prod) * (P R).alpha Γ j := by
  have hc_prod : 0 < adm.c_prod := adm.c_prod_pos
  have hC_prod : 0 < adm.C_prod := adm.C_prod_pos
  set C₁ := (Real.pi / 2) * adm.C_prod
  set A := max 1 (C₁ / 2)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set a₁ := min ((24 * A)⁻¹) (c * adm.c_prod / 4)
  set a₂ := min ((24 * A)⁻¹) (c / 2)
  have ha₁_pos : 0 < a₁ := lt_min (by positivity) (by positivity)
  have ha₂_pos : 0 < a₂ := lt_min (by positivity) (by positivity)
  set C_max := 4 * C / (a₁ * a₂)
  have hC_max_pos : 0 < C_max := by positivity
  refine ⟨C_max, hC_max_pos, fun {R} hR j hj {ρ_hat} hρ hdom ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  set a := (P R).knot j
  set b := (P R).knot (j + 1)
  have hL_eq : (P R).capLen j = b - a := OrderedCapPartition.capLen_def (P R) j
  have hL_pos : 0 < b - a := hL_eq ▸ (P R).capLen_pos hj
  have hab : a < b := sub_pos.mp hL_pos
  have hcap_eq : (P R).capIcc j = Set.Icc a b := OrderedCapPartition.capIcc_def (P R) j
  have hcap_sub : Set.Icc a b ⊆ Set.Icc 0 Γ.length :=
    hcap_eq ▸ ((P R).capIcc_subset_Icc hj).trans hab_Icc
  have hcap_ab : Set.Icc a b ⊆ Set.Icc a₀ b₀ := hcap_eq ▸ (P R).capIcc_subset_Icc hj
  have ha₀_le_b₀ : a₀ ≤ b₀ := (P R).lt_endpoints.le
  have hang_j : Γ.angle b - Γ.angle a ≤ Real.pi := by
    have h1 := Γ.strictMonoOn_angle.monotoneOn
      (adm.sub_domain ⟨le_rfl, ha₀_le_b₀⟩)
      (adm.sub_domain (hcap_ab ⟨le_rfl, hab.le⟩))
      (hcap_ab ⟨le_rfl, hab.le⟩).1
    have h2 := Γ.strictMonoOn_angle.monotoneOn
      (adm.sub_domain (hcap_ab ⟨hab.le, le_rfl⟩))
      (adm.sub_domain ⟨ha₀_le_b₀, le_rfl⟩)
      (hcap_ab ⟨hab.le, le_rfl⟩).2
    linarith [adm.angle_range, Real.pi_pos]
  have hp_bd := adm.terminal_prod hR j hj
  have hα_diam : (P R).alpha Γ j = Metric.diam (Γ.normal '' Set.Icc a b) := by
    rw [OrderedCapPartition.alpha_def, hcap_eq]
  have hprod_angle : (b - a) * (Γ.angle b - Γ.angle a) ≤ C₁ * R⁻¹ := by
    have hnd := (Γ.normal_diam_bounds (hcap_sub.trans Γ.Icc_subset_paramDomain) hab.le hang_j).1
    have h3 : Γ.angle b - Γ.angle a ≤ (Real.pi / 2) * (P R).alpha Γ j := by
      rw [hα_diam]
      have hm := mul_le_mul_of_nonneg_left hnd (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      rwa [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp, one_mul] at hm
    calc (b - a) * (Γ.angle b - Γ.angle a)
        ≤ (b - a) * ((Real.pi / 2) * (P R).alpha Γ j) :=
          mul_le_mul_of_nonneg_left h3 hL_pos.le
      _ = (Real.pi / 2) * ((P R).capLen j * (P R).alpha Γ j) := by rw [hL_eq]; ring
      _ ≤ (Real.pi / 2) * (adm.C_prod * R⁻¹) :=
          mul_le_mul_of_nonneg_left hp_bd.2 (by positivity)
      _ = C₁ * R⁻¹ := by dsimp [C₁]; ring
  have hα_le_two : (P R).alpha Γ j ≤ 2 := by
    rw [hα_diam]
    refine Metric.diam_le_of_forall_dist_le two_pos.le ?_
    rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩
    rw [dist_eq_norm, normal_def, normal_def]
    calc ‖normalVec (Γ.angle u) - normalVec (Γ.angle v)‖
        ≤ ‖normalVec (Γ.angle u)‖ + ‖normalVec (Γ.angle v)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_normalVec, norm_normalVec]; norm_num
  have hL_inv_le : (b - a)⁻¹ ≤ (2 / adm.c_prod) * R := by
    have h2L : adm.c_prod * R⁻¹ ≤ 2 * (b - a) := by
      have h1 : (P R).capLen j * (P R).alpha Γ j ≤ 2 * (b - a) := by
        rw [hL_eq]; nlinarith
      exact hp_bd.1.trans h1
    rw [inv_le_iff_one_le_mul₀' hL_pos]
    have hm := mul_le_mul_of_nonneg_left h2L (div_nonneg hRpos.le hc_prod.le)
    calc (1 : ℝ) = (R / adm.c_prod) * (adm.c_prod * R⁻¹) := by field_simp
      _ ≤ (R / adm.c_prod) * (2 * (b - a)) := hm
      _ = (b - a) * (2 / adm.c_prod * R) := by ring
  obtain ⟨hf_int, hf_supp, hf_mass, hf_pt⟩ :=
    Γ.subarc_constant_test_lower_bound hab hcap_sub (inv_pos.mpr hRpos) (by positivity)
       zero_le_one hprod_angle
  set f_I := Γ.subarcTestFn a b 1
  set t₀ := (a + b) / 2
  let Rect := rotatedRect (Γ.angle t₀)
    (Set.Icc (-(a₁ * (b - a)⁻¹)) (a₁ * (b - a)⁻¹)) (Set.Icc (-(a₂ * R)) (a₂ * R))
  have hRect_meas : MeasurableSet Rect :=
    measurableSet_rotatedRect _ measurableSet_Icc measurableSet_Icc
  have hRect_sub : Rect ⊆ Metric.ball 0 (c * R) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_rotatedRect_elim hx
    rw [Metric.mem_ball, dist_zero_right, norm_rotatedLinMap_apply]
    have hu_abs : |u| ≤ (c / 2) * R := by
      have h1 : |u| ≤ a₁ * (b - a)⁻¹ := abs_le.mpr hu
      have ha1_le : a₁ ≤ c * adm.c_prod / 4 := min_le_right _ _
      calc |u| ≤ a₁ * (b - a)⁻¹ := h1
        _ ≤ (c * adm.c_prod / 4) * ((2 / adm.c_prod) * R) :=
            mul_le_mul ha1_le hL_inv_le (inv_nonneg.mpr hL_pos.le) (by positivity)
        _ = (c / 2) * R := by field_simp; ring
    have hv_abs : |v| ≤ (c / 2) * R :=
      (abs_le.mpr hv).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hRpos.le)
    have hsq : ‖planeVec u v‖ ^ 2 ≤ (c ^ 2 / 2) * R ^ 2 := by
      rw [norm_sq_fin2, planeVec_zero, planeVec_one, ← sq_abs u, ← sq_abs v]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
      linarith
    have hlt_sq : ‖planeVec u v‖ ^ 2 < (c * R) ^ 2 := by
      have : 0 < c ^ 2 * R ^ 2 := by positivity
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (mul_pos hc hRpos).le).mp hlt_sq
  have hRect_vol : volume Rect = ENNReal.ofReal (4 * a₁ * a₂ * R * (b - a)⁻¹) := by
    rw [volume_rotatedRect_eq, Real.volume_Icc, Real.volume_Icc]
    have h1 : a₁ * (b - a)⁻¹ - -(a₁ * (b - a)⁻¹) = 2 * a₁ * (b - a)⁻¹ := by ring
    have h2 : a₂ * R - -(a₂ * R) = 2 * a₂ * R := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hball_lo : ENNReal.ofReal ((a₁ * a₂ / 4) * R * (b - a)) ≤
      ∫⁻ x in Metric.ball 0 (c * R), ENNReal.ofReal (‖Γ.extensionOp f_I x‖ ^ 4) := by
    have hpw_rect : ∀ x ∈ Rect,
        ENNReal.ofReal ((b - a) ^ 2 / 16) ≤ ENNReal.ofReal (‖Γ.extensionOp f_I x‖ ^ 4) := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_rotatedRect_elim hx
      apply ENNReal.ofReal_le_ofReal
      have h1 := hf_pt u v
        ((abs_le.mpr hu).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (inv_nonneg.mpr hL_pos.le)))
        ((abs_le.mpr hv).trans (by
          rw [inv_inv]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hRpos.le))
      simpa [A] using h1
    calc ENNReal.ofReal ((a₁ * a₂ / 4) * R * (b - a))
        = ENNReal.ofReal ((b - a) ^ 2 / 16) * volume Rect := by
          rw [hRect_vol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
      _ = ∫⁻ _x in Rect, ENNReal.ofReal ((b - a) ^ 2 / 16) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in Rect, ENNReal.ofReal (‖Γ.extensionOp f_I x‖ ^ 4) :=
          setLIntegral_mono' hRect_meas hpw_rect
      _ ≤ ∫⁻ x in Metric.ball 0 (c * R), ENNReal.ofReal (‖Γ.extensionOp f_I x‖ ^ 4) :=
          lintegral_mono_set hRect_sub
  have hrhs_hi : ENNReal.ofReal C *
      Γ.localCutoffEnergy (Γ.gaussMap '' (Γ.pos '' (P R).capIcc j)) ρ_hat f_I ≤
      ENNReal.ofReal (C * ρ_hat⁻¹) := by
    have hle := Γ.localCutoffEnergy_le_mass_sq_div
      (Γ.gaussMap '' (Γ.pos '' (P R).capIcc j)) hρ f_I
    rw [hf_mass, ENNReal.ofReal_one, one_pow, mul_one] at hle
    exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq
      (ENNReal.ofReal_mul hC.le).symm
  have hf_supp' : ∀ ξ, ξ ∉ Γ.pos '' (P R).capIcc j → f_I ξ = 0 := by
    rw [hcap_eq]; exact hf_supp
  have hcomb := hball_lo.trans ((hdom hf_int.aestronglyMeasurable hf_supp').trans hrhs_hi)
  have hreal : (a₁ * a₂ / 4) * R * (b - a) ≤ C * ρ_hat⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hρ_le1 : ρ_hat ≤ C_max * (R * (P R).capLen j)⁻¹ := by
    rw [hL_eq]
    have hm := mul_le_mul_of_nonneg_left hreal hρ.le
    rw [show ρ_hat * (C * ρ_hat⁻¹) = C by field_simp] at hm
    have hden_pos : 0 < (a₁ * a₂ / 4) * (R * (b - a)) := by positivity
    have hdiv : ρ_hat ≤ C / ((a₁ * a₂ / 4) * (R * (b - a))) :=
      (le_div_iff₀ hden_pos).mpr (by linarith)
    exact hdiv.trans_eq (by dsimp [C_max]; field_simp)
  refine ⟨hρ_le1, ?_⟩
  have hinv_RL : (R * (P R).capLen j)⁻¹ ≤ adm.c_prod⁻¹ * (P R).alpha Γ j := by
    have hpos_RL : 0 < R * (P R).capLen j := mul_pos hRpos ((P R).capLen_pos hj)
    rw [inv_le_iff_one_le_mul₀' hpos_RL]
    have hm := mul_le_mul_of_nonneg_left hp_bd.1 (div_nonneg hRpos.le hc_prod.le)
    calc (1 : ℝ) = (R / adm.c_prod) * (adm.c_prod * R⁻¹) := by field_simp
      _ ≤ (R / adm.c_prod) * ((P R).capLen j * (P R).alpha Γ j) := hm
      _ = R * (P R).capLen j * (adm.c_prod⁻¹ * (P R).alpha Γ j) := by ring
  calc ρ_hat ≤ C_max * (R * (P R).capLen j)⁻¹ := hρ_le1
    _ ≤ C_max * (adm.c_prod⁻¹ * (P R).alpha Γ j) :=
        mul_le_mul_of_nonneg_left hinv_RL hC_max_pos.le
    _ = (C_max / adm.c_prod) * (P R).alpha Γ j := by ring

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
