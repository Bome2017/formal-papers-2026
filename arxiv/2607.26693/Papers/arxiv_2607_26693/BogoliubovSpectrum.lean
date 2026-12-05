module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh K Jha, Akhil U Nair, Prasant
   Samantray, Sashideep Gutti, "Generation and purification of excited spacetimes using
   Schwarzian derivative", arXiv:2607.26693 (v1), https://arxiv.org/abs/2607.26693. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26693.VirasoroAndBogoliubov

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bogoliubov Mode Expansions, Thermal Spectrum, and Sector Maps

Formalization of Appendix B (`Eqs. (Apn2.1)–(Apn2.11)`), the sector Bogoliubov spectrum,
Planckian number density, and Unruh temperature across all twelve conformal maps of Secs. V and
VI (`HSRM`, `HSLM`, `RR1`, `LR1`, `FM`, `PM`, `RR1RM`, `RR1LM`, `RRR1`, `LRR1`, `RR1FM`,
`RR1PM`), and the phase-conjugation counterexamples and repairs for Eqs. `(5.1.0.39)`,
`(5.1.0.58)–(5.1.0.59)`, and `(5.1.0.77)–(5.1.0.78)` of `arXiv:2607.26693v1`.

## Formalization notes

* `Eq. (5.1.0.39)` (`FM`): writes `(a / ω₀)^{-i Ω / a} Γ(-i Ω / a)` for `β*`, whereas the
  positive-exponential transform produces `(a / ω₀)^{i Ω / a} Γ(i Ω / a)` (matching
  `Eq. (5.1.0.38)`). Refuted in `not_fm_betaConj_eq_source_eq_5_1_0_39` and repaired in
  `fm_betaConj_repair`.
* `Eqs. (5.1.0.58)–(5.1.0.59)` (`RR1LM`): writes `Γ(-i ν / a) (ω / a)^{i ν / a}` for the
  left-moving map `v₁ = a⁻¹ exp (a v₂)`, which instead evaluates to `Γ(i ν / a) (ω / a)^{-i ν / a}`.
  Refuted in `not_rr1lm_bogoliubov_eq_source_5_1_0_58_59` and repaired in `rr1lm_bogoliubov_repair`.
* `Eqs. (5.1.0.77)–(5.1.0.78)` (`RR1FM`): writes `Γ(-i ν / a) (ω / a)^{i ν / a}` for both
  positive-exponential maps `u₁ = a⁻¹ exp (a u₂)` and `v₁ = a⁻¹ exp (a v₂)`. Refuted in
  `not_rr1fm_bogoliubov_eq_source_5_1_0_77_78` and repaired in `rr1fm_bogoliubov_repair`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2607_26693

/-! ### 1. Plane-Wave Null Mode Expansion and Fourier Projections (Appendix B) -/

/-- Chiral plane-wave expansion of a massless scalar field along a null coordinate `y`:
`∫ ω in Ioi 0, (4π ω)^(-1/2) (a(ω) exp (-i ω y) + b(ω) exp (i ω y))`. -/
def nullFieldExpansion (a b : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ ω in Set.Ioi 0, (((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (a ω * Complex.exp (-(Complex.I * ((ω * y : ℝ) : ℂ))) +
     b ω * Complex.exp (Complex.I * ((ω * y : ℝ) : ℂ)))

/-- Defining formula for `nullFieldExpansion`. -/
theorem nullFieldExpansion_def :
    nullFieldExpansion = fun (a b : ℝ → ℂ) (y : ℝ) ↦
      ∫ ω in Set.Ioi 0, (((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (a ω * Complex.exp (-(Complex.I * ((ω * y : ℝ) : ℂ))) +
         b ω * Complex.exp (Complex.I * ((ω * y : ℝ) : ℂ))) := by rfl

/-- Pointwise evaluation of `nullFieldExpansion`. -/
@[simp] theorem nullFieldExpansion_apply (a b : ℝ → ℂ) (y : ℝ) :
    nullFieldExpansion a b y =
      ∫ ω in Set.Ioi 0, (((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (a ω * Complex.exp (-(Complex.I * ((ω * y : ℝ) : ℂ))) +
         b ω * Complex.exp (Complex.I * ((ω * y : ℝ) : ℂ))) := by rfl

private lemma compactSupport_bound_and_cutoff {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    ∃ (C R : ℝ), 0 ≤ C ∧ 0 < R ∧ (∀ ω : ℝ, ‖f ω‖ ≤ C) ∧ (∀ ω : ℝ, R < ω → f ω = 0) := by
  obtain ⟨C₀, hC₀⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.bddAbove
  refine ⟨max C₀ 0, max R₀ 1, le_max_right _ _, by positivity, fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · by_cases hmem : ω ∈ tsupport f
    · exact (hC₀ ω hmem).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
  · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by linarith [hR₀ hmem, le_max_left R₀ 1]

private lemma integrableOn_rpow_neg_half_mul_norm {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    IntegrableOn (fun ω : ℝ ↦ ω ^ (-(1 / 2 : ℝ)) * ‖f ω‖) (Set.Ioi 0) := by
  obtain ⟨C, R, _, hR, hbound, hzero⟩ := compactSupport_bound_and_cutoff hf_cont hf_supp
  have hrpow : IntegrableOn (fun ω : ℝ ↦ C * ω ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 R) :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul C).1
  have hind : Integrable (Set.indicator (Set.Ioc 0 R) (fun ω : ℝ ↦ C * ω ^ (-(1 / 2 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hrpow
  refine (hind.restrict).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_id.rpow_const fun ω (hω : 0 < ω) ↦ Or.inl hω.ne').mul
      hf_cont.norm.continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hω.le _) (norm_nonneg _))]
    by_cases hle : ω ≤ R
    · have hmem : ω ∈ Set.Ioc 0 R := ⟨hω, hle⟩
      rw [Set.indicator_of_mem hmem, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbound ω) (Real.rpow_nonneg hω.le _)
    · have hlt : R < ω := lt_of_not_ge hle
      rw [hzero ω hlt, norm_zero, mul_zero,
        Set.indicator_of_notMem (fun (h : ω ∈ Set.Ioc 0 R) ↦ hlt.not_ge h.2)]

private lemma integrable_pos_weighted_ofReal {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    Integrable fun ω : ℝ ↦
      if 0 < ω then (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f ω else 0 := by
  let g : ℝ → ℂ := fun ω ↦ if 0 < ω then (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f ω else 0
  have hint : IntegrableOn (fun ω : ℝ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
      (ω ^ (-(1 / 2 : ℝ)) * ‖f ω‖)) (Set.Ioi 0) :=
    (integrableOn_rpow_neg_half_mul_norm hf_cont hf_supp).const_mul _
  have hmeas : AEStronglyMeasurable g volume := by
    have hind : AEStronglyMeasurable
        (Set.indicator (Set.Ioi 0) (fun ω : ℝ ↦ (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f ω))
        volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        (ContinuousOn.aestronglyMeasurable
          ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
            continuousOn_id).rpow_const fun ω (hω : 0 < ω) ↦
              Or.inl (mul_pos two_pos hω).ne')).mul hf_cont.continuousOn) measurableSet_Ioi)
    refine hind.congr (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : 0 < ω <;> simp [g, hω]
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr hint).mono' hmeas ?_
  filter_upwards with ω
  by_cases hω : 0 < ω
  · have hmul : (2 * ω) ^ (-(1 / 2 : ℝ)) * ‖f ω‖ =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (ω ^ (-(1 / 2 : ℝ)) * ‖f ω‖) := by
      rw [Real.mul_rpow (by norm_num) hω.le, mul_assoc]
    simp only [hω, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hω), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos two_pos hω).le _),
      hmul, le_refl]
  · simp [hω]

private lemma prefactor_two_mul_four_pi {ω : ℝ} (hω : 0 < ω) :
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have h1 : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi)⁻¹ * (2 * ω) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (2 * Real.pi) * (4 * Real.pi * ω) = (2 * Real.pi) ^ (2 : ℝ) * (2 * ω) by
        rw [Real.rpow_two]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  exact_mod_cast h1

private lemma prefactor_sqrt_ratio {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) :
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ν / ω) : ℂ)) := by
  rw [prefactor_two_mul_four_pi hω]
  have h2 : (2 * ν) ^ (-(1 / 2 : ℝ)) * Real.sqrt (ν / ω) = (2 * ω) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hν.le hω.le, Real.mul_rpow (by norm_num) hν.le,
      Real.mul_rpow (by norm_num) hω.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hν.le, Real.rpow_neg hω.le]
    have hnu : ν ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
    field_simp [hnu]
  have h2c : (((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (ν / ω) : ℂ) =
      (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by exact_mod_cast h2
  calc (2 * Real.pi : ℂ)⁻¹ * (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      = (2 * Real.pi : ℂ)⁻¹ * ((((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (Real.sqrt (ν / ω) : ℂ)) := by rw [h2c]
    _ = (((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ν / ω) : ℂ)) := by ring

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_neg_ofReal_sq (ε x : ℝ) :
    ‖Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ)))‖ = Real.exp (-ε * x ^ 2) := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  congr 1; ring

private lemma continuousOn_rpow_neg_half_mul (c : ℝ) (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (((c * p.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (Set.Ioi 0 ×ˢ Set.univ) :=
  Complex.continuous_ofReal.comp_continuousOn <|
    (continuousOn_const.mul continuousOn_fst).rpow_const fun _ hp ↦
      Or.inl (mul_pos hc hp.1).ne'

private lemma integrable_exp_osc_gaussian {ξ ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : ℝ ↦
      Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ))) := by
  refine (integrable_exp_neg_mul_sq hε).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_exp_neg_ofReal_sq]

private lemma norm_bogoliubovIdAlpha_le {ν ξ ε : ℝ} (hε : 0 < ε) :
    ‖bogoliubovIdAlphaReg ν ξ ε‖ ≤ (2 * Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-ε * x ^ 2) := by
  rw [bogoliubovIdAlphaReg_apply, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by norm_cast; exact abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_exp_neg_mul_sq hε)
    (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_exp_neg_ofReal_sq]

private lemma continuous_bogoliubovIdAlpha {ν ε : ℝ} (hε : 0 < ε) :
    Continuous fun ω : ℝ ↦ bogoliubovIdAlphaReg ν ω ε := by
  refine (continuous_const.mul (continuous_of_dominated
    (fun ω ↦ by fun_prop) (fun ω ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_exp_neg_mul_sq hε) (Eventually.of_forall fun x ↦ ?_))).congr
    fun ω ↦ (bogoliubovIdAlphaReg_apply ν ω ε).symm
  · rw [norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_exp_neg_ofReal_sq]
  · fun_prop

/-- Gaussian-regularized null-surface Fourier projection of `nullFieldExpansion a₁ b₁ u₁`
against `(2π)^(-1/2) exp (i ν u₁) exp (-ε u₁²)` recovers `a₁ ν / √(2ν)` as `ε → 0⁺`. -/
theorem tendsto_nullFieldProjection_id {a₁ b₁ : ℝ → ℂ}
    (ha_cont : Continuous a₁) (ha_supp : HasCompactSupport a₁)
    (hb_cont : Continuous b₁) (hb_supp : HasCompactSupport b₁)
    {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun ε : ℝ ↦ ∫ u₁ : ℝ, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν * u₁ : ℝ) : ℂ)) *
        Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ))) *
        nullFieldExpansion a₁ b₁ u₁)
      (𝓝[>] (0 : ℝ)) (𝓝 (a₁ ν / (Real.sqrt (2 * ν) : ℂ))) := by
  let f_pos : ℝ → ℂ := fun ω ↦
    if 0 < ω then (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * a₁ ω else 0
  let f_neg : ℝ → ℂ := fun ω ↦
    if 0 < -ω then (((2 * (-ω)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * b₁ (-ω) else 0
  have hf_pos_int : Integrable f_pos := integrable_pos_weighted_ofReal ha_cont ha_supp
  have hf_neg_int : Integrable f_neg := (integrable_pos_weighted_ofReal hb_cont hb_supp).comp_neg
  have hf_pos_cont : ContinuousAt f_pos ν := by
    have hev : f_pos =ᶠ[𝓝 ν] fun ω ↦ (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * a₁ ω :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hν) fun ω (hω : 0 < ω) ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hω h
    exact ContinuousAt.congr ((Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const _ _ (Or.inl (mul_pos two_pos hν).ne')).comp
        (continuous_const.mul continuous_id).continuousAt)).mul ha_cont.continuousAt) hev.symm
  have hf_neg_cont : ContinuousAt f_neg ν :=
    ContinuousAt.congr continuousAt_const (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hν)
      fun ω (hω : 0 < ω) ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)).symm)
  have ht_pos := Complex.tendsto_fourier_gaussian_of_integrable hf_pos_int hf_pos_cont
  have ht_neg := Complex.tendsto_fourier_gaussian_of_integrable hf_neg_int hf_neg_cont
  have hlim_pos : f_pos ν = a₁ ν / (Real.sqrt (2 * ν) : ℂ) := by
    simp only [f_pos, hν, ↓reduceIte, Real.sqrt_eq_rpow,
      Real.rpow_neg (mul_pos two_pos hν).le, Complex.ofReal_inv]
    ring
  rw [hlim_pos] at ht_pos
  have hlim_neg : f_neg ν = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
  rw [hlim_neg] at ht_neg
  have ht_sum := ht_pos.add ht_neg
  rw [add_zero] at ht_sum
  refine ht_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let F : ℝ → ℝ → ℂ := fun ω u₁ ↦
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ν * u₁ : ℝ) : ℂ)) *
      Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ))) *
      ((((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (a₁ ω * Complex.exp (-(Complex.I * ((ω * u₁ : ℝ) : ℂ))) +
         b₁ ω * Complex.exp (Complex.I * ((ω * u₁ : ℝ) : ℂ))))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
    have h1 := continuousOn_rpow_neg_half_mul (4 * Real.pi) (by positivity)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν * p.2 : ℝ) : ℂ)) *
        Complex.exp (-((ε : ℂ) * (p.2 ^ 2 : ℝ)))) := by fun_prop
    have h3 : Continuous (fun p : ℝ × ℝ ↦
        a₁ p.1 * Complex.exp (-(Complex.I * ((p.1 * p.2 : ℝ) : ℂ))) +
          b₁ p.1 * Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))) := by
      refine (ha_cont.comp continuous_fst).mul ?_ |>.add
        ((hb_cont.comp continuous_fst).mul ?_) <;> fun_prop
    exact h2.continuousOn.mul (h1.mul h3.continuousOn)
  let g₁ : ℝ → ℝ := fun ω ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
    (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (ω ^ (-(1 / 2 : ℝ)) * (‖a₁ ω‖ + ‖b₁ ω‖))
  have hg₁ : Integrable g₁ (volume.restrict (Set.Ioi 0)) :=
    IntegrableOn.congr_fun (((integrableOn_rpow_neg_half_mul_norm ha_cont ha_supp).add
      (integrableOn_rpow_neg_half_mul_norm hb_cont hb_supp)).const_mul
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi) ^ (-(1 / 2 : ℝ))))
      (fun ω _ ↦ by dsimp only [g₁]; simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (hg₁.mul_prod (integrable_exp_neg_mul_sq hε)).mono' hF_meas ?_
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with
      p ⟨(hp : 0 < p.1), _⟩
    dsimp only [Function.uncurry, F, g₁]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_exp_I_mul_ofReal, mul_one,
      norm_exp_neg_ofReal_sq, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.mul_rpow (by positivity) hp.le]
    have htri : ‖a₁ p.1 * Complex.exp (-(Complex.I * ((p.1 * p.2 : ℝ) : ℂ))) +
        b₁ p.1 * Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ ≤ ‖a₁ p.1‖ + ‖b₁ p.1‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal, norm_exp_I_mul_ofReal, mul_one, mul_one])
    calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * p.2 ^ 2) *
          ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * p.1 ^ (-(1 / 2 : ℝ)) *
            ‖a₁ p.1 * Complex.exp (-(Complex.I * ((p.1 * p.2 : ℝ) : ℂ))) +
              b₁ p.1 * Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖)
        ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * p.2 ^ 2) *
            ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * p.1 ^ (-(1 / 2 : ℝ)) *
              (‖a₁ p.1‖ + ‖b₁ p.1‖)) := by gcongr
      _ = _ := by ring
  have hpull : (∫ u₁ : ℝ, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ν * u₁ : ℝ) : ℂ)) *
      Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ))) * nullFieldExpansion a₁ b₁ u₁) =
      ∫ ω in Set.Ioi 0, ∫ u₁ : ℝ, F ω u₁ := by
    rw [MeasureTheory.integral_integral_swap hF_int]
    refine integral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
    dsimp only; rw [nullFieldExpansion_apply, ← integral_const_mul]
  have hinner : ∀ ω ∈ Set.Ioi (0 : ℝ), ∫ u₁ : ℝ, F ω u₁ =
      bogoliubovIdAlphaReg ν ω ε * f_pos ω +
        bogoliubovIdBetaReg ν ω ε * (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * b₁ ω := by
    intro ω (hω : 0 < ω)
    have hcongr : (∫ u₁ : ℝ, F ω u₁) = ∫ u₁ : ℝ,
        ((((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * a₁ ω * (2 * Real.pi : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (((ν - ω) * u₁ : ℝ) : ℂ)) *
              Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ)))) +
          ((((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * b₁ ω * (2 * Real.pi : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (((ν + ω) * u₁ : ℝ) : ℂ)) *
              Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ)))) := by
      refine integral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
      dsimp only [F]
      rw [show (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ν * u₁ : ℝ) : ℂ)) *
          Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ))) *
          ((((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (a₁ ω * Complex.exp (-(Complex.I * ((ω * u₁ : ℝ) : ℂ))) +
             b₁ ω * Complex.exp (Complex.I * ((ω * u₁ : ℝ) : ℂ)))) =
          ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((4 * Real.pi * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (a₁ ω * (Complex.exp (Complex.I * ((ν * u₁ : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((ω * u₁ : ℝ) : ℂ)))) *
              Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ))) +
             b₁ ω * (Complex.exp (Complex.I * ((ν * u₁ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ω * u₁ : ℝ) : ℂ))) *
              Complex.exp (-((ε : ℂ) * (u₁ ^ 2 : ℝ)))) by ring,
        prefactor_two_mul_four_pi hω, ← Complex.exp_add, ← Complex.exp_add]
      have hs1 : Complex.I * ((ν * u₁ : ℝ) : ℂ) + -(Complex.I * ((ω * u₁ : ℝ) : ℂ)) =
          Complex.I * (((ν - ω) * u₁ : ℝ) : ℂ) := by push_cast; ring
      have hs2 : Complex.I * ((ν * u₁ : ℝ) : ℂ) + Complex.I * ((ω * u₁ : ℝ) : ℂ) =
          Complex.I * (((ν + ω) * u₁ : ℝ) : ℂ) := by push_cast; ring
      rw [hs1, hs2]; ring
    rw [hcongr, integral_add ((integrable_exp_osc_gaussian hε).const_mul _)
        ((integrable_exp_osc_gaussian hε).const_mul _),
      integral_const_mul, integral_const_mul, bogoliubovIdAlphaReg_apply,
      bogoliubovIdBetaReg_apply]
    simp only [f_pos, hω, ↓reduceIte]; ring
  have hint_pos : IntegrableOn (fun ω ↦ bogoliubovIdAlphaReg ν ω ε * f_pos ω) (Set.Ioi 0) :=
    (hf_pos_int.integrableOn).bdd_mul (continuous_bogoliubovIdAlpha hε).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_bogoliubovIdAlpha_le hε)
  have hint_neg : IntegrableOn (fun ω ↦
      bogoliubovIdBetaReg ν ω ε * (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * b₁ ω) (Set.Ioi 0) := by
    have hbi := IntegrableOn.congr_fun
      ((integrable_pos_weighted_ofReal hb_cont hb_supp).restrict (s := Set.Ioi 0))
      (fun ω (hω : 0 < ω) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hω h) measurableSet_Ioi
    have hcb : Continuous fun ω : ℝ ↦ bogoliubovIdBetaReg ν ω ε :=
      ((continuous_bogoliubovIdAlpha (ν := ν) hε).comp continuous_neg).congr fun ω ↦ by
        simp only [Function.comp_apply, bogoliubovIdAlphaReg_apply, bogoliubovIdBetaReg_apply,
          sub_neg_eq_add]
    have hle_const : ∀ ω : ℝ, ‖bogoliubovIdBetaReg ν ω ε‖ ≤
        (2 * Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-ε * x ^ 2) := fun ω ↦ by
      have hle := norm_bogoliubovIdAlpha_le (ν := ν) (ξ := -ω) hε
      rwa [bogoliubovIdAlphaReg_apply, show ν - (-ω) = ν + ω by ring,
        ← bogoliubovIdBetaReg_apply] at hle
    exact IntegrableOn.congr_fun
      (hbi.bdd_mul hcb.aestronglyMeasurable (Eventually.of_forall hle_const))
      (fun ω _ ↦ by ring) measurableSet_Ioi
  rw [hpull, setIntegral_congr_fun measurableSet_Ioi hinner, integral_add hint_pos hint_neg]
  have h1 : (∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ,
        Complex.exp (Complex.I * (((ν - ω) * x : ℝ) : ℂ)) *
          Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) * f_pos ω) =
      ∫ ω in Set.Ioi 0, bogoliubovIdAlphaReg ν ω ε * f_pos ω := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
      (fun ω (hω : ¬ 0 < ω) ↦ by simp [f_pos, hω])]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by rw [bogoliubovIdAlphaReg_apply]
  have h2 : (∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ,
        Complex.exp (Complex.I * (((ν - ω) * x : ℝ) : ℂ)) *
          Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) * f_neg ω) =
      ∫ ω in Set.Ioi 0, bogoliubovIdBetaReg ν ω ε *
        (((2 * ω) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * b₁ ω := by
    rw [← integral_neg_eq_self (fun ω : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ,
      Complex.exp (Complex.I * (((ν - ω) * x : ℝ) : ℂ)) *
        Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ)))) * f_neg ω) volume,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
        (fun ω (hω : ¬ 0 < ω) ↦ by simp [f_neg, hω])]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
    simp only [f_neg, neg_neg, hω, ↓reduceIte, sub_neg_eq_add, ← bogoliubovIdBetaReg_apply]; ring
  rw [h1, h2]

private lemma integrable_norm_fourier_mellin_exp_val {a ω₀ δ ε s : ℝ}
    (ha : 0 < a) (hω₀ : 0 < ω₀) (hδ : 0 < δ) (hε : 0 < ε) (hs : s = -1 ∨ s = 1) :
    Integrable (fun x : ℝ ↦ Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
        (ω₀ / a * Real.exp (s * a * x)) ^ δ) ∧
      ∫ x : ℝ, Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
        (ω₀ / a * Real.exp (s * a * x)) ^ δ = a⁻¹ * ε ^ (-δ) * Real.Gamma δ := by
  have hintC : Integrable fun x : ℝ ↦
      Complex.exp (Complex.I * ((0 * x : ℝ) : ℂ) -
        (ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by
    rcases hs with rfl | rfl
    · simpa only [neg_one_mul] using Complex.integrable_exp_fourier_mellin_neg_exp (ω := 0) ha
        (div_pos hω₀ ha) hδ (by simpa using hε : (0 : ℝ) < (ε : ℂ).re)
    · simpa only [one_mul] using Complex.integrable_exp_fourier_mellin_pos_exp (ω := 0) ha
        (div_pos hω₀ ha) hδ (by simpa using hε : (0 : ℝ) < (ε : ℂ).re)
  have hevalC : ∫ x : ℝ, Complex.exp (Complex.I * ((0 * x : ℝ) : ℂ) -
        (ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
        ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) =
      (a : ℂ)⁻¹ * ((ω₀ / a : ℝ) : ℂ) ^ (Complex.I * ((0 / a : ℝ) : ℂ)) *
        Complex.exp (-((δ : ℂ) - Complex.I * ((0 / a : ℝ) : ℂ)) * Complex.log (ε : ℂ)) *
        Complex.Gamma ((δ : ℂ) - Complex.I * ((0 / a : ℝ) : ℂ)) := by
    rcases hs with rfl | rfl
    · simpa only [neg_one_mul] using Complex.integral_exp_fourier_mellin_neg_exp (ω := 0) ha
        (div_pos hω₀ ha) hδ (by simpa using hε : (0 : ℝ) < (ε : ℂ).re)
    · have h := Complex.integral_exp_fourier_mellin_pos_exp (ω := 0) ha
        (div_pos hω₀ ha) hδ (by simpa using hε : (0 : ℝ) < (ε : ℂ).re)
      simpa only [one_mul, zero_div, Complex.ofReal_zero, mul_zero, sub_zero, neg_zero,
        add_zero] using h
  have hnorm : (fun x : ℝ ↦ Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
      (ω₀ / a * Real.exp (s * a * x)) ^ δ) = fun x : ℝ ↦
      ‖Complex.exp (Complex.I * ((0 * x : ℝ) : ℂ) -
          (ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
        ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ)‖ := by
    ext x
    have hu : 0 < ω₀ / a * Real.exp (s * a * x) := mul_pos (div_pos hω₀ ha) (Real.exp_pos _)
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.ofReal_re]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  refine ⟨hnorm ▸ hintC.norm, ?_⟩
  have hL : (∫ x : ℝ, Complex.exp (Complex.I * ((0 * x : ℝ) : ℂ) -
      (ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ)) =
      ((∫ x : ℝ, Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
        (ω₀ / a * Real.exp (s * a * x)) ^ δ : ℝ) : ℂ) := by
    have hre := Complex.ofRealCLM.integral_comp_comm (hnorm ▸ hintC.norm)
    simp only [Complex.ofRealCLM_apply] at hre
    rw [← hre]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hu : 0 < ω₀ / a * Real.exp (s * a * x) := mul_pos (div_pos hω₀ ha) (Real.exp_pos _)
    dsimp only
    rw [zero_mul, Complex.ofReal_zero, mul_zero, zero_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_mul]
  have hR : (a : ℂ)⁻¹ * ((ω₀ / a : ℝ) : ℂ) ^ (Complex.I * ((0 / a : ℝ) : ℂ)) *
      Complex.exp (-((δ : ℂ) - Complex.I * ((0 / a : ℝ) : ℂ)) * Complex.log (ε : ℂ)) *
      Complex.Gamma ((δ : ℂ) - Complex.I * ((0 / a : ℝ) : ℂ)) =
      ((a⁻¹ * ε ^ (-δ) * Real.Gamma δ : ℝ) : ℂ) := by
    simp only [zero_div, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one, sub_zero]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_log hε.le, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (-δ) (Real.log ε),
      ← Real.rpow_def_of_pos hε, Complex.Gamma_ofReal]
    push_cast; ring
  exact Complex.ofReal_inj.mp (hL ▸ hR ▸ hevalC)

private lemma nullFieldProjection_exp_aux {a₀ b₀ : ℝ → ℂ}
    (ha_cont : Continuous a₀) (ha_supp : HasCompactSupport a₀)
    (hb_cont : Continuous b₀) (hb_supp : HasCompactSupport b₀)
    {a ν δ ε s : ℝ} (ha : 0 < a) (hν : 0 < ν) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : s = -1 ∨ s = 1) :
    ∫ x : ℝ, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
        nullFieldExpansion
          (fun ω₀ ↦ ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) * a₀ ω₀)
          (fun ω₀ ↦ ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) * b₀ ω₀)
          (s * a⁻¹ * Real.exp (s * a * x)) =
      (((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ ω₀ in Set.Ioi 0,
        (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ν / ω₀) : ℂ) *
          ((∫ x : ℝ, Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ) -
              ((ε : ℂ) + (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
              ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ)) * a₀ ω₀ +
           (∫ x : ℝ, Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ) -
              ((ε : ℂ) - (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
              ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ)) * b₀ ω₀) := by
  let G : ℝ → ℝ → ℂ := fun ω₀ x ↦
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
      ((((4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
          Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) *
          (a₀ ω₀ * Complex.exp (-(Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))) +
           b₀ ω₀ * Complex.exp (Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ)))))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
    intro p ⟨(hp : 0 < p.1), _⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (((4 * Real.pi * q.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
        p := Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
        (continuous_const.mul continuous_fst).continuousAt)
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦
        ((q.1 / a * Real.exp (s * a * q.2) : ℝ) : ℂ) ^ (δ : ℂ)) p := by
      refine ContinuousAt.comp (x := p) (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2
        (mul_pos (div_pos hp ha) (Real.exp_pos _)))) ?_
      exact Complex.continuous_ofReal.continuousAt.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ q.1 / a * Real.exp (s * a * q.2)).continuousAt
    have ha0 : ContinuousAt (fun q : ℝ × ℝ ↦ a₀ q.1) p :=
      ha_cont.continuousAt.comp continuous_fst.continuousAt
    have hb0 : ContinuousAt (fun q : ℝ × ℝ ↦ b₀ q.1) p :=
      hb_cont.continuousAt.comp continuous_fst.continuousAt
    fun_prop (disch := positivity)
  have hG_bound : ∀ ω₀ : ℝ, 0 < ω₀ → ∀ x : ℝ, ‖G ω₀ x‖ ≤
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) *
        (‖a₀ ω₀‖ + ‖b₀ ω₀‖)) *
      (Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
        (ω₀ / a * Real.exp (s * a * x)) ^ δ) := by
    intro ω₀ hω₀ x
    have hu : 0 < ω₀ / a * Real.exp (s * a * x) := mul_pos (div_pos hω₀ ha) (Real.exp_pos _)
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.ofReal_re, Complex.norm_exp,
      show (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))).re =
        -(ε * (ω₀ / a * Real.exp (s * a * x))) by
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]]
    have htri : ‖a₀ ω₀ * Complex.exp (-(Complex.I *
          ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))) +
        b₀ ω₀ * Complex.exp (Complex.I *
          ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))‖ ≤ ‖a₀ ω₀‖ + ‖b₀ ω₀‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal, norm_exp_I_mul_ofReal, mul_one, mul_one])
    calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) *
          ((ω₀ / a * Real.exp (s * a * x)) ^ δ * Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
            ‖a₀ ω₀ * Complex.exp (-(Complex.I *
                ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))) +
              b₀ ω₀ * Complex.exp (Complex.I *
                ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))‖))
        ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) *
            ((ω₀ / a * Real.exp (s * a * x)) ^ δ *
              Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) * (‖a₀ ω₀‖ + ‖b₀ ω₀‖))) := by
          gcongr
      _ = _ := by ring
  have hG_int : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω₀ (hω₀ : 0 < ω₀)
      have hint := (integrable_norm_fourier_mellin_exp_val ha hω₀ hδ hε hs).1
      have hG_x_cont : Continuous (G ω₀) := continuous_iff_continuousAt.2 fun x ↦ by
        have hu : 0 < ω₀ / a * Real.exp (s * a * x) := mul_pos (div_pos hω₀ ha) (Real.exp_pos _)
        let fpow : ℂ → ℂ := fun z ↦ z ^ (δ : ℂ)
        let gexp : ℝ → ℝ := fun t ↦ ω₀ / a * Real.exp (s * a * t)
        have h1 : ContinuousAt (fpow ∘ Complex.ofReal) (gexp x) :=
          (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hu)).comp
            Complex.continuous_ofReal.continuousAt
        have hc1 : ContinuousAt
            (fun t : ℝ ↦ ((ω₀ / a * Real.exp (s * a * t) : ℝ) : ℂ) ^ (δ : ℂ)) x :=
          h1.comp (by fun_prop : Continuous gexp).continuousAt
        fun_prop
      exact (hint.const_mul _).mono' hG_x_cont.aestronglyMeasurable
        (Eventually.of_forall (hG_bound ω₀ hω₀))
    · have hdom : IntegrableOn (fun ω₀ : ℝ ↦ (a⁻¹ * ε ^ (-δ) * Real.Gamma δ) *
          ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi) ^ (-(1 / 2 : ℝ))) *
          (ω₀ ^ (-(1 / 2 : ℝ)) * (‖a₀ ω₀‖ + ‖b₀ ω₀‖))) (Set.Ioi 0) :=
        IntegrableOn.congr_fun (((integrableOn_rpow_neg_half_mul_norm ha_cont ha_supp).add
          (integrableOn_rpow_neg_half_mul_norm hb_cont hb_supp)).const_mul
          ((a⁻¹ * ε ^ (-δ) * Real.Gamma δ) *
            ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi) ^ (-(1 / 2 : ℝ)))))
          (fun ω₀ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      refine hdom.mono' hG_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω₀ (hω₀ : 0 < ω₀)
      obtain ⟨hint, hval⟩ := integrable_norm_fourier_mellin_exp_val ha hω₀ hδ hε hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x : ℝ, ‖G ω₀ x‖
          ≤ ∫ x : ℝ, ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) *
              (‖a₀ ω₀‖ + ‖b₀ ω₀‖)) *
              (Real.exp (-(ε * (ω₀ / a * Real.exp (s * a * x)))) *
                (ω₀ / a * Real.exp (s * a * x)) ^ δ) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hint.const_mul _) (Eventually.of_forall (hG_bound ω₀ hω₀))
        _ = (a⁻¹ * ε ^ (-δ) * Real.Gamma δ) *
              ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi) ^ (-(1 / 2 : ℝ))) *
              (ω₀ ^ (-(1 / 2 : ℝ)) * (‖a₀ ω₀‖ + ‖b₀ ω₀‖)) := by
            rw [integral_const_mul, hval, Real.mul_rpow (by positivity) hω₀.le]; ring
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hL : (∫ x : ℝ, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
      nullFieldExpansion
        (fun ω₀ ↦ ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
          Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) * a₀ ω₀)
        (fun ω₀ ↦ ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
          Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) * b₀ ω₀)
        (s * a⁻¹ * Real.exp (s * a * x))) =
      ∫ ω₀ in Set.Ioi 0, ∫ x : ℝ, G ω₀ x := by
    rw [hswap]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [nullFieldExpansion_apply, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω₀ _ ↦ by dsimp only [G]; ring
  rw [hL, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω₀ (hω₀ : 0 < ω₀) ↦ ?_
  have hz1 : (0 : ℝ) < ((ε : ℂ) + (s : ℂ) * Complex.I).re := by simpa using hε
  have hz2 : (0 : ℝ) < ((ε : ℂ) - (s : ℂ) * Complex.I).re := by simpa using hε
  have hi1 : Integrable fun x : ℝ ↦
      Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ) -
        ((ε : ℂ) + (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
        ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by
    rcases hs with rfl | rfl
    · simpa only [neg_one_mul] using
        Complex.integrable_exp_fourier_mellin_neg_exp ha (div_pos hω₀ ha) hδ hz1
    · simpa only [one_mul] using
        Complex.integrable_exp_fourier_mellin_pos_exp ha (div_pos hω₀ ha) hδ hz1
  have hi2 : Integrable fun x : ℝ ↦
      Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ) -
        ((ε : ℂ) - (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
        ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by
    rcases hs with rfl | rfl
    · simpa only [neg_one_mul] using
        Complex.integrable_exp_fourier_mellin_neg_exp ha (div_pos hω₀ ha) hδ hz2
    · simpa only [one_mul] using
        Complex.integrable_exp_fourier_mellin_pos_exp ha (div_pos hω₀ ha) hδ hz2
  have hcongr : (∫ x : ℝ, G ω₀ x) = ∫ x : ℝ,
      ((((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ν / ω₀) : ℂ)) * a₀ ω₀) *
          (Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ) -
            ((ε : ℂ) + (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
            ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ)) +
        ((((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ν / ω₀) : ℂ)) * b₀ ω₀) *
          (Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ) -
            ((ε : ℂ) - (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) *
            ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [show (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
        ((((4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) *
            (a₀ ω₀ * Complex.exp
                (-(Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))) +
             b₀ ω₀ * Complex.exp
                (Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ))))) =
        ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((4 * Real.pi * ω₀) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
          (a₀ ω₀ * (Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) *
            Complex.exp (-(Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ)))) +
           b₀ ω₀ * (Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ)))) by
          ring,
      prefactor_sqrt_ratio hν hω₀, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hae : Complex.I * ((ν * x : ℝ) : ℂ) +
        -((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) +
        -(Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ)) =
        Complex.I * ((ν * x : ℝ) : ℂ) -
          ((ε : ℂ) + (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) := by
      push_cast; ring
    have hbe : Complex.I * ((ν * x : ℝ) : ℂ) +
        -((ε : ℂ) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ)) +
        Complex.I * ((ω₀ * (s * a⁻¹ * Real.exp (s * a * x)) : ℝ) : ℂ) =
        Complex.I * ((ν * x : ℝ) : ℂ) -
          ((ε : ℂ) - (s : ℂ) * Complex.I) * ((ω₀ / a * Real.exp (s * a * x) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hae, hbe]; ring
  rw [hcongr, integral_add (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- Regulated characteristic null-surface Fourier projection of `nullFieldExpansion` along
`U_M(x) = -a⁻¹ exp (-a x)` equals the exact `bogoliubov{Alpha,Beta}NegReg` mode overlap. -/
theorem nullFieldProjection_negExp {a₀ b₀ : ℝ → ℂ}
    (ha_cont : Continuous a₀) (ha_supp : HasCompactSupport a₀)
    (hb_cont : Continuous b₀) (hb_supp : HasCompactSupport b₀)
    {a ν δ ε : ℝ} (ha : 0 < a) (hν : 0 < ν) (hδ : 0 < δ) (hε : 0 < ε) :
    ∫ x : ℝ, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
        nullFieldExpansion
          (fun ω₀ ↦ ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ))) * a₀ ω₀)
          (fun ω₀ ↦ ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ))) * b₀ ω₀)
          (-a⁻¹ * Real.exp (-a * x)) =
      (((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ ω₀ in Set.Ioi 0,
          (bogoliubovAlphaNegReg a ν ω₀ δ ε * a₀ ω₀ -
           bogoliubovBetaNegReg a ν ω₀ δ ε * b₀ ω₀) := by
  have h := nullFieldProjection_exp_aux ha_cont ha_supp hb_cont hb_supp ha hν hδ hε (Or.inl rfl)
  have hneg1 : ∀ r : ℝ, (-1 : ℝ) * r = -r := fun r ↦ by ring
  simp only [hneg1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg,
    sub_neg_eq_add] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ω₀ _ ↦ ?_
  rw [bogoliubovAlphaNegReg_apply, bogoliubovBetaNegReg_apply]
  ring

/-- Regulated characteristic null-surface Fourier projection of `nullFieldExpansion` along
`U_M(x) = a⁻¹ exp (a x)` equals the exact `bogoliubov{Alpha,Beta}PosReg` mode overlap. -/
theorem nullFieldProjection_posExp {a₀ b₀ : ℝ → ℂ}
    (ha_cont : Continuous a₀) (ha_supp : HasCompactSupport a₀)
    (hb_cont : Continuous b₀) (hb_supp : HasCompactSupport b₀)
    {a ν δ ε : ℝ} (ha : 0 < a) (hν : 0 < ν) (hδ : 0 < δ) (hε : 0 < ε) :
    ∫ x : ℝ, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν * x : ℝ) : ℂ)) *
        nullFieldExpansion
          (fun ω₀ ↦ ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ))) * a₀ ω₀)
          (fun ω₀ ↦ ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) *
            Complex.exp (-((ε : ℂ) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ))) * b₀ ω₀)
          (a⁻¹ * Real.exp (a * x)) =
      (((2 * ν) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ ω₀ in Set.Ioi 0,
          (bogoliubovAlphaPosReg a ν ω₀ δ ε * a₀ ω₀ -
           bogoliubovBetaPosReg a ν ω₀ δ ε * b₀ ω₀) := by
  have h := nullFieldProjection_exp_aux ha_cont ha_supp hb_cont hb_supp ha hν hδ hε (Or.inr rfl)
  simp only [one_mul, Complex.ofReal_one] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ω₀ _ ↦ ?_
  rw [bogoliubovAlphaPosReg_apply, bogoliubovBetaPosReg_apply]
  ring

/-! ### 2. Sector Thermal Spectrum and Bogoliubov Classification of Secs. V–VI Maps -/

/-- Full Bogoliubov amplitude limit, Planck Boltzmann ratio, Bose-Einstein occupation density,
and Unruh temperature `T = a / (2π)` for any negative-exponential chiral sector
`Y(x) = -a⁻¹ exp (-a x)`. -/
theorem bogoliubov_sector_thermal_neg {a ν ω₀ : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaNegReg a ν ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a ν ω₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaNegReg a ν ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a ν ω₀)) ∧
      ‖bogoliubovBetaNegConj a ν ω₀‖ ^ 2 / ‖bogoliubovAlphaNegConj a ν ω₀‖ ^ 2 =
        Real.exp (-(2 * Real.pi * ν / a)) ∧
      ‖bogoliubovBetaNegConj a ν ω₀‖ ^ 2 /
          (‖bogoliubovAlphaNegConj a ν ω₀‖ ^ 2 - ‖bogoliubovBetaNegConj a ν ω₀‖ ^ 2) =
        1 / (Real.exp (ν / unruhTemperature a) - 1) ∧
      2 * Real.pi * ν / a = ν / unruhTemperature a ∧
      unruhTemperature a = a / (2 * Real.pi) :=
  ⟨tendsto_bogoliubovAlphaNegReg ha hν.ne' hω₀,
   tendsto_bogoliubovBetaNegReg ha hν.ne' hω₀,
   planckRatio_neg ha hν hω₀,
   by rw [← planck_exponent_eq_div_unruhTemperature]; exact planckNumberDensity_neg ha hν hω₀,
   planck_exponent_eq_div_unruhTemperature a ν,
   unruhTemperature_apply a⟩

/-- Full Bogoliubov amplitude limit, Planck Boltzmann ratio, Bose-Einstein occupation density,
and Unruh temperature `T = a / (2π)` for any positive-exponential chiral sector
`Y(x) = a⁻¹ exp (a x)`. -/
theorem bogoliubov_sector_thermal_pos {a ν ω₀ : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ν ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ν ω₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ν ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ν ω₀)) ∧
      ‖bogoliubovBetaPosConj a ν ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a ν ω₀‖ ^ 2 =
        Real.exp (-(2 * Real.pi * ν / a)) ∧
      ‖bogoliubovBetaPosConj a ν ω₀‖ ^ 2 /
          (‖bogoliubovAlphaPosConj a ν ω₀‖ ^ 2 - ‖bogoliubovBetaPosConj a ν ω₀‖ ^ 2) =
        1 / (Real.exp (ν / unruhTemperature a) - 1) ∧
      2 * Real.pi * ν / a = ν / unruhTemperature a ∧
      unruhTemperature a = a / (2 * Real.pi) :=
  ⟨tendsto_bogoliubovAlphaPosReg ha hν.ne' hω₀,
   tendsto_bogoliubovBetaPosReg ha hν.ne' hω₀,
   planckRatio_pos ha hν hω₀,
   by rw [← planck_exponent_eq_div_unruhTemperature]; exact planckNumberDensity_pos ha hν hω₀,
   planck_exponent_eq_div_unruhTemperature a ν,
   unruhTemperature_apply a⟩

private lemma stressTensor_idUniv_eq_zero (ℏ x : ℝ) :
    stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ))
      (centralCharge ℏ) x = 0 := by
  rw [stressTensorTransform_vacuum,
    show (fun s ↦ (idUnivDiffeomorph s : ℝ)) = id from funext coe_idUnivDiffeomorph_apply,
    Dynamics.schwarzian_id, mul_zero]

private lemma stressTensor_negExpIio_eq {a : ℝ} (ha : 0 < a) (ℏ x : ℝ) :
    stressTensorTransform (fun _ ↦ 0)
      (fun s ↦ (negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha) s : ℝ))
      (centralCharge ℏ) x = ℏ * a ^ 2 / (48 * Real.pi) := by
  have hfun : (fun s ↦ (negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne')
      (inv_pos.mpr ha) s : ℝ)) = fun s ↦ (-a⁻¹ * Real.exp (-a * s) + 0) /
        (0 * Real.exp (-a * s) + 1) := by
    ext s; rw [coe_negExpIioDiffeomorph_apply]; ring
  rw [hfun]
  refine unruhFlux_eq _ ?_
  rw [Dynamics.schwarzian_moebius_exp_mul (neg_ne_zero.mpr ha.ne')
    (by simp [ha.ne']) (by norm_num)]
  ring

private lemma stressTensor_expIoi_eq {a : ℝ} (ha : 0 < a) (ℏ x : ℝ) :
    stressTensorTransform (fun _ ↦ 0)
      (fun s ↦ (expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha) s : ℝ))
      (centralCharge ℏ) x = ℏ * a ^ 2 / (48 * Real.pi) := by
  have hfun : (fun s ↦ (expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha) s : ℝ)) =
      fun s ↦ (a⁻¹ * Real.exp (a * s) + 0) / (0 * Real.exp (a * s) + 1) := by
    ext s; rw [coe_expIoiDiffeomorph_apply]; ring
  rw [hfun]
  exact unruhFlux_eq _ (Dynamics.schwarzian_moebius_exp_mul ha.ne' (by simp [ha.ne']) (by norm_num))

/-- `HSRM` (Half-sided right movers map): right-moving sector `U_M = -a⁻¹ exp (-a u₁)` is
thermally excited at `T = a / (2π)` with flux `ℏ a² / (48π)` and `Neg` Bogoliubov amplitudes,
while the left-moving sector `V_M = v₁` remains in vacuum with vanishing `β` and zero flux. -/
theorem hsrm_bogoliubov_spectrum {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (ℏ u₁ v₁ : ℝ) :
    let Φ_U := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    let Φ_V := idUnivDiffeomorph
    (Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaNegReg a ω ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a ω ω₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaNegReg a ω ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a ω ω₀)) ∧
      ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaNegConj a ω ω₀‖ ^ 2 =
        Real.exp (-(2 * Real.pi * ω / a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_U s : ℝ)) (centralCharge ℏ) u₁ =
        ℏ * a ^ 2 / (48 * Real.pi)) ∧
      (Tendsto (fun ε : ℝ ↦ bogoliubovIdBetaReg ω ω₀ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_V s : ℝ)) (centralCharge ℏ) v₁ = 0) :=
  let h := bogoliubov_sector_thermal_neg ha hω hω₀
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2, stressTensor_negExpIio_eq ha ℏ u₁⟩,
   ⟨bogoliubovIdBeta_tendsto_zero hω hω₀, stressTensor_idUniv_eq_zero ℏ v₁⟩⟩

/-- `HSLM` (Half-sided left movers map): right-moving sector `U_M = u₁` remains in vacuum with
vanishing `β` and zero flux, while left-moving sector `V_M = a⁻¹ exp (a v₁)` is thermally
excited at `T = a / (2π)` with flux `ℏ a² / (48π)` and `Pos` Bogoliubov amplitudes. -/
theorem hslm_bogoliubov_spectrum {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (ℏ u₁ v₁ : ℝ) :
    let Φ_U := idUnivDiffeomorph
    let Φ_V := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    (Tendsto (fun ε : ℝ ↦ bogoliubovIdBetaReg ω ω₀ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_U s : ℝ)) (centralCharge ℏ) u₁ = 0) ∧
      (Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ω ω₀ p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ω ω₀)) ∧
        Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ω ω₀ p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ω ω₀)) ∧
        ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a ω ω₀‖ ^ 2 =
          Real.exp (-(2 * Real.pi * ω / a)) ∧
        unruhTemperature a = a / (2 * Real.pi) ∧
        stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_V s : ℝ)) (centralCharge ℏ) v₁ =
          ℏ * a ^ 2 / (48 * Real.pi)) :=
  let h := bogoliubov_sector_thermal_pos ha hω hω₀
  ⟨⟨bogoliubovIdBeta_tendsto_zero hω hω₀, stressTensor_idUniv_eq_zero ℏ u₁⟩,
   ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2, stressTensor_expIoi_eq ha ℏ v₁⟩⟩

/-- `RR1` (Right Rindler wedge): `U_M = -a⁻¹ exp (-a u₁)` (`Neg` sector) and
`V_M = a⁻¹ exp (a v₁)` (`Pos` sector) both exhibit Planckian particle density at Unruh
temperature `T = a / (2π)` and stress-energy flux `ℏ a² / (48π)`. -/
theorem rr1_bogoliubov_spectrum {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (ℏ u₁ v₁ : ℝ) :
    let Φ_U := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    let Φ_V := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaNegConj a ω ω₀‖ ^ 2 =
        Real.exp (-(ω / unruhTemperature a)) ∧
      ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a ω ω₀‖ ^ 2 =
        Real.exp (-(ω / unruhTemperature a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_U s : ℝ)) (centralCharge ℏ) u₁ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_V s : ℝ)) (centralCharge ℏ) v₁ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hn := bogoliubov_sector_thermal_neg ha hω hω₀
  let hp := bogoliubov_sector_thermal_pos ha hω hω₀
  ⟨by rw [← hn.2.2.2.2.1]; exact hn.2.2.1,
   by rw [← hp.2.2.2.2.1]; exact hp.2.2.1,
   hn.2.2.2.2.2, stressTensor_negExpIio_eq ha ℏ u₁, stressTensor_expIoi_eq ha ℏ v₁⟩

/-- `LR1` (Left Rindler wedge): `U_M = a⁻¹ exp (a u₁)` (`Pos` sector) and
`V_M = -a⁻¹ exp (-a v₁)` (`Neg` sector) both exhibit Planckian particle density at Unruh
temperature `T = a / (2π)` and stress-energy flux `ℏ a² / (48π)`. -/
theorem lr1_bogoliubov_spectrum {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (ℏ u₁ v₁ : ℝ) :
    let Φ_U := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    let Φ_V := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a ω ω₀‖ ^ 2 =
        Real.exp (-(ω / unruhTemperature a)) ∧
      ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaNegConj a ω ω₀‖ ^ 2 =
        Real.exp (-(ω / unruhTemperature a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_U s : ℝ)) (centralCharge ℏ) u₁ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (Φ_V s : ℝ)) (centralCharge ℏ) v₁ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hp := bogoliubov_sector_thermal_pos ha hω hω₀
  let hn := bogoliubov_sector_thermal_neg ha hω hω₀
  ⟨by rw [← hp.2.2.2.2.1]; exact hp.2.2.1,
   by rw [← hn.2.2.2.2.1]; exact hn.2.2.1,
   hp.2.2.2.2.2, stressTensor_expIoi_eq ha ℏ u₁, stressTensor_negExpIio_eq ha ℏ v₁⟩

/-- `FM` (Future Milne universe): symmetric positive-exponential maps
`U_M = a⁻¹ exp (a u₁)` and `V_M = a⁻¹ exp (a v₁)` yield `bogoliubovAlphaPosConj` matching
`(a / ω₀)^{i Ω / a} = (ω₀ / a)^{-i Ω / a}`, Planck ratio `exp (-2π Ω / a)`, temperature
`T = a / (2π)`, and symmetric thermal flux `ℏ a² / (48π)`. -/
theorem fm_bogoliubov_spectrum {a Ω ω₀ : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) (hω₀ : 0 < ω₀)
    (ℏ u₁ v₁ : ℝ) :
    let φ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    bogoliubovAlphaPosConj a Ω ω₀ =
        ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (Ω / ω₀) : ℂ) *
          ((a / ω₀ : ℝ) : ℂ) ^ (Complex.I * ((Ω / a : ℝ) : ℂ)) *
          Complex.exp ((Real.pi * Ω / (2 * a) : ℝ) : ℂ) *
          Complex.Gamma (Complex.I * ((Ω / a : ℝ) : ℂ)) ∧
      ‖bogoliubovBetaPosConj a Ω ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a Ω ω₀‖ ^ 2 =
        Real.exp (-(2 * Real.pi * Ω / a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) u₁ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) v₁ =
        ℏ * a ^ 2 / (48 * Real.pi) := by
  have hp := bogoliubov_sector_thermal_pos ha hΩ hω₀
  refine ⟨?_, hp.2.2.1, hp.2.2.2.2.2,
    stressTensor_expIoi_eq ha ℏ u₁, stressTensor_expIoi_eq ha ℏ v₁⟩
  rw [bogoliubovAlphaPosConj_apply, cpow_div_neg_eq_cpow_div hω₀ ha]

/-- `PM` (Past Milne universe): symmetric negative-exponential maps
`U_M = -a⁻¹ exp (-a u₁)` and `V_M = -a⁻¹ exp (-a v₁)` yield `bogoliubovAlphaNegConj` and
`bogoliubovBetaNegConj`, Planck ratio `exp (-2π Ω / a)`, temperature `T = a / (2π)`, and
symmetric thermal flux `ℏ a² / (48π)`. -/
theorem pm_bogoliubov_spectrum {a Ω ω₀ : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) (hω₀ : 0 < ω₀)
    (ℏ u₁ v₁ : ℝ) :
    let φ := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaNegReg a Ω ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a Ω ω₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaNegReg a Ω ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a Ω ω₀)) ∧
      ‖bogoliubovBetaNegConj a Ω ω₀‖ ^ 2 / ‖bogoliubovAlphaNegConj a Ω ω₀‖ ^ 2 =
        Real.exp (-(2 * Real.pi * Ω / a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) u₁ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) v₁ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hn := bogoliubov_sector_thermal_neg ha hΩ hω₀
  ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2.2,
   stressTensor_negExpIio_eq ha ℏ u₁, stressTensor_negExpIio_eq ha ℏ v₁⟩

/-- `RR1RM` (Half-sided Rindler-Rindler right-mover excited): relative to `|0_{R₁}⟩`,
`u₁ = -a⁻¹ exp (-a u₂)` produces `Neg` thermal Bogoliubov excitations at `T = a / (2π)`
with flux `ℏ a² / (48π)`, while `v₁ = v₂` yields `β = 0` and zero flux. -/
theorem rr1rm_bogoliubov_spectrum {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let u₁ := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    let v₁ := idUnivDiffeomorph
    (Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaNegReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a ν ω)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaNegReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a ν ω)) ∧
      ‖bogoliubovBetaNegConj a ν ω‖ ^ 2 / ‖bogoliubovAlphaNegConj a ν ω‖ ^ 2 =
        Real.exp (-(ν / unruhTemperature a)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (u₁ s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi)) ∧
      (Tendsto (fun ε : ℝ ↦ bogoliubovIdBetaReg ν ω ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        stressTensorTransform (fun _ ↦ 0) (fun s ↦ (v₁ s : ℝ)) (centralCharge ℏ) v₂ = 0) :=
  let hn := bogoliubov_sector_thermal_neg ha hν hω
  ⟨⟨hn.1, hn.2.1, by rw [← hn.2.2.2.2.1]; exact hn.2.2.1, stressTensor_negExpIio_eq ha ℏ u₂⟩,
   ⟨bogoliubovIdBeta_tendsto_zero hν hω, stressTensor_idUniv_eq_zero ℏ v₂⟩⟩

/-- `RR1LM` (Half-sided Rindler-Rindler left-mover excited): relative to `|0_{R₁}⟩`,
`u₁ = u₂` yields `β = 0` and zero flux, while `v₁ = a⁻¹ exp (a v₂)` produces `Pos` thermal
Bogoliubov excitations at `T = a / (2π)` with flux `ℏ a² / (48π)`. -/
theorem rr1lm_bogoliubov_spectrum {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let u₁ := idUnivDiffeomorph
    let v₁ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    (Tendsto (fun ε : ℝ ↦ bogoliubovIdBetaReg ν ω ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (u₁ s : ℝ)) (centralCharge ℏ) u₂ = 0) ∧
      (Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ν ω p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ν ω)) ∧
        Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ν ω p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ν ω)) ∧
        ‖bogoliubovBetaPosConj a ν ω‖ ^ 2 / ‖bogoliubovAlphaPosConj a ν ω‖ ^ 2 =
          Real.exp (-(ν / unruhTemperature a)) ∧
        stressTensorTransform (fun _ ↦ 0) (fun s ↦ (v₁ s : ℝ)) (centralCharge ℏ) v₂ =
          ℏ * a ^ 2 / (48 * Real.pi)) :=
  let hp := bogoliubov_sector_thermal_pos ha hν hω
  ⟨⟨bogoliubovIdBeta_tendsto_zero hν hω, stressTensor_idUniv_eq_zero ℏ u₂⟩,
   ⟨hp.1, hp.2.1, by rw [← hp.2.2.2.2.1]; exact hp.2.2.1, stressTensor_expIoi_eq ha ℏ v₂⟩⟩

/-- `RRR1` (Right Rindler-Rindler spacetime): relative to `|0_{R₁}⟩`,
`u₁ = -a⁻¹ exp (-a u₂)` (`Neg` sector) and `v₁ = a⁻¹ exp (a v₂)` (`Pos` sector) yield
Planckian excitations at `T = a / (2π)` and stress-energy fluxes `ℏ a² / (48π)`. -/
theorem rrr1_bogoliubov_spectrum {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let u₁ := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    let v₁ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    ‖bogoliubovBetaNegConj a ν ω‖ ^ 2 /
        (‖bogoliubovAlphaNegConj a ν ω‖ ^ 2 - ‖bogoliubovBetaNegConj a ν ω‖ ^ 2) =
        1 / (Real.exp (ν / unruhTemperature a) - 1) ∧
      ‖bogoliubovBetaPosConj a ν ω‖ ^ 2 /
          (‖bogoliubovAlphaPosConj a ν ω‖ ^ 2 - ‖bogoliubovBetaPosConj a ν ω‖ ^ 2) =
        1 / (Real.exp (ν / unruhTemperature a) - 1) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (u₁ s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (v₁ s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hn := bogoliubov_sector_thermal_neg ha hν hω
  let hp := bogoliubov_sector_thermal_pos ha hν hω
  ⟨hn.2.2.2.1, hp.2.2.2.1, hn.2.2.2.2.2,
   stressTensor_negExpIio_eq ha ℏ u₂, stressTensor_expIoi_eq ha ℏ v₂⟩

/-- `LRR1` (Left Rindler-Rindler diamond): relative to `|0_{R₁}⟩`,
`u₁ = a⁻¹ exp (a u₂)` (`Pos` sector) and `v₁ = -a⁻¹ exp (-a v₂)` (`Neg` sector) yield
Bose-Einstein occupation number density `1 / (exp (2π ν / a) - 1)`, temperature `T = a / (2π)`,
and stress-energy fluxes `ℏ a² / (48π)`. -/
theorem lrr1_bogoliubov_spectrum {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let u₁ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    let v₁ := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    ‖bogoliubovBetaPosConj a ν ω‖ ^ 2 /
        (‖bogoliubovAlphaPosConj a ν ω‖ ^ 2 - ‖bogoliubovBetaPosConj a ν ω‖ ^ 2) =
        1 / (Real.exp (2 * Real.pi * ν / a) - 1) ∧
      ‖bogoliubovBetaNegConj a ν ω‖ ^ 2 /
          (‖bogoliubovAlphaNegConj a ν ω‖ ^ 2 - ‖bogoliubovBetaNegConj a ν ω‖ ^ 2) =
        1 / (Real.exp (2 * Real.pi * ν / a) - 1) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (u₁ s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (v₁ s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨planckNumberDensity_pos ha hν hω, planckNumberDensity_neg ha hν hω,
   unruhTemperature_apply a, stressTensor_expIoi_eq ha ℏ u₂, stressTensor_negExpIio_eq ha ℏ v₂⟩

/-- `RR1FM` (Future Rindler-Milne universe): relative to `|0_{R₁}⟩`, symmetric maps
`u₁ = a⁻¹ exp (a u₂)` and `v₁ = a⁻¹ exp (a v₂)` yield `Pos` Bogoliubov excitations at
`T = a / (2π)` and symmetric stress-energy fluxes `ℏ a² / (48π)`. -/
theorem rr1fm_bogoliubov_spectrum {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let φ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ν ω)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ν ω)) ∧
      ‖bogoliubovBetaPosConj a ν ω‖ ^ 2 / ‖bogoliubovAlphaPosConj a ν ω‖ ^ 2 =
        Real.exp (-(ν / unruhTemperature a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hp := bogoliubov_sector_thermal_pos ha hν hω
  ⟨hp.1, hp.2.1, by rw [← hp.2.2.2.2.1]; exact hp.2.2.1, hp.2.2.2.2.2,
   stressTensor_expIoi_eq ha ℏ u₂, stressTensor_expIoi_eq ha ℏ v₂⟩

/-- `RR1PM` (Past Rindler-Milne universe): relative to `|0_{R₁}⟩`, symmetric maps
`u₁ = -a⁻¹ exp (-a u₂)` and `v₁ = -a⁻¹ exp (-a v₂)` yield `Neg` Bogoliubov excitations at
`T = a / (2π)` and symmetric stress-energy fluxes `ℏ a² / (48π)`. -/
theorem rr1pm_bogoliubov_spectrum {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let φ := negExpIioDiffeomorph (-a) a⁻¹ (neg_ne_zero.mpr ha.ne') (inv_pos.mpr ha)
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaNegReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a ν ω)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaNegReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a ν ω)) ∧
      ‖bogoliubovBetaNegConj a ν ω‖ ^ 2 / ‖bogoliubovAlphaNegConj a ν ω‖ ^ 2 =
        Real.exp (-(ν / unruhTemperature a)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (φ s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hn := bogoliubov_sector_thermal_neg ha hν hω
  ⟨hn.1, hn.2.1, by rw [← hn.2.2.2.2.1]; exact hn.2.2.1, hn.2.2.2.2.2,
   stressTensor_negExpIio_eq ha ℏ u₂, stressTensor_negExpIio_eq ha ℏ v₂⟩

/-! ### 3. Phase-Conjugation Counterexamples and Repairs -/

/-- Counterexample refuting the conjugated Future Milne `β*` expression
`-(2π a)⁻¹ √(Ω / ω₀) (a / ω₀)^{-i Ω / a} e^{-π Ω / (2a)} Γ(-i Ω / a)` against the true
positive-exponential Bogoliubov amplitude `bogoliubovBetaPosConj a Ω ω₀` for `a > 0`. -/
theorem not_fm_betaConj_eq_source_eq_5_1_0_39 {a : ℝ} (ha : 0 < a) :
    let sourceBeta : ℝ → ℝ → ℂ := fun Ω ω₀ ↦
      -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (Ω / ω₀) : ℂ) *
        ((a / ω₀ : ℝ) : ℂ) ^ (-(Complex.I * ((Ω / a : ℝ) : ℂ))) *
        Complex.exp ((-(Real.pi * Ω / (2 * a)) : ℝ) : ℂ) *
        Complex.Gamma (-(Complex.I * ((Ω / a : ℝ) : ℂ)))
    sourceBeta a a ≠ bogoliubovBetaPosConj a a a ∧
      ¬ (∀ Ω ω₀ : ℝ, 0 < Ω → 0 < ω₀ → sourceBeta Ω ω₀ = bogoliubovBetaPosConj a Ω ω₀) ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a a a p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (sourceBeta a a)) := by
  intro sourceBeta
  have hne : sourceBeta a a ≠ bogoliubovBetaPosConj a a a := (bogoliubovPos_wrong_phase_ne ha).2.2
  refine ⟨hne, fun hall ↦ hne (hall a a ha ha), fun ht ↦ hne ?_⟩
  exact tendsto_nhds_unique ht (tendsto_bogoliubovBetaPosReg ha ha.ne' ha)

/-- Sharp repair for the Future Milne `β*` amplitude: `bogoliubovBetaPosReg` converges to
`bogoliubovBetaPosConj a Ω ω₀` with `(a / ω₀)^{i Ω / a} Γ(i Ω / a)` and Planck ratio
`exp (-2π Ω / a)`. -/
theorem fm_betaConj_repair {a Ω ω₀ : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a Ω ω₀ p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a Ω ω₀)) ∧
      bogoliubovBetaPosConj a Ω ω₀ =
        -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (Ω / ω₀) : ℂ) *
          ((a / ω₀ : ℝ) : ℂ) ^ (Complex.I * ((Ω / a : ℝ) : ℂ)) *
          Complex.exp ((-(Real.pi * Ω / (2 * a)) : ℝ) : ℂ) *
          Complex.Gamma (Complex.I * ((Ω / a : ℝ) : ℂ)) ∧
      ‖bogoliubovBetaPosConj a Ω ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a Ω ω₀‖ ^ 2 =
        Real.exp (-(2 * Real.pi * Ω / a)) := by
  refine ⟨tendsto_bogoliubovBetaPosReg ha hΩ.ne' hω₀, ?_, planckRatio_pos ha hΩ hω₀⟩
  rw [bogoliubovBetaPosConj_apply, cpow_div_neg_eq_cpow_div hω₀ ha]

/-- Counterexample refuting the conjugated `Γ(-i ν / a) (ω / a)^{i ν / a}` phase assignment in
the left-moving `RR1LM` sector (`u₁ = u₂`, `v₁ = a⁻¹ exp (a v₂)`) against the true
positive-exponential limits `bogoliubovAlphaPosConj` and `bogoliubovBetaPosConj`. -/
theorem not_rr1lm_bogoliubov_eq_source_5_1_0_58_59 {a : ℝ} (ha : 0 < a) :
    (bogoliubovAlphaNegConj a a a ≠ bogoliubovAlphaPosConj a a a ∧
      bogoliubovBetaNegConj a a a ≠ bogoliubovBetaPosConj a a a) ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a a a p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a a a)) ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a a a p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a a a)) := by
  have hne := bogoliubovPos_wrong_phase_ne ha
  refine ⟨⟨hne.1, hne.2.1⟩, fun ht ↦ hne.1 ?_, fun ht ↦ hne.2.1 ?_⟩
  · exact tendsto_nhds_unique ht (tendsto_bogoliubovAlphaPosReg ha ha.ne' ha)
  · exact tendsto_nhds_unique ht (tendsto_bogoliubovBetaPosReg ha ha.ne' ha)

/-- Sharp repair for the `RR1LM` sector (`u₁ = u₂`, `v₁ = a⁻¹ exp (a v₂)`): the right-mover
`u₁` has `β = 0` and zero flux, while the left-mover `v₁` converges to `bogoliubovAlphaPosConj`
and `bogoliubovBetaPosConj` with `(ω / a)^{-i ν / a} Γ(i ν / a)` and thermal spectrum at
`T = a / (2π)`. -/
theorem rr1lm_bogoliubov_repair {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    (Tendsto (fun ε : ℝ ↦ bogoliubovIdBetaReg ν ω ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ))
        (centralCharge ℏ) u₂ = 0) ∧
      (Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ν ω p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ν ω)) ∧
        Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ν ω p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ν ω)) ∧
        ‖bogoliubovBetaPosConj a ν ω‖ ^ 2 / ‖bogoliubovAlphaPosConj a ν ω‖ ^ 2 =
          Real.exp (-(2 * Real.pi * ν / a)) ∧
        stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha) s : ℝ))
          (centralCharge ℏ) v₂ = ℏ * a ^ 2 / (48 * Real.pi)) :=
  let hp := bogoliubov_sector_thermal_pos ha hν hω
  ⟨⟨bogoliubovIdBeta_tendsto_zero hν hω, stressTensor_idUniv_eq_zero ℏ u₂⟩,
   ⟨hp.1, hp.2.1, hp.2.2.1, stressTensor_expIoi_eq ha ℏ v₂⟩⟩

/-- Counterexample refuting the conjugated `Γ(-i ν / a) (ω / a)^{i ν / a}` phase assignment in
the symmetric positive-exponential `RR1FM` sector (`u₁ = a⁻¹ exp (a u₂)`,
`v₁ = a⁻¹ exp (a v₂)`) against `bogoliubovAlphaPosConj` and `bogoliubovBetaPosConj`. -/
theorem not_rr1fm_bogoliubov_eq_source_5_1_0_77_78 {a : ℝ} (ha : 0 < a) :
    (¬ ∀ ν ω : ℝ, 0 < ν → 0 < ω →
        bogoliubovAlphaNegConj a ν ω = bogoliubovAlphaPosConj a ν ω) ∧
      (¬ ∀ ν ω : ℝ, 0 < ν → 0 < ω →
        bogoliubovBetaNegConj a ν ω = bogoliubovBetaPosConj a ν ω) ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a a a p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a a a)) ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a a a p.1 p.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a a a)) := by
  have hne := bogoliubovPos_wrong_phase_ne ha
  refine ⟨fun h ↦ hne.1 (h a a ha ha), fun h ↦ hne.2.1 (h a a ha ha),
    fun ht ↦ hne.1 ?_, fun ht ↦ hne.2.1 ?_⟩
  · exact tendsto_nhds_unique ht (tendsto_bogoliubovAlphaPosReg ha ha.ne' ha)
  · exact tendsto_nhds_unique ht (tendsto_bogoliubovBetaPosReg ha ha.ne' ha)

/-- Sharp repair for the symmetric `RR1FM` sector (`u₁ = a⁻¹ exp (a u₂)`,
`v₁ = a⁻¹ exp (a v₂)`): both sectors converge to `bogoliubovAlphaPosConj` and
`bogoliubovBetaPosConj`, share thermal Planck ratio `exp (-2π ν / a)` at `T = a / (2π)`,
and carry symmetric stress-energy flux `ℏ a² / (48π)`. -/
theorem rr1fm_bogoliubov_repair {a ν ω : ℝ} (ha : 0 < a) (hν : 0 < ν) (hω : 0 < ω)
    (ℏ u₂ v₂ : ℝ) :
    let u₁ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    let v₁ := expIoiDiffeomorph a a⁻¹ ha.ne' (inv_pos.mpr ha)
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ν ω)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ν ω p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ν ω)) ∧
      ‖bogoliubovBetaPosConj a ν ω‖ ^ 2 /
          (‖bogoliubovAlphaPosConj a ν ω‖ ^ 2 - ‖bogoliubovBetaPosConj a ν ω‖ ^ 2) =
        1 / (Real.exp (ν / unruhTemperature a) - 1) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (u₁ s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (v₁ s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) :=
  let hp := bogoliubov_sector_thermal_pos ha hν hω
  ⟨hp.1, hp.2.1, hp.2.2.2.1, stressTensor_expIoi_eq ha ℏ u₂, stressTensor_expIoi_eq ha ℏ v₂⟩

end Papers.arxiv_2607_26693

end
