module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25916.SingleTimeFactors

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Active Ornstein–Uhlenbeck Gas: Quenched Single-Time CGFs

This module establishes the exact integral formulas for the quenched-position single-time
cumulant generating functions (`cgfQuAn`, `cgfQuZero`, `cgfQuQu`) of a one-dimensional gas of
non-interacting active Ornstein–Uhlenbeck particles (AOUPs), together with the scaling relation
`\mu_{\mathrm{qu},0} = (\sigma_t / \tilde{\sigma}_t) \mu_{\mathrm{qu},\mathrm{an}}` and the
equilibrium coincidence `\mu_{\mathrm{qu},\mathrm{qu}} = \mu_{\mathrm{qu},0}` at
`\rho_a = \rho_b`.

## Main declarations

* `integrableOn_log_half_erfc_Ioi`, `integrable_log_erfc_mul_erfc` — integrability of the
  logarithmic generating integrands on `(0, \infty)` and `ℝ`.
* `cgfQuAn_eq` — exact integral representation of `\mu_{\mathrm{qu},\mathrm{an}}(\lambda)`
  (Eq. (6) of the paper).
* `cgfQuZero_eq_rescaled_cgfQuAn` — exact proportionality
  `\mu_{\mathrm{qu},0}(\lambda) = (\sigma_t / \tilde{\sigma}_t)\mu_{\mathrm{qu},\mathrm{an}}`
  (Eq. (9) of the paper).
* `cgfQuQu_eq` — exact integral representation of `\mu_{\mathrm{qu},\mathrm{qu}}(\lambda)`
  (Eq. (7) of the paper).
* `cgfQuQu_eq_cgfQuZero_of_eq_density` — equilibrium coincidence
  `\mu_{\mathrm{qu},\mathrm{qu}}(\lambda) = \mu_{\mathrm{qu},0}(\lambda)` when `\rho_a = \rho_b`.

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Main results" (`eq: result mu_qa`, `eq: 1t_mu_QQ`,
  `eq: result mu_q, u=0`, lines 155–162) and Section "Derivation" (`eq: Q A average`,
  `eq: Q Q average`, line 289).
-/

public section

noncomputable section

open MeasureTheory Set Real ProbabilityTheory Filter
open scoped NNReal Topology ENNReal

namespace Papers.arxiv_2608_25916

/-! ### Private change-of-variables and Gaussian tail helpers -/

private lemma integral_Ioi_comp_div_pos {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), f (y / c) = c * ∫ z in Ioi (0 : ℝ), f z := by
  have h1 : (fun y : ℝ => f (y / c)) = fun y : ℝ => f (c⁻¹ * y) := by
    ext y; rw [div_eq_inv_mul]
  rw [h1, MeasureTheory.integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hc)]
  simp [smul_eq_mul]

private lemma integral_Ioi_comp_sub_right {f : ℝ → ℝ} (hf : Measurable f) (d : ℝ) :
    ∫ x in Ioi (0 : ℝ), f (x - d) = ∫ r in Ioi (-d), f r := by
  have h1 : ∀ x : ℝ, (Ioi (0 : ℝ)).indicator (fun y => f (y - d)) x =
      (Ioi (-d)).indicator f (x - d) := by
    intro x
    by_cases hx : 0 < x
    · have hx' : -d < x - d := by linarith
      simp [hx, hx']
    · have hx' : ¬ (-d < x - d) := by linarith
      simp [hx, hx']
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [h1]
  have hmap : Measure.map (fun x : ℝ => x - d) volume = volume := by
    simpa [sub_eq_add_neg] using map_add_right_eq_self volume (-d)
  have hsub : (∫ x : ℝ, (Ioi (-d)).indicator f (x - d)) =
      ∫ r : ℝ, (Ioi (-d)).indicator f r := by
    have heq := integral_map (μ := volume) (φ := fun x : ℝ => x - d)
      (measurable_id.sub_const d).aemeasurable
      (hf.indicator (measurableSet_Ioi (a := -d))).aestronglyMeasurable
    rw [hmap] at heq; exact heq.symm
  rw [hsub, integral_indicator measurableSet_Ioi]

private lemma integral_neg_eq_self (f : ℝ → ℝ) : ∫ w : ℝ, f (-w) = ∫ w : ℝ, f w := by
  have h1 : (fun w : ℝ => f (-w)) = fun w : ℝ => f ((-1 : ℝ) * w) := by ext w; simp
  rw [h1, MeasureTheory.Measure.integral_comp_mul_left f (-1)]; simp

private lemma integral_Iic_neg_zero (f : ℝ → ℝ) :
    ∫ y in Iic (0 : ℝ), f (-y) = ∫ y in Ioi (0 : ℝ), f y := by
  simpa only [neg_zero] using integral_comp_neg_Iic (0 : ℝ) f

private lemma integral_Ioi_exp_neg_sq_add (c : ℝ) :
    ∫ w in Ioi c, (1 / √π) * Real.exp (-w ^ 2) = TauCeti.Real.erfc c / 2 := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hgauss : (gaussianReal 0 (1 / 2)).real (Ioi c) =
      ∫ w in Ioi c, gaussianPDFReal 0 (1 / 2) w := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun w _ =>
        gaussianPDFReal_nonneg 0 (1 / 2) w)]
  have hcdf := TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv c
  rw [hgauss] at hcdf
  have hsqrt : √(2 * ((1 / 2 : ℝ≥0) : ℝ)) = 1 := by norm_num
  rw [sub_zero, hsqrt, div_one] at hcdf
  have hpdf : ∀ w : ℝ, gaussianPDFReal 0 (1 / 2) w = (1 / √π) * Real.exp (-w ^ 2) := fun w => by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have h1 : 2 * π * (1 / 2 : ℝ) = π := by ring
    have h2 : -w ^ 2 / (2 * (1 / 2 : ℝ)) = -w ^ 2 := by ring
    rw [h1, h2, one_div]
  simp_rw [hpdf] at hcdf; exact hcdf

/-! ### Integrability of quenched logarithmic CGF integrands -/

/-- Integrability of `z ↦ \ln(1 + \frac{e^a - 1}{2}\mathrm{erfc}(z))` on `(0, \infty)`. -/
lemma integrableOn_log_half_erfc_Ioi (a : ℝ) :
    IntegrableOn (fun z : ℝ =>
      Real.log (1 + (Real.exp a - 1) / 2 * TauCeti.Real.erfc z)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_erfc_Ioi.const_mul |Real.exp a - 1|).mono' ?_ ?_
  · exact (Continuous.log (Continuous.add continuous_const
      (continuous_const.mul TauCeti.Real.continuous_erfc))
      fun z => (one_add_half_erfc_pos a z).ne').aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs]; exact abs_log_one_add_half_erfc_le_erfc a (le_of_lt hz)

private lemma integral_domainWall_log_erfc_scale {σ : ℝ} (hσ : 0 < σ)
    (ρa ρb lam : ℝ) :
    ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (if y ≤ 0 then
        1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * σ))
      else
        1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * σ))) =
      σ * √2 * ∫ z in Ioi (0 : ℝ),
        (ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
          ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)) := by
  have hcpos : 0 < √2 * σ := by positivity
  let g : ℝ → ℝ := fun y => domainWallDensity ρa ρb y * Real.log (if y ≤ 0 then
      1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * σ))
    else
      1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * σ)))
  have hg_left : IntegrableOn g (Iic (0 : ℝ)) := by
    refine ((integrableOn_erfc_neg_div_Iic hcpos).const_mul
      (|ρa| * |Real.exp lam - 1|)).mono' ?_ ?_
    · have hcont : Continuous fun y : ℝ =>
          ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * σ))) :=
        continuous_const.mul (Continuous.log (continuous_const.add (continuous_const.mul
          (TauCeti.Real.continuous_erfc.comp (continuous_neg.div_const _))))
          fun y => (one_add_half_erfc_pos lam (-y / (√2 * σ))).ne')
      refine hcont.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      change y ≤ 0 at hy
      simp [g, hy]
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      change y ≤ 0 at hy
      simp only [g, domainWallDensity_of_nonpos hy, hy, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      calc |ρa| * |Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * σ)))|
          ≤ |ρa| * (|Real.exp lam - 1| * TauCeti.Real.erfc (-y / (√2 * σ))) :=
            mul_le_mul_of_nonneg_left
              (abs_log_one_add_half_erfc_le_erfc lam (div_nonneg (neg_nonneg.mpr hy) hcpos.le))
              (abs_nonneg _)
        _ = |ρa| * |Real.exp lam - 1| * TauCeti.Real.erfc (-y / (√2 * σ)) := by ring
  have hg_right : IntegrableOn g (Ioi (0 : ℝ)) := by
    refine ((integrableOn_erfc_div_Ioi hcpos).const_mul
      (|ρb| * |Real.exp (-lam) - 1|)).mono' ?_ ?_
    · have hcont : Continuous fun y : ℝ =>
          ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * σ))) :=
        continuous_const.mul (Continuous.log (continuous_const.add (continuous_const.mul
          (TauCeti.Real.continuous_erfc.comp (continuous_id.div_const _))))
          fun y => (one_add_half_erfc_pos (-lam) (y / (√2 * σ))).ne')
      refine hcont.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      change 0 < y at hy
      simp [g, domainWallDensity_of_pos hy, not_le.mpr hy]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      change 0 < y at hy
      simp only [g, domainWallDensity_of_pos hy, not_le.mpr hy, ↓reduceIte,
        Real.norm_eq_abs, abs_mul]
      calc |ρb| * |Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * σ)))|
          ≤ |ρb| * (|Real.exp (-lam) - 1| * TauCeti.Real.erfc (y / (√2 * σ))) :=
            mul_le_mul_of_nonneg_left
              (abs_log_one_add_half_erfc_le_erfc (-lam) (div_nonneg (le_of_lt hy) hcpos.le))
              (abs_nonneg _)
        _ = |ρb| * |Real.exp (-lam) - 1| * TauCeti.Real.erfc (y / (√2 * σ)) := by ring
  change ∫ y : ℝ, g y = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hg_left hg_right]
  have hI_left : ∫ y in Iic (0 : ℝ), g y = σ * √2 * ∫ z in Ioi (0 : ℝ),
      ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) := by
    have hcongr : ∫ y in Iic (0 : ℝ), g y = ∫ y in Iic (0 : ℝ),
        ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * σ))) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      change y ≤ 0 at hy; simp [g, hy]
    rw [hcongr, integral_const_mul, integral_Iic_neg_zero
      (fun w : ℝ => Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (w / (√2 * σ)))),
      integral_Ioi_comp_div_pos
        (f := fun z : ℝ => Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z)) hcpos,
      integral_const_mul]
    ring
  have hI_right : ∫ y in Ioi (0 : ℝ), g y = σ * √2 * ∫ z in Ioi (0 : ℝ),
      ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z) := by
    have hcongr : ∫ y in Ioi (0 : ℝ), g y = ∫ y in Ioi (0 : ℝ),
        ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * σ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      change 0 < y at hy; simp [g, domainWallDensity_of_pos hy, not_le.mpr hy]
    rw [hcongr, integral_const_mul, integral_Ioi_comp_div_pos
        (f := fun z : ℝ => Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)) hcpos,
      integral_const_mul]
    ring
  rw [hI_left, hI_right, ← mul_add]
  congr 1
  exact (integral_add ((integrableOn_log_half_erfc_Ioi lam).const_mul ρa)
    ((integrableOn_log_half_erfc_Ioi (-lam)).const_mul ρb)).symm

/-! ### Quenched-position, annealed-velocity and zero-velocity CGFs -/

/-- Exact integral formula for the quenched-position, annealed-velocity CGF
`\mu_{\mathrm{qu},\mathrm{an}}(\lambda)` (Eq. (6) of the paper). -/
theorem cgfQuAn_eq {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (pe ρa ρb : ℝ) (ht : 0 < t)
    (lam : ℝ) :
    cgfQuAn D τ pe ρa ρb t lam =
      annealedStd D τ pe t * √2 * ∫ z in Ioi (0 : ℝ),
        (ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
          ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)) := by
  rw [cgfQuAn_apply]
  have hcongr : ∫ y : ℝ, domainWallDensity ρa ρb y *
        Real.log (annealedParticleFactor D τ pe t lam y) =
      ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (if y ≤ 0 then
        1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * annealedStd D τ pe t))
      else
        1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * annealedStd D τ pe t))) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ≤ 0
    · rw [ite_eq_left hy, annealedParticleFactor_eq_of_nonpos hD hτ pe lam y ht hy]
    · rw [ite_eq_right hy, annealedParticleFactor_eq_of_pos hD hτ pe lam y ht (lt_of_not_ge hy)]
  rw [hcongr]
  exact integral_domainWall_log_erfc_scale (annealedStd_pos hD hτ pe ht) ρa ρb lam

/-- Exact relation `\mu_{\mathrm{qu},0}(\lambda) = (\sigma_t / \tilde{\sigma}_t)
\mu_{\mathrm{qu},\mathrm{an}}(\lambda)` (Eq. (9) of the paper). -/
theorem cgfQuZero_eq_rescaled_cgfQuAn {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe ρa ρb : ℝ) (ht : 0 < t) (lam : ℝ) :
    cgfQuZero D τ pe ρa ρb t lam =
      (quenchedStd D τ pe t / annealedStd D τ pe t) * cgfQuAn D τ pe ρa ρb t lam := by
  rw [cgfQuZero_apply, cgfQuAn_eq hD hτ pe ρa ρb ht lam]
  have hcongr : ∫ y : ℝ, domainWallDensity ρa ρb y *
        Real.log (singleParticleFactor D τ pe t lam y 0) =
      ∫ y : ℝ, domainWallDensity ρa ρb y * Real.log (if y ≤ 0 then
        1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc (-y / (√2 * quenchedStd D τ pe t))
      else
        1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc (y / (√2 * quenchedStd D τ pe t))) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hm0 : meanPos τ y 0 t = y := by simp [meanPos_apply]
    by_cases hy : y ≤ 0
    · rw [ite_eq_left hy, singleParticleFactor_eq_of_nonpos hD hτ pe lam y 0 ht hy, hm0]
    · rw [ite_eq_right hy,
        singleParticleFactor_eq_of_pos hD hτ pe lam y 0 ht (lt_of_not_ge hy), hm0]
  rw [hcongr, integral_domainWall_log_erfc_scale (quenchedStd_pos hD hτ pe ht) ρa ρb lam]
  set I := ∫ z in Ioi (0 : ℝ),
    (ρa * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
      ρb * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z))
  have hσ_ne : annealedStd D τ pe t ≠ 0 := (annealedStd_pos hD hτ pe ht).ne'
  field_simp

/-! ### Quenched-position, quenched-velocity CGF and equilibrium coincidence -/

/-- Integrability of `z ↦ \ln(e^{\lambda'} + \frac{1 - e^{\lambda'}}{2}\mathrm{erfc}(z))
\,\mathrm{erfc}(c z)` on `ℝ` for `c > 0`. -/
lemma integrable_log_erfc_mul_erfc {c : ℝ} (hc : 0 < c) (lam' : ℝ) :
    Integrable fun z : ℝ =>
      Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (c * z) := by
  let L : ℝ → ℝ := fun r => Real.log (1 + (Real.exp lam' - 1) / 2 * TauCeti.Real.erfc r)
  have hL_eq : ∀ z : ℝ,
      Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) = L (-z) :=
    fun z => by dsimp [L]; rw [TauCeti.Real.erfc_neg]; congr 1; ring
  have haes : AEStronglyMeasurable (fun z : ℝ => L (-z) * TauCeti.Real.erfc (c * z)) volume :=
    ((Continuous.log (continuous_const.add (continuous_const.mul
      (TauCeti.Real.continuous_erfc.comp continuous_neg)))
      fun z => (one_add_half_erfc_pos lam' (-z)).ne').mul
      (TauCeti.Real.continuous_erfc.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
  let G : ℝ → ℝ := fun z =>
    |lam'| * Real.exp (-c ^ 2 * z ^ 2) + 2 * |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2)
  have hG : Integrable G volume :=
    ((integrable_exp_neg_mul_sq (sq_pos_of_pos hc)).const_mul |lam'|).add
      ((integrable_exp_neg_mul_sq one_pos).const_mul (2 * |Real.exp lam' - 1|))
  have hint : Integrable (fun z : ℝ => L (-z) * TauCeti.Real.erfc (c * z)) volume := by
    refine hG.mono' haes (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.Real.erfc_pos _).le]
    dsimp [G]
    by_cases hz : 0 ≤ z
    · have h1 := abs_log_one_add_half_erfc_le lam' (-z)
      have h2 : TauCeti.Real.erfc (c * z) ≤ Real.exp (-c ^ 2 * z ^ 2) := by
        calc TauCeti.Real.erfc (c * z) ≤ Real.exp (-(c * z) ^ 2) :=
              erfc_le_exp_neg_sq (mul_nonneg hc.le hz)
          _ = Real.exp (-c ^ 2 * z ^ 2) := by congr 1; ring
      have hterm : 0 ≤ 2 * |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) := by positivity
      calc |L (-z)| * TauCeti.Real.erfc (c * z)
          ≤ |lam'| * Real.exp (-c ^ 2 * z ^ 2) :=
            mul_le_mul h1 h2 (TauCeti.Real.erfc_pos _).le (abs_nonneg _)
        _ ≤ _ := le_add_of_nonneg_right hterm
    · have hz' : 0 ≤ -z := by linarith
      have h1 : |L (-z)| ≤ |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) := by
        calc |L (-z)| ≤ |Real.exp lam' - 1| * TauCeti.Real.erfc (-z) :=
              abs_log_one_add_half_erfc_le_erfc lam' hz'
          _ ≤ |Real.exp lam' - 1| * Real.exp (-(-z) ^ 2) :=
              mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq hz') (abs_nonneg _)
          _ = |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) := by congr 2; ring
      have hterm : 0 ≤ |lam'| * Real.exp (-c ^ 2 * z ^ 2) := by positivity
      calc |L (-z)| * TauCeti.Real.erfc (c * z)
          ≤ |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) * 2 :=
            mul_le_mul h1 (TauCeti.Real.erfc_lt_two _).le (TauCeti.Real.erfc_pos _).le
              (by positivity)
        _ = 2 * |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) := by ring
        _ ≤ _ := le_add_of_nonneg_left hterm
  exact hint.congr (Eventually.of_forall fun z => by dsimp only; rw [hL_eq z])

private lemma quenched_double_integral_eq {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (lam' : ℝ) :
    (IntegrableOn (fun s : ℝ => ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
        Real.log (1 + (Real.exp lam' - 1) / 2 *
          TauCeti.Real.erfc ((s - √2 * a * w) / (√2 * σ)))) (Ioi (0 : ℝ))) ∧
      (∫ s in Ioi (0 : ℝ), ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
          Real.log (1 + (Real.exp lam' - 1) / 2 *
            TauCeti.Real.erfc ((s - √2 * a * w) / (√2 * σ))) =
        (σ / √2) * ∫ z : ℝ,
          Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (z * σ / a)) := by
  let L : ℝ → ℝ := fun r => Real.log (1 + (Real.exp lam' - 1) / 2 * TauCeti.Real.erfc r)
  have hL_cont : Continuous L :=
    Continuous.log (continuous_const.add (continuous_const.mul TauCeti.Real.continuous_erfc))
      fun r => (one_add_half_erfc_pos lam' r).ne'
  have hL_neg : ∀ z : ℝ, L (-z) =
      Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) := fun z => by
    dsimp [L]; rw [TauCeti.Real.erfc_neg]; congr 1; ring
  let F1 : ℝ → ℝ → ℝ := fun s w =>
    (1 / √π) * Real.exp (-w ^ 2) * L ((s - √2 * a * w) / (√2 * σ))
  have hF1_int : Integrable (Function.uncurry F1)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    let c1 : ℝ := 1 / (16 * a ^ 2)
    let c2 : ℝ := 1 / (8 * σ ^ 2)
    have hc1 : 0 < c1 := by positivity
    have hc2 : 0 < c2 := by positivity
    let G1 : ℝ × ℝ → ℝ := fun p =>
      (1 / √π) * (|lam'| * (Real.exp (-c1 * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2)) +
        |Real.exp lam' - 1| * (Real.exp (-c2 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2)))
    have hG1 : Integrable G1 ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have i1 : Integrable
          (fun p : ℝ × ℝ => Real.exp (-c1 * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (integrable_exp_neg_mul_sq hc1).integrableOn.mul_prod
          (integrable_exp_neg_mul_sq (by norm_num))
      have i2 : Integrable
          (fun p : ℝ × ℝ => Real.exp (-c2 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (integrable_exp_neg_mul_sq hc2).integrableOn.mul_prod (integrable_exp_neg_mul_sq one_pos)
      exact ((i1.const_mul |lam'|).add (i2.const_mul |Real.exp lam' - 1|)).const_mul (1 / √π)
    have hcont : Continuous (Function.uncurry F1) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_snd.pow 2)))).mul
        (hL_cont.comp ((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const _))
    have hprod_res : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
        Measure.prod_restrict, Measure.restrict_univ]
    refine hG1.mono' hcont.aestronglyMeasurable ?_
    rw [hprod_res]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    rcases p with ⟨s, w⟩
    have hs : 0 < s := hp.1
    change ‖(1 / √π) * Real.exp (-w ^ 2) * L ((s - √2 * a * w) / (√2 * σ))‖ ≤ G1 (s, w)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √π),
      abs_of_nonneg (Real.exp_pos _).le]
    dsimp [G1]
    have hpi : 0 ≤ 1 / √π := by positivity
    by_cases hsplit : s ≤ 2 * √2 * a * w
    · have hsq : s ^ 2 ≤ 8 * a ^ 2 * w ^ 2 := by
        have h2 : s ^ 2 ≤ (2 * √2 * a * w) ^ 2 := by nlinarith
        have h3 : (2 * √2 * a * w) ^ 2 = 8 * a ^ 2 * w ^ 2 := by
          calc (2 * √2 * a * w) ^ 2 = 4 * (√2) ^ 2 * a ^ 2 * w ^ 2 := by ring
            _ = 4 * 2 * a ^ 2 * w ^ 2 := by rw [Real.sq_sqrt zero_le_two]
            _ = 8 * a ^ 2 * w ^ 2 := by ring
        linarith
      have hexp : Real.exp (-w ^ 2) ≤
          Real.exp (-c1 * s ^ 2) * Real.exp (-(1 / 2) * w ^ 2) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hq : c1 * s ^ 2 ≤ (1 / 2) * w ^ 2 := by
          dsimp [c1]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        linarith
      have hterm2 : 0 ≤
          |Real.exp lam' - 1| * (Real.exp (-c2 * s ^ 2) * Real.exp (-1 * w ^ 2)) := by
        positivity
      calc 1 / √π * Real.exp (-w ^ 2) * |L ((s - √2 * a * w) / (√2 * σ))|
          ≤ 1 / √π * Real.exp (-w ^ 2) * |lam'| :=
            mul_le_mul_of_nonneg_left (abs_log_one_add_half_erfc_le lam' _) (by positivity)
        _ ≤ 1 / √π * (|lam'| * (Real.exp (-c1 * s ^ 2) * Real.exp (-(1 / 2) * w ^ 2))) := by
            have hrew : 1 / √π * Real.exp (-w ^ 2) * |lam'| =
                1 / √π * (|lam'| * Real.exp (-w ^ 2)) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)) hpi
        _ ≤ _ := by gcongr; linarith
    · push Not at hsplit
      have hr : 0 ≤ (s - √2 * a * w) / (√2 * σ) := div_nonneg (by linarith) (by positivity)
      have hsq : c2 * s ^ 2 ≤ ((s - √2 * a * w) / (√2 * σ)) ^ 2 := by
        have h2 : (s / 2) ^ 2 ≤ (s - √2 * a * w) ^ 2 := by nlinarith
        have h3 : ((s - √2 * a * w) / (√2 * σ)) ^ 2 = (s - √2 * a * w) ^ 2 / (2 * σ ^ 2) := by
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
        rw [h3]; dsimp [c2]
        calc 1 / (8 * σ ^ 2) * s ^ 2 = (s / 2) ^ 2 / (2 * σ ^ 2) := by ring
          _ ≤ (s - √2 * a * w) ^ 2 / (2 * σ ^ 2) := div_le_div_of_nonneg_right h2 (by positivity)
      have hL_b : |L ((s - √2 * a * w) / (√2 * σ))| ≤
          |Real.exp lam' - 1| * Real.exp (-c2 * s ^ 2) := by
        calc |L ((s - √2 * a * w) / (√2 * σ))|
            ≤ |Real.exp lam' - 1| * TauCeti.Real.erfc ((s - √2 * a * w) / (√2 * σ)) :=
              abs_log_one_add_half_erfc_le_erfc lam' hr
          _ ≤ |Real.exp lam' - 1| * Real.exp (-((s - √2 * a * w) / (√2 * σ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq hr) (abs_nonneg _)
          _ ≤ |Real.exp lam' - 1| * Real.exp (-c2 * s ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
      have hterm1 : 0 ≤ |lam'| * (Real.exp (-c1 * s ^ 2) * Real.exp (-(1 / 2) * w ^ 2)) := by
        positivity
      calc 1 / √π * Real.exp (-w ^ 2) * |L ((s - √2 * a * w) / (√2 * σ))|
          ≤ 1 / √π * Real.exp (-w ^ 2) * (|Real.exp lam' - 1| * Real.exp (-c2 * s ^ 2)) :=
            mul_le_mul_of_nonneg_left hL_b (by positivity)
        _ = 1 / √π * (|Real.exp lam' - 1| *
              (Real.exp (-c2 * s ^ 2) * Real.exp (-1 * w ^ 2))) := by
            rw [neg_one_mul]; ring
        _ ≤ _ := by gcongr; linarith
  refine ⟨hF1_int.integral_prod_left, ?_⟩
  change ∫ s in Ioi (0 : ℝ), ∫ w : ℝ, F1 s w = _
  rw [integral_integral_swap hF1_int]
  have hinner_w : ∀ w : ℝ, ∫ s in Ioi (0 : ℝ), F1 s w =
      (√2 * σ) * ∫ z : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
        (Ici (z * σ / a)).indicator (fun _ => (1 : ℝ)) w * L (-z) := by
    intro w
    have hF1_eq : ∀ s : ℝ, F1 s w =
        (1 / √π) * Real.exp (-w ^ 2) * L (s / (√2 * σ) - (a / σ) * w) := fun s => by
      dsimp [F1]; congr 2; field_simp
    simp_rw [hF1_eq]
    rw [integral_const_mul, integral_Ioi_comp_div_pos
      (f := fun u : ℝ => L (u - (a / σ) * w)) (by positivity),
      integral_Ioi_comp_sub_right hL_cont.measurable ((a / σ) * w)]
    have hneg_Ioi : ∫ r in Ioi (-((a / σ) * w)), L r = ∫ z in Iic ((a / σ) * w), L (-z) := by
      have := integral_comp_neg_Ioi (-((a / σ) * w)) (fun z : ℝ => L (-z))
      simpa only [neg_neg] using this
    rw [hneg_Ioi, ← integral_indicator measurableSet_Iic,
      mul_left_comm (1 / √π * Real.exp (-w ^ 2)) (√2 * σ)]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hiff : z ≤ (a / σ) * w ↔ z * σ / a ≤ w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm a w, ← div_le_iff₀ ha]
    by_cases hz : z ≤ (a / σ) * w
    · have hw : z * σ / a ≤ w := hiff.mp hz
      simp [hz, hw]
    · have hw : ¬ (z * σ / a ≤ w) := fun h => hz (hiff.mpr h)
      simp [hz, hw]
  simp_rw [hinner_w, integral_const_mul]
  let F2 : ℝ → ℝ → ℝ := fun w z =>
    (1 / √π) * Real.exp (-w ^ 2) * (Ici (z * σ / a)).indicator (fun _ => (1 : ℝ)) w * L (-z)
  have hF2_int : Integrable (Function.uncurry F2) (volume.prod volume) := by
    let c3 : ℝ := (σ / a) ^ 2 / 2
    have hc3 : 0 < c3 := by positivity
    let G2 : ℝ × ℝ → ℝ := fun p =>
      (1 / √π) * (|Real.exp lam' - 1| * (Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2)) +
        |lam'| * (Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-c3 * p.2 ^ 2)))
    have hG2 : Integrable G2 (volume.prod volume) := by
      have i1 := (integrable_exp_neg_mul_sq one_pos).mul_prod (integrable_exp_neg_mul_sq one_pos)
      have i2 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
        (integrable_exp_neg_mul_sq hc3)
      exact ((i1.const_mul |Real.exp lam' - 1|).add (i2.const_mul |lam'|)).const_mul (1 / √π)
    have haes2 : AEStronglyMeasurable (Function.uncurry F2) (volume.prod volume) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 * σ / a ≤ p.1} :=
        (isClosed_le ((continuous_snd.mul continuous_const).div_const a)
          continuous_fst).measurableSet
      have hind : (fun p : ℝ × ℝ => (Ici (p.2 * σ / a)).indicator (fun _ => (1 : ℝ)) p.1) =
          {p : ℝ × ℝ | p.2 * σ / a ≤ p.1}.indicator (fun _ => (1 : ℝ)) := by
        ext p; by_cases hp : p.2 * σ / a ≤ p.1 <;> simp [hp]
      have hm1 : Measurable fun p : ℝ × ℝ => (1 / √π) * Real.exp (-p.1 ^ 2) :=
        continuous_const.measurable.mul
          (Real.continuous_exp.comp (continuous_neg.comp (continuous_fst.pow 2))).measurable
      have hm2 : Measurable fun p : ℝ × ℝ =>
          (Ici (p.2 * σ / a)).indicator (fun _ => (1 : ℝ)) p.1 := by
        rw [hind]; exact measurable_const.indicator hset
      have hm3 : Measurable fun p : ℝ × ℝ => L (-p.2) :=
        (hL_cont.comp continuous_neg).measurable.comp measurable_snd
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    refine hG2.mono' haes2 (Eventually.of_forall fun p => ?_)
    rcases p with ⟨w, z⟩
    change ‖(1 / √π) * Real.exp (-w ^ 2) *
        (Ici (z * σ / a)).indicator (fun _ => (1 : ℝ)) w * L (-z)‖ ≤ G2 (w, z)
    have hpi : 0 ≤ 1 / √π := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi,
      abs_of_nonneg (Real.exp_pos _).le]
    dsimp [G2]
    by_cases hz : z ≤ 0
    · have hind : |(Ici (z * σ / a)).indicator (fun _ => (1 : ℝ)) w| ≤ 1 := by
        by_cases hw : z * σ / a ≤ w <;> simp [hw]
      have hLz : |L (-z)| ≤ |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) := by
        calc |L (-z)| ≤ |Real.exp lam' - 1| * TauCeti.Real.erfc (-z) :=
              abs_log_one_add_half_erfc_le_erfc lam' (neg_nonneg.mpr hz)
          _ ≤ |Real.exp lam' - 1| * Real.exp (-(-z) ^ 2) :=
              mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq (neg_nonneg.mpr hz)) (abs_nonneg _)
          _ = |Real.exp lam' - 1| * Real.exp (-1 * z ^ 2) := by congr 2; ring
      have hterm2 : 0 ≤
          |lam'| * (Real.exp (-(1 / 2) * w ^ 2) * Real.exp (-c3 * z ^ 2)) := by
        positivity
      calc 1 / √π * Real.exp (-w ^ 2) *
            |(Ici (z * σ / a)).indicator (fun _ => (1 : ℝ)) w| * |L (-z)|
          ≤ 1 / √π * Real.exp (-w ^ 2) * 1 * (|Real.exp lam' - 1| * Real.exp (-1 * z ^ 2)) := by
            gcongr
        _ = 1 / √π * (|Real.exp lam' - 1| * (Real.exp (-1 * w ^ 2) * Real.exp (-1 * z ^ 2))) := by
            rw [show -1 * w ^ 2 = -w ^ 2 by ring]; ring
        _ ≤ _ := by gcongr; linarith
    · push Not at hz
      by_cases hw : z * σ / a ≤ w
      · have hw_sq : (z * σ / a) ^ 2 ≤ w ^ 2 := by
          nlinarith [div_nonneg (mul_nonneg hz.le hσ.le) ha.le]
        have hexp : Real.exp (-w ^ 2) ≤
            Real.exp (-(1 / 2) * w ^ 2) * Real.exp (-c3 * z ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hq : c3 * z ^ 2 ≤ (1 / 2) * w ^ 2 := by
            dsimp [c3]; calc (σ / a) ^ 2 / 2 * z ^ 2 = (z * σ / a) ^ 2 / 2 := by ring
              _ ≤ w ^ 2 / 2 := div_le_div_of_nonneg_right hw_sq zero_le_two
              _ = (1 / 2) * w ^ 2 := by ring
          linarith
        have hterm1 : 0 ≤
            |Real.exp lam' - 1| * (Real.exp (-1 * w ^ 2) * Real.exp (-1 * z ^ 2)) := by
          positivity
        simp only [mem_Ici.mpr hw, indicator_of_mem, abs_one, mul_one]
        calc 1 / √π * Real.exp (-w ^ 2) * |L (-z)|
            ≤ 1 / √π * (Real.exp (-(1 / 2) * w ^ 2) * Real.exp (-c3 * z ^ 2)) * |lam'| :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp hpi)
                (abs_log_one_add_half_erfc_le lam' (-z)) (abs_nonneg _) (by positivity)
          _ = 1 / √π * (|lam'| * (Real.exp (-(1 / 2) * w ^ 2) * Real.exp (-c3 * z ^ 2))) := by
              ring
          _ ≤ _ := by gcongr; linarith
      · simp only [mem_Ici.not.mpr hw, indicator_of_notMem, not_false_eq_true, abs_zero,
          mul_zero, zero_mul]
        positivity
  change (√2 * σ) * ∫ w : ℝ, ∫ z : ℝ, F2 w z = _
  rw [integral_integral_swap hF2_int]
  have hinner_z : ∀ z : ℝ, ∫ w : ℝ, F2 w z =
      L (-z) * (TauCeti.Real.erfc (z * σ / a) / 2) := fun z => by
    have hF2_eq : (fun w : ℝ => F2 w z) = fun w : ℝ =>
        L (-z) * (Ici (z * σ / a)).indicator (fun x : ℝ => (1 / √π) * Real.exp (-x ^ 2)) w := by
      ext w; dsimp [F2]
      by_cases hw : z * σ / a ≤ w
      · simp [hw]; ring
      · simp [hw]
    rw [hF2_eq, integral_const_mul, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi, integral_Ioi_exp_neg_sq_add]
  simp_rw [hinner_z, hL_neg]
  have heq : (∫ z : ℝ,
        Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) *
          (TauCeti.Real.erfc (z * σ / a) / 2)) =
      (1 / 2 : ℝ) * ∫ z : ℝ,
        Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) *
          TauCeti.Real.erfc (z * σ / a) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [heq]
  set J := ∫ z : ℝ,
    Real.log (Real.exp lam' + (1 - Real.exp lam') / 2 * TauCeti.Real.erfc z) *
      TauCeti.Real.erfc (z * σ / a)
  calc (√2 * σ) * ((1 / 2 : ℝ) * J)
      = (σ / √2) * ((√2 ^ 2 / 2) * J) := by
        have h2 : (√2 : ℝ) ≠ 0 := by positivity
        field_simp
    _ = (σ / √2) * J := by rw [Real.sq_sqrt zero_le_two]; ring

/-- Exact integral formula for the quenched-position, quenched-velocity CGF
`\mu_{\mathrm{qu},\mathrm{qu}}(\lambda)` (Eq. (7) of the paper). -/
theorem cgfQuQu_eq {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (hpe : 0 < pe) (ρa ρb : ℝ)
    (ht : 0 < t) (lam : ℝ) :
    cgfQuQu D τ pe ρa ρb t lam =
      (quenchedStd D τ pe t / √2) * ∫ z : ℝ,
        (ρa * Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
          ρb * Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)) *
          TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t) := by
  rw [cgfQuQu_apply]
  have ha : 0 < driftCoeff D τ pe t := driftCoeff_pos hD hτ hpe ht
  have hσ : 0 < quenchedStd D τ pe t := quenchedStd_pos hD hτ pe ht
  let cu : ℝ := √(2 * D * pe ^ 2 / τ)
  have hcu : 0 < cu := by positivity
  have hpdf_scale : ∀ w : ℝ, maxwellBoltzmannPDF D τ pe (cu * w) * cu =
      (1 / √π) * Real.exp (-w ^ 2) := fun w => by
    rw [maxwellBoltzmannPDF_eq hD hτ hpe (cu * w)]
    have h1 : √(τ / (2 * π * pe ^ 2 * D)) * cu = 1 / √π := by
      dsimp [cu]
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    have h2 : -τ * (cu * w) ^ 2 / (2 * pe ^ 2 * D) = -w ^ 2 := by
      dsimp [cu]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [h2]
    calc √(τ / (2 * π * pe ^ 2 * D)) * Real.exp (-w ^ 2) * cu
        = (√(τ / (2 * π * pe ^ 2 * D)) * cu) * Real.exp (-w ^ 2) := by ring
      _ = (1 / √π) * Real.exp (-w ^ 2) := by rw [h1]
  have hcu_drift : cu * (τ * (1 - Real.exp (-t / τ))) = √2 * driftCoeff D τ pe t := by
    dsimp [cu]; rw [driftCoeff_apply]
    have hsq : cu ^ 2 = 2 * D * pe ^ 2 / τ := Real.sq_sqrt (by positivity)
    have h1 : cu * τ = √2 * pe * √(D * τ) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, hsq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      field_simp
    calc cu * (τ * (1 - Real.exp (-t / τ))) = (cu * τ) * (1 - Real.exp (-t / τ)) := by ring
      _ = (√2 * pe * √(D * τ)) * (1 - Real.exp (-t / τ)) := by rw [h1]
      _ = √2 * (pe * √(D * τ) * (1 - Real.exp (-t / τ))) := by ring
  have hinner_nonpos : ∀ {y : ℝ}, y ≤ 0 →
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u) =
      ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) * Real.log (1 + (Real.exp lam - 1) / 2 *
        TauCeti.Real.erfc ((-y - √2 * driftCoeff D τ pe t * w) /
          (√2 * quenchedStd D τ pe t))) := by
    intro y hy
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun u => maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u))
      cu
    rw [abs_of_pos (inv_pos.mpr hcu), smul_eq_mul] at hsub
    symm at hsub
    rw [inv_mul_eq_iff_eq_mul₀ hcu.ne'] at hsub
    rw [hsub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [singleParticleFactor_eq_of_nonpos hD hτ pe lam y (cu * w) ht hy]
    have hm : -meanPos τ y (cu * w) t = -y - √2 * driftCoeff D τ pe t * w := by
      rw [meanPos_apply, ← hcu_drift]; ring
    rw [hm, ← hpdf_scale w]; ring
  have hinner_pos : ∀ {y : ℝ}, 0 < y →
      ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u) =
      ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) * Real.log (1 + (Real.exp (-lam) - 1) / 2 *
        TauCeti.Real.erfc ((y - √2 * driftCoeff D τ pe t * w) /
          (√2 * quenchedStd D τ pe t))) := by
    intro y hy
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun u => maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u))
      cu
    rw [abs_of_pos (inv_pos.mpr hcu), smul_eq_mul] at hsub
    symm at hsub
    rw [inv_mul_eq_iff_eq_mul₀ hcu.ne'] at hsub
    rw [hsub, ← integral_const_mul]
    have hneg := integral_neg_eq_self (fun w : ℝ => cu * (maxwellBoltzmannPDF D τ pe (cu * w) *
      Real.log (singleParticleFactor D τ pe t lam y (cu * w))))
    rw [← hneg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [singleParticleFactor_eq_of_pos hD hτ pe lam y (cu * (-w)) ht hy]
    have hm : meanPos τ y (cu * (-w)) t = y - √2 * driftCoeff D τ pe t * w := by
      rw [meanPos_apply, ← hcu_drift]; ring
    have hmp : maxwellBoltzmannPDF D τ pe (cu * (-w)) = maxwellBoltzmannPDF D τ pe (cu * w) := by
      rw [mul_neg, maxwellBoltzmannPDF_neg]
    rw [hm, hmp, ← hpdf_scale w]; ring
  obtain ⟨hint_a, heq_a⟩ := quenched_double_integral_eq ha hσ lam
  obtain ⟨hint_b, heq_b⟩ := quenched_double_integral_eq ha hσ (-lam)
  let F : ℝ → ℝ := fun y => domainWallDensity ρa ρb y *
    ∫ u : ℝ, maxwellBoltzmannPDF D τ pe u * Real.log (singleParticleFactor D τ pe t lam y u)
  let hA : ℝ → ℝ := fun s => ρa * ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
    Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc
      ((s - √2 * driftCoeff D τ pe t * w) / (√2 * quenchedStd D τ pe t)))
  have hhA_int : IntegrableOn hA (Ioi (0 : ℝ)) := hint_a.const_mul ρa
  have hF_left : IntegrableOn F (Iic (0 : ℝ)) := by
    have hmap : IntegrableOn (fun y : ℝ => hA (-y)) (Iic (0 : ℝ)) := by
      have hme : MeasurableEmbedding (fun y : ℝ => -y) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
      simp only [Function.comp_def, neg_neg, neg_preimage, neg_Iic, neg_zero]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hhA_int
    refine hmap.congr_fun ?_ measurableSet_Iic
    intro y hy; change y ≤ 0 at hy
    simp only [F, hA, domainWallDensity_of_nonpos hy, hinner_nonpos hy]
  have hhB_int : IntegrableOn (fun y : ℝ => ρb * ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
      Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc
        ((y - √2 * driftCoeff D τ pe t * w) / (√2 * quenchedStd D τ pe t)))) (Ioi (0 : ℝ)) :=
    hint_b.const_mul ρb
  have hF_right : IntegrableOn F (Ioi (0 : ℝ)) := by
    refine hhB_int.congr_fun ?_ measurableSet_Ioi
    intro y hy; change 0 < y at hy
    simp only [F, domainWallDensity_of_pos hy, hinner_pos hy]
  change ∫ y : ℝ, F y = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hF_left hF_right]
  have hL : ∫ y in Iic (0 : ℝ), F y = ρa * (quenchedStd D τ pe t / √2) * ∫ z : ℝ,
      Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t) := by
    have hc : ∫ y in Iic (0 : ℝ), F y = ∫ y in Iic (0 : ℝ),
        ρa * ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
          Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc
            ((-y - √2 * driftCoeff D τ pe t * w) / (√2 * quenchedStd D τ pe t))) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      change y ≤ 0 at hy; simp only [F, domainWallDensity_of_nonpos hy, hinner_nonpos hy]
    rw [hc, integral_const_mul, integral_Iic_neg_zero (fun s : ℝ => ∫ w : ℝ,
      (1 / √π) * Real.exp (-w ^ 2) * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc
        ((s - √2 * driftCoeff D τ pe t * w) / (√2 * quenchedStd D τ pe t)))), heq_a]
    ring
  have hR : ∫ y in Ioi (0 : ℝ), F y = ρb * (quenchedStd D τ pe t / √2) * ∫ z : ℝ,
      Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t) := by
    have hc : ∫ y in Ioi (0 : ℝ), F y = ∫ y in Ioi (0 : ℝ),
        ρb * ∫ w : ℝ, (1 / √π) * Real.exp (-w ^ 2) *
          Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc
            ((y - √2 * driftCoeff D τ pe t * w) / (√2 * quenchedStd D τ pe t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      change 0 < y at hy; simp only [F, domainWallDensity_of_pos hy, hinner_pos hy]
    rw [hc, integral_const_mul, heq_b]; ring
  rw [hL, hR]
  have hi_a : Integrable (fun z : ℝ =>
      Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t)) volume :=
    (integrable_log_erfc_mul_erfc (div_pos hσ ha) lam).congr
      (Eventually.of_forall fun z => by dsimp only; congr 2; ring)
  have hi_b : Integrable (fun z : ℝ =>
      Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t)) volume :=
    (integrable_log_erfc_mul_erfc (div_pos hσ ha) (-lam)).congr
      (Eventually.of_forall fun z => by dsimp only; congr 2; ring)
  have hcomb : (quenchedStd D τ pe t / √2) *
      (ρa * (∫ z : ℝ, Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
          TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t)) +
        ρb * (∫ z : ℝ,
          Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
            TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t))) =
      (quenchedStd D τ pe t / √2) * ∫ z : ℝ,
        (ρa * Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
          ρb * Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)) *
          TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t) := by
    congr 1
    have hia' := integral_const_mul (μ := volume) ρa (fun z : ℝ =>
      Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t))
    have hib' := integral_const_mul (μ := volume) ρb (fun z : ℝ =>
      Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t))
    rw [← hia', ← hib', ← integral_add (hi_a.const_mul ρa) (hi_b.const_mul ρb)]
    refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
  rw [← hcomb]; ring

/-- Equilibrium coincidence
`\mu_{\mathrm{qu},\mathrm{qu}}(\lambda) = \mu_{\mathrm{qu},0}(\lambda)`
when `\rho_a = \rho_b = \rho` (line 161 of `Main.tex`). -/
theorem cgfQuQu_eq_cgfQuZero_of_eq_density {D τ pe t : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hpe : 0 < pe) (ρ : ℝ) (ht : 0 < t) (lam : ℝ) :
    cgfQuQu D τ pe ρ ρ t lam = cgfQuZero D τ pe ρ ρ t lam := by
  rw [cgfQuQu_eq hD hτ hpe ρ ρ ht lam, cgfQuZero_eq_rescaled_cgfQuAn hD hτ pe ρ ρ ht lam,
    cgfQuAn_eq hD hτ pe ρ ρ ht lam]
  have ha : 0 < driftCoeff D τ pe t := driftCoeff_pos hD hτ hpe ht
  have hσ : 0 < quenchedStd D τ pe t := quenchedStd_pos hD hτ pe ht
  have hσa_ne : annealedStd D τ pe t ≠ 0 := (annealedStd_pos hD hτ pe ht).ne'
  set c : ℝ := quenchedStd D τ pe t / driftCoeff D τ pe t
  let f : ℝ → ℝ := fun z =>
    Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
      Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)
  let g : ℝ → ℝ := fun z =>
    Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
      Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)
  have herfc_pos_swap : ∀ a w : ℝ,
      0 < Real.exp a + (1 - Real.exp a) / 2 * TauCeti.Real.erfc w := fun a w => by
    have h := one_add_half_erfc_pos a (-w)
    rw [TauCeti.Real.erfc_neg] at h
    linarith
  have hf_eq_g : ∀ z : ℝ, f z = g z := fun z => by
    have hp1 := herfc_pos_swap lam z
    have hp2 := herfc_pos_swap (-lam) z
    dsimp [f, g]
    rw [← Real.log_mul hp1.ne' hp2.ne',
      ← Real.log_mul (one_add_half_erfc_pos lam z).ne' (one_add_half_erfc_pos (-lam) z).ne']
    congr 1; rw [Real.exp_neg]; field_simp
  have hf_even : ∀ z : ℝ, f (-z) = f z := fun z => by
    have hp1 := herfc_pos_swap lam (-z)
    have hp2 := herfc_pos_swap (-lam) (-z)
    have hq1 := herfc_pos_swap lam z
    have hq2 := herfc_pos_swap (-lam) z
    dsimp [f]
    rw [← Real.log_mul hp1.ne' hp2.ne', ← Real.log_mul hq1.ne' hq2.ne', TauCeti.Real.erfc_neg]
    congr 1; rw [Real.exp_neg]; field_simp; ring
  have hf_int_right : IntegrableOn f (Ioi (0 : ℝ)) :=
    ((integrableOn_log_half_erfc_Ioi lam).add (integrableOn_log_half_erfc_Ioi (-lam))).congr_fun
      (fun z _ => (hf_eq_g z).symm) measurableSet_Ioi
  have hf_int_left : IntegrableOn f (Iic (0 : ℝ)) := by
    have hme : MeasurableEmbedding (fun z : ℝ => -z) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hme.integrableOn_map_iff]
    simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (hf_int_right.congr_fun (fun z _ => (hf_even z).symm) measurableSet_Ioi)
  have hf_int : Integrable f volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hf_int_left.union hf_int_right
  have hc_pos : 0 < c := div_pos hσ ha
  have hfc_int : Integrable (fun z : ℝ => f z * TauCeti.Real.erfc (c * z)) volume :=
    ((integrable_log_erfc_mul_erfc hc_pos lam).add
      (integrable_log_erfc_mul_erfc hc_pos (-lam))).congr
      (Eventually.of_forall fun z => by dsimp [f]; ring)
  have hswap : ∫ z : ℝ, f z * TauCeti.Real.erfc (c * z) =
      ∫ z : ℝ, f z * (2 - TauCeti.Real.erfc (c * z)) := by
    rw [← integral_neg_eq_self (fun z => f z * TauCeti.Real.erfc (c * z))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hf_even z, mul_neg, TauCeti.Real.erfc_neg]
  have hhalf : ∫ z : ℝ, f z * TauCeti.Real.erfc (c * z) = ∫ z : ℝ, f z := by
    have hsub_int : Integrable (fun z : ℝ => 2 * f z - f z * TauCeti.Real.erfc (c * z)) volume :=
      (hf_int.const_mul 2).sub hfc_int
    have hadd := integral_add hfc_int hsub_int
    have h1 : ∫ z : ℝ, f z * TauCeti.Real.erfc (c * z) =
        ∫ z : ℝ, (2 * f z - f z * TauCeti.Real.erfc (c * z)) := by
      rw [hswap]; refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
    have h2 : (∫ z : ℝ, f z * TauCeti.Real.erfc (c * z)) +
          (∫ z : ℝ, (2 * f z - f z * TauCeti.Real.erfc (c * z))) = 2 * ∫ z : ℝ, f z := by
      rw [← hadd, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
    rw [← h1] at h2
    linarith
  have hsplit : ∫ z : ℝ, f z = 2 * ∫ z in Ioi (0 : ℝ), g z := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hf_int_left hf_int_right]
    have hleft : ∫ z in Iic (0 : ℝ), f z = ∫ z in Ioi (0 : ℝ), f z := by
      rw [← integral_Iic_neg_zero f]
      exact setIntegral_congr_fun measurableSet_Iic fun z _ => (hf_even z).symm
    rw [hleft, setIntegral_congr_fun measurableSet_Ioi fun z _ => hf_eq_g z]; ring
  have hleft_simp : ∫ z : ℝ,
      (ρ * Real.log (Real.exp lam + (1 - Real.exp lam) / 2 * TauCeti.Real.erfc z) +
        ρ * Real.log (Real.exp (-lam) + (1 - Real.exp (-lam)) / 2 * TauCeti.Real.erfc z)) *
        TauCeti.Real.erfc (z * quenchedStd D τ pe t / driftCoeff D τ pe t) =
      ρ * ∫ z : ℝ, f z * TauCeti.Real.erfc (c * z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp [f, c]
    have hc_arg : z * quenchedStd D τ pe t / driftCoeff D τ pe t =
        quenchedStd D τ pe t / driftCoeff D τ pe t * z := by ring
    rw [hc_arg]; ring
  have hright_simp : ∫ z in Ioi (0 : ℝ),
      (ρ * Real.log (1 + (Real.exp lam - 1) / 2 * TauCeti.Real.erfc z) +
        ρ * Real.log (1 + (Real.exp (-lam) - 1) / 2 * TauCeti.Real.erfc z)) =
      ρ * ∫ z in Ioi (0 : ℝ), g z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    dsimp [g]; ring
  rw [hleft_simp, hhalf, hsplit, hright_simp]
  field_simp
  rw [Real.sq_sqrt zero_le_two]; ring

end Papers.arxiv_2608_25916
