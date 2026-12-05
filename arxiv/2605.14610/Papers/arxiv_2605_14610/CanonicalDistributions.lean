module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Zabolotnii, "Parametrically Adaptive
   Transition Polynomial: a Signed-Parity Continuous-alpha Extension of Kunchenko Stochastic
   Polynomials", arXiv:2605.14610 (v5), https://arxiv.org/abs/2605.14610v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_14610.DegeneracyAndSolver
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Distributions.StudentT.WeightedIntegral

/-!
# Canonical Probability Distribution Specializations

Formalization of the canonical probability distribution specializations of `arXiv:2605.14610v5`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Gaussian $\mathcal{N}(0, v)$ (§4.2)**: fractional absolute moment formula $\nu_q$,
  second moment $\nu_2 = v$, fractional Stein's identity $\nu_{p+1} = p\,c_2\,\nu_{p-1}$ and
  expectation form $\mathbb{E}[x\,\varphi_2(x;\alpha)] = c_2\,\mathbb{E}[\varphi_2'(x;\alpha)]$,
  positivity of $\Delta_2(\alpha)$, and constant efficiency $g_2(\alpha) = 1$.
- **Unit Laplace $\mathrm{Laplace}(0, 1)$ (§6.1)**: integrability and exact Gamma moments
  $\nu_q = \Gamma(q + 1)$ for $q > -1$, vanishing signed fractional moments $\sigma_q = 0$,
  positivity of $\Delta_2(\alpha)$, closed-form $g_2(\alpha) = g_2^{\mathrm{Lap}}(\alpha)$,
  exact endpoints $g_2(0) = (2 - \frac{9}{16}\pi)/(2 - \frac{1}{2}\pi)$ and $g_2(1) = 3/4$ with
  $g_2(0) < g_2(1)$, and excess kurtosis $\gamma_4 = 3$.
- **Generalized Gaussian $\mathrm{GG}(\beta)$ (§6.1)**: realized on
  `TauCeti.Probability.generalizedNormalMeasure 0 σ β`, giving fractional absolute moments
  $\nu_q = \sigma^q \Gamma((q+1)/\beta)/\Gamma(1/\beta)$ for $q > -1$ and excess kurtosis
  $\gamma_4 = \Gamma(5/\beta)\Gamma(1/\beta)/\Gamma(3/\beta)^2 - 3$ with Laplace ($\beta = 1$,
  $\gamma_4 = 3$) and Gaussian ($\beta = 2$, $\gamma_4 = 0$) specializations.
- **Student-$t_\nu$ (§6.1)**: fractional absolute moments for $-1 < q < \nu$, unit-variance
  standardized moments for $\nu > 2$, excess kurtosis $\gamma_4 = 6 / (\nu - 4)$ for $\nu > 4$
  (and compatibility with `ProbabilityTheory.excessKurtosis`), and the $\nu = 6$ value
  $\gamma_4 = 3$.
- **Cauchy boundary (§6.1)**: fractional moment finiteness for $-1 < q < 1$, divergence for
  $q \ge 1$, and infinite second moment under `cauchyMeasure 0 1`.
-/

public section

namespace Papers.arxiv_2605_14610

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Gaussian $\mathcal{N}(0, v)$: fractional moments, Stein's identity, and $g_2(\alpha) = 1$ -/

private lemma gaussianPDFReal_zero_mul_rpow_abs_eq (v : ℝ≥0) (q x : ℝ) :
    gaussianPDFReal 0 v x * |x| ^ q =
      (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        (|x| ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * |x| ^ 2)) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  rw [← sq_abs x, div_eq_mul_inv, show -|x| ^ 2 * (2 * (v : ℝ))⁻¹ =
    -((2 * (v : ℝ))⁻¹) * |x| ^ 2 by ring]
  ring

/-- Every fractional absolute power $|x|^q$ with $q > -1$ is integrable under a non-degenerate
centered Gaussian distribution $\mathcal{N}(0, v)$ (`v > 0`). -/
theorem gaussianReal_integrable_rpow_abs {v : ℝ≥0} (hv : 0 < v) {q : ℝ} (hq : -1 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 v) := by
  have hv0 : v ≠ 0 := hv.ne'
  rw [gaussianReal_of_var_ne_zero 0 hv0, gaussianPDF_def 0 v,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDFReal 0 v).aemeasurable
      (ae_of_all _ (gaussianPDFReal_nonneg 0 v))]
  have hb : (0 : ℝ) < (2 * (v : ℝ))⁻¹ := by positivity
  have hIoi : IntegrableOn
      (fun t : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        (t ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * t ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hq).const_mul _
  have habs := TauCeti.MeasureTheory.integrable_comp_abs hIoi
  refine habs.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul]
  exact (gaussianPDFReal_zero_mul_rpow_abs_eq v q x).symm

/-- Closed-form fractional absolute moments of $\mathcal{N}(0, v)$ for $v > 0$ and $q > -1$:
$$\mathbb{E}[|X|^q] = \frac{(2v)^{q/2}\,\Gamma((q + 1)/2)}{\sqrt{\pi}}.$$ -/
theorem gaussianReal_fracAbsMoment {v : ℝ≥0} (hv : 0 < v) {q : ℝ} (hq : -1 < q) :
    fracAbsMoment id q (gaussianReal 0 v) =
      (2 * (v : ℝ)) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi := by
  have hv0 : v ≠ 0 := hv.ne'
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have ha : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  have hb : (0 : ℝ) < (2 * (v : ℝ))⁻¹ := inv_pos.mpr ha
  rw [fracAbsMoment_def, integral_gaussianReal_eq_integral_smul hv0]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 v x • |id x| ^ q) =
      fun x : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        (|x| ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * |x| ^ 2)) := by
    ext x
    simp only [id_eq, smul_eq_mul]
    exact gaussianPDFReal_zero_mul_rpow_abs_eq v q x
  rw [heq, integral_comp_abs (f := fun t : ℝ ↦
    (√(2 * Real.pi * (v : ℝ)))⁻¹ * (t ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * t ^ 2)))]
  have hIoi : ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * t ^ 2) =
      ((2 * (v : ℝ))⁻¹) ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2) := by
    have hpow : (fun t : ℝ ↦ t ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * t ^ 2)) =
        fun t : ℝ ↦ t ^ q * Real.exp (-((2 * (v : ℝ))⁻¹) * t ^ (2 : ℝ)) := by
      ext t
      rw [Real.rpow_two]
    rw [hpow]
    exact integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2) hq hb
  rw [integral_const_mul, hIoi]
  have hpow_inv : ((2 * (v : ℝ))⁻¹) ^ (-(q + 1) / 2) = (2 * (v : ℝ)) ^ ((q + 1) / 2) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
    congr 1
    ring
  have hpow_split : (2 * (v : ℝ)) ^ ((q + 1) / 2) =
      (2 * (v : ℝ)) ^ (q / 2) * Real.sqrt (2 * (v : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
    congr 1
    ring
  have hsqrt_mul : Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt (2 * (v : ℝ)) * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) * Real.pi * (v : ℝ) = (2 * (v : ℝ)) * Real.pi by ring,
      Real.sqrt_mul ha.le]
  have hsq_a : Real.sqrt (2 * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpow_inv, hpow_split, hsqrt_mul]
  field_simp [hsq_a, hsq_pi]

/-- Second absolute moment of $\mathcal{N}(0, v)$: $\nu_2 = v$ for $v > 0$. -/
theorem gaussianReal_fracAbsMoment_two {v : ℝ≥0} (hv : 0 < v) :
    fracAbsMoment id 2 (gaussianReal 0 v) = (v : ℝ) := by
  rw [gaussianReal_fracAbsMoment hv (by norm_num)]
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h32, h22, Real.rpow_one, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
    Real.Gamma_one_half_eq]
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq_pi]

/-- Fractional Stein's identity for $\mathcal{N}(0, v)$ (`sec4_efficiency.tex`, lines 238–241):
$\nu_{p+1} = p\,c_2\,\nu_{p-1}$ for all $p > 0$. -/
theorem gaussianReal_stein_identity {v : ℝ≥0} (hv : 0 < v) {p : ℝ} (hp : 0 < p) :
    fracAbsMoment id (p + 1) (gaussianReal 0 v) =
      p * fracAbsMoment id 2 (gaussianReal 0 v) * fracAbsMoment id (p - 1) (gaussianReal 0 v) := by
  have ha : (0 : ℝ) < 2 * (v : ℝ) := by positivity
  rw [gaussianReal_fracAbsMoment hv (by linarith), gaussianReal_fracAbsMoment_two hv,
    gaussianReal_fracAbsMoment hv (by linarith)]
  have hγ : ((p + 1) + 1) / 2 = p / 2 + 1 := by ring
  have hγ' : (p - 1 + 1) / 2 = p / 2 := by ring
  have hpow : (2 * (v : ℝ)) ^ ((p + 1) / 2) =
      (2 * (v : ℝ)) ^ ((p - 1) / 2) * (2 * (v : ℝ)) := by
    rw [← Real.rpow_add_one ha.ne']
    congr 1
    ring
  rw [hγ, hγ', Real.Gamma_add_one (by linarith : p / 2 ≠ 0), hpow]
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq_pi]

/-- Expectation form of Stein's identity for the PATP basis function $\varphi_2(\cdot; \alpha)$
under $\mathcal{N}(0, v)$ (`sec4_efficiency.tex`, line 235):
$\mathbb{E}[x\,\varphi_2(x; \alpha)] = \nu_2\,\mathbb{E}[p_2(\alpha)|x|^{p_2(\alpha)-1}]$. -/
theorem gaussianReal_stein_expectation {v : ℝ≥0} (hv : 0 < v) (α : ℝ) :
    ∫ x, x * patpBasis 2 α x ∂gaussianReal 0 v =
      fracAbsMoment id 2 (gaussianReal 0 v) *
        ∫ x, patpExponent 2 α * |x| ^ (patpExponent 2 α - 1) ∂gaussianReal 0 v :=
  (stein_identity_patpBasisTwo_iff id (gaussianReal 0 v) α).mp
    (gaussianReal_stein_identity hv (patpExponent_two_pos α))

/-- Strict positivity of the $S = 2$ PATP determinant $\Delta_2(\alpha)$ under $\mathcal{N}(0, v)$
for all $v > 0$, $\alpha \ge 0$, and $\alpha \neq 1/2$. -/
theorem gaussianReal_patp2Body_pos {v : ℝ≥0} (hv : 0 < v) {α : ℝ}
    (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2) :
    0 < patp2Body id (gaussianReal 0 v) α := by
  have hcenter : ∫ x : ℝ, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hsupp : Ioo (-1 : ℝ) 1 ⊆ ((gaussianReal 0 v).map id).support := by
    intro x _
    rw [Measure.map_id, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    have hvol : 0 < volume U :=
      lt_of_lt_of_le (hV_open.measure_pos volume ⟨x, hxV⟩) (measure_mono hVU)
    exact pos_iff_ne_zero.mpr fun h0 ↦
      hvol.ne' ((gaussianReal_absolutelyContinuous' 0 hv.ne') h0)
  have hmom : ∀ i j : Fin 2,
      Integrable (fun x : ℝ ↦
        |x| ^ (patpExponent (i.1 + 1) α + patpExponent (j.1 + 1) α)) (gaussianReal 0 v) := by
    intro i j
    refine gaussianReal_integrable_rpow_abs hv ?_
    have hi : 0 < patpExponent (i.1 + 1) α := patpExponent_pos_of_le_five (by omega) (by omega) α
    have hj : 0 < patpExponent (j.1 + 1) α := patpExponent_pos_of_le_five (by omega) (by omega) α
    linarith
  have hposdef := patpCorrelantMatrix_posDef aemeasurable_id hcenter (by norm_num : (-1 : ℝ) < 1)
    hsupp hα0 hαhalf (memLp_patpBasis_of_integrable_rpow_add aemeasurable_id hmom)
  rw [← det_patp2CorrelantMatrix,
    ← correlantMatrix_patp2_eq_patp2CorrelantMatrix id (gaussianReal 0 v) α hcenter]
  exact hposdef.det_pos

/-- No-gain optimality for Gaussian noise (`sec4_efficiency.tex`, line 240):
$g_2(\alpha) = 1$ identically under $\mathcal{N}(0, v)$ for all $v > 0$, $\alpha \ge 0$, and
$\alpha \neq 1/2$. -/
theorem gaussianReal_g2ClosedForm_eq_one {v : ℝ≥0} (hv : 0 < v) {α : ℝ}
    (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2) :
    g2ClosedForm id (gaussianReal 0 v) α = 1 :=
  (g2ClosedForm_eq_one_iff id (gaussianReal 0 v) α
    (gaussianReal_patp2Body_pos hv hα0 hαhalf)).mpr
    (gaussianReal_stein_identity hv (patpExponent_two_pos α))

/-! ### Unit Laplace $\mathrm{Laplace}(0, 1)$ (§6.1) -/

private lemma laplaceMeasure_zero_one_symm :
    IdentDistrib id (-id)
      (TauCeti.Probability.laplaceMeasure 0 1) (TauCeti.Probability.laplaceMeasure 0 1) := by
  refine ⟨aemeasurable_id, aemeasurable_id.neg, Measure.ext fun s hs ↦ ?_⟩
  have hneg_eq : (-id : ℝ → ℝ) = Neg.neg := rfl
  rw [Measure.map_id, hneg_eq, Measure.map_apply measurable_neg hs,
    TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hpres : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have hpdf : ∀ x : ℝ, TauCeti.Probability.laplacePDF 0 1 (-x) =
      TauCeti.Probability.laplacePDF 0 1 x := by
    intro x
    simp only [TauCeti.Probability.laplacePDF_of_pos zero_lt_one, sub_zero, abs_neg]
  rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hind : (fun x : ℝ ↦ (Neg.neg ⁻¹' s).indicator (TauCeti.Probability.laplacePDF 0 1) x) =
      fun x : ℝ ↦ s.indicator (TauCeti.Probability.laplacePDF 0 1) (-x) := by
    ext x
    by_cases hx : -x ∈ s
    · rw [Set.indicator_of_mem (show x ∈ Neg.neg ⁻¹' s from hx), Set.indicator_of_mem hx, hpdf x]
    · rw [Set.indicator_of_notMem (show x ∉ Neg.neg ⁻¹' s from hx), Set.indicator_of_notMem hx]
  rw [hind]
  exact (hpres.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding
    (s.indicator (TauCeti.Probability.laplacePDF 0 1))).symm

/-- Integrability of $|x|^q$ under `TauCeti.Probability.laplaceMeasure 0 1` for all $q > -1$. -/
theorem laplaceMeasure_integrable_rpow_abs {q : ℝ} (hq : -1 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (TauCeti.Probability.laplaceMeasure 0 1) := by
  rw [TauCeti.Probability.integrable_laplaceMeasure_iff]
  have hIoi : IntegrableOn
      (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ q * Real.exp (-t ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_rpow hq zero_lt_one).const_mul _
  have habs := TauCeti.MeasureTheory.integrable_comp_abs hIoi
  refine habs.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
    sub_zero, div_one, Real.rpow_one]
  ring

/-- Fractional absolute moments of $\mathrm{Laplace}(0, 1)$ (`sec6_illustrations.tex`, line 29):
$\nu_q = \Gamma(q + 1)$ for all $q > -1$. -/
theorem laplaceMeasure_fracAbsMoment {q : ℝ} (hq : -1 < q) :
    fracAbsMoment id q (TauCeti.Probability.laplaceMeasure 0 1) = Real.Gamma (q + 1) := by
  rw [fracAbsMoment_def, TauCeti.Probability.integral_laplaceMeasure_eq]
  have heq : (fun x : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 x • |id x| ^ q) =
      fun x : ℝ ↦ (2 : ℝ)⁻¹ * (|x| ^ q * Real.exp (-|x| ^ (1 : ℝ))) := by
    ext x
    simp only [id_eq, smul_eq_mul, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
      sub_zero, div_one, Real.rpow_one]
    ring
  rw [heq, integral_comp_abs (f := fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ q * Real.exp (-t ^ (1 : ℝ)))),
    integral_const_mul, integral_rpow_mul_exp_neg_rpow zero_lt_one hq]
  norm_num
  ring

/-- Vanishing of every signed fractional moment $\sigma_q$ for $\mathrm{Laplace}(0, 1)$. -/
theorem laplaceMeasure_fracSignedMoment_eq_zero (q : ℝ) :
    fracSignedMoment id q (TauCeti.Probability.laplaceMeasure 0 1) = 0 :=
  fracSignedMoment_eq_zero_of_symm laplaceMeasure_zero_one_symm q

/-- Strict positivity of the $S = 2$ PATP determinant $\Delta_2(\alpha)$ under
$\mathrm{Laplace}(0, 1)$ for all $\alpha \ge 0$ and $\alpha \neq 1/2$. -/
theorem laplaceMeasure_patp2Body_pos {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2) :
    0 < patp2Body id (TauCeti.Probability.laplaceMeasure 0 1) α := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hcenter : ∫ x : ℝ, x ∂TauCeti.Probability.laplaceMeasure 0 1 = 0 := by
    have h1 := fracSignedMoment_eq_zero_of_symm laplaceMeasure_zero_one_symm 1
    rw [fracSignedMoment_def] at h1
    simpa only [id_eq, ← fracPowerOdd_def, fracPowerOdd_one] using h1
  have hsupp :
      Ioo (-1 : ℝ) 1 ⊆ ((TauCeti.Probability.laplaceMeasure 0 1).map id).support := by
    intro x _
    rw [Measure.map_id, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ hV_open.measurableSet,
      setLIntegral_pos_iff (TauCeti.Probability.measurable_laplacePDF 0 1)]
    have hsup_univ : Function.support (TauCeti.Probability.laplacePDF 0 1) = univ := by
      ext y
      simp only [Function.mem_support, mem_univ, iff_true, ne_eq, ← pos_iff_ne_zero]
      rw [TauCeti.Probability.laplacePDF_eq_ofReal, ENNReal.ofReal_pos]
      exact TauCeti.Probability.laplacePDFReal_pos zero_lt_one 0 y
    rw [hsup_univ, univ_inter]
    exact hV_open.measure_pos volume ⟨x, hxV⟩
  have hmom : ∀ i j : Fin 2,
      Integrable (fun x : ℝ ↦
        |x| ^ (patpExponent (i.1 + 1) α + patpExponent (j.1 + 1) α))
        (TauCeti.Probability.laplaceMeasure 0 1) := by
    intro i j
    refine laplaceMeasure_integrable_rpow_abs ?_
    have hi : 0 < patpExponent (i.1 + 1) α := patpExponent_pos_of_le_five (by omega) (by omega) α
    have hj : 0 < patpExponent (j.1 + 1) α := patpExponent_pos_of_le_five (by omega) (by omega) α
    linarith
  have hposdef := patpCorrelantMatrix_posDef aemeasurable_id hcenter (by norm_num : (-1 : ℝ) < 1)
    hsupp hα0 hαhalf (memLp_patpBasis_of_integrable_rpow_add aemeasurable_id hmom)
  rw [← det_patp2CorrelantMatrix,
    ← correlantMatrix_patp2_eq_patp2CorrelantMatrix id
      (TauCeti.Probability.laplaceMeasure 0 1) α hcenter]
  exact hposdef.det_pos

/-- Closed-form variance reduction coefficient $g_2^{\mathrm{Lap}}(\alpha)$ for the symmetric
unit Laplace distribution ($\nu_q = \Gamma(q + 1)$ for $q > -1$, $c_2 = 2$, $\sigma_p = 0$):
$$g_2^{\mathrm{Lap}}(\alpha) =
  \frac{2\Gamma(2p+1) - \Gamma(p+2)^2}{2\Gamma(2p+1) - 4 p^3 \Gamma(p)^2},
  \qquad p = p_2(\alpha).$$ -/
noncomputable def laplaceG2ClosedForm (α : ℝ) : ℝ :=
  let p := patpExponent 2 α
  (2 * Real.Gamma (2 * p + 1) - (Real.Gamma (p + 2)) ^ 2) /
    (2 * Real.Gamma (2 * p + 1) - 4 * p ^ 3 * (Real.Gamma p) ^ 2)

/-- Definitional unfolding of `laplaceG2ClosedForm`. -/
theorem laplaceG2ClosedForm_def (α : ℝ) :
    laplaceG2ClosedForm α =
      let p := patpExponent 2 α
      (2 * Real.Gamma (2 * p + 1) - (Real.Gamma (p + 2)) ^ 2) /
        (2 * Real.Gamma (2 * p + 1) - 4 * p ^ 3 * (Real.Gamma p) ^ 2) := by
  unfold laplaceG2ClosedForm; rfl

/-- Reduction of `g2ClosedForm` to `laplaceG2ClosedForm` whenever the fractional moments match
$\nu_q = \Gamma(q + 1)$ and $\sigma_p = 0$. -/
theorem g2ClosedForm_eq_laplaceG2ClosedForm {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hc₂ : fracAbsMoment X 2 μ = 2)
    (hνm : fracAbsMoment X (patpExponent 2 α - 1) μ = Real.Gamma (patpExponent 2 α))
    (hνp : fracAbsMoment X (patpExponent 2 α + 1) μ = Real.Gamma (patpExponent 2 α + 2))
    (hν2p : fracAbsMoment X (2 * patpExponent 2 α) μ = Real.Gamma (2 * patpExponent 2 α + 1))
    (hσp : fracSignedMoment X (patpExponent 2 α) μ = 0) :
    g2ClosedForm X μ α = laplaceG2ClosedForm α := by
  set p := patpExponent 2 α
  have hp_pos : 0 < p := patpExponent_two_pos α
  have hp1_pos : 0 < p + 1 := by linarith
  have hΓ : Real.Gamma (p + 2) = p * (p + 1) * Real.Gamma p := by
    have h1 : p + 2 = (p + 1) + 1 := by ring
    rw [h1, Real.Gamma_add_one hp1_pos.ne', Real.Gamma_add_one hp_pos.ne']
    ring
  rw [g2ClosedForm_def, laplaceG2ClosedForm_def]
  dsimp only [p] at hc₂ hνm hνp hν2p hσp hΓ ⊢
  rw [hc₂, hνm, hνp, hν2p, hσp]
  congr 1
  · ring
  · rw [hΓ]
    ring

/-- Equivalence of `laplaceG2ClosedForm` with the displayed Laplace formula in
`sec6_illustrations.tex` (§6.1, line 31):
$$g_2^{\mathrm{Lap}}(\alpha) = \frac{2\Gamma(2p+1) - \Gamma(p+2)^2}
  {2\bigl[\Gamma(2p+1) - 2p\,\Gamma(p+2)\Gamma(p) + 2p^2\Gamma(p)^2\bigr]}.$$ -/
theorem laplaceG2ClosedForm_eq_displayed (α : ℝ) :
    let p := patpExponent 2 α
    laplaceG2ClosedForm α =
      (2 * Real.Gamma (2 * p + 1) - (Real.Gamma (p + 2)) ^ 2) /
        (2 * (Real.Gamma (2 * p + 1) - 2 * p * Real.Gamma (p + 2) * Real.Gamma p +
          2 * p ^ 2 * (Real.Gamma p) ^ 2)) := by
  intro p
  have hp_pos : 0 < p := patpExponent_two_pos α
  have hp1_pos : 0 < p + 1 := by linarith
  have hΓ : Real.Gamma (p + 2) = p * (p + 1) * Real.Gamma p := by
    have h1 : p + 2 = (p + 1) + 1 := by ring
    rw [h1, Real.Gamma_add_one hp1_pos.ne', Real.Gamma_add_one hp_pos.ne']
    ring
  rw [laplaceG2ClosedForm_def]
  dsimp only [p] at hΓ ⊢
  congr 1
  rw [hΓ]
  ring

/-- At $\alpha = 0$ ($p_2(0) = 1/2$), the exact Laplace efficiency coefficient is
$g_2^{\mathrm{Lap}}(0) = (2 - \frac{9}{16}\pi)/(2 - \frac{1}{2}\pi)$. -/
theorem laplaceG2ClosedForm_zero_value :
    laplaceG2ClosedForm 0 = (2 - (9 / 16) * Real.pi) / (2 - (1 / 2) * Real.pi) := by
  have hp0 : patpExponent 2 0 = 1 / 2 := patpExponent_zero (by norm_num)
  have hΓ1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hΓ2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, hΓ1, mul_one]
  have hΓhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hΓ52 : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = (3 / 2) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓhalf]
    ring
  have hpi_sq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [laplaceG2ClosedForm_def]
  dsimp only
  rw [hp0]
  norm_num [hΓ2, hΓhalf, hΓ52]
  congr 1
  · nlinarith [hpi_sq]
  · nlinarith [hpi_sq]

/-- At $\alpha = 1$ ($p_2(1) = 2$), the exact Laplace efficiency coefficient is
$g_2^{\mathrm{Lap}}(1) = 3/4$ (`sec6_illustrations.tex`, §6.1, line 32). -/
theorem laplaceG2ClosedForm_one_value :
    laplaceG2ClosedForm 1 = 3 / 4 := by
  have hp1 : patpExponent 2 1 = 2 := patpExponent_one (by norm_num)
  have hΓ1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hΓ2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, hΓ1, mul_one]
  have hΓ3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ2]
    norm_num
  have hΓ4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ3]
    norm_num
  have hΓ5 : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ4]
    norm_num
  rw [laplaceG2ClosedForm_def]
  dsimp only
  rw [hp1]
  norm_num [hΓ2, hΓ4, hΓ5]

/-- Specialization of `g2ClosedForm` to `TauCeti.Probability.laplaceMeasure 0 1`
(`sec6_illustrations.tex`, lines 29–31). -/
theorem laplaceMeasure_g2ClosedForm (α : ℝ) :
    g2ClosedForm id (TauCeti.Probability.laplaceMeasure 0 1) α = laplaceG2ClosedForm α := by
  have hp_pos : 0 < patpExponent 2 α := patpExponent_two_pos α
  refine g2ClosedForm_eq_laplaceG2ClosedForm id (TauCeti.Probability.laplaceMeasure 0 1) α ?_ ?_
    ?_ ?_ (laplaceMeasure_fracSignedMoment_eq_zero _)
  · rw [laplaceMeasure_fracAbsMoment (by norm_num),
      show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  · rw [laplaceMeasure_fracAbsMoment (by linarith)]
    ring_nf
  · rw [laplaceMeasure_fracAbsMoment (by linarith)]
    ring_nf
  · rw [laplaceMeasure_fracAbsMoment (by linarith)]

/-- Exact signed-parity endpoint efficiency for unit Laplace (`sec6_illustrations.tex`, line 32):
$g_2^{\mathrm{Lap}}(1) = 3/4$. -/
theorem laplaceMeasure_g2ClosedForm_one :
    g2ClosedForm id (TauCeti.Probability.laplaceMeasure 0 1) 1 = 3 / 4 := by
  rw [laplaceMeasure_g2ClosedForm, laplaceG2ClosedForm_one_value]

/-- Exact fractal-boundary endpoint efficiency for unit Laplace at $\alpha = 0$
(`sec6_illustrations.tex`, §6.1):
$g_2^{\mathrm{Lap}}(0) = (2 - \frac{9}{16}\pi)/(2 - \frac{1}{2}\pi)$. -/
theorem laplaceMeasure_g2ClosedForm_zero :
    g2ClosedForm id (TauCeti.Probability.laplaceMeasure 0 1) 0 =
      (2 - (9 / 16) * Real.pi) / (2 - (1 / 2) * Real.pi) := by
  rw [laplaceMeasure_g2ClosedForm, laplaceG2ClosedForm_zero_value]

/-- Strict efficiency advantage of the fractal endpoint $\alpha = 0$ over the signed-parity
endpoint $\alpha = 1$ for unit Laplace (`sec6_illustrations.tex`, §6.1):
$g_2^{\mathrm{Lap}}(0) < g_2^{\mathrm{Lap}}(1)$. -/
theorem laplaceMeasure_g2ClosedForm_zero_lt_one :
    g2ClosedForm id (TauCeti.Probability.laplaceMeasure 0 1) 0 <
      g2ClosedForm id (TauCeti.Probability.laplaceMeasure 0 1) 1 := by
  rw [laplaceMeasure_g2ClosedForm_zero, laplaceMeasure_g2ClosedForm_one]
  have hden : 0 < 2 - (1 / 2) * Real.pi := by linarith [Real.pi_lt_d2]
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
  linarith [Real.pi_gt_three]

/-- Excess kurtosis of unit Laplace (`sec6_illustrations.tex`, line 28): $\gamma_4 = 3$. -/
theorem laplaceMeasure_excessKurtosis :
    excessKurtosis (fracAbsMoment id 2 (TauCeti.Probability.laplaceMeasure 0 1))
      (fracAbsMoment id 4 (TauCeti.Probability.laplaceMeasure 0 1) -
        3 * fracAbsMoment id 2 (TauCeti.Probability.laplaceMeasure 0 1) ^ 2) = 3 := by
  rw [excessKurtosis_def, laplaceMeasure_fracAbsMoment (by norm_num),
    laplaceMeasure_fracAbsMoment (by norm_num)]
  have hΓ3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hΓ5 : Real.Gamma ((4 : ℝ) + 1) = 24 := by
    rw [show (4 : ℝ) + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hΓ3, hΓ5]
  norm_num

/-! ### Generalized Gaussian $\mathrm{GG}(\beta)$ (§6.1) -/

/-- Closed-form fractional absolute moments of $\mathrm{GG}(\beta)$
(`TauCeti.Probability.generalizedNormalMeasure 0 σ β`) for $q > -1$:
$$\nu_q = \frac{\sigma^q\,\Gamma((q+1)/\beta)}{\Gamma(1/\beta)}.$$ -/
theorem generalizedNormalMeasure_fracAbsMoment {β σ q : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hq : -1 < q) :
    fracAbsMoment id q (TauCeti.Probability.generalizedNormalMeasure 0 σ β) =
      σ ^ q * Real.Gamma ((q + 1) / β) / Real.Gamma (1 / β) := by
  have h := TauCeti.Probability.integral_rpow_abs_sub_generalizedNormalMeasure hσ hβ hq 0
  simpa only [fracAbsMoment_def, id_eq, sub_zero, one_div] using h

/-- Excess kurtosis of $\mathrm{GG}(\beta)$ (`sec6_illustrations.tex`, line 37):
$$\gamma_4 = \frac{\Gamma(5/\beta)\,\Gamma(1/\beta)}{\Gamma(3/\beta)^2} - 3.$$ -/
theorem generalizedNormalMeasure_excessKurtosis {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    excessKurtosis (fracAbsMoment id 2 (TauCeti.Probability.generalizedNormalMeasure 0 σ β))
      (fracAbsMoment id 4 (TauCeti.Probability.generalizedNormalMeasure 0 σ β) -
        3 * fracAbsMoment id 2 (TauCeti.Probability.generalizedNormalMeasure 0 σ β) ^ 2) =
      Real.Gamma (5 / β) * Real.Gamma (1 / β) / (Real.Gamma (3 / β)) ^ 2 - 3 := by
  rw [excessKurtosis_def, generalizedNormalMeasure_fracAbsMoment hβ hσ (by norm_num),
    generalizedNormalMeasure_fracAbsMoment hβ hσ (by norm_num)]
  have h21 : ((2 : ℝ) + 1) / β = 3 / β := by ring
  have h41 : ((4 : ℝ) + 1) / β = 5 / β := by ring
  have hσ2 : σ ^ (2 : ℝ) = σ ^ 2 := Real.rpow_two σ
  have hσ4 : σ ^ (4 : ℝ) = σ ^ 4 := by norm_cast
  rw [h21, h41, hσ2, hσ4]
  have hΓ1 : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)).ne'
  have hΓ3 : Real.Gamma (3 / β) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos (by norm_num) hβ)).ne'
  field_simp [hσ.ne', hΓ1, hΓ3]

/-- At $\beta = 1$, $\mathrm{GG}(1)$ reduces to Laplace with excess kurtosis $\gamma_4 = 3$
(`sec6_illustrations.tex`, line 38). -/
theorem generalizedNormalMeasure_excessKurtosis_one {σ : ℝ} (hσ : 0 < σ) :
    excessKurtosis (fracAbsMoment id 2 (TauCeti.Probability.generalizedNormalMeasure 0 σ 1))
      (fracAbsMoment id 4 (TauCeti.Probability.generalizedNormalMeasure 0 σ 1) -
        3 * fracAbsMoment id 2 (TauCeti.Probability.generalizedNormalMeasure 0 σ 1) ^ 2) =
      3 := by
  rw [generalizedNormalMeasure_excessKurtosis zero_lt_one hσ]
  have hΓ3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hΓ5 : Real.Gamma (5 : ℝ) = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [div_one, Real.Gamma_one, hΓ3, hΓ5]
  norm_num

/-- At $\beta = 2$, $\mathrm{GG}(2)$ reduces to Gaussian with excess kurtosis $\gamma_4 = 0$
(`sec6_illustrations.tex`, line 38). -/
theorem generalizedNormalMeasure_excessKurtosis_two {σ : ℝ} (hσ : 0 < σ) :
    excessKurtosis (fracAbsMoment id 2 (TauCeti.Probability.generalizedNormalMeasure 0 σ 2))
      (fracAbsMoment id 4 (TauCeti.Probability.generalizedNormalMeasure 0 σ 2) -
        3 * fracAbsMoment id 2 (TauCeti.Probability.generalizedNormalMeasure 0 σ 2) ^ 2) =
      0 := by
  rw [generalizedNormalMeasure_excessKurtosis (by norm_num) hσ]
  have hΓ32 : Real.Gamma (3 / (2 : ℝ)) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
  have hΓ52 : Real.Gamma (5 / (2 : ℝ)) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0), hΓ32]
    ring
  rw [Real.Gamma_one_half_eq, hΓ32, hΓ52]
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq_pi]
  ring

/-! ### Student-$t_\nu$ (§6.1) -/

private lemma studentTPDFReal_abs_eq (ν x : ℝ) :
    TauCeti.Probability.studentTPDFReal ν |x| = TauCeti.Probability.studentTPDFReal ν x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, TauCeti.Probability.studentTPDFReal_neg]

private lemma integrableOn_rpow_mul_studentTPDFReal_Ioi {ν q : ℝ}
    (hν : 0 < ν) (hq1 : -1 < q) (hqν : q < ν) :
    IntegrableOn (fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal ν x * x ^ q) (Ioi 0) := by
  set C : ℝ := Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))
  let g : ℝ → ℝ := fun w ↦ C * ν ^ ((q + 1) / 2) / 2 *
    TauCeti.Probability.studentTBetaKernel ν q w
  have ha : 0 < (q + 1) / 2 := by linarith
  have hb : 0 < (ν - q) / 2 := by linarith
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hkern : IntegrableOn (TauCeti.Probability.studentTBetaKernel ν q) (Ioi 0) := by
      have h := TauCeti.integrableOn_rpow_mul_one_add_rpow ha hb
      have hleft : (q + 1) / 2 - 1 = (q - 1) / 2 := by ring
      have hsum : (q + 1) / 2 + (ν - q) / 2 = (ν + 1) / 2 := by ring
      rw [hleft, hsum] at h
      exact h
    exact hkern.const_mul _
  have himg : (fun z : ℝ ↦ z ^ 2 / ν) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    rw [TauCeti.image_sq_div_const_Ioi hν (y := 0) le_rfl]
    simp
  rw [← himg] at hg_int
  have hpre := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun z _ ↦ (TauCeti.hasDerivAt_sq_div_const ν z).hasDerivWithinAt)
    (TauCeti.injOn_sq_div_const_Ioi hν.ne') g).mp hg_int
  refine hpre.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
  simpa [g] using TauCeti.Probability.abs_deriv_smul_studentTPDFReal q hz

/-- Integrability of $|x|^q$ under `TauCeti.Probability.studentTMeasure ν` for $0 < \nu$ and
$-1 < q < \nu$. -/
theorem studentTMeasure_integrable_rpow_abs {ν q : ℝ}
    (hν : 0 < ν) (hq1 : -1 < q) (hqν : q < ν) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (TauCeti.Probability.studentTMeasure ν) := by
  rw [TauCeti.Probability.integrable_studentTMeasure_iff]
  have habs := TauCeti.MeasureTheory.integrable_comp_abs
    (integrableOn_rpow_mul_studentTPDFReal_Ioi hν hq1 hqν)
  refine habs.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, studentTPDFReal_abs_eq]

/-- Closed-form fractional absolute moments of Student-$t_\nu$ for $0 < \nu$ and $-1 < q < \nu$:
$$\nu_q = \frac{\nu^{q/2}\,\Gamma((q+1)/2)\,\Gamma((\nu-q)/2)}{\Gamma(1/2)\,\Gamma(\nu/2)}.$$ -/
theorem studentTMeasure_fracAbsMoment {ν q : ℝ} (hν : 0 < ν) (hq1 : -1 < q) (hqν : q < ν) :
    fracAbsMoment id q (TauCeti.Probability.studentTMeasure ν) =
      ν ^ (q / 2) * Real.Gamma ((q + 1) / 2) * Real.Gamma ((ν - q) / 2) /
        (Real.Gamma (1 / 2) * Real.Gamma (ν / 2)) := by
  set C : ℝ := Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))
  let g : ℝ → ℝ := fun w ↦ C * ν ^ ((q + 1) / 2) / 2 *
    TauCeti.Probability.studentTBetaKernel ν q w
  have ha : 0 < (q + 1) / 2 := by linarith
  have hb : 0 < (ν - q) / 2 := by linarith
  have hbeta_val : ∫ w in Ioi (0 : ℝ), TauCeti.Probability.studentTBetaKernel ν q w =
      ProbabilityTheory.beta ((q + 1) / 2) ((ν - q) / 2) := by
    have h := TauCeti.integral_rpow_mul_one_add_rpow ha hb
    have hleft : (q + 1) / 2 - 1 = (q - 1) / 2 := by ring
    have hsum : (q + 1) / 2 + (ν - q) / 2 = (ν + 1) / 2 := by ring
    rw [hleft, hsum] at h
    exact h
  have himg : (fun z : ℝ ↦ z ^ 2 / ν) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    rw [TauCeti.image_sq_div_const_Ioi hν (y := 0) le_rfl]
    simp
  have hIoi : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.studentTPDFReal ν x * x ^ q =
      C * ν ^ ((q + 1) / 2) / 2 * ProbabilityTheory.beta ((q + 1) / 2) ((ν - q) / 2) := by
    have htrans := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun z _ ↦ (TauCeti.hasDerivAt_sq_div_const ν z).hasDerivWithinAt)
      (TauCeti.injOn_sq_div_const_Ioi hν.ne') g
    rw [himg] at htrans
    have hcongr : ∫ z in Ioi (0 : ℝ), |2 * z / ν| • g (z ^ 2 / ν) =
        ∫ x in Ioi (0 : ℝ), TauCeti.Probability.studentTPDFReal ν x * x ^ q :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        simpa [g] using TauCeti.Probability.abs_deriv_smul_studentTPDFReal q hz
    rw [← hcongr, ← htrans]
    dsimp only [g]
    rw [integral_const_mul, hbeta_val]
  rw [fracAbsMoment_def, TauCeti.Probability.integral_studentTMeasure_eq]
  have heq : (fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal ν x • |id x| ^ q) =
      fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal ν |x| * |x| ^ q := by
    ext x
    simp only [id_eq, smul_eq_mul, studentTPDFReal_abs_eq]
  rw [heq, integral_comp_abs (f := fun t : ℝ ↦ TauCeti.Probability.studentTPDFReal ν t * t ^ q),
    hIoi, ProbabilityTheory.beta]
  have hsum : (q + 1) / 2 + (ν - q) / 2 = (ν + 1) / 2 := by ring
  have hsqrt : Real.sqrt (ν * Real.pi) = ν ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [Real.sqrt_mul hν.le, Real.sqrt_eq_rpow, Real.Gamma_one_half_eq]
  have hpow : ν ^ ((q + 1) / 2) = ν ^ (q / 2) * ν ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hν]
    congr 1
    ring
  have hΓν1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓν : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hν_half : ν ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
  dsimp only [C]
  rw [hsum, hsqrt, hpow]
  field_simp [hΓν1, hΓν, hΓhalf, hν_half]

/-- Standardized fractional absolute moments of $\sqrt{(\nu - 2)/\nu}\,T_\nu$ for $\nu > 2$ and
$-1 < q < \nu$ (`sec6_illustrations.tex`, lines 48–49). -/
theorem studentTMeasure_standardized_fracAbsMoment {ν q : ℝ}
    (hν : 2 < ν) (hq1 : -1 < q) (hqν : q < ν) :
    fracAbsMoment (fun x : ℝ ↦ Real.sqrt ((ν - 2) / ν) * x) q
        (TauCeti.Probability.studentTMeasure ν) =
      ((ν - 2) / ν) ^ (q / 2) * ν ^ (q / 2) *
        Real.Gamma ((q + 1) / 2) * Real.Gamma ((ν - q) / 2) /
          (Real.Gamma (1 / 2) * Real.Gamma (ν / 2)) := by
  have hν0 : 0 < ν := lt_trans zero_lt_two hν
  have hratio : 0 < (ν - 2) / ν := div_pos (sub_pos.mpr hν) hν0
  have hc : 0 < Real.sqrt ((ν - 2) / ν) := Real.sqrt_pos.mpr hratio
  have hpow_c : (Real.sqrt ((ν - 2) / ν)) ^ q = ((ν - 2) / ν) ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hratio.le]
    congr 1
    ring
  have heq : (fun x : ℝ ↦ |Real.sqrt ((ν - 2) / ν) * x| ^ q) =
      fun x : ℝ ↦ ((ν - 2) / ν) ^ (q / 2) * |x| ^ q := by
    ext x
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg x), hpow_c]
  rw [fracAbsMoment_def, heq, integral_const_mul, ← fracAbsMoment_def]
  change ((ν - 2) / ν) ^ (q / 2) *
      fracAbsMoment id q (TauCeti.Probability.studentTMeasure ν) = _
  rw [studentTMeasure_fracAbsMoment hν0 hq1 hqν]
  ring

/-- Unit-variance verification for the standardized Student-$t_\nu$ law ($\nu > 2$). -/
theorem studentTMeasure_standardized_variance {ν : ℝ} (hν : 2 < ν) :
    fracAbsMoment (fun x : ℝ ↦ Real.sqrt ((ν - 2) / ν) * x) 2
        (TauCeti.Probability.studentTMeasure ν) = 1 := by
  rw [studentTMeasure_standardized_fracAbsMoment hν (by norm_num) hν]
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have hν2 : ν / 2 = (ν - 2) / 2 + 1 := by ring
  rw [h22, Real.rpow_one, Real.rpow_one, h32,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), hν2,
    Real.Gamma_add_one (by linarith : (ν - 2) / 2 ≠ 0)]
  have hΓhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hΓsub : Real.Gamma ((ν - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [(by linarith : ν ≠ 0), (by linarith : ν - 2 ≠ 0), hΓhalf, hΓsub]

/-- Excess kurtosis of Student-$t_\nu$ for $\nu > 4$ (`sec6_illustrations.tex`, line 46):
$\gamma_4 = 6 / (\nu - 4)$. -/
theorem studentTMeasure_excessKurtosis {ν : ℝ} (hν : 4 < ν) :
    excessKurtosis (fracAbsMoment id 2 (TauCeti.Probability.studentTMeasure ν))
      (fracAbsMoment id 4 (TauCeti.Probability.studentTMeasure ν) -
        3 * fracAbsMoment id 2 (TauCeti.Probability.studentTMeasure ν) ^ 2) = 6 / (ν - 4) := by
  have hν0 : 0 < ν := by linarith
  have hν2 : 2 < ν := by linarith
  have hm₂ : fracAbsMoment id 2 (TauCeti.Probability.studentTMeasure ν) = ν / (ν - 2) := by
    rw [studentTMeasure_fracAbsMoment hν0 (by norm_num) hν2]
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    have hνhalf : ν / 2 = (ν - 2) / 2 + 1 := by ring
    rw [h22, Real.rpow_one, h32, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
      hνhalf, Real.Gamma_add_one (by linarith : (ν - 2) / 2 ≠ 0)]
    have hΓhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hΓsub : Real.Gamma ((ν - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [(by linarith : ν - 2 ≠ 0), hΓhalf, hΓsub]
  have hm₄ : fracAbsMoment id 4 (TauCeti.Probability.studentTMeasure ν) =
      3 * ν ^ 2 / ((ν - 2) * (ν - 4)) := by
    rw [studentTMeasure_fracAbsMoment hν0 (by norm_num) hν]
    have h42 : (4 : ℝ) / 2 = 2 := by norm_num
    have h52 : ((4 : ℝ) + 1) / 2 = 3 / 2 + 1 := by norm_num
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have hνhalf : ν / 2 = ((ν - 4) / 2 + 1) + 1 := by ring
    have hνpow : ν ^ (2 : ℝ) = ν ^ 2 := Real.rpow_two ν
    rw [h42, hνpow, h52, Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0), h32,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), hνhalf,
      Real.Gamma_add_one (by linarith : (ν - 4) / 2 + 1 ≠ 0),
      Real.Gamma_add_one (by linarith : (ν - 4) / 2 ≠ 0)]
    have hΓhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hΓsub : Real.Gamma ((ν - 4) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [(by linarith : ν - 2 ≠ 0), (by linarith : ν - 4 ≠ 0), hΓhalf, hΓsub]
    ring
  rw [excessKurtosis_def, hm₂, hm₄]
  field_simp [hν0.ne', (by linarith : ν - 2 ≠ 0), (by linarith : ν - 4 ≠ 0)]
  ring

/-- Excess kurtosis of Student-$t_6$ (`sec6_illustrations.tex`, line 46): $\gamma_4 = 3$. -/
theorem studentTMeasure_six_excessKurtosis :
    excessKurtosis (fracAbsMoment id 2 (TauCeti.Probability.studentTMeasure 6))
      (fracAbsMoment id 4 (TauCeti.Probability.studentTMeasure 6) -
        3 * fracAbsMoment id 2 (TauCeti.Probability.studentTMeasure 6) ^ 2) = 3 := by
  rw [studentTMeasure_excessKurtosis (by norm_num)]
  norm_num

/-- Compatibility of the Student-$t_\nu$ excess kurtosis with PaperLib's
`ProbabilityTheory.excessKurtosis` for $\nu > 4$: $\gamma_4 = 6 / (\nu - 4)$. -/
theorem studentTMeasure_probabilityTheory_excessKurtosis {ν : ℝ} (hν : 4 < ν) :
    ProbabilityTheory.excessKurtosis id (TauCeti.Probability.studentTMeasure ν) = 6 / (ν - 4) := by
  rw [ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.pearsonKurtosis_id_studentTMeasure hν]
  have hν4 : ν - 4 ≠ 0 := sub_ne_zero.mpr hν.ne'
  field_simp [hν4]
  ring

/-! ### Cauchy boundary (§6.1) -/

/-- Fractional absolute moments of the standard Cauchy distribution
`ProbabilityTheory.cauchyMeasure 0 1` exist for $-1 < q < 1$ (`sec6_illustrations.tex`,
line 56). -/
theorem cauchyMeasure_integrable_rpow_abs {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (ProbabilityTheory.cauchyMeasure 0 1) := by
  rw [← TauCeti.Probability.studentTMeasure_one]
  exact studentTMeasure_integrable_rpow_abs zero_lt_one hq1 hq2

/-- Fractional absolute moments of order $q \ge 1$ diverge under the standard Cauchy distribution
`ProbabilityTheory.cauchyMeasure 0 1` (`sec6_illustrations.tex`, line 56). -/
theorem cauchyMeasure_not_integrable_rpow_abs {q : ℝ} (hq : 1 ≤ q) :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ q) (ProbabilityTheory.cauchyMeasure 0 1) := by
  intro hint
  rw [← TauCeti.Probability.studentTMeasure_one, TauCeti.Probability.integrable_studentTMeasure_iff]
    at hint
  have hIoi : IntegrableOn (fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal 1 x * x ^ q)
      (Ioi 0) := by
    refine hint.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, abs_of_pos hx]
  set C : ℝ := Real.Gamma ((1 + 1 : ℝ) / 2) / (Real.sqrt (1 * Real.pi) * Real.Gamma (1 / 2))
  let g : ℝ → ℝ := fun w ↦ C * (1 : ℝ) ^ ((q + 1) / 2) / 2 *
    TauCeti.Probability.studentTBetaKernel 1 q w
  have himg : (fun z : ℝ ↦ z ^ 2 / 1) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    rw [TauCeti.image_sq_div_const_Ioi zero_lt_one (y := 0) le_rfl]
    simp
  have hg_int : IntegrableOn g (Ioi 0) := by
    rw [← himg]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun z _ ↦ (TauCeti.hasDerivAt_sq_div_const 1 z).hasDerivWithinAt)
      (TauCeti.injOn_sq_div_const_Ioi one_ne_zero) g).mpr ?_
    refine hIoi.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
    simp only [g, smul_eq_mul]
    exact (TauCeti.Probability.abs_deriv_smul_studentTPDFReal q hz).symm
  have hC : 0 < C := TauCeti.Probability.studentT_const_pos zero_lt_one
  have hkern : IntegrableOn (TauCeti.Probability.studentTBetaKernel 1 q) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hg_int.const_mul (C * (1 : ℝ) ^ ((q + 1) / 2) / 2)⁻¹)
      (fun w _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [one_rpow, mul_one]
    field_simp [hC.ne']
  have hiff := TauCeti.integrableOn_rpow_mul_one_add_rpow_iff
    (a := (q + 1) / 2) (b := (1 - q) / 2) (by linarith)
  have hleft : (q + 1) / 2 - 1 = (q - 1) / 2 := by ring
  have hsum : (q + 1) / 2 + (1 - q) / 2 = (1 + 1) / 2 := by ring
  have hkern' : IntegrableOn
      (fun x : ℝ ↦ x ^ ((q + 1) / 2 - 1) * (1 + x) ^ (-((q + 1) / 2 + (1 - q) / 2)))
      (Ioi 0) := by
    simpa only [hleft, hsum] using hkern
  have hb : 0 < (1 - q) / 2 := hiff.mp hkern'
  linarith

/-- Infinite second moment of the standard Cauchy distribution `ProbabilityTheory.cauchyMeasure 0 1`
(`sec6_illustrations.tex`, lines 55–60), derived from `studentTMeasure 1 = cauchyMeasure 0 1`. -/
theorem cauchyMeasure_not_integrable_sq :
    ¬ Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.cauchyMeasure 0 1) := by
  rw [← TauCeti.Probability.studentTMeasure_one]
  exact TauCeti.Probability.not_integrable_sq_studentTMeasure zero_lt_one (by norm_num)

end Papers.arxiv_2605_14610
