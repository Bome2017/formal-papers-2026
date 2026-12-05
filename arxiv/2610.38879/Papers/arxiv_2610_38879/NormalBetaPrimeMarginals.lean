module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2610_38879.ConstraintsAndPrior
public import TauCeti.Probability.Distributions.BetaPrime.Moments

import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Normal--Beta-Prime Marginals, Tail Asymptotics, and Global Origin Behavior

Formalizes the marginal integral representation (`eq:marginal`, `eq:beta-product`), the tail
asymptotic (`prop:tail`), and the global-scale origin analysis (`lem:global-origin`) of
Section 4.1 and Appendix C.1 of *Proximal R2 Priors for Structured Variance Allocation*
(`arXiv:2610.38879v1`):

- `normalBetaPrimeLaw`, `normalBetaPrimeDensity`, and `normalBetaPrimeLaw_eq_withDensity`;
- `betaAllocationLaw`, `betaAllocationDensity`, `betaAllocationLaw_eq_withDensity`, and the
  coordinate marginal identity `map_eval_proxR2BetaPrior_eq_betaAllocationLaw`;
- `tailConst`, exact `u`-substitution `rpow_mul_normalBetaPrimeDensity_eq_tail_integral`
  (`eq:gamma-tail-exact`), and `tendsto_rpow_mul_betaAllocationDensity_tail` (`prop:tail`);
- `originConst`, exact `u`-substitution `rpow_mul_normalBetaPrimeDensity_eq_origin_integral`
  (`eq:gamma-origin-exact`), negative moments of `normalBetaPrimeLaw`, and the uniform bound
  `exists_normalBetaPrimeDensity_le_rpow_near_zero` (`eq:gamma-origin-upper`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_38879

private lemma proxR2BetaPrior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ)
    (a b σSq : ℝ) (ρ : ι → ℝ) :
    proxR2BetaPrior μ S E lam a b σSq ρ =
      ((smoothedLogisticNormalPrior μ S E lam).prod
        (TauCeti.Probability.betaPrimeMeasure a b)).bind (proxR2BetaKernel σSq ρ) := (rfl)

private lemma proxR2BetaKernel_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (σSq : ℝ)
    (ρ : ι → ℝ) (p : EuclideanSpace ℝ ι × ℝ) :
    proxR2BetaKernel σSq ρ p =
      normalScaleMixtureMeasure σSq (fun j ↦ p.1 j * p.2 / ρ j) := (rfl)

private lemma sqrt_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt u * Real.exp (-u) ≤ 1 := by
  have hsq : Real.sqrt u ≤ u + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (hsq.trans hexp) (Real.exp_pos u).le

private lemma kernel_le_inv_sqrt_pi_mul_abs {s t : ℝ} (hs : s ≠ 0) (ht : 0 < t) :
    (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t)) ≤
      (Real.sqrt Real.pi * |s|)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : 0 < |s| := abs_pos.mpr hs
  have hu : 0 ≤ s ^ 2 / (2 * t) := by positivity
  have hid : (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t)) =
      (Real.sqrt Real.pi * |s|)⁻¹ *
        (Real.sqrt (s ^ 2 / (2 * t)) * Real.exp (-(s ^ 2 / (2 * t)))) := by
    rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq_eq_abs, neg_div]
    have hsqrt : Real.sqrt (2 * Real.pi * t) = Real.sqrt Real.pi * Real.sqrt (2 * t) := by
      rw [← Real.sqrt_mul hpi.le]
      congr 1
      ring
    rw [hsqrt]
    have h1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have h2 : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h1, h2, habs.ne']
  rw [hid]
  exact mul_le_of_le_one_right (by positivity) (sqrt_mul_exp_neg_le_one hu)

section MarginalsAndDensities

/-- Marginal distribution of `\gamma \sim \mathsf{Normal}(0, \omega^2)` with
`\omega^2 \sim \mathsf{BetaPrime}(a, b)` (`eq:marginal`, `eq:beta-product`). -/
def normalBetaPrimeLaw (a b : ℝ) : Measure ℝ :=
  (TauCeti.Probability.betaPrimeMeasure a b).bind (fun t ↦ gaussianReal 0 t.toNNReal)

/-- Definitional unfolding of `normalBetaPrimeLaw`. -/
theorem normalBetaPrimeLaw_def (a b : ℝ) :
    normalBetaPrimeLaw a b =
      (TauCeti.Probability.betaPrimeMeasure a b).bind (fun t ↦ gaussianReal 0 t.toNNReal) :=
  (rfl)

/-- For positive shape parameters, `normalBetaPrimeLaw a b` is a probability measure. -/
theorem isProbabilityMeasure_normalBetaPrimeLaw {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (normalBetaPrimeLaw a b) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [normalBetaPrimeLaw_def]
  exact isProbabilityMeasure_bind
    (measurable_gaussianReal.comp (measurable_const.prodMk measurable_real_toNNReal)).aemeasurable
    (ae_of_all _ fun t ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 t.toNNReal)))

/-- Marginal density `p_\gamma(s)` of the Normal--Beta-Prime scale mixture (`eq:marginal`). -/
def normalBetaPrimeDensity (a b s : ℝ) : ℝ :=
  ∫ t, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))
    ∂(TauCeti.Probability.betaPrimeMeasure a b)

/-- Definitional unfolding of `normalBetaPrimeDensity`. -/
theorem normalBetaPrimeDensity_def (a b s : ℝ) :
    normalBetaPrimeDensity a b s =
      ∫ t, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))
        ∂(TauCeti.Probability.betaPrimeMeasure a b) := (rfl)

/-- `normalBetaPrimeDensity` is everywhere nonnegative. -/
theorem normalBetaPrimeDensity_nonneg (a b s : ℝ) : 0 ≤ normalBetaPrimeDensity a b s := by
  rw [normalBetaPrimeDensity_def]
  exact integral_nonneg fun t ↦ by positivity

/-- `normalBetaPrimeDensity` is an even function of `s`. -/
theorem normalBetaPrimeDensity_neg (a b s : ℝ) :
    normalBetaPrimeDensity a b (-s) = normalBetaPrimeDensity a b s := by
  simp only [normalBetaPrimeDensity_def, neg_sq]

/-- `normalBetaPrimeDensity a b` is measurable for positive shape parameters. -/
@[fun_prop]
theorem measurable_normalBetaPrimeDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Measurable (normalBetaPrimeDensity a b) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hfn : normalBetaPrimeDensity a b = fun s ↦
      ∫ t, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))
        ∂(TauCeti.Probability.betaPrimeMeasure a b) :=
    funext (normalBetaPrimeDensity_def a b)
  rw [hfn]
  have hpair : Measurable (fun p : ℝ × ℝ ↦
      (Real.sqrt (2 * Real.pi * p.2))⁻¹ * Real.exp (-p.1 ^ 2 / (2 * p.2))) := by fun_prop
  exact hpair.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_kernel_betaPrime {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ≠ 0) :
    Integrable (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t)))
      (TauCeti.Probability.betaPrimeMeasure a b) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  refine Integrable.mono' (integrable_const (Real.sqrt Real.pi * |s|)⁻¹) (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact kernel_le_inv_sqrt_pi_mul_abs hs ht

/-- Uniform inverse-`|s|` bound on `normalBetaPrimeDensity a b s` for `s ≠ 0`. -/
theorem normalBetaPrimeDensity_le_inv_sqrt_pi_mul_abs {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : s ≠ 0) :
    normalBetaPrimeDensity a b s ≤ (Real.sqrt Real.pi * |s|)⁻¹ := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [normalBetaPrimeDensity_def]
  calc
    ∫ t, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))
        ∂(TauCeti.Probability.betaPrimeMeasure a b)
      ≤ ∫ _ : ℝ, (Real.sqrt Real.pi * |s|)⁻¹
          ∂(TauCeti.Probability.betaPrimeMeasure a b) := by
        refine integral_mono_ae (integrable_kernel_betaPrime ha hb hs) (integrable_const _) ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b] with t ht
        exact kernel_le_inv_sqrt_pi_mul_abs hs ht
    _ = (Real.sqrt Real.pi * |s|)⁻¹ := by simp

/-- Lebesgue-density presentation of `normalBetaPrimeLaw a b` (`eq:marginal`). -/
theorem normalBetaPrimeLaw_eq_withDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    normalBetaPrimeLaw a b =
      volume.withDensity (fun s ↦ ENNReal.ofReal (normalBetaPrimeDensity a b s)) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  let f : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t)))
  have hf_meas : Measurable f.uncurry := by
    unfold Function.uncurry
    dsimp only [f]
    fun_prop
  have hKf : (fun t : ℝ ↦ gaussianReal 0 t.toNNReal) =ᵐ[TauCeti.Probability.betaPrimeMeasure a b]
      fun t ↦ volume.withDensity (f t) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b] with t (ht : 0 < t)
    have ht_ne : t.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using ht
    rw [gaussianReal_of_var_ne_zero 0 ht_ne]
    congr 1
    ext s
    rw [gaussianPDF_def, gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal t ht.le, sub_zero]
  rw [normalBetaPrimeLaw_def,
    Measure.bind_eq_withDensity_of_ae_eq (TauCeti.Probability.betaPrimeMeasure a b) volume
      hf_meas hKf]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kernel_betaPrime ha hb hs)
    (ae_of_all _ fun t ↦ by positivity)]
  rfl

/-- Marginal distribution of `\beta_i = \sqrt{\phi_i} \gamma` for an allocation law `μPhi` and
global scale `\omega^2 \sim \mathsf{BetaPrime}(a, b)` (`eq:beta-product`). -/
def betaAllocationLaw (μPhi : Measure ℝ) (a b : ℝ) : Measure ℝ :=
  (μPhi.prod (TauCeti.Probability.betaPrimeMeasure a b)).bind
    (fun p ↦ gaussianReal 0 (p.1 * p.2).toNNReal)

/-- Definitional unfolding of `betaAllocationLaw`. -/
theorem betaAllocationLaw_def (μPhi : Measure ℝ) (a b : ℝ) :
    betaAllocationLaw μPhi a b =
      (μPhi.prod (TauCeti.Probability.betaPrimeMeasure a b)).bind
        (fun p ↦ gaussianReal 0 (p.1 * p.2).toNNReal) := (rfl)

/-- For a probability measure `μPhi` and positive shapes, `betaAllocationLaw μPhi a b` is a
probability measure. -/
theorem isProbabilityMeasure_betaAllocationLaw (μPhi : Measure ℝ) [IsProbabilityMeasure μPhi]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaAllocationLaw μPhi a b) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [betaAllocationLaw_def]
  exact isProbabilityMeasure_bind
    (measurable_gaussianReal.comp
      (measurable_const.prodMk ((measurable_fst.mul measurable_snd).real_toNNReal))).aemeasurable
    (ae_of_all _ fun p ↦
      inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (p.1 * p.2).toNNReal)))

/-- Conditional marginal density `p_{\beta_i}(s) = \int \phi^{-1/2} p_\gamma(s/\sqrt{\phi}) d\mu`
(`eq:marginal`, `eq:beta-product`). -/
def betaAllocationDensity (μPhi : Measure ℝ) (a b s : ℝ) : ℝ :=
  ∫ φ, φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ) ∂μPhi

/-- Definitional unfolding of `betaAllocationDensity`. -/
theorem betaAllocationDensity_def (μPhi : Measure ℝ) (a b s : ℝ) :
    betaAllocationDensity μPhi a b s =
      ∫ φ, φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ) ∂μPhi := (rfl)

/-- `betaAllocationDensity` is nonnegative whenever `μPhi` is supported on `(0, 1]`. -/
theorem betaAllocationDensity_nonneg {μPhi : Measure ℝ}
    (hsupp : ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1) (a b s : ℝ) :
    0 ≤ betaAllocationDensity μPhi a b s := by
  rw [betaAllocationDensity_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hsupp] with φ hφ
  exact mul_nonneg (Real.rpow_nonneg hφ.1.le _) (normalBetaPrimeDensity_nonneg a b _)

/-- `betaAllocationDensity` is an even function of `s`. -/
theorem betaAllocationDensity_neg (μPhi : Measure ℝ) (a b s : ℝ) :
    betaAllocationDensity μPhi a b (-s) = betaAllocationDensity μPhi a b s := by
  simp only [betaAllocationDensity_def, neg_div, normalBetaPrimeDensity_neg]

/-- `betaAllocationDensity μPhi a b` is measurable for s-finite `μPhi` and positive shapes. -/
@[fun_prop]
theorem measurable_betaAllocationDensity (μPhi : Measure ℝ) [SFinite μPhi]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Measurable (betaAllocationDensity μPhi a b) := by
  have hfn : betaAllocationDensity μPhi a b = fun s ↦
      ∫ φ, φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ) ∂μPhi :=
    funext (betaAllocationDensity_def μPhi a b)
  rw [hfn]
  have hm : Measurable (normalBetaPrimeDensity a b) := measurable_normalBetaPrimeDensity ha hb
  have hpair : Measurable (fun p : ℝ × ℝ ↦
      p.2 ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (p.1 / Real.sqrt p.2)) := by fun_prop
  exact hpair.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_betaAlloc_integrand {μPhi : Measure ℝ} [IsFiniteMeasure μPhi]
    (hsupp : ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ≠ 0) :
    Integrable (fun φ : ℝ ↦ φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ))
      μPhi := by
  have hm : Measurable (normalBetaPrimeDensity a b) := measurable_normalBetaPrimeDensity ha hb
  refine Integrable.mono' (integrable_const (Real.sqrt Real.pi * |s|)⁻¹) (by fun_prop) ?_
  filter_upwards [hsupp] with φ hφ
  have hφ0 : 0 < φ := hφ.1
  have hsq : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ0
  have hne : s / Real.sqrt φ ≠ 0 := div_ne_zero hs hsq.ne'
  have hnn : 0 ≤ φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ) :=
    mul_nonneg (Real.rpow_nonneg hφ0.le _) (normalBetaPrimeDensity_nonneg a b _)
  rw [Real.norm_of_nonneg hnn]
  have hbd := normalBetaPrimeDensity_le_inv_sqrt_pi_mul_abs ha hb hne
  have hpow : φ ^ (-(1 / 2 : ℝ)) = (Real.sqrt φ)⁻¹ := by
    rw [Real.rpow_neg hφ0.le, Real.sqrt_eq_rpow]
  calc
    φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ)
      ≤ (Real.sqrt φ)⁻¹ * (Real.sqrt Real.pi * |s / Real.sqrt φ|)⁻¹ := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hφ0.le _)
    _ = (Real.sqrt Real.pi * |s|)⁻¹ := by
        rw [abs_div, abs_of_pos hsq]
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hsq.ne', hpi, abs_ne_zero.mpr hs]

private lemma gaussian_kernel_factor {φ t s : ℝ} (hφ : 0 < φ) :
    (Real.sqrt (2 * Real.pi * (φ * t)))⁻¹ * Real.exp (-s ^ 2 / (2 * (φ * t))) =
      φ ^ (-(1 / 2 : ℝ)) *
        ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(s / Real.sqrt φ) ^ 2 / (2 * t))) := by
  have hsq : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ
  have hpow : φ ^ (-(1 / 2 : ℝ)) = (Real.sqrt φ)⁻¹ := by
    rw [Real.rpow_neg hφ.le, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (2 * Real.pi * (φ * t)) = Real.sqrt φ * Real.sqrt (2 * Real.pi * t) := by
    by_cases ht : 0 ≤ t
    · rw [← Real.sqrt_mul hφ.le]
      congr 1
      ring
    · have ht' : t < 0 := not_le.mp ht
      have h1 : 2 * Real.pi * (φ * t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hφ.le ht'.le)
      have h2 : 2 * Real.pi * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht'.le
      rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, mul_zero]
  have hexp : -s ^ 2 / (2 * (φ * t)) = -(s / Real.sqrt φ) ^ 2 / (2 * t) := by
    rw [div_pow, Real.sq_sqrt hφ.le]
    field_simp [hφ.ne']
  rw [hpow, hsqrt, hexp, mul_inv]
  ring

/-- Lebesgue-density presentation of `betaAllocationLaw μPhi a b`
(`eq:marginal`, `eq:beta-product`). -/
theorem betaAllocationLaw_eq_withDensity {μPhi : Measure ℝ} [IsProbabilityMeasure μPhi]
    (hsupp : ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaAllocationLaw μPhi a b =
      volume.withDensity (fun s ↦ ENNReal.ofReal (betaAllocationDensity μPhi a b s)) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  let μProd := μPhi.prod (TauCeti.Probability.betaPrimeMeasure a b)
  let f : ℝ × ℝ → ℝ → ℝ≥0∞ := fun p s ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (p.1 * p.2)))⁻¹ *
      Real.exp (-s ^ 2 / (2 * (p.1 * p.2))))
  have hf_meas : Measurable f.uncurry := by
    unfold Function.uncurry
    dsimp only [f]
    fun_prop
  have hprod_pos : ∀ᵐ p ∂μProd, 0 < p.1 ∧ 0 < p.2 := by
    have h1 : ∀ᵐ p ∂μProd, p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μPhi)
        (ν := TauCeti.Probability.betaPrimeMeasure a b)).ae hsupp
    have h2 : ∀ᵐ p ∂μProd, p.2 ∈ Set.Ioi (0 : ℝ) :=
      (Measure.quasiMeasurePreserving_snd (μ := μPhi)
        (ν := TauCeti.Probability.betaPrimeMeasure a b)).ae
        (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1.1, hp2⟩
  have hKf : (fun p : ℝ × ℝ ↦ gaussianReal 0 (p.1 * p.2).toNNReal) =ᵐ[μProd]
      fun p ↦ volume.withDensity (f p) := by
    filter_upwards [hprod_pos] with p hp
    have hmul : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
    have hv_ne : (p.1 * p.2).toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hmul
    rw [gaussianReal_of_var_ne_zero 0 hv_ne]
    congr 1
    ext s
    rw [gaussianPDF_def, gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ hmul.le, sub_zero]
  rw [betaAllocationLaw_def, Measure.bind_eq_withDensity_of_ae_eq μProd volume hf_meas hKf]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with s hs
  have hswap : ∫⁻ p, f p s ∂μProd =
      ∫⁻ φ, ∫⁻ t, f (φ, t) s ∂TauCeti.Probability.betaPrimeMeasure a b ∂μPhi := by
    have hf_s : Measurable (fun p : ℝ × ℝ ↦ f p s) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    exact MeasureTheory.lintegral_prod (fun p ↦ f p s) hf_s.aemeasurable
  rw [hswap]
  have hinner : (fun φ : ℝ ↦ ∫⁻ t, f (φ, t) s ∂TauCeti.Probability.betaPrimeMeasure a b) =ᵐ[μPhi]
      fun φ ↦ ENNReal.ofReal
        (φ ^ (-(1 / 2 : ℝ)) * normalBetaPrimeDensity a b (s / Real.sqrt φ)) := by
    filter_upwards [hsupp] with φ hφ
    have hφ0 : 0 < φ := hφ.1
    have hsq0 : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ0
    have hcongr : (fun t ↦ f (φ, t) s) = fun t ↦
        ENNReal.ofReal (φ ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi * t))⁻¹ *
            Real.exp (-(s / Real.sqrt φ) ^ 2 / (2 * t))) := by
      ext t
      dsimp only [f]
      rw [gaussian_kernel_factor hφ0, ENNReal.ofReal_mul (Real.rpow_nonneg hφ0.le _)]
    rw [hcongr, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_kernel_betaPrime ha hb (div_ne_zero hs hsq0.ne'))
        (ae_of_all _ fun t ↦ by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hφ0.le _)]
    rfl
  rw [lintegral_congr_ae hinner,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_betaAlloc_integrand hsupp ha hb hs) ?_]
  · rfl
  · filter_upwards [hsupp] with φ hφ
    exact mul_nonneg (Real.rpow_nonneg hφ.1.le _) (normalBetaPrimeDensity_nonneg a b _)

/-- Coordinate marginals of `smoothedLogisticNormalPrior` are almost surely supported on `(0, 1]`.
-/
theorem ae_mem_Ioc_map_eval_smoothedLogisticNormalPrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ)
    (j : ι) :
    ∀ᵐ φ ∂((smoothedLogisticNormalPrior μ S E lam).map (fun x : EuclideanSpace ℝ ι ↦ x j)),
      φ ∈ Set.Ioc (0 : ℝ) 1 := by
  let hne : Nonempty ι := ⟨j⟩
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  refine (ae_map_iff hmeas.aemeasurable
    (by measurability : MeasurableSet (Set.Ioc (0 : ℝ) 1))).mpr ?_
  filter_upwards [ae_mem_simplex_smoothedLogisticNormalPrior μ S E lam] with x hx
  refine ⟨hx.1 j, ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun k _ ↦ (hx.1 k).le) (Finset.mem_univ j)

/-- Marginal law of coordinate `j` under `proxR2BetaPrior` with `\sigma^2 = 1` and `\rho_j = 1`
equals `betaAllocationLaw` applied to the `j`-th marginal of `smoothedLogisticNormalPrior`
(`eq:marginal`, `eq:proposed-prior`). -/
theorem map_eval_proxR2BetaPrior_eq_betaAllocationLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) {lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) {ρ : ι → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {j : ι}
    (hρj : ρ j = 1) :
    (proxR2BetaPrior μ S E lam a b 1 ρ).map (fun β : EuclideanSpace ℝ ι ↦ β j) =
      betaAllocationLaw ((smoothedLogisticNormalPrior μ S E lam).map (fun φ ↦ φ j)) a b := by
  let hne : Nonempty ι := ⟨j⟩
  let P := smoothedLogisticNormalPrior μ S E lam
  let Q := TauCeti.Probability.betaPrimeMeasure a b
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_smoothedLogisticNormalPrior μ S E hlam
  let hQ : IsProbabilityMeasure Q := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have heval : Measurable (fun v : EuclideanSpace ℝ ι ↦ v j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hker : Measurable (fun p : ℝ × ℝ ↦ gaussianReal 0 (p.1 * p.2).toNNReal) :=
    measurable_gaussianReal.comp
      (measurable_const.prodMk ((measurable_fst.mul measurable_snd).real_toNNReal))
  rw [proxR2BetaPrior_eq, Measure.map_bind (measurable_proxR2BetaKernel 1 ρ).aemeasurable
    heval.aemeasurable]
  rw [betaAllocationLaw_def, show (P.map (fun φ ↦ φ j)).prod Q =
      (P.map (fun φ ↦ φ j)).prod (Q.map id) by simp,
    Measure.map_prod_map P Q heval measurable_id,
    Measure.bind_map (heval.prodMap measurable_id).aemeasurable hker.aemeasurable]
  refine Measure.bind_congr_right ?_
  have hp1 : ∀ᵐ p ∂(P.prod Q), ∀ k, 0 < p.1 k := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae
      (ae_mem_simplex_smoothedLogisticNormalPrior μ S E lam)
    filter_upwards [h1] with p hp
    exact hp.1
  have hp2 : ∀ᵐ p ∂(P.prod Q), 0 < p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae
      (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b)
  filter_upwards [hp1, hp2] with p h1 h2
  have hcov : (normalScaleMixtureCov 1 (fun k ↦ p.1 k * p.2 / ρ k)).PosSemidef :=
    normalScaleMixtureCov_posSemidef zero_le_one
      (fun k ↦ div_nonneg (mul_nonneg (h1 k).le h2.le) (hρ k))
  have hm := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hcov (i := j)).map_eq
  rw [proxR2BetaKernel_eq, normalScaleMixtureMeasure_def, hm]
  dsimp only [Prod.map, id_eq]
  simp only [PiLp.zero_apply, normalScaleMixtureCov_def, Matrix.diagonal_apply_eq,
    one_mul, hρj, div_one]

end MarginalsAndDensities

section TailBehavior

/-- Tail constant `C_{a,b} = 2^b \Gamma(b + 1/2) / (\sqrt{\pi} B(a, b))` (`prop:tail`). -/
def tailConst (a b : ℝ) : ℝ :=
  (2 ^ b * Real.Gamma (b + 1 / 2)) / (Real.sqrt Real.pi * beta a b)

/-- Definitional unfolding of `tailConst`. -/
theorem tailConst_def (a b : ℝ) :
    tailConst a b = (2 ^ b * Real.Gamma (b + 1 / 2)) / (Real.sqrt Real.pi * beta a b) := (rfl)

/-- `tailConst a b` is strictly positive for positive `a, b`. -/
theorem tailConst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < tailConst a b := by
  rw [tailConst_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (beta_pos ha hb))

private lemma rpow_mul_normalBetaPrimeDensity_sub_formula {a b s : ℝ} (hs : s ≠ 0) :
    normalBetaPrimeDensity a b s =
      (s ^ 2 / 2) * ∫ u in Set.Ioi (0 : ℝ), u ^ (-2 : ℝ) *
        (TauCeti.Probability.betaPrimePDFReal a b (s ^ 2 / 2 * u⁻¹) *
          ((Real.sqrt (2 * Real.pi * (s ^ 2 / 2 * u⁻¹)))⁻¹ *
            Real.exp (-s ^ 2 / (2 * (s ^ 2 / 2 * u⁻¹))))) := by
  have hpdf : TauCeti.Probability.betaPrimePDF a b =
      fun t ↦ ENNReal.ofReal (TauCeti.Probability.betaPrimePDFReal a b t) :=
    funext (TauCeti.Probability.betaPrimePDF_eq_ofReal a b)
  rw [normalBetaPrimeDensity_def, TauCeti.Probability.betaPrimeMeasure_eq_withDensity, hpdf,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_betaPrimePDFReal a b).aemeasurable
      (ae_of_all _ (TauCeti.Probability.betaPrimePDFReal_nonneg a b))]
  have hIoi : ∫ t : ℝ,
      TauCeti.Probability.betaPrimePDFReal a b t •
        ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))) =
      ∫ t in Set.Ioi (0 : ℝ),
        TauCeti.Probability.betaPrimePDFReal a b t *
          ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    ext t
    by_cases ht : 0 < t
    · simp [ht, smul_eq_mul]
    · simp [ht, TauCeti.Probability.betaPrimePDFReal_of_nonpos (not_lt.mp ht), smul_eq_mul]
  rw [hIoi]
  let c : ℝ := s ^ 2 / 2
  have hc : 0 < c := by positivity
  let g : ℝ → ℝ := fun t ↦ TauCeti.Probability.betaPrimePDFReal a b t *
    ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t)))
  change ∫ t in Set.Ioi 0, g t = _
  rw [show (0 : ℝ) = c * 0 by ring, ← integral_comp_mul_left_Ioi' g 0 hc, mul_zero]
  rw [← integral_comp_rpow_Ioi (fun v ↦ g (c * v)) (p := -1) (by norm_num)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  dsimp only [g, c]
  simp only [abs_neg, abs_one, one_mul, Real.rpow_neg_one, smul_eq_mul]
  rw [show (-1 - 1 : ℝ) = -2 by norm_num]

private lemma integrableOn_tail_gamma_factor {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 1 / 2) *
      (1 + 2 * u / s ^ 2) ^ (-(a + b))) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((b + 1 / 2) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hbase : 1 ≤ 1 + 2 * u / s ^ 2 := le_add_of_nonneg_right (by positivity)
  have hfac : (1 + 2 * u / s ^ 2) ^ (-(a + b)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  have hnn : 0 ≤ Real.exp (-u) * u ^ (b - 1 / 2) * (1 + 2 * u / s ^ 2) ^ (-(a + b)) := by
    positivity
  rw [Real.norm_of_nonneg hnn, show b + 1 / 2 - 1 = b - 1 / 2 by ring]
  exact mul_le_of_le_one_right (by positivity) hfac

/-- Exact `u`-substitution identity for the tail of `normalBetaPrimeDensity`
(`eq:gamma-tail-exact`). -/
theorem rpow_mul_normalBetaPrimeDensity_eq_tail_integral {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : s ≠ 0) :
    |s| ^ (2 * b + 1) * normalBetaPrimeDensity a b s =
      (2 ^ b / (Real.sqrt Real.pi * beta a b)) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1 / 2) *
          (1 + 2 * u / s ^ 2) ^ (-(a + b)) := by
  rw [rpow_mul_normalBetaPrimeDensity_sub_formula hs, ← integral_const_mul (s ^ 2 / 2),
    ← integral_const_mul (|s| ^ (2 * b + 1)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have ht : 0 < s ^ 2 / 2 * u⁻¹ := by positivity
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb ht]
  have habs : 0 < |s| := abs_pos.mpr hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : -s ^ 2 / (2 * (s ^ 2 / 2 * u⁻¹)) = -u := by
    field_simp [hs, hu.ne']
  have hsqrt : Real.sqrt (2 * Real.pi * (s ^ 2 / 2 * u⁻¹)) =
      Real.sqrt Real.pi * |s| * u ^ (-(1 / 2 : ℝ)) := by
    have heq : 2 * Real.pi * (s ^ 2 / 2 * u⁻¹) = Real.pi * s ^ 2 * u⁻¹ := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul hpi.le, Real.sqrt_sq_eq_abs,
      Real.sqrt_inv, Real.sqrt_eq_rpow u, ← Real.rpow_neg hu.le]
  have h1t : 1 + s ^ 2 / 2 * u⁻¹ = (s ^ 2 / 2 * u⁻¹) * (1 + 2 * u / s ^ 2) := by
    field_simp [hs, hu.ne']
    ring
  have hpow_1t : (1 + s ^ 2 / 2 * u⁻¹) ^ (-a - b) =
      (s ^ 2 / 2 * u⁻¹) ^ (-(a + b)) * (1 + 2 * u / s ^ 2) ^ (-(a + b)) := by
    rw [h1t, Real.mul_rpow ht.le (by positivity), show -a - b = -(a + b) by ring]
  have hpow_t : (s ^ 2 / 2 * u⁻¹) ^ (a - 1) * (s ^ 2 / 2 * u⁻¹) ^ (-(a + b)) =
      (s ^ 2 / 2 * u⁻¹) ^ (-(b + 1)) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hpow_s2u : (s ^ 2 / 2 * u⁻¹) ^ (-(b + 1)) =
      |s| ^ (-2 * b - 2) * 2 ^ (b + 1) * u ^ (b + 1) := by
    rw [← sq_abs s, Real.mul_rpow (by positivity) (inv_nonneg.mpr hu.le),
      Real.div_rpow (by positivity) two_pos.le, Real.inv_rpow hu.le,
      ← Real.rpow_natCast |s| 2, ← Real.rpow_mul habs.le, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, ← Real.rpow_neg hu.le]
    push_cast
    rw [show (2 : ℝ) * -(b + 1) = -2 * b - 2 by ring, neg_neg]
  have h2 : (2 : ℝ) ^ (b + 1) = 2 ^ b * 2 := Real.rpow_add_one two_ne_zero b
  have hu_pow : u ^ (-2 : ℝ) * u ^ (b + 1) * (u ^ (-(1 / 2 : ℝ)))⁻¹ = u ^ (b - 1 / 2) := by
    rw [← Real.rpow_neg hu.le, neg_neg, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1
    ring
  have hs_pow : |s| ^ (2 * b + 1) * s ^ 2 * |s| ^ (-2 * b - 2) * |s|⁻¹ = 1 := by
    rw [← sq_abs s, ← Real.rpow_natCast |s| 2, ← Real.rpow_neg_one |s|,
      ← Real.rpow_add habs, ← Real.rpow_add habs, ← Real.rpow_add habs]
    push_cast
    rw [show 2 * b + 1 + 2 + (-2 * b - 2) + -1 = 0 by ring, Real.rpow_zero]
  rw [hexp, hsqrt, hpow_1t]
  calc
    |s| ^ (2 * b + 1) * ((s ^ 2 / 2) * (u ^ (-2 : ℝ) *
        (((s ^ 2 / 2 * u⁻¹) ^ (a - 1) * ((s ^ 2 / 2 * u⁻¹) ^ (-(a + b)) *
          (1 + 2 * u / s ^ 2) ^ (-(a + b))) / beta a b) *
          ((Real.sqrt Real.pi * |s| * u ^ (-(1 / 2 : ℝ)))⁻¹ * Real.exp (-u)))))
      = |s| ^ (2 * b + 1) * ((s ^ 2 / 2) * (u ^ (-2 : ℝ) *
          (((s ^ 2 / 2 * u⁻¹) ^ (-(b + 1)) * (1 + 2 * u / s ^ 2) ^ (-(a + b)) / beta a b) *
            ((Real.sqrt Real.pi * |s| * u ^ (-(1 / 2 : ℝ)))⁻¹ * Real.exp (-u))))) := by
        rw [← mul_assoc ((s ^ 2 / 2 * u⁻¹) ^ (a - 1)), hpow_t]
    _ = (2 ^ b / (Real.sqrt Real.pi * beta a b)) *
          (Real.exp (-u) * (u ^ (-2 : ℝ) * u ^ (b + 1) * (u ^ (-(1 / 2 : ℝ)))⁻¹) *
            (1 + 2 * u / s ^ 2) ^ (-(a + b))) *
          (|s| ^ (2 * b + 1) * s ^ 2 * |s| ^ (-2 * b - 2) * |s|⁻¹) := by
        rw [hpow_s2u, h2, mul_inv, mul_inv]
        ring
    _ = (2 ^ b / (Real.sqrt Real.pi * beta a b)) *
          (Real.exp (-u) * u ^ (b - 1 / 2) * (1 + 2 * u / s ^ 2) ^ (-(a + b))) := by
        rw [hu_pow, hs_pow, mul_one]

/-- Uniform global upper bound `0 ≤ |s|^(2b + 1) p_\gamma(s) ≤ C_{a,b}`. -/
theorem rpow_mul_normalBetaPrimeDensity_le_tailConst {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : ℝ) :
    0 ≤ |s| ^ (2 * b + 1) * normalBetaPrimeDensity a b s ∧
      |s| ^ (2 * b + 1) * normalBetaPrimeDensity a b s ≤ tailConst a b := by
  have hnn : 0 ≤ |s| ^ (2 * b + 1) * normalBetaPrimeDensity a b s :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg s) _) (normalBetaPrimeDensity_nonneg a b s)
  refine ⟨hnn, ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · rw [abs_zero, Real.zero_rpow (by linarith), zero_mul]
    exact (tailConst_pos ha hb).le
  rw [rpow_mul_normalBetaPrimeDensity_eq_tail_integral ha hb hs, tailConst_def]
  have hGamma : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1 / 2) =
      Real.Gamma (b + 1 / 2) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    congr 1
    ext u
    ring_nf
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 1 / 2)) (Set.Ioi 0) := by
    rw [show (fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 1 / 2)) =
        fun u ↦ Real.exp (-u) * u ^ ((b + 1 / 2) - 1) by ext u; ring_nf]
    exact Real.GammaIntegral_convergent (by linarith : 0 < b + 1 / 2)
  have hle : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1 / 2) *
        (1 + 2 * u / s ^ 2) ^ (-(a + b)) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1 / 2) := by
    refine setIntegral_mono_on (integrableOn_tail_gamma_factor ha hb) hdom measurableSet_Ioi
      fun u (hu : 0 < u) ↦ ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith))
  rw [hGamma] at hle
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (beta_pos ha hb)).le

/-- Tail limit `|s|^(2b + 1) p_\gamma(s) → C_{a,b}` as `|s| → ∞` (`prop:tail`). -/
theorem tendsto_rpow_mul_normalBetaPrimeDensity_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s ↦ |s| ^ (2 * b + 1) * normalBetaPrimeDensity a b s)
      (comap abs atTop) (nhds (tailConst a b)) := by
  let l := comap (abs : ℝ → ℝ) atTop
  have hl_ne : ∀ᶠ s in l, s ≠ 0 := by
    refine eventually_comap.mpr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy s hs
    exact abs_pos.mp (hs.symm ▸ hy)
  have hlim_int : Tendsto (fun s : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-u) * u ^ (b - 1 / 2) * (1 + 2 * u / s ^ 2) ^ (-(a + b))) l
      (nhds (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1 / 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 1 / 2)) ?_ ?_ ?_ ?_
    · refine hl_ne.mono fun s _ ↦ ?_
      exact (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 1 / 2) *
        (1 + 2 * u / s ^ 2) ^ (-(a + b))).aestronglyMeasurable
    · refine hl_ne.mono fun s _ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hnn : 0 ≤ Real.exp (-u) * u ^ (b - 1 / 2) * (1 + 2 * u / s ^ 2) ^ (-(a + b)) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (by positivity)) (by linarith))
    · rw [show (fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 1 / 2)) =
          fun u ↦ Real.exp (-u) * u ^ ((b + 1 / 2) - 1) by ext u; ring_nf]
      exact Real.GammaIntegral_convergent (by linarith : 0 < b + 1 / 2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hs2 : Tendsto (fun s : ℝ ↦ s ^ 2) l atTop := by
        have hsq : (fun s : ℝ ↦ s ^ 2) = fun s ↦ |s| ^ 2 := by ext s; rw [sq_abs]
        rw [hsq]
        exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_comap)
      have hdiv : Tendsto (fun s : ℝ ↦ 1 + 2 * u / s ^ 2) l (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := 2 * u)).div_atTop hs2)
      have hrpow : Tendsto (fun s : ℝ ↦ (1 + 2 * u / s ^ 2) ^ (-(a + b))) l (nhds 1) := by
        simpa using hdiv.rpow_const (Or.inl one_ne_zero)
      simpa using (tendsto_const_nhds (x := Real.exp (-u) * u ^ (b - 1 / 2))).mul hrpow
  have hGamma : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1 / 2) =
      Real.Gamma (b + 1 / 2) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    congr 1
    ext u
    ring_nf
  have hmul := (tendsto_const_nhds (x := 2 ^ b / (Real.sqrt Real.pi * beta a b))).mul hlim_int
  rw [hGamma, div_mul_eq_mul_div, ← tailConst_def] at hmul
  refine hmul.congr' ?_
  filter_upwards [hl_ne] with s hs
  exact (rpow_mul_normalBetaPrimeDensity_eq_tail_integral ha hb hs).symm

/-- Tail asymptotic for the marginal prior density `p_{\beta_i}(s)` (`prop:tail`):
for any probability allocation law `μPhi` supported on `(0, 1]`,
`|s|^(2b + 1) p_{\beta_i}(s) → C_{a,b} E[\phi^b]` as `|s| → ∞`. -/
theorem tendsto_rpow_mul_betaAllocationDensity_tail {μPhi : Measure ℝ}
    [IsProbabilityMeasure μPhi] (hsupp : ∀ᵐ φ ∂μPhi, φ ∈ Set.Ioc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s ↦ |s| ^ (2 * b + 1) * betaAllocationDensity μPhi a b s)
      (comap abs atTop) (nhds (tailConst a b * ∫ φ, φ ^ b ∂μPhi)) := by
  let l := comap (abs : ℝ → ℝ) atTop
  have hl_ne : ∀ᶠ s in l, s ≠ 0 := by
    refine eventually_comap.mpr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy s hs
    exact abs_pos.mp (hs.symm ▸ hy)
  have hm : Measurable (normalBetaPrimeDensity a b) := measurable_normalBetaPrimeDensity ha hb
  let H : ℝ → ℝ → ℝ := fun s φ ↦
    φ ^ b * ((|s / Real.sqrt φ|) ^ (2 * b + 1) * normalBetaPrimeDensity a b (s / Real.sqrt φ))
  have hlim_int : Tendsto (fun s : ℝ ↦ ∫ φ, H s φ ∂μPhi) l
      (nhds (∫ φ, tailConst a b * φ ^ b ∂μPhi)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _φ : ℝ ↦ tailConst a b) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      exact (by fun_prop : Measurable fun φ : ℝ ↦ H s φ).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      filter_upwards [hsupp] with φ hφ
      have hbd := rpow_mul_normalBetaPrimeDensity_le_tailConst ha hb (s / Real.sqrt φ)
      have hφb : 0 ≤ φ ^ b ∧ φ ^ b ≤ 1 :=
        ⟨Real.rpow_nonneg hφ.1.le b, Real.rpow_le_one hφ.1.le hφ.2 hb.le⟩
      have hnn : 0 ≤ H s φ := mul_nonneg hφb.1 hbd.1
      rw [Real.norm_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left hbd.2 hφb.1).trans
        (mul_le_of_le_one_left (tailConst_pos ha hb).le hφb.2)
    · filter_upwards [hsupp] with φ hφ
      have hsq : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ.1
      have hdiv_tendsto : Tendsto (fun s : ℝ ↦ s / Real.sqrt φ) l l := by
        rw [tendsto_comap_iff]
        have hcomp : (fun s : ℝ ↦ |s / Real.sqrt φ|) = fun s ↦ |s| / Real.sqrt φ := by
          ext s
          rw [abs_div, abs_of_pos hsq]
        change Tendsto (fun s : ℝ ↦ |s / Real.sqrt φ|) l atTop
        rw [hcomp]
        exact tendsto_comap.atTop_div_const hsq
      have hR := (tendsto_rpow_mul_normalBetaPrimeDensity_tail ha hb).comp hdiv_tendsto
      have hmul := (tendsto_const_nhds (x := φ ^ b)).mul hR
      simpa only [H, Function.comp_apply, mul_comm (φ ^ b) (tailConst a b)] using hmul
  have heq_int : ∫ φ, tailConst a b * φ ^ b ∂μPhi = tailConst a b * ∫ φ, φ ^ b ∂μPhi :=
    integral_const_mul _ _
  rw [heq_int] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [hl_ne] with s hs
  rw [betaAllocationDensity_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with φ hφ
  have hsq : 0 < Real.sqrt φ := Real.sqrt_pos.mpr hφ.1
  dsimp only [H]
  rw [abs_div, abs_of_pos hsq, Real.div_rpow (abs_nonneg s) hsq.le]
  have hpow : Real.sqrt φ ^ (2 * b + 1) = φ ^ (b + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hφ.1.le]
    congr 1
    ring
  rw [hpow]
  have hphi : φ ^ b * (|s| ^ (2 * b + 1) / φ ^ (b + 1 / 2)) =
      |s| ^ (2 * b + 1) * φ ^ (-(1 / 2 : ℝ)) := by
    rw [mul_div_assoc', mul_comm (φ ^ b), div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hφ.1.le,
      ← Real.rpow_add hφ.1]
    congr 2
    ring
  rw [← mul_assoc, hphi, mul_assoc]

end TailBehavior

section GlobalOrigin

/-- Origin constant `A_{a,b} = 2^{-a} \Gamma(1/2 - a) / (\sqrt{\pi} B(a, b))`
(`lem:global-origin`). -/
def originConst (a b : ℝ) : ℝ :=
  (2 ^ (-a) * Real.Gamma (1 / 2 - a)) / (Real.sqrt Real.pi * beta a b)

/-- Definitional unfolding of `originConst`. -/
theorem originConst_def (a b : ℝ) :
    originConst a b = (2 ^ (-a) * Real.Gamma (1 / 2 - a)) / (Real.sqrt Real.pi * beta a b) :=
  (rfl)

/-- `originConst a b` is strictly positive for `0 < a < 1/2` and `0 < b`. -/
theorem originConst_pos {a b : ℝ} (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 0 < b) :
    0 < originConst a b := by
  rw [originConst_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (beta_pos ha hb))

/-- Exact `u`-substitution identity near the origin (`eq:gamma-origin-exact`). -/
theorem rpow_mul_normalBetaPrimeDensity_eq_origin_integral {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : s ≠ 0) :
    |s| ^ (1 - 2 * a) * normalBetaPrimeDensity a b s =
      (2 ^ (-a) / (Real.sqrt Real.pi * beta a b)) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (-a - 1 / 2) *
          (1 + s ^ 2 / (2 * u)) ^ (-(a + b)) := by
  rw [rpow_mul_normalBetaPrimeDensity_sub_formula hs, ← integral_const_mul (s ^ 2 / 2),
    ← integral_const_mul (|s| ^ (1 - 2 * a)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have ht : 0 < s ^ 2 / 2 * u⁻¹ := by positivity
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb ht]
  have habs : 0 < |s| := abs_pos.mpr hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : -s ^ 2 / (2 * (s ^ 2 / 2 * u⁻¹)) = -u := by
    field_simp [hs, hu.ne']
  have hsqrt : Real.sqrt (2 * Real.pi * (s ^ 2 / 2 * u⁻¹)) =
      Real.sqrt Real.pi * |s| * u ^ (-(1 / 2 : ℝ)) := by
    have heq : 2 * Real.pi * (s ^ 2 / 2 * u⁻¹) = Real.pi * s ^ 2 * u⁻¹ := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul hpi.le, Real.sqrt_sq_eq_abs,
      Real.sqrt_inv, Real.sqrt_eq_rpow u, ← Real.rpow_neg hu.le]
  have hpow_t : (s ^ 2 / 2 * u⁻¹) ^ (a - 1) =
      |s| ^ (2 * a - 2) * 2 ^ (1 - a) * u ^ (1 - a) := by
    rw [← sq_abs s, Real.mul_rpow (by positivity) (inv_nonneg.mpr hu.le),
      Real.div_rpow (by positivity) two_pos.le, Real.inv_rpow hu.le,
      ← Real.rpow_natCast |s| 2, ← Real.rpow_mul habs.le, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, ← Real.rpow_neg hu.le]
    push_cast
    rw [show (2 : ℝ) * (a - 1) = 2 * a - 2 by ring, show -(a - 1) = 1 - a by ring]
  have h2 : (2 : ℝ) ^ (1 - a) * 2⁻¹ = 2 ^ (-a) := by
    rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hu_pow : u ^ (-2 : ℝ) * u ^ (1 - a) * (u ^ (-(1 / 2 : ℝ)))⁻¹ = u ^ (-a - 1 / 2) := by
    rw [← Real.rpow_neg hu.le, neg_neg, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1
    ring
  have hs_pow : |s| ^ (1 - 2 * a) * s ^ 2 * |s| ^ (2 * a - 2) * |s|⁻¹ = 1 := by
    rw [← sq_abs s, ← Real.rpow_natCast |s| 2, ← Real.rpow_neg_one |s|,
      ← Real.rpow_add habs, ← Real.rpow_add habs, ← Real.rpow_add habs]
    push_cast
    rw [show 1 - 2 * a + 2 + (2 * a - 2) + -1 = 0 by ring, Real.rpow_zero]
  have h1t : 1 + s ^ 2 / 2 * u⁻¹ = 1 + s ^ 2 / (2 * u) := by ring
  rw [hexp, hsqrt, hpow_t, h1t, show -a - b = -(a + b) by ring]
  calc
    |s| ^ (1 - 2 * a) * ((s ^ 2 / 2) * (u ^ (-2 : ℝ) *
        ((|s| ^ (2 * a - 2) * 2 ^ (1 - a) * u ^ (1 - a) *
          (1 + s ^ 2 / (2 * u)) ^ (-(a + b)) / beta a b) *
          ((Real.sqrt Real.pi * |s| * u ^ (-(1 / 2 : ℝ)))⁻¹ * Real.exp (-u)))))
      = ((2 ^ (1 - a) * 2⁻¹) / (Real.sqrt Real.pi * beta a b)) *
          (Real.exp (-u) * (u ^ (-2 : ℝ) * u ^ (1 - a) * (u ^ (-(1 / 2 : ℝ)))⁻¹) *
            (1 + s ^ 2 / (2 * u)) ^ (-(a + b))) *
          (|s| ^ (1 - 2 * a) * s ^ 2 * |s| ^ (2 * a - 2) * |s|⁻¹) := by
        rw [mul_inv, mul_inv]
        ring
    _ = (2 ^ (-a) / (Real.sqrt Real.pi * beta a b)) *
          (Real.exp (-u) * u ^ (-a - 1 / 2) * (1 + s ^ 2 / (2 * u)) ^ (-(a + b))) := by
        rw [h2, hu_pow, hs_pow, mul_one]

/-- Uniform global upper bound `0 ≤ |s|^(1 - 2a) p_\gamma(s) ≤ A_{a,b}` for `0 < a < 1/2`. -/
theorem rpow_mul_normalBetaPrimeDensity_le_originConst {a b : ℝ}
    (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 0 < b) (s : ℝ) :
    0 ≤ |s| ^ (1 - 2 * a) * normalBetaPrimeDensity a b s ∧
      |s| ^ (1 - 2 * a) * normalBetaPrimeDensity a b s ≤ originConst a b := by
  have hnn : 0 ≤ |s| ^ (1 - 2 * a) * normalBetaPrimeDensity a b s :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg s) _) (normalBetaPrimeDensity_nonneg a b s)
  refine ⟨hnn, ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · rw [abs_zero, Real.zero_rpow (by linarith), zero_mul]
    exact (originConst_pos ha ha_half hb).le
  rw [rpow_mul_normalBetaPrimeDensity_eq_origin_integral ha hb hs, originConst_def]
  have hGamma : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (-a - 1 / 2) =
      Real.Gamma (1 / 2 - a) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    congr 1
    ext u
    ring_nf
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (-a - 1 / 2)) (Set.Ioi 0) := by
    rw [show (fun u : ℝ ↦ Real.exp (-u) * u ^ (-a - 1 / 2)) =
        fun u ↦ Real.exp (-u) * u ^ ((1 / 2 - a) - 1) by ext u; ring_nf]
    exact Real.GammaIntegral_convergent (by linarith : 0 < 1 / 2 - a)
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (-a - 1 / 2) *
      (1 + s ^ 2 / (2 * u)) ^ (-(a + b))) (Set.Ioi 0) := by
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hnn_u : 0 ≤ Real.exp (-u) * u ^ (-a - 1 / 2) * (1 + s ^ 2 / (2 * u)) ^ (-(a + b)) := by
      positivity
    rw [Real.norm_of_nonneg hnn_u]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith))
  have hle : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (-a - 1 / 2) *
        (1 + s ^ 2 / (2 * u)) ^ (-(a + b)) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (-a - 1 / 2) := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith))
  rw [hGamma] at hle
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (beta_pos ha hb)).le

/-- Origin asymptotic `|s|^(1 - 2a) p_\gamma(s) → A_{a,b}` as `s → 0` (`s ≠ 0`) for `0 < a < 1/2`
(`lem:global-origin`). -/
theorem tendsto_rpow_mul_normalBetaPrimeDensity_origin {a b : ℝ}
    (ha : 0 < a) (ha_half : a < 1 / 2) (hb : 0 < b) :
    Tendsto (fun s ↦ |s| ^ (1 - 2 * a) * normalBetaPrimeDensity a b s)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (originConst a b)) := by
  let l := nhdsWithin (0 : ℝ) ({0}ᶜ)
  have hl_ne : ∀ᶠ s in l, s ≠ 0 := eventually_nhdsWithin_of_forall fun _ hs ↦ hs
  have hlim_int : Tendsto (fun s : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-u) * u ^ (-a - 1 / 2) * (1 + s ^ 2 / (2 * u)) ^ (-(a + b))) l
      (nhds (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (-a - 1 / 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (-a - 1 / 2)) ?_ ?_ ?_ ?_
    · refine hl_ne.mono fun s _ ↦ ?_
      exact (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-u) * u ^ (-a - 1 / 2) *
        (1 + s ^ 2 / (2 * u)) ^ (-(a + b))).aestronglyMeasurable
    · refine hl_ne.mono fun s _ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hnn : 0 ≤ Real.exp (-u) * u ^ (-a - 1 / 2) * (1 + s ^ 2 / (2 * u)) ^ (-(a + b)) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (by positivity)) (by linarith))
    · rw [show (fun u : ℝ ↦ Real.exp (-u) * u ^ (-a - 1 / 2)) =
          fun u ↦ Real.exp (-u) * u ^ ((1 / 2 - a) - 1) by ext u; ring_nf]
      exact Real.GammaIntegral_convergent (by linarith : 0 < 1 / 2 - a)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hs0 : Tendsto (fun s : ℝ ↦ 1 + s ^ 2 / (2 * u)) l (nhds 1) := by
        have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) l (nhds 0) := by
          simpa using (tendsto_nhdsWithin_of_tendsto_nhds
            (continuous_pow 2).continuousAt : Tendsto (fun s : ℝ ↦ s ^ 2) l (nhds (0 ^ 2)))
        simpa using tendsto_const_nhds.add (hsq.div_const (2 * u))
      have hrpow : Tendsto (fun s : ℝ ↦ (1 + s ^ 2 / (2 * u)) ^ (-(a + b))) l (nhds 1) := by
        simpa using hs0.rpow_const (Or.inl one_ne_zero)
      simpa using (tendsto_const_nhds (x := Real.exp (-u) * u ^ (-a - 1 / 2))).mul hrpow
  have hGamma : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (-a - 1 / 2) =
      Real.Gamma (1 / 2 - a) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    congr 1
    ext u
    ring_nf
  have hmul := (tendsto_const_nhds (x := 2 ^ (-a) / (Real.sqrt Real.pi * beta a b))).mul hlim_int
  rw [hGamma, div_mul_eq_mul_div, ← originConst_def] at hmul
  refine hmul.congr' ?_
  filter_upwards [hl_ne] with s hs
  exact (rpow_mul_normalBetaPrimeDensity_eq_origin_integral ha hb hs).symm

private lemma integrable_abs_rpow_neg_stdGaussian {c : ℝ} (hc_half : c < 1 / 2) :
    Integrable (fun z : ℝ ↦ |z| ^ (-2 * c)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hIoi : IntegrableOn (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (z ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * z ^ 2))) (Set.Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := -2 * c) (b := 1 / 2)
      (by linarith) two_pos one_half_pos
    have h1 : IntegrableOn (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (z ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * z ^ (2 : ℝ)))) (Set.Ioi 0) :=
      h0.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    simpa only [Real.rpow_two] using h1
  have h_even : (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) *
      |z| ^ (-2 * c)) =
      fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (|z| ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * |z| ^ 2)) := by
    ext z
    rw [sq_abs]
    ring_nf
  rw [h_even]
  have hIic : IntegrableOn (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (|z| ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * |z| ^ 2))) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hIoi.congr_fun (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hz]
  have hIoi' : IntegrableOn (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (|z| ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * |z| ^ 2))) (Set.Ioi 0) :=
    hIoi.congr_fun (fun z (hz : 0 < z) ↦ by rw [abs_of_pos hz]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi'

private lemma integral_abs_rpow_neg_stdGaussian {c : ℝ} (hc_half : c < 1 / 2) :
    ∫ z : ℝ, |z| ^ (-2 * c) ∂(gaussianReal 0 1) =
      2 ^ (-c) * Real.Gamma (1 / 2 - c) / Real.sqrt Real.pi := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
  have h_abs : (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) *
      |z| ^ (-2 * c)) =
      fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (|z| ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * |z| ^ (2 : ℝ))) := by
    ext z
    rw [Real.rpow_two, sq_abs]
    ring_nf
  rw [h_abs, integral_comp_abs (f := fun r ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
    (r ^ (-2 * c) * Real.exp (-(1 / 2 : ℝ) * r ^ (2 : ℝ)))),
    integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := -2 * c) (b := 1 / 2) two_pos
      (by linarith) one_half_pos]
  have h_one_half : (1 / 2 : ℝ) ^ (-(-2 * c + 1) / 2) = 2 ^ (1 / 2 - c) := by
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
    congr 1
    ring
  have h_two : (2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2)) =
      2 ^ (-c) / Real.sqrt Real.pi := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow]
    have hpow2 : (2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2)) =
        2 ^ (-c) := by
      have hhalf : (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by norm_num
      have h2one : (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      calc
        (2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2))
          = 2 ^ (1 : ℝ) * 2 ^ (-(1 / 2 : ℝ)) * (2 ^ (1 / 2 - c) * 2 ^ (-1 : ℝ)) := by
            rw [← Real.rpow_neg two_pos.le, ← hhalf]
            nth_rw 1 [h2one]
        _ = 2 ^ (1 + -(1 / 2 : ℝ) + (1 / 2 - c + -1)) := by
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos]
        _ = 2 ^ (-c) := by ring_nf
    calc
      (2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi)⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2))
        = (2 * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2))) *
            (Real.sqrt Real.pi)⁻¹ := by
          rw [mul_inv]
          ring
      _ = 2 ^ (-c) / Real.sqrt Real.pi := by rw [hpow2, div_eq_mul_inv]
  rw [h_one_half, show (-2 * c + 1) / 2 = 1 / 2 - c by ring]
  calc
    2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2) * Real.Gamma (1 / 2 - c)))
      = (2 * (Real.sqrt (2 * Real.pi))⁻¹ * (2 ^ (1 / 2 - c) * (1 / 2))) *
          Real.Gamma (1 / 2 - c) := by ring
    _ = 2 ^ (-c) * Real.Gamma (1 / 2 - c) / Real.sqrt Real.pi := by
        rw [h_two]
        ring

/-- Negative moments of `normalBetaPrimeLaw a b` are finite for `0 < c < min a (1/2)`
(`lem:neg-moments` / `lem:global-origin`). -/
theorem integrable_abs_rpow_neg_normalBetaPrimeLaw {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c < a) (hc_half : c < 1 / 2) :
    Integrable (fun γ : ℝ ↦ |γ| ^ (-2 * c)) (normalBetaPrimeLaw a b) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hker : Measurable (fun t : ℝ ↦ gaussianReal 0 t.toNNReal) :=
    measurable_gaussianReal.comp (measurable_const.prodMk measurable_real_toNNReal)
  have hm_pow : AEStronglyMeasurable (fun γ : ℝ ↦ |γ| ^ (-2 * c))
      (normalBetaPrimeLaw a b) :=
    (by fun_prop : Measurable fun γ : ℝ ↦ |γ| ^ (-2 * c)).aestronglyMeasurable
  rw [normalBetaPrimeLaw_def] at hm_pow ⊢
  rw [Measure.integrable_bind_iff hker hm_pow]
  refine ⟨?_, ?_⟩
  · filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b] with t (ht : 0 < t)
    have hmap : gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map (Real.sqrt t * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.sq_sqrt ht.le, ht.le]
    have hm_t : AEStronglyMeasurable (fun γ : ℝ ↦ |γ| ^ (-2 * c))
        ((gaussianReal 0 1).map (Real.sqrt t * ·)) :=
      (by fun_prop : Measurable fun γ : ℝ ↦ |γ| ^ (-2 * c)).aestronglyMeasurable
    rw [hmap, integrable_map_measure hm_t (by fun_prop)]
    have heq : (fun z : ℝ ↦ |Real.sqrt t * z| ^ (-2 * c)) =
        fun z ↦ (Real.sqrt t) ^ (-2 * c) * |z| ^ (-2 * c) := by
      ext z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
        Real.mul_rpow (Real.sqrt_nonneg t) (abs_nonneg z)]
    rw [show (fun x ↦ |x| ^ (-2 * c)) ∘ (fun z ↦ Real.sqrt t * z) =
        fun z ↦ (Real.sqrt t) ^ (-2 * c) * |z| ^ (-2 * c) from heq]
    exact (integrable_abs_rpow_neg_stdGaussian hc_half).const_mul _
  · have h_int_bp : Integrable (fun t : ℝ ↦ t ^ (-c)) (TauCeti.Probability.betaPrimeMeasure a b) :=
      (TauCeti.Probability.integrable_rpow_betaPrimeMeasure_iff ha hb (-c)).mpr
        ⟨by linarith, by linarith⟩
    refine (h_int_bp.const_mul (2 ^ (-c) * Real.Gamma (1 / 2 - c) / Real.sqrt Real.pi)).congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b] with t (ht : 0 < t)
    have hmap : gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map (Real.sqrt t * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.sq_sqrt ht.le, ht.le]
    have heq : (fun z : ℝ ↦ |Real.sqrt t * z| ^ (-2 * c)) =
        fun z ↦ t ^ (-c) * |z| ^ (-2 * c) := by
      ext z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
        Real.mul_rpow (Real.sqrt_nonneg t) (abs_nonneg z), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht.le]
      congr 2
      ring
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hm_t : AEStronglyMeasurable (fun γ : ℝ ↦ |γ| ^ (-2 * c))
        ((gaussianReal 0 1).map (Real.sqrt t * ·)) :=
      (by fun_prop : Measurable fun γ : ℝ ↦ |γ| ^ (-2 * c)).aestronglyMeasurable
    rw [hmap, integral_map (by fun_prop) hm_t]
    simp_rw [heq, integral_const_mul, integral_abs_rpow_neg_stdGaussian hc_half]
    ring

/-- Exact negative moment formula for `normalBetaPrimeLaw a b` when `0 < c < min a (1/2)`
(`lem:global-origin`). -/
theorem integral_abs_rpow_neg_normalBetaPrimeLaw {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c < a) (hc_half : c < 1 / 2) :
    ∫ γ : ℝ, |γ| ^ (-2 * c) ∂(normalBetaPrimeLaw a b) =
      (2 ^ (-c) * Real.Gamma (1 / 2 - c) / Real.sqrt Real.pi) *
        (beta (a - c) (b + c) / beta a b) := by
  let hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hker : Measurable (fun t : ℝ ↦ gaussianReal 0 t.toNNReal) :=
    measurable_gaussianReal.comp (measurable_const.prodMk measurable_real_toNNReal)
  have hint := integrable_abs_rpow_neg_normalBetaPrimeLaw ha hb hc hca hc_half
  rw [normalBetaPrimeLaw_def] at hint ⊢
  rw [Measure.integral_bind hker.aemeasurable hint]
  have hinner : (fun t : ℝ ↦ ∫ γ, |γ| ^ (-2 * c) ∂gaussianReal 0 t.toNNReal) =ᵐ[
      TauCeti.Probability.betaPrimeMeasure a b]
      fun t ↦ (2 ^ (-c) * Real.Gamma (1 / 2 - c) / Real.sqrt Real.pi) * t ^ (-c) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b] with t (ht : 0 < t)
    have hmap : gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map (Real.sqrt t * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.sq_sqrt ht.le, ht.le]
    have heq : (fun z : ℝ ↦ |Real.sqrt t * z| ^ (-2 * c)) =
        fun z ↦ t ^ (-c) * |z| ^ (-2 * c) := by
      ext z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
        Real.mul_rpow (Real.sqrt_nonneg t) (abs_nonneg z), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht.le]
      congr 2
      ring
    have hm_t : AEStronglyMeasurable (fun γ : ℝ ↦ |γ| ^ (-2 * c))
        ((gaussianReal 0 1).map (Real.sqrt t * ·)) :=
      (by fun_prop : Measurable fun γ : ℝ ↦ |γ| ^ (-2 * c)).aestronglyMeasurable
    rw [hmap, integral_map (by fun_prop) hm_t]
    simp_rw [heq, integral_const_mul, integral_abs_rpow_neg_stdGaussian hc_half, mul_comm]
  rw [integral_congr_ae hinner, integral_const_mul,
    TauCeti.Probability.integral_rpow_betaPrimeMeasure ha hb (by linarith) (by linarith)]
  ring_nf

/-- Half-line negative-power integrability and exact identity for `normalBetaPrimeDensity`. -/
theorem integrableOn_and_integral_Ioi_normalBetaPrimeDensity_mul_rpow_neg {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c < a) (hc_half : c < 1 / 2) :
    IntegrableOn (fun r : ℝ ↦ normalBetaPrimeDensity a b r * r ^ (-2 * c)) (Set.Ioi 0) ∧
      2 * ∫ r in Set.Ioi (0 : ℝ), normalBetaPrimeDensity a b r * r ^ (-2 * c) =
        ∫ γ : ℝ, |γ| ^ (-2 * c) ∂(normalBetaPrimeLaw a b) := by
  have hint := integrable_abs_rpow_neg_normalBetaPrimeLaw ha hb hc hca hc_half
  rw [normalBetaPrimeLaw_eq_withDensity ha hb,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_normalBetaPrimeDensity ha hb).aemeasurable
      (ae_of_all _ (normalBetaPrimeDensity_nonneg a b))] at hint
  simp_rw [smul_eq_mul] at hint
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ normalBetaPrimeDensity a b r * r ^ (-2 * c))
      (Set.Ioi 0) := by
    refine hint.integrableOn.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hr]
  refine ⟨hint_Ioi, ?_⟩
  rw [normalBetaPrimeLaw_eq_withDensity ha hb,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_normalBetaPrimeDensity ha hb).aemeasurable
      (ae_of_all _ (normalBetaPrimeDensity_nonneg a b))]
  simp_rw [smul_eq_mul]
  have h_even : (fun r : ℝ ↦ normalBetaPrimeDensity a b r * |r| ^ (-2 * c)) =
      fun r ↦ normalBetaPrimeDensity a b |r| * |r| ^ (-2 * c) := by
    ext r
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, normalBetaPrimeDensity_neg]
  rw [h_even, integral_comp_abs (f := fun r ↦ normalBetaPrimeDensity a b r * r ^ (-2 * c))]

/-- Uniform polynomial upper bound near zero (`eq:gamma-origin-upper`): for `0 < c < min a (1/2)`,
`p_\gamma(s) ≤ K |s|^{2c - 1}` for `0 < |s| ≤ 1`. -/
theorem exists_normalBetaPrimeDensity_le_rpow_near_zero {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c < a) (hc_half : c < 1 / 2) :
    ∃ K > 0, ∀ s : ℝ, 0 < |s| → |s| ≤ 1 →
      normalBetaPrimeDensity a b s ≤ K * |s| ^ (2 * c - 1) := by
  let K₁ : ℝ := (beta a b * Real.sqrt (2 * Real.pi))⁻¹ * 2 ^ (1 / 2 - c) * Real.Gamma (1 / 2 - c)
  let K₂ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hK1 : 0 < K₁ :=
    mul_pos (mul_pos (inv_pos.mpr (mul_pos (beta_pos ha hb) (Real.sqrt_pos.mpr (by positivity))))
      (Real.rpow_pos_of_pos two_pos _)) (Real.Gamma_pos_of_pos (by linarith))
  have hK2 : 0 < K₂ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨K₁ + K₂, by linarith, fun s hs_pos hs_le ↦ ?_⟩
  have hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hs : s ≠ 0 := abs_pos.mp hs_pos
  let F : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-s ^ 2 / (2 * t))
  have hF_int : Integrable F (TauCeti.Probability.betaPrimeMeasure a b) :=
    integrable_kernel_betaPrime ha hb hs
  have hsplit : normalBetaPrimeDensity a b s =
      (∫ t in Set.Ioc (0 : ℝ) 1, F t ∂(TauCeti.Probability.betaPrimeMeasure a b)) +
        ∫ t in Set.Ioi (1 : ℝ), F t ∂(TauCeti.Probability.betaPrimeMeasure a b) := by
    rw [normalBetaPrimeDensity_def, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hae : ∀ᵐ t ∂(TauCeti.Probability.betaPrimeMeasure a b),
        t ∉ Set.Ioi (0 : ℝ) → F t = 0 :=
      (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure a b).mono fun _ ht hnt ↦ absurd ht hnt
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero hae).symm
  have hI₁ : ∫ t in Set.Ioc (0 : ℝ) 1, F t ∂(TauCeti.Probability.betaPrimeMeasure a b) ≤
      K₁ * |s| ^ (2 * c - 1) := by
    rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        (TauCeti.Probability.measurable_betaPrimePDF a b).aemeasurable
        (ae_of_all _ fun t ↦ TauCeti.Probability.betaPrimePDF_eq_ofReal a b t ▸
          ENNReal.ofReal_lt_top)
        F measurableSet_Ioc]
    simp_rw [TauCeti.Probability.toReal_betaPrimePDF, smul_eq_mul]
    have hdom_Ioi : IntegrableOn (fun t : ℝ ↦ (beta a b * Real.sqrt (2 * Real.pi))⁻¹ *
        (t ^ (-(1 / 2 - c + 1)) * Real.exp (-(s ^ 2 / 2 / t)))) (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 1 / 2 - c) (r := s ^ 2 / 2)
        (by linarith) (by positivity)).const_mul _
    have h_int_lhs : IntegrableOn (fun t : ℝ ↦
        TauCeti.Probability.betaPrimePDFReal a b t * F t) (Set.Ioc 0 1) := by
      have h_eq : IntegrableOn (fun t : ℝ ↦ TauCeti.Probability.betaPrimePDFReal a b t * F t)
          (Set.Ioc 0 1) ↔ IntegrableOn F (Set.Ioc 0 1)
          (TauCeti.Probability.betaPrimeMeasure a b) := by
        rw [IntegrableOn, IntegrableOn,
          TauCeti.Probability.betaPrimeMeasure_eq_withDensity,
          restrict_withDensity measurableSet_Ioc]
        have hpdf : TauCeti.Probability.betaPrimePDF a b =
            fun t ↦ ENNReal.ofReal (TauCeti.Probability.betaPrimePDFReal a b t) :=
          funext (TauCeti.Probability.betaPrimePDF_eq_ofReal a b)
        rw [hpdf]
        exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
          (TauCeti.Probability.measurable_betaPrimePDFReal a b).aemeasurable
          (ae_of_all _ (TauCeti.Probability.betaPrimePDFReal_nonneg a b))).symm
      exact h_eq.mpr hF_int.integrableOn
    calc
      ∫ t in Set.Ioc (0 : ℝ) 1, TauCeti.Probability.betaPrimePDFReal a b t * F t
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (beta a b * Real.sqrt (2 * Real.pi))⁻¹ *
            (t ^ (-(1 / 2 - c + 1)) * Real.exp (-(s ^ 2 / 2 / t))) := by
          refine setIntegral_mono_on h_int_lhs (hdom_Ioi.mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc fun t ht ↦ ?_
          rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb ht.1]
          have ht_pow : t ^ (a - 1) ≤ t ^ (c - 1) :=
            Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
          have h1t : (1 + t) ^ (-a - b) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
          have h_bp_le : t ^ (a - 1) * (1 + t) ^ (-a - b) / beta a b ≤
              (beta a b)⁻¹ * t ^ (c - 1) := by
            rw [div_eq_mul_inv, mul_comm _ (beta a b)⁻¹]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) h1t |>.trans ht_pow)
              (inv_nonneg.mpr (beta_pos ha hb).le)
          have hF_rw : F t = (Real.sqrt (2 * Real.pi))⁻¹ *
              (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2 / 2 / t))) := by
            dsimp only [F]
            rw [Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_eq_rpow t,
              ← Real.rpow_neg ht.1.le, show -s ^ 2 / (2 * t) = -(s ^ 2 / 2 / t) by ring]
            ring
          have h_exp_rw : t ^ (c - 1) * t ^ (-(1 / 2 : ℝ)) = t ^ (-(1 / 2 - c + 1)) := by
            rw [← Real.rpow_add ht.1]
            congr 1
            ring
          calc
            (t ^ (a - 1) * (1 + t) ^ (-a - b) / beta a b) * F t
              ≤ ((beta a b)⁻¹ * t ^ (c - 1)) * F t :=
                mul_le_mul_of_nonneg_right h_bp_le (by dsimp only [F]; positivity)
            _ = (beta a b * Real.sqrt (2 * Real.pi))⁻¹ *
                  (t ^ (-(1 / 2 - c + 1)) * Real.exp (-(s ^ 2 / 2 / t))) := by
                rw [hF_rw, mul_inv, ← h_exp_rw]
                ring
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (beta a b * Real.sqrt (2 * Real.pi))⁻¹ *
            (t ^ (-(1 / 2 - c + 1)) * Real.exp (-(s ^ 2 / 2 / t))) :=
          setIntegral_mono_set hdom_Ioi
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
              mul_nonneg (inv_nonneg.mpr (mul_pos (beta_pos ha hb)
                (Real.sqrt_pos.mpr (by positivity))).le)
                (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
            (ae_of_all _ fun _ ht ↦ Ioc_subset_Ioi_self ht)
      _ = K₁ * |s| ^ (2 * c - 1) := by
          rw [integral_const_mul, TauCeti.integral_rpow_mul_exp_neg_div_Ioi
            (a := 1 / 2 - c) (r := s ^ 2 / 2) (by linarith) (by positivity)]
          have hs_rpow : (1 / (s ^ 2 / 2)) ^ (1 / 2 - c) =
              2 ^ (1 / 2 - c) * |s| ^ (2 * c - 1) := by
            rw [one_div, inv_div, Real.div_rpow two_pos.le (sq_nonneg s), ← sq_abs s,
              ← Real.rpow_natCast |s| 2, ← Real.rpow_mul (abs_nonneg s), div_eq_mul_inv,
              ← Real.rpow_neg (abs_nonneg s)]
            push_cast
            rw [show -(2 * (1 / 2 - c)) = 2 * c - 1 by ring]
          rw [hs_rpow]
          dsimp only [K₁]
          ring
  have hI₂ : ∫ t in Set.Ioi (1 : ℝ), F t ∂(TauCeti.Probability.betaPrimeMeasure a b) ≤
      K₂ * |s| ^ (2 * c - 1) := by
    have hle_K2 : ∀ t ∈ Set.Ioi (1 : ℝ), F t ≤ K₂ := fun t (ht : 1 < t) ↦ by
      dsimp only [F, K₂]
      have hsqrt : Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 * Real.pi * t) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht.le)
      have hinv : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
      have hexp : Real.exp (-s ^ 2 / (2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s))
          (by positivity))
      exact mul_le_of_le_one_right (by positivity) hexp |>.trans hinv
    have h1 : (1 : ℝ) ≤ |s| ^ (2 * c - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs_pos hs_le (by linarith)
    calc
      ∫ t in Set.Ioi (1 : ℝ), F t ∂(TauCeti.Probability.betaPrimeMeasure a b)
        ≤ ∫ _ in Set.Ioi (1 : ℝ), K₂ ∂(TauCeti.Probability.betaPrimeMeasure a b) :=
          setIntegral_mono_on hF_int.integrableOn (integrable_const K₂).integrableOn
            measurableSet_Ioi hle_K2
      _ ≤ K₂ := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (measureReal_le_one)
      _ ≤ K₂ * |s| ^ (2 * c - 1) := le_mul_of_one_le_right (by positivity) h1
  rw [hsplit]
  linarith

end GlobalOrigin

end Papers.arxiv_2610_38879
