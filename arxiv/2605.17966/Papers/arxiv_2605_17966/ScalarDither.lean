module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_17966.ScalarModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Dither Fisher Information Scaling and Cramér–Rao Lower Bound

Formalizes Proposition 2 of Yue Wu,
*"Control-Channel Informativity for Koopman EDMDc under Behavior-Policy Data"*
(`arXiv:2605.17966`):

- **1D Dither-Noise Pair DQM Score and Fisher Information**: establishes quadratic-mean
  differentiability (`HasScoreAt`) for the dither-shifted `(v, e)` pair law via its exact
  Gaussian Radon–Nikodym likelihood ratio and dominated convergence under $v \in L^2(\nu)$ with
  $\mathbb{E}[v^2] = 1$, obtaining Fisher information $\epsilon^2 / \sigma^2$.
- **Closed-Loop Trajectory Fisher Information and CRLB**: tensorizes over `Fin N` and initial
  state `μ₀` along the confounded
  submodel $(a_{\mathrm{cl}} - \kappa b, b)$, proving Fisher information $N\epsilon^2/\sigma^2$
  (`fisherInfo_scalarConfoundedLaw`), vanishing Fisher information at $\epsilon = 0$
  (`fisherInfo_scalarConfoundedLaw_dither_zero`), and the Cramér–Rao variance lower bound
  $\mathrm{var}(\widehat b) \ge \sigma^2 / (N\epsilon^2)$ (`prop_scaling_crlb`,
  `prop_scaling_crlb_unbiased`).
- **Conditional-on-$x$ Model and Non-Vacuity Witnesses**: establishes the exact conditional-on-$x$
  counterparts (`fisherInfo_condFixedXLaw`, `condFixedXLaw_crlb`) and verifies joint satisfiability
  with CRLB attainment for Rademacher dither.

## Source correspondence

- `main.tex`, Section 5 Proposition 2 (`\label{prop:scaling}`, lines 259–269).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Filter Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology MatrixOrder

/-! ### 1. 1D Dither-Noise Pair DQM Score and Fisher Information -/

section PairDQM

/-- Base 1D product law `ν ⊗ N(0, σ²)` on `(v, e)`. -/
def pairBaseMeasure (ν : Measure ℝ) (σ : NNReal) : Measure (ℝ × ℝ) :=
  ν.prod (gaussianReal 0 (σ ^ 2))

lemma pairBaseMeasure_def (ν : Measure ℝ) (σ : NNReal) :
    pairBaseMeasure ν σ = ν.prod (gaussianReal 0 (σ ^ 2)) := by rfl

theorem isProbabilityMeasure_pairBaseMeasure (ν : Measure ℝ) (σ : NNReal)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (pairBaseMeasure ν σ) := by
  rw [pairBaseMeasure_def]; infer_instance

/-- Shifted 1D pair law `(v, e) ↦ (v, e + t ε v)` under `ν ⊗ N(0, σ²)`. -/
def pairShiftedMeasure (ε t : ℝ) (ν : Measure ℝ) (σ : NNReal) : Measure (ℝ × ℝ) :=
  (pairBaseMeasure ν σ).map (fun p : ℝ × ℝ ↦ (p.1, p.2 + t * ε * p.1))

lemma pairShiftedMeasure_def (ε t : ℝ) (ν : Measure ℝ) (σ : NNReal) :
    pairShiftedMeasure ε t ν σ =
      (pairBaseMeasure ν σ).map (fun p : ℝ × ℝ ↦ (p.1, p.2 + t * ε * p.1)) := by rfl

theorem isProbabilityMeasure_pairShiftedMeasure (ε t : ℝ) (ν : Measure ℝ) (σ : NNReal)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (pairShiftedMeasure ε t ν σ) := by
  rw [pairShiftedMeasure_def]
  have : IsProbabilityMeasure (pairBaseMeasure ν σ) :=
    isProbabilityMeasure_pairBaseMeasure ν σ
  exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- Radon–Nikodym likelihood ratio `exp(t ε v e / σ² - (t ε v)² / (2 σ²))` for
`pairShiftedMeasure ε t ν σ` relative to `pairBaseMeasure ν σ`. -/
def pairLikelihoodRatio (ε t : ℝ) (σ : NNReal) (p : ℝ × ℝ) : ℝ :=
  Real.exp (t * ε * p.1 * p.2 / (σ : ℝ) ^ 2 - (t * ε * p.1) ^ 2 / (2 * (σ : ℝ) ^ 2))

lemma pairLikelihoodRatio_def (ε t : ℝ) (σ : NNReal) (p : ℝ × ℝ) :
    pairLikelihoodRatio ε t σ p =
      Real.exp (t * ε * p.1 * p.2 / (σ : ℝ) ^ 2 - (t * ε * p.1) ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
  rfl

theorem measurable_pairLikelihoodRatio (ε t : ℝ) (σ : NNReal) :
    Measurable (pairLikelihoodRatio ε t σ) := by
  rw [show pairLikelihoodRatio ε t σ = fun p : ℝ × ℝ ↦
      Real.exp (t * ε * p.1 * p.2 / (σ : ℝ) ^ 2 - (t * ε * p.1) ^ 2 / (2 * (σ : ℝ) ^ 2))
    from rfl]
  fun_prop

private lemma pairLikelihoodRatio_pos (ε t : ℝ) (σ : NNReal) (p : ℝ × ℝ) :
    0 < pairLikelihoodRatio ε t σ p :=
  Real.exp_pos _

theorem pairShiftedMeasure_zero (ε : ℝ) (ν : Measure ℝ) (σ : NNReal) :
    pairShiftedMeasure ε 0 ν σ = pairBaseMeasure ν σ := by
  rw [pairShiftedMeasure_def]; simp only [zero_mul, add_zero]; exact Measure.map_id

private lemma gaussianReal_add_eq_withDensity (m : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    (gaussianReal 0 v₀).map (· + m) =
      (gaussianReal 0 v₀).withDensity
        (fun e ↦ ENNReal.ofReal (Real.exp (m * e / (v₀ : ℝ) - m ^ 2 / (2 * (v₀ : ℝ))))) := by
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero m hv₀,
    gaussianReal_of_var_ne_zero 0 hv₀,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v₀) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun e ↦ ?_)
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v₀ e)]
  congr 1
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hv₀_pos.ne']
  ring

theorem pairShiftedMeasure_eq_withDensity (ε t : ℝ) (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ) :
    pairShiftedMeasure ε t ν σ =
      (pairBaseMeasure ν σ).withDensity
        (fun p ↦ ENNReal.ofReal (pairLikelihoodRatio ε t σ p)) := by
  have hv₀ : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [pairShiftedMeasure_def, pairBaseMeasure_def]
  ext s hs
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + t * ε * p.1)
  have hf_meas : Measurable f := by fun_prop
  rw [Measure.map_apply hf_meas hs, withDensity_apply _ hs,
    ← lintegral_indicator_one (hf_meas hs), ← lintegral_indicator hs]
  have hpre : ∀ p : ℝ × ℝ, (f ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) p =
      s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f p) := fun p ↦ by
    by_cases hp : f p ∈ s <;> simp [hp]
  simp_rw [hpre]
  have hmeas_l : AEMeasurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f p))
      (ν.prod (gaussianReal 0 (σ ^ 2))) :=
    ((measurable_one.indicator hs).comp hf_meas).aemeasurable
  have hmeas_r : AEMeasurable
      (fun p : ℝ × ℝ ↦ s.indicator (fun p ↦ ENNReal.ofReal (pairLikelihoodRatio ε t σ p)) p)
      (ν.prod (gaussianReal 0 (σ ^ 2))) :=
    ((measurable_pairLikelihoodRatio ε t σ).ennreal_ofReal.indicator hs).aemeasurable
  rw [lintegral_prod _ hmeas_l, lintegral_prod _ hmeas_r]
  refine lintegral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only [f]
  let g_v : ℝ → ℝ≥0∞ := fun e ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v, e)
  have hg_v : Measurable g_v :=
    (measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id)
  have hmap_v :
      ∫⁻ e, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v, e + t * ε * v) ∂(gaussianReal 0 (σ ^ 2)) =
      ∫⁻ e, g_v e ∂((gaussianReal 0 (σ ^ 2)).map (· + t * ε * v)) :=
    (lintegral_map hg_v (measurable_id.add measurable_const)).symm
  rw [hmap_v, gaussianReal_add_eq_withDensity (t * ε * v) hv₀]
  have hdens_meas : Measurable (fun e : ℝ ↦
      ENNReal.ofReal (Real.exp ((t * ε * v) * e / ((σ ^ 2 : ℝ≥0) : ℝ) -
        (t * ε * v) ^ 2 / (2 * ((σ ^ 2 : ℝ≥0) : ℝ))))) := by
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hg_v]
  refine lintegral_congr_ae (ae_of_all _ fun e ↦ ?_)
  dsimp only [Pi.mul_apply, g_v]
  by_cases hve : (v, e) ∈ s
  · simp only [Set.indicator_of_mem hve, Pi.one_apply, mul_one, pairLikelihoodRatio_def]
    congr 2
  · simp only [Set.indicator_of_notMem hve, mul_zero]

/-- Pointwise score function `(ε / σ²) * v * e` on 1D `(v, e)` pairs. -/
def pairScoreFun (ε : ℝ) (σ : NNReal) (p : ℝ × ℝ) : ℝ :=
  (ε / (σ : ℝ) ^ 2) * (p.1 * p.2)

lemma pairScoreFun_def (ε : ℝ) (σ : NNReal) (p : ℝ × ℝ) :
    pairScoreFun ε σ p = (ε / (σ : ℝ) ^ 2) * (p.1 * p.2) := by rfl

theorem measurable_pairScoreFun (ε : ℝ) (σ : NNReal) :
    Measurable (pairScoreFun ε σ) := by
  rw [show pairScoreFun ε σ = fun p : ℝ × ℝ ↦ (ε / (σ : ℝ) ^ 2) * (p.1 * p.2) from rfl]
  fun_prop

theorem memLp_pairScoreFun (ε : ℝ) (ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) :
    MemLp (pairScoreFun ε σ) 2 (pairBaseMeasure ν σ) := by
  have : IsProbabilityMeasure (pairBaseMeasure ν σ) := isProbabilityMeasure_pairBaseMeasure ν σ
  rw [memLp_two_iff_integrable_sq (measurable_pairScoreFun ε σ).aestronglyMeasurable]
  have hsq : (fun p : ℝ × ℝ ↦ pairScoreFun ε σ p ^ 2) =
      fun p : ℝ × ℝ ↦ (ε / (σ : ℝ) ^ 2) ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by
    ext p; rw [pairScoreFun_def]; ring
  rw [hsq, pairBaseMeasure_def]
  exact (hv.integrable_sq.mul_prod
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq).const_mul _

/-- `L²` score element for `pairShiftedMeasure ε · ν σ` at `t = 0`. -/
def pairScore (ε : ℝ) (ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) : Lp ℝ 2 (pairBaseMeasure ν σ) :=
  (memLp_pairScoreFun ε ν σ hv).toLp (pairScoreFun ε σ)

lemma pairScore_def (ε : ℝ) (ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) :
    pairScore ε ν σ hv = (memLp_pairScoreFun ε ν σ hv).toLp (pairScoreFun ε σ) := by rfl

theorem coeFn_pairScore (ε : ℝ) (ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) :
    (pairScore ε ν σ hv : ℝ × ℝ → ℝ) =ᵐ[pairBaseMeasure ν σ] pairScoreFun ε σ :=
  (memLp_pairScoreFun ε ν σ hv).coeFn_toLp

theorem norm_sq_pairScore (ε : ℝ) (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure ν] (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) :
    ‖pairScore ε ν σ hv‖ ^ 2 = ε ^ 2 / (σ : ℝ) ^ 2 := by
  have : IsProbabilityMeasure (pairBaseMeasure ν σ) := isProbabilityMeasure_pairBaseMeasure ν σ
  rw [← Lp.integral_norm_sq_eq_norm_sq (pairScore ε ν σ hv)]
  have hae : (fun p : ℝ × ℝ ↦ ‖pairScore ε ν σ hv p‖ ^ 2) =ᵐ[pairBaseMeasure ν σ]
      fun p : ℝ × ℝ ↦ (ε / (σ : ℝ) ^ 2) ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by
    filter_upwards [coeFn_pairScore ε ν σ hv] with p hp
    rw [hp, pairScoreFun_def, Real.norm_eq_abs, sq_abs]; ring
  rw [integral_congr_ae hae, pairBaseMeasure_def, integral_const_mul,
    integral_prod_mul (fun v : ℝ ↦ v ^ 2) (fun e : ℝ ↦ e ^ 2), hv2,
    TauCeti.Probability.integral_sq_gaussianReal 0 (σ ^ 2)]
  simp only [NNReal.coe_pow, zero_pow two_ne_zero, add_zero]
  field_simp [hσ.ne']

private lemma gaussianReal_x_exp_integral (α : ℝ) (σ : NNReal) :
    ∫ e : ℝ, e * Real.exp (α * e) ∂(gaussianReal 0 (σ ^ 2)) =
      α * (σ : ℝ) ^ 2 * Real.exp (α ^ 2 * (σ : ℝ) ^ 2 / 2) := by
  have hmap : (gaussianReal 0 1).map ((σ : ℝ) * ·) = gaussianReal 0 (σ ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have hsimp : (fun z : ℝ ↦ ((σ : ℝ) * z) * Real.exp (α * ((σ : ℝ) * z))) =
      fun z : ℝ ↦ (σ : ℝ) * (z * Real.exp ((α * (σ : ℝ)) * z)) := by
    ext z; ring
  rw [hsimp, integral_const_mul, TauCeti.Probability.gaussian_x_exp_integral (α * (σ : ℝ))]
  ring

private lemma dqmRemainderSq_congr_left {α : Type*} [MeasurableSpace α]
    {P₀ P₁ Q : Measure α} (h : P₀ = P₁) (t : ℝ) (u : Lp ℝ 2 P₀) :
    dqmRemainderSq P₁ Q t (h ▸ u) = dqmRemainderSq P₀ Q t u := by
  subst h; rfl

private lemma norm_eqRec_measure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) (u : Lp ℝ 2 μ₁) : ‖h ▸ u‖ = ‖u‖ := by
  subst h; rfl

/-- **1D DQM score theorem**: the shifted 1D pair family `t ↦ pairShiftedMeasure ε t ν σ` is
differentiable in quadratic mean at `t = 0` with score `pairScore ε ν σ hv`. -/
theorem hasScoreAt_pairShiftedMeasure (ε : ℝ) (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure ν] (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) :
    HasScoreAt (fun t ↦ pairShiftedMeasure ε t ν σ) 0
      ((pairShiftedMeasure_zero ε ν σ).symm ▸ pairScore ε ν σ hv) := by
  let P₀ := pairBaseMeasure ν σ
  have hP₀_def : P₀ = ν.prod (gaussianReal 0 (σ ^ 2)) := rfl
  let s₁ := pairScore ε ν σ hv
  have hP₀_prob : IsProbabilityMeasure P₀ := isProbabilityMeasure_pairBaseMeasure ν σ
  have hP0_prob : IsProbabilityMeasure (pairShiftedMeasure ε 0 ν σ) :=
    isProbabilityMeasure_pairShiftedMeasure ε 0 ν σ
  have h0_eq : pairShiftedMeasure ε 0 ν σ = P₀ := pairShiftedMeasure_zero ε ν σ
  have hprob : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (pairShiftedMeasure ε (0 + t) ν σ) :=
    Eventually.of_forall fun t ↦ isProbabilityMeasure_pairShiftedMeasure ε (0 + t) ν σ
  refine hasScoreAt_iff.mpr ⟨hP0_prob, hprob, ?_⟩
  let c : ℝ → ℝ := fun v ↦ ε ^ 2 * v ^ 2 / (8 * (σ : ℝ) ^ 2)
  have hc_nn : ∀ v, 0 ≤ c v := fun v ↦ by dsimp [c]; positivity
  have hc_int : Integrable c ν :=
    (hv.integrable_sq.const_mul (ε ^ 2 / (8 * (σ : ℝ) ^ 2))).congr
      (ae_of_all _ fun v ↦ by dsimp [c]; ring)
  let F : ℝ → ℝ → ℝ := fun t v ↦
    2 * ((1 - Real.exp (-(t ^ 2 * c v))) / t ^ 2) -
      4 * c v * Real.exp (-(t ^ 2 * c v)) + 2 * c v
  have h_dqm_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ ^ 2 * dqmRemainderSq (pairShiftedMeasure ε 0 ν σ)
        (pairShiftedMeasure ε (0 + t) ν σ) t (h0_eq.symm ▸ s₁) =
        ∫ v, F t v ∂ν := by
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht0 : t ≠ 0 := ht_ne
    rw [zero_add]
    let Q := pairShiftedMeasure ε t ν σ
    have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_pairShiftedMeasure ε t ν σ
    have hQ_dens : Q = P₀.withDensity (fun p ↦ ENNReal.ofReal (pairLikelihoodRatio ε t σ p)) :=
      pairShiftedMeasure_eq_withDensity ε t ν hσ
    have hQ_ac : Q ≪ P₀ := hQ_dens ▸ withDensity_absolutelyContinuous _ _
    have hrn_Q : Q.rnDeriv P₀ =ᵐ[P₀] fun p ↦ ENNReal.ofReal (pairLikelihoodRatio ε t σ p) :=
      hQ_dens ▸
        Measure.rnDeriv_withDensity P₀ (measurable_pairLikelihoodRatio ε t σ).ennreal_ofReal
    have hrn_P : P₀.rnDeriv P₀ =ᵐ[P₀] 1 := Measure.rnDeriv_self P₀
    have hdqm_eq : dqmRemainderSq (pairShiftedMeasure ε 0 ν σ) Q t (h0_eq.symm ▸ s₁) =
        ∫ p, (√(pairLikelihoodRatio ε t σ p) - 1 -
          (t / 2) * pairScoreFun ε σ p) ^ 2 ∂P₀ := by
      rw [dqmRemainderSq_congr_left h0_eq.symm,
        dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl hQ_ac t s₁]
      refine integral_congr_ae ?_
      filter_upwards [hrn_Q, hrn_P, coeFn_pairScore ε ν σ hv] with p hpQ hpP hps
      rw [hpQ, hpP, hps, Pi.one_apply, ENNReal.toReal_ofReal (pairLikelihoodRatio_pos _ _ _ _).le,
        ENNReal.toReal_one, Real.sqrt_one, mul_one]
    rw [hdqm_eq]
    let r := pairLikelihoodRatio ε t σ
    have hr_meas : Measurable r := measurable_pairLikelihoodRatio ε t σ
    have hr_pos : ∀ p, 0 < r p := pairLikelihoodRatio_pos ε t σ
    have hr_lint : ∫⁻ p, ENNReal.ofReal (r p) ∂P₀ = 1 := by
      have hu : (P₀.withDensity (fun p ↦ ENNReal.ofReal (r p))) Set.univ = 1 := by
        rw [← hQ_dens]; exact measure_univ
      rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hu
    have hr_int : Integrable r P₀ := by
      refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hen : (fun p ↦ ‖r p‖ₑ) = fun p ↦ ENNReal.ofReal (r p) := by
        ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hr_pos p)]
      rw [hen, hr_lint]
      exact ENNReal.one_lt_top
    have hr_integral : ∫ p, r p ∂P₀ = 1 := by
      have htoReal : (fun p ↦ (ENNReal.ofReal (r p)).toReal) = r := by
        ext p; exact ENNReal.toReal_ofReal (hr_pos p).le
      rw [← htoReal, integral_toReal hr_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hr_lint, ENNReal.toReal_one]
    have hsr_int : Integrable (fun p ↦ √(r p)) P₀ := by
      refine ((hr_int.add (integrable_const 1)).div_const 2).mono'
        (Real.continuous_sqrt.measurable.comp hr_meas).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hle : √(r p) ≤ (r p + 1) / 2 := by
        nlinarith [sq_nonneg (√(r p) - 1), Real.sq_sqrt (hr_pos p).le]
      exact hle
    have hs_lp : MemLp (pairScoreFun ε σ) 2 P₀ := memLp_pairScoreFun ε ν σ hv
    have hsr_s_int : Integrable (fun p ↦ √(r p) * pairScoreFun ε σ p) P₀ := by
      refine ((hr_int.add hs_lp.integrable_sq).div_const 2).mono'
        ((Real.continuous_sqrt.measurable.comp hr_meas).mul
          (measurable_pairScoreFun ε σ)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hle : √(r p) * |pairScoreFun ε σ p| ≤ (r p + pairScoreFun ε σ p ^ 2) / 2 := by
        nlinarith [sq_nonneg (√(r p) - |pairScoreFun ε σ p|),
          Real.sq_sqrt (hr_pos p).le, sq_abs (pairScoreFun ε σ p)]
      exact hle
    have hs_int : Integrable (pairScoreFun ε σ) P₀ := hs_lp.integrable one_le_two
    have hs2_int : Integrable (fun p ↦ pairScoreFun ε σ p ^ 2) P₀ := hs_lp.integrable_sq
    have hs_integral : ∫ p, pairScoreFun ε σ p ∂P₀ = 0 := by
      simp_rw [pairScoreFun_def]
      rw [integral_const_mul, hP₀_def, integral_prod_mul (fun v : ℝ ↦ v) (fun e : ℝ ↦ e),
        integral_id_gaussianReal, mul_zero, mul_zero]
    have hs2_integral : ∫ p, pairScoreFun ε σ p ^ 2 ∂P₀ = ε ^ 2 / (σ : ℝ) ^ 2 := by
      have heq : ∫ p, pairScoreFun ε σ p ^ 2 ∂P₀ = ‖s₁‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq s₁]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_pairScore ε ν σ hv] with p hp
        rw [hp, Real.norm_eq_abs, sq_abs]
      rw [heq, norm_sq_pairScore ε ν hσ hv hv2]
    have hsr_pt : ∀ v e : ℝ, √(r (v, e)) =
        Real.exp (-(t * ε * v / (2 * (σ : ℝ) ^ 2)) ^ 2 * (σ : ℝ) ^ 2) *
          Real.exp ((t * ε * v / (2 * (σ : ℝ) ^ 2)) * e) := fun v e ↦ by
      rw [Real.sqrt_eq_iff_eq_sq (hr_pos (v, e)).le (by positivity), mul_pow,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      dsimp only [r, pairLikelihoodRatio]
      congr 1; field_simp [hσ.ne']; ring
    have hsr_eval : ∫ p, √(r p) ∂P₀ = ∫ v, Real.exp (-(t ^ 2 * c v)) ∂ν := by
      rw [hP₀_def, integral_prod _ hsr_int]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      let α : ℝ := t * ε * v / (2 * (σ : ℝ) ^ 2)
      simp_rw [hsr_pt v]
      rw [integral_const_mul]
      have hmgf : ∫ e : ℝ, Real.exp (α * e) ∂(gaussianReal 0 (σ ^ 2)) =
          Real.exp (α ^ 2 * (σ : ℝ) ^ 2 / 2) := by
        have hm := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := σ ^ 2)) α
        simpa [ProbabilityTheory.mgf, zero_mul, zero_add, mul_comm α, mul_comm ((σ : ℝ) ^ 2)]
          using hm
      rw [hmgf, ← Real.exp_add]
      congr 1; dsimp only [α, c]; field_simp [hσ.ne']; ring
    have hsr_s_eval : ∫ p, √(r p) * pairScoreFun ε σ p ∂P₀ =
        ∫ v, (4 * t * c v) * Real.exp (-(t ^ 2 * c v)) ∂ν := by
      rw [hP₀_def, integral_prod _ hsr_s_int]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      let α : ℝ := t * ε * v / (2 * (σ : ℝ) ^ 2)
      have hpt : (fun e : ℝ ↦ √(r (v, e)) * pairScoreFun ε σ (v, e)) =
          fun e ↦ ((ε / (σ : ℝ) ^ 2) * v * Real.exp (-α ^ 2 * (σ : ℝ) ^ 2)) *
            (e * Real.exp (α * e)) := by
        ext e; rw [hsr_pt v e, pairScoreFun_def]; ring
      rw [hpt, integral_const_mul, gaussianReal_x_exp_integral α σ]
      have hexp : Real.exp (-α ^ 2 * (σ : ℝ) ^ 2) * Real.exp (α ^ 2 * (σ : ℝ) ^ 2 / 2) =
          Real.exp (-(t ^ 2 * c v)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α, c]; field_simp [hσ.ne']; ring
      calc
        ε / (σ : ℝ) ^ 2 * v * Real.exp (-α ^ 2 * (σ : ℝ) ^ 2) *
            (α * (σ : ℝ) ^ 2 * Real.exp (α ^ 2 * (σ : ℝ) ^ 2 / 2))
            = (ε / (σ : ℝ) ^ 2 * v * (α * (σ : ℝ) ^ 2)) *
                (Real.exp (-α ^ 2 * (σ : ℝ) ^ 2) * Real.exp (α ^ 2 * (σ : ℝ) ^ 2 / 2)) := by ring
        _ = 4 * t * c v * Real.exp (-(t ^ 2 * c v)) := by
              rw [hexp]; dsimp only [α, c]; field_simp [hσ.ne']; ring
    have hexpand : (fun p : ℝ × ℝ ↦ (√(r p) - 1 - (t / 2) * pairScoreFun ε σ p) ^ 2) =
        fun p ↦ (r p + 1 + (t ^ 2 / 4) * pairScoreFun ε σ p ^ 2) -
          (2 * √(r p) + t * (√(r p) * pairScoreFun ε σ p) - t * pairScoreFun ε σ p) := by
      ext p; have hsq : √(r p) ^ 2 = r p := Real.sq_sqrt (hr_pos p).le
      ring_nf; rw [hsq]; ring
    have hint_r1 : Integrable (fun p ↦ r p + 1) P₀ := hr_int.add (integrable_const 1)
    have hint_s2 : Integrable (fun p ↦ (t ^ 2 / 4) * pairScoreFun ε σ p ^ 2) P₀ :=
      hs2_int.const_mul _
    have hint_2sr : Integrable (fun p ↦ 2 * √(r p)) P₀ := hsr_int.const_mul 2
    have hint_tsrs : Integrable (fun p ↦ t * (√(r p) * pairScoreFun ε σ p)) P₀ :=
      hsr_s_int.const_mul t
    have hint_2sr_tsrs : Integrable
        (fun p ↦ 2 * √(r p) + t * (√(r p) * pairScoreFun ε σ p)) P₀ :=
      hint_2sr.add hint_tsrs
    have hint_ts : Integrable (fun p ↦ t * pairScoreFun ε σ p) P₀ := hs_int.const_mul t
    have hint_lhs : Integrable (fun p ↦ r p + 1 + (t ^ 2 / 4) * pairScoreFun ε σ p ^ 2) P₀ :=
      hint_r1.add hint_s2
    have hint_rhs : Integrable
        (fun p ↦ 2 * √(r p) + t * (√(r p) * pairScoreFun ε σ p) - t * pairScoreFun ε σ p) P₀ :=
      hint_2sr_tsrs.sub hint_ts
    rw [hexpand, integral_sub hint_lhs hint_rhs,
      integral_add hint_r1 hint_s2, integral_add hr_int (integrable_const 1),
      integral_sub hint_2sr_tsrs hint_ts, integral_add hint_2sr hint_tsrs,
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hr_integral, hs2_integral, hsr_eval, hsr_s_eval, hs_integral, mul_zero, sub_zero]
    have hc_eval : ∫ v, c v ∂ν = ε ^ 2 / (8 * (σ : ℝ) ^ 2) := by
      dsimp only [c]; rw [integral_div, integral_const_mul, hv2, mul_one]
    have hconst2 : (2 : ℝ) = ∫ _, (2 : ℝ) ∂ν := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hterm3 : (t ^ 2 / 4) * (ε ^ 2 / (σ : ℝ) ^ 2) = ∫ v, 2 * t ^ 2 * c v ∂ν := by
      rw [integral_const_mul, hc_eval]; field_simp [hσ.ne']; ring
    have hexp_int : Integrable (fun v ↦ Real.exp (-(t ^ 2 * c v))) ν :=
      (integrable_const (1 : ℝ)).mono'
        (by fun_prop : Continuous fun v ↦ Real.exp (-(t ^ 2 * c v))).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg (sq_nonneg t) (hc_nn v)))
    have hcexp_int : Integrable (fun v ↦ c v * Real.exp (-(t ^ 2 * c v))) ν :=
      hc_int.mono' ((by fun_prop : Continuous c).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn v),
            abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right (hc_nn v)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg t) (hc_nn v)))))
    have hi_2 : Integrable (fun _ : ℝ ↦ (2 : ℝ)) ν := integrable_const 2
    have hi_2exp : Integrable (fun v ↦ 2 * Real.exp (-(t ^ 2 * c v))) ν := hexp_int.const_mul 2
    have hi_4cexp : Integrable (fun v ↦ t * (4 * t * c v * Real.exp (-(t ^ 2 * c v)))) ν :=
      (hcexp_int.const_mul (t * (4 * t))).congr (ae_of_all _ fun v ↦ by ring)
    have hi_2tc : Integrable (fun v ↦ 2 * t ^ 2 * c v) ν := hc_int.const_mul _
    have hi_lhs : Integrable (fun v ↦ 2 + 2 * t ^ 2 * c v) ν := hi_2.add hi_2tc
    have hi_rhs : Integrable (fun v ↦
        2 * Real.exp (-(t ^ 2 * c v)) + t * (4 * t * c v * Real.exp (-(t ^ 2 * c v)))) ν :=
      hi_2exp.add hi_4cexp
    have hcomb : 1 + 1 + (t ^ 2 / 4) * (ε ^ 2 / (σ : ℝ) ^ 2) -
        (2 * ∫ v, Real.exp (-(t ^ 2 * c v)) ∂ν +
          t * ∫ v, (4 * t * c v) * Real.exp (-(t ^ 2 * c v)) ∂ν) =
        ∫ v, (2 * (1 - Real.exp (-(t ^ 2 * c v))) -
          4 * t ^ 2 * c v * Real.exp (-(t ^ 2 * c v)) + 2 * t ^ 2 * c v) ∂ν := by
      rw [show (1 : ℝ) + 1 = 2 by ring, hterm3]
      conv_lhs => arg 1; arg 1; rw [hconst2]
      rw [← integral_const_mul 2 (fun v ↦ Real.exp (-(t ^ 2 * c v))),
        ← integral_const_mul t (fun v ↦ (4 * t * c v) * Real.exp (-(t ^ 2 * c v))),
        ← integral_add hi_2 hi_2tc, ← integral_add hi_2exp hi_4cexp,
        ← integral_sub hi_lhs hi_rhs]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
    rw [hcomb, ← integral_const_mul (t⁻¹ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [F]; field_simp [ht0]
  have hlim_int : Tendsto (fun t ↦ ∫ v, F t v ∂ν) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂ν := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ 8 * c v)
      (Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable) ?_
      (hc_int.const_mul 8) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht_ne
      refine ae_of_all _ fun v ↦ ?_
      have h1_le : 1 - Real.exp (-(t ^ 2 * c v)) ≤ t ^ 2 * c v := by
        linarith [Real.add_one_le_exp (-(t ^ 2 * c v))]
      have h0_le : 0 ≤ 1 - Real.exp (-(t ^ 2 * c v)) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (sq_nonneg t) (hc_nn v))
      have hterm1 : ‖2 * ((1 - Real.exp (-(t ^ 2 * c v))) / t ^ 2)‖ ≤ 2 * c v := by
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (div_nonneg h0_le (sq_nonneg t)))]
        have hdiv : (1 - Real.exp (-(t ^ 2 * c v))) / t ^ 2 ≤ c v := by
          rw [div_le_iff₀ (sq_pos_of_ne_zero ht_ne)]; linarith
        linarith
      have hterm2 : ‖4 * c v * Real.exp (-(t ^ 2 * c v))‖ ≤ 4 * c v := by
        rw [Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (hc_nn v)) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (hc_nn v))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg t) (hc_nn v))))
      have hterm3 : ‖2 * c v‖ = 2 * c v :=
        Real.norm_of_nonneg (mul_nonneg (by norm_num) (hc_nn v))
      dsimp only [F]
      refine le_trans (norm_add_le _ _) ?_
      linarith [norm_sub_le (2 * ((1 - Real.exp (-(t ^ 2 * c v))) / t ^ 2))
        (4 * c v * Real.exp (-(t ^ 2 * c v)))]
    · refine ae_of_all _ fun v ↦ ?_
      dsimp only [F]
      by_cases hcv : c v = 0
      · simp only [hcv, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_div, zero_mul, add_zero]
        exact tendsto_const_nhds
      · have hexp_lim : Tendsto (fun w : ℝ ↦ w⁻¹ * (Real.exp w - 1)) (𝓝[≠] 0) (𝓝 1) := by
          simpa only [zero_add, Real.exp_zero, smul_eq_mul] using
            (Real.hasDerivAt_exp 0).tendsto_slope_zero
        have hmap_w : Tendsto (fun t : ℝ ↦ -(t ^ 2 * c v)) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa only [zero_pow two_ne_zero, zero_mul, neg_zero] using
              ((by fun_prop : Continuous fun t : ℝ ↦ -(t ^ 2 * c v)).tendsto 0).mono_left
                nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ht) hcv)
        have hslope : Tendsto (fun t ↦ (1 - Real.exp (-(t ^ 2 * c v))) / t ^ 2)
            (𝓝[≠] 0) (𝓝 (c v)) := by
          have hc_lim := (hexp_lim.comp hmap_w).mul_const (c v)
          rw [one_mul] at hc_lim
          refine hc_lim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          dsimp only [Function.comp_apply]; field_simp [ht, hcv]; ring
        have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 * c v))) (𝓝[≠] 0) (𝓝 1) := by
          simpa only [zero_pow two_ne_zero, zero_mul, neg_zero, Real.exp_zero] using
            ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 * c v))).tendsto 0).mono_left
              nhdsWithin_le_nhds
        have hall := ((hslope.const_mul 2).sub (hexp0.const_mul (4 * c v))).add
          (tendsto_const_nhds (x := 2 * c v))
        rwa [show 2 * c v - 4 * c v * 1 + 2 * c v = 0 by ring] at hall
  exact hlim_int.congr' (h_dqm_eq.mono fun _ h ↦ h.symm)

theorem fisherInfo_pairShiftedMeasure (ε : ℝ) (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure ν] (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) :
    fisherInfo (fun t ↦ pairShiftedMeasure ε t ν σ) 0 =
      ENNReal.ofReal (ε ^ 2 / (σ : ℝ) ^ 2) := by
  rw [(hasScoreAt_pairShiftedMeasure ε ν hσ hv hv2).fisherInfo_eq,
    norm_eqRec_measure (pairShiftedMeasure_zero ε ν σ).symm (pairScore ε ν σ hv),
    norm_sq_pairScore ε ν hσ hv hv2]

end PairDQM

/-! ### 2. Closed-Loop Fisher Information and Cramér–Rao Bound (`prop:scaling`, `eq:crlb`) -/

section ClosedLoopCramerRao

/-- Shifted latent measure `(x₀, v, e) ↦ (x₀, v, fun k ↦ e k + t * ε * v k)` under
`scalarLatentMeasure N μ₀ ν σ`. -/
def shiftedNoiseMeasure (t ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    Measure (ScalarLatent N) :=
  (scalarLatentMeasure N μ₀ ν σ).map
    (fun ω : ScalarLatent N ↦ (ω.1, ω.2.1, fun k ↦ ω.2.2 k + t * ε * ω.2.1 k))

lemma shiftedNoiseMeasure_def (t ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) (σ : NNReal) :
    shiftedNoiseMeasure t ε N μ₀ ν σ =
      (scalarLatentMeasure N μ₀ ν σ).map
        (fun ω : ScalarLatent N ↦ (ω.1, ω.2.1, fun k ↦ ω.2.2 k + t * ε * ω.2.1 k)) := by rfl

private def latentUnpackEquiv (N : ℕ) :
    ℝ × (Fin N → ℝ × ℝ) ≃ᵐ ScalarLatent N :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N))

private lemma pi_pairShiftedMeasure_eq_map (ε t : ℝ) (N : ℕ) (ν : Measure ℝ) (σ : NNReal)
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin N ↦ pairShiftedMeasure ε t ν σ) =
      (Measure.pi fun _ : Fin N ↦ pairBaseMeasure ν σ).map
        (fun (w : Fin N → ℝ × ℝ) (k : Fin N) ↦ ((w k).1, (w k).2 + t * ε * (w k).1)) := by
  have : IsProbabilityMeasure (pairBaseMeasure ν σ) := isProbabilityMeasure_pairBaseMeasure ν σ
  have : IsProbabilityMeasure (pairShiftedMeasure ε t ν σ) :=
    isProbabilityMeasure_pairShiftedMeasure ε t ν σ
  have hsf : ∀ _ : Fin N, SigmaFinite ((pairBaseMeasure ν σ).map
      (fun p : ℝ × ℝ ↦ (p.1, p.2 + t * ε * p.1))) := fun _ ↦ by
    change SigmaFinite (pairShiftedMeasure ε t ν σ); infer_instance
  symm; simp_rw [pairShiftedMeasure_def]
  exact Measure.pi_map_pi (f := fun (_ : Fin N) (p : ℝ × ℝ) ↦ (p.1, p.2 + t * ε * p.1))
    fun _ ↦ (by fun_prop : Measurable _).aemeasurable

private lemma pi_pairBaseMeasure_eq_map (N : ℕ) (ν : Measure ℝ) (σ : NNReal)
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin N ↦ pairBaseMeasure ν σ) =
      ((Measure.pi fun _ : Fin N ↦ ν).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (σ ^ 2))).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm :=
  ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
    (fun _ ↦ ν) (fun _ ↦ gaussianReal 0 (σ ^ 2))).symm).map_eq.symm

private lemma shiftedNoiseMeasure_eq_map_unpack (t ε : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure ν] :
    (μ₀.prod (Measure.pi fun _ : Fin N ↦ pairShiftedMeasure ε t ν σ)).map
      (latentUnpackEquiv N) = shiftedNoiseMeasure t ε N μ₀ ν σ := by
  have : IsProbabilityMeasure (pairBaseMeasure ν σ) := isProbabilityMeasure_pairBaseMeasure ν σ
  have h1 : μ₀.prod (Measure.pi fun _ : Fin N ↦ pairShiftedMeasure ε t ν σ) =
      (μ₀.prod (Measure.pi fun _ : Fin N ↦ pairBaseMeasure ν σ)).map
        (Prod.map id (fun (w : Fin N → ℝ × ℝ) (k : Fin N) ↦
          ((w k).1, (w k).2 + t * ε * (w k).1))) := by
    rw [pi_pairShiftedMeasure_eq_map, ← Measure.map_id (μ := μ₀),
      Measure.map_prod_map μ₀ _ measurable_id (by fun_prop), Measure.map_id]
  have h2 : μ₀.prod (Measure.pi fun _ : Fin N ↦ pairBaseMeasure ν σ) =
      (scalarLatentMeasure N μ₀ ν σ).map (latentUnpackEquiv N).symm := by
    rw [pi_pairBaseMeasure_eq_map, ← Measure.map_id (μ := μ₀),
      Measure.map_prod_map μ₀ _ measurable_id (by fun_prop), Measure.map_id,
      scalarLatentMeasure_def]
    rfl
  rw [h1, h2, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), shiftedNoiseMeasure_def]
  exact congrArg (fun f ↦ (scalarLatentMeasure N μ₀ ν σ).map f) (funext fun _ ↦ rfl)

private lemma exists_hasScoreAt_congr {Ω : Type*} [MeasurableSpace Ω] {P Q : ℝ → Measure Ω}
    (h : P = Q) {θ : ℝ} (hP : ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u) :
    ∃ u : Lp ℝ 2 (Q θ), HasScoreAt Q θ u := by
  subst h; exact hP

theorem hasScoreAt_shiftedNoiseMeasure (ε : ℝ) (N : ℕ) (μ₀ ν : Measure ℝ) {σ : NNReal}
    (hσ : 0 < σ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) :
    ∃ u : Lp ℝ 2 (shiftedNoiseMeasure 0 ε N μ₀ ν σ),
      HasScoreAt (fun t ↦ shiftedNoiseMeasure t ε N μ₀ ν σ) 0 u ∧
        fisherInfo (fun t ↦ shiftedNoiseMeasure t ε N μ₀ ν σ) 0 =
          ENNReal.ofReal ((N : ℝ) * ε ^ 2 / (σ : ℝ) ^ 2) := by
  have hpair := hasScoreAt_pairShiftedMeasure ε ν hσ hv hv2
  have hpi := hpair.pi (ι := Fin N)
  have hconst := HasScoreAt.const μ₀ 0
  have heq : (fun t ↦ (μ₀.prod (Measure.pi fun _ : Fin N ↦ pairShiftedMeasure ε t ν σ)).map
      (latentUnpackEquiv N)) = fun t ↦ shiftedNoiseMeasure t ε N μ₀ ν σ :=
    funext fun t ↦ shiftedNoiseMeasure_eq_map_unpack t ε N μ₀ ν σ
  obtain ⟨u, hu⟩ := exists_hasScoreAt_congr heq
    ⟨_, (hconst.prod hpi).map_measurableEquiv (latentUnpackEquiv N)⟩
  refine ⟨u, hu, ?_⟩
  rw [← heq, fisherInfo_map_measurableEquiv, hconst.fisherInfo_prod hpi, fisherInfo_const,
    zero_add, hpair.fisherInfo_pi (ι := Fin N), fisherInfo_pairShiftedMeasure ε ν hσ hv hv2,
    Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  congr 1; ring

private lemma hasScoreAt_sub_const {Ω : Type*} [MeasurableSpace Ω] {P Q : ℝ → Measure Ω}
    {u : Lp ℝ 2 (P 0)} (hP : HasScoreAt P 0 u) (b₀ : ℝ) (hPQ : (fun b ↦ P (b - b₀)) = Q) :
    ∃ v : Lp ℝ 2 (Q b₀), HasScoreAt Q b₀ v := by
  subst hPQ
  have h0 : ∃ v : Lp ℝ 2 (P (b₀ - b₀)), HasScoreAt P (b₀ - b₀) v := by
    rw [sub_self]; exact ⟨u, hP⟩
  obtain ⟨v, hv⟩ := h0
  exact ⟨_, hv.comp_hasDerivAt (φ := fun b : ℝ ↦ b - b₀) ((hasDerivAt_id' b₀).sub_const b₀)⟩

private lemma fisherInfo_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {u : Lp ℝ 2 (P 0)} (hP : HasScoreAt P 0 u) (b₀ : ℝ) :
    fisherInfo (fun b ↦ P (b - b₀)) b₀ = fisherInfo P 0 := by
  have h0 : ∃ v : Lp ℝ 2 (P (b₀ - b₀)), HasScoreAt P (b₀ - b₀) v := by
    rw [sub_self]; exact ⟨u, hP⟩
  obtain ⟨v, hv⟩ := h0
  have hc := hv.fisherInfo_comp_hasDerivAt (φ := fun b : ℝ ↦ b - b₀)
    ((hasDerivAt_id' b₀).sub_const b₀)
  rw [one_pow, ENNReal.ofReal_one, one_mul, sub_self] at hc
  exact hc

theorem scalarConfoundedLaw_add_eq_map (a_cl κ ε : ℝ) (hε : ε ≠ 0) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) (b₀ t : ℝ) :
    scalarConfoundedLaw a_cl κ ε N μ₀ ν σ (b₀ + t) =
      (shiftedNoiseMeasure t ε N μ₀ ν σ).map
        (scalarTrajectoryEquiv (a_cl - κ * b₀) b₀ κ ε hε N) := by
  rw [scalarConfoundedLaw_def, scalarTrajLaw_def, shiftedNoiseMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext ω : 1
  dsimp only [Function.comp_apply]
  rw [scalarTrajectoryEquiv_apply]
  have ha : a_cl - κ * (b₀ + t) = (a_cl - κ * b₀) - κ * t := by ring
  rw [ha]
  exact scalarTrajectory_confound_shift (a_cl - κ * b₀) b₀ κ ε t N ω.1 ω.2.1 ω.2.2

/-- Quadratic-mean differentiability (`HasScoreAt`) of the confounded trajectory law
`b ↦ scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b` at every `b₀ : ℝ` when `ε ≠ 0` and `0 < σ`. -/
theorem hasScoreAt_scalarConfoundedLaw (a_cl κ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (N : ℕ)
    (μ₀ ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) (b₀ : ℝ) :
    ∃ u : Lp ℝ 2 (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b₀),
      HasScoreAt (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ) b₀ u := by
  obtain ⟨u₀, hu₀, -⟩ := hasScoreAt_shiftedNoiseMeasure ε N μ₀ ν hσ hv hv2
  let e := scalarTrajectoryEquiv (a_cl - κ * b₀) b₀ κ ε hε N
  refine hasScoreAt_sub_const (hu₀.map_measurableEquiv e) b₀ ?_
  ext b : 1
  have hadd := scalarConfoundedLaw_add_eq_map a_cl κ ε hε N μ₀ ν σ b₀ (b - b₀)
  rw [add_sub_cancel] at hadd; exact hadd.symm

/-- **Fisher information scaling**: in the scalar model with Gaussian transition noise
`N(0, σ²)` (`0 < σ`), unit-variance dither `E[v²] = 1`, and nonzero dither amplitude `ε ≠ 0`,
the Fisher information for `b` along the confounded curve is `N * ε^2 / σ^2`. -/
theorem fisherInfo_scalarConfoundedLaw (a_cl κ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (N : ℕ)
    (μ₀ ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) (b₀ : ℝ) :
    fisherInfo (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ) b₀ =
      ENNReal.ofReal ((N : ℝ) * ε ^ 2 / (σ : ℝ) ^ 2) := by
  obtain ⟨u₀, hu₀, hfi⟩ := hasScoreAt_shiftedNoiseMeasure ε N μ₀ ν hσ hv hv2
  let e := scalarTrajectoryEquiv (a_cl - κ * b₀) b₀ κ ε hε N
  have hcomp := fisherInfo_sub_const (hu₀.map_measurableEquiv e) b₀
  have hfam : (fun b : ℝ ↦ (shiftedNoiseMeasure (b - b₀) ε N μ₀ ν σ).map e) =
      scalarConfoundedLaw a_cl κ ε N μ₀ ν σ := by
    ext b : 1
    have hadd := scalarConfoundedLaw_add_eq_map a_cl κ ε hε N μ₀ ν σ b₀ (b - b₀)
    rw [add_sub_cancel] at hadd; exact hadd.symm
  rw [hfam, fisherInfo_map_measurableEquiv, hfi] at hcomp; exact hcomp

/-- At `ε = 0`, the confounded law is constant in `b`, so its Fisher information vanishes. -/
theorem fisherInfo_scalarConfoundedLaw_dither_zero (a_cl κ : ℝ) (N : ℕ)
    (μ₀ ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (b₀ : ℝ) :
    fisherInfo (scalarConfoundedLaw a_cl κ 0 N μ₀ ν σ) b₀ = 0 := by
  have hconst : scalarConfoundedLaw a_cl κ 0 N μ₀ ν σ =
      fun _ ↦ scalarConfoundedLaw a_cl κ 0 N μ₀ ν σ 0 := by
    ext b : 1
    rw [scalarConfoundedLaw_def, scalarConfoundedLaw_def, mul_zero, sub_zero]
    have h := scalarTrajLaw_eq_of_dither_zero a_cl 0 b κ N μ₀ ν σ
    simpa only [zero_sub, mul_neg, ← sub_eq_add_neg] using h
  have : IsProbabilityMeasure (scalarConfoundedLaw a_cl κ 0 N μ₀ ν σ 0) :=
    isProbabilityMeasure_scalarConfoundedLaw a_cl κ 0 N μ₀ ν σ 0
  rw [hconst, fisherInfo_const]

/-- **Cramér–Rao lower bound along the confounding curve**: for `0 < σ`, `ε ≠ 0`, any
locally unbiased estimator `bHat_est` of `b` along `scalarConfoundedLaw a_cl κ ε N μ₀ ν σ` around
`b₀` has variance at least `σ^2 / (N * ε^2)`. -/
theorem prop_scaling_crlb (a_cl κ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (N : ℕ)
    (μ₀ ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) (b₀ : ℝ)
    {bHat_est : (Fin (N + 1) → ℝ) × (Fin N → ℝ) → ℝ}
    (hT_meas : Measurable bHat_est)
    (hT_lp : ∀ᶠ b in 𝓝 b₀, MemLp bHat_est 2 (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b))
    (hT_cont : ContinuousAt
      (fun b ↦ ∫ ω, bHat_est ω ^ 2 ∂(scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b)) b₀)
    (hunb : ∀ᶠ b in 𝓝 b₀,
      ∫ ω, bHat_est ω ∂(scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b) = b) :
    (σ : ℝ) ^ 2 / ((N : ℝ) * ε ^ 2) ≤
      ProbabilityTheory.variance bHat_est (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b₀) := by
  obtain ⟨u, hu⟩ := hasScoreAt_scalarConfoundedLaw a_cl κ hε N μ₀ ν hσ hv hv2 b₀
  have hcrlb := hu.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  have hfi : (fisherInfo (scalarConfoundedLaw a_cl κ ε N μ₀ ν σ) b₀).toReal =
      (N : ℝ) * ε ^ 2 / (σ : ℝ) ^ 2 := by
    rw [fisherInfo_scalarConfoundedLaw a_cl κ hε N μ₀ ν hσ hv hv2 b₀,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hfi, one_div_div] at hcrlb; exact hcrlb

/-- **Two-parameter unbiased Cramér–Rao lower bound**: any estimator `bHat_est` unbiased over
`(a', b')` near `(a, b)` in the full scalar model `scalarTrajLaw` satisfies
`σ^2 / (N * ε^2) ≤ variance bHat_est (scalarTrajLaw a b κ ε N μ₀ ν σ)`. -/
theorem prop_scaling_crlb_unbiased (a b κ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (N : ℕ)
    (μ₀ ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1)
    {bHat_est : (Fin (N + 1) → ℝ) × (Fin N → ℝ) → ℝ}
    (hT_meas : Measurable bHat_est)
    (hT_lp : ∀ a' b', MemLp bHat_est 2 (scalarTrajLaw a' b' κ ε N μ₀ ν σ))
    (hT_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∫ ω, bHat_est ω ^ 2 ∂(scalarTrajLaw p.1 p.2 κ ε N μ₀ ν σ)) (a, b))
    (hunb : ∀ a' b', ∫ ω, bHat_est ω ∂(scalarTrajLaw a' b' κ ε N μ₀ ν σ) = b') :
    (σ : ℝ) ^ 2 / ((N : ℝ) * ε ^ 2) ≤
      ProbabilityTheory.variance bHat_est (scalarTrajLaw a b κ ε N μ₀ ν σ) := by
  let a_cl : ℝ := a + κ * b
  have hcurve_cont : Continuous (fun b' : ℝ ↦ (a_cl - κ * b', b')) := by fun_prop
  have hcurve_at : (a_cl - κ * b, b) = (a, b) := by dsimp [a_cl]; ring_nf
  have hcont_b : ContinuousAt
      (fun b' ↦ ∫ ω, bHat_est ω ^ 2 ∂(scalarConfoundedLaw a_cl κ ε N μ₀ ν σ b')) b := by
    rw [← hcurve_at] at hT_cont
    simpa only [Function.comp_def, scalarConfoundedLaw_def] using
      hT_cont.comp (f := fun b' : ℝ ↦ (a_cl - κ * b', b')) (hcurve_cont.continuousAt (x := b))
  have hres := prop_scaling_crlb a_cl κ hε N μ₀ ν hσ hv hv2 b hT_meas
    (Eventually.of_forall fun b' ↦ by
      rw [scalarConfoundedLaw_def]; exact hT_lp (a_cl - κ * b') b')
    hcont_b
    (Eventually.of_forall fun b' ↦ by
      rw [scalarConfoundedLaw_def]; exact hunb (a_cl - κ * b') b')
  rwa [scalarConfoundedLaw_self] at hres

end ClosedLoopCramerRao

/-! ### 3. Conditional-on-$x$ Dither Model (`condFixedXLaw`, `prop:scaling`) -/

section ConditionalFixedX

/-- Conditional-on-`x` model observing `(u_k, y_k)` with `u_k = κ x_k + ε v_k` and
`y_k = (a_cl - κ b) x_k + b u_k + e_k = a_cl x_k + b ε v_k + e_k`, where `a_cl = a + κ b`
profiles out the confounded autonomous parameter `a`. -/
def condFixedXLaw (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (ν : Measure ℝ) (σ : NNReal)
    (b : ℝ) : Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
  ((Measure.pi fun _ : Fin N ↦ ν).prod
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (σ ^ 2))).map
    (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      (fun k ↦ κ * x k + ε * p.1 k,
        fun k ↦ (a_cl - κ * b) * x k + b * (κ * x k + ε * p.1 k) + p.2 k))

lemma condFixedXLaw_def (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (ν : Measure ℝ) (σ : NNReal)
    (b : ℝ) :
    condFixedXLaw N x a_cl κ ε ν σ b =
      ((Measure.pi fun _ : Fin N ↦ ν).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (σ ^ 2))).map
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
          (fun k ↦ κ * x k + ε * p.1 k,
            fun k ↦ (a_cl - κ * b) * x k + b * (κ * x k + ε * p.1 k) + p.2 k)) := by rfl

theorem isProbabilityMeasure_condFixedXLaw (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ)
    (ν : Measure ℝ) (σ : NNReal) (b : ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (condFixedXLaw N x a_cl κ ε ν σ b) := by
  rw [condFixedXLaw_def]; exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- At `ε = 0`, the conditional-on-`x` observation law is independent of `b`. -/
theorem condFixedXLaw_eq_of_dither_zero (N : ℕ) (x : Fin N → ℝ) (a_cl κ : ℝ)
    (ν : Measure ℝ) (σ : NNReal) (b b' : ℝ) :
    condFixedXLaw N x a_cl κ 0 ν σ b = condFixedXLaw N x a_cl κ 0 ν σ b' := by
  rw [condFixedXLaw_def, condFixedXLaw_def]
  congr 1; ext p : 1
  refine Prod.ext (by ext k; ring) (by ext k; ring)

private def condFixedXEquiv (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (hε : ε ≠ 0)
    (b₀ : ℝ) : (Fin N → ℝ × ℝ) ≃ᵐ ((Fin N → ℝ) × (Fin N → ℝ)) :=
  let e_arr := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
  let toF : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) := fun p ↦
    (fun k ↦ κ * x k + ε * p.1 k, fun k ↦ a_cl * x k + b₀ * ε * p.1 k + p.2 k)
  let invF : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) := fun q ↦
    (fun k ↦ (q.1 k - κ * x k) / ε, fun k ↦ q.2 k - a_cl * x k - b₀ * (q.1 k - κ * x k))
  let e_aff : ((Fin N → ℝ) × (Fin N → ℝ)) ≃ᵐ ((Fin N → ℝ) × (Fin N → ℝ)) :=
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun ⟨v, e⟩ ↦ Prod.ext
            (by ext k; dsimp only [invF, toF]; field_simp [hε]; ring)
            (by ext k; dsimp only [invF, toF]; ring)
          right_inv := fun ⟨u, y⟩ ↦ Prod.ext
            (by ext k; dsimp only [invF, toF]; field_simp [hε]; ring)
            (by ext k; dsimp only [invF, toF]; field_simp [hε]; ring) }
      measurable_toFun := ((continuous_pi fun k ↦ by fun_prop).prodMk
        (continuous_pi fun k ↦ by fun_prop)).measurable
      measurable_invFun := ((continuous_pi fun k ↦ by fun_prop).prodMk
        (continuous_pi fun k ↦ by fun_prop)).measurable }
  e_arr.trans e_aff

private lemma condFixedXEquiv_apply (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (hε : ε ≠ 0)
    (b₀ : ℝ) (w : Fin N → ℝ × ℝ) :
    condFixedXEquiv N x a_cl κ ε hε b₀ w =
      (fun k ↦ κ * x k + ε * (w k).1, fun k ↦ a_cl * x k + b₀ * ε * (w k).1 + (w k).2) := by rfl

private lemma condFixedXLaw_add_eq_map (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (hε : ε ≠ 0)
    (ν : Measure ℝ) (σ : NNReal) (b₀ t : ℝ) [IsProbabilityMeasure ν] :
    condFixedXLaw N x a_cl κ ε ν σ (b₀ + t) =
      (Measure.pi fun _ : Fin N ↦ pairShiftedMeasure ε t ν σ).map
        (condFixedXEquiv N x a_cl κ ε hε b₀) := by
  rw [pi_pairShiftedMeasure_eq_map ε t N ν σ, pi_pairBaseMeasure_eq_map N ν σ,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), condFixedXLaw_def]
  congr 1; ext p : 1
  dsimp only [Function.comp_apply]
  rw [condFixedXEquiv_apply]
  refine Prod.ext (by ext k; rfl) (by
    ext k
    change (a_cl - κ * (b₀ + t)) * x k + (b₀ + t) * (κ * x k + ε * p.1 k) + p.2 k =
      a_cl * x k + b₀ * ε * p.1 k + (p.2 k + t * ε * p.1 k)
    ring)

theorem hasScoreAt_condFixedXLaw (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (hε : ε ≠ 0)
    (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ) [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) (b₀ : ℝ) :
    ∃ u : Lp ℝ 2 (condFixedXLaw N x a_cl κ ε ν σ b₀),
      HasScoreAt (condFixedXLaw N x a_cl κ ε ν σ) b₀ u := by
  have hpi := (hasScoreAt_pairShiftedMeasure ε ν hσ hv hv2).pi (ι := Fin N)
  let e := condFixedXEquiv N x a_cl κ ε hε b₀
  refine hasScoreAt_sub_const (hpi.map_measurableEquiv e) b₀ ?_
  ext b : 1
  have hadd := condFixedXLaw_add_eq_map N x a_cl κ ε hε ν σ b₀ (b - b₀)
  rw [add_sub_cancel] at hadd; exact hadd.symm

/-- **Conditional-on-$x$ Fisher information**: conditional on `x`, the Fisher information for `b`
in `condFixedXLaw` equals `N * ε^2 / σ^2`. -/
theorem fisherInfo_condFixedXLaw (N : ℕ) (x : Fin N → ℝ) (a_cl κ ε : ℝ) (hε : ε ≠ 0)
    (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ) [IsProbabilityMeasure ν]
    (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) (b₀ : ℝ) :
    fisherInfo (condFixedXLaw N x a_cl κ ε ν σ) b₀ =
      ENNReal.ofReal ((N : ℝ) * ε ^ 2 / (σ : ℝ) ^ 2) := by
  have hpair := hasScoreAt_pairShiftedMeasure ε ν hσ hv hv2
  have hpi := hpair.pi (ι := Fin N)
  let e := condFixedXEquiv N x a_cl κ ε hε b₀
  have hcomp := fisherInfo_sub_const (hpi.map_measurableEquiv e) b₀
  have hfam : (fun b : ℝ ↦ (Measure.pi fun _ : Fin N ↦ pairShiftedMeasure ε (b - b₀) ν σ).map e) =
      condFixedXLaw N x a_cl κ ε ν σ := by
    ext b : 1
    have hadd := condFixedXLaw_add_eq_map N x a_cl κ ε hε ν σ b₀ (b - b₀)
    rw [add_sub_cancel] at hadd; exact hadd.symm
  rw [hfam, fisherInfo_map_measurableEquiv, hpair.fisherInfo_pi (ι := Fin N),
    fisherInfo_pairShiftedMeasure ε ν hσ hv hv2, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hcomp
  rw [hcomp]; congr 1; ring

theorem fisherInfo_condFixedXLaw_dither_zero (N : ℕ) (x : Fin N → ℝ) (a_cl κ : ℝ)
    (ν : Measure ℝ) (σ : NNReal) [IsProbabilityMeasure ν] (b₀ : ℝ) :
    fisherInfo (condFixedXLaw N x a_cl κ 0 ν σ) b₀ = 0 := by
  have hconst : condFixedXLaw N x a_cl κ 0 ν σ = fun _ ↦ condFixedXLaw N x a_cl κ 0 ν σ 0 := by
    ext b : 1; exact condFixedXLaw_eq_of_dither_zero N x a_cl κ ν σ b 0
  have : IsProbabilityMeasure (condFixedXLaw N x a_cl κ 0 ν σ 0) :=
    isProbabilityMeasure_condFixedXLaw N x a_cl κ 0 ν σ 0
  rw [hconst, fisherInfo_const]

/-- **Conditional-on-$x$ Cramér–Rao lower bound**: for `0 < σ`, `ε ≠ 0`, any locally unbiased
estimator `bHat_est` in `condFixedXLaw` satisfies
`σ^2 / (N * ε^2) ≤ variance bHat_est (condFixedXLaw N x a_cl κ ε ν σ b₀)`. -/
theorem condFixedXLaw_crlb {N : ℕ} (x : Fin N → ℝ) (a_cl κ ε : ℝ) (hε : ε ≠ 0)
    (ν : Measure ℝ) {σ : NNReal} (hσ : 0 < σ)
    [IsProbabilityMeasure ν] (hv : MemLp id 2 ν) (hv2 : ∫ v, v ^ 2 ∂ν = 1) (b₀ : ℝ)
    {bHat_est : (Fin N → ℝ) × (Fin N → ℝ) → ℝ}
    (hT_meas : Measurable bHat_est)
    (hT_lp : ∀ᶠ b in 𝓝 b₀, MemLp bHat_est 2 (condFixedXLaw N x a_cl κ ε ν σ b))
    (hT_cont : ContinuousAt
      (fun b ↦ ∫ ω, bHat_est ω ^ 2 ∂(condFixedXLaw N x a_cl κ ε ν σ b)) b₀)
    (hunb : ∀ᶠ b in 𝓝 b₀,
      ∫ ω, bHat_est ω ∂(condFixedXLaw N x a_cl κ ε ν σ b) = b) :
    (σ : ℝ) ^ 2 / ((N : ℝ) * ε ^ 2) ≤
      ProbabilityTheory.variance bHat_est (condFixedXLaw N x a_cl κ ε ν σ b₀) := by
  obtain ⟨u, hu⟩ := hasScoreAt_condFixedXLaw N x a_cl κ ε hε ν hσ hv hv2 b₀
  have hcrlb := hu.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  have hfi : (fisherInfo (condFixedXLaw N x a_cl κ ε ν σ) b₀).toReal =
      (N : ℝ) * ε ^ 2 / (σ : ℝ) ^ 2 := by
    rw [fisherInfo_condFixedXLaw N x a_cl κ ε hε ν hσ hv hv2 b₀,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hfi, one_div_div] at hcrlb; exact hcrlb

end ConditionalFixedX

/-! ### 4. Non-Vacuity Witness for Proposition 2 (CRLB Attainment) -/

section NonVacuityScalar

private def rademacherDither : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private lemma isProbabilityMeasure_rademacherDither :
    IsProbabilityMeasure rademacherDither :=
  ⟨by rw [rademacherDither]; simp [ENNReal.inv_two_add_inv_two]⟩

private lemma integral_rademacherDither (f : ℝ → ℝ) :
    ∫ v, f v ∂rademacherDither = (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  have hint : ∀ a : ℝ, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [rademacherDither, integral_add_measure (hint (-1)) (hint 1),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

private lemma memLp_id_two_rademacherDither : MemLp id 2 rademacherDither := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  have hint : ∀ a : ℝ, Integrable (fun v : ℝ ↦ v ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    fun a ↦ (integrable_dirac (by simp)).smul_measure (by norm_num)
  exact (hint (-1)).add_measure (hint 1)

private lemma rademacherDither_prod_gaussian_moments (b : ℝ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 = 0 then 0 else (b * p.1 + p.2) / p.1
    Integrable f (rademacherDither.prod (gaussianReal 0 1)) ∧
      Integrable (fun p ↦ f p ^ 2) (rademacherDither.prod (gaussianReal 0 1)) ∧
      ∫ p : ℝ × ℝ, f p ∂(rademacherDither.prod (gaussianReal 0 1)) = b ∧
      ∫ p : ℝ × ℝ, f p ^ 2 ∂(rademacherDither.prod (gaussianReal 0 1)) = b ^ 2 + 1 := by
  have : IsProbabilityMeasure rademacherDither := isProbabilityMeasure_rademacherDither
  intro f
  have hrad_null : rademacherDither {v : ℝ | ¬ (v = -1 ∨ v = 1)} = 0 := by
    simp [rademacherDither]
  have hf_ae : (fun p : ℝ × ℝ ↦ f p) =ᵐ[rademacherDither.prod (gaussianReal 0 1)]
      fun p : ℝ × ℝ ↦ b + p.1 * p.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ f p = b + p.1 * p.2} ⊆
        {v : ℝ | ¬ (v = -1 ∨ v = 1)} ×ˢ (Set.univ : Set ℝ) := by
      intro p hp
      refine ⟨fun h1 ↦ hp ?_, Set.mem_univ _⟩
      rcases h1 with h1 | h1
      · dsimp only [f]; rw [h1]; norm_num; ring
      · dsimp only [f]; rw [h1]; norm_num
    exact measure_mono_null hsub (by rw [Measure.prod_prod, hrad_null, zero_mul])
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2)
      (rademacherDither.prod (gaussianReal 0 1)) :=
    (memLp_id_two_rademacherDither.integrable one_le_two).mul_prod
      ((memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two)
  have hint_f : Integrable f (rademacherDither.prod (gaussianReal 0 1)) :=
    ((integrable_const b).add hint_prod).congr hf_ae.symm
  have hsq_ae : (fun p : ℝ × ℝ ↦ f p ^ 2) =ᵐ[rademacherDither.prod (gaussianReal 0 1)]
      fun p : ℝ × ℝ ↦ (b ^ 2 + 2 * b * (p.1 * p.2)) + (p.1 ^ 2 * p.2 ^ 2) := by
    filter_upwards [hf_ae] with p hp; rw [hp]; ring
  have hint_sq_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2)
      (rademacherDither.prod (gaussianReal 0 1)) :=
    memLp_id_two_rademacherDither.integrable_sq.mul_prod
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hint_f2 : Integrable (fun p : ℝ × ℝ ↦ f p ^ 2)
      (rademacherDither.prod (gaussianReal 0 1)) :=
    (((integrable_const (b ^ 2)).add (hint_prod.const_mul (2 * b))).add hint_sq_prod).congr
      hsq_ae.symm
  have h1 : ∫ p : ℝ × ℝ, f p ∂(rademacherDither.prod (gaussianReal 0 1)) = b := by
    rw [integral_congr_ae hf_ae, integral_add (integrable_const b) hint_prod,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_prod_mul (fun v : ℝ ↦ v) (fun e : ℝ ↦ e), integral_id_gaussianReal,
      mul_zero, add_zero]
  have h2 : ∫ p : ℝ × ℝ, f p ^ 2 ∂(rademacherDither.prod (gaussianReal 0 1)) = b ^ 2 + 1 := by
    let g₁ : ℝ × ℝ → ℝ := fun _ ↦ b ^ 2
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ 2 * b * (p.1 * p.2)
    let g₃ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * p.2 ^ 2
    have hg₁ : Integrable g₁ (rademacherDither.prod (gaussianReal 0 1)) := integrable_const (b ^ 2)
    have hg₂ : Integrable g₂ (rademacherDither.prod (gaussianReal 0 1)) :=
      hint_prod.const_mul (2 * b)
    have hg₃ : Integrable g₃ (rademacherDither.prod (gaussianReal 0 1)) := hint_sq_prod
    have hg₁₂ : Integrable (fun p ↦ g₁ p + g₂ p) (rademacherDither.prod (gaussianReal 0 1)) :=
      hg₁.add hg₂
    have i1 : ∫ p, g₁ p ∂(rademacherDither.prod (gaussianReal 0 1)) = b ^ 2 := by
      simp [g₁]
    have i2 : ∫ p, g₂ p ∂(rademacherDither.prod (gaussianReal 0 1)) = 0 := by
      simp [g₂, integral_const_mul, integral_prod_mul (fun v : ℝ ↦ v) (fun e : ℝ ↦ e),
        integral_id_gaussianReal]
    have i3 : ∫ p, g₃ p ∂(rademacherDither.prod (gaussianReal 0 1)) = 1 := by
      simp only [g₃, integral_prod_mul (fun v : ℝ ↦ v ^ 2) (fun e : ℝ ↦ e ^ 2),
        integral_rademacherDither, TauCeti.Probability.integral_sq_gaussianReal 0 1]
      norm_num
    rw [integral_congr_ae hsq_ae]
    change ∫ p, ((g₁ p + g₂ p) + g₃ p) ∂(rademacherDither.prod (gaussianReal 0 1)) = b ^ 2 + 1
    rw [integral_add hg₁₂ hg₃, integral_add hg₁ hg₂, i1, i2, i3, add_zero]
  exact ⟨hint_f, hint_f2, h1, h2⟩

/-- Non-vacuity witness for Proposition 2 (`prop_scaling_crlb` and `condFixedXLaw_crlb`):
under Rademacher dither $v_0 \in \{-1, 1\}$ with $N = 1$, $\epsilon = 1$, $\sigma = 1$, all
unbiasedness and $L^2$-regularity hypotheses of `prop_scaling_crlb` and `condFixedXLaw_crlb`
hold jointly and the unbiased ratio estimator attains the Cramér–Rao variance lower bound
$\sigma^2 / (N \epsilon^2) = 1$. -/
theorem nonvacuity_witness_prop_scaling :
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let bHat_traj : (Fin 2 → ℝ) × (Fin 1 → ℝ) → ℝ :=
      fun p ↦ if p.2 0 = 0 then 0 else p.1 1 / p.2 0
    let bHat_cond : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
      fun q ↦ if q.1 0 = 0 then 0 else q.2 0 / q.1 0
    fisherInfo (scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) ν 1) 0 = ENNReal.ofReal 1 ∧
      ((1 : NNReal) : ℝ) ^ 2 / ((1 : ℝ) * (1 : ℝ) ^ 2) ≤
        ProbabilityTheory.variance bHat_traj
          (scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) ν 1 0) ∧
      fisherInfo (condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 ν 1) 0 = ENNReal.ofReal 1 ∧
      ((1 : NNReal) : ℝ) ^ 2 / ((1 : ℝ) * (1 : ℝ) ^ 2) ≤
        ProbabilityTheory.variance bHat_cond (condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 ν 1 0) := by
  have hν_prob : IsProbabilityMeasure rademacherDither := isProbabilityMeasure_rademacherDither
  have hν_lp : MemLp id 2 rademacherDither := memLp_id_two_rademacherDither
  have hν2 : ∫ v, v ^ 2 ∂rademacherDither = 1 := by
    rw [integral_rademacherDither]; norm_num
  let bHat_traj : (Fin 2 → ℝ) × (Fin 1 → ℝ) → ℝ :=
    fun p ↦ if p.2 0 = 0 then 0 else p.1 1 / p.2 0
  let bHat_cond : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
    fun q ↦ if q.1 0 = 0 then 0 else q.2 0 / q.1 0
  have hT_traj_meas : Measurable bHat_traj :=
    Measurable.ite (measurableSet_eq_fun ((continuous_apply 0).comp continuous_snd).measurable
      measurable_const) measurable_const (by fun_prop)
  have hT_cond_meas : Measurable bHat_cond :=
    Measurable.ite (measurableSet_eq_fun ((continuous_apply 0).comp continuous_fst).measurable
      measurable_const) measurable_const (by fun_prop)
  let πv : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ rademacherDither
  let πe : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 ((1 : NNReal) ^ 2)
  have hmp_prod : MeasurePreserving (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0))
      (πv.prod πe) (rademacherDither.prod (gaussianReal 0 1)) := by
    have h1 : MeasurePreserving (fun v : Fin 1 → ℝ ↦ v 0) πv rademacherDither :=
      measurePreserving_eval (fun _ : Fin 1 ↦ rademacherDither) 0
    have h2 : MeasurePreserving (fun e : Fin 1 → ℝ ↦ e 0) πe (gaussianReal 0 1) := by
      dsimp only [πe]
      rw [show ((1 : NNReal) ^ 2) = 1 from one_pow 2]
      exact measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
    exact h1.prod h2
  have hmp_lat : MeasurePreserving (fun ω : ScalarLatent 1 ↦ (ω.2.1 0, ω.2.2 0))
      (scalarLatentMeasure 1 (Measure.dirac 0) rademacherDither 1)
      (rademacherDither.prod (gaussianReal 0 1)) := by
    rw [scalarLatentMeasure_def]
    exact hmp_prod.comp measurePreserving_snd
  have htraj_props : ∀ b : ℝ,
      MemLp bHat_traj 2 (scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b) ∧
        ∫ ω, bHat_traj ω ^ 2
          ∂(scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b) = b ^ 2 + 1 ∧
        ∫ ω, bHat_traj ω
          ∂(scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b) = b := by
    intro b
    let φ : ScalarLatent 1 → (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
      fun ω ↦ scalarTrajectory (0 - 0 * b) b 0 1 1 ω.1 ω.2.1 ω.2.2
    have hφ_meas : Measurable φ := measurable_scalarTrajectory _ _ _ _ _
    have hlaw : scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b =
        (scalarLatentMeasure 1 (Measure.dirac 0) rademacherDither 1).map φ := by
      rw [scalarConfoundedLaw_def, scalarTrajLaw_def]
    let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 = 0 then 0 else (b * p.1 + p.2) / p.1
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
        (by fun_prop)
    have hcomp : ∀ ω : ScalarLatent 1, bHat_traj (φ ω) = f (ω.2.1 0, ω.2.2 0) := fun ω ↦ by
      dsimp only [bHat_traj, f, φ]
      simp only [scalarTrajectory_fst, scalarTrajectory_snd, scalarInput_apply]
      have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h1, scalarState_succ, h0, scalarState_zero]
      ring_nf
    obtain ⟨hint_f, hint_f2, h1, h2⟩ := rademacherDither_prod_gaussian_moments b
    have hcomp_lp : MemLp (bHat_traj ∘ φ) 2
        (scalarLatentMeasure 1 (Measure.dirac 0) rademacherDither 1) := by
      rw [memLp_two_iff_integrable_sq (hT_traj_meas.comp hφ_meas).aestronglyMeasurable]
      have hfun : (fun ω : ScalarLatent 1 ↦ (bHat_traj ∘ φ) ω ^ 2) =
          fun ω ↦ f (ω.2.1 0, ω.2.2 0) ^ 2 := funext fun ω ↦ by simp [hcomp ω]
      rw [hfun]
      exact (hmp_lat.integrable_comp (hf_meas.pow_const 2).aestronglyMeasurable).mpr hint_f2
    have hlp : MemLp bHat_traj 2
        (scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b) := by
      rw [hlaw]
      exact (memLp_map_measure_iff hT_traj_meas.aestronglyMeasurable hφ_meas.aemeasurable).mpr
        hcomp_lp
    have hint1 : ∫ ω, bHat_traj ω
        ∂(scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b) = b := by
      rw [hlaw, integral_map hφ_meas.aemeasurable hT_traj_meas.aestronglyMeasurable]
      simp_rw [hcomp]
      rw [← h1, ← hmp_lat.map_eq, integral_map hmp_lat.measurable.aemeasurable
        hf_meas.aestronglyMeasurable]
    have hint2 : ∫ ω, bHat_traj ω ^ 2
        ∂(scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b) = b ^ 2 + 1 := by
      rw [hlaw, integral_map hφ_meas.aemeasurable
        (hT_traj_meas.pow_const 2).aestronglyMeasurable]
      simp_rw [hcomp]
      rw [← h2, ← hmp_lat.map_eq, integral_map hmp_lat.measurable.aemeasurable
        (hf_meas.pow_const 2).aestronglyMeasurable]
    exact ⟨hlp, hint2, hint1⟩
  have hcond_props : ∀ b : ℝ,
      MemLp bHat_cond 2 (condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b) ∧
        ∫ ω, bHat_cond ω ^ 2
          ∂(condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b) = b ^ 2 + 1 ∧
        ∫ ω, bHat_cond ω
          ∂(condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b) = b := by
    intro b
    let ψ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun p ↦
      (fun k ↦ 0 * 0 + 1 * p.1 k, fun k ↦ (0 - 0 * b) * 0 + b * (0 * 0 + 1 * p.1 k) + p.2 k)
    have hψ_meas : Measurable ψ := by fun_prop
    have hlaw : condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b =
        (πv.prod πe).map ψ := by
      rw [condFixedXLaw_def]
    let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 = 0 then 0 else (b * p.1 + p.2) / p.1
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
        (by fun_prop)
    have hcomp : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), bHat_cond (ψ p) = f (p.1 0, p.2 0) :=
      fun p ↦ by dsimp only [bHat_cond, f, ψ]; simp
    obtain ⟨hint_f, hint_f2, h1, h2⟩ := rademacherDither_prod_gaussian_moments b
    have hcomp_lp : MemLp (bHat_cond ∘ ψ) 2 (πv.prod πe) := by
      rw [memLp_two_iff_integrable_sq (hT_cond_meas.comp hψ_meas).aestronglyMeasurable]
      have hfun : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (bHat_cond ∘ ψ) p ^ 2) =
          fun p ↦ f (p.1 0, p.2 0) ^ 2 := funext fun p ↦ by simp [hcomp p]
      rw [hfun]
      exact (hmp_prod.integrable_comp (hf_meas.pow_const 2).aestronglyMeasurable).mpr hint_f2
    have hlp : MemLp bHat_cond 2 (condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b) := by
      rw [hlaw]
      exact (memLp_map_measure_iff hT_cond_meas.aestronglyMeasurable hψ_meas.aemeasurable).mpr
        hcomp_lp
    have hint1 : ∫ ω, bHat_cond ω
        ∂(condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b) = b := by
      rw [hlaw, integral_map hψ_meas.aemeasurable hT_cond_meas.aestronglyMeasurable]
      simp_rw [hcomp]
      rw [← h1, ← hmp_prod.map_eq, integral_map hmp_prod.measurable.aemeasurable
        hf_meas.aestronglyMeasurable]
    have hint2 : ∫ ω, bHat_cond ω ^ 2
        ∂(condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b) = b ^ 2 + 1 := by
      rw [hlaw, integral_map hψ_meas.aemeasurable
        (hT_cond_meas.pow_const 2).aestronglyMeasurable]
      simp_rw [hcomp]
      rw [← h2, ← hmp_prod.map_eq, integral_map hmp_prod.measurable.aemeasurable
        (hf_meas.pow_const 2).aestronglyMeasurable]
    exact ⟨hlp, hint2, hint1⟩
  have hfi_traj : fisherInfo (scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1) 0 =
      ENNReal.ofReal 1 := by
    simpa using fisherInfo_scalarConfoundedLaw 0 0 one_ne_zero 1 (Measure.dirac 0) rademacherDither
      one_pos hν_lp hν2 0
  have hfi_cond : fisherInfo (condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1) 0 =
      ENNReal.ofReal 1 := by
    simpa using fisherInfo_condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 one_ne_zero rademacherDither
      one_pos hν_lp hν2 0
  have hcrlb_traj := prop_scaling_crlb 0 0 one_ne_zero 1 (Measure.dirac 0) rademacherDither
    one_pos hν_lp hν2 0 hT_traj_meas
    (Eventually.of_forall fun b ↦ (htraj_props b).1)
    (by
      have hfn : (fun b ↦ ∫ ω, bHat_traj ω ^ 2
          ∂(scalarConfoundedLaw 0 0 1 1 (Measure.dirac 0) rademacherDither 1 b)) =
          fun b ↦ b ^ 2 + 1 := funext fun b ↦ (htraj_props b).2.1
      rw [hfn]; fun_prop)
    (Eventually.of_forall fun b ↦ (htraj_props b).2.2)
  have hcrlb_cond := condFixedXLaw_crlb (fun _ ↦ 0) 0 0 1 one_ne_zero rademacherDither
    one_pos hν_lp hν2 0 hT_cond_meas
    (Eventually.of_forall fun b ↦ (hcond_props b).1)
    (by
      have hfn : (fun b ↦ ∫ ω, bHat_cond ω ^ 2
          ∂(condFixedXLaw 1 (fun _ ↦ 0) 0 0 1 rademacherDither 1 b)) =
          fun b ↦ b ^ 2 + 1 := funext fun b ↦ (hcond_props b).2.1
      rw [hfn]; fun_prop)
    (Eventually.of_forall fun b ↦ (hcond_props b).2.2)
  have hrad_eq : ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1) = rademacherDither := rfl
  dsimp only
  rw [hrad_eq, NNReal.coe_one]
  rw [NNReal.coe_one, Nat.cast_one] at hcrlb_traj hcrlb_cond
  exact ⟨hfi_traj, hcrlb_traj, hfi_cond, hcrlb_cond⟩

end NonVacuityScalar

end Papers.arxiv_2605_17966
