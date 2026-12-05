module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Shifted Product-Poisson Parity Laws, Moment-Matching $L^2$ Orthogonality, and Factorial Spine

Section 4.2.4 (first part): `poissonParityLaw`, `poissonParityLikelihoodRatio`,
`eq_loc_shifted_poisson_cross`, `barLambda`, `poissonParityMixture`,
`poissonParityMixture_tvDist_le_factorial_tail`, and the factorial tail spine
`factorial_tail_le_two_mul_thirtyTwo_pow` and `sqrt_two_mul_M_mul_thirtyTwo_pow_lt`.
-/

public section

open scoped BigOperators NNReal ENNReal Nat
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Product-Poisson parity law and shifted cross-moment -/
section ShiftedPoisson

/-- Product-Poisson block count law on $\mathbb{N} \times \mathbb{N}$. -/
noncomputable def poissonParityLaw (lam u : ℝ) : Measure (ℕ × ℕ) :=
  (poissonMeasure (Real.toNNReal (lam * (1 + u) / 2))).prod
    (poissonMeasure (Real.toNNReal (lam * (1 - u) / 2)))
lemma poissonParityLaw_def (lam u : ℝ) : poissonParityLaw lam u =
    (poissonMeasure (Real.toNNReal (lam * (1 + u) / 2))).prod
      (poissonMeasure (Real.toNNReal (lam * (1 - u) / 2))) := by rw [poissonParityLaw]
instance instIsProbabilityMeasurePoissonParityLaw (lam u : ℝ) :
    IsProbabilityMeasure (poissonParityLaw lam u) := by rw [poissonParityLaw_def]; infer_instance

/-- Explicit singleton PMF formula for `poissonParityLaw` in `ℝ≥0∞`. -/
theorem poissonParityLaw_singleton {lam u : ℝ} (hlam : 0 ≤ lam) (hu0 : -1 ≤ u) (hu1 : u ≤ 1)
    (x y : ℕ) : poissonParityLaw lam u {(x, y)} = ENNReal.ofReal (Real.exp (-lam) *
      (lam / 2) ^ (x + y) / ((x.factorial : ℝ) * (y.factorial : ℝ)) *
      (1 + u) ^ x * (1 - u) ^ y) := by
  have h1u : 0 ≤ 1 + u := by linarith
  have h1mu : 0 ≤ 1 - u := by linarith
  have hexp : Real.exp (-(lam * (1 + u) / 2)) * Real.exp (-(lam * (1 - u) / 2)) =
      Real.exp (-lam) := by rw [← Real.exp_add]; congr 1; ring
  rw [poissonParityLaw_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    poissonMeasure_singleton, poissonMeasure_singleton,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hlam h1u) (by norm_num)),
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hlam h1mu) (by norm_num)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [← hexp, show lam * (1 + u) / 2 = (lam / 2) * (1 + u) by ring,
    show lam * (1 - u) / 2 = (lam / 2) * (1 - u) by ring, mul_pow, mul_pow, pow_add]; ring

/-- Explicit real-valued singleton PMF formula for `poissonParityLaw`. -/
theorem poissonParityLaw_real_singleton {lam u : ℝ} (hlam : 0 ≤ lam) (hu0 : -1 ≤ u)
    (hu1 : u ≤ 1) (x y : ℕ) : (poissonParityLaw lam u).real {(x, y)} =
      Real.exp (-lam) * (lam / 2) ^ (x + y) / ((x.factorial : ℝ) * (y.factorial : ℝ)) *
      (1 + u) ^ x * (1 - u) ^ y := by
  have h1u : 0 ≤ 1 + u := by linarith
  have h1mu : 0 ≤ 1 - u := by linarith
  rw [Measure.real, poissonParityLaw_singleton hlam hu0 hu1 x y,
    ENNReal.toReal_ofReal (by positivity)]

/-- Shifted Poisson likelihood ratio $\Lambda_{\tau + v}(x, y)$. -/
noncomputable def poissonParityLikelihoodRatio (τ v : ℝ) (x y : ℕ) : ℝ :=
  (1 + v / (1 + τ)) ^ x * (1 - v / (1 - τ)) ^ y
lemma poissonParityLikelihoodRatio_def (τ v : ℝ) (x y : ℕ) : poissonParityLikelihoodRatio τ v x y =
    (1 + v / (1 + τ)) ^ x * (1 - v / (1 - τ)) ^ y := by rw [poissonParityLikelihoodRatio]
@[simp, grind =]
lemma poissonParityLikelihoodRatio_apply (τ v : ℝ) (x y : ℕ) :
    poissonParityLikelihoodRatio τ v x y =
      (1 + v / (1 + τ)) ^ x * (1 - v / (1 - τ)) ^ y := by rw [poissonParityLikelihoodRatio_def]

lemma poissonParityLikelihoodRatio_nonneg {τ v : ℝ} (hτ0 : -1 < τ) (hτ1 : τ < 1)
    (hv0 : -1 ≤ τ + v) (hv1 : τ + v ≤ 1) (x y : ℕ) :
    0 ≤ poissonParityLikelihoodRatio τ v x y := by
  have h1p : 0 < 1 + τ := by linarith
  have h1m : 0 < 1 - τ := by linarith
  rw [poissonParityLikelihoodRatio_apply, show 1 + v / (1 + τ) = (1 + τ + v) / (1 + τ) by
    field_simp, show 1 - v / (1 - τ) = (1 - (τ + v)) / (1 - τ) by field_simp; ring]
  exact mul_nonneg (pow_nonneg (div_nonneg (by linarith) h1p.le) _)
    (pow_nonneg (div_nonneg (by linarith) h1m.le) _)

/-- Likelihood-ratio identity $\Lambda_{\tau + v}(x, y) F_\tau(x, y) = F_{\tau + v}(x, y)$. -/
theorem poissonParityLikelihoodRatio_mul_pmf {lam τ v : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ)
    (hτ1 : τ < 1) (hv0 : -1 ≤ τ + v) (hv1 : τ + v ≤ 1) (x y : ℕ) :
    poissonParityLikelihoodRatio τ v x y * (poissonParityLaw lam τ).real {(x, y)} =
      (poissonParityLaw lam (τ + v)).real {(x, y)} := by
  have h1p : 1 + τ ≠ 0 := by linarith
  have h1m : 1 - τ ≠ 0 := by linarith
  rw [poissonParityLaw_real_singleton hlam hτ0.le hτ1.le,
    poissonParityLaw_real_singleton hlam hv0 hv1, poissonParityLikelihoodRatio_apply,
    show 1 + v / (1 + τ) = (1 + (τ + v)) / (1 + τ) by field_simp; ring,
    show 1 - v / (1 - τ) = (1 - (τ + v)) / (1 - τ) by field_simp; ring, div_pow, div_pow]
  field_simp

/-- `ℝ≥0∞`-valued likelihood-ratio singleton identity. -/
theorem ofReal_poissonParityLikelihoodRatio_mul_singleton {lam τ v : ℝ} (hlam : 0 ≤ lam)
    (hτ0 : -1 < τ) (hτ1 : τ < 1) (hv0 : -1 ≤ τ + v) (hv1 : τ + v ≤ 1) (x y : ℕ) :
    ENNReal.ofReal (poissonParityLikelihoodRatio τ v x y) * poissonParityLaw lam τ {(x, y)} =
      poissonParityLaw lam (τ + v) {(x, y)} := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (poissonParityLaw lam τ) {(x, y)}),
    ← ENNReal.ofReal_toReal (measure_ne_top (poissonParityLaw lam (τ + v)) {(x, y)}),
    ← ENNReal.ofReal_mul (poissonParityLikelihoodRatio_nonneg hτ0 hτ1 hv0 hv1 x y)]
  exact congrArg ENNReal.ofReal (poissonParityLikelihoodRatio_mul_pmf hlam hτ0 hτ1 hv0 hv1 x y)

private lemma integrable_pow_poissonMeasure (r : ℝ≥0) (w : ℝ) :
    Integrable (fun k : ℕ ↦ w ^ k) (poissonMeasure r) :=
  integrable_poissonMeasure_iff.mpr ((TauCeti.Probability.hasSum_pow_poissonMeasure
    r |w|).summable.congr fun k ↦ by simp only [Real.norm_eq_abs, abs_pow])
private lemma integral_pow_poissonMeasure (r : ℝ≥0) (w : ℝ) :
    ∫ k : ℕ, w ^ k ∂(poissonMeasure r) = Real.exp ((w - 1) * (r : ℝ)) := by
  rw [integral_poissonMeasure' (integrable_pow_poissonMeasure r w)]
  simpa only [smul_eq_mul] using (TauCeti.Probability.hasSum_pow_poissonMeasure r w).tsum_eq

/-- Integrability of the product of two shifted Poisson likelihood ratios under $F_\tau$. -/
theorem integrable_poissonParityLikelihoodRatio_mul (lam τ v z : ℝ) :
    Integrable (fun p : ℕ × ℕ ↦ poissonParityLikelihoodRatio τ v p.1 p.2 *
      poissonParityLikelihoodRatio τ z p.1 p.2) (poissonParityLaw lam τ) := by
  let w₁ := (1 + v / (1 + τ)) * (1 + z / (1 + τ))
  let w₂ := (1 - v / (1 - τ)) * (1 - z / (1 - τ))
  rw [show (fun p : ℕ × ℕ ↦ poissonParityLikelihoodRatio τ v p.1 p.2 *
      poissonParityLikelihoodRatio τ z p.1 p.2) = fun p : ℕ × ℕ ↦ w₁ ^ p.1 * w₂ ^ p.2 from
    funext fun ⟨_, _⟩ ↦ by simp only [poissonParityLikelihoodRatio_apply, w₁, w₂, mul_pow]; ring,
    poissonParityLaw_def]
  exact (integrable_pow_poissonMeasure _ w₁).mul_prod (integrable_pow_poissonMeasure _ w₂)

/-- Integrability of a single shifted Poisson likelihood ratio under $F_\tau$. -/
theorem integrable_poissonParityLikelihoodRatio (lam τ v : ℝ) :
    Integrable (fun p : ℕ × ℕ ↦ poissonParityLikelihoodRatio τ v p.1 p.2)
      (poissonParityLaw lam τ) := by
  simpa [poissonParityLikelihoodRatio_apply] using
    integrable_poissonParityLikelihoodRatio_mul lam τ v 0

/-- Shifted cross-moment identity `(eq:loc-shifted-poisson-cross)`. -/
theorem eq_loc_shifted_poisson_cross {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ) (hτ1 : τ < 1)
    (v z : ℝ) : ∫ p : ℕ × ℕ, poissonParityLikelihoodRatio τ v p.1 p.2 *
      poissonParityLikelihoodRatio τ z p.1 p.2 ∂(poissonParityLaw lam τ) =
      Real.exp (lam * v * z / (1 - τ ^ 2)) := by
  let w₁ := (1 + v / (1 + τ)) * (1 + z / (1 + τ))
  let w₂ := (1 - v / (1 - τ)) * (1 - z / (1 - τ))
  have h1p : 1 + τ ≠ 0 := by linarith
  have h1m : 1 - τ ≠ 0 := by linarith
  have hsq : 1 - τ ^ 2 ≠ 0 := by nlinarith
  have h1p_nn : 0 ≤ lam * (1 + τ) / 2 := mul_nonneg (mul_nonneg hlam (by linarith)) (by norm_num)
  have h1m_nn : 0 ≤ lam * (1 - τ) / 2 := mul_nonneg (mul_nonneg hlam (by linarith)) (by norm_num)
  rw [show (fun p : ℕ × ℕ ↦ poissonParityLikelihoodRatio τ v p.1 p.2 *
      poissonParityLikelihoodRatio τ z p.1 p.2) = fun p : ℕ × ℕ ↦ w₁ ^ p.1 * w₂ ^ p.2 from
    funext fun ⟨_, _⟩ ↦ by simp only [poissonParityLikelihoodRatio_apply, w₁, w₂, mul_pow]; ring,
    poissonParityLaw_def, integral_prod_mul (f := fun x : ℕ ↦ w₁ ^ x) (g := fun y : ℕ ↦ w₂ ^ y),
    integral_pow_poissonMeasure, integral_pow_poissonMeasure, ← Real.exp_add,
    Real.coe_toNNReal _ h1p_nn, Real.coe_toNNReal _ h1m_nn]
  congr 1; dsimp only [w₁, w₂]; field_simp; ring
end ShiftedPoisson

/-! ### 2. Mixture likelihood ratios and moment-matching $L^2$ orthogonality -/
section MixtureL2

/-- Mixture likelihood ratio $\overline{\Lambda}(x, y) = \mathbb{E}_\nu[\Lambda_{\tau+hZ}]$. -/
noncomputable def barLambda (ν : Measure ℝ) (τ h : ℝ) (x y : ℕ) : ℝ :=
  ∫ z, poissonParityLikelihoodRatio τ (h * z) x y ∂ν
lemma barLambda_def (ν : Measure ℝ) (τ h : ℝ) (x y : ℕ) :
    barLambda ν τ h x y = ∫ z, poissonParityLikelihoodRatio τ (h * z) x y ∂ν := by rw [barLambda]
@[simp, grind =]
lemma barLambda_apply (ν : Measure ℝ) (τ h : ℝ) (x y : ℕ) : barLambda ν τ h x y =
    ∫ z, poissonParityLikelihoodRatio τ (h * z) x y ∂ν := by rw [barLambda_def]

private lemma ae_mem_Icc {ν : Measure ℝ} (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ z ∂ν, z ∈ Set.Icc (-1 : ℝ) 1 := by rw [ae_iff]; exact hν

lemma barLambda_nonneg {ν : Measure ℝ} (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {τ h : ℝ}
    (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) (x y : ℕ) :
    0 ≤ barLambda ν τ h x y := by
  rw [barLambda_apply]; refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_Icc hν] with z ⟨hz0, hz1⟩
  exact poissonParityLikelihoodRatio_nonneg hτ0 hτ1 (by nlinarith) (by nlinarith) x y

/-- Single-block Poisson parity mixture law $\int F_{\tau + hz}\,d\nu(z)$. -/
noncomputable def poissonParityMixture (lam τ h : ℝ) (ν : Measure ℝ) : Measure (ℕ × ℕ) :=
  (poissonParityLaw lam τ).withDensity (fun p ↦ ENNReal.ofReal (barLambda ν τ h p.1 p.2))
lemma poissonParityMixture_def (lam τ h : ℝ) (ν : Measure ℝ) : poissonParityMixture lam τ h ν =
    (poissonParityLaw lam τ).withDensity (fun p ↦ ENNReal.ofReal (barLambda ν τ h p.1 p.2)) := by
  rw [poissonParityMixture]

/-- Singleton mass of `poissonParityMixture` as an integral over `ν`. -/
theorem poissonParityMixture_singleton {lam τ h : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ)
    (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (p : ℕ × ℕ) :
    poissonParityMixture lam τ h ν {p} = ∫⁻ z, poissonParityLaw lam (τ + h * z) {p} ∂ν := by
  rcases p with ⟨x, y⟩
  have hc : Continuous (fun z : ℝ ↦ poissonParityLikelihoodRatio τ (h * z) x y) := by
    simp only [poissonParityLikelihoodRatio_apply]; fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc.norm.continuousOn
  have hint := Integrable.of_bound hc.aestronglyMeasurable C
    (by filter_upwards [ae_mem_Icc hν] with z hz using hC ⟨z, hz, rfl⟩)
  have hnn : ∀ᵐ z ∂ν, 0 ≤ poissonParityLikelihoodRatio τ (h * z) x y := by
    filter_upwards [ae_mem_Icc hν] with z ⟨hz0, hz1⟩
    exact poissonParityLikelihoodRatio_nonneg hτ0 hτ1 (by nlinarith) (by nlinarith) x y
  have hm : Measurable (fun z : ℝ ↦
      ENNReal.ofReal (poissonParityLikelihoodRatio τ (h * z) x y)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [poissonParityMixture_def, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, show ENNReal.ofReal (barLambda ν τ h x y) = ∫⁻ z, ENNReal.ofReal
      (poissonParityLikelihoodRatio τ (h * z) x y) ∂ν by
      rw [barLambda_apply, ofReal_integral_eq_lintegral_ofReal hint hnn],
    ← lintegral_mul_const _ hm]
  refine lintegral_congr_ae ?_; filter_upwards [ae_mem_Icc hν] with z ⟨hz0, hz1⟩
  exact ofReal_poissonParityLikelihoodRatio_mul_singleton hlam hτ0 hτ1
    (by nlinarith) (by nlinarith) x y

/-- Real-valued singleton mass of `poissonParityMixture`. -/
theorem poissonParityMixture_real_singleton {lam τ h : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ)
    (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {ν : Measure ℝ}
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (p : ℕ × ℕ) :
    (poissonParityMixture lam τ h ν).real {p} =
      ∫ z, (poissonParityLaw lam (τ + h * z)).real {p} ∂ν := by
  rcases p with ⟨x, y⟩
  rw [Measure.real, poissonParityMixture_def, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, ENNReal.toReal_mul, ← Measure.real,
    ENNReal.toReal_ofReal (barLambda_nonneg hν hτ0 hτ1 hh0 hlo hhi x y), barLambda_apply,
    ← integral_mul_const]
  refine integral_congr_ae ?_; filter_upwards [ae_mem_Icc hν] with z ⟨hz0, hz1⟩
  exact poissonParityLikelihoodRatio_mul_pmf hlam hτ0 hτ1 (v := h * z)
    (by nlinarith) (by nlinarith) x y

private lemma aemeasurable_poissonParityLaw_singleton {lam τ h : ℝ} (hlam : 0 ≤ lam)
    (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1)
    {ν : Measure ℝ} (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (p : ℕ × ℕ) :
    AEMeasurable (fun z : ℝ ↦ poissonParityLaw lam (τ + h * z) {p}) ν := by
  have hm : Measurable (fun z : ℝ ↦ poissonParityLikelihoodRatio τ (h * z) p.1 p.2) := by
    simp only [poissonParityLikelihoodRatio_apply]; fun_prop
  refine ((ENNReal.measurable_ofReal.comp hm).mul_const
    (poissonParityLaw lam τ {p})).aemeasurable.congr ?_
  filter_upwards [ae_mem_Icc hν] with z ⟨hz0, hz1⟩
  exact ofReal_poissonParityLikelihoodRatio_mul_singleton hlam hτ0 hτ1
    (by nlinarith) (by nlinarith) p.1 p.2

/-- `poissonParityMixture` is a probability measure whenever `ν` is supported on `[-1, 1]`. -/
theorem isProbabilityMeasure_poissonParityMixture {lam τ h : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ)
    (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    IsProbabilityMeasure (poissonParityMixture lam τ h ν) := by
  have htsum (μ : Measure (ℕ × ℕ)) : ∑' p, μ {p} = μ Set.univ := by
    simpa using (lintegral_countable' (μ := μ) fun _ ↦ (1 : ℝ≥0∞)).symm
  refine ⟨?_⟩; rw [← htsum]
  simp_rw [poissonParityMixture_singleton hlam hτ0 hτ1 hh0 hlo hhi hν]
  rw [← lintegral_tsum (aemeasurable_poissonParityLaw_singleton hlam hτ0 hτ1 hh0 hlo hhi hν)]
  simp_rw [htsum, measure_univ]; simp

private lemma lintegral_pi_fin_prod :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
      [∀ i, IsProbabilityMeasure (μ i)] (f : ∀ i, X i → ℝ≥0∞), (∀ i, AEMeasurable (f i) (μ i)) →
      ∫⁻ u : ∀ i, X i, ∏ i : Fin n, f i (u i) ∂(Measure.pi μ) = ∏ i : Fin n, ∫⁻ x, f i x ∂(μ i)
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, X, _, μ, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove X 0
      have hm : AEMeasurable (fun v : ∀ i : Fin n, X (Fin.succAbove 0 i) ↦ ∏ i, f _ (v i))
          (Measure.pi fun i ↦ μ (Fin.succAbove 0 i)) := Finset.aemeasurable_fun_prod _
        fun i _ ↦ (hf _).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
          e.symm.measurableEmbedding,
        show (fun p : X 0 × (∀ i : Fin n, X (Fin.succAbove 0 i)) ↦ ∏ i : Fin (n + 1),
          f i (e.symm p i)) = fun p ↦ f 0 p.1 * ∏ i : Fin n, f (Fin.succAbove 0 i) (p.2 i) from
          funext fun _ ↦ by rw [Fin.prod_univ_succ]; rfl,
        lintegral_prod_mul (hf 0) hm, lintegral_pi_fin_prod _ _ (fun i ↦ hf _), Fin.prod_univ_succ]
      rfl

/-- Product-measure singleton mass of `poissonParityMixture` as a prior integral. -/
theorem pi_poissonParityMixture_singleton {ι : Type*} [Fintype ι] {lam τ h : ℝ} (hlam : 0 ≤ lam)
    (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (c : ι → ℕ × ℕ) : (Measure.pi fun _ : ι ↦ poissonParityMixture lam τ h ν) {c} =
      ∫⁻ u : ι → ℝ, (Measure.pi fun i : ι ↦ poissonParityLaw lam (τ + h * u i)) {c}
        ∂(Measure.pi fun _ : ι ↦ ν) := by
  have _ := isProbabilityMeasure_poissonParityMixture hlam hτ0 hτ1 hh0 hlo hhi hν
  rw [Measure.pi_singleton]; simp_rw [poissonParityMixture_singleton hlam hτ0 hτ1 hh0 hlo hhi hν]
  let e := Fintype.equivFin ι; let em := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have hRHS : ∫⁻ u : ι → ℝ, (Measure.pi fun i : ι ↦ poissonParityLaw lam (τ + h * u i)) {c}
        ∂(Measure.pi fun _ : ι ↦ ν) = ∫⁻ v : Fin (Fintype.card ι) → ℝ,
        ∏ k : Fin (Fintype.card ι), poissonParityLaw lam (τ + h * v k) {c (e.symm k)}
          ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ ν) := by
    rw [← (measurePreserving_piCongrLeft (fun _ : ι ↦ ν) e.symm).lintegral_comp_emb
      em.measurableEmbedding]
    refine lintegral_congr fun v ↦ ?_; rw [Measure.pi_singleton]
    refine (Equiv.prod_comp e.symm _).symm.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
    have hk : em v (e.symm k) = v k := by
      change Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm v (e.symm k) = v k; simp
    rw [hk]
  rw [(Equiv.prod_comp e.symm _).symm, hRHS, ← lintegral_pi_fin_prod]
  exact fun k ↦ aemeasurable_poissonParityLaw_singleton hlam hτ0 hτ1 hh0 hlo hhi hν (c (e.symm k))

private lemma likelihood_bound_on_Icc {τ h : ℝ} (hτ0 : -1 < τ) (hτ1 : τ < 1)
    (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (x y : ℕ) : 0 ≤ poissonParityLikelihoodRatio τ (h * z) x y ∧
      poissonParityLikelihoodRatio τ (h * z) x y ≤ (2 / (1 + τ)) ^ x * (2 / (1 - τ)) ^ y := by
  have h1p : 0 < 1 + τ := by linarith
  have h1m : 0 < 1 - τ := by linarith
  refine ⟨poissonParityLikelihoodRatio_nonneg hτ0 hτ1 (by nlinarith [hz.1, hz.2])
    (by nlinarith [hz.1, hz.2]) x y, ?_⟩
  rw [poissonParityLikelihoodRatio_apply, show 1 + h * z / (1 + τ) = (1 + τ + h * z) / (1 + τ) by
    field_simp, show 1 - h * z / (1 - τ) = (1 - (τ + h * z)) / (1 - τ) by field_simp; ring]
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (by nlinarith [hz.1]) h1p.le)
      (div_le_div_of_nonneg_right (by nlinarith [hz.2]) h1p.le) x)
    (pow_le_pow_left₀ (div_nonneg (by nlinarith [hz.2]) h1m.le)
      (div_le_div_of_nonneg_right (by nlinarith [hz.1]) h1m.le) y)
    (pow_nonneg (div_nonneg (by nlinarith [hz.2]) h1m.le) y) (pow_nonneg (by positivity) x)

private lemma barLambda_le_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {τ h : ℝ} (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h)
    (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) (x y : ℕ) :
    0 ≤ barLambda ν τ h x y ∧ barLambda ν τ h x y ≤ (2 / (1 + τ)) ^ x * (2 / (1 - τ)) ^ y := by
  refine ⟨barLambda_nonneg hν hτ0 hτ1 hh0 hlo hhi x y, ?_⟩; rw [barLambda_apply]
  exact (integral_mono_of_nonneg (by filter_upwards [ae_mem_Icc hν] with z hz; exact
    (likelihood_bound_on_Icc hτ0 hτ1 hh0 hlo hhi hz x y).1) (integrable_const _)
    (by filter_upwards [ae_mem_Icc hν] with z hz; exact
      (likelihood_bound_on_Icc hτ0 hτ1 hh0 hlo hhi hz x y).2)).trans_eq (by simp)

private lemma integrable_barLambda_mul {lam τ h : ℝ} (hτ0 : -1 < τ) (hτ1 : τ < 1)
    (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {νₐ νb : Measure ℝ}
    [IsProbabilityMeasure νₐ] [IsProbabilityMeasure νb]
    (hνₐ : νₐ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hνb : νb (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    Integrable (fun p : ℕ × ℕ ↦ barLambda νₐ τ h p.1 p.2 * barLambda νb τ h p.1 p.2)
      (poissonParityLaw lam τ) := by
  have h1p : 0 < 1 + τ := by linarith
  have h1m : 0 < 1 - τ := by linarith
  have hdom : Integrable (fun p : ℕ × ℕ ↦ ((2 / (1 + τ)) ^ 2) ^ p.1 * ((2 / (1 - τ)) ^ 2) ^ p.2)
      (poissonParityLaw lam τ) := by
    rw [poissonParityLaw_def]
    exact (integrable_pow_poissonMeasure _ _).mul_prod (integrable_pow_poissonMeasure _ _)
  refine hdom.mono Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  have ha := barLambda_le_bound hνₐ hτ0 hτ1 hh0 hlo hhi x y
  have hb := barLambda_le_bound hνb hτ0 hτ1 hh0 hlo hhi x y
  rw [Real.norm_of_nonneg (mul_nonneg ha.1 hb.1),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (pow_nonneg (sq_nonneg _) _))]
  exact (mul_le_mul ha.2 hb.2 hb.1 (by positivity)).trans_eq
    (by rw [← pow_mul, ← pow_mul, mul_comm 2 x, mul_comm 2 y, pow_mul, pow_mul]; ring)

private lemma ae_prod_mem_of_compl_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν]
    {s : Set α} {t : Set β} (hs : μ sᶜ = 0) (ht : ν tᶜ = 0) :
    ∀ᵐ p : α × β ∂(μ.prod ν), p.1 ∈ s ∧ p.2 ∈ t := by
  rw [ae_iff]; refine measure_mono_null (t := (sᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ tᶜ)) (fun p h ↦ by
    rcases p with ⟨a, b⟩; simp only [Set.mem_ofPred_eq, not_and] at h
    by_cases ha : a ∈ s; · exact Or.inr ⟨Set.mem_univ _, h ha⟩
    · exact Or.inl ⟨ha, Set.mem_univ _⟩)
    (measure_union_null (by simp [Measure.prod_prod, hs]) (by simp [Measure.prod_prod, ht]))

private lemma integral_barLambda_mul_eq {lam τ h : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ)
    (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {νₐ νb : Measure ℝ}
    [IsProbabilityMeasure νₐ] [IsProbabilityMeasure νb]
    (hνₐ : νₐ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hνb : νb (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∫ p : ℕ × ℕ, barLambda νₐ τ h p.1 p.2 * barLambda νb τ h p.1 p.2
        ∂(poissonParityLaw lam τ) = ∑' k : ℕ, ((lam / (1 - τ ^ 2) * h ^ 2) ^ k /
        (k.factorial : ℝ)) * ((∫ z, z ^ k ∂νₐ) * (∫ w, w ^ k ∂νb)) := by
  let F := poissonParityLaw lam τ; let ν := νₐ.prod νb
  let Λ := poissonParityLikelihoodRatio τ
  let K : (ℕ × ℕ) → (ℝ × ℝ) → ℝ := fun p q ↦ Λ (h * q.1) p.1 p.2 * Λ (h * q.2) p.1 p.2
  have hK_meas : Measurable (Function.uncurry K) := fun s hs ↦ by
    rw [show (Function.uncurry K) ⁻¹' s = ⋃ p : ℕ × ℕ, ({p} : Set (ℕ × ℕ)) ×ˢ (K p ⁻¹' s) by
      ext ⟨_, _⟩; simp]
    exact MeasurableSet.iUnion fun p ↦ (measurableSet_singleton p).prod ((by
      simp only [K, Λ, poissonParityLikelihoodRatio_apply]; fun_prop :
        Continuous (K p)).measurable hs)
  have h1p : 0 < 1 + τ := by linarith
  have h1m : 0 < 1 - τ := by linarith
  have hF_dom : Integrable (fun p : ℕ × ℕ ↦ ((2 / (1 + τ)) ^ 2) ^ p.1 * ((2 / (1 - τ)) ^ 2) ^ p.2)
      F := by dsimp only [F]; rw [poissonParityLaw_def]; exact (integrable_pow_poissonMeasure _
    _).mul_prod (integrable_pow_poissonMeasure _ _)
  have hae_ν := ae_prod_mem_of_compl_eq_zero νₐ νb hνₐ hνb
  have hK_int : Integrable (Function.uncurry K) (F.prod ν) := by
    refine (hF_dom.comp_fst ν).mono hK_meas.aestronglyMeasurable ?_
    filter_upwards [ae_prod_mem_of_compl_eq_zero F ν (by rw [Set.compl_univ, measure_empty])
      hae_ν] with ⟨⟨x, y⟩, ⟨z, w⟩⟩ ⟨_, ⟨hz, hw⟩⟩
    have hb1 := likelihood_bound_on_Icc hτ0 hτ1 hh0 hlo hhi hz x y
    have hb2 := likelihood_bound_on_Icc hτ0 hτ1 hh0 hlo hhi hw x y
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (mul_nonneg hb1.1 hb2.1),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (pow_nonneg (sq_nonneg _) _))]
    exact (mul_le_mul hb1.2 hb2.2 hb2.1 (by positivity)).trans_eq
      (by rw [← pow_mul, ← pow_mul, mul_comm 2 x, mul_comm 2 y, pow_mul, pow_mul]; ring)
  rw [show ∫ p : ℕ × ℕ, barLambda νₐ τ h p.1 p.2 * barLambda νb τ h p.1 p.2 ∂F =
      ∫ p : ℕ × ℕ, ∫ q : ℝ × ℝ, K p q ∂ν ∂F from integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ by
        dsimp only [K]; rw [integral_prod_mul (f := fun z ↦ Λ (h * z) x y)
          (g := fun w ↦ Λ (h * w) x y), barLambda_apply, barLambda_apply]),
    integral_integral_swap hK_int, show ∫ q : ℝ × ℝ, ∫ p : ℕ × ℕ, K p q ∂F ∂ν =
      ∫ q : ℝ × ℝ, Real.exp ((lam / (1 - τ ^ 2) * h ^ 2) * (q.1 * q.2)) ∂ν from
    integral_congr_ae (ae_of_all _ fun ⟨z, w⟩ ↦ by
      dsimp only [K, F, Λ]; rw [eq_loc_shifted_poisson_cross hlam hτ0 hτ1 (h * z) (h * w)]
      congr 1; ring)]
  let c : ℝ := lam / (1 - τ ^ 2) * h ^ 2
  have hc : 0 ≤ c := mul_nonneg (div_nonneg hlam (by nlinarith)) (sq_nonneg h)
  rw [integral_congr_ae (ae_of_all _ fun q : ℝ × ℝ ↦ by
    change Real.exp (c * (q.1 * q.2)) = ∑' k : ℕ, (c ^ k / (k.factorial : ℝ)) * (q.1 ^ k * q.2 ^ k)
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun k ↦ by rw [mul_pow, mul_pow]; ring)]
  have hbound (k : ℕ) : ∀ᵐ q : ℝ × ℝ ∂ν,
      ‖(c ^ k / (k.factorial : ℝ)) * (q.1 ^ k * q.2 ^ k)‖ ≤ c ^ k / (k.factorial : ℝ) := by
    filter_upwards [hae_ν] with ⟨z, w⟩ ⟨⟨hz0, hz1⟩, ⟨hw0, hw1⟩⟩
    rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_pow, abs_pow]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul (pow_le_one₀ (abs_nonneg _)
      (abs_le.mpr ⟨hz0, hz1⟩)) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hw0, hw1⟩))
      (by positivity) (by norm_num)).trans_eq (one_mul 1))
  rw [← integral_tsum_of_summable_integral_norm
    (fun k ↦ Integrable.of_bound (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (c ^ k / (k.factorial : ℝ)) * (q.1 ^ k * q.2 ^ k)).aestronglyMeasurable _ (hbound k))
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
        (hbound k)).trans_eq (by simp)) (Real.summable_pow_div_factorial c))]
  exact tsum_congr fun k ↦ by
    rw [integral_const_mul, integral_prod_mul (f := fun z : ℝ ↦ z ^ k) (g := fun w : ℝ ↦ w ^ k)]

private lemma abs_integral_pow_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (k : ℕ) : |∫ z, z ^ k ∂ν| ≤ 1 :=
  abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
    (integrable_const _) (by filter_upwards [ae_mem_Icc hν] with z ⟨hz0, hz1⟩; rw [abs_pow]
                             exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hz0, hz1⟩))).trans_eq
    (by simp))

/-- $L^2(F_\tau)$ moment-matching bound on the mixture likelihood-ratio difference. -/
theorem integral_sq_sub_barLambda_le {lam τ h : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ) (hτ1 : τ < 1)
    (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {ν₀ ν₁ : Measure ℝ}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (hν₀ : ν₀ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hν₁ : ν₁ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {ℓ : ℕ}
    (hmom : ∀ j : ℕ, j ≤ ℓ → ∫ z, z ^ j ∂ν₀ = ∫ z, z ^ j ∂ν₁) :
    ∫ p : ℕ × ℕ, (barLambda ν₁ τ h p.1 p.2 - barLambda ν₀ τ h p.1 p.2) ^ 2
        ∂(poissonParityLaw lam τ) ≤ 4 * ∑' j : ℕ,
        ((lam / (1 - τ ^ 2)) * h ^ 2) ^ (j + (ℓ + 1)) / ((j + (ℓ + 1)).factorial : ℝ) := by
  have hi11 := integrable_barLambda_mul (lam := lam) hτ0 hτ1 hh0 hlo hhi hν₁ hν₁
  have hi10 := integrable_barLambda_mul (lam := lam) hτ0 hτ1 hh0 hlo hhi hν₁ hν₀
  have hi00 := integrable_barLambda_mul (lam := lam) hτ0 hτ1 hh0 hlo hhi hν₀ hν₀
  have h1 := integral_add (hi11.sub (hi10.const_mul 2)) hi00
  have h2 := integral_sub hi11 (hi10.const_mul 2)
  rw [integral_const_mul] at h2; simp only [Pi.sub_apply] at h1 h2; rw [h2] at h1
  rw [(integral_congr_ae (ae_of_all _ fun p ↦ by ring)).trans h1,
    integral_barLambda_mul_eq hlam hτ0 hτ1 hh0 hlo hhi hν₁ hν₁,
    integral_barLambda_mul_eq hlam hτ0 hτ1 hh0 hlo hhi hν₁ hν₀,
    integral_barLambda_mul_eq hlam hτ0 hτ1 hh0 hlo hhi hν₀ hν₀]
  let c : ℝ := lam / (1 - τ ^ 2) * h ^ 2
  have hc : 0 ≤ c := mul_nonneg (div_nonneg hlam (by nlinarith)) (sq_nonneg h)
  have hsum {νₐ νb : Measure ℝ} [IsProbabilityMeasure νₐ] [IsProbabilityMeasure νb]
      (ha : νₐ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hb : νb (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : Summable
      (fun k : ℕ ↦ (c ^ k / (k.factorial : ℝ)) * ((∫ z, z ^ k ∂νₐ) * (∫ w, w ^ k ∂νb))) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial c) fun k ↦ by
      rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) ((mul_le_mul (abs_integral_pow_le_one ha k)
        (abs_integral_pow_le_one hb k) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1))
  have hs11 := hsum hν₁ hν₁; have hs10 := hsum hν₁ hν₀; have hs00 := hsum hν₀ hν₀
  let M₀ (k : ℕ) := ∫ z, z ^ k ∂ν₀; let M₁ (k : ℕ) := ∫ z, z ^ k ∂ν₁
  have hcomb : (fun k : ℕ ↦ (c ^ k / (k.factorial : ℝ)) * (M₁ k * M₁ k) -
      2 * ((c ^ k / (k.factorial : ℝ)) * (M₁ k * M₀ k)) +
      (c ^ k / (k.factorial : ℝ)) * (M₀ k * M₀ k)) =
      fun k : ℕ ↦ (c ^ k / (k.factorial : ℝ)) * (M₁ k - M₀ k) ^ 2 := by ext k; ring
  have hsq_sum : Summable (fun k : ℕ ↦ (c ^ k / (k.factorial : ℝ)) * (M₁ k - M₀ k) ^ 2) := by
    rw [← hcomb]; exact (hs11.sub (hs10.mul_left 2)).add hs00
  rw [← tsum_mul_left, ← hs11.tsum_sub (hs10.mul_left 2), ← (hs11.sub (hs10.mul_left 2)).tsum_add
    hs00, show _ = ∑' k : ℕ, (c ^ k / (k.factorial : ℝ)) * (M₁ k - M₀ k) ^ 2 from tsum_congr
    fun k ↦ by dsimp only [M₁, M₀]; ring, ← hsq_sum.sum_add_tsum_nat_add (ℓ + 1),
    Finset.sum_eq_zero (fun k hk ↦ by dsimp only [M₁, M₀]; rw [hmom k (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hk)), sub_self, zero_pow (by norm_num), mul_zero]), zero_add,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff (ℓ + 1)).mpr hsq_sum)
    (((summable_nat_add_iff (ℓ + 1)).mpr (Real.summable_pow_div_factorial c)).mul_left 4)
  have h1 := abs_le.mp (abs_integral_pow_le_one hν₁ (j + (ℓ + 1)))
  have h0 := abs_le.mp (abs_integral_pow_le_one hν₀ (j + (ℓ + 1)))
  exact (mul_le_mul_of_nonneg_left (show (M₁ (j + (ℓ + 1)) - M₀ (j + (ℓ + 1))) ^ 2 ≤ 4 by
    dsimp only [M₁, M₀]; nlinarith) (by positivity)).trans_eq (by dsimp only [c]; ring)

/-- Total-variation upper bound between two `poissonParityMixture` laws under degree-`ℓ` moment
matching, bounded by the square root of the factorial tail. -/
theorem poissonParityMixture_tvDist_le_factorial_tail {lam τ h : ℝ} (hlam : 0 ≤ lam)
    (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1)
    {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hν₀ : ν₀ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hν₁ : ν₁ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) {ℓ : ℕ}
    (hmom : ∀ j : ℕ, j ≤ ℓ → ∫ z, z ^ j ∂ν₀ = ∫ z, z ^ j ∂ν₁) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist (poissonParityMixture lam τ h ν₀)
        (poissonParityMixture lam τ h ν₁) ≤ √(∑' j : ℕ,
        ((lam / (1 - τ ^ 2)) * h ^ 2) ^ (j + (ℓ + 1)) / ((j + (ℓ + 1)).factorial : ℝ)) := by
  let F := poissonParityLaw lam τ
  let Δ : ℕ × ℕ → ℝ := fun p ↦ barLambda ν₁ τ h p.1 p.2 - barLambda ν₀ τ h p.1 p.2
  have _ := isProbabilityMeasure_poissonParityMixture hlam hτ0 hτ1 hh0 hlo hhi hν₀
  have _ := isProbabilityMeasure_poissonParityMixture hlam hτ0 hτ1 hh0 hlo hhi hν₁
  have hsing (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
      (p : ℕ × ℕ) : (poissonParityMixture lam τ h ν).real {p} =
        F.real {p} * barLambda ν τ h p.1 p.2 := by
    rw [Measure.real, poissonParityMixture_def, withDensity_apply _ (measurableSet_singleton _),
      lintegral_singleton, ENNReal.toReal_mul, mul_comm, ← Measure.real,
      ENNReal.toReal_ofReal (barLambda_nonneg hν hτ0 hτ1 hh0 hlo hhi p.1 p.2)]
  have hΔ2_int : Integrable (fun p : ℕ × ℕ ↦ (Δ p) ^ 2) F := by
    rw [show (fun p : ℕ × ℕ ↦ (Δ p) ^ 2) =
      (fun p ↦ barLambda ν₁ τ h p.1 p.2 * barLambda ν₁ τ h p.1 p.2) -
        (fun p ↦ 2 * (barLambda ν₁ τ h p.1 p.2 * barLambda ν₀ τ h p.1 p.2)) +
        (fun p ↦ barLambda ν₀ τ h p.1 p.2 * barLambda ν₀ τ h p.1 p.2) by
      ext p; simp only [Pi.add_apply, Pi.sub_apply, Δ]; ring]
    exact ((integrable_barLambda_mul hτ0 hτ1 hh0 hlo hhi hν₁ hν₁).sub
      ((integrable_barLambda_mul hτ0 hτ1 hh0 hlo hhi hν₁ hν₀).const_mul 2)).add
      (integrable_barLambda_mul hτ0 hτ1 hh0 hlo hhi hν₀ hν₀)
  have hΔ_int : Integrable (fun p : ℕ × ℕ ↦ |Δ p|) F :=
    ((integrable_const (1 : ℝ)).add hΔ2_int).mono Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (add_nonneg zero_le_one
          (sq_nonneg _))]; nlinarith [sq_abs (Δ p)])
  have htv : MeasureTheory.tvDist (poissonParityMixture lam τ h ν₀)
      (poissonParityMixture lam τ h ν₁) = ∫ p : ℕ × ℕ, |Δ p| ∂F := by
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, integral_countable hΔ_int]
    exact tsum_congr fun p ↦ by rw [hsing ν₀ hν₀ p, hsing ν₁ hν₁ p, smul_eq_mul, ← mul_sub,
      abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm]
  have hcs : (∫ p : ℕ × ℕ, |Δ p| ∂F) ^ 2 ≤ ∫ p : ℕ × ℕ, (Δ p) ^ 2 ∂F := by
    let c := ∫ p : ℕ × ℕ, |Δ p| ∂F
    have h0 : 0 ≤ ∫ p : ℕ × ℕ, (|Δ p| - c) ^ 2 ∂F := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_add (hΔ2_int.sub (hΔ_int.const_mul (2 * c))) (integrable_const (c ^ 2))
    have h2 := integral_sub hΔ2_int (hΔ_int.const_mul (2 * c))
    rw [integral_const_mul] at h2; simp only [Pi.sub_apply] at h1 h2; rw [h2, integral_const,
      smul_eq_mul, show F.real Set.univ = 1 by simp [Measure.real], one_mul] at h1
    rw [integral_congr_ae (ae_of_all _ fun p ↦ show (|Δ p| - c) ^ 2 =
      (Δ p ^ 2 - 2 * c * |Δ p|) + c ^ 2 by rw [sub_sq, sq_abs]; ring), h1] at h0
    dsimp only [c] at h0 ⊢; linarith
  exact Real.le_sqrt_of_sq_le (by
    rw [htv]; nlinarith [hcs, integral_sq_sub_barLambda_le hlam hτ0 hτ1 hh0 hlo hhi hν₀ hν₁ hmom])
end MixtureL2

/-! ### 3. Factorial tail spine and numerical block-product bound -/
section FactorialTail

private lemma pow_le_exp_mul_factorial : ∀ n : ℕ, (n : ℝ) ^ n ≤ Real.exp n * (n.factorial : ℝ)
  | 0 => by simp
  | 1 => by simp [Real.one_le_exp zero_le_one]
  | n + 2 => by
      have ih := pow_le_exp_mul_factorial (n + 1)
      have hstep : (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp 1 := by
        calc (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)
            ≤ (Real.exp (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / ((n + 1 : ℕ) : ℝ))]) _
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      have hexp : Real.exp ((n + 1 : ℕ) : ℝ) * Real.exp 1 = Real.exp ((n + 2 : ℕ) : ℝ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2 : ((n + 2 : ℕ) : ℝ) ^ (n + 1) ≤
          Real.exp ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
        rw [show ((n + 2 : ℕ) : ℝ) ^ (n + 1) = ((n + 1 : ℕ) : ℝ) ^ (n + 1) *
          (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) by
          rw [← mul_pow]; congr 1; push_cast; field_simp; ring]
        exact (mul_le_mul ih hstep (by positivity) (by positivity)).trans_eq
          (by rw [← hexp]; ring)
      have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by rw [hfac]; ring)

private lemma mul_factorial_le_add_factorial (ℓ : ℕ) :
    ∀ j : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ j * ((ℓ + 1).factorial : ℝ) ≤ ((j + (ℓ + 1)).factorial : ℝ)
  | 0 => by simp
  | j + 1 => by
      have ih := mul_factorial_le_add_factorial ℓ j
      exact_mod_cast (by
        rw [pow_succ', show j + 1 + (ℓ + 1) = (j + (ℓ + 1)) + 1 by omega,
          Nat.factorial_succ (j + (ℓ + 1)), mul_assoc]
        exact Nat.mul_le_mul (by omega) (by exact_mod_cast ih) :
        (ℓ + 1) ^ (j + 1) * (ℓ + 1).factorial ≤ (j + 1 + (ℓ + 1)).factorial)

/-- Factorial tail spine `(eq:loc-factorial-tail-spine)`. -/
theorem factorial_tail_le_two_mul_thirtyTwo_pow {ℓ : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ (ℓ : ℝ) / (32 * Real.exp 1)) :
    ∑' j : ℕ, u ^ (j + (ℓ + 1)) / ((j + (ℓ + 1)).factorial : ℝ) ≤
      2 * (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) := by
  have hu_le : u ≤ ((ℓ + 1 : ℕ) : ℝ) / (32 * Real.exp 1) :=
    hu1.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ ℓ) (by positivity))
  have hhead : u ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ) ≤ (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) := by
    have hpow := pow_le_pow_left₀ hu0 hu_le (ℓ + 1)
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one] at hpow
    calc u ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)
        ≤ (((ℓ + 1 : ℕ) : ℝ) ^ (ℓ + 1) /
            ((32 : ℝ) ^ (ℓ + 1) * Real.exp ((ℓ + 1 : ℕ) : ℝ))) / ((ℓ + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ = (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * (((ℓ + 1 : ℕ) : ℝ) ^ (ℓ + 1) /
            (Real.exp ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 1).factorial : ℝ))) := by
          rw [zpow_neg, zpow_natCast, inv_eq_one_div]; ring
      _ ≤ (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (pow_le_exp_mul_factorial (ℓ + 1))) (by positivity)
      _ = (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) := mul_one _
  have hratio : u / ((ℓ + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) :=
    (div_le_div_of_nonneg_right hu_le (by positivity)).trans
      ((by field_simp : (((ℓ + 1 : ℕ) : ℝ) / (32 * Real.exp 1)) / ((ℓ + 1 : ℕ) : ℝ) =
          1 / (32 * Real.exp 1)) ▸
        one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_two]))
  have hterm (j : ℕ) : u ^ (j + (ℓ + 1)) / ((j + (ℓ + 1)).factorial : ℝ) ≤
      (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ j := by
    have h1 := div_le_div_of_nonneg_left (pow_nonneg hu0 (j + (ℓ + 1))) (by positivity)
      (mul_factorial_le_add_factorial ℓ j)
    rw [show u ^ (j + (ℓ + 1)) / (((ℓ + 1 : ℕ) : ℝ) ^ j * ((ℓ + 1).factorial : ℝ)) =
        (u ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * (u / ((ℓ + 1 : ℕ) : ℝ)) ^ j by
        rw [pow_add, div_pow]; ring] at h1
    exact h1.trans (mul_le_mul hhead (pow_le_pow_left₀ (by positivity) hratio j)
      (by positivity) (by positivity))
  exact (((summable_nat_add_iff (ℓ + 1)).mpr (Real.summable_pow_div_factorial u)).tsum_le_tsum
    hterm ((hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).summable.mul_left _)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_two]; ring)

/-- For `M ≥ 1` and `ℓ = 2 * ⌈2 log(40 M)⌉`, we have `2 ≤ ℓ`. -/
theorem two_le_two_mul_ceil_two_log {M : ℕ} (hM : 1 ≤ M) :
    2 ≤ 2 * Nat.ceil (2 * Real.log (40 * (M : ℝ))) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hceil : 1 ≤ Nat.ceil (2 * Real.log (40 * (M : ℝ))) :=
    Nat.ceil_pos.mpr (by linarith [Real.log_pos (by linarith : (1 : ℝ) < 40 * (M : ℝ))])
  omega

/-- Numerical block-product TV bound: for `M ≥ 1` and `ℓ = 2 * ⌈2 log(40 M)⌉`,
$\sqrt{2} M \sqrt{32^{-(\ell + 1)}} < 1 / 80$. -/
theorem sqrt_two_mul_M_mul_thirtyTwo_pow_lt {M : ℕ} (hM : 1 ≤ M) :
    let ℓ := 2 * Nat.ceil (2 * Real.log (40 * (M : ℝ)))
    √2 * (M : ℝ) * √((32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) < 1 / 80 := by
  intro ℓ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hℓ_ge : 4 * Real.log (40 * (M : ℝ)) ≤ (ℓ : ℝ) := by
    dsimp only [ℓ]; push_cast; linarith [Nat.le_ceil (2 * Real.log (40 * (M : ℝ)))]
  have hexp_le : (40 * (M : ℝ)) ^ 4 ≤ (32 : ℝ) ^ ℓ := calc
    (40 * (M : ℝ)) ^ 4
        = (Real.exp (Real.log (40 * (M : ℝ)))) ^ 4 := by rw [Real.exp_log (by linarith)]
    _ = Real.exp (4 * Real.log (40 * (M : ℝ))) := by
        simpa using (Real.exp_nat_mul (Real.log (40 * (M : ℝ))) 4).symm
    _ ≤ Real.exp (ℓ : ℝ) := Real.exp_le_exp.mpr hℓ_ge
    _ = (Real.exp 1) ^ ℓ := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (32 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos 1).le
        (by linarith [Real.exp_one_lt_three]) ℓ
  have h32_gt : (400 : ℝ) * (M : ℝ) ^ 2 < (32 : ℝ) ^ ℓ := by
    have h40_sq : (1 : ℝ) ≤ (40 * (M : ℝ)) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h40_sq (sq_nonneg (40 * (M : ℝ))),
      show (40 * (M : ℝ)) ^ 4 = (40 * (M : ℝ)) ^ 2 * (40 * (M : ℝ)) ^ 2 by ring]
  have hsq_lt : (√2 * (M : ℝ) * √((32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)))) ^ 2 < (1 / 80 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
      show (32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) = 1 / ((32 : ℝ) ^ ℓ * 32) by
        rw [zpow_neg, zpow_natCast, pow_succ, one_div],
      show 2 * (M : ℝ) ^ 2 * (1 / ((32 : ℝ) ^ ℓ * 32)) =
        (M : ℝ) ^ 2 / (16 * (32 : ℝ) ^ ℓ) by ring,
      show (1 / 80 : ℝ) ^ 2 = 1 / 6400 by norm_num, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √2 * (M : ℝ) * √((32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)))),
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 80)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
end FactorialTail

end Papers.arxiv_2610_10860
