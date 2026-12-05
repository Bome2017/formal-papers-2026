module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Shifted Half-Normal Mixtures and Density-Level Rejection Wrappers

This module develops the reusable probability primitives underlying the bivariate simulation
algorithms in Section 3 (`\label{sec: sim alg}`, lines 344--440) of Michael Grabchak,
*Exact Simulation from Tempered Stable Distributions with Infinite Variation ($\alpha \ge 1$)*,
`arXiv:2604.17732v1`:

1. **Shifted half-normal distribution**: the density `shiftedHalfNormalPDFReal`, its Lebesgue
   measure `shiftedHalfNormalMeasure`, identification with the translated folded-normal law
   `TauCeti.Probability.foldedNormalMeasure 0 σ`, and exact law of $\sigma |Z| + \mu$ for
   $Z \sim N(0, 1)$.
2. **Conditional location-scale half-normal mixture on $\mathbb{R} \times \mathbb{R}$**: the
   bivariate mixture density `halfNormalMixturePDFReal` and measure `halfNormalMixtureMeasure`
   realized by $(\mu(\Theta) + |Z| \sigma(\Theta), \Theta)$ for independent
   $\Theta \sim U(a, b)$ and $Z \sim N(0, 1)$.
3. **Two-component uniform-Bernoulli mixture simulation**: exact mixture law for the conditional
   selector `if U ≤ p₁ then Y₁ else Y₂` with $U \sim U(0, 1)$ independent of $Y_1, Y_2$.
4. **Density-level von Neumann rejection sampling on $\mathbb{R} \times \mathbb{R}$**: the
   acceptance ratio `densityRejectionRatio` bridging directly to
   `ProbabilityTheory.IsRejectionEnvelope`, `ProbabilityTheory.rejectionAcceptProb`,
   `ProbabilityTheory.rejectionAcceptedLaw`, and `ProbabilityTheory.geometricMeasure` in
   `PaperLib.Probability.MonteCarlo.RejectionSampling`.

## Main declarations

- `shiftedHalfNormalPDFReal`, `shiftedHalfNormalPDFReal_def`,
  `shiftedHalfNormalPDFReal_of_pos`, `shiftedHalfNormalPDFReal_of_le`,
  `shiftedHalfNormalPDFReal_nonneg`, `measurable_shiftedHalfNormalPDFReal`,
  `shiftedHalfNormalMeasure`, `shiftedHalfNormalMeasure_def`,
  `shiftedHalfNormalMeasure_eq_map_foldedNormal`, `hasLaw_shiftedHalfNormal`,
  `isProbabilityMeasure_shiftedHalfNormalMeasure`.
- `halfNormalMixturePDFReal`, `halfNormalMixturePDFReal_def`,
  `halfNormalMixturePDFReal_nonneg`, `measurable_halfNormalMixturePDFReal`,
  `halfNormalMixtureMeasure`, `halfNormalMixtureMeasure_def`,
  `hasLaw_halfNormalMixture`.
- `hasLaw_ite_uniform_le`.
- `densityRejectionRatio`, `densityRejectionRatio_def`,
  `isRejectionEnvelope_densityRejectionRatio`, `rejectionAcceptProb_densityRejectionRatio`,
  `rejectionAcceptedLaw_densityRejectionRatio`, `integral_trial_count_densityRejectionRatio`.

## Source correspondence

- `SimInfVar.tex` (Section 3):
  - Lines 402--406 (shifted half-normal density and $\sigma |Z| + \mu$ representation):
    `shiftedHalfNormalPDFReal`, `shiftedHalfNormalMeasure`,
    `shiftedHalfNormalMeasure_eq_map_foldedNormal`, `hasLaw_shiftedHalfNormal`,
    `isProbabilityMeasure_shiftedHalfNormalMeasure`.
  - Lines 381--388 and 406 (conditional half-normal mixture on $\mathbb{R} \times \mathbb{R}$):
    `halfNormalMixturePDFReal`, `halfNormalMixtureMeasure`, `hasLaw_halfNormalMixture`.
  - Algorithm 3 (`\label{alg: h}`, lines 408--420): `hasLaw_ite_uniform_le`.
  - Algorithm 4 (`\label{alg: g}`, lines 422--440): `densityRejectionRatio`,
    `isRejectionEnvelope_densityRejectionRatio`, `rejectionAcceptProb_densityRejectionRatio`,
    `rejectionAcceptedLaw_densityRejectionRatio`, `integral_trial_count_densityRejectionRatio`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_17732

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Shifted Half-Normal Distribution -/

section ShiftedHalfNormal

/-- Real-valued probability density of the shifted half-normal distribution with location
$\mu \in \mathbb{R}$ and scale $\sigma > 0$, supported on $(\mu, \infty)$ and totalized to $0$
for $\sigma \le 0$ or $x \le \mu$. -/
def shiftedHalfNormalPDFReal (μ σ x : ℝ) : ℝ :=
  if 0 < σ ∧ μ < x then
    Real.sqrt (2 / (Real.pi * σ ^ 2)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
  else 0

/-- Definitional unfolding of `shiftedHalfNormalPDFReal`. -/
theorem shiftedHalfNormalPDFReal_def (μ σ x : ℝ) :
    shiftedHalfNormalPDFReal μ σ x =
      if 0 < σ ∧ μ < x then
        Real.sqrt (2 / (Real.pi * σ ^ 2)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
      else 0 := rfl

/-- On $(\mu, \infty)$ at positive scale $\sigma > 0$, `shiftedHalfNormalPDFReal` evaluates to
$\sqrt{2 / (\pi \sigma^2)} \exp(-(x - \mu)^2 / (2 \sigma^2))$. -/
theorem shiftedHalfNormalPDFReal_of_pos {μ σ x : ℝ} (hσ : 0 < σ) (hx : μ < x) :
    shiftedHalfNormalPDFReal μ σ x =
      Real.sqrt (2 / (Real.pi * σ ^ 2)) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [shiftedHalfNormalPDFReal_def, ite_eq_left ⟨hσ, hx⟩]

/-- Outside the positive-scale, positive-shift regime $0 < \sigma \land \mu < x$,
`shiftedHalfNormalPDFReal` vanishes. -/
theorem shiftedHalfNormalPDFReal_of_not_pos {μ σ x : ℝ} (h : ¬ (0 < σ ∧ μ < x)) :
    shiftedHalfNormalPDFReal μ σ x = 0 := by
  rw [shiftedHalfNormalPDFReal_def, ite_eq_right h]

/-- For $x \le \mu$, `shiftedHalfNormalPDFReal μ σ x` vanishes. -/
@[simp]
theorem shiftedHalfNormalPDFReal_of_le {μ σ x : ℝ} (hx : x ≤ μ) :
    shiftedHalfNormalPDFReal μ σ x = 0 :=
  shiftedHalfNormalPDFReal_of_not_pos fun h ↦ (not_lt.mpr hx) h.2

/-- For nonpositive scale $\sigma \le 0$, `shiftedHalfNormalPDFReal μ σ x` vanishes. -/
@[simp]
theorem shiftedHalfNormalPDFReal_of_scale_nonpos {μ σ x : ℝ} (hσ : σ ≤ 0) :
    shiftedHalfNormalPDFReal μ σ x = 0 :=
  shiftedHalfNormalPDFReal_of_not_pos fun h ↦ (not_lt.mpr hσ) h.1

/-- The shifted half-normal density is nonnegative everywhere. -/
theorem shiftedHalfNormalPDFReal_nonneg (μ σ x : ℝ) : 0 ≤ shiftedHalfNormalPDFReal μ σ x := by
  by_cases h : 0 < σ ∧ μ < x
  · rw [shiftedHalfNormalPDFReal_of_pos h.1 h.2]
    positivity
  · rw [shiftedHalfNormalPDFReal_of_not_pos h]

/-- At positive scale $\sigma > 0$, `shiftedHalfNormalPDFReal μ σ x` is strictly positive if and
only if $\mu < x$. -/
theorem shiftedHalfNormalPDFReal_pos_iff {μ σ x : ℝ} (hσ : 0 < σ) :
    0 < shiftedHalfNormalPDFReal μ σ x ↔ μ < x := by
  by_cases hx : μ < x
  · rw [shiftedHalfNormalPDFReal_of_pos hσ hx]
    exact iff_of_true (by positivity) hx
  · rw [shiftedHalfNormalPDFReal_of_le (not_lt.mp hx)]
    exact iff_of_false (lt_irrefl 0) hx

/-- At positive scale $\sigma > 0$, `shiftedHalfNormalPDFReal μ σ x` equals the centered
folded-normal density `TauCeti.Probability.foldedNormalPDFReal 0 σ (x - μ)`. -/
theorem shiftedHalfNormalPDFReal_eq_foldedNormalPDFReal {μ σ x : ℝ} (hσ : 0 < σ) :
    shiftedHalfNormalPDFReal μ σ x = TauCeti.Probability.foldedNormalPDFReal 0 σ (x - μ) := by
  by_cases hx : μ < x
  · have hsub : 0 < x - μ := sub_pos.mpr hx
    rw [shiftedHalfNormalPDFReal_of_pos hσ hx,
      TauCeti.Probability.foldedNormalPDFReal_of_pos hσ hsub]
    have hcoeff : Real.sqrt (2 / (Real.pi * σ ^ 2)) =
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * 2 := by
      rw [Real.sqrt_div zero_le_two, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hσ.le, Real.sqrt_mul zero_le_two]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hσ.ne', hs2, hspi]
      exact Real.sq_sqrt zero_le_two
    have hexp : Real.exp (-((x - μ) - 0) ^ 2 / (2 * σ ^ 2)) +
        Real.exp (-((x - μ) + 0) ^ 2 / (2 * σ ^ 2)) =
        2 * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
      simp only [sub_zero, add_zero]
      ring
    rw [hcoeff, hexp]
    ring
  · have hle : x ≤ μ := not_lt.mp hx
    rw [shiftedHalfNormalPDFReal_of_le hle,
      TauCeti.Probability.foldedNormalPDFReal_of_nonpos (sub_nonpos.mpr hle)]

/-- The shifted half-normal density is jointly measurable in location, scale, and coordinate. -/
@[fun_prop]
theorem measurable_uncurry_shiftedHalfNormalPDFReal :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ shiftedHalfNormalPDFReal p.1.1 p.1.2 p.2 := by
  have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | 0 < p.1.2 ∧ p.1.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst.snd).inter
      (measurableSet_lt measurable_fst.fst measurable_snd)
  unfold shiftedHalfNormalPDFReal
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- For fixed location $\mu$ and scale $\sigma$, `shiftedHalfNormalPDFReal μ σ` is
measurable. -/
@[fun_prop]
theorem measurable_shiftedHalfNormalPDFReal (μ σ : ℝ) :
    Measurable (shiftedHalfNormalPDFReal μ σ) :=
  measurable_uncurry_shiftedHalfNormalPDFReal.comp
    (by fun_prop : Measurable fun x : ℝ ↦ ((μ, σ), x))

/-- The shifted half-normal measure on $\mathbb{R}$ with location $\mu$ and scale $\sigma$,
defined by Lebesgue `withDensity` of `shiftedHalfNormalPDFReal μ σ`. -/
def shiftedHalfNormalMeasure (μ σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedHalfNormalPDFReal μ σ x))

/-- Definitional unfolding of `shiftedHalfNormalMeasure`. -/
theorem shiftedHalfNormalMeasure_def (μ σ : ℝ) :
    shiftedHalfNormalMeasure μ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedHalfNormalPDFReal μ σ x)) := rfl

/-- For $\sigma > 0$, `shiftedHalfNormalMeasure μ σ` is the translation of the centered
folded-normal measure `TauCeti.Probability.foldedNormalMeasure 0 σ` by $\mu$. -/
theorem shiftedHalfNormalMeasure_eq_map_foldedNormal {μ σ : ℝ} (hσ : 0 < σ) :
    shiftedHalfNormalMeasure μ σ =
      (TauCeti.Probability.foldedNormalMeasure 0 σ).map (fun x ↦ x + μ) := by
  rw [TauCeti.Probability.foldedNormalMeasure_eq_withDensity,
    Measure.map_add_right_withDensity, shiftedHalfNormalMeasure_def]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [TauCeti.Probability.foldedNormalPDF_eq_ofReal,
    shiftedHalfNormalPDFReal_eq_foldedNormalPDFReal hσ]

/-- For $\sigma > 0$, `shiftedHalfNormalMeasure μ σ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_shiftedHalfNormalMeasure {μ σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (shiftedHalfNormalMeasure μ σ) := by
  rw [shiftedHalfNormalMeasure_eq_map_foldedNormal hσ]
  have : IsProbabilityMeasure (TauCeti.Probability.foldedNormalMeasure 0 σ) :=
    TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 hσ
  exact ⟨by rw [Measure.map_apply (measurable_add_const μ) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- If $Z \sim N(0, 1)$, $\sigma > 0$, and $\mu \in \mathbb{R}$, then $\sigma |Z| + \mu$ has law
`shiftedHalfNormalMeasure μ σ`. -/
theorem hasLaw_shiftedHalfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (μ : ℝ)
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ σ * |Z ω| + μ) (shiftedHalfNormalMeasure μ σ) P := by
  have habs : HasLaw (fun ω ↦ |Z ω|) (TauCeti.Probability.foldedNormalMeasure 0 1) P := by
    simpa using hZ.abs_gaussianReal_foldedNormalMeasure one_ne_zero
  have hmul : HasLaw (fun ω ↦ σ * |Z ω|) (TauCeti.Probability.foldedNormalMeasure 0 σ) P := by
    simpa [mul_zero, mul_one] using habs.const_mul_foldedNormalMeasure hσ
  have hadd : HasLaw (fun x : ℝ ↦ x + μ) (shiftedHalfNormalMeasure μ σ)
      (TauCeti.Probability.foldedNormalMeasure 0 σ) :=
    ⟨(measurable_add_const μ).aemeasurable, (shiftedHalfNormalMeasure_eq_map_foldedNormal hσ).symm⟩
  exact hadd.fun_comp hmul

/-- For $\sigma > 0$, `shiftedHalfNormalPDFReal μ σ` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_shiftedHalfNormalPDFReal {μ σ : ℝ} (hσ : 0 < σ) :
    Integrable (shiftedHalfNormalPDFReal μ σ) := by
  have : IsProbabilityMeasure (shiftedHalfNormalMeasure μ σ) :=
    isProbabilityMeasure_shiftedHalfNormalMeasure hσ
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (shiftedHalfNormalMeasure_def μ σ)
    (measurable_shiftedHalfNormalPDFReal μ σ).aemeasurable
    (ae_of_all _ (shiftedHalfNormalPDFReal_nonneg μ σ))

/-- For $\sigma > 0$, the shifted half-normal density integrates to $1$ over $\mathbb{R}$. -/
theorem integral_shiftedHalfNormalPDFReal {μ σ : ℝ} (hσ : 0 < σ) :
    ∫ x, shiftedHalfNormalPDFReal μ σ x = 1 := by
  have : IsProbabilityMeasure (shiftedHalfNormalMeasure μ σ) :=
    isProbabilityMeasure_shiftedHalfNormalMeasure hσ
  have h1 : ∫ x, (1 : ℝ) ∂(shiftedHalfNormalMeasure μ σ) = 1 := by simp
  rw [shiftedHalfNormalMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_shiftedHalfNormalPDFReal μ σ).aemeasurable
      (ae_of_all _ (shiftedHalfNormalPDFReal_nonneg μ σ))] at h1
  simpa using h1

end ShiftedHalfNormal

/-! ### 2. Conditional Location-Scale Half-Normal Mixture on `ℝ × ℝ` -/

section HalfNormalMixture

/-- Bivariate density $(x, \theta) \mapsto (b - a)^{-1} \mathbf{1}_{(a, b]}(\theta)\,
f_{\mathrm{HN}}(x; \mu(\theta), \sigma(\theta))$ of the conditional location-scale half-normal
mixture on $\mathbb{R} \times \mathbb{R}$. -/
def halfNormalMixturePDFReal (a b : ℝ) (μ σ : ℝ → ℝ) (x θ : ℝ) : ℝ :=
  if θ ∈ Set.Ioc a b then (b - a)⁻¹ * shiftedHalfNormalPDFReal (μ θ) (σ θ) x else 0

/-- Definitional unfolding of `halfNormalMixturePDFReal`. -/
theorem halfNormalMixturePDFReal_def (a b : ℝ) (μ σ : ℝ → ℝ) (x θ : ℝ) :
    halfNormalMixturePDFReal a b μ σ x θ =
      if θ ∈ Set.Ioc a b then (b - a)⁻¹ * shiftedHalfNormalPDFReal (μ θ) (σ θ) x else 0 := rfl

/-- Inside $(a, b]$, `halfNormalMixturePDFReal` equals $(b - a)^{-1}$ times the conditional
shifted half-normal density. -/
theorem halfNormalMixturePDFReal_of_mem {a b : ℝ} {μ σ : ℝ → ℝ} {x θ : ℝ}
    (hθ : θ ∈ Set.Ioc a b) :
    halfNormalMixturePDFReal a b μ σ x θ = (b - a)⁻¹ * shiftedHalfNormalPDFReal (μ θ) (σ θ) x := by
  rw [halfNormalMixturePDFReal_def, ite_eq_left hθ]

/-- Outside $(a, b]$, `halfNormalMixturePDFReal` vanishes. -/
@[simp]
theorem halfNormalMixturePDFReal_of_notMem {a b : ℝ} {μ σ : ℝ → ℝ} {x θ : ℝ}
    (hθ : θ ∉ Set.Ioc a b) :
    halfNormalMixturePDFReal a b μ σ x θ = 0 := by
  rw [halfNormalMixturePDFReal_def, ite_eq_right hθ]

/-- The bivariate conditional half-normal mixture density is nonnegative everywhere. -/
theorem halfNormalMixturePDFReal_nonneg (a b : ℝ) (μ σ : ℝ → ℝ) (x θ : ℝ) :
    0 ≤ halfNormalMixturePDFReal a b μ σ x θ := by
  by_cases hθ : θ ∈ Set.Ioc a b
  · rw [halfNormalMixturePDFReal_of_mem hθ]
    have hba : 0 ≤ b - a := sub_nonneg.mpr (hθ.1.le.trans hθ.2)
    exact mul_nonneg (inv_nonneg.mpr hba) (shiftedHalfNormalPDFReal_nonneg _ _ _)
  · rw [halfNormalMixturePDFReal_of_notMem hθ]

/-- When $\mu$ and $\sigma$ are measurable, `halfNormalMixturePDFReal a b μ σ` is jointly
measurable on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_halfNormalMixturePDFReal (a b : ℝ) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) :
    Measurable fun p : ℝ × ℝ ↦ halfNormalMixturePDFReal a b μ σ p.1 p.2 := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc a b} :=
    measurableSet_Ioc.preimage measurable_snd
  have hHN : Measurable fun p : ℝ × ℝ ↦ shiftedHalfNormalPDFReal (μ p.2) (σ p.2) p.1 :=
    measurable_uncurry_shiftedHalfNormalPDFReal.comp
      (((hμ.comp measurable_snd).prodMk (hσ.comp measurable_snd)).prodMk measurable_fst)
  unfold halfNormalMixturePDFReal
  exact Measurable.ite hset (measurable_const.mul hHN) measurable_const

/-- The conditional location-scale half-normal mixture measure on $\mathbb{R} \times \mathbb{R}$,
weighted against `volume.prod volume` by `halfNormalMixturePDFReal a b μ σ`. -/
def halfNormalMixtureMeasure (a b : ℝ) (μ σ : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity
    (fun p ↦ ENNReal.ofReal (halfNormalMixturePDFReal a b μ σ p.1 p.2))

/-- Definitional unfolding of `halfNormalMixtureMeasure`. -/
theorem halfNormalMixtureMeasure_def (a b : ℝ) (μ σ : ℝ → ℝ) :
    halfNormalMixtureMeasure a b μ σ =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (halfNormalMixturePDFReal a b μ σ p.1 p.2)) := rfl

private theorem map_halfNormalMixture_eq {a b : ℝ} (hab : a < b) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ_meas : Measurable σ)
    (hσ_pos : ∀ θ ∈ Set.Ioc a b, 0 < σ θ) :
    ((TauCeti.Probability.uniformMeasure a b).prod (ProbabilityTheory.gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ (μ q.1 + |q.2| * σ q.1, q.1)) =
      halfNormalMixtureMeasure a b μ σ := by
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (μ q.1 + |q.2| * σ q.1, q.1)
  have hT : Measurable T := by fun_prop
  have hba : 0 < b - a := sub_pos.mpr hab
  ext A hA
  rw [Measure.map_apply hT hA,
    Measure.prod_apply (hT hA),
    halfNormalMixtureMeasure_def, withDensity_apply _ hA]
  have hslice : ∀ θ ∈ Set.Ioc a b,
      ProbabilityTheory.gaussianReal 0 1 (Prod.mk θ ⁻¹' (T ⁻¹' A)) =
        ∫⁻ x : ℝ, A.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (shiftedHalfNormalPDFReal (μ p.2) (σ p.2) p.1))
          (x, θ) ∂volume := by
    intro θ hθ
    have hlaw : HasLaw (fun z : ℝ ↦ σ θ * |z| + μ θ)
        (shiftedHalfNormalMeasure (μ θ) (σ θ)) (ProbabilityTheory.gaussianReal 0 1) :=
      hasLaw_shiftedHalfNormal (hσ_pos θ hθ) (μ θ) HasLaw.id
    have hpre : Prod.mk θ ⁻¹' (T ⁻¹' A) =
        (fun z : ℝ ↦ σ θ * |z| + μ θ) ⁻¹' {x : ℝ | (x, θ) ∈ A} := by
      ext z
      simp only [T, mem_preimage, mem_ofPred_eq, add_comm, mul_comm]
    have hsec : MeasurableSet {x : ℝ | (x, θ) ∈ A} :=
      hA.preimage (measurable_id.prodMk measurable_const)
    rw [hpre, ← Measure.map_apply (by fun_prop) hsec, hlaw.map_eq,
      shiftedHalfNormalMeasure_def, withDensity_apply _ hsec, ← lintegral_indicator hsec]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (x, θ) ∈ A
    · simp [hx]
    · simp [hx]
  have hinv : (ENNReal.ofReal (b - a))⁻¹ = ENNReal.ofReal (b - a)⁻¹ :=
    (ENNReal.ofReal_inv_of_pos hba).symm
  rw [TauCeti.Probability.uniformMeasure_eq_smul, lintegral_smul_measure,
    smul_eq_mul, hinv, setLIntegral_congr_fun measurableSet_Ioc hslice,
    ← lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_left ?_
      exact ((measurable_uncurry_shiftedHalfNormalPDFReal.comp
        (((hμ.comp measurable_snd).prodMk
          (hσ_meas.comp measurable_snd)).prodMk measurable_fst)).ennreal_ofReal).indicator
        hA),
    ← lintegral_indicator measurableSet_Ioc]
  have hswap :
      (∫⁻ θ : ℝ, (Set.Ioc a b).indicator
        (fun θ ↦ ENNReal.ofReal (b - a)⁻¹ *
          ∫⁻ x : ℝ, A.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (shiftedHalfNormalPDFReal (μ p.2) (σ p.2) p.1)) (x, θ) ∂volume)
        θ ∂volume) =
      ∫⁻ θ : ℝ, ∫⁻ x : ℝ,
        A.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (halfNormalMixturePDFReal a b μ σ p.1 p.2)) (x, θ) ∂volume ∂volume := by
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioc a b
    · rw [indicator_of_mem hθ, ← lintegral_const_mul _ (by
        have hm : Measurable fun p : ℝ × ℝ ↦
            A.indicator (fun p : ℝ × ℝ ↦
              ENNReal.ofReal (shiftedHalfNormalPDFReal (μ p.2) (σ p.2) p.1)) p :=
          ((measurable_uncurry_shiftedHalfNormalPDFReal.comp
            (((hμ.comp measurable_snd).prodMk
              (hσ_meas.comp measurable_snd)).prodMk measurable_fst)).ennreal_ofReal).indicator hA
        exact hm.comp (measurable_id.prodMk measurable_const))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : (x, θ) ∈ A
      · simp only [indicator_of_mem hx, halfNormalMixturePDFReal_of_mem hθ,
          ENNReal.ofReal_mul (inv_nonneg.mpr hba.le)]
      · simp [indicator_of_notMem hx]
    · rw [indicator_of_notMem hθ]
      symm
      calc
        ∫⁻ x : ℝ, A.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (halfNormalMixturePDFReal a b μ σ p.1 p.2)) (x, θ) ∂volume
          = ∫⁻ _x : ℝ, 0 ∂volume := by
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : (x, θ) ∈ A
              · simp [indicator_of_mem hx, halfNormalMixturePDFReal_of_notMem hθ]
              · simp [indicator_of_notMem hx]
        _ = 0 := lintegral_zero
  rw [hswap, ← lintegral_prod_symm' _
    (((measurable_halfNormalMixturePDFReal a b hμ hσ_meas).ennreal_ofReal).indicator hA),
    lintegral_indicator hA]

/-- If $\Theta \sim U(a, b)$ and $Z \sim N(0, 1)$ are independent on $(\Omega, P)$ with $a < b$,
$\mu, \sigma$ measurable, and $\sigma(\theta) > 0$ on $(a, b]$, then
$(\mu(\Theta) + |Z| \sigma(\Theta), \Theta)$ has law `halfNormalMixtureMeasure a b μ σ`. -/
theorem hasLaw_halfNormalMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ Z : Ω → ℝ} {a b : ℝ} (hab : a < b) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ_meas : Measurable σ)
    (hσ_pos : ∀ θ ∈ Set.Ioc a b, 0 < σ θ) (hindep : IndepFun Θ Z P)
    (hΘ : HasLaw Θ (TauCeti.Probability.uniformMeasure a b) P)
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (μ (Θ ω) + |Z ω| * σ (Θ ω), Θ ω)) (halfNormalMixtureMeasure a b μ σ) P := by
  have hpair : HasLaw (fun ω ↦ (Θ ω, Z ω))
      ((TauCeti.Probability.uniformMeasure a b).prod (ProbabilityTheory.gaussianReal 0 1)) P :=
    hindep.hasLaw_prod hΘ hZ
  have hmap : HasLaw (fun q : ℝ × ℝ ↦ (μ q.1 + |q.2| * σ q.1, q.1))
      (halfNormalMixtureMeasure a b μ σ)
      ((TauCeti.Probability.uniformMeasure a b).prod (ProbabilityTheory.gaussianReal 0 1)) :=
    ⟨(by fun_prop : Measurable fun q : ℝ × ℝ ↦ (μ q.1 + |q.2| * σ q.1, q.1)).aemeasurable,
      map_halfNormalMixture_eq hab hμ hσ_meas hσ_pos⟩
  exact hmap.fun_comp hpair

/-- Under $a < b$, measurable $\mu, \sigma$, and $\sigma > 0$ on $(a, b]$,
`halfNormalMixtureMeasure a b μ σ` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_halfNormalMixtureMeasure {a b : ℝ} (hab : a < b) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ_pos : ∀ θ ∈ Set.Ioc a b, 0 < σ θ) :
    IsProbabilityMeasure (halfNormalMixtureMeasure a b μ σ) := by
  rw [← map_halfNormalMixture_eq hab hμ hσ_meas hσ_pos]
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Under $a < b$, measurable $\mu, \sigma$, and $\sigma > 0$ on $(a, b]$,
`halfNormalMixturePDFReal a b μ σ` is integrable against `volume.prod volume`. -/
theorem integrable_halfNormalMixturePDFReal {a b : ℝ} (hab : a < b) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ_pos : ∀ θ ∈ Set.Ioc a b, 0 < σ θ) :
    Integrable (fun p : ℝ × ℝ ↦ halfNormalMixturePDFReal a b μ σ p.1 p.2)
      (volume.prod volume) := by
  have : IsProbabilityMeasure (halfNormalMixtureMeasure a b μ σ) :=
    isProbabilityMeasure_halfNormalMixtureMeasure hab hμ hσ_meas hσ_pos
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (halfNormalMixtureMeasure_def a b μ σ)
    (measurable_halfNormalMixturePDFReal a b hμ hσ_meas).aemeasurable
    (ae_of_all _ fun p ↦ halfNormalMixturePDFReal_nonneg a b μ σ p.1 p.2)

/-- Under $a < b$, measurable $\mu, \sigma$, and $\sigma > 0$ on $(a, b]$,
`halfNormalMixturePDFReal a b μ σ` integrates to $1$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem integral_halfNormalMixturePDFReal {a b : ℝ} (hab : a < b) {μ σ : ℝ → ℝ}
    (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ_pos : ∀ θ ∈ Set.Ioc a b, 0 < σ θ) :
    ∫ p : ℝ × ℝ, halfNormalMixturePDFReal a b μ σ p.1 p.2 = 1 := by
  have : IsProbabilityMeasure (halfNormalMixtureMeasure a b μ σ) :=
    isProbabilityMeasure_halfNormalMixtureMeasure hab hμ hσ_meas hσ_pos
  have h1 : ∫ _p : ℝ × ℝ, (1 : ℝ) ∂(halfNormalMixtureMeasure a b μ σ) = 1 := by simp
  rw [halfNormalMixtureMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_halfNormalMixturePDFReal a b hμ hσ_meas).aemeasurable
      (ae_of_all _ fun p ↦ halfNormalMixturePDFReal_nonneg a b μ σ p.1 p.2)] at h1
  simpa [Measure.volume_eq_prod] using h1

end HalfNormalMixture

/-! ### 3. Two-Component Uniform-Bernoulli Mixture Simulation -/

section MixtureSimulation

private lemma uniformMeasure_zero_one_Iic {p₁ : ℝ} (hp₁_le : p₁ ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p₁) = ENNReal.ofReal p₁ := by
  have hinter : Set.Iic p₁ ∩ Set.Ioc 0 1 = Set.Ioc 0 p₁ := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨hx1, hx0, _⟩ ↦ ⟨hx0, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx1, hx0, hx1.trans hp₁_le⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    hinter, Real.volume_Ioc, sub_zero]

private lemma uniformMeasure_zero_one_Iic_compl {p₁ : ℝ} (hp₁ : 0 ≤ p₁) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p₁)ᶜ = ENNReal.ofReal (1 - p₁) := by
  have hinter : (Set.Iic p₁)ᶜ ∩ Set.Ioc 0 1 = Set.Ioc p₁ 1 := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Ioc]
    exact ⟨fun ⟨hx1, _, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hp₁.trans_lt hx1, hx2⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    hinter, Real.volume_Ioc]

/-- Two-component mixture simulation: if $U \sim U(0, 1)$, $Y_1$ has density $f_1$ with respect to
$\mu_0$, $Y_2$ has density $f_2$ with respect to $\mu_0$, $U$ is independent of each $Y_i$, and
$p_1, p_2 > 0$ satisfy $p_1 + p_2 = 1$, then `if U ≤ p₁ then Y₁ else Y₂` has density
$p_1 f_1 + p_2 f_2$ with respect to $\mu_0$. -/
theorem hasLaw_ite_uniform_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {U : Ω → ℝ} {Y₁ Y₂ : Ω → E}
    {μ₀ : Measure E} {f₁ f₂ : E → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY₁ : HasLaw Y₁ (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))) P)
    (hY₂ : HasLaw Y₂ (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) P)
    (hindep₁ : IndepFun U Y₁ P) (hindep₂ : IndepFun U Y₂ P) :
    HasLaw (fun ω ↦ if U ω ≤ p₁ then Y₁ ω else Y₂ ω)
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (p₁ * f₁ x + p₂ * f₂ x))) P := by
  have hp₁_le : p₁ ≤ 1 := by linarith
  have hp₂_eq : 1 - p₁ = p₂ := by linarith
  let U' := hU.aemeasurable.mk U
  let Y₁' := hY₁.aemeasurable.mk Y₁
  let Y₂' := hY₂.aemeasurable.mk Y₂
  have hae_eq : (fun ω ↦ if U ω ≤ p₁ then Y₁ ω else Y₂ ω) =ᵐ[P]
      (fun ω ↦ if U' ω ≤ p₁ then Y₁' ω else Y₂' ω) := by
    filter_upwards [hU.aemeasurable.ae_eq_mk, hY₁.aemeasurable.ae_eq_mk,
      hY₂.aemeasurable.ae_eq_mk] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hmeas_mk : Measurable (fun ω ↦ if U' ω ≤ p₁ then Y₁' ω else Y₂' ω) :=
    Measurable.ite (measurableSet_Iic.preimage hU.aemeasurable.measurable_mk)
      hY₁.aemeasurable.measurable_mk hY₂.aemeasurable.measurable_mk
  have haemeas : AEMeasurable (fun ω ↦ if U ω ≤ p₁ then Y₁ ω else Y₂ ω) P :=
    hmeas_mk.aemeasurable.congr hae_eq.symm
  refine ⟨haemeas, Measure.ext fun A hA ↦ ?_⟩
  have hpre : (fun ω ↦ if U ω ≤ p₁ then Y₁ ω else Y₂ ω) ⁻¹' A =
      (U ⁻¹' Set.Iic p₁ ∩ Y₁ ⁻¹' A) ∪ (U ⁻¹' (Set.Iic p₁)ᶜ ∩ Y₂ ⁻¹' A) := by
    ext ω
    by_cases hω : U ω ≤ p₁
    · simp [hω]
    · simp [hω, not_le.mp hω]
  have hdisj : Disjoint (U ⁻¹' Set.Iic p₁ ∩ Y₁ ⁻¹' A) (U ⁻¹' (Set.Iic p₁)ᶜ ∩ Y₂ ⁻¹' A) :=
    disjoint_left.mpr fun ω h1 h2 ↦ h2.1 h1.1
  have hnull₁ : NullMeasurableSet (U ⁻¹' Set.Iic p₁ ∩ Y₁ ⁻¹' A) P :=
    (hU.aemeasurable.nullMeasurable measurableSet_Iic).inter
      (hY₁.aemeasurable.nullMeasurable hA)
  have hnull₂ : NullMeasurableSet (U ⁻¹' (Set.Iic p₁)ᶜ ∩ Y₂ ⁻¹' A) P :=
    (hU.aemeasurable.nullMeasurable measurableSet_Iic.compl).inter
      (hY₂.aemeasurable.nullMeasurable hA)
  have hU₁ : P (U ⁻¹' Set.Iic p₁) = ENNReal.ofReal p₁ := by
    rw [← Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Iic, hU.map_eq,
      uniformMeasure_zero_one_Iic hp₁_le]
  have hU₂ : P (U ⁻¹' (Set.Iic p₁)ᶜ) = ENNReal.ofReal p₂ := by
    rw [← Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Iic.compl, hU.map_eq,
      uniformMeasure_zero_one_Iic_compl hp₁.le, hp₂_eq]
  have hAY₁ : P (Y₁ ⁻¹' A) = ∫⁻ x in A, ENNReal.ofReal (f₁ x) ∂μ₀ := by
    rw [← Measure.map_apply_of_aemeasurable hY₁.aemeasurable hA, hY₁.map_eq,
      withDensity_apply _ hA]
  have hAY₂ : P (Y₂ ⁻¹' A) = ∫⁻ x in A, ENNReal.ofReal (f₂ x) ∂μ₀ := by
    rw [← Measure.map_apply_of_aemeasurable hY₂.aemeasurable hA, hY₂.map_eq,
      withDensity_apply _ hA]
  rw [Measure.map_apply_of_aemeasurable haemeas hA, hpre,
    measure_union₀ hnull₂ hdisj.aedisjoint,
    hindep₁.measure_inter_preimage_eq_mul (Set.Iic p₁) A measurableSet_Iic hA,
    hindep₂.measure_inter_preimage_eq_mul (Set.Iic p₁)ᶜ A measurableSet_Iic.compl hA,
    hU₁, hU₂, hAY₁, hAY₂,
    ← lintegral_const_mul _ hf₁_meas.ennreal_ofReal,
    ← lintegral_const_mul _ hf₂_meas.ennreal_ofReal,
    ← lintegral_add_left (hf₁_meas.ennreal_ofReal.const_mul _),
    withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun x _ ↦ by
    rw [← ENNReal.ofReal_mul hp₁.le, ← ENNReal.ofReal_mul hp₂.le,
      ← ENNReal.ofReal_add (mul_nonneg hp₁.le (hf₁_nn x)) (mul_nonneg hp₂.le (hf₂_nn x))]

end MixtureSimulation

/-! ### 4. Density-Level Von Neumann Rejection Sampling on `ℝ × ℝ` -/

section DensityRejection

/-- Pointwise acceptance ratio $\varphi(p) = g^*(p) / (K h(p))$ for $h(p) > 0$, and $0$ when
$h(p) \le 0$. -/
def densityRejectionRatio (gStar h : ℝ × ℝ → ℝ) (K : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < h p then gStar p / (K * h p) else 0

/-- Definitional unfolding of `densityRejectionRatio`. -/
theorem densityRejectionRatio_def (gStar h : ℝ × ℝ → ℝ) (K : ℝ) (p : ℝ × ℝ) :
    densityRejectionRatio gStar h K p = if 0 < h p then gStar p / (K * h p) else 0 := rfl

/-- When $h(p) > 0$, `densityRejectionRatio gStar h K p` evaluates to $g^*(p) / (K h(p))$. -/
theorem densityRejectionRatio_of_pos {gStar h : ℝ × ℝ → ℝ} {K : ℝ} {p : ℝ × ℝ}
    (hp : 0 < h p) :
    densityRejectionRatio gStar h K p = gStar p / (K * h p) := by
  rw [densityRejectionRatio_def, ite_eq_left hp]

/-- When $h(p) \le 0$, `densityRejectionRatio gStar h K p` vanishes. -/
@[simp]
theorem densityRejectionRatio_of_nonpos {gStar h : ℝ × ℝ → ℝ} {K : ℝ} {p : ℝ × ℝ}
    (hp : h p ≤ 0) :
    densityRejectionRatio gStar h K p = 0 := by
  rw [densityRejectionRatio_def, ite_eq_right (not_lt.mpr hp)]

/-- Under $g^* \ge 0$ and $K > 0$, `densityRejectionRatio gStar h K` is nonnegative everywhere. -/
theorem densityRejectionRatio_nonneg {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_nn : ∀ p, 0 ≤ gStar p) (hK : 0 < K) (p : ℝ × ℝ) :
    0 ≤ densityRejectionRatio gStar h K p := by
  by_cases hp : 0 < h p
  · rw [densityRejectionRatio_of_pos hp]
    exact div_nonneg (hg_nn p) (mul_pos hK hp).le
  · rw [densityRejectionRatio_of_nonpos (not_lt.mp hp)]

/-- Measurability of `densityRejectionRatio gStar h K` when `gStar` and `h` are measurable. -/
@[fun_prop]
theorem measurable_densityRejectionRatio {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_meas : Measurable gStar) (hh_meas : Measurable h) :
    Measurable (densityRejectionRatio gStar h K) := by
  unfold densityRejectionRatio
  exact Measurable.ite (measurableSet_lt measurable_const hh_meas)
    (hg_meas.div (measurable_const.mul hh_meas)) measurable_const

private lemma mul_abs_densityRejectionRatio_eq {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_nn : ∀ p, 0 ≤ gStar p) (hh_nn : ∀ p, 0 ≤ h p) (hK : 0 < K)
    (henv : ∀ p, gStar p ≤ K * h p) (p : ℝ × ℝ) :
    h p * |densityRejectionRatio gStar h K p| = gStar p / K := by
  rw [abs_of_nonneg (densityRejectionRatio_nonneg hg_nn hK p)]
  by_cases hp : 0 < h p
  · rw [densityRejectionRatio_of_pos hp]
    have hp_ne : h p ≠ 0 := hp.ne'
    have hK_ne : K ≠ 0 := hK.ne'
    field_simp [hp_ne, hK_ne]
  · have hp0 : h p = 0 := le_antisymm (not_lt.mp hp) (hh_nn p)
    have hg0 : gStar p = 0 := by
      have hle : gStar p ≤ 0 := by simpa [hp0] using henv p
      exact le_antisymm hle (hg_nn p)
    simp [hp0, hg0]

/-- Under $g^* \ge 0$, $K > 0$, and $g^* \le K h$, the unit constant $1$ is a global rejection
envelope for `densityRejectionRatio gStar h K` on `Set.univ`. -/
theorem isRejectionEnvelope_densityRejectionRatio {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_nn : ∀ p, 0 ≤ gStar p) (hK : 0 < K) (henv : ∀ p, gStar p ≤ K * h p) :
    ProbabilityTheory.IsRejectionEnvelope Set.univ (densityRejectionRatio gStar h K) 1 := by
  refine ⟨zero_lt_one, fun p _ ↦ ?_⟩
  rw [abs_of_nonneg (densityRejectionRatio_nonneg hg_nn hK p)]
  by_cases hp : 0 < h p
  · rw [densityRejectionRatio_of_pos hp]
    exact (div_le_one (mul_pos hK hp)).mpr (henv p)
  · rw [densityRejectionRatio_of_nonpos (not_lt.mp hp)]
    exact zero_le_one

private lemma isFiniteMeasure_withDensity_prod {h : ℝ × ℝ → ℝ}
    (hh_nn : ∀ p, 0 ≤ h p) (hh_int : Integrable h (volume.prod volume)) :
    IsFiniteMeasure ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)]
  exact ENNReal.ofReal_lt_top

/-- Under the density-envelope hypotheses on $\mathbb{R} \times \mathbb{R}$, the single-trial
acceptance probability of rejection sampling from $h$ with ratio $\varphi = g^* / (K h)$ equals
$1 / K$. -/
theorem rejectionAcceptProb_densityRejectionRatio {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_meas : Measurable gStar) (hh_meas : Measurable h)
    (hg_nn : ∀ p, 0 ≤ gStar p) (hh_nn : ∀ p, 0 ≤ h p)
    (hh_int : Integrable h (volume.prod volume)) (hg_one : (∫ p, gStar p) = 1)
    (hK : 0 < K) (henv : ∀ p, gStar p ≤ K * h p) :
    ProbabilityTheory.rejectionAcceptProb
        ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p)))
        (densityRejectionRatio gStar h K) 1 =
      1 / K := by
  let ν : Measure (ℝ × ℝ) := (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_prod hh_nn hh_int
  have hφ_meas : Measurable (densityRejectionRatio gStar h K) :=
    measurable_densityRejectionRatio hg_meas hh_meas
  have hφ_env : ProbabilityTheory.IsAERejectionEnvelope ν (densityRejectionRatio gStar h K) 1 :=
    ⟨zero_lt_one, ae_of_all _ fun p ↦
      (isRejectionEnvelope_densityRejectionRatio hg_nn hK henv).2 p (mem_univ p)⟩
  rw [ProbabilityTheory.rejectionAcceptProb_eq hφ_meas hφ_env, inv_one, one_mul,
    TauCeti.Probability.integral_withDensity_ofReal hh_meas.aemeasurable (ae_of_all _ hh_nn)]
  simp_rw [smul_eq_mul, mul_abs_densityRejectionRatio_eq hg_nn hh_nn hK henv]
  rw [integral_div, ← Measure.volume_eq_prod ℝ ℝ, hg_one, one_div]

/-- Under the density-envelope hypotheses on $\mathbb{R} \times \mathbb{R}$, the accepted sample
law of rejection sampling from $h$ with ratio $\varphi = g^* / (K h)$ coincides with the target
density measure `μTarget`. -/
theorem rejectionAcceptedLaw_densityRejectionRatio {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_meas : Measurable gStar) (hh_meas : Measurable h)
    (hg_nn : ∀ p, 0 ≤ gStar p) (hh_nn : ∀ p, 0 ≤ h p)
    (hg_int : Integrable gStar (volume.prod volume)) (hg_one : (∫ p, gStar p) = 1)
    (hK : 0 < K) (henv : ∀ p, gStar p ≤ K * h p) :
    ProbabilityTheory.rejectionAcceptedLaw
        ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p)))
        (densityRejectionRatio gStar h K) 1 =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (gStar p)) := by
  let ν : Measure (ℝ × ℝ) := (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p))
  let φ : ℝ × ℝ → ℝ := densityRejectionRatio gStar h K
  have hφ_meas : Measurable φ := measurable_densityRejectionRatio hg_meas hh_meas
  have hφ_env : ProbabilityTheory.IsAERejectionEnvelope ν φ 1 :=
    ⟨zero_lt_one, ae_of_all _ fun p ↦
      (isRejectionEnvelope_densityRejectionRatio hg_nn hK henv).2 p (mem_univ p)⟩
  rw [ProbabilityTheory.rejectionAcceptedLaw_eq_rejectionTargetMeasure hφ_meas hφ_env]
  have hset : ∀ {s : Set (ℝ × ℝ)}, MeasurableSet s →
      ∫⁻ p in s, ENNReal.ofReal |φ p| ∂ν =
        ENNReal.ofReal K⁻¹ * ∫⁻ p in s, ENNReal.ofReal (gStar p) ∂(volume.prod volume) := by
    intro s hs
    have h1 : ν.restrict s =
        ((volume.prod volume).restrict s).withDensity (fun p ↦ ENNReal.ofReal (h p)) :=
      restrict_withDensity hs (fun p ↦ ENNReal.ofReal (h p))
    rw [h1, lintegral_withDensity_eq_lintegral_mul (g := fun p ↦ ENNReal.ofReal |φ p|) _
      hh_meas.ennreal_ofReal (continuous_abs.measurable.comp hφ_meas).ennreal_ofReal]
    simp_rw [Pi.mul_apply]
    have hprod : ∀ p : ℝ × ℝ, ENNReal.ofReal (h p) * ENNReal.ofReal |φ p| =
        ENNReal.ofReal K⁻¹ * ENNReal.ofReal (gStar p) := fun p ↦ by
      rw [← ENNReal.ofReal_mul (hh_nn p),
        mul_abs_densityRejectionRatio_eq hg_nn hh_nn hK henv p,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
    simp_rw [hprod]
    rw [lintegral_const_mul _ hg_meas.ennreal_ofReal]
  have huniv_g : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gStar p) ∂(volume.prod volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
      ← Measure.volume_eq_prod ℝ ℝ, hg_one, ENNReal.ofReal_one]
  have hc0 : ENNReal.ofReal K⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK)).ne'
  have hctop : ENNReal.ofReal K⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  ext s hs
  rw [ProbabilityTheory.rejectionTargetMeasure_apply ν φ hs, hset hs,
    ← setLIntegral_univ, hset MeasurableSet.univ, Measure.restrict_univ, huniv_g, mul_one,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul, withDensity_apply _ hs]

/-- When $K \ge 1$, the expected number of geometric trials until acceptance under the rejection
acceptance probability $p_{\mathrm{acc}} = 1 / K$ equals $K$. -/
theorem integral_trial_count_densityRejectionRatio {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_meas : Measurable gStar) (hh_meas : Measurable h)
    (hg_nn : ∀ p, 0 ≤ gStar p) (hh_nn : ∀ p, 0 ≤ h p)
    (hh_int : Integrable h (volume.prod volume)) (hg_one : (∫ p, gStar p) = 1)
    (hK : 0 < K) (henv : ∀ p, gStar p ≤ K * h p) (hK_ge : 1 ≤ K) :
    (∫ k : ℕ, ((k : ℝ) + 1) ∂(ProbabilityTheory.geometricMeasure
      ⟨ProbabilityTheory.rejectionAcceptProb
          ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p)))
          (densityRejectionRatio gStar h K) 1,
        ProbabilityTheory.rejectionAcceptProb_nonneg _ _ _,
        (rejectionAcceptProb_densityRejectionRatio hg_meas hh_meas hg_nn hh_nn
          hh_int hg_one hK henv).le.trans ((div_le_one hK).mpr hK_ge)⟩)) = K := by
  let p : unitInterval :=
    ⟨ProbabilityTheory.rejectionAcceptProb
        ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p)))
        (densityRejectionRatio gStar h K) 1,
      ProbabilityTheory.rejectionAcceptProb_nonneg _ _ _,
      (rejectionAcceptProb_densityRejectionRatio hg_meas hh_meas hg_nn hh_nn
        hh_int hg_one hK henv).le.trans ((div_le_one hK).mpr hK_ge)⟩
  have hp_val : (p : ℝ) = 1 / K :=
    rejectionAcceptProb_densityRejectionRatio hg_meas hh_meas hg_nn hh_nn
      hh_int hg_one hK henv
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 : (p : ℝ) = 0 := congrArg Subtype.val hp0
    rw [hp_val] at h0
    exact (one_div_pos.mpr hK).ne' h0
  rw [ProbabilityTheory.integral_add_one_geometricMeasure hp_ne, hp_val, one_div_one_div]

/-- For normalized integrable densities $g^*$ and $h$ satisfying $g^* \le K h$, the envelope
constant automatically satisfies $1 \le K$. -/
theorem one_le_of_density_envelope {gStar h : ℝ × ℝ → ℝ} {K : ℝ}
    (hg_int : Integrable gStar (volume.prod volume))
    (hh_int : Integrable h (volume.prod volume))
    (hg_one : (∫ p, gStar p) = 1) (hh_one : (∫ p, h p) = 1)
    (henv : ∀ p, gStar p ≤ K * h p) : 1 ≤ K := by
  have hle : (∫ p, gStar p) ≤ ∫ p, K * h p := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integral_mono hg_int (hh_int.const_mul K) henv
  rw [hg_one, integral_const_mul, hh_one, mul_one] at hle
  exact hle

end DensityRejection

end Papers.arxiv_2604_17732

end
