module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximillian Newman, "Rigidity of infinite
   exchangeable sequences with Gaussian marginals", arXiv:2606.18654,
   https://arxiv.org/abs/2606.18654. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_18654/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2606_18654.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.DeFinetti.Representation
import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
import TauCeti.Probability.Exchangeability.L2.Covariance
import TauCeti.Probability.Moments.Determinacy

/-!
# Four-Point Gaussian Rigidity and Aldous's Directing-Measure Characterization

This module formalizes the tilted moment-generating function method, four-point Gaussian rigidity,
and the complete equivalence of Aldous's Gaussian directing-measure representation for Maximillian
Newman's *Rigidity of infinite exchangeable sequences with Gaussian marginals* (`arXiv:2606.18654`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_18654.mgfDirecting`,
  `Papers.arxiv_2606_18654.mgfDirecting_def`,
  `Papers.arxiv_2606_18654.mgfDirecting_apply`,
  `Papers.arxiv_2606_18654.mgfDirecting_gaussianReal`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_mgfDirecting`: the moment-generating
  function $M_\eta(t) = \int_{\mathbb{R}} e^{tx}\, d\eta(x)$ of a real measure, its Gaussian
  evaluation, and Giry measurability on `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2606_18654.cgfDirecting`,
  `Papers.arxiv_2606_18654.cgfDirecting_def`,
  `Papers.arxiv_2606_18654.cgfDirecting_apply`,
  `Papers.arxiv_2606_18654.cgfDirecting_gaussianReal`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_cgfDirecting`: the logarithmic
  moment-generating function $K_\eta(t) = \log M_\eta(t)$, its Gaussian evaluation, and Giry
  measurability on `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2606_18654.tiltedMgf`,
  `Papers.arxiv_2606_18654.tiltedMgf_def`,
  `Papers.arxiv_2606_18654.tiltedMgf_apply`,
  `Papers.arxiv_2606_18654.tiltedMgf_gaussianReal`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_tiltedMgf`: the Gaussian-tilted
  moment-generating quantity $g_t(\eta) = \exp(K_\eta(t) - \frac{1 + \rho}{2} t^2)$.
* `Papers.arxiv_2606_18654.mulDefect`,
  `Papers.arxiv_2606_18654.mulDefect_def`,
  `Papers.arxiv_2606_18654.mulDefect_apply`,
  `Papers.arxiv_2606_18654.mulDefect_gaussianReal`,
  `Papers.arxiv_2606_18654.mulDefect_dirac_conv_gaussianReal`,
  `Papers.arxiv_2606_18654.measurable_probabilityMeasure_mulDefect`: the multiplicative defect
  $q_{a,b}(\eta) = g_a(\eta) g_b(\eta) - e^{2\rho ab} g_{a+b}(\eta)$ and its vanishing on shifted
  Gaussian laws $\delta_n * \gamma_{1-\rho}$ for $\rho \le 1$.
* `Papers.arxiv_2606_18654.lintegral_exp_sum_cgfDirecting_eq_of_injective`,
  `Papers.arxiv_2606_18654.lintegral_exp_sum_cgfDirecting_eq`,
  `Papers.arxiv_2606_18654.integrable_exp_sum_cgfDirecting_iff`,
  `Papers.arxiv_2606_18654.integral_exp_sum_cgfDirecting_eq`: conditional disintegration of
  exponential linear combinations $\mathbb{E}[\exp(\sum_i K_\eta(a_i))] =
  \mathbb{E}[\exp(\sum_i a_i X_i)]$.
* `Papers.arxiv_2606_18654.ae_mem_integrableExpSet_directing`,
  `Papers.arxiv_2606_18654.mgfDirecting_finite_and_cgfDirecting_continuous`: simultaneous almost
  sure finiteness and positivity of $M_\eta$, convexity of $K_\eta$, and continuity of $K_\eta$ on
  all of $\mathbb{R}$.
* `Papers.arxiv_2606_18654.integrable_prod_tiltedMgf_of_hasLaw_zero`,
  `Papers.arxiv_2606_18654.integral_prod_tiltedMgf_eq_of_hasLaw_zero`,
  `Papers.arxiv_2606_18654.integrable_prod_tiltedMgf`,
  `Papers.arxiv_2606_18654.integral_prod_tiltedMgf_eq`: mixed-moment formula for products
  $\prod_{i=1}^n g_{a_i}(\eta)$ under $n$-point equicorrelated Gaussian marginals.
* `Papers.arxiv_2606_18654.integrable_sq_mulDefect`,
  `Papers.arxiv_2606_18654.integral_sq_mulDefect_eq_zero`,
  `Papers.arxiv_2606_18654.mulDefect_ae_eq_zero`: vanishing of the $L^2$ norm of $q_{a,b}$ and
  almost sure vanishing $q_{a,b} = 0$ under four-point Gaussianity.
* `Papers.arxiv_2606_18654.exists_directing_eq_dirac_conv_gaussian`: Cauchy-functional-equation
  rigidity of $K_\eta$ and recovery of $\eta = \delta_N * \gamma_{1-\rho}$ almost surely from
  vanishing multiplicative defects.
* `Papers.arxiv_2606_18654.exists_gaussian_directing_of_fourPoint_gaussian`,
  `Papers.arxiv_2606_18654.isGaussianProcess_of_fourPoint_gaussian`: Newman's four-point Gaussian
  rigidity theorem both at the directing-measure level ($N \sim \gamma_\rho$ and
  $\eta = \delta_N * \gamma_{1-\rho}$ almost surely) and at the process level (`IsGaussianProcess`).
* `Papers.arxiv_2606_18654.isGaussianProcess_iff_exists_dirac_conv_gaussian`: full equivalence of
  Aldous's Gaussian de Finetti representation $\eta = \delta_M * \mu$.
* `Papers.arxiv_2606_18654.fourPoint_rigidity_correlatedProcess_half`: non-degenerate witness of
  four-point rigidity and Aldous's characterization at correlation $\rho = 1 / 2$.

## Source correspondence

* Section 1, Equation `\eqref{E: representation_result}` (`main.tex`, lines 107–111):
  `isGaussianProcess_iff_exists_dirac_conv_gaussian`.
* Section 1, Theorem 1.4 (, `main.tex`, lines 151–155) and Section 2, Proof of
  Theorem 1.4 (`main.tex`, lines 393–408):
  `exists_gaussian_directing_of_fourPoint_gaussian`,
  `isGaussianProcess_of_fourPoint_gaussian`.
* Section 2, Definitions (`main.tex`, lines 181–196, Equations `\eqref{E: g_defn}` and
  `\eqref{E: q_defn}`):
  `mgfDirecting`, `cgfDirecting`, `tiltedMgf`, `mulDefect`,
  `mulDefect_gaussianReal`, `mulDefect_dirac_conv_gaussianReal`.
* Section 2, Lemma 2.1 (, `main.tex`, lines 202–214):
  `lintegral_exp_sum_cgfDirecting_eq_of_injective`,
  `lintegral_exp_sum_cgfDirecting_eq`,
  `integrable_exp_sum_cgfDirecting_iff`,
  `integral_exp_sum_cgfDirecting_eq`.
* Section 2, Lemma 2.2 (, `main.tex`, lines 217–284):
  `ae_mem_integrableExpSet_directing`,
  `mgfDirecting_finite_and_cgfDirecting_continuous`.
* Section 2, Lemma 2.3 (, `main.tex`, lines 287–308):
  `integrable_prod_tiltedMgf_of_hasLaw_zero`,
  `integral_prod_tiltedMgf_eq_of_hasLaw_zero`,
  `integrable_prod_tiltedMgf`,
  `integral_prod_tiltedMgf_eq`.
* Section 2, Lemma 2.4 (, `main.tex`, lines 310–340):
  `integrable_sq_mulDefect`,
  `integral_sq_mulDefect_eq_zero`,
  `mulDefect_ae_eq_zero`.
* Section 2, Lemma 2.5 (, `main.tex`, lines 342–391):
  `exists_directing_eq_dirac_conv_gaussian`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_18654

/-! ### 1. Directing-measure moment-generating functions, Gaussian tilts, and multiplicative
defects -/

section TiltedMgfAndDefect

/-- Moment-generating function $M_\mu(t) = \int_{\mathbb{R}} e^{tx}\, d\mu(x)$ of a real measure
$\mu$ evaluated along the identity random variable. -/
noncomputable def mgfDirecting (μ : Measure ℝ) (t : ℝ) : ℝ :=
  mgf id μ t

/-- Definitional unfolding of `mgfDirecting`. -/
theorem mgfDirecting_def (μ : Measure ℝ) (t : ℝ) :
    mgfDirecting μ t = mgf id μ t := by
  rfl

@[simp, grind =]
theorem mgfDirecting_apply (μ : Measure ℝ) (t : ℝ) :
    mgfDirecting μ t = mgf id μ t := by
  rfl

/-- Moment-generating function of a univariate Gaussian measure `gaussianReal m v`. -/
theorem mgfDirecting_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    mgfDirecting (gaussianReal m v) t = Real.exp (m * t + v * t ^ 2 / 2) :=
  congrFun mgf_id_gaussianReal t

/-- Evaluating `mgfDirecting` at a fixed rate $t \in \mathbb{R}$ is measurable on
`ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_mgfDirecting (t : ℝ) :
    Measurable fun p : ProbabilityMeasure ℝ ↦ mgfDirecting (p : Measure ℝ) t := by
  have heq : (fun p : ProbabilityMeasure ℝ ↦ mgfDirecting (p : Measure ℝ) t) =
      fun p : ProbabilityMeasure ℝ ↦
        (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(p : Measure ℝ)).toReal := by
    ext p
    rw [mgfDirecting_apply, mgf]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      ((measurable_id.const_mul t).exp.aestronglyMeasurable)
  rw [heq]
  exact (measurable_probabilityMeasure_lintegral
    ((measurable_id.const_mul t).exp.ennreal_ofReal)).ennreal_toReal

/-- Logarithmic moment-generating function (cumulant-generating function)
$K_\mu(t) = \log M_\mu(t)$ of a real measure $\mu$. -/
noncomputable def cgfDirecting (μ : Measure ℝ) (t : ℝ) : ℝ :=
  cgf id μ t

/-- Definitional unfolding of `cgfDirecting`. -/
theorem cgfDirecting_def (μ : Measure ℝ) (t : ℝ) :
    cgfDirecting μ t = cgf id μ t := by
  rfl

@[simp, grind =]
theorem cgfDirecting_apply (μ : Measure ℝ) (t : ℝ) :
    cgfDirecting μ t = cgf id μ t := by
  rfl

/-- Logarithmic moment-generating function of `gaussianReal m v`. -/
theorem cgfDirecting_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    cgfDirecting (gaussianReal m v) t = m * t + v * t ^ 2 / 2 := by
  rw [cgfDirecting_apply, cgf, congrFun mgf_id_gaussianReal t, Real.log_exp]

/-- Evaluating `cgfDirecting` at a fixed rate $t \in \mathbb{R}$ is measurable on
`ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_cgfDirecting (t : ℝ) :
    Measurable fun p : ProbabilityMeasure ℝ ↦ cgfDirecting (p : Measure ℝ) t := by
  have heq : (fun p : ProbabilityMeasure ℝ ↦ cgfDirecting (p : Measure ℝ) t) =
      fun p : ProbabilityMeasure ℝ ↦ Real.log (mgfDirecting (p : Measure ℝ) t) := by
    ext p
    rfl
  rw [heq]
  exact Real.measurable_log.comp (measurable_probabilityMeasure_mgfDirecting t)

/-- Gaussian-tilted moment-generating quantity
$g_t(\mu) = \exp\bigl(K_\mu(t) - \frac{1 + \rho}{2} t^2\bigr)$ at correlation parameter
$\rho \in \mathbb{R}$. -/
noncomputable def tiltedMgf (ρ : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  Real.exp (cgfDirecting μ t - (1 + ρ) / 2 * t ^ 2)

/-- Definitional unfolding of `tiltedMgf`. -/
theorem tiltedMgf_def (ρ : ℝ) (μ : Measure ℝ) (t : ℝ) :
    tiltedMgf ρ μ t = Real.exp (cgfDirecting μ t - (1 + ρ) / 2 * t ^ 2) := by
  rfl

@[simp, grind =]
theorem tiltedMgf_apply (ρ : ℝ) (μ : Measure ℝ) (t : ℝ) :
    tiltedMgf ρ μ t = Real.exp (cgf id μ t - (1 + ρ) / 2 * t ^ 2) := by
  rfl

/-- Explicit evaluation of `tiltedMgf` on `gaussianReal n (1 - ρ).toNNReal` when $\rho \le 1$. -/
theorem tiltedMgf_gaussianReal {ρ : ℝ} (hρ : ρ ≤ 1) (n t : ℝ) :
    tiltedMgf ρ (gaussianReal n (1 - ρ).toNNReal) t = Real.exp (n * t - ρ * t ^ 2) := by
  rw [tiltedMgf_def, cgfDirecting_gaussianReal, Real.coe_toNNReal _ (sub_nonneg.mpr hρ)]
  congr 1
  ring

/-- Evaluating `tiltedMgf ρ` at a fixed rate $t \in \mathbb{R}$ is measurable on
`ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_tiltedMgf (ρ t : ℝ) :
    Measurable fun p : ProbabilityMeasure ℝ ↦ tiltedMgf ρ (p : Measure ℝ) t := by
  have heq : (fun p : ProbabilityMeasure ℝ ↦ tiltedMgf ρ (p : Measure ℝ) t) =
      fun p : ProbabilityMeasure ℝ ↦
        Real.exp (cgfDirecting (p : Measure ℝ) t - (1 + ρ) / 2 * t ^ 2) := by
    ext p
    rfl
  rw [heq]
  exact ((measurable_probabilityMeasure_cgfDirecting t).sub_const _).exp

/-- Multiplicative defect $q_{a,b}(\mu) = g_a(\mu) g_b(\mu) - e^{2\rho ab} g_{a+b}(\mu)$ measuring
deviation of `tiltedMgf` from Gaussian quadratic semi-multiplicativity. -/
noncomputable def mulDefect (ρ : ℝ) (μ : Measure ℝ) (a b : ℝ) : ℝ :=
  tiltedMgf ρ μ a * tiltedMgf ρ μ b - Real.exp (2 * ρ * a * b) * tiltedMgf ρ μ (a + b)

/-- Definitional unfolding of `mulDefect`. -/
theorem mulDefect_def (ρ : ℝ) (μ : Measure ℝ) (a b : ℝ) :
    mulDefect ρ μ a b =
      tiltedMgf ρ μ a * tiltedMgf ρ μ b - Real.exp (2 * ρ * a * b) * tiltedMgf ρ μ (a + b) := by
  rfl

@[simp, grind =]
theorem mulDefect_apply (ρ : ℝ) (μ : Measure ℝ) (a b : ℝ) :
    mulDefect ρ μ a b =
      Real.exp (cgf id μ a - (1 + ρ) / 2 * a ^ 2) *
          Real.exp (cgf id μ b - (1 + ρ) / 2 * b ^ 2) -
        Real.exp (2 * ρ * a * b) *
          Real.exp (cgf id μ (a + b) - (1 + ρ) / 2 * (a + b) ^ 2) := by
  rfl

/-- Evaluating `mulDefect ρ` at fixed rates $a, b \in \mathbb{R}$ is measurable on
`ProbabilityMeasure ℝ`. -/
theorem measurable_probabilityMeasure_mulDefect (ρ a b : ℝ) :
    Measurable fun p : ProbabilityMeasure ℝ ↦ mulDefect ρ (p : Measure ℝ) a b := by
  have heq : (fun p : ProbabilityMeasure ℝ ↦ mulDefect ρ (p : Measure ℝ) a b) =
      fun p : ProbabilityMeasure ℝ ↦
        tiltedMgf ρ (p : Measure ℝ) a * tiltedMgf ρ (p : Measure ℝ) b -
          Real.exp (2 * ρ * a * b) * tiltedMgf ρ (p : Measure ℝ) (a + b) := by
    ext p
    rfl
  rw [heq]
  exact ((measurable_probabilityMeasure_tiltedMgf ρ a).mul
    (measurable_probabilityMeasure_tiltedMgf ρ b)).sub
      ((measurable_probabilityMeasure_tiltedMgf ρ (a + b)).const_mul _)

/-- For $\rho \le 1$, the multiplicative defect vanishes identically on every Gaussian law
`gaussianReal n (1 - ρ).toNNReal`. -/
theorem mulDefect_gaussianReal {ρ : ℝ} (hρ : ρ ≤ 1) (n a b : ℝ) :
    mulDefect ρ (gaussianReal n (1 - ρ).toNNReal) a b = 0 := by
  rw [mulDefect_def, tiltedMgf_gaussianReal hρ n a, tiltedMgf_gaussianReal hρ n b,
    tiltedMgf_gaussianReal hρ n (a + b), ← Real.exp_add, ← Real.exp_add]
  have hexp : (n * a - ρ * a ^ 2) + (n * b - ρ * b ^ 2) =
      2 * ρ * a * b + (n * (a + b) - ρ * (a + b) ^ 2) := by
    ring
  rw [hexp, sub_self]

/-- For $\rho \le 1$, the multiplicative defect vanishes identically on every shifted Gaussian
measure $\delta_n * \gamma_{1-\rho}$. -/
theorem mulDefect_dirac_conv_gaussianReal {ρ : ℝ} (hρ : ρ ≤ 1) (n a b : ℝ) :
    mulDefect ρ (Measure.dirac n ∗ gaussianReal 0 (1 - ρ).toNNReal) a b = 0 := by
  rw [dirac_conv_gaussianReal_zero]
  exact mulDefect_gaussianReal hρ n a b

end TiltedMgfAndDefect

/-! ### 2. Exponential moment disintegration through the directing measure -/

section ExponentialKMoment

/-- Extended-nonnegative disintegration identity for exponential linear combinations along any
injective index tuple: if each $a_i$ almost surely belongs to `integrableExpSet id (η ω)`, then
$\mathbb{E}[\exp(\sum_i K_\eta(a_i))] = \mathbb{E}[\exp(\sum_i a_i X_{k(i)})]$ in
$\mathbb{R}_{\ge 0\infty}$. -/
theorem lintegral_exp_sum_cgfDirecting_eq_of_injective
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {n : ℕ} {k : Fin n → ℕ} (hk : Function.Injective k) (a : Fin n → ℝ)
    (ha : ∀ i : Fin n, ∀ᵐ ω ∂P, a i ∈ integrableExpSet id (η ω : Measure ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : Fin n, a i * X (k i) ω)) ∂P := by
  have ha_all : ∀ᵐ ω ∂P, ∀ i : Fin n, a i ∈ integrableExpSet id (η ω : Measure ℝ) :=
    ae_all_iff.mpr ha
  have hLHS :
      (fun ω ↦ ENNReal.ofReal (Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))))
        =ᵐ[P]
      fun ω ↦ ∏ i : Fin n, ∫⁻ x, ENNReal.ofReal (Real.exp (a i * x)) ∂(η ω : Measure ℝ) := by
    filter_upwards [ha_all] with ω hω
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.exp_nonneg _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hint : Integrable (fun x ↦ Real.exp (a i * id x)) (η ω : Measure ℝ) := hω i
    rw [cgfDirecting_apply, exp_cgf hint]
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hRHS : ∀ ω,
      ENNReal.ofReal (Real.exp (∑ i : Fin n, a i * X (k i) ω)) =
        ∏ i : Fin n, ENNReal.ofReal (Real.exp (a i * X (k i) ω)) := by
    intro ω
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.exp_nonneg _]
  rw [lintegral_congr_ae hLHS]
  simp_rw [hRHS]
  exact (conditionallyIIDWith_lintegral_prod hη hk
    (f := fun i x ↦ ENNReal.ofReal (Real.exp (a i * x)))
    (fun i ↦ ((measurable_id.const_mul (a i)).exp).ennreal_ofReal)).symm

/-- Prefix specialization of `lintegral_exp_sum_cgfDirecting_eq_of_injective` to the first $n$
coordinates $X_0, \dots, X_{n-1}$. -/
theorem lintegral_exp_sum_cgfDirecting_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i : Fin n, ∀ᵐ ω ∂P, a i ∈ integrableExpSet id (η ω : Measure ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : Fin n, a i * X i ω)) ∂P :=
  lintegral_exp_sum_cgfDirecting_eq_of_injective hη (Fin.val_injective (n := n)) a ha

private theorem integrable_nonneg_iff_lintegral_ofReal_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → ℝ}
    (hu_meas : AEStronglyMeasurable u P) (hu_nn : ∀ ω, 0 ≤ u ω) :
    Integrable u P ↔ (∫⁻ ω, ENNReal.ofReal (u ω) ∂P) < ⊤ := by
  have henorm : ∀ ω, ‖u ω‖ₑ = ENNReal.ofReal (u ω) := fun ω ↦ Real.eNorm_eq_ofReal (hu_nn ω)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hu_meas, ?_⟩⟩
  · simpa [HasFiniteIntegral, henorm] using h.hasFiniteIntegral
  · simpa [HasFiniteIntegral, henorm] using h

/-- Equivalence of Bochner integrability between $\exp(\sum_{i=0}^{n-1} K_\eta(a_i))$ and
$\exp(\sum_{i=0}^{n-1} a_i X_i)$ whenever each $a_i$ almost surely lies in
`integrableExpSet id (η ω)`. -/
theorem integrable_exp_sum_cgfDirecting_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i : Fin n, ∀ᵐ ω ∂P, a i ∈ integrableExpSet id (η ω : Measure ℝ)) :
    Integrable (fun ω ↦ Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))) P ↔
      Integrable (fun ω ↦ Real.exp (∑ i : Fin n, a i * X i ω)) P := by
  have hLHS_meas : Measurable
      (fun ω ↦ Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_probabilityMeasure_cgfDirecting (a i)).comp hη.measurable_directing).exp
  have hRHS_meas : AEMeasurable (fun ω ↦ Real.exp (∑ i : Fin n, a i * X i ω)) P :=
    (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ ↦
      (hη.aemeasurable i).const_mul (a i)).exp
  rw [integrable_nonneg_iff_lintegral_ofReal_lt_top hLHS_meas.aestronglyMeasurable
      (fun _ ↦ Real.exp_nonneg _),
    integrable_nonneg_iff_lintegral_ofReal_lt_top hRHS_meas.aestronglyMeasurable
      (fun _ ↦ Real.exp_nonneg _),
    lintegral_exp_sum_cgfDirecting_eq hη a ha]

/-- Bochner expectation identity $\mathbb{E}[\exp(\sum_{i=0}^{n-1} K_\eta(a_i))] =
\mathbb{E}[\exp(\sum_{i=0}^{n-1} a_i X_i)]$ under conditional independence and almost sure
pointwise finiteness of $M_\eta(a_i)$. -/
theorem integral_exp_sum_cgfDirecting_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i : Fin n, ∀ᵐ ω ∂P, a i ∈ integrableExpSet id (η ω : Measure ℝ)) :
    ∫ ω, Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i)) ∂P =
      ∫ ω, Real.exp (∑ i : Fin n, a i * X i ω) ∂P := by
  have hLHS_meas : Measurable
      (fun ω ↦ Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_probabilityMeasure_cgfDirecting (a i)).comp hη.measurable_directing).exp
  have hRHS_meas : AEMeasurable (fun ω ↦ Real.exp (∑ i : Fin n, a i * X i ω)) P :=
    (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ ↦
      (hη.aemeasurable i).const_mul (a i)).exp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hLHS_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hRHS_meas.aestronglyMeasurable,
    lintegral_exp_sum_cgfDirecting_eq hη a ha]

end ExponentialKMoment

/-! ### 3. Simultaneous finiteness, convexity, and continuity of the conditional cumulant-generating
function -/

section MgfFiniteAndContinuous

/-- If $X_0 \sim \mathcal{N}(0, 1)$ and $X$ is conditionally independent and identically distributed
given $\eta$, then for every fixed rate $t \in \mathbb{R}$, $x \mapsto e^{tx}$ is almost surely
integrable under $\eta(\omega)$. -/
theorem ae_mem_integrableExpSet_directing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) (t : ℝ) :
    ∀ᵐ ω ∂P, t ∈ integrableExpSet id (η ω : Measure ℝ) := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (t * x))
  have hf : Measurable f := ((measurable_id.const_mul t).exp).ennreal_ofReal
  have hX0_int : Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P :=
    hX0.integrable_fun_comp (integrable_exp_mul_gaussianReal t)
  have hX0_lt_top : (∫⁻ ω, f (X 0 ω) ∂P) < ⊤ :=
    (integrable_nonneg_iff_lintegral_ofReal_lt_top hX0_int.aestronglyMeasurable
      (fun _ ↦ Real.exp_nonneg _)).mp hX0_int
  have hlin_lt_top : (∫⁻ ω, (∫⁻ x, f x ∂(η ω : Measure ℝ)) ∂P) < ⊤ := by
    rwa [← conditionallyIIDWith_lintegral_single hη 0 hf]
  have hae_lt := ae_lt_top
    ((measurable_probabilityMeasure_lintegral hf).comp hη.measurable_directing) hlin_lt_top.ne
  filter_upwards [hae_lt] with ω hω
  exact (integrable_nonneg_iff_lintegral_ofReal_lt_top
    ((measurable_id.const_mul t).exp.aestronglyMeasurable)
    (fun _ ↦ Real.exp_nonneg _)).mpr hω

private theorem convexOn_and_continuous_cgfDirecting_of_forall_mem
    {μ : Measure ℝ} (hint : ∀ t : ℝ, t ∈ integrableExpSet id μ) :
    ConvexOn ℝ Set.univ (cgfDirecting μ) ∧ Continuous (cgfDirecting μ) := by
  have hint_eq : interior (integrableExpSet id μ) = Set.univ := by
    rw [Set.eq_univ_of_forall hint, interior_univ]
  have han : AnalyticOnNhd ℝ (cgf id μ) Set.univ := hint_eq ▸ analyticOnNhd_cgf
  have hcgf_eq : cgfDirecting μ = cgf id μ := rfl
  rw [hcgf_eq]
  have hcont : Continuous (cgf id μ) := continuousOn_univ.mp han.continuousOn
  refine ⟨?_, hcont⟩
  have han1 : AnalyticOnNhd ℝ (deriv (cgf id μ)) Set.univ := by
    simpa [iteratedDeriv_one] using han.iterated_deriv 1
  refine convexOn_of_deriv2_nonneg convex_univ hcont.continuousOn
    (han.mono interior_subset).differentiableOn
    (han1.mono interior_subset).differentiableOn fun x _ ↦ ?_
  have hx : x ∈ interior (integrableExpSet id μ) := hint_eq.symm ▸ Set.mem_univ x
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_two_cgf_eq_integral hx]
  exact div_nonneg
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    mgf_nonneg

/-- Under conditional independence given $\eta$ and $X_0 \sim \mathcal{N}(0, 1)$, there is an event
of full probability on which $M_\eta(t)$ is finite and strictly positive for all $t \in \mathbb{R}$
simultaneously, and $K_\eta$ is convex and continuous on $\mathbb{R}$. -/
theorem mgfDirecting_finite_and_cgfDirecting_continuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} (hη : ConditionallyIIDWith P X η)
    (hX0 : HasLaw (X 0) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P,
      (∀ t : ℝ, t ∈ integrableExpSet id (η ω : Measure ℝ)) ∧
        (∀ t : ℝ, 0 < mgfDirecting (η ω : Measure ℝ) t) ∧
        ConvexOn ℝ Set.univ (cgfDirecting (η ω : Measure ℝ)) ∧
        Continuous (cgfDirecting (η ω : Measure ℝ)) := by
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ∈ integrableExpSet id (η ω : Measure ℝ) :=
    ae_all_iff.mpr fun q ↦ ae_mem_integrableExpSet_directing hη hX0 (q : ℝ)
  filter_upwards [hae_rat] with ω hω
  have hint_all : ∀ t : ℝ, t ∈ integrableExpSet id (η ω : Measure ℝ) := fun t ↦
    integrable_exp_mul_of_le_of_le (hω (⌊t⌋ : ℚ)) (hω (⌈t⌉ : ℚ))
      (by exact_mod_cast Int.floor_le t) (by exact_mod_cast Int.le_ceil t)
  have hpos : ∀ t : ℝ, 0 < mgfDirecting (η ω : Measure ℝ) t := fun t ↦ by
    rw [mgfDirecting_apply]
    exact mgf_pos (hint_all t)
  obtain ⟨hconv, hcont⟩ := convexOn_and_continuous_cgfDirecting_of_forall_mem hint_all
  exact ⟨hint_all, hpos, hconv, hcont⟩

end MgfFiniteAndContinuous

/-! ### 4. Mixed moments of the Gaussian-tilted moment-generating function -/

section TiltedMoments

private theorem prod_tiltedMgf_eq_const_mul_exp_sum {n : ℕ} (ρ : ℝ) (μ : Measure ℝ)
    (a : Fin n → ℝ) :
    (∏ i : Fin n, tiltedMgf ρ μ (a i)) =
      Real.exp (-((1 + ρ) / 2) * ∑ i : Fin n, a i ^ 2) *
        Real.exp (∑ i : Fin n, cgfDirecting μ (a i)) := by
  simp_rw [tiltedMgf_def]
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Integrability of $\prod_{i=0}^{n-1} g_{a_i}(\eta)$ for general $n \in \mathbb{N}$ assuming
$X_0 \sim \mathcal{N}(0, 1)$ and $(X_0, \dots, X_{n-1})$ has equicorrelated Gaussian law. -/
theorem integrable_prod_tiltedMgf_of_hasLaw_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {n : ℕ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P)
    (hYn : HasEquicorrGaussianLaw (fun i : Fin n ↦ X i) ρ P) (a : Fin n → ℝ) :
    Integrable (fun ω ↦ ∏ i : Fin n, tiltedMgf ρ (η ω : Measure ℝ) (a i)) P := by
  have ha : ∀ i : Fin n, ∀ᵐ ω ∂P, a i ∈ integrableExpSet id (η ω : Measure ℝ) :=
    fun i ↦ ae_mem_integrableExpSet_directing hη hX0 (a i)
  have hintK :
      Integrable (fun ω ↦ Real.exp (∑ i : Fin n, cgfDirecting (η ω : Measure ℝ) (a i))) P :=
    (integrable_exp_sum_cgfDirecting_iff hη a ha).mpr (hYn.integrable_exp_sum a)
  simp_rw [prod_tiltedMgf_eq_const_mul_exp_sum]
  exact hintK.const_mul _

/-- Mixed-moment formula $\mathbb{E}[\prod_{i=0}^{n-1} g_{a_i}(\eta)] =
\exp\bigl(-\frac{\rho}{2}\sum_i a_i^2 + \rho \sum_{i < j} a_i a_j\bigr)$ for general
$n \in \mathbb{N}$ under $X_0 \sim \mathcal{N}(0, 1)$ and $n$-point equicorrelated Gaussianity. -/
theorem integral_prod_tiltedMgf_eq_of_hasLaw_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {n : ℕ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P)
    (hYn : HasEquicorrGaussianLaw (fun i : Fin n ↦ X i) ρ P) (a : Fin n → ℝ) :
    ∫ ω, (∏ i : Fin n, tiltedMgf ρ (η ω : Measure ℝ) (a i)) ∂P =
      Real.exp (-(ρ / 2) * (∑ i : Fin n, a i ^ 2) +
        ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j) := by
  have ha : ∀ i : Fin n, ∀ᵐ ω ∂P, a i ∈ integrableExpSet id (η ω : Measure ℝ) :=
    fun i ↦ ae_mem_integrableExpSet_directing hη hX0 (a i)
  simp_rw [prod_tiltedMgf_eq_const_mul_exp_sum]
  rw [integral_const_mul, integral_exp_sum_cgfDirecting_eq hη a ha, hYn.mgf_sum a, ← Real.exp_add]
  congr 1
  ring

/-- Integrability of $\prod_{i=0}^{n-1} g_{a_i}(\eta)$ for $n \ge 1$ under $n$-point equicorrelated
Gaussianity alone (which automatically entails $X_0 \sim \mathcal{N}(0, 1)$). -/
theorem integrable_prod_tiltedMgf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {n : ℕ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hn : 1 ≤ n)
    (hYn : HasEquicorrGaussianLaw (fun i : Fin n ↦ X i) ρ P) (a : Fin n → ℝ) :
    Integrable (fun ω ↦ ∏ i : Fin n, tiltedMgf ρ (η ω : Measure ℝ) (a i)) P :=
  integrable_prod_tiltedMgf_of_hasLaw_zero hη (hYn.hasLaw_coord ⟨0, hn⟩) hYn a

/-- Mixed-moment formula $\mathbb{E}[\prod_{i=0}^{n-1} g_{a_i}(\eta)] =
\exp\bigl(-\frac{\rho}{2}\sum_i a_i^2 + \rho \sum_{i < j} a_i a_j\bigr)$ for $n \ge 1$ under
$n$-point equicorrelated Gaussianity. -/
theorem integral_prod_tiltedMgf_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {n : ℕ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hn : 1 ≤ n)
    (hYn : HasEquicorrGaussianLaw (fun i : Fin n ↦ X i) ρ P) (a : Fin n → ℝ) :
    ∫ ω, (∏ i : Fin n, tiltedMgf ρ (η ω : Measure ℝ) (a i)) ∂P =
      Real.exp (-(ρ / 2) * (∑ i : Fin n, a i ^ 2) +
        ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j) :=
  integral_prod_tiltedMgf_eq_of_hasLaw_zero hη (hYn.hasLaw_coord ⟨0, hn⟩) hYn a

end TiltedMoments

/-! ### 5. Almost sure vanishing of the multiplicative defect under four-point Gaussianity -/

section MultiplicativeDefectZero

private theorem tilted_quad_exponent_eq {n : ℕ} (ρ : ℝ) (a : Fin n → ℝ) :
    -(ρ / 2) * (∑ i : Fin n, a i ^ 2) +
        ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j =
      (ρ / 2) * ((∑ i : Fin n, a i) ^ 2 - 2 * ∑ i : Fin n, a i ^ 2) := by
  have hid := (dotProduct_mulVec_equicorrMatrix n 1 a).symm.trans
    (dotProduct_mulVec_equicorrMatrix_eq_add_upper n 1 a)
  have hupper :
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j =
        (∑ i : Fin n, a i) ^ 2 - ∑ i : Fin n, a i ^ 2 := by
    linarith
  calc
    -(ρ / 2) * (∑ i : Fin n, a i ^ 2) +
        ρ * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j
        = -(ρ / 2) * (∑ i : Fin n, a i ^ 2) +
            (ρ / 2) * (2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), a i * a j) := by ring
    _ = (ρ / 2) * ((∑ i : Fin n, a i) ^ 2 - 2 * ∑ i : Fin n, a i ^ 2) := by
          rw [hupper]
          ring

private theorem sq_mulDefect_expand (ρ : ℝ) (μ : Measure ℝ) (a b : ℝ) :
    (mulDefect ρ μ a b) ^ 2 =
      (tiltedMgf ρ μ a ^ 2 * tiltedMgf ρ μ b ^ 2 -
        2 * Real.exp (2 * ρ * a * b) *
          (tiltedMgf ρ μ a * tiltedMgf ρ μ b * tiltedMgf ρ μ (a + b))) +
        Real.exp (4 * ρ * a * b) * tiltedMgf ρ μ (a + b) ^ 2 := by
  rw [mulDefect_def, sub_sq, mul_pow, mul_pow]
  have hexp2 : Real.exp (2 * ρ * a * b) ^ 2 = Real.exp (4 * ρ * a * b) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp2]
  ring

/-- Square-integrability of the multiplicative defect $q_{a,b}(\eta)$ under four-point
equicorrelated Gaussianity. -/
theorem integrable_sq_mulDefect
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (h4 : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ X i) ρ P) (a b : ℝ) :
    Integrable (fun ω ↦ (mulDefect ρ (η ω : Measure ℝ) a b) ^ 2) P := by
  have h3 : HasEquicorrGaussianLaw (fun i : Fin 3 ↦ X i) ρ P := by
    simpa using h4.comp_injective (Fin.castLE_injective (by decide : 3 ≤ 4))
  have h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P := by
    simpa using h4.comp_injective (Fin.castLE_injective (by decide : 2 ≤ 4))
  let v₄ : Fin 4 → ℝ := fun i ↦ match i with | 0 => a | 1 => a | 2 => b | 3 => b
  let v₃ : Fin 3 → ℝ := fun i ↦ match i with | 0 => a | 1 => b | 2 => a + b
  let v₂ : Fin 2 → ℝ := fun _ ↦ a + b
  have hint4 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) a ^ 2 * tiltedMgf ρ (η ω : Measure ℝ) b ^ 2) P := by
    refine (integrable_prod_tiltedMgf hη (by decide) h4 v₄).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_four]
    dsimp [v₄]
    ring
  have hint3 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) a * tiltedMgf ρ (η ω : Measure ℝ) b *
        tiltedMgf ρ (η ω : Measure ℝ) (a + b)) P := by
    refine (integrable_prod_tiltedMgf hη (by decide) h3 v₃).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_three]
  have hint2 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) (a + b) ^ 2) P := by
    refine (integrable_prod_tiltedMgf hη (by decide) h2 v₂).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_two]
    dsimp [v₂]
    ring
  simp_rw [sq_mulDefect_expand]
  exact (hint4.sub (hint3.const_mul _)).add (hint2.const_mul _)

/-- Under four-point equicorrelated Gaussianity, the $L^2$ expectation $\mathbb{E}[q_{a,b}(\eta)^2]$
vanishes for every $a, b \in \mathbb{R}$. -/
theorem integral_sq_mulDefect_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (h4 : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ X i) ρ P) (a b : ℝ) :
    ∫ ω, (mulDefect ρ (η ω : Measure ℝ) a b) ^ 2 ∂P = 0 := by
  have h3 : HasEquicorrGaussianLaw (fun i : Fin 3 ↦ X i) ρ P := by
    simpa using h4.comp_injective (Fin.castLE_injective (by decide : 3 ≤ 4))
  have h2 : HasEquicorrGaussianLaw (fun i : Fin 2 ↦ X i) ρ P := by
    simpa using h4.comp_injective (Fin.castLE_injective (by decide : 2 ≤ 4))
  let v₄ : Fin 4 → ℝ := fun i ↦ match i with | 0 => a | 1 => a | 2 => b | 3 => b
  let v₃ : Fin 3 → ℝ := fun i ↦ match i with | 0 => a | 1 => b | 2 => a + b
  let v₂ : Fin 2 → ℝ := fun _ ↦ a + b
  have hprod4 : ∀ ω,
      tiltedMgf ρ (η ω : Measure ℝ) a ^ 2 * tiltedMgf ρ (η ω : Measure ℝ) b ^ 2 =
        ∏ i : Fin 4, tiltedMgf ρ (η ω : Measure ℝ) (v₄ i) := by
    intro ω
    rw [Fin.prod_univ_four]
    dsimp [v₄]
    ring
  have hprod3 : ∀ ω,
      tiltedMgf ρ (η ω : Measure ℝ) a * tiltedMgf ρ (η ω : Measure ℝ) b *
          tiltedMgf ρ (η ω : Measure ℝ) (a + b) =
        ∏ i : Fin 3, tiltedMgf ρ (η ω : Measure ℝ) (v₃ i) := by
    intro ω
    rw [Fin.prod_univ_three]
  have hprod2 : ∀ ω,
      tiltedMgf ρ (η ω : Measure ℝ) (a + b) ^ 2 =
        ∏ i : Fin 2, tiltedMgf ρ (η ω : Measure ℝ) (v₂ i) := by
    intro ω
    rw [Fin.prod_univ_two]
    dsimp [v₂]
    ring
  have hint4 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) a ^ 2 * tiltedMgf ρ (η ω : Measure ℝ) b ^ 2) P := by
    simp_rw [hprod4]
    exact integrable_prod_tiltedMgf hη (by decide) h4 v₄
  have hint3 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) a * tiltedMgf ρ (η ω : Measure ℝ) b *
        tiltedMgf ρ (η ω : Measure ℝ) (a + b)) P := by
    simp_rw [hprod3]
    exact integrable_prod_tiltedMgf hη (by decide) h3 v₃
  have hint3c : Integrable
      (fun ω ↦ 2 * Real.exp (2 * ρ * a * b) *
        (tiltedMgf ρ (η ω : Measure ℝ) a * tiltedMgf ρ (η ω : Measure ℝ) b *
          tiltedMgf ρ (η ω : Measure ℝ) (a + b))) P :=
    hint3.const_mul _
  have hint43 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) a ^ 2 * tiltedMgf ρ (η ω : Measure ℝ) b ^ 2 -
        2 * Real.exp (2 * ρ * a * b) *
          (tiltedMgf ρ (η ω : Measure ℝ) a * tiltedMgf ρ (η ω : Measure ℝ) b *
            tiltedMgf ρ (η ω : Measure ℝ) (a + b))) P :=
    hint4.sub hint3c
  have hint2 : Integrable
      (fun ω ↦ tiltedMgf ρ (η ω : Measure ℝ) (a + b) ^ 2) P := by
    simp_rw [hprod2]
    exact integrable_prod_tiltedMgf hη (by decide) h2 v₂
  have hint2c : Integrable
      (fun ω ↦ Real.exp (4 * ρ * a * b) * tiltedMgf ρ (η ω : Measure ℝ) (a + b) ^ 2) P :=
    hint2.const_mul _
  have hval4 :
      ∫ ω, tiltedMgf ρ (η ω : Measure ℝ) a ^ 2 * tiltedMgf ρ (η ω : Measure ℝ) b ^ 2 ∂P =
        Real.exp (4 * ρ * a * b) := by
    simp_rw [hprod4]
    rw [integral_prod_tiltedMgf_eq hη (by decide) h4 v₄, tilted_quad_exponent_eq]
    congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp [v₄]
    ring
  have hval3 :
      ∫ ω, tiltedMgf ρ (η ω : Measure ℝ) a * tiltedMgf ρ (η ω : Measure ℝ) b *
          tiltedMgf ρ (η ω : Measure ℝ) (a + b) ∂P =
        Real.exp (2 * ρ * a * b) := by
    simp_rw [hprod3]
    rw [integral_prod_tiltedMgf_eq hη (by decide) h3 v₃, tilted_quad_exponent_eq]
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [v₃]
    ring
  have hval2 :
      ∫ ω, tiltedMgf ρ (η ω : Measure ℝ) (a + b) ^ 2 ∂P = 1 := by
    simp_rw [hprod2]
    rw [integral_prod_tiltedMgf_eq hη (by decide) h2 v₂, tilted_quad_exponent_eq]
    have hz : (ρ / 2) * ((∑ i : Fin 2, v₂ i) ^ 2 - 2 * ∑ i : Fin 2, v₂ i ^ 2) = 0 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [v₂]
      ring
    rw [hz, Real.exp_zero]
  simp_rw [sq_mulDefect_expand]
  rw [integral_add hint43 hint2c, integral_sub hint4 hint3c,
    integral_const_mul, integral_const_mul, hval4, hval3, hval2]
  have hexp_mul :
      Real.exp (2 * ρ * a * b) * Real.exp (2 * ρ * a * b) = Real.exp (4 * ρ * a * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (4 * ρ * a * b) -
        2 * Real.exp (2 * ρ * a * b) * Real.exp (2 * ρ * a * b) +
        Real.exp (4 * ρ * a * b) * 1
        = Real.exp (4 * ρ * a * b) -
            2 * (Real.exp (2 * ρ * a * b) * Real.exp (2 * ρ * a * b)) +
            Real.exp (4 * ρ * a * b) := by ring
    _ = 0 := by
          rw [hexp_mul]
          ring

/-- Under conditional independence given $\eta$ and four-point equicorrelated Gaussianity, the
multiplicative defect $q_{a,b}(\eta)$ vanishes almost surely for every $a, b \in \mathbb{R}$. -/
theorem mulDefect_ae_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (h4 : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ X i) ρ P) (a b : ℝ) :
    ∀ᵐ ω ∂P, mulDefect ρ (η ω : Measure ℝ) a b = 0 := by
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_sq_mulDefect hη h4 a b)).mp (integral_sq_mulDefect_eq_zero hη h4 a b)
  filter_upwards [hae_sq] with ω hω using sq_eq_zero_iff.mp hω

end MultiplicativeDefectZero

/-! ### 6. Directing-measure decomposition from vanishing multiplicative defects -/

section DirectingDecomposition

private theorem cgfDirecting_add_of_mulDefect_eq_zero {ρ : ℝ} {μ : Measure ℝ} {a b : ℝ}
    (hq : mulDefect ρ μ a b = 0) :
    cgfDirecting μ (a + b) = cgfDirecting μ a + cgfDirecting μ b + (1 - ρ) * a * b := by
  have hexp_eq :
      Real.exp ((cgfDirecting μ a - (1 + ρ) / 2 * a ^ 2) +
          (cgfDirecting μ b - (1 + ρ) / 2 * b ^ 2)) =
        Real.exp (2 * ρ * a * b + (cgfDirecting μ (a + b) - (1 + ρ) / 2 * (a + b) ^ 2)) := by
    rw [Real.exp_add, Real.exp_add]
    exact sub_eq_zero.mp (by rwa [mulDefect_def, tiltedMgf_def, tiltedMgf_def, tiltedMgf_def] at hq)
  have hlin := Real.exp_injective hexp_eq
  linarith

private theorem continuous_eq_mul_of_rat_add {L : ℝ → ℝ} (hL_cont : Continuous L)
    (hL_add : ∀ a b : ℚ, L ((a : ℝ) + (b : ℝ)) = L (a : ℝ) + L (b : ℝ)) (t : ℝ) :
    L t = L 1 * t := by
  have h0 : L 0 = 0 := by
    have h00 := hL_add 0 0
    simp at h00
    linarith
  have hnat_mul : ∀ (m : ℕ) (r : ℚ), L ((m : ℝ) * (r : ℝ)) = (m : ℝ) * L (r : ℝ) := by
    intro m r
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have hcast : ((m + 1 : ℕ) : ℝ) * (r : ℝ) = ((m * r : ℚ) : ℝ) + (r : ℝ) := by
        push_cast
        ring
      have ih' : L (((m * r : ℚ) : ℝ)) = (m : ℝ) * L (r : ℝ) := by
        simpa [Rat.cast_mul, Rat.cast_natCast] using ih
      rw [hcast, hL_add (m * r) r, ih']
      push_cast
      ring
  have hnat : ∀ n : ℕ, L (n : ℝ) = (n : ℝ) * L 1 := fun n ↦ by
    simpa using hnat_mul n 1
  have hint : ∀ z : ℤ, L (z : ℝ) = (z : ℝ) * L 1 := by
    intro z
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simpa using hnat n
    · have hneg := hL_add (-n) n
      simp only [neg_add_cancel, h0, Rat.cast_neg, Rat.cast_natCast] at hneg
      push_cast
      linarith [hnat n, hneg]
  have hrat : ∀ q : ℚ, L (q : ℝ) = L 1 * (q : ℝ) := by
    intro q
    have hden_ne_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hden_ne_r : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : ((q.den : ℚ) * q : ℚ) = (q.num : ℚ) := by
      calc
        (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
          congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
        _ = (q.num : ℚ) := mul_div_cancel₀ _ hden_ne_q
    have hmul_q : (q.den : ℝ) * L (q : ℝ) = (q.num : ℝ) * L 1 := by
      calc
        (q.den : ℝ) * L (q : ℝ) = L ((q.den : ℝ) * (q : ℝ)) := (hnat_mul q.den q).symm
        _ = L (((q.den : ℚ) * q : ℚ) : ℝ) := by push_cast; rfl
        _ = L ((q.num : ℤ) : ℝ) := by rw [hq_eq]; norm_cast
        _ = (q.num : ℝ) * L 1 := hint q.num
    apply mul_left_cancel₀ hden_ne_r
    rw [hmul_q, Rat.cast_def]
    calc
      (q.num : ℝ) * L 1 = L 1 * ((q.den : ℝ) * ((q.num : ℝ) / (q.den : ℝ))) := by
        rw [mul_div_cancel₀ _ hden_ne_r, mul_comm]
      _ = (q.den : ℝ) * (L 1 * ((q.num : ℝ) / (q.den : ℝ))) := by ring
  have hfun : L = fun s : ℝ ↦ L 1 * s :=
    Continuous.ext_on Rat.denseRange_cast hL_cont (continuous_const.mul continuous_id)
      (by rintro _ ⟨q, rfl⟩; exact hrat q)
  exact congrFun hfun t

/-- If $X_0 \sim \mathcal{N}(0, 1)$, $\rho \le 1$, and for each fixed $a, b \in \mathbb{R}$ the
multiplicative defect $q_{a,b}(\eta)$ vanishes almost surely, then there exists a measurable random
variable $N$ such that almost surely $K_\eta(t) = N t + \frac{1 - \rho}{2} t^2$ for all
$t \in \mathbb{R}$ and $\eta = \delta_N * \gamma_{1-\rho}$. -/
theorem exists_directing_eq_dirac_conv_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η) (hX0 : HasLaw (X 0) (gaussianReal 0 1) P)
    (hρ : ρ ≤ 1) (hq : ∀ a b : ℝ, ∀ᵐ ω ∂P, mulDefect ρ (η ω : Measure ℝ) a b = 0) :
    ∃ N : Ω → ℝ,
      Measurable N ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ, cgfDirecting (η ω : Measure ℝ) t = N ω * t + (1 - ρ) / 2 * t ^ 2) ∧
        (∀ᵐ ω ∂P, (η ω : Measure ℝ) = Measure.dirac (N ω) ∗ gaussianReal 0 (1 - ρ).toNNReal) := by
  let N : Ω → ℝ := fun ω ↦ cgfDirecting (η ω : Measure ℝ) 1 - (1 - ρ) / 2
  have hN_meas : Measurable N :=
    ((measurable_probabilityMeasure_cgfDirecting 1).comp hη.measurable_directing).sub_const _
  have hq_rat : ∀ᵐ ω ∂P, ∀ p : ℚ × ℚ, mulDefect ρ (η ω : Measure ℝ) (p.1 : ℝ) (p.2 : ℝ) = 0 :=
    ae_all_iff.mpr fun p ↦ hq (p.1 : ℝ) (p.2 : ℝ)
  have hquad :
      ∀ᵐ ω ∂P, (∀ t : ℝ, t ∈ integrableExpSet id (η ω : Measure ℝ)) ∧
        (∀ t : ℝ, cgfDirecting (η ω : Measure ℝ) t = N ω * t + (1 - ρ) / 2 * t ^ 2) := by
    filter_upwards [mgfDirecting_finite_and_cgfDirecting_continuous hη hX0, hq_rat] with
      ω ⟨hint, _, _, hcont⟩ hω_rat
    refine ⟨hint, fun t ↦ ?_⟩
    let L : ℝ → ℝ := fun s ↦ cgfDirecting (η ω : Measure ℝ) s - (1 - ρ) / 2 * s ^ 2
    have hL_cont : Continuous L := hcont.sub (by fun_prop)
    have hL_add : ∀ a b : ℚ, L ((a : ℝ) + (b : ℝ)) = L (a : ℝ) + L (b : ℝ) := by
      intro a b
      have hK := cgfDirecting_add_of_mulDefect_eq_zero (hω_rat (a, b))
      dsimp only [L]
      rw [hK]
      ring
    have hLt := continuous_eq_mul_of_rat_add hL_cont hL_add t
    have hL1 : L 1 = N ω := by
      dsimp only [L, N]
      ring
    rw [hL1] at hLt
    dsimp only [L] at hLt
    linarith
  refine ⟨N, hN_meas, ?_, ?_⟩
  · filter_upwards [hquad] with ω hω using hω.2
  · filter_upwards [hquad] with ω ⟨hint, hK⟩
    have hmgf_eq : mgf id (gaussianReal (N ω) (1 - ρ).toNNReal) = mgf id (η ω : Measure ℝ) := by
      ext t
      rw [congrFun mgf_id_gaussianReal t, Real.coe_toNNReal _ (sub_nonneg.mpr hρ),
        ← exp_cgf (hint t), ← cgfDirecting_apply, hK t]
      congr 1
      ring
    have hmeas_eq : gaussianReal (N ω) (1 - ρ).toNNReal = (η ω : Measure ℝ) :=
      TauCeti.Measure.ext_of_mgf (by simp) (Filter.EventuallyEq.of_eq hmgf_eq)
    rw [← hmeas_eq, dirac_conv_gaussianReal_zero]

end DirectingDecomposition

/-! ### 7. Four-point Gaussian rigidity and Aldous's equivalence -/

section MainRigidityAndAldous

/-- Directing-measure form of four-point Gaussian rigidity: if $X$ is conditionally independent and
identically distributed given $\eta$ and $(X_0, X_1, X_2, X_3)$ is a centered equicorrelated
Gaussian vector with correlation $\rho$, then there exists a measurable random variable
$N \sim \mathcal{N}(0, \rho)$ such that $\eta = \delta_N * \gamma_{1-\rho}$ almost surely. -/
theorem exists_gaussian_directing_of_fourPoint_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {η : Ω → ProbabilityMeasure ℝ} {ρ : ℝ}
    (hη : ConditionallyIIDWith P X η)
    (h4 : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ X i) ρ P) :
    ∃ N : Ω → ℝ,
      Measurable N ∧
        HasLaw N (gaussianReal 0 ρ.toNNReal) P ∧
        (∀ᵐ ω ∂P, (η ω : Measure ℝ) = Measure.dirac (N ω) ∗ gaussianReal 0 (1 - ρ).toNNReal) := by
  have := h4.isProbabilityMeasure
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_exchangeable_of_hasEquicorrGaussianLaw hη.aemeasurable hη.exchangeable h4 (by decide)
  have hX0 : HasLaw (X 0) (gaussianReal 0 1) P := h4.hasLaw_coord 0
  obtain ⟨N, hN_meas, hN_cgf, hN_repr⟩ :=
    exists_directing_eq_dirac_conv_gaussian hη hX0 hρ.2 (mulDefect_ae_eq_zero hη h4)
  refine ⟨N, hN_meas, ⟨hN_meas.aemeasurable, ?_⟩, hN_repr⟩
  have hN_prob : IsProbabilityMeasure (P.map N) :=
    (hasLaw_map hN_meas.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  have hmgf_N : mgf id (gaussianReal 0 ρ.toNNReal) = mgf id (P.map N) := by
    rw [mgf_id_map hN_meas.aemeasurable]
    ext t
    have ha1 : ∀ i : Fin 1, ∀ᵐ ω ∂P,
        (fun _ : Fin 1 ↦ t) i ∈ integrableExpSet id (η ω : Measure ℝ) :=
      fun _ ↦ ae_mem_integrableExpSet_directing hη hX0 t
    have hK_exp : ∫ ω, Real.exp (cgfDirecting (η ω : Measure ℝ) t) ∂P = Real.exp (t ^ 2 / 2) := by
      have h1 := integral_exp_sum_cgfDirecting_eq hη (fun _ : Fin 1 ↦ t) ha1
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod] at h1
      rw [h1]
      simpa [mgf] using mgf_gaussianReal hX0 t
    have hae_factor :
        (fun ω ↦ Real.exp (cgfDirecting (η ω : Measure ℝ) t)) =ᵐ[P]
          fun ω ↦ Real.exp ((1 - ρ) / 2 * t ^ 2) * Real.exp (t * N ω) := by
      filter_upwards [hN_cgf] with ω hω
      rw [hω t, ← Real.exp_add]
      congr 1
      ring
    have hfactor_eq :
        Real.exp ((1 - ρ) / 2 * t ^ 2) * mgf N P t = Real.exp (t ^ 2 / 2) := by
      rw [mgf, ← integral_const_mul, ← integral_congr_ae hae_factor, hK_exp]
    have hmgf_val : mgf N P t = Real.exp (ρ * t ^ 2 / 2) := by
      apply mul_left_cancel₀ (Real.exp_ne_zero ((1 - ρ) / 2 * t ^ 2))
      rw [hfactor_eq, ← Real.exp_add]
      congr 1
      ring
    rw [congrFun mgf_id_gaussianReal t, Real.coe_toNNReal _ hρ.1, zero_mul, zero_add, hmgf_val]
  exact (TauCeti.Measure.ext_of_mgf (by simp) (Filter.EventuallyEq.of_eq hmgf_N)).symm

/-- Four-point Gaussian rigidity for infinite exchangeable real sequences: if $X$ is an infinite
exchangeable sequence whose first four coordinates $(X_0, X_1, X_2, X_3)$ form a centered
multivariate Gaussian vector with equicorrelation matrix `equicorrMatrix 4 ρ`, then $X$ is a
Gaussian process. -/
theorem isGaussianProcess_of_fourPoint_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {ρ : ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_exch : Exchangeable P X)
    (h4 : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ X i) ρ P) :
    IsGaussianProcess X P := by
  have := h4.isProbabilityMeasure
  obtain ⟨η, hη⟩ := (deFinetti hX_meas hX_exch).exists_directing
  obtain ⟨N, _, hN_law, hN_repr⟩ := exists_gaussian_directing_of_fourPoint_gaussian hη h4
  exact isGaussianProcess_of_directing_eq_gaussianReal hη hN_law hN_repr

private theorem eq_dirac_of_measure_compl_singleton_eq_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℝ} (h : ν {m}ᶜ = 0) :
    ν = Measure.dirac m := by
  ext s hs
  by_cases hm : m ∈ s
  · have hsc : ν sᶜ = 0 :=
      measure_mono_null (fun x (hx : x ∈ sᶜ) ↦ by
        simp only [mem_compl_iff, mem_singleton_iff]
        rintro rfl
        exact hx hm) h
    have huniv : ν s + ν sᶜ = 1 := by
      rw [measure_add_measure_compl hs, measure_univ]
    rw [hsc, add_zero] at huniv
    rw [huniv, Measure.dirac_apply' m hs, Set.indicator_of_mem hm, Pi.one_apply]
  · have hs0 : ν s = 0 :=
      measure_mono_null (fun x (hx : x ∈ s) ↦ by
        simp only [mem_compl_iff, mem_singleton_iff]
        rintro rfl
        exact hm hx) h
    rw [hs0, Measure.dirac_apply' m hs, Set.indicator_of_notMem hm]

/-- Full Aldous Gaussian directing-measure equivalence: for an infinite sequence $X$ on a
probability space that is conditionally independent and identically distributed given a random
probability measure $\eta$, $X$ is a Gaussian process if and only if there exist a Gaussian random
variable $M$ and a deterministic Gaussian measure $\mu$ on $\mathbb{R}$ such that
$\eta = \delta_M * \mu$ almost surely. -/
theorem isGaussianProcess_iff_exists_dirac_conv_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {η : Ω → ProbabilityMeasure ℝ}
    (hη : ConditionallyIIDWith P X η) :
    IsGaussianProcess X P ↔
      ∃ (M : Ω → ℝ) (μ : Measure ℝ),
        HasGaussianLaw M P ∧ IsGaussian μ ∧
          ∀ᵐ ω ∂P, (η ω : Measure ℝ) = Measure.dirac (M ω) ∗ μ := by
  refine ⟨fun hGP ↦ ?_, ?_⟩
  · let m : ℝ := P[X 0]
    let v : ℝ := Var[X 0; P]
    have hX0_gauss : HasGaussianLaw (X 0) P := hGP.hasGaussianLaw_eval 0
    rcases eq_or_lt_of_le (variance_nonneg (X 0) P) with hv0 | hv_pos
    · have hv_eq : v = 0 := hv0.symm
      have hX0_dirac : HasLaw (X 0) (Measure.dirac m) P := by
        refine ⟨hX0_gauss.aemeasurable, ?_⟩
        simpa [m, v, hv_eq] using hX0_gauss.map_eq_gaussianReal
      have hX0_ae : X 0 =ᵐ[P] fun _ ↦ m := hX0_dirac.ae_eq_of_dirac
      let ind : ℝ → ℝ≥0∞ := ({m}ᶜ : Set ℝ).indicator 1
      have hind_meas : Measurable ind :=
        measurable_const.indicator (measurableSet_singleton m).compl
      have hlin0 : ∫⁻ ω, (∫⁻ x, ind x ∂(η ω : Measure ℝ)) ∂P = 0 := by
        rw [← conditionallyIIDWith_lintegral_single hη 0 hind_meas]
        have hae0 : (fun ω ↦ ind (X 0 ω)) =ᵐ[P] fun _ ↦ 0 := by
          filter_upwards [hX0_ae] with ω hω
          simp [ind, hω]
        rw [lintegral_congr_ae hae0, lintegral_zero]
      have hae_inner0 := (lintegral_eq_zero_iff
        ((measurable_probabilityMeasure_lintegral hind_meas).comp
          hη.measurable_directing)).mp hlin0
      have hrepr : ∀ᵐ ω ∂P, (η ω : Measure ℝ) = Measure.dirac m ∗ gaussianReal 0 0 := by
        filter_upwards [hae_inner0] with ω hω
        dsimp only [Function.comp_apply, Pi.zero_apply, ind] at hω
        rw [lintegral_indicator_one (measurableSet_singleton m).compl] at hω
        rw [eq_dirac_of_measure_compl_singleton_eq_zero hω, dirac_conv_gaussianReal_zero,
          gaussianReal_zero_var]
      have hM_law : HasLaw (fun _ : Ω ↦ m) (Measure.dirac m) P :=
        hasLaw_dirac_of_ae_eq EventuallyEq.rfl
      exact ⟨fun _ ↦ m, gaussianReal 0 0, hM_law.hasGaussianLaw, inferInstance, hrepr⟩
    · let σ : ℝ := Real.sqrt v
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
      have hσ_ne : σ ≠ 0 := hσ_pos.ne'
      have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_pos.le
      let f : ℝ → ℝ := fun x ↦ (x - m) / σ
      let g : ℝ → ℝ := fun y ↦ σ * y + m
      have hf : Measurable f := by fun_prop
      have hg : Measurable g := by fun_prop
      have hgf : g ∘ f = id := by
        ext x
        dsimp only [Function.comp_apply, f, g, id_eq]
        rw [mul_div_cancel₀ _ hσ_ne, sub_add_cancel]
      let Y : ℕ → Ω → ℝ := fun i ω ↦ f (X i ω)
      let ηY : Ω → ProbabilityMeasure ℝ := fun ω ↦ (η ω).map f
      have hηY : ConditionallyIIDWith P Y ηY := hη.map_values hf
      let ρ : ℝ := cov[X 0, X 1; P] / v
      have hC : Contractable P X := hη.exchangeable.contractable hη.aemeasurable
      have h4Y : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ Y i) ρ P := by
        rw [hasEquicorrGaussianLaw_iff]
        refine ⟨?_, ?_, ?_⟩
        · let I4 : Finset ℕ := {0, 1, 2, 3}
          let L4 : (I4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
            ContinuousLinearMap.pi fun i : Fin 4 ↦
              σ⁻¹ • ContinuousLinearMap.proj ⟨(i : ℕ), by fin_cases i <;> decide⟩
          have hscaled : HasGaussianLaw (fun ω (i : Fin 4) ↦ σ⁻¹ * X i ω) P := by
            simpa [L4, Finset.restrict_def] using (hGP.hasGaussianLaw I4).map_fun L4
          let c : Fin 4 → ℝ := fun _ ↦ m / σ
          have hsub_meas : Measurable (fun z : Fin 4 → ℝ ↦ z - c) := by fun_prop
          have hmap_eq : P.map (fun ω (i : Fin 4) ↦ Y i ω) =
              (P.map (fun ω (i : Fin 4) ↦ σ⁻¹ * X i ω)).map (fun z ↦ z - c) := by
            rw [AEMeasurable.map_map_of_aemeasurable hsub_meas.aemeasurable hscaled.aemeasurable]
            refine congrArg (P.map ·) (funext fun ω ↦ funext fun i ↦ ?_)
            dsimp only [Y, f, c, Function.comp_apply, Pi.sub_apply]
            ring
          refine ⟨AEMeasurable.of_eval fun i ↦ hηY.aemeasurable i, ?_⟩
          rw [hmap_eq]
          have := hscaled.isGaussian_map
          infer_instance
        · intro i
          have hXi_int : Integrable (X i) P := (hGP.hasGaussianLaw_eval (i : ℕ)).integrable
          have hXi_mean : P[X i] = m :=
            hC.integral_coord_eq (hη.aemeasurable i) (hη.aemeasurable 0)
          dsimp only [Y, f]
          rw [integral_div, integral_sub hXi_int (integrable_const m), hXi_mean,
            integral_const, probReal_univ, one_smul, sub_self, zero_div]
        · intro i j
          have hXi_int : Integrable (X i) P := (hGP.hasGaussianLaw_eval (i : ℕ)).integrable
          have hXj_int : Integrable (X j) P := (hGP.hasGaussianLaw_eval (j : ℕ)).integrable
          have hcov_Y : cov[Y i, Y j; P] = cov[X i, X j; P] / v := by
            dsimp only [Y, f]
            rw [covariance_fun_div_left, covariance_fun_div_right,
              covariance_sub_const_left hXi_int m, covariance_sub_const_right hXj_int m,
              div_div, ← sq, hσ_sq]
          rw [hcov_Y, equicorrMatrix_apply]
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_left rfl, covariance_self (hη.aemeasurable i),
              hC.variance_coord_eq (hη.aemeasurable i) (hη.aemeasurable 0)]
            exact div_self hv_pos.ne'
          · rw [ite_eq_right hij,
              hC.covariance_eq_of_ne (hη.aemeasurable i) (hη.aemeasurable j)
                (hη.aemeasurable 0) (hη.aemeasurable 1) (Fin.val_ne_of_ne hij) zero_ne_one]
      obtain ⟨N, _, hN_law, hN_repr⟩ := exists_gaussian_directing_of_fourPoint_gaussian hηY h4Y
      let M : Ω → ℝ := fun ω ↦ σ * N ω + m
      let μ : Measure ℝ := gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ * (1 - ρ).toNNReal)
      have hM_law : HasLaw M
          (gaussianReal (σ * 0 + m) (⟨σ ^ 2, sq_nonneg σ⟩ * ρ.toNNReal)) P :=
        gaussianReal_add_const (gaussianReal_const_mul hN_law σ) m
      refine ⟨M, μ, hM_law.hasGaussianLaw, inferInstance, ?_⟩
      filter_upwards [hN_repr] with ω hω
      have hη_id : (η ω : Measure ℝ) = (ηY ω : Measure ℝ).map g := by
        dsimp only [ηY]
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf, hgf, Measure.map_id]
      have hg_comp : g = (· + m) ∘ (σ * ·) := rfl
      rw [hη_id, hω, dirac_conv_gaussianReal_zero, hg_comp,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul σ, gaussianReal_map_add_const m,
        ← dirac_conv_gaussianReal_zero]
      rfl
  · rintro ⟨M, μ, hM, hμ, hrepr⟩
    exact isGaussianProcess_of_directing_eq_dirac_conv_gaussian hη hM hrepr

end MainRigidityAndAldous

/-! ### 8. Non-degenerate correlated Gaussian witness -/

section NonVacuity

/-- Joint intended-domain witness at correlation $\rho = 1 / 2$: `correlatedProcess` under
`correlatedMeasure (1 / 2)` satisfies all hypotheses of `isGaussianProcess_of_fourPoint_gaussian`
with non-zero off-diagonal covariance, non-equal coordinates, and non-constant directing measure,
recovering Gaussianity of the full process and its Aldous representation. -/
theorem fourPoint_rigidity_correlatedProcess_half :
    (∀ i, AEMeasurable (correlatedProcess i) (correlatedMeasure (1 / 2))) ∧
      Exchangeable (correlatedMeasure (1 / 2)) correlatedProcess ∧
      HasEquicorrGaussianLaw (fun i : Fin 4 ↦ correlatedProcess i) (1 / 2)
        (correlatedMeasure (1 / 2)) ∧
      cov[correlatedProcess 0, correlatedProcess 1; correlatedMeasure (1 / 2)] = 1 / 2 ∧
      ¬ (correlatedProcess 0 =ᵐ[correlatedMeasure (1 / 2)] correlatedProcess 1) ∧
      ¬ (∃ ν₀ : ProbabilityMeasure ℝ,
          correlatedDirecting (1 / 2) =ᵐ[correlatedMeasure (1 / 2)] fun _ ↦ ν₀) ∧
      IsGaussianProcess correlatedProcess (correlatedMeasure (1 / 2)) ∧
      ∃ (M : CorrelatedSample → ℝ) (μ : Measure ℝ),
        HasGaussianLaw M (correlatedMeasure (1 / 2)) ∧ IsGaussian μ ∧
          ∀ᵐ ω ∂(correlatedMeasure (1 / 2)),
            (correlatedDirecting (1 / 2) ω : Measure ℝ) = Measure.dirac (M ω) ∗ μ := by
  have hmeas : ∀ i, AEMeasurable (correlatedProcess i) (correlatedMeasure (1 / 2)) :=
    (conditionallyIIDWith_correlatedProcess (1 / 2)).aemeasurable
  have hexch : Exchangeable (correlatedMeasure (1 / 2)) correlatedProcess :=
    exchangeable_correlatedProcess (1 / 2)
  have h4 : HasEquicorrGaussianLaw (fun i : Fin 4 ↦ correlatedProcess i) (1 / 2)
      (correlatedMeasure (1 / 2)) :=
    hasEquicorrGaussianLaw_correlatedProcess (by constructor <;> norm_num) 4
  obtain ⟨hcov, hne_coord, hne_dir⟩ := correlatedProcess_nondegenerate_half
  have hGP : IsGaussianProcess correlatedProcess (correlatedMeasure (1 / 2)) :=
    isGaussianProcess_of_fourPoint_gaussian hmeas hexch h4
  have haldous := (isGaussianProcess_iff_exists_dirac_conv_gaussian
    (conditionallyIIDWith_correlatedProcess (1 / 2))).mp hGP
  exact ⟨hmeas, hexch, h4, hcov, hne_coord, hne_dir, hGP, haldous⟩

end NonVacuity

end Papers.arxiv_2606_18654
