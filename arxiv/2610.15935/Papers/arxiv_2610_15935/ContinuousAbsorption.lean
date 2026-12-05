module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Lodi, "A clarification of
   Fermi's formula for the maximum of partial sums", arXiv:2610.15935,
   https://arxiv.org/abs/2610.15935. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.15935/README.md.
-/

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.PostHitDisintegration
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2610_15935.Basic

import PaperLib.Probability.BrownianMotion.MovingBoundary.BoundaryFlux
import PaperLib.Probability.BrownianMotion.MovingBoundary.KilledDensity
import PaperLib.Probability.BrownianMotion.MovingBoundary.Uniqueness
import TauCeti.Probability.Distributions.Levy.Cdf

/-!
# Absorbed Brownian Density, Survival Formula, and First-Passage Mass Flux

This file formalizes the continuous-time Brownian motion theory with an absorbing barrier at
$a > 0$, the exact survival and crossing probabilities, the strong Markov first-passage
convolution, the Tonelli integration identity, and the boundary mass-balance flux from Alessandro
Lodi's note *A clarification of Fermi's formula for the maximum of partial sums*
(`arXiv:2610.15935`), proved under standard Lean axioms.

For a standard Brownian motion $B_t$ started at zero under a probability measure $P$, we define the
equality arrival time $\tau_a = \inf\{t \ge 0 : B_t = a\}$ and the Bachelier method-of-images
density $q_a(t, x) = g_t(x) - g_t(2a - x)$ on $(-\infty, a)$. Without imposing auxiliary filtration
or pathwise everywhere-regularity assumptions on $B$, we establish that the sub-probability measure
$P(B_t \in dx,\; \tau_a > t)$ has Lebesgue density $q_a(t, x) \mathbf{1}_{(-\infty, a)}(x)$ and
total mass strictly less than $1$, prove that $q_a$ solves the one-dimensional heat equation
$\partial_t q_a = \frac{1}{2}\partial_{xx} q_a$ with vanishing boundary value $q_a(t, a) = 0$,
far-left decay $q_a(t, x) \to 0$ as $x \to -\infty$, and Dirac initial datum $\delta_0$ in the
sense of weak convergence against bounded continuous functions as $t \to 0^+$.

Integrating $q_a(t, x)$ over $(-\infty, a)$ and proving atomlessness of $\sup_{0 \le s \le t} B_s$
at $a > 0$ yields all four representations of the continuous survival probability
$Q(a, t) = P(\sup_{0 \le s \le t} B_s \le a) = 2\Phi(a / \sqrt{t}) - 1 =
\mathrm{erf}(a / \sqrt{2t})$ and identifies the crossing probability $H(a, t) = 1 - Q(a, t)$ with
Fermi's printed expression $\mathrm{erfc}(a / \sqrt{2t})$. In the second half of the file, we
formalize the Lévy first-passage density $u_a(s)$, Fermi's strong Markov convolution
$q_a(t, x) = g_t(x) - \int_0^t u_a(s) g_{t-s}(x - a)\,ds$, the half-line symmetry
$\int_{-\infty}^a g_{t-s}(x - a)\,dx = 1/2$, the Tonelli identity
$\int_{-\infty}^a q_a(t, x)\,dx = \Phi(a / \sqrt{t}) - \frac{1}{2}\int_0^t u_a(s)\,ds$, the
Gaussian tail evaluation $\int_0^t u_a(s)\,ds = 2(1 - \Phi(a / \sqrt{t}))$, the logical
incompatibility between equating the surviving mass to $\int_0^t u_a(s)\,ds$ and unit mass
conservation, and the boundary flux law $\frac{d}{dt} Q(a, t) = \frac{1}{2}\partial_x q_a(t, a) =
-u_a(t)$ with $Q(a, 0) = 1$, concluding with a concrete benchmark on canonical Wiener space.

## Main declarations

* `Papers.«arxiv-2610.15935».brownianArrivalTime`: equality arrival time
  $\tau_a(\omega) = \inf\{t \ge 0 : B_t(\omega) = a\}$.
* `Papers.«arxiv-2610.15935».absorbedDensity`: method-of-images density
  $q_a(t, x) = g_t(x) - g_t(2a - x)$.
* `Papers.«arxiv-2610.15935».map_restrict_brownianArrivalTime_gt_eq_withDensity` and
  `Papers.«arxiv-2610.15935».probReal_brownianArrivalTime_gt_lt_one`: exact sub-probability density
  of $B_t$ on $\{\tau_a > t\}$ and strict mass defect $< 1$.
* `Papers.«arxiv-2610.15935».absorbedDensity_heat_eq`,
  `Papers.«arxiv-2610.15935».absorbedDensity_at_threshold`,
  `Papers.«arxiv-2610.15935».tendsto_absorbedDensity_atBot`, and
  `Papers.«arxiv-2610.15935».tendsto_integral_absorbedDensity_mul_nhdsGT_zero`: heat PDE, boundary
  conditions, and weak $\delta_0$ initial convergence.
* `Papers.«arxiv-2610.15935».brownianSurvivalProb`,
  `Papers.«arxiv-2610.15935».brownianCrossingProb`,
  `Papers.«arxiv-2610.15935».measure_processRunningMax_eq_zero`,
  `Papers.«arxiv-2610.15935».brownianSurvivalProb_eq_integral_absorbedDensity`,
  `Papers.«arxiv-2610.15935».brownianSurvivalProb_eq_cdf_sub_one_sub_cdf`,
  `Papers.«arxiv-2610.15935».brownianSurvivalProb_eq_two_mul_cdf_sub_one`,
  `Papers.«arxiv-2610.15935».brownianSurvivalProb_eq_erf`, and
  `Papers.«arxiv-2610.15935».brownianCrossingProb_eq_erfc`: survival and crossing probabilities.
* `Papers.«arxiv-2610.15935».firstPassageDensity`,
  `Papers.«arxiv-2610.15935».hasLaw_brownianArrivalTime_withDensity`, and
  `Papers.«arxiv-2610.15935».absorbedDensity_eq_sub_convolution`: first-passage density $u_a(s)$
  and strong Markov convolution representation.
* `Papers.«arxiv-2610.15935».integral_Iio_brownianHeatKernel_sub`,
  `Papers.«arxiv-2610.15935».integral_Iio_absorbedDensity_eq_cdf_sub_half_integral`,
  `Papers.«arxiv-2610.15935».integral_Ioo_firstPassageDensity_eq_gaussian_tail`,
  `Papers.«arxiv-2610.15935».integral_Ioo_firstPassageDensity_eq_two_mul_one_sub_cdf`,
  `Papers.«arxiv-2610.15935».integral_Iio_absorbedDensity_add_integral_firstPassageDensity`, and
  `not_forall_integral_Iio_absorbedDensity_eq_integral_firstPassageDensity` (in
  `Papers.«arxiv-2610.15935»`): Tonelli integration, Gaussian tail change of variables, mass
  conservation, and incompatibility of Fermi's final step.
* `Papers.«arxiv-2610.15935».hasDerivAt_integral_Iio_absorbedDensity`,
  `Papers.«arxiv-2610.15935».hasDerivAt_brownianSurvivalProb`,
  `Papers.«arxiv-2610.15935».half_mul_deriv_absorbedDensity_at_threshold`,
  `Papers.«arxiv-2610.15935».deriv_integral_Iio_absorbedDensity_eq_flux`,
  `Papers.«arxiv-2610.15935».brownianSurvivalProb_zero`, and
  `Papers.«arxiv-2610.15935».tendsto_integral_Iio_absorbedDensity_nhdsGT_zero`: mass-balance flux
  identities.
* `Papers.«arxiv-2610.15935».exists_continuous_absorption_wiener_witness`: concrete Wiener-space
  benchmark on `gluedWienerProcess` under `stdWienerInfinitePi`.

## Source correspondence

* Arrival time and absorbed sub-probability measure (`\label{eq:images}`):
  `brownianArrivalTime`, `brownianArrivalTime_eq_levelPassageTime`,
  `brownianArrivalTime_eq_movingBoundaryPassageTime`, `ae_brownianArrivalTime_eq_levelPassageTime`,
  `absorbedDensity`, `reflected_sq_sub_sq`, `absorbedDensity_pos`, `absorbedDensity_nonneg`,
  `map_restrict_brownianArrivalTime_gt_eq_withDensity`, `probReal_brownianArrivalTime_gt_lt_one`.
* Heat equation, boundary conditions, and $\delta_0$ initial datum (`\label{eq:heat}`):
  `absorbedDensity_heat_eq`, `absorbedDensity_at_threshold`, `tendsto_absorbedDensity_atBot`,
  `tendsto_integral_absorbedDensity_mul_nhdsGT_zero`.
* Survival and crossing probabilities (`\label{eq:correct}`, `\label{eq:crossing}`):
  `brownianSurvivalProb`, `brownianCrossingProb`, `measure_processRunningMax_eq_zero`,
  `probReal_brownianArrivalTime_gt_eq_brownianSurvivalProb`,
  `brownianSurvivalProb_eq_integral_absorbedDensity`,
  `brownianSurvivalProb_eq_cdf_sub_one_sub_cdf`, `brownianSurvivalProb_eq_two_mul_cdf_sub_one`,
  `brownianSurvivalProb_eq_erf`, `brownianCrossingProb_eq_one_sub`,
  `brownianCrossingProb_eq_erfc`, `brownianCrossingProb_eq_fermiPrintedFormula`,
  `brownianCrossingProb_eq_probReal_brownianArrivalTime_le`.
* First-passage density, strong Markov convolution, Tonelli integration, and flux
  (`\label{eq:hit}`, `\label{eq:convolution}`, `\label{eq:integrate}`, `\label{eq:uint}`,
  `\label{eq:flux}`):
  `firstPassageDensity`, `firstPassageDensity_eq_levyHittingDensity`,
  `hasLaw_brownianArrivalTime_withDensity`, `absorbedDensity_eq_sub_convolution`,
  `integral_Iio_brownianHeatKernel_sub`,
  `integral_Iio_absorbedDensity_eq_cdf_sub_half_integral`,
  `integral_Ioo_firstPassageDensity_eq_gaussian_tail`,
  `integral_Ioo_firstPassageDensity_eq_two_mul_one_sub_cdf`,
  `integral_Iio_absorbedDensity_add_integral_firstPassageDensity`,
  `not_forall_integral_Iio_absorbedDensity_eq_integral_firstPassageDensity`,
  `hasDerivAt_integral_Iio_absorbedDensity`, `hasDerivAt_brownianSurvivalProb`,
  `half_mul_deriv_absorbedDensity_at_threshold`, `deriv_integral_Iio_absorbedDensity_eq_flux`,
  `brownianSurvivalProb_zero`, `tendsto_integral_Iio_absorbedDensity_nhdsGT_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2610_15935

/-! ### Indistinguishable pathwise-regular Brownian modification -/

/-- Every real Brownian motion `IsBrownianReal B P` admits a `P`-indistinguishable modification `W`
with everywhere-continuous sample paths, `W 0 = 0` everywhere, and Borel-measurable coordinates. -/
private lemma isBrownianReal_exists_clean_version {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W P ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ ω, W 0 ω = 0) ∧ (∀ t, Measurable (W t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  have hN₀_null : P N₀ = 0 := (measure_toMeasurable _).trans (ae_iff.mp hB.cont)
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ := compl_mem_ae_iff.mpr hN₀_null
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else B t ω
  have hW₀_cont (ω : Ω) : Continuous (W₀ · ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [W₀, ite_eq_left hω] using continuous_const
    · have hc : Continuous (B · ω) := by
        by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      simpa only [W₀, ite_eq_right hω] using hc
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W₀ t ω, hW₀_cont ω⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
      (hB.aemeasurable t).congr (hN₀_ae.mono fun ω hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ≥0, ℝ) := hf_ae.mk f
  have hN₁_null : P (toMeasurable P {ω | f' ω 0 ≠ 0}) = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hN₀_ae, hB.eval_zero_ae_eq_zero, hf_ae.ae_eq_mk] with ω hω h0 hmk
    have hval : f ω 0 = f' ω 0 := congrFun (congrArg DFunLike.coe hmk) 0
    have hfw : f ω 0 = B 0 ω := ite_eq_right hω
    simpa only [not_not, ← hval, hfw] using h0
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₁ then 0 else f' ω t
  have hW_cont (ω : Ω) : Continuous (W · ω) := by
    by_cases hω : ω ∈ N₁
    · simpa only [W, ite_eq_left hω] using continuous_const
    · simpa only [W, ite_eq_right hω] using (f' ω).continuous
  have hW_zero (ω : Ω) : W 0 ω = 0 := by
    by_cases hω : ω ∈ N₁
    · exact ite_eq_left hω
    · rw [show W 0 ω = f' ω 0 from ite_eq_right hω]
      by_contra hne; exact hω (subset_toMeasurable P _ hne)
  have hW_meas (t : ℝ≥0) : Measurable (W t) :=
    Measurable.ite (measurableSet_toMeasurable P _) measurable_const
      ((ContinuousMap.measurable_eval t).comp hf_ae.measurable_mk)
  have hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := by
    filter_upwards [hN₀_ae, compl_mem_ae_iff.mpr hN₁_null, hf_ae.ae_eq_mk] with ω h0 h1 hmk t
    have hval : f ω t = f' ω t := congrFun (congrArg DFunLike.coe hmk) t
    have h1' : ω ∉ N₁ := h1
    change B t ω = if ω ∈ N₁ then 0 else f' ω t
    rw [ite_eq_right h1', ← hval]
    exact (ite_eq_right h0).symm
  exact ⟨W, ⟨hB.toIsPreBrownianReal.congr fun t ↦ hBW.mono fun _ h ↦ h t,
    Eventually.of_forall hW_cont⟩, hW_cont, hW_zero, hW_meas, hBW⟩

/-! ### Arrival time and method-of-images absorbed density -/

/-- The equality arrival time $\tau_a(\omega) = \inf\{t \ge 0 : B_t(\omega) = a\}$ at threshold $a$,
valued in `WithTop ℝ≥0` (taking value `⊤` if the path never attains $a$). -/
noncomputable def brownianArrivalTime {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, t = u ∧ B u ω = a}

/-- Unfolding formula for `brownianArrivalTime`. -/
theorem brownianArrivalTime_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    brownianArrivalTime B a ω = sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, t = u ∧ B u ω = a} :=
  rfl

/-- On a continuous path starting at $B_0(\omega) = 0$ with $a \ge 0$, the equality arrival time
$\inf\{t \ge 0 : B_t(\omega) = a\}$ coincides with the closed-half-line first-passage time
`levelPassageTime B a ω` into $[a, \infty)$ by the intermediate value theorem. -/
theorem brownianArrivalTime_eq_levelPassageTime {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {a : ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) (ha : 0 ≤ a) :
    brownianArrivalTime B a ω = levelPassageTime B a ω := by
  classical
  let S_eq : Set ℝ≥0 := {u : ℝ≥0 | B u ω = a}
  have himg : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, t = u ∧ B u ω = a} = (↑) '' S_eq := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_image, S_eq]
    constructor
    · rintro ⟨u, rfl, hu⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, rfl, hu⟩
  rw [brownianArrivalTime_def, himg, levelPassageTime_def, hittingAfter]
  by_cases hge : ∃ j : ℝ≥0, 0 ≤ j ∧ B j ω ∈ Ici a
  · rw [ite_eq_left hge]
    obtain ⟨j, _, hj⟩ := hge
    have ha_mem : a ∈ Icc (B 0 ω) (B j ω) := ⟨h0.symm ▸ ha, hj⟩
    obtain ⟨u₀, _, hu₀_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ j)
      hcont.continuousOn ha_mem
    have hne_eq : S_eq.Nonempty := ⟨u₀, hu₀_eq⟩
    rw [← WithTop.coe_sInf' hne_eq ⟨0, fun _ _ ↦ bot_le⟩]
    congr 1
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨j, bot_le, hj⟩ fun v hv ↦ ?_
      obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ v)
        hcont.continuousOn ⟨h0.symm ▸ ha, hv.2⟩
      exact (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ hw_eq).trans hw_mem.2
    · exact csInf_le_csInf ⟨0, fun _ _ ↦ bot_le⟩ hne_eq fun u (hu : B u ω = a) ↦
        ⟨bot_le, hu.symm.le⟩
  · rw [ite_eq_right hge]
    have hempty : ((↑) '' S_eq : Set (WithTop ℝ≥0)) = ∅ := by
      ext t
      simp only [mem_image, S_eq, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, rfl⟩
      exact hge ⟨u, bot_le, hu.symm.le⟩
    rw [hempty, _root_.sInf_empty]

/-- On a continuous path starting at $B_0(\omega) = 0$ with $a \ge 0$, `brownianArrivalTime B a ω`
coincides with `movingBoundaryPassageTime 0 (fun _ ↦ a) B ω`. -/
theorem brownianArrivalTime_eq_movingBoundaryPassageTime {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {a : ℝ}
    {ω : Ω} (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) (ha : 0 ≤ a) :
    brownianArrivalTime B a ω = movingBoundaryPassageTime 0 (fun _ ↦ a) B ω := by
  rw [brownianArrivalTime_eq_levelPassageTime hcont h0 ha, levelPassageTime_def,
    movingBoundaryPassageTime_def]
  have hproc : (fun t ω' ↦ (0 : ℝ) + B t ω' - a) = fun t ω' ↦ B t ω' - a := by
    ext t ω'; ring
  rw [hproc]
  classical
  simp only [hittingAfter, mem_Ici, sub_nonneg]

/-- For any real Brownian motion `IsBrownianReal B P` and threshold $a \ge 0$,
`brownianArrivalTime B a` agrees $P$-almost everywhere with `levelPassageTime B a`. -/
theorem ae_brownianArrivalTime_eq_levelPassageTime {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) :
    brownianArrivalTime B a =ᵐ[P] levelPassageTime B a := by
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont h0
  exact brownianArrivalTime_eq_levelPassageTime hcont h0 ha

/-- The absorbed Brownian transition density $q_a(t, x) = g_t(x) - g_t(2a - x)$ obtained via the
method of images across the barrier $a$. -/
noncomputable def absorbedDensity (a t x : ℝ) : ℝ :=
  brownianHeatKernel t x - brownianHeatKernel t (2 * a - x)

/-- Unfolding formula for `absorbedDensity`. -/
theorem absorbedDensity_def (a t x : ℝ) :
    absorbedDensity a t x = brownianHeatKernel t x - brownianHeatKernel t (2 * a - x) :=
  rfl

/-- Algebraic reflection-exponent identity $(2a - x)^2 - x^2 = 4a(a - x)$. -/
theorem reflected_sq_sub_sq (a x : ℝ) :
    (2 * a - x) ^ 2 - x ^ 2 = 4 * a * (a - x) := by
  ring

/-- For $a > 0$, $t > 0$, and $x < a$, the absorbed density $q_a(t, x)$ is strictly positive. -/
theorem absorbedDensity_pos {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : x < a) :
    0 < absorbedDensity a t x := by
  rw [absorbedDensity_def, brownianHeatKernel_eq_of_pos ht x,
    brownianHeatKernel_eq_of_pos ht (2 * a - x), ← mul_sub]
  refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (sub_pos.2 (Real.exp_lt_exp.2 ?_))
  have hsq : x ^ 2 < (2 * a - x) ^ 2 := by
    have hid := reflected_sq_sub_sq a x
    nlinarith
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right hsq (by positivity)

/-- For $a \ge 0$ and $x \le a$, the absorbed density $q_a(t, x)$ is nonnegative for all
$t \in \mathbb{R}$. -/
theorem absorbedDensity_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : x ≤ a) (t : ℝ) :
    0 ≤ absorbedDensity a t x := by
  by_cases ht : 0 < t
  · rw [absorbedDensity_def, brownianHeatKernel_eq_of_pos ht x,
      brownianHeatKernel_eq_of_pos ht (2 * a - x), ← mul_sub]
    refine mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
    have hsq : x ^ 2 ≤ (2 * a - x) ^ 2 := by
      have hid := reflected_sq_sub_sq a x
      nlinarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  · rw [absorbedDensity_def, brownianHeatKernel_of_nonpos (not_lt.1 ht),
      brownianHeatKernel_of_nonpos (not_lt.1 ht), sub_self]

/-- Pointwise upper bound $q_a(t, x) \le g_t(x)$ for all $a, t, x \in \mathbb{R}$. -/
theorem absorbedDensity_le_brownianHeatKernel (a t x : ℝ) :
    absorbedDensity a t x ≤ brownianHeatKernel t x := by
  rw [absorbedDensity_def]
  exact sub_le_self _ (brownianHeatKernel_nonneg t (2 * a - x))

/-- Integrability of `absorbedDensity a t` over $\mathbb{R}$ for $t > 0$. -/
theorem integrable_absorbedDensity (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (absorbedDensity a t) volume := by
  have h1 : Integrable (brownianHeatKernel t) volume := integrable_brownianHeatKernel ht
  have h2 : Integrable (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) volume := by
    have heq : (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) =
        fun x : ℝ ↦ brownianHeatKernel t (x - 2 * a) := by
      ext x
      rw [← brownianHeatKernel_neg, neg_sub]
    rw [heq]
    exact h1.comp_sub_right (2 * a)
  exact h1.sub h2

/-! ### Identification with `movingBoundaryKilledDensity` and absorbed sub-probability law -/

private lemma differentiableAt_brownianHeatKernel_pair {t x : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) (t, x) := by
  have h_op : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h_eq : (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) =ᶠ[𝓝 (t, x)]
      fun p ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * p.1)) := by
    filter_upwards [h_op.mem_nhds ht] with p hp
    exact brownianHeatKernel_eq_of_pos hp p.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹) (t, x) := by
    refine DifferentiableAt.inv ?_
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht)).ne'
    exact (differentiableAt_const _ |>.mul differentiableAt_fst).sqrt
      (mul_pos (mul_pos two_pos Real.pi_pos) ht).ne'
  have h2_num : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -p.2 ^ 2) (t, x) :=
    (differentiableAt_snd.pow 2).neg
  have h2_den : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 2 * p.1) (t, x) :=
    differentiableAt_fst.const_mul 2
  have h2_quot : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / (2 * p.1)) (t, x) :=
    (h2_num.mul (h2_den.inv (mul_pos (two_pos : (0 : ℝ) < 2) ht).ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp only [Pi.mul_apply, Pi.inv_apply]; ring)
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / (2 * p.1))) (t, x) :=
    Real.differentiableAt_exp.comp (t, x) h2_quot
  exact h1.mul h2

/-- Spatial derivative of `absorbedDensity a t` for $t > 0$. -/
theorem hasDerivAt_absorbedDensity_space (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (absorbedDensity a t)
      (-(x / t) * brownianHeatKernel t x -
        ((2 * a - x) / t) * brownianHeatKernel t (2 * a - x)) x := by
  have h1 := hasDerivAt_brownianHeatKernel_space ht x
  have h2 := (hasDerivAt_brownianHeatKernel_space ht (2 * a - x)).comp x
    ((hasDerivAt_id x).const_sub (2 * a))
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- Time derivative of `s ↦ absorbedDensity a s x` for $t > 0$. -/
theorem hasDerivAt_absorbedDensity_time (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ absorbedDensity a s x)
      ((1 / 2 : ℝ) * (x ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t x -
        (1 / 2 : ℝ) * ((2 * a - x) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (2 * a - x)) t :=
  (hasDerivAt_brownianHeatKernel_time ht x).sub
    (hasDerivAt_brownianHeatKernel_time ht (2 * a - x))

/-- The absorbed density $q_a(t, x)$ solves the one-dimensional heat equation
$\partial_t q_a(t, x) = \frac{1}{2} \partial_{xx} q_a(t, x)$ for all $t > 0$ and
$x \in \mathbb{R}$. -/
theorem absorbedDensity_heat_eq (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ absorbedDensity a s x) t =
      (1 / 2 : ℝ) * deriv (deriv (absorbedDensity a t)) x := by
  have hdt := (hasDerivAt_absorbedDensity_time a ht x).deriv
  have hdx : deriv (absorbedDensity a t) = fun y ↦
      -(y / t) * brownianHeatKernel t y -
        ((2 * a - y) / t) * brownianHeatKernel t (2 * a - y) :=
    funext fun y ↦ (hasDerivAt_absorbedDensity_space a ht y).deriv
  have hdxx : HasDerivAt (deriv (absorbedDensity a t))
      ((x ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t x -
        ((2 * a - x) ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t (2 * a - x)) x := by
    rw [hdx]
    have h1 := ((hasDerivAt_id x).div_const t).neg.mul
      (hasDerivAt_brownianHeatKernel_space ht x)
    have h2 := (((hasDerivAt_id x).const_sub (2 * a)).div_const t).mul
      ((hasDerivAt_brownianHeatKernel_space ht (2 * a - x)).comp x
        ((hasDerivAt_id x).const_sub (2 * a)))
    refine (h1.sub h2).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, Function.comp_apply]
    field_simp [ht.ne']
    ring
  rw [hdt, hdxx.deriv]
  ring

/-- Absorbing Dirichlet boundary condition $q_a(t, a) = 0$ at the threshold $x = a$. -/
@[simp, grind =]
theorem absorbedDensity_at_threshold (a t : ℝ) :
    absorbedDensity a t a = 0 := by
  rw [absorbedDensity_def, show 2 * a - a = a by ring, sub_self]

/-- Far-left spatial decay: for every $t > 0$, $q_a(t, x) \to 0$ as $x \to -\infty$. -/
theorem tendsto_absorbedDensity_atBot (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (absorbedDensity a t) atBot (𝓝 0) := by
  have hgauss : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ brownianHeatKernel t (x + c)) atBot (𝓝 0) := by
    intro c
    have hfun : (fun x : ℝ ↦ brownianHeatKernel t (x + c)) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / (2 * t)) * (x + c) ^ 2) := by
      ext x
      rw [brownianHeatKernel_eq_of_pos ht (x + c)]
      congr 2
      ring
    rw [hfun]
    have hsq : Tendsto (fun x : ℝ ↦ (x + c) ^ 2) atBot atTop := by
      have hlin : Tendsto (fun x : ℝ ↦ -(x + c)) atBot atTop :=
        tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot c tendsto_id)
      exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlin).congr fun x ↦ neg_sq (x + c)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / (2 * t)) * (x + c) ^ 2)) atBot (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hm := Tendsto.const_mul_atTop (div_pos one_pos (mul_pos two_pos ht)) hsq
      exact (tendsto_neg_atTop_atBot.comp hm).congr fun x ↦ by simp [neg_mul]
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp
  have h1 : Tendsto (fun x : ℝ ↦ brownianHeatKernel t x) atBot (𝓝 0) := by
    simpa using hgauss 0
  have h2 : Tendsto (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) atBot (𝓝 0) := by
    have heq : (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) =
        fun x : ℝ ↦ brownianHeatKernel t (x + (-2 * a)) := by
      ext x
      rw [← brownianHeatKernel_neg, show -(2 * a - x) = x + (-2 * a) by ring]
    rw [heq]
    exact hgauss (-2 * a)
  exact (h1.sub h2).congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq (by norm_num)

/-- Identification of `absorbedDensity a t x` with
`movingBoundaryKilledDensity 0 (fun _ ↦ a) W P t x` for any filtered pre-Brownian motion `W` with
continuous paths starting at `0`, $a > 0$, $t > 0$, and $x < a$. -/
private lemma absorbedDensity_eq_movingBoundaryKilledDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : x < a) :
    absorbedDensity a t x = movingBoundaryKilledDensity 0 (fun _ ↦ a) W P t x := by
  let T : ℝ := t + 1
  have hT : 0 < T := by positivity
  let F : ℝ → ℝ := fun _ ↦ a
  have hF_cont : Continuous F := continuous_const
  have hF_lip : LipschitzOnWith 0 F (Icc 0 T) := (LipschitzWith.const' a).lipschitzOnWith
  have hF_diff : ∀ s ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ F s := fun s _ ↦ differentiableAt_const a
  have hu_cont : ContinuousOn (Function.uncurry (absorbedDensity a))
      {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) {p : ℝ × ℝ | 0 < p.1} :=
      continuousOn_brownianHeatKernel
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 (2 * a - p.2))
        {p : ℝ × ℝ | 0 < p.1} :=
      h1.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd)) fun _ hp ↦ hp
    exact (h1.sub h2).mono fun _ hp ↦ hp.1.1
  have hu_diff : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y < F s,
      DifferentiableAt ℝ (Function.uncurry (absorbedDensity a)) (s, y) := fun s hs y _ ↦ by
    have h1 := differentiableAt_brownianHeatKernel_pair (x := y) hs.1
    have h2 := (differentiableAt_brownianHeatKernel_pair (x := 2 * a - y) hs.1).comp (s, y)
      ((differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, y))).prodMk
        ((differentiableAt_const (2 * a)).sub
          (differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, y)))))
    exact h1.sub h2
  have hu_space : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y < F s, ContDiffAt ℝ 2 (absorbedDensity a s) y :=
    fun s _ _ _ ↦ ((contDiff_brownianHeatKernel (k := 2) s).contDiffAt).sub
      (((contDiff_brownianHeatKernel (k := 2) s).comp (contDiff_const.sub contDiff_id)).contDiffAt)
  have hu_heat : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y < F s,
      deriv (fun r ↦ absorbedDensity a r y) s =
        (1 / 2 : ℝ) * deriv (deriv (absorbedDensity a s)) y :=
    fun s hs y _ ↦ absorbedDensity_heat_eq a hs.1 y
  have hright : ∀ s ∈ Ioc (0 : ℝ) T, absorbedDensity a s (F s) = 0 :=
    fun s _ ↦ absorbedDensity_at_threshold a s
  have hneg_inf : ∀ t₀ ∈ Ioo (0 : ℝ) T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ s ∈ Icc t₀ T,
      |absorbedDensity a s (F s - R)| ≤ ε := by
    intro t₀ ht₀ ε hε
    let δ : ℝ := max (2 / (ε / 2)) ((Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ + 1)
    have hδ : 0 < δ := lt_of_lt_of_le (div_pos two_pos (half_pos hε)) (le_max_left _ _)
    refine ⟨δ + a, fun R hR s hs ↦ ?_⟩
    have hs_pos : 0 < s := ht₀.1.trans_le hs.1
    have hz1 : δ ≤ |F s - R| := by
      have h1 : F s - R ≤ -δ := by dsimp [F]; linarith
      exact (by linarith : δ ≤ -(F s - R)).trans (neg_le_abs _)
    have hz2 : δ ≤ |2 * a - (F s - R)| := by
      have h1 : δ ≤ 2 * a - (F s - R) := by dsimp [F]; linarith
      exact h1.trans (le_abs_self _)
    have h_bd : ∀ z : ℝ, δ ≤ |z| → brownianHeatKernel s z ≤ ε / 2 := fun z hz ↦ by
      have hG := brownianHeatKernel_bound_of_ge hs_pos hδ hz
      have h_left : (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ≤ ε / 2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le, inv_le_comm₀ (by positivity)
          (half_pos hε)]
        have hδ_ge : (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ ≤ δ :=
          (by linarith : (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ ≤
            (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ + 1).trans (le_max_right _ _)
        have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        calc (ε / 2)⁻¹ = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * (ε / 2))⁻¹ := by
              field_simp [hpi_ne, (half_pos hε).ne']
          _ ≤ Real.sqrt (2 * Real.pi) * δ :=
              mul_le_mul_of_nonneg_left hδ_ge (Real.sqrt_nonneg _)
      have h_right : 2 / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδ]
        have h2 : 2 / (ε / 2) ≤ δ := le_max_left _ _
        exact (div_le_iff₀ (half_pos hε)).mp h2 |>.trans_eq (mul_comm δ (ε / 2))
      exact hG.trans (max_le h_left h_right)
    have htri : |absorbedDensity a s (F s - R)| ≤
        |brownianHeatKernel s (F s - R)| + |brownianHeatKernel s (2 * a - (F s - R))| :=
      abs_sub _ _
    rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _),
      abs_of_nonneg (brownianHeatKernel_nonneg _ _)] at htri
    linarith [h_bd (F s - R) hz1, h_bd (2 * a - (F s - R)) hz2]
  have hinit : ∀ ε > 0, ∃ t₁ ∈ Ioo (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t₁, ∀ y ≤ F s,
      |absorbedDensity a s y - brownianHeatKernel s (y - 0)| ≤ ε := by
    intro ε hε
    let C : ℝ := 8 / (Real.sqrt (2 * Real.pi) * a ^ 4)
    have hC_pos : 0 < C := by positivity
    let t₁ : ℝ := min (min (1 / 2 : ℝ) (T / 2)) (ε / C)
    have ht₁_pos : 0 < t₁ := lt_min (lt_min (by norm_num) (half_pos hT)) (div_pos hε hC_pos)
    have ht₁_lt : t₁ < T := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hT)
    refine ⟨t₁, ⟨ht₁_pos, ht₁_lt⟩, fun s hs y hy ↦ ?_⟩
    have hs_pos : 0 < s := hs.1
    have hs_le1 : s ≤ 1 := (hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))).trans
      (by norm_num)
    have hz : a ≤ 2 * a - y := by dsimp [F] at hy; linarith
    let w : ℝ := (2 * a - y) ^ 2 / (2 * s)
    have hw : 0 < w := div_pos (pow_pos (ha.trans_le hz) 2) (mul_pos two_pos hs_pos)
    have hsum := Real.sum_le_exp_of_nonneg hw.le 3
    have hterm : w ^ 2 / 2 ≤ Real.exp w := by
      have hsingle := Finset.single_le_sum (f := fun i ↦ w ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg hw.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by omega : 2 < 3))
      simpa [Nat.factorial] using hsingle.trans hsum
    have hexp : Real.exp (-(2 * a - y) ^ 2 / (2 * s)) ≤ 8 * s ^ 2 / a ^ 4 := by
      rw [show -(2 * a - y) ^ 2 / (2 * s) = -w by dsimp [w]; ring, Real.exp_neg]
      have hle : (Real.exp w)⁻¹ ≤ 2 / w ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos w) (pow_pos hw 2), one_mul]
        linarith [(div_le_iff₀ two_pos).mp hterm]
      have hw2 : a ^ 4 / (4 * s ^ 2) ≤ w ^ 2 := by
        have h1 : a ^ 2 / (2 * s) ≤ w :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le hz 2) (mul_pos two_pos hs_pos).le
        have h2 := pow_le_pow_left₀ (div_nonneg (sq_nonneg a) (mul_pos two_pos hs_pos).le) h1 2
        convert h2 using 1
        ring
      calc (Real.exp w)⁻¹ ≤ 2 / w ^ 2 := hle
        _ ≤ 2 / (a ^ 4 / (4 * s ^ 2)) :=
          div_le_div_of_nonneg_left two_pos.le
            (div_pos (pow_pos ha 4) (mul_pos (by norm_num) (pow_pos hs_pos 2))) hw2
        _ = 8 * s ^ 2 / a ^ 4 := by field_simp [ha.ne', hs_pos.ne']; norm_num
    have hrt_le : s ^ 2 / Real.sqrt s ≤ s := by
      have hrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hrt_ge : s ≤ Real.sqrt s := by
        nth_rw 1 [← Real.sqrt_sq hs_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith [hs_pos, hs_le1])
      rw [div_le_iff₀ hrt_pos]
      nlinarith [hs_pos]
    have hG_bd : brownianHeatKernel s (2 * a - y) ≤ C * s := by
      rw [brownianHeatKernel_eq_of_pos hs_pos, Real.sqrt_mul (by positivity) s]
      calc (Real.sqrt (2 * Real.pi) * Real.sqrt s)⁻¹ * Real.exp (-(2 * a - y) ^ 2 / (2 * s))
          ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt s)⁻¹ * (8 * s ^ 2 / a ^ 4) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C * (s ^ 2 / Real.sqrt s) := by
            dsimp [C]
            have hrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
            have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [ha.ne', hrt_ne, hpi_ne]
        _ ≤ C * s := mul_le_mul_of_nonneg_left hrt_le hC_pos.le
    have hsub_eq : |absorbedDensity a s y - brownianHeatKernel s (y - 0)| =
        brownianHeatKernel s (2 * a - y) := by
      rw [absorbedDensity_def, sub_zero, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
    have hs_eps : C * s ≤ ε := by
      have hle : s ≤ ε / C := hs.2.trans (min_le_right _ _)
      calc C * s ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hle hC_pos.le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact hsub_eq ▸ hG_bd.trans hs_eps
  exact eq_movingBoundaryKilledDensity_of_heat_eq hW hcont h0 hF_cont ha hT hF_lip hF_diff
    hu_cont hu_diff hu_space hu_heat hright hneg_inf hinit t ⟨ht, by dsimp [T]; linarith⟩ x hx

/-- For any real Brownian motion `hB : IsBrownianReal B P`, positive threshold $a > 0$, and positive
horizon $t > 0$, the sub-probability law of $B_t$ restricted to $\{\tau_a > t\}$ has Lebesgue
density $q_a(t, x) \mathbf{1}_{(-\infty, a)}(x)$:
$P(B_t \in dx,\; \tau_a > t) = q_a(t, x)\,\mathbf{1}_{(-\infty, a)}(x)\,dx$. -/
theorem map_restrict_brownianArrivalTime_gt_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    (P.restrict {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω}).map (B t) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal ((Iio a).indicator (absorbedDensity a (t : ℝ)) x)) := by
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := isBrownianReal_exists_clean_version hB
  let hms : ∀ s, StronglyMeasurable (W s) := fun s ↦ (hW_meas s).stronglyMeasurable
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  have hset_ae : {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω} =ᵐ[P]
      {ω | (t : WithTop ℝ≥0) < movingBoundaryPassageTime 0 (fun _ ↦ a) W ω} := by
    filter_upwards [hBW] with ω hω
    have heq_B : brownianArrivalTime B a ω = brownianArrivalTime W a ω := by
      simp only [brownianArrivalTime_def, hω]
    rw [heq_B, brownianArrivalTime_eq_movingBoundaryPassageTime (hW_cont ω) (hW_zero ω) ha.le]
  have hbt_ae : B t =ᵐ[P.restrict {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω}]
      (fun ω ↦ 0 + W t ω) := by
    refine ae_restrict_of_ae (hBW.mono fun ω hω ↦ ?_)
    simp [hω t]
  rw [Measure.map_congr hbt_ae, Measure.restrict_congr_set hset_ae,
    map_eval_restrict_movingBoundaryPassageTime_gt hW_filt hW_cont hW_zero continuous_const ha ht]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ a :=
    ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, volume_singleton])
  filter_upwards [hne] with x hx_ne
  by_cases hx : x < a
  · rw [indicator_of_mem hx,
      absorbedDensity_eq_movingBoundaryKilledDensity hW_filt hW_cont hW_zero ha
        (NNReal.coe_pos.mpr ht) hx]
  · have hgt : a < x := lt_of_le_of_ne (not_lt.mp hx) hx_ne.symm
    rw [indicator_of_notMem hx,
      movingBoundaryKilledDensity_eq_zero_of_gt hW_filt hW_cont hW_zero continuous_const ha ht hgt]

/-- Analytic evaluation of $\int_{-\infty}^a q_a(t, x)\,dx$ as
$\Phi(a / \sqrt{t}) - (1 - \Phi(a / \sqrt{t}))$ for $t > 0$ and any $a \in \mathbb{R}$. -/
theorem integral_Iio_absorbedDensity_eq_cdf_sub_one_sub_cdf (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Iio a, absorbedDensity a t x =
      cdf (gaussianReal 0 1) (a / √t) - (1 - cdf (gaussianReal 0 1) (a / √t)) := by
  let v : ℝ≥0 := t.toNNReal
  have hv_pos : 0 < v := Real.toNNReal_pos.2 ht
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hv_coe : (v : ℝ) = t := Real.coe_toNNReal t ht.le
  have hpdf : ∀ x : ℝ, brownianHeatKernel t x = gaussianPDFReal 0 v x := fun x ↦ by
    rw [← hv_coe]
    exact brownianHeatKernel_eq_gaussianPDFReal hv_pos x
  have h1_int : IntegrableOn (brownianHeatKernel t) (Iio a) volume :=
    (integrable_brownianHeatKernel ht).integrableOn
  have h2_int : IntegrableOn (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) (Iio a) volume := by
    have heq : (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) =
        fun x : ℝ ↦ brownianHeatKernel t (x - 2 * a) := by
      ext x; rw [← brownianHeatKernel_neg, neg_sub]
    rw [heq]
    exact ((integrable_brownianHeatKernel ht).comp_sub_right (2 * a)).integrableOn
  have hsplit : ∫ x in Iio a, absorbedDensity a t x =
      (∫ x in Iio a, brownianHeatKernel t x) -
        ∫ x in Iio a, brownianHeatKernel t (2 * a - x) := by
    simp_rw [absorbedDensity_def]
    exact integral_sub h1_int h2_int
  have hterm1 : ∫ x in Iio a, brownianHeatKernel t x = cdf (gaussianReal 0 1) (a / √t) := by
    simp_rw [hpdf]
    rw [← integral_Iic_eq_integral_Iio, integral_Iic_gaussianPDFReal 0 hv_ne a,
      ← cdf_gaussianReal_eq 0 hv_ne a, cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne a, sub_zero, hv_coe]
  have hterm2 : ∫ x in Iio a, brownianHeatKernel t (2 * a - x) =
      1 - cdf (gaussianReal 0 1) (a / √t) := by
    have hchg : ∫ x in Iio a, brownianHeatKernel t (2 * a - x) =
        ∫ y in Iio (-a), brownianHeatKernel t y := by
      have heq : (fun x : ℝ ↦ brownianHeatKernel t (2 * a - x)) =
          fun x : ℝ ↦ brownianHeatKernel t (x + (-2 * a)) := by
        ext x; rw [← brownianHeatKernel_neg, show -(2 * a - x) = x + (-2 * a) by ring]
      rw [heq, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
      have hind : (fun x : ℝ ↦ (Iio a).indicator (fun z ↦ brownianHeatKernel t (z + (-2 * a))) x) =
          fun x : ℝ ↦ (Iio (-a)).indicator (brownianHeatKernel t) (x + (-2 * a)) := by
        ext x
        by_cases hx : x < a
        · have hx' : x + (-2 * a) < -a := by linarith
          rw [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : ¬ x + (-2 * a) < -a := by linarith
          rw [indicator_of_notMem hx, indicator_of_notMem hx']
      rw [hind]
      exact integral_add_right_eq_self ((Iio (-a)).indicator (brownianHeatKernel t)) (-2 * a)
    rw [hchg]
    simp_rw [hpdf]
    rw [← integral_Iic_eq_integral_Iio, integral_Iic_gaussianPDFReal 0 hv_ne (-a),
      ← cdf_gaussianReal_eq 0 hv_ne (-a), cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne (-a),
      sub_zero, hv_coe, neg_div, cdf_gaussianReal_zero_one_neg]
  rw [hsplit, hterm1, hterm2]

/-- Analytic evaluation $\int_{-\infty}^a q_a(t, x)\,dx = 2\Phi(a / \sqrt{t}) - 1$ for $t > 0$ and
any $a \in \mathbb{R}$. -/
theorem integral_Iio_absorbedDensity_eq_two_mul_cdf_sub_one (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Iio a, absorbedDensity a t x = 2 * cdf (gaussianReal 0 1) (a / √t) - 1 := by
  rw [integral_Iio_absorbedDensity_eq_cdf_sub_one_sub_cdf a ht]
  ring

/-- Analytic evaluation $\int_{-\infty}^a q_a(t, x)\,dx = \mathrm{erf}(a / \sqrt{2t})$ for $t > 0$
and any $a \in \mathbb{R}$. -/
theorem integral_Iio_absorbedDensity_eq_erf (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Iio a, absorbedDensity a t x = TauCeti.Real.erf (a / √(2 * t)) := by
  rw [integral_Iio_absorbedDensity_eq_two_mul_cdf_sub_one a ht, cdf_gaussianReal_zero_one,
    div_div, ← Real.sqrt_mul ht.le, mul_comm t 2]
  ring

/-- Exact real probability $P(\tau_a > t) = \int_{-\infty}^a q_a(t, x)\,dx$ for any real Brownian
motion `IsBrownianReal B P`, $a > 0$, and $t > 0$. -/
theorem probReal_brownianArrivalTime_gt_eq_integral_absorbedDensity {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω} =
      ∫ x in Iio a, absorbedDensity a (t : ℝ) x := by
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real univ)
    (map_restrict_brownianArrivalTime_gt_eq_withDensity hB ha ht)
  have hBt_ae :
      AEMeasurable (B t) (P.restrict {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω}) :=
    (hB.aemeasurable t).restrict
  rw [Measure.real_def, Measure.map_apply_of_aemeasurable hBt_ae MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, ← Measure.real_def] at hmap
  rw [hmap]
  let g : ℝ → ℝ := (Iio a).indicator (absorbedDensity a (t : ℝ))
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x < a
    · rw [Set.indicator_of_mem hx]
      exact absorbedDensity_nonneg ha.le hx.le (t : ℝ)
    · simp [hx]
  have hg_int : Integrable g volume :=
    (integrable_absorbedDensity a (NNReal.coe_pos.mpr ht)).indicator measurableSet_Iio
  rw [Measure.real_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn), integral_indicator measurableSet_Iio]

/-- For $a > 0$ and $t > 0$, the absorbed measure has total mass strictly less than $1$:
$P(\tau_a > t) < 1$. -/
theorem probReal_brownianArrivalTime_gt_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω} < 1 := by
  rw [probReal_brownianArrivalTime_gt_eq_integral_absorbedDensity hB ha ht,
    integral_Iio_absorbedDensity_eq_erf a (NNReal.coe_pos.mpr ht)]
  exact TauCeti.Real.erf_lt_one _

/-- Weak convergence of the absorbed density to the Dirac delta $\delta_0$ as $t \to 0^+$: for every
$a > 0$ and every bounded continuous function $f : \mathbb{R} \to \mathbb{R}$,
$\int_{-\infty}^a q_a(t, x) f(x)\,dx \to f(0)$ as $t \to 0^+$. -/
theorem tendsto_integral_absorbedDensity_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x in Iio a, absorbedDensity a t x * f x) (𝓝[>] 0) (𝓝 (f 0)) := by
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  have hB : IsBrownianReal W P := isBrownianReal_gluedWienerProcess
  have hcont : ∀ ω, Continuous (W · ω) := continuous_gluedWienerProcess
  have h0 : ∀ ω, W 0 ω = 0 := gluedWienerProcess_zero
  have hW_meas : ∀ s, Measurable (W s) := measurable_gluedWienerProcess
  let τ := brownianArrivalTime W a
  have hτ_eq : τ = movingBoundaryPassageTime 0 (fun _ ↦ a) W :=
    funext fun ω ↦ brownianArrivalTime_eq_movingBoundaryPassageTime (hcont ω) (h0 ω) ha.le
  have hτ_meas : Measurable τ := by
    rw [hτ_eq]
    exact measurable_movingBoundaryPassageTime hW_meas hcont continuous_const
  have hτ_pos : ∀ ω, 0 < τ ω := fun ω ↦ by
    rw [hτ_eq]
    exact movingBoundaryPassageTime_pos_of_lt (hcont ω) continuous_const (h0 ω) ha
  let F_int : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    {ω' | (t.toNNReal : WithTop ℝ≥0) < τ ω'}.indicator (fun ω' ↦ f (W t.toNNReal ω')) ω
  have hident : (fun t : ℝ ↦ ∫ x in Iio a, absorbedDensity a t x * f x) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ ∫ ω, F_int t ω ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let tnn : ℝ≥0 := t.toNNReal
    have htnn_pos : 0 < tnn := Real.toNNReal_pos.2 ht
    have htnn_coe : (tnn : ℝ) = t := Real.coe_toNNReal t ht.le
    have hmap := map_restrict_brownianArrivalTime_gt_eq_withDensity hB ha htnn_pos
    let g : ℝ → ℝ := (Iio a).indicator (absorbedDensity a t)
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
      dsimp only [g]
      by_cases hx : x < a
      · rw [Set.indicator_of_mem hx]
        exact absorbedDensity_nonneg ha.le hx.le t
      · simp [hx]
    have hg_meas : Measurable g :=
      ((contDiff_brownianHeatKernel (k := 0) t).continuous.sub
        ((contDiff_brownianHeatKernel (k := 0) t).continuous.comp
          (continuous_const.sub continuous_id))).measurable.indicator measurableSet_Iio
    have hlhs : ∫ ω, F_int t ω ∂P =
        ∫ x, f x ∂((P.restrict {ω | (tnn : WithTop ℝ≥0) < τ ω}).map (W tnn)) := by
      rw [integral_map (hW_meas tnn).aemeasurable f.continuous.aestronglyMeasurable,
        ← integral_indicator (measurableSet_lt measurable_const hτ_meas)]
    rw [hlhs, hmap, htnn_coe,
      integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun : (fun x : ℝ ↦ (ENNReal.ofReal (g x)).toReal • f x) =
        (Iio a).indicator (fun x ↦ absorbedDensity a t x * f x) := by
      ext x
      rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]
      by_cases hx : x < a <;> simp [g, hx]
    rw [hfun, integral_indicator measurableSet_Iio]
  have hlim_pt : ∀ ω, Tendsto (fun t : ℝ ↦ F_int t ω) (𝓝[>] 0) (𝓝 (f 0)) := fun ω ↦ by
    obtain ⟨u, hu_pos, hu_le⟩ : ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) ≤ τ ω := by
      cases hval : τ ω with
      | top => exact ⟨1, one_pos, le_top⟩
      | coe r =>
        exact ⟨r, WithTop.coe_lt_coe.mp (hval ▸ hτ_pos ω), le_rfl⟩
    have hev : (fun t : ℝ ↦ F_int t ω) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ f (W t.toNNReal ω) := by
      filter_upwards [Ioo_mem_nhdsGT (NNReal.coe_pos.mpr hu_pos)] with t ht
      have hlt : (t.toNNReal : WithTop ℝ≥0) < τ ω := by
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) hu_le
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.1.le]
        exact ht.2
      exact indicator_of_mem hlt _
    have hcont_t : Tendsto (fun t : ℝ ↦ f (W t.toNNReal ω)) (𝓝[>] 0) (𝓝 (f 0)) := by
      have h1 : Tendsto (fun t : ℝ ↦ t.toNNReal) (𝓝[>] 0) (𝓝 0) := by
        have hc : Tendsto Real.toNNReal (𝓝 0) (𝓝 0) := by
          simpa using continuous_real_toNNReal.tendsto 0
        exact hc.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ≥0 ↦ f (W s ω)) (𝓝 0) (𝓝 (f 0)) := by
        have hc : Continuous (fun s : ℝ≥0 ↦ f (W s ω)) := f.continuous.comp (hcont ω)
        simpa [h0 ω] using hc.tendsto 0
      exact h2.comp h1
    exact hcont_t.congr' hev.symm
  have hdct : Tendsto (fun t : ℝ ↦ ∫ ω, F_int t ω ∂P) (𝓝[>] 0) (𝓝 (∫ _ : _, f 0 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ ?_
      (integrable_const ‖f‖) (Eventually.of_forall hlim_pt)
    · refine Eventually.of_forall fun t ↦ ?_
      exact ((f.continuous.measurable.comp (hW_meas t.toNNReal)).indicator
        (measurableSet_lt measurable_const hτ_meas)).aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ ?_
      dsimp only [F_int]
      by_cases hω : (t.toNNReal : WithTop ℝ≥0) < τ ω
      · rw [indicator_of_mem hω]; exact f.norm_coe_le_norm _
      · rw [indicator_of_notMem hω, norm_zero]; exact norm_nonneg f
  rw [integral_const, probReal_univ, one_smul] at hdct
  exact hdct.congr' hident.symm

/-! ### Continuous survival and crossing probabilities -/

/-- The continuous survival probability $Q(a, t) = P\bigl(\sup_{0 \le s \le t} B_s \le a\bigr)$. -/
noncomputable def brownianSurvivalProb {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) : ℝ :=
  P.real {ω | processRunningMax B t ω ≤ a}

/-- Unfolding formula for `brownianSurvivalProb`. -/
theorem brownianSurvivalProb_def {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) :
    brownianSurvivalProb B P a t = P.real {ω | processRunningMax B t ω ≤ a} :=
  rfl

/-- The continuous crossing probability $H(a, t) = P\bigl(\sup_{0 \le s \le t} B_s > a\bigr)$. -/
noncomputable def brownianCrossingProb {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) : ℝ :=
  P.real {ω | a < processRunningMax B t ω}

/-- Unfolding formula for `brownianCrossingProb`. -/
theorem brownianCrossingProb_def {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) :
    brownianCrossingProb B P a t = P.real {ω | a < processRunningMax B t ω} :=
  rfl

/-- At horizon $t = 0$, the survival probability $Q(a, 0)$ equals $1$ for every $a \ge 0$. -/
theorem brownianSurvivalProb_zero {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) :
    brownianSurvivalProb B P a 0 = 1 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hae : {ω | processRunningMax B 0 ω ≤ a} =ᵐ[P] univ := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    simp [processRunningMax_zero, h0, ha]
  rw [brownianSurvivalProb_def, measureReal_congr hae, probReal_univ]

/-- The Brownian running maximum has no atom at any threshold $a \in \mathbb{R}$ for $t > 0$:
$P\bigl(\sup_{0 \le s \le t} B_s = a\bigr) = 0$. -/
theorem measure_processRunningMax_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    (a : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | processRunningMax B t ω = a} = 0 := by
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := isBrownianReal_exists_clean_version hB
  let hms : ∀ s, StronglyMeasurable (W s) := fun s ↦ (hW_meas s).stronglyMeasurable
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  have hlaw := hW_filt.hasLaw_processRunningMax_foldedNormalMeasure hW_cont hW_zero ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 ht)
  have hset_ae : {ω | processRunningMax B t ω = a} =ᵐ[P] (processRunningMax W t) ⁻¹' {a} := by
    filter_upwards [hBW] with ω hω
    have hmax : processRunningMax B t ω = processRunningMax W t ω := by
      simp only [processRunningMax_def]
      congr 1; ext y; simp [hω]
    simp [hmax]
  rw [measure_congr hset_ae, ← Measure.map_apply (measurable_processRunningMax hW_meas hW_cont t)
    (measurableSet_singleton a), hlaw.map_eq, foldedNormalMeasure_of_scale_pos hs,
    Measure.map_apply continuous_abs.measurable (measurableSet_singleton a)]
  have hv : (√(t : ℝ) ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (pow_pos hs 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hsub : (|·| : ℝ → ℝ) ⁻¹' {a} ⊆ {a} ∪ {-a} := fun x hx ↦ by
    have hax : |x| = a := hx
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (mem_singleton_iff.2 (by linarith))
    · exact Or.inr (mem_singleton_iff.2 (by linarith))
  exact measure_mono_null hsub (measure_union_null (measure_singleton a) (measure_singleton (-a)))

/-- Because $\sup_{0 \le s \le t} B_s$ has no atom at $a > 0$, strict arrival survival
$P(\tau_a > t)$ equals the running-maximum survival probability $Q(a, t) = P(M_t \le a)$. -/
theorem probReal_brownianArrivalTime_gt_eq_brownianSurvivalProb {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω} =
      brownianSurvivalProb B P a t := by
  obtain ⟨W, _, hW_cont, hW_zero, _, hBW⟩ := isBrownianReal_exists_clean_version hB
  have hlt_ae : {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω} =ᵐ[P]
      {ω | processRunningMax B t ω < a} := by
    filter_upwards [hBW] with ω hω
    have hτ : brownianArrivalTime B a ω = levelPassageTime W a ω := by
      have h1 : brownianArrivalTime B a ω = brownianArrivalTime W a ω := by
        simp only [brownianArrivalTime_def, hω]
      rw [h1, brownianArrivalTime_eq_levelPassageTime (hW_cont ω) (hW_zero ω) ha.le]
    have hM : processRunningMax B t ω = processRunningMax W t ω := by
      simp only [processRunningMax_def]; congr 1; ext y; simp [hω]
    rw [hτ, hM, ← not_le, ← not_le,
      levelPassageTime_le_iff_le_processRunningMax (hW_cont ω) t a]
  have hle_ae : {ω | processRunningMax B t ω < a} =ᵐ[P] {ω | processRunningMax B t ω ≤ a} := by
    have hnull : ∀ᵐ ω ∂P, processRunningMax B t ω ≠ a :=
      ae_iff.mpr (by simpa only [not_not] using measure_processRunningMax_eq_zero hB a ht)
    filter_upwards [hnull] with ω hne
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩
  rw [brownianSurvivalProb_def, measureReal_congr (hlt_ae.trans hle_ae)]

/-- Integral representation of the survival probability:
$Q(a, t) = \int_{-\infty}^a q_a(t, x)\,dx$ for $a > 0$ and $t > 0$. -/
theorem brownianSurvivalProb_eq_integral_absorbedDensity {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianSurvivalProb B P a t = ∫ x in Iio a, absorbedDensity a (t : ℝ) x := by
  rw [← probReal_brownianArrivalTime_gt_eq_brownianSurvivalProb hB ha ht,
    probReal_brownianArrivalTime_gt_eq_integral_absorbedDensity hB ha ht]

/-- Difference-of-normals representation of the survival probability:
$Q(a, t) = \Phi(a / \sqrt{t}) - \bigl(1 - \Phi(a / \sqrt{t})\bigr)$ for $a > 0$ and $t > 0$. -/
theorem brownianSurvivalProb_eq_cdf_sub_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianSurvivalProb B P a t =
      cdf (gaussianReal 0 1) (a / √(t : ℝ)) - (1 - cdf (gaussianReal 0 1) (a / √(t : ℝ))) := by
  rw [brownianSurvivalProb_eq_integral_absorbedDensity hB ha ht,
    integral_Iio_absorbedDensity_eq_cdf_sub_one_sub_cdf a (NNReal.coe_pos.mpr ht)]

/-- Standard normal distribution representation of the survival probability:
$Q(a, t) = 2\Phi(a / \sqrt{t}) - 1$ for $a > 0$ and $t > 0$. -/
theorem brownianSurvivalProb_eq_two_mul_cdf_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianSurvivalProb B P a t = 2 * cdf (gaussianReal 0 1) (a / √(t : ℝ)) - 1 := by
  rw [brownianSurvivalProb_eq_integral_absorbedDensity hB ha ht,
    integral_Iio_absorbedDensity_eq_two_mul_cdf_sub_one a (NNReal.coe_pos.mpr ht)]

/-- Error-function representation of the survival probability:
$Q(a, t) = \mathrm{erf}(a / \sqrt{2t})$ for $a > 0$ and $t > 0$. -/
theorem brownianSurvivalProb_eq_erf {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianSurvivalProb B P a t = TauCeti.Real.erf (a / √(2 * (t : ℝ))) := by
  rw [brownianSurvivalProb_eq_integral_absorbedDensity hB ha ht,
    integral_Iio_absorbedDensity_eq_erf a (NNReal.coe_pos.mpr ht)]

/-- Complementary relation $H(a, t) = 1 - Q(a, t)$ for any real Brownian motion
`IsBrownianReal B P`. -/
theorem brownianCrossingProb_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) (a : ℝ) (t : ℝ≥0) :
    brownianCrossingProb B P a t = 1 - brownianSurvivalProb B P a t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, _, hW_cont, _, hW_meas, hBW⟩ := isBrownianReal_exists_clean_version hB
  have hM_ae : processRunningMax B t =ᵐ[P] processRunningMax W t := by
    filter_upwards [hBW] with ω hω
    simp only [processRunningMax_def]; congr 1; ext y; simp [hω]
  have hnull : NullMeasurableSet {ω | processRunningMax B t ω ≤ a} P :=
    ((measurable_processRunningMax hW_meas hW_cont t).aemeasurable.congr
      hM_ae.symm).nullMeasurableSet_preimage measurableSet_Iic
  have hcompl : {ω | a < processRunningMax B t ω} = {ω | processRunningMax B t ω ≤ a}ᶜ := by
    ext ω; simp
  rw [brownianCrossingProb_def, hcompl, probReal_compl_eq_one_sub₀ hnull, brownianSurvivalProb_def]

/-- Complementary error function formula for the crossing probability:
$H(a, t) = \mathrm{erfc}(a / \sqrt{2t})$ for $a > 0$ and $t > 0$. -/
theorem brownianCrossingProb_eq_erfc {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianCrossingProb B P a t = TauCeti.Real.erfc (a / √(2 * (t : ℝ))) := by
  rw [brownianCrossingProb_eq_one_sub hB a t, brownianSurvivalProb_eq_erf hB ha ht,
    TauCeti.Real.erfc_def]

/-- Fermi's printed formula `fermiPrintedFormula (t : ℝ) a` coincides with the crossing probability
$H(a, t)$ rather than the survival probability $Q(a, t)$ for $a > 0$ and $t > 0$. -/
theorem brownianCrossingProb_eq_fermiPrintedFormula {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianCrossingProb B P a t = fermiPrintedFormula (t : ℝ) a :=
  brownianCrossingProb_eq_erfc hB ha ht

/-- Equality between the crossing probability $H(a, t)$ and the arrival probability
$P(\tau_a \le t)$ for $a > 0$ and $t > 0$. -/
theorem brownianCrossingProb_eq_probReal_brownianArrivalTime_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    brownianCrossingProb B P a t = P.real {ω | brownianArrivalTime B a ω ≤ (t : WithTop ℝ≥0)} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, _, hW_cont, hW_zero, hW_meas, hBW⟩ := isBrownianReal_exists_clean_version hB
  have hτ_ae : brownianArrivalTime B a =ᵐ[P] levelPassageTime W a := by
    filter_upwards [hBW] with ω hω
    have h1 : brownianArrivalTime B a ω = brownianArrivalTime W a ω := by
      simp only [brownianArrivalTime_def, hω]
    rw [h1, brownianArrivalTime_eq_levelPassageTime (hW_cont ω) (hW_zero ω) ha.le]
  have hnull : NullMeasurableSet {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω} P := by
    have hmeas : MeasurableSet {ω | (t : WithTop ℝ≥0) < levelPassageTime W a ω} :=
      measurableSet_lt measurable_const (measurable_levelPassageTime hW_meas hW_cont a)
    exact hmeas.nullMeasurableSet.congr (hτ_ae.symm.mono fun ω hω ↦ by
      change (t : WithTop ℝ≥0) < levelPassageTime W a ω ↔
        (t : WithTop ℝ≥0) < brownianArrivalTime B a ω
      rw [hω])
  have hcompl : {ω | brownianArrivalTime B a ω ≤ (t : WithTop ℝ≥0)} =
      {ω | (t : WithTop ℝ≥0) < brownianArrivalTime B a ω}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [brownianCrossingProb_eq_one_sub hB a t,
    ← probReal_brownianArrivalTime_gt_eq_brownianSurvivalProb hB ha ht,
    hcompl, probReal_compl_eq_one_sub₀ hnull]

/-! ### First-passage density, strong Markov convolution, Tonelli integration, and flux -/

/-- The Lévy first-passage density
$u_a(s) = \frac{a}{\sqrt{2\pi s^3}} \exp\bigl(-\frac{a^2}{2s}\bigr)$ for $s > 0$, totalized to $0$
for $s \le 0$. -/
noncomputable def firstPassageDensity (a s : ℝ) : ℝ :=
  if 0 < s then (a / √(2 * Real.pi * s ^ 3)) * Real.exp (-a ^ 2 / (2 * s)) else 0

/-- Unfolding formula for `firstPassageDensity`. -/
theorem firstPassageDensity_def (a s : ℝ) :
    firstPassageDensity a s =
      if 0 < s then (a / √(2 * Real.pi * s ^ 3)) * Real.exp (-a ^ 2 / (2 * s)) else 0 :=
  rfl

/-- Evaluation of `firstPassageDensity a s` for $s > 0$. -/
theorem firstPassageDensity_of_pos (a : ℝ) {s : ℝ} (hs : 0 < s) :
    firstPassageDensity a s = (a / √(2 * Real.pi * s ^ 3)) * Real.exp (-a ^ 2 / (2 * s)) := by
  simp [firstPassageDensity_def, hs]

/-- Evaluation of `firstPassageDensity a s` for $s \le 0$. -/
@[simp, grind =]
theorem firstPassageDensity_of_nonpos (a : ℝ) {s : ℝ} (hs : s ≤ 0) :
    firstPassageDensity a s = 0 := by
  simp [firstPassageDensity_def, not_lt.mpr hs]

/-- Identification of `firstPassageDensity a s` with `ProbabilityTheory.levyHittingDensity a s` for
$a > 0$. -/
theorem firstPassageDensity_eq_levyHittingDensity {a : ℝ} (ha : 0 < a) (s : ℝ) :
    firstPassageDensity a s = levyHittingDensity a s := by
  by_cases hs : 0 < s
  · rw [firstPassageDensity_of_pos a hs, levyHittingDensity_eq_of_pos ha hs]
    congr 1
    have hpow : s ^ (-(3 / 2 : ℝ)) = (√(s ^ 3))⁻¹ := by
      rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast s 3,
        ← Real.rpow_mul hs.le]
      norm_num
    rw [hpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr (pow_pos hs 3)).ne']
  · rw [firstPassageDensity_of_nonpos a (not_lt.mp hs),
      levyHittingDensity_of_nonpos a (not_lt.mp hs)]

/-- Nonnegativity of `firstPassageDensity a s` for $a \ge 0$. -/
theorem firstPassageDensity_nonneg {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    0 ≤ firstPassageDensity a s := by
  by_cases hs : 0 < s
  · rw [firstPassageDensity_of_pos a hs]; positivity
  · rw [firstPassageDensity_of_nonpos a (not_lt.mp hs)]

/-- Strict positivity of `firstPassageDensity a s` for $a > 0$ and $s > 0$. -/
theorem firstPassageDensity_pos {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    0 < firstPassageDensity a s := by
  rw [firstPassageDensity_of_pos a hs]; positivity

/-- Integrability of `firstPassageDensity a` over $\mathbb{R}$ for $a > 0$. -/
theorem integrable_firstPassageDensity {a : ℝ} (ha : 0 < a) :
    Integrable (firstPassageDensity a) volume := by
  have heq : firstPassageDensity a = levyHittingDensity a :=
    funext (firstPassageDensity_eq_levyHittingDensity ha)
  rw [heq]
  exact integrable_levyHittingDensity ha

/-- For any real Brownian motion `IsBrownianReal B P` and threshold $a > 0$, the finite-part arrival
time `(brownianArrivalTime B a ω).untopD 0` has Lebesgue density `firstPassageDensity a`. -/
theorem hasLaw_brownianArrivalTime_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) {a : ℝ} (ha : 0 < a) :
    HasLaw (fun ω ↦ (((brownianArrivalTime B a ω).untopD 0 : ℝ≥0) : ℝ))
      (volume.withDensity fun s ↦ ENNReal.ofReal (firstPassageDensity a s)) P := by
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := isBrownianReal_exists_clean_version hB
  let hms : ∀ s, StronglyMeasurable (W s) := fun s ↦ (hW_meas s).stronglyMeasurable
  have hW_filt := hW_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  have hlaw_W := hW_filt.hasLaw_levelPassageTime_levyMeasure hW_cont hW_zero ha
  have hae : (fun ω ↦ (((brownianArrivalTime B a ω).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[P]
      (fun ω ↦ (((levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ)) := by
    filter_upwards [hBW] with ω hω
    have h1 : brownianArrivalTime B a ω = brownianArrivalTime W a ω := by
      simp only [brownianArrivalTime_def, hω]
    rw [h1, brownianArrivalTime_eq_levelPassageTime (hW_cont ω) (hW_zero ω) ha.le]
  have hdens : levyMeasure 0 (a ^ 2) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (firstPassageDensity a s)) := by
    rw [levyMeasure_eq_withDensity]
    congr 1; ext s
    rw [levyPDF_eq_ofReal, ← levyHittingDensity_def, ← firstPassageDensity_eq_levyHittingDensity ha]
  rw [← hdens]
  exact hlaw_W.congr hae

/-- Strong Markov convolution representation of the absorbed density: for $a > 0$, $t > 0$, and
$x < a$, $q_a(t, x) = g_t(x) - \int_0^t u_a(s)\,g_{t - s}(x - a)\,ds$. -/
theorem absorbedDensity_eq_sub_convolution {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : x < a) :
    absorbedDensity a t x =
      brownianHeatKernel t x -
        ∫ s in Ioo 0 t, firstPassageDensity a s * brownianHeatKernel (t - s) (x - a) := by
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  have hW_meas : ∀ s, Measurable (W s) := measurable_gluedWienerProcess
  let hms : ∀ s, StronglyMeasurable (W s) := fun s ↦ (hW_meas s).stronglyMeasurable
  have hW_filt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hms
  have hcont := continuous_gluedWienerProcess
  have h0 := gluedWienerProcess_zero
  have hid := absorbedDensity_eq_movingBoundaryKilledDensity hW_filt hcont h0 ha ht hx
  rw [hid, movingBoundaryKilledDensity_def, sub_zero]
  congr 1
  have hτ_eq : movingBoundaryPassageTime 0 (fun _ ↦ a) W = levelPassageTime W a := by
    ext ω
    rw [← brownianArrivalTime_eq_movingBoundaryPassageTime (hcont ω) (h0 ω) ha.le,
      brownianArrivalTime_eq_levelPassageTime (hcont ω) (h0 ω) ha.le]
  have hfin_ae : ∀ᵐ ω ∂P, levelPassageTime W a ω < ⊤ :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_lt (measurable_levelPassageTime hW_meas hcont a) measurable_const)).mpr <| by
        simpa [driftedBrownian_zero_one] using
          hW_filt.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 le_rfl ha
  have hlaw : movingBoundaryPassageLaw 0 (fun _ ↦ a) W P =
      volume.withDensity (fun s ↦ ENNReal.ofReal (firstPassageDensity a s)) := by
    rw [movingBoundaryPassageLaw_def, hτ_eq]
    have hrest : P.restrict {ω | levelPassageTime W a ω < ⊤} = P :=
      Measure.restrict_eq_self_of_ae_mem hfin_ae
    rw [hrest, (hW_filt.hasLaw_levelPassageTime_levyMeasure hcont h0 ha).map_eq,
      levyMeasure_eq_withDensity]
    congr 1; ext s
    rw [levyPDF_eq_ofReal, ← levyHittingDensity_def, ← firstPassageDensity_eq_levyHittingDensity ha]
  have hf_meas : Measurable (firstPassageDensity a) := by
    have heq : firstPassageDensity a = levyHittingDensity a :=
      funext (firstPassageDensity_eq_levyHittingDensity ha)
    rw [heq]
    exact measurable_levyHittingDensity a
  rw [hlaw, restrict_withDensity measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [ENNReal.toReal_ofReal (firstPassageDensity_nonneg ha.le s), smul_eq_mul]

/-- Gaussian half-line symmetry: for every $s < t$ and every threshold $a \in \mathbb{R}$,
$\int_{-\infty}^a g_{t - s}(x - a)\,dx = 1 / 2$. -/
theorem integral_Iio_brownianHeatKernel_sub (a : ℝ) {s t : ℝ} (hst : s < t) :
    ∫ x in Iio a, brownianHeatKernel (t - s) (x - a) = 1 / 2 := by
  have hd : 0 < t - s := sub_pos.mpr hst
  let v : ℝ≥0 := (t - s).toNNReal
  have hv_pos : 0 < v := Real.toNNReal_pos.2 hd
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hchg : ∫ x in Iio a, brownianHeatKernel (t - s) (x - a) =
      ∫ y in Iio 0, brownianHeatKernel (t - s) y := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
    have hind : (fun x : ℝ ↦ (Iio a).indicator (fun z ↦ brownianHeatKernel (t - s) (z - a)) x) =
        fun x : ℝ ↦ (Iio 0).indicator (brownianHeatKernel (t - s)) (x - a) := by
      ext x
      by_cases hx : x < a
      · rw [indicator_of_mem hx, indicator_of_mem (sub_neg.mpr hx)]
      · have hx' : ¬ x - a < 0 := by linarith
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    rw [hind]
    exact integral_sub_right_eq_self ((Iio 0).indicator (brownianHeatKernel (t - s))) a
  rw [hchg]
  have hpdf : ∀ y : ℝ, brownianHeatKernel (t - s) y = gaussianPDFReal 0 v y := fun y ↦ by
    rw [← Real.coe_toNNReal (t - s) hd.le]
    exact brownianHeatKernel_eq_gaussianPDFReal hv_pos y
  simp_rw [hpdf]
  rw [← integral_Iic_eq_integral_Iio, integral_Iic_gaussianPDFReal 0 hv_ne 0]
  simp

/-- Tonelli integration of the strong Markov convolution: for $a > 0$ and $t > 0$,
$\int_{-\infty}^a q_a(t, x)\,dx = \Phi(a / \sqrt{t}) - \frac{1}{2} \int_0^t u_a(s)\,ds$. -/
theorem integral_Iio_absorbedDensity_eq_cdf_sub_half_integral {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ x in Iio a, absorbedDensity a t x =
      cdf (gaussianReal 0 1) (a / √t) - (1 / 2 : ℝ) * ∫ s in Ioo 0 t, firstPassageDensity a s := by
  let μs : Measure ℝ := volume.restrict (Ioo 0 t)
  let μx : Measure ℝ := volume.restrict (Iio a)
  let K : ℝ × ℝ → ℝ := fun p ↦ firstPassageDensity a p.1 * brownianHeatKernel (t - p.1) (p.2 - a)
  have hu_meas : Measurable (firstPassageDensity a) := by
    have heq : firstPassageDensity a = levyHittingDensity a :=
      funext (firstPassageDensity_eq_levyHittingDensity ha)
    rw [heq]
    exact measurable_levyHittingDensity a
  have hK_meas : Measurable K :=
    (hu_meas.comp measurable_fst).mul
      (measurable_uncurry_brownianHeatKernel.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_snd.sub measurable_const)))
  have hK_nn : ∀ p : ℝ × ℝ, 0 ≤ K p := fun p ↦
    mul_nonneg (firstPassageDensity_nonneg ha.le p.1) (brownianHeatKernel_nonneg _ _)
  have hprod_int : Integrable K (μs.prod μx) := by
    refine (integrable_prod_iff hK_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hd : 0 < t - s := sub_pos.mpr hs.2
      have hg : IntegrableOn (fun x : ℝ ↦ brownianHeatKernel (t - s) (x - a)) (Iio a) volume :=
        ((integrable_brownianHeatKernel hd).comp_sub_right a).integrableOn
      exact hg.const_mul (firstPassageDensity a s)
    · have hu_int : Integrable (firstPassageDensity a) μs :=
        (integrable_firstPassageDensity ha).integrableOn
      refine (hu_int.const_mul (1 / 2 : ℝ)).mono'
        (hK_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm : (fun x : ℝ ↦ ‖K (s, x)‖) = fun x : ℝ ↦ K (s, x) :=
        funext fun x ↦ Real.norm_of_nonneg (hK_nn (s, x))
      rw [hnorm]
      change (∫ x in Iio a, firstPassageDensity a s * brownianHeatKernel (t - s) (x - a)) ≤
        (1 / 2 : ℝ) * firstPassageDensity a s
      rw [integral_const_mul, integral_Iio_brownianHeatKernel_sub a hs.2, mul_comm]
  have hfub : ∫ x in Iio a, (∫ s in Ioo 0 t, K (s, x)) =
      (1 / 2 : ℝ) * ∫ s in Ioo 0 t, firstPassageDensity a s := by
    change (∫ x, (∫ s, K (s, x) ∂μs) ∂μx) = (1 / 2 : ℝ) * ∫ s, firstPassageDensity a s ∂μs
    rw [← integral_integral_swap hprod_int]
    have hinner : ∀ᵐ s ∂μs, (∫ x, K (s, x) ∂μx) = (1 / 2 : ℝ) * firstPassageDensity a s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      change (∫ x in Iio a, firstPassageDensity a s * brownianHeatKernel (t - s) (x - a)) = _
      rw [integral_const_mul, integral_Iio_brownianHeatKernel_sub a hs.2, mul_comm]
    rw [integral_congr_ae hinner, integral_const_mul]
  have hconv_eq : ∫ x in Iio a, absorbedDensity a t x =
      (∫ x in Iio a, brownianHeatKernel t x) - ∫ x in Iio a, (∫ s in Ioo 0 t, K (s, x)) := by
    have hcongr : EqOn (absorbedDensity a t)
        (fun x ↦ brownianHeatKernel t x - ∫ s in Ioo 0 t, K (s, x)) (Iio a) :=
      fun x hx ↦ absorbedDensity_eq_sub_convolution ha ht hx
    rw [setIntegral_congr_fun measurableSet_Iio hcongr]
    exact integral_sub (integrable_brownianHeatKernel ht).integrableOn hprod_int.integral_prod_right
  have hg_cdf : ∫ x in Iio a, brownianHeatKernel t x = cdf (gaussianReal 0 1) (a / √t) := by
    let v : ℝ≥0 := t.toNNReal
    have hv_pos : 0 < v := Real.toNNReal_pos.2 ht
    have hv_ne : v ≠ 0 := hv_pos.ne'
    have hpdf : ∀ x : ℝ, brownianHeatKernel t x = gaussianPDFReal 0 v x := fun x ↦ by
      rw [← Real.coe_toNNReal t ht.le]
      exact brownianHeatKernel_eq_gaussianPDFReal hv_pos x
    simp_rw [hpdf]
    rw [← integral_Iic_eq_integral_Iio, integral_Iic_gaussianPDFReal 0 hv_ne a,
      ← cdf_gaussianReal_eq 0 hv_ne a, cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne a, sub_zero,
      Real.coe_toNNReal t ht.le]
  rw [hconv_eq, hg_cdf, hfub]

/-- Standard normal tail evaluation of the cumulative first-passage integral: for $a > 0$ and
$t > 0$, $\int_0^t u_a(s)\,ds = 2\bigl(1 - \Phi(a / \sqrt{t})\bigr)$. -/
theorem integral_Ioo_firstPassageDensity_eq_two_mul_one_sub_cdf {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    ∫ s in Ioo 0 t, firstPassageDensity a s = 2 * (1 - cdf (gaussianReal 0 1) (a / √t)) := by
  let _ := isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have hmeas : (levyMeasure 0 (a ^ 2)).real (Iic t) = ∫ s in Ioo 0 t, firstPassageDensity a s := by
    have hsplit :
        (levyMeasure 0 (a ^ 2)).real (Iic t) = (levyMeasure 0 (a ^ 2)).real (Ioc 0 t) := by
      have hdiff : Ioc 0 t = Iic t \ Iic 0 := by
        ext s; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
      have h0 : (levyMeasure 0 (a ^ 2)).real (Iic 0) = 0 := by
        simp [Measure.real_def]
      rw [hdiff, measureReal_sdiff (Iic_subset_Iic.mpr ht.le) measurableSet_Iic, h0, sub_zero]
    rw [hsplit, measureReal_def, levyMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioc,
      show levyPDF 0 (a ^ 2) = fun s ↦ ENNReal.ofReal (firstPassageDensity a s) from
        funext fun s ↦ by
          rw [levyPDF_eq_ofReal, ← levyHittingDensity_def,
            ← firstPassageDensity_eq_levyHittingDensity ha],
      ← integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (firstPassageDensity_nonneg ha.le))
        (integrable_firstPassageDensity ha).aestronglyMeasurable.restrict,
      integral_Ioc_eq_integral_Ioo]
  rw [← hmeas, ← cdf_eq_real, cdf_levyMeasure_eq (pow_pos ha 2) 0 t, ite_eq_right (not_le.mpr ht),
    sub_zero]
  have hrad : √(a ^ 2 / (2 * t)) = a / √(2 * t) := by
    rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [hrad, ← fermiPrintedFormula_def, fermiPrintedFormula_eq_two_mul_one_sub_cdf ht a]

/-- Gaussian tail-integral representation of the cumulative first-passage integral: for $a > 0$ and
$t > 0$, $\int_0^t u_a(s)\,ds = \frac{2}{\sqrt{\pi}} \int_{a / \sqrt{2t}}^\infty e^{-z^2}\,dz$. -/
theorem integral_Ioo_firstPassageDensity_eq_gaussian_tail {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ s in Ioo 0 t, firstPassageDensity a s =
      (2 / √Real.pi) * ∫ z in Ioi (a / √(2 * t)), Real.exp (-z ^ 2) := by
  rw [integral_Ioo_firstPassageDensity_eq_two_mul_one_sub_cdf ha ht,
    ← fermiPrintedFormula_eq_two_mul_one_sub_cdf ht a,
    (fermiPrintedFormula_eq_mul_integral_Ioi ht a).symm]

/-- Mass conservation: the surviving mass $\int_{-\infty}^a q_a(t, x)\,dx$ and the absorbed mass
$\int_0^t u_a(s)\,ds$ sum to $1$ for all $a > 0$ and $t > 0$. -/
theorem integral_Iio_absorbedDensity_add_integral_firstPassageDensity {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (∫ x in Iio a, absorbedDensity a t x) + (∫ s in Ioo 0 t, firstPassageDensity a s) = 1 := by
  rw [integral_Iio_absorbedDensity_eq_two_mul_cdf_sub_one a ht,
    integral_Ioo_firstPassageDensity_eq_two_mul_one_sub_cdf ha ht]
  ring

/-- Polynomial lower bound on $\mathrm{erf}(x)$ for $x \ge 0$:
$x - x^3 / 3 \le \mathrm{erf}(x)$. -/
private lemma sub_cube_div_three_le_erf {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ TauCeti.Real.erf x := by
  have hcont_sq : Continuous fun s : ℝ ↦ s ^ 2 := by fun_prop
  have hcont_poly : Continuous fun s : ℝ ↦ 1 - s ^ 2 := by fun_prop
  have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2) := by fun_prop
  have hint_lo : x - x ^ 3 / 3 ≤ ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) := by
    have hpoly : (∫ s in (0 : ℝ)..x, (1 - s ^ 2)) = x - x ^ 3 / 3 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_sq.intervalIntegrable 0 x),
        intervalIntegral.integral_const, integral_pow]
      ring
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on hx
      (hcont_poly.intervalIntegrable 0 x) (hcont_exp.intervalIntegrable 0 x) fun s _ ↦ ?_
    linarith [Real.add_one_le_exp (-s ^ 2)]
  have hcoeff : 1 ≤ 2 / √Real.pi := by
    rw [one_le_div (Real.sqrt_pos.2 Real.pi_pos)]
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← h4]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) :=
    intervalIntegral.integral_nonneg hx fun s _ ↦ (Real.exp_pos _).le
  rw [TauCeti.Real.erf_def]
  calc x - x ^ 3 / 3 ≤ ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) := hint_lo
    _ = 1 * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) := (one_mul _).symm
    _ ≤ (2 / √Real.pi) * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff hint_nn

/-- Logical incompatibility of Fermi's printed final integration: for every $a > 0$, the surviving
mass $\int_{-\infty}^a q_a(t, x)\,dx$ cannot agree identically for all $t > 0$ with the cumulative
first-passage integral $\int_0^t u_a(s)\,ds$ (for instance at $t = a^2 / 2$, where
$Q = \mathrm{erf}(1)$ and $H = \mathrm{erfc}(1)$ are distinct). -/
theorem not_forall_integral_Iio_absorbedDensity_eq_integral_firstPassageDensity {a : ℝ}
    (ha : 0 < a) :
    ¬ ∀ t > 0, ∫ x in Iio a, absorbedDensity a t x = ∫ s in Ioo 0 t, firstPassageDensity a s := by
  intro hall
  let t₀ : ℝ := a ^ 2 / 2
  have ht₀ : 0 < t₀ := by positivity
  have heq := hall t₀ ht₀
  have hsum := integral_Iio_absorbedDensity_add_integral_firstPassageDensity ha ht₀
  have harg : a / √(2 * t₀) = 1 := by
    have h2 : 2 * t₀ = a ^ 2 := by dsimp [t₀]; ring
    rw [h2, Real.sqrt_sq ha.le, div_self ha.ne']
  have herf : ∫ x in Iio a, absorbedDensity a t₀ x = TauCeti.Real.erf 1 := by
    rw [integral_Iio_absorbedDensity_eq_erf a ht₀, harg]
  rw [← heq, herf] at hsum
  linarith [sub_cube_div_three_le_erf (zero_le_one : (0 : ℝ) ≤ 1)]

/-- Time derivative of the surviving mass: for $a > 0$ and $t > 0$,
$\frac{d}{dt} \int_{-\infty}^a q_a(t, x)\,dx = -u_a(t)$. -/
theorem hasDerivAt_integral_Iio_absorbedDensity {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in Iio a, absorbedDensity a s x) (-firstPassageDensity a t) t := by
  have hev : (fun s : ℝ ↦ ∫ x in Iio a, absorbedDensity a s x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ TauCeti.Real.erf (a / √(2 * s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact integral_Iio_absorbedDensity_eq_erf a hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have hsqrt_pos : 0 < √(2 * t) := Real.sqrt_pos.mpr h2t
  have hd_inner : HasDerivAt (fun s : ℝ ↦ a / √(2 * s)) (-a / (2 * t * √(2 * t))) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ √(2 * s)) (1 / √(2 * t)) t := by
      refine (((hasDerivAt_id' t).const_mul 2).sqrt h2t.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
    refine ((hasDerivAt_const t a).fun_div hsq hsqrt_pos.ne').congr_deriv ?_
    rw [zero_mul, zero_sub, Real.sq_sqrt h2t.le]
    field_simp [hsqrt_pos.ne', ht.ne']
  refine ((TauCeti.Real.hasDerivAt_erf (a / √(2 * t))).comp t hd_inner).congr_deriv ?_
  rw [firstPassageDensity_of_pos a ht, div_pow, Real.sq_sqrt h2t.le,
    show -(a ^ 2 / (2 * t)) = -a ^ 2 / (2 * t) by ring]
  have hrad : √Real.pi * (t * √(2 * t)) = √(2 * Real.pi * t ^ 3) := by
    have h1 : t = √(t ^ 2) := (Real.sqrt_sq ht.le).symm
    nth_rw 1 [h1]
    rw [← Real.sqrt_mul (sq_nonneg t), ← Real.sqrt_mul Real.pi_nonneg]
    congr 1
    ring
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [← hrad]
  field_simp [hpi_ne, ht.ne', hsqrt_pos.ne']

/-- Time derivative of the Brownian survival probability: for any real Brownian motion
`IsBrownianReal B P`, $a > 0$, and $t > 0$,
$\frac{d}{ds} Q(a, s)\big|_{s = t} = -u_a(t)$. -/
theorem hasDerivAt_brownianSurvivalProb {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ brownianSurvivalProb B P a s.toNNReal)
      (-firstPassageDensity a t) t := by
  have hev : (fun s : ℝ ↦ brownianSurvivalProb B P a s.toNNReal) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ x in Iio a, absorbedDensity a s x := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [brownianSurvivalProb_eq_integral_absorbedDensity hB ha (Real.toNNReal_pos.2 hs),
      Real.coe_toNNReal s hs.le]
  exact (hasDerivAt_integral_Iio_absorbedDensity ha ht).congr_of_eventuallyEq hev

/-- Boundary flux identity at the absorbing threshold: for $a > 0$ and $t > 0$,
$\frac{1}{2}\,\partial_x q_a(t, a) = -u_a(t)$. -/
theorem half_mul_deriv_absorbedDensity_at_threshold {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (1 / 2 : ℝ) * deriv (absorbedDensity a t) a = -firstPassageDensity a t := by
  rw [(hasDerivAt_absorbedDensity_space a ht a).deriv, show 2 * a - a = a by ring,
    brownianHeatKernel_eq_of_pos ht a, firstPassageDensity_of_pos a ht]
  have hrad : t * √(2 * Real.pi * t) = √(2 * Real.pi * t ^ 3) := by
    have h1 : t = √(t ^ 2) := (Real.sqrt_sq ht.le).symm
    nth_rw 1 [h1]
    rw [← Real.sqrt_mul (sq_nonneg t)]
    congr 1
    ring
  have hsq_ne : √(2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← hrad]
  field_simp [ht.ne', hsq_ne]
  ring

/-- Conservation of mass flux identity: for $a > 0$ and $t > 0$,
$\frac{d}{dt} \int_{-\infty}^a q_a(t, x)\,dx = \frac{1}{2}\,\partial_x q_a(t, a)$. -/
theorem deriv_integral_Iio_absorbedDensity_eq_flux {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    deriv (fun s : ℝ ↦ ∫ x in Iio a, absorbedDensity a s x) t =
      (1 / 2 : ℝ) * deriv (absorbedDensity a t) a := by
  rw [(hasDerivAt_integral_Iio_absorbedDensity ha ht).deriv,
    half_mul_deriv_absorbedDensity_at_threshold ha ht]

/-- Small-time initial survival limit: for $a > 0$,
$\int_{-\infty}^a q_a(s, x)\,dx \to 1$ as $s \to 0^+$. -/
theorem tendsto_integral_Iio_absorbedDensity_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ ∫ x in Iio a, absorbedDensity a s x) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun s : ℝ ↦ ∫ x in Iio a, absorbedDensity a s x) =ᶠ[𝓝[>] 0]
      fun s : ℝ ↦ TauCeti.Real.erf (a / √(2 * s)) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact integral_Iio_absorbedDensity_eq_erf a hs
  refine (TauCeti.Real.tendsto_erf_atTop.comp ?_).congr' hev.symm
  have hsqrt : Tendsto (fun s : ℝ ↦ √(2 * s)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ ↦ √(2 * s)) := by fun_prop
      have h0 : Tendsto (fun s : ℝ ↦ √(2 * s)) (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero, Real.sqrt_zero] using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact Real.sqrt_pos.mpr (mul_pos two_pos hs)
  exact Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hsqrt)

/-! ### Domain-authentic Wiener-space benchmark -/

/-- Concrete Wiener-space benchmark on `gluedWienerProcess` under `stdWienerInfinitePi` at
threshold $a = 1$ and horizon $t = 1$, simultaneously witnessing the absorbed sub-probability
density, survival and crossing formulas, strong Markov convolution, mass balance, boundary flux,
and strict discrepancy $Q(1, 1) \ne \mathrm{erfc}(1 / \sqrt{2})$. -/
theorem exists_continuous_absorption_wiener_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      (stdWienerInfinitePi.restrict
          {ω | ((1 : ℝ≥0) : WithTop ℝ≥0) < brownianArrivalTime gluedWienerProcess 1 ω}).map
          (gluedWienerProcess 1) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal ((Iio 1).indicator (absorbedDensity 1 1) x)) ∧
      brownianSurvivalProb gluedWienerProcess stdWienerInfinitePi 1 1 =
        TauCeti.Real.erf (1 / √2) ∧
      brownianCrossingProb gluedWienerProcess stdWienerInfinitePi 1 1 =
        fermiPrintedFormula 1 1 ∧
      absorbedDensity 1 1 0 =
        brownianHeatKernel 1 0 -
          ∫ s in Ioo 0 1, firstPassageDensity 1 s * brownianHeatKernel (1 - s) (-1) ∧
      deriv (fun s : ℝ ↦ ∫ x in Iio 1, absorbedDensity 1 s x) 1 = -firstPassageDensity 1 1 ∧
      brownianSurvivalProb gluedWienerProcess stdWienerInfinitePi 1 1 ≠
        fermiPrintedFormula 1 1 := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hsurv : brownianSurvivalProb gluedWienerProcess stdWienerInfinitePi 1 1 =
      TauCeti.Real.erf (1 / √2) := by
    simpa using brownianSurvivalProb_eq_erf hB one_pos (one_pos : (0 : ℝ≥0) < 1)
  have hcross : brownianCrossingProb gluedWienerProcess stdWienerInfinitePi 1 1 =
      fermiPrintedFormula 1 1 := by
    simpa using brownianCrossingProb_eq_fermiPrintedFormula hB one_pos (one_pos : (0 : ℝ≥0) < 1)
  refine ⟨inferInstance, hB, ?_, hsurv, hcross, ?_, ?_, ?_⟩
  · simpa using map_restrict_brownianArrivalTime_gt_eq_withDensity hB one_pos
      (one_pos : (0 : ℝ≥0) < 1)
  · simpa using absorbedDensity_eq_sub_convolution (x := 0) one_pos one_pos zero_lt_one
  · exact (hasDerivAt_integral_Iio_absorbedDensity one_pos one_pos).deriv
  · rw [hsurv, fermiPrintedFormula_def, mul_one, TauCeti.Real.erfc_def]
    intro heq
    have herf_eq : TauCeti.Real.erf (1 / √2) = 1 / 2 := by linarith
    have harg_gt : (2 : ℝ) / 3 < 1 / √2 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.2 two_pos), one_mul]
      have hsq : (2 * √2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have herf_lo := sub_cube_div_three_le_erf (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hlt := herf_lo.trans_lt (TauCeti.Real.strictMono_erf harg_gt)
    linarith

end Papers.arxiv_2610_15935

end
