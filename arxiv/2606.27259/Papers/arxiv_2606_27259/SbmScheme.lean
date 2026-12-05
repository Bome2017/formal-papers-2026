module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.MarkovChain.Simulation
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Sticky Brownian Motion Modified Euler-Maruyama Scheme

This module formalizes the modified Euler-Maruyama discretization for one-dimensional sticky
Brownian motion (SBM) on `[0, ∞)` and its one-step local error analysis proved
under standard Lean axioms.

Given stickiness parameter `κ ≥ 0` and time step `h > 0`, the boundary layer is `[0, √(3h)]` and
the exterior is `(√(3h), ∞)`. In the exterior, the scheme performs an Euler-Maruyama step with
increment `Z ~ Unif[-√(3h), √(3h)]`. In the boundary layer, with probability `sbmLambda κ h x` it
performs a reflected Euler-Maruyama update `|x + Z|`, and with probability `1 - sbmLambda κ h x`
it jumps to `0`.

## Main declarations

* `sbmLambda`, `lemma_bound_on_lambda_SBM` — jump probability and positivity/unit bounds.
* `unifStep`, `sbmKernel`, `isMarkovKernel_sbmKernel` — uniform step distribution and genuine
  Markov transition kernel on `ℝ` preserving `[0, ∞)`.
* `sbmStep`, `sbmChainLaw`, `hasLaw_sbmAlgorithm` — path law of the Markov chain and its
  realization via `TauCeti.Probability.randomizedChain` with i.i.d. `(Z_k, U_k)`.
* `lemma_sticky_bc_at_x_verbatim_counterexample`, `lemma_sticky_bc_at_x` — counterexample to the
  verbatim factor `1/2` boundary condition and proof under the intended sticky boundary condition.
* `sbmKernel_first_moment_inLayer`, `sbmKernel_second_moment_inLayer`, `lem_moments` — exact
  boundary-layer moments and cancellation identity.
* `lemma_1st_mom_order`, `lemma_3rd_mom_bound` — uniform `O(h)` first/second moment bounds and
  `O(h^2 + h * x)` third absolute moment bound.
* `SbmBackwardSol`, `SbmSpatialBounds`, `SbmTimeBound`, `sbmBackward_benchmark_satisfiable` —
  backward PDE formulation, derivative bounds, and satisfiability on a concrete eigenfunction.
* `thm_local_err_cont_scheme`, `corollary_local_err` — local one-step error estimates on the
  boundary layer and exterior, and cumulative boundary-layer expectation bound.

## Source correspondence

Formalizes Section 3.1 through Corollary 3.4.1 of `main.tex`
(arXiv:2606.27259v1): Lemma 3.1 (`lemma_bound_on_lambda_SBM`), Algorithm 1 (`hasLaw_sbmAlgorithm`),
Lemma 3.2 (`lemma_sticky_bc_at_x`), Lemma 3.3 (`lem_moments`), Lemma 3.7 (`lemma_1st_mom_order`),
Lemma 3.8 (`lemma_3rd_mom_bound`), Theorem 3.4 (`thm_local_err_cont_scheme`), and Corollary 3.4.1
(`corollary_local_err`).

## Formalization Notes

* Lemma 3.2 in `arXiv:2606.27259v1` states the sticky boundary condition with an extra factor `1/2`
  on the left (`(1/2) * ∂_x u(t, 0) = κ * ∂_{xx} u(t, 0)`), whereas the SBM backward equation uses
  `∂_x u(t, 0) = κ * ∂_{xx} u(t, 0)`. `lemma_sticky_bc_at_x_verbatim_counterexample` refutes the
  verbatim hypothesis and `lemma_sticky_bc_at_x` proves the result under the corrected condition.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter Topology Nat

namespace Papers.arxiv_2606_27259

/-! ### Section 1: Boundary-layer probability `sbmLambda` -/

/-- Boundary-layer continuation probability in the modified Euler-Maruyama scheme for sticky
Brownian motion. -/
def sbmLambda (κ h x : ℝ) : ℝ :=
  (x ^ 2 + 2 * κ * x + h) /
    ((κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h))

/-- Definitional unfolding of `sbmLambda`. -/
theorem sbmLambda_def (κ h x : ℝ) :
    sbmLambda κ h x = (x ^ 2 + 2 * κ * x + h) /
      ((κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h)) := rfl

private theorem sbmLambda_denom_eq {κ h x : ℝ} (hh : 0 < h) :
    (κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h) =
      (x ^ 2 + 2 * κ * x + h) + (κ / Real.sqrt (3 * h)) * (x - Real.sqrt (3 * h)) ^ 2 := by
  have hr : Real.sqrt (3 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hr]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]

/-- For `κ ≥ 0`, `h > 0`, and `x ≥ 0`, `sbmLambda κ h x` is strictly positive. -/
theorem sbmLambda_pos_of_nonneg {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hx : 0 ≤ x) :
    0 < sbmLambda κ h x := by
  rw [sbmLambda_def, sbmLambda_denom_eq hh]
  exact div_pos (by positivity) (by
    linarith [show 0 < x ^ 2 + 2 * κ * x + h from by positivity,
      mul_nonneg (div_nonneg hκ (Real.sqrt_nonneg (3 * h))) (sq_nonneg (x - Real.sqrt (3 * h)))])

/-- For `κ ≥ 0`, `h > 0`, and `x ≥ 0`, `sbmLambda κ h x ≤ 1`. -/
theorem sbmLambda_le_one_of_nonneg {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hx : 0 ≤ x) :
    sbmLambda κ h x ≤ 1 := by
  rw [sbmLambda_def, sbmLambda_denom_eq hh]
  have hrem := mul_nonneg (div_nonneg hκ (Real.sqrt_nonneg (3 * h)))
    (sq_nonneg (x - Real.sqrt (3 * h)))
  rw [div_le_one (by linarith [show 0 < x ^ 2 + 2 * κ * x + h from by positivity])]; linarith

/-- On the boundary layer `[0, √(3h)]`, `sbmLambda κ h x` lies in `(0, 1]`, with equality at `1`
if and only if `x = √(3h)` or `κ = 0`. -/
theorem lemma_bound_on_lambda_SBM {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h))) :
    sbmLambda κ h x ∈ Set.Icc 0 1 ∧ 0 < sbmLambda κ h x ∧
      (sbmLambda κ h x = 1 ↔ x = Real.sqrt (3 * h) ∨ κ = 0) := by
  have hx0 : 0 ≤ x := hx.1
  have hpos := sbmLambda_pos_of_nonneg hκ hh hx0
  refine ⟨⟨hpos.le, sbmLambda_le_one_of_nonneg hκ hh hx0⟩, hpos, ?_⟩
  rw [sbmLambda_def, sbmLambda_denom_eq hh]
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hrem := mul_nonneg (div_nonneg hκ hr.le) (sq_nonneg (x - Real.sqrt (3 * h)))
  rw [div_eq_one_iff_eq (by linarith [show 0 < x ^ 2 + 2 * κ * x + h from by positivity])]
  refine ⟨fun heq ↦ (mul_eq_zero.mp (by linarith :
      (κ / Real.sqrt (3 * h)) * (x - Real.sqrt (3 * h)) ^ 2 = 0)).elim
    (fun h1 ↦ Or.inr ((div_eq_zero_iff.mp h1).resolve_right hr.ne'))
    (fun h2 ↦ Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))),
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

/-! ### Section 2: Uniform increment measure, transition kernel, and path law -/

/-- Symmetric uniform increment distribution on `[-√(3h), √(3h)]`. -/
def unifStep (h : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.sqrt (3 * h)))⁻¹ •
    MeasureTheory.volume.restrict (Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)))

/-- Definitional unfolding of `unifStep`. -/
theorem unifStep_def (h : ℝ) :
    unifStep h = (ENNReal.ofReal (2 * Real.sqrt (3 * h)))⁻¹ •
      MeasureTheory.volume.restrict (Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h))) := rfl

/-- `unifStep h` coincides with `TauCeti.Probability.uniformMeasure (-√(3h)) (√(3h))`. -/
theorem unifStep_eq_uniformMeasure (h : ℝ) :
    unifStep h = TauCeti.Probability.uniformMeasure (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)) := by
  rw [unifStep_def, TauCeti.Probability.uniformMeasure_eq_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, sub_neg_eq_add, ← two_mul]

/-- For positive `h`, `unifStep h` is a probability measure. -/
theorem isProbabilityMeasure_unifStep {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unifStep h) := by
  rw [unifStep_eq_uniformMeasure]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 3 * h)])

/-- For every `h : ℝ`, `unifStep h` is a finite measure. -/
instance isFiniteMeasure_unifStep (h : ℝ) : IsFiniteMeasure (unifStep h) := by
  rw [unifStep_eq_uniformMeasure]; infer_instance

/-- Under `unifStep h` for `h > 0`, samples lie in `[-√(3h), √(3h)]` almost surely. -/
theorem ae_mem_Icc_unifStep {h : ℝ} (_hh : 0 < h) :
    ∀ᵐ z ∂unifStep h, z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)) := by
  rw [unifStep_eq_uniformMeasure]
  exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hz ↦ Set.Ioc_subset_Icc_self hz

/-- Integrating against `unifStep h` reduces to the normalized interval integral on
`[-√(3h), √(3h)]`. -/
theorem integral_unifStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ}
    (_hh : 0 < h) (g : ℝ → E) :
    ∫ z, g z ∂unifStep h =
      (2 * Real.sqrt (3 * h))⁻¹ • ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), g z := by
  rw [unifStep_eq_uniformMeasure,
    TauCeti.Probability.integral_uniformMeasure (by linarith [Real.sqrt_nonneg (3 * h)]),
    sub_neg_eq_add, ← two_mul]

/-- Integrability on `[-√(3h), √(3h)]` of any function continuous on that closed interval with
respect to `unifStep h`. -/
theorem integrable_unifStep_of_continuousOn {E : Type*} [NormedAddCommGroup E] {h : ℝ}
    (g : ℝ → E) (hg : ContinuousOn g (Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)))) :
    Integrable g (unifStep h) := by
  rw [unifStep_eq_uniformMeasure]
  exact TauCeti.Probability.integrable_uniformMeasure
    (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

private theorem integral_pow_unifStep {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∫ z, z ^ m ∂unifStep h = (2 * Real.sqrt (3 * h))⁻¹ *
      ((Real.sqrt (3 * h) ^ (m + 1) - (-Real.sqrt (3 * h)) ^ (m + 1)) / ((m : ℝ) + 1)) := by
  rw [integral_unifStep hh, smul_eq_mul, integral_pow]

/-- Mean of `unifStep h` is `0`. -/
theorem unifStep_moment_one {h : ℝ} (hh : 0 < h) : ∫ z, z ∂unifStep h = 0 := by
  simpa using integral_pow_unifStep hh 1

/-- Second moment (variance) of `unifStep h` is `h`. -/
theorem unifStep_moment_two {h : ℝ} (hh : 0 < h) : ∫ z, z ^ 2 ∂unifStep h = h := by
  have hr : Real.sqrt (3 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_pow_unifStep hh 2, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
    show (2 + 1 : ℕ) = 3 by rfl, show Real.sqrt (3 * h) ^ 3 - (-Real.sqrt (3 * h)) ^ 3 =
      2 * (3 * h) * Real.sqrt (3 * h) from by
        calc _ = 2 * Real.sqrt (3 * h) ^ 2 * Real.sqrt (3 * h) := by ring
          _ = 2 * (3 * h) * Real.sqrt (3 * h) := by rw [Real.sq_sqrt (by positivity)]]
  field_simp [hr]

/-- Third moment of `unifStep h` is `0`. -/
theorem unifStep_moment_three {h : ℝ} (hh : 0 < h) : ∫ z, z ^ 3 ∂unifStep h = 0 := by
  rw [integral_pow_unifStep hh 3]; ring_nf

/-- Fourth moment of `unifStep h` is `(9 / 5) * h ^ 2`. -/
theorem unifStep_moment_four {h : ℝ} (hh : 0 < h) :
    ∫ z, z ^ 4 ∂unifStep h = (9 / 5 : ℝ) * h ^ 2 := by
  have hr : Real.sqrt (3 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_pow_unifStep hh 4, show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num,
    show (4 + 1 : ℕ) = 5 by rfl, show Real.sqrt (3 * h) ^ 5 - (-Real.sqrt (3 * h)) ^ 5 =
      2 * (3 * h) ^ 2 * Real.sqrt (3 * h) from by
        calc _ = 2 * (Real.sqrt (3 * h) ^ 2) ^ 2 * Real.sqrt (3 * h) := by ring
          _ = 2 * (3 * h) ^ 2 * Real.sqrt (3 * h) := by rw [Real.sq_sqrt (by positivity)]]
  field_simp [hr]; ring

private theorem measurable_map_unifStep (h : ℝ) {psi : ℝ → ℝ → ℝ}
    (hpsi : Measurable (Function.uncurry psi)) :
    Measurable fun x ↦ (unifStep h).map (psi x) := by
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  have hm : ∀ x, Measurable (psi x) := fun x ↦ hpsi.comp (measurable_const.prodMk measurable_id)
  simp_rw [Measure.map_apply (hm _) hs, show ∀ x, (unifStep h) (psi x ⁻¹' s) =
      ∫⁻ z, s.indicator 1 (psi x z) ∂unifStep h from fun x ↦ by
    rw [← lintegral_indicator_one (hs.preimage (hm x))]
    exact lintegral_congr fun z ↦ by by_cases hz : psi x z ∈ s <;> simp [hz]]
  exact Measurable.lintegral_prod_right ((measurable_const.indicator hs).comp hpsi)

private theorem ae_map_unifStep {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Measurable f)
    {p : ℝ → Prop} (hp : MeasurableSet {y | p y})
    (hpt : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)), p (f z)) :
    ∀ᵐ y ∂(unifStep h).map f, p y := by
  rw [ae_map_iff hf.aemeasurable hp]; exact (ae_mem_Icc_unifStep hh).mono hpt

private theorem measurable_sbmLambda_max (κ h : ℝ) :
    Measurable fun x : ℝ ↦ sbmLambda κ h (max x 0) := by
  have hmax : Measurable fun x : ℝ ↦ max x 0 := measurable_id.max measurable_const
  exact ((hmax.pow_const 2).add (measurable_const.mul hmax) |>.add measurable_const).div
    (((measurable_const.mul (hmax.pow_const 2)).add measurable_const).add measurable_const)

/-- One-step Markov transition kernel of the modified Euler-Maruyama scheme for sticky Brownian
motion. On `[0, ∞)` it agrees with the piecewise exterior/boundary-layer update of the scheme;
for `x < 0` the jump probability is evaluated at `max x 0 = 0` so the kernel stays Markov on `ℝ`. -/
def sbmKernel (κ h : ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun x :=
    if Real.sqrt (3 * h) < x then
      (unifStep h).map (fun z ↦ x + z)
    else
      ENNReal.ofReal (sbmLambda κ h (max x 0)) • (unifStep h).map (fun z ↦ |x + z|) +
        ENNReal.ofReal (1 - sbmLambda κ h (max x 0)) • Measure.dirac 0
  measurable' := by
    have hm1 := measurable_map_unifStep h (measurable_fst.add measurable_snd)
    have hm2 : Measurable fun x : ℝ ↦ (unifStep h).map (fun z ↦ |x + z|) :=
      measurable_map_unifStep h (psi := fun x z ↦ |x + z|)
        (continuous_abs.measurable.comp (measurable_fst.add measurable_snd))
    have hm_lam := measurable_sbmLambda_max κ h
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) hm1 ?_
    refine Measure.measurable_measure.2 fun s hs ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp hm_lam).mul ((Measure.measurable_coe hs).comp hm2)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hm_lam)).mul measurable_const)

/-- `sbmKernel κ h` is measurable as a function `ℝ → Measure ℝ`. -/
theorem sbmKernel_measurable (κ h : ℝ) : Measurable (sbmKernel κ h) := (sbmKernel κ h).measurable

/-- Definitional evaluation of `sbmKernel κ h x`. -/
theorem sbmKernel_apply (κ h x : ℝ) :
    sbmKernel κ h x =
      if Real.sqrt (3 * h) < x then
        (unifStep h).map (fun z ↦ x + z)
      else
        ENNReal.ofReal (sbmLambda κ h (max x 0)) • (unifStep h).map (fun z ↦ |x + z|) +
          ENNReal.ofReal (1 - sbmLambda κ h (max x 0)) • Measure.dirac 0 := rfl

/-- Outside the boundary layer (`x > √(3h)`), `sbmKernel κ h x` is the unreflected shift of
`unifStep h`. -/
theorem sbmKernel_apply_of_gt {κ h x : ℝ} (hx : Real.sqrt (3 * h) < x) :
    sbmKernel κ h x = (unifStep h).map (fun z ↦ x + z) := by
  rw [sbmKernel_apply, ite_eq_left hx]

/-- On the boundary layer `0 ≤ x ≤ √(3h)`, `sbmKernel κ h x` is the convex mixture of the
reflected step `(unifStep h).map (fun z ↦ |x + z|)` with weight `sbmLambda κ h x` and `dirac 0`
with weight `1 - sbmLambda κ h x`. -/
theorem sbmKernel_apply_of_le {κ h x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.sqrt (3 * h)) :
    sbmKernel κ h x =
      ENNReal.ofReal (sbmLambda κ h x) • (unifStep h).map (fun z ↦ |x + z|) +
        ENNReal.ofReal (1 - sbmLambda κ h x) • Measure.dirac 0 := by
  rw [sbmKernel_apply, ite_eq_right (not_lt.mpr hx), max_eq_left hx0]

/-- For `κ ≥ 0` and `h > 0`, `sbmKernel κ h` is a Markov kernel. -/
theorem isMarkovKernel_sbmKernel {κ h : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) :
    IsMarkovKernel (sbmKernel κ h) := by
  have _ := isProbabilityMeasure_unifStep hh
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : Real.sqrt (3 * h) < x
  · rw [sbmKernel_apply_of_gt hx, Measure.map_apply (by fun_prop) .univ]; simp
  · rw [sbmKernel_apply, ite_eq_right hx, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ, measure_univ,
      measure_univ, mul_one, mul_one]
    have hx_nn : 0 ≤ max x 0 := le_max_right x 0
    rw [← ENNReal.ofReal_add (sbmLambda_pos_of_nonneg hκ hh hx_nn).le
      (sub_nonneg.mpr (sbmLambda_le_one_of_nonneg hκ hh hx_nn))]; simp

/-- For `κ ≥ 0`, `h > 0`, and `x ≥ 0`, `sbmKernel κ h x` is supported on `[0, ∞)`. -/
theorem sbmKernel_ae_nonneg {κ h x : ℝ} (_hκ : 0 ≤ κ) (hh : 0 < h) (hx : 0 ≤ x) :
    ∀ᵐ y ∂sbmKernel κ h x, 0 ≤ y := by
  by_cases hgt : Real.sqrt (3 * h) < x
  · rw [sbmKernel_apply_of_gt hgt]
    exact ae_map_unifStep hh (by fun_prop) measurableSet_Ici fun z hz ↦ by linarith [hz.1]
  · rw [sbmKernel_apply_of_le hx (not_lt.mp hgt), ae_iff,
      show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 from by ext y; simp,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (by fun_prop : Measurable fun z ↦ |x + z|) measurableSet_Iio,
      show (fun z ↦ |x + z|) ⁻¹' Set.Iio 0 = ∅ from
        by ext z; simp [not_lt.mpr (abs_nonneg (x + z))],
      measure_empty, Measure.dirac_apply' _ measurableSet_Iio]; simp

/-- For `κ ≥ 0`, `h > 0`, and `x ≥ 0`, `sbmKernel κ h x` is supported on `[0, x + √(3h)]`. -/
theorem sbmKernel_ae_mem_Icc {κ h x : ℝ} (_hκ : 0 ≤ κ) (hh : 0 < h) (hx : 0 ≤ x) :
    ∀ᵐ y ∂sbmKernel κ h x, y ∈ Set.Icc 0 (x + Real.sqrt (3 * h)) := by
  have hm : MeasurableSet {y : ℝ | y ∈ Set.Icc 0 (x + Real.sqrt (3 * h))} := measurableSet_Icc
  by_cases hgt : Real.sqrt (3 * h) < x
  · rw [sbmKernel_apply_of_gt hgt]
    exact ae_map_unifStep hh (by fun_prop) hm fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rw [sbmKernel_apply_of_le hx (not_lt.mp hgt), ae_iff,
      show {y : ℝ | y ∉ Set.Icc 0 (x + Real.sqrt (3 * h))} =
        (Set.Icc 0 (x + Real.sqrt (3 * h)))ᶜ from rfl,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hmap : ((unifStep h).map (fun z ↦ |x + z|)) (Set.Icc 0 (x + Real.sqrt (3 * h)))ᶜ = 0 :=
      ae_iff.mp <| ae_map_unifStep hh (by fun_prop) hm fun z hz ↦ ⟨abs_nonneg _, abs_le.mpr
        ⟨by linarith [hz.1, Real.sqrt_nonneg (3 * h)], by linarith [hz.2]⟩⟩
    have h0 : (0 : ℝ) ∉ (Set.Icc 0 (x + Real.sqrt (3 * h)))ᶜ :=
      not_not.mpr ⟨le_rfl, add_nonneg hx (Real.sqrt_nonneg _)⟩
    rw [hmap, Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem h0,
      mul_zero, mul_zero, add_zero]

private theorem aesm_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    AEStronglyMeasurable f μ :=
  (hf.comp_continuous (continuous_id.max continuous_const) fun y ↦ le_max_right y 0
    ).aestronglyMeasurable.congr (hμ.mono fun y hy ↦ by simp [max_eq_left hy])

private theorem integrable_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hx : 0 ≤ x)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    Integrable f (sbmKernel κ h x) := by
  have _ := isMarkovKernel_sbmKernel hκ hh
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono fun y (hy : y ∈ Set.Icc 0 (x + Real.sqrt (3 * h))) ↦ hy.1)
  exact Integrable.mono' (integrable_const C)
    (aesm_of_continuousOn_Ici (sbmKernel_ae_nonneg hκ hh hx) hf)
    ((sbmKernel_ae_mem_Icc hκ hh hx).mono fun y hy ↦ hC y hy)

/-- One-step integral against `sbmKernel κ h x` outside the boundary layer (`x > √(3h)`), reduced
to an interval integral over `[-√(3h), √(3h)]`. -/
theorem integral_sbmKernel_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ h x : ℝ} (hh : 0 < h) (hx : Real.sqrt (3 * h) < x)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    ∫ y, f y ∂sbmKernel κ h x =
      (2 * Real.sqrt (3 * h))⁻¹ • ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), f (x + z) := by
  have hae : ∀ᵐ y ∂(unifStep h).map (fun z ↦ x + z), 0 ≤ y :=
    ae_map_unifStep hh (by fun_prop) measurableSet_Ici fun z hz ↦ by linarith [hz.1, hx]
  rw [sbmKernel_apply_of_gt hx,
    integral_map (by fun_prop : Measurable fun z ↦ x + z).aemeasurable
      (aesm_of_continuousOn_Ici hae hf), integral_unifStep hh]

/-- One-step integral against `sbmKernel κ h x` on the boundary layer (`0 ≤ x ≤ √(3h)`), reduced
to an interval integral over `[-√(3h), √(3h)]` and the boundary value at `0`. -/
theorem integral_sbmKernel_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hx0 : 0 ≤ x)
    (hx : x ≤ Real.sqrt (3 * h)) {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    ∫ y, f y ∂sbmKernel κ h x =
      sbmLambda κ h x •
        ((2 * Real.sqrt (3 * h))⁻¹ •
          ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), f |x + z|) +
        (1 - sbmLambda κ h x) • f 0 := by
  have hae : ∀ᵐ y ∂(unifStep h).map (fun z ↦ |x + z|), 0 ≤ y :=
    ae_map_unifStep hh (by fun_prop) measurableSet_Ici fun z _ ↦ abs_nonneg _
  have haesm := aesm_of_continuousOn_Ici hae hf
  have hint_map : Integrable f ((unifStep h).map (fun z ↦ |x + z|)) :=
    (integrable_map_measure haesm (by fun_prop : Measurable fun z ↦ |x + z|).aemeasurable).mpr
      (integrable_unifStep_of_continuousOn (h := h) (fun z ↦ f |x + z|)
        (hf.comp (by fun_prop : Continuous fun z ↦ |x + z|).continuousOn fun _ _ ↦ abs_nonneg _))
  rw [sbmKernel_apply_of_le hx0 hx,
    integral_add_measure (hint_map.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map (by fun_prop : Measurable fun z ↦ |x + z|).aemeasurable haesm,
    integral_dirac f 0, integral_unifStep hh,
    ENNReal.toReal_ofReal (sbmLambda_pos_of_nonneg hκ hh hx0).le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (sbmLambda_le_one_of_nonneg hκ hh hx0))]

/-- Single-step update map of the discrete scheme driven by `(Z_k, U_k)`. -/
def sbmStep (κ h x : ℝ) (zu : ℝ × ℝ) : ℝ :=
  if Real.sqrt (3 * h) < x then x + zu.1
  else if zu.2 ≤ sbmLambda κ h (max x 0) then |x + zu.1| else 0

/-- Canonical path law of the modified Euler-Maruyama Markov chain started deterministically at
`x₀`. -/
def sbmChainLaw (κ h x₀ : ℝ) (hκ : 0 ≤ κ) (hh : 0 < h) : Measure (ℕ → ℝ) :=
  @TauCeti.Probability.markovChainLaw ℝ _ (Measure.dirac x₀) (sbmKernel κ h)
    (isMarkovKernel_sbmKernel hκ hh)

/-- Definitional unfolding of `sbmChainLaw`. -/
theorem sbmChainLaw_def (κ h x₀ : ℝ) (hκ : 0 ≤ κ) (hh : 0 < h) :
    sbmChainLaw κ h x₀ hκ hh =
      @TauCeti.Probability.markovChainLaw ℝ _ (Measure.dirac x₀) (sbmKernel κ h)
        (isMarkovKernel_sbmKernel hκ hh) := rfl

private theorem measurable_uncurry_sbmStep (κ h : ℝ) :
    Measurable (Function.uncurry (sbmStep κ h)) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_fst.add measurable_snd.fst)
    (Measurable.ite (measurableSet_le measurable_snd.snd
        ((measurable_sbmLambda_max κ h).comp measurable_fst))
      (continuous_abs.measurable.comp (measurable_fst.add measurable_snd.fst)) measurable_const)

private theorem map_prod_sbmStep {κ h : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (x : ℝ) :
    ((unifStep h).prod (TauCeti.Probability.uniformMeasure 0 1)).map (sbmStep κ h x) =
      sbmKernel κ h x := by
  classical
  have _ := isProbabilityMeasure_unifStep hh
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hs : Measurable (sbmStep κ h x) :=
    (measurable_uncurry_sbmStep κ h).comp (measurable_const.prodMk measurable_id)
  by_cases hgt : Real.sqrt (3 * h) < x
  · rw [sbmKernel_apply_of_gt hgt,
      show sbmStep κ h x = (fun z ↦ x + z) ∘ Prod.fst from
        funext fun ⟨z, u⟩ ↦ by simp only [sbmStep, hgt, ↓reduceIte, Function.comp_apply],
      ← Measure.map_map (by fun_prop : Measurable fun z ↦ x + z) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  · ext A hA
    rw [Measure.map_apply hs hA, sbmKernel_apply, ite_eq_right hgt, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, Measure.prod_apply_symm (hs hA)]
    set p : ℝ := sbmLambda κ h (max x 0)
    have hp0 : 0 ≤ p := (sbmLambda_pos_of_nonneg hκ hh (le_max_right x 0)).le
    have hp1 : p ≤ 1 := sbmLambda_le_one_of_nonneg hκ hh (le_max_right x 0)
    have hu_le : TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p) = ENNReal.ofReal p := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        show Set.Iic p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 p from
          Set.ext fun u ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩,
        Real.volume_Ioc]; simp
    have hu_gt : TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p)ᶜ = ENNReal.ofReal (1 - p) := by
      rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hu_le,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0]
    have hsplit : (fun u : ℝ ↦ unifStep h ((fun z ↦ (z, u)) ⁻¹' (sbmStep κ h x ⁻¹' A))) =
        fun u ↦ (Set.Iic p).indicator (fun _ ↦ ((unifStep h).map (fun z ↦ |x + z|)) A) u +
          (Set.Iic p)ᶜ.indicator (fun _ ↦ Measure.dirac 0 A) u := by
      ext u; by_cases hu : u ≤ p
      · rw [Set.indicator_of_mem (show u ∈ Set.Iic p from hu),
          Set.indicator_of_notMem (show u ∉ (Set.Iic p)ᶜ from fun hc ↦ hc hu), add_zero,
          Measure.map_apply (by fun_prop : Measurable fun z ↦ |x + z|) hA]
        congr 1; ext z; simp only [Set.mem_preimage, sbmStep, hgt, ↓reduceIte, p, hu]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Iic p from hu),
          Set.indicator_of_mem (show u ∈ (Set.Iic p)ᶜ from hu), zero_add, Measure.dirac_apply' _ hA,
          show (fun z ↦ (z, u)) ⁻¹' (sbmStep κ h x ⁻¹' A) = if (0 : ℝ) ∈ A then Set.univ else ∅
            from Set.ext fun z ↦ by
              simp only [Set.mem_preimage, sbmStep, hgt, ↓reduceIte, p, hu]
              by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]]
        by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]
    rw [hsplit, lintegral_add_left (measurable_const.indicator measurableSet_Iic),
      lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Iic.compl,
      lintegral_const, lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hu_le, hu_gt]; ring

/-- The path generated by the discrete scheme using i.i.d. pairs `(Z_k, U_k)` distributed as
`unifStep h ⊗ uniformMeasure 0 1` has law `sbmChainLaw κ h x₀`. -/
theorem hasLaw_sbmAlgorithm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ h x₀ : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) {Z U : ℕ → Ω → ℝ}
    (hZ : ∀ k, Measurable (Z k)) (hU : ∀ k, Measurable (U k))
    (hindep : iIndepFun (fun k ω ↦ (Z k ω, U k ω)) P)
    (hlaw : ∀ k, HasLaw (fun ω ↦ (Z k ω, U k ω))
      ((unifStep h).prod (TauCeti.Probability.uniformMeasure 0 1)) P) :
    HasLaw
      (fun ω ↦ TauCeti.Probability.randomizedChain (fun _ ↦ x₀) (sbmStep κ h)
        (fun k ↦ (Z k ω, U k ω)))
      (sbmChainLaw κ h x₀ hκ hh) P := by
  have _ := isMarkovKernel_sbmKernel hκ hh
  have _ := isProbabilityMeasure_unifStep hh
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [sbmChainLaw_def]
  refine TauCeti.Probability.hasLaw_randomizedChain measurable_const
    (measurable_uncurry_sbmStep κ h) (fun k ↦ (hZ k).prodMk (hU k)) hindep hlaw
    (Measure.dirac x₀) (sbmKernel κ h) ?_ (map_prod_sbmStep hκ hh)
  rw [Measure.map_const, measure_univ, one_smul]

/-- Started from `x₀ ≥ 0`, at step `k` the chain lies in `[0, x₀ + k * √(3h)]` almost surely. -/
theorem sbmChainLaw_ae_mem_Icc {κ h x₀ : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hx₀ : 0 ≤ x₀) :
    ∀ k : ℕ, ∀ᵐ ω ∂sbmChainLaw κ h x₀ hκ hh,
      ω k ∈ Set.Icc 0 (x₀ + (k : ℝ) * Real.sqrt (3 * h)) := by
  have _ := isMarkovKernel_sbmKernel hκ hh
  intro k; rw [ae_iff]
  change (sbmChainLaw κ h x₀ hκ hh)
    ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (Set.Icc 0 (x₀ + (k : ℝ) * Real.sqrt (3 * h)))ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply k) measurableSet_Icc.compl]
  induction k with
  | zero =>
    rw [sbmChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hx₀]
  | succ n ih =>
    rw [sbmChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply measurableSet_Icc.compl (sbmKernel κ h).aemeasurable,
      lintegral_eq_zero_iff ((sbmKernel κ h).measurable_coe measurableSet_Icc.compl)]
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) ih)
    by_contra hmem
    have hxin : x ∈ Set.Icc 0 (x₀ + (n : ℝ) * Real.sqrt (3 * h)) := not_not.mp hmem
    exact hx (ae_iff.mp ((sbmKernel_ae_mem_Icc hκ hh hxin.1).mono fun y hy ↦
      ⟨hy.1, by push_cast; linarith [hy.2, hxin.2]⟩))

/-- Started from `x₀ ≥ 0`, every coordinate of the Markov chain under `sbmChainLaw κ h x₀` is
almost surely nonnegative. -/
theorem sbmChainLaw_ae_nonneg {κ h x₀ : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hx₀ : 0 ≤ x₀) :
    ∀ᵐ ω ∂sbmChainLaw κ h x₀ hκ hh, ∀ k : ℕ, 0 ≤ ω k := by
  rw [ae_all_iff]; exact fun k ↦ (sbmChainLaw_ae_mem_Icc hκ hh hx₀ k).mono fun _ h ↦ h.1

/-! ### Section 3: Taylor helpers and sticky boundary expansion -/

private theorem iteratedDerivWithin_subset_eqOn {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f t) :
    ∀ k ≤ m, Set.EqOn (iteratedDerivWithin k f s) (iteratedDerivWithin k f t) s := by
  intro k hk; induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz; have hklt : k < m := Nat.lt_of_succ_le hk
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (ih hklt.le) (ih hklt.le hz)]
    exact derivWithin_subset hst (hs z hz)
      (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hklt) ht z (hst hz))

private theorem taylorWithinEval_subset_eq {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {n m : ℕ} (hnm : n ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f t) {x₀ x : ℝ} (hx₀ : x₀ ∈ s) :
    taylorWithinEval f n s x₀ x = taylorWithinEval f n t x₀ x := by
  simp only [taylor_within_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [iteratedDerivWithin_subset_eqOn hst hs ht hf k
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hnm) hx₀]

private theorem taylor_lagrange_on {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f s) {x₀ x : ℝ} (hx : x₀ ≠ x) (hsub : uIcc x₀ x ⊆ s) :
    ∃ x' ∈ uIoo x₀ x, f x - taylorWithinEval f n s x₀ x =
      iteratedDerivWithin (n + 1) f s x' * (x - x₀) ^ (n + 1) / (n + 1)! := by
  have hu := uniqueDiffOn_uIcc hx; have hf_u := hf.mono hsub
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange hx hf_u.of_succ
    ((hf_u.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n) hu).mono Ioo_subset_Icc_self)
  refine ⟨x', hx', ?_⟩
  rw [← taylorWithinEval_subset_eq hsub hu hs (Nat.le_succ n) hf left_mem_uIcc, heq,
    iteratedDerivWithin_subset_eqOn hsub hu hs hf (n + 1) le_rfl (uIoo_subset_uIcc_self hx')]

private theorem abs_sub_taylorWithinEval_on_le {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {n : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1) f s) {M x₀ x : ℝ} (hsub : uIcc x₀ x ⊆ s)
    (hM : ∀ y ∈ uIcc x₀ x, |iteratedDerivWithin (n + 1) f s y| ≤ M) :
    |f x - taylorWithinEval f n s x₀ x| ≤ M * |x - x₀| ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp
  obtain ⟨y, hy, hfy⟩ := taylor_lagrange_on hs hf hx hsub
  rw [hfy, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  gcongr; exact hM y (uIoo_subset_uIcc_self hy)

private theorem iteratedDerivWithin_add_eq {s : Set ℝ} (k m : ℕ) (f : ℝ → ℝ) :
    iteratedDerivWithin k (iteratedDerivWithin m f s) s = iteratedDerivWithin (k + m) f s := by
  ext z
  rw [iteratedDerivWithin_eq_iterate,
    show iteratedDerivWithin m f s = (fun g ↦ derivWithin g s)^[m] f from
      funext fun _ ↦ iteratedDerivWithin_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDerivWithin_eq_iterate]

private theorem contDiffOn_iteratedDerivWithin {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {m k : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (k + m : ℕ) f s) :
    ContDiffOn ℝ k (iteratedDerivWithin m f s) s :=
  (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr
    ⟨fun j hj ↦ by
      rw [iteratedDerivWithin_add_eq j m f]
      exact hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.add_le_add_right hj m) hs,
     fun j hj ↦ by
      rw [iteratedDerivWithin_add_eq j m f]
      exact hf.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.add_lt_add_right hj m) hs⟩

private theorem uIcc_subset_Ici_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    uIcc x y ⊆ Set.Ici (0 : ℝ) := fun _ hz ↦
  (Set.mem_uIcc.mp hz).elim (fun ⟨h1, _⟩ ↦ hx.trans h1) (fun ⟨h2, _⟩ ↦ hy.trans h2)

/-- Counterexample to the verbatim boundary condition `(1 / 2) * ∂_x u(t, 0) = κ * ∂_{xx} u(t, 0)`
from the source text: `u(t, x) = x^2 + 4 * κ * x` satisfies that equation at `κ = 1, t = 0,
x = 0, h = 1`, yet the Taylor sticky-boundary identity fails at `x = 0`. -/
theorem lemma_sticky_bc_at_x_verbatim_counterexample :
    ∃ u : ℝ → ℝ → ℝ, (∀ t, ContDiff ℝ 3 (u t)) ∧
      let κ : ℝ := 1
      let h : ℝ := 1
      let t : ℝ := 0
      let x : ℝ := 0
      0 < κ ∧ 0 < h ∧ x ∈ Set.Icc 0 (Real.sqrt (3 * h)) ∧
        (1 / 2 : ℝ) * deriv (u t) 0 = κ * iteratedDeriv 2 (u t) 0 ∧
        ¬ ∃ y_x ∈ Set.Icc 0 x, ∃ z_x ∈ Set.Icc 0 x,
          deriv (u t) x = (κ + x) * iteratedDeriv 2 (u t) x -
            κ * x * iteratedDeriv 3 (u t) y_x - (x ^ 2 / 2) * iteratedDeriv 3 (u t) z_x := by
  let u : ℝ → ℝ → ℝ := fun _ x ↦ x ^ 2 + 4 * (1 : ℝ) * x
  refine ⟨u, fun _ ↦ by fun_prop, ?_⟩
  have hd1 : ∀ z : ℝ, deriv (u 0) z = 2 * z + 4 := fun z ↦
    ((by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z).fun_add
      (by simpa using (hasDerivAt_id z).const_mul (4 * (1 : ℝ)) :
        HasDerivAt (fun w : ℝ ↦ 4 * (1 : ℝ) * w) 4 z)).deriv
  have hd2 : ∀ z : ℝ, iteratedDeriv 2 (u 0) z = 2 := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (u 0) = fun w : ℝ ↦ 2 * w + 4 from funext hd1]; simp
  refine ⟨zero_lt_one, zero_lt_one, ⟨le_rfl, Real.sqrt_nonneg _⟩,
    by rw [hd1 0, hd2 0]; norm_num, ?_⟩
  rintro ⟨y_x, -, z_x, -, heq⟩; rw [hd1 0, hd2 0] at heq; norm_num at heq

/-- Sticky boundary Taylor expansion on `[0, ∞)`: if `u(t, ·)` is `C^3` on `[0, ∞)` and satisfies
`∂_x u(t, 0) = κ * ∂_{xx} u(t, 0)`, then for every `x ≥ 0` there exist `y_x, z_x ∈ [0, x]` with
`∂_x u(t, x) = (κ + x) ∂_{xx} u(t, x) - κ x ∂_{xxx} u(t, y_x) - (x^2 / 2) ∂_{xxx} u(t, z_x)`. -/
theorem lemma_sticky_bc_at_x {κ t x : ℝ} (hx : 0 ≤ x) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (u t) (Set.Ici 0))
    (hbc : derivWithin (u t) (Set.Ici 0) 0 = κ * iteratedDerivWithin 2 (u t) (Set.Ici 0) 0) :
    ∃ y_x ∈ Set.Icc 0 x, ∃ z_x ∈ Set.Icc 0 x,
      derivWithin (u t) (Set.Ici 0) x = (κ + x) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x -
        κ * x * iteratedDerivWithin 3 (u t) (Set.Ici 0) y_x -
        (x ^ 2 / 2) * iteratedDerivWithin 3 (u t) (Set.Ici 0) z_x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · refine ⟨0, ⟨le_rfl, le_rfl⟩, 0, ⟨le_rfl, le_rfl⟩, ?_⟩; simp [hbc]
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  have hsub : uIcc x 0 ⊆ Set.Ici (0 : ℝ) := by rw [uIcc_of_ge hx]; exact Set.Icc_subset_Ici_self
  obtain ⟨z_x, hz_x, hz_eq⟩ := taylor_lagrange_on hs (n := 1)
    (contDiffOn_iteratedDerivWithin (k := 2) (m := 1) hs hu) hx_pos.ne' hsub
  obtain ⟨y_x, hy_x, hy_eq⟩ := taylor_lagrange_on hs (n := 0)
    (contDiffOn_iteratedDerivWithin (k := 1) (m := 2) hs hu) hx_pos.ne' hsub
  rw [uIoo_of_gt hx_pos] at hz_x hy_x
  refine ⟨y_x, Ioo_subset_Icc_self hy_x, z_x, Ioo_subset_Icc_self hz_x, ?_⟩
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_add_eq 1 1 (u t),
    iteratedDerivWithin_add_eq 2 1 (u t), iteratedDerivWithin_one] at hz_eq
  rw [taylor_within_zero_eval, iteratedDerivWithin_add_eq 1 2 (u t)] at hy_eq
  norm_num at hz_eq hy_eq
  rw [show derivWithin (u t) (Set.Ici 0) x = (κ + x) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x -
      κ * x * iteratedDerivWithin 3 (u t) (Set.Ici 0) y_x -
      (x ^ 2 / 2) * iteratedDerivWithin 3 (u t) (Set.Ici 0) z_x from by
    linear_combination -hz_eq + κ * hy_eq + hbc]

/-! ### Section 4: Exact moments and moment bounds -/

private theorem integral_abs_add_sub_id {x r : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    ∫ z in (-r)..r, (|x + z| - x) = x ^ 2 - 2 * x * r + r ^ 2 := by
  have hint : Continuous fun z ↦ |x + z| - x := by fun_prop
  have hleft : ∫ z in (-r)..(-x), (|x + z| - x) = ∫ z in (-r)..(-x), (-2 * x - z) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le (neg_le_neg hxr)] at hz; rw [abs_of_nonpos (by linarith [hz.2])]; ring
  have hright : ∫ z in (-x)..r, (|x + z| - x) = ∫ z in (-x)..r, z :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le ((neg_nonpos.mpr hx0).trans (hx0.trans hxr))] at hz
      rw [abs_of_nonneg (by linarith [hz.1])]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.intervalIntegrable (-r) (-x))
    (hint.intervalIntegrable (-x) r), hleft, hright,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id, integral_id]
  simp only [smul_eq_mul]; ring

private theorem integral_abs_add_sub_sq {x r : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    ∫ z in (-r)..r, (|x + z| - x) ^ 2 =
      -2 * x ^ 3 + 4 * x ^ 2 * r - 6 * x * r ^ 2 / 3 + 2 * r ^ 3 / 3 := by
  have hint : Continuous fun z ↦ (|x + z| - x) ^ 2 := by fun_prop
  have hleft : ∫ z in (-r)..(-x), (|x + z| - x) ^ 2 =
      ∫ z in (-r)..(-x), (z ^ 2 + 4 * x * z + 4 * x ^ 2) :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le (neg_le_neg hxr)] at hz; rw [abs_of_nonpos (by linarith [hz.2])]; ring
  have hright : ∫ z in (-x)..r, (|x + z| - x) ^ 2 = ∫ z in (-x)..r, z ^ 2 :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le ((neg_nonpos.mpr hx0).trans (hx0.trans hxr))] at hz
      rw [abs_of_nonneg (by linarith [hz.1])]; ring
  have hI1 : IntervalIntegrable (fun z : ℝ ↦ z ^ 2) volume (-r) (-x) :=
    (continuous_pow 2).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun z : ℝ ↦ 4 * x * z) volume (-r) (-x) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.intervalIntegrable (-r) (-x))
    (hint.intervalIntegrable (-x) r), hleft, hright,
    intervalIntegral.integral_add (hI1.add hI2) intervalIntegrable_const,
    intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_pow, integral_pow, integral_id]
  simp only [smul_eq_mul]; ring

/-- Exact first moment of the boundary-layer step `ΔX = y - x` for `x ∈ [0, √(3h)]`. -/
theorem sbmKernel_first_moment_inLayer {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h))) :
    ∫ y, (y - x) ∂sbmKernel κ h x =
      -x + sbmLambda κ h x * Real.sqrt (3 * h) / 2 +
        sbmLambda κ h x * x ^ 2 / (2 * Real.sqrt (3 * h)) := by
  have hr : Real.sqrt (3 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_sbmKernel_of_le hκ hh hx.1 hx.2 (f := fun y ↦ y - x) (by fun_prop)]
  simp only [smul_eq_mul, zero_sub]; rw [integral_abs_add_sub_id hx.1 hx.2]
  field_simp [hr]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]

/-- Exact second moment of the boundary-layer step `ΔX = y - x` for `x ∈ [0, √(3h)]`. -/
theorem sbmKernel_second_moment_inLayer {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h))) :
    ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x =
      -(sbmLambda κ h x * x ^ 3 / Real.sqrt (3 * h)) + (1 + sbmLambda κ h x) * x ^ 2 -
        Real.sqrt (3 * h) * sbmLambda κ h x * x + sbmLambda κ h x * h := by
  have hr : Real.sqrt (3 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr2 : Real.sqrt (3 * h) ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hr3 : Real.sqrt (3 * h) ^ 3 = 3 * h * Real.sqrt (3 * h) :=
    (show Real.sqrt (3 * h) ^ 3 = Real.sqrt (3 * h) ^ 2 * Real.sqrt (3 * h) by ring).trans
      (by rw [hr2])
  rw [integral_sbmKernel_of_le hκ hh hx.1 hx.2 (f := fun y ↦ (y - x) ^ 2) (by fun_prop)]
  simp only [smul_eq_mul, zero_sub, neg_sq]; rw [integral_abs_add_sub_sq hx.1 hx.2]
  field_simp [hr]; rw [hr3, hr2]; ring

/-- Boundary-layer generator consistency identity: for `x ∈ [0, √(3h)]`,
`(κ + x) * 𝔼_x[ΔX] + (1 / 2) * 𝔼_x[ΔX^2] - h / 2 = 0`. -/
theorem lem_moments {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h))) :
    (κ + x) * ∫ y, (y - x) ∂sbmKernel κ h x +
      (1 / 2 : ℝ) * ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x - h / 2 = 0 := by
  rw [sbmKernel_first_moment_inLayer hκ hh hx, sbmKernel_second_moment_inLayer hκ hh hx,
    sbmLambda_def]
  have hr : Real.sqrt (3 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : (κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h) ≠ 0 := by
    have := mul_nonneg (add_nonneg (div_nonneg hκ (Real.sqrt_nonneg (3 * h))) zero_le_one)
      (sq_nonneg x)
    linarith [mul_nonneg hκ (Real.sqrt_nonneg (3 * h))]
  field_simp [hr, hden]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]

private theorem sbmKernel_ext_moment_pow {κ h x : ℝ} (hh : 0 < h) (hx : Real.sqrt (3 * h) < x)
    (m : ℕ) : ∫ y, (y - x) ^ m ∂sbmKernel κ h x = ∫ z, z ^ m ∂unifStep h := by
  rw [integral_sbmKernel_of_gt hh hx (f := fun y ↦ (y - x) ^ m) (by fun_prop)]
  simp_rw [add_sub_cancel_left]; rw [integral_unifStep hh]

/-- Exterior first moment of `ΔX = y - x` for `x > √(3h)` is `0`. -/
theorem sbmKernel_first_moment_ext {κ h x : ℝ} (hh : 0 < h) (hx : Real.sqrt (3 * h) < x) :
    ∫ y, (y - x) ∂sbmKernel κ h x = 0 := by
  simpa using (sbmKernel_ext_moment_pow (κ := κ) hh hx 1).trans
    (by simpa using unifStep_moment_one hh)

/-- Exterior second moment of `ΔX = y - x` for `x > √(3h)` is `h`. -/
theorem sbmKernel_second_moment_ext {κ h x : ℝ} (hh : 0 < h) (hx : Real.sqrt (3 * h) < x) :
    ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x = h :=
  (sbmKernel_ext_moment_pow (κ := κ) hh hx 2).trans (unifStep_moment_two hh)

/-- Exterior third moment of `ΔX = y - x` for `x > √(3h)` is `0`. -/
theorem sbmKernel_third_moment_ext {κ h x : ℝ} (hh : 0 < h) (hx : Real.sqrt (3 * h) < x) :
    ∫ y, (y - x) ^ 3 ∂sbmKernel κ h x = 0 :=
  (sbmKernel_ext_moment_pow (κ := κ) hh hx 3).trans (unifStep_moment_three hh)

/-- Exterior fourth moment of `ΔX = y - x` for `x > √(3h)` is `(9 / 5) * h ^ 2`. -/
theorem sbmKernel_fourth_moment_ext {κ h x : ℝ} (hh : 0 < h) (hx : Real.sqrt (3 * h) < x) :
    ∫ y, (y - x) ^ 4 ∂sbmKernel κ h x = (9 / 5 : ℝ) * h ^ 2 :=
  (sbmKernel_ext_moment_pow (κ := κ) hh hx 4).trans (unifStep_moment_four hh)

private theorem sbmKernel_sq_le_three_mul {κ h x : ℝ} (_hκ : 0 ≤ κ) (hh : 0 < h) (hx : 0 ≤ x) :
    ∀ᵐ y ∂sbmKernel κ h x, (y - x) ^ 2 ≤ 3 * h := by
  have hm : MeasurableSet {y : ℝ | (y - x) ^ 2 ≤ 3 * h} :=
    measurableSet_le ((measurable_id.sub measurable_const).pow_const 2) measurable_const
  by_cases hgt : Real.sqrt (3 * h) < x
  · rw [sbmKernel_apply_of_gt hgt]
    refine ae_map_unifStep hh (by fun_prop) hm fun z hz ↦ ?_
    rw [add_sub_cancel_left, ← sq_abs z]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  · rw [sbmKernel_apply_of_le hx (not_lt.mp hgt), ae_iff,
      show {y : ℝ | ¬ (y - x) ^ 2 ≤ 3 * h} = {y : ℝ | (y - x) ^ 2 ≤ 3 * h}ᶜ from rfl,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hmap : ((unifStep h).map (fun z ↦ |x + z|)) {y : ℝ | (y - x) ^ 2 ≤ 3 * h}ᶜ = 0 :=
      ae_iff.mp <| ae_map_unifStep hh (by fun_prop) hm fun z hz ↦ by
        have hdiff : |(|x + z| - x)| ≤ |z| := by
          simpa [abs_of_nonneg hx] using abs_abs_sub_abs_le (x + z) x
        exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
          (hdiff.trans (abs_le.mpr hz)) 2).trans_eq (Real.sq_sqrt (by positivity)))
    have h0 : (0 : ℝ) ∉ {y : ℝ | (y - x) ^ 2 ≤ 3 * h}ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, zero_sub, neg_sq]
      exact (pow_le_pow_left₀ hx (not_lt.mp hgt) 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [hmap, Measure.dirac_apply' _ hm.compl, Set.indicator_of_notMem h0, mul_zero, mul_zero,
      add_zero]

/-- Uniform `O(h)` moment bounds: for `κ > 0`, there is a constant `C > 0` independent of `h` and
`x` such that `|𝔼_x[ΔX^2]| ≤ C * h` on `[0, ∞)` and `|𝔼_x[ΔX]| ≤ C * h` on `[0, √(3h)]`. -/
theorem lemma_1st_mom_order {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h →
      (∀ {x : ℝ}, 0 ≤ x → |∫ y, (y - x) ^ 2 ∂sbmKernel κ h x| ≤ C * h) ∧
      (∀ {x : ℝ}, x ∈ Set.Icc 0 (Real.sqrt (3 * h)) → |∫ y, (y - x) ∂sbmKernel κ h x| ≤ C * h) := by
  have hsq_le : ∀ {h x : ℝ}, 0 < h → 0 ≤ x → ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x ≤ 3 * h :=
    fun {h x} hh hx ↦ by
      have _ := isMarkovKernel_sbmKernel hκ.le hh
      have hint : Integrable (fun y ↦ (y - x) ^ 2) (sbmKernel κ h x) := by
        refine integrable_of_continuousOn_Icc hκ.le hh hx ?_; fun_prop
      exact (integral_mono_ae hint (integrable_const _)
        (sbmKernel_sq_le_three_mul hκ.le hh hx)).trans_eq (by simp)
  refine ⟨max 3 (1 / κ), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {h} hh ↦ ⟨?_, ?_⟩⟩
  · intro x hx; rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hsq_le hh hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
  · intro x hx
    have hnonneg : 0 ≤ ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x := integral_nonneg fun _ ↦ sq_nonneg _
    have hle3 := hsq_le hh hx.1
    have hmul : (κ + x) * ∫ y, (y - x) ∂sbmKernel κ h x =
        h / 2 - (1 / 2 : ℝ) * ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x := by
      linarith [lem_moments hκ.le hh hx]
    have hkx : 0 < κ + x := by linarith [hx.1]
    have habs_mul : (κ + x) * |∫ y, (y - x) ∂sbmKernel κ h x| ≤ h := by
      rw [← abs_of_pos hkx, ← abs_mul, hmul]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |∫ y, (y - x) ∂sbmKernel κ h x| ≤ h / (κ + x) := (le_div_iff₀' hkx).mpr habs_mul
      _ ≤ h / κ := by gcongr; linarith [hx.1]
      _ = (1 / κ) * h := by ring
      _ ≤ max 3 (1 / κ) * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le

/-- Third absolute moment bound on the boundary layer: for `κ > 0`, there is `C > 0` such that
for all `h > 0` and `x ∈ [0, √(3h)]`, `𝔼_x[|ΔX|^3] ≤ C * (h^2 + h * x)`. -/
theorem lemma_3rd_mom_bound {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {h x : ℝ}, 0 < h → x ∈ Set.Icc 0 (Real.sqrt (3 * h)) →
      ∫ y, |y - x| ^ 3 ∂sbmKernel κ h x ≤ C * (h ^ 2 + h * x) := by
  refine ⟨max (12 / κ) 9, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun {h x} hh hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.1
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  have _ := isProbabilityMeasure_unifStep hh
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt (3 * h) ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hr3 : Real.sqrt (3 * h) ^ 3 = 3 * h * Real.sqrt (3 * h) :=
    (show Real.sqrt (3 * h) ^ 3 = Real.sqrt (3 * h) ^ 2 * Real.sqrt (3 * h) by ring).trans
      (by rw [hr2])
  have hx2 : x ^ 2 ≤ 3 * h := (pow_le_pow_left₀ hx0 hx.2 2).trans_eq hr2
  have hsplit : ∀ y : ℝ, |y - x| ^ 3 = (max (y - x) 0) ^ 3 + (max (x - y) 0) ^ 3 := fun y ↦ by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_left (sub_nonneg.mpr hxy),
        max_eq_right (sub_nonpos.mpr hxy)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hyx), max_eq_right (sub_nonpos.mpr hyx),
        max_eq_left (sub_nonneg.mpr hyx)]; ring
  have hint_pos : Integrable (fun y ↦ (max (y - x) 0) ^ 3) (sbmKernel κ h x) := by
    refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hint_neg : Integrable (fun y ↦ (max (x - y) 0) ^ 3) (sbmKernel κ h x) := by
    refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hpos_int : ∫ y, (max (y - x) 0) ^ 3 ∂sbmKernel κ h x ≤ (12 / κ) * h ^ 2 + 6 * h * x := by
    rw [integral_sbmKernel_of_le hκ.le hh hx0 hx.2 (f := fun y ↦ (max (y - x) 0) ^ 3) (by fun_prop)]
    have h0 : max (0 - x) 0 = 0 := by rw [zero_sub]; exact max_eq_right (neg_nonpos.mpr hx0)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h0, zero_pow (by norm_num), mul_zero, add_zero,
      ← smul_eq_mul ((2 * Real.sqrt (3 * h))⁻¹), ← integral_unifStep hh]
    have hbound : ∫ z, (max (|x + z| - x) 0) ^ 3 ∂unifStep h ≤ 3 * h * Real.sqrt (3 * h) := by
      have hint_u := integrable_unifStep_of_continuousOn (h := h)
        (fun z ↦ (max (|x + z| - x) 0) ^ 3) (by fun_prop)
      refine (integral_mono_ae hint_u (integrable_const (Real.sqrt (3 * h) ^ 3)) ?_).trans_eq ?_
      · filter_upwards [ae_mem_Icc_unifStep hh] with z hz
        have : |x + z| ≤ x + |z| := (abs_add_le x z).trans_eq (by rw [abs_of_nonneg hx0])
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by linarith [abs_le.mpr hz]) hr.le) 3
      · rw [integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hr3]
    have hlam_le : sbmLambda κ h x ≤ (4 * h + 2 * κ * x) / (κ * Real.sqrt (3 * h)) := by
      rw [sbmLambda_def]
      have hden_ge : κ * Real.sqrt (3 * h) ≤
          (κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h) := by
        have := mul_nonneg (add_nonneg (div_nonneg hκ.le hr.le) zero_le_one) (sq_nonneg x); linarith
      exact (div_le_div_of_nonneg_right (by linarith [hx2]) (by linarith [mul_pos hκ hr])).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    exact (mul_le_mul_of_nonneg_left hbound (sbmLambda_pos_of_nonneg hκ.le hh hx0).le).trans
      ((mul_le_mul_of_nonneg_right hlam_le (by positivity)).trans_eq
        (by field_simp [hκ.ne', hr.ne']; ring))
  have hneg_int : ∫ y, (max (x - y) 0) ^ 3 ∂sbmKernel κ h x ≤ 3 * h * x :=
    (integral_mono_ae hint_neg (integrable_const (x ^ 3))
      ((sbmKernel_ae_nonneg hκ.le hh hx0).mono fun y hy ↦
        pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hx0) 3)).trans
      (by simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          nlinarith [hx2])
  rw [show ∫ y, |y - x| ^ 3 ∂sbmKernel κ h x =
      ∫ y, (max (y - x) 0) ^ 3 ∂sbmKernel κ h x + ∫ y, (max (x - y) 0) ^ 3 ∂sbmKernel κ h x from
      (integral_congr_ae (ae_of_all _ hsplit)).trans (integral_add hint_pos hint_neg)]
  nlinarith [le_max_left (12 / κ) 9, le_max_right (12 / κ) 9, sq_nonneg h, mul_nonneg hh.le hx0]

/-! ### Section 5: Backward PDE, local error, and cumulative boundary bound -/

/-- Classical solution predicate on `[0, T] × [0, ∞)` for the SBM backward Kolmogorov PDE
`∂_t u + (1/2) ∂_{xx} u = 0` with sticky boundary condition `∂_x u(t, 0) = κ ∂_{xx} u(t, 0)`,
carrying `C^4` spatial regularity and `C^2` time regularity. -/
def SbmBackwardSol (κ T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0)) ∧
  (∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    derivWithin (fun s ↦ u s x) (Set.Icc 0 T) t +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x = 0) ∧
  (∀ t ∈ Set.Icc 0 T,
    derivWithin (u t) (Set.Ici 0) 0 = κ * iteratedDerivWithin 2 (u t) (Set.Ici 0) 0)

/-- Definitional unfolding of `SbmBackwardSol`. -/
theorem sbmBackwardSol_def (κ T : ℝ) (u : ℝ → ℝ → ℝ) :
    SbmBackwardSol κ T u ↔
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0)) ∧
      (∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        derivWithin (fun s ↦ u s x) (Set.Icc 0 T) t +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x = 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin (u t) (Set.Ici 0) 0 = κ * iteratedDerivWithin 2 (u t) (Set.Ici 0) 0) :=
  Iff.rfl

/-- Uniform boundedness of spatial derivatives of `u` of orders `1, 2, 3, 4` on
`[0, T] × [0, ∞)`. -/
def SbmSpatialBounds (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    |iteratedDerivWithin j (u t) (Set.Ici 0) x| ≤ C

/-- Definitional unfolding of `SbmSpatialBounds`. -/
theorem sbmSpatialBounds_def (T : ℝ) (u : ℝ → ℝ → ℝ) :
    SbmSpatialBounds T u ↔
      ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        |iteratedDerivWithin j (u t) (Set.Ici 0) x| ≤ C :=
  Iff.rfl

/-- Uniform boundedness of the second time derivative `∂_{tt} u` on `[0, T] × [0, ∞)`. -/
def SbmTimeBound (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    |iteratedDerivWithin 2 (fun s ↦ u s x) (Set.Icc 0 T) t| ≤ C

/-- Definitional unfolding of `SbmTimeBound`. -/
theorem sbmTimeBound_def (T : ℝ) (u : ℝ → ℝ → ℝ) :
    SbmTimeBound T u ↔
      ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        |iteratedDerivWithin 2 (fun s ↦ u s x) (Set.Icc 0 T) t| ≤ C :=
  Iff.rfl

/-- Non-vacuity benchmark: the explicit eigenfunction `u(t, x) = exp(t / 2) * (cos x - κ sin x)`
jointly satisfies `SbmBackwardSol κ T u`, `SbmSpatialBounds T u`, and `SbmTimeBound T u` for any
`κ > 0` and `T > 0`. -/
theorem sbmBackward_benchmark_satisfiable {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) :
    ∃ u : ℝ → ℝ → ℝ, SbmBackwardSol κ T u ∧ SbmSpatialBounds T u ∧ SbmTimeBound T u := by
  let psi : ℝ → ℝ := fun x ↦ Real.cos x - κ * Real.sin x
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (t / 2) * psi x
  have hpsi_inf : ContDiff ℝ ⊤ psi := by fun_prop
  have hd1 : ∀ x, deriv psi x = -Real.sin x - κ * Real.cos x := fun x ↦
    ((Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul κ)).deriv
  have hd2 : ∀ x, iteratedDeriv 2 psi x = -psi x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv psi = fun w ↦ -Real.sin w - κ * Real.cos w from funext hd1]
    exact (by convert (Real.hasDerivAt_sin x).neg.sub ((Real.hasDerivAt_cos x).const_mul κ)
      using 1; simp only [psi]; ring : HasDerivAt _ (-psi x) x).deriv
  have hd3 : ∀ x, iteratedDeriv 3 psi x = -deriv psi x := fun x ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 psi = -psi from funext hd2, deriv.neg]
  have hd4 : ∀ x, iteratedDeriv 4 psi x = psi x := fun x ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 3 psi = -deriv psi from funext hd3, deriv.neg,
      show deriv (deriv psi) x = iteratedDeriv 2 psi x from
        by rw [iteratedDeriv_succ, iteratedDeriv_one], hd2]; ring
  have hsp_eq : ∀ (k : ℕ) (t : ℝ) {x : ℝ}, x ∈ Set.Ici 0 →
      iteratedDerivWithin k (u t) (Set.Ici 0) x = Real.exp (t / 2) * iteratedDeriv k psi x :=
    fun k t x hx ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((contDiff_const.mul hpsi_inf).of_le le_top).contDiffAt hx).trans
      (iteratedDeriv_const_mul (Real.exp (t / 2)) ((hpsi_inf.of_le le_top).contDiffAt))
  have htm_eq : ∀ (k : ℕ) (x : ℝ) {t : ℝ}, t ∈ Set.Icc 0 T →
      iteratedDerivWithin k (fun s ↦ u s x) (Set.Icc 0 T) t =
        (1 / 2 : ℝ) ^ k * Real.exp (t / 2) * psi x := fun k x t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) (by fun_prop) ht,
      show (fun s ↦ u s x) = fun s ↦ (fun r ↦ Real.exp ((1 / 2 : ℝ) * r)) s * psi x from
        funext fun s ↦ by simp only [u, show (1 / 2 : ℝ) * s = s / 2 by ring],
      iteratedDeriv_mul_const_field, iteratedDeriv_exp_const_mul]
    dsimp only; rw [show (1 / 2 : ℝ) * t = t / 2 by ring]
  have hpsi_bnd : ∀ x, |psi x| ≤ 1 + κ := fun x ↦
    (abs_sub (Real.cos x) (κ * Real.sin x)).trans <| by
      rw [abs_mul, abs_of_pos hκ]
      nlinarith [Real.abs_cos_le_one x, Real.abs_sin_le_one x, hκ.le]
  have hd1_bnd : ∀ x, |deriv psi x| ≤ 1 + κ := fun x ↦ by
    rw [hd1]; exact (abs_sub (-Real.sin x) (κ * Real.cos x)).trans <| by
      rw [abs_neg, abs_mul, abs_of_pos hκ]
      nlinarith [Real.abs_sin_le_one x, Real.abs_cos_le_one x, hκ.le]
  refine ⟨u, ⟨fun t _ ↦ (contDiff_const.mul (hpsi_inf.of_le le_top)).contDiffOn,
    fun x _ ↦ (by fun_prop : ContDiff ℝ 2 (fun s ↦ u s x)).contDiffOn,
    fun t ht x hx ↦ by rw [← iteratedDerivWithin_one, htm_eq 1 x ht, hsp_eq 2 t hx, hd2 x]; ring,
    fun t ht ↦ by rw [← iteratedDerivWithin_one, hsp_eq 1 t le_rfl, hsp_eq 2 t le_rfl,
      iteratedDeriv_one, hd1 0, hd2 0]; simp only [psi, Real.sin_zero, Real.cos_zero]; ring⟩,
    ?_, ?_⟩
  · intro j hj; refine ⟨Real.exp (T / 2) * (1 + κ), fun t ht x hx ↦ ?_⟩
    rw [hsp_eq j t hx, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp := Real.exp_le_exp.mpr (by linarith [ht.2] : t / 2 ≤ T / 2)
    rcases (by simpa using hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
    · rw [iteratedDeriv_one]; exact mul_le_mul hexp (hd1_bnd x) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hd2, abs_neg]; exact mul_le_mul hexp (hpsi_bnd x) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hd3, abs_neg]; exact mul_le_mul hexp (hd1_bnd x) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hd4]; exact mul_le_mul hexp (hpsi_bnd x) (abs_nonneg _) (Real.exp_pos _).le
  · refine ⟨(1 / 4 : ℝ) * Real.exp (T / 2) * (1 + κ), fun t ht x _ ↦ ?_⟩
    rw [htm_eq 2 x ht, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hexp := Real.exp_le_exp.mpr (by linarith [ht.2] : t / 2 ≤ T / 2)
    exact mul_le_mul ((by rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; gcongr :
      (1 / 2 : ℝ) ^ 2 * Real.exp (t / 2) ≤ (1 / 4 : ℝ) * Real.exp (T / 2)))
      (hpsi_bnd x) (abs_nonneg _) (by positivity)

private theorem sbm_Rt_bound {κ T Mtt t h y : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (hh : 0 < h)
    (htT : t + h ≤ T) (hy : 0 ≤ y) {u : ℝ → ℝ → ℝ} (hsol : SbmBackwardSol κ T u)
    (hMtt : ∀ s ∈ Set.Icc 0 T, ∀ z ∈ Set.Ici 0,
      |iteratedDerivWithin 2 (fun r ↦ u r z) (Set.Icc 0 T) s| ≤ Mtt) :
    |(u (t + h) y - u t y) + (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) y * h| ≤
      (1 / 2 : ℝ) * Mtt * h ^ 2 := by
  have hsub : uIcc t (t + h) ⊆ Set.Icc 0 T := by
    rw [uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc ht0 htT
  have hbound := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Icc hT) (n := 1) (hsol.2.1 y hy)
    hsub (fun s hs ↦ hMtt s (hsub hs) y hy)
  have hpoly : taylorWithinEval (fun s ↦ u s y) 1 (Set.Icc 0 T) t (t + h) =
      u t y + derivWithin (fun s ↦ u s y) (Set.Icc 0 T) t * h := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one]; norm_num; ring
  have hderiv : derivWithin (fun s ↦ u s y) (Set.Icc 0 T) t =
      -(1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) y := by
    linarith [hsol.2.2.1 t ⟨ht0, by linarith⟩ y hy]
  rw [hpoly, hderiv, add_sub_cancel_left, abs_of_pos hh,
    show ((1 + 1 : ℕ)! : ℝ) = 2 by norm_num] at hbound
  rw [show u (t + h) y - u t y + (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) y * h =
    u (t + h) y - (u t y + -(1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) y * h) by ring]
  exact hbound.trans_eq (by ring)

private theorem sbm_Rxx_bound {M4 x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Ici 0))
    (hM4 : ∀ z ∈ Set.Ici 0, |iteratedDerivWithin 4 f (Set.Ici 0) z| ≤ M4) :
    |iteratedDerivWithin 2 f (Set.Ici 0) y - iteratedDerivWithin 2 f (Set.Ici 0) x -
        iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x)| ≤
      (1 / 2 : ℝ) * M4 * (y - x) ^ 2 := by
  have hs := uniqueDiffOn_Ici (0 : ℝ); have hsub := uIcc_subset_Ici_of_nonneg hx0 hy0
  have hbound := abs_sub_taylorWithinEval_on_le hs (n := 1) (contDiffOn_iteratedDerivWithin hs hf)
    hsub (fun z hz ↦ by rw [iteratedDerivWithin_add_eq 2 2 f]; exact hM4 z (hsub hz))
  have hpoly : taylorWithinEval (iteratedDerivWithin 2 f (Set.Ici 0)) 1 (Set.Ici 0) x y =
      iteratedDerivWithin 2 f (Set.Ici 0) x + iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_add_eq 1 2 f]
    norm_num; ring
  rw [hpoly, sq_abs, show ((1 + 1 : ℕ)! : ℝ) = 2 by norm_num] at hbound
  rw [show iteratedDerivWithin 2 f (Set.Ici 0) y - iteratedDerivWithin 2 f (Set.Ici 0) x -
      iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) =
      iteratedDerivWithin 2 f (Set.Ici 0) y - (iteratedDerivWithin 2 f (Set.Ici 0) x +
      iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x)) by ring]
  exact hbound.trans_eq (by ring)

private theorem sbm_spatial_reduction {κ T M4 Mtt t h x : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) (ht0 : 0 ≤ t) (hh : 0 < h) (htT : t + h ≤ T) (hx0 : 0 ≤ x)
    {u : ℝ → ℝ → ℝ} (hsol : SbmBackwardSol κ T u)
    (hM4 : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Ici 0,
      |iteratedDerivWithin 4 (u s) (Set.Ici 0) y| ≤ M4)
    (hMtt : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Ici 0,
      |iteratedDerivWithin 2 (fun r ↦ u r y) (Set.Icc 0 T) s| ≤ Mtt) :
    |∫ y, (u (t + h) y - u t x) ∂sbmKernel κ h x| ≤
      |∫ y, (u t y - u t x) ∂sbmKernel κ h x -
        (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x * h| +
      (1 / 2 : ℝ) * h * |iteratedDerivWithin 3 (u t) (Set.Ici 0) x| *
        |∫ y, (y - x) ∂sbmKernel κ h x| +
      (1 / 4 : ℝ) * M4 * h * ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x +
      (1 / 2 : ℝ) * Mtt * h ^ 2 := by
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht0, by linarith⟩
  have hut := hsol.1 t ht_mem; have huth := hsol.1 (t + h) ⟨by linarith, htT⟩
  have hc_uxx : ContinuousOn (iteratedDerivWithin 2 (u t) (Set.Ici 0)) (Set.Ici 0) :=
    hut.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Ici 0)
  let Rt : ℝ → ℝ := fun y ↦ (u (t + h) y - u t y) +
    (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) y * h
  let Rxx : ℝ → ℝ := fun y ↦ iteratedDerivWithin 2 (u t) (Set.Ici 0) y -
    iteratedDerivWithin 2 (u t) (Set.Ici 0) x - iteratedDerivWithin 3 (u t) (Set.Ici 0) x * (y - x)
  have hc_Rt : ContinuousOn Rt (Set.Ici 0) := (huth.continuousOn.sub hut.continuousOn).add
    ((continuousOn_const.mul hc_uxx).mul continuousOn_const)
  have hc_Rxx : ContinuousOn Rxx (Set.Ici 0) := (hc_uxx.sub continuousOn_const).sub
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
  let gx : ℝ → ℝ := fun y ↦ u t y - u t x
  let gc : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x * h
  let g3 : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * h * (iteratedDerivWithin 3 (u t) (Set.Ici 0) x * (y - x))
  let gR : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * h * Rxx y
  have hi_gx : Integrable gx (sbmKernel κ h x) :=
    integrable_of_continuousOn_Icc hκ.le hh hx0 (hut.continuousOn.sub continuousOn_const)
  have hi_g3 : Integrable g3 (sbmKernel κ h x) := by
    refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hi_gR : Integrable gR (sbmKernel κ h x) :=
    integrable_of_continuousOn_Icc hκ.le hh hx0 (continuousOn_const.mul hc_Rxx)
  have hi_gc : Integrable gc (sbmKernel κ h x) := integrable_const _
  have hi_sub1 : Integrable (fun y ↦ gx y - gc y) (sbmKernel κ h x) := hi_gx.sub hi_gc
  have hi_sub2 : Integrable (fun y ↦ (gx y - gc y) - g3 y) (sbmKernel κ h x) := hi_sub1.sub hi_g3
  have hi_sub3 : Integrable (fun y ↦ ((gx y - gc y) - g3 y) - gR y) (sbmKernel κ h x) :=
    hi_sub2.sub hi_gR
  have hi_Rt := integrable_of_continuousOn_Icc hκ.le hh hx0 hc_Rt
  rw [show (fun y ↦ u (t + h) y - u t x) = fun y ↦ ((gx y - gc y) - g3 y) - gR y + Rt y from
      funext fun y ↦ by simp only [gx, gc, g3, gR, Rt, Rxx]; ring,
    integral_add hi_sub3 hi_Rt, integral_sub hi_sub2 hi_gR,
    integral_sub hi_sub1 hi_g3, integral_sub hi_gx hi_gc]
  simp only [gc, g3, gR, integral_const_mul, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hb_g3 : |(1 / 2 : ℝ) * h *
      (iteratedDerivWithin 3 (u t) (Set.Ici 0) x * ∫ y, (y - x) ∂sbmKernel κ h x)| =
      (1 / 2 : ℝ) * h * |iteratedDerivWithin 3 (u t) (Set.Ici 0) x| *
        |∫ y, (y - x) ∂sbmKernel κ h x| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * h), abs_mul]; ring
  have hb_Rxx : |(1 / 2 : ℝ) * h * ∫ y, Rxx y ∂sbmKernel κ h x| ≤
      (1 / 4 : ℝ) * M4 * h * ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x := by
    have hi_rxx := integrable_of_continuousOn_Icc hκ.le hh hx0 hc_Rxx
    have hi_b : Integrable (fun y ↦ (1 / 2 : ℝ) * M4 * (y - x) ^ 2) (sbmKernel κ h x) := by
      refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
    have hrxx := abs_integral_le_integral_abs.trans ((integral_mono_ae hi_rxx.abs hi_b
      ((sbmKernel_ae_nonneg hκ.le hh hx0).mono fun y hy ↦
        sbm_Rxx_bound hx0 hy hut (hM4 t ht_mem))).trans_eq (integral_const_mul _ _))
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hrxx (by positivity)).trans_eq (by ring)
  have hb_Rt : |∫ y, Rt y ∂sbmKernel κ h x| ≤ (1 / 2 : ℝ) * Mtt * h ^ 2 :=
    abs_integral_le_integral_abs.trans ((integral_mono_ae hi_Rt.abs (integrable_const _)
      ((sbmKernel_ae_nonneg hκ.le hh hx0).mono fun y hy ↦
        sbm_Rt_bound hT ht0 hh htT hy hsol hMtt)).trans_eq (by simp))
  let A := ∫ y, (u t y - u t x) ∂sbmKernel κ h x -
    (1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Ici 0) x * h
  let B := (1 / 2 : ℝ) * h *
    (iteratedDerivWithin 3 (u t) (Set.Ici 0) x * ∫ y, (y - x) ∂sbmKernel κ h x)
  have h1 := abs_add_le (A - B - (1 / 2 : ℝ) * h * ∫ y, Rxx y ∂sbmKernel κ h x)
    (∫ y, Rt y ∂sbmKernel κ h x)
  have h2 := abs_sub (A - B) ((1 / 2 : ℝ) * h * ∫ y, Rxx y ∂sbmKernel κ h x)
  have h3 := abs_sub A B
  dsimp only [A, B, gx] at *; linarith [h1, h2, h3, hb_g3, hb_Rxx, hb_Rt]

private theorem local_err_spatial_inLayer {κ M3 C1 C3 h x : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hx0 : 0 ≤ x) (hxb : x ≤ Real.sqrt (3 * h)) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Ici 0))
    (hbc : derivWithin f (Set.Ici 0) 0 = κ * iteratedDerivWithin 2 f (Set.Ici 0) 0)
    (hM3 : ∀ y ∈ Set.Ici 0, |iteratedDerivWithin 3 f (Set.Ici 0) y| ≤ M3)
    (hC1 : |∫ y, (y - x) ∂sbmKernel κ h x| ≤ C1 * h)
    (hC3 : ∫ y, |y - x| ^ 3 ∂sbmKernel κ h x ≤ C3 * (h ^ 2 + h * x)) :
    |∫ y, (f y - f x) ∂sbmKernel κ h x -
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * h| ≤
      (C1 * κ * M3 + (3 / 2 : ℝ) * C1 * M3 + (1 / 6 : ℝ) * C3 * M3) * (h ^ 2 + h * x) := by
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 0 le_rfl)
  have hC1_nn : 0 ≤ C1 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hC1) hh
  let Rx : ℝ → ℝ := fun y ↦ f y - f x - derivWithin f (Set.Ici 0) x * (y - x) -
    (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2
  have hc_Rx : ContinuousOn Rx (Set.Ici 0) := ((hf.continuousOn.sub continuousOn_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have hi1 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x)) (sbmKernel κ h x) := by
    refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hi2 : Integrable (fun y ↦ (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2)
      (sbmKernel κ h x) := by refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hi12 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) (sbmKernel κ h x) :=
    hi1.add hi2
  have hi3 := integrable_of_continuousOn_Icc hκ.le hh hx0 hc_Rx
  have hdec : (fun y ↦ f y - f x) = fun y ↦ (derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) + Rx y := by
    ext y; simp only [Rx]; ring
  rw [hdec, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  obtain ⟨y_x, hy_x, z_x, hz_x, hsticky⟩ :=
    lemma_sticky_bc_at_x (u := fun _ ↦ f) (t := 0) hx0 (hf.of_le (by norm_num)) hbc
  rw [show derivWithin f (Set.Ici 0) x * ∫ y, (y - x) ∂sbmKernel κ h x +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x +
      ∫ y, Rx y ∂sbmKernel κ h x - (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * h =
      -(∫ y, (y - x) ∂sbmKernel κ h x) * (κ * x * iteratedDerivWithin 3 f (Set.Ici 0) y_x +
        (x ^ 2 / 2) * iteratedDerivWithin 3 f (Set.Ici 0) z_x) +
        ∫ y, Rx y ∂sbmKernel κ h x from by
    rw [hsticky]; linear_combination iteratedDerivWithin 2 f (Set.Ici 0) x *
      lem_moments hκ.le hh ⟨hx0, hxb⟩]
  have hx2 : x ^ 2 ≤ 3 * h := (pow_le_pow_left₀ hx0 hxb 2).trans_eq (Real.sq_sqrt (by positivity))
  have hb1 : |-(∫ y, (y - x) ∂sbmKernel κ h x) *
      (κ * x * iteratedDerivWithin 3 f (Set.Ici 0) y_x +
        (x ^ 2 / 2) * iteratedDerivWithin 3 f (Set.Ici 0) z_x)| ≤
      (C1 * κ * M3 + (3 / 2 : ℝ) * C1 * M3) * (h ^ 2 + h * x) := by
    rw [abs_mul, abs_neg]
    have ha : |κ * x * iteratedDerivWithin 3 f (Set.Ici 0) y_x| ≤ κ * x * M3 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hκ.le hx0)]
      exact mul_le_mul_of_nonneg_left (hM3 _ hy_x.1) (mul_nonneg hκ.le hx0)
    have hb : |(x ^ 2 / 2) * iteratedDerivWithin 3 f (Set.Ici 0) z_x| ≤ (3 / 2 : ℝ) * h * M3 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (hM3 _ hz_x.1) (abs_nonneg _) (by positivity)
    have h1 := (abs_add_le _ _).trans (add_le_add ha hb)
    exact (mul_le_mul hC1 h1 (abs_nonneg _) (mul_nonneg hC1_nn hh.le)).trans
      (by nlinarith [mul_nonneg (mul_nonneg hC1_nn hκ.le) hM3_nn, mul_nonneg hC1_nn hM3_nn,
        sq_nonneg h, mul_nonneg hh.le hx0])
  have hb_Rx : |∫ y, Rx y ∂sbmKernel κ h x| ≤ (1 / 6 : ℝ) * C3 * M3 * (h ^ 2 + h * x) := by
    have hi_b : Integrable (fun y ↦ (1 / 6 : ℝ) * M3 * |y - x| ^ 3) (sbmKernel κ h x) := by
      refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
    refine (abs_integral_le_integral_abs.trans ((integral_mono_ae hi3.abs hi_b
      ((sbmKernel_ae_nonneg hκ.le hh hx0).mono fun y hy ↦ ?_)).trans_eq
        (integral_const_mul _ _))).trans
      ((mul_le_mul_of_nonneg_left hC3 (by positivity)).trans_eq (by ring))
    dsimp only
    have hbound := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Ici 0) (n := 2)
      (hf.of_le (by norm_num)) (uIcc_subset_Ici_of_nonneg hx0 hy)
      (fun z hz ↦ hM3 z (uIcc_subset_Ici_of_nonneg hx0 hy hz))
    have hpoly : taylorWithinEval f 2 (Set.Ici 0) x y =
        f x + derivWithin f (Set.Ici 0) x * (y - x) +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
        iteratedDerivWithin_one]; norm_num; ring
    rw [hpoly, show ((2 + 1 : ℕ)! : ℝ) = 6 by norm_num] at hbound
    rw [show Rx y = f y - (f x + derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) by simp only [Rx]; ring]
    exact hbound.trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

private theorem local_err_spatial_ext {κ M4 h x : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hx : Real.sqrt (3 * h) < x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Ici 0))
    (hM4 : ∀ y ∈ Set.Ici 0, |iteratedDerivWithin 4 f (Set.Ici 0) y| ≤ M4) :
    |∫ y, (f y - f x) ∂sbmKernel κ h x -
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * h| ≤
      (3 / 40 : ℝ) * M4 * h ^ 2 := by
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  have hx0 : 0 ≤ x := (Real.sqrt_nonneg _).trans hx.le
  let Rx4 : ℝ → ℝ := fun y ↦ f y - f x - derivWithin f (Set.Ici 0) x * (y - x) -
    (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 -
    (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3
  have hc_Rx4 : ContinuousOn Rx4 (Set.Ici 0) := (((hf.continuousOn.sub continuousOn_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn).sub
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).continuousOn
  have hi1 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x)) (sbmKernel κ h x) := by
    refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hi2 : Integrable (fun y ↦ (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2)
      (sbmKernel κ h x) := by refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hi3 : Integrable (fun y ↦ (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3)
      (sbmKernel κ h x) := by refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  have hi12 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) (sbmKernel κ h x) :=
    hi1.add hi2
  have hi123 : Integrable (fun y ↦ (derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) +
      (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3) (sbmKernel κ h x) :=
    hi12.add hi3
  have hi4 := integrable_of_continuousOn_Icc hκ.le hh hx0 hc_Rx4
  have hdec : (fun y ↦ f y - f x) = fun y ↦ ((derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) +
      (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3) + Rx4 y := by
    ext y; simp only [Rx4]; ring
  rw [hdec, integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    sbmKernel_first_moment_ext hh hx, sbmKernel_second_moment_ext hh hx,
    sbmKernel_third_moment_ext hh hx,
    show derivWithin f (Set.Ici 0) x * 0 + (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * h +
        (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * 0 + ∫ y, Rx4 y ∂sbmKernel κ h x -
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * h = ∫ y, Rx4 y ∂sbmKernel κ h x
        from by ring]
  have hi_b : Integrable (fun y ↦ (1 / 24 : ℝ) * M4 * (y - x) ^ 4) (sbmKernel κ h x) := by
    refine integrable_of_continuousOn_Icc hκ.le hh hx0 ?_; fun_prop
  refine (abs_integral_le_integral_abs.trans ((integral_mono_ae hi4.abs hi_b
    ((sbmKernel_ae_nonneg hκ.le hh hx0).mono fun y hy ↦ ?_)).trans_eq
      ((integral_const_mul _ _).trans (by rw [sbmKernel_fourth_moment_ext hh hx])))).trans_eq
    (by ring)
  dsimp only
  have hbound := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Ici 0) (n := 3) hf
    (uIcc_subset_Ici_of_nonneg hx0 hy) (fun z hz ↦ hM4 z (uIcc_subset_Ici_of_nonneg hx0 hy hz))
  have hpoly : taylorWithinEval f 3 (Set.Ici 0) x y =
      f x + derivWithin f (Set.Ici 0) x * (y - x) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 +
        (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, iteratedDerivWithin_one]; norm_num; ring
  have hpow4 : |y - x| ^ 4 = (y - x) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hpoly, hpow4, show ((3 + 1 : ℕ)! : ℝ) = 24 by norm_num] at hbound
  rw [show Rx4 y = f y - (f x + derivWithin f (Set.Ici 0) x * (y - x) +
    (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 +
    (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3) by simp only [Rx4]; ring]
  exact hbound.trans_eq (by ring)

/-- Local one-step error estimate for the modified Euler-Maruyama scheme applied to a backward
solution `u` satisfying the spatial and second time derivative bounds: `O(h^2 + h x)` on the
boundary layer `[0, √(3h)]` and `O(h^2)` in the exterior `(√(3h), ∞)`. -/
theorem thm_local_err_cont_scheme {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hsol : SbmBackwardSol κ T u) (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ M > 0, ∀ {t h x : ℝ}, 0 ≤ t → 0 < h → t + h ≤ T → 0 ≤ x →
      |∫ y, (u (t + h) y - u t x) ∂sbmKernel κ h x| ≤
        if x ≤ Real.sqrt (3 * h) then M * (h ^ 2 + h * x) else M * h ^ 2 := by
  obtain ⟨M3, hM3⟩ := hsp 3 (by simp)
  obtain ⟨M4, hM4⟩ := hsp 4 (by simp)
  obtain ⟨Mtt, hMtt⟩ := htm
  obtain ⟨C1, _, hC1⟩ := lemma_1st_mom_order hκ
  obtain ⟨C3, _, hC3⟩ := lemma_3rd_mom_bound hκ
  let M_in : ℝ := C1 * κ * M3 + (3 / 2 : ℝ) * C1 * M3 + (1 / 2 : ℝ) * Mtt +
    (1 / 6 : ℝ) * C3 * M3 + (1 / 2 : ℝ) * C1 * M3 + (1 / 4 : ℝ) * C1 * M4
  let M : ℝ := max (max M_in (M4 + Mtt)) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {t h x} ht0 hh htT hx0 ↦ ?_⟩
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht0, by linarith⟩
  have hred := sbm_spatial_reduction hκ hT ht0 hh htT hx0 hsol hM4 hMtt
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 t ht_mem 0 le_rfl)
  have hMtt_nn : 0 ≤ Mtt := (abs_nonneg _).trans (hMtt t ht_mem 0 le_rfl)
  split_ifs with hxb
  · have hsp_in := local_err_spatial_inLayer hκ hh hx0 hxb (hsol.1 t ht_mem)
      (hsol.2.2.2 t ht_mem) (hM3 t ht_mem) ((hC1 hh).2 ⟨hx0, hxb⟩) (hC3 hh ⟨hx0, hxb⟩)
    have hm1 := (hC1 hh).2 ⟨hx0, hxb⟩
    have hm2 : ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x ≤ C1 * h :=
      (abs_of_nonneg (integral_nonneg fun y ↦ sq_nonneg (y - x))).symm ▸ (hC1 hh).1 hx0
    have hd3 := hM3 t ht_mem x hx0
    have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans hd3
    have hhx : h ^ 2 ≤ h ^ 2 + h * x := le_add_of_nonneg_right (mul_nonneg hh.le hx0)
    have h2 : (1 / 2 : ℝ) * h * |iteratedDerivWithin 3 (u t) (Set.Ici 0) x| *
        |∫ y, (y - x) ∂sbmKernel κ h x| ≤ (1 / 2 : ℝ) * C1 * M3 * (h ^ 2 + h * x) :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left hd3 (by positivity)) hm1 (abs_nonneg _)
        (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hhx (by positivity))
    have h3 : (1 / 4 : ℝ) * M4 * h * ∫ y, (y - x) ^ 2 ∂sbmKernel κ h x ≤
        (1 / 4 : ℝ) * C1 * M4 * (h ^ 2 + h * x) :=
      ((mul_le_mul_of_nonneg_left hm2 (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hhx (by positivity))
    have h4 := mul_le_mul_of_nonneg_left hhx (by positivity : 0 ≤ (1 / 2 : ℝ) * Mtt)
    exact (by dsimp only [M_in]; linarith :
        |∫ y, (u (t + h) y - u t x) ∂sbmKernel κ h x| ≤ M_in * (h ^ 2 + h * x)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · have hgt : Real.sqrt (3 * h) < x := lt_of_not_ge hxb
    have hsp_ext := local_err_spatial_ext hκ hh hgt (hsol.1 t ht_mem) (hM4 t ht_mem)
    rw [sbmKernel_first_moment_ext hh hgt, sbmKernel_second_moment_ext hh hgt, abs_zero,
      mul_zero, add_zero] at hred
    exact (by nlinarith [sq_nonneg h, hM4_nn, hMtt_nn] :
        |∫ y, (u (t + h) y - u t x) ∂sbmKernel κ h x| ≤ (M4 + Mtt) * h ^ 2).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (sq_nonneg h))

/-- One-step conditional expectation of `u(t_{k+1}, X_{k+1}) - u(t_k, X_k)` given the history
up to step `k` equals the `sbmKernel` integral from `X_k` almost surely. -/
theorem sbmChainLaw_condExp_oneStep {κ T x₀ : ℝ} (hκ : 0 ≤ κ) (_hT : 0 < T) (hx₀ : 0 ≤ x₀)
    {u : ℝ → ℝ → ℝ} (hsol : SbmBackwardSol κ T u) {N k : ℕ} {h : ℝ} (hh : 0 < h)
    (hNh : (N : ℝ) * h = T) (hk : k < N) :
    (sbmChainLaw κ h x₀ hκ hh)[fun ω : ℕ → ℝ ↦
        u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k) | Filtration.piLE k]
      =ᵐ[sbmChainLaw κ h x₀ hκ hh]
      fun ω ↦ ∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k)) ∂sbmKernel κ h (ω k) := by
  have _ := isMarkovKernel_sbmKernel hκ hh
  let P := sbmChainLaw κ h x₀ hκ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  have hth : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq hNh
  have hth_mem : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc 0 T := ⟨by positivity, hth⟩
  have ht_mem : (k : ℝ) * h ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, le_trans (by push_cast; linarith [hh.le]) hth⟩
  let B0 : ℝ := x₀ + (k : ℝ) * Real.sqrt (3 * h)
  let B1 : ℝ := x₀ + ((k + 1 : ℕ) : ℝ) * Real.sqrt (3 * h)
  let g1 : ℝ → ℝ := (Set.Icc 0 B1).indicator (u ((k + 1 : ℕ) * h))
  let g0 : ℝ → ℝ := (Set.Icc 0 B0).indicator (u (k * h))
  have hmeas_ind : ∀ {t B : ℝ}, t ∈ Set.Icc 0 T → Measurable ((Set.Icc 0 B).indicator (u t)) :=
    fun {t B} ht ↦ by
      have hcont := (hsol.1 t ht).continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun _ ↦ le_max_right _ _
      rw [show (Set.Icc 0 B).indicator (u t) = (Set.Icc 0 B).indicator fun z ↦ u t (max z 0) from
        funext fun z ↦ by
          by_cases hz : z ∈ Set.Icc 0 B
          · simp only [Set.indicator_of_mem hz, max_eq_left hz.1]
          · simp [hz]]
      exact hcont.measurable.indicator measurableSet_Icc
  have hbnd_ind : ∀ {t B : ℝ}, t ∈ Set.Icc 0 T →
      ∃ C : ℝ, ∀ z, ‖(Set.Icc 0 B).indicator (u t) z‖ ≤ C := fun {t B} ht ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hsol.1 t ht).continuousOn.mono fun z (hz : z ∈ Set.Icc 0 B) ↦ hz.1)
    exact ⟨max C 0, fun z ↦ by
      by_cases hz : z ∈ Set.Icc 0 B
      · simp only [Set.indicator_of_mem hz]; exact (hC z hz).trans (le_max_left _ _)
      · simp [hz]⟩
  have h_int_ind : ∀ (g : ℝ → ℝ) (j : ℕ), Measurable g → (∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) →
      Integrable (fun ω : ℕ → ℝ ↦ g (ω j)) P := fun g j hm hb ↦
    ⟨(hm.comp (measurable_pi_apply j)).aestronglyMeasurable,
      .of_bounded (ae_of_all P fun ω ↦ hb.choose_spec (ω j))⟩
  have hae_eq : (fun ω : ℕ → ℝ ↦ u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) =ᵐ[P]
      fun ω ↦ g1 (ω (k + 1)) - g0 (ω k) := by
    filter_upwards [sbmChainLaw_ae_mem_Icc hκ hh hx₀ (k + 1),
      sbmChainLaw_ae_mem_Icc hκ hh hx₀ k] with ω h1 h0
    simp only [g1, g0, Set.indicator_of_mem (show ω (k + 1) ∈ Set.Icc 0 B1 from h1),
      Set.indicator_of_mem (show ω k ∈ Set.Icc 0 B0 from h0)]
  have hmc := TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac x₀) (sbmKernel κ h)
  have hg1_int := h_int_ind g1 (k + 1) (hmeas_ind hth_mem) (hbnd_ind hth_mem)
  have hg0_int := h_int_ind g0 k (hmeas_ind ht_mem) (hbnd_ind ht_mem)
  have hce0 : P[fun ω : ℕ → ℝ ↦ g0 (ω k) | Filtration.piLE k] =ᵐ[P] fun ω ↦ g0 (ω k) :=
    (condExp_of_stronglyMeasurable (Filtration.le _ k)
      ((hmeas_ind ht_mem).comp (Filtration.adapted_piLE k)).stronglyMeasurable hg0_int).eventuallyEq
  change P[fun ω : ℕ → ℝ ↦
      u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k) | Filtration.piLE k] =ᵐ[P] _
  refine ((condExp_congr_ae hae_eq).trans (condExp_sub hg1_int hg0_int _)).trans
    (((hmc.condExp_eq k g1 (hmeas_ind hth_mem) (hbnd_ind hth_mem)).sub hce0).trans ?_)
  filter_upwards [sbmChainLaw_ae_mem_Icc hκ hh hx₀ k] with ω h0
  have hint_g1 : ∫ y, g1 y ∂sbmKernel κ h (ω k) =
      ∫ y, u ((k + 1 : ℕ) * h) y ∂sbmKernel κ h (ω k) :=
    integral_congr_ae ((sbmKernel_ae_mem_Icc hκ hh h0.1).mono fun y hy ↦ by
      simp [g1, show y ∈ Set.Icc 0 B1 from
        ⟨hy.1, by simp only [B1]; push_cast; linarith [hy.2, h0.2]⟩])
  have hint_u1 := integrable_of_continuousOn_Icc hκ hh h0.1 (hsol.1 _ hth_mem).continuousOn
  rw [Pi.sub_apply, hint_g1]; dsimp only [g0]
  rw [Set.indicator_of_mem (show ω k ∈ Set.Icc 0 B0 from h0)]
  conv_lhs => rw [show u (k * h) (ω k) = ∫ _, u (k * h) (ω k) ∂sbmKernel κ h (ω k) by simp]
  rw [← integral_sub hint_u1 (integrable_const _)]

/-- Cumulative boundary-layer local error bound: summing the expected absolute one-step local
errors in `[0, √(3h)]` over `N` steps (`N * h = T`) gives `M₁ * (h + h * ∑ E[X_k 1_{[0,√(3h)]}])`
with `M₁ > 0` independent of `x₀`, `N`, and `h`. -/
theorem corollary_local_err {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hsol : SbmBackwardSol κ T u) (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ M₁ > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ → ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), (N : ℝ) * h = T →
      ∑ k ∈ Finset.range N,
        ∫ ω, |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k)) ∂sbmKernel κ h (ω k)| *
          (Set.Icc 0 (Real.sqrt (3 * h))).indicator 1 (ω k) ∂sbmChainLaw κ h x₀ hκ.le hh ≤
        M₁ * (h + h * ∑ k ∈ Finset.range N,
          ∫ ω, ω k * (Set.Icc 0 (Real.sqrt (3 * h))).indicator 1 (ω k)
            ∂sbmChainLaw κ h x₀ hκ.le hh) := by
  obtain ⟨M, hM_pos, hM⟩ := thm_local_err_cont_scheme hκ hT hsol hsp htm
  let M₁ : ℝ := M * max T 1
  refine ⟨M₁, mul_pos hM_pos (lt_of_lt_of_le zero_lt_one (le_max_right T 1)),
    fun {x₀} hx₀ {N h} hh hNh ↦ ?_⟩
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  let P := sbmChainLaw κ h x₀ hκ.le hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  let I : Set ℝ := Set.Icc 0 (Real.sqrt (3 * h))
  have hstep : ∀ k ∈ Finset.range N,
      ∫ ω, |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k)) ∂sbmKernel κ h (ω k)| *
          I.indicator 1 (ω k) ∂P ≤
        M * h ^ 2 + M * h * ∫ ω, ω k * I.indicator 1 (ω k) ∂P := by
    intro k hk
    have ht0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
    have hth : (k : ℝ) * h + h ≤ T :=
      (by push_cast; ring : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h).symm ▸
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) hh.le).trans_eq hNh)
    have hth_mem : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc 0 T := ⟨by positivity, by push_cast; linarith⟩
    have ht_mem : (k : ℝ) * h ∈ Set.Icc 0 T := ⟨ht0, by linarith⟩
    have h1 : StronglyMeasurable (fun ω : ℕ → ℝ ↦
        |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k)) ∂sbmKernel κ h (ω k)| *
          I.indicator 1 (ω k)) := by
      have hcont_f : Continuous fun p : ℝ × ℝ ↦
          u ((k + 1 : ℕ) * h) (max p.2 0) - u (k * h) (max p.1 0) :=
        ((hsol.1 _ hth_mem).continuousOn.comp_continuous (continuous_snd.max continuous_const)
          (fun _ ↦ le_max_right _ _)).sub ((hsol.1 _ ht_mem).continuousOn.comp_continuous
            (continuous_fst.max continuous_const) (fun _ ↦ le_max_right _ _))
      have h_eq : (fun x : ℝ ↦
          |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) x) ∂sbmKernel κ h x| * I.indicator 1 x) =
          fun x : ℝ ↦
            |∫ y, (u ((k + 1 : ℕ) * h) (max y 0) - u (k * h) (max x 0)) ∂sbmKernel κ h x| *
              I.indicator 1 x := by
        ext x; by_cases hx : x ∈ I
        · congr 2; exact integral_congr_ae ((sbmKernel_ae_nonneg hκ.le hh hx.1).mono fun y hy ↦ by
            simp [max_eq_left hy, max_eq_left hx.1])
        · simp [Set.indicator_of_notMem hx]
      have hx_sm : StronglyMeasurable fun x : ℝ ↦
          |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) x) ∂sbmKernel κ h x| * I.indicator 1 x := by
        rw [h_eq]; exact (continuous_abs.comp_stronglyMeasurable
          hcont_f.stronglyMeasurable.integral_kernel_prod_right').mul
          (stronglyMeasurable_const.indicator measurableSet_Icc)
      exact hx_sm.comp_measurable (measurable_pi_apply k)
    have hpt_in : ∀ {x : ℝ}, x ∈ I →
        |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) x) ∂sbmKernel κ h x| ≤
          M * h ^ 2 + M * h * x := fun {x} hx ↦ by
      have hle := hM ht0 hh hth hx.1
      rw [ite_eq_left hx.2, show (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h by push_cast; ring] at hle
      exact hle.trans_eq (by ring)
    have h_int_lhs := Integrable.mono' (integrable_const (M * h ^ 2 + M * h * Real.sqrt (3 * h)))
      h1.aestronglyMeasurable (ae_of_all P fun ω ↦ by
        by_cases hx : ω k ∈ I
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)), Set.indicator_of_mem hx,
            Pi.one_apply, mul_one]
          exact (hpt_in hx).trans (by gcongr; exact hx.2)
        · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]; positivity)
    have h_int_rhs : Integrable (fun ω : ℕ → ℝ ↦ ω k * I.indicator 1 (ω k)) P :=
      Integrable.mono' (integrable_const (Real.sqrt (3 * h)))
        ((measurable_pi_apply k).mul ((measurable_const.indicator measurableSet_Icc).comp
          (measurable_pi_apply k))).aestronglyMeasurable (ae_of_all P fun ω ↦ by
          by_cases hx : ω k ∈ I
          · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, Real.norm_eq_abs,
              abs_of_nonneg hx.1]; exact hx.2
          · simp [Set.indicator_of_notMem hx, Real.sqrt_nonneg])
    have h_rhs_sum : Integrable (fun ω : ℕ → ℝ ↦ M * h ^ 2 + M * h * (ω k * I.indicator 1 (ω k)))
        P := (integrable_const _).add (h_int_rhs.const_mul _)
    refine (integral_mono h_int_lhs h_rhs_sum fun ω ↦ by
      by_cases hx : ω k ∈ I
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hpt_in hx
      · rw [Set.indicator_of_notMem hx, mul_zero, mul_zero, mul_zero, add_zero]
        positivity).trans_eq (by
      rw [integral_add (integrable_const _) (h_int_rhs.const_mul _), integral_const,
        integral_const_mul]; simp)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by
      by_cases hx : ω k ∈ I
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hx.1
      · simp [Set.indicator_of_notMem hx]
  calc _ ≤ ∑ k ∈ Finset.range N, (M * h ^ 2 + M * h * ∫ ω, ω k * I.indicator 1 (ω k) ∂P) :=
        Finset.sum_le_sum hstep
    _ = (M * T) * h + M * h * ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← hNh]; ring
    _ ≤ M₁ * (h + h * ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P) := by
        have hM_le : M ≤ M₁ :=
          (mul_one M).symm.trans_le (mul_le_mul_of_nonneg_left (le_max_right T 1) hM_pos.le)
        have hMT : M * T ≤ M₁ := mul_le_mul_of_nonneg_left (le_max_left T 1) hM_pos.le
        nlinarith [mul_nonneg hh.le hsum_nn]

end Papers.arxiv_2606_27259

end
