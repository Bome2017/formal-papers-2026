module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Henry Alston, Thibault
   Bertrand, "Finite-Time Optimal Control by Noisy Traps", arXiv:2605.06424 (v1),
   https://arxiv.org/abs/2605.06424v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_06424.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Steady Dragging of a Noisy Harmonic Trap

This module formalizes the thermal-noise moment ODE derivation and the constant-speed steady
dragging analysis of `arXiv:2605.06424v1` ("Finite-Time Optimal Control by Noisy Traps" by
Luca Cocconi, Henry Alston, and Thibault Bertrand):

1. Derivation of the coupled first- and second-moment ODEs (`SolvesTransportMomentODEs`) from
   the overdamped Langevin mild trajectory `langevinMildProcess`, together with a concrete
   Gaussian product-measure realization (`exists_gaussian_langevinMildProcess_moments`).
2. Comoving displacement moments under constant-speed dragging `λ(t) = v t`, the 1D comoving
   stationary Fokker-Planck operator `comovingSteadyFPOp` and its formal `L²(ℝ)` duality with
   `ProbabilityTheory.diffusionGenerator`, derivation of the stationary first- and
   second-moment equations (`SteadyFirstMomentEq` and `SteadySecondMomentEq`) by integration
   by parts over `ℝ` (with a static-trap Gaussian stationary density witness), the steady
   dragging work rate `steadyDragWorkRate`, and the static-trap benchmark `v²`.
3. Exact solution and uniqueness for the symmetric two-state intermittent trap `{0, κ}`,
   dissipated work per unit distance `intermittentWorkPerUnitDist`, strict global minimization
   at the characteristic speed `optimalDraggingSpeed`, and anomalous positive dissipation in
   the fast-switching limit `r → +∞`.

## Main declarations

* `Papers.arxiv_2605_06424.solvesTransportMomentODEs_langevinMildProcess`
* `Papers.arxiv_2605_06424.exists_gaussian_langevinMildProcess_moments`
* `Papers.arxiv_2605_06424.comovingMean`
* `Papers.arxiv_2605_06424.comovingSecondMoment`
* `Papers.arxiv_2605_06424.comovingSteadyFPOp`
* `Papers.arxiv_2605_06424.SteadyFirstMomentEq`
* `Papers.arxiv_2605_06424.SteadySecondMomentEq`
* `Papers.arxiv_2605_06424.steadyMomentEqs_of_comovingSteadyFPOp`
* `Papers.arxiv_2605_06424.exists_staticTrap_gaussianComovingDensity`
* `Papers.arxiv_2605_06424.steadyDragWorkRate`
* `Papers.arxiv_2605_06424.comovingWorkRate_eq_steadyDragWorkRate`
* `Papers.arxiv_2605_06424.steadyDragWorkRate_const_stiffness`
* `Papers.arxiv_2605_06424.intermittentSteadyMu1`
* `Papers.arxiv_2605_06424.intermittentSteadyMu2`
* `Papers.arxiv_2605_06424.steadyDragWorkRate_intermittent_symm`
* `Papers.arxiv_2605_06424.intermittentWorkPerUnitDist`
* `Papers.arxiv_2605_06424.optimalDraggingSpeed`
* `Papers.arxiv_2605_06424.intermittentWorkPerUnitDist_min_iff`
* `Papers.arxiv_2605_06424.tendsto_steadyDragWorkRate_intermittent_atTop`

## Source correspondence

* `main_rework.tex` (`arXiv:2605.06424v1`), Section 2 and Section 2.1
  (`\label{eq:steady_drag_work}`, optimal speed at lines 179–182, and fast-switching
  anomalous dissipation limit at line 183).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_06424

open MeasureTheory ProbabilityTheory Filter Topology Matrix BigOperators
open scoped NNReal

/-! ### Thermal-noise moment ODEs from mild Langevin trajectories -/

private lemma hasDerivAt_stiffnessIntegral {k : ℝ → ℝ} (hk : Continuous k) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, k s) (k t) t :=
  intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
    (hk.stronglyMeasurableAtFilter volume (𝓝 t)) hk.continuousAt

private lemma integrable_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a ↦ ∑ b ∈ s, f b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have h12 : Integrable (fun a ↦ f b a + ∑ c ∈ s, f c a) μ := h1.add h2
    simpa [Finset.sum_insert hbs] using h12

private lemma integral_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    (∫ a, ∑ b ∈ s, f b a ∂μ) = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 : Integrable (fun a ↦ ∑ c ∈ s, f c a) μ :=
      integrable_sum_real s fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have heq : (fun a ↦ ∑ c ∈ insert b s, f c a) = fun a ↦ f b a + ∑ c ∈ s, f c a := by
      ext a; exact Finset.sum_insert hbs
    rw [heq, integral_add h1 h2, Finset.sum_insert hbs,
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

section LangevinMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For fixed continuous stiffness `k` and trap protocol `lam`, the thermal-noise positional
moments `probeMean` and `probeSecondMoment` of `langevinMildProcess` solve the coupled moment
ODEs `SolvesTransportMomentODEs` on any open time domain `U` on which the integrated noise `ξ`
is centered, uncorrelated with `x₀`, and has the Ornstein-Uhlenbeck thermal variance. -/
theorem solvesTransportMomentODEs_langevinMildProcess {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k lam : ℝ → ℝ} (hk : Continuous k) (hlam : Continuous lam)
    (D : ℝ) {U : Set ℝ} (hU : IsOpen U) {x₀ : Ω → ℝ} {ξ : ℝ → Ω → ℝ}
    (hx₀ : MemLp x₀ 2 μ) (hξ : ∀ t ∈ U, MemLp (ξ t) 2 μ)
    (hξ_mean : ∀ t ∈ U, ∫ ω, ξ t ω ∂μ = 0)
    (hξ_cov : ∀ t ∈ U, ∫ ω, x₀ ω * ξ t ω ∂μ = 0)
    (hξ_var : ∀ t ∈ U, ∫ ω, (ξ t ω) ^ 2 ∂μ =
      Real.exp (-2 * ∫ s in (0 : ℝ)..t, k s) *
        ∫ s in (0 : ℝ)..t, 2 * D * Real.exp (2 * ∫ r in (0 : ℝ)..s, k r)) :
    SolvesTransportMomentODEs k lam D (probeMean μ (langevinMildProcess k lam x₀ ξ))
      (probeSecondMoment μ (langevinMildProcess k lam x₀ ξ)) U := by
  let A : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, k s
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_stiffnessIntegral hk τ).continuousAt
  let I₁ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, k s * lam s * Real.exp (A s)
  let I₂ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, 2 * D * Real.exp (2 * A s)
  let m₁ : ℝ := ∫ ω, x₀ ω ∂μ
  let m₂ : ℝ := ∫ ω, (x₀ ω) ^ 2 ∂μ
  let uDet : ℝ → ℝ := fun τ ↦ m₁ * Real.exp (-A τ) + Real.exp (-A τ) * I₁ τ
  let wDet : ℝ → ℝ := fun τ ↦
    (m₂ - m₁ ^ 2) * Real.exp (-2 * A τ) + (uDet τ) ^ 2 + Real.exp (-2 * A τ) * I₂ τ
  have hx₀_int : Integrable x₀ μ := hx₀.integrable one_le_two
  have hx₀_sq : Integrable (fun ω ↦ (x₀ ω) ^ 2) μ := hx₀.integrable_sq
  have hu_eq : ∀ τ ∈ U, probeMean μ (langevinMildProcess k lam x₀ ξ) τ = uDet τ := by
    intro τ hτ
    have hξ_int : Integrable (ξ τ) μ := (hξ τ hτ).integrable one_le_two
    have h1a : Integrable (fun ω ↦ x₀ ω * Real.exp (-A τ)) μ := hx₀_int.mul_const _
    have h1b : Integrable (fun _ : Ω ↦ Real.exp (-A τ) * I₁ τ) μ := integrable_const _
    have h1 : Integrable (fun ω ↦ x₀ ω * Real.exp (-A τ) + Real.exp (-A τ) * I₁ τ) μ :=
      h1a.add h1b
    rw [probeMean_apply, show (fun ω ↦ langevinMildProcess k lam x₀ ξ τ ω) =
        fun ω ↦ (x₀ ω * Real.exp (-A τ) + Real.exp (-A τ) * I₁ τ) + ξ τ ω by
      ext ω; exact langevinMildProcess_def k lam x₀ ξ τ ω]
    rw [integral_add h1 hξ_int, integral_add h1a h1b, integral_mul_const, integral_const,
      probReal_univ, one_smul, hξ_mean τ hτ, add_zero]
  have hw_eq : ∀ τ ∈ U,
      probeSecondMoment μ (langevinMildProcess k lam x₀ ξ) τ = wDet τ := by
    intro τ hτ
    have hξ_int : Integrable (ξ τ) μ := (hξ τ hτ).integrable one_le_two
    have hξ_sq : Integrable (fun ω ↦ (ξ τ ω) ^ 2) μ := (hξ τ hτ).integrable_sq
    have hxξ_int : Integrable (fun ω ↦ x₀ ω * ξ τ ω) μ := hx₀.integrable_mul (hξ τ hτ)
    let a := Real.exp (-A τ)
    let b := Real.exp (-A τ) * I₁ τ
    have hexp2 : a ^ 2 = Real.exp (-2 * A τ) := by
      dsimp [a]; rw [← Real.exp_nat_mul]; ring_nf
    have hA1 : Integrable (fun ω ↦ a ^ 2 * (x₀ ω) ^ 2) μ := hx₀_sq.const_mul _
    have hA2 : Integrable (fun ω ↦ 2 * a * b * x₀ ω) μ := hx₀_int.const_mul _
    have hA12 : Integrable (fun ω ↦ a ^ 2 * (x₀ ω) ^ 2 + 2 * a * b * x₀ ω) μ := hA1.add hA2
    have hA3 : Integrable (fun _ : Ω ↦ b ^ 2) μ := integrable_const _
    have hintA : Integrable (fun ω ↦ a ^ 2 * (x₀ ω) ^ 2 + 2 * a * b * x₀ ω + b ^ 2) μ :=
      hA12.add hA3
    have hB1 : Integrable (fun ω ↦ 2 * a * (x₀ ω * ξ τ ω)) μ := hxξ_int.const_mul _
    have hB2 : Integrable (fun ω ↦ 2 * b * ξ τ ω) μ := hξ_int.const_mul _
    have hintB : Integrable (fun ω ↦ 2 * a * (x₀ ω * ξ τ ω) + 2 * b * ξ τ ω) μ := hB1.add hB2
    have hintAB : Integrable (fun ω ↦ (a ^ 2 * (x₀ ω) ^ 2 + 2 * a * b * x₀ ω + b ^ 2) +
        (2 * a * (x₀ ω * ξ τ ω) + 2 * b * ξ τ ω)) μ := hintA.add hintB
    rw [probeSecondMoment_apply, show (fun ω ↦ (langevinMildProcess k lam x₀ ξ τ ω) ^ 2) =
        fun ω ↦ ((a ^ 2 * (x₀ ω) ^ 2 + 2 * a * b * x₀ ω + b ^ 2) +
          (2 * a * (x₀ ω * ξ τ ω) + 2 * b * ξ τ ω)) + (ξ τ ω) ^ 2 by
      ext ω; rw [langevinMildProcess_def]; change (x₀ ω * a + b + ξ τ ω) ^ 2 = _; ring]
    rw [integral_add hintAB hξ_sq, integral_add hintA hintB, integral_add hA12 hA3,
      integral_add hA1 hA2, integral_add hB1 hB2, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hξ_cov τ hτ, hξ_mean τ hτ, hξ_var τ hτ]
    change a ^ 2 * m₂ + 2 * a * b * m₁ + b ^ 2 + (2 * a * 0 + 2 * b * 0) +
      Real.exp (-2 * A τ) * I₂ τ =
      (m₂ - m₁ ^ 2) * Real.exp (-2 * A τ) + (m₁ * a + b) ^ 2 + Real.exp (-2 * A τ) * I₂ τ
    rw [← hexp2]; ring
  have huDet_deriv : ∀ τ, HasDerivAt uDet (-k τ * (uDet τ - lam τ)) τ := by
    intro τ
    have hA' : HasDerivAt A (k τ) τ := hasDerivAt_stiffnessIntegral hk τ
    have hexp' : HasDerivAt (fun s ↦ Real.exp (-A s)) (Real.exp (-A τ) * (-k τ)) τ :=
      hA'.neg.exp
    have hf₁_cont : Continuous (fun s ↦ k s * lam s * Real.exp (A s)) :=
      (hk.mul hlam).mul (Real.continuous_exp.comp hA_cont)
    have hI₁' : HasDerivAt I₁ (k τ * lam τ * Real.exp (A τ)) τ :=
      intervalIntegral.integral_hasDerivAt_right (hf₁_cont.intervalIntegrable 0 τ)
        (hf₁_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hf₁_cont.continuousAt
    refine ((hexp'.const_mul m₁).add (hexp'.mul hI₁')).congr_deriv ?_
    have hcancel : Real.exp (-A τ) * Real.exp (A τ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp [uDet]; linear_combination k τ * lam τ * hcancel
  have hwDet_deriv : ∀ τ, HasDerivAt wDet (-2 * k τ * (wDet τ - lam τ * uDet τ) + 2 * D) τ := by
    intro τ
    have hA' : HasDerivAt A (k τ) τ := hasDerivAt_stiffnessIntegral hk τ
    have hexp2' : HasDerivAt (fun s ↦ Real.exp (-2 * A s))
        (Real.exp (-2 * A τ) * (-2 * k τ)) τ := (hA'.const_mul (-2)).exp
    have hf₂_cont : Continuous (fun s ↦ 2 * D * Real.exp (2 * A s)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hA_cont))
    have hI₂' : HasDerivAt I₂ (2 * D * Real.exp (2 * A τ)) τ :=
      intervalIntegral.integral_hasDerivAt_right (hf₂_cont.intervalIntegrable 0 τ)
        (hf₂_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hf₂_cont.continuousAt
    have hu_sq' := (huDet_deriv τ).pow 2
    refine (((hexp2'.const_mul (m₂ - m₁ ^ 2)).add hu_sq').add (hexp2'.mul hI₂')).congr_deriv ?_
    have hcancel : Real.exp (-2 * A τ) * Real.exp (2 * A τ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    dsimp [wDet]; linear_combination 2 * D * hcancel
  rw [solvesTransportMomentODEs_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hu_eq t ht]
    exact (huDet_deriv t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) hu_eq)
  · rw [hw_eq t ht, hu_eq t ht]
    exact (hwDet_deriv t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) hw_eq)

end LangevinMoments

/-- Standard-Gaussian product-space realization of `solvesTransportMomentODEs_langevinMildProcess`
on `(gaussianReal 0 1).prod (gaussianReal 0 1)` for `U = Set.Ioi 0`, realizing any prescribed
initial mean `u₀` and initial variance `v₀` at `t = 0`. -/
theorem exists_gaussian_langevinMildProcess_moments {k lam : ℝ → ℝ}
    (hk : Continuous k) (hlam : Continuous lam) {D : ℝ} (hD : 0 ≤ D)
    (u₀ : ℝ) (v₀ : ℝ≥0) :
    let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
    ∃ (x₀ : ℝ × ℝ → ℝ) (ξ : ℝ → ℝ × ℝ → ℝ),
      MemLp x₀ 2 μ ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), MemLp (ξ t) 2 μ) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, ξ t ω ∂μ = 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, x₀ ω * ξ t ω ∂μ = 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, (ξ t ω) ^ 2 ∂μ =
        Real.exp (-2 * ∫ s in (0 : ℝ)..t, k s) *
          ∫ s in (0 : ℝ)..t, 2 * D * Real.exp (2 * ∫ r in (0 : ℝ)..s, k r)) ∧
      probeMean μ (langevinMildProcess k lam x₀ ξ) 0 = u₀ ∧
      probeSecondMoment μ (langevinMildProcess k lam x₀ ξ) 0 = u₀ ^ 2 + (v₀ : ℝ) ∧
      SolvesTransportMomentODEs k lam D
        (probeMean μ (langevinMildProcess k lam x₀ ξ))
        (probeSecondMoment μ (langevinMildProcess k lam x₀ ξ)) (Set.Ioi 0) := by
  dsimp only
  let g := gaussianReal 0 1
  let μ := g.prod g
  let σSq : ℝ → ℝ := fun t ↦
    Real.exp (-2 * ∫ s in (0 : ℝ)..t, k s) *
      ∫ s in (0 : ℝ)..t, 2 * D * Real.exp (2 * ∫ r in (0 : ℝ)..s, k r)
  let x₀ : ℝ × ℝ → ℝ := fun ω ↦ u₀ + Real.sqrt (v₀ : ℝ) * ω.1
  let ξ : ℝ → ℝ × ℝ → ℝ := fun t ω ↦ Real.sqrt (σSq t) * ω.2
  have hg_id_L2 : MemLp (fun z : ℝ ↦ z) 2 g := memLp_id_gaussianReal 2
  have hg_mean : ∫ z, z ∂g = 0 := integral_id_gaussianReal
  have hg_sq : ∫ z, z ^ 2 ∂g = 1 := by
    have hvar : Var[fun z : ℝ ↦ z; g] = (1 : ℝ≥0) := variance_fun_id_gaussianReal
    rw [variance_eq_integral hg_id_L2.aestronglyMeasurable.aemeasurable, hg_mean] at hvar
    simpa using hvar
  have hfst_L2 : MemLp (fun ω : ℝ × ℝ ↦ ω.1) 2 μ :=
    hg_id_L2.comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hsnd_L2 : MemLp (fun ω : ℝ × ℝ ↦ ω.2) 2 μ :=
    hg_id_L2.comp_measurePreserving MeasureTheory.measurePreserving_snd
  have hx₀_L2 : MemLp x₀ 2 μ :=
    (memLp_const u₀).add (hfst_L2.const_mul (Real.sqrt (v₀ : ℝ)))
  have hξ_L2 : ∀ t ∈ Set.Ioi (0 : ℝ), MemLp (ξ t) 2 μ :=
    fun t _ ↦ hsnd_L2.const_mul (Real.sqrt (σSq t))
  have hsnd_mean : ∫ ω, ω.2 ∂μ = 0 := by
    have h := integral_prod_mul (μ := g) (ν := g) (fun _ ↦ (1 : ℝ)) (fun z ↦ z)
    simpa [hg_mean] using h
  have hsnd_sq : ∫ ω, ω.2 ^ 2 ∂μ = 1 := by
    have h := integral_prod_mul (μ := g) (ν := g) (fun _ ↦ (1 : ℝ)) (fun z ↦ z ^ 2)
    simpa [hg_sq] using h
  have hfst_mean : ∫ ω, ω.1 ∂μ = 0 := by
    have h := integral_prod_mul (μ := g) (ν := g) (fun z ↦ z) (fun _ ↦ (1 : ℝ))
    simpa [hg_mean] using h
  have hfst_sq : ∫ ω, ω.1 ^ 2 ∂μ = 1 := by
    have h := integral_prod_mul (μ := g) (ν := g) (fun z ↦ z ^ 2) (fun _ ↦ (1 : ℝ))
    simpa [hg_sq] using h
  have hξ_mean : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, ξ t ω ∂μ = 0 := fun t _ ↦ by
    dsimp [ξ]; rw [integral_const_mul, hsnd_mean, mul_zero]
  have hξ_cov : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, x₀ ω * ξ t ω ∂μ = 0 := fun t _ ↦ by
    change ∫ ω, (u₀ + Real.sqrt (v₀ : ℝ) * ω.1) * (Real.sqrt (σSq t) * ω.2) ∂μ = 0
    rw [integral_prod_mul (μ := g) (ν := g)
      (fun z₁ ↦ u₀ + Real.sqrt (v₀ : ℝ) * z₁) (fun z₂ ↦ Real.sqrt (σSq t) * z₂),
      integral_const_mul, hg_mean, mul_zero, mul_zero]
  have hξ_var : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ω, (ξ t ω) ^ 2 ∂μ = σSq t := by
    intro t ht
    have hσ_nn : 0 ≤ σSq t :=
      mul_nonneg (Real.exp_nonneg _) (intervalIntegral.integral_nonneg (le_of_lt ht) fun s _ ↦
        mul_nonneg (mul_nonneg zero_le_two hD) (Real.exp_nonneg _))
    have heq : (fun ω : ℝ × ℝ ↦ (ξ t ω) ^ 2) = fun ω ↦ (Real.sqrt (σSq t)) ^ 2 * ω.2 ^ 2 := by
      ext ω; dsimp [ξ]; ring
    rw [heq, integral_const_mul, hsnd_sq, mul_one, Real.sq_sqrt hσ_nn]
  have hξ0 : ∀ ω, ξ 0 ω = 0 := fun ω ↦ by dsimp [ξ, σSq]; simp
  refine ⟨x₀, ξ, hx₀_L2, hξ_L2, hξ_mean, hξ_cov, hξ_var, ?_, ?_, ?_⟩
  · rw [probeMean_apply, show (fun ω ↦ langevinMildProcess k lam x₀ ξ 0 ω) = x₀ by
      ext ω; exact langevinMildProcess_zero k lam x₀ hξ0 ω]
    have h1 : Integrable (fun _ : ℝ × ℝ ↦ u₀) μ := integrable_const u₀
    have h2 : Integrable (fun ω : ℝ × ℝ ↦ Real.sqrt (v₀ : ℝ) * ω.1) μ :=
      (hfst_L2.integrable one_le_two).const_mul _
    change ∫ ω, (u₀ + Real.sqrt (v₀ : ℝ) * ω.1) ∂μ = u₀
    rw [integral_add h1 h2, integral_const, probReal_univ, one_smul, integral_const_mul,
      hfst_mean, mul_zero, add_zero]
  · rw [probeSecondMoment_apply, show (fun ω ↦ (langevinMildProcess k lam x₀ ξ 0 ω) ^ 2) =
        fun ω ↦ (u₀ ^ 2 + (2 * u₀ * Real.sqrt (v₀ : ℝ)) * ω.1) +
          (Real.sqrt (v₀ : ℝ)) ^ 2 * ω.1 ^ 2 by
      ext ω; rw [langevinMildProcess_zero k lam x₀ hξ0 ω]; dsimp [x₀]; ring]
    have h1a : Integrable (fun _ : ℝ × ℝ ↦ u₀ ^ 2) μ := integrable_const _
    have h1b : Integrable (fun ω : ℝ × ℝ ↦ (2 * u₀ * Real.sqrt (v₀ : ℝ)) * ω.1) μ :=
      (hfst_L2.integrable one_le_two).const_mul _
    have h1 : Integrable (fun ω : ℝ × ℝ ↦ u₀ ^ 2 + (2 * u₀ * Real.sqrt (v₀ : ℝ)) * ω.1) μ :=
      h1a.add h1b
    have h2 : Integrable (fun ω : ℝ × ℝ ↦ (Real.sqrt (v₀ : ℝ)) ^ 2 * ω.1 ^ 2) μ :=
      hfst_L2.integrable_sq.const_mul _
    rw [integral_add h1 h2, integral_add h1a h1b, integral_const, probReal_univ, one_smul,
      integral_const_mul, hfst_mean, integral_const_mul, hfst_sq,
      Real.sq_sqrt (NNReal.coe_nonneg v₀)]
    ring
  · exact solvesTransportMomentODEs_langevinMildProcess hk hlam D isOpen_Ioi
      hx₀_L2 hξ_L2 hξ_mean hξ_cov hξ_var

/-! ### Comoving displacement moments and stationary Fokker-Planck equations -/

/-- Comoving mean displacement `u(t) - v t` relative to a trap moving at constant velocity `v`. -/
def comovingMean (v : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t - v * t

lemma comovingMean_def (v : ℝ) (u : ℝ → ℝ) :
    comovingMean v u = fun t ↦ u t - v * t := by rfl

@[simp]
lemma comovingMean_apply (v : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    comovingMean v u t = u t - v * t := by rfl

/-- Comoving second positional moment `w(t) - 2 u(t) v t + v² t² = 𝔼[(x(t) - v t)²]` relative to
a trap moving at constant velocity `v`. -/
def comovingSecondMoment (v : ℝ) (u w : ℝ → ℝ) (t : ℝ) : ℝ :=
  w t - 2 * u t * v * t + v ^ 2 * t ^ 2

lemma comovingSecondMoment_def (v : ℝ) (u w : ℝ → ℝ) :
    comovingSecondMoment v u w = fun t ↦ w t - 2 * u t * v * t + v ^ 2 * t ^ 2 := by rfl

@[simp]
lemma comovingSecondMoment_apply (v : ℝ) (u w : ℝ → ℝ) (t : ℝ) :
    comovingSecondMoment v u w t = w t - 2 * u t * v * t + v ^ 2 * t ^ 2 := by rfl

/-- Under constant-speed dragging `λ(t) = v t`, the comoving mean `u(t) - v t` obeys
`ũ'(t) = -k(t) ũ(t) - v`. -/
theorem hasDerivAt_comovingMean {k u w : ℝ → ℝ} {D v : ℝ} {s : Set ℝ}
    (hODE : SolvesTransportMomentODEs k (fun t ↦ v * t) D u w s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (comovingMean v u) (-k t * comovingMean v u t - v) t := by
  rw [solvesTransportMomentODEs_iff] at hODE
  exact ((hODE.1 t ht).sub ((hasDerivAt_id t).const_mul v)).congr_deriv
    (by simp [comovingMean_apply])

/-- Under constant-speed dragging `λ(t) = v t`, the comoving second moment
`w̃(t) = w(t) - 2 u(t) v t + v² t²` obeys `w̃'(t) = -2 k(t) w̃(t) - 2 v ũ(t) + 2 D`. -/
theorem hasDerivAt_comovingSecondMoment {k u w : ℝ → ℝ} {D v : ℝ} {s : Set ℝ}
    (hODE : SolvesTransportMomentODEs k (fun t ↦ v * t) D u w s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (comovingSecondMoment v u w)
      (-2 * k t * comovingSecondMoment v u w t - 2 * v * comovingMean v u t + 2 * D) t := by
  rw [solvesTransportMomentODEs_iff] at hODE
  have hu := hODE.1 t ht
  have hw := hODE.2 t ht
  have hvt : HasDerivAt (fun τ ↦ v * τ) (v * 1) t := (hasDerivAt_id t).const_mul v
  have huvt : HasDerivAt (fun τ ↦ 2 * (u τ * (v * τ)))
      (2 * ((-k t * (u t - v * t)) * (v * t) + u t * (v * 1))) t :=
    (hu.mul hvt).const_mul 2
  have huvt' : HasDerivAt (fun τ ↦ 2 * u τ * v * τ)
      (2 * ((-k t * (u t - v * t)) * (v * t) + u t * (v * 1))) t :=
    huvt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by dsimp; ring)
  have hv2t2 : HasDerivAt (fun τ ↦ v ^ 2 * τ ^ 2) (v ^ 2 * (2 * t ^ 1 * 1)) t :=
    ((hasDerivAt_id t).pow 2).const_mul (v ^ 2)
  exact ((hw.sub huvt').add hv2t2).congr_deriv (by
    simp [comovingMean_apply, comovingSecondMoment_apply]; ring)

section ComovingFP

variable {ι : Type*} [Fintype ι]

/-- Stationary 1D Fokker-Planck operator in the comoving coordinate `x = x_lab - v t` for
stiffness mode `i`: `-∂_x[(-k_i x - v) P_i(x)] + D ∂_xx P_i(x) + ∑_j M_{ij} P_j(x)`. -/
noncomputable def comovingSteadyFPOp (M : Matrix ι ι ℝ) (k : ι → ℝ) (D v : ℝ)
    (P : ι → ℝ → ℝ) (i : ι) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ (-k i * y - v) * P i y) x + D * deriv (deriv (P i)) x + ∑ j, M i j * P j x

lemma comovingSteadyFPOp_def (M : Matrix ι ι ℝ) (k : ι → ℝ) (D v : ℝ)
    (P : ι → ℝ → ℝ) (i : ι) (x : ℝ) :
    comovingSteadyFPOp M k D v P i x =
      -deriv (fun y ↦ (-k i * y - v) * P i y) x + D * deriv (deriv (P i)) x +
        ∑ j, M i j * P j x := by rfl

/-- Explicit derivative expansion of `comovingSteadyFPOp` when `P i` is differentiable at `x`. -/
theorem comovingSteadyFPOp_eq_expanded {M : Matrix ι ι ℝ} {k : ι → ℝ} {D v : ℝ}
    {P : ι → ℝ → ℝ} {i : ι} {x : ℝ} (hPi : DifferentiableAt ℝ (P i) x) :
    comovingSteadyFPOp M k D v P i x =
      k i * P i x + (k i * x + v) * deriv (P i) x + D * deriv (deriv (P i)) x +
        ∑ j, M i j * P j x := by
  rw [comovingSteadyFPOp_def]
  have hd : HasDerivAt (fun y ↦ (-k i * y - v) * P i y)
      ((-k i * 1 - 0) * P i x + (-k i * x - v) * deriv (P i) x) x :=
    (((hasDerivAt_id x).const_mul (-k i)).sub (hasDerivAt_const x v)).mul hPi.hasDerivAt
  rw [hd.deriv]; ring

private lemma hasDerivAt_comovingLagrangeFlux {ki D v : ℝ} {φ p : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hp : ContDiff ℝ 2 p) (x : ℝ) :
    HasDerivAt (fun y ↦ -φ y * ((-ki * y - v) * p y) + D * (φ y * deriv p y - deriv φ y * p y))
      (φ x * (-deriv (fun y ↦ (-ki * y - v) * p y) x + D * deriv (deriv p) x) -
        p x * diffusionGenerator (fun y ↦ -ki * y - v) (fun _ ↦ 2 * D) φ x) x := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hp_diff : Differentiable ℝ p := hp.differentiable (by decide)
  have hφ1 : HasDerivAt φ (deriv φ x) x := hφ_diff.differentiableAt.hasDerivAt
  have hφ'_diff : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.differentiable one_ne_zero
  have hφ2 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := hφ'_diff.differentiableAt.hasDerivAt
  have hp1 : HasDerivAt p (deriv p x) x := hp_diff.differentiableAt.hasDerivAt
  have hp'_diff : Differentiable ℝ (deriv p) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hp).2.2.differentiable one_ne_zero
  have hp2 : HasDerivAt (deriv p) (deriv (deriv p) x) x := hp'_diff.differentiableAt.hasDerivAt
  have hbp_diff : DifferentiableAt ℝ (fun y ↦ (-ki * y - v) * p y) x :=
    ((differentiableAt_id.const_mul (-ki)).sub (differentiableAt_const v)).mul
      hp_diff.differentiableAt
  have h1 := (hφ1.neg.mul hbp_diff.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp)
  have h2 := (((hφ1.mul hp2).sub (hφ2.mul hp1)).const_mul D).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp)
  refine (h1.add h2).congr_deriv ?_
  rw [diffusionGenerator_apply]
  simp only [Pi.neg_apply]
  ring

/-- Formal `L²(ℝ)` duality between the drift-diffusion part of `comovingSteadyFPOp` and
`ProbabilityTheory.diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D)` on `C²` functions
with vanishing boundary flux at `±∞`. -/
theorem integral_comovingDriftDiffusion_eq_adjoint (ki D v : ℝ) {φ p : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hp : ContDiff ℝ 2 p)
    (hint₁ : Integrable (fun x ↦ φ x *
      (-deriv (fun y ↦ (-ki * y - v) * p y) x + D * deriv (deriv p) x)))
    (hint₂ : Integrable (fun x ↦
      p x * diffusionGenerator (fun y ↦ -ki * y - v) (fun _ ↦ 2 * D) φ x))
    (hbot : Tendsto (fun y ↦ -φ y * ((-ki * y - v) * p y) +
      D * (φ y * deriv p y - deriv φ y * p y)) atBot (𝓝 0))
    (htop : Tendsto (fun y ↦ -φ y * ((-ki * y - v) * p y) +
      D * (φ y * deriv p y - deriv φ y * p y)) atTop (𝓝 0)) :
    ∫ x, φ x * (-deriv (fun y ↦ (-ki * y - v) * p y) x + D * deriv (deriv p) x) =
      ∫ x, p x * diffusionGenerator (fun y ↦ -ki * y - v) (fun _ ↦ 2 * D) φ x := by
  have hsub : Integrable (fun x ↦
      φ x * (-deriv (fun y ↦ (-ki * y - v) * p y) x + D * deriv (deriv p) x) -
        p x * diffusionGenerator (fun y ↦ -ki * y - v) (fun _ ↦ 2 * D) φ x) := hint₁.sub hint₂
  have hzero := integral_of_hasDerivAt_of_tendsto
    (fun x ↦ hasDerivAt_comovingLagrangeFlux hφ hp x) hsub hbot htop
  rw [integral_sub hint₁ hint₂, sub_zero] at hzero
  exact sub_eq_zero.mp hzero

/-- Stationary first-moment equation `(M_{ij} - k_i δ_{ij}) μ₁_j = v π_i` for constant-speed
dragging. -/
def SteadyFirstMomentEq (M : Matrix ι ι ℝ) (k : ι → ℝ) (v : ℝ) (π μ₁ : ι → ℝ) : Prop :=
  ∀ i, (∑ j, M i j * μ₁ j) - k i * μ₁ i = v * π i

lemma steadyFirstMomentEq_def (M : Matrix ι ι ℝ) (k : ι → ℝ) (v : ℝ) (π μ₁ : ι → ℝ) :
    SteadyFirstMomentEq M k v π μ₁ ↔
      ∀ i, (∑ j, M i j * μ₁ j) - k i * μ₁ i = v * π i := by rfl

@[simp]
lemma steadyFirstMomentEq_iff {M : Matrix ι ι ℝ} {k : ι → ℝ} {v : ℝ} {π μ₁ : ι → ℝ} :
    SteadyFirstMomentEq M k v π μ₁ ↔
      ∀ i, (∑ j, M i j * μ₁ j) - k i * μ₁ i = v * π i := by rfl

/-- Stationary second-moment equation `(M_{ij}/2 - k_i δ_{ij}) μ₂_j = v μ₁_i - D π_i` for
constant-speed dragging. -/
def SteadySecondMomentEq (M : Matrix ι ι ℝ) (k : ι → ℝ) (D v : ℝ)
    (π μ₁ μ₂ : ι → ℝ) : Prop :=
  ∀ i, (∑ j, M i j * μ₂ j) / 2 - k i * μ₂ i = v * μ₁ i - D * π i

lemma steadySecondMomentEq_def (M : Matrix ι ι ℝ) (k : ι → ℝ) (D v : ℝ)
    (π μ₁ μ₂ : ι → ℝ) :
    SteadySecondMomentEq M k D v π μ₁ μ₂ ↔
      ∀ i, (∑ j, M i j * μ₂ j) / 2 - k i * μ₂ i = v * μ₁ i - D * π i := by rfl

@[simp]
lemma steadySecondMomentEq_iff {M : Matrix ι ι ℝ} {k : ι → ℝ} {D v : ℝ}
    {π μ₁ μ₂ : ι → ℝ} :
    SteadySecondMomentEq M k D v π μ₁ μ₂ ↔
      ∀ i, (∑ j, M i j * μ₂ j) / 2 - k i * μ₂ i = v * μ₁ i - D * π i := by rfl

/-- Any `C²` rapidly decaying stationary comoving density `P` (`comovingSteadyFPOp M k D v P = 0`)
has mode moments `π_i = ∫ P_i`, `μ₁_i = ∫ x P_i(x)`, and `μ₂_i = ∫ x² P_i(x)` solving both
`SteadyFirstMomentEq` and `SteadySecondMomentEq`. -/
theorem steadyMomentEqs_of_comovingSteadyFPOp {M : Matrix ι ι ℝ} {k : ι → ℝ} {D v : ℝ}
    {P : ι → ℝ → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (P i))
    (hFP : ∀ i x, comovingSteadyFPOp M k D v P i x = 0)
    (hint₀ : ∀ i, Integrable (P i))
    (hint₁ : ∀ i, Integrable (fun x ↦ x * P i x))
    (hint₂ : ∀ i, Integrable (fun x ↦ x ^ 2 * P i x))
    (hdecP : ∀ i (m : ℕ), m ≤ 3 →
      Tendsto (fun x ↦ x ^ m * P i x) atBot (𝓝 0) ∧
        Tendsto (fun x ↦ x ^ m * P i x) atTop (𝓝 0))
    (hdecP' : ∀ i (m : ℕ), m ≤ 2 →
      Tendsto (fun x ↦ x ^ m * deriv (P i) x) atBot (𝓝 0) ∧
        Tendsto (fun x ↦ x ^ m * deriv (P i) x) atTop (𝓝 0)) :
    let π := fun i ↦ ∫ x, P i x
    let μ₁ := fun i ↦ ∫ x, x * P i x
    let μ₂ := fun i ↦ ∫ x, x ^ 2 * P i x
    SteadyFirstMomentEq M k v π μ₁ ∧ SteadySecondMomentEq M k D v π μ₁ μ₂ := by
  dsimp only
  have hFP_sub : ∀ i x, -deriv (fun y ↦ (-k i * y - v) * P i y) x + D * deriv (deriv (P i)) x =
      -∑ j, M i j * P j x := fun i x ↦ by
    have h := hFP i x; rw [comovingSteadyFPOp_def] at h; linarith
  refine ⟨steadyFirstMomentEq_iff.mpr fun i ↦ ?_, steadySecondMomentEq_iff.mpr fun i ↦ ?_⟩
  · have hintL : Integrable (fun x ↦ id x *
        (-deriv (fun y ↦ (-k i * y - v) * P i y) x + D * deriv (deriv (P i)) x)) := by
      have hsum : Integrable (fun x ↦ ∑ j, M i j * (x * P j x)) :=
        integrable_sum_real Finset.univ fun j _ ↦ (hint₁ j).const_mul (M i j)
      refine hsum.neg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [id_eq]
      rw [hFP_sub i x, mul_neg, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hintR : Integrable (fun x ↦
        P i x * diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D) id x) := by
      have h1 : Integrable (fun x ↦ (-k i) * (x * P i x) + (-v) * P i x) :=
        ((hint₁ i).const_mul (-k i)).add ((hint₀ i).const_mul (-v))
      refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [diffusionGenerator_id]; ring
    have hflux : (fun y ↦ -id y * ((-k i * y - v) * P i y) +
        D * (id y * deriv (P i) y - deriv id y * P i y)) = fun y ↦
        k i * (y ^ 2 * P i y) + v * (y ^ 1 * P i y) + D * (y ^ 1 * deriv (P i) y) -
          D * (y ^ 0 * P i y) := by
      ext y; simp only [id_eq, deriv_id]; ring
    have hadj := integral_comovingDriftDiffusion_eq_adjoint (k i) D v contDiff_id (hC2 i)
      hintL hintR
      (by rw [hflux]; simpa using ((((hdecP i 2 (by decide)).1.const_mul (k i)).add
            ((hdecP i 1 (by decide)).1.const_mul v)).add
            ((hdecP' i 1 (by decide)).1.const_mul D)).sub
            ((hdecP i 0 (by decide)).1.const_mul D))
      (by rw [hflux]; simpa using ((((hdecP i 2 (by decide)).2.const_mul (k i)).add
            ((hdecP i 1 (by decide)).2.const_mul v)).add
            ((hdecP' i 1 (by decide)).2.const_mul D)).sub
            ((hdecP i 0 (by decide)).2.const_mul D))
    have hLHS : (∫ x, id x * (-deriv (fun y ↦ (-k i * y - v) * P i y) x +
        D * deriv (deriv (P i)) x)) = -∑ j, M i j * ∫ x, x * P j x := by
      have heq : (fun x ↦ id x * (-deriv (fun y ↦ (-k i * y - v) * P i y) x +
          D * deriv (deriv (P i)) x)) = fun x ↦ -(∑ j, M i j * (x * P j x)) := by
        ext x; dsimp only [id_eq]; rw [hFP_sub i x, mul_neg, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, integral_neg, integral_sum_real Finset.univ fun j _ ↦ (hint₁ j).const_mul (M i j)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hRHS : (∫ x, P i x *
        diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D) id x) =
        (-k i) * (∫ x, x * P i x) - v * (∫ x, P i x) := by
      have heq : (fun x ↦ P i x *
          diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D) id x) =
          fun x ↦ (-k i) * (x * P i x) - v * P i x := by
        ext x; rw [diffusionGenerator_id]; ring
      rw [heq, integral_sub ((hint₁ i).const_mul (-k i)) ((hint₀ i).const_mul v),
        integral_const_mul, integral_const_mul]
    linarith [hadj, hLHS, hRHS]
  · have hsqC2 : ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2) := contDiff_id.pow 2
    have hintL : Integrable (fun x ↦ x ^ 2 *
        (-deriv (fun y ↦ (-k i * y - v) * P i y) x + D * deriv (deriv (P i)) x)) := by
      have hsum : Integrable (fun x ↦ ∑ j, M i j * (x ^ 2 * P j x)) :=
        integrable_sum_real Finset.univ fun j _ ↦ (hint₂ j).const_mul (M i j)
      refine hsum.neg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [hFP_sub i x, mul_neg, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hintR : Integrable (fun x ↦ P i x *
        diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D) (fun z ↦ z ^ 2) x) := by
      have h1 : Integrable (fun x ↦ (-2 * k i) * (x ^ 2 * P i x) + (-2 * v) * (x * P i x)) :=
        ((hint₂ i).const_mul (-2 * k i)).add ((hint₁ i).const_mul (-2 * v))
      have h2 : Integrable (fun x ↦
          ((-2 * k i) * (x ^ 2 * P i x) + (-2 * v) * (x * P i x)) + (2 * D) * P i x) :=
        h1.add ((hint₀ i).const_mul (2 * D))
      refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [diffusionGenerator_sq]; ring
    have hflux : (fun y ↦ -y ^ 2 * ((-k i * y - v) * P i y) +
        D * (y ^ 2 * deriv (P i) y - deriv (fun z : ℝ ↦ z ^ 2) y * P i y)) = fun y ↦
        k i * (y ^ 3 * P i y) + v * (y ^ 2 * P i y) + D * (y ^ 2 * deriv (P i) y) -
          (2 * D) * (y ^ 1 * P i y) := by
      ext y; have hd : deriv (fun z : ℝ ↦ z ^ 2) y = 2 * y := by simp
      rw [hd]; ring
    have hadj := integral_comovingDriftDiffusion_eq_adjoint (k i) D v hsqC2 (hC2 i)
      hintL hintR
      (by rw [hflux]; simpa using ((((hdecP i 3 (by decide)).1.const_mul (k i)).add
            ((hdecP i 2 (by decide)).1.const_mul v)).add
            ((hdecP' i 2 (by decide)).1.const_mul D)).sub
            ((hdecP i 1 (by decide)).1.const_mul (2 * D)))
      (by rw [hflux]; simpa using ((((hdecP i 3 (by decide)).2.const_mul (k i)).add
            ((hdecP i 2 (by decide)).2.const_mul v)).add
            ((hdecP' i 2 (by decide)).2.const_mul D)).sub
            ((hdecP i 1 (by decide)).2.const_mul (2 * D)))
    have hLHS : (∫ x, x ^ 2 * (-deriv (fun y ↦ (-k i * y - v) * P i y) x +
        D * deriv (deriv (P i)) x)) = -∑ j, M i j * ∫ x, x ^ 2 * P j x := by
      have heq : (fun x ↦ x ^ 2 * (-deriv (fun y ↦ (-k i * y - v) * P i y) x +
          D * deriv (deriv (P i)) x)) = fun x ↦ -(∑ j, M i j * (x ^ 2 * P j x)) := by
        ext x; rw [hFP_sub i x, mul_neg, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, integral_neg, integral_sum_real Finset.univ fun j _ ↦ (hint₂ j).const_mul (M i j)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hRHS : (∫ x, P i x *
        diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D) (fun z ↦ z ^ 2) x) =
        (-2 * k i) * (∫ x, x ^ 2 * P i x) + (-2 * v) * (∫ x, x * P i x) +
          (2 * D) * (∫ x, P i x) := by
      have h1a : Integrable (fun x ↦ (-2 * k i) * (x ^ 2 * P i x)) :=
        (hint₂ i).const_mul (-2 * k i)
      have h1b : Integrable (fun x ↦ (-2 * v) * (x * P i x)) := (hint₁ i).const_mul (-2 * v)
      have h1ab : Integrable (fun x ↦ (-2 * k i) * (x ^ 2 * P i x) + (-2 * v) * (x * P i x)) :=
        h1a.add h1b
      have h1c : Integrable (fun x ↦ (2 * D) * P i x) := (hint₀ i).const_mul (2 * D)
      have heq : (fun x ↦ P i x *
          diffusionGenerator (fun y ↦ -k i * y - v) (fun _ ↦ 2 * D) (fun z ↦ z ^ 2) x) =
          fun x ↦ ((-2 * k i) * (x ^ 2 * P i x) + (-2 * v) * (x * P i x)) + (2 * D) * P i x := by
        ext x; rw [diffusionGenerator_sq]; ring
      rw [heq, integral_add h1ab h1c, integral_add h1a h1b,
        integral_const_mul, integral_const_mul, integral_const_mul]
    linarith [hadj, hLHS, hRHS]

private lemma tendsto_pow_mul_gaussianPDFReal_atTop (μ : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianPDFReal μ σ x) atTop (𝓝 0) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  let c : ℝ := (2 * (σ : ℝ))⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hbase : ∀ k : ℕ, Tendsto (fun y : ℝ ↦ y ^ k * Real.exp (-c * y ^ 2)) atTop (𝓝 0) := by
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
      exact mul_nonneg (pow_nonneg hy k) (Real.exp_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop (max 1 c⁻¹)] with y hy
      have hy0 : 0 ≤ y := le_trans zero_le_one (le_trans (le_max_left _ _) hy)
      have hcy : 1 ≤ c * y := by
        have h := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hy) hc.le
        rwa [mul_inv_cancel₀ hc.ne'] at h
      have hcy2 : y ≤ c * y ^ 2 := by
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hy0 k)
  have hshift : ∀ k : ℕ,
      Tendsto (fun x : ℝ ↦ (x - μ) ^ k * Real.exp (-c * (x - μ) ^ 2)) atTop (𝓝 0) :=
    fun k ↦ (hbase k).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hgen : ∀ n k : ℕ,
      Tendsto (fun x : ℝ ↦ x ^ n * ((x - μ) ^ k * Real.exp (-c * (x - μ) ^ 2))) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero => intro k; simpa using hshift k
    | succ n ih =>
      intro k
      have heq : (fun x : ℝ ↦ x ^ (n + 1) * ((x - μ) ^ k * Real.exp (-c * (x - μ) ^ 2))) =
          fun x ↦ x ^ n * ((x - μ) ^ (k + 1) * Real.exp (-c * (x - μ) ^ 2)) +
            μ * (x ^ n * ((x - μ) ^ k * Real.exp (-c * (x - μ) ^ 2))) := by
        ext x; ring
      rw [heq]
      simpa using (ih (k + 1)).add ((ih k).const_mul μ)
  have hpdf : (fun x : ℝ ↦ x ^ m * gaussianPDFReal μ σ x) =
      fun x ↦ (Real.sqrt (2 * Real.pi * (σ : ℝ)))⁻¹ *
        (x ^ m * ((x - μ) ^ 0 * Real.exp (-c * (x - μ) ^ 2))) := by
    ext x; rw [gaussianPDFReal_def]; dsimp [c]
    have hexp : -(x - μ) ^ 2 / (2 * (σ : ℝ)) = -(2 * (σ : ℝ))⁻¹ * (x - μ) ^ 2 := by ring
    rw [hexp]; ring
  rw [hpdf]
  simpa using (hgen m 0).const_mul (Real.sqrt (2 * Real.pi * (σ : ℝ)))⁻¹

private lemma tendsto_pow_mul_gaussianPDFReal_atBot (μ : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianPDFReal μ σ x) atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_gaussianPDFReal_atTop (-μ) hσ m).comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ ↦ x ^ m * gaussianPDFReal μ σ x) =
      fun x ↦ (-1 : ℝ) ^ m * ((-x) ^ m * gaussianPDFReal (-μ) σ (-x)) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_neg, neg_neg]
    have hneg : (-x) ^ m = (-1 : ℝ) ^ m * x ^ m := by rw [neg_eq_neg_one_mul, mul_pow]
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [hneg]
    linear_combination -(x ^ m * gaussianPDFReal μ σ x) * h1
  rw [heq]
  simpa using h.const_mul ((-1 : ℝ) ^ m)

/-- Non-vacuity witness for `steadyMomentEqs_of_comovingSteadyFPOp`: for any stationary
distribution `π` of `M` and static trap stiffness `k_i ≡ k₀ > 0` with diffusion `D > 0`, the
product Gaussian density `P_i(x) = π_i · N(-v/k₀, D/k₀)(x)` satisfies all smoothness,
integrability, decay, and Fokker-Planck hypotheses jointly. -/
theorem exists_staticTrap_gaussianComovingDensity {M : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : IsStationaryDist M π) {k₀ D : ℝ} (hk₀ : 0 < k₀) (hD : 0 < D) (v : ℝ) :
    ∃ P : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ 2 (P i)) ∧
      (∀ i x, comovingSteadyFPOp M (fun _ ↦ k₀) D v P i x = 0) ∧
      (∀ i, Integrable (P i)) ∧
      (∀ i, Integrable (fun x ↦ x * P i x)) ∧
      (∀ i, Integrable (fun x ↦ x ^ 2 * P i x)) ∧
      (∀ i (m : ℕ), m ≤ 3 →
        Tendsto (fun x ↦ x ^ m * P i x) atBot (𝓝 0) ∧
          Tendsto (fun x ↦ x ^ m * P i x) atTop (𝓝 0)) ∧
      (∀ i (m : ℕ), m ≤ 2 →
        Tendsto (fun x ↦ x ^ m * deriv (P i) x) atBot (𝓝 0) ∧
          Tendsto (fun x ↦ x ^ m * deriv (P i) x) atTop (𝓝 0)) ∧
      (∀ i, ∫ x, P i x = π i) := by
  let σ : ℝ≥0 := ⟨D / k₀, div_nonneg hD.le hk₀.le⟩
  have hσ_coe : (σ : ℝ) = D / k₀ := rfl
  have hσ_ne : σ ≠ 0 := fun h0 ↦
    (div_pos hD hk₀).ne' (by simpa [hσ_coe] using congrArg NNReal.toReal h0)
  let m₀ : ℝ := -v / k₀
  let g : ℝ → ℝ := gaussianPDFReal m₀ σ
  let P : ι → ℝ → ℝ := fun i x ↦ π i * g x
  have hg_deriv_eq : deriv g = fun x ↦ ((-k₀ * x - v) / D) * g x := by
    ext x
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal m₀ σ x).congr_deriv ?_ |>.deriv
    rw [hσ_coe]; dsimp [m₀, g]; field_simp [hk₀.ne', hD.ne']; ring
  have hg_smooth : ContDiff ℝ 2 g := by
    rw [show g = _ from gaussianPDFReal_def m₀ σ]
    exact contDiff_const.mul ((((contDiff_id.sub contDiff_const).pow 2).neg.div_const _).exp)
  have hg_L2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m₀ σ) := memLp_id_gaussianReal 2
  have hg_int1 : Integrable (fun x ↦ x * g x) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m₀) (v := σ) hσ_ne (g := fun x : ℝ ↦ x)).mp (hg_L2.integrable one_le_two)
    simpa [g, smul_eq_mul, mul_comm] using h
  have hg_int2 : Integrable (fun x ↦ x ^ 2 * g x) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m₀) (v := σ) hσ_ne (g := fun x : ℝ ↦ x ^ 2)).mp hg_L2.integrable_sq
    simpa [g, smul_eq_mul, mul_comm] using h
  refine ⟨P, fun i ↦ contDiff_const.mul hg_smooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    rw [comovingSteadyFPOp_def]
    have hflux : (fun y ↦ (-k₀ * y - v) * P i y) = fun y ↦ D * deriv (P i) y := by
      ext y; dsimp [P]; rw [deriv_const_mul_field, hg_deriv_eq]; field_simp [hD.ne']
    have hstat : ∑ j, M i j * P j x = 0 := by
      dsimp [P]
      have h1 : ∑ j, M i j * (π j * g x) = (∑ j, M i j * π j) * g x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, hπ.sum_mul_eq_zero i, zero_mul]
    rw [hflux, deriv_const_mul_field, hstat]; ring
  · exact fun i ↦ (integrable_gaussianPDFReal m₀ σ).const_mul (π i)
  · exact fun i ↦ (hg_int1.const_mul (π i)).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp [P]; ring)
  · exact fun i ↦ (hg_int2.const_mul (π i)).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp [P]; ring)
  · intro i m _
    have heq : (fun x ↦ x ^ m * P i x) = fun x ↦ π i * (x ^ m * g x) := by
      ext x; dsimp [P]; ring
    rw [heq]
    exact ⟨by simpa using (tendsto_pow_mul_gaussianPDFReal_atBot m₀ hσ_ne m).const_mul (π i),
      by simpa using (tendsto_pow_mul_gaussianPDFReal_atTop m₀ hσ_ne m).const_mul (π i)⟩
  · intro i m _
    have heq : (fun x ↦ x ^ m * deriv (P i) x) = fun x ↦
        (-k₀ * π i / D) * (x ^ (m + 1) * g x) + (-v * π i / D) * (x ^ m * g x) := by
      ext x; dsimp [P]; rw [deriv_const_mul_field, hg_deriv_eq]; ring
    rw [heq]
    exact ⟨by
        simpa using ((tendsto_pow_mul_gaussianPDFReal_atBot m₀ hσ_ne (m + 1)).const_mul
          (-k₀ * π i / D)).add
          ((tendsto_pow_mul_gaussianPDFReal_atBot m₀ hσ_ne m).const_mul (-v * π i / D)),
      by
        simpa using ((tendsto_pow_mul_gaussianPDFReal_atTop m₀ hσ_ne (m + 1)).const_mul
          (-k₀ * π i / D)).add
          ((tendsto_pow_mul_gaussianPDFReal_atTop m₀ hσ_ne m).const_mul (-v * π i / D))⟩
  · intro i
    dsimp [P, g]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one m₀ hσ_ne, mul_one]

/-- Stationary mean work rate `v² - D k̄ + ∑_i k_i (k_i μ₂_i + v μ₁_i)` dissipated under
constant-speed dragging `λ(t) = v t`. -/
def steadyDragWorkRate (k : ι → ℝ) (D v : ℝ) (π μ₁ μ₂ : ι → ℝ) : ℝ :=
  v ^ 2 - D * meanStiffness k π + ∑ i, k i * (k i * μ₂ i + v * μ₁ i)

lemma steadyDragWorkRate_def (k : ι → ℝ) (D v : ℝ) (π μ₁ μ₂ : ι → ℝ) :
    steadyDragWorkRate k D v π μ₁ μ₂ =
      v ^ 2 - D * meanStiffness k π + ∑ i, k i * (k i * μ₂ i + v * μ₁ i) := by rfl

/-- Summing the stationary first-moment equation over all modes yields the force-balance
identity `∑_i k_i μ₁_i = -v`. -/
theorem sum_stiffness_mul_mu1_eq_neg_vel {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M)
    {k : ι → ℝ} {v : ℝ} {π μ₁ : ι → ℝ} (hπ : IsStationaryDist M π)
    (h1 : SteadyFirstMomentEq M k v π μ₁) :
    ∑ i, k i * μ₁ i = -v := by
  have hsum : ∑ i, ((∑ j, M i j * μ₁ j) - k i * μ₁ i) = ∑ i, v * π i :=
    Finset.sum_congr rfl fun i _ ↦ steadyFirstMomentEq_iff.mp h1 i
  have hMsum : ∑ i, ∑ j, M i j * μ₁ j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, hM.col_sum_eq_zero j, zero_mul]
  rw [Finset.sum_sub_distrib, hMsum, zero_sub, ← Finset.mul_sum, hπ.sum_eq_one, mul_one] at hsum
  linarith

/-- The comoving mean work rate `-v ⟨k x̃⟩ + ⟨k̇ x̃²⟩ / 2` equals `steadyDragWorkRate` whenever
`(μ₁, μ₂)` satisfies `SteadyFirstMomentEq` and `SteadySecondMomentEq`. -/
theorem comovingWorkRate_eq_steadyDragWorkRate {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M)
    {k : ι → ℝ} {D v : ℝ} {π μ₁ μ₂ : ι → ℝ} (hπ : IsStationaryDist M π)
    (h1 : SteadyFirstMomentEq M k v π μ₁) (h2 : SteadySecondMomentEq M k D v π μ₁ μ₂) :
    -v * (∑ i, k i * μ₁ i) + (1 / 2 : ℝ) * ∑ i, ∑ j, (k i - k j) * M i j * μ₂ j =
      steadyDragWorkRate k D v π μ₁ μ₂ := by
  have hforce := sum_stiffness_mul_mu1_eq_neg_vel hM hπ h1
  have hjump : ∑ i, ∑ j, (k i - k j) * M i j * μ₂ j = ∑ i, k i * ∑ j, M i j * μ₂ j := by
    rw [Finset.sum_comm]
    trans ∑ j, ∑ i, k i * M i j * μ₂ j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : ∑ i, (k i - k j) * M i j * μ₂ j =
          (∑ i, k i * M i j * μ₂ j) - (k j * μ₂ j) * ∑ i, M i j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub, hM.col_sum_eq_zero j]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hhalf : (1 / 2 : ℝ) * ∑ i, k i * ∑ j, M i j * μ₂ j =
      ∑ i, k i * (k i * μ₂ i + v * μ₁ i - D * π i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := steadySecondMomentEq_iff.mp h2 i
    linear_combination k i * hi
  rw [hforce, hjump, hhalf, steadyDragWorkRate_def, meanStiffness_def]
  have hsplit : ∑ i, k i * (k i * μ₂ i + v * μ₁ i - D * π i) =
      (∑ i, k i * (k i * μ₂ i + v * μ₁ i)) - D * ∑ i, k i * π i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]; ring

/-- Static-trap benchmark: when all modes share the same stiffness `k_i ≡ k₀`, controller-induced
excess dissipation vanishes and `steadyDragWorkRate` reduces to the Stokes drag rate `v²`. -/
theorem steadyDragWorkRate_const_stiffness {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M)
    (k₀ : ℝ) {D v : ℝ} {π μ₁ μ₂ : ι → ℝ} (hπ : IsStationaryDist M π)
    (h2 : SteadySecondMomentEq M (fun _ ↦ k₀) D v π μ₁ μ₂) :
    steadyDragWorkRate (fun _ ↦ k₀) D v π μ₁ μ₂ = v ^ 2 := by
  have hsum2 : ∑ i, ((∑ j, M i j * μ₂ j) / 2 - k₀ * μ₂ i) = ∑ i, (v * μ₁ i - D * π i) :=
    Finset.sum_congr rfl fun i _ ↦ steadySecondMomentEq_iff.mp h2 i
  have hMsum : ∑ i, (∑ j, M i j * μ₂ j) / 2 = 0 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have h0 : ∑ j, ∑ i, M i j * μ₂ j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.sum_mul, hM.col_sum_eq_zero j, zero_mul]
    rw [h0, zero_div]
  rw [Finset.sum_sub_distrib, hMsum, zero_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hπ.sum_eq_one, mul_one] at hsum2
  rw [steadyDragWorkRate_def, meanStiffness_const k₀ hπ.sum_eq_one]
  have hrew : ∑ i, k₀ * (k₀ * μ₂ i + v * μ₁ i) =
      k₀ * (k₀ * (∑ i, μ₂ i) + v * (∑ i, μ₁ i)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrew, show k₀ * (∑ i, μ₂ i) + v * (∑ i, μ₁ i) = D by linarith]; ring

/-- Explicit stationary comoving moments for a static trap `k_i ≡ k₀ > 0`, realizing the
Stokes drag benchmark `steadyDragWorkRate = v²`. -/
theorem staticTrap_steadyMomentEqs_and_workRate {M : Matrix ι ι ℝ} (hM : IsMasterRateMatrix M)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (D v : ℝ) {π : ι → ℝ} (hπ : IsStationaryDist M π) :
    let μ₁ := fun i ↦ -(v / k₀) * π i
    let μ₂ := fun i ↦ (v ^ 2 / k₀ ^ 2 + D / k₀) * π i
    SteadyFirstMomentEq M (fun _ ↦ k₀) v π μ₁ ∧
      SteadySecondMomentEq M (fun _ ↦ k₀) D v π μ₁ μ₂ ∧
      steadyDragWorkRate (fun _ ↦ k₀) D v π μ₁ μ₂ = v ^ 2 := by
  dsimp only
  have hMπ : ∀ (c : ℝ) (i : ι), ∑ j, M i j * (c * π j) = 0 := fun c i ↦ by
    have h1 : ∑ j, M i j * (c * π j) = c * ∑ j, M i j * π j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hπ.sum_mul_eq_zero i, mul_zero]
  have h1 : SteadyFirstMomentEq M (fun _ ↦ k₀) v π (fun i ↦ -(v / k₀) * π i) :=
    steadyFirstMomentEq_iff.mpr fun i ↦ by rw [hMπ]; field_simp [hk₀.ne']; ring
  have h2 : SteadySecondMomentEq M (fun _ ↦ k₀) D v π (fun i ↦ -(v / k₀) * π i)
      (fun i ↦ (v ^ 2 / k₀ ^ 2 + D / k₀) * π i) :=
    steadySecondMomentEq_iff.mpr fun i ↦ by rw [hMπ]; field_simp [hk₀.ne']; ring
  exact ⟨h1, h2, steadyDragWorkRate_const_stiffness hM k₀ hπ h2⟩

end ComovingFP

/-! ### Symmetric two-state intermittent trap -/

/-- Closed-form stationary first comoving moment vector `μ₁` of the symmetric two-state
intermittent trap with stiffnesses `![0, κ]` and switching rate `r`. -/
noncomputable def intermittentSteadyMu1 (κ r v : ℝ) : Fin 2 → ℝ :=
  ![-(v * (κ + 2 * r) / (2 * κ * r)), -(v / κ)]

lemma intermittentSteadyMu1_def (κ r v : ℝ) :
    intermittentSteadyMu1 κ r v = ![-(v * (κ + 2 * r) / (2 * κ * r)), -(v / κ)] := by rfl

@[simp]
lemma intermittentSteadyMu1_zero (κ r v : ℝ) :
    intermittentSteadyMu1 κ r v 0 = -(v * (κ + 2 * r) / (2 * κ * r)) := by rfl

@[simp]
lemma intermittentSteadyMu1_one (κ r v : ℝ) :
    intermittentSteadyMu1 κ r v 1 = -(v / κ) := by rfl

/-- Closed-form stationary second comoving moment vector `μ₂` of the symmetric two-state
intermittent trap with stiffnesses `![0, κ]` and switching rate `r`. -/
noncomputable def intermittentSteadyMu2 (D κ r v : ℝ) : Fin 2 → ℝ :=
  ![D * (κ + r) / (κ * r) + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r) +
      (κ + 2 * r) * v ^ 2 / (κ * r ^ 2),
    D / κ + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r)]

lemma intermittentSteadyMu2_def (D κ r v : ℝ) :
    intermittentSteadyMu2 D κ r v =
      ![D * (κ + r) / (κ * r) + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r) +
          (κ + 2 * r) * v ^ 2 / (κ * r ^ 2),
        D / κ + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r)] := by rfl

@[simp]
lemma intermittentSteadyMu2_zero (D κ r v : ℝ) :
    intermittentSteadyMu2 D κ r v 0 =
      D * (κ + r) / (κ * r) + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r) +
        (κ + 2 * r) * v ^ 2 / (κ * r ^ 2) := by rfl

@[simp]
lemma intermittentSteadyMu2_one (D κ r v : ℝ) :
    intermittentSteadyMu2 D κ r v 1 =
      D / κ + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r) := by rfl

/-- Unique solvability of `SteadyFirstMomentEq` for the symmetric intermittent trap when
`0 < κ` and `0 < r`. -/
theorem steadyFirstMomentEq_intermittent_iff {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (v : ℝ) (μ₁ : Fin 2 → ℝ) :
    SteadyFirstMomentEq (intermittentRateMatrix r r) (intermittentStiffness κ) v
      uniformDistFinTwo μ₁ ↔ μ₁ = intermittentSteadyMu1 κ r v := by
  constructor
  · intro h1
    have h0 := steadyFirstMomentEq_iff.mp h1 0
    have h1' := steadyFirstMomentEq_iff.mp h1 1
    simp only [Fin.sum_univ_two, intermittentRateMatrix_zero_zero,
      intermittentRateMatrix_zero_one, intermittentRateMatrix_one_zero,
      intermittentRateMatrix_one_one, intermittentStiffness_zero,
      intermittentStiffness_one, uniformDistFinTwo_apply] at h0 h1'
    have hsum : -κ * μ₁ 1 = v := by linarith
    have hμ1 : μ₁ 1 = -(v / κ) := by field_simp [hκ.ne']; linarith
    have hμ0 : μ₁ 0 = -(v * (κ + 2 * r) / (2 * κ * r)) := by
      have hr0 : r * μ₁ 0 = r * μ₁ 1 - v / 2 := by linarith
      rw [hμ1] at hr0; field_simp [hκ.ne', hr.ne'] at hr0 ⊢; linarith
    ext i; fin_cases i
    · simpa using hμ0
    · simpa using hμ1
  · rintro rfl
    rw [steadyFirstMomentEq_iff]; intro i; fin_cases i <;>
      · simp [Fin.sum_univ_two]; field_simp [hκ.ne', hr.ne']; ring

/-- Unique solvability of the coupled stationary moment system
`SteadyFirstMomentEq ∧ SteadySecondMomentEq` for the symmetric intermittent trap when
`0 < κ` and `0 < r`. -/
theorem steadyMomentEqs_intermittent_iff {D κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (v : ℝ) (μ₁ μ₂ : Fin 2 → ℝ) :
    (SteadyFirstMomentEq (intermittentRateMatrix r r) (intermittentStiffness κ) v
        uniformDistFinTwo μ₁ ∧
      SteadySecondMomentEq (intermittentRateMatrix r r) (intermittentStiffness κ) D v
        uniformDistFinTwo μ₁ μ₂) ↔
      (μ₁ = intermittentSteadyMu1 κ r v ∧ μ₂ = intermittentSteadyMu2 D κ r v) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hμ₁ : μ₁ = intermittentSteadyMu1 κ r v :=
      (steadyFirstMomentEq_intermittent_iff hκ hr v μ₁).mp h1
    subst hμ₁
    have h20 := steadySecondMomentEq_iff.mp h2 0
    have h21 := steadySecondMomentEq_iff.mp h2 1
    simp only [Fin.sum_univ_two, intermittentRateMatrix_zero_zero,
      intermittentRateMatrix_zero_one, intermittentRateMatrix_one_zero,
      intermittentRateMatrix_one_one, intermittentStiffness_zero,
      intermittentStiffness_one, uniformDistFinTwo_apply,
      intermittentSteadyMu1_zero, intermittentSteadyMu1_one] at h20 h21
    have hsum : -κ * μ₂ 1 =
        v * -(v * (κ + 2 * r) / (2 * κ * r)) + v * -(v / κ) - D := by linarith
    have hμ21 : μ₂ 1 = D / κ + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r) := by
      field_simp [hκ.ne', hr.ne'] at hsum ⊢; linarith
    have hμ20 : μ₂ 0 = D * (κ + r) / (κ * r) + (κ + 4 * r) * v ^ 2 / (2 * κ ^ 2 * r) +
        (κ + 2 * r) * v ^ 2 / (κ * r ^ 2) := by
      have hr0 : r * μ₂ 0 = r * μ₂ 1 + D + 2 * v * (v * (κ + 2 * r) / (2 * κ * r)) := by
        linarith
      rw [hμ21] at hr0; field_simp [hκ.ne', hr.ne'] at hr0 ⊢; linarith
    refine ⟨rfl, ?_⟩
    ext i; fin_cases i
    · simpa using hμ20
    · simpa using hμ21
  · rintro ⟨rfl, rfl⟩
    refine ⟨(steadyFirstMomentEq_intermittent_iff hκ hr v _).mpr rfl, ?_⟩
    rw [steadySecondMomentEq_iff]; intro i; fin_cases i <;>
      · simp [Fin.sum_univ_two]; field_simp [hκ.ne', hr.ne']; ring

/-- Stationary work rate `D κ / 2 + (κ + 4 r) v² / (2 r)` of the symmetric intermittent trap
at constant dragging speed `v`. -/
theorem steadyDragWorkRate_intermittent_symm {D κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (v : ℝ) {μ₁ μ₂ : Fin 2 → ℝ}
    (h1 : SteadyFirstMomentEq (intermittentRateMatrix r r) (intermittentStiffness κ) v
      uniformDistFinTwo μ₁)
    (h2 : SteadySecondMomentEq (intermittentRateMatrix r r) (intermittentStiffness κ) D v
      uniformDistFinTwo μ₁ μ₂) :
    steadyDragWorkRate (intermittentStiffness κ) D v uniformDistFinTwo μ₁ μ₂ =
      D * κ / 2 + (κ + 4 * r) * v ^ 2 / (2 * r) := by
  obtain ⟨rfl, rfl⟩ := (steadyMomentEqs_intermittent_iff hκ hr v μ₁ μ₂).mp ⟨h1, h2⟩
  rw [steadyDragWorkRate_def, meanStiffness_intermittent_symm]
  simp only [Fin.sum_univ_two, intermittentStiffness_zero, intermittentStiffness_one,
    intermittentSteadyMu1_one, intermittentSteadyMu2_one, zero_mul, zero_add]
  field_simp [hκ.ne', hr.ne']; ring

/-- Dissipated work per unit distance `(D κ / 2 + (κ + 4 r) v² / (2 r)) / v` for steady
dragging of a symmetric intermittent trap at velocity `v > 0`. -/
noncomputable def intermittentWorkPerUnitDist (D κ r v : ℝ) : ℝ :=
  (D * κ / 2 + (κ + 4 * r) * v ^ 2 / (2 * r)) / v

lemma intermittentWorkPerUnitDist_def (D κ r v : ℝ) :
    intermittentWorkPerUnitDist D κ r v =
      (D * κ / 2 + (κ + 4 * r) * v ^ 2 / (2 * r)) / v := by rfl

@[simp]
lemma intermittentWorkPerUnitDist_apply (D κ r v : ℝ) :
    intermittentWorkPerUnitDist D κ r v =
      (D * κ / 2 + (κ + 4 * r) * v ^ 2 / (2 * r)) / v := by rfl

/-- Optimal steady-dragging speed `v* = √(D κ r / (κ + 4 r))` minimizing the dissipated work
per unit distance of the symmetric intermittent trap. -/
noncomputable def optimalDraggingSpeed (D κ r : ℝ) : ℝ :=
  Real.sqrt (D * κ * r / (κ + 4 * r))

lemma optimalDraggingSpeed_def (D κ r : ℝ) :
    optimalDraggingSpeed D κ r = Real.sqrt (D * κ * r / (κ + 4 * r)) := by rfl

/-- Positivity of the characteristic optimal dragging speed `optimalDraggingSpeed D κ r` when
`D > 0`, `κ > 0`, and `r > 0`. -/
theorem optimalDraggingSpeed_pos {D κ r : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hr : 0 < r) :
    0 < optimalDraggingSpeed D κ r := by
  rw [optimalDraggingSpeed_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- The work per unit distance diverges to `+∞` as the dragging speed `v → 0⁺`. -/
theorem tendsto_intermittentWorkPerUnitDist_nhdsGT_zero {D κ r : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (hr : 0 < r) :
    Tendsto (intermittentWorkPerUnitDist D κ r) (𝓝[>] 0) atTop := by
  have hdom : Tendsto (fun v : ℝ ↦ (D * κ / 2) * v⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hdom
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  rw [intermittentWorkPerUnitDist_apply, add_div, div_eq_mul_inv (D * κ / 2) v]
  have hnn : 0 ≤ ((κ + 4 * r) * v ^ 2 / (2 * r)) / v := by positivity
  linarith

/-- The work per unit distance diverges to `+∞` as the dragging speed `v → +∞`. -/
theorem tendsto_intermittentWorkPerUnitDist_atTop {D κ r : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (hr : 0 < r) :
    Tendsto (intermittentWorkPerUnitDist D κ r) atTop atTop := by
  have hdom : Tendsto (fun v : ℝ ↦ ((κ + 4 * r) / (2 * r)) * v) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine Filter.tendsto_atTop_mono' atTop ?_ hdom
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
  have h1 : 0 ≤ (D * κ / 2) / v := by positivity
  have h2 : intermittentWorkPerUnitDist D κ r v =
      (D * κ / 2) / v + ((κ + 4 * r) / (2 * r)) * v := by
    rw [intermittentWorkPerUnitDist_apply]; field_simp [hr.ne', hv.ne']
  linarith

/-- Exact square-completion identity for `intermittentWorkPerUnitDist` around
`optimalDraggingSpeed`. -/
theorem intermittentWorkPerUnitDist_sub_optimal {D κ r v : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (hr : 0 < r) (hv : 0 < v) :
    intermittentWorkPerUnitDist D κ r v -
        intermittentWorkPerUnitDist D κ r (optimalDraggingSpeed D κ r) =
      ((κ + 4 * r) / (2 * r)) * (v - optimalDraggingSpeed D κ r) ^ 2 / v := by
  have hvstar_pos : 0 < optimalDraggingSpeed D κ r := optimalDraggingSpeed_pos hD hκ hr
  have hvstar_sq : (optimalDraggingSpeed D κ r) ^ 2 = D * κ * r / (κ + 4 * r) := by
    rw [optimalDraggingSpeed_def, Real.sq_sqrt (by positivity)]
  have hden : κ + 4 * r ≠ 0 := by positivity
  rw [intermittentWorkPerUnitDist_apply, intermittentWorkPerUnitDist_apply]
  field_simp [hr.ne', hv.ne', hvstar_pos.ne']
  have hkey : D * κ * r = (κ + 4 * r) * (optimalDraggingSpeed D κ r) ^ 2 := by
    rw [hvstar_sq]; field_simp [hden]
  linear_combination -(v - optimalDraggingSpeed D κ r) * hkey

/-- Global minimization and strict uniqueness of `optimalDraggingSpeed` for
`intermittentWorkPerUnitDist` on `Set.Ioi 0`. -/
theorem intermittentWorkPerUnitDist_min_iff {D κ r v : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (hr : 0 < r) (hv : 0 < v) :
    intermittentWorkPerUnitDist D κ r (optimalDraggingSpeed D κ r) ≤
        intermittentWorkPerUnitDist D κ r v ∧
      (intermittentWorkPerUnitDist D κ r v =
        intermittentWorkPerUnitDist D κ r (optimalDraggingSpeed D κ r) ↔
        v = optimalDraggingSpeed D κ r) := by
  have hdiff := intermittentWorkPerUnitDist_sub_optimal hD hκ hr hv
  have hB : 0 < (κ + 4 * r) / (2 * r) := by positivity
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ((κ + 4 * r) / (2 * r)) * (v - optimalDraggingSpeed D κ r) ^ 2 / v := by
      positivity
    linarith
  · constructor
    · intro heq
      have h0 : ((κ + 4 * r) / (2 * r)) * (v - optimalDraggingSpeed D κ r) ^ 2 / v = 0 := by
        linarith
      have hmul : ((κ + 4 * r) / (2 * r)) * (v - optimalDraggingSpeed D κ r) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hv.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hB.ne'))
    · rintro rfl; rfl

/-- Fast-switching limit `r → +∞` of the symmetric intermittent trap: the steady-dragging work
rate converges to `D κ / 2 + 2 v²`, while the total comoving moments approach those of a static
trap of mean stiffness `κ / 2`. -/
theorem tendsto_steadyDragWorkRate_intermittent_atTop (D κ v : ℝ) (hκ : 0 < κ) :
    Tendsto (fun r : ℝ ↦ D * κ / 2 + (κ + 4 * r) * v ^ 2 / (2 * r))
        atTop (𝓝 (D * κ / 2 + 2 * v ^ 2)) ∧
      Tendsto (fun r : ℝ ↦ ∑ i, intermittentSteadyMu1 κ r v i) atTop (𝓝 (-(v / (κ / 2)))) ∧
      Tendsto (fun r : ℝ ↦ ∑ i, intermittentSteadyMu2 D κ r v i)
        atTop (𝓝 (v ^ 2 / (κ / 2) ^ 2 + D / (κ / 2))) := by
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun r : ℝ ↦ r⁻¹ * r⁻¹) atTop (𝓝 0) := by simpa using hinv.mul hinv
  refine ⟨?_, ?_, ?_⟩
  · refine Tendsto.congr' (f₁ := fun r : ℝ ↦
        (D * κ / 2 + 2 * v ^ 2) + (κ * v ^ 2 / 2) * r⁻¹) ?_
      (by simpa using tendsto_const_nhds.add (hinv.const_mul (κ * v ^ 2 / 2)))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp [hr.ne']; ring
  · refine Tendsto.congr' (f₁ := fun r : ℝ ↦ -(v / (κ / 2)) + (-(v / 2)) * r⁻¹) ?_
      (by simpa using tendsto_const_nhds.add (hinv.const_mul (-(v / 2))))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Fin.sum_univ_two, intermittentSteadyMu1_zero, intermittentSteadyMu1_one]
    field_simp [hκ.ne', hr.ne']; ring
  · refine Tendsto.congr' (f₁ := fun r : ℝ ↦ (v ^ 2 / (κ / 2) ^ 2 + D / (κ / 2)) +
        (D + (κ + 2 * κ) * v ^ 2 / κ ^ 2) * r⁻¹ + v ^ 2 * (r⁻¹ * r⁻¹)) ?_
      (by simpa using (tendsto_const_nhds.add
        (hinv.const_mul (D + (κ + 2 * κ) * v ^ 2 / κ ^ 2))).add (hinv2.const_mul (v ^ 2)))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Fin.sum_univ_two, intermittentSteadyMu2_zero, intermittentSteadyMu2_one]
    field_simp [hκ.ne', hr.ne']; ring

/-- Anomalous fast-switching dissipation: for `0 < D` and `0 < κ`, the fast-switching work-rate
limit `D κ / 2 + 2 v²` strictly exceeds the static-trap drag rate `v²` at every velocity `v`,
and remains strictly positive (`D κ / 2 > 0`) even at rest (`v = 0`). -/
theorem anomalousDissipation_intermittent_fastSwitching {D κ : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (v : ℝ) :
    v ^ 2 < D * κ / 2 + 2 * v ^ 2 ∧ 0 < D * κ / 2 :=
  ⟨by nlinarith [sq_nonneg v, mul_pos hD hκ], by positivity⟩

end Papers.arxiv_2605_06424
