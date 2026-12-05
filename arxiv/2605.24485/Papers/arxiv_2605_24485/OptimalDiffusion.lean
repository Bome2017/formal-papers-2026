/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.ControlledDiffusionDefs
public import Papers.arxiv_2605_24485.DoobKernel
public import Papers.arxiv_2605_24485.HJBAndVerification
public import Papers.arxiv_2605_24485.PathSpaceControl
public import Papers.arxiv_2605_24485.ThreeForms

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Optimal Feedback Controlled Diffusion, Energy Dissipation, and Girsanov Brownian Law

Constructs the optimal controlled diffusion `(X^*, B̃, Q^*)` on `CanonWienerSpace d` realizing the
Markov feedback `u_λ^*(s, x) = 2β ∇ log h_λ(s, x)` from `Theorem \ref{main_value}` and
`Lemma \ref{kernel_lemma}` of Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift
optimizer for non-convex optimization* (`arXiv:2605.24485`), using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib` and `TauCeti`.

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `optProcess`, `optRadonNikodym`, `optWienerMeasure`, `optControl`, `optBrownian`: canonical
  optimal process `X^*`, terminal Gibbs Radon–Nikodym weight `D`, tilted Wiener measure `Q^*`,
  Markov feedback control `u^*`, and Girsanov-shifted Brownian motion `B̃`.
* `isProbabilityMeasure_optWienerMeasure`, `optWienerMeasure_absolutelyContinuous`,
  `canonWienerMeasure_absolutelyContinuous_optWienerMeasure`, `map_optProcess_optWienerMeasure`,
  `integrable_f_optProcess_optWienerMeasure`, `integral_log_optRadonNikodym`: measure equivalence,
  Doob marginal laws, terminal objective integrability, and log-density identity.
* `integrable_optControl_norm_sq`, `integrable_optControl_coord_sq`,
  `finiteHorizonCost_optProcess_le`: exact 1D-calculus entropy-dissipation bound yielding `L²`
  control energy integrability and `J^λ_{t₀,x}(u^*) ≤ V_λ(t₀, x)`.
* `isIndepFilteredBrownian_optBrownian`, `isAdmissibleControlledDiffusion_optProcess`,
  `exists_optimal_controlled_diffusion_le`: elementary discrete-grid characteristic-function proof
  of the Brownian law of `B̃` under `Q^*`, admissibility, and main attainment upper bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace

/-! ### 1. Canonical Optimal Process, Reweighted Measure `Q*`, and Doob Marginals -/

section OptimalMeasure

variable {d : ℕ}

/-- Canonical trajectory `X^*_s(ω) = x + √(2β) B_{(s - t₀)₊}(ω)` on `CanonWienerSpace d`. -/
def optProcess (β : ℝ) (t₀ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (ω : CanonWienerSpace d) : EuclideanSpace ℝ (Fin d) :=
  x + √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ canonBrownian i (Real.toNNReal (s - (t₀ : ℝ))) ω)

/-- Pointwise evaluation of `optProcess`. -/
@[simp]
theorem optProcess_apply (β : ℝ) (t₀ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (ω : CanonWienerSpace d) :
    optProcess β t₀ x s ω =
      x + √(2 * β) •
        WithLp.toLp 2 (fun i : Fin d ↦ canonBrownian i (Real.toNNReal (s - (t₀ : ℝ))) ω) := by
  delta optProcess; rfl

/-- Shifted time evaluation of `optProcess` at `s = t₀ + r` (`r : ℝ≥0`). -/
theorem optProcess_add (β : ℝ) (t₀ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0)
    (ω : CanonWienerSpace d) :
    optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω =
      x + √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ canonBrownian i r ω) := by
  simp [optProcess_apply]

/-- Terminal Gibbs Radon–Nikodym weight `π_λ(X^*_{T₀}(ω)) / h_λ(t₀, x)` for `t₀ < T₀` (and `1`
when `T₀ ≤ t₀`). -/
def optRadonNikodym (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (ω : CanonWienerSpace d) : ℝ :=
  if t₀ < T₀ then
    gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω) /
      hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x
  else 1

/-- Definitional unfolding of `optRadonNikodym`. -/
theorem optRadonNikodym_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (ω : CanonWienerSpace d) :
    optRadonNikodym f β lam t₀ T₀ x ω =
      if t₀ < T₀ then
        gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω) /
          hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x
      else 1 := by
  delta optRadonNikodym; rfl

/-- `optRadonNikodym` on `t₀ < T₀`. -/
theorem optRadonNikodym_of_lt (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) {t₀ T₀ : ℝ≥0}
    (htT : t₀ < T₀) (x : EuclideanSpace ℝ (Fin d)) (ω : CanonWienerSpace d) :
    optRadonNikodym f β lam t₀ T₀ x ω =
      gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω) /
        hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x := by
  rw [optRadonNikodym_def, ite_eq_left_iff.mpr fun h ↦ absurd htT h]

/-- Reweighted Wiener measure `Q^* = D · P` on `CanonWienerSpace d`. -/
def optWienerMeasure (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (CanonWienerSpace d) :=
  (canonWienerMeasure d).withDensity fun ω ↦ ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)

/-- Definitional unfolding of `optWienerMeasure`. -/
theorem optWienerMeasure_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    optWienerMeasure f β lam t₀ T₀ x =
      (canonWienerMeasure d).withDensity fun ω ↦
        ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω) := by
  delta optWienerMeasure; rfl

/-- Markov feedback control `u^*(s, ω) = u_λ^*(s, X^*_s(ω))` on `[0, T₀)` and `0` for `s ≥ T₀`. -/
def optControl (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (ω : CanonWienerSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  if s < (T₀ : ℝ) then optimalDrift f (T₀ : ℝ) β lam s (optProcess β t₀ x s ω) else 0

/-- Pointwise evaluation of `optControl`. -/
@[simp]
theorem optControl_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (ω : CanonWienerSpace d) :
    optControl f β lam t₀ T₀ x s ω =
      if s < (T₀ : ℝ) then optimalDrift f (T₀ : ℝ) β lam s (optProcess β t₀ x s ω) else 0 := by
  delta optControl; rfl

/-- Girsanov-shifted Brownian motion
`B̃^i_r(ω) = B^i_r(ω) - (1 / √(2β)) ∫_0^{min r (T₀ - t₀)} u^{*,i}_{t₀ + s}(ω) ds`. -/
def optBrownian (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (r : ℝ≥0) (ω : CanonWienerSpace d) : ℝ :=
  canonBrownian i r ω -
    (1 / √(2 * β)) *
      ∫ s in Set.Ioc (0 : ℝ≥0) (min r (T₀ - t₀)),
        (if s < T₀ - t₀ then
          optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
            (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i
        else 0) ∂TauCeti.nnvolume

/-- Pointwise evaluation of `optBrownian`. -/
@[simp]
theorem optBrownian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (r : ℝ≥0) (ω : CanonWienerSpace d) :
    optBrownian f β lam t₀ T₀ x i r ω =
      canonBrownian i r ω -
        (1 / √(2 * β)) *
          ∫ s in Set.Ioc (0 : ℝ≥0) (min r (T₀ - t₀)),
            (if s < T₀ - t₀ then
              optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
                (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i
            else 0) ∂TauCeti.nnvolume := by
  delta optBrownian; rfl

/-- Measurability of `optProcess β t₀ x s` for any fixed time `s`. -/
theorem measurable_optProcess (β : ℝ) (t₀ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Measurable (optProcess β t₀ x s) := by
  have hB : Measurable (fun ω : CanonWienerSpace d ↦ fun i : Fin d ↦
      canonBrownian i (Real.toNNReal (s - (t₀ : ℝ))) ω) :=
    Measurable.of_eval fun i ↦ measurable_canonBrownian i _
  have hEq : optProcess β t₀ x s = fun ω ↦ x + √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦
      canonBrownian i (Real.toNNReal (s - (t₀ : ℝ))) ω) := funext (optProcess_apply β t₀ x s)
  rw [hEq]
  exact measurable_const.add
    (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hB).const_smul (√(2 * β)))

private lemma optProcess_eq_evalPath_wienerPathMap (β : ℝ) {t₀ T₀ : ℝ≥0}
    (x : EuclideanSpace ℝ (Fin d)) (s : Set.Icc (t₀ : ℝ) (T₀ : ℝ)) (ω : CanonWienerSpace d) :
    optProcess β t₀ x s.1 ω = evalPath s (wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x ω) := by
  simp only [optProcess_apply, evalPath_apply, wienerPathMap_apply]
  congr 3; ext i; congr 1; ext; exact Real.coe_toNNReal _ (sub_nonneg.2 s.2.1)

private lemma optRadonNikodym_eq_optPathDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ < T₀)
    (x : EuclideanSpace ℝ (Fin d)) (ω : CanonWienerSpace d) :
    optRadonNikodym f β lam t₀ T₀ x ω =
      optPathDensity f (T₀ : ℝ) β lam (t₀ : ℝ) (NNReal.coe_le_coe.2 htT.le) x
        (wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x ω) := by
  have ht' : (t₀ : ℝ) < (T₀ : ℝ) := NNReal.coe_lt_coe.2 htT
  rw [optRadonNikodym_of_lt f β lam htT,
    optPathDensity_eq_exp_div_mul_hLambda hf hT hβ hlam ht' x, gibbsDensity_def, div_div]
  have hterm : optProcess β t₀ x (T₀ : ℝ) ω =
      evalTerminal (NNReal.coe_le_coe.2 htT.le) (wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x ω) := by
    rw [evalTerminal_apply]
    simpa [evalPath_apply] using
      optProcess_eq_evalPath_wienerPathMap β x ⟨(T₀ : ℝ), NNReal.coe_le_coe.2 htT.le, le_rfl⟩ ω
  rw [hterm]

/-- Strict positivity of `optRadonNikodym`. -/
theorem optRadonNikodym_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (ω : CanonWienerSpace d) :
    0 < optRadonNikodym f β lam t₀ T₀ x ω := by
  rw [optRadonNikodym_def]; split_ifs with hlt
  · exact div_pos (gibbsDensity_pos hf hT hβ hlam _)
      (hLambda_pos hf hT hβ hlam (NNReal.coe_lt_coe.2 hlt) x)
  · exact zero_lt_one

/-- Measurability of `optRadonNikodym`. -/
theorem measurable_optRadonNikodym {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) (β lam : ℝ) (t₀ T₀ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (optRadonNikodym f β lam t₀ T₀ x) := by
  have hEq : optRadonNikodym f β lam t₀ T₀ x = fun ω ↦
      if t₀ < T₀ then
        gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x (T₀ : ℝ) ω) /
          hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x
      else 1 := funext (optRadonNikodym_def f β lam t₀ T₀ x)
  rw [hEq]; split_ifs
  · have hpi : Continuous (gibbsDensity f (T₀ : ℝ) β lam) :=
      (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _
    exact (hpi.measurable.comp (measurable_optProcess β t₀ x (T₀ : ℝ))).div_const _
  · exact measurable_const

/-- Pushforward of `optWienerMeasure` along `wienerPathMap` equals `optPathLaw`. -/
theorem map_wienerPathMap_optWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ < T₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    (optWienerMeasure f β lam t₀ T₀ x).map (wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x) =
      optPathLaw f (T₀ : ℝ) β lam (t₀ : ℝ) (NNReal.coe_le_coe.2 htT.le) x := by
  have hΦ := measurable_wienerPathMap (d := d) (T₀ : ℝ) β (t₀ : ℝ) x
  have hρ_meas : Measurable (fun γ : C(Set.Icc (t₀ : ℝ) (T₀ : ℝ), EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (optPathDensity f (T₀ : ℝ) β lam (t₀ : ℝ)
        (NNReal.coe_le_coe.2 htT.le) x γ)) := by
    have hEq : (fun γ ↦ ENNReal.ofReal (optPathDensity f (T₀ : ℝ) β lam (t₀ : ℝ)
        (NNReal.coe_le_coe.2 htT.le) x γ)) = fun γ ↦ ENNReal.ofReal
          (Real.exp (-invTemp (T₀ : ℝ) β lam *
              f (evalTerminal (NNReal.coe_le_coe.2 htT.le) γ)) /
            ∫ γ', Real.exp (-invTemp (T₀ : ℝ) β lam *
              f (evalTerminal (NNReal.coe_le_coe.2 htT.le) γ'))
              ∂(pathWienerMeasure (T₀ : ℝ) β (t₀ : ℝ) x)) :=
      funext fun γ ↦ congrArg ENNReal.ofReal (optPathDensity_def _ _ _ _ _ _ _ γ)
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul (hf.contDiff.continuous.comp
        (continuous_evalTerminal _)))).div_const _).measurable
  ext E hE
  rw [Measure.map_apply hΦ hE, optWienerMeasure_def, withDensity_apply _ (hΦ hE),
    ← lintegral_indicator (hΦ hE), optPathLaw_def, withDensity_apply _ hE, ← lintegral_indicator hE,
    pathWienerMeasure_def, lintegral_map (hρ_meas.indicator hE) hΦ]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x ω ∈ E
  · have hω' : ω ∈ wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x ⁻¹' E := hω
    rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω,
      optRadonNikodym_eq_optPathDensity hf hT hβ hlam htT x ω]
  · have hω' : ω ∉ wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x ⁻¹' E := hω
    rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]

/-- `optWienerMeasure` is a probability measure on `CanonWienerSpace d`. -/
theorem isProbabilityMeasure_optWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} (t₀ : ℝ≥0) {T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (optWienerMeasure f β lam t₀ T₀ x) := by
  by_cases htT : t₀ < T₀
  · refine ⟨?_⟩
    have hΦ := measurable_wienerPathMap (d := d) (T₀ : ℝ) β (t₀ : ℝ) x
    have hprob := isProbabilityMeasure_optPathLaw hf hT hβ hlam (NNReal.coe_le_coe.2 htT.le) x
    have h1 : (optWienerMeasure f β lam t₀ T₀ x).map (wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x)
        Set.univ = 1 := by
      rw [map_wienerPathMap_optWienerMeasure hf hT hβ hlam htT x, hprob.measure_univ]
    rwa [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ] at h1
  · have hEq : optWienerMeasure f β lam t₀ T₀ x = canonWienerMeasure d := by
      rw [optWienerMeasure_def]
      have : (fun ω ↦ ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)) =
          (1 : CanonWienerSpace d → ℝ≥0∞) := by
        ext ω; simp [optRadonNikodym_def, htT]
      rw [this, withDensity_one]
    rw [hEq]; exact isProbabilityMeasure_canonWienerMeasure d

/-- `optWienerMeasure` is absolutely continuous with respect to `canonWienerMeasure d`. -/
theorem optWienerMeasure_absolutelyContinuous (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β lam : ℝ) (t₀ T₀ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    optWienerMeasure f β lam t₀ T₀ x ≪ canonWienerMeasure d := by
  rw [optWienerMeasure_def]; exact withDensity_absolutelyContinuous _ _

/-- `canonWienerMeasure d` is absolutely continuous with respect to `optWienerMeasure`. -/
theorem canonWienerMeasure_absolutelyContinuous_optWienerMeasure
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f) {β lam : ℝ} (t₀ : ℝ≥0) {T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    canonWienerMeasure d ≪ optWienerMeasure f β lam t₀ T₀ x := by
  rw [optWienerMeasure_def]
  exact withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp (measurable_optRadonNikodym hf β lam t₀ T₀ x)).aemeasurable
    (ae_of_all _ fun ω ↦ (ENNReal.ofReal_pos.2 (optRadonNikodym_pos hf hT hβ hlam x ω)).ne')

/-- For `(t₀ : ℝ) < s ≤ (T₀ : ℝ)`, the marginal law of `optProcess β t₀ x s` under
`optWienerMeasure` equals `doobMeasure f (T₀ : ℝ) β lam (t₀ : ℝ) x s`. -/
theorem map_optProcess_optWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hts : (t₀ : ℝ) < s) (hsT : s ≤ (T₀ : ℝ)) :
    (optWienerMeasure f β lam t₀ T₀ x).map (optProcess β t₀ x s) =
      doobMeasure f (T₀ : ℝ) β lam (t₀ : ℝ) x s := by
  have htT : t₀ < T₀ := NNReal.coe_lt_coe.1 (hts.trans_le hsT)
  let sI : Set.Icc (t₀ : ℝ) (T₀ : ℝ) := ⟨s, hts.le, hsT⟩
  have hcomp : optProcess β t₀ x s = evalPath sI ∘ wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x :=
    funext fun ω ↦ optProcess_eq_evalPath_wienerPathMap β x sI ω
  rw [hcomp, ← Measure.map_map (measurable_evalPath sI)
      (measurable_wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x),
    map_wienerPathMap_optWienerMeasure hf hT hβ hlam htT x,
    map_evalPath_optPathLaw hf hT hβ hlam (NNReal.coe_lt_coe.2 htT) x sI hts]

/-- Terminal objective `ω ↦ f (optProcess β t₀ x (T₀ : ℝ) ω)` is integrable under
`optWienerMeasure`. -/
theorem integrable_f_optProcess_optWienerMeasure {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ ≤ T₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ f (optProcess β t₀ x (T₀ : ℝ) ω)) (optWienerMeasure f β lam t₀ T₀ x) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  rcases htT.eq_or_lt with rfl | hlt
  · have hconst : (fun ω : CanonWienerSpace d ↦ f (optProcess β t₀ x (t₀ : ℝ) ω)) = fun _ ↦ f x :=
      funext fun ω ↦ by
        have hz : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by ext i; simp
        simp [optProcess_apply, hz]
    rw [hconst]; exact integrable_const _
  · have hcomp : (fun ω ↦ f (optProcess β t₀ x (T₀ : ℝ) ω)) =
        (f ∘ evalTerminal (NNReal.coe_le_coe.2 hlt.le)) ∘
          wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x := funext fun ω ↦ by
      dsimp only [Function.comp_apply]
      congr 1; rw [evalTerminal_apply]
      simpa [evalPath_apply] using
        optProcess_eq_evalPath_wienerPathMap β x
          ⟨(T₀ : ℝ), NNReal.coe_le_coe.2 hlt.le, le_rfl⟩ ω
    rw [hcomp, ← integrable_map_measure
        (hf.contDiff.continuous.comp (continuous_evalTerminal _)).aestronglyMeasurable
        (measurable_wienerPathMap (T₀ : ℝ) β (t₀ : ℝ) x).aemeasurable,
      map_wienerPathMap_optWienerMeasure hf hT hβ hlam hlt x]
    exact integrable_evalTerminal_optPathLaw hf hT hβ hlam (NNReal.coe_lt_coe.2 hlt) x

/-- Exact log-density expectation identity under `optWienerMeasure` for `t₀ < T₀`:
`E_{Q^*}[log D] = α_λ (V_λ(t₀, x) - E_{Q^*}[f(X^*_{T₀})])`. -/
theorem integral_log_optRadonNikodym {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ < T₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω) ∂(optWienerMeasure f β lam t₀ T₀ x) =
      invTemp (T₀ : ℝ) β lam *
        (valueFun f (T₀ : ℝ) β lam (t₀ : ℝ) x -
          ∫ ω, f (optProcess β t₀ x (T₀ : ℝ) ω) ∂(optWienerMeasure f β lam t₀ T₀ x)) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  have ht' : (t₀ : ℝ) < (T₀ : ℝ) := NNReal.coe_lt_coe.2 htT
  have hM : partitionFunc f (T₀ : ℝ) β lam ≠ 0 := (partitionFunc_pos hf hT hβ hlam).ne'
  have hh : hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x ≠ 0 := (hLambda_pos hf hT hβ hlam ht' x).ne'
  have hpw : ∀ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω) =
      invTemp (T₀ : ℝ) β lam *
        (valueFun f (T₀ : ℝ) β lam (t₀ : ℝ) x - f (optProcess β t₀ x (T₀ : ℝ) ω)) := fun ω ↦ by
    rw [optRadonNikodym_of_lt f β lam htT, gibbsDensity_def,
      Real.log_div (div_pos (Real.exp_pos _) (partitionFunc_pos hf hT hβ hlam)).ne' hh,
      Real.log_div (Real.exp_pos _).ne' hM, Real.log_exp, valueFun_def, phiLambda_def, invTemp_def]
    field_simp [hT.ne', hβ.ne', hlam.ne']; ring
  simp_rw [hpw]
  rw [integral_const_mul,
    integral_sub (integrable_const _)
      (integrable_f_optProcess_optWienerMeasure hf hT hβ hlam htT.le x),
    integral_const, probReal_univ, one_smul]

end OptimalMeasure

/-! ### 2. Integration by Parts and 1D-Calculus Entropy-Dissipation Bound -/

section EntropyDissipation

variable {d : ℕ}

private lemma integral_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_int : Integrable F)
    (hDF_int : Integrable fun y ↦ ‖fderiv ℝ F y‖) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, fderiv ℝ F y v = 0 := by
  have hDF_cont : Continuous (fderiv ℝ F) := (hF_cd.fderiv_right (m := 0) le_rfl).continuous
  have h_ftc : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v = F (y + v) - F y := fun y ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ F (y + r • v)) (fderiv ℝ F (y + s • v) v) s := fun s _ ↦
      (hF_cd.differentiable one_ne_zero (y + s • v)).hasFDerivAt.comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const v).const_add y)
    have hint : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ F (y + s • v) v) volume 0 1 :=
      ((hDF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).intervalIntegrable 0 1
    simpa [one_smul, zero_smul,
      add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have h_prod_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F (p.2 + p.1 • v) v)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F (p.2 + p.1 • v) v) :=
      (hDF_cont.comp (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s ↦ ((hDF_int.norm.mul_const ‖v‖).comp_add_right (s • v)).mono'
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_norm]; exact (fderiv ℝ F (y + s • v)).le_opNorm v), ?_⟩
    have hconst : (fun s : ℝ ↦ ∫ y, ‖fderiv ℝ F (y + s • v) v‖) =
        fun _ ↦ ∫ y, ‖fderiv ℝ F y v‖ := funext fun s ↦
      integral_add_right_eq_self (fun y ↦ ‖fderiv ℝ F y v‖) (s • v)
    rw [hconst]; exact integrableOn_const measure_Ioc_lt_top.ne
  have h_fub : ∫ y, ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v =
      ∫ s in (0 : ℝ)..1, ∫ y, fderiv ℝ F (y + s • v) v := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_integral_swap h_prod_int).symm
  have h_lhs : ∫ y, ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v = 0 := by
    simp_rw [h_ftc]
    rw [integral_sub (hF_int.comp_add_right v) hF_int, integral_add_right_eq_self F v, sub_self]
  have h_rhs : ∫ s in (0 : ℝ)..1, ∫ y, fderiv ℝ F (y + s • v) v = ∫ y, fderiv ℝ F y v := by
    have hs_eq : ∀ s : ℝ, ∫ y, fderiv ℝ F (y + s • v) v = ∫ y, fderiv ℝ F y v :=
      fun s ↦ integral_add_right_eq_self (fun y ↦ fderiv ℝ F y v) (s • v)
    simp_rw [hs_eq]
    simp [intervalIntegral.integral_const]
  linarith

private lemma integrable_norm_iteratedFDeriv_diffHeatKernel_mul_quad {β r : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ m (fun z ↦ diffHeatKernel β r (z - x)) y‖ * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) (mul_pos hβ hr) m 2
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedFDeriv ℝ m (fun z ↦ diffHeatKernel β r (z - x)) y‖ * (1 + ‖y‖ ^ 2) :=
    (((contDiff_diffHeatKernel (d := d) (k := m) β r).comp
      (contDiff_id.sub contDiff_const)).iteratedFDeriv_right (m := 0) (by simp)).continuous.norm.mul
      (continuous_const.add (continuous_norm.pow 2))
  set A : ℝ := 2 * (1 + ‖x‖ ^ 2) * C
  refine (((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < 2 * (β * r))).comp_sub_right x).const_mul A).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hid : iteratedFDeriv ℝ m (fun z ↦ diffHeatKernel β r (z - x)) y =
      iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r (z - x)) =
        fun z ↦ TauCeti.heatKernel (β * r) (z - x) := funext fun z ↦ diffHeatKernel_def β r (z - x)
    rw [hfun, iteratedFDeriv_comp_sub]
  have hquad : 1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y - x‖) ^ 2 := by
    have htr : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    have hsq : ‖y‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      have : ‖y‖ ^ 2 ≤ (‖y - x‖ + ‖x‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖y - x‖ - ‖x‖)]
    nlinarith [norm_nonneg (y - x), sq_nonneg ‖x‖, sq_nonneg ‖y - x‖]
  rw [Real.norm_of_nonneg (by positivity), hid]
  calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x)‖ * (1 + ‖y‖ ^ 2)
      ≤ ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x)‖ *
          (2 * (1 + ‖x‖ ^ 2) * (1 + ‖y - x‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (norm_nonneg _)
    _ = 2 * (1 + ‖x‖ ^ 2) *
          ((1 + ‖y - x‖) ^ 2 * ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (β * r)) (y - x)‖) := by
        ring
    _ ≤ 2 * (1 + ‖x‖ ^ 2) * (C * TauCeti.heatKernel (2 * (β * r)) (y - x)) :=
        mul_le_mul_of_nonneg_left (hC (y - x)) (by positivity)
    _ = A * TauCeti.heatKernel (2 * (β * r)) (y - x) := by dsimp only [A]; ring

/-- Reusable integration-by-parts identity for the Laplacian against `diffHeatKernel β r (· - x)`:
if `g : ℝ^d → ℝ` is `C^2` with at most quadratic growth in `g`, `Dg`, `D²g`, then
`∫ Δ(G_r(· - x)) g = ∫ G_r(· - x) Δg`. -/
theorem integral_laplacian_diffHeatKernel_mul {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    {C : ℝ} (hC : 0 ≤ C)
    (hg0 : ∀ y, |g y| ≤ C * (1 + ‖y‖ ^ 2))
    (hg1 : ∀ y, ‖fderiv ℝ g y‖ ≤ C * (1 + ‖y‖ ^ 2))
    (hg2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C * (1 + ‖y‖ ^ 2)) :
    ∫ y, Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β r (z - x)) y * g y =
      ∫ y, diffHeatKernel β r (y - x) * Δ g y := by
  let K : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ diffHeatKernel β r (z - x)
  have hK_cd : ContDiff ℝ 3 K :=
    (contDiff_diffHeatKernel (d := d) (k := 3) β r).comp (contDiff_id.sub contDiff_const)
  have hK_int : ∀ m : ℕ, Integrable fun y ↦ ‖iteratedFDeriv ℝ m K y‖ * (1 + ‖y‖ ^ 2) :=
    integrable_norm_iteratedFDeriv_diffHeatKernel_mul_quad hβ hr x
  have hK0_int : Integrable fun y ↦ |K y| * (1 + ‖y‖ ^ 2) :=
    (hK_int 0).congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs])
  have hK1_int : Integrable fun y ↦ ‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2) :=
    (hK_int 1).congr (ae_of_all _ fun y ↦ by dsimp only; rw [norm_iteratedFDeriv_one])
  have hK2_int : Integrable fun y ↦ ‖fderiv ℝ (fderiv ℝ K) y‖ * (1 + ‖y‖ ^ 2) :=
    (hK_int 2).congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])
  have hcoord : ∀ i : Fin d,
      ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ K z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) * g y =
        ∫ y, K y * fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) := fun i ↦ by
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    let Ki : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ K z e
    let gi : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ g z e
    have hKi_cd : ContDiff ℝ 1 Ki :=
      (hK_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hgi_cd : ContDiff ℝ 1 gi :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hKi_fd : ∀ y, fderiv ℝ Ki y = (fderiv ℝ (fderiv ℝ K) y).flip e := fun y ↦ by
      have hd := ((hK_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)
      change fderiv ℝ (fun z ↦ fderiv ℝ K z e) y = _
      rw [hd.fderiv]; ext v; simp
    have hgi_fd : ∀ y, fderiv ℝ gi y = (fderiv ℝ (fderiv ℝ g) y).flip e := fun y ↦ by
      have hd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)
      change fderiv ℝ (fun z ↦ fderiv ℝ g z e) y = _
      rw [hd.fderiv]; ext v; simp
    have hF1_int : Integrable fun y ↦ Ki y * g y :=
      (hK1_int.const_mul C).mono'
        ((hKi_cd.continuous.mul hg.continuous).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Ki y| * |g y| ≤ (‖fderiv ℝ K y‖ * ‖e‖) * (C * (1 + ‖y‖ ^ 2)) :=
                mul_le_mul ((fderiv ℝ K y).le_opNorm e) (hg0 y) (abs_nonneg _) (by positivity)
            _ = C * (‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2)) := by rw [he_norm]; ring)
    have hF1_df : Integrable fun y ↦ ‖fderiv ℝ (fun z ↦ Ki z * g z) y‖ :=
      ((hK2_int.add hK1_int).const_mul C).mono'
        (((hKi_cd.mul (hg.of_le (by norm_num))).fderiv_right (m := 0) le_rfl).continuous.norm
          |>.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          change ‖fderiv ℝ (Ki * g) y‖ ≤ _
          rw [((hKi_cd.differentiable one_ne_zero y).hasFDerivAt.mul
            ((hg.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv,
            hKi_fd y]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |Ki y| * ‖fderiv ℝ g y‖ ≤ C * (‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2)) := by
            calc |Ki y| * ‖fderiv ℝ g y‖ ≤ (‖fderiv ℝ K y‖ * ‖e‖) * (C * (1 + ‖y‖ ^ 2)) :=
                  mul_le_mul ((fderiv ℝ K y).le_opNorm e) (hg1 y) (norm_nonneg _) (by positivity)
              _ = C * (‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2)) := by rw [he_norm]; ring
          have h2 : |g y| * ‖(fderiv ℝ (fderiv ℝ K) y).flip e‖ ≤
              C * (‖fderiv ℝ (fderiv ℝ K) y‖ * (1 + ‖y‖ ^ 2)) := by
            have hfl : ‖(fderiv ℝ (fderiv ℝ K) y).flip e‖ ≤ ‖fderiv ℝ (fderiv ℝ K) y‖ := by
              calc ‖(fderiv ℝ (fderiv ℝ K) y).flip e‖
                  ≤ ‖(fderiv ℝ (fderiv ℝ K) y).flip‖ * ‖e‖ :=
                    (fderiv ℝ (fderiv ℝ K) y).flip.le_opNorm e
                _ = ‖fderiv ℝ (fderiv ℝ K) y‖ := by
                    rw [ContinuousLinearMap.opNorm_flip, he_norm, mul_one]
            calc |g y| * ‖(fderiv ℝ (fderiv ℝ K) y).flip e‖
                ≤ (C * (1 + ‖y‖ ^ 2)) * ‖fderiv ℝ (fderiv ℝ K) y‖ :=
                  mul_le_mul (hg0 y) hfl (norm_nonneg _) (by positivity)
              _ = C * (‖fderiv ℝ (fderiv ℝ K) y‖ * (1 + ‖y‖ ^ 2)) := by ring
          dsimp only [Pi.add_apply]; linarith)
    have hF2_int : Integrable fun y ↦ K y * gi y :=
      (hK0_int.const_mul C).mono'
        ((hK_cd.continuous.mul hgi_cd.continuous).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |K y| * |gi y| ≤ |K y| * (‖fderiv ℝ g y‖ * ‖e‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ g y).le_opNorm e) (abs_nonneg _)
            _ ≤ |K y| * (C * (1 + ‖y‖ ^ 2)) := by
                rw [he_norm, mul_one]; exact mul_le_mul_of_nonneg_left (hg1 y) (abs_nonneg _)
            _ = C * (|K y| * (1 + ‖y‖ ^ 2)) := by ring)
    have hF2_df : Integrable fun y ↦ ‖fderiv ℝ (fun z ↦ K z * gi z) y‖ :=
      ((hK0_int.add hK1_int).const_mul C).mono'
        ((((hK_cd.of_le (by norm_num)).mul hgi_cd).fderiv_right (m := 0) le_rfl).continuous.norm
          |>.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          change ‖fderiv ℝ (K * gi) y‖ ≤ _
          rw [(((hK_cd.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt.mul
            (hgi_cd.differentiable one_ne_zero y).hasFDerivAt).fderiv, hgi_fd y]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |K y| * ‖(fderiv ℝ (fderiv ℝ g) y).flip e‖ ≤
              C * (|K y| * (1 + ‖y‖ ^ 2)) := by
            have hfl : ‖(fderiv ℝ (fderiv ℝ g) y).flip e‖ ≤ ‖fderiv ℝ (fderiv ℝ g) y‖ := by
              calc ‖(fderiv ℝ (fderiv ℝ g) y).flip e‖
                  ≤ ‖(fderiv ℝ (fderiv ℝ g) y).flip‖ * ‖e‖ :=
                    (fderiv ℝ (fderiv ℝ g) y).flip.le_opNorm e
                _ = ‖fderiv ℝ (fderiv ℝ g) y‖ := by
                    rw [ContinuousLinearMap.opNorm_flip, he_norm, mul_one]
            calc |K y| * ‖(fderiv ℝ (fderiv ℝ g) y).flip e‖
                ≤ |K y| * (C * (1 + ‖y‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (hfl.trans (hg2 y)) (abs_nonneg _)
              _ = C * (|K y| * (1 + ‖y‖ ^ 2)) := by ring
          have h2 : |gi y| * ‖fderiv ℝ K y‖ ≤ C * (‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2)) := by
            calc |gi y| * ‖fderiv ℝ K y‖ ≤ (‖fderiv ℝ g y‖ * ‖e‖) * ‖fderiv ℝ K y‖ :=
                  mul_le_mul_of_nonneg_right ((fderiv ℝ g y).le_opNorm e) (norm_nonneg _)
              _ ≤ (C * (1 + ‖y‖ ^ 2)) * ‖fderiv ℝ K y‖ := by
                  rw [he_norm, mul_one]; exact mul_le_mul_of_nonneg_right (hg1 y) (norm_nonneg _)
              _ = C * (‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2)) := by ring
          dsimp only [Pi.add_apply]; linarith)
    have h1 := integral_fderiv_eq_zero (hKi_cd.mul (hg.of_le (by norm_num))) hF1_int hF1_df e
    have h2 := integral_fderiv_eq_zero ((hK_cd.of_le (by norm_num)).mul hgi_cd) hF2_int hF2_df e
    have hI_Kigi : Integrable fun y ↦ Ki y * gi y :=
      (hK1_int.const_mul C).mono' (hKi_cd.continuous.mul hgi_cd.continuous).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Ki y| * |gi y| ≤ (‖fderiv ℝ K y‖ * ‖e‖) * (‖fderiv ℝ g y‖ * ‖e‖) :=
                mul_le_mul ((fderiv ℝ K y).le_opNorm e) ((fderiv ℝ g y).le_opNorm e)
                  (abs_nonneg _) (by positivity)
            _ ≤ ‖fderiv ℝ K y‖ * (C * (1 + ‖y‖ ^ 2)) := by
                rw [he_norm, mul_one, mul_one]
                exact mul_le_mul_of_nonneg_left (hg1 y) (norm_nonneg _)
            _ = C * (‖fderiv ℝ K y‖ * (1 + ‖y‖ ^ 2)) := by ring)
    have hI_Kii_g : Integrable fun y ↦ fderiv ℝ Ki y e * g y :=
      (hK2_int.const_mul C).mono'
        (((hKi_cd.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const).mul
          hg.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, hKi_fd y]
          have hfl : |((fderiv ℝ (fderiv ℝ K) y).flip e) e| ≤ ‖fderiv ℝ (fderiv ℝ K) y‖ := by
            calc |((fderiv ℝ (fderiv ℝ K) y).flip e) e|
                ≤ ‖(fderiv ℝ (fderiv ℝ K) y).flip e‖ * ‖e‖ :=
                  ((fderiv ℝ (fderiv ℝ K) y).flip e).le_opNorm e
              _ ≤ (‖(fderiv ℝ (fderiv ℝ K) y).flip‖ * ‖e‖) * ‖e‖ :=
                  mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ K) y).flip.le_opNorm e)
                    (norm_nonneg _)
              _ = ‖fderiv ℝ (fderiv ℝ K) y‖ := by
                rw [he_norm, ContinuousLinearMap.opNorm_flip]; ring
          calc |((fderiv ℝ (fderiv ℝ K) y).flip e) e| * |g y|
              ≤ ‖fderiv ℝ (fderiv ℝ K) y‖ * (C * (1 + ‖y‖ ^ 2)) :=
                mul_le_mul hfl (hg0 y) (abs_nonneg _) (norm_nonneg _)
            _ = C * (‖fderiv ℝ (fderiv ℝ K) y‖ * (1 + ‖y‖ ^ 2)) := by ring)
    have hI_K_gii : Integrable fun y ↦ K y * fderiv ℝ gi y e :=
      (hK0_int.const_mul C).mono'
        (hK_cd.continuous.mul ((hgi_cd.fderiv_right (m := 0) le_rfl).continuous.clm_apply
          continuous_const)).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, hgi_fd y]
          have hfl : |((fderiv ℝ (fderiv ℝ g) y).flip e) e| ≤ ‖fderiv ℝ (fderiv ℝ g) y‖ := by
            calc |((fderiv ℝ (fderiv ℝ g) y).flip e) e|
                ≤ ‖(fderiv ℝ (fderiv ℝ g) y).flip e‖ * ‖e‖ :=
                  ((fderiv ℝ (fderiv ℝ g) y).flip e).le_opNorm e
              _ ≤ (‖(fderiv ℝ (fderiv ℝ g) y).flip‖ * ‖e‖) * ‖e‖ :=
                  mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) y).flip.le_opNorm e)
                    (norm_nonneg _)
              _ = ‖fderiv ℝ (fderiv ℝ g) y‖ := by
                rw [he_norm, ContinuousLinearMap.opNorm_flip]; ring
          calc |K y| * |((fderiv ℝ (fderiv ℝ g) y).flip e) e|
              ≤ |K y| * (C * (1 + ‖y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hfl.trans (hg2 y)) (abs_nonneg _)
            _ = C * (|K y| * (1 + ‖y‖ ^ 2)) := by ring)
    have hp1 : ∀ y, fderiv ℝ (fun z ↦ Ki z * g z) y e = Ki y * gi y + fderiv ℝ Ki y e * g y :=
      fun y ↦ by
        change fderiv ℝ (Ki * g) y e = _
        rw [((hKi_cd.differentiable one_ne_zero y).hasFDerivAt.mul
          ((hg.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv]
        simp [gi, mul_comm]
    have hp2 : ∀ y, fderiv ℝ (fun z ↦ K z * gi z) y e = K y * fderiv ℝ gi y e + Ki y * gi y :=
      fun y ↦ by
        change fderiv ℝ (K * gi) y e = _
        rw [(((hK_cd.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt.mul
          (hgi_cd.differentiable one_ne_zero y).hasFDerivAt).fderiv]
        simp [Ki, mul_comm]
    simp_rw [hp1] at h1; simp_rw [hp2] at h2
    rw [integral_add hI_Kigi hI_Kii_g] at h1; rw [integral_add hI_K_gii hI_Kigi] at h2
    linarith
  have hLK : ∀ y, Δ K y * g y = ∑ i : Fin d,
      fderiv ℝ (fun z ↦ fderiv ℝ K z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) * g y := fun y ↦ by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      ((hK_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.basisFun_apply]
  have hLg : ∀ y, K y * Δ g y = ∑ i : Fin d,
      K y * fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) := fun y ↦ by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.basisFun_apply]
  have hint_L : ∀ i : Fin d, Integrable fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ K z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) * g y := fun i ↦ by
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hcont : Continuous fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ K z e) y e * g y :=
      ((((hK_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).fderiv_right
        (m := 0) le_rfl).continuous.clm_apply continuous_const).mul hg.continuous
    refine (hK2_int.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hfd : fderiv ℝ (fun z ↦ fderiv ℝ K z e) y e = fderiv ℝ (fderiv ℝ K) y e e := by
      have hd := ((hK_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)
      simp [hd.fderiv]
    rw [Real.norm_eq_abs, abs_mul, hfd]
    have hle : |fderiv ℝ (fderiv ℝ K) y e e| ≤ ‖fderiv ℝ (fderiv ℝ K) y‖ := by
      calc |fderiv ℝ (fderiv ℝ K) y e e| ≤ ‖fderiv ℝ (fderiv ℝ K) y e‖ * ‖e‖ :=
            (fderiv ℝ (fderiv ℝ K) y e).le_opNorm e
        _ ≤ (‖fderiv ℝ (fderiv ℝ K) y‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ K) y).le_opNorm e) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ K) y‖ := by rw [he_norm]; ring
    calc |fderiv ℝ (fderiv ℝ K) y e e| * |g y| ≤ ‖fderiv ℝ (fderiv ℝ K) y‖ * (C * (1 + ‖y‖ ^ 2)) :=
          mul_le_mul hle (hg0 y) (abs_nonneg _) (norm_nonneg _)
      _ = C * (‖fderiv ℝ (fderiv ℝ K) y‖ * (1 + ‖y‖ ^ 2)) := by ring
  have hint_R : ∀ i : Fin d, Integrable fun y ↦
      K y * fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) := fun i ↦ by
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hcont : Continuous fun y ↦ K y * fderiv ℝ (fun z ↦ fderiv ℝ g z e) y e :=
      hK_cd.continuous.mul
        ((((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).fderiv_right
          (m := 0) le_rfl).continuous.clm_apply continuous_const)
    refine (hK0_int.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hfd : fderiv ℝ (fun z ↦ fderiv ℝ g z e) y e = fderiv ℝ (fderiv ℝ g) y e e := by
      have hd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)
      simp [hd.fderiv]
    rw [Real.norm_eq_abs, abs_mul, hfd]
    have hle : |fderiv ℝ (fderiv ℝ g) y e e| ≤ ‖fderiv ℝ (fderiv ℝ g) y‖ := by
      calc |fderiv ℝ (fderiv ℝ g) y e e| ≤ ‖fderiv ℝ (fderiv ℝ g) y e‖ * ‖e‖ :=
            (fderiv ℝ (fderiv ℝ g) y e).le_opNorm e
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) y‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) y).le_opNorm e) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ g) y‖ := by rw [he_norm]; ring
    calc |K y| * |fderiv ℝ (fderiv ℝ g) y e e| ≤ |K y| * (C * (1 + ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hle.trans (hg2 y)) (abs_nonneg _)
      _ = C * (|K y| * (1 + ‖y‖ ^ 2)) := by ring
  change ∫ y, Δ K y * g y = ∫ y, K y * Δ g y
  simp_rw [hLK, hLg]
  rw [integral_finsetSum _ fun i _ ↦ hint_L i, integral_finsetSum _ fun i _ ↦ hint_R i]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- Elementary bound `|u log u| ≤ max 1 (B max (log B) 0)` for `0 < u ≤ B`. -/
theorem abs_mul_log_le {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    |u * Real.log u| ≤ max 1 (B * max (Real.log B) 0) := by
  by_cases hu1 : u ≤ 1
  · have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le hlog_np)]
    have h1 : -Real.log u ≤ u⁻¹ := by
      have hexp := Real.add_one_le_exp (-Real.log u)
      rw [Real.exp_neg, Real.exp_log hu] at hexp; linarith
    have h2 : -(u * Real.log u) ≤ 1 := by
      calc -(u * Real.log u) = u * (-Real.log u) := by ring
        _ ≤ u * u⁻¹ := mul_le_mul_of_nonneg_left h1 hu.le
        _ = 1 := mul_inv_cancel₀ hu.ne'
    exact h2.trans (le_max_left _ _)
  · push Not at hu1
    have hlog_nn : 0 ≤ Real.log u := (Real.log_pos hu1).le
    rw [abs_of_nonneg (mul_nonneg hu.le hlog_nn)]
    have hlog_le : Real.log u ≤ max (Real.log B) 0 :=
      (Real.log_le_log hu huB).trans (le_max_left _ _)
    exact (mul_le_mul huB hlog_le hlog_nn (hu.le.trans huB)).trans (le_max_right _ _)

/-- Uniform Gaussian lower bound `c₁ exp(-c₂ ‖y‖²) ≤ h_λ(s, y)` on `[t₁, t₂] ⊂ (-∞, T)`. -/
theorem exists_abs_log_hLambda_le_quad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t₁ t₂ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht₂ : t₂ < T) :
    ∃ C ≥ 0, ∀ s ∈ Icc t₁ t₂, ∀ y : EuclideanSpace ℝ (Fin d),
      |Real.log (hLambda f T β lam s y)| ≤ C * (1 + ‖y‖ ^ 2) := by
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB_pos : 0 < B := div_pos (Real.exp_pos _) (partitionFunc_pos hf hT hβ hlam)
  have hpi_cont : Continuous (gibbsDensity f T β lam) :=
    (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) hpi_cont.continuousOn
  set mπ : ℝ := gibbsDensity f T β lam z₀
  have hmπ_pos : 0 < mπ := gibbsDensity_pos hf hT hβ hlam z₀
  have hτ_lo : 0 < β * (T - t₂) := mul_pos hβ (sub_pos.2 ht₂)
  have hτ_hi : 0 < β * (T - min t₁ t₂) :=
    mul_pos hβ (sub_pos.2 ((min_le_right t₁ t₂).trans_lt ht₂))
  set volB : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvolB_pos : 0 < volB := by
    dsimp only [volB]
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨(isOpen_ball.measure_ne_zero volume (nonempty_ball.2 zero_lt_one)).bot_lt,
      measure_ball_lt_top⟩
  set c₁ : ℝ := (4 * π * (β * (T - min t₁ t₂))) ^ (-(d : ℝ) / 2) *
      Real.exp (-1 / (2 * (β * (T - t₂)))) * mπ * volB
  have hc₁_pos : 0 < c₁ := by positivity
  set c₂ : ℝ := 1 / (2 * (β * (T - t₂)))
  have hlo : ∀ s ∈ Icc t₁ t₂, ∀ y : EuclideanSpace ℝ (Fin d),
      c₁ * Real.exp (-c₂ * ‖y‖ ^ 2) ≤ hLambda f T β lam s y := fun s hs y ↦ by
    have hsT : s < T := hs.2.trans_lt ht₂
    have hτs_pos : 0 < β * (T - s) := mul_pos hβ (sub_pos.2 hsT)
    have hτs_ge : β * (T - t₂) ≤ β * (T - s) := by nlinarith [hs.2]
    have hτs_le : β * (T - s) ≤ β * (T - min t₁ t₂) := by
      have : min t₁ t₂ ≤ s := (min_le_left t₁ t₂).trans hs.1
      nlinarith
    have hint_h : Integrable fun z ↦ diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z :=
      ((integrable_gibbsDensity hf hT hβ hlam).const_mul
        ((4 * π * (β * (T - s))) ^ (-(d : ℝ) / 2))).mono'
        (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - s)).continuous.comp
          (continuous_const.sub continuous_id)).mul hpi_cont).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ (sub_pos.2 hsT) _).le
            (gibbsDensity_pos hf hT hβ hlam z).le)]
          exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ (sub_pos.2 hsT) _)
            (gibbsDensity_pos hf hT hβ hlam z).le)
    rw [hLambda_eq_integral]
    have h1 : ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z ≤
        ∫ z, diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z :=
      setIntegral_le_integral hint_h (ae_of_all _ fun z ↦
        mul_nonneg (diffHeatKernel_pos hβ (sub_pos.2 hsT) _).le
          (gibbsDensity_pos hf hT hβ hlam z).le)
    set L : ℝ := (4 * π * (β * (T - min t₁ t₂))) ^ (-(d : ℝ) / 2) *
        Real.exp (-1 / (2 * (β * (T - t₂)))) * mπ * Real.exp (-c₂ * ‖y‖ ^ 2)
    have h2 : L * volB ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (c := L)]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_h.integrableOn
        measurableSet_ball fun z hz ↦ ?_
      have hz_le : ‖z‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
      have hpi_ge : mπ ≤ gibbsDensity f T β lam z :=
        hz₀ (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hz_le))
      have hsq : ‖y - z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 := by
        have : ‖y - z‖ ≤ ‖y‖ + 1 := (norm_sub_le y z).trans (by linarith)
        have : ‖y - z‖ ^ 2 ≤ (‖y‖ + 1) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖y‖ - 1)]
      have hpref : (4 * π * (β * (T - min t₁ t₂))) ^ (-(d : ℝ) / 2) ≤
          (4 * π * (β * (T - s))) ^ (-(d : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) (by nlinarith [pi_pos]) (by positivity))
      have hexp : Real.exp (-1 / (2 * (β * (T - t₂)))) * Real.exp (-c₂ * ‖y‖ ^ 2) ≤
          Real.exp (-‖y - z‖ ^ 2 / (4 * (β * (T - s)))) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have hnum : -(2 * ‖y‖ ^ 2 + 2) / (4 * (β * (T - t₂))) ≤
            -‖y - z‖ ^ 2 / (4 * (β * (T - s))) := by
          have ha : -(2 * ‖y‖ ^ 2 + 2) / (4 * (β * (T - t₂))) ≤
              -(2 * ‖y‖ ^ 2 + 2) / (4 * (β * (T - s))) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have hb : -(2 * ‖y‖ ^ 2 + 2) / (4 * (β * (T - s))) ≤
              -‖y - z‖ ^ 2 / (4 * (β * (T - s))) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        have hid : -1 / (2 * (β * (T - t₂))) + -c₂ * ‖y‖ ^ 2 =
            -(2 * ‖y‖ ^ 2 + 2) / (4 * (β * (T - t₂))) := by
          dsimp only [c₂]; field_simp [hτ_lo.ne']; ring
        linarith
      rw [diffHeatKernel_apply]
      calc L = ((4 * π * (β * (T - min t₁ t₂))) ^ (-(d : ℝ) / 2) *
              (Real.exp (-1 / (2 * (β * (T - t₂)))) * Real.exp (-c₂ * ‖y‖ ^ 2))) * mπ := by
            dsimp only [L]; ring
        _ ≤ ((4 * π * (β * (T - s))) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖y - z‖ ^ 2 / (4 * (β * (T - s))))) * gibbsDensity f T β lam z :=
            mul_le_mul (mul_le_mul hpref hexp (by positivity) (by positivity)) hpi_ge
              hmπ_pos.le (by positivity)
    exact (show c₁ * Real.exp (-c₂ * ‖y‖ ^ 2) = L * volB by dsimp only [c₁, L]; ring) ▸ h2.trans h1
  refine ⟨max |Real.log B| (|Real.log c₁| + c₂), by positivity, fun s hs y ↦ ?_⟩
  have hsT : s < T := hs.2.trans_lt ht₂
  have hh_pos : 0 < hLambda f T β lam s y := hLambda_pos hf hT hβ hlam hsT y
  have hup : Real.log (hLambda f T β lam s y) ≤ Real.log B :=
    Real.log_le_log hh_pos (hLambda_le hf hT hβ hlam hsT y)
  have hdn : Real.log c₁ - c₂ * ‖y‖ ^ 2 ≤ Real.log (hLambda f T β lam s y) := by
    have h0 := Real.log_le_log (mul_pos hc₁_pos (Real.exp_pos _)) (hlo s hs y)
    rw [Real.log_mul hc₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h0; linarith
  rw [abs_le]
  have hmax1 : |Real.log B| ≤ max |Real.log B| (|Real.log c₁| + c₂) := le_max_left _ _
  have hmax2 : |Real.log c₁| + c₂ ≤ max |Real.log B| (|Real.log c₁| + c₂) := le_max_right _ _
  have hc₂_nn : 0 ≤ c₂ := by positivity
  have hmax_nn : 0 ≤ max |Real.log B| (|Real.log c₁| + c₂) := by positivity
  refine ⟨?_, ?_⟩
  · have : -(max |Real.log B| (|Real.log c₁| + c₂) * (1 + ‖y‖ ^ 2)) ≤
        -(|Real.log c₁| + c₂ * ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg ‖y‖, abs_nonneg (Real.log c₁)]
    linarith [neg_abs_le (Real.log c₁)]
  · nlinarith [le_abs_self (Real.log B), sq_nonneg ‖y‖]

/-- Uniform spatial bound on `‖fderiv (hLambda f T β lam s) y‖² / hLambda f T β lam s y` for
fixed `s < T`. -/
theorem exists_norm_fderiv_hLambda_sq_div_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hs : s < T) :
    ∃ C ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (hLambda f T β lam s) y‖ ^ 2 / hLambda f T β lam s y ≤ C := by
  have hsub : 0 < T - s := sub_pos.2 hs
  have hτ : 0 < β * (T - s) := mul_pos hβ hsub
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB_pos : 0 < B := div_pos (Real.exp_pos _) (partitionFunc_pos hf hT hβ hlam)
  have hM2_int : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * TauCeti.heatKernel (β * (T - s)) z := by
    simpa [Real.rpow_two] using TauCeti.integrable_norm_rpow_mul_heatKernel
      (E := EuclideanSpace ℝ (Fin d)) hτ (show (0 : ℝ) ≤ 2 by norm_num)
  set M₂ : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * TauCeti.heatKernel (β * (T - s)) z
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
    (TauCeti.heatKernel_pos hτ z).le
  set C : ℝ := (1 / (4 * (β * (T - s)) ^ 2)) * (B * M₂)
  refine ⟨C, by positivity, fun y ↦ ?_⟩
  have hh_pos : 0 < hLambda f T β lam s y := hLambda_pos hf hT hβ hlam hs y
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    TauCeti.heatKernel (β * (T - s)) (y - z) * gibbsDensity f T β lam z
  have hw_pos : ∀ z, 0 < w z := fun z ↦
    mul_pos (TauCeti.heatKernel_pos hτ _) (gibbsDensity_pos hf hT hβ hlam z)
  have hpi_cont : Continuous (gibbsDensity f T β lam) :=
    (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _
  have hw_int : Integrable w :=
    ((TauCeti.integrable_heatKernel hτ).comp_sub_left y |>.const_mul B).mono'
      (((TauCeti.contDiff_heatKernel (k := 0) (β * (T - s))).continuous.comp
        (continuous_const.sub continuous_id)).mul hpi_cont).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hw_pos z).le, mul_comm B]
        exact mul_le_mul_of_nonneg_left (gibbsDensity_le hf hT hβ hlam z)
          (TauCeti.heatKernel_pos hτ _).le)
  have hw_eq : ∫ z, w z = hLambda f T β lam s y := by
    rw [hLambda_eq_integral]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [w, diffHeatKernel_def])
  have hw2_int : Integrable fun z ↦ ‖y - z‖ ^ 2 * w z :=
    ((hM2_int.comp_sub_left y).const_mul B).mono'
      (((continuous_const.sub continuous_id).norm.pow 2).mul
        (((TauCeti.contDiff_heatKernel (k := 0) (β * (T - s))).continuous.comp
          (continuous_const.sub continuous_id)).mul hpi_cont)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_pos z).le)]
        calc ‖y - z‖ ^ 2 * (TauCeti.heatKernel (β * (T - s)) (y - z) * gibbsDensity f T β lam z)
            ≤ ‖y - z‖ ^ 2 * (TauCeti.heatKernel (β * (T - s)) (y - z) * B) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (gibbsDensity_le hf hT hβ hlam z) (TauCeti.heatKernel_pos hτ _).le) (sq_nonneg _)
          _ = B * (‖y - z‖ ^ 2 * TauCeti.heatKernel (β * (T - s)) (y - z)) := by ring)
  have hw1_int : Integrable fun z ↦ ‖y - z‖ * w z :=
    (hw_int.add hw2_int).mono'
      (((continuous_const.sub continuous_id).norm).mul
        (((TauCeti.contDiff_heatKernel (k := 0) (β * (T - s))).continuous.comp
          (continuous_const.sub continuous_id)).mul hpi_cont)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_pos z).le)]
        have : ‖y - z‖ ≤ 1 + ‖y - z‖ ^ 2 := by nlinarith [sq_nonneg (‖y - z‖ - 1)]
        dsimp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_right this (hw_pos z).le; linarith)
  set I₁ : ℝ := ∫ z, ‖y - z‖ * w z
  set I₂ : ℝ := ∫ z, ‖y - z‖ ^ 2 * w z
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hw_pos z).le
  have hI₂_le : I₂ ≤ B * M₂ := by
    calc I₂ ≤ ∫ z, B * (‖y - z‖ ^ 2 * TauCeti.heatKernel (β * (T - s)) (y - z)) :=
          integral_mono hw2_int ((hM2_int.comp_sub_left y).const_mul B) fun z ↦ by
            have := mul_le_mul_of_nonneg_left (gibbsDensity_le hf hT hβ hlam z)
              (mul_nonneg (sq_nonneg ‖y - z‖) (TauCeti.heatKernel_pos hτ (y - z)).le)
            dsimp only [w]; linarith
      _ = B * M₂ := by
          rw [integral_const_mul, integral_sub_left_eq_self
            (fun u ↦ ‖u‖ ^ 2 * TauCeti.heatKernel (β * (T - s)) u) volume y]
  have hCS : I₁ ^ 2 ≤ hLambda f T β lam s y * I₂ := by
    by_cases hI₂0 : I₂ = 0
    · have hI₁0 : I₁ = 0 := by
        have hle : ∀ t > 0, I₁ ≤ (t / 2) * hLambda f T β lam s y := fun t ht ↦ by
          have hpw : ∀ z, ‖y - z‖ * w z ≤ (t / 2) * w z + (1 / (2 * t)) * (‖y - z‖ ^ 2 * w z) :=
            fun z ↦ by
              have hsq : 0 ≤ (t - ‖y - z‖) ^ 2 / (2 * t) := by positivity
              have h1 : ‖y - z‖ ≤ t / 2 + 1 / (2 * t) * ‖y - z‖ ^ 2 := by
                have : ‖y - z‖ * (2 * t) ≤ t ^ 2 + ‖y - z‖ ^ 2 := by
                  nlinarith [sq_nonneg (t - ‖y - z‖)]
                field_simp [ht.ne']; linarith
              have := mul_le_mul_of_nonneg_right h1 (hw_pos z).le; linarith
          calc I₁ ≤ ∫ z, ((t / 2) * w z + (1 / (2 * t)) * (‖y - z‖ ^ 2 * w z)) :=
                integral_mono hw1_int ((hw_int.const_mul _).add (hw2_int.const_mul _)) hpw
            _ = (t / 2) * hLambda f T β lam s y + (1 / (2 * t)) * I₂ := by
                rw [integral_add (hw_int.const_mul _) (hw2_int.const_mul _),
                  integral_const_mul, integral_const_mul, hw_eq]
            _ = (t / 2) * hLambda f T β lam s y := by rw [hI₂0, mul_zero, add_zero]
        have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hw_pos z).le
        by_contra hne
        have hpos : 0 < I₁ := lt_of_le_of_ne hI₁_nn (Ne.symm hne)
        have hle' := hle (I₁ / hLambda f T β lam s y) (div_pos hpos hh_pos)
        have heq : I₁ / hLambda f T β lam s y / 2 * hLambda f T β lam s y = I₁ / 2 := by
          field_simp [hh_pos.ne']
        linarith
      rw [hI₁0, hI₂0]; norm_num
    · have hI₂_pos : 0 < I₂ := lt_of_le_of_ne hI₂_nn (Ne.symm hI₂0)
      set t : ℝ := √(I₂ / hLambda f T β lam s y)
      have ht : 0 < t := Real.sqrt_pos.2 (div_pos hI₂_pos hh_pos)
      have h1 : I₁ ≤ (t / 2) * hLambda f T β lam s y + (1 / (2 * t)) * I₂ := by
        have hpw : ∀ z, ‖y - z‖ * w z ≤ (t / 2) * w z + (1 / (2 * t)) * (‖y - z‖ ^ 2 * w z) :=
          fun z ↦ by
            have : ‖y - z‖ * (2 * t) ≤ t ^ 2 + ‖y - z‖ ^ 2 := by nlinarith [sq_nonneg (t - ‖y - z‖)]
            have h' : ‖y - z‖ ≤ t / 2 + 1 / (2 * t) * ‖y - z‖ ^ 2 := by
              field_simp [ht.ne']; linarith
            have := mul_le_mul_of_nonneg_right h' (hw_pos z).le; linarith
        calc I₁ ≤ ∫ z, ((t / 2) * w z + (1 / (2 * t)) * (‖y - z‖ ^ 2 * w z)) :=
              integral_mono hw1_int ((hw_int.const_mul _).add (hw2_int.const_mul _)) hpw
          _ = (t / 2) * hLambda f T β lam s y + (1 / (2 * t)) * I₂ := by
              rw [integral_add (hw_int.const_mul _) (hw2_int.const_mul _),
                integral_const_mul, integral_const_mul, hw_eq]
      have hsum_eq : (t / 2) * hLambda f T β lam s y + (1 / (2 * t)) * I₂ =
          √(hLambda f T β lam s y * I₂) := by
        have ht2 : t ^ 2 = I₂ / hLambda f T β lam s y := Real.sq_sqrt (div_pos hI₂_pos hh_pos).le
        have hrt : t * hLambda f T β lam s y = √(hLambda f T β lam s y * I₂) := by
          rw [show t = √(I₂ / hLambda f T β lam s y) from rfl, Real.sqrt_div hI₂_pos.le,
            mul_comm (hLambda f T β lam s y), Real.sqrt_mul hI₂_pos.le]
          field_simp [(Real.sqrt_pos.2 hh_pos).ne']
          rw [Real.sq_sqrt hh_pos.le]
        have hI₂_eq : I₂ = t ^ 2 * hLambda f T β lam s y := by
          rw [ht2, div_mul_cancel₀ _ hh_pos.ne']
        rw [← hrt, hI₂_eq]; field_simp [ht.ne']; ring
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (hw_pos z).le
      rw [hsum_eq] at h1
      calc I₁ ^ 2 ≤ (√(hLambda f T β lam s y * I₂)) ^ 2 := by gcongr
        _ = hLambda f T β lam s y * I₂ := Real.sq_sqrt (mul_nonneg hh_pos.le hI₂_nn)
  have hnorm_fd : ‖fderiv ℝ (hLambda f T β lam s) y‖ ≤ (1 / (2 * (β * (T - s)))) * I₁ := by
    have hgrad_eq : gradient (hLambda f T β lam s) y =
        (hLambda f T β lam s y / (2 * β)) • optimalDrift f T β lam s y := by
      have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam s) :=
        TauCeti.contDiff_heatKernel_convolution hτ (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
          exact gibbsDensity_le hf hT hβ hlam z)
      have hlog : HasFDerivAt (fun z ↦ Real.log (hLambda f T β lam s z))
          ((hLambda f T β lam s y)⁻¹ • fderiv ℝ (hLambda f T β lam s) y) y :=
        (hh_cd.differentiable (by simp) y).hasFDerivAt.log hh_pos.ne'
      have hgl : gradient (fun z ↦ Real.log (hLambda f T β lam s z)) y =
          (hLambda f T β lam s y)⁻¹ • gradient (hLambda f T β lam s) y := by
        simp only [gradient, hlog.fderiv, map_smul]
      rw [optimalDrift_def, hgl, smul_smul, smul_smul]
      have : hLambda f T β lam s y / (2 * β) * (2 * β) * (hLambda f T β lam s y)⁻¹ = 1 := by
        field_simp [hβ.ne', hh_pos.ne']
      rw [this, one_smul]
    have hcd_meas : Measurable fun z ↦ ENNReal.ofReal (condTermDensity f T β lam s y z) := by
      refine ENNReal.measurable_ofReal.comp ?_
      rw [show condTermDensity f T β lam s y = fun z ↦
          diffHeatKernel β (T - s) (y - z) * gibbsDensity f T β lam z / hLambda f T β lam s y from
        funext (condTermDensity_def f T β lam s y)]
      exact ((((contDiff_diffHeatKernel (d := d) (k := 0) β (T - s)).continuous.comp
        (continuous_const.sub continuous_id)).mul hpi_cont).div_const _).measurable
    rw [← TauCeti.norm_gradient_eq_norm_fderiv, hgrad_eq,
      optimalDrift_eq_barycentric hf hT hβ hlam hs y, barycenter_def,
      condTermMeasure_def, integral_withDensity_eq_integral_toReal_smul hcd_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcond_eq : ∀ z, (ENNReal.ofReal (condTermDensity f T β lam s y z)).toReal • z =
        (w z / hLambda f T β lam s y) • z := fun z ↦ by
      rw [condTermDensity_def, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg
        (diffHeatKernel_pos hβ hsub _).le (gibbsDensity_pos hf hT hβ hlam z).le) hh_pos.le)]
      rfl
    simp_rw [hcond_eq]
    have hsub_eq : y - ∫ z, (w z / hLambda f T β lam s y) • z =
        (hLambda f T β lam s y)⁻¹ • ∫ z, w z • (y - z) := by
      have hw_z : Integrable fun z ↦ w z • z := by
        have hw_z_cont : Continuous fun z ↦ w z • z :=
          (((TauCeti.contDiff_heatKernel (k := 0) (β * (T - s))).continuous.comp
            (continuous_const.sub continuous_id)).mul hpi_cont).smul continuous_id
        refine ((hw_int.const_mul ‖y‖).add hw1_int).mono' hw_z_cont.aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [norm_smul, Real.norm_of_nonneg (hw_pos z).le]
        have htr : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
          have := norm_add_le y (z - y); rw [add_sub_cancel, norm_sub_rev] at this; exact this
        have := mul_le_mul_of_nonneg_left htr (hw_pos z).le; linarith
      have hw_y : Integrable fun z ↦ w z • y := hw_int.smul_const y
      have hy_eq : y = (hLambda f T β lam s y)⁻¹ • ∫ z, w z • y := by
        rw [integral_smul_const, hw_eq, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
      conv_lhs => arg 1; rw [hy_eq]
      rw [show (fun z ↦ (w z / hLambda f T β lam s y) • z) =
          fun z ↦ (hLambda f T β lam s y)⁻¹ • (w z • z) from funext fun z ↦ by
            rw [div_eq_inv_mul, smul_smul],
        integral_smul, ← smul_sub, ← integral_sub hw_y hw_z]
      congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ (smul_sub (w z) y z).symm)
    rw [hsub_eq, smul_neg, smul_smul, smul_smul, norm_neg, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    have hcoef : hLambda f T β lam s y / (2 * β) * (1 / (T - s)) * (hLambda f T β lam s y)⁻¹ =
        1 / (2 * (β * (T - s))) := by field_simp [hβ.ne', hsub.ne', hh_pos.ne']
    rw [hcoef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ z, w z • (y - z)‖ ≤ ∫ z, ‖w z • (y - z)‖ := norm_integral_le_integral_norm _
      _ = I₁ := integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (hw_pos z).le, mul_comm])
  calc ‖fderiv ℝ (hLambda f T β lam s) y‖ ^ 2 / hLambda f T β lam s y
      ≤ ((1 / (2 * (β * (T - s)))) * I₁) ^ 2 / hLambda f T β lam s y := by
        gcongr
    _ = (1 / (4 * (β * (T - s)) ^ 2)) * (I₁ ^ 2 / hLambda f T β lam s y) := by
        field_simp [hτ.ne']; ring
    _ ≤ (1 / (4 * (β * (T - s)) ^ 2)) * I₂ := by
        gcongr; exact (div_le_iff₀ hh_pos).2 (by linarith [hCS])
    _ ≤ C := mul_le_mul_of_nonneg_left hI₂_le (by positivity)


/-- Joint continuity of `(s, y) ↦ u_λ^*(s, y)` on `(-∞, T) × ℝ^d`. -/
theorem continuousOn_optimalDrift_uncurry {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ContinuousOn (Function.uncurry (optimalDrift f T β lam)) (Iio T ×ˢ univ) := by
  have hopen : IsOpen (Iio T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Iio.prod isOpen_univ
  have hcd : ContDiffOn ℝ 1 (Function.uncurry (hLambda f T β lam)) (Iio T ×ˢ univ) :=
    (hLambda_contDiffOn_Iio hf hT hβ hlam).of_le (WithTop.coe_le_coe.2 le_top)
  have hfd : ContinuousOn (fderiv ℝ (Function.uncurry (hLambda f T β lam))) (Iio T ×ˢ univ) :=
    (hcd.fderiv_of_isOpen hopen (m := 0) (by simp)).continuousOn
  have hsp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gradient (hLambda f T β lam p.1) p.2) (Iio T ×ˢ univ) := by
    have hcomp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ (Function.uncurry (hLambda f T β lam)) p).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) (Iio T ×ˢ univ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous.comp_continuousOn
          hfd)
    refine hcomp.congr fun p hp ↦ ?_
    have hdiff : DifferentiableAt ℝ (Function.uncurry (hLambda f T β lam)) p :=
      (hcd.differentiableOn one_ne_zero p hp).differentiableAt (hopen.mem_nhds hp)
    have h1 : HasFDerivAt (hLambda f T β lam p.1)
        ((fderiv ℝ (Function.uncurry (hLambda f T β lam)) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) p.2 := by
      have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      exact hdiff.hasFDerivAt.comp p.2 hinj
    simp [gradient, h1.fderiv]
  refine ((continuousOn_const (c := (2 * β : ℝ))).smul ((hcd.continuousOn.inv₀ fun p hp ↦
    (hLambda_pos hf hT hβ hlam (Set.mem_Iio.1 hp.1) p.2).ne').smul hsp)).congr fun p hp ↦ ?_
  dsimp only [Function.uncurry]
  have hh_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam p.1) := by
    rw [show hLambda f T β lam p.1 =
        TauCeti.heatKernel (β * (T - p.1)) ⋆ gibbsDensity f T β lam from
      funext fun z ↦ by
        rw [hLambda_def, show diffHeatKernel (d := d) β (T - p.1) =
          TauCeti.heatKernel (β * (T - p.1)) from funext (diffHeatKernel_def _ _)]]
    exact TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 (Set.mem_Iio.1 hp.1)))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
        exact gibbsDensity_le hf hT hβ hlam z)
  have hlog : HasFDerivAt (fun z ↦ Real.log (hLambda f T β lam p.1 z))
      ((hLambda f T β lam p.1 p.2)⁻¹ • fderiv ℝ (hLambda f T β lam p.1) p.2) p.2 :=
    (hh_cd.differentiable (by simp) p.2).hasFDerivAt.log
      (hLambda_pos hf hT hβ hlam (Set.mem_Iio.1 hp.1) p.2).ne'
  simp [optimalDrift_def, gradient, hlog.fderiv, Function.uncurry]

/-- Joint measurability of `(r, ω) ↦ optControl f β lam t₀ T₀ x (t₀ + r) ω` on
`ℝ≥0 × CanonWienerSpace d`. -/
theorem measurable_optControl_prod {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : ℝ≥0 × CanonWienerSpace d ↦
      optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2) := by
  classical
  have hX_prod : Measurable (fun p : ℝ≥0 × CanonWienerSpace d ↦
      optProcess β t₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2) := by
    have hB : Measurable (fun p : ℝ≥0 × CanonWienerSpace d ↦
        fun i : Fin d ↦ canonBrownian i p.1 p.2) := by
      refine Measurable.of_eval fun i ↦ ?_
      have hsc : StronglyAdapted (canonWienerFiltration d) (canonBrownian i) :=
        fun r ↦ (((isIndepFilteredBrownian_canonBrownian d).coord i).adapted r).stronglyMeasurable
      have hpred := hsc.isStronglyPredictable_of_continuous (continuous_canonBrownian i)
      exact hpred.measurable.mono (canonWienerFiltration d).predictable_le_prod le_rfl
    have hEq : (fun p : ℝ≥0 × CanonWienerSpace d ↦ optProcess β t₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2) =
        fun p ↦ x + √(2 * β) • WithLp.toLp 2 (fun i : Fin d ↦ canonBrownian i p.1 p.2) :=
      funext fun p ↦ optProcess_add β t₀ x p.1 p.2
    rw [hEq]
    exact measurable_const.add
      (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hB).const_smul (√(2 * β)))
  have hu_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      if q.1 < (T₀ : ℝ) then optimalDrift f (T₀ : ℝ) β lam q.1 q.2 else 0) := by
    have hopen : IsOpen (Iio (T₀ : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      isOpen_Iio.prod isOpen_univ
    have hcont := continuousOn_optimalDrift_uncurry hf hT hβ hlam
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          if q.1 < (T₀ : ℝ) then optimalDrift f (T₀ : ℝ) β lam q.1 q.2 else 0) ⁻¹' U =
        ((Iio (T₀ : ℝ) ×ˢ univ) ∩ Function.uncurry (optimalDrift f (T₀ : ℝ) β lam) ⁻¹' U) ∪
          (if (0 : EuclideanSpace ℝ (Fin d)) ∈ U then (Iio (T₀ : ℝ) ×ˢ univ)ᶜ else ∅) := by
      ext q; by_cases hq : q.1 < (T₀ : ℝ)
      · have hmem : q ∈ Iio (T₀ : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨hq, trivial⟩
        simp [hq, hmem, Function.uncurry]
      · have hmem : q ∉ Iio (T₀ : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ hq h.1
        by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U <;> simp [hq, hmem, h0]
    rw [hpre]
    refine MeasurableSet.union (hcont.isOpen_inter_preimage hopen hU).measurableSet ?_
    split_ifs
    · exact hopen.measurableSet.compl
    · exact MeasurableSet.empty
  exact hu_meas.comp ((measurable_const.add (NNReal.continuous_coe.measurable.comp
    measurable_fst)).prodMk hX_prod)

end EntropyDissipation

end Papers.arxiv_2605_24485

end
