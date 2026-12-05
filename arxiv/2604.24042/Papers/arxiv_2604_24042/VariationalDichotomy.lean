module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Lobe Dynamics,
   Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat
   Qubit", arXiv:2604.24042 (v1), https://arxiv.org/abs/2604.24042. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import PaperLib.Dynamics.NonautonomousDichotomy.ExponentialRobustness
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2604_24042.Model

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Origin Variational Equation, Logistic Ramp, and Coppel Exponential Dichotomy Regimes

Formalizes Section 4.1 of Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and
Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`)
under standard Lean axioms:

1. **Resonant vacuum trajectory and diagonal variational propagator**: exact invariance of `(0, 0)`
   for the nonautonomous resonant system, identification of the origin Jacobian `variationalGen`
   with `fderiv ℝ (planarKpoField κ 0 K (p t)) (0, 0)`, the explicit diagonal evolution operator
   `variationalEvol`, its `Dynamics.IsLinearODEEvol` and `Dynamics.IsWholeLineEvolutionFamily`
   structures, uniform forward exponential decay of the transverse `η`-component, and the
   autonomous constant-pump stability/saddle/threshold classification.
2. **Logistic ramp envelope and exact closed-form integral**: definition and analytic properties of
   `logisticPump`, its far-past and far-future limits, the closed-form integral
   `logistic_sub_half_integral`, the explicit critical displacement `variationalEvol_logistic_fst`,
   and the asymptotic variational ODE limits.
3. **Coppel exponential dichotomy regimes and detuning roughness**: uniform exponential dichotomy on
   `ℝ` in the subcritical regime `pMax < κ / 2`, failure of a global Coppel exponential dichotomy
   on `ℝ` when `p` crosses the threshold `κ / 2` (both generally and for `logisticPump`), early-time
   stable and late-time saddle half-line dichotomies, and persistence of exponential dichotomies
   under sufficiently small nonzero detuning `Δ` via roughness on `ℝ` and on `[T_pos, ∞)`.

## Main declarations

* `resonantVacuum_isSolution`, `variationalGen`, `variationalGen_eq_fderiv`, `variationalEvol`,
  `isLinearODEEvol_variationalEvol`, `variationalEvol_eq_linearODEEvol`,
  `isWholeLineEvolutionFamily_variationalEvol`, `variationalEvol_snd_abs_le`,
  `variationalEvol_snd_norm_le`, `variationalEvol_const_fst`,
  `variationalEvol_const_subcritical_stable`, `variationalEvol_const_supercritical_saddle`,
  `variationalEvol_const_threshold_not_hasUniformDichotomy`.
* `logisticPump`, `tendsto_logisticPump_atBot`, `tendsto_logisticPump_atTop`,
  `logistic_sub_half_integral`, `variationalEvol_logistic_fst`.
* `saddleProj`, `subcritical_hasUniformDichotomy`, `subcritical_logistic_hasUniformDichotomy`,
  `not_hasUniformDichotomy_of_crosses_threshold`, `supercritical_logistic_not_hasUniformDichotomy`,
  `earlyTime_hasContMuDichotomyOn`, `lateTime_hasContMuDichotomyOn`,
  `detuningCLM`, `detunedVariationalEvol`, `subcritical_detuned_hasUniformDichotomy`,
  `lateTime_detuned_hasUniformDichotomy`, `lateTime_logistic_detuned_hasUniformDichotomy`.

## Source correspondence

- `Kerr_cat_qubit_Arxiv.tex:425-432`: `resonantVacuum_isSolution`,
  `resonantVacuum_complex_isSolution`.
- `Kerr_cat_qubit_Arxiv.tex:455-489`: `variationalGen`, `variationalGen_eq_fderiv`,
  `variationalEvol`, `isLinearODEEvol_variationalEvol`, `variationalEvol_eq_linearODEEvol`,
  `isWholeLineEvolutionFamily_variationalEvol`, `hasDerivAt_variationalEvol_apply`,
  `variationalEvol_snd_abs_le`, `variationalEvol_snd_norm_le`,
  `tendsto_variationalEvol_snd_atTop`.
- `Kerr_cat_qubit_Arxiv.tex:490-497`: `variationalEvol_const_fst`,
  `variationalEvol_const_fst_tendsto_zero_iff`, `variationalEvol_const_subcritical_stable`,
  `variationalEvol_const_supercritical_saddle`, `variationalEvol_const_threshold_stationary`,
  `variationalEvol_const_threshold_not_hasUniformDichotomy`.
- `Kerr_cat_qubit_Arxiv.tex:498-544`: `logisticPump`, `tendsto_logisticPump_atBot`,
  `tendsto_logisticPump_atTop`, `logistic_sub_half_integral`, `variationalEvol_logistic_fst`,
  `tendsto_logistic_sub_half_atBot`, `tendsto_logistic_sub_half_atTop`,
  `tendsto_variationalGen_logistic_atBot`, `tendsto_variationalGen_logistic_atTop`.
- `Kerr_cat_qubit_Arxiv.tex:420-423, 553-588`: `subcritical_hasUniformDichotomy`,
  `subcritical_logistic_hasUniformDichotomy`, `not_hasUniformDichotomy_of_crosses_threshold`,
  `supercritical_logistic_not_hasUniformDichotomy`, `earlyTime_hasContMuDichotomyOn`,
  `earlyTime_logistic_exists_stable_halfLine`, `lateTime_hasContMuDichotomyOn`,
  `lateTime_logistic_exists_saddle_halfLine`, `detuningCLM`, `detunedVariationalEvol`,
  `subcritical_detuned_hasUniformDichotomy`, `subcritical_logistic_detuned_hasUniformDichotomy`,
  `lateTime_detuned_hasUniformDichotomy`, `lateTime_logistic_detuned_hasUniformDichotomy`.
-/

public section

namespace Papers.arxiv_2604_24042

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def coordProjFst : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

private noncomputable def coordProjSnd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
private lemma coordProjFst_apply (v : ℝ × ℝ) : coordProjFst v = (v.1, 0) := rfl

@[simp]
private lemma coordProjSnd_apply (v : ℝ × ℝ) : coordProjSnd v = (0, v.2) := rfl

private lemma tendsto_sub_const_atTop (c : ℝ) : Tendsto (fun t : ℝ ↦ t - c) atTop atTop := by
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-c) tendsto_id

private lemma tendsto_sub_const_atBot (c : ℝ) : Tendsto (fun t : ℝ ↦ t - c) atBot atBot := by
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-c) tendsto_id

/-! ### 1. Resonant Vacuum Trajectory, Diagonal Variational Generator, and Propagator -/

section ResonantVariational

/-- In the resonant case `Δ = 0`, the vacuum equilibrium `(0, 0)` is an exact constant
trajectory of the full nonautonomous KPO vector field for every pump schedule `p`. -/
theorem resonantVacuum_isSolution (κ K : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (0 : ℝ × ℝ)) (planarKpoField κ 0 K (p t) (0, 0)) t := by
  rw [planarKpoField_zero]
  exact hasDerivAt_const t (0, 0)

/-- Complex-coordinate form of vacuum invariance on resonance: `α(t) = 0` solves the
nonautonomous complex KPO equation with `Δ = 0` for every pump schedule `p`. -/
theorem resonantVacuum_complex_isSolution (κ K : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) (complexKpoRHS κ 0 K (p t) 0) t := by
  rw [complexKpoRHS_zero]
  exact hasDerivAt_const t 0

/-- Linear variational generator `A(t)` at the vacuum origin `(0, 0)` on resonance (`Δ = 0`),
coinciding with `kpoOriginJacobianCLM κ 0 (p t)`. -/
noncomputable def variationalGen (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  kpoOriginJacobianCLM κ 0 (p t)

/-- Defining equation for `variationalGen`. -/
theorem variationalGen_def (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    variationalGen κ p t = kpoOriginJacobianCLM κ 0 (p t) := by
  unfold variationalGen; rfl

/-- Applied diagonal evaluation formula for `variationalGen`. -/
@[simp]
theorem variationalGen_apply (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) (v : ℝ × ℝ) :
    variationalGen κ p t v = ((p t - κ / 2) * v.1, -(p t + κ / 2) * v.2) := by
  rw [variationalGen_def, kpoOriginJacobianCLM_apply]
  ext <;> simp
  ring

private lemma variationalGen_eq_coordProj (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    variationalGen κ p t = (p t - κ / 2) • coordProjFst + (-(p t + κ / 2)) • coordProjSnd := by
  ext <;> simp

/-- On resonance (`Δ = 0`), `variationalGen κ p t` is the Fréchet derivative of
`planarKpoField κ 0 K (p t)` at the origin `(0, 0)`. -/
theorem variationalGen_eq_fderiv (κ K : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    variationalGen κ p t = fderiv ℝ (planarKpoField κ 0 K (p t)) (0, 0) := by
  rw [variationalGen_def, fderiv_planarKpoField_zero]

/-- Fréchet differentiability of `planarKpoField κ 0 K (p t)` at `(0, 0)` with derivative
`variationalGen κ p t`. -/
theorem hasFDerivAt_planarKpoField_zero_resonant (κ K : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    HasFDerivAt (planarKpoField κ 0 K (p t)) (variationalGen κ p t) (0, 0) := by
  rw [variationalGen_def]
  exact hasFDerivAt_planarKpoField_zero κ 0 K (p t)

/-- Continuity of the time-dependent variational generator `variationalGen κ p` whenever the
pump schedule `p` is continuous. -/
theorem continuous_variationalGen {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (variationalGen κ p) := by
  have heq : variationalGen κ p = fun t ↦
      (p t - κ / 2) • coordProjFst + (-(p t + κ / 2)) • coordProjSnd :=
    funext (variationalGen_eq_coordProj κ p)
  rw [heq]
  exact ((hp.sub continuous_const).smul continuous_const).add
    (((hp.add continuous_const).neg).smul continuous_const)

/-- Explicit diagonal evolution operator `Φ(t, s)` of the resonant variational equation at the
origin. -/
noncomputable def variationalEvol (κ : ℝ) (p : ℝ → ℝ) (t s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  Real.exp (∫ u in s..t, (p u - κ / 2)) •
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    Real.exp (-∫ u in s..t, (p u + κ / 2)) •
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- Defining equation for `variationalEvol`. -/
theorem variationalEvol_def (κ : ℝ) (p : ℝ → ℝ) (t s : ℝ) :
    variationalEvol κ p t s =
      Real.exp (∫ u in s..t, (p u - κ / 2)) •
          ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        Real.exp (-∫ u in s..t, (p u + κ / 2)) •
          ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  unfold variationalEvol; rfl

/-- Applied diagonal evaluation formula for `variationalEvol`. -/
@[simp]
theorem variationalEvol_apply (κ : ℝ) (p : ℝ → ℝ) (t s : ℝ) (v : ℝ × ℝ) :
    variationalEvol κ p t s v =
      (Real.exp (∫ u in s..t, (p u - κ / 2)) * v.1,
        Real.exp (-∫ u in s..t, (p u + κ / 2)) * v.2) := by
  rw [variationalEvol_def]
  ext <;> simp

/-- Diagonal identity `variationalEvol κ p t t = Id`. -/
theorem variationalEvol_self (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    variationalEvol κ p t t = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  ext <;> simp

/-- Cocycle composition law for `variationalEvol` when `p` is continuous. -/
theorem variationalEvol_comp {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (t s r : ℝ) :
    (variationalEvol κ p t s).comp (variationalEvol κ p s r) = variationalEvol κ p t r := by
  have hi₁ : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ p u - κ / 2) volume a b :=
    fun a b ↦ (hp.sub continuous_const).intervalIntegrable a b
  have hi₂ : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ p u + κ / 2) volume a b :=
    fun a b ↦ (hp.add continuous_const).intervalIntegrable a b
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, variationalEvol_apply]
    rw [← mul_assoc, ← Real.exp_add, add_comm (∫ u in s..t, _),
      intervalIntegral.integral_add_adjacent_intervals (hi₁ r s) (hi₁ s t)]
  · simp only [ContinuousLinearMap.comp_apply, variationalEvol_apply]
    rw [← mul_assoc, ← Real.exp_add, show (-(∫ u in s..t, p u + κ / 2)) +
        (-(∫ u in r..s, p u + κ / 2)) =
        -((∫ u in r..s, p u + κ / 2) + ∫ u in s..t, p u + κ / 2) by ring,
      intervalIntegral.integral_add_adjacent_intervals (hi₂ r s) (hi₂ s t)]

/-- Invertibility of `variationalEvol` when `p` is continuous. -/
theorem variationalEvol_comp_symm {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (t s : ℝ) :
    (variationalEvol κ p t s).comp (variationalEvol κ p s t) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  (variationalEvol_comp hp t s t).trans (variationalEvol_self κ p t)

/-- When `p` is continuous, `variationalEvol κ p` is the operator propagator
`Dynamics.IsLinearODEEvol` of `variationalGen κ p`. -/
theorem isLinearODEEvol_variationalEvol {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    Dynamics.IsLinearODEEvol (variationalGen κ p) (variationalEvol κ p) := by
  rw [Dynamics.isLinearODEEvol_iff]
  refine ⟨fun t ↦ variationalEvol_self κ p t, fun t s ↦ ?_⟩
  have hc₁ : Continuous (fun u ↦ p u - κ / 2) := hp.sub continuous_const
  have hc₂ : Continuous (fun u ↦ p u + κ / 2) := hp.add continuous_const
  have hd₁ : HasDerivAt (fun τ ↦ Real.exp (∫ u in s..τ, (p u - κ / 2)))
      (Real.exp (∫ u in s..t, (p u - κ / 2)) * (p t - κ / 2)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc₁.intervalIntegrable s t)
      (hc₁.stronglyMeasurableAtFilter volume (𝓝 t)) hc₁.continuousAt).exp
  have hd₂ : HasDerivAt (fun τ ↦ Real.exp (-∫ u in s..τ, (p u + κ / 2)))
      (Real.exp (-∫ u in s..t, (p u + κ / 2)) * -(p t + κ / 2)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc₂.intervalIntegrable s t)
      (hc₂.stronglyMeasurableAtFilter volume (𝓝 t)) hc₂.continuousAt).neg.exp
  have hsum : HasDerivAt (fun τ ↦ variationalEvol κ p τ s)
      ((Real.exp (∫ u in s..t, (p u - κ / 2)) * (p t - κ / 2)) • coordProjFst +
        (Real.exp (-∫ u in s..t, (p u + κ / 2)) * -(p t + κ / 2)) • coordProjSnd) t := by
    have heq : (fun τ ↦ variationalEvol κ p τ s) = fun τ ↦
        Real.exp (∫ u in s..τ, (p u - κ / 2)) • coordProjFst +
          Real.exp (-∫ u in s..τ, (p u + κ / 2)) • coordProjSnd :=
      funext fun τ ↦ variationalEvol_def κ p τ s
    rw [heq]
    exact (hd₁.smul_const coordProjFst).add (hd₂.smul_const coordProjSnd)
  refine hsum.congr_deriv ?_
  ext <;> simp <;> ring

/-- Identification of `variationalEvol κ p` with the canonical Dyson-series propagator
`Dynamics.linearODEEvol (variationalGen κ p)` when `p` is continuous. -/
theorem variationalEvol_eq_linearODEEvol {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    variationalEvol κ p = Dynamics.linearODEEvol (variationalGen κ p) :=
  (isLinearODEEvol_variationalEvol hp).eq_linearODEEvol (continuous_variationalGen hp)

/-- When `p` is continuous, `variationalEvol κ p` is a whole-line continuous-time evolution
family. -/
theorem isWholeLineEvolutionFamily_variationalEvol {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    Dynamics.IsWholeLineEvolutionFamily (variationalEvol κ p) :=
  (isLinearODEEvol_variationalEvol hp).isWholeLineEvolutionFamily (continuous_variationalGen hp)

/-- Closed-form trajectory `z(t) = variationalEvol κ p t t₀ z₀` solves the linear variational
ODE `z'(t) = variationalGen κ p t (z t)`. -/
theorem hasDerivAt_variationalEvol_apply {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (t₀ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ variationalEvol κ p τ t₀ z₀)
      (variationalGen κ p t (variationalEvol κ p t t₀ z₀)) t := by
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    ((isLinearODEEvol_variationalEvol hp).hasDerivAt_fst t t₀).clm_apply
      (hasDerivAt_const t z₀)

/-- Componentwise ODE verification for the decoupled closed-form trajectories `(ξ(t), η(t))`. -/
theorem hasDerivAt_variationalEvol_coords {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (t₀ ξ₀ η₀ t : ℝ) :
    HasDerivAt (fun τ ↦ (variationalEvol κ p τ t₀ (ξ₀, η₀)).1)
        ((p t - κ / 2) * (variationalEvol κ p t t₀ (ξ₀, η₀)).1) t ∧
      HasDerivAt (fun τ ↦ (variationalEvol κ p τ t₀ (ξ₀, η₀)).2)
        (-(p t + κ / 2) * (variationalEvol κ p t t₀ (ξ₀, η₀)).2) t := by
  have hc₁ : Continuous (fun u ↦ p u - κ / 2) := hp.sub continuous_const
  have hc₂ : Continuous (fun u ↦ p u + κ / 2) := hp.add continuous_const
  have hd₁ : HasDerivAt (fun τ ↦ Real.exp (∫ u in t₀..τ, (p u - κ / 2)))
      (Real.exp (∫ u in t₀..t, (p u - κ / 2)) * (p t - κ / 2)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc₁.intervalIntegrable t₀ t)
      (hc₁.stronglyMeasurableAtFilter volume (𝓝 t)) hc₁.continuousAt).exp
  have hd₂ : HasDerivAt (fun τ ↦ Real.exp (-∫ u in t₀..τ, (p u + κ / 2)))
      (Real.exp (-∫ u in t₀..t, (p u + κ / 2)) * -(p t + κ / 2)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc₂.intervalIntegrable t₀ t)
      (hc₂.stronglyMeasurableAtFilter volume (𝓝 t)) hc₂.continuousAt).neg.exp
  simp only [variationalEvol_apply]
  exact ⟨(hd₁.mul_const ξ₀).congr_deriv (by ring), (hd₂.mul_const η₀).congr_deriv (by ring)⟩

/-- Nonnegativity of `p t` implies the transverse generator coefficient
`(variationalGen κ p t (0, 1)).2 ≤ -(κ / 2)`. -/
theorem variationalGen_snd_coeff_le {κ : ℝ} {p : ℝ → ℝ} (hp_nn : ∀ t, 0 ≤ p t) (t : ℝ) :
    (variationalGen κ p t (0, 1)).2 ≤ -(κ / 2) := by
  simp only [variationalGen_apply, mul_one]
  linarith [hp_nn t]

/-- When `0 < κ` and `p t ≥ 0`, the transverse variational coefficient
`(variationalGen κ p t (0, 1)).2` is strictly negative for all `t`. -/
theorem variationalGen_snd_coeff_lt_zero {κ : ℝ} {p : ℝ → ℝ} (hκ : 0 < κ)
    (hp_nn : ∀ t, 0 ≤ p t) (t : ℝ) : (variationalGen κ p t (0, 1)).2 < 0 := by
  simp only [variationalGen_apply, mul_one]
  linarith [hp_nn t]

/-- Transverse `η`-component exponential stability: when `p` is continuous and nonnegative,
`|η(t)| ≤ |η₀| * exp (-(κ / 2) * (t - t₀))` for all `t₀ ≤ t`. -/
theorem variationalEvol_snd_abs_le {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hp_nn : ∀ t, 0 ≤ p t) {t₀ t : ℝ} (ht : t₀ ≤ t) (ξ₀ η₀ : ℝ) :
    |(variationalEvol κ p t t₀ (ξ₀, η₀)).2| ≤ |η₀| * Real.exp (-(κ / 2) * (t - t₀)) := by
  rw [variationalEvol_apply, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg η₀)
  have hmono : ∫ u in t₀..t, (κ / 2 : ℝ) ≤ ∫ u in t₀..t, (p u + κ / 2) :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const
      ((hp.add continuous_const).intervalIntegrable t₀ t) fun u _ ↦ by linarith [hp_nn u]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)] at hmono
  linarith

/-- Operator-norm form of transverse `η`-component exponential stability along `(0, η₀)`. -/
theorem variationalEvol_snd_norm_le {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hp_nn : ∀ t, 0 ≤ p t) {s t : ℝ} (hst : s ≤ t) (η₀ : ℝ) :
    ‖variationalEvol κ p t s (0, η₀)‖ ≤
      Real.exp (-(κ / 2) * (t - s)) * ‖((0, η₀) : ℝ × ℝ)‖ := by
  have hη := variationalEvol_snd_abs_le (κ := κ) hp hp_nn hst 0 η₀
  have hnorm : ‖variationalEvol κ p t s (0, η₀)‖ =
      |(variationalEvol κ p t s (0, η₀)).2| := by
    rw [Prod.norm_def, variationalEvol_apply]
    simp only [mul_zero, norm_zero, Real.norm_eq_abs]
    exact max_eq_right (abs_nonneg _)
  have hnorm0 : ‖((0, η₀) : ℝ × ℝ)‖ = |η₀| := by
    rw [Prod.norm_def]
    simp [Real.norm_eq_abs]
  rw [hnorm, hnorm0, mul_comm]
  exact hη

/-- When `0 < κ` and `p` is continuous and nonnegative, the transverse component `η(t)` converges
exponentially to `0` as `t → +∞` for every initial condition `(ξ₀, η₀)`. -/
theorem tendsto_variationalEvol_snd_atTop {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hp_nn : ∀ t, 0 ≤ p t) (t₀ : ℝ) (z₀ : ℝ × ℝ) :
    Tendsto (fun t ↦ (variationalEvol κ p t t₀ z₀).2) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t ↦ |z₀.2| * Real.exp (-(κ / 2) * (t - t₀))) ?_
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  · have hlin : Tendsto (fun t : ℝ ↦ -(κ / 2) * (t - t₀)) atTop atBot :=
      (tendsto_sub_const_atTop t₀).const_mul_atTop_of_neg (by linarith)
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul |z₀.2|
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    simpa using variationalEvol_snd_abs_le hp hp_nn ht z₀.1 z₀.2

/-- Closed-form evolution operator for an autonomous constant pump `p _ = p₀`. -/
theorem variationalEvol_const_apply (κ p₀ t t₀ : ℝ) (z₀ : ℝ × ℝ) :
    variationalEvol κ (fun _ ↦ p₀) t t₀ z₀ =
      (z₀.1 * Real.exp ((p₀ - κ / 2) * (t - t₀)),
        z₀.2 * Real.exp (-(p₀ + κ / 2) * (t - t₀))) := by
  rw [variationalEvol_apply, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ext <;> dsimp <;> ring_nf

/-- Closed-form critical displacement `ξ(t) = ξ₀ * exp ((p₀ - κ / 2) * (t - t₀))` for a
constant pump `p₀`. -/
theorem variationalEvol_const_fst (κ p₀ t t₀ ξ₀ η₀ : ℝ) :
    (variationalEvol κ (fun _ ↦ p₀) t t₀ (ξ₀, η₀)).1 =
      ξ₀ * Real.exp ((p₀ - κ / 2) * (t - t₀)) := by
  rw [variationalEvol_const_apply]

/-- Closed-form transverse displacement `η(t) = η₀ * exp (-(p₀ + κ / 2) * (t - t₀))` for a
constant pump `p₀`. -/
theorem variationalEvol_const_snd (κ p₀ t t₀ ξ₀ η₀ : ℝ) :
    (variationalEvol κ (fun _ ↦ p₀) t t₀ (ξ₀, η₀)).2 =
      η₀ * Real.exp (-(p₀ + κ / 2) * (t - t₀)) := by
  rw [variationalEvol_const_apply]

/-- For nonzero initial critical displacement `ξ₀ ≠ 0` and constant pump `p₀`, `ξ(t) → 0` as
`t → +∞` if and only if `p₀ < κ / 2`. -/
theorem variationalEvol_const_fst_tendsto_zero_iff {κ p₀ t₀ ξ₀ η₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) :
    Tendsto (fun t ↦ (variationalEvol κ (fun _ ↦ p₀) t t₀ (ξ₀, η₀)).1) atTop (𝓝 0) ↔
      p₀ < κ / 2 := by
  simp only [variationalEvol_const_fst]
  constructor
  · intro hlim
    by_contra hle
    push Not at hle
    have hge : ∀ᶠ t in atTop, |ξ₀| ≤ |ξ₀ * Real.exp ((p₀ - κ / 2) * (t - t₀))| := by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ht)))
    have hnorm : Tendsto (fun t ↦ |ξ₀ * Real.exp ((p₀ - κ / 2) * (t - t₀))|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hlim
    have h0 : |ξ₀| ≤ 0 := ge_of_tendsto hnorm hge
    linarith [abs_pos.mpr hξ₀]
  · intro hlt
    have hlin : Tendsto (fun t : ℝ ↦ (p₀ - κ / 2) * (t - t₀)) atTop atBot :=
      (tendsto_sub_const_atTop t₀).const_mul_atTop_of_neg (sub_neg.mpr hlt)
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul ξ₀

/-- Autonomous subcritical stability (`0 < κ`, `0 ≤ p₀ < κ / 2`): every trajectory of the
constant-pump variational system decays to `(0, 0)`, and every origin Jacobian eigenvalue has
strictly negative real part. -/
theorem variationalEvol_const_subcritical_stable {κ p₀ : ℝ} (hκ : 0 < κ)
    (hp₀_nn : 0 ≤ p₀) (hp₀ : p₀ < κ / 2) :
    (∀ t₀ z₀, Tendsto (fun t ↦ variationalEvol κ (fun _ ↦ p₀) t t₀ z₀) atTop (𝓝 (0, 0))) ∧
      (∀ lam : ℂ, ((kpoOriginJacobian κ 0 p₀).map Complex.ofReal).charpoly.eval lam = 0 →
        lam.re < 0) := by
  refine ⟨fun t₀ z₀ ↦ ?_, fun lam hlam ↦ ?_⟩
  · have h1 : Tendsto (fun t ↦ (variationalEvol κ (fun _ ↦ p₀) t t₀ (z₀.1, z₀.2)).1)
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ (p₀ - κ / 2) * (t - t₀)) atTop atBot :=
        (tendsto_sub_const_atTop t₀).const_mul_atTop_of_neg (sub_neg.mpr hp₀)
      simpa only [variationalEvol_const_fst, Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_atBot.comp hlin).const_mul z₀.1
    have h2 : Tendsto (fun t ↦ (variationalEvol κ (fun _ ↦ p₀) t t₀ z₀).2) atTop (𝓝 0) :=
      tendsto_variationalEvol_snd_atTop continuous_const hκ (fun _ ↦ hp₀_nn) t₀ z₀
    have hpair : (fun t ↦ variationalEvol κ (fun _ ↦ p₀) t t₀ z₀) =
        fun t ↦ ((variationalEvol κ (fun _ ↦ p₀) t t₀ (z₀.1, z₀.2)).1,
          (variationalEvol κ (fun _ ↦ p₀) t t₀ z₀).2) := by
      funext t; ext <;> simp
    rw [hpair]
    exact h1.prodMk_nhds h2
  · have hp₀_thr : p₀ < kpoThreshold κ 0 := by
      rw [kpoThreshold_zero_detuning, abs_of_pos (by positivity)]
      exact hp₀
    exact origin_charpoly_re_neg_of_lt_threshold hκ hp₀_nn hp₀_thr lam hlam

/-- Autonomous supercritical saddle (`0 < κ`, `κ / 2 < p₀`): the eigenvalues satisfy
`-(p₀ + κ / 2) < 0 < p₀ - κ / 2`, nonzero `ξ`-displacements diverge exponentially while `η`
decays to `0`, and the origin equilibrium is a hyperbolic saddle of `planarKpoField`. -/
theorem variationalEvol_const_supercritical_saddle {κ K p₀ : ℝ} (hκ : 0 < κ)
    (hp₀ : κ / 2 < p₀) :
    -(p₀ + κ / 2) < 0 ∧ 0 < p₀ - κ / 2 ∧
      (∀ t₀ ξ₀ η₀, ξ₀ ≠ 0 →
        Tendsto (fun t ↦ |(variationalEvol κ (fun _ ↦ p₀) t t₀ (ξ₀, η₀)).1|) atTop atTop) ∧
      (∀ t₀ z₀, Tendsto (fun t ↦ (variationalEvol κ (fun _ ↦ p₀) t t₀ z₀).2) atTop (𝓝 0)) ∧
      ¬ ODE.IsLyapunovStable (planarKpoField κ 0 K p₀) (0, 0) := by
  have hp₀_nn : 0 ≤ p₀ := by linarith
  refine ⟨by linarith, sub_pos.mpr hp₀, fun t₀ ξ₀ η₀ hξ₀ ↦ ?_,
    tendsto_variationalEvol_snd_atTop continuous_const hκ (fun _ ↦ hp₀_nn), ?_⟩
  · have hlin : Tendsto (fun t : ℝ ↦ (p₀ - κ / 2) * (t - t₀)) atTop atTop :=
      (tendsto_sub_const_atTop t₀).const_mul_atTop (sub_pos.mpr hp₀)
    have habs : (fun t ↦ |(variationalEvol κ (fun _ ↦ p₀) t t₀ (ξ₀, η₀)).1|) =
        fun t ↦ |ξ₀| * Real.exp ((p₀ - κ / 2) * (t - t₀)) := by
      funext t
      rw [variationalEvol_const_fst, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [habs]
    exact (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop (abs_pos.mpr hξ₀)
  · have hp₀_thr : kpoThreshold κ 0 < |p₀| := by
      rw [kpoThreshold_zero_detuning, abs_of_pos (by positivity), abs_of_nonneg hp₀_nn]
      exact hp₀
    exact origin_not_isLyapunovStable_of_gt_threshold hp₀_thr

/-- At the threshold `p₀ = κ / 2`, the critical coordinate `ξ(t)` is stationary for all
`t, t₀`. -/
theorem variationalEvol_const_threshold_stationary (κ t t₀ ξ₀ η₀ : ℝ) :
    (variationalEvol κ (fun _ ↦ κ / 2) t t₀ (ξ₀, η₀)).1 = ξ₀ := by
  rw [variationalEvol_const_fst]; simp

/-- At the threshold `p₀ = κ / 2`, the autonomous variational flow is nonhyperbolic and does not
admit a uniform exponential dichotomy on `ℝ`. -/
theorem variationalEvol_const_threshold_not_hasUniformDichotomy (κ : ℝ) :
    ¬ Dynamics.HasUniformContMuDichotomyOn univ (variationalEvol κ (fun _ ↦ κ / 2)) Real.exp := by
  rw [Dynamics.hasUniformContMuDichotomyOn_iff, not_exists]
  intro ν
  rw [Dynamics.hasContMuDichotomyOn_iff]
  rintro ⟨N, P, hν, -, -, hidem, hcomm, hker, hfwd, hbwd⟩
  set T := variationalEvol κ (fun _ ↦ κ / 2)
  have hP0_fst : (P 0 (1, 0)).1 = 0 := by
    by_contra ha
    have hbound : ∀ t ≥ 0, |(P 0 (1, 0)).1| ≤ N * Real.exp (-ν * t) := fun t ht ↦ by
      have hf := hfwd t (mem_univ t) 0 (mem_univ 0) ht
      rw [Real.rpow_zero, mul_one, Real.exp_zero, div_one, ← Real.exp_mul, mul_comm t (-ν)] at hf
      have hnorm_le : |(T t 0 (P 0 (1, 0))).1| ≤ ‖(T t 0).comp (P 0) (1, 0)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_fst_le _)
      have h1_le : ‖(T t 0).comp (P 0) (1, 0)‖ ≤ N * Real.exp (-ν * t) * ‖((1, 0) : ℝ × ℝ)‖ :=
        (((T t 0).comp (P 0)).le_opNorm (1, 0)).trans
          (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
      have hnorm1 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      have hfst : (T t 0 (P 0 (1, 0))).1 = (P 0 (1, 0)).1 := by
        rw [show T = variationalEvol κ (fun _ ↦ κ / 2) from rfl, variationalEvol_const_apply]
        simp
      rw [hfst] at hnorm_le
      rw [hnorm1, mul_one] at h1_le
      exact hnorm_le.trans h1_le
    have hlim : Tendsto (fun t : ℝ ↦ N * Real.exp (-ν * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hν))).const_mul N
    have hle0 : |(P 0 (1, 0)).1| ≤ 0 :=
      ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht ↦ hbound t ht)
    linarith [abs_pos.mpr ha]
  have hsub_fst : ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)).1 = 1 := by
    simp [hP0_fst]
  have hback_le : ∀ t ≤ 0, (1 : ℝ) ≤ N * Real.exp (ν * t) := fun t ht ↦ by
    have hb := hbwd t (mem_univ t) 0 (mem_univ 0) ht
    have hinv : Dynamics.contEvolBack T P t 0 ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)) =
        T t 0 ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)) := by
      have happ := Dynamics.apply_contEvolBack (hidem 0 (mem_univ 0))
        (hker 0 (mem_univ 0) t (mem_univ t) ht)
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))
      have hPP : P 0 (P 0 (1, 0)) = P 0 (1, 0) := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem 0 (mem_univ 0)).eq (1, 0)
      have hidem_sub : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0)
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)) =
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0) := by
        simp [hPP]
      rw [hidem_sub] at happ
      have hTt := congrArg (T t 0) happ
      have hcomp := DFunLike.congr_fun
        (variationalEvol_comp_symm (κ := κ) (p := fun _ ↦ κ / 2) continuous_const t 0)
        (Dynamics.contEvolBack T P t 0 ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)))
      exact hcomp.symm.trans hTt
    have hfst_eq : (Dynamics.contEvolBack T P t 0
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))).1 = 1 := by
      rw [hinv, show T = variationalEvol κ (fun _ ↦ κ / 2) from rfl, variationalEvol_const_apply]
      dsimp only
      rw [hsub_fst]
      simp
    have hnorm_ge : (1 : ℝ) ≤
        ‖(Dynamics.contEvolBack T P t 0).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)‖ := by
      change (1 : ℝ) ≤ ‖Dynamics.contEvolBack T P t 0
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))‖
      have h1 := norm_fst_le (Dynamics.contEvolBack T P t 0
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)))
      rw [Real.norm_eq_abs, hfst_eq, abs_one] at h1
      exact h1
    have hnorm1 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have hrhs : N * (Real.exp 0 / Real.exp t) ^ (-ν) * Real.exp 0 ^ (0 : ℝ) =
        N * Real.exp (ν * t) := by
      rw [Real.exp_zero, Real.rpow_zero, mul_one, one_div, ← Real.exp_neg,
        Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp]
      ring_nf
    rw [hrhs] at hb
    calc (1 : ℝ) ≤ ‖(Dynamics.contEvolBack T P t 0).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)‖ := hnorm_ge
      _ ≤ ‖(Dynamics.contEvolBack T P t 0).comp
            (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * Real.exp (ν * t) * 1 := by
          rw [hnorm1]; exact mul_le_mul_of_nonneg_right hb zero_le_one
      _ = N * Real.exp (ν * t) := mul_one _
  have hlim_bot : Tendsto (fun t : ℝ ↦ N * Real.exp (ν * t)) atBot (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hν)).const_mul N
  have h1_le : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim_bot ((eventually_le_atBot 0).mono fun t ht ↦ hback_le t ht)
  linarith

end ResonantVariational

/-! ### 2. Logistic Ramp Envelope, Exact Closed-Form Integral, and Asymptotics -/

section LogisticRamp

/-- Smooth logistic pump turn-on envelope `p(t) = pMax / (1 + exp (-γ * (t - tc)))`. -/
noncomputable def logisticPump (pMax γ tc t : ℝ) : ℝ :=
  pMax / (1 + Real.exp (-γ * (t - tc)))

/-- Defining equation for `logisticPump`. -/
theorem logisticPump_def (pMax γ tc : ℝ) :
    logisticPump pMax γ tc = fun t ↦ pMax / (1 + Real.exp (-γ * (t - tc))) := by
  unfold logisticPump; rfl

/-- Applied evaluation formula for `logisticPump`. -/
@[simp]
theorem logisticPump_apply (pMax γ tc t : ℝ) :
    logisticPump pMax γ tc t = pMax / (1 + Real.exp (-γ * (t - tc))) := by
  unfold logisticPump; rfl

/-- Nonnegativity of `logisticPump` when `0 ≤ pMax`. -/
theorem logisticPump_nonneg {pMax : ℝ} (hp : 0 ≤ pMax) (γ tc t : ℝ) :
    0 ≤ logisticPump pMax γ tc t := by
  rw [logisticPump_apply]
  positivity

/-- Strict positivity of `logisticPump` when `0 < pMax`. -/
theorem logisticPump_pos {pMax : ℝ} (hp : 0 < pMax) (γ tc t : ℝ) :
    0 < logisticPump pMax γ tc t := by
  rw [logisticPump_apply]
  positivity

/-- Strict upper bound `logisticPump pMax γ tc t < pMax` when `0 < pMax`. -/
theorem logisticPump_lt_pMax {pMax : ℝ} (hp : 0 < pMax) (γ tc t : ℝ) :
    logisticPump pMax γ tc t < pMax := by
  rw [logisticPump_apply]
  exact div_lt_self hp (lt_add_of_pos_right 1 (Real.exp_pos _))

/-- Strict monotonicity of `logisticPump pMax γ tc` when `0 < pMax` and `0 < γ`. -/
theorem strictMono_logisticPump {pMax γ : ℝ} (hp : 0 < pMax) (hγ : 0 < γ) (tc : ℝ) :
    StrictMono (logisticPump pMax γ tc) := by
  intro t₁ t₂ ht
  rw [logisticPump_apply, logisticPump_apply]
  refine div_lt_div_of_pos_left hp (by positivity) ?_
  have hexp : Real.exp (-γ * (t₂ - tc)) < Real.exp (-γ * (t₁ - tc)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- Continuity of `logisticPump pMax γ tc`. -/
theorem continuous_logisticPump (pMax γ tc : ℝ) : Continuous (logisticPump pMax γ tc) := by
  rw [logisticPump_def]
  exact continuous_const.div
    (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))))
    fun t ↦ ne_of_gt (by positivity)

/-- Smoothness (`ContDiff ℝ ⊤`) of `logisticPump pMax γ tc`. -/
theorem contDiff_logisticPump (pMax γ tc : ℝ) : ContDiff ℝ ⊤ (logisticPump pMax γ tc) := by
  rw [logisticPump_def]
  exact contDiff_const.div
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const))))
    fun t ↦ ne_of_gt (by positivity)

/-- Far-past asymptotic limit `logisticPump pMax γ tc t → 0` as `t → -∞` when `0 < γ`. -/
theorem tendsto_logisticPump_atBot {pMax γ tc : ℝ} (hγ : 0 < γ) :
    Tendsto (logisticPump pMax γ tc) atBot (𝓝 0) := by
  rw [logisticPump_def]
  have hlin : Tendsto (fun t : ℝ ↦ -γ * (t - tc)) atBot atTop :=
    (tendsto_sub_const_atBot tc).const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)
  have hden : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-γ * (t - tc))) atBot atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp hlin)
  exact tendsto_const_nhds.div_atTop hden

/-- Far-future asymptotic limit `logisticPump pMax γ tc t → pMax` as `t → +∞` when `0 < γ`. -/
theorem tendsto_logisticPump_atTop {pMax γ tc : ℝ} (hγ : 0 < γ) :
    Tendsto (logisticPump pMax γ tc) atTop (𝓝 pMax) := by
  rw [logisticPump_def]
  have hlin : Tendsto (fun t : ℝ ↦ -γ * (t - tc)) atTop atBot :=
    (tendsto_sub_const_atTop tc).const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ * (t - tc))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [Pi.div_def, Pi.add_def, add_zero, div_one] using
    tendsto_const_nhds.div (tendsto_const_nhds.add hexp) (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- Exact closed-form integral of `logisticPump pMax γ tc s - κ / 2` over `[t₀, t]` for
`γ ≠ 0`. -/
theorem logistic_sub_half_integral (pMax γ tc κ t₀ t : ℝ) (hγ : γ ≠ 0) :
    ∫ s in t₀..t, (logisticPump pMax γ tc s - κ / 2) =
      (pMax - κ / 2) * (t - t₀) +
        (pMax / γ) * Real.log ((1 + Real.exp (-γ * (t - tc))) /
          (1 + Real.exp (-γ * (t₀ - tc)))) := by
  let F : ℝ → ℝ := fun s ↦
    (pMax - κ / 2) * s + (pMax / γ) * Real.log (1 + Real.exp (-γ * (s - tc)))
  have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt F (logisticPump pMax γ tc s - κ / 2) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -γ * (u - tc)) (-γ) s := by
      simpa using ((hasDerivAt_id s).sub_const tc).const_mul (-γ)
    have harg : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-γ * (u - tc)))
        (Real.exp (-γ * (s - tc)) * (-γ)) s :=
      hlin.exp.const_add 1
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp (-γ * (u - tc))))
        ((Real.exp (-γ * (s - tc)) * (-γ)) / (1 + Real.exp (-γ * (s - tc)))) s :=
      harg.log (ne_of_gt (by positivity))
    have hF := (((hasDerivAt_id s).const_mul (pMax - κ / 2)).add
      (hlog.const_mul (pMax / γ)))
    refine hF.congr_deriv ?_
    rw [logisticPump_apply]
    have hpos : (1 + Real.exp (-γ * (s - tc))) ≠ 0 := ne_of_gt (by positivity)
    field_simp [hγ, hpos]
    ring
  have hint : IntervalIntegrable (fun s ↦ logisticPump pMax γ tc s - κ / 2) volume t₀ t :=
    ((continuous_logisticPump pMax γ tc).sub continuous_const).intervalIntegrable t₀ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
  ring

/-- Exact closed-form integral of `logisticPump pMax γ tc s + κ / 2` over `[t₀, t]` for
`γ ≠ 0`. -/
theorem logistic_add_half_integral (pMax γ tc κ t₀ t : ℝ) (hγ : γ ≠ 0) :
    ∫ s in t₀..t, (logisticPump pMax γ tc s + κ / 2) =
      (pMax + κ / 2) * (t - t₀) +
        (pMax / γ) * Real.log ((1 + Real.exp (-γ * (t - tc))) /
          (1 + Real.exp (-γ * (t₀ - tc)))) := by
  simpa only [sub_neg_eq_add, neg_div] using logistic_sub_half_integral pMax γ tc (-κ) t₀ t hγ

/-- Exact closed-form critical displacement `ξ(t)` for the logistic pump envelope when
`γ ≠ 0`. -/
theorem variationalEvol_logistic_fst (κ pMax γ tc t t₀ ξ₀ η₀ : ℝ) (hγ : γ ≠ 0) :
    (variationalEvol κ (logisticPump pMax γ tc) t t₀ (ξ₀, η₀)).1 =
      ξ₀ * Real.exp ((pMax - κ / 2) * (t - t₀)) *
        ((1 + Real.exp (-γ * (t - tc))) / (1 + Real.exp (-γ * (t₀ - tc)))) ^ (pMax / γ) := by
  rw [variationalEvol_apply, logistic_sub_half_integral pMax γ tc κ t₀ t hγ, Real.exp_add,
    mul_comm (pMax / γ) (Real.log _),
    ← Real.rpow_def_of_pos (div_pos (by positivity) (by positivity))]
  dsimp
  ring

/-- Exact closed-form transverse displacement `η(t)` for the logistic pump envelope when
`γ ≠ 0`. -/
theorem variationalEvol_logistic_snd (κ pMax γ tc t t₀ ξ₀ η₀ : ℝ) (hγ : γ ≠ 0) :
    (variationalEvol κ (logisticPump pMax γ tc) t t₀ (ξ₀, η₀)).2 =
      η₀ * Real.exp (-(pMax + κ / 2) * (t - t₀)) *
        ((1 + Real.exp (-γ * (t - tc))) / (1 + Real.exp (-γ * (t₀ - tc)))) ^ (-(pMax / γ)) := by
  rw [variationalEvol_apply, logistic_add_half_integral pMax γ tc κ t₀ t hγ]
  have hlog : Real.exp (-((pMax + κ / 2) * (t - t₀) +
      (pMax / γ) * Real.log ((1 + Real.exp (-γ * (t - tc))) /
        (1 + Real.exp (-γ * (t₀ - tc)))))) =
      Real.exp (-(pMax + κ / 2) * (t - t₀)) *
        ((1 + Real.exp (-γ * (t - tc))) / (1 + Real.exp (-γ * (t₀ - tc)))) ^ (-(pMax / γ)) := by
    rw [Real.rpow_def_of_pos (div_pos (by positivity) (by positivity)), ← Real.exp_add]
    congr 1
    ring
  dsimp
  rw [hlog]
  ring

/-- Remote-past limit of the critical coefficient `logisticPump pMax γ tc t - κ / 2` when
`0 < γ`. -/
theorem tendsto_logistic_sub_half_atBot {pMax γ tc κ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t ↦ logisticPump pMax γ tc t - κ / 2) atBot (𝓝 (-κ / 2)) := by
  simpa only [zero_sub, neg_div] using (tendsto_logisticPump_atBot hγ).sub_const (κ / 2)

/-- Remote-future limit of the critical coefficient `logisticPump pMax γ tc t - κ / 2` when
`0 < γ`. -/
theorem tendsto_logistic_sub_half_atTop {pMax γ tc κ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t ↦ logisticPump pMax γ tc t - κ / 2) atTop (𝓝 (pMax - κ / 2)) :=
  (tendsto_logisticPump_atTop hγ).sub_const (κ / 2)

/-- Remote-past operator limit of `variationalGen κ p` when `p t → 0` as `t → -∞`. -/
theorem tendsto_variationalGen_atBot_of_tendsto_zero {κ : ℝ} {p : ℝ → ℝ}
    (hp : Tendsto p atBot (𝓝 0)) :
    Tendsto (variationalGen κ p) atBot (𝓝 (kpoOriginJacobianCLM κ 0 0)) := by
  have heq : variationalGen κ p = fun t ↦
      (p t - κ / 2) • coordProjFst + (-(p t + κ / 2)) • coordProjSnd :=
    funext (variationalGen_eq_coordProj κ p)
  have hlim : kpoOriginJacobianCLM κ 0 0 =
      (0 - κ / 2) • coordProjFst + (-(0 + κ / 2)) • coordProjSnd := by
    ext <;> simp
  rw [heq, hlim]
  exact ((hp.sub_const _).smul_const coordProjFst).add
    (((hp.add_const _).neg).smul_const coordProjSnd)

/-- Remote-future operator limit of `variationalGen κ p` when `p t → pMax` as `t → +∞`. -/
theorem tendsto_variationalGen_atTop_of_tendsto {κ pMax : ℝ} {p : ℝ → ℝ}
    (hp : Tendsto p atTop (𝓝 pMax)) :
    Tendsto (variationalGen κ p) atTop (𝓝 (kpoOriginJacobianCLM κ 0 pMax)) := by
  have heq : variationalGen κ p = fun t ↦
      (p t - κ / 2) • coordProjFst + (-(p t + κ / 2)) • coordProjSnd :=
    funext (variationalGen_eq_coordProj κ p)
  have hlim : kpoOriginJacobianCLM κ 0 pMax =
      (pMax - κ / 2) • coordProjFst + (-(pMax + κ / 2)) • coordProjSnd := by
    ext <;> simp
  rw [heq, hlim]
  exact ((hp.sub_const _).smul_const coordProjFst).add
    (((hp.add_const _).neg).smul_const coordProjSnd)

/-- Remote-past operator limit of `variationalGen κ (logisticPump pMax γ tc)` when `0 < γ`. -/
theorem tendsto_variationalGen_logistic_atBot {κ pMax γ tc : ℝ} (hγ : 0 < γ) :
    Tendsto (variationalGen κ (logisticPump pMax γ tc)) atBot (𝓝 (kpoOriginJacobianCLM κ 0 0)) :=
  tendsto_variationalGen_atBot_of_tendsto_zero (tendsto_logisticPump_atBot hγ)

/-- Remote-future operator limit of `variationalGen κ (logisticPump pMax γ tc)` when `0 < γ`. -/
theorem tendsto_variationalGen_logistic_atTop {κ pMax γ tc : ℝ} (hγ : 0 < γ) :
    Tendsto (variationalGen κ (logisticPump pMax γ tc)) atTop
      (𝓝 (kpoOriginJacobianCLM κ 0 pMax)) :=
  tendsto_variationalGen_atTop_of_tendsto (tendsto_logisticPump_atTop hγ)

end LogisticRamp

/-! ### 3. Coppel Exponential Dichotomy Regimes and Detuning Roughness -/

section DichotomyRegimes

/-- Saddle stable projection `(ξ, η) ↦ (0, η)` onto the transverse `η`-axis. -/
noncomputable def saddleProj : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Defining equation for `saddleProj`. -/
theorem saddleProj_def :
    saddleProj = (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  unfold saddleProj; rfl

/-- Applied evaluation formula for `saddleProj`. -/
@[simp]
theorem saddleProj_apply (v : ℝ × ℝ) : saddleProj v = (0, v.2) := by
  rw [saddleProj_def]
  ext <;> simp

/-- `saddleProj` is an idempotent continuous linear projection. -/
theorem isIdempotentElem_saddleProj : IsIdempotentElem saddleProj := by
  ext <;> simp [ContinuousLinearMap.mul_def]

private lemma variationalEvol_norm_le_of_bounds {κ ν : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    {s t : ℝ} (hst : s ≤ t)
    (h1 : ∀ u ∈ Icc s t, p u - κ / 2 ≤ -ν)
    (h2 : ∀ u ∈ Icc s t, -(p u + κ / 2) ≤ -ν) :
    ‖variationalEvol κ p t s‖ ≤ Real.exp (-ν * (t - s)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
  have hint₁ : IntervalIntegrable (fun u ↦ p u - κ / 2) volume s t :=
    (hp.sub continuous_const).intervalIntegrable s t
  have hint₂ : IntervalIntegrable (fun u ↦ p u + κ / 2) volume s t :=
    (hp.add continuous_const).intervalIntegrable s t
  have hm₁ : ∫ u in s..t, (p u - κ / 2) ≤ -ν * (t - s) := by
    have h := intervalIntegral.integral_mono_on hst hint₁ intervalIntegrable_const h1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at h
  have hm₂ : -∫ u in s..t, (p u + κ / 2) ≤ -ν * (t - s) := by
    have h : ∫ u in s..t, (ν : ℝ) ≤ ∫ u in s..t, (p u + κ / 2) :=
      intervalIntegral.integral_mono_on hst intervalIntegrable_const hint₂
        fun u hu ↦ by linarith [h2 u hu]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at h
    linarith
  have he₁ : Real.exp (∫ u in s..t, (p u - κ / 2)) * |v.1| ≤ Real.exp (-ν * (t - s)) * ‖v‖ :=
    mul_le_mul (Real.exp_le_exp.mpr hm₁) ((Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v))
      (abs_nonneg _) (Real.exp_nonneg _)
  have he₂ : Real.exp (-∫ u in s..t, (p u + κ / 2)) * |v.2| ≤ Real.exp (-ν * (t - s)) * ‖v‖ :=
    mul_le_mul (Real.exp_le_exp.mpr hm₂) ((Real.norm_eq_abs v.2).symm.trans_le (norm_snd_le v))
      (abs_nonneg _) (Real.exp_nonneg _)
  rw [Prod.norm_def, variationalEvol_apply]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact max_le he₁ he₂

private lemma hasContMuDichotomyOnWith_id_of_bounds {I : Set ℝ} {κ δ : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) (hκ : 0 < κ) (hp_nn : ∀ t ∈ I, 0 ≤ p t) (hδ : 0 < δ)
    (hsub : ∀ t ∈ I, p t - κ / 2 ≤ -δ)
    (hconv : ∀ {s t u : ℝ}, s ∈ I → t ∈ I → s ≤ t → u ∈ Icc s t → u ∈ I) :
    Dynamics.HasContMuDichotomyOnWith I (variationalEvol κ p)
      (fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ)) Real.exp (min δ (κ / 2)) 0 1 := by
  have hν : 0 < min δ (κ / 2) := lt_min hδ (by positivity)
  have hidem : IsIdempotentElem (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ContinuousLinearMap.id_comp _
  rw [Dynamics.hasContMuDichotomyOnWith_iff]
  refine ⟨hν, le_rfl, le_rfl, fun _ _ ↦ hidem,
    fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
    fun t _ s _ _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩,
    fun t ht s hs hst ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
  · have hv0 : (v : ℝ × ℝ) = 0 := by simpa using v.2
    change (v : ℝ × ℝ) = variationalEvol κ p t s (v : ℝ × ℝ)
    rw [hv0, map_zero]
  · rw [ContinuousLinearMap.comp_id, Real.rpow_zero, one_mul, mul_one, ← Real.exp_sub,
      ← Real.exp_mul, mul_comm (t - s)]
    exact variationalEvol_norm_le_of_bounds hp hst
      (fun u hu ↦ (hsub u (hconv hs ht hst hu)).trans (neg_le_neg (min_le_left _ _)))
      (fun u hu ↦ by linarith [hp_nn u (hconv hs ht hst hu), min_le_right δ (κ / 2)])
  · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
    positivity

/-- Uniform forward norm decay in the subcritical regime `p t - κ / 2 ≤ -δ < 0`. -/
theorem subcritical_norm_le {κ δ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hp_nn : ∀ t, 0 ≤ p t) (hsub : ∀ t, p t - κ / 2 ≤ -δ)
    {s t : ℝ} (hst : s ≤ t) :
    ‖variationalEvol κ p t s‖ ≤ Real.exp (-(min δ (κ / 2)) * (t - s)) :=
  variationalEvol_norm_le_of_bounds hp hst
    (fun u _ ↦ (hsub u).trans (neg_le_neg (min_le_left _ _)))
    (fun u _ ↦ by linarith [hp_nn u, min_le_right δ (κ / 2)])

/-- Subcritical Coppel exponential dichotomy on `ℝ` with trivial unstable subspace
(`P t = id`, rate `min δ (κ / 2)`, constant `N = 1`). -/
theorem subcritical_hasContMuDichotomyOnWith {κ δ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hp_nn : ∀ t, 0 ≤ p t) (hδ : 0 < δ) (hsub : ∀ t, p t - κ / 2 ≤ -δ) :
    Dynamics.HasContMuDichotomyOnWith univ (variationalEvol κ p)
      (fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ)) Real.exp (min δ (κ / 2)) 0 1 :=
  hasContMuDichotomyOnWith_id_of_bounds hp hκ (fun t _ ↦ hp_nn t) hδ (fun t _ ↦ hsub t)
    fun _ _ _ _ ↦ mem_univ _

/-- Subcritical uniform exponential dichotomy on `ℝ` when `p` is continuous, nonnegative, and
uniformly bounded below `κ / 2`. -/
theorem subcritical_hasUniformDichotomy {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (hκ : 0 < κ)
    (hp_nn : ∀ t, 0 ≤ p t) (hsub : ∃ δ > 0, ∀ t, p t - κ / 2 ≤ -δ) :
    Dynamics.HasUniformContMuDichotomyOn univ (variationalEvol κ p) Real.exp := by
  obtain ⟨δ, hδ, hle⟩ := hsub
  exact ⟨min δ (κ / 2), 1, fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ),
    subcritical_hasContMuDichotomyOnWith hp hκ hp_nn hδ hle⟩

/-- Specialization of subcritical uniform exponential dichotomy on `ℝ` to `logisticPump` with
`0 < pMax < κ / 2`. -/
theorem subcritical_logistic_hasUniformDichotomy {κ pMax γ : ℝ} (hκ : 0 < κ)
    (hpMax : 0 < pMax) (hlt : pMax < κ / 2) (tc : ℝ) :
    Dynamics.HasUniformContMuDichotomyOn univ
      (variationalEvol κ (logisticPump pMax γ tc)) Real.exp := by
  refine subcritical_hasUniformDichotomy (continuous_logisticPump pMax γ tc) hκ
    (logisticPump_nonneg hpMax.le γ tc) ⟨κ / 2 - pMax, sub_pos.mpr hlt, fun t ↦ ?_⟩
  linarith [logisticPump_lt_pMax hpMax γ tc t]

/-- Failure of a global Coppel exponential dichotomy on `ℝ` whenever `p` is continuous and crosses
threshold from `lNeg < κ / 2` in the far past to `κ / 2 < lPos` in the far future. -/
theorem not_hasUniformDichotomy_of_crosses_threshold {κ lNeg lPos : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) (hbot : Tendsto p atBot (𝓝 lNeg)) (hlNeg : lNeg < κ / 2)
    (htop : Tendsto p atTop (𝓝 lPos)) (hlPos : κ / 2 < lPos) :
    ¬ Dynamics.HasUniformContMuDichotomyOn univ (variationalEvol κ p) Real.exp := by
  rw [Dynamics.hasUniformContMuDichotomyOn_iff, not_exists]
  intro ν
  rw [Dynamics.hasContMuDichotomyOn_iff]
  rintro ⟨N, P, hν, -, -, hidem, -, hker, hfwd, hbwd⟩
  set T := variationalEvol κ p
  have hP0_fst : (P 0 (1, 0)).1 = 0 := by
    by_contra ha
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((htop.sub_const (κ / 2)).eventually (Ici_mem_nhds
        (show (lPos - κ / 2) / 2 < lPos - κ / 2 by linarith)))
    let Tpos : ℝ := max T₁ 0
    have hTpos_nn : 0 ≤ Tpos := le_max_right _ _
    let C₁ : ℝ := ∫ u in (0 : ℝ)..Tpos, (p u - κ / 2)
    have hgrowth : ∀ t ≥ Tpos, |(P 0 (1, 0)).1| * Real.exp C₁ ≤ |(T t 0 (P 0 (1, 0))).1| := by
      intro t ht
      have hsub_ge : 0 ≤ ∫ u in Tpos..t, (p u - κ / 2) := by
        have h : ∫ _ in Tpos..t, (0 : ℝ) ≤ ∫ u in Tpos..t, (p u - κ / 2) :=
          intervalIntegral.integral_mono_on ht intervalIntegrable_const
            ((hp.sub continuous_const).intervalIntegrable Tpos t) fun u hu ↦ by
              have hu1 : T₁ ≤ u := (le_max_left T₁ 0).trans hu.1
              have := hT₁ u hu1
              linarith
        simpa using h
      have hsum : ∫ u in (0 : ℝ)..t, (p u - κ / 2) = C₁ + ∫ u in Tpos..t, (p u - κ / 2) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hp.sub continuous_const).intervalIntegrable 0 Tpos)
          ((hp.sub continuous_const).intervalIntegrable Tpos t)).symm
      rw [variationalEvol_apply, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
    have hbound : ∀ t ≥ Tpos, |(P 0 (1, 0)).1| * Real.exp C₁ ≤ N * Real.exp (-ν * t) := by
      intro t ht
      have hf := hfwd t (mem_univ t) 0 (mem_univ 0) (hTpos_nn.trans ht)
      rw [Real.rpow_zero, mul_one, Real.exp_zero, div_one, ← Real.exp_mul, mul_comm t (-ν)] at hf
      have hnorm_le : |(T t 0 (P 0 (1, 0))).1| ≤ ‖(T t 0).comp (P 0) (1, 0)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_fst_le _)
      have h1_le : ‖(T t 0).comp (P 0) (1, 0)‖ ≤ N * Real.exp (-ν * t) * ‖((1, 0) : ℝ × ℝ)‖ :=
        (((T t 0).comp (P 0)).le_opNorm (1, 0)).trans
          (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
      have hnorm1 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm1, mul_one] at h1_le
      exact (hgrowth t ht).trans (hnorm_le.trans h1_le)
    have hlim : Tendsto (fun t : ℝ ↦ N * Real.exp (-ν * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hν))).const_mul N
    have hle0 : |(P 0 (1, 0)).1| * Real.exp C₁ ≤ 0 :=
      ge_of_tendsto hlim ((eventually_ge_atTop Tpos).mono fun t ht ↦ hbound t ht)
    have hpos : 0 < |(P 0 (1, 0)).1| * Real.exp C₁ :=
      mul_pos (abs_pos.mpr ha) (Real.exp_pos C₁)
    linarith
  have hsub_fst : ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)).1 = 1 := by
    simp [hP0_fst]
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    ((hbot.sub_const (κ / 2)).eventually (Iic_mem_nhds
      (show lNeg - κ / 2 < (lNeg - κ / 2) / 2 by linarith)))
  let Tneg : ℝ := min T₀ 0
  have hTneg_np : Tneg ≤ 0 := min_le_right _ _
  let C₀ : ℝ := ∫ u in Tneg..(0 : ℝ), (p u - κ / 2)
  have hback_ge : ∀ t ≤ Tneg, Real.exp (-C₀) ≤ N * Real.exp (ν * t) := by
    intro t ht
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ p u - κ / 2) volume a b :=
      fun a b ↦ (hp.sub continuous_const).intervalIntegrable a b
    have hsub_le : ∫ u in t..Tneg, (p u - κ / 2) ≤ 0 := by
      have h : ∫ u in t..Tneg, (p u - κ / 2) ≤ ∫ _ in t..Tneg, (0 : ℝ) :=
        intervalIntegral.integral_mono_on ht (hi t Tneg) intervalIntegrable_const
          fun u hu ↦ by
            have hu0 : u ≤ T₀ := hu.2.trans (min_le_left T₀ 0)
            have := hT₀ u hu0
            linarith
      simpa using h
    have hsum_neg : -C₀ ≤ ∫ u in (0 : ℝ)..t, (p u - κ / 2) := by
      rw [intervalIntegral.integral_symm t 0,
        ← intervalIntegral.integral_add_adjacent_intervals (hi t Tneg) (hi Tneg 0)]
      dsimp only [C₀]
      linarith
    have hinv : Dynamics.contEvolBack T P t 0 ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)) =
        T t 0 ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)) := by
      have happ := Dynamics.apply_contEvolBack (hidem 0 (mem_univ 0))
        (hker 0 (mem_univ 0) t (mem_univ t) (ht.trans hTneg_np))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))
      have hPP : P 0 (P 0 (1, 0)) = P 0 (1, 0) := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem 0 (mem_univ 0)).eq (1, 0)
      have hidem_sub : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0)
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)) =
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0) := by
        simp [hPP]
      rw [hidem_sub] at happ
      have hTt := congrArg (T t 0) happ
      have hcomp := DFunLike.congr_fun (variationalEvol_comp_symm (κ := κ) hp t 0)
        (Dynamics.contEvolBack T P t 0 ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)))
      exact hcomp.symm.trans hTt
    have hfst_ge : Real.exp (-C₀) ≤ (Dynamics.contEvolBack T P t 0
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))).1 := by
      rw [hinv, variationalEvol_apply]
      dsimp only
      rw [hsub_fst, mul_one]
      exact Real.exp_le_exp.mpr hsum_neg
    have hnorm_ge : Real.exp (-C₀) ≤
        ‖(Dynamics.contEvolBack T P t 0).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)‖ := by
      change Real.exp (-C₀) ≤ ‖Dynamics.contEvolBack T P t 0
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0))‖
      have h1 := norm_fst_le (Dynamics.contEvolBack T P t 0
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)))
      rw [Real.norm_eq_abs] at h1
      exact hfst_ge.trans ((le_abs_self _).trans h1)
    have hb := hbwd t (mem_univ t) 0 (mem_univ 0) (ht.trans hTneg_np)
    have hnorm1 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have hrhs : N * (Real.exp 0 / Real.exp t) ^ (-ν) * Real.exp 0 ^ (0 : ℝ) =
        N * Real.exp (ν * t) := by
      rw [Real.exp_zero, Real.rpow_zero, mul_one, one_div, ← Real.exp_neg,
        Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp]
      ring_nf
    rw [hrhs] at hb
    calc Real.exp (-C₀) ≤ ‖(Dynamics.contEvolBack T P t 0).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0) (1, 0)‖ := hnorm_ge
      _ ≤ ‖(Dynamics.contEvolBack T P t 0).comp
            (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P 0)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * Real.exp (ν * t) * 1 := by
          rw [hnorm1]; exact mul_le_mul_of_nonneg_right hb zero_le_one
      _ = N * Real.exp (ν * t) := mul_one _
  have hlim_bot : Tendsto (fun t : ℝ ↦ N * Real.exp (ν * t)) atBot (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hν)).const_mul N
  have hle0 : Real.exp (-C₀) ≤ 0 :=
    ge_of_tendsto hlim_bot ((eventually_le_atBot Tneg).mono fun t ht ↦ hback_ge t ht)
  linarith [Real.exp_pos (-C₀)]

/-- Failure of a global Coppel exponential dichotomy on `ℝ` for a threshold-crossing logistic
pump (`0 < κ`, `0 < γ`, `κ / 2 < pMax`). -/
theorem supercritical_logistic_not_hasUniformDichotomy {κ pMax γ : ℝ} (hκ : 0 < κ)
    (hγ : 0 < γ) (hpMax : κ / 2 < pMax) (tc : ℝ) :
    ¬ Dynamics.HasUniformContMuDichotomyOn univ
      (variationalEvol κ (logisticPump pMax γ tc)) Real.exp :=
  not_hasUniformDichotomy_of_crosses_threshold (continuous_logisticPump pMax γ tc)
    (tendsto_logisticPump_atBot hγ) (by positivity) (tendsto_logisticPump_atTop hγ) hpMax

/-- Early-time uniform exponential stability norm bound on `(-∞, T_neg]`. -/
theorem earlyTime_norm_le {κ δ T_neg : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hp_nn : ∀ t ∈ Iic T_neg, 0 ≤ p t)
    (hearly : ∀ t ∈ Iic T_neg, p t - κ / 2 ≤ -δ)
    {s t : ℝ} (ht : t ∈ Iic T_neg) (hst : s ≤ t) :
    ‖variationalEvol κ p t s‖ ≤ Real.exp (-(min δ (κ / 2)) * (t - s)) :=
  variationalEvol_norm_le_of_bounds hp hst
    (fun _ hu ↦ (hearly _ (hu.2.trans ht)).trans (neg_le_neg (min_le_left _ _)))
    (fun u hu ↦ by linarith [hp_nn u (hu.2.trans ht), min_le_right δ (κ / 2)])

/-- Early-time `HasContMuDichotomyOnWith` on `(-∞, T_neg]` with identity projection. -/
theorem earlyTime_hasContMuDichotomyOnWith {κ δ T_neg : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hp_nn : ∀ t ∈ Iic T_neg, 0 ≤ p t) (hδ : 0 < δ)
    (hearly : ∀ t ∈ Iic T_neg, p t - κ / 2 ≤ -δ) :
    Dynamics.HasContMuDichotomyOnWith (Iic T_neg) (variationalEvol κ p)
      (fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ)) Real.exp (min δ (κ / 2)) 0 1 :=
  hasContMuDichotomyOnWith_id_of_bounds hp hκ hp_nn hδ hearly
    fun _ ht _ hu ↦ hu.2.trans ht

/-- Early-time exponential dichotomy on `(-∞, T_neg]` (purely stable regime). -/
theorem earlyTime_hasContMuDichotomyOn {κ δ T_neg : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hp_nn : ∀ t ∈ Iic T_neg, 0 ≤ p t) (hδ : 0 < δ)
    (hearly : ∀ t ∈ Iic T_neg, p t - κ / 2 ≤ -δ) :
    Dynamics.HasContMuDichotomyOn (Iic T_neg) (variationalEvol κ p) Real.exp (min δ (κ / 2)) 0 :=
  ⟨1, fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ),
    earlyTime_hasContMuDichotomyOnWith hp hκ hp_nn hδ hearly⟩

/-- Early-time uniform exponential dichotomy on `(-∞, T_neg]` for `variationalEvol κ p`. -/
theorem earlyTime_hasUniformDichotomy {κ δ T_neg : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hp_nn : ∀ t ∈ Iic T_neg, 0 ≤ p t) (hδ : 0 < δ)
    (hearly : ∀ t ∈ Iic T_neg, p t - κ / 2 ≤ -δ) :
    Dynamics.HasUniformContMuDichotomyOn (Iic T_neg) (variationalEvol κ p) Real.exp :=
  ⟨min δ (κ / 2), earlyTime_hasContMuDichotomyOn hp hκ hp_nn hδ hearly⟩

/-- For any logistic ramp (`0 < κ`, `0 ≤ pMax`, `0 < γ`), there exists an early half-line
`(-∞, T_neg]` on which the linearized vacuum dynamics are uniformly exponentially stable. -/
theorem earlyTime_logistic_exists_stable_halfLine {κ pMax γ : ℝ} (hκ : 0 < κ)
    (hpMax : 0 ≤ pMax) (hγ : 0 < γ) (tc : ℝ) :
    ∃ T_neg : ℝ, Dynamics.HasUniformContMuDichotomyOn (Iic T_neg)
      (variationalEvol κ (logisticPump pMax γ tc)) Real.exp ∧
      ∀ s t, s ≤ t → t ≤ T_neg →
        ‖variationalEvol κ (logisticPump pMax γ tc) t s‖ ≤ Real.exp (-(κ / 4) * (t - s)) := by
  obtain ⟨T_neg, hT⟩ := eventually_atBot.mp
    ((tendsto_logisticPump_atBot (pMax := pMax) (tc := tc) hγ).eventually
      (Iic_mem_nhds (show (0 : ℝ) < κ / 4 by linarith)))
  have hearly : ∀ t ∈ Iic T_neg, logisticPump pMax γ tc t - κ / 2 ≤ -(κ / 4) := fun t ht ↦ by
    linarith [hT t ht]
  refine ⟨T_neg, earlyTime_hasUniformDichotomy (continuous_logisticPump pMax γ tc) hκ
    (fun t _ ↦ logisticPump_nonneg hpMax γ tc t) (by linarith) hearly, fun s t hst ht ↦ ?_⟩
  have hle := earlyTime_norm_le (continuous_logisticPump pMax γ tc)
    (fun t _ ↦ logisticPump_nonneg hpMax γ tc t) hearly ht hst
  simpa only [show min (κ / 4) (κ / 2) = κ / 4 from min_eq_left (by linarith)] using hle

/-- Late-time saddle dichotomy `HasContMuDichotomyOnWith` on `[T_pos, ∞)` with saddle projection
`saddleProj (ξ, η) = (0, η)`, decay rate `min δ (κ / 2)`, and constant `N = 1`. -/
theorem lateTime_hasContMuDichotomyOnWith {κ δ T_pos : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hδ : 0 < δ) (hpost : ∀ t ∈ Ici T_pos, δ ≤ p t - κ / 2) :
    Dynamics.HasContMuDichotomyOnWith (Ici T_pos) (variationalEvol κ p)
      (fun _ ↦ saddleProj) Real.exp (min δ (κ / 2)) 0 1 := by
  have hν : 0 < min δ (κ / 2) := lt_min hδ (by positivity)
  have hcomm_all : ∀ t s : ℝ, (variationalEvol κ p t s).comp saddleProj =
      saddleProj.comp (variationalEvol κ p t s) := fun t s ↦ by
    ext <;> simp
  have hker_all : ∀ t s : ℝ, Dynamics.RestrictsToKerEquiv (variationalEvol κ p t s)
      saddleProj saddleProj := by
    intro t s
    let f₁ : LinearMap.ker (saddleProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) →L[ℝ]
        LinearMap.ker (saddleProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      ((variationalEvol κ p t s).comp
        (LinearMap.ker (saddleProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).subtypeL).codRestrict _
        fun v ↦ by
          change saddleProj (variationalEvol κ p t s v.1) = 0
          have hv : (v : ℝ × ℝ).2 = 0 := by
            have hkerv : saddleProj v.1 = 0 := v.2
            rw [saddleProj_apply] at hkerv
            exact congrArg Prod.snd hkerv
          ext <;> simp [hv]
    let f₂ : LinearMap.ker (saddleProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) →L[ℝ]
        LinearMap.ker (saddleProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      ((variationalEvol κ p s t).comp
        (LinearMap.ker (saddleProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).subtypeL).codRestrict _
        fun v ↦ by
          change saddleProj (variationalEvol κ p s t v.1) = 0
          have hv : (v : ℝ × ℝ).2 = 0 := by
            have hkerv : saddleProj v.1 = 0 := v.2
            rw [saddleProj_apply] at hkerv
            exact congrArg Prod.snd hkerv
          ext <;> simp [hv]
    refine ⟨ContinuousLinearEquiv.equivOfInverse f₁ f₂ (fun v ↦ Subtype.ext ?_)
      (fun v ↦ Subtype.ext ?_), fun _ ↦ rfl⟩
    · exact DFunLike.congr_fun (variationalEvol_comp_symm hp s t) v.1
    · exact DFunLike.congr_fun (variationalEvol_comp_symm hp t s) v.1
  rw [Dynamics.hasContMuDichotomyOnWith_iff]
  refine ⟨hν, le_rfl, le_rfl, fun _ _ ↦ isIdempotentElem_saddleProj,
    fun t _ s _ _ ↦ hcomm_all t s, fun t _ s _ _ ↦ hker_all t s,
    fun t ht s hs hst ↦ ?_, fun t ht s hs hts ↦ ?_⟩
  · rw [Real.rpow_zero, one_mul, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s)]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
    have hint : IntervalIntegrable (fun u ↦ p u + κ / 2) volume s t :=
      (hp.add continuous_const).intervalIntegrable s t
    have hm : -(∫ u in s..t, (p u + κ / 2)) ≤ -(min δ (κ / 2)) * (t - s) := by
      have hmono : ∫ u in s..t, min δ (κ / 2) ≤ ∫ u in s..t, (p u + κ / 2) :=
        intervalIntegral.integral_mono_on hst intervalIntegrable_const hint
          fun u hu ↦ by
            have hp_ge : δ + κ / 2 ≤ p u := by linarith [hpost u (hs.trans hu.1)]
            linarith [min_le_right δ (κ / 2)]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at hmono
      linarith
    rw [ContinuousLinearMap.comp_apply, saddleProj_apply, variationalEvol_apply, Prod.norm_def]
    simp only [mul_zero, Real.norm_eq_abs, abs_zero, abs_mul, abs_of_pos (Real.exp_pos _),
      max_eq_right (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.mpr hm) ((Real.norm_eq_abs v.2).symm.trans_le (norm_snd_le v))
      (abs_nonneg _) (Real.exp_nonneg _)
  · rw [Real.rpow_zero, one_mul, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (s - t)]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
    have hback : Dynamics.contEvolBack (variationalEvol κ p) (fun _ ↦ saddleProj) t s
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v) =
        variationalEvol κ p t s ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v) := by
      symm
      refine Dynamics.eq_contEvolBack_of_mem_ker isIdempotentElem_saddleProj (hker_all s t) ?_ ?_
      · change saddleProj (variationalEvol κ p t s
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v)) = 0
        ext <;> simp
      · have hidem_sub : (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj)
            ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v) =
            (ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v := by
          ext <;> simp
        rw [hidem_sub]
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
          DFunLike.congr_fun (variationalEvol_comp_symm hp s t)
            ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v)
    rw [ContinuousLinearMap.comp_apply, hback]
    have hint : IntervalIntegrable (fun u ↦ p u - κ / 2) volume t s :=
      (hp.sub continuous_const).intervalIntegrable t s
    have hm : ∫ u in s..t, (p u - κ / 2) ≤ -(min δ (κ / 2)) * (s - t) := by
      have hmono := intervalIntegral.integral_mono_on hts intervalIntegrable_const hint
        fun u hu ↦ (min_le_left δ (κ / 2)).trans (hpost u (ht.trans hu.1))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t)] at hmono
      rw [intervalIntegral.integral_symm t s]
      linarith
    have hcomp_eq : variationalEvol κ p t s
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - saddleProj) v) =
        (Real.exp (∫ u in s..t, (p u - κ / 2)) * v.1, 0) := by
      ext <;> simp
    rw [hcomp_eq, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_zero, abs_mul, abs_of_pos (Real.exp_pos _),
      max_eq_left (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.mpr hm) ((Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v))
      (abs_nonneg _) (Real.exp_nonneg _)

/-- Late-time saddle exponential dichotomy on `[T_pos, ∞)` with rate `min δ (κ / 2)`. -/
theorem lateTime_hasContMuDichotomyOn {κ δ T_pos : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hδ : 0 < δ) (hpost : ∀ t ∈ Ici T_pos, δ ≤ p t - κ / 2) :
    Dynamics.HasContMuDichotomyOn (Ici T_pos) (variationalEvol κ p) Real.exp (min δ (κ / 2)) 0 :=
  ⟨1, fun _ ↦ saddleProj, lateTime_hasContMuDichotomyOnWith hp hκ hδ hpost⟩

/-- Late-time uniform exponential dichotomy on `[T_pos, ∞)`. -/
theorem lateTime_hasUniformDichotomy {κ δ T_pos : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hδ : 0 < δ) (hpost : ∀ t ∈ Ici T_pos, δ ≤ p t - κ / 2) :
    Dynamics.HasUniformContMuDichotomyOn (Ici T_pos) (variationalEvol κ p) Real.exp :=
  ⟨min δ (κ / 2), lateTime_hasContMuDichotomyOn hp hκ hδ hpost⟩

/-- For a supercritical logistic ramp (`0 < κ`, `0 < γ`, `κ / 2 < pMax`), there exists a late
half-line `[T_pos, ∞)` on which `variationalEvol κ (logisticPump pMax γ tc)` admits a uniform
exponential dichotomy of saddle type. -/
theorem lateTime_logistic_exists_saddle_halfLine {κ pMax γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hpMax : κ / 2 < pMax) (tc : ℝ) :
    ∃ T_pos : ℝ, Dynamics.HasUniformContMuDichotomyOn (Ici T_pos)
      (variationalEvol κ (logisticPump pMax γ tc)) Real.exp := by
  obtain ⟨T_pos, hT⟩ := eventually_atTop.mp
    ((tendsto_logisticPump_atTop (tc := tc) hγ).eventually
      (Ici_mem_nhds (show (pMax + κ / 2) / 2 < pMax by linarith)))
  refine ⟨T_pos, lateTime_hasUniformDichotomy (continuous_logisticPump pMax γ tc) hκ
    (show 0 < (pMax - κ / 2) / 2 by linarith) fun t ht ↦ ?_⟩
  linarith [hT t ht]

/-- Linear detuning perturbation operator `B_Δ (x, y) = (Δ * y, -Δ * x)` in the origin
variational equation. -/
noncomputable def detuningCLM (Δ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  Δ • ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) -
    Δ • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- Defining equation for `detuningCLM`. -/
theorem detuningCLM_def (Δ : ℝ) :
    detuningCLM Δ =
      Δ • ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) -
        Δ • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  unfold detuningCLM; rfl

/-- Applied evaluation formula for `detuningCLM`. -/
@[simp]
theorem detuningCLM_apply (Δ : ℝ) (v : ℝ × ℝ) : detuningCLM Δ v = (Δ * v.2, -Δ * v.1) := by
  rw [detuningCLM_def]
  ext <;> simp

/-- Exact operator norm `‖detuningCLM Δ‖ = |Δ|` in the product sup norm. -/
theorem norm_detuningCLM (Δ : ℝ) : ‖detuningCLM Δ‖ = |Δ| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg Δ) fun v ↦ ?_
    rw [Prod.norm_def, detuningCLM_apply]
    simp only [Real.norm_eq_abs, abs_mul, abs_neg]
    exact max_le
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs v.2).symm.trans_le (norm_snd_le v))
        (abs_nonneg Δ))
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v))
        (abs_nonneg Δ))
  · have h := (detuningCLM Δ).le_opNorm (1, 1)
    have hnorm11 : ‖((1, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have hnormB : ‖detuningCLM Δ (1, 1)‖ = |Δ| := by
      rw [detuningCLM_apply, Prod.norm_def]
      simp [Real.norm_eq_abs]
    rwa [hnorm11, mul_one, hnormB] at h

/-- Decomposition of the detuned origin Jacobian `kpoOriginJacobianCLM κ Δ (p t)` into the
resonant generator plus `detuningCLM Δ`. -/
theorem kpoOriginJacobianCLM_eq_variationalGen_add_detuningCLM (κ Δ : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    kpoOriginJacobianCLM κ Δ (p t) = variationalGen κ p t + detuningCLM Δ := by
  ext <;> simp [kpoOriginJacobianCLM_apply]

/-- Linear ODE propagator for the detuned variational equation
`z' = kpoOriginJacobianCLM κ Δ (p t) z`. -/
noncomputable def detunedVariationalEvol (κ Δ : ℝ) (p : ℝ → ℝ) (t s : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  Dynamics.linearODEEvol (fun τ ↦ kpoOriginJacobianCLM κ Δ (p τ)) t s

/-- Defining equation for `detunedVariationalEvol`. -/
theorem detunedVariationalEvol_def (κ Δ : ℝ) (p : ℝ → ℝ) :
    detunedVariationalEvol κ Δ p =
      Dynamics.linearODEEvol (fun τ ↦ kpoOriginJacobianCLM κ Δ (p τ)) := by
  funext t s; unfold detunedVariationalEvol; rfl

/-- Applied defining equation for `detunedVariationalEvol`. -/
@[simp]
theorem detunedVariationalEvol_apply (κ Δ : ℝ) (p : ℝ → ℝ) (t s : ℝ) (v : ℝ × ℝ) :
    detunedVariationalEvol κ Δ p t s v =
      Dynamics.linearODEEvol (fun τ ↦ kpoOriginJacobianCLM κ Δ (p τ)) t s v := by
  rw [detunedVariationalEvol_def]

/-- Continuity of the detuned variational generator `t ↦ kpoOriginJacobianCLM κ Δ (p t)` when `p`
is continuous. -/
theorem continuous_detunedVariationalGen {κ Δ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    Continuous (fun t ↦ kpoOriginJacobianCLM κ Δ (p t)) := by
  have heq : (fun t ↦ kpoOriginJacobianCLM κ Δ (p t)) =
      fun t ↦ variationalGen κ p t + detuningCLM Δ :=
    funext (kpoOriginJacobianCLM_eq_variationalGen_add_detuningCLM κ Δ p)
  rw [heq]
  exact (continuous_variationalGen hp).add continuous_const

/-- At `Δ = 0`, `detunedVariationalEvol κ 0 p` reduces to `variationalEvol κ p`. -/
theorem detunedVariationalEvol_zero_detuning {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    detunedVariationalEvol κ 0 p = variationalEvol κ p := by
  rw [detunedVariationalEvol_def]
  have hgen : (fun τ ↦ kpoOriginJacobianCLM κ 0 (p τ)) = variationalGen κ p :=
    funext fun τ ↦ (variationalGen_def κ p τ).symm
  rw [hgen, ← variationalEvol_eq_linearODEEvol hp]

/-- `detunedVariationalEvol κ Δ p` is the linear ODE propagator of
`t ↦ kpoOriginJacobianCLM κ Δ (p t)` whenever `p` is continuous. -/
theorem isLinearODEEvol_detunedVariationalEvol {κ Δ : ℝ} {p : ℝ → ℝ} (hp : Continuous p) :
    Dynamics.IsLinearODEEvol (fun t ↦ kpoOriginJacobianCLM κ Δ (p t))
      (detunedVariationalEvol κ Δ p) := by
  rw [detunedVariationalEvol_def]
  exact Dynamics.isLinearODEEvol_linearODEEvol (continuous_detunedVariationalGen hp)

/-- `detunedVariationalEvol κ Δ p` is a whole-line continuous-time evolution family whenever `p`
is continuous. -/
theorem isWholeLineEvolutionFamily_detunedVariationalEvol {κ Δ : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) :
    Dynamics.IsWholeLineEvolutionFamily (detunedVariationalEvol κ Δ p) :=
  (isLinearODEEvol_detunedVariationalEvol hp).isWholeLineEvolutionFamily
    (continuous_detunedVariationalGen hp)

private lemma isEvolutionFamilyOn_of_isWholeLine {I : Set ℝ} {T : ℝ → ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hT : Dynamics.IsWholeLineEvolutionFamily T) :
    Dynamics.IsEvolutionFamilyOn I T := by
  rw [Dynamics.isWholeLineEvolutionFamily_iff, Dynamics.isEvolutionFamilyOn_iff] at hT
  rw [Dynamics.isEvolutionFamilyOn_iff]
  exact ⟨fun t _ ↦ hT.1 t (mem_univ t),
    fun t _ s _ r _ hrs hst ↦ hT.2.1 t (mem_univ t) s (mem_univ s) r (mem_univ r) hrs hst,
    fun s _ v ↦ (hT.2.2 s (mem_univ s) v).mono fun _ ht ↦ ⟨mem_univ _, ht.2⟩⟩

private lemma isPerturbedWholeLineEvol_of_isLinearODEEvol_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {T T_B : ℝ → ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hB : Continuous B)
    (hT : Dynamics.IsLinearODEEvol A T)
    (hTB : Dynamics.IsLinearODEEvol (fun t ↦ A t + B t) T_B) :
    Dynamics.IsPerturbedWholeLineEvol T B T_B := by
  rw [Dynamics.isPerturbedWholeLineEvol_iff, Dynamics.isPerturbedEvolOn_iff]
  intro t _ s _ _ v
  have hT_cont : Continuous (fun r ↦ T t r) := continuous_iff_continuousAt.mpr fun r ↦
    (hT.hasDerivAt_snd hA t r).continuousAt
  have hTB_cont : Continuous (fun r ↦ T_B r s v) := continuous_iff_continuousAt.mpr fun r ↦
    ((hTB.hasDerivAt_fst r s).clm_apply (hasDerivAt_const r v)).continuousAt
  have hderiv : ∀ r ∈ uIcc s t, HasDerivAt (fun τ ↦ T t τ (T_B τ s v))
      (T t r (B r (T_B r s v))) r := by
    intro r _
    have h1 := hT.hasDerivAt_snd hA t r
    have h2 : HasDerivAt (fun τ ↦ T_B τ s v) ((A r + B r) (T_B r s v)) r := by
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (hTB.hasDerivAt_fst r s).clm_apply (hasDerivAt_const r v)
    refine (h1.clm_apply h2).congr_deriv ?_
    simp [ContinuousLinearMap.comp_apply, map_add]
  have hint : IntervalIntegrable (fun r ↦ T t r (B r (T_B r s v))) volume s t := by
    have hc : Continuous (fun r ↦ T t r (B r (T_B r s v))) :=
      hT_cont.clm_apply (hB.clm_apply hTB_cont)
    exact hc.intervalIntegrable s t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hT.diag t, hTB.diag s, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- `detunedVariationalEvol κ Δ p` satisfies the variation-of-constants equation
`Dynamics.IsPerturbedWholeLineEvol` relative to `variationalEvol κ p` and `detuningCLM Δ`. -/
theorem isPerturbedWholeLineEvol_detunedVariationalEvol {κ Δ : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) :
    Dynamics.IsPerturbedWholeLineEvol (variationalEvol κ p) (fun _ ↦ detuningCLM Δ)
      (detunedVariationalEvol κ Δ p) := by
  refine isPerturbedWholeLineEvol_of_isLinearODEEvol_add (continuous_variationalGen hp)
    continuous_const (isLinearODEEvol_variationalEvol hp) ?_
  have heq : (fun t ↦ variationalGen κ p t + detuningCLM Δ) =
      fun t ↦ kpoOriginJacobianCLM κ Δ (p t) :=
    funext fun t ↦ (kpoOriginJacobianCLM_eq_variationalGen_add_detuningCLM κ Δ p t).symm
  rw [heq]
  exact isLinearODEEvol_detunedVariationalEvol hp

/-- Roughness of exponential dichotomy in the subcritical regime on `ℝ`: for any
`0 < α < min δ (κ / 2)`, there exists `c₀ > 0` such that all detunings `|Δ| ≤ c₀` preserve a
uniform exponential dichotomy with decay rate `α`. -/
theorem subcritical_detuned_hasContMuDichotomyOn {κ δ α : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) (hκ : 0 < κ) (hp_nn : ∀ t, 0 ≤ p t) (hδ : 0 < δ)
    (hsub : ∀ t, p t - κ / 2 ≤ -δ) (hα_pos : 0 < α) (hα_lt : α < min δ (κ / 2)) :
    ∃ c₀ > 0, ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
      Dynamics.HasContMuDichotomyOn univ (detunedVariationalEvol κ Δ p) Real.exp α 0 := by
  obtain ⟨c₀, hc₀, hrob⟩ := Dynamics.exists_small_perturbation_hasContMuDichotomyOn_univ_exp
    (isWholeLineEvolutionFamily_variationalEvol hp)
    ⟨1, fun _ ↦ ContinuousLinearMap.id ℝ (ℝ × ℝ),
      subcritical_hasContMuDichotomyOnWith hp hκ hp_nn hδ hsub⟩
    hα_pos hα_lt
  refine ⟨c₀, hc₀, fun {Δ} hΔ ↦ hrob hΔ
    (isWholeLineEvolutionFamily_detunedVariationalEvol hp)
    (isPerturbedWholeLineEvol_detunedVariationalEvol hp)
    continuous_const fun t ↦ ?_⟩
  rw [norm_detuningCLM Δ, neg_zero, zero_mul, Real.exp_zero, mul_one]

/-- Existential roughness of uniform exponential dichotomy in the subcritical regime on `ℝ` for
sufficiently small nonzero detuning `|Δ| ≤ c₀`. -/
theorem subcritical_detuned_hasUniformDichotomy {κ : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hp_nn : ∀ t, 0 ≤ p t) (hsub : ∃ δ > 0, ∀ t, p t - κ / 2 ≤ -δ) :
    ∃ c₀ > 0, ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
      Dynamics.HasUniformContMuDichotomyOn univ (detunedVariationalEvol κ Δ p) Real.exp := by
  obtain ⟨δ, hδ, hle⟩ := hsub
  have hν : 0 < min δ (κ / 2) := lt_min hδ (by positivity)
  obtain ⟨c₀, hc₀, hrob⟩ := subcritical_detuned_hasContMuDichotomyOn hp hκ hp_nn hδ hle
    (half_pos hν) (half_lt_self hν)
  exact ⟨c₀, hc₀, fun hΔ ↦ ⟨min δ (κ / 2) / 2, hrob hΔ⟩⟩

/-- Subcritical logistic pump under sufficiently small nonzero detuning preserves a uniform
exponential dichotomy on `ℝ`. -/
theorem subcritical_logistic_detuned_hasUniformDichotomy {κ pMax γ : ℝ} (hκ : 0 < κ)
    (hpMax : 0 < pMax) (hlt : pMax < κ / 2) (tc : ℝ) :
    ∃ c₀ > 0, ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
      Dynamics.HasUniformContMuDichotomyOn univ
        (detunedVariationalEvol κ Δ (logisticPump pMax γ tc)) Real.exp :=
  subcritical_detuned_hasUniformDichotomy (continuous_logisticPump pMax γ tc) hκ
    (logisticPump_nonneg hpMax.le γ tc)
    ⟨κ / 2 - pMax, sub_pos.mpr hlt, fun t ↦ by linarith [logisticPump_lt_pMax hpMax γ tc t]⟩

/-- Quantitative roughness of the post-threshold saddle dichotomy on `[T_pos, ∞)` under nonzero
detuning `|Δ| ≤ ((min δ (κ / 2)) ^ 2 - α ^ 2) / (8 * min δ (κ / 2))`. -/
theorem lateTime_detuned_hasContMuDichotomyOn_of_le {κ δ α T_pos Δ : ℝ} {p : ℝ → ℝ}
    (hp : Continuous p) (hκ : 0 < κ) (hδ : 0 < δ)
    (hpost : ∀ t ∈ Ici T_pos, δ ≤ p t - κ / 2) (hα_pos : 0 < α)
    (hα_lt : α < min δ (κ / 2))
    (hΔ : |Δ| ≤ ((min δ (κ / 2)) ^ 2 - α ^ 2) / (8 * min δ (κ / 2))) :
    Dynamics.HasContMuDichotomyOn (Ici T_pos) (detunedVariationalEvol κ Δ p) Real.exp α 0 := by
  have hν : 0 < min δ (κ / 2) := lt_min hδ (by positivity)
  have hsmall : 4 * |Δ| * 1 * min δ (κ / 2) ≤ (min δ (κ / 2) ^ 2 - α ^ 2) / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 8 * min δ (κ / 2))).mp hΔ
    linarith
  exact Dynamics.hasContMuDichotomyOn_of_exp_perturbation measurableSet_Ici (IsUpperSet.Ici T_pos)
    (isEvolutionFamilyOn_of_isWholeLine (isWholeLineEvolutionFamily_variationalEvol hp))
    (isEvolutionFamilyOn_of_isWholeLine
      (isWholeLineEvolutionFamily_detunedVariationalEvol hp))
    ((isPerturbedWholeLineEvol_detunedVariationalEvol hp).mono (subset_univ _))
    (lateTime_hasContMuDichotomyOnWith hp hκ hδ hpost)
    continuous_const.continuousOn
    (c := |Δ|) (fun t _ ↦ by
      rw [norm_detuningCLM Δ, neg_zero, zero_mul, Real.exp_zero, mul_one])
    hα_pos hα_lt hsmall

/-- Existential roughness of the post-threshold saddle exponential dichotomy on `[T_pos, ∞)`
for sufficiently small nonzero detuning `|Δ| ≤ c₀`. -/
theorem lateTime_detuned_hasUniformDichotomy {κ δ T_pos : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (hκ : 0 < κ) (hδ : 0 < δ) (hpost : ∀ t ∈ Ici T_pos, δ ≤ p t - κ / 2) :
    ∃ c₀ > 0, ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
      Dynamics.HasUniformContMuDichotomyOn (Ici T_pos) (detunedVariationalEvol κ Δ p) Real.exp := by
  have hν : 0 < min δ (κ / 2) := lt_min hδ (by positivity)
  have hc₀ : 0 < (min δ (κ / 2) ^ 2 - (min δ (κ / 2) / 2) ^ 2) / (8 * min δ (κ / 2)) :=
    div_pos (by nlinarith) (by positivity)
  refine ⟨_, hc₀, fun hΔ ↦ ⟨min δ (κ / 2) / 2,
    lateTime_detuned_hasContMuDichotomyOn_of_le hp hκ hδ hpost
      (half_pos hν) (half_lt_self hν) hΔ⟩⟩

/-- Post-threshold logistic ramp persistence under sufficiently small nonzero detuning on a late
half-line `[T_pos, ∞)`. -/
theorem lateTime_logistic_detuned_hasUniformDichotomy {κ pMax γ : ℝ} (hκ : 0 < κ)
    (hγ : 0 < γ) (hpMax : κ / 2 < pMax) (tc : ℝ) :
    ∃ T_pos c₀ : ℝ, 0 < c₀ ∧ ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
      Dynamics.HasUniformContMuDichotomyOn (Ici T_pos)
        (detunedVariationalEvol κ Δ (logisticPump pMax γ tc)) Real.exp := by
  obtain ⟨T_pos, hT⟩ := eventually_atTop.mp
    ((tendsto_logisticPump_atTop (tc := tc) hγ).eventually
      (Ici_mem_nhds (show (pMax + κ / 2) / 2 < pMax by linarith)))
  obtain ⟨c₀, hc₀, hrob⟩ := lateTime_detuned_hasUniformDichotomy
    (continuous_logisticPump pMax γ tc) hκ (show 0 < (pMax - κ / 2) / 2 by linarith)
    fun t ht ↦ by linarith [hT t ht]
  exact ⟨T_pos, c₀, hc₀, hrob⟩

end DichotomyRegimes

end Papers.arxiv_2604_24042

end
