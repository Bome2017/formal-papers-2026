module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Inverse construction of
   exact atmospheric models and the 3.7--4.4\,mHz acoustic resonances", arXiv:2610.07073 (v1),
   https://arxiv.org/abs/2610.07073v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_07073/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertically Propagating Acoustic–Gravity Waves and Klein–Gordon Reduction

Formalizes Section 2 of O. V. Kaptsov, *"Inverse construction of exact
atmospheric models and the 3.7--4.4\,mHz acoustic resonances"* (`arXiv:2610.07073v1`):

1. Hydrostatic background equilibrium `p₀' = -ρ₀ g` and adiabatic sound speed `c^2 = γ p₀ / ρ₀`.
2. Reduction of the horizontally uniform linearised inviscid Euler equations
   to the vertical wave equation `w_{tt} = c(z)^2 w_{zz} - γ g w_z` and
   pressure relation `p_t = -ρ₀ c^2 w_z + ρ₀ g w`.
3. Travel-time coordinate transformation `dz/dτ = c(τ)` and Liouville gauge substitution
   `w(z(τ), t) = φ(τ) u(τ, t)` (`\dot{φ} = \frac12 a φ`) yielding the Klein–Gordon equation
   `u_{tt} = u_{ττ} - Q(τ) u` with `Q = \frac14 a^2 - \frac12 \dot{a}`,
   together with the isothermal acoustic cut-off `Q = (γ g / (2 c_0))^2`.

## Main declarations

* `Papers.arxiv_2610_07073.isHydrostaticEquilibrium`,
  `Papers.arxiv_2610_07073.soundSpeedSq`,
  `Papers.arxiv_2610_07073.idealGasSoundSpeedSq`.
* `Papers.arxiv_2610_07073.isLinearisedVerticalWave`,
  `Papers.arxiv_2610_07073.verticalWaveResidual`,
  `Papers.arxiv_2610_07073.pressure_deriv_t_of_linearisedVerticalWave`,
  `Papers.arxiv_2610_07073.verticalWaveResidual_eq_zero_of_linearisedVerticalWave`.
* `Papers.arxiv_2610_07073.travelTimeCoeff`,
  `Papers.arxiv_2610_07073.travelTimePotential`,
  `Papers.arxiv_2610_07073.kleinGordonResidual`,
  `Papers.arxiv_2610_07073.travelTime_verticalWave_eq_kleinGordon`,
  `Papers.arxiv_2610_07073.isothermalCutoffSq`,
  `Papers.arxiv_2610_07073.travelTimePotential_const`.

## Source correspondence

* `resonances.tex`, `\label{sec:form}`:
  - Background relations (`p_0' = -ρ_0 g`, `c^2 = γ p_0 / ρ_0 = γ R T / M`):
    `isHydrostaticEquilibrium`, `soundSpeedSq`, `idealGasSoundSpeedSq`.
  - `\label{eq:lin}` and `\label{eq:vert}`: `isLinearisedVerticalWave`,
    `verticalWaveResidual`, `pressure_deriv_t_of_linearisedVerticalWave`,
    `verticalWaveResidual_eq_zero_of_linearisedVerticalWave`.
  - `\label{eq:KG}` and isothermal cut-off: `travelTimeCoeff`, `travelTimePotential`,
    `kleinGordonResidual`, `travelTime_verticalWave_eq_kleinGordon`, `isothermalCutoffSq`,
    `travelTimePotential_const`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_07073

/-! ### 1. Hydrostatic Background and Linearised Vertical System -/

/-- Hydrostatic equilibrium `p₀'(z) = -ρ₀(z) g` on an altitude set `J`. -/
def isHydrostaticEquilibrium (g : ℝ) (p₀ ρ₀ : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ z ∈ J, deriv p₀ z = -(ρ₀ z * g)

/-- Squared adiabatic sound speed `c^2(z) = γ p₀(z) / ρ₀(z)`. -/
noncomputable def soundSpeedSq (γ : ℝ) (p₀ ρ₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  γ * p₀ z / ρ₀ z

/-- Definitional formula for `soundSpeedSq`. -/
theorem soundSpeedSq_def (γ : ℝ) (p₀ ρ₀ : ℝ → ℝ) (z : ℝ) :
    soundSpeedSq γ p₀ ρ₀ z = γ * p₀ z / ρ₀ z := rfl

/-- Ideal-gas squared sound speed `γ R T / M`. -/
noncomputable def idealGasSoundSpeedSq (γ R T M : ℝ) : ℝ :=
  γ * R * T / M

/-- Definitional formula for `idealGasSoundSpeedSq`. -/
theorem idealGasSoundSpeedSq_def (γ R T M : ℝ) :
    idealGasSoundSpeedSq γ R T M = γ * R * T / M := rfl

/-- Horizontally uniform specialisation of the linearised inviscid acoustic–gravity system
on `J × ℝ`: vertical momentum `ρ₀ w_t = -p_z - ρ g`, mass continuity
`ρ_t + (ρ₀ w)_z = 0`, and adiabatic pressure relation `p_t + w p₀' = c^2 (ρ_t + w ρ₀')`. -/
def isLinearisedVerticalWave (g : ℝ) (p₀ ρ₀ cSq : ℝ → ℝ) (w p ρ : ℝ → ℝ → ℝ)
    (J : Set ℝ) : Prop :=
  (∀ z ∈ J, ∀ t : ℝ, ρ₀ z * deriv (w z) t = -deriv (fun z' ↦ p z' t) z - ρ z t * g) ∧
    (∀ z ∈ J, ∀ t : ℝ, deriv (ρ z) t + deriv (fun z' ↦ ρ₀ z' * w z' t) z = 0) ∧
    (∀ z ∈ J, ∀ t : ℝ,
      deriv (p z) t + w z t * deriv p₀ z =
        cSq z * (deriv (ρ z) t + w z t * deriv ρ₀ z))

/-- Residual of the vertical acoustic–gravity wave equation
`w_{tt} - (c(z)^2 w_{zz} - γ g w_z)`. -/
noncomputable def verticalWaveResidual (γ g : ℝ) (c : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (z t : ℝ) : ℝ :=
  deriv (deriv (w z)) t -
    ((c z) ^ 2 * deriv (deriv (fun z' ↦ w z' t)) z - γ * g * deriv (fun z' ↦ w z' t) z)

/-- Definitional formula for `verticalWaveResidual`. -/
theorem verticalWaveResidual_def (γ g : ℝ) (c : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    verticalWaveResidual γ g c w z t =
      deriv (deriv (w z)) t -
        ((c z) ^ 2 * deriv (deriv (fun z' ↦ w z' t)) z -
          γ * g * deriv (fun z' ↦ w z' t) z) := rfl

/-- Eliminating `ρ_t` between the continuity and adiabatic equations yields
`p_t = -ρ₀ c^2 w_z + ρ₀ g w` under hydrostatic equilibrium `p₀' = -ρ₀ g`. -/
theorem pressure_deriv_t_of_linearisedVerticalWave {g : ℝ} {p₀ ρ₀ cSq : ℝ → ℝ}
    {w p ρ : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hhyd : isHydrostaticEquilibrium g p₀ ρ₀ J)
    (hwave : isLinearisedVerticalWave g p₀ ρ₀ cSq w p ρ J)
    {z t : ℝ} (hz : z ∈ J) (hρ₀ : DifferentiableAt ℝ ρ₀ z)
    (hwz : DifferentiableAt ℝ (fun z' ↦ w z' t) z) :
    deriv (p z) t = -(ρ₀ z * cSq z * deriv (fun z' ↦ w z' t) z) + ρ₀ z * g * w z t := by
  obtain ⟨_, hcont, had⟩ := hwave
  have hcont_zt := hcont z hz t
  have had_zt := had z hz t
  have hprod : deriv (fun z' ↦ ρ₀ z' * w z' t) z =
      deriv ρ₀ z * w z t + ρ₀ z * deriv (fun z' ↦ w z' t) z :=
    (hρ₀.hasDerivAt.fun_mul hwz.hasDerivAt).deriv
  have hρt : deriv (ρ z) t + w z t * deriv ρ₀ z = -(ρ₀ z * deriv (fun z' ↦ w z' t) z) := by
    linarith
  rw [hρt, hhyd z hz] at had_zt
  linarith

private lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x :=
  hf.derivWithin (m := 1) (by norm_num)

private lemma deriv_partial_swap {F : ℝ × ℝ → ℝ} {z t : ℝ}
    (hF : ContDiffAt ℝ 2 F (z, t)) :
    deriv (fun z' ↦ deriv (fun t' ↦ F (z', t')) t) z =
      deriv (fun t' ↦ deriv (fun z' ↦ F (z', t')) z) t := by
  have hz_eq : ∀ z', ContDiffAt ℝ 2 F (z', t) →
      deriv (fun t' ↦ F (z', t')) t = fderiv ℝ F (z', t) (0, 1) := by
    intro z' hF'
    have hcomp : HasDerivAt (fun t' ↦ F (z', t')) (fderiv ℝ F (z', t) (0, 1)) t := by
      have h1 : HasDerivAt (fun t' : ℝ ↦ (z', t')) (0, 1) t :=
        (hasDerivAt_const t z').prodMk (hasDerivAt_id' t)
      exact (hF'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1
    exact hcomp.deriv
  have ht_eq : ∀ t', ContDiffAt ℝ 2 F (z, t') →
      deriv (fun z' ↦ F (z', t')) z = fderiv ℝ F (z, t') (1, 0) := by
    intro t' hF'
    have hcomp : HasDerivAt (fun z' : ℝ ↦ F (z', t')) (fderiv ℝ F (z, t') (1, 0)) z := by
      have h1 : HasDerivAt (fun z' : ℝ ↦ (z', t')) (1, 0) z :=
        (hasDerivAt_id' z).prodMk (hasDerivAt_const z t')
      exact (hF'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z h1
    exact hcomp.deriv
  have hev_z : (fun z' ↦ deriv (fun t' ↦ F (z', t')) t) =ᶠ[𝓝 z]
      fun z' ↦ fderiv ℝ F (z', t) (0, 1) := by
    have hcont_line : ContinuousAt (fun z' : ℝ ↦ (z', t)) z :=
      (continuousAt_id' z).prodMk continuousAt_const
    filter_upwards [hcont_line.eventually (hF.eventually (by simp))] with z' hz'
    exact hz_eq z' hz'
  have hev_t : (fun t' ↦ deriv (fun z' ↦ F (z', t')) z) =ᶠ[𝓝 t]
      fun t' ↦ fderiv ℝ F (z, t') (1, 0) := by
    have hcont_line : ContinuousAt (fun t' : ℝ ↦ (z, t')) t :=
      continuousAt_const.prodMk (continuousAt_id' t)
    filter_upwards [hcont_line.eventually (hF.eventually (by simp))] with t' ht'
    exact ht_eq t' ht'
  rw [hev_z.deriv_eq, hev_t.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (z, t) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hd1 : HasDerivAt (fun z' ↦ fderiv ℝ F (z', t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (z, t) (1, 0) (0, 1)) z := by
    have h1 : HasDerivAt (fun z' : ℝ ↦ (z', t)) (1, 0) z :=
      (hasDerivAt_id' z).prodMk (hasDerivAt_const z t)
    have h2 : HasDerivAt (fun z' ↦ fderiv ℝ F (z', t))
        (fderiv ℝ (fderiv ℝ F) (z, t) (1, 0)) z :=
      hdf.hasFDerivAt.comp_hasDerivAt z h1
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt z h2
  have hd2 : HasDerivAt (fun t' ↦ fderiv ℝ F (z, t') (1, 0))
      (fderiv ℝ (fderiv ℝ F) (z, t) (0, 1) (1, 0)) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ (z, t')) (0, 1) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun t' ↦ fderiv ℝ F (z, t'))
        (fderiv ℝ (fderiv ℝ F) (z, t) (0, 1)) t :=
      hdf.hasFDerivAt.comp_hasDerivAt t h1
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt t h2
  rw [hd1.deriv, hd2.deriv]
  exact hF.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)

/-- Eliminating `ρ` and `p` from the horizontally uniform linearised inviscid system
under hydrostatic equilibrium `p₀' = -ρ₀ g` and `c^2 = γ p₀ / ρ₀` yields the vertical
acoustic–gravity wave equation `w_{tt} = c(z)^2 w_{zz} - γ g w_z`. -/
theorem verticalWaveResidual_eq_zero_of_linearisedVerticalWave {γ g : ℝ}
    {p₀ ρ₀ c : ℝ → ℝ} {w p ρ : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hp₀ : ContDiffOn ℝ 1 p₀ J) (hρ₀ : ContDiffOn ℝ 1 ρ₀ J)
    (hρ₀_ne : ∀ z ∈ J, ρ₀ z ≠ 0)
    (hhyd : isHydrostaticEquilibrium g p₀ ρ₀ J)
    (hcSq : ∀ z ∈ J, (c z) ^ 2 = soundSpeedSq γ p₀ ρ₀ z)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (J ×ˢ univ))
    (hp : ContDiffOn ℝ 2 (Function.uncurry p) (J ×ˢ univ))
    (hρ : ∀ z ∈ J, ∀ t : ℝ, DifferentiableAt ℝ (ρ z) t)
    (hwave : isLinearisedVerticalWave g p₀ ρ₀ (fun z ↦ (c z) ^ 2) w p ρ J)
    {z : ℝ} (hz : z ∈ J) (t : ℝ) :
    verticalWaveResidual γ g c w z t = 0 := by
  have ⟨hmom, hcont, _⟩ := hwave
  have hJU : J ×ˢ (univ : Set ℝ) ∈ 𝓝 (z, t) :=
    (hJ.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩
  have hw_at : ContDiffAt ℝ 2 (Function.uncurry w) (z, t) := hw.contDiffAt hJU
  have hp_at : ContDiffAt ℝ 2 (Function.uncurry p) (z, t) := hp.contDiffAt hJU
  have hρ₀_at : ContDiffAt ℝ 1 ρ₀ z := hρ₀.contDiffAt (hJ.mem_nhds hz)
  have hp₀_at : ContDiffAt ℝ 1 p₀ z := hp₀.contDiffAt (hJ.mem_nhds hz)
  have hρ₀_diff : DifferentiableAt ℝ ρ₀ z := hρ₀_at.differentiableAt (by simp)
  have hp₀_diff : DifferentiableAt ℝ p₀ z := hp₀_at.differentiableAt (by simp)
  have hwz_at : ∀ z' ∈ J, ContDiffAt ℝ 2 (fun t' ↦ w z' t') t := fun z' hz' ↦
    (hw.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hz', trivial⟩)).comp t
      (contDiffAt_const.prodMk contDiffAt_id)
  have hwt_at : ContDiffAt ℝ 2 (fun z' ↦ w z' t) z :=
    hw_at.comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hwt_diff : DifferentiableAt ℝ (fun z' ↦ w z' t) z :=
    hwt_at.differentiableAt (by simp)
  have hwt'_diff : DifferentiableAt ℝ (deriv (fun z' ↦ w z' t)) z :=
    (contDiffAt_deriv hwt_at).differentiableAt (by simp)
  have hmom_ev : (fun t' ↦ ρ₀ z * deriv (w z) t') =ᶠ[𝓝 t]
      fun t' ↦ -deriv (fun z' ↦ p z' t') z - ρ z t' * g :=
    Filter.Eventually.of_forall fun t' ↦ hmom z hz t'
  have hmom_dt : ρ₀ z * deriv (deriv (w z)) t =
      -deriv (fun t' ↦ deriv (fun z' ↦ p z' t') z) t - deriv (ρ z) t * g := by
    have hd1 : HasDerivAt (fun t' ↦ ρ₀ z * deriv (w z) t')
        (ρ₀ z * deriv (deriv (w z)) t) t :=
      ((contDiffAt_deriv (hwz_at z hz)).differentiableAt (by simp)).hasDerivAt.const_mul (ρ₀ z)
    rw [← hd1.deriv, hmom_ev.deriv_eq]
    have hpz_t_diff : DifferentiableAt ℝ (fun t' ↦ deriv (fun z' ↦ p z' t') z) t := by
      have hev : (fun t' ↦ deriv (fun z' ↦ p z' t') z) =ᶠ[𝓝 t]
          fun t' ↦ fderiv ℝ (Function.uncurry p) (z, t') (1, 0) := by
        filter_upwards [(continuousAt_const.prodMk (continuousAt_id' t)).eventually
          (hp_at.eventually (by simp))] with t' ht'
        have h1 : HasDerivAt (fun z' : ℝ ↦ (z', t')) (1, 0) z :=
          (hasDerivAt_id' z).prodMk (hasDerivAt_const z t')
        exact ((ht'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z h1).deriv
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have hdf := (hp_at.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).differentiableAt).comp t
        (hdf.comp t ((differentiableAt_const z).prodMk (hasDerivAt_id' t).differentiableAt))
    exact ((hpz_t_diff.hasDerivAt.neg).fun_sub ((hρ z hz t).hasDerivAt.mul_const g)).deriv
  have hp_swap := deriv_partial_swap hp_at
  simp only [Function.uncurry_apply_pair] at hp_swap
  have hpt_ev : (fun z' ↦ deriv (p z') t) =ᶠ[𝓝 z]
      fun z' ↦ -(γ * p₀ z' * deriv (fun z'' ↦ w z'' t) z') + ρ₀ z' * g * w z' t := by
    filter_upwards [hJ.mem_nhds hz] with z' hz'
    have hρ₀'_diff : DifferentiableAt ℝ ρ₀ z' :=
      (hρ₀.contDiffAt (hJ.mem_nhds hz')).differentiableAt (by simp)
    have hwz'_diff : DifferentiableAt ℝ (fun z'' ↦ w z'' t) z' :=
      ((hw.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hz', trivial⟩)).comp z'
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hpr := pressure_deriv_t_of_linearisedVerticalWave hhyd hwave hz' hρ₀'_diff hwz'_diff
    rw [hcSq z' hz', soundSpeedSq_def] at hpr
    have hne' := hρ₀_ne z' hz'
    rw [hpr]; field_simp [hne']
  have hpzt : deriv (fun z' ↦ deriv (p z') t) z =
      -(γ * deriv p₀ z * deriv (fun z' ↦ w z' t) z +
        γ * p₀ z * deriv (deriv (fun z' ↦ w z' t)) z) +
      (deriv ρ₀ z * g * w z t + ρ₀ z * g * deriv (fun z' ↦ w z' t) z) := by
    rw [hpt_ev.deriv_eq]
    have h1 : HasDerivAt (fun z' ↦ γ * p₀ z' * deriv (fun z'' ↦ w z'' t) z')
        ((γ * deriv p₀ z) * deriv (fun z' ↦ w z' t) z +
          (γ * p₀ z) * deriv (deriv (fun z' ↦ w z' t)) z) z :=
      (hp₀_diff.hasDerivAt.const_mul γ).fun_mul hwt'_diff.hasDerivAt
    have h2 : HasDerivAt (fun z' ↦ ρ₀ z' * g * w z' t)
        ((deriv ρ₀ z * g) * w z t + (ρ₀ z * g) * deriv (fun z' ↦ w z' t) z) z :=
      (hρ₀_diff.hasDerivAt.mul_const g).fun_mul hwt_diff.hasDerivAt
    exact (h1.neg.fun_add h2).deriv
  have hcont_zt := hcont z hz t
  have hρw_z : deriv (fun z' ↦ ρ₀ z' * w z' t) z =
      deriv ρ₀ z * w z t + ρ₀ z * deriv (fun z' ↦ w z' t) z :=
    (hρ₀_diff.hasDerivAt.fun_mul hwt_diff.hasDerivAt).deriv
  have hhyd_z := hhyd z hz
  have hc_z := hcSq z hz
  rw [soundSpeedSq_def] at hc_z
  have hρ₀z := hρ₀_ne z hz
  rw [verticalWaveResidual_def, hc_z]
  have hcancel : ρ₀ z * deriv (deriv (w z)) t =
      ρ₀ z * ((γ * p₀ z / ρ₀ z) * deriv (deriv (fun z' ↦ w z' t)) z -
        γ * g * deriv (fun z' ↦ w z' t) z) := by
    rw [hmom_dt, ← hp_swap, hpzt, hhyd_z]
    have hρt_eq : deriv (ρ z) t = -(deriv ρ₀ z * w z t + ρ₀ z * deriv (fun z' ↦ w z' t) z) := by
      linarith
    rw [hρt_eq]
    field_simp [hρ₀z]; ring
  exact mul_left_cancel₀ hρ₀z (by linarith)

/-! ### 2. Travel-Time Formulation and Klein–Gordon Reduction -/

/-- Auxiliary coefficient `a(τ) = (\dot{c}(τ) + γ g) / c(τ)` in the travel-time coordinate. -/
noncomputable def travelTimeCoeff (γ g : ℝ) (c : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (deriv c τ + γ * g) / c τ

/-- Definitional formula for `travelTimeCoeff`. -/
theorem travelTimeCoeff_def (γ g : ℝ) (c : ℝ → ℝ) (τ : ℝ) :
    travelTimeCoeff γ g c τ = (deriv c τ + γ * g) / c τ := rfl

/-- Klein–Gordon potential `Q(τ) = \frac14 a(τ)^2 - \frac12 \dot{a}(τ)` generated by the
sound-speed profile `c(τ)`. -/
noncomputable def travelTimePotential (γ g : ℝ) (c : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (travelTimeCoeff γ g c τ) ^ 2 -
    (1 / 2 : ℝ) * deriv (travelTimeCoeff γ g c) τ

/-- Definitional formula for `travelTimePotential`. -/
theorem travelTimePotential_def (γ g : ℝ) (c : ℝ → ℝ) (τ : ℝ) :
    travelTimePotential γ g c τ =
      (1 / 4 : ℝ) * (travelTimeCoeff γ g c τ) ^ 2 -
        (1 / 2 : ℝ) * deriv (travelTimeCoeff γ g c) τ := rfl

/-- Residual `u_{tt} - (u_{ττ} - Q(τ) u)` of the Klein–Gordon equation. -/
noncomputable def kleinGordonResidual (Q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (τ t : ℝ) : ℝ :=
  deriv (deriv (u τ)) t - (deriv (deriv (fun τ' ↦ u τ' t)) τ - Q τ * u τ t)

/-- Definitional formula for `kleinGordonResidual`. -/
theorem kleinGordonResidual_def (Q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (τ t : ℝ) :
    kleinGordonResidual Q u τ t =
      deriv (deriv (u τ)) t - (deriv (deriv (fun τ' ↦ u τ' t)) τ - Q τ * u τ t) := rfl

/-- Under the travel-time change of coordinates `dz/dτ = c_τ(τ)` (where `c_τ(τ) = c_z(z(τ))`)
and Liouville gauge substitution `w(z(τ), t) = φ(τ) u(τ, t)` with `\dot{φ} = \frac12 a φ`,
the vertical wave residual equals `φ(τ)` times the Klein–Gordon residual with potential
`Q = travelTimePotential γ g c_τ`. -/
theorem travelTime_verticalWave_eq_kleinGordon {γ g : ℝ}
    {c_z c_τ z φ : ℝ → ℝ} {w u : ℝ → ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (hc_τ : ContDiffOn ℝ 2 c_τ I) (hc_ne : ∀ τ ∈ I, c_τ τ ≠ 0)
    (hc_eq : ∀ τ ∈ I, c_z (z τ) = c_τ τ)
    (hz_deriv : ∀ τ ∈ I, HasDerivAt z (c_τ τ) τ)
    (hφ : ContDiffOn ℝ 2 φ I)
    (hφ_ode : ∀ τ ∈ I, deriv φ τ = (1 / 2 : ℝ) * travelTimeCoeff γ g c_τ τ * φ τ)
    (hw_space : ∀ τ ∈ I, ContDiffAt ℝ 2 (fun z' ↦ w z' t) (z τ))
    (hu_space : ContDiffOn ℝ 2 (fun τ' ↦ u τ' t) I)
    (hw_gauge : ∀ τ ∈ I, ∀ t' : ℝ, w (z τ) t' = φ τ * u τ t')
    {τ : ℝ} (hτ : τ ∈ I) :
    verticalWaveResidual γ g c_z w (z τ) t =
      φ τ * kleinGordonResidual (travelTimePotential γ g c_τ) u τ t := by
  have hIN : I ∈ 𝓝 τ := hI.mem_nhds hτ
  have hc_at : ContDiffAt ℝ 2 c_τ τ := hc_τ.contDiffAt hIN
  have hφ_at : ContDiffAt ℝ 2 φ τ := hφ.contDiffAt hIN
  have hu_at : ContDiffAt ℝ 2 (fun τ' ↦ u τ' t) τ := hu_space.contDiffAt hIN
  have hwz_at : ContDiffAt ℝ 2 (fun z' ↦ w z' t) (z τ) := hw_space τ hτ
  have hcz_τ : c_z (z τ) = c_τ τ := hc_eq τ hτ
  have hc_τ_ne : c_τ τ ≠ 0 := hc_ne τ hτ
  have hw_tt : deriv (deriv (w (z τ))) t = φ τ * deriv (deriv (u τ)) t := by
    have hev : w (z τ) = fun t' ↦ φ τ * u τ t' := funext (hw_gauge τ hτ)
    have hd1 : deriv (w (z τ)) = fun t' ↦ φ τ * deriv (u τ) t' := by
      rw [hev]; ext t'; exact deriv_const_mul_field (φ τ)
    rw [hd1, deriv_const_mul_field]
  have hW_d1_ev : deriv (fun τ' ↦ w (z τ') t) =ᶠ[𝓝 τ]
      fun τ' ↦ c_τ τ' * deriv (fun z' ↦ w z' t) (z τ') := by
    filter_upwards [hIN] with τ' hτ'
    have hw_diff' : DifferentiableAt ℝ (fun z' ↦ w z' t) (z τ') :=
      (hw_space τ' hτ').differentiableAt (by simp)
    exact ((hw_diff'.hasDerivAt.comp τ' (hz_deriv τ' hτ')).deriv).trans (mul_comm _ _)
  have hW_d1 : deriv (fun τ' ↦ w (z τ') t) τ = c_τ τ * deriv (fun z' ↦ w z' t) (z τ) :=
    hW_d1_ev.self_of_nhds
  have hW_d2 : deriv (deriv (fun τ' ↦ w (z τ') t)) τ =
      deriv c_τ τ * deriv (fun z' ↦ w z' t) (z τ) +
        (c_τ τ) ^ 2 * deriv (deriv (fun z' ↦ w z' t)) (z τ) := by
    rw [hW_d1_ev.deriv_eq]
    have hc_diff : DifferentiableAt ℝ c_τ τ := hc_at.differentiableAt (by simp)
    have hw'_diff : DifferentiableAt ℝ (deriv (fun z' ↦ w z' t)) (z τ) :=
      (contDiffAt_deriv hwz_at).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun τ' ↦ deriv (fun z' ↦ w z' t) (z τ'))
        (deriv (deriv (fun z' ↦ w z' t)) (z τ) * c_τ τ) τ :=
      hw'_diff.hasDerivAt.comp τ (hz_deriv τ hτ)
    rw [(hc_diff.hasDerivAt.fun_mul hcomp).deriv]; ring
  have hφu_ev : (fun τ' ↦ w (z τ') t) =ᶠ[𝓝 τ] fun τ' ↦ φ τ' * u τ' t := by
    filter_upwards [hIN] with τ' hτ' using hw_gauge τ' hτ' t
  have ha_at : ContDiffAt ℝ 1 (travelTimeCoeff γ g c_τ) τ :=
    ((contDiffAt_deriv hc_at).add contDiffAt_const).div (hc_at.of_le (by norm_num)) hc_τ_ne
  have ha_diff : DifferentiableAt ℝ (travelTimeCoeff γ g c_τ) τ := ha_at.differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ τ := hφ_at.differentiableAt (by simp)
  have hu_diff : DifferentiableAt ℝ (fun τ' ↦ u τ' t) τ := hu_at.differentiableAt (by simp)
  have hu'_diff : DifferentiableAt ℝ (deriv (fun τ' ↦ u τ' t)) τ :=
    (contDiffAt_deriv hu_at).differentiableAt (by simp)
  have hφ_d2 : deriv (deriv φ) τ =
      ((1 / 4 : ℝ) * (travelTimeCoeff γ g c_τ τ) ^ 2 +
        (1 / 2 : ℝ) * deriv (travelTimeCoeff γ g c_τ) τ) * φ τ := by
    have hev : deriv φ =ᶠ[𝓝 τ] fun τ' ↦ (1 / 2 : ℝ) * travelTimeCoeff γ g c_τ τ' * φ τ' := by
      filter_upwards [hIN] with τ' hτ' using hφ_ode τ' hτ'
    rw [hev.deriv_eq]
    have hd := ((ha_diff.hasDerivAt.const_mul (1 / 2 : ℝ)).fun_mul hφ_diff.hasDerivAt).deriv
    rw [hd, hφ_ode τ hτ]; ring
  have hφu_d1 : deriv (fun τ' ↦ φ τ' * u τ' t) τ =
      deriv φ τ * u τ t + φ τ * deriv (fun τ' ↦ u τ' t) τ :=
    (hφ_diff.hasDerivAt.fun_mul hu_diff.hasDerivAt).deriv
  have hφu_d2 : deriv (deriv (fun τ' ↦ φ τ' * u τ' t)) τ =
      deriv (deriv φ) τ * u τ t + 2 * deriv φ τ * deriv (fun τ' ↦ u τ' t) τ +
        φ τ * deriv (deriv (fun τ' ↦ u τ' t)) τ := by
    have hev : deriv (fun τ' ↦ φ τ' * u τ' t) =ᶠ[𝓝 τ]
        fun τ' ↦ deriv φ τ' * u τ' t + φ τ' * deriv (fun s ↦ u s t) τ' := by
      filter_upwards [hIN] with τ' hτ'
      have hφ' : DifferentiableAt ℝ φ τ' := (hφ.contDiffAt (hI.mem_nhds hτ')).differentiableAt
        (by simp)
      have hu' : DifferentiableAt ℝ (fun s ↦ u s t) τ' :=
        (hu_space.contDiffAt (hI.mem_nhds hτ')).differentiableAt (by simp)
      exact (hφ'.hasDerivAt.fun_mul hu'.hasDerivAt).deriv
    rw [hev.deriv_eq]
    have hφ'_diff : DifferentiableAt ℝ (deriv φ) τ :=
      (contDiffAt_deriv hφ_at).differentiableAt (by simp)
    have hd := ((hφ'_diff.hasDerivAt.fun_mul hu_diff.hasDerivAt).fun_add
      (hφ_diff.hasDerivAt.fun_mul hu'_diff.hasDerivAt)).deriv
    rw [hd]; ring
  have hW_eq1 : deriv (fun τ' ↦ w (z τ') t) τ = deriv (fun τ' ↦ φ τ' * u τ' t) τ :=
    hφu_ev.deriv_eq
  have hW_eq2 : deriv (deriv (fun τ' ↦ w (z τ') t)) τ =
      deriv (deriv (fun τ' ↦ φ τ' * u τ' t)) τ :=
    hφu_ev.deriv.deriv_eq
  rw [verticalWaveResidual_def, kleinGordonResidual_def, travelTimePotential_def, hw_tt, hcz_τ]
  have ha_def : travelTimeCoeff γ g c_τ τ = (deriv c_τ τ + γ * g) / c_τ τ := rfl
  have hφ1 := hφ_ode τ hτ
  have hspatial : (c_τ τ) ^ 2 * deriv (deriv (fun z' ↦ w z' t)) (z τ) -
      γ * g * deriv (fun z' ↦ w z' t) (z τ) =
      deriv (deriv (fun τ' ↦ w (z τ') t)) τ -
        travelTimeCoeff γ g c_τ τ * deriv (fun τ' ↦ w (z τ') t) τ := by
    rw [hW_d2, hW_d1, ha_def]
    field_simp [hc_τ_ne]; ring
  rw [hspatial, hW_eq2, hW_eq1, hφu_d2, hφu_d1, hφ_d2, hφ1]
  ring

/-- Squared isothermal acoustic cut-off frequency `\omega_a^2 = (\gamma g / (2 c_0))^2`. -/
noncomputable def isothermalCutoffSq (γ g c₀ : ℝ) : ℝ :=
  (γ * g / (2 * c₀)) ^ 2

/-- Definitional formula for `isothermalCutoffSq`. -/
theorem isothermalCutoffSq_def (γ g c₀ : ℝ) :
    isothermalCutoffSq γ g c₀ = (γ * g / (2 * c₀)) ^ 2 := rfl

/-- Nonnegativity of the isothermal squared cut-off frequency. -/
theorem isothermalCutoffSq_nonneg (γ g c₀ : ℝ) : 0 ≤ isothermalCutoffSq γ g c₀ :=
  sq_nonneg _

/-- For an isothermal atmosphere with constant sound speed `c_0 \ne 0`, the travel-time
Klein–Gordon potential reduces identically to the constant squared cut-off frequency
`\omega_a^2 = (\gamma g / (2 c_0))^2`. -/
theorem travelTimePotential_const (γ g c₀ : ℝ) (τ : ℝ) :
    travelTimePotential γ g (fun _ ↦ c₀) τ = isothermalCutoffSq γ g c₀ := by
  have ha : travelTimeCoeff γ g (fun _ ↦ c₀) = fun _ ↦ γ * g / c₀ := by
    ext t; simp [travelTimeCoeff_def]
  rw [travelTimePotential_def, ha, isothermalCutoffSq_def]
  simp only [deriv_const', mul_zero, sub_zero]
  ring

end Papers.arxiv_2610_07073
