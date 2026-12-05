module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2602_03463.ColdPlasmaCharacteristics
public import Papers.arxiv_2602_03463.SingularShockRH

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Riemann-Data Singular Shock Amplitude and Second-Order Free-Boundary ODE

This module formalizes Section 3.2 of Lidia Gargyants, Anna Konovalova, and Olga Rozanova,
*Internal free boundary problem for cold plasma equations* (`arXiv:2602.03463v1`), under standard
Lean axioms, reducing the generalized Rankine–Hugoniot conditions for spatially homogeneous
Riemann initial data to a second-order nonlinear ordinary differential equation for the free
boundary `x = Φ(t)`.

## Main declarations

* `Papers.arxiv_2602_03463.riemannShockAmplitude`,
  `Papers.arxiv_2602_03463.riemannShockAmplitude_initial`,
  `Papers.arxiv_2602_03463.riemannShockAmplitude_hasDerivAt`,
  `Papers.arxiv_2602_03463.riemannShockAmplitude_eq_of_hasDerivAt`: closed-form singular mass
  amplitude `e(t) = -(E_+(t) - E_-(t)) + (n_+ - n_-)(Φ(t) - Φ_0)` expressed in terms of
  `charField`, differentiation along characteristics, and forward ODE integration from the mass
  Rankine–Hugoniot rate and initial values at `t = T_0`.
* `Papers.arxiv_2602_03463.riemannEnergyJump_const`: time-invariance of the energy-density
  jump `K = [n V^2 + E^2]` along spatially homogeneous characteristics.
* `Papers.arxiv_2602_03463.riemannSingularShockProfile`,
  `Papers.arxiv_2602_03463.riemannSingularShockProfile_isPiecewiseC1Sides`,
  `Papers.arxiv_2602_03463.riemannShock_of_isGeneralizedSingularSol`: canonical singular shock
  profile for Riemann initial data and end-to-end derivation of the closed-form mass amplitude,
  doubled energy ODE, and second-order free-boundary ODE directly from `IsGeneralizedSingularSol`.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Section 3.2, `\eqref{esw}`, `\eqref{ee}`, `\eqref{ePhi}`, `\eqref{Phidd}`:
    `riemannShockAmplitude`, `riemannShockAmplitude_initial`,
    `riemannShockAmplitude_hasDerivAt`, `riemannShockAmplitude_eq_of_hasDerivAt`,
    `riemannEnergyJump_const`, `riemannSingularShockProfile`,
    `riemannSingularShockProfile_isPiecewiseC1Sides`,
    `riemannShock_of_isGeneralizedSingularSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open Set Filter Topology
open scoped ContDiff

/-! ### Riemann Data Shock ODE Reduction -/

/-- Closed-form singular mass amplitude for spatially homogeneous Riemann data:
`e(t) = -(E_+(t) - E_-(t)) + (n_+ - n_-)(Φ(t) - Φ_0)`, where
`E_±(t) = charField n_± V_±^0 E_±^0 t`. -/
noncomputable def riemannShockAmplitude (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ Φ t : ℝ) : ℝ :=
  -(charField nₚ Vₚ₀ Eₚ₀ t - charField nₘ Vₘ₀ Eₘ₀ t) + (nₚ - nₘ) * (Φ - Φ₀)

theorem riemannShockAmplitude_def (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ Φ t : ℝ) :
    riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ Φ t =
      -(charField nₚ Vₚ₀ Eₚ₀ t - charField nₘ Vₘ₀ Eₘ₀ t) + (nₚ - nₘ) * (Φ - Φ₀) := rfl

/-- Initial value identity for `riemannShockAmplitude`: when `Φ(T₀) = Φ₀`,
`e(T₀) = -(E_+(T₀) - E_-(T₀))`. -/
theorem riemannShockAmplitude_initial {Φ : ℝ → ℝ}
    (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ T₀ : ℝ) (hΦ₀ : Φ T₀ = Φ₀) :
    riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ T₀) T₀ =
      -(charField nₚ Vₚ₀ Eₚ₀ T₀ - charField nₘ Vₘ₀ Eₘ₀ T₀) := by
  simp [riemannShockAmplitude_def, hΦ₀]

/-- Time derivative of `riemannShockAmplitude` along a differentiable trajectory `Φ`:
`e'(t) = -(n_+ V_+(t) - n_- V_-(t)) + (n_+ - n_-) Φ'(t)` for `n_-, n_+ > 0`. -/
theorem riemannShockAmplitude_hasDerivAt {Φ : ℝ → ℝ}
    {nₘ nₚ : ℝ} (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ t Φ' : ℝ) (hΦ : HasDerivAt Φ Φ' t) :
    HasDerivAt (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s)
      (-(nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t) +
        (nₚ - nₘ) * Φ') t := by
  have hdEₘ := (isCharacteristicCurve_char hnₘ Vₘ₀ Eₘ₀ 0 t).2.1
  have hdEₚ := (isCharacteristicCurve_char hnₚ Vₚ₀ Eₚ₀ 0 t).2.1
  exact ((hdEₚ.sub hdEₘ).neg).add ((hΦ.sub_const Φ₀).const_mul (nₚ - nₘ))

/-- Forward integration of the mass Rankine–Hugoniot ordinary differential equation: if `Φ` and `e`
are continuous on the closed interval between `T₀` and `t`, satisfy `Φ(T₀) = Φ₀` and
`e(T₀) = -(E_+(T₀) - E_-(T₀))`, and satisfy `e'(s) = -(n_+ V_+(s) - n_- V_-(s)) + (n_+ - n_-) Φ'(s)`
on the open interval between `T₀` and `t` for `n_-, n_+ > 0`, then
`e(t) = riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ t) t`. -/
theorem riemannShockAmplitude_eq_of_hasDerivAt
    {Φ e dΦ : ℝ → ℝ} {nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ T₀ t : ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (hΦ₀ : Φ T₀ = Φ₀)
    (he₀ : e T₀ = -(charField nₚ Vₚ₀ Eₚ₀ T₀ - charField nₘ Vₘ₀ Eₘ₀ T₀))
    (hΦ_cont : ContinuousOn Φ (Set.uIcc T₀ t))
    (he_cont : ContinuousOn e (Set.uIcc T₀ t))
    (hΦ_deriv : ∀ s ∈ Set.Ioo (min T₀ t) (max T₀ t), HasDerivAt Φ (dΦ s) s)
    (he_deriv : ∀ s ∈ Set.Ioo (min T₀ t) (max T₀ t),
      HasDerivAt e
        (-(nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ s - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ s) +
          (nₚ - nₘ) * dΦ s) s) :
    e t = riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ t) t := by
  let F : ℝ → ℝ := fun s ↦ e s - riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s
  have hFT₀ : F T₀ = 0 := by
    simp [F, he₀, riemannShockAmplitude_initial nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ T₀ hΦ₀]
  have hamp_cont : ContinuousOn
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s) (Set.uIcc T₀ t) := by
    unfold riemannShockAmplitude
    exact (((continuous_charField nₚ Vₚ₀ Eₚ₀).sub
      (continuous_charField nₘ Vₘ₀ Eₘ₀)).neg.continuousOn).add
      (continuousOn_const.mul (hΦ_cont.sub continuousOn_const))
  have hF_cont : ContinuousOn F (Set.uIcc T₀ t) := he_cont.sub hamp_cont
  have hF_deriv : ∀ s ∈ Set.Ioo (min T₀ t) (max T₀ t), HasDerivAt F 0 s := by
    intro s hs
    have h1 := he_deriv s hs
    have h2 := riemannShockAmplitude_hasDerivAt hnₘ hnₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ s (dΦ s) (hΦ_deriv s hs)
    convert h1.sub h2 using 1
    exact (sub_self _).symm
  suffices hFt : F t = 0 from sub_eq_zero.mp hFt
  rcases lt_trichotomy T₀ t with hlt | rfl | hgt
  · have hFc : ContinuousOn F (Set.Icc T₀ t) := by rwa [Set.uIcc_of_le hlt.le] at hF_cont
    have hFd : ∀ s ∈ Set.Ioo T₀ t, HasDerivAt F 0 s := by
      simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hF_deriv
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hlt hFc hFd
    have hdiv : (F t - F T₀) / (t - T₀) = 0 := hslope.symm
    have hsub : F t - F T₀ = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith [hFT₀]
  · exact hFT₀
  · have hFc : ContinuousOn F (Set.Icc t T₀) := by rwa [Set.uIcc_of_ge hgt.le] at hF_cont
    have hFd : ∀ s ∈ Set.Ioo t T₀, HasDerivAt F 0 s := by
      simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hF_deriv
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hgt hFc hFd
    have hdiv : (F T₀ - F t) / (T₀ - t) = 0 := hslope.symm
    have hsub : F T₀ - F t = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith [hFT₀]

/-- Conservation of the energy-density jump `K = [n V^2 + E^2]` across the free boundary for
spatially homogeneous Riemann oscillations (`n_-, n_+ > 0`):
`(n_+ V_+(t)^2 + E_+(t)^2) - (n_- V_-(t)^2 + E_-(t)^2) =
(n_+ (V_+^0)^2 + (E_+^0)^2) - (n_- (V_-^0)^2 + (E_-^0)^2)`. -/
theorem riemannEnergyJump_const {nₘ nₚ : ℝ} (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ t : ℝ) :
    (nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t ^ 2 + charField nₚ Vₚ₀ Eₚ₀ t ^ 2) -
      (nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t ^ 2 + charField nₘ Vₘ₀ Eₘ₀ t ^ 2) =
    (nₚ * Vₚ₀ ^ 2 + Eₚ₀ ^ 2) - (nₘ * Vₘ₀ ^ 2 + Eₘ₀ ^ 2) := by
  rw [char_energy_invariant hnₚ Vₚ₀ Eₚ₀ t, char_energy_invariant hnₘ Vₘ₀ Eₘ₀ t]

private lemma riemannShock_secondOrderODE {Φ : ℝ → ℝ}
    {nₘ nₚ : ℝ} (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ t : ℝ)
    (hΦ : ContDiff ℝ 2 Φ)
    (hePhi : HasDerivAt
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s * deriv Φ s ^ 2)
      (-(nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t ^ 3 - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t ^ 3) +
        ((nₚ * Vₚ₀ ^ 2 + Eₚ₀ ^ 2) - (nₘ * Vₘ₀ ^ 2 + Eₘ₀ ^ 2)) * deriv Φ t) t) :
    let α : ℝ := nₚ - nₘ
    let β : ℝ → ℝ := fun s ↦ -(charField nₚ Vₚ₀ Eₚ₀ s - charField nₘ Vₘ₀ Eₘ₀ s) - α * Φ₀
    let K : ℝ := (nₚ * Vₚ₀ ^ 2 + Eₚ₀ ^ 2) - (nₘ * Vₘ₀ ^ 2 + Eₘ₀ ^ 2)
    let σ : ℝ → ℝ :=
      fun s ↦ nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ s ^ 3 - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ s ^ 3
    deriv Φ t *
      (2 * (α * Φ t + β t) * deriv (deriv Φ) t + α * deriv Φ t ^ 2 + deriv β t * deriv Φ t - K) =
      -σ t := by
  intro α β K σ
  have hdΦ : HasDerivAt Φ (deriv Φ t) t :=
    (hΦ.differentiable two_ne_zero).differentiableAt.hasDerivAt
  have hΦ_deriv : ContDiff ℝ 1 (deriv Φ) := ContDiff.deriv' (n := 1) hΦ
  have hddΦ : HasDerivAt (deriv Φ) (deriv (deriv Φ) t) t :=
    (hΦ_deriv.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdEₘ := (isCharacteristicCurve_char hnₘ Vₘ₀ Eₘ₀ 0 t).2.1
  have hdEₚ := (isCharacteristicCurve_char hnₚ Vₚ₀ Eₚ₀ 0 t).2.1
  have hdβ_val :
      HasDerivAt β (-(nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ t - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ t)) t :=
    ((hdEₚ.sub hdEₘ).neg).sub_const (α * Φ₀)
  have hdβ : HasDerivAt β (deriv β t) t := by
    simpa only [hdβ_val.deriv] using hdβ_val
  have he_eq :
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s) =
      fun s ↦ α * Φ s + β s := by
    ext s
    dsimp [riemannShockAmplitude, α, β]
    ring
  have hde : HasDerivAt
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s)
      (α * deriv Φ t + deriv β t) t := by
    rw [he_eq]
    exact (hdΦ.const_mul α).add hdβ
  have hdΦsq : HasDerivAt (fun s ↦ deriv Φ s ^ 2) (2 * deriv Φ t * deriv (deriv Φ) t) t :=
    (hddΦ.pow 2).congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ s) s * deriv Φ s ^ 2)
      ((α * deriv Φ t + deriv β t) * deriv Φ t ^ 2 +
        (α * Φ t + β t) * (2 * deriv Φ t * deriv (deriv Φ) t)) t := by
    have h := hde.mul hdΦsq
    have he_t : riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ₀ (Φ t) t = α * Φ t + β t :=
      congr_fun he_eq t
    rw [he_t] at h
    exact h
  have huniq :
      (α * deriv Φ t + deriv β t) * deriv Φ t ^ 2 +
        (α * Φ t + β t) * (2 * deriv Φ t * deriv (deriv Φ) t) =
      -σ t + K * deriv Φ t :=
    hprod.unique hePhi
  linear_combination huniq

/-! ### Canonical Riemann Singular Shock Profile and End-to-End Reduction -/

/-- Singular shock profile associated to spatially homogeneous Riemann initial data
`(n_-, V_-^0, E_-^0)` for `x < 0` and `(n_+, V_+^0, E_+^0)` for `x ≥ 0` with interface trajectory
`Φ`, singular mass amplitude `e`, spatially uniform harmonic side oscillations `(charVelocity,
charField)`, piecewise constant initial data `riemannStep`, and initial delta mass
`e^0 = -(E_+^0 - E_-^0)`. -/
noncomputable def riemannSingularShockProfile
    (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) : SingularShockProfile where
  Φ := Φ
  e := e
  Vₘ := fun t _ ↦ charVelocity nₘ Vₘ₀ Eₘ₀ t
  Vₚ := fun t _ ↦ charVelocity nₚ Vₚ₀ Eₚ₀ t
  Eₘ := fun t _ ↦ charField nₘ Vₘ₀ Eₘ₀ t
  Eₚ := fun t _ ↦ charField nₚ Vₚ₀ Eₚ₀ t
  ρₘ := fun _ _ ↦ nₘ
  ρₚ := fun _ _ ↦ nₚ
  V₀ := riemannStep Vₘ₀ Vₚ₀
  E₀ := riemannStep Eₘ₀ Eₚ₀
  ρ₀ := riemannStep nₘ nₚ
  e₀ := -(Eₚ₀ - Eₘ₀)

@[simp]
theorem riemannSingularShockProfile_Φ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).Φ = Φ := rfl

@[simp]
theorem riemannSingularShockProfile_e (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).e = e := rfl

@[simp]
theorem riemannSingularShockProfile_Vₘ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).Vₘ =
      fun t _ ↦ charVelocity nₘ Vₘ₀ Eₘ₀ t := rfl

@[simp]
theorem riemannSingularShockProfile_Vₚ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).Vₚ =
      fun t _ ↦ charVelocity nₚ Vₚ₀ Eₚ₀ t := rfl

@[simp]
theorem riemannSingularShockProfile_Eₘ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).Eₘ =
      fun t _ ↦ charField nₘ Vₘ₀ Eₘ₀ t := rfl

@[simp]
theorem riemannSingularShockProfile_Eₚ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).Eₚ =
      fun t _ ↦ charField nₚ Vₚ₀ Eₚ₀ t := rfl

@[simp]
theorem riemannSingularShockProfile_ρₘ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).ρₘ = fun _ _ ↦ nₘ := rfl

@[simp]
theorem riemannSingularShockProfile_ρₚ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).ρₚ = fun _ _ ↦ nₚ := rfl

@[simp]
theorem riemannSingularShockProfile_V₀ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).V₀ = riemannStep Vₘ₀ Vₚ₀ := rfl

@[simp]
theorem riemannSingularShockProfile_E₀ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).E₀ = riemannStep Eₘ₀ Eₚ₀ := rfl

@[simp]
theorem riemannSingularShockProfile_ρ₀ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).ρ₀ = riemannStep nₘ nₚ := rfl

@[simp]
theorem riemannSingularShockProfile_e₀ (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e).e₀ = -(Eₚ₀ - Eₘ₀) := rfl

/-- Piecewise `C^1` side regularity of `riemannSingularShockProfile` for any Riemann parameters and
interface curves `(Φ, e)`. -/
@[simp]
theorem riemannSingularShockProfile_isPiecewiseC1Sides
    (nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ) (Φ e : ℝ → ℝ) :
    IsPiecewiseC1Sides (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e) := by
  rw [isPiecewiseC1Sides_def]
  exact ⟨(contDiff_charVelocity nₘ Vₘ₀ Eₘ₀).comp contDiff_fst,
    (contDiff_charVelocity nₚ Vₚ₀ Eₚ₀).comp contDiff_fst,
    (contDiff_charField nₘ Vₘ₀ Eₘ₀).comp contDiff_fst,
    (contDiff_charField nₚ Vₚ₀ Eₚ₀).comp contDiff_fst,
    contDiff_const, contDiff_const⟩

/-- End-to-end free-boundary reduction for Riemann initial data: if `riemannSingularShockProfile`
is a generalized strongly singular solution with `0 < n_-`, `0 < n_+`, `Φ ∈ C^2`, and `e ∈ C^1`,
then `e(t) = riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ t) t` for all `t ≥ 0`, the doubled
singular energy equation `(e(t) (Φ'(t))^2)' = -σ(t) + K Φ'(t)` holds for all `t > 0`, and `Φ`
satisfies the second-order nonlinear ordinary differential equation
`Φ'(t) (2 (α Φ(t) + β(t)) Φ''(t) + α (Φ'(t))^2 + β'(t) Φ'(t) - K) = -σ(t)` for all `t > 0`. -/
theorem riemannShock_of_isGeneralizedSingularSol
    {nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ : ℝ} {Φ e : ℝ → ℝ}
    (hnₘ : 0 < nₘ) (hnₚ : 0 < nₚ)
    (hΦ : ContDiff ℝ 2 Φ) (he : ContDiff ℝ 1 e)
    (hsol : IsGeneralizedSingularSol
      (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e)) :
    let α : ℝ := nₚ - nₘ
    let β : ℝ → ℝ := fun s ↦ -(charField nₚ Vₚ₀ Eₚ₀ s - charField nₘ Vₘ₀ Eₘ₀ s)
    let K : ℝ := (nₚ * Vₚ₀ ^ 2 + Eₚ₀ ^ 2) - (nₘ * Vₘ₀ ^ 2 + Eₘ₀ ^ 2)
    let σ : ℝ → ℝ :=
      fun s ↦ nₚ * charVelocity nₚ Vₚ₀ Eₚ₀ s ^ 3 - nₘ * charVelocity nₘ Vₘ₀ Eₘ₀ s ^ 3
    (∀ t ≥ 0, e t = riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ t) t) ∧
    (∀ t > 0, HasDerivAt (fun s ↦ e s * deriv Φ s ^ 2) (-σ t + K * deriv Φ t) t) ∧
    (∀ t > 0,
      deriv Φ t *
        (2 * (α * Φ t + β t) * deriv (deriv Φ) t +
          α * deriv Φ t ^ 2 + deriv β t * deriv Φ t - K) =
        -σ t) := by
  intro α β K σ
  have hreg : IsPiecewiseC1Sides (riemannSingularShockProfile nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e) :=
    riemannSingularShockProfile_isPiecewiseC1Sides nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ Φ e
  have hΦ0 : Φ 0 = 0 := hsol.1
  have he0 : e 0 = -(charField nₚ Vₚ₀ Eₚ₀ 0 - charField nₘ Vₘ₀ Eₘ₀ 0) := by
    simpa [charField_zero] using hsol.2.2.1
  have he_eq : ∀ t ≥ 0, e t = riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ t) t := by
    intro t ht
    refine riemannShockAmplitude_eq_of_hasDerivAt (dΦ := deriv Φ) hnₘ hnₚ hΦ0 he0
      hΦ.continuous.continuousOn he.continuous.continuousOn
      (fun s _ ↦ (hΦ.differentiable two_ne_zero).differentiableAt.hasDerivAt)
      (fun s hs ↦ ?_)
    have hs_pos : 0 < s := by
      rw [min_eq_left ht] at hs
      exact hs.1
    simpa using
      (generalizedRankineHugoniot_of_isGeneralizedSingularSol hsol hΦ he hreg hs_pos).1
  have hePhi : ∀ t > 0, HasDerivAt (fun s ↦ e s * deriv Φ s ^ 2) (-σ t + K * deriv Φ t) t := by
    intro t ht
    have hrh2 :=
      (generalizedRankineHugoniot_of_isGeneralizedSingularSol hsol hΦ he hreg ht).2
    simp only [riemannSingularShockProfile_Φ, riemannSingularShockProfile_e,
      riemannSingularShockProfile_ρₘ, riemannSingularShockProfile_ρₚ,
      riemannSingularShockProfile_Vₘ, riemannSingularShockProfile_Vₚ,
      riemannSingularShockProfile_Eₘ, riemannSingularShockProfile_Eₚ] at hrh2
    have hK := riemannEnergyJump_const hnₘ hnₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ t
    refine (hrh2.const_mul 2 |>.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; ring)).congr_deriv ?_
    dsimp only [K, σ]
    linear_combination hK * deriv Φ t
  refine ⟨he_eq, hePhi, fun t ht ↦ ?_⟩
  have hev :
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ s) s * deriv Φ s ^ 2) =ᶠ[𝓝 t]
      (fun s ↦ e s * deriv Φ s ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [he_eq s hs.le]
  have hePhi_amp : HasDerivAt
      (fun s ↦ riemannShockAmplitude nₘ nₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 (Φ s) s * deriv Φ s ^ 2)
      (-σ t + K * deriv Φ t) t :=
    (hePhi t ht).congr_of_eventuallyEq hev
  have hode := riemannShock_secondOrderODE hnₘ hnₚ Vₘ₀ Eₘ₀ Vₚ₀ Eₚ₀ 0 t hΦ hePhi_amp
  dsimp only at hode
  have hβ_eq :
      (fun s ↦ -(charField nₚ Vₚ₀ Eₚ₀ s - charField nₘ Vₘ₀ Eₘ₀ s) - (nₚ - nₘ) * 0) = β := by
    ext s
    simp [β]
  rw [hβ_eq] at hode
  dsimp only [α, β, K, σ] at hode ⊢
  linear_combination hode

end Papers.arxiv_2602_03463
