module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Operator Splitting: Problem B (Acceleration, Harmonic Oscillator) and Lemma 2

Formalization under standard Lean axioms of the acceleration subproblem (Problem $\mathcal{B}$,
exact harmonic-oscillator `(E, J, E^\star)` solver, and Lemma 2 in Section 3.1) of Gambo and
Rossmanith, *Positivity-preserving semi-Lagrangian
discontinuous Galerkin methods for multi-species Vlasov–Ampère models of plasma*
(`arXiv:2609.32206v1`).

## Main declarations

* `plasmaFreq`, `hoEUpdate`, `hoJUpdate`, `hoEStar`, `hoEUpdate_eq_div`, `hoEStar_eq_div`,
  `hasDerivAt_hoEUpdate`, `hasDerivAt_hoJUpdate`, `ho_time_average_eq_hoEStar`.
* `problemBCharSol`, `problemBCharSol_density_eq`, `problemBCharSol_firstMoment_eq`,
  `problemBCharSol_current_eq`, `IsProblemBSol`, `isProblemBSol_charSol`,
  `eq_problemBCharSol_of_isProblemBSol`.
* `ho_invariant`, `problemB_pointwise_invariant`, `problemB_invariant`,
  `problemBCharSol_pointwise_energy_invariant`, `problemBCharSol_energy_conservation`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Section 3.1:
  - Problem $\mathcal{B}$ `\eqref{eq:acceleration}`–`\eqref{eq:E_star_HO}`:
    `plasmaFreq`, `hoEUpdate`, `hoJUpdate`, `hoEStar`, `hoEUpdate_eq_div`, `hoEStar_eq_div`,
    `hasDerivAt_hoEUpdate`, `hasDerivAt_hoJUpdate`, `ho_time_average_eq_hoEStar`,
    `problemBCharSol`, `problemBCharSol_density_eq`, `problemBCharSol_firstMoment_eq`,
    `problemBCharSol_current_eq`, `IsProblemBSol`, `isProblemBSol_charSol`,
    `eq_problemBCharSol_of_isProblemBSol`.
  - Lemma 2 (`\label{thm:HO_invariant}`, `main.tex:592–616`): `ho_invariant`,
    `problemB_pointwise_invariant`, `problemB_invariant`,
    `problemBCharSol_pointwise_energy_invariant`, `problemBCharSol_energy_conservation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2609_32206

/-! ### Problem B: Acceleration Subproblem and Exact Harmonic-Oscillator Field Solver -/

section ProblemB

/-- Effective plasma oscillation frequency squared / root parameter
`\omega_p(x) = \sqrt{\sum_s \frac{q_s^2}{m_s} \rho_s(x)}` (`\ge 0`), defining the
harmonic-oscillator frequency of Problem B. -/
def plasmaFreq {S : ℕ} (q m : Fin S → ℝ) (ρ : Fin S → ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (∑ s, (q s ^ 2 / m s) * ρ s x)

/-- Explicit defining formula for `plasmaFreq`. -/
theorem plasmaFreq_def {S : ℕ} (q m : Fin S → ℝ) (ρ : Fin S → ℝ → ℝ) :
    plasmaFreq q m ρ = fun x ↦ Real.sqrt (∑ s, (q s ^ 2 / m s) * ρ s x) := rfl

/-- Evaluation formula for `plasmaFreq`. -/
@[simp, grind =]
theorem plasmaFreq_apply {S : ℕ} (q m : Fin S → ℝ) (ρ : Fin S → ℝ → ℝ) (x : ℝ) :
    plasmaFreq q m ρ x = Real.sqrt (∑ s, (q s ^ 2 / m s) * ρ s x) := rfl

/-- When the density weights are nonnegative and species masses are positive, `plasmaFreq`
satisfies `plasmaFreq^2 = \sum_s (q_s^2 / m_s) \rho_s(x)`. -/
theorem plasmaFreq_sq {S : ℕ} {q m : Fin S → ℝ} {ρ : Fin S → ℝ → ℝ} {x : ℝ}
    (hm : ∀ s, 0 < m s) (hρ : ∀ s, 0 ≤ ρ s x) :
    plasmaFreq q m ρ x ^ 2 = ∑ s, (q s ^ 2 / m s) * ρ s x :=
  Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (hm s).le) (hρ s))

/-- Exact harmonic-oscillator update of the electric field `E(t_n + \tau, x)` in Problem B,
formulated uniformly at `ω = 0` via `Real.sinc`:
`E_0 \cos(\omega \tau) - \tau \mathrm{sinc}(\omega \tau) J_0`. -/
def hoEUpdate (ω E₀ J₀ τ : ℝ) : ℝ :=
  E₀ * Real.cos (ω * τ) - τ * Real.sinc (ω * τ) * J₀

/-- Explicit defining formula for `hoEUpdate`. -/
theorem hoEUpdate_def (ω E₀ J₀ : ℝ) :
    hoEUpdate ω E₀ J₀ = fun τ ↦ E₀ * Real.cos (ω * τ) - τ * Real.sinc (ω * τ) * J₀ := rfl

/-- Evaluation formula for `hoEUpdate`. -/
@[simp, grind =]
theorem hoEUpdate_apply (ω E₀ J₀ τ : ℝ) :
    hoEUpdate ω E₀ J₀ τ = E₀ * Real.cos (ω * τ) - τ * Real.sinc (ω * τ) * J₀ := rfl

/-- At `τ = 0`, `hoEUpdate ω E₀ J₀ 0 = E₀`. -/
@[grind =]
theorem hoEUpdate_zero (ω E₀ J₀ : ℝ) : hoEUpdate ω E₀ J₀ 0 = E₀ := by
  simp [hoEUpdate_apply]

/-- For nonzero frequency `ω ≠ 0`, `hoEUpdate` agrees with
`E₀ \cos(\omega \tau) - \frac{J₀}{\omega} \sin(\omega \tau)`. -/
theorem hoEUpdate_eq_div {ω : ℝ} (hω : ω ≠ 0) (E₀ J₀ τ : ℝ) :
    hoEUpdate ω E₀ J₀ τ = E₀ * Real.cos (ω * τ) - (J₀ / ω) * Real.sin (ω * τ) := by
  rw [hoEUpdate_apply, Real.mul_sinc_mul_of_ne_zero hω]
  ring

/-- Exact harmonic-oscillator update of the total electric current `J(t_n + \tau, x)` in Problem B:
`J_0 \cos(\omega \tau) + \omega E_0 \sin(\omega \tau)`. -/
def hoJUpdate (ω E₀ J₀ τ : ℝ) : ℝ :=
  J₀ * Real.cos (ω * τ) + ω * E₀ * Real.sin (ω * τ)

/-- Explicit defining formula for `hoJUpdate`. -/
theorem hoJUpdate_def (ω E₀ J₀ : ℝ) :
    hoJUpdate ω E₀ J₀ = fun τ ↦ J₀ * Real.cos (ω * τ) + ω * E₀ * Real.sin (ω * τ) := rfl

/-- Evaluation formula for `hoJUpdate`. -/
@[simp, grind =]
theorem hoJUpdate_apply (ω E₀ J₀ τ : ℝ) :
    hoJUpdate ω E₀ J₀ τ = J₀ * Real.cos (ω * τ) + ω * E₀ * Real.sin (ω * τ) := rfl

/-- At `τ = 0`, `hoJUpdate ω E₀ J₀ 0 = J₀`. -/
@[grind =]
theorem hoJUpdate_zero (ω E₀ J₀ : ℝ) : hoJUpdate ω E₀ J₀ 0 = J₀ := by
  simp [hoJUpdate_apply]

/-- Time-averaged electric field `E^\star(\Delta t)` driving the velocity shift in Problem B,
formulated uniformly at `ω = 0` via `Real.sinc`:
`sinc(ω Δt) E₀ - (Δt / 2) sinc(ω Δt / 2)^2 J₀`. -/
def hoEStar (ω E₀ J₀ dt : ℝ) : ℝ :=
  Real.sinc (ω * dt) * E₀ - (dt / 2) * Real.sinc (ω * dt / 2) ^ 2 * J₀

/-- Explicit defining formula for `hoEStar`. -/
theorem hoEStar_def (ω E₀ J₀ : ℝ) :
    hoEStar ω E₀ J₀ =
      fun dt ↦ Real.sinc (ω * dt) * E₀ - (dt / 2) * Real.sinc (ω * dt / 2) ^ 2 * J₀ := rfl

/-- Evaluation formula for `hoEStar`. -/
@[simp, grind =]
theorem hoEStar_apply (ω E₀ J₀ dt : ℝ) :
    hoEStar ω E₀ J₀ dt =
      Real.sinc (ω * dt) * E₀ - (dt / 2) * Real.sinc (ω * dt / 2) ^ 2 * J₀ := rfl

/-- At `dt = 0`, `hoEStar ω E₀ J₀ 0 = E₀`. -/
@[grind =]
theorem hoEStar_zero (ω E₀ J₀ : ℝ) : hoEStar ω E₀ J₀ 0 = E₀ := by
  simp [hoEStar_apply]

/-- For nonzero frequency `ω ≠ 0` and nonzero time step `dt ≠ 0`, `hoEStar` coincides with the
paper's explicit formula `\frac{\sin(\omega \Delta t)}{\omega \Delta t} E_0 +
\frac{\cos(\omega \Delta t) - 1}{\omega^2 \Delta t} J_0`. -/
theorem hoEStar_eq_div {ω dt : ℝ} (hω : ω ≠ 0) (hdt : dt ≠ 0) (E₀ J₀ : ℝ) :
    hoEStar ω E₀ J₀ dt =
      (Real.sin (ω * dt) / (ω * dt)) * E₀ +
        ((Real.cos (ω * dt) - 1) / (ω ^ 2 * dt)) * J₀ := by
  have hhalf : ω * dt / 2 ≠ 0 := by positivity
  have hcos : Real.cos (ω * dt) - 1 = -(2 * Real.sin (ω * dt / 2) ^ 2) := by
    have hsin := Real.sin_sq_eq_half_sub (ω * dt / 2)
    have hmul : 2 * (ω * dt / 2) = ω * dt := by ring
    rw [hmul] at hsin
    linarith
  rw [hoEStar_apply, Real.sinc_of_ne_zero (mul_ne_zero hω hdt),
    Real.sinc_of_ne_zero hhalf, hcos]
  field_simp
  ring

/-- Time derivative of `hoEUpdate`: `d/d\tau E(\tau) = -J(\tau)` for all `ω, E₀, J₀, \tau`. -/
theorem hasDerivAt_hoEUpdate (ω E₀ J₀ τ : ℝ) :
    HasDerivAt (hoEUpdate ω E₀ J₀) (-hoJUpdate ω E₀ J₀ τ) τ := by
  have hc : HasDerivAt (fun s ↦ E₀ * Real.cos (ω * s)) (E₀ * (-Real.sin (ω * τ) * ω)) τ := by
    have hin : HasDerivAt (fun s ↦ ω * s) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
    exact ((Real.hasDerivAt_cos (ω * τ)).comp τ hin).const_mul E₀
  have hs : HasDerivAt (fun s ↦ s * Real.sinc (ω * s) * J₀) (Real.cos (ω * τ) * J₀) τ :=
    (Real.hasDerivAt_mul_sinc_mul ω τ).mul_const J₀
  refine ((hc.sub hs).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [hoJUpdate_apply]
  ring

/-- Time derivative of `hoJUpdate`: `d/d\tau J(\tau) = \omega^2 E(\tau)`
for all `ω, E₀, J₀, \tau`. -/
theorem hasDerivAt_hoJUpdate (ω E₀ J₀ τ : ℝ) :
    HasDerivAt (hoJUpdate ω E₀ J₀) (ω ^ 2 * hoEUpdate ω E₀ J₀ τ) τ := by
  have hc : HasDerivAt (fun s ↦ J₀ * Real.cos (ω * s)) (J₀ * (-Real.sin (ω * τ) * ω)) τ := by
    have hin : HasDerivAt (fun s ↦ ω * s) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
    exact ((Real.hasDerivAt_cos (ω * τ)).comp τ hin).const_mul J₀
  have hs : HasDerivAt (fun s ↦ ω * E₀ * Real.sin (ω * s))
      (ω * E₀ * (Real.cos (ω * τ) * ω)) τ := by
    have hin : HasDerivAt (fun s ↦ ω * s) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
    exact ((Real.hasDerivAt_sin (ω * τ)).comp τ hin).const_mul (ω * E₀)
  refine ((hc.add hs).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [hoEUpdate_apply]
  calc J₀ * (-Real.sin (ω * τ) * ω) + ω * E₀ * (Real.cos (ω * τ) * ω)
      = ω ^ 2 * (E₀ * Real.cos (ω * τ)) - ω * (ω * τ * Real.sinc (ω * τ)) * J₀ := by
        rw [Real.mul_sinc]; ring
    _ = ω ^ 2 * (E₀ * Real.cos (ω * τ) - τ * Real.sinc (ω * τ) * J₀) := by ring

/-- Exact time integral identity: `\int_0^{\Delta t} E(\tau) d\tau = \Delta t \, E^\star(\Delta t)`,
holding uniformly for all real `ω, E₀, J₀, \Delta t` (including `ω = 0` and `\Delta t = 0`). -/
theorem ho_time_average_eq_hoEStar (ω E₀ J₀ dt : ℝ) :
    ∫ τ in (0 : ℝ)..dt, hoEUpdate ω E₀ J₀ τ = dt * hoEStar ω E₀ J₀ dt := by
  rcases eq_or_ne ω 0 with rfl | hω
  · have hlin : ∫ τ in (0 : ℝ)..dt, (E₀ - τ * J₀) = dt * E₀ - (dt ^ 2 / 2) * J₀ := by
      have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := dt)
        (f := fun _ : ℝ ↦ E₀) (g := fun τ : ℝ ↦ τ * J₀)
        intervalIntegrable_const ((continuous_id.mul continuous_const).intervalIntegrable 0 dt)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_mul_const, integral_id] at hsub
      rw [hsub]
      norm_num
    have heq : (fun τ : ℝ ↦ hoEUpdate 0 E₀ J₀ τ) = fun τ ↦ E₀ - τ * J₀ := by
      ext τ; simp [hoEUpdate_apply]
    rw [heq, hlin]
    simp [hoEStar_apply]
    ring
  · have hprim : ∀ τ ∈ [[(0 : ℝ), dt]],
        HasDerivAt (fun s ↦ (E₀ / ω) * Real.sin (ω * s) + (J₀ / ω ^ 2) * Real.cos (ω * s))
          (hoEUpdate ω E₀ J₀ τ) τ := fun τ _ ↦ by
      have hs : HasDerivAt (fun s ↦ (E₀ / ω) * Real.sin (ω * s))
          ((E₀ / ω) * (Real.cos (ω * τ) * ω)) τ :=
        ((Real.hasDerivAt_sin (ω * τ)).comp τ
          (by simpa using (hasDerivAt_id τ).const_mul ω)).const_mul (E₀ / ω)
      have hc : HasDerivAt (fun s ↦ (J₀ / ω ^ 2) * Real.cos (ω * s))
          ((J₀ / ω ^ 2) * (-Real.sin (ω * τ) * ω)) τ :=
        ((Real.hasDerivAt_cos (ω * τ)).comp τ
          (by simpa using (hasDerivAt_id τ).const_mul ω)).const_mul (J₀ / ω ^ 2)
      convert hs.add hc using 1
      rw [hoEUpdate_eq_div hω]
      field_simp
      ring
    have hcont : Continuous (hoEUpdate ω E₀ J₀) := by
      unfold hoEUpdate; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable 0 dt)]
    rcases eq_or_ne dt 0 with rfl | hdt
    · simp
    · rw [hoEStar_eq_div hω hdt]
      simp only [mul_zero, Real.sin_zero, mul_one, Real.cos_zero]
      field_simp
      ring

/-- Exact characteristic solution of Problem B over time step `dt` for species `s`:
`f_s(t_n + dt, x, v) = f_{s,0}(x, v - (q_s / m_s) dt E^\star(x))`. -/
def problemBCharSol (q m : ℝ) (f0 : ℝ → ℝ → ℝ) (eStar dt x v : ℝ) : ℝ :=
  f0 x (v - (q / m) * dt * eStar)

/-- Explicit defining formula for `problemBCharSol`. -/
theorem problemBCharSol_def (q m : ℝ) (f0 : ℝ → ℝ → ℝ) :
    problemBCharSol q m f0 = fun eStar dt x v ↦ f0 x (v - (q / m) * dt * eStar) := rfl

/-- Evaluation formula for `problemBCharSol`. -/
@[simp, grind =]
theorem problemBCharSol_apply (q m : ℝ) (f0 : ℝ → ℝ → ℝ) (eStar dt x v : ℝ) :
    problemBCharSol q m f0 eStar dt x v = f0 x (v - (q / m) * dt * eStar) := rfl

/-- At `dt = 0`, `problemBCharSol` reduces to `f0 x v`. -/
@[grind =]
theorem problemBCharSol_zero (q m : ℝ) (f0 : ℝ → ℝ → ℝ) (eStar x v : ℝ) :
    problemBCharSol q m f0 eStar 0 x v = f0 x v := by
  simp [problemBCharSol_apply]

/-- Number density `\rho_s` is strictly preserved under any velocity shift in Problem B. -/
theorem problemBCharSol_density_eq (q m : ℝ) (f0 : ℝ → ℝ → ℝ) (eStar dt x : ℝ) :
    (∫ v : ℝ, problemBCharSol q m f0 eStar dt x v) = ∫ v : ℝ, f0 x v := by
  simpa only [problemBCharSol_apply] using
    integral_sub_right_eq_self (fun v ↦ f0 x v) ((q / m) * dt * eStar)

/-- Velocity-shift identity for the first velocity moment of species `s` under `problemBCharSol`:
`\int v f_s(t_n + \tau, x, v) dv = \int v f_{s,0} dv + (q_s / m_s) \tau E^\star \rho_s`. -/
theorem problemBCharSol_firstMoment_eq (q m : ℝ) (f0 : ℝ → ℝ → ℝ) (eStar τ x : ℝ)
    (h0 : Integrable (fun v ↦ f0 x v) volume)
    (h1 : Integrable (fun v ↦ v * f0 x v) volume) :
    (∫ v : ℝ, v * problemBCharSol q m f0 eStar τ x v) =
      (∫ v : ℝ, v * f0 x v) + ((q / m) * τ * eStar) * (∫ v : ℝ, f0 x v) := by
  let a : ℝ := (q / m) * τ * eStar
  have hshift := integral_sub_right_eq_self (μ := volume) (fun v ↦ (v + a) * f0 x v) a
  have hlin : (∫ v : ℝ, (v + a) * f0 x v) =
      (∫ v : ℝ, v * f0 x v) + a * (∫ v : ℝ, f0 x v) := by
    have hpt : (fun v : ℝ ↦ (v + a) * f0 x v) = fun v ↦ v * f0 x v + a * f0 x v := by
      ext v; ring
    rw [hpt, integral_add h1 (h0.const_mul a), integral_const_mul]
  calc (∫ v : ℝ, v * problemBCharSol q m f0 eStar τ x v)
      = ∫ v : ℝ, ((v - a) + a) * f0 x (v - a) := by
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        simp only [problemBCharSol_apply, a, sub_add_cancel]
    _ = ∫ v : ℝ, (v + a) * f0 x v := hshift
    _ = (∫ v : ℝ, v * f0 x v) + a * (∫ v : ℝ, f0 x v) := hlin

/-- Exact total electric current along the Problem B evolution equals `hoJUpdate ω E₀ J₀ τ`:
`J(\tau, x) = \sum_s q_s \int v f_s dv = J_0 \cos(\omega \tau) + \omega E_0 \sin(\omega \tau)`. -/
theorem problemBCharSol_current_eq {S : ℕ} (q m : Fin S → ℝ) (f0 : Fin S → ℝ → ℝ → ℝ)
    (E₀ J₀ ω τ x : ℝ)
    (hm : ∀ s, 0 < m s)
    (hρ : ∀ s, 0 ≤ ∫ v : ℝ, f0 s x v)
    (hω : ω = plasmaFreq q m (fun s y ↦ ∫ v : ℝ, f0 s y v) x)
    (hJ₀ : J₀ = ∑ s, q s * ∫ v : ℝ, v * f0 s x v)
    (h0 : ∀ s, Integrable (fun v ↦ f0 s x v) volume)
    (h1 : ∀ s, Integrable (fun v ↦ v * f0 s x v) volume) :
    (∑ s, q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s) (hoEStar ω E₀ J₀ τ) τ x v) =
      hoJUpdate ω E₀ J₀ τ := by
  have hterm : ∀ s,
      q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s) (hoEStar ω E₀ J₀ τ) τ x v =
        (q s * ∫ v : ℝ, v * f0 s x v) +
          (τ * hoEStar ω E₀ J₀ τ) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v) := fun s ↦ by
    rw [problemBCharSol_firstMoment_eq (q s) (m s) (f0 s) (hoEStar ω E₀ J₀ τ) τ x
      (h0 s) (h1 s)]
    ring
  have hsum :
      (∑ s, q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s) (hoEStar ω E₀ J₀ τ) τ x v) =
        J₀ + (τ * hoEStar ω E₀ J₀ τ) * ω ^ 2 := by
    have heq :
        (∑ s, q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s) (hoEStar ω E₀ J₀ τ) τ x v) =
          ∑ s, ((q s * ∫ v : ℝ, v * f0 s x v) +
            (τ * hoEStar ω E₀ J₀ τ) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v)) :=
      Finset.sum_congr rfl fun s _ ↦ hterm s
    rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, ← hJ₀, hω, plasmaFreq_sq hm hρ]
  rw [hsum, ← ho_time_average_eq_hoEStar ω E₀ J₀ τ]
  have hderiv : ∀ r ∈ [[(0 : ℝ), τ]],
      HasDerivAt (hoJUpdate ω E₀ J₀) (ω ^ 2 * hoEUpdate ω E₀ J₀ r) r :=
    fun r _ ↦ hasDerivAt_hoJUpdate ω E₀ J₀ r
  have hcont : Continuous (fun r ↦ ω ^ 2 * hoEUpdate ω E₀ J₀ r) := by
    unfold hoEUpdate; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)
  rw [hoJUpdate_zero, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Solution predicate for the multi-species 1D1V acceleration subproblem (Problem B):
`f_{s,t} + (q_s / m_s) E(t, x) f_{s,v} = 0` and `E_{,t} + J = 0` with
`J = \sum_s q_s \int v f_s dv`. -/
def IsProblemBSol {S : ℕ} (q m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) : Prop :=
  (∀ s t x v,
      DifferentiableAt ℝ (fun τ ↦ f s τ x v) t ∧
      DifferentiableAt ℝ (fun w ↦ f s t x w) v ∧
      deriv (fun τ ↦ f s τ x v) t +
        (q s / m s) * E t x * deriv (fun w ↦ f s t x w) v = 0) ∧
    (∀ t x,
      DifferentiableAt ℝ (fun τ ↦ E τ x) t ∧
      deriv (fun τ ↦ E τ x) t + (∑ s, q s * ∫ v : ℝ, v * f s t x v) = 0)

/-- Explicit defining formula for `IsProblemBSol`. -/
theorem isProblemBSol_def {S : ℕ} (q m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) :
    IsProblemBSol q m f E =
      ((∀ s t x v,
          DifferentiableAt ℝ (fun τ ↦ f s τ x v) t ∧
          DifferentiableAt ℝ (fun w ↦ f s t x w) v ∧
          deriv (fun τ ↦ f s τ x v) t +
            (q s / m s) * E t x * deriv (fun w ↦ f s t x w) v = 0) ∧
        (∀ t x,
          DifferentiableAt ℝ (fun τ ↦ E τ x) t ∧
          deriv (fun τ ↦ E τ x) t + (∑ s, q s * ∫ v : ℝ, v * f s t x v) = 0)) := rfl

/-- Characterization of `IsProblemBSol`. -/
@[simp, grind =]
theorem isProblemBSol_iff {S : ℕ} (q m : Fin S → ℝ) (f : Fin S → ℝ → ℝ → ℝ → ℝ)
    (E : ℝ → ℝ → ℝ) :
    IsProblemBSol q m f E ↔
      (∀ s t x v,
          DifferentiableAt ℝ (fun τ ↦ f s τ x v) t ∧
          DifferentiableAt ℝ (fun w ↦ f s t x w) v ∧
          deriv (fun τ ↦ f s τ x v) t +
            (q s / m s) * E t x * deriv (fun w ↦ f s t x w) v = 0) ∧
        (∀ t x,
          DifferentiableAt ℝ (fun τ ↦ E τ x) t ∧
          deriv (fun τ ↦ E τ x) t + (∑ s, q s * ∫ v : ℝ, v * f s t x v) = 0) :=
  Iff.rfl

/-- Exact harmonic-oscillator characteristic solution `(f, E)` solves `IsProblemBSol q m f E`
for all differentiable nonnegative initial distributions `f_0(s, x, v) ≥ 0` with integrable
`f_0` and `v f_0`. -/
theorem isProblemBSol_charSol {S : ℕ} (q m : Fin S → ℝ) (f0 : Fin S → ℝ → ℝ → ℝ)
    (E0 : ℝ → ℝ) (tn : ℝ) (hm : ∀ s, 0 < m s) (hf0_nn : ∀ s x v, 0 ≤ f0 s x v)
    (hf0 : ∀ s x, Differentiable ℝ (fun v ↦ f0 s x v))
    (h0 : ∀ s x, Integrable (fun v ↦ f0 s x v) volume)
    (h1 : ∀ s x, Integrable (fun v ↦ v * f0 s x v) volume) :
    let ω := plasmaFreq q m (fun s x ↦ ∫ v : ℝ, f0 s x v)
    let J0 := fun x ↦ ∑ s, q s * ∫ v : ℝ, v * f0 s x v
    let f := fun s t x v ↦
      problemBCharSol (q s) (m s) (f0 s) (hoEStar (ω x) (E0 x) (J0 x) (t - tn)) (t - tn) x v
    let E := fun t x ↦ hoEUpdate (ω x) (E0 x) (J0 x) (t - tn)
    IsProblemBSol q m f E := by
  intro ω J0 f E
  have hshift_deriv : ∀ x τ,
      HasDerivAt (fun r ↦ (r - tn) * hoEStar (ω x) (E0 x) (J0 x) (r - tn))
        (hoEUpdate (ω x) (E0 x) (J0 x) (τ - tn)) τ := fun x τ ↦ by
    have heq : (fun r ↦ (r - tn) * hoEStar (ω x) (E0 x) (J0 x) (r - tn)) =
        fun r ↦ ∫ s in (0 : ℝ)..(r - tn), hoEUpdate (ω x) (E0 x) (J0 x) s := by
      ext r; exact (ho_time_average_eq_hoEStar (ω x) (E0 x) (J0 x) (r - tn)).symm
    rw [heq]
    have hcont : Continuous (hoEUpdate (ω x) (E0 x) (J0 x)) := by
      unfold hoEUpdate; fun_prop
    have hbase := (hcont.integral_hasStrictDerivAt 0 (τ - tn)).hasDerivAt
    simpa [Function.comp_def] using hbase.comp τ ((hasDerivAt_id τ).sub_const tn)
  refine ⟨fun s t x v ↦ ?_, fun t x ↦ ?_⟩
  · have hin : HasDerivAt (fun r ↦ v - (q s / m s) * ((r - tn) *
        hoEStar (ω x) (E0 x) (J0 x) (r - tn))) (-(q s / m s) * E t x) t := by
      have hlin := (hshift_deriv x t).const_mul (q s / m s)
      convert hlin.const_sub v using 1; ring
    have hft : HasDerivAt (fun r ↦ f s r x v)
        (deriv (fun w ↦ f0 s x w) (v - (q s / m s) * (t - tn) *
          hoEStar (ω x) (E0 x) (J0 x) (t - tn)) * (-(q s / m s) * E t x)) t := by
      have hcomp := (hf0 s x _).hasDerivAt.comp t hin
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp [f, problemBCharSol_apply, mul_assoc]
      · simp [mul_assoc]
    have hfv : HasDerivAt (fun w ↦ f s t x w)
        (deriv (fun w ↦ f0 s x w) (v - (q s / m s) * (t - tn) *
          hoEStar (ω x) (E0 x) (J0 x) (t - tn)) * 1) v := by
      have hvlin : HasDerivAt (fun w ↦ w - (q s / m s) * (t - tn) *
          hoEStar (ω x) (E0 x) (J0 x) (t - tn)) 1 v := by
        simpa using (hasDerivAt_id v).sub_const
          ((q s / m s) * (t - tn) * hoEStar (ω x) (E0 x) (J0 x) (t - tn))
      exact (hf0 s x _).hasDerivAt.comp v hvlin
    refine ⟨hft.differentiableAt, hfv.differentiableAt, ?_⟩
    rw [hft.deriv, hfv.deriv]; ring
  · have hEt : HasDerivAt (fun r ↦ E r x) (-hoJUpdate (ω x) (E0 x) (J0 x) (t - tn)) t := by
      have hc := (hasDerivAt_hoEUpdate (ω x) (E0 x) (J0 x) (t - tn)).comp t
        ((hasDerivAt_id t).sub_const tn)
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine ⟨hEt.differentiableAt, ?_⟩
    have hJ : (∑ s, q s * ∫ v : ℝ, v * f s t x v) = hoJUpdate (ω x) (E0 x) (J0 x) (t - tn) :=
      problemBCharSol_current_eq q m f0 (E0 x) (J0 x) (ω x) (t - tn) x hm
        (fun s ↦ integral_nonneg fun v ↦ hf0_nn s x v) rfl rfl (fun s ↦ h0 s x) (fun s ↦ h1 s x)
    rw [hEt.deriv, hJ]; ring

/-- **Harmonic-oscillator energy invariant**: `(ω E)^2 + J^2 = (ω E_0)^2 + J_0^2` for all `τ`. -/
theorem ho_invariant (ω E₀ J₀ τ : ℝ) :
    (ω * hoEUpdate ω E₀ J₀ τ) ^ 2 + hoJUpdate ω E₀ J₀ τ ^ 2 =
      (ω * E₀) ^ 2 + J₀ ^ 2 := by
  rw [hoEUpdate_apply, hoJUpdate_apply]
  have hωE : ω * (E₀ * Real.cos (ω * τ) - τ * Real.sinc (ω * τ) * J₀) =
      ω * E₀ * Real.cos (ω * τ) - Real.sin (ω * τ) * J₀ := by
    calc ω * (E₀ * Real.cos (ω * τ) - τ * Real.sinc (ω * τ) * J₀)
        = ω * E₀ * Real.cos (ω * τ) - ((ω * τ) * Real.sinc (ω * τ)) * J₀ := by ring
      _ = ω * E₀ * Real.cos (ω * τ) - Real.sin (ω * τ) * J₀ := by rw [Real.mul_sinc]
  rw [hωE]
  calc (ω * E₀ * Real.cos (ω * τ) - Real.sin (ω * τ) * J₀) ^ 2 +
        (J₀ * Real.cos (ω * τ) + ω * E₀ * Real.sin (ω * τ)) ^ 2
      = (ω * E₀) ^ 2 * (Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2) +
          J₀ ^ 2 * (Real.cos (ω * τ) ^ 2 + Real.sin (ω * τ) ^ 2) := by ring
    _ = (ω * E₀) ^ 2 + J₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Pointwise kinetic energy density `1/2 \sum_s m_s \int v^2 f_s(x, v) dv` plus electric
energy density `1/2 E(x)^2` under Problem B's exact characteristic evolution. -/
theorem problemBCharSol_pointwise_energy_invariant {S : ℕ} (q m : Fin S → ℝ)
    (f0 : Fin S → ℝ → ℝ → ℝ) (E₀ dt x : ℝ)
    (hm : ∀ s, 0 < m s) (hρ : ∀ s, 0 ≤ ∫ v : ℝ, f0 s x v)
    (h0 : ∀ s, Integrable (fun v ↦ f0 s x v) volume)
    (h1 : ∀ s, Integrable (fun v ↦ v * f0 s x v) volume)
    (h2 : ∀ s, Integrable (fun v ↦ v ^ 2 * f0 s x v) volume) :
    let ω := plasmaFreq q m (fun s y ↦ ∫ v : ℝ, f0 s y v) x
    let J₀ := ∑ s, q s * ∫ v : ℝ, v * f0 s x v
    let eStar := hoEStar ω E₀ J₀ dt
    let E₁ := hoEUpdate ω E₀ J₀ dt
    let f₁ := fun s y v ↦ problemBCharSol (q s) (m s) (f0 s) eStar dt y v
    (E₁ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
      (E₀ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) =
        ((ω ^ 2 * (E₁ ^ 2 - E₀ ^ 2) + ((hoJUpdate ω E₀ J₀ dt) ^ 2 - J₀ ^ 2)) /
          (if ω = 0 then 1 else 2 * ω ^ 2)) +
        (if ω = 0 then
          ((dt * E₀) ^ 2 / 2) * (∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v)
        else 0) := by
  intro ω J₀ eStar E₁ f₁
  have hkin_diff :
      (∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
        (∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) =
        (dt * eStar) * J₀ + ((dt * eStar) ^ 2 / 2) * ω ^ 2 := by
    have hterm : ∀ s,
        (m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
          (m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) =
          ((dt * eStar) * (q s * ∫ v : ℝ, v * f0 s x v)) +
            ((dt * eStar) ^ 2 / 2) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v) := fun s ↦ by
      let a : ℝ := (q s / m s) * dt * eStar
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun v ↦ (v + a) ^ 2 / 2 * f0 s x v) a
      have hint_2 : Integrable (fun v ↦ (v ^ 2 / 2) * f0 s x v) volume := by
        have hrew : (fun v ↦ (v ^ 2 / 2) * f0 s x v) =
            fun v ↦ (1 / 2 : ℝ) * (v ^ 2 * f0 s x v) := by
          ext v; ring
        rw [hrew]; exact (h2 s).const_mul (1 / 2)
      have hint_a1 : Integrable (fun v ↦ a * (v * f0 s x v)) volume := (h1 s).const_mul a
      have hint_a2 : Integrable (fun v ↦ (a ^ 2 / 2) * f0 s x v) volume :=
        (h0 s).const_mul (a ^ 2 / 2)
      have hval_shift : (∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) =
          ((∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) +
            (a * ∫ v : ℝ, v * f0 s x v)) + (a ^ 2 / 2) * ∫ v : ℝ, f0 s x v := by
        have hadd := integral_add hint_2 (hint_a1.add hint_a2)
        have hadd2 := integral_add hint_a1 hint_a2
        calc (∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v)
            = ∫ v : ℝ, ((v - a) + a) ^ 2 / 2 * f0 s x (v - a) := by
              refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
              simp only [f₁, problemBCharSol_apply, a, sub_add_cancel]
          _ = ∫ v : ℝ, (v + a) ^ 2 / 2 * f0 s x v := hsub
          _ = ∫ v : ℝ, ((v ^ 2 / 2) * f0 s x v + (a * (v * f0 s x v) + (a ^ 2 / 2) * f0 s x v)) :=
              integral_congr_ae (ae_of_all _ fun v ↦ by ring)
          _ = (∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) +
              (∫ v : ℝ, (a * (v * f0 s x v) + (a ^ 2 / 2) * f0 s x v)) := hadd
          _ = (∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) +
              ((a * ∫ v : ℝ, v * f0 s x v) + (a ^ 2 / 2) * ∫ v : ℝ, f0 s x v) := by
              rw [hadd2, integral_const_mul, integral_const_mul]
          _ = _ := by ring
      rw [hval_shift]
      have hm_ne : m s ≠ 0 := (hm s).ne'
      dsimp only [a]; field_simp; ring
    rw [← Finset.sum_sub_distrib]
    calc ∑ s, ((m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
            (m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v))
        = ∑ s, (((dt * eStar) * (q s * ∫ v : ℝ, v * f0 s x v)) +
            ((dt * eStar) ^ 2 / 2) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v)) :=
          Finset.sum_congr rfl fun s _ ↦ hterm s
      _ = (∑ s, (dt * eStar) * (q s * ∫ v : ℝ, v * f0 s x v)) +
            ∑ s, ((dt * eStar) ^ 2 / 2) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v) :=
          Finset.sum_add_distrib
      _ = (dt * eStar) * J₀ + ((dt * eStar) ^ 2 / 2) * ω ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum,
            ← plasmaFreq_sq (q := q) (m := m) (ρ := fun s y ↦ ∫ v : ℝ, f0 s y v) (x := x) hm hρ]
  rcases eq_or_ne ω 0 with hω | hω
  · have hω_sum : ∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v = 0 := by
      have hsq := plasmaFreq_sq (q := q) (m := m) (ρ := fun s y ↦ ∫ v : ℝ, f0 s y v) (x := x) hm hρ
      change ω ^ 2 = ∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v at hsq
      rw [hω] at hsq; linarith
    have heStar0 : eStar = E₀ - (dt / 2) * J₀ := by simp [eStar, hoEStar_apply, hω]
    have hE₁0 : E₁ = E₀ - dt * J₀ := by simp [E₁, hoEUpdate_apply, hω]
    have hJ0_val : hoJUpdate 0 E₀ J₀ dt = J₀ := by simp [hoJUpdate_apply]
    simp only [hω, ↓reduceIte, hω_sum, mul_zero, add_zero]
    rw [show (E₁ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
        (E₀ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) =
        (E₁ ^ 2 - E₀ ^ 2) / 2 + ((∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
          (∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v)) by ring,
      hkin_diff, hω, heStar0, hE₁0, hJ0_val]
    ring
  · have hinv := ho_invariant ω E₀ J₀ dt
    have hinv' : ω ^ 2 * (E₁ ^ 2 - E₀ ^ 2) + (hoJUpdate ω E₀ J₀ dt ^ 2 - J₀ ^ 2) = 0 := by
      have h1' : ω ^ 2 * E₁ ^ 2 = (ω * hoEUpdate ω E₀ J₀ dt) ^ 2 := by dsimp [E₁]; ring
      have h2' : ω ^ 2 * E₀ ^ 2 = (ω * E₀) ^ 2 := by ring
      linarith
    have hE₁_sq : E₁ ^ 2 / 2 - E₀ ^ 2 / 2 = -(hoJUpdate ω E₀ J₀ dt ^ 2 - J₀ ^ 2) / (2 * ω ^ 2) := by
      field_simp; linarith
    have hkin_J : (dt * eStar) * J₀ + ((dt * eStar) ^ 2 / 2) * ω ^ 2 =
        (hoJUpdate ω E₀ J₀ dt ^ 2 - J₀ ^ 2) / (2 * ω ^ 2) := by
      have hJ_eq : hoJUpdate ω E₀ J₀ dt = J₀ + (dt * eStar) * ω ^ 2 := by
        have hcurr := problemBCharSol_current_eq q m f0 E₀ J₀ ω dt x hm hρ rfl rfl h0 h1
        have hterm_J : ∀ s,
            q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s)
              (hoEStar ω E₀ J₀ dt) dt x v =
              (q s * ∫ v : ℝ, v * f0 s x v) +
                (dt * hoEStar ω E₀ J₀ dt) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v) := fun s ↦ by
          rw [problemBCharSol_firstMoment_eq (q s) (m s) (f0 s) (hoEStar ω E₀ J₀ dt) dt x
            (h0 s) (h1 s)]
          ring
        have hstep :
            (∑ s, q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s)
              (hoEStar ω E₀ J₀ dt) dt x v) = J₀ + (dt * hoEStar ω E₀ J₀ dt) * ω ^ 2 := by
          calc (∑ s, q s * ∫ v : ℝ, v * problemBCharSol (q s) (m s) (f0 s)
                (hoEStar ω E₀ J₀ dt) dt x v)
              = ∑ s, ((q s * ∫ v : ℝ, v * f0 s x v) +
                  (dt * hoEStar ω E₀ J₀ dt) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v)) :=
                Finset.sum_congr rfl fun s _ ↦ hterm_J s
            _ = (∑ s, q s * ∫ v : ℝ, v * f0 s x v) +
                  ∑ s, (dt * hoEStar ω E₀ J₀ dt) * ((q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v) :=
                Finset.sum_add_distrib
            _ = J₀ + (dt * hoEStar ω E₀ J₀ dt) * ω ^ 2 := by
                rw [← Finset.mul_sum, ← plasmaFreq_sq (q := q) (m := m)
                  (ρ := fun s y ↦ ∫ v : ℝ, f0 s y v) (x := x) hm hρ]
        linarith [hcurr]
      rw [hJ_eq]; field_simp; ring
    simp only [hω, ↓reduceIte, add_zero]
    rw [show (E₁ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
        (E₀ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) =
        (E₁ ^ 2 / 2 - E₀ ^ 2 / 2) + ((∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
          (∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v)) by ring, hkin_diff, hE₁_sq, hkin_J]
    rw [hinv', zero_div]; ring

/-- Along `problemBCharSol`, the pointwise kinetic plus electric energy density
`1/2 E(x)^2 + 1/2 \sum_s m_s \int v^2 f_s(x,v) dv` and species-wise densities are invariant. -/
theorem problemBCharSol_energy_conservation {S : ℕ} (q m : Fin S → ℝ)
    (f0 : Fin S → ℝ → ℝ → ℝ) (E₀ dt x : ℝ)
    (hm : ∀ s, 0 < m s) (hρ : ∀ s, 0 ≤ ∫ v : ℝ, f0 s x v)
    (h0 : ∀ s, Integrable (fun v ↦ f0 s x v) volume)
    (h1 : ∀ s, Integrable (fun v ↦ v * f0 s x v) volume)
    (h2 : ∀ s, Integrable (fun v ↦ v ^ 2 * f0 s x v) volume) :
    let ω := plasmaFreq q m (fun s y ↦ ∫ v : ℝ, f0 s y v) x
    let J₀ := ∑ s, q s * ∫ v : ℝ, v * f0 s x v
    let eStar := hoEStar ω E₀ J₀ dt
    let E₁ := hoEUpdate ω E₀ J₀ dt
    let f₁ := fun s y v ↦ problemBCharSol (q s) (m s) (f0 s) eStar dt y v
    (∀ s, ∫ v : ℝ, f₁ s x v = ∫ v : ℝ, f0 s x v) ∧
      (E₁ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v =
        E₀ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) := by
  intro ω J₀ eStar E₁ f₁
  refine ⟨fun s ↦ problemBCharSol_density_eq (q s) (m s) (f0 s) eStar dt x, ?_⟩
  have hmain := problemBCharSol_pointwise_energy_invariant q m f0 E₀ dt x hm hρ h0 h1 h2
  change (E₁ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f₁ s x v) -
      (E₀ ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f0 s x v) =
    ((ω ^ 2 * (E₁ ^ 2 - E₀ ^ 2) + ((hoJUpdate ω E₀ J₀ dt) ^ 2 - J₀ ^ 2)) /
      (if ω = 0 then 1 else 2 * ω ^ 2)) +
    (if ω = 0 then
      ((dt * E₀) ^ 2 / 2) * (∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v)
    else 0) at hmain
  by_cases hω : ω = 0
  · have hω_sum : ∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v = 0 := by
      have hsq := plasmaFreq_sq (q := q) (m := m) (ρ := fun s y ↦ ∫ v : ℝ, f0 s y v)
        (x := x) hm hρ
      change ω ^ 2 = ∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v at hsq
      rw [hω] at hsq; linarith
    have hJ₁ : hoJUpdate ω E₀ J₀ dt = J₀ := by simp [hoJUpdate_apply, hω]
    have hrhs :
        ((ω ^ 2 * (E₁ ^ 2 - E₀ ^ 2) + ((hoJUpdate ω E₀ J₀ dt) ^ 2 - J₀ ^ 2)) /
            (if ω = 0 then 1 else 2 * ω ^ 2)) +
          (if ω = 0 then
            ((dt * E₀) ^ 2 / 2) * (∑ s, (q s ^ 2 / m s) * ∫ v : ℝ, f0 s x v)
          else 0) = 0 := by
      rw [hJ₁, hω, hω_sum]; simp
    rw [hrhs] at hmain
    exact sub_eq_zero.mp hmain
  · have hinv := ho_invariant ω E₀ J₀ dt
    have hnum : ω ^ 2 * (E₁ ^ 2 - E₀ ^ 2) + (hoJUpdate ω E₀ J₀ dt ^ 2 - J₀ ^ 2) = 0 := by
      have h1' : ω ^ 2 * E₁ ^ 2 = (ω * hoEUpdate ω E₀ J₀ dt) ^ 2 := by dsimp [E₁]; ring
      have h2' : ω ^ 2 * E₀ ^ 2 = (ω * E₀) ^ 2 := by ring
      linarith
    simp only [hω, ↓reduceIte, add_zero, hnum, zero_div] at hmain
    exact sub_eq_zero.mp hmain

private lemma problemB_integral_deriv_vel_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : Integrable g) (hg1 : Integrable (deriv g)) :
    ∫ v : ℝ, deriv g v = 0 := by
  have hdf : ∀ v : ℝ, (1 : ℝ) • fderiv ℝ g v 1 = deriv g v := fun v ↦ by simp
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℝ))
    (f := fun _ : ℝ ↦ (1 : ℝ)) (g := g) (v := (1 : ℝ)) (by simp)
    (hg1.congr (ae_of_all _ fun v ↦ (hdf v).symm)) (by simpa only [smul_eq_mul, one_mul] using hg0)
    (fun _ _ ↦ differentiableAt_const 1) (fun v _ ↦ hg.differentiable one_ne_zero v)
  simpa [hdf] using h

private lemma problemB_hasDerivAt_velIntegral {φ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hφ : Continuous φ) (hg : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2))
    {s₀ : ℝ} (hint : Integrable (fun v : ℝ ↦ φ v * g s₀ v))
    {δ : ℝ} (hδ : 0 < δ) {b : ℝ → ℝ} (hb : Integrable b)
    (hdom : ∀ τ ∈ Metric.ball s₀ δ, ∀ v : ℝ, |φ v| * |deriv (fun r ↦ g r v) τ| ≤ b v) :
    HasDerivAt (fun τ ↦ ∫ v : ℝ, φ v * g τ v)
      (∫ v : ℝ, φ v * deriv (fun r ↦ g r v) s₀) s₀ := by
  have hg_cont : ∀ τ, Continuous fun v ↦ g τ v := fun τ ↦
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont_deriv : Continuous fun v ↦ φ v * deriv (fun r ↦ g r v) s₀ := by
    refine hφ.mul ?_
    have heq : (fun v ↦ deriv (fun r ↦ g r v) s₀) =
        fun v ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (s₀, v) (1, 0) := by
      ext v
      have hd : HasDerivAt (fun r ↦ (r, v)) (1, (0 : ℝ)) s₀ :=
        (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ v)
      exact ((hg.differentiable one_ne_zero (s₀, v)).hasFDerivAt.comp_hasDerivAt s₀ hd).deriv
    rw [heq]
    exact ((hg.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ v ↦ φ v * g τ v) (F' := fun τ v ↦ φ v * deriv (fun r ↦ g r v) τ)
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun τ ↦ (hφ.mul (hg_cont τ)).aestronglyMeasurable)
    hint hcont_deriv.aestronglyMeasurable
    (ae_of_all _ fun v τ hτ ↦ by rw [Real.norm_eq_abs, abs_mul]; exact hdom τ hτ v)
    hb (ae_of_all _ fun v τ _ ↦ ((hg.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) τ).hasDerivAt.const_mul (φ v))).2

/-- Characteristic representation along velocity trajectories for any jointly `(t, v)`
differentiable solution `(f, E)` of `IsProblemBSol` with continuous `E(·, x)`:
`f s t x v = f s tn x (v - (q_s / m_s) ∫_{tn}^t E(τ, x) dτ)`. -/
theorem eq_problemBCharSol_of_isProblemBSol {S : ℕ} {q m : Fin S → ℝ}
    {f : Fin S → ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} (hsol : IsProblemBSol q m f E)
    (hdiff : ∀ s x τ w, DifferentiableAt ℝ (Function.uncurry (fun t' v' ↦ f s t' x v')) (τ, w))
    (hE_cont : ∀ x, Continuous (fun τ ↦ E τ x))
    (s : Fin S) (tn t x v : ℝ) :
    f s t x v = f s tn x (v - (q s / m s) * ∫ τ in tn..t, E τ x) := by
  let v₀ : ℝ := v - (q s / m s) * ∫ τ in tn..t, E τ x
  let wCurve : ℝ → ℝ := fun τ ↦ v₀ + (q s / m s) * ∫ r in tn..τ, E r x
  let γ : ℝ → ℝ := fun τ ↦ f s τ x (wCurve τ)
  have hw_deriv : ∀ τ, HasDerivAt wCurve ((q s / m s) * E τ x) τ := fun τ ↦ by
    have hint_d := ((hE_cont x).integral_hasStrictDerivAt tn τ).hasDerivAt
    simpa [wCurve] using (hint_d.const_mul (q s / m s)).const_add v₀
  have hγ : ∀ τ, HasDerivAt γ 0 τ := fun τ ↦ by
    let L := fderiv ℝ (Function.uncurry (fun t' v' ↦ f s t' x v')) (τ, wCurve τ)
    have hL : HasFDerivAt (Function.uncurry (fun t' v' ↦ f s t' x v')) L (τ, wCurve τ) :=
      (hdiff s x τ (wCurve τ)).hasFDerivAt
    have ht : HasDerivAt (fun r ↦ f s r x (wCurve τ)) (L (1, 0)) τ := by
      simpa [Function.comp_def, Function.uncurry] using
        hL.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (wCurve τ)))
    have hv : HasDerivAt (fun w ↦ f s τ x w) (L (0, 1)) (wCurve τ) := by
      simpa [Function.comp_def, Function.uncurry] using
        hL.comp_hasDerivAt (wCurve τ)
          ((hasDerivAt_const (wCurve τ) τ).prodMk (hasDerivAt_id (wCurve τ)))
    have hcurve : HasDerivAt (fun r ↦ (r, wCurve r)) (1, (q s / m s) * E τ x) τ :=
      (hasDerivAt_id τ).prodMk (hw_deriv τ)
    have hcomp : HasDerivAt γ (L (1, (q s / m s) * E τ x)) τ := by
      simpa [γ, Function.comp_def, Function.uncurry] using hL.comp_hasDerivAt τ hcurve
    refine hcomp.congr_deriv ?_
    have hvec : ((1 : ℝ), (q s / m s) * E τ x) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + ((q s / m s) * E τ x) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      ← ht.deriv, ← hv.deriv]
    exact (hsol.1 s τ x (wCurve τ)).2.2
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hγ τ).differentiableAt)
    (fun τ ↦ (hγ τ).deriv) t tn
  have hw_t : wCurve t = v := by dsimp [wCurve, v₀]; ring
  have hw_tn : wCurve tn = v₀ := by simp [wCurve]
  simpa [γ, hw_t, hw_tn, v₀] using hconst

/-- Pointwise PDE conservation laws for Problem B: for any `C¹`-in-`(t, v)` solution `(f, E)` of
`IsProblemBSol` with positive masses `m s > 0` and dominated velocity decay at `(t, x)`,
every species density `∫ f_s dv`, total mass density `∑_s m_s ∫ f_s dv`, and total energy density
`E^2 / 2 + ∑_s m_s ∫ (v^2 / 2) f_s dv` have zero time derivative at `t`, with kinetic-energy rate
`(d/dt) ∑_s m_s ∫ (v^2 / 2) f_s dv = E * J`. -/
theorem problemB_pointwise_invariant {S : ℕ} (q m : Fin S → ℝ)
    (f : Fin S → ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (hm : ∀ s, 0 < m s)
    (hsol : IsProblemBSol q m f E) (t x : ℝ)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f s p.1 x p.2))
    (hmom : ∀ s, Integrable (fun v : ℝ ↦ (1 + |v|) ^ 2 * |f s t x v|))
    (hvderiv : ∀ s, Integrable (fun v : ℝ ↦ (1 + |v|) ^ 2 * |deriv (fun w ↦ f s t x w) v|))
    (hdom_t : ∀ s, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + |v|) ^ 2 * |deriv (fun r ↦ f s r x v) τ| ≤ b v) :
    (∀ s, HasDerivAt (fun τ ↦ ∫ v : ℝ, f s τ x v) 0 t) ∧
    HasDerivAt (fun τ ↦ ∑ s, m s * ∫ v : ℝ, f s τ x v) 0 t ∧
    HasDerivAt (fun τ ↦ ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s τ x v)
      (E t x * ∑ s, q s * ∫ v : ℝ, v * f s t x v) t ∧
    HasDerivAt (fun τ ↦ E τ x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s τ x v) 0 t := by
  have h1_sq : ∀ v : ℝ, (1 : ℝ) ≤ (1 + |v|) ^ 2 := fun v ↦ by nlinarith [abs_nonneg v]
  have hv_sq : ∀ v : ℝ, |v| ≤ (1 + |v|) ^ 2 := fun v ↦ by nlinarith [abs_nonneg v]
  have hv2h_sq : ∀ v : ℝ, |v ^ 2 / 2| ≤ (1 + |v|) ^ 2 := fun v ↦ by
    rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg v, sq_abs v]
  have hrho : ∀ s, HasDerivAt (fun τ ↦ ∫ v : ℝ, f s τ x v) 0 t := fun s ↦ by
    obtain ⟨δ, hδ, b, hb, hdom⟩ := hdom_t s
    have hf_v : ContDiff ℝ 1 (fun w : ℝ ↦ f s t x w) :=
      (hf_cd s).comp (contDiff_const.prodMk contDiff_id)
    have hv_cont : Continuous fun v ↦ deriv (fun w ↦ f s t x w) v := by
      have heq : (fun v ↦ deriv (fun w ↦ f s t x w) v) =
          fun v ↦ fderiv ℝ (fun w ↦ f s t x w) v 1 := funext fun v ↦ by simp
      rw [heq]; exact (hf_v.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint0 : Integrable (fun v : ℝ ↦ f s t x v) :=
      (hmom s).mono' hf_v.continuous.aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (h1_sq v) (abs_nonneg _))
    have hint0_one : Integrable (fun v : ℝ ↦ (1 : ℝ) * f s t x v) := by
      simpa only [one_mul] using hint0
    have hint_dv0 : Integrable (fun v : ℝ ↦ deriv (fun w ↦ f s t x w) v) :=
      (hvderiv s).mono' hv_cont.aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (h1_sq v) (abs_nonneg _))
    have hdt := problemB_hasDerivAt_velIntegral (φ := fun _ ↦ (1 : ℝ))
      (g := fun τ v ↦ f s τ x v) continuous_const (hf_cd s) hint0_one hδ hb
      (fun τ hτ v ↦ by
        simpa using (mul_le_mul_of_nonneg_right (h1_sq v) (abs_nonneg _)).trans (hdom τ hτ v))
    have hdt' : HasDerivAt (fun τ ↦ ∫ v : ℝ, f s τ x v)
        (∫ v : ℝ, deriv (fun r ↦ f s r x v) t) t := by
      simpa only [one_mul] using hdt
    refine hdt'.congr_deriv ?_
    have hpde : (fun v : ℝ ↦ deriv (fun r ↦ f s r x v) t) =
        fun v ↦ -((q s / m s) * E t x) * deriv (fun w ↦ f s t x w) v :=
      funext fun v ↦ by linarith [(hsol.1 s t x v).2.2]
    rw [hpde, integral_const_mul, problemB_integral_deriv_vel_eq_zero hf_v hint0 hint_dv0, mul_zero]
  have hmass : HasDerivAt (fun τ ↦ ∑ s, m s * ∫ v : ℝ, f s τ x v) 0 t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun s _ ↦ (hrho s).const_mul (m s))
    simpa using hsum
  have henergy_s : ∀ s, HasDerivAt (fun τ ↦ ∫ v : ℝ, (v ^ 2 / 2) * f s τ x v)
      ((q s / m s) * E t x * ∫ v : ℝ, v * f s t x v) t := fun s ↦ by
    obtain ⟨δ, hδ, b, hb, hdom⟩ := hdom_t s
    have hf_v : ContDiff ℝ 1 (fun w : ℝ ↦ f s t x w) :=
      (hf_cd s).comp (contDiff_const.prodMk contDiff_id)
    have hv_cont : Continuous fun v ↦ deriv (fun w ↦ f s t x w) v := by
      have heq : (fun v ↦ deriv (fun w ↦ f s t x w) v) =
          fun v ↦ fderiv ℝ (fun w ↦ f s t x w) v 1 := funext fun v ↦ by simp
      rw [heq]; exact (hf_v.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint1 : Integrable (fun v : ℝ ↦ v * f s t x v) :=
      (hmom s).mono' (continuous_id'.mul hf_v.continuous).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hv_sq v) (abs_nonneg _))
    have hint2 : Integrable (fun v : ℝ ↦ (v ^ 2 / 2) * f s t x v) :=
      (hmom s).mono' (((continuous_pow 2).div_const 2).mul hf_v.continuous).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hv2h_sq v) (abs_nonneg _))
    have hint_dv2 : Integrable (fun v : ℝ ↦ (v ^ 2 / 2) * deriv (fun w ↦ f s t x w) v) :=
      (hvderiv s).mono' (((continuous_pow 2).div_const 2).mul hv_cont).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hv2h_sq v) (abs_nonneg _))
    have hdt := problemB_hasDerivAt_velIntegral (φ := fun v ↦ v ^ 2 / 2)
      (g := fun τ v ↦ f s τ x v) ((continuous_pow 2).div_const 2) (hf_cd s) hint2 hδ hb
      (fun τ hτ v ↦ (mul_le_mul_of_nonneg_right (hv2h_sq v) (abs_nonneg _)).trans (hdom τ hτ v))
    refine hdt.congr_deriv ?_
    have hpde : (fun v : ℝ ↦ (v ^ 2 / 2) * deriv (fun r ↦ f s r x v) t) =
        fun v ↦ -((q s / m s) * E t x) * ((v ^ 2 / 2) * deriv (fun w ↦ f s t x w) v) :=
      funext fun v ↦ by have h := (hsol.1 s t x v).2.2; nlinarith
    have hibp : ∫ v : ℝ, (v ^ 2 / 2) * deriv (fun w ↦ f s t x w) v =
        -∫ v : ℝ, v * f s t x v := by
      have hderiv_prod : ∀ v : ℝ, deriv (fun w ↦ (w ^ 2 / 2) * f s t x w) v =
          v * f s t x v + (v ^ 2 / 2) * deriv (fun w ↦ f s t x w) v := fun v ↦ by
        have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) v v := by
          simpa using (hasDerivAt_pow 2 v).div_const 2
        exact (h1.mul (hf_v.differentiable one_ne_zero v).hasDerivAt).deriv
      have hint_prod : Integrable (fun v ↦ deriv (fun w ↦ (w ^ 2 / 2) * f s t x w) v) := by
        simp_rw [hderiv_prod]; exact hint1.add hint_dv2
      have h0 := problemB_integral_deriv_vel_eq_zero
        (((contDiff_id.pow 2).div_const 2).mul hf_v) hint2 hint_prod
      have h0' : (∫ v : ℝ, v * f s t x v + (v ^ 2 / 2) * deriv (fun w ↦ f s t x w) v) = 0 :=
        (integral_congr_ae (ae_of_all _ fun v ↦ (hderiv_prod v).symm)).trans h0
      rw [integral_add hint1 hint_dv2] at h0'
      linarith
    rw [hpde, integral_const_mul, hibp]; ring
  have hkin : HasDerivAt (fun τ ↦ ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s τ x v)
      (E t x * ∑ s, q s * ∫ v : ℝ, v * f s t x v) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun s _ ↦ (henergy_s s).const_mul (m s))
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hms : m s ≠ 0 := (hm s).ne'
    field_simp [hms]
  have hE2 : HasDerivAt (fun τ ↦ E τ x ^ 2 / 2)
      (-(E t x * ∑ s, q s * ∫ v : ℝ, v * f s t x v)) t := by
    have hEt := (hsol.2 t x).1.hasDerivAt
    have hamp : deriv (fun τ ↦ E τ x) t = -∑ s, q s * ∫ v : ℝ, v * f s t x v := by
      linarith [(hsol.2 t x).2]
    refine ((hEt.pow 2).div_const 2).congr_deriv ?_
    rw [hamp]; ring
  exact ⟨hrho, hmass, hkin, (hE2.add hkin).congr_deriv (by ring)⟩

/-- Global PDE conservation of total mass and total energy on `[xMin, xMax]` for Problem B:
for any `C¹` solution `(f, E)` of `IsProblemBSol` with positive masses `m s > 0` and locally
dominated velocity moments near `t₀` and `[xMin, xMax]`, both
`∫ x in xMin..xMax, ∑_s m_s ∫ f_s(t, x, v) dv dx` and
`∫ x in xMin..xMax, (E(t, x)^2 / 2 + ∑_s m_s ∫ (v^2 / 2) f_s(t, x, v) dv) dx`
have zero time derivative at `t₀`. -/
theorem problemB_invariant {S : ℕ} (q m : Fin S → ℝ)
    (f : Fin S → ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (hm : ∀ s, 0 < m s)
    (hsol : IsProblemBSol q m f E)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f s p.1 p.2.1 p.2.2))
    (hE_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ E p.1 p.2))
    (xMin xMax t₀ : ℝ)
    (hdom : ∀ s, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ t ∈ Metric.ball t₀ δ,
        ∀ x ∈ Set.Ioo (min xMin xMax - δ) (max xMin xMax + δ), ∀ v : ℝ,
          (1 + |v|) ^ 2 *
            (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
              |deriv (fun w ↦ f s t x w) v|) ≤ b v) :
    HasDerivAt (fun t ↦ ∫ x in xMin..xMax, ∑ s, m s * ∫ v : ℝ, f s t x v) 0 t₀ ∧
    HasDerivAt (fun t ↦ ∫ x in xMin..xMax,
      (E t x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s t x v)) 0 t₀ := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have hM0 : (fun t ↦ ∫ x in xMin..xMax, ∑ s : Fin 0, m s * ∫ v : ℝ, f s t x v) =
        fun _ ↦ (0 : ℝ) := by
      ext t; simp
    have hE_const : (fun t ↦ ∫ x in xMin..xMax,
        (E t x ^ 2 / 2 + ∑ s : Fin 0, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s t x v)) =
        fun _ ↦ ∫ x in xMin..xMax, (E t₀ x ^ 2 / 2) := by
      ext t; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hEx : E t x = E t₀ x :=
        is_const_of_deriv_eq_zero (fun τ ↦ (hsol.2 τ x).1)
          (fun τ ↦ by simpa using (hsol.2 τ x).2) t t₀
      exact congrArg (fun z ↦ z ^ 2 / 2) hEx
    rw [hM0, hE_const]
    exact ⟨hasDerivAt_const t₀ _, hasDerivAt_const t₀ _⟩
  · have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    choose δ hδ b hb hdom_b using hdom
    let δ₀ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δ)
    have hδ₀ : 0 < δ₀ := lt_min zero_lt_one
      ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hδ s)
    have hδ₀_le : ∀ s, δ₀ ≤ δ s := fun s ↦
      (min_le_right 1 _).trans (Finset.inf'_le δ (Finset.mem_univ s))
    let st : Set ℝ := Metric.ball t₀ δ₀
    let sx : Set ℝ := Set.Ioo (min xMin xMax - δ₀) (max xMin xMax + δ₀)
    have hst : st ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ₀
    have ht₀ : t₀ ∈ st := Metric.mem_ball_self hδ₀
    have hsub_t : ∀ s, st ⊆ Metric.ball t₀ (δ s) := fun s ↦
      Metric.ball_subset_ball (hδ₀_le s)
    have hsub_x : ∀ s, sx ⊆ Set.Ioo (min xMin xMax - δ s) (max xMin xMax + δ s) :=
      fun s x hx ↦ ⟨by linarith [hx.1, hδ₀_le s], by linarith [hx.2, hδ₀_le s]⟩
    have huIcc_sub : [[xMin, xMax]] ⊆ sx := fun x hx ↦ by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [min_le_left xMin xMax], by linarith [le_max_right xMin xMax]⟩
      · exact ⟨by linarith [min_le_right xMin xMax], by linarith [le_max_left xMin xMax]⟩
    have hf_cont3 : ∀ s, Continuous fun p : ℝ × ℝ × ℝ ↦ f s p.1 p.2.1 p.2.2 :=
      fun s ↦ (hf_cd s).continuous
    have h1_sq : ∀ v : ℝ, (1 : ℝ) ≤ (1 + |v|) ^ 2 := fun v ↦ by nlinarith [abs_nonneg v]
    have hv2h_sq : ∀ v : ℝ, |v ^ 2 / 2| ≤ (1 + |v|) ^ 2 := fun v ↦ by
      rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg v, sq_abs v]
    have hpt : ∀ t ∈ st, ∀ x ∈ sx,
        HasDerivAt (fun τ ↦ ∑ s, m s * ∫ v : ℝ, f s τ x v) 0 t ∧
        HasDerivAt (fun τ ↦ E τ x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s τ x v) 0 t :=
      fun t ht x hx ↦ by
        have hres := problemB_pointwise_invariant q m f E hm hsol t x
          (fun s ↦ (hf_cd s).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
          (fun s ↦ by
            have hcf : Continuous (fun v : ℝ ↦ (1 + |v|) ^ 2 * |f s t x v|) :=
              (((continuous_const.add continuous_abs).pow 2).mul
                (continuous_abs.comp ((hf_cont3 s).comp
                  (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
            exact (hb s).mono' hcf.aestronglyMeasurable
              (ae_of_all _ fun v ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_abs]
                have hle : |f s t x v| ≤ |f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
                    |deriv (fun w ↦ f s t x w) v| := by
                  linarith [abs_nonneg (deriv (fun τ ↦ f s τ x v) t),
                    abs_nonneg (deriv (fun w ↦ f s t x w) v)]
                exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
                  (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v)))
          (fun s ↦ by
            have hf_v : ContDiff ℝ 1 (fun w : ℝ ↦ f s t x w) :=
              (hf_cd s).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
            have hv_cont : Continuous fun v ↦ deriv (fun w ↦ f s t x w) v := by
              have heq : (fun v ↦ deriv (fun w ↦ f s t x w) v) =
                  fun v ↦ fderiv ℝ (fun w ↦ f s t x w) v 1 := funext fun v ↦ by simp
              rw [heq]; exact (hf_v.continuous_fderiv one_ne_zero).clm_apply continuous_const
            have hcv : Continuous (fun v : ℝ ↦ (1 + |v|) ^ 2 * |deriv (fun w ↦ f s t x w) v|) :=
              (((continuous_const.add continuous_abs).pow 2).mul (continuous_abs.comp hv_cont))
            exact (hb s).mono' hcv.aestronglyMeasurable
              (ae_of_all _ fun v ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_abs]
                have hle : |deriv (fun w ↦ f s t x w) v| ≤
                    |f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
                      |deriv (fun w ↦ f s t x w) v| := by
                  linarith [abs_nonneg (f s t x v), abs_nonneg (deriv (fun τ ↦ f s τ x v) t)]
                exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
                  (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v)))
          (fun s ↦ by
            have hdist : dist t t₀ < δ₀ := Metric.mem_ball.mp ht
            refine ⟨δ₀ - dist t t₀, sub_pos.mpr hdist, b s, hb s, fun τ hτ v ↦ ?_⟩
            have hτ_st : τ ∈ st := Metric.mem_ball.mpr <| by
              have hτ' : dist τ t < δ₀ - dist t t₀ := Metric.mem_ball.mp hτ
              linarith [dist_triangle τ t t₀]
            have hle : |deriv (fun r' ↦ f s r' x v) τ| ≤
                |f s τ x v| + |deriv (fun r' ↦ f s r' x v) τ| +
                  |deriv (fun w ↦ f s τ x w) v| := by
              linarith [abs_nonneg (f s τ x v), abs_nonneg (deriv (fun w ↦ f s τ x w) v)]
            exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
              (hdom_b s τ (hsub_t s hτ_st) x (hsub_x s hx) v))
        exact ⟨hres.2.1, hres.2.2.2⟩
    have hsum_contOn : ∀ (g : Fin S → ℝ → ℝ), (∀ s, ContinuousOn (g s) sx) →
        ContinuousOn (fun x ↦ ∑ s : Fin S, g s x) sx := fun g hg ↦ by
      induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert _ _ ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hg _).add ih
    have hM_cont : ∀ t ∈ st, ContinuousOn (fun x ↦ ∑ s, m s * ∫ v : ℝ, f s t x v) sx :=
      fun t ht ↦ hsum_contOn _ fun s ↦ continuousOn_const.mul <|
        continuousOn_of_dominated
          (fun x _ ↦ ((hf_cont3 s).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          (fun x hx ↦ ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs]
            have hle : |f s t x v| ≤ (1 + |v|) ^ 2 *
                (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
                  |deriv (fun w ↦ f s t x w) v|) := by
              have h1 := mul_le_mul_of_nonneg_right (h1_sq v) (abs_nonneg (f s t x v))
              have h2 : (1 + |v|) ^ 2 * |f s t x v| ≤ (1 + |v|) ^ 2 *
                  (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
                    |deriv (fun w ↦ f s t x w) v|) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [abs_nonneg (deriv (fun τ ↦ f s τ x v) t),
                    abs_nonneg (deriv (fun w ↦ f s t x w) v)]) (by positivity)
              linarith
            exact hle.trans (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v))
          (hb s)
          (ae_of_all _ fun v ↦ ((hf_cont3 s).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn)
    have hEn_cont : ∀ t ∈ st, ContinuousOn
        (fun x ↦ E t x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s t x v) sx :=
      fun t ht ↦ by
        have hEc : ContinuousOn (fun x ↦ E t x ^ 2 / 2) sx :=
          (((hE_cd.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).div_const
            2).continuousOn
        refine hEc.add (hsum_contOn _ fun s ↦ continuousOn_const.mul ?_)
        exact continuousOn_of_dominated
          (fun x _ ↦ (((continuous_pow 2).div_const 2).mul ((hf_cont3 s).comp
            (continuous_const.prodMk
              (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
          (fun x hx ↦ ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := mul_le_mul_of_nonneg_right (hv2h_sq v) (abs_nonneg (f s t x v))
            have h2 : (1 + |v|) ^ 2 * |f s t x v| ≤ (1 + |v|) ^ 2 *
                (|f s t x v| + |deriv (fun τ ↦ f s τ x v) t| +
                  |deriv (fun w ↦ f s t x w) v|) :=
              mul_le_mul_of_nonneg_left
                (by linarith [abs_nonneg (deriv (fun τ ↦ f s τ x v) t),
                  abs_nonneg (deriv (fun w ↦ f s t x w) v)]) (by positivity)
            exact (h1.trans h2).trans (hdom_b s t (hsub_t s ht) x (hsub_x s hx) v))
          (hb s)
          (ae_of_all _ fun v ↦ (continuous_const.mul ((hf_cont3 s).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).continuousOn)
    have hM_int : IntervalIntegrable (fun x ↦ ∑ s, m s * ∫ v : ℝ, f s t₀ x v) volume xMin xMax :=
      ((hM_cont t₀ ht₀).mono huIcc_sub).intervalIntegrable
    have hEn_int : IntervalIntegrable
        (fun x ↦ E t₀ x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s t₀ x v)
        volume xMin xMax :=
      ((hEn_cont t₀ ht₀).mono huIcc_sub).intervalIntegrable
    have h0_int : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume xMin xMax :=
      intervalIntegrable_const
    have hM_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ ∑ s, m s * ∫ v : ℝ, f s t x v)
      (F' := fun _ _ ↦ (0 : ℝ))
      (bound := fun _ ↦ (0 : ℝ))
      hst
      (Filter.eventually_of_mem hst fun t ht ↦
        (((hM_cont t ht).mono huIcc_sub).intervalIntegrable
          (μ := volume)).def'.aestronglyMeasurable)
      hM_int
      aestronglyMeasurable_const
      (ae_of_all _ fun _ _ _ _ ↦ by simp)
      h0_int
      (ae_of_all _ fun x hx t ht ↦ (hpt t ht x (huIcc_sub (Set.uIoc_subset_uIcc hx))).1)
    have hEn_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ E t x ^ 2 / 2 + ∑ s, m s * ∫ v : ℝ, (v ^ 2 / 2) * f s t x v)
      (F' := fun _ _ ↦ (0 : ℝ))
      (bound := fun _ ↦ (0 : ℝ))
      hst
      (Filter.eventually_of_mem hst fun t ht ↦
        (((hEn_cont t ht).mono huIcc_sub).intervalIntegrable
          (μ := volume)).def'.aestronglyMeasurable)
      hEn_int
      aestronglyMeasurable_const
      (ae_of_all _ fun _ _ _ _ ↦ by simp)
      h0_int
      (ae_of_all _ fun x hx t ht ↦ (hpt t ht x (huIcc_sub (Set.uIoc_subset_uIcc hx))).2)
    simpa only [intervalIntegral.integral_zero] using And.intro hM_deriv.2 hEn_deriv.2

end ProblemB

end Papers.arxiv_2609_32206

end
