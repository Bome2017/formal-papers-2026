module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. I. Hurtado, G. Cortés-Guillén, "Taming
   nonlinear energy diffusion: The case of time-crystal energy condensates", arXiv:2607.07325
   (v1), https://arxiv.org/abs/2607.07325v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2607_07325.MicroscopicModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Basic

/-!
# Master Equation, Local Energy Conservation, and Average Current

Formalization of the first half of Section III of P. I. Hurtado and
G. Cortés-Guillén, *Taming nonlinear energy diffusion: The case of time-crystal energy
condensates*, `arXiv:2607.07325v1`, under standard Lean axioms.

## Main declarations

- `markovGenerator`: continuous-time Markov jump generator associated with the collision
  transition kernel `\omega(\bm{\epsilon}' | \bm{\epsilon})` (`\eqref{mastereq}`), with
  total exit rate identity and total energy annihilation.
- `instEnergyDrift`, `localMicroCurrent`: instantaneous site energy drift
  `\Delta_i(\bm{\epsilon})` (`\eqref{Deltak2}`, `\eqref{Delta_i}`) and local average
  microscopic current `\bar{q}_i(\bm{\epsilon})`, proving the exact discrete continuity
  equation `instEnergyDrift_eq_sub` (`\eqref{continuityeq}`) and global conservation.
- `meanAlpha`: exact average collision parameter `\bar{\alpha}_\chi(\nu)` (`\eqref{avealpha}`)
  evaluated by integration by parts, together with `localMicroCurrent_eq_meanAlpha`
  (`\eqref{avecurr}`).
- `weakFieldCurrentApprox`: first-order weak-field (`\chi = E / L`) current formula
  (`\eqref{avecurr2}`) and quantitative small-argument expansion of `\bar{\alpha}_\chi(\nu)`.
- `tendsto_diffusive_continuity_residual`, `macroscopic_balance_eq_zero`: diffusive
  hydrodynamic scaling limit (`x = i/L`, `t = \tau/L^2`, `L → ∞`) yielding the macroscopic
  balance law `\partial_t \rho + \partial_x j = 0` (`\eqref{balanceeq}`).

## Source correspondence

- `\label{sec3}` (`controlling-energy-diffusion-subm-v3.tex`, lines 209–266): continuous-time
  master equation `\eqref{mastereq}`, total exit rate `L\Omega(\bm{\epsilon})`, instantaneous
  site energy drift `\Delta_i(\bm{\epsilon})` (`\eqref{Deltak1}`–`\eqref{Delta_i}`),
  discrete continuity equation `\eqref{continuityeq}`, average current `\eqref{avecurr}`,
  exact mean collision parameter `\bar{\alpha}_\chi(\nu_i)` (`\eqref{avealpha}`), weak-field
  current `\eqref{avecurr2}`, and diffusive balance equation `\eqref{balanceeq}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07325

open Filter MeasureTheory Set Topology
open scoped Interval

noncomputable section

/-! ### Markov jump generator and total exit rate -/

/-- Continuous-time Markov jump generator
`(L\Phi)(\bm{\epsilon}) = \sum_{k=1}^L \pi(\nu_k) \int_0^1 f_\chi(\alpha | \nu_k)
  [\Phi(\bm{\epsilon}_\alpha^{(k)}) - \Phi(\bm{\epsilon})]\,d\alpha`
associated with the collision transition rates (`\eqref{mastereq}`). -/
def markovGenerator {L : ℕ} [NeZero L] (π : ℝ → ℝ) (χ : ℝ)
    (Φ : EnergyConfig L → ℝ) (ε : EnergyConfig L) : ℝ :=
  ∑ k : ZMod L, π (pairEnergy ε k) *
    ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε k) α *
      (Φ (collideConfig ε k α) - Φ ε)

/-- Definitional equation for `markovGenerator`. -/
theorem markovGenerator_def {L : ℕ} [NeZero L] :
    @markovGenerator L _ = fun π χ Φ ε ↦
      ∑ k : ZMod L, π (pairEnergy ε k) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε k) α *
          (Φ (collideConfig ε k α) - Φ ε) :=
  rfl

/-- Pointwise evaluation formula for `markovGenerator`. -/
theorem markovGenerator_apply {L : ℕ} [NeZero L] (π : ℝ → ℝ) (χ : ℝ)
    (Φ : EnergyConfig L → ℝ) (ε : EnergyConfig L) :
    markovGenerator π χ Φ ε =
      ∑ k : ZMod L, π (pairEnergy ε k) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε k) α *
          (Φ (collideConfig ε k α) - Φ ε) :=
  rfl

/-- The Markov generator annihilates constant observables. -/
theorem markovGenerator_const {L : ℕ} [NeZero L] (π : ℝ → ℝ) (χ c : ℝ)
    (ε : EnergyConfig L) :
    markovGenerator π χ (fun _ ↦ c) ε = 0 := by
  simp [markovGenerator_apply]

/-- The Markov generator annihilates the conserved total energy `\sum_{i=1}^L \epsilon_i`
when `2 ≤ L`. -/
theorem markovGenerator_totalEnergy {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (π : ℝ → ℝ) (χ : ℝ) (ε : EnergyConfig L) :
    markovGenerator π χ totalEnergy ε = 0 := by
  simp [markovGenerator_apply, collideConfig_totalEnergy hL]

/-- Total exit rate identity
`\sum_{k=1}^L \pi(\nu_k) \int_0^1 f_\chi(\alpha | \nu_k)\,d\alpha = \sum_{k=1}^L \pi(\nu_k)`
(`L \Omega(\bm{\epsilon}) = \int d\bm{\epsilon}'\,\omega(\bm{\epsilon}'|\bm{\epsilon})`). -/
theorem sum_mul_integral_tiltedAlphaPdf {L : ℕ} [NeZero L] (π : ℝ → ℝ) (χ : ℝ)
    (ε : EnergyConfig L) :
    ∑ k : ZMod L, π (pairEnergy ε k) *
      ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε k) α =
        totalExitRate π ε := by
  simp_rw [integral_tiltedAlphaPdf, mul_one, totalExitRate_apply]

/-- Total exit rate expressed in terms of `L \Omega(\bm{\epsilon})`. -/
theorem sum_mul_integral_tiltedAlphaPdf_eq_mul_escapeRateFactor {L : ℕ} [NeZero L]
    (π : ℝ → ℝ) (χ : ℝ) (ε : EnergyConfig L) :
    ∑ k : ZMod L, π (pairEnergy ε k) *
      ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε k) α =
        (L : ℝ) * escapeRateFactor π ε := by
  rw [sum_mul_integral_tiltedAlphaPdf, totalExitRate_eq_mul_escapeRateFactor]

/-! ### Instantaneous energy drift and discrete continuity equation -/

/-- Instantaneous expected rate of change `\Delta_i(\bm{\epsilon})` of the energy at site `i`
conditioned on configuration `\bm{\epsilon}` (`\eqref{Deltak2}`). -/
def instEnergyDrift {L : ℕ} [NeZero L] (π : ℝ → ℝ) (χ : ℝ)
    (i : ZMod L) (ε : EnergyConfig L) : ℝ :=
  markovGenerator π χ (fun ε' ↦ ε' i) ε

/-- Definitional equation for `instEnergyDrift`. -/
theorem instEnergyDrift_def {L : ℕ} [NeZero L] :
    @instEnergyDrift L _ = fun π χ i ε ↦ markovGenerator π χ (fun ε' ↦ ε' i) ε :=
  rfl

/-- Pointwise evaluation formula for `instEnergyDrift`. -/
theorem instEnergyDrift_apply {L : ℕ} [NeZero L] (π : ℝ → ℝ) (χ : ℝ)
    (i : ZMod L) (ε : EnergyConfig L) :
    instEnergyDrift π χ i ε = markovGenerator π χ (fun ε' ↦ ε' i) ε :=
  rfl

/-- Average instantaneous microscopic current
`\bar{q}_i(\bm{\epsilon}) = \pi(\nu_i) \int_0^1 f_\chi(\alpha | \nu_i)
  q(\bm{\epsilon}_\alpha^{(i)} | \bm{\epsilon})\,d\alpha`
across bond `(i, i + 1)` conditioned on `\bm{\epsilon}` (`\eqref{avecurr}`). -/
def localMicroCurrent {L : ℕ} (π : ℝ → ℝ) (χ : ℝ)
    (i : ZMod L) (ε : EnergyConfig L) : ℝ :=
  π (pairEnergy ε i) *
    ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε i) α * microCurrent ε i α

/-- Definitional equation for `localMicroCurrent`. -/
theorem localMicroCurrent_def {L : ℕ} :
    @localMicroCurrent L = fun π χ i ε ↦
      π (pairEnergy ε i) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε i) α * microCurrent ε i α :=
  rfl

/-- Pointwise evaluation formula for `localMicroCurrent`. -/
theorem localMicroCurrent_apply {L : ℕ} (π : ℝ → ℝ) (χ : ℝ)
    (i : ZMod L) (ε : EnergyConfig L) :
    localMicroCurrent π χ i ε =
      π (pairEnergy ε i) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε i) α * microCurrent ε i α :=
  rfl

private lemma zmod_sub_one_ne_self {L : ℕ} (hL : 2 ≤ L) (i : ZMod L) : i - 1 ≠ i := by
  intro h
  have h1 : (1 : ZMod L) = 0 := by
    have hsub : i - (i - 1) = i - i := congrArg (fun x : ZMod L ↦ i - x) h
    simpa using hsub
  have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
  have hle : L ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
  omega

/-- Two-bond integral decomposition (`\eqref{Delta_i}`) of the instantaneous energy drift
`\Delta_i(\bm{\epsilon})` into contributions from collisions on `(i - 1, i)` and `(i, i + 1)`. -/
theorem instEnergyDrift_eq_two_integrals {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (π : ℝ → ℝ) (χ : ℝ) (i : ZMod L) (ε : EnergyConfig L) :
    instEnergyDrift π χ i ε =
      (π (pairEnergy ε (i - 1)) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε (i - 1)) α *
          ((1 - α) * pairEnergy ε (i - 1) - ε i)) -
      (π (pairEnergy ε i) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε i) α *
          (ε i - α * pairEnergy ε i)) := by
  classical
  have hne : i - 1 ≠ i := zmod_sub_one_ne_self hL i
  rw [instEnergyDrift_apply, markovGenerator_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i - 1)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase (i - 1)).erase i,
        π (pairEnergy ε x) *
          ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε x) α *
            (collideConfig ε x α i - ε i) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
    have hxim1 : x ≠ i - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hix1 : i ≠ x + 1 := by
      intro heq
      exact hxim1 (by simpa using congrArg (fun z : ZMod L ↦ z - 1) heq.symm)
    have hzero :
        (fun α : ℝ ↦ tiltedAlphaPdf χ (pairEnergy ε x) α *
          (collideConfig ε x α i - ε i)) = fun _ ↦ (0 : ℝ) := by
      ext α
      rw [collideConfig_apply_of_ne ε hxi.symm hix1 α]
      ring
    rw [hzero]
    simp
  rw [hrest, add_zero]
  have hterm1 :
      ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε (i - 1)) α *
        (collideConfig ε (i - 1) α i - ε i) =
      ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε (i - 1)) α *
        ((1 - α) * pairEnergy ε (i - 1) - ε i) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have hsucc : (i - 1) + 1 = i := sub_add_cancel i 1
    have hc : collideConfig ε (i - 1) α i = (1 - α) * pairEnergy ε (i - 1) := by
      simpa [hsucc] using collideConfig_apply_succ hL ε (i - 1) α
    rw [hc]
  have hterm2 :
      π (pairEnergy ε i) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε i) α *
          (collideConfig ε i α i - ε i) =
      -(π (pairEnergy ε i) *
        ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ (pairEnergy ε i) α *
          (ε i - α * pairEnergy ε i)) := by
    have hfun :
        (fun α : ℝ ↦ tiltedAlphaPdf χ (pairEnergy ε i) α *
          (collideConfig ε i α i - ε i)) =
        fun α ↦ -(tiltedAlphaPdf χ (pairEnergy ε i) α *
          (ε i - α * pairEnergy ε i)) := by
      ext α
      rw [collideConfig_apply_self]
      ring
    rw [hfun, intervalIntegral.integral_neg, mul_neg]
  rw [hterm1, hterm2, ← sub_eq_add_neg]

/-- Exact discrete continuity identity (`\eqref{continuityeq}`):
`\Delta_i(\bm{\epsilon}) = \bar{q}_{i-1}(\bm{\epsilon}) - \bar{q}_i(\bm{\epsilon})`
for `2 ≤ L`. -/
theorem instEnergyDrift_eq_sub {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (π : ℝ → ℝ) (χ : ℝ) (i : ZMod L) (ε : EnergyConfig L) :
    instEnergyDrift π χ i ε =
      localMicroCurrent π χ (i - 1) ε - localMicroCurrent π χ i ε := by
  rw [instEnergyDrift_eq_two_integrals hL, localMicroCurrent_apply, localMicroCurrent_apply]
  congr 1
  · refine congrArg (fun x ↦ π (pairEnergy ε (i - 1)) * x)
      (intervalIntegral.integral_congr fun α _ ↦ ?_)
    have hsucc : (i - 1) + 1 = i := sub_add_cancel i 1
    rw [microCurrent_apply, pairEnergy_apply, hsucc]
    ring

/-- Global energy balance: the sum of instantaneous site energy drifts vanishes identically
for `2 ≤ L`. -/
theorem sum_instEnergyDrift_eq_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (π : ℝ → ℝ) (χ : ℝ) (ε : EnergyConfig L) :
    ∑ i : ZMod L, instEnergyDrift π χ i ε = 0 := by
  simp_rw [instEnergyDrift_eq_sub hL]
  rw [Finset.sum_sub_distrib]
  have hshift :
      ∑ i : ZMod L, localMicroCurrent π χ (i - 1) ε =
        ∑ i : ZMod L, localMicroCurrent π χ i ε :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) (fun j ↦ localMicroCurrent π χ j ε)
  rw [hshift, sub_self]

/-- Measure-integrated discrete continuity equation (`\eqref{Deltak1}`, `\eqref{continuityeq}`):
`\int \Delta_i(\bm{\epsilon})\,d\mu(\bm{\epsilon}) =
  \int \bar{q}_{i-1}(\bm{\epsilon})\,d\mu(\bm{\epsilon}) -
  \int \bar{q}_i(\bm{\epsilon})\,d\mu(\bm{\epsilon})`. -/
theorem integral_instEnergyDrift_eq_sub {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (π : ℝ → ℝ) (χ : ℝ) (i : ZMod L) (μ : Measure (EnergyConfig L))
    (hIntPrev : Integrable (fun ε ↦ localMicroCurrent π χ (i - 1) ε) μ)
    (hIntCurr : Integrable (fun ε ↦ localMicroCurrent π χ i ε) μ) :
    ∫ ε, instEnergyDrift π χ i ε ∂μ =
      (∫ ε, localMicroCurrent π χ (i - 1) ε ∂μ) -
        (∫ ε, localMicroCurrent π χ i ε ∂μ) := by
  simp_rw [instEnergyDrift_eq_sub hL]
  exact integral_sub hIntPrev hIntCurr

/-! ### Exact average collision parameter `\bar{\alpha}_\chi(\nu)` -/

/-- Average collision parameter
`\bar{\alpha}_\chi(\nu) = \int_0^1 \alpha f_\chi(\alpha | \nu)\,d\alpha`
(`\eqref{avealpha}`). -/
def meanAlpha (χ ν : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, α * tiltedAlphaPdf χ ν α

/-- Definitional equation for `meanAlpha`. -/
theorem meanAlpha_def :
    meanAlpha = fun χ ν ↦ ∫ α in (0 : ℝ)..1, α * tiltedAlphaPdf χ ν α :=
  rfl

/-- Pointwise evaluation formula for `meanAlpha`. -/
theorem meanAlpha_apply (χ ν : ℝ) :
    meanAlpha χ ν = ∫ α in (0 : ℝ)..1, α * tiltedAlphaPdf χ ν α :=
  rfl

/-- In the unbiased case `2\chi\nu = 0`, the average collision parameter is `1 / 2`. -/
@[simp]
theorem meanAlpha_apply_zero {χ ν : ℝ} (h : 2 * χ * ν = 0) :
    meanAlpha χ ν = 1 / 2 := by
  have hfn : (fun α ↦ α * tiltedAlphaPdf χ ν α) = fun α ↦ α := by
    ext α
    rw [tiltedAlphaPdf_apply_zero h, mul_one]
  have hderiv : ∀ α ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) α α := by
    intro α _
    convert (hasDerivAt_pow 2 α).div_const 2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [meanAlpha_apply, hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma integral_exp_neg_mul_unit (u : ℝ) (hu : u ≠ 0) :
    ∫ α in (0 : ℝ)..1, Real.exp (-u * α) = (1 - Real.exp (-u)) / u := by
  have hderiv : ∀ α ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ -(1 / u) * Real.exp (-u * x)) (Real.exp (-u * α)) α := by
    intro α _
    have hd : HasDerivAt (fun x ↦ -u * x) (-u) α := by
      simpa using (hasDerivAt_id α).const_mul (-u)
    convert (hd.exp).const_mul (-(1 / u)) using 1
    field_simp [hu]
  have hint : IntervalIntegrable (fun x ↦ Real.exp (-u * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x ↦ Real.exp (-u * x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

private lemma integral_id_mul_exp_neg_mul_unit (u : ℝ) (hu : u ≠ 0) :
    ∫ α in (0 : ℝ)..1, α * Real.exp (-u * α) =
      (1 - Real.exp (-u) - u * Real.exp (-u)) / u ^ 2 := by
  let v : ℝ → ℝ := fun x ↦ -(1 / u) * Real.exp (-u * x)
  have hu' : ∀ α ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x) 1 α :=
    fun α _ ↦ hasDerivAt_id α
  have hv' : ∀ α ∈ uIcc (0 : ℝ) 1, HasDerivAt v (Real.exp (-u * α)) α := by
    intro α _
    have hd : HasDerivAt (fun x ↦ -u * x) (-u) α := by
      simpa using (hasDerivAt_id α).const_mul (-u)
    convert (hd.exp).const_mul (-(1 / u)) using 1
    field_simp [hu]
  have hIntU : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hIntV : IntervalIntegrable (fun x ↦ Real.exp (-u * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x ↦ Real.exp (-u * x)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu' hv' hIntU hIntV
  have hconst : ∫ α in (0 : ℝ)..1, (1 : ℝ) * v α =
      -(1 / u) * ∫ α in (0 : ℝ)..1, Real.exp (-u * α) := by
    simp only [one_mul, v, intervalIntegral.integral_const_mul]
  rw [hibp, hconst, integral_exp_neg_mul_unit u hu]
  dsimp [v]
  simp only [zero_mul, one_mul, mul_one]
  field_simp [hu]
  ring

/-- Closed-form expression for `\bar{\alpha}_\chi(\nu)` when `2\chi\nu \neq 0`
(`\eqref{avealpha}`):
`\bar{\alpha}_\chi(\nu) = \frac{1}{2\chi\nu} - \frac{1}{e^{2\chi\nu} - 1}`. -/
theorem meanAlpha_apply_ne_zero {χ ν : ℝ} (h : 2 * χ * ν ≠ 0) :
    meanAlpha χ ν = 1 / (2 * χ * ν) - 1 / (Real.exp (2 * χ * ν) - 1) := by
  let u : ℝ := 2 * χ * ν
  have hu : u ≠ 0 := h
  have hfn : (fun α ↦ α * tiltedAlphaPdf χ ν α) =
      fun α ↦ (u / (1 - Real.exp (-u))) * (α * Real.exp (-u * α)) := by
    ext α
    rw [tiltedAlphaPdf_apply_ne_zero h]
    dsimp [u]
    simp only [neg_mul]
    ring
  rw [meanAlpha_apply, hfn, intervalIntegral.integral_const_mul,
    integral_id_mul_exp_neg_mul_unit u hu]
  have hdenNeg : 1 - Real.exp (-u) ≠ 0 := by
    intro heq
    have h0 : -u = 0 := by
      have := congrArg Real.log (show Real.exp (-u) = 1 by linarith)
      simpa using this
    exact hu (by linarith)
  have hdenPos : Real.exp u - 1 ≠ 0 := by
    intro heq
    have h0 : u = 0 := by
      have := congrArg Real.log (show Real.exp u = 1 by linarith)
      simpa using this
    exact hu h0
  have hexpProd : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  change (u / (1 - Real.exp (-u))) * ((1 - Real.exp (-u) - u * Real.exp (-u)) / u ^ 2) =
    1 / u - 1 / (Real.exp u - 1)
  have hratio : Real.exp (-u) / (1 - Real.exp (-u)) = 1 / (Real.exp u - 1) := by
    rw [div_eq_div_iff hdenNeg hdenPos]
    calc
      Real.exp (-u) * (Real.exp u - 1)
        = Real.exp u * Real.exp (-u) - Real.exp (-u) := by ring
      _ = 1 * (1 - Real.exp (-u)) := by rw [hexpProd]; ring
  calc
    (u / (1 - Real.exp (-u))) * ((1 - Real.exp (-u) - u * Real.exp (-u)) / u ^ 2)
      = 1 / u - Real.exp (-u) / (1 - Real.exp (-u)) := by
          field_simp [hu, hdenNeg]
    _ = 1 / u - 1 / (Real.exp u - 1) := by rw [hratio]

/-- Exact representation of the local average current in terms of `\bar{\alpha}_\chi(\nu_i)`
(`\eqref{avecurr}`):
`\bar{q}_i(\bm{\epsilon}) = \pi(\nu_i) [\epsilon_i - \nu_i \bar{\alpha}_\chi(\nu_i)]`. -/
theorem localMicroCurrent_eq_meanAlpha {L : ℕ} (π : ℝ → ℝ) (χ : ℝ)
    (i : ZMod L) (ε : EnergyConfig L) :
    localMicroCurrent π χ i ε =
      π (pairEnergy ε i) * (ε i - pairEnergy ε i * meanAlpha χ (pairEnergy ε i)) := by
  let ν : ℝ := pairEnergy ε i
  have hcont : Continuous (tiltedAlphaPdf χ ν) := continuous_tiltedAlphaPdf χ ν
  have hInt1 : IntervalIntegrable (fun α ↦ ε i * tiltedAlphaPdf χ ν α) volume 0 1 :=
    (continuous_const.mul hcont).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun α ↦ ν * (α * tiltedAlphaPdf χ ν α)) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul hcont)).intervalIntegrable 0 1
  have hsplit :
      (fun α ↦ tiltedAlphaPdf χ ν α * microCurrent ε i α) =
        fun α ↦ ε i * tiltedAlphaPdf χ ν α - ν * (α * tiltedAlphaPdf χ ν α) := by
    ext α
    rw [microCurrent_apply]
    dsimp [ν]
    ring
  rw [localMicroCurrent_apply]
  change π ν * ∫ α in (0 : ℝ)..1, tiltedAlphaPdf χ ν α * microCurrent ε i α =
    π ν * (ε i - ν * meanAlpha χ ν)
  rw [hsplit, intervalIntegral.integral_sub hInt1 hInt2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_tiltedAlphaPdf, mul_one, ← meanAlpha_apply]

/-! ### Weak-field expansion `\chi = E / L` -/

/-- First-order weak-field approximation (`\chi = E / L`) to the local average current
(`\eqref{avecurr2}`):
`\pi(\nu_i) \left[\frac{1}{2}(\epsilon_i - \epsilon_{i+1}) + \frac{E}{6L}\nu_i^2\right]`. -/
def weakFieldCurrentApprox {L : ℕ} (π : ℝ → ℝ) (E : ℝ)
    (ε : EnergyConfig L) (i : ZMod L) : ℝ :=
  π (pairEnergy ε i) *
    ((1 / 2 : ℝ) * (ε i - ε (i + 1)) + E / (6 * (L : ℝ)) * (pairEnergy ε i) ^ 2)

/-- Definitional equation for `weakFieldCurrentApprox`. -/
theorem weakFieldCurrentApprox_def {L : ℕ} :
    @weakFieldCurrentApprox L = fun π E ε i ↦
      π (pairEnergy ε i) *
        ((1 / 2 : ℝ) * (ε i - ε (i + 1)) + E / (6 * (L : ℝ)) * (pairEnergy ε i) ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `weakFieldCurrentApprox`. -/
theorem weakFieldCurrentApprox_apply {L : ℕ} (π : ℝ → ℝ) (E : ℝ)
    (ε : EnergyConfig L) (i : ZMod L) :
    weakFieldCurrentApprox π E ε i =
      π (pairEnergy ε i) *
        ((1 / 2 : ℝ) * (ε i - ε (i + 1)) + E / (6 * (L : ℝ)) * (pairEnergy ε i) ^ 2) :=
  rfl

/-- Substituting the first-order weak-field expansion
`\bar{\alpha}_{E/L}(\nu_i) \approx \frac{1}{2} - \frac{E\nu_i}{6L}`
into `\pi(\nu_i)[\epsilon_i - \nu_i \bar{\alpha}_\chi(\nu_i)]` produces `weakFieldCurrentApprox`
(`\eqref{avecurr2}`). -/
theorem firstOrderWeakFieldCurrent_eq {L : ℕ} (π : ℝ → ℝ) (E : ℝ)
    (ε : EnergyConfig L) (i : ZMod L) :
    π (pairEnergy ε i) *
        (ε i - pairEnergy ε i * (1 / 2 - (E / (L : ℝ)) * pairEnergy ε i / 6)) =
      weakFieldCurrentApprox π E ε i := by
  rw [weakFieldCurrentApprox_apply, pairEnergy_apply]
  ring

private lemma exp_sub_one_lower_bound {u : ℝ} (hu : |u| ≤ 1 / 3) :
    (1 / 2 : ℝ) * |u| ≤ |Real.exp u - 1| := by
  have hu1 : |u| ≤ 1 := by linarith
  have hb := Real.exp_bound hu1 (by decide : 0 < 2)
  have hsum : ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hb' : |Real.exp u - (1 + u)| ≤ (3 / 2 : ℝ) * |u| ^ 2 := by
    have hcoeff : (↑(Nat.succ 2) : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℝ)) ≤ 3 / 2 := by
      norm_num
    have hnonneg : 0 ≤ |u| ^ 2 := sq_nonneg _
    nlinarith
  have hquad : (3 / 2 : ℝ) * |u| ^ 2 ≤ (1 / 2 : ℝ) * |u| := by
    have hnonneg : 0 ≤ |u| := abs_nonneg u
    nlinarith
  have htri : |u| ≤ |Real.exp u - 1| + |Real.exp u - (1 + u)| := by
    calc
      |u| = |(Real.exp u - 1) - (Real.exp u - (1 + u))| := by ring_nf
      _ ≤ |Real.exp u - 1| + |Real.exp u - (1 + u)| := abs_sub _ _
  linarith

private lemma meanAlpha_taylor_numerator_bound {u : ℝ} (hu : |u| ≤ 1) :
    |(Real.exp u - 1) - u - (1 / 2 - u / 12) * u * (Real.exp u - 1)| ≤ 3 * |u| ^ 4 := by
  let R : ℝ := Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  have hb := Real.exp_bound hu (by decide : 0 < 4)
  have hsum : ∑ m ∈ Finset.range 4, u ^ m / (m.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum] at hb
  have hR : |R| ≤ |u| ^ 4 := by
    have hcoeff : (↑(Nat.succ 4) : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℝ)) ≤ 1 := by
      norm_num
    have hnonneg : 0 ≤ |u| ^ 4 := by positivity
    dsimp [R]
    nlinarith
  have hexp : Real.exp u - 1 = u + u ^ 2 / 2 + u ^ 3 / 6 + R := by
    dsimp [R]
    ring
  have hid :
      (Real.exp u - 1) - u - (1 / 2 - u / 12) * u * (Real.exp u - 1) =
        (-u ^ 4 / 24 + u ^ 5 / 72) + (1 - u / 2 + u ^ 2 / 12) * R := by
    rw [hexp]
    ring
  have hpoly : |-u ^ 4 / 24 + u ^ 5 / 72| ≤ |u| ^ 4 := by
    have hpow5 : |u| ^ 5 ≤ |u| ^ 4 := by
      have h0 : 0 ≤ |u| := abs_nonneg u
      calc
        |u| ^ 5 = |u| ^ 4 * |u| := by ring
        _ ≤ |u| ^ 4 * 1 := by gcongr
        _ = |u| ^ 4 := mul_one _
    calc
      |-u ^ 4 / 24 + u ^ 5 / 72|
        ≤ |-u ^ 4 / 24| + |u ^ 5 / 72| := abs_add_le _ _
      _ = |u| ^ 4 / 24 + |u| ^ 5 / 72 := by
            rw [abs_div, abs_neg, abs_pow, abs_div, abs_pow]
            norm_num
      _ ≤ |u| ^ 4 / 24 + |u| ^ 4 / 72 := by gcongr
      _ ≤ |u| ^ 4 := by
            have hnonneg : 0 ≤ |u| ^ 4 := by positivity
            linarith
  have hcoeff : |1 - u / 2 + u ^ 2 / 12| ≤ 2 := by
    have hu_bounds : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
    have hsq0 : 0 ≤ u ^ 2 := sq_nonneg u
    have hsq1 : u ^ 2 ≤ 1 := by nlinarith
    apply abs_le.mpr
    constructor <;> linarith
  rw [hid]
  calc
    |(-u ^ 4 / 24 + u ^ 5 / 72) + (1 - u / 2 + u ^ 2 / 12) * R|
      ≤ |-u ^ 4 / 24 + u ^ 5 / 72| + |(1 - u / 2 + u ^ 2 / 12) * R| := abs_add_le _ _
    _ = |-u ^ 4 / 24 + u ^ 5 / 72| + |1 - u / 2 + u ^ 2 / 12| * |R| := by rw [abs_mul]
    _ ≤ |u| ^ 4 + 2 * |u| ^ 4 := by gcongr
    _ = 3 * |u| ^ 4 := by ring

/-- Quantitative quadratic remainder bound for the linear weak-field approximation
`\bar{\alpha}_\chi(\nu) \approx \frac{1}{2} - \frac{\chi\nu}{6}` when `|2\chi\nu| \le 1 / 3`. -/
theorem meanAlpha_sub_linear_bound {χ ν : ℝ} (h : |2 * χ * ν| ≤ 1 / 3) :
    |meanAlpha χ ν - (1 / 2 - χ * ν / 6)| ≤ 6 * (2 * χ * ν) ^ 2 := by
  by_cases hu0 : 2 * χ * ν = 0
  · have hlin : 1 / 2 - χ * ν / 6 = 1 / 2 := by linarith
    rw [meanAlpha_apply_zero hu0, hlin, hu0]
    norm_num
  · let u : ℝ := 2 * χ * ν
    have hu : u ≠ 0 := hu0
    have habs : |u| ≤ 1 / 3 := h
    have habs1 : |u| ≤ 1 := by linarith
    have hexp_ne : Real.exp u - 1 ≠ 0 := by
      intro heq
      have h0 : u = 0 := by
        have := congrArg Real.log (show Real.exp u = 1 by linarith)
        simpa using this
      exact hu h0
    have hlin : (1 / 2 : ℝ) - χ * ν / 6 = 1 / 2 - u / 12 := by
      dsimp [u]
      ring
    rw [meanAlpha_apply_ne_zero hu0, hlin]
    change |(1 / u - 1 / (Real.exp u - 1)) - (1 / 2 - u / 12)| ≤ 6 * u ^ 2
    have hrew :
        (1 / u - 1 / (Real.exp u - 1)) - (1 / 2 - u / 12) =
          ((Real.exp u - 1) - u - (1 / 2 - u / 12) * u * (Real.exp u - 1)) /
            (u * (Real.exp u - 1)) := by
      field_simp [hu, hexp_ne]
    rw [hrew, abs_div, abs_mul]
    have hnum := meanAlpha_taylor_numerator_bound habs1
    have hden := exp_sub_one_lower_bound habs
    have habs_pos : 0 < |u| := abs_pos.mpr hu
    have hden_pos : 0 < |u| * ((1 / 2 : ℝ) * |u|) := by positivity
    calc
      |(Real.exp u - 1) - u - (1 / 2 - u / 12) * u * (Real.exp u - 1)| /
          (|u| * |Real.exp u - 1|)
        ≤ (3 * |u| ^ 4) / (|u| * |Real.exp u - 1|) := by
            gcongr
      _ ≤ (3 * |u| ^ 4) / (|u| * ((1 / 2 : ℝ) * |u|)) := by
            gcongr
      _ = 6 * u ^ 2 := by
            have hu_ne : |u| ≠ 0 := habs_pos.ne'
            rw [← sq_abs u]
            field_simp [hu_ne]
            ring

/-- Asymptotic small-field limit confirming
`\bar{\alpha}_{E/L}(\nu_i) = \frac{1}{2} - \frac{E\nu_i}{6L} + o(L^{-1})` as `L \to \infty`. -/
theorem tendsto_meanAlpha_weakField_sub_linear (E ν : ℝ) :
    Tendsto
      (fun L : ℕ ↦ (L : ℝ) * (meanAlpha (E / (L : ℝ)) ν - (1 / 2 - (E / (L : ℝ)) * ν / 6)))
      atTop (𝓝 0) := by
  have hLinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun L : ℕ ↦ |2 * (E / (L : ℝ)) * ν|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun L : ℕ ↦ (2 * E * ν) * (L : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hLinv.const_mul (2 * E * ν)
    have habs0 : Tendsto (fun L : ℕ ↦ |(2 * E * ν) * (L : ℝ)⁻¹|) atTop (𝓝 0) := by
      simpa using h0.abs
    refine habs0.congr fun L ↦ ?_
    congr 1
    ring
  have hev : ∀ᶠ L : ℕ in atTop,
      ‖(L : ℝ) * (meanAlpha (E / (L : ℝ)) ν - (1 / 2 - (E / (L : ℝ)) * ν / 6))‖ ≤
        (24 * E ^ 2 * ν ^ 2) * (L : ℝ)⁻¹ := by
    filter_upwards [harg.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
      eventually_ge_atTop 1] with L hLsmall hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
    have hbound := meanAlpha_sub_linear_bound hLsmall
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hLpos]
    calc
      (L : ℝ) * |meanAlpha (E / (L : ℝ)) ν - (1 / 2 - (E / (L : ℝ)) * ν / 6)|
        ≤ (L : ℝ) * (6 * (2 * (E / (L : ℝ)) * ν) ^ 2) := by gcongr
      _ = (24 * E ^ 2 * ν ^ 2) * (L : ℝ)⁻¹ := by
            field_simp [hLne]
            ring
  have hlim : Tendsto (fun L : ℕ ↦ (24 * E ^ 2 * ν ^ 2) * (L : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hLinv.const_mul (24 * E ^ 2 * ν ^ 2)
  exact squeeze_zero_norm' hev hlim

/-- Exact decomposition of the weak-field residual
`\bar{q}_i(\bm{\epsilon}) - \bar{q}_i^{\mathrm{wf}}(\bm{\epsilon})` at `\chi = E / L`
in terms of `\bar{\alpha}_{E/L}(\nu_i) - (\frac{1}{2} - \frac{E\nu_i}{6L})`. -/
theorem localMicroCurrent_sub_weakFieldCurrentApprox {L : ℕ} (π : ℝ → ℝ) (E : ℝ)
    (ε : EnergyConfig L) (i : ZMod L) :
    localMicroCurrent π (E / (L : ℝ)) i ε - weakFieldCurrentApprox π E ε i =
      -π (pairEnergy ε i) * pairEnergy ε i *
        (meanAlpha (E / (L : ℝ)) (pairEnergy ε i) -
          (1 / 2 - (E / (L : ℝ)) * pairEnergy ε i / 6)) := by
  rw [localMicroCurrent_eq_meanAlpha, ← firstOrderWeakFieldCurrent_eq]
  ring

/-- In the weak-field scaling `\chi = E / L` along configurations with uniformly bounded
local pair energy `|\nu_{i_L}| \le M_\nu` and collision rate `|\pi(\nu_{i_L})| \le M_\pi`,
the rescaled current residual
`L (\bar{q}_{i_L}(\bm{\epsilon}^{(L)}) - \bar{q}_{i_L}^{\mathrm{wf}}(\bm{\epsilon}^{(L)}))`
vanishes as `L \to \infty` (`\eqref{avecurr2}`). -/
theorem tendsto_weakFieldCurrent_residual (π : ℝ → ℝ) (E : ℝ)
    (ε : ∀ L : ℕ, EnergyConfig L) (i : ∀ L : ℕ, ZMod L)
    (Mν Mπ : ℝ)
    (hν : ∀ᶠ L : ℕ in atTop, |pairEnergy (ε L) (i L)| ≤ Mν)
    (hπ : ∀ᶠ L : ℕ in atTop, |π (pairEnergy (ε L) (i L))| ≤ Mπ) :
    Tendsto
      (fun L : ℕ ↦
        (L : ℝ) *
          (localMicroCurrent π (E / (L : ℝ)) (i L) (ε L) -
            weakFieldCurrentApprox π E (ε L) (i L)))
      atTop (𝓝 0) := by
  have hLinv : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hMν : 0 ≤ Mν := by
    rcases (hν.and (eventually_ge_atTop 1)).exists with ⟨L, hLν, _⟩
    exact (abs_nonneg _).trans hLν
  have hMπ : 0 ≤ Mπ := by
    rcases (hπ.and (eventually_ge_atTop 1)).exists with ⟨L, hLπ, _⟩
    exact (abs_nonneg _).trans hLπ
  have harg : Tendsto (fun L : ℕ ↦ (2 * |E| * Mν) * (L : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hLinv.const_mul (2 * |E| * Mν)
  have hev : ∀ᶠ L : ℕ in atTop,
      ‖(L : ℝ) *
        (localMicroCurrent π (E / (L : ℝ)) (i L) (ε L) -
          weakFieldCurrentApprox π E (ε L) (i L))‖ ≤
        (24 * Mπ * E ^ 2 * Mν ^ 3) * (L : ℝ)⁻¹ := by
    filter_upwards [hν, hπ,
      harg.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
      eventually_ge_atTop 1] with L hLν hLπ hLsmall hL1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
    let ν : ℝ := pairEnergy (ε L) (i L)
    have hν0 : 0 ≤ |ν| := abs_nonneg ν
    have hsmall' : |2 * (E / (L : ℝ)) * ν| ≤ 1 / 3 := by
      have habsEq : |2 * (E / (L : ℝ)) * ν| = (2 * |E| * |ν|) * (L : ℝ)⁻¹ := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hLpos, div_eq_mul_inv]
        ring
      rw [habsEq]
      have hle : (2 * |E| * |ν|) * (L : ℝ)⁻¹ ≤ (2 * |E| * Mν) * (L : ℝ)⁻¹ := by
        gcongr
      exact hle.trans hLsmall
    have hbound := meanAlpha_sub_linear_bound hsmall'
    rw [localMicroCurrent_sub_weakFieldCurrentApprox, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hLpos]
    have hquad : 6 * (2 * (E / (L : ℝ)) * ν) ^ 2 ≤
        (24 * E ^ 2 * Mν ^ 2) * (L : ℝ)⁻¹ ^ 2 := by
      have hsq : ν ^ 2 ≤ Mν ^ 2 := by
        rw [← sq_abs ν]
        gcongr
      have heq : 6 * (2 * (E / (L : ℝ)) * ν) ^ 2 =
          (24 * E ^ 2 * ν ^ 2) * (L : ℝ)⁻¹ ^ 2 := by
        field_simp [hLne]
        ring
      rw [heq]
      gcongr
    calc
      (L : ℝ) * (|π ν| * |ν| * |meanAlpha (E / (L : ℝ)) ν - (1 / 2 - (E / (L : ℝ)) * ν / 6)|)
        ≤ (L : ℝ) * (Mπ * Mν * ((24 * E ^ 2 * Mν ^ 2) * (L : ℝ)⁻¹ ^ 2)) := by
            gcongr
            exact hbound.trans hquad
      _ = (24 * Mπ * E ^ 2 * Mν ^ 3) * (L : ℝ)⁻¹ := by
            field_simp [hLne]
  have hlim : Tendsto (fun L : ℕ ↦ (24 * Mπ * E ^ 2 * Mν ^ 3) * (L : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hLinv.const_mul (24 * Mπ * E ^ 2 * Mν ^ 3)
  exact squeeze_zero_norm' hev hlim

/-! ### Diffusive hydrodynamic scaling limit (`\eqref{balanceeq}`) -/

/-- Diffusive hydrodynamic scaling of the discrete continuity residual
`L^2 [(\rho(x_0, t_0 + L^{-2}) - \rho(x_0, t_0)) -
  (L^{-1} j(x_0 - L^{-1}, t_0) - L^{-1} j(x_0, t_0))] \to \partial_t \rho(x_0, t_0) +
  \partial_x j(x_0, t_0)` as `L \to \infty` (`\eqref{balanceeq}`). -/
theorem tendsto_diffusive_continuity_residual (ρ j : ℝ → ℝ → ℝ)
    (x₀ t₀ ρt jx : ℝ)
    (hρ : HasDerivAt (fun t ↦ ρ x₀ t) ρt t₀)
    (hj : HasDerivAt (fun x ↦ j x t₀) jx x₀) :
    Tendsto
      (fun L : ℕ ↦
        (L : ℝ) ^ 2 *
          ((ρ x₀ (t₀ + (L : ℝ)⁻¹ ^ 2) - ρ x₀ t₀) -
            ((L : ℝ)⁻¹ * j (x₀ - (L : ℝ)⁻¹) t₀ - (L : ℝ)⁻¹ * j x₀ t₀)))
      atTop (𝓝 (ρt + jx)) := by
  have hLinv0 : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLinv2 : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ ^ 2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hLinv0.pow 2
    · filter_upwards [eventually_ge_atTop 1] with L hL1
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact pow_ne_zero 2 (inv_ne_zero hLne)
  have hNegLinv : Tendsto (fun L : ℕ ↦ -(L : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hLinv0.neg
    · filter_upwards [eventually_ge_atTop 1] with L hL1
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact neg_ne_zero.mpr (inv_ne_zero hLne)
  have htimeLim :
      Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 * (ρ x₀ (t₀ + (L : ℝ)⁻¹ ^ 2) - ρ x₀ t₀))
        atTop (𝓝 ρt) := by
    have hcomp := hρ.tendsto_slope_zero.comp hLinv2
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL1
    dsimp [Function.comp]
    rw [inv_pow, inv_inv]
  have hspaceLim :
      Tendsto
        (fun L : ℕ ↦
          -((L : ℝ) ^ 2 * ((L : ℝ)⁻¹ * j (x₀ - (L : ℝ)⁻¹) t₀ - (L : ℝ)⁻¹ * j x₀ t₀)))
        atTop (𝓝 jx) := by
    have hcomp := hj.tendsto_slope_zero.comp hNegLinv
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL1
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [Function.comp]
    rw [← sub_eq_add_neg]
    field_simp [hLne]
  have hsum := htimeLim.add hspaceLim
  refine hsum.congr fun L ↦ ?_
  ring

/-- Macroscopic continuity / balance law (`\eqref{balanceeq}`): if the diffusively rescaled
finite-difference continuity residual vanishes as `L \to \infty`, then
`\partial_t \rho(x_0, t_0) + \partial_x j(x_0, t_0) = 0`. -/
theorem macroscopic_balance_eq_zero (ρ j : ℝ → ℝ → ℝ)
    (x₀ t₀ ρt jx : ℝ)
    (hρ : HasDerivAt (fun t ↦ ρ x₀ t) ρt t₀)
    (hj : HasDerivAt (fun x ↦ j x t₀) jx x₀)
    (hres : Tendsto
      (fun L : ℕ ↦
        (L : ℝ) ^ 2 *
          ((ρ x₀ (t₀ + (L : ℝ)⁻¹ ^ 2) - ρ x₀ t₀) -
            ((L : ℝ)⁻¹ * j (x₀ - (L : ℝ)⁻¹) t₀ - (L : ℝ)⁻¹ * j x₀ t₀)))
      atTop (𝓝 0)) :
    ρt + jx = 0 :=
  tendsto_nhds_unique (tendsto_diffusive_continuity_residual ρ j x₀ t₀ ρt jx hρ hj) hres

end

end Papers.arxiv_2607_07325
