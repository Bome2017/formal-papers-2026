module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtremumDemodulation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Problem Formulation and Trajectory Generation for Distributed Wave-PDE ESC

Formalization of Section 2.1–2.3 of Muchave, Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`),
*Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*:
- Locally quadratic static map $Q(\Theta) = y^\ast + \frac{H}{2}(\Theta - \Theta^\ast)^2$
  (Assumption 1, `\eqref{eq:output}`–`\eqref{eq:output_quadratic}`) and distributed wave-PDE
  actuation dynamics (`\eqref{eq:6}`–`\eqref{eq:2}`).
- Multiplicative gradient and Hessian demodulation signals $M(t) = \frac{2}{a}\sin(\omega t)$ and
  $N(t) = -\frac{8}{a^2}\cos(2\omega t)$ (`\eqref{eq:12}`–`\eqref{eq:13}`).
- Motion-planning trajectory generation problem (`\eqref{eq:28}`–`\eqref{eq:25}`) and its exact
  analytical solution $\beta(x, t) = \frac{a\omega}{\sin(\omega D)} \cos(\omega x)\sin(\omega t)$
  with boundary probing signal $S(t) = \beta(D, t)$ under the non-resonance condition
  $\omega \neq k\pi/D$ (`\eqref{eq:probing_frequencies}`, Lemma 1 `\label{lem:Sdesign}`),
  including the Taylor-series coefficient recurrence
  (`\eqref{eq:candidate_beta}`–`\eqref{eq:A_solution}`)
  and uniform amplitude bound $|S(t)| \le |a|\omega |\cot(\omega D)|$.

## Main declarations

- `Papers.arxiv_2601_02607.staticMap`: locally quadratic static map $Q$.
- `Papers.arxiv_2601_02607.IsDistributedWaveActuation`: distributed wave-PDE actuation
  dynamics (`\eqref{eq:6}`–`\eqref{eq:2}`).
- `Papers.arxiv_2601_02607.IsNonResonantFreq`: non-resonance condition $\omega \neq k\pi / D$
  (`\eqref{eq:probing_frequencies}`).
- `Papers.arxiv_2601_02607.trajectoryBeta`, `Papers.arxiv_2601_02607.perturbationSignal`:
  distributed trajectory $\beta(x, t)$ and boundary probing signal $S(t)$
  (`\eqref{eq:beta_solution}`, `\eqref{eq:S_signal}`).
- `Papers.arxiv_2601_02607.trajectoryBeta_solves_motionPlanning`: Lemma 1.
- `Papers.arxiv_2601_02607.hasSum_betaTaylorCoeff`: Taylor-series recurrence and sum
  representation (`\eqref{eq:candidate_beta}`–`\eqref{eq:candidate_beta_2cu}`).
- `Papers.arxiv_2601_02607.abs_perturbationSignal_le`: uniform amplitude bound on $S(t)$.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  - `\label{assump:quadratic_Q}`, `\eqref{eq:output}`–`\eqref{eq:output_quadratic}` → `staticMap`
  - `\eqref{eq:6}`–`\eqref{eq:2}` → `IsDistributedWaveActuation`
  - `\eqref{eq:12}`–`\eqref{eq:13}` → `gradientDemodEstimate`, `hessianDemodEstimate`
  - `\eqref{eq:28}`–`\eqref{eq:25}`, `\eqref{eq:probing_frequencies}`, `\label{lem:Sdesign}` →
    `IsNonResonantFreq`, `trajectoryBeta`, `perturbationSignal`,
    `trajectoryBeta_solves_motionPlanning`, `hasSum_betaTaylorCoeff`,
    `abs_perturbationSignal_le`.

## Formalization Notes

None for Section 2.1–2.3.
-/

@[expose] public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ### Section 2.1: Static Quadratic Map and Distributed Wave-PDE Actuation -/

/-- Locally quadratic static map $Q(\Theta) = y^\ast + \frac{H}{2}(\Theta - \Theta^\ast)^2$
(Assumption 1, `\eqref{eq:quadratic_map}`). -/
def staticMap (yStar thetaStar H Θ : ℝ) : ℝ :=
  ODE.quadraticExtremumMap yStar thetaStar H Θ

theorem staticMap_def (yStar thetaStar H : ℝ) :
    staticMap yStar thetaStar H = ODE.quadraticExtremumMap yStar thetaStar H := rfl

@[simp, grind =] theorem staticMap_apply (yStar thetaStar H Θ : ℝ) :
    staticMap yStar thetaStar H Θ = yStar + (H / 2) * (Θ - thetaStar) ^ 2 := rfl

/-- Distributed wave-PDE actuation dynamics on $[0, D] \times [0, \infty)$
(`\eqref{eq:6}`–`\eqref{eq:2}`):
$\Theta(t) = \int_0^D \alpha(y, t)\,dy$, $\partial_{tt}\alpha(x, t) = \partial_{xx}\alpha(x, t)$,
$\partial_x\alpha(0, t) = 0$, and $\alpha(D, t) = \theta(t)$. -/
structure IsDistributedWaveActuation (D : ℝ) (α : ℝ → ℝ → ℝ) (θ Θ : ℝ → ℝ) : Prop where
  /-- Distributed map input $\Theta(t) = \int_0^D \alpha(y, t)\,dy$ (`\eqref{eq:6}`). -/
  input_eq_integral : ∀ t ≥ 0, Θ t = ∫ y in (0 : ℝ)..D, α y t
  /-- Spatial integrability of $\alpha(\cdot, t)$ on $[0, D]$. -/
  integrable_space : ∀ t ≥ 0, IntervalIntegrable (fun y ↦ α y t) volume 0 D
  /-- Second-order spatial derivatives $\partial_{xx}\alpha(x, t)$ (`\eqref{eq:1}`). -/
  hasDeriv_xx : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
    HasDerivAt (fun ξ ↦ deriv (fun z ↦ α z t) ξ)
      (deriv (fun z ↦ deriv (fun w ↦ α w t) z) x) x
  /-- Second-order temporal derivatives $\partial_{tt}\alpha(x, t)$ (`\eqref{eq:1}`). -/
  hasDeriv_tt : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
    HasDerivAt (fun τ ↦ deriv (fun s ↦ α x s) τ)
      (deriv (fun s ↦ deriv (fun r ↦ α x r) s) t) t
  /-- Undamped wave equation $\partial_{tt}\alpha(x, t) = \partial_{xx}\alpha(x, t)$
  (`\eqref{eq:1}`). -/
  wave_eq : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
    deriv (fun s ↦ deriv (fun r ↦ α x r) s) t = deriv (fun z ↦ deriv (fun w ↦ α w t) z) x
  /-- Neumann boundary condition $\partial_x\alpha(0, t) = 0$ (`\eqref{eq:2b}`). -/
  neumann_zero : ∀ t ≥ 0, deriv (fun z ↦ α z t) 0 = 0
  /-- Dirichlet actuation boundary condition $\alpha(D, t) = \theta(t)$ (`\eqref{eq:2}`). -/
  dirichlet_D : ∀ t ≥ 0, α D t = θ t

/-! ### Section 2.2: Multiplicative Gradient and Hessian Demodulators -/

/-- Gradient demodulation estimate $\hat{G}(t) = M(t) y(t)$ with $M(t) = \frac{2}{a}\sin(\omega t)$
(`\eqref{eq:12}`). -/
def gradientDemodEstimate (a ω : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ODE.gradientDemodulator a ω t * y t

theorem gradientDemodEstimate_def (a ω : ℝ) (y : ℝ → ℝ) :
    gradientDemodEstimate a ω y = fun t ↦ ODE.gradientDemodulator a ω t * y t := rfl

@[simp, grind =] theorem gradientDemodEstimate_apply (a ω : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    gradientDemodEstimate a ω y t = (2 / a) * Real.sin (ω * t) * y t := rfl

/-- Hessian demodulation estimate $\hat{H}(t) = N(t) y(t)$ with
$N(t) = -\frac{8}{a^2}\cos(2\omega t)$ (`\eqref{eq:13}`). -/
def hessianDemodEstimate (a ω : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ODE.hessianDemodulator a ω t * y t

theorem hessianDemodEstimate_def (a ω : ℝ) (y : ℝ → ℝ) :
    hessianDemodEstimate a ω y = fun t ↦ ODE.hessianDemodulator a ω t * y t := rfl

@[simp, grind =] theorem hessianDemodEstimate_apply (a ω : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    hessianDemodEstimate a ω y t = -(8 / a ^ 2) * Real.cos (2 * ω * t) * y t := rfl

/-! ### Section 2.3: Probing Frequency Condition and Trajectory Generation (Lemma 1) -/

/-- Non-resonance condition (`\eqref{eq:probing_frequencies}`): $D > 0$, $\omega > 0$, and
$\omega \neq \frac{k\pi}{D}$ for every $k \in \mathbb{N}$. -/
def IsNonResonantFreq (D ω : ℝ) : Prop :=
  0 < D ∧ 0 < ω ∧ ∀ k : ℕ, ω ≠ (k : ℝ) * Real.pi / D

theorem isNonResonantFreq_def (D ω : ℝ) :
    IsNonResonantFreq D ω = (0 < D ∧ 0 < ω ∧ ∀ k : ℕ, ω ≠ (k : ℝ) * Real.pi / D) := rfl

/-- Characterization of `IsNonResonantFreq D ω` by $\sin(\omega D) \neq 0$ for $D, \omega > 0$. -/
theorem isNonResonantFreq_iff_sin_ne_zero {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    IsNonResonantFreq D ω ↔ Real.sin (ω * D) ≠ 0 := by
  rw [isNonResonantFreq_def, ne_eq, Real.sin_eq_zero_iff]
  refine ⟨fun ⟨_, _, hne⟩ ⟨k, hk⟩ ↦ ?_, fun hsin ↦ ⟨hD, hω, fun k hk ↦ hsin ⟨(k : ℤ), ?_⟩⟩⟩
  · have hkpos : (0 : ℤ) < k := by
      by_contra hle
      push Not at hle
      have hmul : (k : ℝ) * Real.pi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
      linarith [mul_pos hω hD]
    have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hkpos.le
    exact hne k.toNat (by rw [hkcast, eq_div_iff hD.ne', hk])
  · rw [Int.cast_natCast]
    exact ((eq_div_iff hD.ne').mp hk).symm

theorem IsNonResonantFreq.sin_mul_ne_zero {D ω : ℝ} (h : IsNonResonantFreq D ω) :
    Real.sin (ω * D) ≠ 0 :=
  (isNonResonantFreq_iff_sin_ne_zero h.1 h.2.1).mp h

/-- Analytical solution $\beta(x, t) = \frac{a\omega}{\sin(\omega D)} \cos(\omega x) \sin(\omega t)$
to the trajectory generation problem (`\eqref{eq:beta_solution}`, Lemma 1). -/
def trajectoryBeta (D a ω x t : ℝ) : ℝ :=
  (a * ω / Real.sin (ω * D)) * Real.cos (ω * x) * Real.sin (ω * t)

theorem trajectoryBeta_def (D a ω : ℝ) :
    trajectoryBeta D a ω =
      fun x t ↦ (a * ω / Real.sin (ω * D)) * Real.cos (ω * x) * Real.sin (ω * t) := rfl

@[simp, grind =] theorem trajectoryBeta_apply (D a ω x t : ℝ) :
    trajectoryBeta D a ω x t =
      (a * ω / Real.sin (ω * D)) * Real.cos (ω * x) * Real.sin (ω * t) := rfl

/-- Boundary probing signal $S(t) = \beta(D, t) = \frac{a\omega}{\sin(\omega D)} \cos(\omega D)
\sin(\omega t)$ (`\eqref{eq:S_signal}`, Lemma 1). -/
def perturbationSignal (D a ω t : ℝ) : ℝ :=
  trajectoryBeta D a ω D t

theorem perturbationSignal_def (D a ω : ℝ) :
    perturbationSignal D a ω = fun t ↦ trajectoryBeta D a ω D t := rfl

@[simp, grind =] theorem perturbationSignal_apply (D a ω t : ℝ) :
    perturbationSignal D a ω t =
      (a * ω / Real.sin (ω * D)) * Real.cos (ω * D) * Real.sin (ω * t) := rfl

/-- First spatial derivative of $\beta(x, t)$ (`\eqref{eq:beta_solution}`). -/
theorem hasDerivAt_trajectoryBeta_x (D a ω x t : ℝ) :
    HasDerivAt (fun ξ ↦ trajectoryBeta D a ω ξ t)
      (-(a * ω ^ 2 / Real.sin (ω * D)) * Real.sin (ω * x) * Real.sin (ω * t)) x := by
  rw [trajectoryBeta_def]
  have hcos : HasDerivAt (fun ξ ↦ Real.cos (ω * ξ)) (-Real.sin (ω * x) * ω) x :=
    (Real.hasDerivAt_cos (ω * x)).comp x (hasDerivAt_const_mul ω)
  exact ((hcos.const_mul (a * ω / Real.sin (ω * D))).mul_const (Real.sin (ω * t))).congr_deriv
    (by ring)

theorem deriv_trajectoryBeta_x (D a ω x t : ℝ) :
    deriv (fun ξ ↦ trajectoryBeta D a ω ξ t) x =
      -(a * ω ^ 2 / Real.sin (ω * D)) * Real.sin (ω * x) * Real.sin (ω * t) :=
  (hasDerivAt_trajectoryBeta_x D a ω x t).deriv

/-- Second spatial derivative of $\beta(x, t)$ (`\eqref{eq:26}`). -/
theorem hasDerivAt_trajectoryBeta_xx (D a ω x t : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun z ↦ trajectoryBeta D a ω z t) ξ)
      (-ω ^ 2 * trajectoryBeta D a ω x t) x := by
  have hfn : (fun ξ ↦ deriv (fun z ↦ trajectoryBeta D a ω z t) ξ) =
      fun ξ ↦ -(a * ω ^ 2 / Real.sin (ω * D)) * Real.sin (ω * ξ) * Real.sin (ω * t) :=
    funext fun ξ ↦ deriv_trajectoryBeta_x D a ω ξ t
  rw [hfn]
  have hsin : HasDerivAt (fun ξ ↦ Real.sin (ω * ξ)) (Real.cos (ω * x) * ω) x :=
    (Real.hasDerivAt_sin (ω * x)).comp x (hasDerivAt_const_mul ω)
  exact ((hsin.const_mul (-(a * ω ^ 2 / Real.sin (ω * D)))).mul_const
    (Real.sin (ω * t))).congr_deriv (by simp only [trajectoryBeta_apply]; ring)

theorem deriv_trajectoryBeta_xx (D a ω x t : ℝ) :
    deriv (fun ξ ↦ deriv (fun z ↦ trajectoryBeta D a ω z t) ξ) x =
      -ω ^ 2 * trajectoryBeta D a ω x t :=
  (hasDerivAt_trajectoryBeta_xx D a ω x t).deriv

/-- First temporal derivative of $\beta(x, t)$. -/
theorem hasDerivAt_trajectoryBeta_t (D a ω x t : ℝ) :
    HasDerivAt (fun τ ↦ trajectoryBeta D a ω x τ)
      ((a * ω ^ 2 / Real.sin (ω * D)) * Real.cos (ω * x) * Real.cos (ω * t)) t := by
  rw [trajectoryBeta_def]
  have hsin : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t (hasDerivAt_const_mul ω)
  exact (hsin.const_mul ((a * ω / Real.sin (ω * D)) * Real.cos (ω * x))).congr_deriv (by ring)

theorem deriv_trajectoryBeta_t (D a ω x t : ℝ) :
    deriv (fun τ ↦ trajectoryBeta D a ω x τ) t =
      (a * ω ^ 2 / Real.sin (ω * D)) * Real.cos (ω * x) * Real.cos (ω * t) :=
  (hasDerivAt_trajectoryBeta_t D a ω x t).deriv

/-- Second temporal derivative of $\beta(x, t)$ (`\eqref{eq:26}`). -/
theorem hasDerivAt_trajectoryBeta_tt (D a ω x t : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun s ↦ trajectoryBeta D a ω x s) τ)
      (-ω ^ 2 * trajectoryBeta D a ω x t) t := by
  have hfn : (fun τ ↦ deriv (fun s ↦ trajectoryBeta D a ω x s) τ) =
      fun τ ↦ (a * ω ^ 2 / Real.sin (ω * D)) * Real.cos (ω * x) * Real.cos (ω * τ) :=
    funext fun τ ↦ deriv_trajectoryBeta_t D a ω x τ
  rw [hfn]
  have hcos : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t (hasDerivAt_const_mul ω)
  exact (hcos.const_mul ((a * ω ^ 2 / Real.sin (ω * D)) * Real.cos (ω * x))).congr_deriv
    (by simp only [trajectoryBeta_apply]; ring)

theorem deriv_trajectoryBeta_tt (D a ω x t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ trajectoryBeta D a ω x s) τ) t =
      -ω ^ 2 * trajectoryBeta D a ω x t :=
  (hasDerivAt_trajectoryBeta_tt D a ω x t).deriv

/-- **Lemma 1, part 1**: $\beta(x, t)$ satisfies the 1D wave PDE
$\partial_{tt}\beta(x, t) = \partial_{xx}\beta(x, t)$ (`\eqref{eq:26}`). -/
theorem trajectoryBeta_wave_eq (D a ω x t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ trajectoryBeta D a ω x s) τ) t =
      deriv (fun ξ ↦ deriv (fun z ↦ trajectoryBeta D a ω z t) ξ) x := by
  rw [deriv_trajectoryBeta_tt, deriv_trajectoryBeta_xx]

/-- **Lemma 1, part 2**: $\beta(x, t)$ satisfies the Neumann boundary
condition $\partial_x\beta(0, t) = 0$ (`\eqref{27}`). -/
theorem trajectoryBeta_neumann_zero (D a ω t : ℝ) :
    deriv (fun ξ ↦ trajectoryBeta D a ω ξ t) 0 = 0 := by
  rw [deriv_trajectoryBeta_x, mul_zero, Real.sin_zero, mul_zero, zero_mul]

/-- **Lemma 1, part 3**: $\beta(x, t)$ satisfies the distributed integral
target $\int_0^D \beta(y, t)\,dy = a\sin(\omega t)$ (`\eqref{eq:28}`). -/
theorem integral_trajectoryBeta_eq {D ω : ℝ} (h : IsNonResonantFreq D ω) (a t : ℝ) :
    ∫ y in (0 : ℝ)..D, trajectoryBeta D a ω y t = ODE.sinusoidalDither a ω t := by
  have hω : ω ≠ 0 := h.2.1.ne'
  have hsin : Real.sin (ω * D) ≠ 0 := h.sin_mul_ne_zero
  have hint : ∫ y in (0 : ℝ)..D, Real.cos (ω * y) = Real.sin (ω * D) / ω := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos hω, mul_zero, integral_cos,
      Real.sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  calc
    ∫ y in (0 : ℝ)..D, trajectoryBeta D a ω y t
        = ∫ y in (0 : ℝ)..D,
            ((a * ω / Real.sin (ω * D)) * Real.sin (ω * t)) * Real.cos (ω * y) := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          simp only [trajectoryBeta_apply]; ring
    _ = ((a * ω / Real.sin (ω * D)) * Real.sin (ω * t)) * ∫ y in (0 : ℝ)..D, Real.cos (ω * y) :=
          intervalIntegral.integral_const_mul _ _
    _ = ((a * ω / Real.sin (ω * D)) * Real.sin (ω * t)) * (Real.sin (ω * D) / ω) := by rw [hint]
    _ = ODE.sinusoidalDither a ω t := by
          rw [ODE.sinusoidalDither_apply]
          field_simp [hω, hsin]

/-- **Lemma 1, complete trajectory generation statement**: under
`IsNonResonantFreq D ω`, $\beta(x, t)$ and $S(t) = \beta(D, t)$ solve the distributed wave
motion-planning problem (`\eqref{eq:28}`–`\eqref{eq:25}`). -/
theorem trajectoryBeta_solves_motionPlanning {D ω : ℝ} (h : IsNonResonantFreq D ω) (a : ℝ) :
    IsDistributedWaveActuation D (trajectoryBeta D a ω)
      (perturbationSignal D a ω) (ODE.sinusoidalDither a ω) where
  input_eq_integral t _ := (integral_trajectoryBeta_eq h a t).symm
  integrable_space t _ := by
    rw [trajectoryBeta_def]
    exact Continuous.intervalIntegrable (by fun_prop) 0 D
  hasDeriv_xx x _ t _ := by
    rw [deriv_trajectoryBeta_xx]
    exact hasDerivAt_trajectoryBeta_xx D a ω x t
  hasDeriv_tt x _ t _ := by
    rw [deriv_trajectoryBeta_tt]
    exact hasDerivAt_trajectoryBeta_tt D a ω x t
  wave_eq x _ t _ := trajectoryBeta_wave_eq D a ω x t
  neumann_zero t _ := trajectoryBeta_neumann_zero D a ω t
  dirichlet_D _ _ := rfl

/-! ### Taylor-Series Derivation and Amplitude Bound for $\beta(x, t)$ and $S(t)$ -/

/-- Taylor-series coefficients $a_k(t)$ of $\beta(x, t) = \sum_{k=0}^\infty a_k(t) \frac{x^k}{k!}$
(`\eqref{eq:candidate_beta}`–`\eqref{eq:A_solution}`): $a_{2k}(t) = A (-\omega^2)^k \sin(\omega t)$
and $a_{2k+1}(t) = 0$. -/
def betaTaylorCoeff (A ω : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if Even k then A * (-ω ^ 2) ^ (k / 2) * Real.sin (ω * t) else 0

theorem betaTaylorCoeff_odd (A ω : ℝ) (k : ℕ) (t : ℝ) :
    betaTaylorCoeff A ω (2 * k + 1) t = 0 := by
  simp [betaTaylorCoeff]

theorem betaTaylorCoeff_even (A ω : ℝ) (k : ℕ) (t : ℝ) :
    betaTaylorCoeff A ω (2 * k) t = A * (-ω ^ 2) ^ k * Real.sin (ω * t) := by
  simp [betaTaylorCoeff]

/-- Second temporal derivative recurrence $a_{k+2}(t) = \ddot{a}_k(t)$ (`\eqref{eq:recurrency}`). -/
theorem hasDerivAt_betaTaylorCoeff_tt (A ω : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun s ↦ betaTaylorCoeff A ω k s) τ)
      (betaTaylorCoeff A ω (k + 2) t) t := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hfn1 : (fun s ↦ betaTaylorCoeff A ω (m + m) s) =
        fun s ↦ A * (-ω ^ 2) ^ m * Real.sin (ω * s) := funext fun s ↦ by
      rw [← two_mul]; exact betaTaylorCoeff_even A ω m s
    have hd1 : ∀ τ, deriv (fun s ↦ betaTaylorCoeff A ω (m + m) s) τ =
        A * (-ω ^ 2) ^ m * ω * Real.cos (ω * τ) := fun τ ↦ by
      rw [hfn1]
      have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * τ) * ω) τ :=
        (Real.hasDerivAt_sin (ω * τ)).comp τ (hasDerivAt_const_mul ω)
      exact (hsin.const_mul (A * (-ω ^ 2) ^ m)).congr_deriv (by ring) |>.deriv
    rw [show (fun τ ↦ deriv (fun s ↦ betaTaylorCoeff A ω (m + m) s) τ) =
        fun τ ↦ A * (-ω ^ 2) ^ m * ω * Real.cos (ω * τ) from funext hd1,
      show m + m + 2 = 2 * (m + 1) by omega, betaTaylorCoeff_even]
    have hcos : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t (hasDerivAt_const_mul ω)
    exact (hcos.const_mul (A * (-ω ^ 2) ^ m * ω)).congr_deriv (by rw [pow_succ]; ring)
  · have hfn1 : (fun s ↦ betaTaylorCoeff A ω (2 * m + 1) s) = fun _ ↦ 0 :=
      funext fun s ↦ betaTaylorCoeff_odd A ω m s
    have hd1 : (fun τ ↦ deriv (fun s ↦ betaTaylorCoeff A ω (2 * m + 1) s) τ) = fun _ ↦ 0 := by
      rw [hfn1]; ext τ; simp
    rw [hd1, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, betaTaylorCoeff_odd]
    exact hasDerivAt_const t 0

/-- Exact Taylor-series expansion $\sum_{k=0}^\infty a_k(t) \frac{x^k}{k!} = \beta(x, t)$
(`\eqref{eq:candidate_beta}`–`\eqref{eq:candidate_beta_2cu}`). -/
theorem hasSum_betaTaylorCoeff (D a ω x t : ℝ) :
    HasSum (fun k : ℕ ↦ betaTaylorCoeff (a * ω / Real.sin (ω * D)) ω k t * x ^ k / k.factorial)
      (trajectoryBeta D a ω x t) := by
  have hcos := (Real.hasSum_cos (ω * x)).mul_left
    ((a * ω / Real.sin (ω * D)) * Real.sin (ω * t))
  have heven : HasSum
      (fun k : ℕ ↦ betaTaylorCoeff (a * ω / Real.sin (ω * D)) ω (2 * k) t *
        x ^ (2 * k) / (2 * k).factorial)
      (trajectoryBeta D a ω x t) := by
    rw [show trajectoryBeta D a ω x t =
      (a * ω / Real.sin (ω * D)) * Real.sin (ω * t) * Real.cos (ω * x) by
        rw [trajectoryBeta_apply]; ring]
    refine hcos.congr_fun fun k ↦ ?_
    rw [betaTaylorCoeff_even, mul_pow, neg_pow]
    ring
  rw [← add_zero (trajectoryBeta D a ω x t)]
  refine HasSum.even_add_odd (f := fun k : ℕ ↦
    betaTaylorCoeff (a * ω / Real.sin (ω * D)) ω k t * x ^ k / k.factorial) heven ?_
  have hzero : (fun k : ℕ ↦ betaTaylorCoeff (a * ω / Real.sin (ω * D)) ω (2 * k + 1) t *
      x ^ (2 * k + 1) / (2 * k + 1).factorial) = fun _ ↦ 0 :=
    funext fun k ↦ by rw [betaTaylorCoeff_odd, zero_mul, zero_div]
  rw [hzero]
  exact hasSum_zero

/-- Uniform amplitude bound $|S(t)| \le |a| \omega |\cot(\omega D)|$ (`\eqref{eq:S_signal}`,
`\eqref{eq:output1}`). -/
theorem abs_perturbationSignal_le {D ω : ℝ} (hω : 0 < ω) (a t : ℝ) :
    |perturbationSignal D a ω t| ≤ |a| * ω * |Real.cot (ω * D)| := by
  rw [perturbationSignal_apply, Real.cot_eq_cos_div_sin, abs_mul, abs_mul, abs_div, abs_mul,
    abs_div, abs_of_pos hω]
  calc
    |a| * ω / |Real.sin (ω * D)| * |Real.cos (ω * D)| * |Real.sin (ω * t)|
        ≤ |a| * ω / |Real.sin (ω * D)| * |Real.cos (ω * D)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = |a| * ω * (|Real.cos (ω * D)| / |Real.sin (ω * D)|) := by ring

end

end Papers.arxiv_2601_02607
