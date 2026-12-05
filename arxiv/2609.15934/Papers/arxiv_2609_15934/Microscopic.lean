module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Gerster, Giuseppe Visconti,
   "Micro-to-macro derivation and stability analysis of an Aw-Rascle-Zhang-type model with
   driver-dependent acceleration", arXiv:2609.15934, https://arxiv.org/abs/2609.15934.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Microscopic Follow-the-Leader, Multiclass, and PIU Traffic Flow Models

This module formalizes Section 2 of Gerster and Visconti
(`arXiv:2609.15934`):

1. **Unified traffic pressure law** (`piuPressure`) covering both the logarithmic law
   $P(\rho) = \ln(\rho)$ ($\gamma = 0$) and the power law $P(\rho) = \rho^\gamma / \gamma$
   ($\gamma > 0$), together with its first and second derivatives, strict monotonicity on
   $(0, \infty)$, explicit inverse (`piuPressureInv`), and genuine nonlinearity
   $2 P'(\rho) + \rho P''(\rho) = (1 + \gamma) \rho^{\gamma - 1} > 0$.
2. **Microscopic headway density and specific volume** (`microDensity`, `microSpecificVolume`)
   and the exact time-derivative identity
   $\dot{\rho}_i = -\rho_i (v_{i+1} - v_i) / (x_{i+1} - x_i)$.
3. **Follow-the-Leader (FtL) Aw–Rascle–Zhang ODEs** (`IsFtlArzMicroSolution`), proving
   conservation $\dot{\omega}_i = 0$ of the Lagrangian invariant $\omega_i = v_i + P(\rho_i)$.
4. **Multiclass and Third-Order Models (TOM)** (`IsMulticlassMicroSolution`,
   `IsTomMicroSolution`) and the velocity acceleration law (`tomMicro_velocity_hasDerivAt`).
5. **Pressure-Independent, Univariate (PIU) microscopic systems** (`IsPiuMicroNonConsSolution`,
   `IsPiuMicroConsSolution`) and their exact equivalence (`isPiuMicroNonConsSolution_iff_cons`).

## Main declarations

* `Papers.arxiv_2609_15934.piuPressure`, `Papers.arxiv_2609_15934.piuPressureInv`:
  traffic pressure $P(\rho)$ for $\gamma \ge 0$ and its inverse $P^{-1}$.
* `Papers.arxiv_2609_15934.hasDerivAt_piuPressure`, `Papers.arxiv_2609_15934.deriv_piuPressure`,
  `Papers.arxiv_2609_15934.second_deriv_piuPressure`,
  `Papers.arxiv_2609_15934.piuPressure_genuine_nonlinearity`: calculus and genuine
  nonlinearity of $P(\rho)$.
* `Papers.arxiv_2609_15934.microDensity`, `Papers.arxiv_2609_15934.microSpecificVolume`,
  `Papers.arxiv_2609_15934.hasDerivAt_microDensity`: discrete density and specific volume.
* `Papers.arxiv_2609_15934.IsFtlArzMicroSolution`,
  `Papers.arxiv_2609_15934.ftlArz_riemannInvariant_hasDerivAt_zero`: FtL ARZ system and
  invariant conservation.
* `Papers.arxiv_2609_15934.IsMulticlassMicroSolution`,
  `Papers.arxiv_2609_15934.IsTomMicroSolution`,
  `Papers.arxiv_2609_15934.tomMicro_velocity_hasDerivAt`: multiclass and third-order models.
* `Papers.arxiv_2609_15934.IsPiuMicroNonConsSolution`,
  `Papers.arxiv_2609_15934.IsPiuMicroConsSolution`,
  `Papers.arxiv_2609_15934.isPiuMicroNonConsSolution_iff_cons`: non-conservative and
  conservative PIU microscopic ODE formulations and their equivalence.

## Source correspondence

* `main.tex`, Section 2,
  Subsections `\label{SecARZmicro}` (`\eqref{FtL}`), `\label{SecMicroMulticlass}`
  (`\eqref{GVSMicroscopic}`), and `\label{AnsatzPiu}` / `\label{PIUconservative}`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15934

open Set Filter Topology Real

/-! ### 1. Traffic pressure law $P(\rho)$ and inverse $P^{-1}$ -/

section Pressure

/-- Traffic pressure law $P(\rho)$ parameterized by $\gamma \ge 0$:
$P(\rho) = \ln(\rho)$ when $\gamma = 0$, and $P(\rho) = \rho^\gamma / \gamma$ when $\gamma > 0$. -/
def piuPressure (γ ρ : ℝ) : ℝ :=
  if γ = 0 then Real.log ρ else ρ ^ γ / γ

/-- Definitional unfolding of `piuPressure`. -/
theorem piuPressure_def (γ ρ : ℝ) :
    piuPressure γ ρ = if γ = 0 then Real.log ρ else ρ ^ γ / γ := rfl

/-- Evaluation of `piuPressure` at $\gamma = 0$. -/
@[simp, grind =]
theorem piuPressure_zero (ρ : ℝ) : piuPressure 0 ρ = Real.log ρ := by
  simp [piuPressure_def]

/-- Evaluation of `piuPressure` for $\gamma \ne 0$. -/
@[simp, grind =]
theorem piuPressure_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (ρ : ℝ) :
    piuPressure γ ρ = ρ ^ γ / γ := by
  simp [piuPressure_def, hγ]

/-- Evaluation of `piuPressure` for $\gamma > 0$. -/
theorem piuPressure_of_pos {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) :
    piuPressure γ ρ = ρ ^ γ / γ :=
  piuPressure_of_ne_zero hγ.ne' ρ

/-- Positivity of `piuPressure γ ρ` when $\gamma > 0$ and $\rho > 0$. -/
theorem piuPressure_pos_of_pos {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < piuPressure γ ρ := by
  rw [piuPressure_of_pos hγ]
  exact div_pos (rpow_pos_of_pos hρ γ) hγ

/-- First derivative of `piuPressure γ` at $\rho > 0$: $P'(\rho) = \rho^{\gamma - 1}$ for all
$\gamma \in \mathbb{R}$ (unifying $(\ln \rho)' = \rho^{-1}$ at $\gamma = 0$ and
$(\rho^\gamma / \gamma)' = \rho^{\gamma - 1}$ for $\gamma \ne 0$). -/
theorem hasDerivAt_piuPressure {γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (piuPressure γ) (ρ ^ (γ - 1)) ρ := by
  by_cases hγ : γ = 0
  · subst hγ
    have h1 : HasDerivAt Real.log ρ⁻¹ ρ := Real.hasDerivAt_log hρ.ne'
    have h2 : ρ⁻¹ = ρ ^ ((0 : ℝ) - 1) := by
      rw [zero_sub, rpow_neg_one]
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall piuPressure_zero)).congr_deriv h2
  · have h1 : HasDerivAt (fun r : ℝ ↦ r ^ γ / γ) ((γ * ρ ^ (γ - 1)) / γ) ρ :=
      (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).div_const γ
    have h2 : (γ * ρ ^ (γ - 1)) / γ = ρ ^ (γ - 1) := mul_div_cancel_left₀ _ hγ
    exact (h1.congr_of_eventuallyEq
      (Eventually.of_forall (piuPressure_of_ne_zero hγ))).congr_deriv h2

/-- Pointwise `deriv` formula `deriv (piuPressure γ) ρ = ρ ^ (γ - 1)` for $\rho > 0$. -/
@[simp, grind =]
theorem deriv_piuPressure {γ ρ : ℝ} (hρ : 0 < ρ) :
    deriv (piuPressure γ) ρ = ρ ^ (γ - 1) :=
  (hasDerivAt_piuPressure hρ).deriv

/-- Second derivative `HasDerivAt` of `deriv (piuPressure γ)` at $\rho > 0$:
$P''(\rho) = (\gamma - 1)\rho^{\gamma - 2}$. -/
theorem hasDerivAt_deriv_piuPressure {γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (deriv (piuPressure γ)) ((γ - 1) * ρ ^ (γ - 2)) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ (γ - 1)) ((γ - 1) * ρ ^ (γ - 1 - 1)) ρ :=
    Real.hasDerivAt_rpow_const (Or.inl hρ.ne')
  have hev : deriv (piuPressure γ) =ᶠ[𝓝 ρ] fun r : ℝ ↦ r ^ (γ - 1) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr
    exact deriv_piuPressure hr
  have h2 : γ - 1 - 1 = γ - 2 := by ring
  exact (h1.congr_of_eventuallyEq hev).congr_deriv (by rw [h2])

/-- Pointwise second derivative `deriv (deriv (piuPressure γ)) ρ = (γ - 1) * ρ ^ (γ - 2)` for
$\rho > 0$. -/
theorem second_deriv_piuPressure {γ ρ : ℝ} (hρ : 0 < ρ) :
    deriv (deriv (piuPressure γ)) ρ = (γ - 1) * ρ ^ (γ - 2) :=
  (hasDerivAt_deriv_piuPressure hρ).deriv

/-- Genuine nonlinearity of the traffic pressure law for all $\rho > 0$ and $\gamma \ge 0$:
$2 P'(\rho) + \rho P''(\rho) = (1 + \gamma) \rho^{\gamma - 1} > 0$. -/
theorem piuPressure_genuine_nonlinearity {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) :
    2 * deriv (piuPressure γ) ρ + deriv (deriv (piuPressure γ)) ρ * ρ =
      (1 + γ) * ρ ^ (γ - 1) ∧
      0 < 2 * deriv (piuPressure γ) ρ + deriv (deriv (piuPressure γ)) ρ * ρ := by
  rw [deriv_piuPressure hρ, second_deriv_piuPressure hρ]
  have hrpow : ρ ^ (γ - 2) * ρ = ρ ^ (γ - 1) := by
    conv_rhs => rw [show γ - 1 = (γ - 2) + 1 by ring, rpow_add hρ, rpow_one]
  have hid : 2 * ρ ^ (γ - 1) + (γ - 1) * ρ ^ (γ - 2) * ρ = (1 + γ) * ρ ^ (γ - 1) := by
    calc 2 * ρ ^ (γ - 1) + (γ - 1) * ρ ^ (γ - 2) * ρ
        = 2 * ρ ^ (γ - 1) + (γ - 1) * (ρ ^ (γ - 2) * ρ) := by ring
      _ = 2 * ρ ^ (γ - 1) + (γ - 1) * ρ ^ (γ - 1) := by rw [hrpow]
      _ = (1 + γ) * ρ ^ (γ - 1) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact mul_pos (by linarith) (rpow_pos_of_pos hρ _)

/-- Strict monotonicity of `piuPressure γ` on $(0, \infty)$ for all $\gamma \in \mathbb{R}$. -/
theorem strictMonoOn_piuPressure (γ : ℝ) :
    StrictMonoOn (piuPressure γ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro ρ hρ
    exact (hasDerivAt_piuPressure hρ).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioi] at hρ
    rw [deriv_piuPressure hρ]
    exact rpow_pos_of_pos hρ _

/-- Explicit inverse $P^{-1}$ of `piuPressure γ` on the admissible pressure range:
$P^{-1}(y) = \exp(y)$ for $\gamma = 0$ and $P^{-1}(y) = (\gamma y)^{1/\gamma}$ for $\gamma > 0$. -/
def piuPressureInv (γ y : ℝ) : ℝ :=
  if γ = 0 then Real.exp y else (γ * y) ^ (1 / γ)

/-- Definitional unfolding of `piuPressureInv`. -/
theorem piuPressureInv_def (γ y : ℝ) :
    piuPressureInv γ y = if γ = 0 then Real.exp y else (γ * y) ^ (1 / γ) := rfl

/-- Left inverse property $P^{-1}(P(\rho)) = \rho$ for $\rho > 0$. -/
@[simp, grind =]
theorem piuPressureInv_piuPressure {γ ρ : ℝ} (hρ : 0 < ρ) :
    piuPressureInv γ (piuPressure γ ρ) = ρ := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    simp [piuPressureInv_def, Real.exp_log hρ]
  · simp only [piuPressureInv_def, piuPressure_def, hγ0, ↓reduceIte]
    rw [mul_div_cancel₀ _ hγ0, ← Real.rpow_mul hρ.le, mul_one_div_cancel hγ0, Real.rpow_one]

/-- Right inverse property $P(P^{-1}(y)) = y$ for $\gamma \ge 0$ (and $y > 0$ when $\gamma > 0$). -/
theorem piuPressure_piuPressureInv {γ y : ℝ} (hγ : 0 ≤ γ) (hy : γ = 0 ∨ 0 < y) :
    piuPressure γ (piuPressureInv γ y) = y := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    simp [piuPressure_def, piuPressureInv_def, Real.log_exp]
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hypos : 0 < y := hy.resolve_left hγ0
    have hprod : 0 < γ * y := mul_pos hγpos hypos
    simp only [piuPressure_def, piuPressureInv_def, hγ0, ↓reduceIte]
    rw [← Real.rpow_mul hprod.le, one_div_mul_cancel hγ0, Real.rpow_one, mul_div_cancel_left₀ _ hγ0]

end Pressure

/-! ### 2. Microscopic headway density and specific volume -/

section Headway

/-- Local dimensionless vehicle density $\rho_i = \Delta X / (x_{i+1} - x_i)$ around vehicle $i$. -/
def microDensity (ΔX x_i x_next : ℝ) : ℝ :=
  ΔX / (x_next - x_i)

/-- Local normalized specific volume $\tau_i = 1 / \rho_i = (x_{i+1} - x_i) / \Delta X$. -/
def microSpecificVolume (ΔX x_i x_next : ℝ) : ℝ :=
  (x_next - x_i) / ΔX

/-- Definitional unfolding of `microDensity`. -/
theorem microDensity_def (ΔX x_i x_next : ℝ) :
    microDensity ΔX x_i x_next = ΔX / (x_next - x_i) := rfl

/-- Definitional unfolding of `microSpecificVolume`. -/
theorem microSpecificVolume_def (ΔX x_i x_next : ℝ) :
    microSpecificVolume ΔX x_i x_next = (x_next - x_i) / ΔX := rfl

/-- Reciprocal identity $\tau_i = 1 / \rho_i$. -/
theorem microSpecificVolume_eq_inv_microDensity (ΔX x_i x_next : ℝ) :
    microSpecificVolume ΔX x_i x_next = (microDensity ΔX x_i x_next)⁻¹ := by
  rw [microSpecificVolume_def, microDensity_def, inv_div]

/-- Positivity of `microDensity ΔX x_i x_next` when $\Delta X > 0$ and $x_i < x_{i+1}$. -/
theorem microDensity_pos {ΔX x_i x_next : ℝ} (hΔ : 0 < ΔX) (hx : x_i < x_next) :
    0 < microDensity ΔX x_i x_next :=
  div_pos hΔ (sub_pos.mpr hx)

/-- Exact time derivative of the local vehicle density along trajectories $(x_i(t), x_{i+1}(t))$:
$\dot{\rho}_i = -\rho_i (v_{i+1} - v_i) / (x_{i+1} - x_i)$. -/
theorem hasDerivAt_microDensity {ΔX : ℝ} {x_i x_next : ℝ → ℝ} {t v_i v_next : ℝ}
    (hxi : HasDerivAt x_i v_i t) (hxn : HasDerivAt x_next v_next t) (hne : x_i t ≠ x_next t) :
    HasDerivAt (fun s ↦ microDensity ΔX (x_i s) (x_next s))
      (-(microDensity ΔX (x_i t) (x_next t)) * ((v_next - v_i) / (x_next t - x_i t))) t := by
  have hdiff : x_next t - x_i t ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsub : HasDerivAt (fun s ↦ x_next s - x_i s) (v_next - v_i) t := hxn.sub hxi
  have hdiv : HasDerivAt (fun s ↦ ΔX / (x_next s - x_i s))
      ((0 * (x_next t - x_i t) - ΔX * (v_next - v_i)) / (x_next t - x_i t) ^ 2) t :=
    (hasDerivAt_const t ΔX).div hsub hdiff
  have hval : (0 * (x_next t - x_i t) - ΔX * (v_next - v_i)) / (x_next t - x_i t) ^ 2 =
      -(microDensity ΔX (x_i t) (x_next t)) * ((v_next - v_i) / (x_next t - x_i t)) := by
    rw [microDensity_def]
    field_simp [hdiff]
    ring
  exact (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv hval

end Headway

/-! ### 3. Follow-the-Leader ARZ, Multiclass, TOM, and PIU Microscopic Systems -/

section MicroSystems

/-- Classical Follow-the-Leader (FtL) microscopic Aw–Rascle–Zhang ODE system (`\eqref{FtL}`) for
vehicle $i$ following vehicle $i + 1$ on a time set $I \subseteq \mathbb{R}$:
$\dot{x}_i = v_i$, $\dot{x}_{i+1} = v_{i+1}$, and
$\dot{v}_i = c_\gamma (v_{i+1} - v_i) / (x_{i+1} - x_i)^{\gamma + 1}$. -/
def IsFtlArzMicroSolution (cγ γ : ℝ) (I : Set ℝ) (x_i v_i x_next v_next : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x_i (v_i t) t ∧
      HasDerivAt x_next (v_next t) t ∧
      HasDerivAt v_i (cγ * ((v_next t - v_i t) / (x_next t - x_i t) ^ (γ + 1))) t

/-- Conservation of the microscopic Aw–Rascle–Zhang Riemann invariant $\omega_i = v_i + P(\rho_i)$
along solutions of the Follow-the-Leader system (`\eqref{FtL}`) with $c_\gamma = (\Delta X)^\gamma$,
$\Delta X > 0$, and $x_i(t) < x_{i+1}(t)$. -/
theorem ftlArz_riemannInvariant_hasDerivAt_zero {ΔX γ : ℝ} {I : Set ℝ}
    {x_i v_i x_next v_next : ℝ → ℝ}
    (hΔ : 0 < ΔX) (hord : ∀ t ∈ I, x_i t < x_next t)
    (hsol : IsFtlArzMicroSolution (ΔX ^ γ) γ I x_i v_i x_next v_next) :
    ∀ t ∈ I,
      HasDerivAt (fun s ↦ v_i s + piuPressure γ (microDensity ΔX (x_i s) (x_next s))) 0 t := by
  intro t ht
  obtain ⟨hxi, hxn, hvi⟩ := hsol t ht
  have hxlt : x_i t < x_next t := hord t ht
  have hxpos : 0 < x_next t - x_i t := sub_pos.mpr hxlt
  have hρpos : 0 < microDensity ΔX (x_i t) (x_next t) := microDensity_pos hΔ hxlt
  have hρd := hasDerivAt_microDensity (ΔX := ΔX) hxi hxn hxlt.ne
  have hP := (hasDerivAt_piuPressure (γ := γ) hρpos).comp t hρd
  have hsum := hvi.add hP
  refine hsum.congr_deriv ?_
  rw [microDensity_def, div_rpow hΔ.le hxpos.le]
  have hpow1 : (x_next t - x_i t) ^ (γ + 1) = (x_next t - x_i t) ^ (γ - 1) *
      (x_next t - x_i t) ^ (2 : ℝ) := by
    rw [← rpow_add hxpos]
    congr 1
    ring
  have hpow2 : (x_next t - x_i t) ^ (2 : ℝ) = (x_next t - x_i t) ^ (2 : ℕ) := rpow_two _
  have hΔpow : ΔX ^ (γ - 1) * ΔX = ΔX ^ γ := by
    rw [← rpow_add_one hΔ.ne', sub_add_cancel]
  have hΔne : ΔX ^ γ ≠ 0 := (rpow_pos_of_pos hΔ γ).ne'
  have hxne1 : (x_next t - x_i t) ^ (γ - 1) ≠ 0 := (rpow_pos_of_pos hxpos _).ne'
  have hxne2 : x_next t - x_i t ≠ 0 := hxpos.ne'
  rw [hpow1, hpow2]
  field_simp [hΔne, hxne1, hxne2]
  rw [hΔpow]
  ring

/-- Multiclass microscopic traffic model with constant driver
characteristic $\dot{h}_i = 0$ and invariant $\omega_i = v_i + q(\rho_i, h_i)$. -/
def IsMulticlassMicroSolution (ΔX : ℝ) (q : ℝ → ℝ → ℝ) (I : Set ℝ)
    (x_i v_i h_i x_next : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x_i (v_i t) t ∧
      HasDerivAt (fun s ↦ v_i s + q (microDensity ΔX (x_i s) (x_next s)) (h_i s)) 0 t ∧
      HasDerivAt h_i 0 t

/-- Microscopic Third-Order Model (TOM, `\eqref{GVSMicroscopic}`) where $\dot{x}_i = v_i$,
$\dot{\omega}_i = 0$ for $\omega_i = v_i + q(h_i)$, and
$\dot{h}_i = \frac{d}{dt} \mathbf{h}(\rho_i)$. -/
def IsTomMicroSolution (ΔX : ℝ) (q hEq : ℝ → ℝ) (I : Set ℝ)
    (x_i v_i h_i x_next v_next : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x_i (v_i t) t ∧
      HasDerivAt x_next (v_next t) t ∧
      HasDerivAt (fun s ↦ v_i s + q (h_i s)) 0 t ∧
      HasDerivAt h_i (deriv (fun s ↦ hEq (microDensity ΔX (x_i s) (x_next s))) t) t

/-- Velocity acceleration law for the Third-Order Model (`\eqref{GVSMicroscopic}`):
$\dot{v}_i = q'(h_i) \mathbf{h}'(\rho_i) \rho_i (v_{i+1} - v_i) / (x_{i+1} - x_i)$. -/
theorem tomMicro_velocity_hasDerivAt {ΔX : ℝ} {q hEq : ℝ → ℝ} {I : Set ℝ}
    {x_i v_i h_i x_next v_next : ℝ → ℝ}
    (hq : Differentiable ℝ q) (hhEq : Differentiable ℝ hEq)
    (hord : ∀ t ∈ I, x_i t ≠ x_next t)
    (hsol : IsTomMicroSolution ΔX q hEq I x_i v_i h_i x_next v_next) :
    ∀ t ∈ I,
      HasDerivAt v_i
        (deriv q (h_i t) * deriv hEq (microDensity ΔX (x_i t) (x_next t)) *
          microDensity ΔX (x_i t) (x_next t) * ((v_next t - v_i t) / (x_next t - x_i t))) t := by
  intro t ht
  obtain ⟨hxi, hxn, hω, hh⟩ := hsol t ht
  have hρd := hasDerivAt_microDensity (ΔX := ΔX) hxi hxn (hord t ht)
  have hhcomp := (hhEq.differentiableAt.hasDerivAt).comp t hρd
  have hh' : HasDerivAt h_i (deriv hEq (microDensity ΔX (x_i t) (x_next t)) *
      (-microDensity ΔX (x_i t) (x_next t) * ((v_next t - v_i t) / (x_next t - x_i t)))) t := by
    convert hh using 1
    exact hhcomp.deriv.symm
  have hqcomp := (hq.differentiableAt.hasDerivAt).comp t hh'
  have hv : HasDerivAt (fun s ↦ (v_i s + q (h_i s)) - q (h_i s))
      (0 - deriv q (h_i t) * (deriv hEq (microDensity ΔX (x_i t) (x_next t)) *
        (-microDensity ΔX (x_i t) (x_next t) * ((v_next t - v_i t) / (x_next t - x_i t))))) t :=
    hω.sub hqcomp
  refine (hv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv ?_
  ring

/-- Non-conservative Pressure-Independent, Univariate (PIU) microscopic ODE system
(`\eqref{AnsatzPiu}`): $\dot{x}_i = v_i$, $\dot{x}_{i+1} = v_{i+1}$,
$\dot{v}_i = c_\gamma(\Delta X) a(h_i) (\rho_i / \Delta X)^\gamma
(v_{i+1} - v_i) / (x_{i+1} - x_i)$, and $\dot{h}_i = 0$. -/
def IsPiuMicroNonConsSolution (ΔX γ : ℝ) (a : ℝ → ℝ) (I : Set ℝ)
    (x_i v_i h_i x_next v_next : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x_i (v_i t) t ∧
      HasDerivAt x_next (v_next t) t ∧
      HasDerivAt v_i
        ((ΔX ^ γ) * a (h_i t) * (microDensity ΔX (x_i t) (x_next t) / ΔX) ^ γ *
          ((v_next t - v_i t) / (x_next t - x_i t))) t ∧
      HasDerivAt h_i 0 t

/-- Conservative PIU microscopic ODE system (`\eqref{PIUconservative}`):
$\dot{x}_i = v_i$, $\dot{x}_{i+1} = v_{i+1}$, $\dot{\omega}_i = 0$ for
$\omega_i = v_i + a(h_i) P(\rho_i)$, and $\dot{h}_i = 0$. -/
def IsPiuMicroConsSolution (ΔX γ : ℝ) (a : ℝ → ℝ) (I : Set ℝ)
    (x_i v_i h_i x_next v_next : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivAt x_i (v_i t) t ∧
      HasDerivAt x_next (v_next t) t ∧
      HasDerivAt (fun s ↦ v_i s + a (h_i s) * piuPressure γ (microDensity ΔX (x_i s) (x_next s)))
        0 t ∧
      HasDerivAt h_i 0 t

/-- Exact equivalence between the non-conservative PIU microscopic ODEs (`\eqref{AnsatzPiu}`) and
the conservative PIU microscopic ODEs (`\eqref{PIUconservative}`) along trajectories with
$\Delta X > 0$ and $x_i(t) < x_{i+1}(t)$. -/
theorem isPiuMicroNonConsSolution_iff_cons {ΔX γ : ℝ} {a : ℝ → ℝ} {I : Set ℝ}
    {x_i v_i h_i x_next v_next : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hΔ : 0 < ΔX) (hord : ∀ t ∈ I, x_i t < x_next t) :
    IsPiuMicroNonConsSolution ΔX γ a I x_i v_i h_i x_next v_next ↔
      IsPiuMicroConsSolution ΔX γ a I x_i v_i h_i x_next v_next := by
  have helper : ∀ t ∈ I,
      HasDerivAt x_i (v_i t) t → HasDerivAt x_next (v_next t) t → HasDerivAt h_i 0 t →
      HasDerivAt (fun s ↦ a (h_i s) * piuPressure γ (microDensity ΔX (x_i s) (x_next s)))
        (-((ΔX ^ γ) * a (h_i t) * (microDensity ΔX (x_i t) (x_next t) / ΔX) ^ γ *
          ((v_next t - v_i t) / (x_next t - x_i t)))) t := by
    intro t ht hxi hxn hh
    have hxlt : x_i t < x_next t := hord t ht
    have hxpos : 0 < x_next t - x_i t := sub_pos.mpr hxlt
    have hρpos : 0 < microDensity ΔX (x_i t) (x_next t) := microDensity_pos hΔ hxlt
    have hρd := hasDerivAt_microDensity (ΔX := ΔX) hxi hxn hxlt.ne
    have hP := (hasDerivAt_piuPressure (γ := γ) hρpos).comp t hρd
    have ha_comp := (ha.differentiableAt.hasDerivAt).comp t hh
    have hmul := ha_comp.mul hP
    refine hmul.congr_deriv ?_
    have hdivΔ : microDensity ΔX (x_i t) (x_next t) / ΔX = (x_next t - x_i t)⁻¹ := by
      rw [microDensity_def]
      field_simp [hΔ.ne', hxpos.ne']
    have hpow : (x_next t - x_i t) ^ (γ - 1) = (x_next t - x_i t) ^ γ *
        (x_next t - x_i t)⁻¹ := by
      rw [rpow_sub_one hxpos.ne', div_eq_mul_inv]
    have hΔpow : ΔX ^ (γ - 1) * ΔX = ΔX ^ γ := by
      rw [← rpow_add_one hΔ.ne', sub_add_cancel]
    rw [hdivΔ, microDensity_def, inv_rpow hxpos.le, div_rpow hΔ.le hxpos.le, hpow]
    have hxne : x_next t - x_i t ≠ 0 := hxpos.ne'
    simp only [Function.comp_apply]
    field_simp [hxne]
    calc deriv a (h_i t) * 0 * piuPressure γ (ΔX / (x_next t - x_i t)) *
          (x_next t - x_i t) * (x_next t - x_i t) ^ γ +
          -(a (h_i t) * ΔX ^ (γ - 1) * ΔX * (v_next t - v_i t))
        = -(a (h_i t) * (ΔX ^ (γ - 1) * ΔX) * (v_next t - v_i t)) := by ring
      _ = -(a (h_i t) * (v_next t - v_i t) * ΔX ^ γ) := by rw [hΔpow]; ring
  constructor
  · intro hsol t ht
    obtain ⟨hxi, hxn, hvi, hh⟩ := hsol t ht
    refine ⟨hxi, hxn, ?_, hh⟩
    exact (hvi.add (helper t ht hxi hxn hh)).congr_deriv (add_neg_cancel _)
  · intro hsol t ht
    obtain ⟨hxi, hxn, hω, hh⟩ := hsol t ht
    refine ⟨hxi, hxn, ?_, hh⟩
    have hdiff := hω.sub (helper t ht hxi hxn hh)
    refine (hdiff.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.sub_apply]; ring)).congr_deriv ?_
    ring

end MicroSystems

end Papers.arxiv_2609_15934

end

end
