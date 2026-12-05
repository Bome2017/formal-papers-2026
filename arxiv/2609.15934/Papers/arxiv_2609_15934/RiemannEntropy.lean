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

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_15934.Macroscopic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Riemann Problem, LWR Equilibrium Closure, and Semi-Convex Entropy Pairs

This module formalizes Sections 3.3–3.4 (`\label{TheoremRP}`, and
`\label{LemmaEntropy}`) of Gerster and Visconti (`arXiv:2609.15934`):

1. **Riemann problem & Temple-class wave structure** (`Theorem 3.2` / `\label{TheoremRP}`):
   - Intermediate state $(\bar{\rho}, \bar{v}, \bar{h})$ (`piuRiemannIntermediateDensity`,
     `piuRiemannIntermediatePrim`, `piuRiemannIntermediateCons`) with $\bar{v} = v_r$,
     $\bar{h} = h_\ell$, and $\bar{\omega} = \omega_\ell$.
   - Self-similar 1-rarefaction fan (`piuRarefactionDensity`, `piuRarefactionPrim`,
     `piuRarefactionCons`) satisfying $\lambda_1(\mathbf{u}_{\mathrm{rf}}(t, x)) = x / t$ and the
     classical conservation laws $(\mathcal{P}2)$ inside the fan.
   - Rankine–Hugoniot jump relation $s(\mathbf{U}_\ell - \bar{\mathbf{U}}) =
     f(\mathbf{U}_\ell) - f(\bar{\mathbf{U}})$ (`piuShockAlpha`, `piuShockSpeed`), Temple-class
     coincidence of the 1-Hugoniot locus and 1-integral curve $\{\omega = \omega_\ell,
     h = h_\ell\}$, contact Rankine–Hugoniot relation $v_r(\bar{\mathbf{U}} - \mathbf{U}_r) =
     f(\bar{\mathbf{U}}) - f(\mathbf{U}_r)$, and sharp Lax admissibility characterization:
     the 1-wave is a rarefaction ($\lambda_1(\mathbf{u}_\ell) < \lambda_1(\bar{\mathbf{u}})$) iff
     $v_r > v_\ell$, and a strict Lax shock ($\lambda_1(\bar{\mathbf{u}}) < s <
     \lambda_1(\mathbf{u}_\ell)$) iff $v_r < v_\ell$, whereas $v_r > v_{\mathrm{crit}}$ vs
     $v_r < v_{\mathrm{crit}}$ characterizes $\bar{\rho} < \rho_r$ vs $\bar{\rho} > \rho_r$
     across the 2,3-contact.
2. **Comparison with ARZ and LWR equilibrium closure** (`Remark 3.3` / `\label{RemarkARZandLWR}`):
   - Equilibrium driver closure $\mathbf{H}(\rho) = a^{-1}((\omega_0 - V(\rho)) / P(\rho))$,
     effective equilibrium pressure $Q(\rho) = a(\mathbf{H}(\rho)) P(\rho) = \omega_0 - V(\rho)$,
     and characteristic speed coincidence $\lambda_1^{\mathrm{eq}}(\rho, V(\rho)) =
     \lambda^{\mathrm{LWR}}(\rho) = V(\rho) + \rho V'(\rho)$, linked to
     `TauCeti.PDE.IsClassicalConservationSolution`.
3. **Semi-convex entropy–entropy flux pairs** (`Theorem 3.4` / `\label{LemmaEntropy}`):
   - Perspective entropies $\eta(\rho, z, w) = \rho F(z / \rho, w / \rho)$ (`piuEntropy`) and
     entropy fluxes $\psi(\rho, z, w) = v(\rho, z, w) \eta(\rho, z, w)$ (`piuEntropyFlux`),
     exact entropy conservation $\partial_t \eta + \partial_x \psi = 0$ along smooth solutions of
     $(\mathcal{P}2)$, exact directional Hessian quadratic-form identity
     $\left.\frac{d^2}{ds^2}\right|_{s=0} \eta(\mathbf{U} + s \boldsymbol{\xi}) =
     \frac{1}{\rho} (\xi_z - \omega \xi_\rho, \xi_w - h \xi_\rho) \nabla^2 F(\omega, h)
     (\xi_z - \omega \xi_\rho, \xi_w - h \xi_\rho)^T \ge 0$, and the three canonical
     specializations $F(\omega, h) = \widetilde{F}(\omega)$, $\widetilde{F}(h)$, and
     $\frac{1}{2}\omega^2 + E(h)$.

## Main declarations

* `Papers.arxiv_2609_15934.piuCriticalVelocity`,
  `Papers.arxiv_2609_15934.piuRiemannIntermediateDensity`,
  `Papers.arxiv_2609_15934.piuRarefactionDensity`,
  `Papers.arxiv_2609_15934.piuShockAlpha`, `Papers.arxiv_2609_15934.piuShockSpeed`,
  `Papers.arxiv_2609_15934.piuRiemannSolCons`: Riemann problem definitions.
* `Papers.arxiv_2609_15934.piuRiemann_intermediate_invariant`,
  `Papers.arxiv_2609_15934.piuRiemann_rarefaction_characteristic`,
  `Papers.arxiv_2609_15934.piuRiemann_rarefaction_isConsSolution`,
  `Papers.arxiv_2609_15934.piuRiemann_rankineHugoniot_temple`,
  `Papers.arxiv_2609_15934.piuRiemann_wave_classification`: Theorem 3.2.
* `Papers.arxiv_2609_15934.piuEquilibriumH`, `Papers.arxiv_2609_15934.piuEquilibriumQ`,
  `Papers.arxiv_2609_15934.remarkARZandLWR_lwr_correspondence`: LWR closure correspondence.
* `Papers.arxiv_2609_15934.piuEntropy`, `Papers.arxiv_2609_15934.piuEntropyFlux`,
  `Papers.arxiv_2609_15934.lemmaEntropy_conservation`,
  `Papers.arxiv_2609_15934.lemmaEntropy_hessian_quadraticForm`,
  `Papers.arxiv_2609_15934.lemmaEntropy_specializations`: Theorem 3.4.

## Source correspondence

* `main.tex`, Sections 3.3–3.4: Theorem `\label{TheoremRP}`,
  Remark `\label{RemarkARZandLWR}`, and Theorem `\label{LemmaEntropy}`.

## Formalization Notes

* In Theorem 3.2 (`\label{TheoremRP}`, `main.tex` lines 600–628, 689–691, 808–817), the 1-wave
  classification between 1-rarefaction and 1-shock is written with $v_r > v_{\mathrm{crit}}$ vs
  $v_r < v_{\mathrm{crit}}$, where
  $v_{\mathrm{crit}} = v_\ell + a(h_\ell)(P(\rho_\ell) - P(\rho_r))$. Because the 1-wave connects
  $\mathbf{u}_\ell$ to the intermediate state $\bar{\mathbf{u}}$ (with $\bar{\omega} = \omega_\ell$,
  $\bar{h} = h_\ell$, $\bar{v} = v_r$), the 1-wave is a 1-rarefaction iff $v_r > v_\ell$
  ($\bar{\rho} < \rho_\ell$) and a 1-shock iff $v_r < v_\ell$ ($\bar{\rho} > \rho_\ell$), whereas
  $v_r > v_{\mathrm{crit}}$ iff $\bar{\rho} < \rho_r$ across the 2,3-contact wave.
  See `Papers/arxiv_2609_15934/ErrataCounterexample.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15934

open Set Filter Topology Real

/-! ### 1. Riemann problem and Temple-class wave structure -/

section RiemannProblem

/-- Critical right-state velocity
$v_{\mathrm{crit}} := v_\ell + a(h_\ell)(P(\rho_\ell) - P(\rho_r))$
defined in Theorem 3.2. -/
def piuCriticalVelocity (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l ρ_r : ℝ) : ℝ :=
  v_l + a h_l * (piuPressure γ ρ_l - piuPressure γ ρ_r)

/-- Definitional unfolding of `piuCriticalVelocity`. -/
theorem piuCriticalVelocity_def (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l ρ_r : ℝ) :
    piuCriticalVelocity γ a ρ_l v_l h_l ρ_r =
      v_l + a h_l * (piuPressure γ ρ_l - piuPressure γ ρ_r) := rfl

/-- Evaluation of `piuCriticalVelocity`. -/
@[simp, grind =]
theorem piuCriticalVelocity_apply (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l ρ_r : ℝ) :
    piuCriticalVelocity γ a ρ_l v_l h_l ρ_r =
      v_l + a h_l * (piuPressure γ ρ_l - piuPressure γ ρ_r) := rfl

/-- Intermediate density $\bar{\rho}$ connecting $\mathbf{u}_\ell$ to $\bar{\mathbf{u}}$ across the
1-wave: $\rho_\ell \exp((v_\ell - v_r) / a(h_\ell))$ for $\gamma = 0$ and
$(\rho_\ell^\gamma + \gamma(v_\ell - v_r) / a(h_\ell))^{1/\gamma}$ for $\gamma > 0$. -/
def piuRiemannIntermediateDensity (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) : ℝ :=
  if γ = 0 then
    ρ_l * Real.exp ((v_l - v_r) / a h_l)
  else
    (ρ_l ^ γ + γ * (v_l - v_r) / a h_l) ^ (1 / γ)

/-- Definitional unfolding of `piuRiemannIntermediateDensity`. -/
theorem piuRiemannIntermediateDensity_def (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) :
    piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r =
      if γ = 0 then ρ_l * Real.exp ((v_l - v_r) / a h_l)
      else (ρ_l ^ γ + γ * (v_l - v_r) / a h_l) ^ (1 / γ) := rfl

/-- Evaluation of `piuRiemannIntermediateDensity` at $\gamma = 0$. -/
@[simp, grind =]
theorem piuRiemannIntermediateDensity_zero (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) :
    piuRiemannIntermediateDensity 0 a ρ_l v_l h_l v_r =
      ρ_l * Real.exp ((v_l - v_r) / a h_l) := by
  simp [piuRiemannIntermediateDensity_def]

/-- Evaluation of `piuRiemannIntermediateDensity` for $\gamma \ne 0$. -/
@[simp, grind =]
theorem piuRiemannIntermediateDensity_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0)
    (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) :
    piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r =
      (ρ_l ^ γ + γ * (v_l - v_r) / a h_l) ^ (1 / γ) := by
  simp [piuRiemannIntermediateDensity_def, hγ]

/-- Primitive intermediate state $\bar{\mathbf{u}} = (\bar{\rho}, v_r, h_\ell)$. -/
def piuRiemannIntermediatePrim (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) : Fin 3 → ℝ :=
  ![piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r, v_r, h_l]

/-- Conservative intermediate state $\bar{\mathbf{U}} = (\bar{\rho}, \bar{\rho} \omega_\ell,
\bar{\rho} h_\ell)$. -/
def piuRiemannIntermediateCons (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) : Fin 3 → ℝ :=
  let ρ_bar := piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r
  let ω_l := piuOmega γ a ρ_l v_l h_l
  ![ρ_bar, ρ_bar * ω_l, ρ_bar * h_l]

/-- Positivity and pressure identity for the intermediate density $\bar{\rho}$: for $0 \le
\gamma$, $\rho_\ell > 0$, $a(h_\ell) > 0$, and non-vacuum
$\gamma = 0 \lor v_r < \omega_\ell$, we have $\bar{\rho} > 0$,
$P(\bar{\rho}) = P(\rho_\ell) + (v_\ell - v_r) / a(h_\ell) = (\omega_\ell - v_r) / a(h_\ell)$,
and $\omega(\bar{\rho}, v_r, h_\ell) = \omega_\ell$. -/
theorem piuRiemann_intermediate_invariant {γ : ℝ} {a : ℝ → ℝ} {ρ_l v_l h_l v_r : ℝ}
    (hγ : 0 ≤ γ) (hρ : 0 < ρ_l) (ha : 0 < a h_l)
    (hvac : γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) :
    0 < piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r ∧
      piuPressure γ (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) =
        piuPressure γ ρ_l + (v_l - v_r) / a h_l ∧
      piuOmega γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l =
        piuOmega γ a ρ_l v_l h_l := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hρbar_pos : 0 < piuRiemannIntermediateDensity 0 a ρ_l v_l h_l v_r := by
      rw [piuRiemannIntermediateDensity_zero]
      exact mul_pos hρ (Real.exp_pos _)
    have hP : piuPressure 0 (piuRiemannIntermediateDensity 0 a ρ_l v_l h_l v_r) =
        piuPressure 0 ρ_l + (v_l - v_r) / a h_l := by
      rw [piuPressure_zero, piuPressure_zero, piuRiemannIntermediateDensity_zero,
        Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp]
    refine ⟨hρbar_pos, hP, ?_⟩
    rw [piuOmega_apply, hP, piuOmega_apply]
    field_simp [ha.ne']
    ring
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hlt : v_r < piuOmega γ a ρ_l v_l h_l := hvac.resolve_left hγ0
    rw [piuOmega_apply, piuPressure_of_pos hγpos] at hlt
    have hbase_pos : 0 < ρ_l ^ γ + γ * (v_l - v_r) / a h_l := by
      have h1 : 0 < v_l + a h_l * (ρ_l ^ γ / γ) - v_r := sub_pos.mpr hlt
      have h2 : γ * (v_l + a h_l * (ρ_l ^ γ / γ) - v_r) / a h_l =
          ρ_l ^ γ + γ * (v_l - v_r) / a h_l := by
        field_simp [hγ0, ha.ne']
        ring
      rw [← h2]
      exact div_pos (mul_pos hγpos h1) ha
    have hρbar_pos : 0 < piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r := by
      rw [piuRiemannIntermediateDensity_of_ne_zero hγ0]
      exact Real.rpow_pos_of_pos hbase_pos _
    have hP : piuPressure γ (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) =
        piuPressure γ ρ_l + (v_l - v_r) / a h_l := by
      rw [piuPressure_of_ne_zero hγ0, piuPressure_of_ne_zero hγ0,
        piuRiemannIntermediateDensity_of_ne_zero hγ0,
        ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hγ0, Real.rpow_one]
      field_simp [hγ0, ha.ne']
    refine ⟨hρbar_pos, hP, ?_⟩
    rw [piuOmega_apply, hP, piuOmega_apply]
    field_simp [ha.ne']
    ring

/-- Self-similar density $\rho_{\mathrm{rf}}(t, x)$ inside the 1-rarefaction fan:
$\exp((\omega_\ell - x/t)/a(h_\ell) - 1)$ for $\gamma = 0$ and
$[\gamma (\omega_\ell - x/t) / ((1 + \gamma) a(h_\ell))]^{1/\gamma}$ for $\gamma > 0$. -/
def piuRarefactionDensity (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l t x : ℝ) : ℝ :=
  let ω_l := piuOmega γ a ρ_l v_l h_l
  if γ = 0 then
    Real.exp ((ω_l - x / t) / a h_l - 1)
  else
    (γ * (ω_l - x / t) / ((1 + γ) * a h_l)) ^ (1 / γ)

/-- Primitive self-similar state $\mathbf{u}_{\mathrm{rf}}(t, x) = (\rho_{\mathrm{rf}},
\omega_\ell - a(h_\ell) P(\rho_{\mathrm{rf}}), h_\ell)$ in the 1-rarefaction fan. -/
def piuRarefactionPrim (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l t x : ℝ) : Fin 3 → ℝ :=
  let ρ_rf := piuRarefactionDensity γ a ρ_l v_l h_l t x
  ![ρ_rf, piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ_rf, h_l]

/-- Conservative self-similar state $\mathbf{U}_{\mathrm{rf}}(t, x) = (\rho_{\mathrm{rf}},
\rho_{\mathrm{rf}} \omega_\ell, \rho_{\mathrm{rf}} h_\ell)$ in the 1-rarefaction fan. -/
def piuRarefactionCons (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l t x : ℝ) : Fin 3 → ℝ :=
  let ρ_rf := piuRarefactionDensity γ a ρ_l v_l h_l t x
  let ω_l := piuOmega γ a ρ_l v_l h_l
  ![ρ_rf, ρ_rf * ω_l, ρ_rf * h_l]

/-- Rankine–Hugoniot density ratio $\alpha = \bar{\rho} / \rho_\ell$ across a 1-shock. -/
def piuShockAlpha (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) : ℝ :=
  piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r / ρ_l

/-- Definitional unfolding of `piuShockAlpha`. -/
theorem piuShockAlpha_def (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) :
    piuShockAlpha γ a ρ_l v_l h_l v_r =
      piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r / ρ_l := rfl

/-- Rankine–Hugoniot shock propagation speed $s = (v_\ell - \alpha v_r) / (1 - \alpha)$. -/
def piuShockSpeed (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) : ℝ :=
  let α := piuShockAlpha γ a ρ_l v_l h_l v_r
  (v_l - α * v_r) / (1 - α)

/-- Definitional unfolding of `piuShockSpeed`. -/
theorem piuShockSpeed_def (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l v_r : ℝ) :
    piuShockSpeed γ a ρ_l v_l h_l v_r =
      let α := piuShockAlpha γ a ρ_l v_l h_l v_r
      (v_l - α * v_r) / (1 - α) := rfl

/-- Complete conservative Riemann problem solution $\mathbf{U}(t, x)$ for $t > 0$:
rarefaction-contact wave when $v_r > v_\ell$, and shock-contact wave when
$v_r \le v_\ell$. -/
def piuRiemannSolCons (γ : ℝ) (a : ℝ → ℝ) (ρ_l v_l h_l ρ_r v_r h_r t x : ℝ) : Fin 3 → ℝ :=
  let U_l : Fin 3 → ℝ := ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l]
  let U_r : Fin 3 → ℝ := ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r]
  let U_bar := piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r
  if v_l < v_r then
    let ρ_bar := piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r
    if x < t * piuLambda1 γ a ρ_l v_l h_l then U_l
    else if x < t * piuLambda1 γ a ρ_bar v_r h_l then piuRarefactionCons γ a ρ_l v_l h_l t x
    else if x < t * v_r then U_bar
    else U_r
  else
    let s := piuShockSpeed γ a ρ_l v_l h_l v_r
    if x < t * s then U_l
    else if x < t * v_r then U_bar
    else U_r

/-- Inside the 1-rarefaction fan ($0 \le \gamma$, $a(h_\ell) > 0$, $t > 0$,
and $x / t < \omega_\ell$ when $\gamma > 0$), $\rho_{\mathrm{rf}}(t, x) > 0$ and the characteristic
speed matches the ray slope: $\lambda_1(\mathbf{u}_{\mathrm{rf}}(t, x)) = x / t$. -/
theorem piuRiemann_rarefaction_characteristic {γ : ℝ} {a : ℝ → ℝ} {ρ_l v_l h_l t x : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 < a h_l) (hfan : γ = 0 ∨ x / t < piuOmega γ a ρ_l v_l h_l) :
    0 < piuRarefactionDensity γ a ρ_l v_l h_l t x ∧
      piuLambda1 γ a
        (piuRarefactionPrim γ a ρ_l v_l h_l t x 0)
        (piuRarefactionPrim γ a ρ_l v_l h_l t x 1)
        (piuRarefactionPrim γ a ρ_l v_l h_l t x 2) = x / t := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hρpos : 0 < piuRarefactionDensity 0 a ρ_l v_l h_l t x := by
      simp only [piuRarefactionDensity, ↓reduceIte]
      exact Real.exp_pos _
    refine ⟨hρpos, ?_⟩
    simp only [piuRarefactionPrim, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, piuLambda1_apply, piuPressure_zero, deriv_piuPressure hρpos]
    have hρrf : piuRarefactionDensity 0 a ρ_l v_l h_l t x =
        Real.exp ((piuOmega 0 a ρ_l v_l h_l - x / t) / a h_l - 1) := by
      simp [piuRarefactionDensity]
    rw [hρrf, Real.log_exp, zero_sub, Real.rpow_neg_one]
    field_simp [ha.ne', (Real.exp_pos _).ne']
    ring
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hlt : x / t < piuOmega γ a ρ_l v_l h_l := hfan.resolve_left hγ0
    have hnum : 0 < γ * (piuOmega γ a ρ_l v_l h_l - x / t) := mul_pos hγpos (sub_pos.mpr hlt)
    have hden : 0 < (1 + γ) * a h_l := mul_pos (by linarith) ha
    have hbase : 0 < γ * (piuOmega γ a ρ_l v_l h_l - x / t) / ((1 + γ) * a h_l) :=
      div_pos hnum hden
    have hρpos : 0 < piuRarefactionDensity γ a ρ_l v_l h_l t x := by
      simp only [piuRarefactionDensity, hγ0, ↓reduceIte]
      exact Real.rpow_pos_of_pos hbase _
    refine ⟨hρpos, ?_⟩
    simp only [piuRarefactionPrim, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, piuLambda1_apply,
      piuPressure_of_ne_zero hγ0, deriv_piuPressure hρpos]
    have hrpow1 : (piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ (γ - 1) *
        piuRarefactionDensity γ a ρ_l v_l h_l t x =
        (piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ γ := by
      rw [← Real.rpow_add_one hρpos.ne', sub_add_cancel]
    have hρrf : piuRarefactionDensity γ a ρ_l v_l h_l t x =
        (γ * (piuOmega γ a ρ_l v_l h_l - x / t) / ((1 + γ) * a h_l)) ^ (1 / γ) := by
      simp [piuRarefactionDensity, hγ0]
    have hrpowγ : (piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ γ =
        γ * (piuOmega γ a ρ_l v_l h_l - x / t) / ((1 + γ) * a h_l) := by
      rw [hρrf, ← Real.rpow_mul hbase.le, one_div_mul_cancel hγ0, Real.rpow_one]
    calc piuOmega γ a ρ_l v_l h_l -
          a h_l * ((piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ γ / γ) -
          a h_l * (piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ (γ - 1) *
            piuRarefactionDensity γ a ρ_l v_l h_l t x
        = piuOmega γ a ρ_l v_l h_l -
          a h_l * ((piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ γ / γ) -
          a h_l * ((piuRarefactionDensity γ a ρ_l v_l h_l t x) ^ (γ - 1) *
            piuRarefactionDensity γ a ρ_l v_l h_l t x) := by ring
      _ = piuOmega γ a ρ_l v_l h_l -
          a h_l * (γ * (piuOmega γ a ρ_l v_l h_l - x / t) / ((1 + γ) * a h_l) / γ) -
          a h_l * (γ * (piuOmega γ a ρ_l v_l h_l - x / t) / ((1 + γ) * a h_l)) := by
        rw [hrpow1, hrpowγ]
      _ = x / t := by
        have h1γ : 1 + γ ≠ 0 := by linarith
        field_simp [hγ0, ha.ne', h1γ]
        ring

/-- **Temple-class Rankine–Hugoniot and Hugoniot-locus coincidence**:
for $0 \le \gamma$, $\rho_\ell, \rho_r > 0$, $a(h_\ell) > 0$, $v_r \ne v_\ell$, and non-vacuum
$\gamma = 0 \lor v_r < \omega_\ell$:
1. $\alpha = \bar{\rho} / \rho_\ell > 0$ and $\alpha \ne 1$, with $\alpha = (v_\ell - s)/(v_r - s)$;
2. $\bar{\mathbf{U}} = \alpha \mathbf{U}_\ell$, so the 1-Hugoniot locus coincides identically with
   the 1-integral curve $\{\omega = \omega_\ell, h = h_\ell\}$;
3. The vector Rankine–Hugoniot jump condition $s(\mathbf{U}_\ell - \bar{\mathbf{U}}) =
   f(\mathbf{U}_\ell) - f(\bar{\mathbf{U}})$ holds across the 1-wave, and
   $v_r(\bar{\mathbf{U}} - \mathbf{U}_r) = f(\bar{\mathbf{U}}) - f(\mathbf{U}_r)$ holds across the
   2,3-contact wave. -/
theorem piuRiemann_rankineHugoniot_temple {γ : ℝ} {a : ℝ → ℝ} {ρ_l v_l h_l ρ_r v_r h_r : ℝ}
    (hγ : 0 ≤ γ) (hρl : 0 < ρ_l) (hρr : 0 < ρ_r) (ha : 0 < a h_l) (hvne : v_r ≠ v_l)
    (hvac : γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) :
    let α := piuShockAlpha γ a ρ_l v_l h_l v_r
    let s := piuShockSpeed γ a ρ_l v_l h_l v_r
    let U_l : Fin 3 → ℝ := ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l]
    let U_r : Fin 3 → ℝ := ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r]
    let U_bar := piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r
    0 < α ∧ α ≠ 1 ∧ s ≠ v_r ∧ α = (v_l - s) / (v_r - s) ∧
      (∀ i : Fin 3, U_bar i = α * U_l i) ∧
      (∀ i : Fin 3, s * (U_l i - U_bar i) = piuConsFlux γ a U_l i - piuConsFlux γ a U_bar i) ∧
      (∀ i : Fin 3, v_r * (U_bar i - U_r i) = piuConsFlux γ a U_bar i - piuConsFlux γ a U_r i) := by
  dsimp only
  obtain ⟨hρbar_pos, _, hωbar⟩ := piuRiemann_intermediate_invariant hγ hρl ha hvac
  set ρ_bar := piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r
  set α := ρ_bar / ρ_l
  set s := (v_l - α * v_r) / (1 - α)
  have hα_pos : 0 < α := div_pos hρbar_pos hρl
  have hα_ne_one : α ≠ 1 := by
    intro hα1
    have hρeq : ρ_bar = ρ_l := (div_eq_one_iff_eq hρl.ne').mp hα1
    have hωeq : piuOmega γ a ρ_bar v_r h_l = piuOmega γ a ρ_l v_l h_l := hωbar
    rw [hρeq, piuOmega_apply, piuOmega_apply] at hωeq
    exact hvne (by linarith)
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα_ne_one)
  have hs_ne_vr : s ≠ v_r := by
    intro hsv
    have h1 : v_l - α * v_r = v_r * (1 - α) := (div_eq_iff h1α).mp hsv
    exact hvne (by linarith)
  have hvr_s : v_r - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_ne_vr)
  have hα_formula : α = (v_l - s) / (v_r - s) := by
    rw [eq_div_iff hvr_s]
    dsimp only [s]
    field_simp [h1α]
    ring
  have hU_bar_col : ∀ i : Fin 3,
      piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r i =
        α * (![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] : Fin 3 → ℝ) i := by
    intro i
    have hρbar_eq : ρ_bar = α * ρ_l := (div_mul_cancel₀ _ hρl.ne').symm
    fin_cases i <;>
      simp [piuRiemannIntermediateCons, ρ_bar, hρbar_eq] <;> ring
  have hv_Ul : piuVelocity γ a ρ_l (ρ_l * piuOmega γ a ρ_l v_l h_l) (ρ_l * h_l) = v_l :=
    piuVelocity_cons_of_prim hρl.ne'
  have hv_Ur : piuVelocity γ a ρ_r (ρ_r * piuOmega γ a ρ_r v_r h_r) (ρ_r * h_r) = v_r :=
    piuVelocity_cons_of_prim hρr.ne'
  have hv_Ubar : piuVelocity γ a ρ_bar (ρ_bar * piuOmega γ a ρ_l v_l h_l) (ρ_bar * h_l) = v_r := by
    have h1 := piuVelocity_cons_of_prim (γ := γ) (a := a) (v := v_r) (h := h_l) hρbar_pos.ne'
    rwa [hωbar] at h1
  have hRH1 : ∀ i : Fin 3,
      s * ((![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] : Fin 3 → ℝ) i -
        piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r i) =
      piuConsFlux γ a ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] i -
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) i := by
    intro i
    have hρbar_eq : piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r = α * ρ_l :=
      (div_mul_cancel₀ _ hρl.ne').symm
    have h0 : s * ((![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] : Fin 3 → ℝ) 0 -
        piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r 0) =
        piuConsFlux γ a ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] 0 -
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) 0 := by
      simp only [piuRiemannIntermediateCons, piuConsFlux_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      rw [hv_Ul, hv_Ubar, hρbar_eq]; dsimp only [s]
      field_simp [h1α]
    have h1 : s * ((![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] : Fin 3 → ℝ) 1 -
        piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r 1) =
        piuConsFlux γ a ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] 1 -
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) 1 := by
      simp only [piuRiemannIntermediateCons, piuConsFlux_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      rw [hv_Ul, hv_Ubar, hρbar_eq]; dsimp only [s]
      field_simp [h1α]
    have h2 : s * ((![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] : Fin 3 → ℝ) 2 -
        piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r 2) =
        piuConsFlux γ a ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l] 2 -
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) 2 := by
      simp only [piuRiemannIntermediateCons, piuConsFlux_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      rw [hv_Ul, hv_Ubar, hρbar_eq]; dsimp only [s]
      field_simp [h1α]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  have hRH2 : ∀ i : Fin 3,
      v_r * (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r i -
        (![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] : Fin 3 → ℝ) i) =
      piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) i -
        piuConsFlux γ a ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] i := by
    intro i
    have h0 : v_r * (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r 0 -
        (![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] : Fin 3 → ℝ) 0) =
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) 0 -
        piuConsFlux γ a ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] 0 := by
      simp only [piuRiemannIntermediateCons, piuConsFlux_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      rw [hv_Ur, hv_Ubar]; ring
    have h1 : v_r * (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r 1 -
        (![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] : Fin 3 → ℝ) 1) =
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) 1 -
        piuConsFlux γ a ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] 1 := by
      simp only [piuRiemannIntermediateCons, piuConsFlux_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      rw [hv_Ur, hv_Ubar]; ring
    have h2 : v_r * (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r 2 -
        (![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] : Fin 3 → ℝ) 2) =
        piuConsFlux γ a (piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r) 2 -
        piuConsFlux γ a ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r] 2 := by
      simp only [piuRiemannIntermediateCons, piuConsFlux_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one]
      rw [hv_Ur, hv_Ubar]; ring
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  exact ⟨hα_pos, hα_ne_one, hs_ne_vr, hα_formula, hU_bar_col, hRH1, hRH2⟩

/-- **Sharp wave-type classification for the PIU Riemann problem**:
for $0 \le \gamma$, $\rho_\ell, \rho_r > 0$, $a(h_\ell) > 0$, and non-vacuum
$\gamma = 0 \lor v_r < \omega_\ell$:
1. The 1-wave connecting $\mathbf{u}_\ell$ to $\bar{\mathbf{u}}$ is a 1-rarefaction
   ($\bar{\rho} < \rho_\ell$ and $\lambda_1(\mathbf{u}_\ell) < \lambda_1(\bar{\mathbf{u}})$)
   if and only if $v_r > v_\ell$.
2. The 1-wave is a strict Lax 1-shock ($\bar{\rho} > \rho_\ell$ and
   $\lambda_1(\bar{\mathbf{u}}) < s < \lambda_1(\mathbf{u}_\ell)$) if and only if $v_r < v_\ell$;
   moreover, $s$ equals `TauCeti.PDE.rankineHugoniotSpeed` of the 1-wave scalar flux
   $f_1(\rho) = \rho (\omega_\ell - a(h_\ell) P(\rho))$, so
   `TauCeti.PDE.IsStrictLaxShock f₁ ρ_l \bar{\rho}` holds iff $v_r < v_\ell$.
3. Across the 2,3-contact wave connecting $\bar{\mathbf{u}}$ to $\mathbf{u}_r$,
   $\bar{\rho} < \rho_r \iff v_r > v_{\mathrm{crit}}$ and
   $\bar{\rho} > \rho_r \iff v_r < v_{\mathrm{crit}}$. -/
theorem piuRiemann_wave_classification {γ : ℝ} {a : ℝ → ℝ} {ρ_l v_l h_l ρ_r v_r : ℝ}
    (hγ : 0 ≤ γ) (hρl : 0 < ρ_l) (hρr : 0 < ρ_r) (ha : 0 < a h_l)
    (hvac : γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) :
    let ρ_bar := piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r
    let s := piuShockSpeed γ a ρ_l v_l h_l v_r
    let f1 : ℝ → ℝ := fun ρ ↦ ρ * (piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ)
    (v_l < v_r ↔ ρ_bar < ρ_l) ∧
      (v_l < v_r ↔ piuLambda1 γ a ρ_l v_l h_l < piuLambda1 γ a ρ_bar v_r h_l) ∧
      (v_r < v_l ↔ ρ_l < ρ_bar) ∧
      (v_r < v_l →
        piuLambda1 γ a ρ_bar v_r h_l < s ∧ s < piuLambda1 γ a ρ_l v_l h_l ∧
        s = TauCeti.PDE.rankineHugoniotSpeed f1 ρ_l ρ_bar ∧
        TauCeti.PDE.IsStrictLaxShock f1 ρ_l ρ_bar) ∧
      (piuCriticalVelocity γ a ρ_l v_l h_l ρ_r < v_r ↔ ρ_bar < ρ_r) ∧
      (v_r < piuCriticalVelocity γ a ρ_l v_l h_l ρ_r ↔ ρ_r < ρ_bar) := by
  dsimp only
  obtain ⟨hρbar_pos, hPbar, hωbar⟩ := piuRiemann_intermediate_invariant hγ hρl ha hvac
  set ρ_bar := piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r
  set s := piuShockSpeed γ a ρ_l v_l h_l v_r
  have hP_mono : StrictMonoOn (piuPressure γ) (Ioi 0) :=
    strictMonoOn_piuPressure γ
  have h1_rare : v_l < v_r ↔ ρ_bar < ρ_l := by
    rw [← hP_mono.lt_iff_lt hρbar_pos hρl, hPbar]
    constructor
    · intro hv
      have hneg : (v_l - v_r) / a h_l < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hv) ha
      linarith
    · intro hlt
      have hneg : (v_l - v_r) / a h_l < 0 := by linarith
      have hsub : v_l - v_r < 0 := by
        have := (div_lt_iff₀ ha).mp hneg
        linarith
      linarith
  have h1_shock : v_r < v_l ↔ ρ_l < ρ_bar := by
    rw [← hP_mono.lt_iff_lt hρl hρbar_pos, hPbar]
    constructor
    · intro hv
      have hpos : 0 < (v_l - v_r) / a h_l := div_pos (sub_pos.mpr hv) ha
      linarith
    · intro hlt
      have hpos : 0 < (v_l - v_r) / a h_l := by linarith
      have hsub : 0 < v_l - v_r := by
        have := (lt_div_iff₀ ha).mp hpos
        linarith
      linarith
  have hlam_eq : ∀ ρ v, piuOmega γ a ρ v h_l = piuOmega γ a ρ_l v_l h_l →
      piuLambda1 γ a ρ v h_l =
        piuOmega γ a ρ_l v_l h_l -
          a h_l * (piuPressure γ ρ + deriv (piuPressure γ) ρ * ρ) := by
    intro ρ v hω
    rw [piuLambda1_apply]
    have hv : v = piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ := by
      rw [← hω, piuOmega_apply]; ring
    rw [hv]
    ring
  have hG_mono : StrictMonoOn (fun ρ ↦ piuPressure γ ρ + deriv (piuPressure γ) ρ * ρ) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro ρ hρ
      have h1 := (hasDerivAt_piuPressure (γ := γ) hρ).continuousAt
      have h2 := (hasDerivAt_deriv_piuPressure (γ := γ) hρ).continuousAt.mul continuousAt_id
      exact (h1.add h2).continuousWithinAt
    · intro ρ hρ
      rw [interior_Ioi] at hρ
      have hd1 := hasDerivAt_piuPressure (γ := γ) hρ
      have hd2 := (hasDerivAt_deriv_piuPressure (γ := γ) hρ).mul (hasDerivAt_id ρ)
      have hd := hd1.add hd2
      have hderiv : deriv (fun ρ ↦ piuPressure γ ρ + deriv (piuPressure γ) ρ * ρ) ρ =
          ρ ^ (γ - 1) + ((γ - 1) * ρ ^ (γ - 2) * id ρ + deriv (piuPressure γ) ρ * 1) := hd.deriv
      rw [hderiv, id_eq, mul_one, deriv_piuPressure hρ]
      have hgn := (piuPressure_genuine_nonlinearity hγ hρ).2
      rw [deriv_piuPressure hρ, second_deriv_piuPressure hρ] at hgn
      linarith
  have hlam_iff : v_l < v_r ↔ piuLambda1 γ a ρ_l v_l h_l < piuLambda1 γ a ρ_bar v_r h_l := by
    rw [h1_rare, hlam_eq ρ_l v_l rfl, hlam_eq ρ_bar v_r hωbar]
    constructor
    · intro hlt
      have hg := hG_mono hρbar_pos hρl hlt
      nlinarith
    · intro hlt
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · rw [heq] at hlt; exact lt_irrefl _ hlt
      · have hg := hG_mono hρl hρbar_pos hgt
        nlinarith
  have hcontact_lt : piuCriticalVelocity γ a ρ_l v_l h_l ρ_r < v_r ↔ ρ_bar < ρ_r := by
    rw [← hP_mono.lt_iff_lt hρbar_pos hρr, hPbar, piuCriticalVelocity_apply]
    constructor
    · intro hv
      have h1 : a h_l * (piuPressure γ ρ_l - piuPressure γ ρ_r) < v_r - v_l := by linarith
      have h2 : piuPressure γ ρ_l - piuPressure γ ρ_r < (v_r - v_l) / a h_l :=
        (lt_div_iff₀ ha).mpr (by linarith)
      have h3 : (v_l - v_r) / a h_l = -((v_r - v_l) / a h_l) := by ring
      linarith
    · intro hlt
      have h1 : (v_l - v_r) / a h_l < piuPressure γ ρ_r - piuPressure γ ρ_l := by linarith
      have h2 : v_l - v_r < (piuPressure γ ρ_r - piuPressure γ ρ_l) * a h_l :=
        (div_lt_iff₀ ha).mp h1
      linarith
  have hcontact_gt : v_r < piuCriticalVelocity γ a ρ_l v_l h_l ρ_r ↔ ρ_r < ρ_bar := by
    rw [← hP_mono.lt_iff_lt hρr hρbar_pos, hPbar, piuCriticalVelocity_apply]
    constructor
    · intro hv
      have h1 : v_r - v_l < a h_l * (piuPressure γ ρ_l - piuPressure γ ρ_r) := by linarith
      have h2 : (v_r - v_l) / a h_l < piuPressure γ ρ_l - piuPressure γ ρ_r :=
        (div_lt_iff₀ ha).mpr (by linarith)
      have h3 : (v_l - v_r) / a h_l = -((v_r - v_l) / a h_l) := by ring
      linarith
    · intro hlt
      have h1 : piuPressure γ ρ_r - piuPressure γ ρ_l < (v_l - v_r) / a h_l := by linarith
      have h2 : (piuPressure γ ρ_r - piuPressure γ ρ_l) * a h_l < v_l - v_r :=
        (lt_div_iff₀ ha).mp h1
      linarith
  refine ⟨h1_rare, hlam_iff, h1_shock, ?_, hcontact_lt, hcontact_gt⟩
  intro hvlt
  have hρ_gt : ρ_l < ρ_bar := h1_shock.mp hvlt
  have hρne : ρ_bar ≠ ρ_l := hρ_gt.ne'
  set f1 : ℝ → ℝ := fun ρ ↦ ρ * (piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ)
  let f1' : ℝ → ℝ := fun ρ ↦
    piuLambda1 γ a ρ (piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ) h_l
  have hf1_deriv : ∀ ρ > 0, HasDerivAt f1 (f1' ρ) ρ := by
    intro ρ hρ
    have hP := (hasDerivAt_piuPressure (γ := γ) hρ).congr_deriv (deriv_piuPressure hρ).symm
    have hd := (hasDerivAt_id ρ).mul
      ((hasDerivAt_const ρ (piuOmega γ a ρ_l v_l h_l)).sub (hP.const_mul (a h_l)))
    refine hd.congr_deriv ?_
    dsimp only [f1']
    simp only [Pi.sub_apply, id_eq]
    rw [piuLambda1_apply]
    ring
  have hf1'_anti : StrictAntiOn f1' (Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [f1']
    have hωx : piuOmega γ a x (piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ x) h_l =
        piuOmega γ a ρ_l v_l h_l := by rw [piuOmega_apply]; ring
    have hωy : piuOmega γ a y (piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ y) h_l =
        piuOmega γ a ρ_l v_l h_l := by rw [piuOmega_apply]; ring
    rw [hlam_eq x _ hωx, hlam_eq y _ hωy]
    have hg := hG_mono hx hy hxy
    nlinarith
  have hs_eq_rh : s = TauCeti.PDE.rankineHugoniotSpeed f1 ρ_l ρ_bar := by
    rw [TauCeti.PDE.rankineHugoniotSpeed_apply]
    have hfl : f1 ρ_l = ρ_l * v_l := by
      dsimp only [f1]; rw [piuOmega_apply]; ring
    have hfbar : f1 ρ_bar = ρ_bar * v_r := by
      dsimp only [f1]; rw [hPbar, piuOmega_apply]; field_simp [ha.ne']; ring
    rw [hfl, hfbar]
    dsimp only [s, piuShockSpeed, piuShockAlpha]
    have h1α : 1 - ρ_bar / ρ_l ≠ 0 := by
      intro h0
      exact hρne ((div_eq_one_iff_eq hρl.ne').mp (sub_eq_zero.mp h0).symm)
    have hsub_ne : ρ_bar - ρ_l ≠ 0 := sub_ne_zero.mpr hρne
    have hsub_ne' : ρ_l - piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r ≠ 0 :=
      sub_ne_zero.mpr hρne.symm
    field_simp [hρl.ne', h1α, hsub_ne, hsub_ne']
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f1 f1' hρ_gt
    (fun ρ hρ ↦ (hf1_deriv ρ (lt_of_lt_of_le hρl hρ.1)).continuousAt.continuousWithinAt)
    (fun ρ hρ ↦ hf1_deriv ρ (lt_trans hρl hρ.1))
  have hc_pos : 0 < c := lt_trans hρl hc_mem.1
  have hslope1 : (f1 ρ_bar - f1 ρ_l) / (ρ_bar - ρ_l) < f1' ρ_l := by
    rw [← hc_eq]
    exact hf1'_anti hρl hc_pos hc_mem.1
  have hslope2 : f1' ρ_bar < (f1 ρ_bar - f1 ρ_l) / (ρ_bar - ρ_l) := by
    rw [← hc_eq]
    exact hf1'_anti hc_pos hρbar_pos hc_mem.2
  have hvl_eq : piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ_l = v_l := by
    rw [piuOmega_apply]; ring
  have hvr_eq : piuOmega γ a ρ_l v_l h_l - a h_l * piuPressure γ ρ_bar = v_r := by
    rw [hPbar, piuOmega_apply]; field_simp [ha.ne']; ring
  dsimp only [f1'] at hslope1 hslope2
  rw [hvl_eq] at hslope1
  rw [hvr_eq] at hslope2
  have hsec_eq : (f1 ρ_bar - f1 ρ_l) / (ρ_bar - ρ_l) =
      TauCeti.PDE.rankineHugoniotSpeed f1 ρ_l ρ_bar :=
    (TauCeti.PDE.rankineHugoniotSpeed_apply f1 ρ_l ρ_bar).symm
  rw [hsec_eq, ← hs_eq_rh] at hslope1 hslope2
  refine ⟨hslope2, hslope1, hs_eq_rh, ?_⟩
  rw [TauCeti.PDE.isStrictLaxShock_iff, ← hs_eq_rh, (hf1_deriv ρ_l hρl).deriv,
    (hf1_deriv ρ_bar hρbar_pos).deriv]
  dsimp only [f1']
  rw [hvl_eq, hvr_eq]
  exact ⟨hρne.symm, (hf1_deriv ρ_l hρl).differentiableAt,
    (hf1_deriv ρ_bar hρbar_pos).differentiableAt, hslope2, hslope1⟩

/-- Inside any space-time region $I \times \Omega \subseteq (0, \infty) \times \mathbb{R}$ lying
inside the 1-rarefaction fan ($0 \le \gamma$, $a \in C^1$, $a(h_\ell) > 0$, and
$\gamma = 0 \lor x / t < \omega_\ell$), the self-similar 1-rarefaction fan `piuRarefactionCons` is a
classical smooth solution of the conservative Eulerian PIU system $(\mathcal{P}2)$. -/
theorem piuRiemann_rarefaction_isConsSolution {γ : ℝ} {a : ℝ → ℝ} {ρ_l v_l h_l : ℝ}
    {I Ω : Set ℝ} (hγ : 0 ≤ γ) (ha_diff : Differentiable ℝ a) (ha : 0 < a h_l)
    (htpos : ∀ t ∈ I, 0 < t)
    (hfan : ∀ t ∈ I, ∀ x ∈ Ω, γ = 0 ∨ x / t < piuOmega γ a ρ_l v_l h_l) :
    IsEulerianPiuConsSolution γ a I Ω
      (fun p ↦ piuRarefactionCons γ a ρ_l v_l h_l p.1 p.2 0)
      (fun p ↦ piuRarefactionCons γ a ρ_l v_l h_l p.1 p.2 1)
      (fun p ↦ piuRarefactionCons γ a ρ_l v_l h_l p.1 p.2 2) := by
  set ω_l := piuOmega γ a ρ_l v_l h_l
  let ρ : ℝ × ℝ → ℝ := fun p ↦ piuRarefactionDensity γ a ρ_l v_l h_l p.1 p.2
  let v : ℝ × ℝ → ℝ := fun p ↦ ω_l - a h_l * piuPressure γ (ρ p)
  let h : ℝ × ℝ → ℝ := fun _ ↦ h_l
  have hρpos : ∀ t ∈ I, ∀ x ∈ Ω, 0 < ρ (t, x) := fun t ht x hx ↦
    (piuRiemann_rarefaction_characteristic hγ ha (hfan t ht x hx)).1
  have hnoncons : IsEulerianPiuNonConsSolution γ a I Ω ρ v h := by
    intro t htI x hxΩ
    have ht : 0 < t := htpos t htI
    have hftx : γ = 0 ∨ x / t < ω_l := hfan t htI x hxΩ
    obtain ⟨hρtx_pos, hlam_eq⟩ := piuRiemann_rarefaction_characteristic hγ ha hftx
    have hlam_tx : piuLambda1 γ a (ρ (t, x)) (v (t, x)) (h (t, x)) = x / t := by
      simpa [ρ, v, h, ω_l, piuRarefactionPrim] using hlam_eq
    let R : ℝ → ℝ := fun ξ ↦
      if γ = 0 then Real.exp ((ω_l - ξ) / a h_l - 1)
      else (γ * (ω_l - ξ) / ((1 + γ) * a h_l)) ^ (1 / γ)
    have hρ_eq_R : ∀ s y, ρ (s, y) = R (y / s) := fun _ _ ↦ rfl
    have hR_diff : DifferentiableAt ℝ R (x / t) := by
      by_cases hγ0 : γ = 0
      · have hR0 : R = fun ξ ↦ Real.exp ((ω_l - ξ) / a h_l - 1) :=
          funext fun ξ ↦ by simp [R, hγ0]
        rw [hR0]
        exact (((differentiableAt_const ω_l).sub differentiableAt_id).div_const (a h_l) |>.sub_const
          1).exp
      · have hR1 : R = fun ξ ↦ (γ * (ω_l - ξ) / ((1 + γ) * a h_l)) ^ (1 / γ) :=
          funext fun ξ ↦ by simp [R, hγ0]
        rw [hR1]
        have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
        have hlt : x / t < ω_l := hftx.resolve_left hγ0
        have hbase_pos : 0 < γ * (ω_l - x / t) / ((1 + γ) * a h_l) :=
          div_pos (mul_pos hγpos (sub_pos.mpr hlt)) (mul_pos (by linarith) ha)
        have hg_diff : DifferentiableAt ℝ (fun ξ ↦ γ * (ω_l - ξ) / ((1 + γ) * a h_l)) (x / t) :=
          ((differentiableAt_const γ).mul ((differentiableAt_const ω_l).sub
            differentiableAt_id)).div_const ((1 + γ) * a h_l)
        exact hg_diff.rpow_const (Or.inl hbase_pos.ne')
    have hdiv_t : HasDerivAt (fun s ↦ x / s) (-x / t ^ 2) t := by
      refine ((hasDerivAt_const t x).div (hasDerivAt_id t) ht.ne').congr_deriv ?_
      simp [div_eq_mul_inv]
    have hdiv_x : HasDerivAt (fun y ↦ y / t) (1 / t) x :=
      ((hasDerivAt_id x).div_const t).congr_deriv (by ring)
    have hρt_has : HasDerivAt (fun s ↦ ρ (s, x)) (deriv R (x / t) * (-x / t ^ 2)) t := by
      convert (hR_diff.hasDerivAt.comp t hdiv_t : HasDerivAt (R ∘ fun s ↦ x / s) _ t) using 1
      rfl
    have hρx_has : HasDerivAt (fun y ↦ ρ (t, y)) (deriv R (x / t) * (1 / t)) x := by
      convert (hR_diff.hasDerivAt.comp x hdiv_x : HasDerivAt (R ∘ fun y ↦ y / t) _ x) using 1
      rfl
    have hρ_adv : deriv (fun s ↦ ρ (s, x)) t + (x / t) * deriv (fun y ↦ ρ (t, y)) x = 0 := by
      rw [hρt_has.deriv, hρx_has.deriv]
      field_simp [ht.ne']
      ring
    have hP_has : HasDerivAt (piuPressure γ) (deriv (piuPressure γ) (ρ (t, x))) (ρ (t, x)) :=
      (hasDerivAt_piuPressure hρtx_pos).congr_deriv (deriv_piuPressure hρtx_pos).symm
    have hvt_has : HasDerivAt (fun s ↦ v (s, x))
        (-a h_l * deriv (piuPressure γ) (ρ (t, x)) * deriv (fun s ↦ ρ (s, x)) t) t := by
      have h1 := (hasDerivAt_const t ω_l).sub ((hP_has.comp t hρt_has).const_mul (a h_l))
      refine h1.congr_deriv ?_
      rw [hρt_has.deriv]
      ring
    have hvx_has : HasDerivAt (fun y ↦ v (t, y))
        (-a h_l * deriv (piuPressure γ) (ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x) x := by
      have h1 := (hasDerivAt_const x ω_l).sub ((hP_has.comp x hρx_has).const_mul (a h_l))
      refine h1.congr_deriv ?_
      rw [hρx_has.deriv]
      ring
    have hflux_x : HasDerivAt (fun y ↦ ρ (t, y) * v (t, y))
        (deriv (fun y ↦ ρ (t, y)) x * v (t, x) + ρ (t, x) * deriv (fun y ↦ v (t, y)) x) x := by
      convert (hρx_has.mul hvx_has).congr_deriv
        (by rw [← hρx_has.deriv, ← hvx_has.deriv]) using 1
    refine ⟨hρt_has.differentiableAt, hρx_has.differentiableAt,
      hvt_has.differentiableAt, hvx_has.differentiableAt,
      differentiableAt_const h_l, differentiableAt_const h_l, ?_, ?_, ?_⟩
    · rw [hflux_x.deriv, hvx_has.deriv]
      have hlam_def : piuLambda1 γ a (ρ (t, x)) (v (t, x)) (h (t, x)) =
          v (t, x) - a h_l * deriv (piuPressure γ) (ρ (t, x)) * ρ (t, x) := by
        rw [piuLambda1_apply]
      have hspeed : v (t, x) - a h_l * deriv (piuPressure γ) (ρ (t, x)) * ρ (t, x) = x / t :=
        hlam_def.symm.trans hlam_tx
      linear_combination hρ_adv + deriv (fun y ↦ ρ (t, y)) x * hspeed
    · rw [hvt_has.deriv, hvx_has.deriv, hlam_tx]
      linear_combination -a h_l * deriv (piuPressure γ) (ρ (t, x)) * hρ_adv
    · simp [h]
  have hcons := (lemmaConservative (ρ := ρ) (v := v) (h := h) ha_diff hρpos).1.mp hnoncons
  have heq0 : (fun p : ℝ × ℝ ↦ piuRarefactionCons γ a ρ_l v_l h_l p.1 p.2 0) = ρ :=
    funext fun p ↦ by simp [piuRarefactionCons, ρ]
  have heq1 : (fun p : ℝ × ℝ ↦ piuRarefactionCons γ a ρ_l v_l h_l p.1 p.2 1) =
      fun p ↦ ρ p * piuOmega γ a (ρ p) (v p) (h p) := by
    ext p
    have hωp : piuOmega γ a (ρ p) (v p) (h p) = ω_l := by
      simp only [piuOmega_apply, v, h]
      ring
    change ρ p * ω_l = ρ p * piuOmega γ a (ρ p) (v p) (h p)
    rw [hωp]
  have heq2 : (fun p : ℝ × ℝ ↦ piuRarefactionCons γ a ρ_l v_l h_l p.1 p.2 2) =
      fun p ↦ ρ p * h p :=
    funext fun p ↦ by simp [piuRarefactionCons, ρ, h]
  rw [heq0, heq1, heq2]
  exact hcons

/-- **Sector ordering and piecewise representation of `piuRiemannSolCons` in the 1-rarefaction
regime ($v_\ell < v_r$)**: for $0 \le \gamma$, $\rho_\ell > 0$,
$a(h_\ell) > 0$, $v_\ell < v_r$, non-vacuum $\gamma = 0 \lor v_r < \omega_\ell$, and $t > 0$, the
characteristic speeds satisfy $\lambda_1(\mathbf{u}_\ell) < \lambda_1(\bar{\mathbf{u}}) < v_r$ and
`piuRiemannSolCons` takes the exact four sector values $\mathbf{U}_\ell$,
$\mathbf{U}_{\mathrm{rf}}(t, x)$, $\bar{\mathbf{U}}$, and $\mathbf{U}_r$. -/
theorem piuRiemannSolCons_rarefaction_sectors {γ : ℝ} {a : ℝ → ℝ}
    {ρ_l v_l h_l ρ_r v_r h_r t x : ℝ}
    (hγ : 0 ≤ γ) (hρl : 0 < ρ_l) (ha : 0 < a h_l) (hv_lt : v_l < v_r)
    (hvac : γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) (ht : 0 < t) :
    let ρ_bar := piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r
    let U_l : Fin 3 → ℝ := ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l]
    let U_r : Fin 3 → ℝ := ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r]
    let U_bar := piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r
    piuLambda1 γ a ρ_l v_l h_l < piuLambda1 γ a ρ_bar v_r h_l ∧
      piuLambda1 γ a ρ_bar v_r h_l < v_r ∧
      (x < t * piuLambda1 γ a ρ_l v_l h_l →
        piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x = U_l) ∧
      (t * piuLambda1 γ a ρ_l v_l h_l ≤ x → x < t * piuLambda1 γ a ρ_bar v_r h_l →
        piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x =
          piuRarefactionCons γ a ρ_l v_l h_l t x) ∧
      (t * piuLambda1 γ a ρ_bar v_r h_l ≤ x → x < t * v_r →
        piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x = U_bar) ∧
      (t * v_r ≤ x →
        piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x = U_r) := by
  dsimp only
  obtain ⟨hρbar_pos, _, _⟩ := piuRiemann_intermediate_invariant hγ hρl ha hvac
  have hclass := piuRiemann_wave_classification hγ hρl hρl ha hvac
  have hlam_lt : piuLambda1 γ a ρ_l v_l h_l <
      piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l :=
    hclass.2.1.mp hv_lt
  have hlam_vr :
      piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l < v_r := by
    rw [piuLambda1_apply, deriv_piuPressure hρbar_pos]
    have hpow : 0 < (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) ^ (γ - 1) :=
      Real.rpow_pos_of_pos hρbar_pos _
    have hprod :
        0 < a h_l * (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) ^ (γ - 1) *
          piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r :=
      mul_pos (mul_pos ha hpow) hρbar_pos
    linarith
  have h1 : t * piuLambda1 γ a ρ_l v_l h_l <
      t * piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l :=
    mul_lt_mul_of_pos_left hlam_lt ht
  have h2 : t * piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l <
      t * v_r :=
    mul_lt_mul_of_pos_left hlam_vr ht
  refine ⟨hlam_lt, hlam_vr, fun hx1 ↦ ?_, fun hx1 hx2 ↦ ?_, fun hx2 hx3 ↦ ?_, fun hx3 ↦ ?_⟩
  · simp only [piuRiemannSolCons, hv_lt, ↓reduceIte, hx1]
  · have hnx1 : ¬x < t * piuLambda1 γ a ρ_l v_l h_l := not_lt_of_ge hx1
    simp only [piuRiemannSolCons, hv_lt, ↓reduceIte, hnx1, hx2]
  · have hnx1 : ¬x < t * piuLambda1 γ a ρ_l v_l h_l := not_lt_of_ge (le_trans (le_of_lt h1) hx2)
    have hnx2 :
        ¬x < t * piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l :=
      not_lt_of_ge hx2
    simp only [piuRiemannSolCons, hv_lt, ↓reduceIte, hnx1, hnx2, hx3]
  · have hnx1 : ¬x < t * piuLambda1 γ a ρ_l v_l h_l :=
      not_lt_of_ge (le_trans (le_of_lt (lt_trans h1 h2)) hx3)
    have hnx2 :
        ¬x < t * piuLambda1 γ a (piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r) v_r h_l :=
      not_lt_of_ge (le_trans (le_of_lt h2) hx3)
    have hnx3 : ¬x < t * v_r := not_lt_of_ge hx3
    simp only [piuRiemannSolCons, hv_lt, ↓reduceIte, hnx1, hnx2, hnx3]

/-- **Sector ordering and piecewise representation of `piuRiemannSolCons` in the 1-shock regime
($v_r < v_\ell$)**: for $0 \le \gamma$, $\rho_\ell > 0$, $a(h_\ell) > 0$,
$v_r < v_\ell$, non-vacuum $\gamma = 0 \lor v_r < \omega_\ell$, and $t > 0$, the shock speed
satisfies $s < v_r$ and `piuRiemannSolCons` takes the exact three sector values $\mathbf{U}_\ell$,
$\bar{\mathbf{U}}$, and $\mathbf{U}_r$. -/
theorem piuRiemannSolCons_shock_sectors {γ : ℝ} {a : ℝ → ℝ}
    {ρ_l v_l h_l ρ_r v_r h_r t x : ℝ}
    (hγ : 0 ≤ γ) (hρl : 0 < ρ_l) (ha : 0 < a h_l) (hv_gt : v_r < v_l)
    (hvac : γ = 0 ∨ v_r < piuOmega γ a ρ_l v_l h_l) (ht : 0 < t) :
    let s := piuShockSpeed γ a ρ_l v_l h_l v_r
    let U_l : Fin 3 → ℝ := ![ρ_l, ρ_l * piuOmega γ a ρ_l v_l h_l, ρ_l * h_l]
    let U_r : Fin 3 → ℝ := ![ρ_r, ρ_r * piuOmega γ a ρ_r v_r h_r, ρ_r * h_r]
    let U_bar := piuRiemannIntermediateCons γ a ρ_l v_l h_l v_r
    s < v_r ∧
      (x < t * s → piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x = U_l) ∧
      (t * s ≤ x → x < t * v_r → piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x = U_bar) ∧
      (t * v_r ≤ x → piuRiemannSolCons γ a ρ_l v_l h_l ρ_r v_r h_r t x = U_r) := by
  dsimp only
  have hclass := piuRiemann_wave_classification hγ hρl hρl ha hvac
  have hρ_gt : ρ_l < piuRiemannIntermediateDensity γ a ρ_l v_l h_l v_r := hclass.2.2.1.mp hv_gt
  have hα_gt : 1 < piuShockAlpha γ a ρ_l v_l h_l v_r := by
    rw [piuShockAlpha_def]
    exact (one_lt_div hρl).mpr hρ_gt
  have hs_lt : piuShockSpeed γ a ρ_l v_l h_l v_r < v_r := by
    rw [piuShockSpeed_def]
    dsimp only
    have h1α : 1 - piuShockAlpha γ a ρ_l v_l h_l v_r < 0 := sub_neg.mpr hα_gt
    rw [div_lt_iff_of_neg h1α]
    nlinarith
  have h1 : t * piuShockSpeed γ a ρ_l v_l h_l v_r < t * v_r := mul_lt_mul_of_pos_left hs_lt ht
  have hnv : ¬v_l < v_r := not_lt_of_gt hv_gt
  refine ⟨hs_lt, fun hx1 ↦ ?_, fun hx1 hx2 ↦ ?_, fun hx2 ↦ ?_⟩
  · simp only [piuRiemannSolCons, hnv, ↓reduceIte, hx1]
  · have hnx1 : ¬x < t * piuShockSpeed γ a ρ_l v_l h_l v_r := not_lt_of_ge hx1
    simp only [piuRiemannSolCons, hnv, ↓reduceIte, hnx1, hx2]
  · have hnx1 : ¬x < t * piuShockSpeed γ a ρ_l v_l h_l v_r :=
      not_lt_of_ge (le_trans (le_of_lt h1) hx2)
    have hnx2 : ¬x < t * v_r := not_lt_of_ge hx2
    simp only [piuRiemannSolCons, hnv, ↓reduceIte, hnx1, hnx2]

end RiemannProblem

/-! ### 2. Comparison with ARZ and LWR equilibrium closure -/

section LwrCorrespondence

/-- Equilibrium driver closure $\mathbf{H}(\rho) = a^{-1}((\omega_0 - V(\rho)) / P(\rho))$
matching a prescribed LWR velocity $V(\rho)$ at equilibrium Riemann invariant $\omega_0$. -/
def piuEquilibriumH (γ : ℝ) (aInv V : ℝ → ℝ) (ω₀ ρ : ℝ) : ℝ :=
  aInv ((ω₀ - V ρ) / piuPressure γ ρ)

/-- Effective equilibrium traffic pressure $Q(\rho) := a(\mathbf{H}(\rho)) P(\rho)$. -/
def piuEquilibriumQ (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  a (H ρ) * piuPressure γ ρ

/-- Characteristic speed $\lambda^{\mathrm{LWR}}(\rho) = V(\rho) + \rho V'(\rho)$ of the
first-order Lighthill–Whitham–Richards conservation law
$\partial_t \rho + \partial_x(\rho V(\rho)) = 0$. -/
def lwrCharacteristicSpeed (V : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  V ρ + ρ * deriv V ρ

/-- **Remark 3.3 (`\label{RemarkARZandLWR}`, LWR equilibrium correspondence)**:
Whenever $a(\mathbf{H}(\rho)) P(\rho) = \omega_0 - V(\rho)$ for $\rho > 0$ with differentiable
$V$ and $Q(\rho) = a(\mathbf{H}(\rho)) P(\rho)$:
1. $Q(\rho) = \omega_0 - V(\rho)$ and $Q'(\rho) = -V'(\rho)$;
2. The equilibrium PIU characteristic speed $V(\rho) - \rho Q'(\rho)$ coincides identically
   with $\lambda^{\mathrm{LWR}}(\rho) = V(\rho) + \rho V'(\rho)$;
3. Any spatially continuous positive density $\rho(t, x) > 0$ solves the equilibrium PIU mass
   equation $\partial_t \rho + \partial_x(\rho (\omega_0 - Q(\rho))) = 0$ on $I \times \Omega$
   if and only if `TauCeti.PDE.IsClassicalConservationSolution (fun r ↦ r * V r) I Ω ρ`. -/
theorem remarkARZandLWR_lwr_correspondence {γ ω₀ : ℝ} {a H V : ℝ → ℝ} {I Ω : Set ℝ}
    {ρ : ℝ × ℝ → ℝ}
    (hV : Differentiable ℝ V)
    (hclos : ∀ r > 0, a (H r) * piuPressure γ r = ω₀ - V r)
    (hρpos : ∀ t ∈ I, ∀ x ∈ Ω, 0 < ρ (t, x))
    (hρcont : ∀ t ∈ I, ∀ x ∈ Ω, ContinuousAt (fun y ↦ ρ (t, y)) x) :
    (∀ r > 0, piuEquilibriumQ γ a H r = ω₀ - V r ∧
      deriv (piuEquilibriumQ γ a H) r = -deriv V r ∧
      V r - r * deriv (piuEquilibriumQ γ a H) r = lwrCharacteristicSpeed V r) ∧
    (TauCeti.PDE.IsClassicalConservationSolution
        (fun r ↦ r * (ω₀ - piuEquilibriumQ γ a H r)) I Ω ρ ↔
      TauCeti.PDE.IsClassicalConservationSolution (fun r ↦ r * V r) I Ω ρ) := by
  have hQ_eq : ∀ r > 0, piuEquilibriumQ γ a H r = ω₀ - V r := fun r hr ↦ hclos r hr
  refine ⟨?_, ?_⟩
  · intro r hr
    have hev : piuEquilibriumQ γ a H =ᶠ[𝓝 r] fun s ↦ ω₀ - V s := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      exact hQ_eq s hs
    have hd : HasDerivAt (piuEquilibriumQ γ a H) (-deriv V r) r := by
      have hd1 : HasDerivAt (fun s ↦ ω₀ - V s) (0 - deriv V r) r :=
        (hasDerivAt_const r ω₀).sub (hV.differentiableAt.hasDerivAt)
      exact (hd1.congr_of_eventuallyEq hev).congr_deriv (by ring)
    refine ⟨hQ_eq r hr, hd.deriv, ?_⟩
    rw [hd.deriv, lwrCharacteristicSpeed]
    ring
  · have hev_flux : ∀ t ∈ I, ∀ x ∈ Ω,
        (fun y ↦ ρ (t, y) * (ω₀ - piuEquilibriumQ γ a H (ρ (t, y)))) =ᶠ[𝓝 x]
          fun y ↦ ρ (t, y) * V (ρ (t, y)) := by
      intro t ht x hx
      filter_upwards [(hρcont t ht x hx).eventually (Ioi_mem_nhds (hρpos t ht x hx))] with y hy
      rw [hQ_eq _ hy]
      ring
    rw [TauCeti.PDE.isClassicalConservationSolution_iff,
      TauCeti.PDE.isClassicalConservationSolution_iff]
    constructor
    · intro hsol t ht x hx
      obtain ⟨hρt, hfx, hpde⟩ := hsol t ht x hx
      have hev := hev_flux t ht x hx
      refine ⟨hρt, hfx.congr_of_eventuallyEq hev.symm, ?_⟩
      rwa [Filter.EventuallyEq.deriv_eq hev] at hpde
    · intro hsol t ht x hx
      obtain ⟨hρt, hfx, hpde⟩ := hsol t ht x hx
      have hev := hev_flux t ht x hx
      refine ⟨hρt, hfx.congr_of_eventuallyEq hev, ?_⟩
      rwa [← Filter.EventuallyEq.deriv_eq hev] at hpde

end LwrCorrespondence

/-! ### 3. Semi-convex entropy–entropy flux pairs -/

section EntropyPairs

/-- Perspective entropy $\eta(\rho, z, w) = \rho F(z / \rho, w / \rho)$ generated by a
two-variable function $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def piuEntropy (F : ℝ × ℝ → ℝ) (ρ z w : ℝ) : ℝ :=
  ρ * F (z / ρ, w / ρ)

/-- Definitional unfolding of `piuEntropy`. -/
theorem piuEntropy_def (F : ℝ × ℝ → ℝ) (ρ z w : ℝ) :
    piuEntropy F ρ z w = ρ * F (z / ρ, w / ρ) := rfl

/-- Evaluation of `piuEntropy`. -/
@[simp, grind =]
theorem piuEntropy_apply (F : ℝ × ℝ → ℝ) (ρ z w : ℝ) :
    piuEntropy F ρ z w = ρ * F (z / ρ, w / ρ) := rfl

/-- Entropy flux $\psi(\rho, z, w) = v(\rho, z, w) \eta(\rho, z, w)$ associated with
`piuEntropy F`. -/
def piuEntropyFlux (γ : ℝ) (a : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (ρ z w : ℝ) : ℝ :=
  piuVelocity γ a ρ z w * piuEntropy F ρ z w

/-- Definitional unfolding of `piuEntropyFlux`. -/
theorem piuEntropyFlux_def (γ : ℝ) (a : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (ρ z w : ℝ) :
    piuEntropyFlux γ a F ρ z w = piuVelocity γ a ρ z w * piuEntropy F ρ z w := rfl

/-- Evaluation of `piuEntropyFlux`. -/
@[simp, grind =]
theorem piuEntropyFlux_apply (γ : ℝ) (a : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (ρ z w : ℝ) :
    piuEntropyFlux γ a F ρ z w = piuVelocity γ a ρ z w * piuEntropy F ρ z w := rfl

/-- **Theorem 3.4(i) (`\label{LemmaEntropy}`, Entropy conservation)**:
For any differentiable $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and any smooth solution
$(\rho, z, w)$ of the conservative PIU system $(\mathcal{P}2)$ with $\rho(t, x) > 0$,
$\partial_t \eta(\rho, z, w) + \partial_x \psi(\rho, z, w) = 0$. -/
theorem lemmaEntropy_conservation {γ : ℝ} {a : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {I Ω : Set ℝ}
    {ρ z w : ℝ × ℝ → ℝ}
    (ha : Differentiable ℝ a) (hF : Differentiable ℝ F)
    (hρpos : ∀ t ∈ I, ∀ x ∈ Ω, 0 < ρ (t, x))
    (hsol : IsEulerianPiuConsSolution γ a I Ω ρ z w) :
    ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ piuEntropy F (ρ (s, x)) (z (s, x)) (w (s, x))) t +
        deriv (fun y ↦ piuEntropyFlux γ a F (ρ (t, y)) (z (t, y)) (w (t, y))) x = 0 := by
  intro t ht x hx
  obtain ⟨hρt, hρx, hzt, hzx, hwt, hwx, heqρ, heqz, heqw⟩ := hsol t ht x hx
  have hρp : 0 < ρ (t, x) := hρpos t ht x hx
  have hρne : ρ (t, x) ≠ 0 := hρp.ne'
  set ω : ℝ × ℝ → ℝ := fun p ↦ z p / ρ p
  set h : ℝ × ℝ → ℝ := fun p ↦ w p / ρ p
  set v : ℝ × ℝ → ℝ := fun p ↦ piuVelocity γ a (ρ p) (z p) (w p)
  have hωt : DifferentiableAt ℝ (fun s ↦ ω (s, x)) t := hzt.div hρt hρne
  have hωx : DifferentiableAt ℝ (fun y ↦ ω (t, y)) x := hzx.div hρx hρne
  have hht : DifferentiableAt ℝ (fun s ↦ h (s, x)) t := hwt.div hρt hρne
  have hhx : DifferentiableAt ℝ (fun y ↦ h (t, y)) x := hwx.div hρx hρne
  have hPd := (hasDerivAt_piuPressure (γ := γ) hρp).differentiableAt
  have hvx : DifferentiableAt ℝ (fun y ↦ v (t, y)) x :=
    hωx.sub ((ha.differentiableAt.comp x hhx).mul (hPd.comp (g := piuPressure γ) x hρx))
  have hρ_ev_x : ∀ᶠ y in 𝓝 x, ρ (t, y) ≠ 0 :=
    (hρx.continuousAt.eventually (Ioi_mem_nhds hρp)).mono fun y hy ↦ hy.ne'
  have hρ_ev_t : ∀ᶠ s in 𝓝 t, ρ (s, x) ≠ 0 :=
    (hρt.continuousAt.eventually (Ioi_mem_nhds hρp)).mono fun s hs ↦ hs.ne'
  have heq_zv : deriv (fun y ↦ z (t, y) * v (t, y)) x =
      deriv (fun y ↦ ρ (t, y) * ω (t, y) * v (t, y)) x :=
    Filter.EventuallyEq.deriv_eq (hρ_ev_x.mono fun y hy ↦ by
      dsimp [ω]; rw [mul_div_cancel₀ _ hy])
  have heq_wv : deriv (fun y ↦ w (t, y) * v (t, y)) x =
      deriv (fun y ↦ ρ (t, y) * h (t, y) * v (t, y)) x :=
    Filter.EventuallyEq.deriv_eq (hρ_ev_x.mono fun y hy ↦ by
      dsimp [h]; rw [mul_div_cancel₀ _ hy])
  have heq_zt : deriv (fun s ↦ z (s, x)) t = deriv (fun s ↦ ρ (s, x) * ω (s, x)) t :=
    Filter.EventuallyEq.deriv_eq (hρ_ev_t.mono fun s hs ↦ by
      dsimp [ω]; rw [mul_div_cancel₀ _ hs])
  have heq_wt : deriv (fun s ↦ w (s, x)) t = deriv (fun s ↦ ρ (s, x) * h (s, x)) t :=
    Filter.EventuallyEq.deriv_eq (hρ_ev_t.mono fun s hs ↦ by
      dsimp [h]; rw [mul_div_cancel₀ _ hs])
  have hadv_ω : deriv (fun s ↦ ω (s, x)) t + v (t, x) * deriv (fun y ↦ ω (t, y)) x = 0 := by
    have h1 : deriv (fun s ↦ ρ (s, x) * ω (s, x)) t +
        deriv (fun y ↦ ρ (t, y) * ω (t, y) * v (t, y)) x = 0 := by
      rw [← heq_zt, ← heq_zv]; exact heqz
    rw [deriv_mul_advection_identity hρt hρx hωt hωx hvx, heqρ, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hρne
  have hadv_h : deriv (fun s ↦ h (s, x)) t + v (t, x) * deriv (fun y ↦ h (t, y)) x = 0 := by
    have h1 : deriv (fun s ↦ ρ (s, x) * h (s, x)) t +
        deriv (fun y ↦ ρ (t, y) * h (t, y) * v (t, y)) x = 0 := by
      rw [← heq_wt, ← heq_wv]; exact heqw
    rw [deriv_mul_advection_identity hρt hρx hht hhx hvx, heqρ, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hρne
  set Fcomp : ℝ × ℝ → ℝ := fun p ↦ F (ω p, h p)
  have hFt : HasDerivAt (fun s ↦ Fcomp (s, x))
      ((fderiv ℝ F (ω (t, x), h (t, x)))
        (deriv (fun s ↦ ω (s, x)) t, deriv (fun s ↦ h (s, x)) t)) t :=
    (hF.differentiableAt.hasFDerivAt).comp_hasDerivAt t (hωt.hasDerivAt.prodMk hht.hasDerivAt)
  have hFx : HasDerivAt (fun y ↦ Fcomp (t, y))
      ((fderiv ℝ F (ω (t, x), h (t, x)))
        (deriv (fun y ↦ ω (t, y)) x, deriv (fun y ↦ h (t, y)) x)) x :=
    (hF.differentiableAt.hasFDerivAt).comp_hasDerivAt x (hωx.hasDerivAt.prodMk hhx.hasDerivAt)
  have hadv_F : deriv (fun s ↦ Fcomp (s, x)) t + v (t, x) * deriv (fun y ↦ Fcomp (t, y)) x = 0 := by
    rw [hFt.deriv, hFx.deriv, ← smul_eq_mul (v (t, x)), ← map_smul, ← map_add]
    have hpair : (deriv (fun s ↦ ω (s, x)) t, deriv (fun s ↦ h (s, x)) t) +
        v (t, x) • (deriv (fun y ↦ ω (t, y)) x, deriv (fun y ↦ h (t, y)) x) = 0 := by
      ext <;> simp [smul_eq_mul, hadv_ω, hadv_h]
    rw [hpair, map_zero]
  have h_all := deriv_mul_advection_identity hρt hρx hFt.differentiableAt hFx.differentiableAt hvx
  have hψ_eq : (fun y ↦ piuEntropyFlux γ a F (ρ (t, y)) (z (t, y)) (w (t, y))) =
      fun y ↦ ρ (t, y) * Fcomp (t, y) * v (t, y) := by
    ext y; simp [piuEntropyFlux_apply, piuEntropy_apply, Fcomp, ω, h, v]; ring
  rw [hψ_eq]
  change deriv (fun s ↦ ρ (s, x) * Fcomp (s, x)) t +
    deriv (fun y ↦ ρ (t, y) * Fcomp (t, y) * v (t, y)) x = 0
  rw [h_all, heqρ, hadv_F]
  ring

/-- Partial derivative $F_\omega(\omega, h) = \partial_1 F(\omega, h)$. -/
def partialOmega (F : ℝ × ℝ → ℝ) (ω h : ℝ) : ℝ :=
  deriv (fun u ↦ F (u, h)) ω

/-- Partial derivative $F_h(\omega, h) = \partial_2 F(\omega, h)$. -/
def partialH (F : ℝ × ℝ → ℝ) (ω h : ℝ) : ℝ :=
  deriv (fun w ↦ F (ω, w)) h

/-- **Theorem 3.4(ii) (`\label{LemmaEntropy}`, Hessian quadratic-form semi-convexity)**:
For any $F \in C^2(\mathbb{R}^2)$, $\rho > 0$, $\omega = z / \rho$, $h = w / \rho$, and direction
$\boldsymbol{\xi} = (\xi_\rho, \xi_z, \xi_w) \in \mathbb{R}^3$, the second directional derivative
of $\eta(\rho, z, w) = \rho F(z / \rho, w / \rho)$ along $\boldsymbol{\xi}$ equals
$$\frac{1}{\rho}\Big[F_{\omega\omega}(\omega, h)(\xi_z - \omega \xi_\rho)^2 +
  2 F_{\omega h}(\omega, h)(\xi_z - \omega \xi_\rho)(\xi_w - h \xi_\rho) +
  F_{hh}(\omega, h)(\xi_w - h \xi_\rho)^2\Big],$$
and is $\ge 0$ whenever the $2 \times 2$ Hessian of $F$ at $(\omega, h)$ is positive
semidefinite ($F_{\omega\omega} \ge 0$ and $F_{\omega h}^2 \le F_{\omega\omega} F_{hh}$). -/
theorem lemmaEntropy_hessian_quadraticForm {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {ρ z w ξ_ρ ξ_z ξ_w : ℝ} (hρ : 0 < ρ) :
    let ω := z / ρ
    let h := w / ρ
    let F_ωω := deriv (fun u ↦ partialOmega F u h) ω
    let F_ωh := deriv (fun u ↦ partialH F u h) ω
    let F_hh := deriv (fun v ↦ partialH F ω v) h
    let g : ℝ → ℝ := fun s ↦ piuEntropy F (ρ + s * ξ_ρ) (z + s * ξ_z) (w + s * ξ_w)
    HasDerivAt (deriv g)
      ((1 / ρ) * (F_ωω * (ξ_z - ω * ξ_ρ) ^ 2 +
        2 * F_ωh * (ξ_z - ω * ξ_ρ) * (ξ_w - h * ξ_ρ) +
        F_hh * (ξ_w - h * ξ_ρ) ^ 2)) 0 ∧
    (0 ≤ F_ωω → 0 ≤ F_hh → F_ωh ^ 2 ≤ F_ωω * F_hh →
      0 ≤ (1 / ρ) * (F_ωω * (ξ_z - ω * ξ_ρ) ^ 2 +
        2 * F_ωh * (ξ_z - ω * ξ_ρ) * (ξ_w - h * ξ_ρ) +
        F_hh * (ξ_w - h * ξ_ρ) ^ 2)) := by
  dsimp only
  set ω := z / ρ
  set h := w / ρ
  set F_ωω := deriv (fun u ↦ partialOmega F u h) ω
  set F_ωh := deriv (fun u ↦ partialH F u h) ω
  set F_hh := deriv (fun v ↦ partialH F ω v) h
  set g : ℝ → ℝ := fun s ↦ piuEntropy F (ρ + s * ξ_ρ) (z + s * ξ_z) (w + s * ξ_w)
  have hF1 : ContDiff ℝ 1 F := hF.of_le one_le_two
  have hF_diff : Differentiable ℝ F := hF1.differentiable one_ne_zero
  have hρ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < ρ + s * ξ_ρ := by
    have hcont : Continuous (fun s : ℝ ↦ ρ + s * ξ_ρ) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hρ))
  -- First derivative formula along the ray `s ↦ (ρ + s ξ_ρ, z + s ξ_z, w + s ξ_w)`
  have hg1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g
      (ξ_ρ * F ((z + s * ξ_z) / (ρ + s * ξ_ρ), (w + s * ξ_w) / (ρ + s * ξ_ρ)) +
        (ξ_z - ((z + s * ξ_z) / (ρ + s * ξ_ρ)) * ξ_ρ) *
          partialOmega F ((z + s * ξ_z) / (ρ + s * ξ_ρ)) ((w + s * ξ_w) / (ρ + s * ξ_ρ)) +
        (ξ_w - ((w + s * ξ_w) / (ρ + s * ξ_ρ)) * ξ_ρ) *
          partialH F ((z + s * ξ_z) / (ρ + s * ξ_ρ)) ((w + s * ξ_w) / (ρ + s * ξ_ρ))) s := by
    filter_upwards [hρ_ev] with s hs
    have hsne : ρ + s * ξ_ρ ≠ 0 := hs.ne'
    have hsne' : ξ_ρ * s + ρ ≠ 0 := by linarith
    have hρs : HasDerivAt (fun τ ↦ ρ + τ * ξ_ρ) ξ_ρ s :=
      ((hasDerivAt_const s ρ).add ((hasDerivAt_id s).mul_const ξ_ρ)).congr_deriv (by ring)
    have hzs : HasDerivAt (fun τ ↦ z + τ * ξ_z) ξ_z s :=
      ((hasDerivAt_const s z).add ((hasDerivAt_id s).mul_const ξ_z)).congr_deriv (by ring)
    have hws : HasDerivAt (fun τ ↦ w + τ * ξ_w) ξ_w s :=
      ((hasDerivAt_const s w).add ((hasDerivAt_id s).mul_const ξ_w)).congr_deriv (by ring)
    have hωs : HasDerivAt (fun τ ↦ (z + τ * ξ_z) / (ρ + τ * ξ_ρ))
        ((ξ_z * (ρ + s * ξ_ρ) - (z + s * ξ_z) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2) s :=
      hzs.div hρs hsne
    have hhs : HasDerivAt (fun τ ↦ (w + τ * ξ_w) / (ρ + τ * ξ_ρ))
        ((ξ_w * (ρ + s * ξ_ρ) - (w + s * ξ_w) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2) s :=
      hws.div hρs hsne
    set p : ℝ × ℝ := ((z + s * ξ_z) / (ρ + s * ξ_ρ), (w + s * ξ_w) / (ρ + s * ξ_ρ))
    have hFs : HasDerivAt (fun τ ↦ F ((z + τ * ξ_z) / (ρ + τ * ξ_ρ), (w + τ * ξ_w) / (ρ + τ * ξ_ρ)))
        ((fderiv ℝ F p)
          ((ξ_z * (ρ + s * ξ_ρ) - (z + s * ξ_z) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2,
           (ξ_w * (ρ + s * ξ_ρ) - (w + s * ξ_w) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2)) s :=
      (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt s (hωs.prodMk hhs)
    have hmul := hρs.mul hFs
    have hp1 : HasDerivAt (fun u ↦ F (u, p.2)) ((fderiv ℝ F p) (1, 0)) p.1 :=
      (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hp2 : HasDerivAt (fun v ↦ F (p.1, v)) ((fderiv ℝ F p) (0, 1)) p.2 :=
      (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hlin : ∀ a b : ℝ, (fderiv ℝ F p) (a, b) =
        a * partialOmega F p.1 p.2 + b * partialH F p.1 p.2 := by
      intro a b
      have hvec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        partialOmega, partialH, hp1.deriv, hp2.deriv]
    refine hmul.congr_deriv ?_
    rw [hlin]
    dsimp only [p]
    have hc_om : (ρ + s * ξ_ρ) *
        ((ξ_z * (ρ + s * ξ_ρ) - (z + s * ξ_z) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2) =
        ξ_z - (z + s * ξ_z) / (ρ + s * ξ_ρ) * ξ_ρ := by
      field_simp [hsne]
    have hc_h : (ρ + s * ξ_ρ) *
        ((ξ_w * (ρ + s * ξ_ρ) - (w + s * ξ_w) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2) =
        ξ_w - (w + s * ξ_w) / (ρ + s * ξ_ρ) * ξ_ρ := by
      field_simp [hsne]
    linarith [mul_add (ρ + s * ξ_ρ)
      ((ξ_z * (ρ + s * ξ_ρ) - (z + s * ξ_z) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2 *
        partialOmega F p.1 p.2)
      ((ξ_w * (ρ + s * ξ_ρ) - (w + s * ξ_w) * ξ_ρ) / (ρ + s * ξ_ρ) ^ 2 *
        partialH F p.1 p.2),
      congrArg (· * partialOmega F p.1 p.2) hc_om,
      congrArg (· * partialH F p.1 p.2) hc_h]
  have hsymm := hF.contDiffAt.isSymmSndFDerivAt (x := (ω, h)) (by norm_num)
  have hF_ω_c1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) = fun q ↦ fderiv ℝ F q (1, 0) := by
      ext q
      have hd : HasDerivAt (fun u ↦ F (u, q.2)) (fderiv ℝ F q (1, 0)) q.1 :=
        (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt q.1
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      exact hd.deriv
    rw [heq]
    exact (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hF_h_c1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) = fun q ↦ fderiv ℝ F q (0, 1) := by
      ext q
      have hd : HasDerivAt (fun v ↦ F (q.1, v)) (fderiv ℝ F q (0, 1)) q.2 :=
        (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      exact hd.deriv
    rw [heq]
    exact (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have h_mixed_eq : deriv (fun v ↦ partialOmega F ω v) h = F_ωh := by
    have hd1 : HasDerivAt (fun v ↦ partialOmega F ω v)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) (ω, h) (0, 1)) h :=
      ((hF_ω_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt h
        ((hasDerivAt_const h ω).prodMk (hasDerivAt_id h))
    have hd2 : HasDerivAt (fun u ↦ partialH F u h)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) (ω, h) (1, 0)) ω :=
      ((hF_h_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt ω
        ((hasDerivAt_id ω).prodMk (hasDerivAt_const ω h))
    have h1 : fderiv ℝ (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) (ω, h) (0, 1) =
        fderiv ℝ (fderiv ℝ F) (ω, h) (0, 1) (1, 0) := by
      have heq : (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) = fun q ↦ fderiv ℝ F q (1, 0) := by
        ext q
        exact ((hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt q.1
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
      have hclm := (((hF.fderiv_right (m := 1) le_rfl).differentiable
        one_ne_zero).differentiableAt.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (ω, h))).fderiv
      rw [heq, hclm]
      simp
    have h2 : fderiv ℝ (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) (ω, h) (1, 0) =
        fderiv ℝ (fderiv ℝ F) (ω, h) (1, 0) (0, 1) := by
      have heq : (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) = fun q ↦ fderiv ℝ F q (0, 1) := by
        ext q
        exact ((hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
      have hclm := (((hF.fderiv_right (m := 1) le_rfl).differentiable
        one_ne_zero).differentiableAt.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (ω, h))).fderiv
      rw [heq, hclm]
      simp
    dsimp [F_ωh]
    rw [hd1.deriv, hd2.deriv, h1, h2, hsymm.eq]
  have hρ0 : HasDerivAt (fun τ ↦ ρ + τ * ξ_ρ) ξ_ρ 0 :=
    ((hasDerivAt_const (0 : ℝ) ρ).add ((hasDerivAt_id (0 : ℝ)).mul_const ξ_ρ)).congr_deriv
      (by ring)
  have hz0 : HasDerivAt (fun τ ↦ z + τ * ξ_z) ξ_z 0 :=
    ((hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).mul_const ξ_z)).congr_deriv
      (by ring)
  have hw0 : HasDerivAt (fun τ ↦ w + τ * ξ_w) ξ_w 0 :=
    ((hasDerivAt_const (0 : ℝ) w).add ((hasDerivAt_id (0 : ℝ)).mul_const ξ_w)).congr_deriv
      (by ring)
  have hω0 : HasDerivAt (fun τ ↦ (z + τ * ξ_z) / (ρ + τ * ξ_ρ)) ((ξ_z - ω * ξ_ρ) / ρ) 0 := by
    refine (hz0.div hρ0 (by simpa using hρ.ne')).congr_deriv ?_
    simp only [zero_mul, add_zero, ω]
    field_simp [hρ.ne']
  have hh0 : HasDerivAt (fun τ ↦ (w + τ * ξ_w) / (ρ + τ * ξ_ρ)) ((ξ_w - h * ξ_ρ) / ρ) 0 := by
    refine (hw0.div hρ0 (by simpa using hρ.ne')).congr_deriv ?_
    simp only [zero_mul, add_zero, h]
    field_simp [hρ.ne']
  have hF0 : HasDerivAt (fun τ ↦ F ((z + τ * ξ_z) / (ρ + τ * ξ_ρ), (w + τ * ξ_w) / (ρ + τ * ξ_ρ)))
      (((ξ_z - ω * ξ_ρ) / ρ) * partialOmega F ω h + ((ξ_w - h * ξ_ρ) / ρ) * partialH F ω h) 0 := by
    have hd := (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 (hω0.prodMk hh0)
    refine hd.congr_deriv ?_
    simp only [zero_mul, add_zero, ω, h]
    have hvec : ((ξ_z - z / ρ * ξ_ρ) / ρ, (ξ_w - w / ρ * ξ_ρ) / ρ) =
        ((ξ_z - z / ρ * ξ_ρ) / ρ) • ((1 : ℝ), (0 : ℝ)) +
          ((ξ_w - w / ρ * ξ_ρ) / ρ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hp1 : HasDerivAt (fun u ↦ F (u, w / ρ)) (fderiv ℝ F (z / ρ, w / ρ) (1, 0)) (z / ρ) :=
      (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt (z / ρ)
        ((hasDerivAt_id (z / ρ)).prodMk (hasDerivAt_const (z / ρ) (w / ρ)))
    have hp2 : HasDerivAt (fun v ↦ F (z / ρ, v)) (fderiv ℝ F (z / ρ, w / ρ) (0, 1)) (w / ρ) :=
      (hF_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt (w / ρ)
        ((hasDerivAt_const (w / ρ) (z / ρ)).prodMk (hasDerivAt_id (w / ρ)))
    rw [partialOmega, partialH, hp1.deriv, hp2.deriv]
  have hFω0 : HasDerivAt
      (fun τ ↦ partialOmega F ((z + τ * ξ_z) / (ρ + τ * ξ_ρ)) ((w + τ * ξ_w) / (ρ + τ * ξ_ρ)))
      (((ξ_z - ω * ξ_ρ) / ρ) * F_ωω + ((ξ_w - h * ξ_ρ) / ρ) * F_ωh) 0 := by
    have hd := ((hF_ω_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
      (hω0.prodMk hh0)
    refine hd.congr_deriv ?_
    simp only [zero_mul, add_zero, ω, h]
    have hvec : ((ξ_z - z / ρ * ξ_ρ) / ρ, (ξ_w - w / ρ * ξ_ρ) / ρ) =
        ((ξ_z - z / ρ * ξ_ρ) / ρ) • ((1 : ℝ), (0 : ℝ)) +
          ((ξ_w - w / ρ * ξ_ρ) / ρ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hp1 : HasDerivAt (fun u ↦ partialOmega F u (w / ρ))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) (z / ρ, w / ρ) (1, 0)) (z / ρ) :=
      ((hF_ω_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt (z / ρ)
        ((hasDerivAt_id (z / ρ)).prodMk (hasDerivAt_const (z / ρ) (w / ρ)))
    have hp2 : HasDerivAt (fun v ↦ partialOmega F (z / ρ) v)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialOmega F q.1 q.2) (z / ρ, w / ρ) (0, 1)) (w / ρ) :=
      ((hF_ω_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt (w / ρ)
        ((hasDerivAt_const (w / ρ) (z / ρ)).prodMk (hasDerivAt_id (w / ρ)))
    rw [← hp1.deriv, ← hp2.deriv]
    dsimp [F_ωω, ω, h]
    rw [h_mixed_eq]
  have hFh0 : HasDerivAt
      (fun τ ↦ partialH F ((z + τ * ξ_z) / (ρ + τ * ξ_ρ)) ((w + τ * ξ_w) / (ρ + τ * ξ_ρ)))
      (((ξ_z - ω * ξ_ρ) / ρ) * F_ωh + ((ξ_w - h * ξ_ρ) / ρ) * F_hh) 0 := by
    have hd := ((hF_h_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
      (hω0.prodMk hh0)
    refine hd.congr_deriv ?_
    simp only [zero_mul, add_zero, ω, h]
    have hvec : ((ξ_z - z / ρ * ξ_ρ) / ρ, (ξ_w - w / ρ * ξ_ρ) / ρ) =
        ((ξ_z - z / ρ * ξ_ρ) / ρ) • ((1 : ℝ), (0 : ℝ)) +
          ((ξ_w - w / ρ * ξ_ρ) / ρ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hp1 : HasDerivAt (fun u ↦ partialH F u (w / ρ))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) (z / ρ, w / ρ) (1, 0)) (z / ρ) :=
      ((hF_h_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt (z / ρ)
        ((hasDerivAt_id (z / ρ)).prodMk (hasDerivAt_const (z / ρ) (w / ρ)))
    have hp2 : HasDerivAt (fun v ↦ partialH F (z / ρ) v)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ partialH F q.1 q.2) (z / ρ, w / ρ) (0, 1)) (w / ρ) :=
      ((hF_h_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt (w / ρ)
        ((hasDerivAt_const (w / ρ) (z / ρ)).prodMk (hasDerivAt_id (w / ρ)))
    rw [← hp1.deriv, ← hp2.deriv]
  have hc1 : HasDerivAt (fun τ ↦ ξ_z - ((z + τ * ξ_z) / (ρ + τ * ξ_ρ)) * ξ_ρ)
      (-(((ξ_z - ω * ξ_ρ) / ρ) * ξ_ρ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) ξ_z).sub (hω0.mul_const ξ_ρ)).congr_deriv (by ring)
  have hc2 : HasDerivAt (fun τ ↦ ξ_w - ((w + τ * ξ_w) / (ρ + τ * ξ_ρ)) * ξ_ρ)
      (-(((ξ_w - h * ξ_ρ) / ρ) * ξ_ρ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) ξ_w).sub (hh0.mul_const ξ_ρ)).congr_deriv (by ring)
  have htot := ((hF0.const_mul ξ_ρ).add (hc1.mul hFω0)).add (hc2.mul hFh0)
  have hev_dg : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s ↦
      ξ_ρ * F ((z + s * ξ_z) / (ρ + s * ξ_ρ), (w + s * ξ_w) / (ρ + s * ξ_ρ)) +
        (ξ_z - ((z + s * ξ_z) / (ρ + s * ξ_ρ)) * ξ_ρ) *
          partialOmega F ((z + s * ξ_z) / (ρ + s * ξ_ρ)) ((w + s * ξ_w) / (ρ + s * ξ_ρ)) +
        (ξ_w - ((w + s * ξ_w) / (ρ + s * ξ_ρ)) * ξ_ρ) *
          partialH F ((z + s * ξ_z) / (ρ + s * ξ_ρ)) ((w + s * ξ_w) / (ρ + s * ξ_ρ)) :=
    hg1.mono fun s hs ↦ hs.deriv
  refine ⟨(htot.congr_of_eventuallyEq hev_dg).congr_deriv ?_, ?_⟩
  · simp only [zero_mul, add_zero, ω, h]
    field_simp [hρ.ne']
    ring
  · intro hωω hhh hdet
    refine mul_nonneg (one_div_nonneg.mpr hρ.le) ?_
    set u := ξ_z - ω * ξ_ρ
    set v := ξ_w - h * ξ_ρ
    by_cases h0 : F_ωω = 0
    · have hwh0 : F_ωh = 0 := by nlinarith
      rw [h0, hwh0]
      nlinarith [sq_nonneg v]
    · have hpos : 0 < F_ωω := lt_of_le_of_ne hωω (Ne.symm h0)
      have hsq : F_ωω * (F_ωω * u ^ 2 + 2 * F_ωh * u * v + F_hh * v ^ 2) =
          (F_ωω * u + F_ωh * v) ^ 2 + (F_ωω * F_hh - F_ωh ^ 2) * v ^ 2 := by ring
      have hrhs : 0 ≤ (F_ωω * u + F_ωh * v) ^ 2 + (F_ωω * F_hh - F_ωh ^ 2) * v ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
      nlinarith

/-- **Theorem 3.4(iii) (`\label{LemmaEntropy}`, Canonical entropy specializations)**:
For $\rho > 0$:
1. $F(\omega, h) = \widetilde{F}(\omega)$ yields $\eta(\rho, z, w) = \rho \widetilde{F}(z / \rho)$;
2. $F(\omega, h) = \widetilde{F}(h)$ yields $\eta(\rho, z, w) = \rho \widetilde{F}(w / \rho)$;
3. The kinetic entropy ansatz $F(\omega, h) = \frac{1}{2}\omega^2 + E(h)$ yields
   $\eta(\rho, z, w) = \frac{z^2}{2\rho} + \rho E(w / \rho)$. -/
theorem lemmaEntropy_specializations {Ftilde E : ℝ → ℝ} {ρ z w : ℝ} (hρ : ρ ≠ 0) :
    piuEntropy (fun q ↦ Ftilde q.1) ρ z w = ρ * Ftilde (z / ρ) ∧
      piuEntropy (fun q ↦ Ftilde q.2) ρ z w = ρ * Ftilde (w / ρ) ∧
      piuEntropy (fun q ↦ q.1 ^ 2 / 2 + E q.2) ρ z w =
        z ^ 2 / (2 * ρ) + ρ * E (w / ρ) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [piuEntropy_apply]
  field_simp [hρ]

end EntropyPairs

end Papers.arxiv_2609_15934

end

end
