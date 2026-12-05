module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.EulerClosureWitness
public import Papers.arxiv_2608_10612.GibbsLimit
public import Papers.arxiv_2608_10612.CorrelationCluster

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral

/-!
# Hydrodynamic Equations, Virial Equation of State, and Thermodynamic Entropy

Formalization of Section 8 (`\label{sectioneuler}`, equations `(8.1a)`–`(8.9)`, Lemma
`\label{lem:isotropy}`, the entropy transport law `S_t + ∑_α ū^α S_{x^α} = 0`, and the limiting
bilateral bounds on `C(ρ, b)`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics:
A Modern Exposition* (`arXiv:2608.10612v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».equilibriumStressTau1`,
  `Papers.«arxiv-2608.10612».equilibriumStressTau1_gibbsLocalPhi`: kinetic stress tensor `τ₁^{αβ}`
  in `(8.1b)` and Lemma `\label{lem:isotropy}` (`τ₁^{αβ} = (ρ / (2 A)) δ^{αβ}`).
* `Papers.«arxiv-2608.10612».equilibriumVirialStress`,
  `Papers.«arxiv-2608.10612».equilibriumVirialStress_gibbsLocalPhi`,
  `Papers.«arxiv-2608.10612».printed_F1_integrand_eq_zero`,
  `Papers.«arxiv-2608.10612».equilibriumEnergyFluxOmega1`,
  `Papers.«arxiv-2608.10612».equilibriumEnergyFluxOmega1_gibbsLocalPhi`: isotropic virial stress
  and kinetic energy flux `ω₁^α = (ρ / (2 A)) ū^α` in `(8.1b)`–`(8.1c)`.
* `Papers.«arxiv-2608.10612».euler_jet_conservative_iff_advective`,
  `Papers.«arxiv-2608.10612».euler_conservative_iff_advective`: exact equivalence between the
  conservative Euler system `(8.2)` and the advective Euler system `(8.3)`.
* `Papers.«arxiv-2608.10612».gibbsSpecificInternalEnergy`,
  `Papers.«arxiv-2608.10612».gibbs_mean_energy_eq`,
  `Papers.«arxiv-2608.10612».gibbsSpecificInternalEnergy_eq_three_div_four_B`,
  `Papers.«arxiv-2608.10612».errata_8_4_kinetic_temp_discrepancy`,
  `Papers.«arxiv-2608.10612».gibbsPressureEOS`,
  `Papers.«arxiv-2608.10612».closedPressureEOS`,
  `Papers.«arxiv-2608.10612».gibbsPressureEOS_eq_closedPressureEOS`,
  `Papers.«arxiv-2608.10612».closedPressureEOS_idealGas`: specific internal energy `(8.4)`,
  virial pressure `(8.5)`, density-derivative closure `(8.6)` -> `(8.7)`, and ideal-gas limit.
* `Papers.«arxiv-2608.10612».morreyEntropy`,
  `Papers.«arxiv-2608.10612».morrey_differential_identity_8_8`,
  `Papers.«arxiv-2608.10612».hasFDerivAt_morreyEntropy`,
  `Papers.«arxiv-2608.10612».morreyEntropy_transport_eq_zero`,
  `Papers.«arxiv-2608.10612».C_limit_bilateral_bounds`: exact first-law differential `(8.8)`,
  specific entropy `(8.9)`, conservation of entropy along `C¹` Euler flows, and bilateral bounds
  `1 - (2 / 3) φ(h) ≤ C(ρ, b) ≤ 1 + (2 / 3) K L b` with `0 < C(ρ, b)` for `h ≤ 1`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 8, lines 2853–3016):
  - `(8.1a)`–`(8.1c)` and Lemma `\label{lem:isotropy}`: `equilibriumStressTau1` through
    `equilibriumEnergyFluxOmega1_gibbsLocalPhi`.
  - `(8.2)`–`(8.3)`: `euler_jet_conservative_iff_advective`, `euler_conservative_iff_advective`.
  - `(8.4)`–`(8.7)`: `gibbsSpecificInternalEnergy` through `closedPressureEOS_idealGas`.
  - `(8.8)`–`(8.9)`, entropy transport, and `C` bounds: `morreyEntropy` through
    `C_limit_bilateral_bounds`.

## Formalization notes

* Equation `(8.1b)` (lines 2878–2881) omits the virial factor `ξ₁^α` and spatial index `α` on
  `∂_x φ₂` (without `ξ₁^α`, the radial integral vanishes by `printed_F1_integrand_eq_zero`,
  whereas line 2911 confirms the rank-2 virial integrand `ξ^α ξ^β / |ξ|`).
* Equation `(8.4)` (line 2952) prints `3 / (4 B)` in place of the true kinetic specific internal
  energy `3 / (4 A)` of `gibbsLocalPhi`, while line 2957 simultaneously sets `B = 3 / (4 ε)` (the
  total specific internal energy relation); see `errata_8_4_kinetic_temp_discrepancy`,
  `gibbsSpecificInternalEnergy_eq_three_div_four_B`, and `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open CompressibleEuler Filter Finset Function MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3HE : SigmaFinite (volume : Measure Space3) := inferInstance

local instance instSigmaFiniteFin1Space3HE :
    SigmaFinite (volume : Measure (Fin 1 → Space3)) := inferInstance

/-! ### 1. Limiting Equilibrium Flux Tensors `(8.1a)`–`(8.1c)` and Lemma `\label{lem:isotropy}` -/

/-- Limiting kinetic momentum-flux stress tensor `τ₁^{αβ}` in `(8.1b)`. -/
def equilibriumStressTau1 (φ₁ : Space3 → ℝ) (ubar : Space3) (α β : Fin 3) : ℝ :=
  ∫ u : Space3, (u α - ubar α) * (u β - ubar β) * φ₁ u

theorem equilibriumStressTau1_def (φ₁ : Space3 → ℝ) (ubar : Space3) (α β : Fin 3) :
    equilibriumStressTau1 φ₁ ubar α β =
      ∫ u : Space3, (u α - ubar α) * (u β - ubar β) * φ₁ u := by
  unfold equilibriumStressTau1; rfl

/-- Lemma `\label{lem:isotropy}` (Isotropy of the equilibrium stress, lines 2893–2908): for the
local Gibbs one-particle distribution `φ₁(u) = ρ (A / π)^{3/2} exp(-A ‖u - ubar‖²)` with `g₁ ≡ 1`
and `0 < A`, `τ₁^{αβ} = (ρ / (2 A)) δ^{αβ}`. -/
theorem equilibriumStressTau1_gibbsLocalPhi (K : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ) {A : ℝ} (hA : 0 < A)
    (ubar : Space3) (α β : Fin 3) :
    equilibriumStressTau1
        (fun u ↦ gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0) ubar α β =
      if α = β then ρ / (2 * A) else 0 := by
  rw [equilibriumStressTau1_def]
  have heq : (fun u : Space3 ↦ (u α - ubar α) * (u β - ubar β) *
        gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0) =
      fun u ↦ ρ * ((u α - ubar α) * (u β - ubar β) * maxwellianVelDensity A ubar u) := by
    ext u
    rw [gibbsLocalPhi_zero, maxwellianVelDensity_def, mul_one]
    ring
  rw [heq, integral_const_mul, integral_centered_sq_maxwellianVelDensity hA ubar α β]
  by_cases hαβ : α = β <;> simp [hαβ, div_eq_mul_inv]

/-- Without the rank-2 virial tensor factor `ξ₁^α`, the printed `F₁^β` integrand in `(8.1b)`
(lines 2879–2881) vanishes identically on every radial two-particle correlation `g_rad ‖ξ‖` by odd
reflection symmetry. -/
theorem printed_F1_integrand_eq_zero (K A : ℝ) (Φ Φ' g_rad : ℝ → ℝ) (β : Fin 3) :
    ∫ ξ : Space3, Φ' ‖ξ‖ * (ξ β / ‖ξ‖) * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖ = 0 := by
  let F : Space3 → ℝ :=
    fun ξ ↦ Φ' ‖ξ‖ * (ξ β / ‖ξ‖) * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖
  have hneg : ∀ ξ : Space3, F (-ξ) = -F ξ := fun ξ ↦ by
    dsimp only [F]
    rw [norm_neg, PiLp.neg_apply]
    ring
  have h1 := integral_neg_eq_self F volume
  have h2 : ∫ ξ, F (-ξ) = -∫ ξ, F ξ := by simp_rw [hneg]; exact integral_neg F
  change ∫ ξ, F ξ = 0
  linarith

/-- Limiting rank-2 virial stress tensor `(K / (2 D)) ∫ Φ'(‖ξ₁‖) (ξ₁^α ξ₁^β / ‖ξ₁‖) φ₂ du dξ₁ dv₁`
whose negative spatial divergence gives the repaired interaction force `F₁^β` in `(8.1b)` (cf. line
2911). -/
def equilibriumVirialStress (K D : ℝ) (Φ' : ℝ → ℝ)
    (φ₂ : Space3 → (Fin 1 → Space3) → (Fin 1 → Space3) → ℝ) (α β : Fin 3) : ℝ :=
  (K / (2 * D)) * ∫ u : Space3, ∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3,
    Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) * φ₂ u ξ₁ v₁

theorem equilibriumVirialStress_def (K D : ℝ) (Φ' : ℝ → ℝ)
    (φ₂ : Space3 → (Fin 1 → Space3) → (Fin 1 → Space3) → ℝ) (α β : Fin 3) :
    equilibriumVirialStress K D Φ' φ₂ α β =
      (K / (2 * D)) * ∫ u : Space3, ∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3,
        Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) * φ₂ u ξ₁ v₁ := by
  unfold equilibriumVirialStress; rfl

private lemma integral_fin1_maxwellian_shift {A : ℝ} (hA : 0 < A) (ubar u : Space3) :
    ∫ v₁ : Fin 1 → Space3,
      (A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2) = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Space3) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  rw [show (fun v₁ : Fin 1 → Space3 ↦
        (A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2)) =
      fun v₁ ↦ maxwellianVelDensity A ubar
        (u + MeasurableEquiv.funUnique (Fin 1) Space3 v₁) from
      funext fun v₁ ↦ by simp [maxwellianVelDensity_def],
    hmp.integral_comp' (g := fun w : Space3 ↦ maxwellianVelDensity A ubar (u + w)),
    integral_add_left_eq_self (fun w ↦ maxwellianVelDensity A ubar w) u,
    integral_maxwellianVelDensity hA ubar]

private lemma gibbsLocalPhi_one_factor {A : ℝ} (hA : 0 < A) (K : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ)
    (ubar u : Space3) (g₂ : (Fin 1 → Space3) → ℝ) (ξ₁ v₁ : Fin 1 → Space3) :
    gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁ =
      ρ ^ 2 * maxwellianVelDensity A ubar u *
        (Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁) *
        ((A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2)) := by
  rw [gibbsLocalPhi_one, maxwellianVelDensity_def]
  have hrpow : (A / Real.pi) ^ (3 : ℝ) =
      (A / Real.pi) ^ (3 / 2 : ℝ) * (A / Real.pi) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (div_pos hA Real.pi_pos)]
    norm_num
  have hexp : Real.exp (-A * (‖u - ubar‖ ^ 2 + ‖u + v₁ 0 - ubar‖ ^ 2 + 2 * K * Φ ‖ξ₁ 0‖)) =
      Real.exp (-A * ‖u - ubar‖ ^ 2) * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) *
        Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hrpow, hexp]; ring

/-- Isotropy of the equilibrium virial stress on `gibbsLocalPhi` (`m = 1`, radial `g_rad ‖ξ₁ 0‖`):
integrating over velocities `(u, v₁)` and relative displacement `ξ₁` yields
`(K ρ² / (6 D)) δ^{αβ} ∫ ‖ξ‖ Φ'(‖ξ‖) exp(-2 K A Φ(‖ξ‖)) g_rad(‖ξ‖) dξ`. -/
theorem equilibriumVirialStress_gibbsLocalPhi (K D : ℝ) {Φ Φ' g_rad : ℝ → ℝ} (ρ : ℝ) {A : ℝ}
    (hA : 0 < A) (ubar : Space3)
    (hint : Integrable
      (fun ξ : Space3 ↦ ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖))
    (α β : Fin 3) :
    equilibriumVirialStress K D Φ'
        (gibbsLocalPhi K Φ ρ A ubar (fun ξ₁ ↦ g_rad ‖ξ₁ 0‖)) α β =
      if α = β then
        (K * ρ ^ 2 / (6 * D)) *
          ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖
      else 0 := by
  rw [equilibriumVirialStress_def]
  have hv_int : ∀ (u : Space3) (ξ₁ : Fin 1 → Space3),
      ∫ v₁ : Fin 1 → Space3,
        Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
          gibbsLocalPhi K Φ ρ A ubar (fun ξ' ↦ g_rad ‖ξ' 0‖) u ξ₁ v₁ =
      (ρ ^ 2 * maxwellianVelDensity A ubar u) *
        (Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
          Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g_rad ‖ξ₁ 0‖) := fun u ξ₁ ↦ by
    have hf : (fun v₁ : Fin 1 → Space3 ↦
          Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
            gibbsLocalPhi K Φ ρ A ubar (fun ξ' ↦ g_rad ‖ξ' 0‖) u ξ₁ v₁) =
        fun v₁ ↦ ((ρ ^ 2 * maxwellianVelDensity A ubar u) *
          (Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
            Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g_rad ‖ξ₁ 0‖)) *
          ((A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2)) :=
      funext fun v₁ ↦ by rw [gibbsLocalPhi_one_factor hA]; ring
    rw [hf, integral_const_mul, integral_fin1_maxwellian_shift hA ubar u, mul_one]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Space3) volume volume :=
    volume_preserving_funUnique (Fin 1) Space3
  let H : ℝ → ℝ := fun r ↦ (Φ' r / r) * Real.exp (-2 * K * A * Φ r) * g_rad r
  have hH_norm : (fun ξ : Space3 ↦ ‖ξ‖ ^ 2 * H ‖ξ‖) =
      fun ξ ↦ ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖ := by
    ext ξ; dsimp only [H]
    rcases eq_or_ne ‖ξ‖ 0 with hn | hn
    · simp [hn]
    · field_simp [hn]
  have hξ_int : ∫ ξ₁ : Fin 1 → Space3,
      Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
        Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g_rad ‖ξ₁ 0‖ =
      if α = β then
        (1 / 3 : ℝ) * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖
      else 0 := by
    rw [show (fun ξ₁ : Fin 1 → Space3 ↦
          Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
            Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g_rad ‖ξ₁ 0‖) =
        fun ξ₁ ↦ (MeasurableEquiv.funUnique (Fin 1) Space3 ξ₁) α *
          (MeasurableEquiv.funUnique (Fin 1) Space3 ξ₁) β *
          H ‖MeasurableEquiv.funUnique (Fin 1) Space3 ξ₁‖ from
      funext fun ξ₁ ↦ by
        dsimp only [H]
        simp only [MeasurableEquiv.funUnique_apply]
        rw [show (default : Fin 1) = 0 from rfl]
        ring,
      hmp.integral_comp' (g := fun ξ : Space3 ↦ ξ α * ξ β * H ‖ξ‖)]
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte]
      have hd := integral_coord_sq_mul_radial α (hH_norm ▸ hint)
      simp_rw [← sq] at hd ⊢
      rw [hd, hH_norm]
    · simp only [hαβ, ↓reduceIte, integral_coord_mul_radial_eq_zero hαβ H]
  have hu_step : ∀ u : Space3,
      (∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3,
        Φ' ‖ξ₁ 0‖ * (ξ₁ 0 α * ξ₁ 0 β / ‖ξ₁ 0‖) *
          gibbsLocalPhi K Φ ρ A ubar (fun ξ' ↦ g_rad ‖ξ' 0‖) u ξ₁ v₁) =
      (ρ ^ 2 * maxwellianVelDensity A ubar u) *
        (if α = β then
          (1 / 3 : ℝ) * ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖
        else 0) := fun u ↦ by
    simp_rw [hv_int u, integral_const_mul, hξ_int]
  simp_rw [hu_step]
  rw [integral_mul_const, integral_const_mul, integral_maxwellianVelDensity hA ubar, mul_one]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]; ring
  · simp [hαβ]

/-- Limiting energy-flux vector `ω₁^α` in `(8.1c)` (lines 2884–2888). -/
def equilibriumEnergyFluxOmega1 (K D : ℝ) (Φ : ℝ → ℝ) (φ₁ : Space3 → ℝ)
    (φ₂ : Space3 → (Fin 1 → Space3) → (Fin 1 → Space3) → ℝ) (ubar : Space3) (α : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : Space3, (u α - ubar α) *
    (‖u‖ ^ 2 * φ₁ u +
      (K / D) * ∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * φ₂ u ξ₁ v₁)

theorem equilibriumEnergyFluxOmega1_def (K D : ℝ) (Φ : ℝ → ℝ) (φ₁ : Space3 → ℝ)
    (φ₂ : Space3 → (Fin 1 → Space3) → (Fin 1 → Space3) → ℝ) (ubar : Space3) (α : Fin 3) :
    equilibriumEnergyFluxOmega1 K D Φ φ₁ φ₂ ubar α =
      (1 / 2 : ℝ) * ∫ u : Space3, (u α - ubar α) *
        (‖u‖ ^ 2 * φ₁ u +
          (K / D) * ∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * φ₂ u ξ₁ v₁) := by
  unfold equilibriumEnergyFluxOmega1; rfl

/-- Evaluation of `ω₁^α` on `gibbsLocalPhi`: the interaction integral inside `ω₁^α` factors out
of `u - ubar` and integrates to `0`, while the kinetic part evaluates to `(ρ / (2 A)) ubar α`. -/
theorem equilibriumEnergyFluxOmega1_gibbsLocalPhi (K D : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ) {A : ℝ}
    (hA : 0 < A) (ubar : Space3) (g₂ : (Fin 1 → Space3) → ℝ) (α : Fin 3) :
    equilibriumEnergyFluxOmega1 K D Φ
        (fun u ↦ gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0)
        (gibbsLocalPhi K Φ ρ A ubar g₂) ubar α =
      (ρ / (2 * A)) * ubar α := by
  rw [equilibriumEnergyFluxOmega1_def]
  let I_pot : ℝ := ∫ ξ₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * (Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁)
  have hinner : ∀ u : Space3,
      ∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3,
        Φ ‖ξ₁ 0‖ * gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁ =
      (ρ ^ 2 * I_pot) * maxwellianVelDensity A ubar u := fun u ↦ by
    have hv : ∀ ξ₁ : Fin 1 → Space3,
        ∫ v₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁ =
        (ρ ^ 2 * maxwellianVelDensity A ubar u) *
          (Φ ‖ξ₁ 0‖ * (Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁)) := fun ξ₁ ↦ by
      have hf : (fun v₁ : Fin 1 → Space3 ↦ Φ ‖ξ₁ 0‖ * gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁) =
          fun v₁ ↦ ((ρ ^ 2 * maxwellianVelDensity A ubar u) *
            (Φ ‖ξ₁ 0‖ * (Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁))) *
            ((A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2)) :=
        funext fun v₁ ↦ by rw [gibbsLocalPhi_one_factor hA]; ring
      rw [hf, integral_const_mul, integral_fin1_maxwellian_shift hA ubar u, mul_one]
    simp_rw [hv, integral_const_mul]; dsimp only [I_pot]; ring
  simp_rw [hinner]
  have hφ1 : ∀ u : Space3,
      gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0 =
        ρ * maxwellianVelDensity A ubar u := fun u ↦ by
    rw [gibbsLocalPhi_zero, maxwellianVelDensity_def, mul_one]; ring
  simp_rw [hφ1]
  have hi_u3 : Integrable (fun u : Space3 ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 * u α * maxwellianVelDensity A ubar u) := by
    have hbd : ∀ u : Space3, |(1 / 2 : ℝ) * ‖u‖ ^ 2 * u α| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 3 := fun u ↦ by
      have hc : |u α| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u α
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg ‖u‖), show ‖u‖ ^ 2 * ‖u‖ = ‖u‖ ^ 3 by ring]
    refine ((integrable_norm_pow_mul_maxwellianVelDensity hA ubar 3).const_mul (1 / 2 : ℝ)).mono'
      (((continuous_const.mul (continuous_norm.pow 2)).mul
        (EuclideanSpace.proj α).continuous).mul
          (continuous_maxwellianVelDensity A ubar)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hM := maxwellianVelDensity_nonneg hA.le ubar u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact (mul_le_mul_of_nonneg_right (hbd u) hM).trans_eq (by ring)
  have hi_u2 : Integrable (fun u : Space3 ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 * maxwellianVelDensity A ubar u) :=
    ((integrable_norm_pow_mul_maxwellianVelDensity hA ubar 2).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun _ ↦ by ring)
  have hi_u1 : Integrable (fun u : Space3 ↦ u α * maxwellianVelDensity A ubar u) := by
    refine ((integrable_maxwellianVelDensity hA ubar).add
        (integrable_norm_pow_mul_maxwellianVelDensity hA ubar 2)).mono'
      ((EuclideanSpace.proj α).continuous.mul
        (continuous_maxwellianVelDensity A ubar)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hM := maxwellianVelDensity_nonneg hA.le ubar u
    have hc : |u α| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u α
    have h12 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact (mul_le_mul_of_nonneg_right (hc.trans h12) hM).trans_eq
      (by dsimp only [Pi.add_apply]; ring)
  have hi_u0 := integrable_maxwellianVelDensity hA ubar
  let c_p : ℝ := (1 / 2 : ℝ) * (K / D) * (ρ ^ 2 * I_pot)
  have hint_eval : ∫ u : Space3, (u α - ubar α) *
        (‖u‖ ^ 2 * (ρ * maxwellianVelDensity A ubar u) +
          K / D * (ρ ^ 2 * I_pot * maxwellianVelDensity A ubar u)) =
      2 * ρ * ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 * ubar α + 5 / (4 * A) * ubar α) -
        2 * ρ * ubar α * ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 + 3 / (4 * A)) +
        2 * c_p * (ubar α - ubar α * 1) := by
    have hsplit : (fun u : Space3 ↦ (u α - ubar α) *
          (‖u‖ ^ 2 * (ρ * maxwellianVelDensity A ubar u) +
            K / D * (ρ ^ 2 * I_pot * maxwellianVelDensity A ubar u))) =
        fun u ↦ (2 * ρ * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * u α * maxwellianVelDensity A ubar u) -
          2 * ρ * ubar α * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * maxwellianVelDensity A ubar u)) +
          2 * c_p * (u α * maxwellianVelDensity A ubar u -
            ubar α * maxwellianVelDensity A ubar u) :=
      funext fun u ↦ by dsimp only [c_p]; ring
    have ha : Integrable fun u : Space3 ↦
        2 * ρ * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * u α * maxwellianVelDensity A ubar u) -
          2 * ρ * ubar α * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * maxwellianVelDensity A ubar u) :=
      (hi_u3.const_mul (2 * ρ)).sub (hi_u2.const_mul (2 * ρ * ubar α))
    have hb : Integrable fun u : Space3 ↦
        2 * c_p * (u α * maxwellianVelDensity A ubar u -
          ubar α * maxwellianVelDensity A ubar u) :=
      (hi_u1.sub (hi_u0.const_mul (ubar α))).const_mul (2 * c_p)
    have hc1 : Integrable fun u : Space3 ↦
        2 * ρ * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * u α * maxwellianVelDensity A ubar u) :=
      hi_u3.const_mul (2 * ρ)
    have hc2 : Integrable fun u : Space3 ↦
        2 * ρ * ubar α * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * maxwellianVelDensity A ubar u) :=
      hi_u2.const_mul (2 * ρ * ubar α)
    have hc3 : Integrable fun u : Space3 ↦ ubar α * maxwellianVelDensity A ubar u :=
      hi_u0.const_mul (ubar α)
    rw [hsplit, integral_add ha hb, integral_sub hc1 hc2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub hi_u1 hc3, integral_const_mul,
      integral_norm_sq_mul_coord_maxwellianVelDensity hA ubar α,
      integral_norm_sq_mul_maxwellianVelDensity hA ubar,
      integral_coord_mul_maxwellianVelDensity hA ubar α,
      integral_maxwellianVelDensity hA ubar]
    ring
  rw [hint_eval]
  ring

/-! ### 2. Conservative ↔ Advective Compressible Euler Equivalence `(8.2)` ↔ `(8.3)` -/

/-- Exact pointwise jet equivalence between the conservative Euler system `(8.2)` and the
advective Euler system `(8.3)` whenever `ρ ≠ 0` and specific total energy decomposes as
`E = (1 / 2) ∑_β (u β)² + ε`. -/
theorem euler_jet_conservative_iff_advective {ρ : ℝ} (hρ : ρ ≠ 0)
    (ρt ε εt p : ℝ) (u ut gradRho gradEps gradP : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ) :
    let E : ℝ := (1 / 2 : ℝ) * (∑ β : Fin 3, (u β) ^ 2) + ε
    let Et : ℝ := (∑ β : Fin 3, u β * ut β) + εt
    let gradE : Fin 3 → ℝ := fun α ↦ (∑ β : Fin 3, u β * du β α) + gradEps α
    (CompressibleEuler.multiDMassResidual ρ ρt u gradRho du = 0 ∧
      (∀ β : Fin 3, CompressibleEuler.multiDMomentumResidual ρ ρt u ut gradRho gradP du β = 0) ∧
      CompressibleEuler.multiDEnergyResidual ρ E p ρt Et u gradRho gradE gradP du = 0) ↔
    (CompressibleEuler.multiDMassResidual ρ ρt u gradRho du = 0 ∧
      (∀ β : Fin 3, ut β + (∑ α : Fin 3, u α * du β α) = -ρ⁻¹ * gradP β) ∧
      (εt + (∑ α : Fin 3, u α * gradEps α) =
        p * (ρt + ∑ α : Fin 3, u α * gradRho α) / ρ ^ 2)) := by
  intro E Et gradE
  have hmom_id : ∀ β : Fin 3,
      CompressibleEuler.multiDMomentumResidual ρ ρt u ut gradRho gradP du β =
        u β * CompressibleEuler.multiDMassResidual ρ ρt u gradRho du +
          (ρ * (ut β + ∑ α : Fin 3, u α * du β α) + gradP β) := fun β ↦ by
    rw [CompressibleEuler.multiDMomentumResidual_def, CompressibleEuler.multiDMassResidual_def]
    simp_rw [Fin.sum_univ_three]
    ring
  have hene_id :
      CompressibleEuler.multiDEnergyResidual ρ E p ρt Et u gradRho gradE gradP du =
        E * CompressibleEuler.multiDMassResidual ρ ρt u gradRho du +
          (∑ β : Fin 3, u β * (ρ * (ut β + ∑ α : Fin 3, u α * du β α) + gradP β)) +
          (ρ * (εt + ∑ α : Fin 3, u α * gradEps α) + p * ∑ α : Fin 3, du α α) := by
    rw [CompressibleEuler.multiDEnergyResidual_def, CompressibleEuler.multiDMassResidual_def]
    dsimp only [E, Et, gradE]
    simp_rw [Fin.sum_univ_three]
    ring
  have hmom_iff : CompressibleEuler.multiDMassResidual ρ ρt u gradRho du = 0 →
      ∀ β : Fin 3,
        CompressibleEuler.multiDMomentumResidual ρ ρt u ut gradRho gradP du β = 0 ↔
          ut β + (∑ α : Fin 3, u α * du β α) = -ρ⁻¹ * gradP β := fun hmass β ↦ by
    rw [hmom_id β, hmass, mul_zero, zero_add]
    constructor <;> intro h
    · field_simp [hρ]; linarith
    · have h1 : ρ * (ut β + ∑ α : Fin 3, u α * du β α) = -gradP β := by
        rw [h]; field_simp [hρ]
      linarith
  constructor
  · rintro ⟨hmass, hmom, hene⟩
    have hmom_adv : ∀ β : Fin 3, ut β + (∑ α : Fin 3, u α * du β α) = -ρ⁻¹ * gradP β :=
      fun β ↦ (hmom_iff hmass β).mp (hmom β)
    have hmom0 : ∀ β : Fin 3, ρ * (ut β + ∑ α : Fin 3, u α * du β α) + gradP β = 0 := fun β ↦ by
      have hm := hmom β; rw [hmom_id β, hmass, mul_zero, zero_add] at hm; exact hm
    rw [hene_id, hmass, mul_zero, zero_add,
      Finset.sum_eq_zero (fun β _ ↦ by rw [hmom0 β, mul_zero]), zero_add] at hene
    rw [CompressibleEuler.multiDMassResidual_def] at hmass
    have hdiv : ρ * ∑ α : Fin 3, du α α = -(ρt + ∑ α : Fin 3, u α * gradRho α) := by
      simp_rw [Fin.sum_univ_three] at hmass ⊢; linarith
    refine ⟨by rwa [CompressibleEuler.multiDMassResidual_def], hmom_adv, ?_⟩
    rw [eq_div_iff (pow_ne_zero 2 hρ)]
    linear_combination ρ * hene - p * hdiv
  · rintro ⟨hmass, hmom_adv, heps⟩
    have hmom : ∀ β : Fin 3,
        CompressibleEuler.multiDMomentumResidual ρ ρt u ut gradRho gradP du β = 0 :=
      fun β ↦ (hmom_iff hmass β).mpr (hmom_adv β)
    have hmom0 : ∀ β : Fin 3, ρ * (ut β + ∑ α : Fin 3, u α * du β α) + gradP β = 0 := fun β ↦ by
      have hm := hmom β; rw [hmom_id β, hmass, mul_zero, zero_add] at hm; exact hm
    refine ⟨hmass, hmom, ?_⟩
    rw [hene_id, hmass, mul_zero, zero_add,
      Finset.sum_eq_zero (fun β _ ↦ by rw [hmom0 β, mul_zero]), zero_add]
    rw [CompressibleEuler.multiDMassResidual_def] at hmass
    have hdiv : ρ * ∑ α : Fin 3, du α α = -(ρt + ∑ α : Fin 3, u α * gradRho α) := by
      simp_rw [Fin.sum_univ_three] at hmass ⊢; linarith
    have heps' : ρ ^ 2 * (εt + ∑ α : Fin 3, u α * gradEps α) =
        p * (ρt + ∑ α : Fin 3, u α * gradRho α) := by
      rw [heps, mul_div_cancel₀ _ (pow_ne_zero 2 hρ)]
    have hmul : ρ * (ρ * (εt + ∑ α : Fin 3, u α * gradEps α) + p * ∑ α : Fin 3, du α α) = 0 := by
      linear_combination heps' + p * hdiv
    exact (mul_eq_zero.mp hmul).resolve_left hρ

private lemma hasDerivAt_time_he {G : ℝ → Space3 → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3) :
    HasDerivAt (fun τ : ℝ ↦ G τ x) (fderiv ℝ (Function.uncurry G) (t, x) (1, 0)) t := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hd := (hG.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space3) from ⟨ht, mem_univ x⟩))
  rw [hasDerivAt_iff_hasFDerivAt]
  have hp := (hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt
  refine (hd.hasFDerivAt.comp t hp).congr_fderiv ?_
  ext; simp [Function.uncurry_def]

private lemma hasDerivAt_space_he {G : ℝ → Space3 → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3) (α : Fin 3) :
    HasDerivAt (fun r : ℝ ↦ G t (x + r • EuclideanSpace.single α (1 : ℝ)))
      (fderiv ℝ (Function.uncurry G) (t, x) (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hd := (hG.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space3) from ⟨ht, mem_univ x⟩))
  rw [hasDerivAt_iff_hasFDerivAt]
  have hd' : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (t, x))
      (t, x + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hsp : HasDerivAt (fun r : ℝ ↦ x + r • EuclideanSpace.single α (1 : ℝ))
      (0 + (1 : ℝ) • EuclideanSpace.single α (1 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ)))
  have hp := (hasDerivAt_const (0 : ℝ) t).hasFDerivAt.prodMk hsp.hasFDerivAt
  refine (hd'.comp (0 : ℝ) hp).congr_fderiv ?_
  ext; simp [Function.uncurry_def]

/-- Equivalence `(8.2) ↔ (8.3)` for `C¹` hydrodynamic fields `(ρ, ubar, ε_sp, p)` on
`(0, ∞) × ℝ³` with `ρ > 0` and specific total energy `E = (1 / 2) ‖ubar‖² + ε_sp`. -/
theorem euler_conservative_iff_advective
    {ρ ε_sp p : ℝ → Space3 → ℝ} {ubar : ℝ → Space3 → Space3}
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry ubar) (Ioi (0 : ℝ) ×ˢ univ))
    (hε_c1 : ContDiffOn ℝ 1 (Function.uncurry ε_sp) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3) (hρ_pos : 0 < ρ t x) :
    let E : ℝ → Space3 → ℝ := fun s y ↦ (1 / 2 : ℝ) * ‖ubar s y‖ ^ 2 + ε_sp s y
    let ρt : ℝ := deriv (fun τ : ℝ ↦ ρ τ x) t
    let εt : ℝ := deriv (fun τ : ℝ ↦ ε_sp τ x) t
    let Et : ℝ := deriv (fun τ : ℝ ↦ E τ x) t
    let uFn : Fin 3 → ℝ := fun α ↦ ubar t x α
    let ut : Fin 3 → ℝ := fun β ↦ deriv (fun τ : ℝ ↦ ubar τ x β) t
    let gradRho : Fin 3 → ℝ :=
      fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
    let gradEps : Fin 3 → ℝ :=
      fun α ↦ deriv (fun r : ℝ ↦ ε_sp t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
    let gradE : Fin 3 → ℝ :=
      fun α ↦ deriv (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
    let gradP : Fin 3 → ℝ :=
      fun α ↦ deriv (fun r : ℝ ↦ p t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
    let du : Fin 3 → Fin 3 → ℝ :=
      fun β α ↦ deriv (fun r : ℝ ↦ ubar t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)
    (CompressibleEuler.multiDMassResidual (ρ t x) ρt uFn gradRho du = 0 ∧
      (∀ β : Fin 3,
        CompressibleEuler.multiDMomentumResidual (ρ t x) ρt uFn ut gradRho gradP du β = 0) ∧
      CompressibleEuler.multiDEnergyResidual (ρ t x) (E t x) (p t x)
        ρt Et uFn gradRho gradE gradP du = 0) ↔
    (CompressibleEuler.multiDMassResidual (ρ t x) ρt uFn gradRho du = 0 ∧
      (∀ β : Fin 3, ut β + (∑ α : Fin 3, uFn α * du β α) = -(ρ t x)⁻¹ * gradP β) ∧
      (εt + (∑ α : Fin 3, uFn α * gradEps α) =
        p t x * (ρt + ∑ α : Fin 3, uFn α * gradRho α) / (ρ t x) ^ 2)) := by
  intro E ρt εt Et uFn ut gradRho gradEps gradE gradP du
  let U : Set (ℝ × Space3) := Ioi (0 : ℝ) ×ˢ univ
  have hu_coord (β : Fin 3) : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ubar s y β) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β).contDiff.comp_contDiffOn hu_c1
  have hdu_t (β : Fin 3) := hasDerivAt_time_he (hu_coord β) ht x
  have hdu_x (β α : Fin 3) := hasDerivAt_space_he (hu_coord β) ht x α
  have hdε_t := hasDerivAt_time_he hε_c1 ht x
  have hdε_x (α : Fin 3) := hasDerivAt_space_he hε_c1 ht x α
  have hE_eq : E t x = (1 / 2 : ℝ) * (∑ β : Fin 3, (uFn β) ^ 2) + ε_sp t x := by
    dsimp only [E, uFn]
    rw [EuclideanSpace.norm_sq_eq]
    congr 2; exact Finset.sum_congr rfl fun β _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hEt_eq : Et = (∑ β : Fin 3, uFn β * ut β) + εt := by
    have hnorm : HasDerivAt (fun τ : ℝ ↦ ‖ubar τ x‖ ^ 2)
        (∑ β : Fin 3, 2 * uFn β * ut β) t := by
      have heq : (fun τ : ℝ ↦ ‖ubar τ x‖ ^ 2) = fun τ ↦ ∑ β : Fin 3, (ubar τ x β) ^ 2 := by
        ext τ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [heq]; refine HasDerivAt.fun_sum fun β _ ↦ ?_
      refine ((hdu_t β).fun_pow 2).congr_deriv ?_
      dsimp only [uFn, ut]; rw [← (hdu_t β).deriv]; ring
    have hdE := (hnorm.const_mul (1 / 2 : ℝ)).fun_add hdε_t
    dsimp only [Et, E, εt]
    rw [hdE.deriv, ← hdε_t.deriv, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgradE_eq : gradE = fun α ↦ (∑ β : Fin 3, uFn β * du β α) + gradEps α := by
    ext α
    have hnorm : HasDerivAt
        (fun r : ℝ ↦ ‖ubar t (x + r • EuclideanSpace.single α (1 : ℝ))‖ ^ 2)
        (∑ β : Fin 3, 2 * uFn β * du β α) (0 : ℝ) := by
      have heq : (fun r : ℝ ↦ ‖ubar t (x + r • EuclideanSpace.single α (1 : ℝ))‖ ^ 2) =
          fun r ↦ ∑ β : Fin 3, (ubar t (x + r • EuclideanSpace.single α (1 : ℝ)) β) ^ 2 := by
        ext r; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [heq]; refine HasDerivAt.fun_sum fun β _ ↦ ?_
      refine ((hdu_x β α).fun_pow 2).congr_deriv ?_
      dsimp only [uFn, du]; rw [← (hdu_x β α).deriv]; simp only [zero_smul, add_zero]; ring
    have hdE := (hnorm.const_mul (1 / 2 : ℝ)).fun_add (hdε_x α)
    dsimp only [gradE, E, gradEps]
    rw [hdE.deriv, ← (hdε_x α).deriv, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hE_eq, hEt_eq, hgradE_eq]
  exact euler_jet_conservative_iff_advective hρ_pos.ne' ρt (ε_sp t x) εt (p t x)
    uFn ut gradRho gradEps gradP du

/-! ### 3. Equation of State `(8.4)`–`(8.7)` and `(8.4)` Kinetic-Temperature Discrepancy -/

/-- Repaired local-Gibbs specific internal energy `(8.4)` (`ε = 3 / (4 A) + ε_pot`) extracted from
`gibbsLocalPhi`, carrying the dressed inverse temperature `A` in the kinetic equipartition term. -/
def gibbsSpecificInternalEnergy (K D : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ)
    (g₂ : (Fin 1 → Space3) → ℝ) : ℝ :=
  3 / (4 * A) +
    (K * ρ / (2 * D)) *
      ∫ ξ₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁

theorem gibbsSpecificInternalEnergy_def (K D : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ)
    (g₂ : (Fin 1 → Space3) → ℝ) :
    gibbsSpecificInternalEnergy K D Φ ρ A g₂ =
      3 / (4 * A) +
        (K * ρ / (2 * D)) *
          ∫ ξ₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁ := by
  unfold gibbsSpecificInternalEnergy; rfl

/-- Exact limiting total energy density `(2.10)` evaluated on `gibbsLocalPhi`:
`e = ρ ((1 / 2) ‖ubar‖² + gibbsSpecificInternalEnergy K D Φ ρ A g₂)`. -/
theorem gibbs_mean_energy_eq (K D : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ) {A : ℝ} (hA : 0 < A)
    (ubar : Space3) (g₂ : (Fin 1 → Space3) → ℝ) :
    (∫ u : Space3, (1 / 2 : ℝ) * ‖u‖ ^ 2 *
        gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0) +
      (K / (2 * D)) * (∫ u : Space3, ∫ ξ₁ : Fin 1 → Space3, ∫ v₁ : Fin 1 → Space3,
        Φ ‖ξ₁ 0‖ * gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁) =
      ρ * ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 + gibbsSpecificInternalEnergy K D Φ ρ A g₂) := by
  have hkin : ∫ u : Space3, (1 / 2 : ℝ) * ‖u‖ ^ 2 *
        gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0 =
      ρ * ((1 / 2 : ℝ) * ‖ubar‖ ^ 2 + 3 / (4 * A)) := by
    rw [show (fun u : Space3 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 *
          gibbsLocalPhi K Φ ρ A ubar (fun _ ↦ 1) u Fin.elim0 Fin.elim0) =
        fun u ↦ ρ * ((1 / 2 : ℝ) * ‖u‖ ^ 2 * maxwellianVelDensity A ubar u) from
      funext fun u ↦ by rw [gibbsLocalPhi_zero, maxwellianVelDensity_def, mul_one]; ring,
      integral_const_mul, integral_norm_sq_mul_maxwellianVelDensity hA ubar]
  have hv : ∀ (u : Space3) (ξ₁ : Fin 1 → Space3),
      ∫ v₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁ =
      (ρ ^ 2 * maxwellianVelDensity A ubar u) *
        (Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁) := fun u ξ₁ ↦ by
    have hf : (fun v₁ : Fin 1 → Space3 ↦ Φ ‖ξ₁ 0‖ * gibbsLocalPhi K Φ ρ A ubar g₂ u ξ₁ v₁) =
        fun v₁ ↦ ((ρ ^ 2 * maxwellianVelDensity A ubar u) *
          (Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁)) *
          ((A / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-A * ‖u + v₁ 0 - ubar‖ ^ 2)) :=
      funext fun v₁ ↦ by rw [gibbsLocalPhi_one_factor hA]; ring
    rw [hf, integral_const_mul, integral_fin1_maxwellian_shift hA ubar u, mul_one]
  simp_rw [hkin, hv, integral_const_mul, integral_mul_const,
    integral_const_mul, integral_maxwellianVelDensity hA ubar, mul_one,
    gibbsSpecificInternalEnergy_def]
  ring

/-- Consistency between `gibbsSpecificInternalEnergy` and the microcanonical bare inverse
temperature `B = 3 / (4 ε)`: under `A = dressedTempInv B C₀ C_b` (`(6.5)`) and the limiting
`b`-derivative energy relation `C_b / C₀ = -(2 / 3) (A / B) (K ρ / D) ∫ Φ e^{-2 K A Φ} g₂`
(from `(6.18)`), the kinetic part `3 / (4 A)` plus the potential part equals `3 / (4 B)`
identically. -/
theorem gibbsSpecificInternalEnergy_eq_three_div_four_B (K D : ℝ) (Φ : ℝ → ℝ) (ρ : ℝ)
    {B C₀ C_b A : ℝ} (hB : B ≠ 0) (hA : A ≠ 0)
    (hA_def : A = dressedTempInv B C₀ C_b)
    (g₂ : (Fin 1 → Space3) → ℝ)
    (hCb_rel : C_b / C₀ = -(2 / 3 : ℝ) * (A / B) * (K * ρ / D) *
      ∫ ξ₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁) :
    gibbsSpecificInternalEnergy K D Φ ρ A g₂ = 3 / (4 * B) := by
  let J : ℝ := (K * ρ / (2 * D)) *
    ∫ ξ₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁
  have hCb' : (B / C₀) * C_b = -(4 / 3 : ℝ) * A * J := by
    have h1 : B * (C_b / C₀) = (B / C₀) * C_b := by ring
    rw [← h1, hCb_rel]
    dsimp only [J]
    field_simp [hB]
    ring
  have hAB : A = B + (4 / 3 : ℝ) * A * B * J := by
    conv_lhs => rw [hA_def, dressedTempInv_def, hCb']
    ring
  rw [gibbsSpecificInternalEnergy_def]
  generalize hJ_eq : ((K * ρ / (2 * D)) *
      ∫ ξ₁ : Fin 1 → Space3, Φ ‖ξ₁ 0‖ * Real.exp (-2 * K * A * Φ ‖ξ₁ 0‖) * g₂ ξ₁) = J_val
  have hAB' : A = B + (4 / 3 : ℝ) * A * B * J_val := by
    dsimp only [J] at hAB
    rwa [hJ_eq] at hAB
  field_simp [hA, hB]
  linear_combination -3 * hAB'

/-- Erratum witness for `(8.4)` (lines 2951–2957):
1. Whenever `C_b ≠ 0`, `0 < B`, `0 < C₀`, and `0 < A = dressedTempInv B C₀ C_b`, the true kinetic
   specific internal energy `3 / (4 A)` of `gibbsLocalPhi` differs from `3 / (4 B)`.
2. Combining the printed formula `ε = 3 / (4 B) + I_pot` with `B = 3 / (4 ε)` (`ε ≠ 0`) forces the
   interaction contribution `I_pot` to vanish identically. -/
theorem errata_8_4_kinetic_temp_discrepancy :
    (∀ {B C₀ C_b A : ℝ}, 0 < B → 0 < C₀ → C_b ≠ 0 → A = dressedTempInv B C₀ C_b → 0 < A →
      3 / (4 * A) ≠ 3 / (4 * B)) ∧
    (∀ {ε B I_pot : ℝ}, ε ≠ 0 → B = 3 / (4 * ε) → ε = 3 / (4 * B) + I_pot → I_pot = 0) := by
  refine ⟨fun {B C₀ C_b A} hB hC₀ hCb hA_def hA heq ↦ ?_, fun {ε B I_pot} hε hB heq ↦ ?_⟩
  · have hAB : A = B := by field_simp [hA.ne', hB.ne'] at heq; linarith
    rw [hA_def, dressedTempInv_def] at hAB
    have hzero : (B ^ 2 / C₀) * C_b = 0 := by linear_combination -hAB
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact (div_pos (sq_pos_of_pos hB) hC₀).ne' h1
    · exact hCb h2
  · subst hB
    have h3 : (3 : ℝ) / (4 * (3 / (4 * ε))) = ε := by field_simp [hε]
    linarith

/-- Virial pressure equation of state `(8.5)`. -/
def gibbsPressureEOS (K D : ℝ) (Φ Φ' : ℝ → ℝ) (ρ A : ℝ) (g_rad : ℝ → ℝ) : ℝ :=
  ρ / (2 * A) -
    (K * ρ ^ 2 / (6 * D)) *
      ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖

theorem gibbsPressureEOS_def (K D : ℝ) (Φ Φ' : ℝ → ℝ) (ρ A : ℝ) (g_rad : ℝ → ℝ) :
    gibbsPressureEOS K D Φ Φ' ρ A g_rad =
      ρ / (2 * A) -
        (K * ρ ^ 2 / (6 * D)) *
          ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖ := by
  unfold gibbsPressureEOS; rfl

/-- Closed thermodynamic pressure equation of state `(8.7)` expressed purely through `C` and
`∂_ρ C`. -/
def closedPressureEOS (ρ A C₀ C_ρ : ℝ) : ℝ :=
  ρ / (2 * A) - (3 / (4 * A)) * (ρ ^ 2 * C_ρ / C₀)

theorem closedPressureEOS_def (ρ A C₀ C_ρ : ℝ) :
    closedPressureEOS ρ A C₀ C_ρ = ρ / (2 * A) - (3 / (4 * A)) * (ρ ^ 2 * C_ρ / C₀) := by
  unfold closedPressureEOS; rfl

/-- Elimination of the virial integral via `(8.6)` (`\label{C-virial}`) transforms `(8.5)` into the
closed `C`-equation of state `(8.7)` (`\label{eos-C}`). -/
theorem gibbsPressureEOS_eq_closedPressureEOS (K : ℝ) {D : ℝ} (hD : D ≠ 0) (Φ Φ' : ℝ → ℝ)
    (ρ : ℝ) {A C₀ C_ρ : ℝ} (hA : A ≠ 0) (g_rad : ℝ → ℝ)
    (hvirial : ρ * C_ρ / C₀ =
      (2 / 9 : ℝ) * K * A * (ρ / D) *
        ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖) :
    gibbsPressureEOS K D Φ Φ' ρ A g_rad = closedPressureEOS ρ A C₀ C_ρ := by
  let I : ℝ := ∫ ξ : Space3, ‖ξ‖ * Φ' ‖ξ‖ * Real.exp (-2 * K * A * Φ ‖ξ‖) * g_rad ‖ξ‖
  change ρ / (2 * A) - (K * ρ ^ 2 / (6 * D)) * I =
    ρ / (2 * A) - (3 / (4 * A)) * (ρ ^ 2 * C_ρ / C₀)
  have h1 : (3 / (4 * A)) * (ρ * (ρ * C_ρ / C₀)) =
      (3 / (4 * A)) * (ρ * ((2 / 9 : ℝ) * K * A * (ρ / D) * I)) := by rw [hvirial]
  have h2 : (3 / (4 * A)) * (ρ * ((2 / 9 : ℝ) * K * A * (ρ / D) * I)) =
      (K * ρ ^ 2 / (6 * D)) * I := by field_simp [hA, hD]; ring
  have h3 : (3 / (4 * A)) * (ρ * (ρ * C_ρ / C₀)) = (3 / (4 * A)) * (ρ ^ 2 * C_ρ / C₀) := by ring
  linarith

/-- Non-interacting ideal-gas specialization (`C ≡ 1`, `C_b = C_ρ = 0`, `B = 3 / (4 ε)`): the
dressed temperature satisfies `A = B` and `(8.7)` reduces to the monatomic `γ = 5 / 3` law
`p = (2 / 3) ρ ε` (line 2969). -/
theorem closedPressureEOS_idealGas (ρ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    let B : ℝ := 3 / (4 * ε)
    let A : ℝ := dressedTempInv B 1 0
    A = B ∧ closedPressureEOS ρ A 1 0 = (2 / 3 : ℝ) * ρ * ε := by
  intro B A
  have hAB : A = B := by dsimp only [A]; rw [dressedTempInv_def]; ring
  refine ⟨hAB, ?_⟩
  rw [hAB, closedPressureEOS_def]
  dsimp only [B]
  field_simp [hε]
  ring

/-! ### 4. Exact Entropy Differential `(8.8)`–`(8.9)`, Entropy Transport, and `C` Bounds -/

/-- Morrey's hydrodynamic specific entropy `(8.9)`:
`S(ρ, ε) = -(1 / 2) log ρ + (3 / 4) log ε + (3 / 4) log C(ρ, 3 / (4 ε)) + c₀`. -/
def morreyEntropy (C : ℝ → ℝ → ℝ) (c₀ ρ ε : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log ρ + (3 / 4 : ℝ) * Real.log ε +
    (3 / 4 : ℝ) * Real.log (C ρ (3 / (4 * ε))) + c₀

theorem morreyEntropy_def (C : ℝ → ℝ → ℝ) (c₀ ρ ε : ℝ) :
    morreyEntropy C c₀ ρ ε =
      -(1 / 2 : ℝ) * Real.log ρ + (3 / 4 : ℝ) * Real.log ε +
        (3 / 4 : ℝ) * Real.log (C ρ (3 / (4 * ε))) + c₀ := by
  unfold morreyEntropy; rfl

/-- Exact algebraic differential identity `(8.8)` (`\label{dS-expand}`): for `B = 3 / (4 ε)`,
`dB = -(3 / (4 ε²)) dε`, `A = dressedTempInv B C₀ C_b`, and `p = closedPressureEOS ρ A C₀ C_ρ`,
`A * (dε - p * (dρ / ρ²))` equals
`-(3 / 4) (dB / B) + (3 / 4) (C_b dB / C₀) - (1 / 2) (dρ / ρ) + (3 / 4) (C_ρ dρ / C₀)`. -/
theorem morrey_differential_identity_8_8 {ρ ε C₀ : ℝ} (hρ : ρ ≠ 0) (hε : ε ≠ 0) (hC₀ : C₀ ≠ 0)
    (C_ρ C_b dρ dε : ℝ) {A : ℝ} (hA : A ≠ 0)
    (hA_def : A = dressedTempInv (3 / (4 * ε)) C₀ C_b) :
    let B : ℝ := 3 / (4 * ε)
    let dB : ℝ := -(3 / (4 * ε ^ 2)) * dε
    let p : ℝ := closedPressureEOS ρ A C₀ C_ρ
    A * (dε - p * (dρ / ρ ^ 2)) =
      -(3 / 4 : ℝ) * (dB / B) + (3 / 4 : ℝ) * (C_b * dB / C₀) -
        (1 / 2 : ℝ) * (dρ / ρ) + (3 / 4 : ℝ) * (C_ρ * dρ / C₀) := by
  intro B dB p
  have hAp : A * p = ρ / 2 - (3 / 4 : ℝ) * (ρ ^ 2 * C_ρ / C₀) := by
    dsimp only [p]; rw [closedPressureEOS_def]; field_simp [hA, hC₀]
  have h1 : A * dε = -(3 / 4 : ℝ) * (dB / B) + (3 / 4 : ℝ) * (C_b * dB / C₀) := by
    rw [hA_def, dressedTempInv_def]
    dsimp only [B, dB]
    field_simp [hε, hC₀]
    ring
  have h2 : A * (p * (dρ / ρ ^ 2)) =
      (1 / 2 : ℝ) * (dρ / ρ) - (3 / 4 : ℝ) * (C_ρ * dρ / C₀) := by
    calc A * (p * (dρ / ρ ^ 2)) = (A * p) * (dρ / ρ ^ 2) := by ring
      _ = (ρ / 2 - (3 / 4 : ℝ) * (ρ ^ 2 * C_ρ / C₀)) * (dρ / ρ ^ 2) := by rw [hAp]
      _ = (1 / 2 : ℝ) * (dρ / ρ) - (3 / 4 : ℝ) * (C_ρ * dρ / C₀) := by
          field_simp [hρ, hC₀]
  rw [mul_sub, h1, h2]; ring

/-- Exact Fréchet derivative (`(8.8)` + `(8.9)`) of `(ρ, ε) ↦ morreyEntropy C c₀ ρ ε`, proving
that `A` is the integrating factor of `dε - (p / ρ²) dρ`: `dS = A (dε - p dρ / ρ²)`. -/
theorem hasFDerivAt_morreyEntropy {C : ℝ → ℝ → ℝ} {L_C : ℝ × ℝ →L[ℝ] ℝ} (c₀ : ℝ)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hC_pos : 0 < C ρ (3 / (4 * ε)))
    (hC_diff : HasFDerivAt (Function.uncurry C) L_C (ρ, 3 / (4 * ε)))
    {A : ℝ} (hA : A ≠ 0)
    (hA_def : A = dressedTempInv (3 / (4 * ε)) (C ρ (3 / (4 * ε))) (L_C (0, 1))) :
    let p : ℝ := closedPressureEOS ρ A (C ρ (3 / (4 * ε))) (L_C (1, 0))
    HasFDerivAt (fun q : ℝ × ℝ ↦ morreyEntropy C c₀ q.1 q.2)
      ((A : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (p / ρ ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (ρ, ε) := by
  intro p
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hlogρ : HasDerivAt Real.log ρ⁻¹ (fstL (ρ, ε)) := Real.hasDerivAt_log hρ.ne'
  have hd_log_ρ : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.1) (ρ⁻¹ • fstL) (ρ, ε) :=
    hlogρ.comp_hasFDerivAt (ρ, ε) fstL.hasFDerivAt
  have hlogε : HasDerivAt Real.log ε⁻¹ (sndL (ρ, ε)) := Real.hasDerivAt_log hε.ne'
  have hd_log_ε : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.2) (ε⁻¹ • sndL) (ρ, ε) :=
    hlogε.comp_hasFDerivAt (ρ, ε) sndL.hasFDerivAt
  have hd_B : HasFDerivAt (fun q : ℝ × ℝ ↦ 3 / (4 * q.2))
      ((-(3 / (4 * ε ^ 2))) • sndL) (ρ, ε) := by
    have h1 : HasDerivAt (fun z : ℝ ↦ (3 / 4 : ℝ) * z⁻¹)
        ((3 / 4 : ℝ) * (-(ε ^ 2)⁻¹)) (sndL (ρ, ε)) :=
      (hasDerivAt_inv hε.ne').const_mul (3 / 4 : ℝ)
    have h2 : (fun q : ℝ × ℝ ↦ 3 / (4 * q.2)) = fun q ↦ (3 / 4 : ℝ) * (q.2)⁻¹ :=
      funext fun _ ↦ by ring
    rw [h2]
    refine (h1.comp_hasFDerivAt (ρ, ε) sndL.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, sndL, ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hε.ne']
  have hd_C : HasFDerivAt (fun q : ℝ × ℝ ↦ C q.1 (3 / (4 * q.2)))
      (L_C.comp (fstL.prod ((-(3 / (4 * ε ^ 2))) • sndL))) (ρ, ε) := by
    exact hC_diff.comp (ρ, ε) ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hd_B)
  have hd_log_C : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log (C q.1 (3 / (4 * q.2))))
      ((C ρ (3 / (4 * ε)))⁻¹ • (L_C.comp (fstL.prod ((-(3 / (4 * ε ^ 2))) • sndL)))) (ρ, ε) :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ ↦ C q.1 (3 / (4 * q.2)))
      (ρ, ε) (Real.hasDerivAt_log hC_pos.ne') hd_C
  have hd_S := (((hd_log_ρ.const_mul (-(1 / 2 : ℝ))).add
      (hd_log_ε.const_mul (3 / 4 : ℝ))).add
      (hd_log_C.const_mul (3 / 4 : ℝ))).add (hasFDerivAt_const c₀ (ρ, ε))
  refine (hd_S.congr_of_eventuallyEq (Eventually.of_forall fun q ↦
    (morreyEntropy_def C c₀ q.1 q.2).symm)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dρ, dε⟩ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, sub_apply, fstL, sndL, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, add_zero]
  have hLC_decomp : L_C (dρ, -(3 / (4 * ε ^ 2)) * dε) =
      dρ * L_C (1, 0) + (-(3 / (4 * ε ^ 2)) * dε) * L_C (0, 1) := by
    have hp : (dρ, -(3 / (4 * ε ^ 2)) * dε) =
        dρ • ((1 : ℝ), (0 : ℝ)) + (-(3 / (4 * ε ^ 2)) * dε) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hLC_decomp]
  have h88 := morrey_differential_identity_8_8 hρ.ne' hε.ne' hC_pos.ne'
    (L_C (1, 0)) (L_C (0, 1)) dρ dε hA hA_def
  dsimp only [p] at h88 ⊢
  have hB_term : -(3 / 4 : ℝ) * ((-(3 / (4 * ε ^ 2)) * dε) / (3 / (4 * ε))) =
      (3 / 4 : ℝ) * (ε⁻¹ * dε) := by field_simp [hε.ne']
  rw [hB_term] at h88
  have hrhs_eq : -(1 / 2 : ℝ) * (ρ⁻¹ * dρ) + (3 / 4 : ℝ) * (ε⁻¹ * dε) +
        (3 / 4 : ℝ) * ((C ρ (3 / (4 * ε)))⁻¹ *
          (dρ * L_C (1, 0) + -(3 / (4 * ε ^ 2)) * dε * L_C (0, 1))) =
      (3 / 4 : ℝ) * (ε⁻¹ * dε) +
        (3 / 4 : ℝ) * (L_C (0, 1) * (-(3 / (4 * ε ^ 2)) * dε) / C ρ (3 / (4 * ε))) -
        (1 / 2 : ℝ) * (dρ / ρ) +
        (3 / 4 : ℝ) * (L_C (1, 0) * dρ / C ρ (3 / (4 * ε))) := by
    field_simp [hρ.ne', hε.ne', hC_pos.ne']
    ring
  rw [hrhs_eq, ← h88]
  ring

/-- Entropy conservation law `S_t + ∑_α ubar^α S_{x^α} = 0` (line 3006) along any `C¹` solution of
the advective internal-energy equation `(8.3)` with equation of state `(8.7)` and entropy `(8.9)`.
-/
theorem morreyEntropy_transport_eq_zero {C : ℝ → ℝ → ℝ} {L_C : ℝ × ℝ →L[ℝ] ℝ} (c₀ : ℝ)
    {ρ ε_sp : ℝ → Space3 → ℝ} {ubar : ℝ → Space3 → Space3}
    (hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ))
    (hε_c1 : ContDiffOn ℝ 1 (Function.uncurry ε_sp) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3)
    (hρ_pos : 0 < ρ t x) (hε_pos : 0 < ε_sp t x)
    (hC_pos : 0 < C (ρ t x) (3 / (4 * ε_sp t x)))
    (hC_diff : HasFDerivAt (Function.uncurry C) L_C (ρ t x, 3 / (4 * ε_sp t x)))
    {A : ℝ} (hA : A ≠ 0)
    (hA_def : A = dressedTempInv (3 / (4 * ε_sp t x))
      (C (ρ t x) (3 / (4 * ε_sp t x))) (L_C (0, 1)))
    (heps_law :
      let ρt := deriv (fun τ : ℝ ↦ ρ τ x) t
      let εt := deriv (fun τ : ℝ ↦ ε_sp τ x) t
      let gradRho := fun α : Fin 3 ↦
        deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
      let gradEps := fun α : Fin 3 ↦
        deriv (fun r : ℝ ↦ ε_sp t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
      let p := closedPressureEOS (ρ t x) A (C (ρ t x) (3 / (4 * ε_sp t x))) (L_C (1, 0))
      εt + (∑ α : Fin 3, ubar t x α * gradEps α) =
        p * (ρt + ∑ α : Fin 3, ubar t x α * gradRho α) / (ρ t x) ^ 2) :
    let S : ℝ → Space3 → ℝ := fun s y ↦ morreyEntropy C c₀ (ρ s y) (ε_sp s y)
    deriv (fun τ : ℝ ↦ S τ x) t +
      (∑ α : Fin 3, ubar t x α *
        deriv (fun r : ℝ ↦ S t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) = 0 := by
  intro S
  let p : ℝ := closedPressureEOS (ρ t x) A (C (ρ t x) (3 / (4 * ε_sp t x))) (L_C (1, 0))
  have hdS : HasFDerivAt (fun q : ℝ × ℝ ↦ morreyEntropy C c₀ q.1 q.2)
      ((A : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (p / (ρ t x) ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (ρ t x, ε_sp t x) :=
    hasFDerivAt_morreyEntropy c₀ hρ_pos hε_pos hC_pos hC_diff hA hA_def
  have hdρ_t := hasDerivAt_time_he hρ_c1 ht x
  have hdε_t := hasDerivAt_time_he hε_c1 ht x
  have hdρ_x (α : Fin 3) := hasDerivAt_space_he hρ_c1 ht x α
  have hdε_x (α : Fin 3) := hasDerivAt_space_he hε_c1 ht x α
  have hSt : deriv (fun τ : ℝ ↦ S τ x) t =
      A * (deriv (fun τ : ℝ ↦ ε_sp τ x) t -
        (p / (ρ t x) ^ 2) * deriv (fun τ : ℝ ↦ ρ τ x) t) := by
    have hcomp := (hdS.comp t (hdρ_t.hasFDerivAt.prodMk hdε_t.hasFDerivAt)).hasDerivAt
    have hfun : (fun τ : ℝ ↦ S τ x) =
        ((fun q : ℝ × ℝ ↦ morreyEntropy C c₀ q.1 q.2) ∘ fun τ : ℝ ↦ (ρ τ x, ε_sp τ x)) := rfl
    rw [hfun, hcomp.deriv, ← hdρ_t.deriv, ← hdε_t.deriv]
    simp [p, smul_eq_mul]
  have hSx (α : Fin 3) :
      deriv (fun r : ℝ ↦ S t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) =
        A * (deriv (fun r : ℝ ↦ ε_sp t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) -
          (p / (ρ t x) ^ 2) *
            deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) := by
    have hdS' : HasFDerivAt (fun q : ℝ × ℝ ↦ morreyEntropy C c₀ q.1 q.2)
        ((A : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ) -
          (p / (ρ t x) ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ)))
        (ρ t (x + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ)),
          ε_sp t (x + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ))) := by
      simpa only [zero_smul, add_zero] using hdS
    have hcomp := (hdS'.comp (0 : ℝ)
      ((hdρ_x α).hasFDerivAt.prodMk (hdε_x α).hasFDerivAt)).hasDerivAt
    have hfun : (fun r : ℝ ↦ S t (x + r • EuclideanSpace.single α (1 : ℝ))) =
        ((fun q : ℝ × ℝ ↦ morreyEntropy C c₀ q.1 q.2) ∘ fun r : ℝ ↦
          (ρ t (x + r • EuclideanSpace.single α (1 : ℝ)),
            ε_sp t (x + r • EuclideanSpace.single α (1 : ℝ)))) := rfl
    rw [hfun, hcomp.deriv, ← (hdρ_x α).deriv, ← (hdε_x α).deriv]
    simp [p, smul_eq_mul]
  rw [hSt]
  simp_rw [hSx]
  dsimp only at heps_law
  have hcomb : A * (deriv (fun τ : ℝ ↦ ε_sp τ x) t -
        p / (ρ t x) ^ 2 * deriv (fun τ : ℝ ↦ ρ τ x) t) +
      (∑ α : Fin 3, ubar t x α *
        (A * (deriv (fun r : ℝ ↦ ε_sp t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) -
          p / (ρ t x) ^ 2 *
            deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)))) =
      A * ((deriv (fun τ : ℝ ↦ ε_sp τ x) t +
          ∑ α : Fin 3, ubar t x α *
            deriv (fun r : ℝ ↦ ε_sp t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) -
        p * (deriv (fun τ : ℝ ↦ ρ τ x) t +
          ∑ α : Fin 3, ubar t x α *
            deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) /
          (ρ t x) ^ 2) := by
    simp_rw [Fin.sum_univ_three]
    ring
  rw [hcomb, heps_law, sub_self, mul_zero]

/-- Limiting bilateral bounds on `C(ρ, b)` (line 3012): any subsequential limit `C_val` of
`C_{Nkl}(ρ, b)` satisfies `C_val ≤ 1 + (2 / 3) K L b`, and whenever `h = ρ τ₀(b) / D ≤ 1` it
satisfies `1 - (2 / 3) φ(h) ≤ C_val` and `1 / 3 ≤ C_val` (hence `0 < C_val` for sufficiently small
density `ρ`). -/
theorem C_limit_bilateral_bounds {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {l : ℕ} {k K D ρ b C_val : ℝ} {R : Set Space3} {φ : ℕ → ℕ},
      Tendsto φ atTop atTop → 0 ≤ K → 0 < D → 0 < ρ → 0 ≤ b → 0 < volume.real R →
      Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R ρ b) atTop (𝓝 C_val) →
      C_val ≤ 1 + (2 / 3 : ℝ) * K * L * b ∧
      (ρ * tauZero K b Φ / D ≤ 1 →
        1 - (2 / 3 : ℝ) * morreyPhiSeries (ρ * tauZero K b Φ / D) ≤ C_val ∧
        (1 / 3 : ℝ) ≤ C_val ∧ 0 < C_val) := by
  obtain ⟨L, hL_nn, hL_up⟩ := C_limit_le hΦ
  refine ⟨L, hL_nn, fun {l k K D ρ b C_val R φ} hφ hK hD hρ hb hR_pos hlim ↦ ?_⟩
  have hup : C_val ≤ 1 + (2 / 3 : ℝ) * K * L * b := by
    have h1 := hL_up hφ hK hD hρ hb hR_pos hlim
    linarith
  refine ⟨hup, fun hh1 ↦ ?_⟩
  let h : ℝ := ρ * tauZero K b Φ / D
  have hτ_nn : 0 ≤ tauZero K b Φ := by
    rw [tauZero_def]; refine integral_nonneg fun ξ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
    have hp : 0 ≤ posPartPhi Φ ‖ξ‖ := by rw [posPartPhi_def]; exact le_max_right _ _
    nlinarith [mul_nonneg hK hp]
  have hh_nn : 0 ≤ h := div_nonneg (mul_nonneg hρ.le hτ_nn) hD.le
  have hphi_le1 : morreyPhiSeries h ≤ 1 := by
    have htel : ∀ M : ℕ, ∑ ν ∈ Finset.range M,
        (1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) = 1 - ((M : ℝ) + 1)⁻¹ := fun M ↦ by
      have hsub : ∀ ν : ℕ, (1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) =
          -((1 / ((ν + 2 : ℕ) : ℝ)) - (1 / ((ν + 1 : ℕ) : ℝ))) := fun ν ↦ by
        push_cast; field_simp; ring
      simp_rw [hsub, Finset.sum_neg_distrib,
        Finset.sum_range_sub (fun ν : ℕ ↦ 1 / ((ν + 1 : ℕ) : ℝ))]; push_cast; ring
    have hhas1 : HasSum (fun ν : ℕ ↦ 1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))) 1 :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 1).mpr (by
        simp_rw [htel]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            (tendsto_add_atTop_nat 1))))
    rw [morreyPhiSeries_def]
    calc ∑' ν : ℕ, h ^ (ν + 1) / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ))
        ≤ ∑' ν : ℕ, 1 / (((ν + 1 : ℕ) : ℝ) * ((ν + 2 : ℕ) : ℝ)) :=
          (hhas1.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun ν ↦
            div_le_div_of_nonneg_right (pow_le_one₀ hh_nn hh1) (by positivity)).tsum_le_tsum
            (fun ν ↦ div_le_div_of_nonneg_right (pow_le_one₀ hh_nn hh1) (by positivity))
            hhas1.summable
      _ = 1 := hhas1.tsum_eq
  let k' : ℝ := max k 0
  have hk'_nn : 0 ≤ k' := le_max_right _ _
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hexp_inv : Tendsto (fun m ↦ (n m - k')⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hn_lim.atTop_add tendsto_const_nhds)
  have h12_lim : Tendsto (fun m ↦ (1 / 12 : ℝ) ^ ((n m - k')⁻¹)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.rpow hexp_inv (Or.inl (by norm_num : (1 / 12 : ℝ) ≠ 0))
  have hrat_lim : Tendsto (fun m ↦ n m / (n m - k')) atTop (𝓝 1) := by
    have heq : ∀ᶠ m in atTop, n m / (n m - k') = 1 / (1 - k' / n m) := by
      filter_upwards [hn_lim.eventually_gt_atTop (max 0 k')] with m hm
      have hn0 : n m ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hm).ne'
      have hnk : n m - k' ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right _ _) hm).ne'
      field_simp [hn0, hnk]
    have hl : Tendsto (fun m ↦ 1 / (1 - k' / n m)) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_lim))
        (by norm_num)
    rw [sub_zero, div_one] at hl
    exact hl.congr' (heq.mono fun _ h ↦ h.symm)
  have hbase_pos : 0 < 1 - (2 / 3 : ℝ) * morreyPhiSeries h := by linarith
  have hbase_lim : Tendsto
      (fun m ↦ (1 - (2 / 3 : ℝ) * morreyPhiSeries h) ^ (n m / (n m - k')))
      atTop (𝓝 (1 - (2 / 3 : ℝ) * morreyPhiSeries h)) := by
    simpa using tendsto_const_nhds.rpow hrat_lim (Or.inl hbase_pos.ne')
  have hprod_lim : Tendsto
      (fun m ↦ (1 / 12 : ℝ) ^ ((n m - k')⁻¹) *
        (1 - (2 / 3 : ℝ) * morreyPhiSeries h) ^ (n m / (n m - k')))
      atTop (𝓝 (1 - (2 / 3 : ℝ) * morreyPhiSeries h)) := by
    simpa using h12_lim.mul hbase_lim
  have hev_le : ∀ᶠ m in atTop,
      (1 / 12 : ℝ) ^ ((n m - k')⁻¹) *
        (1 - (2 / 3 : ℝ) * morreyPhiSeries h) ^ (n m / (n m - k')) ≤
        C_Nkl_rho (φ m) k l K D Φ R ρ b := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 / 3 : ℝ) * (k' + 1))
    filter_upwards [hφ.eventually_ge_atTop (max 1 M)] with m hm
    have hm1 : 1 ≤ φ m := (le_max_left 1 M).trans hm
    have hkn' : k' < n m := by
      have : (2 / 3 : ℝ) * (k' + 1) < φ m :=
        hM.trans_le (Nat.cast_le.mpr ((le_max_right 1 M).trans hm))
      dsimp only [n]; linarith
    have hN_pos : (0 : ℝ) < φ m := Nat.cast_pos.mpr (by omega)
    let εm : ℝ := (ρ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    have hεm : 0 < εm := Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos) (mul_pos hN_pos hD)) _
    have hscale : (φ m : ℝ) * D * εm ^ 3 = ρ * volume.real R := by
      dsimp only [εm]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num; field_simp [hN_pos.ne', hD.ne']
    have h67 := C_Nkl_ge_one_twelfth_rpow hΦ hm1 hk'_nn hkn' hK hεm hb hD hR_pos hscale hh1 (l := l)
    rw [← C_Nkl_rho_def] at h67
    exact h67.trans (C_Nkl_rho_anti_k hΦ hm1 (le_max_left k 0) hkn' hK hD hρ hb hR_pos)
  have hlow := le_of_tendsto_of_tendsto hprod_lim hlim hev_le
  have h13 : (1 / 3 : ℝ) ≤ C_val := by linarith
  exact ⟨hlow, h13, by linarith⟩

end

end Papers.arxiv_2608_10612
