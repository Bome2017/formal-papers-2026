module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.FreeEnergy
public import Papers.arxiv_2602_22977.Kinematics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chemical Stress, Shape-Force Densities, and Periodic Variational Identities

This module formalizes the chemical potential, compositional line-tension stress $\mathcal{P}$,
bending, stretching, and Cahn-Hilliard shape-force densities, overdamped velocity laws, diffusive
coverage flux, and periodic arclength integration-by-parts and first-variation identities from
H. Wang, R. Adhikari, and M. E. Cates, *Coupling between Phase Separation and Geometry on a Closed
Elastic Curve: Free Energy Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».fieldEnergyDensity`,
  `Papers.«arxiv-2602.22977».fieldChemPotential`, `Papers.«arxiv-2602.22977».chemPotential`,
  `Papers.«arxiv-2602.22977».chemStress`: local field free-energy density $f$, field chemical
  potential $\mu_{\mathrm{field}}$, coupled chemical potential $\mu$, and compositional chemical
  stress $\mathcal{P}$, together with regularity, periodicity, uniform-profile evaluation, and the
  rescaling theorem `chemPotential_rescaled`.
* `Papers.«arxiv-2602.22977».stretchForceT`, `Papers.«arxiv-2602.22977».stretchForceN`,
  `Papers.«arxiv-2602.22977».bendForceT`, `Papers.«arxiv-2602.22977».bendForceN`,
  `Papers.«arxiv-2602.22977».fieldForceT`, `Papers.«arxiv-2602.22977».fieldForceN`,
  `Papers.«arxiv-2602.22977».totalForceT`, `Papers.«arxiv-2602.22977».totalForceN`,
  `Papers.«arxiv-2602.22977».overdampedVelT`, `Papers.«arxiv-2602.22977».overdampedVelN`,
  `Papers.«arxiv-2602.22977».cahnHilliardFlux`,
  `Papers.«arxiv-2602.22977».concentrationEvolutionRate`: tangential and normal thermodynamic shape
  force densities, overdamped velocities $v_t = -F_t$ and $v_n = -F_n$, Cahn-Hilliard flux
  $J = -M\partial_s\mu$, coupled concentration evolution rate $\partial_t c$, and their regularity,
  uniform-profile, and additive-splitting API.
* `Papers.«arxiv-2602.22977».integral_deriv_eq_zero_of_two_pi_eq`,
  `Papers.«arxiv-2602.22977».integral_mul_arcDeriv_mul_eq_neg`,
  `Papers.«arxiv-2602.22977».stretchVariation_eq_add_deriv`,
  `Papers.«arxiv-2602.22977».integral_stretchVariation_eq`,
  `Papers.«arxiv-2602.22977».bendBoundaryFlux`,
  `Papers.«arxiv-2602.22977».bendVariation_eq_add_deriv`,
  `Papers.«arxiv-2602.22977».integral_bendVariation_eq`,
  `Papers.«arxiv-2602.22977».fieldVariation_eq_sub_deriv`,
  `Papers.«arxiv-2602.22977».fieldVariation_rel_eq_add_deriv`,
  `Papers.«arxiv-2602.22977».integral_fieldVariation_eq`: periodic loop integration by parts and
  pointwise/integral first-variation identities for the stretching, bending, and field energies.

## Source correspondence

* Section II.D (`sec: fieldenergy`, lines 340–365; `eq:shape_deriv_def`,
  `eq:overdamped_dim_main`, `eq:flux_dim_main`) and Section II.E (`sec: nondim`, lines 403–436;
  `eq:chemical_potential_nd`, `eq:evolution_gkc`, `eq:vt_vn`, `eq: P_stress`): chemical potential,
  chemical stress, overdamped velocities, and diffusive flux.
* Appendix A.2 (`secapp: variation`, lines 849–999; `eq:stretch_gradients`, `eq: bend_gradient`,
  `eq: field_gradient`, `eq:CH_flux_app`, `eq:c_evolution_app`) and Appendix B (`eq:dyn_scalings`,
  line 1132): shape-gradient derivations and chemical-potential scaling.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Set

/-! ### Section 1: Chemical Potential, Chemical Stress, Shape Forces, and Fluxes -/

/-- Local Cahn-Hilliard free-energy density $f = W(c) + \frac{\varepsilon^2}{2}(\partial_s c)^2$. -/
noncomputable def fieldEnergyDensity (ε : ℝ) (h c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  doubleWell (c σ) + (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2

/-- Continuity of `fieldEnergyDensity ε h c`. -/
@[fun_prop]
theorem continuous_fieldEnergyDensity (ε : ℝ) {h c : ℝ → ℝ} (hc : Continuous c)
    (hdc : Continuous (arcDeriv h c)) : Continuous (fieldEnergyDensity ε h c) := by
  unfold fieldEnergyDensity
  exact (continuous_doubleWell.comp hc).add (continuous_const.mul (hdc.pow 2))

/-- Differentiability of `fieldEnergyDensity ε h c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_fieldEnergyDensity (ε : ℝ) {h c : ℝ → ℝ} {σ : ℝ}
    (hc : DifferentiableAt ℝ c σ) (hdc : DifferentiableAt ℝ (arcDeriv h c) σ) :
    DifferentiableAt ℝ (fieldEnergyDensity ε h c) σ := by
  unfold fieldEnergyDensity
  exact ((hasDerivAt_doubleWell (c σ)).differentiableAt.comp σ hc).add
    ((hdc.pow 2).const_mul (ε ^ 2 / 2))

/-- Smoothness ($C^n$) of `fieldEnergyDensity ε h c`. -/
@[fun_prop]
theorem contDiff_fieldEnergyDensity {n : WithTop ℕ∞} (ε : ℝ) {h c : ℝ → ℝ}
    (hc : ContDiff ℝ n c) (hdc : ContDiff ℝ n (arcDeriv h c)) :
    ContDiff ℝ n (fieldEnergyDensity ε h c) := by
  unfold fieldEnergyDensity
  exact (contDiff_doubleWell.comp hc).add (contDiff_const.mul (hdc.pow 2))

/-- Field chemical potential $\mu_{\mathrm{field}} = W'(c) - \varepsilon^2 \partial_s^2 c$. -/
noncomputable def fieldChemPotential (ε : ℝ) (h c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  doubleWellDeriv (c σ) - ε ^ 2 * arcDeriv2 h c σ

/-- Continuity of `fieldChemPotential ε h c`. -/
@[fun_prop]
theorem continuous_fieldChemPotential (ε : ℝ) {h c : ℝ → ℝ} (hc : Continuous c)
    (hd2c : Continuous (arcDeriv2 h c)) : Continuous (fieldChemPotential ε h c) := by
  unfold fieldChemPotential
  exact (continuous_doubleWellDeriv.comp hc).sub (continuous_const.mul hd2c)

/-- Differentiability of `fieldChemPotential ε h c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_fieldChemPotential (ε : ℝ) {h c : ℝ → ℝ} {σ : ℝ}
    (hc : DifferentiableAt ℝ c σ) (hd2c : DifferentiableAt ℝ (arcDeriv2 h c) σ) :
    DifferentiableAt ℝ (fieldChemPotential ε h c) σ := by
  unfold fieldChemPotential
  exact (((contDiff_doubleWellDeriv (n := 1)).differentiable (by simp) (c σ)).comp σ hc).sub
    (hd2c.const_mul (ε ^ 2))

/-- Smoothness ($C^n$) of `fieldChemPotential ε h c`. -/
@[fun_prop]
theorem contDiff_fieldChemPotential {n : WithTop ℕ∞} (ε : ℝ) {h c : ℝ → ℝ}
    (hc : ContDiff ℝ n c) (hd2c : ContDiff ℝ n (arcDeriv2 h c)) :
    ContDiff ℝ n (fieldChemPotential ε h c) := by
  unfold fieldChemPotential
  exact (contDiff_doubleWellDeriv.comp hc).sub (contDiff_const.mul hd2c)

/-- Periodicity of `fieldChemPotential ε h c` for $P$-periodic `h` and `c`. -/
theorem periodic_fieldChemPotential (ε : ℝ) {h c : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hc : c.Periodic P) :
    (fieldChemPotential ε h c).Periodic P := fun σ ↦ by
  unfold fieldChemPotential
  rw [hc σ, periodic_arcDeriv2 hh hc σ]

/-- Nondimensional chemical potential $\mu = \alpha\mu_{\mathrm{field}} - \kappa_0 G$. -/
noncomputable def chemPotential (α ε κ₀ : ℝ) (h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  α * fieldChemPotential ε h c σ - κ₀ * (κ σ - κ₀ * c σ)

/-- Continuity of `chemPotential α ε κ₀ h κ c`. -/
@[fun_prop]
theorem continuous_chemPotential (α ε κ₀ : ℝ) {h κ c : ℝ → ℝ} (hκ : Continuous κ)
    (hc : Continuous c) (hd2c : Continuous (arcDeriv2 h c)) :
    Continuous (chemPotential α ε κ₀ h κ c) := by
  unfold chemPotential
  exact (continuous_const.mul (continuous_fieldChemPotential ε hc hd2c)).sub
    (continuous_const.mul (hκ.sub (continuous_const.mul hc)))

/-- Differentiability of `chemPotential α ε κ₀ h κ c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_chemPotential (α ε κ₀ : ℝ) {h κ c : ℝ → ℝ} {σ : ℝ}
    (hκ : DifferentiableAt ℝ κ σ) (hc : DifferentiableAt ℝ c σ)
    (hd2c : DifferentiableAt ℝ (arcDeriv2 h c) σ) :
    DifferentiableAt ℝ (chemPotential α ε κ₀ h κ c) σ := by
  unfold chemPotential
  exact ((differentiableAt_fieldChemPotential ε hc hd2c).const_mul α).sub
    ((hκ.sub (hc.const_mul κ₀)).const_mul κ₀)

/-- Smoothness ($C^n$) of `chemPotential α ε κ₀ h κ c`. -/
@[fun_prop]
theorem contDiff_chemPotential {n : WithTop ℕ∞} (α ε κ₀ : ℝ) {h κ c : ℝ → ℝ}
    (hκ : ContDiff ℝ n κ) (hc : ContDiff ℝ n c) (hd2c : ContDiff ℝ n (arcDeriv2 h c)) :
    ContDiff ℝ n (chemPotential α ε κ₀ h κ c) := by
  unfold chemPotential
  exact (contDiff_const.mul (contDiff_fieldChemPotential ε hc hd2c)).sub
    (contDiff_const.mul (hκ.sub (contDiff_const.mul hc)))

/-- Periodicity of `chemPotential α ε κ₀ h κ c` for $P$-periodic `h`, `κ`, and `c`. -/
theorem periodic_chemPotential (α ε κ₀ : ℝ) {h κ c : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hκ : κ.Periodic P) (hc : c.Periodic P) :
    (chemPotential α ε κ₀ h κ c).Periodic P := fun σ ↦ by
  unfold chemPotential
  rw [periodic_fieldChemPotential ε hh hc σ, hκ σ, hc σ]

/-- On uniform profiles $h \equiv h_0$, $\kappa \equiv \kappa_0'$, $c \equiv c_0$, the chemical
potential reduces to the constant $\alpha W'(c_0) - \kappa_0(\kappa_0' - \kappa_0 c_0)$. -/
theorem chemPotential_const (α ε κ₀ h₀ κ₀' c₀ : ℝ) :
    chemPotential α ε κ₀ (fun _ ↦ h₀) (fun _ ↦ κ₀') (fun _ ↦ c₀) =
      fun _ ↦ α * doubleWellDeriv c₀ - κ₀ * (κ₀' - κ₀ * c₀) := by
  ext σ
  unfold chemPotential fieldChemPotential
  rw [arcDeriv2_const, mul_zero, sub_zero]

/-- Additive splitting of the coupled chemical-potential virtual work density $\mu\,\delta c\,h$
into spontaneous-curvature bending and Cahn-Hilliard field contributions. -/
theorem chemPotential_mul_eq (α ε κ₀ : ℝ) (h κ c : ℝ → ℝ) (σ δ h_val : ℝ) :
    chemPotential α ε κ₀ h κ c σ * δ * h_val =
      (-κ₀ * (κ σ - κ₀ * c σ)) * δ * h_val + (α * fieldChemPotential ε h c σ) * δ * h_val := by
  unfold chemPotential
  ring

/-- Chemical stress $\mathcal{P} = c\mu_{\mathrm{field}} - f + \varepsilon^2(\partial_s c)^2$. -/
noncomputable def chemStress (ε : ℝ) (h c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  c σ * fieldChemPotential ε h c σ - fieldEnergyDensity ε h c σ + ε ^ 2 * (arcDeriv h c σ) ^ 2

/-- Expanded form of the compositional chemical stress $\mathcal{P}$. -/
theorem chemStress_eq (ε : ℝ) (h c : ℝ → ℝ) (σ : ℝ) :
    chemStress ε h c σ = c σ * doubleWellDeriv (c σ) - doubleWell (c σ) +
      (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2 - ε ^ 2 * c σ * arcDeriv2 h c σ := by
  unfold chemStress fieldChemPotential fieldEnergyDensity
  ring

/-- Continuity of `chemStress ε h c`. -/
@[fun_prop]
theorem continuous_chemStress (ε : ℝ) {h c : ℝ → ℝ} (hc : Continuous c)
    (hdc : Continuous (arcDeriv h c)) (hd2c : Continuous (arcDeriv2 h c)) :
    Continuous (chemStress ε h c) := by
  unfold chemStress
  exact ((hc.mul (continuous_fieldChemPotential ε hc hd2c)).sub
    (continuous_fieldEnergyDensity ε hc hdc)).add (continuous_const.mul (hdc.pow 2))

/-- Differentiability of `chemStress ε h c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_chemStress (ε : ℝ) {h c : ℝ → ℝ} {σ : ℝ}
    (hc : DifferentiableAt ℝ c σ) (hdc : DifferentiableAt ℝ (arcDeriv h c) σ)
    (hd2c : DifferentiableAt ℝ (arcDeriv2 h c) σ) :
    DifferentiableAt ℝ (chemStress ε h c) σ := by
  unfold chemStress
  exact ((hc.mul (differentiableAt_fieldChemPotential ε hc hd2c)).sub
    (differentiableAt_fieldEnergyDensity ε hc hdc)).add ((hdc.pow 2).const_mul (ε ^ 2))

/-- $C^1$ regularity of `chemStress ε h c` for nonvanishing $h \in C^2$ and $c \in C^3$. -/
@[fun_prop]
theorem contDiff_chemStress (ε : ℝ) {h c : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_ne : ∀ σ, h σ ≠ 0) (hc : ContDiff ℝ 3 c) : ContDiff ℝ 1 (chemStress ε h c) := by
  have had1 : ContDiff ℝ 1 (arcDeriv h c) :=
    (contDiff_arcDeriv hh hh_ne hc).of_le (by norm_num)
  have had2 : ContDiff ℝ 1 (arcDeriv2 h c) := contDiff_arcDeriv2 hh hh_ne hc
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  unfold chemStress
  exact ((hc1.mul (contDiff_fieldChemPotential ε hc1 had2)).sub
    (contDiff_fieldEnergyDensity ε hc1 had1)).add (contDiff_const.mul (had1.pow 2))

/-- Periodicity of `chemStress ε h c` for $P$-periodic `h` and `c`. -/
theorem periodic_chemStress (ε : ℝ) {h c : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hc : c.Periodic P) :
    (chemStress ε h c).Periodic P := fun σ ↦ by
  rw [chemStress_eq, chemStress_eq, hc σ, periodic_arcDeriv hh hc σ, periodic_arcDeriv2 hh hc σ]

/-- On uniform profiles $h \equiv h_0$ and $c \equiv c_0$, the chemical stress reduces to the
bulk thermodynamic pressure $c_0 W'(c_0) - W(c_0)$. -/
theorem chemStress_const (ε h₀ c₀ : ℝ) :
    chemStress ε (fun _ ↦ h₀) (fun _ ↦ c₀) =
      fun _ ↦ c₀ * doubleWellDeriv c₀ - doubleWell c₀ := by
  ext σ
  rw [chemStress_eq, arcDeriv_const, arcDeriv2_const]
  ring

/-- Tangential stretching shape-force density $F_{t,\mathrm{str}} = -\partial_s[\beta(h - h_0)]$. -/
noncomputable def stretchForceT (β : ℝ) (h₀ h : ℝ → ℝ) (σ : ℝ) : ℝ :=
  -arcDeriv h (fun s ↦ β * (h s - h₀ s)) σ

/-- Continuity of `stretchForceT β h₀ h`. -/
@[fun_prop]
theorem continuous_stretchForceT (β : ℝ) {h₀ h : ℝ → ℝ}
    (hd : Continuous (arcDeriv h (fun s ↦ β * (h s - h₀ s)))) :
    Continuous (stretchForceT β h₀ h) := by
  unfold stretchForceT
  exact hd.neg

/-- Differentiability of `stretchForceT β h₀ h` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_stretchForceT (β : ℝ) {h₀ h : ℝ → ℝ} {σ : ℝ}
    (hd : DifferentiableAt ℝ (arcDeriv h (fun s ↦ β * (h s - h₀ s))) σ) :
    DifferentiableAt ℝ (stretchForceT β h₀ h) σ := by
  unfold stretchForceT
  exact hd.neg

/-- Smoothness ($C^n$) of `stretchForceT β h₀ h`. -/
@[fun_prop]
theorem contDiff_stretchForceT {n : WithTop ℕ∞} (β : ℝ) {h₀ h : ℝ → ℝ}
    (hd : ContDiff ℝ n (arcDeriv h (fun s ↦ β * (h s - h₀ s)))) :
    ContDiff ℝ n (stretchForceT β h₀ h) := by
  unfold stretchForceT
  exact hd.neg

/-- Normal stretching shape-force density $F_{n,\mathrm{str}} = -\beta\kappa(h - h_0)$. -/
noncomputable def stretchForceN (β : ℝ) (h₀ h κ : ℝ → ℝ) (σ : ℝ) : ℝ := -β * κ σ * (h σ - h₀ σ)

/-- Continuity of `stretchForceN β h₀ h κ`. -/
@[fun_prop]
theorem continuous_stretchForceN (β : ℝ) {h₀ h κ : ℝ → ℝ} (hh₀ : Continuous h₀)
    (hh : Continuous h) (hκ : Continuous κ) : Continuous (stretchForceN β h₀ h κ) := by
  unfold stretchForceN
  exact (continuous_const.mul hκ).mul (hh.sub hh₀)

/-- Differentiability of `stretchForceN β h₀ h κ` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_stretchForceN (β : ℝ) {h₀ h κ : ℝ → ℝ} {σ : ℝ}
    (hh₀ : DifferentiableAt ℝ h₀ σ) (hh : DifferentiableAt ℝ h σ) (hκ : DifferentiableAt ℝ κ σ) :
    DifferentiableAt ℝ (stretchForceN β h₀ h κ) σ := by
  unfold stretchForceN
  exact (hκ.const_mul (-β)).mul (hh.sub hh₀)

/-- Smoothness ($C^n$) of `stretchForceN β h₀ h κ`. -/
@[fun_prop]
theorem contDiff_stretchForceN {n : WithTop ℕ∞} (β : ℝ) {h₀ h κ : ℝ → ℝ}
    (hh₀ : ContDiff ℝ n h₀) (hh : ContDiff ℝ n h) (hκ : ContDiff ℝ n κ) :
    ContDiff ℝ n (stretchForceN β h₀ h κ) := by
  unfold stretchForceN
  exact (contDiff_const.mul hκ).mul (hh.sub hh₀)

/-- Tangential bending shape-force density $F_{t,\mathrm{bend}}$. -/
noncomputable def bendForceT (κ₀ : ℝ) (h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  -κ₀ * c σ * arcDeriv h (fun s ↦ κ s - κ₀ * c s) σ

/-- Continuity of `bendForceT κ₀ h κ c`. -/
@[fun_prop]
theorem continuous_bendForceT (κ₀ : ℝ) {h κ c : ℝ → ℝ} (hc : Continuous c)
    (hdG : Continuous (arcDeriv h (fun s ↦ κ s - κ₀ * c s))) :
    Continuous (bendForceT κ₀ h κ c) := by
  unfold bendForceT
  exact (continuous_const.mul hc).mul hdG

/-- Differentiability of `bendForceT κ₀ h κ c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_bendForceT (κ₀ : ℝ) {h κ c : ℝ → ℝ} {σ : ℝ}
    (hc : DifferentiableAt ℝ c σ)
    (hdG : DifferentiableAt ℝ (arcDeriv h (fun s ↦ κ s - κ₀ * c s)) σ) :
    DifferentiableAt ℝ (bendForceT κ₀ h κ c) σ := by
  unfold bendForceT
  exact (hc.const_mul (-κ₀)).mul hdG

/-- Smoothness ($C^n$) of `bendForceT κ₀ h κ c`. -/
@[fun_prop]
theorem contDiff_bendForceT {n : WithTop ℕ∞} (κ₀ : ℝ) {h κ c : ℝ → ℝ} (hc : ContDiff ℝ n c)
    (hdG : ContDiff ℝ n (arcDeriv h (fun s ↦ κ s - κ₀ * c s))) :
    ContDiff ℝ n (bendForceT κ₀ h κ c) := by
  unfold bendForceT
  exact (contDiff_const.mul hc).mul hdG

/-- Normal bending shape-force density $F_{n,\mathrm{bend}}$. -/
noncomputable def bendForceN (κ₀ : ℝ) (h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  arcDeriv2 h (fun s ↦ κ s - κ₀ * c s) σ + (1 / 2 : ℝ) * κ σ * (κ σ - κ₀ * c σ) ^ 2

/-- Continuity of `bendForceN κ₀ h κ c`. -/
@[fun_prop]
theorem continuous_bendForceN (κ₀ : ℝ) {h κ c : ℝ → ℝ} (hκ : Continuous κ) (hc : Continuous c)
    (hd2G : Continuous (arcDeriv2 h (fun s ↦ κ s - κ₀ * c s))) :
    Continuous (bendForceN κ₀ h κ c) := by
  unfold bendForceN
  exact hd2G.add ((continuous_const.mul hκ).mul ((hκ.sub (continuous_const.mul hc)).pow 2))

/-- Differentiability of `bendForceN κ₀ h κ c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_bendForceN (κ₀ : ℝ) {h κ c : ℝ → ℝ} {σ : ℝ}
    (hκ : DifferentiableAt ℝ κ σ) (hc : DifferentiableAt ℝ c σ)
    (hd2G : DifferentiableAt ℝ (arcDeriv2 h (fun s ↦ κ s - κ₀ * c s)) σ) :
    DifferentiableAt ℝ (bendForceN κ₀ h κ c) σ := by
  unfold bendForceN
  exact hd2G.add ((hκ.const_mul (1 / 2 : ℝ)).mul ((hκ.sub (hc.const_mul κ₀)).pow 2))

/-- Smoothness ($C^n$) of `bendForceN κ₀ h κ c`. -/
@[fun_prop]
theorem contDiff_bendForceN {n : WithTop ℕ∞} (κ₀ : ℝ) {h κ c : ℝ → ℝ} (hκ : ContDiff ℝ n κ)
    (hc : ContDiff ℝ n c) (hd2G : ContDiff ℝ n (arcDeriv2 h (fun s ↦ κ s - κ₀ * c s))) :
    ContDiff ℝ n (bendForceN κ₀ h κ c) := by
  unfold bendForceN
  exact hd2G.add ((contDiff_const.mul hκ).mul ((hκ.sub (contDiff_const.mul hc)).pow 2))

/-- Tangential field force density $F_{t,\mathrm{field}} = \alpha\partial_s\mathcal{P}$. -/
noncomputable def fieldForceT (α ε : ℝ) (h c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  α * arcDeriv h (chemStress ε h c) σ

/-- Continuity of `fieldForceT α ε h c`. -/
@[fun_prop]
theorem continuous_fieldForceT (α ε : ℝ) {h c : ℝ → ℝ}
    (hdP : Continuous (arcDeriv h (chemStress ε h c))) :
    Continuous (fieldForceT α ε h c) := by
  unfold fieldForceT
  exact continuous_const.mul hdP

/-- Differentiability of `fieldForceT α ε h c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_fieldForceT (α ε : ℝ) {h c : ℝ → ℝ} {σ : ℝ}
    (hdP : DifferentiableAt ℝ (arcDeriv h (chemStress ε h c)) σ) :
    DifferentiableAt ℝ (fieldForceT α ε h c) σ := by
  unfold fieldForceT
  exact hdP.const_mul α

/-- Smoothness ($C^n$) of `fieldForceT α ε h c`. -/
@[fun_prop]
theorem contDiff_fieldForceT {n : WithTop ℕ∞} (α ε : ℝ) {h c : ℝ → ℝ}
    (hdP : ContDiff ℝ n (arcDeriv h (chemStress ε h c))) :
    ContDiff ℝ n (fieldForceT α ε h c) := by
  unfold fieldForceT
  exact contDiff_const.mul hdP

/-- Normal field force density $F_{n,\mathrm{field}} = \alpha\kappa\mathcal{P}$. -/
noncomputable def fieldForceN (α ε : ℝ) (h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  α * κ σ * chemStress ε h c σ

/-- Continuity of `fieldForceN α ε h κ c`. -/
@[fun_prop]
theorem continuous_fieldForceN (α ε : ℝ) {h κ c : ℝ → ℝ} (hκ : Continuous κ)
    (hP : Continuous (chemStress ε h c)) : Continuous (fieldForceN α ε h κ c) := by
  unfold fieldForceN
  exact (continuous_const.mul hκ).mul hP

/-- Differentiability of `fieldForceN α ε h κ c` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_fieldForceN (α ε : ℝ) {h κ c : ℝ → ℝ} {σ : ℝ}
    (hκ : DifferentiableAt ℝ κ σ) (hP : DifferentiableAt ℝ (chemStress ε h c) σ) :
    DifferentiableAt ℝ (fieldForceN α ε h κ c) σ := by
  unfold fieldForceN
  exact (hκ.const_mul α).mul hP

/-- Smoothness ($C^n$) of `fieldForceN α ε h κ c`. -/
@[fun_prop]
theorem contDiff_fieldForceN {n : WithTop ℕ∞} (α ε : ℝ) {h κ c : ℝ → ℝ} (hκ : ContDiff ℝ n κ)
    (hP : ContDiff ℝ n (chemStress ε h c)) : ContDiff ℝ n (fieldForceN α ε h κ c) := by
  unfold fieldForceN
  exact (contDiff_const.mul hκ).mul hP

/-- Total tangential shape-force density $F_t$. -/
noncomputable def totalForceT (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  bendForceT κ₀ h κ c σ + stretchForceT β h₀ h σ + fieldForceT α ε h c σ

/-- Total normal shape-force density $F_n$. -/
noncomputable def totalForceN (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  bendForceN κ₀ h κ c σ + stretchForceN β h₀ h κ σ + fieldForceN α ε h κ c σ

/-- Additive splitting of the total shape-force virtual work density into bending, stretching,
and Cahn-Hilliard field contributions. -/
theorem totalForceT_mul_add_totalForceN_mul (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ)
    (σ vt vn h_val : ℝ) :
    (totalForceT α β ε κ₀ h₀ h κ c σ * vt + totalForceN α β ε κ₀ h₀ h κ c σ * vn) * h_val =
      (bendForceT κ₀ h κ c σ * vt + bendForceN κ₀ h κ c σ * vn) * h_val +
        (stretchForceT β h₀ h σ * vt + stretchForceN β h₀ h κ σ * vn) * h_val +
        (fieldForceT α ε h c σ * vt + fieldForceN α ε h κ c σ * vn) * h_val := by
  unfold totalForceT totalForceN
  ring

/-- Overdamped tangential filament velocity $v_t = -F_t$. -/
noncomputable def overdampedVelT (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  κ₀ * c σ * arcDeriv h (fun s ↦ κ s - κ₀ * c s) σ +
    (arcDeriv h (fun s ↦ β * (h s - h₀ s)) σ - α * arcDeriv h (chemStress ε h c) σ)

/-- Overdamped normal filament velocity $v_n = -F_n$. -/
noncomputable def overdampedVelN (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) (σ : ℝ) : ℝ :=
  -arcDeriv2 h (fun s ↦ κ s - κ₀ * c s) σ - (1 / 2 : ℝ) * κ σ * (κ σ - κ₀ * c σ) ^ 2 +
    κ σ * (β * (h σ - h₀ σ) - α * chemStress ε h c σ)

/-- On uniform profiles, the overdamped tangential velocity vanishes identically. -/
theorem overdampedVelT_const (α β ε κ₀ h₀' h₁ κ₀' c₀ σ : ℝ) :
    overdampedVelT α β ε κ₀ (fun _ ↦ h₀') (fun _ ↦ h₁) (fun _ ↦ κ₀') (fun _ ↦ c₀) σ = 0 := by
  unfold overdampedVelT
  rw [chemStress_const, arcDeriv_const, arcDeriv_const, arcDeriv_const]
  ring

/-- On uniform profiles, the overdamped normal velocity reduces to the algebraic force balance
$-\frac{1}{2}\kappa_0'(\kappa_0' - \kappa_0 c_0)^2 +
\kappa_0'(\beta(h_1 - h_0') - \alpha(c_0 W'(c_0) - W(c_0)))$. -/
theorem overdampedVelN_const (α β ε κ₀ h₀' h₁ κ₀' c₀ σ : ℝ) :
    overdampedVelN α β ε κ₀ (fun _ ↦ h₀') (fun _ ↦ h₁) (fun _ ↦ κ₀') (fun _ ↦ c₀) σ =
      -(1 / 2 : ℝ) * κ₀' * (κ₀' - κ₀ * c₀) ^ 2 +
        κ₀' * (β * (h₁ - h₀') - α * (c₀ * doubleWellDeriv c₀ - doubleWell c₀)) := by
  unfold overdampedVelN
  rw [arcDeriv2_const, chemStress_const]
  dsimp only
  ring

/-- Cahn-Hilliard diffusive coverage flux $J = -M\partial_s \mu$. -/
noncomputable def cahnHilliardFlux (M : ℝ) (h μ : ℝ → ℝ) (σ : ℝ) : ℝ := -M * arcDeriv h μ σ

/-- Advective-diffusive concentration evolution rate $\partial_t c$. -/
noncomputable def concentrationEvolutionRate (M : ℝ) (h κ c v_t v_n μ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  -c σ * (arcDeriv h v_t σ - κ σ * v_n σ) + M * arcDeriv2 h μ σ

/-- Advective-diffusive decomposition of `concentrationEvolutionRate` into kinematic stretch
advection and Cahn-Hilliard surface diffusion. -/
theorem concentrationEvolutionRate_eq_advection_add_diff (M : ℝ) (h κ c v_t v_n μ : ℝ → ℝ)
    (σ : ℝ) :
    concentrationEvolutionRate M h κ c v_t v_n μ σ =
      -c σ * (arcDeriv h v_t σ - κ σ * v_n σ) + M * arcDeriv2 h μ σ := by
  rfl

/-- Mass-balance cancellation identity
$(\partial_t c)\,h + c\,\partial_t h = M(\partial_s^2 \mu)h$. -/
theorem concentrationEvolutionRate_mul_stretch_add (M : ℝ) (h κ c v_t v_n μ : ℝ → ℝ) (σ : ℝ) :
    concentrationEvolutionRate M h κ c v_t v_n μ σ * h σ +
        c σ * stretchEvolutionRate h κ v_t v_n σ =
      M * arcDeriv2 h μ σ * h σ := by
  unfold concentrationEvolutionRate
  rw [← sub_mul_eq_stretchEvolutionRate h κ v_t v_n σ]
  ring

/-- On a stationary profile with constant tangential velocity, zero normal velocity, and constant
chemical potential, `concentrationEvolutionRate` vanishes. -/
theorem concentrationEvolutionRate_const_zero (M : ℝ) (h κ c : ℝ → ℝ) (v₀ μ₀ σ : ℝ) :
    concentrationEvolutionRate M h κ c (fun _ ↦ v₀) (fun _ ↦ 0) (fun _ ↦ μ₀) σ = 0 := by
  unfold concentrationEvolutionRate
  rw [arcDeriv_const, arcDeriv2_const]
  ring

/-- When concentration vanishes identically and chemical potential is constant,
`concentrationEvolutionRate` vanishes for arbitrary velocities. -/
theorem concentrationEvolutionRate_zero_conc_const_mu (M : ℝ) (h κ v_t v_n : ℝ → ℝ)
    (μ₀ σ : ℝ) :
    concentrationEvolutionRate M h κ (fun _ ↦ 0) v_t v_n (fun _ ↦ μ₀) σ = 0 := by
  unfold concentrationEvolutionRate
  rw [arcDeriv2_const]
  ring

/-- The overdamped tangential velocity equals $-F_t$. -/
theorem overdampedVelT_eq_neg_totalForceT (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) (σ : ℝ) :
    overdampedVelT α β ε κ₀ h₀ h κ c σ = -totalForceT α β ε κ₀ h₀ h κ c σ := by
  unfold overdampedVelT totalForceT bendForceT stretchForceT fieldForceT
  ring

/-- The overdamped normal velocity equals $-F_n$. -/
theorem overdampedVelN_eq_neg_totalForceN (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) (σ : ℝ) :
    overdampedVelN α β ε κ₀ h₀ h κ c σ = -totalForceN α β ε κ₀ h₀ h κ c σ := by
  unfold overdampedVelN totalForceN bendForceN stretchForceN fieldForceN
  ring

/-- Substituting $J = -M\partial_s \mu$ into $-c(\partial_s v_t - \kappa v_n) - \partial_s J$. -/
theorem concentrationEvolutionRate_eq_of_cahnHilliardFlux (M : ℝ) (h κ c v_t v_n μ : ℝ → ℝ)
    (σ : ℝ) :
    -c σ * (arcDeriv h v_t σ - κ σ * v_n σ) - arcDeriv h (cahnHilliardFlux M h μ) σ =
      concentrationEvolutionRate M h κ c v_t v_n μ σ := by
  rw [show cahnHilliardFlux M h μ = fun s ↦ -M * arcDeriv h μ s from rfl,
    arcDeriv_const_mul_arcDeriv]
  unfold concentrationEvolutionRate
  ring

/-- Nondimensionalization $\mu_{\mathrm{dim}} = (\beta_\kappa / L_0^2)\tilde{\mu}$. -/
theorem chemPotential_rescaled {βκ α ε κ₀ L₀ : ℝ} (hTilde κTilde c : ℝ → ℝ) (σ : ℝ)
    (hL₀ : L₀ ≠ 0) (hβκ : βκ ≠ 0) :
    α * fieldChemPotential ε (fun s ↦ L₀ * hTilde s) c σ - βκ * κ₀ * (κTilde σ / L₀ - κ₀ * c σ) =
      (βκ / L₀ ^ 2) * chemPotential (ndAlpha α βκ L₀) (ndEpsilon ε L₀) (ndKappaZero κ₀ L₀)
        hTilde κTilde c σ := by
  unfold chemPotential fieldChemPotential
  rw [arcDeriv2_scale L₀ hTilde c σ]
  calc
    α * (doubleWellDeriv (c σ) - ε ^ 2 * (L₀⁻¹ ^ 2 * arcDeriv2 hTilde c σ)) -
        βκ * κ₀ * (κTilde σ / L₀ - κ₀ * c σ)
      = α * doubleWellDeriv (c σ) - (α * ε ^ 2 * L₀⁻¹ ^ 2) * arcDeriv2 hTilde c σ -
          βκ * κ₀ * (κTilde σ / L₀ - κ₀ * c σ) := by ring
    _ = ((βκ / L₀ ^ 2) * ndAlpha α βκ L₀) * doubleWellDeriv (c σ) -
          ((βκ / L₀ ^ 2) * (ndAlpha α βκ L₀ * (ndEpsilon ε L₀) ^ 2)) * arcDeriv2 hTilde c σ -
          (βκ / L₀ ^ 2) *
            (ndKappaZero κ₀ L₀ * (κTilde σ - ndKappaZero κ₀ L₀ * c σ)) := by
        rw [ndAlpha_scale_mul_div hβκ hL₀, ndAlpha_mul_ndEpsilon_sq_scale hβκ hL₀,
          ndKappaZero_coupling_scale (κTilde σ) (c σ) hL₀]
    _ = (βκ / L₀ ^ 2) *
          (ndAlpha α βκ L₀ *
            (doubleWellDeriv (c σ) - (ndEpsilon ε L₀) ^ 2 * arcDeriv2 hTilde c σ) -
            ndKappaZero κ₀ L₀ * (κTilde σ - ndKappaZero κ₀ L₀ * c σ)) := by ring

/-! ### Section 2: Periodic Integration by Parts and Pointwise/Integral Variation Identities -/

/-- If `f = deriv F` on `[0, 2π]` with `F (2π) = F 0`, then `∫ σ in 0..2π, f σ = 0`. -/
theorem integral_eq_zero_of_eq_deriv_of_two_pi_eq {F f : ℝ → ℝ}
    (hdiff : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ F σ)
    (heq : ∀ σ ∈ uIcc 0 (2 * π), f σ = deriv F σ)
    (hint : IntervalIntegrable f volume 0 (2 * π)) (hper : F (2 * π) = F 0) :
    (∫ σ in 0..(2 * π), f σ) = 0 := by
  rw [integral_eq_sub_of_hasDerivAt (fun σ hσ ↦ (heq σ hσ).symm ▸ (hdiff σ hσ).hasDerivAt) hint,
    hper, sub_self]

/-- The integral over $[0, 2\pi]$ of $\partial_\sigma F$ vanishes whenever $F(2\pi) = F(0)$. -/
theorem integral_deriv_eq_zero_of_two_pi_eq {F : ℝ → ℝ}
    (hdiff : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ F σ)
    (hint : IntervalIntegrable (deriv F) volume 0 (2 * π)) (hper : F (2 * π) = F 0) :
    (∫ σ in 0..(2 * π), deriv F σ) = 0 :=
  integral_eq_zero_of_eq_deriv_of_two_pi_eq hdiff (fun _ _ ↦ rfl) hint hper

/-- Pointwise arclength Leibniz rule $f(\partial_s g)h + (\partial_s f)gh = \partial_\sigma(fg)$. -/
theorem mul_arcDeriv_add_arcDeriv_mul_eq_deriv {h f g : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hf : DifferentiableAt ℝ f σ) (hg : DifferentiableAt ℝ g σ) :
    f σ * arcDeriv h g σ * h σ + arcDeriv h f σ * g σ * h σ = deriv (fun s ↦ f s * g s) σ := by
  have hprod : HasDerivAt (fun s ↦ f s * g s) _ σ := hf.hasDerivAt.mul hg.hasDerivAt
  rw [hprod.deriv, ← mul_arcDeriv_eq_deriv h f hh, ← mul_arcDeriv_eq_deriv h g hh]
  ring

/-- Arclength integration by parts on $[0, 2\pi]$ for periodic functions. -/
theorem integral_mul_arcDeriv_mul_eq_neg {h f g : ℝ → ℝ} (hh : ∀ σ ∈ uIcc 0 (2 * π), h σ ≠ 0)
    (hf : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ f σ)
    (hg : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ g σ)
    (hint1 : IntervalIntegrable (fun σ ↦ f σ * arcDeriv h g σ * h σ) volume 0 (2 * π))
    (hint2 : IntervalIntegrable (fun σ ↦ arcDeriv h f σ * g σ * h σ) volume 0 (2 * π))
    (hper_f : f (2 * π) = f 0) (hper_g : g (2 * π) = g 0) :
    (∫ σ in 0..(2 * π), f σ * arcDeriv h g σ * h σ) =
      -∫ σ in 0..(2 * π), arcDeriv h f σ * g σ * h σ := by
  rw [← add_eq_zero_iff_eq_neg, ← intervalIntegral.integral_add hint1 hint2]
  exact integral_eq_zero_of_eq_deriv_of_two_pi_eq (F := fun s ↦ f s * g s)
    (fun σ hσ ↦ (hf σ hσ).mul (hg σ hσ))
    (fun σ hσ ↦ mul_arcDeriv_add_arcDeriv_mul_eq_deriv (hh σ hσ) (hf σ hσ) (hg σ hσ))
    (hint1.add hint2) (by rw [hper_f, hper_g])

/-- Pointwise stretching variation identity with boundary flux $\beta(h - h_0)\xi$. -/
theorem stretchVariation_eq_add_deriv (β : ℝ) {h₀ h κ ξ η : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hstr : DifferentiableAt ℝ (fun s ↦ β * (h s - h₀ s)) σ) (hξ : DifferentiableAt ℝ ξ σ) :
    β * (h σ - h₀ σ) * stretchEvolutionRate h κ ξ η σ =
      (stretchForceT β h₀ h σ * ξ σ + stretchForceN β h₀ h κ σ * η σ) * h σ +
        deriv (fun s ↦ β * (h s - h₀ s) * ξ s) σ := by
  have hprod : HasDerivAt (fun s ↦ (β * (h s - h₀ s)) * ξ s) _ σ :=
    hstr.hasDerivAt.mul hξ.hasDerivAt
  unfold stretchForceT stretchForceN
  rw [hprod.deriv, stretchEvolutionRate_eq_deriv_sub hh,
    ← mul_arcDeriv_eq_deriv h (fun s ↦ β * (h s - h₀ s)) hh]
  ring

/-- Periodic integral first-variation identity for the stretching energy on a closed loop. -/
theorem integral_stretchVariation_eq (β : ℝ) {h₀ h κ ξ η : ℝ → ℝ}
    (hh : ∀ σ ∈ uIcc 0 (2 * π), h σ ≠ 0)
    (hstr : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ (fun s ↦ β * (h s - h₀ s)) σ)
    (hξ : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ ξ σ)
    (hint_var : IntervalIntegrable (fun σ ↦ β * (h σ - h₀ σ) * stretchEvolutionRate h κ ξ η σ)
      volume 0 (2 * π))
    (hint_force : IntervalIntegrable (fun σ ↦
      (stretchForceT β h₀ h σ * ξ σ + stretchForceN β h₀ h κ σ * η σ) * h σ) volume 0 (2 * π))
    (hper : β * (h (2 * π) - h₀ (2 * π)) * ξ (2 * π) = β * (h 0 - h₀ 0) * ξ 0) :
    (∫ σ in 0..(2 * π), β * (h σ - h₀ σ) * stretchEvolutionRate h κ ξ η σ) =
      ∫ σ in 0..(2 * π), (stretchForceT β h₀ h σ * ξ σ + stretchForceN β h₀ h κ σ * η σ) * h σ := by
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hint_var hint_force]
  exact integral_eq_zero_of_eq_deriv_of_two_pi_eq (F := fun s ↦ β * (h s - h₀ s) * ξ s)
    (fun σ hσ ↦ (hstr σ hσ).mul (hξ σ hσ))
    (fun σ hσ ↦ by
      linarith [stretchVariation_eq_add_deriv β (κ := κ) (η := η) (hh σ hσ) (hstr σ hσ)
        (hξ σ hσ)])
    (hint_var.sub hint_force) hper

/-- Boundary flux $B_{\mathrm{bend}}$ for the Helfrich bending variation. -/
noncomputable def bendBoundaryFlux (κ₀ : ℝ) (h κ c ξ η : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (κ σ - κ₀ * c σ) ^ 2 + κ₀ * c σ * (κ σ - κ₀ * c σ)) * ξ σ +
    (κ σ - κ₀ * c σ) * arcDeriv h η σ - arcDeriv h (fun s ↦ κ s - κ₀ * c s) σ * η σ

/-- Continuity of `bendBoundaryFlux κ₀ h κ c ξ η`. -/
@[fun_prop]
theorem continuous_bendBoundaryFlux (κ₀ : ℝ) {h κ c ξ η : ℝ → ℝ}
    (hκ : Continuous κ) (hc : Continuous c) (hξ : Continuous ξ) (hη : Continuous η)
    (hdη : Continuous (arcDeriv h η))
    (hdG : Continuous (arcDeriv h (fun s ↦ κ s - κ₀ * c s))) :
    Continuous (bendBoundaryFlux κ₀ h κ c ξ η) := by
  unfold bendBoundaryFlux
  have hG : Continuous (fun s ↦ κ s - κ₀ * c s) := hκ.sub (continuous_const.mul hc)
  exact ((((continuous_const.mul (hG.pow 2)).add ((continuous_const.mul hc).mul hG)).mul hξ).add
    (hG.mul hdη)).sub (hdG.mul hη)

/-- Differentiability of `bendBoundaryFlux` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_bendBoundaryFlux (κ₀ : ℝ) {h κ c ξ η : ℝ → ℝ} {σ : ℝ}
    (hκ : DifferentiableAt ℝ κ σ) (hc : DifferentiableAt ℝ c σ) (hξ : DifferentiableAt ℝ ξ σ)
    (hη : DifferentiableAt ℝ η σ) (hdη : DifferentiableAt ℝ (arcDeriv h η) σ)
    (hdG : DifferentiableAt ℝ (arcDeriv h (fun s ↦ κ s - κ₀ * c s)) σ) :
    DifferentiableAt ℝ (bendBoundaryFlux κ₀ h κ c ξ η) σ := by
  unfold bendBoundaryFlux
  have hG : DifferentiableAt ℝ (fun s ↦ κ s - κ₀ * c s) σ := hκ.sub (hc.const_mul κ₀)
  exact (((((hG.pow 2).const_mul (1 / 2 : ℝ)).add ((hc.const_mul κ₀).mul hG)).mul hξ).add
    (hG.mul hdη)).sub (hdG.mul hη)

/-- Smoothness ($C^n$) of `bendBoundaryFlux κ₀ h κ c ξ η`. -/
@[fun_prop]
theorem contDiff_bendBoundaryFlux {n : WithTop ℕ∞} (κ₀ : ℝ) {h κ c ξ η : ℝ → ℝ}
    (hκ : ContDiff ℝ n κ) (hc : ContDiff ℝ n c) (hξ : ContDiff ℝ n ξ) (hη : ContDiff ℝ n η)
    (hdη : ContDiff ℝ n (arcDeriv h η))
    (hdG : ContDiff ℝ n (arcDeriv h (fun s ↦ κ s - κ₀ * c s))) :
    ContDiff ℝ n (bendBoundaryFlux κ₀ h κ c ξ η) := by
  unfold bendBoundaryFlux
  have hG : ContDiff ℝ n (fun s ↦ κ s - κ₀ * c s) := hκ.sub (contDiff_const.mul hc)
  exact ((((contDiff_const.mul (hG.pow 2)).add ((contDiff_const.mul hc).mul hG)).mul hξ).add
    (hG.mul hdη)).sub (hdG.mul hη)

/-- Periodicity of `bendBoundaryFlux κ₀ h κ c ξ η` for $P$-periodic inputs. -/
theorem periodic_bendBoundaryFlux (κ₀ : ℝ) {h κ c ξ η : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hκ : κ.Periodic P) (hc : c.Periodic P)
    (hξ : ξ.Periodic P) (hη : η.Periodic P) :
    (bendBoundaryFlux κ₀ h κ c ξ η).Periodic P := fun σ ↦ by
  have hper_G : (fun s ↦ κ s - κ₀ * c s).Periodic P := fun s ↦ by dsimp only; rw [hκ s, hc s]
  unfold bendBoundaryFlux
  rw [hκ σ, hc σ, hξ σ, hη σ, periodic_arcDeriv hh hη σ, periodic_arcDeriv hh hper_G σ]

/-- Pointwise Helfrich bending variation decomposition with boundary flux $B_{\mathrm{bend}}$. -/
theorem bendVariation_eq_add_deriv (κ₀ : ℝ) {h κ c ξ η : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hκ : DifferentiableAt ℝ κ σ) (hc : DifferentiableAt ℝ c σ) (hξ : DifferentiableAt ℝ ξ σ)
    (hη : DifferentiableAt ℝ η σ) (hdη : DifferentiableAt ℝ (arcDeriv h η) σ)
    (hdG : DifferentiableAt ℝ (arcDeriv h (fun s ↦ κ s - κ₀ * c s)) σ) :
    (κ σ - κ₀ * c σ) *
        (curvatureEvolutionRate h κ ξ η σ - κ₀ * (-c σ * (arcDeriv h ξ σ - κ σ * η σ))) * h σ +
      (1 / 2 : ℝ) * (κ σ - κ₀ * c σ) ^ 2 * stretchEvolutionRate h κ ξ η σ =
    (bendForceT κ₀ h κ c σ * ξ σ + bendForceN κ₀ h κ c σ * η σ) * h σ +
      deriv (bendBoundaryFlux κ₀ h κ c ξ η) σ := by
  have hG : HasDerivAt (fun s ↦ κ s - κ₀ * c s) _ σ := hκ.hasDerivAt.sub (hc.hasDerivAt.const_mul _)
  have hB : HasDerivAt (bendBoundaryFlux κ₀ h κ c ξ η) _ σ :=
    ((((hG.pow 2).const_mul (1 / 2 : ℝ)).add ((hc.hasDerivAt.const_mul κ₀).mul hG)).mul
      hξ.hasDerivAt).add (hG.mul hdη.hasDerivAt) |>.sub (hdG.hasDerivAt.mul hη.hasDerivAt)
  have haG : arcDeriv h (fun s ↦ κ s - κ₀ * c s) σ = arcDeriv h κ σ - κ₀ * arcDeriv h c σ := by
    rw [arcDeriv_sub hκ (hc.const_mul κ₀), arcDeriv_const_mul]
  have hcurv : (κ σ - κ₀ * c σ) *
      (curvatureEvolutionRate h κ ξ η σ - κ₀ * (-c σ * (arcDeriv h ξ σ - κ σ * η σ))) * h σ =
    (κ σ - κ₀ * c σ) * (curvatureEvolutionRate h κ ξ η σ * h σ) +
      (κ σ - κ₀ * c σ) * κ₀ * c σ * ((arcDeriv h ξ σ - κ σ * η σ) * h σ) := by ring
  unfold bendForceT bendForceN
  rw [hcurv, curvatureEvolutionRate_mul_stretch hh, sub_mul_eq_stretchEvolutionRate,
    stretchEvolutionRate_eq_deriv_sub hh, hB.deriv, ← mul_arcDeriv_eq_deriv h κ hh,
    ← mul_arcDeriv_eq_deriv h c hh, ← mul_arcDeriv_eq_deriv h η hh,
    ← mul_arcDeriv2_eq_deriv h (fun s ↦ κ s - κ₀ * c s) hh, haG]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  ring

/-- Periodic integral first-variation identity for the Helfrich bending energy on a closed loop. -/
theorem integral_bendVariation_eq (κ₀ : ℝ) {h κ c ξ η : ℝ → ℝ}
    (hh : ∀ σ ∈ uIcc 0 (2 * π), h σ ≠ 0) (hκ : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ κ σ)
    (hc : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ c σ)
    (hξ : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ ξ σ)
    (hη : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ η σ)
    (hdη : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ (arcDeriv h η) σ)
    (hdG : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ (arcDeriv h (fun s ↦ κ s - κ₀ * c s)) σ)
    (hint_var : IntervalIntegrable (fun σ ↦ (κ σ - κ₀ * c σ) *
        (curvatureEvolutionRate h κ ξ η σ - κ₀ * (-c σ * (arcDeriv h ξ σ - κ σ * η σ))) * h σ +
      (1 / 2 : ℝ) * (κ σ - κ₀ * c σ) ^ 2 * stretchEvolutionRate h κ ξ η σ) volume 0 (2 * π))
    (hint_force : IntervalIntegrable
      (fun σ ↦ (bendForceT κ₀ h κ c σ * ξ σ + bendForceN κ₀ h κ c σ * η σ) * h σ) volume 0 (2 * π))
    (hper : bendBoundaryFlux κ₀ h κ c ξ η (2 * π) = bendBoundaryFlux κ₀ h κ c ξ η 0) :
    (∫ σ in 0..(2 * π), ((κ σ - κ₀ * c σ) *
          (curvatureEvolutionRate h κ ξ η σ - κ₀ * (-c σ * (arcDeriv h ξ σ - κ σ * η σ))) * h σ +
        (1 / 2 : ℝ) * (κ σ - κ₀ * c σ) ^ 2 * stretchEvolutionRate h κ ξ η σ)) =
      ∫ σ in 0..(2 * π), (bendForceT κ₀ h κ c σ * ξ σ + bendForceN κ₀ h κ c σ * η σ) * h σ := by
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hint_var hint_force]
  exact integral_eq_zero_of_eq_deriv_of_two_pi_eq (fun σ hσ ↦ differentiableAt_bendBoundaryFlux κ₀
    (hκ σ hσ) (hc σ hσ) (hξ σ hσ) (hη σ hσ) (hdη σ hσ) (hdG σ hσ))
    (fun σ hσ ↦ by
      linarith [bendVariation_eq_add_deriv κ₀ (hh σ hσ) (hκ σ hσ) (hc σ hσ) (hξ σ hσ)
        (hη σ hσ) (hdη σ hσ) (hdG σ hσ)])
    (hint_var.sub hint_force) hper

/-- Pointwise identity reducing the geometric field variation to $-\alpha\mathcal{P}\delta h$. -/
theorem fieldVariation_eq_neg_chemStress_mul_stretchEvolutionRate (α ε : ℝ) (h κ c ξ η : ℝ → ℝ)
    (σ : ℝ) : α * ((fieldChemPotential ε h c σ * (-c σ * (arcDeriv h ξ σ - κ σ * η σ)) +
        (fieldEnergyDensity ε h c σ - ε ^ 2 * (arcDeriv h c σ) ^ 2) *
          (arcDeriv h ξ σ - κ σ * η σ)) * h σ) =
      -α * chemStress ε h c σ * stretchEvolutionRate h κ ξ η σ := by
  unfold chemStress
  rw [← sub_mul_eq_stretchEvolutionRate h κ ξ η σ]
  ring

/-- Pointwise chemical-stress divergence identity with boundary flux $\alpha\mathcal{P}\xi$. -/
theorem neg_chemStress_mul_stretchEvolutionRate_eq_sub_deriv (α ε : ℝ) {h c ξ : ℝ → ℝ}
    (κ η : ℝ → ℝ) {σ : ℝ} (hh : h σ ≠ 0) (hP : DifferentiableAt ℝ (chemStress ε h c) σ)
    (hξ : DifferentiableAt ℝ ξ σ) : -α * chemStress ε h c σ * stretchEvolutionRate h κ ξ η σ =
      (fieldForceT α ε h c σ * ξ σ + fieldForceN α ε h κ c σ * η σ) * h σ -
        deriv (fun s ↦ α * chemStress ε h c s * ξ s) σ := by
  have hprod : HasDerivAt (fun s ↦ (α * chemStress ε h c s) * ξ s) _ σ :=
    (hP.hasDerivAt.const_mul α).mul hξ.hasDerivAt
  unfold fieldForceT fieldForceN
  rw [hprod.deriv, stretchEvolutionRate_eq_deriv_sub hh,
    ← mul_arcDeriv_eq_deriv h (chemStress ε h c) hh]
  ring

/-- Combined pointwise divergence decomposition for the composition-field energy variation. -/
theorem fieldVariation_eq_sub_deriv (α ε : ℝ) {h c ξ : ℝ → ℝ} (κ η : ℝ → ℝ) {σ : ℝ}
    (hh : h σ ≠ 0) (hP : DifferentiableAt ℝ (chemStress ε h c) σ) (hξ : DifferentiableAt ℝ ξ σ) :
    α * ((fieldChemPotential ε h c σ * (-c σ * (arcDeriv h ξ σ - κ σ * η σ)) +
        (fieldEnergyDensity ε h c σ - ε ^ 2 * (arcDeriv h c σ) ^ 2) *
          (arcDeriv h ξ σ - κ σ * η σ)) * h σ) =
      (fieldForceT α ε h c σ * ξ σ + fieldForceN α ε h κ c σ * η σ) * h σ -
        deriv (fun s ↦ α * chemStress ε h c s * ξ s) σ := by
  rw [fieldVariation_eq_neg_chemStress_mul_stretchEvolutionRate,
    neg_chemStress_mul_stretchEvolutionRate_eq_sub_deriv α ε κ η hh hP hξ]

/-- Pointwise first-variation decomposition of the Cahn-Hilliard field energy density under an
arbitrary concentration rate $\delta c = -c(\partial_s v_t - \kappa v_n) + \delta c_{\mathrm{rel}}$
and stretch rate $\partial_t h = h(\partial_s v_t - \kappa v_n)$. -/
theorem fieldVariation_rel_eq_add_deriv (α ε : ℝ) {h κ c dc vt vn δc_rel : ℝ → ℝ} {σ : ℝ}
    (hh : h σ ≠ 0) (hdc_eq : dc σ = -c σ * (arcDeriv h vt σ - κ σ * vn σ) + δc_rel σ)
    (hadc : DifferentiableAt ℝ (arcDeriv h c) σ) (hdc : DifferentiableAt ℝ dc σ)
    (hP : DifferentiableAt ℝ (chemStress ε h c) σ) (hvt : DifferentiableAt ℝ vt σ) :
    α * ((doubleWellDeriv (c σ) * dc σ +
        ε ^ 2 * arcDeriv h c σ *
          (-(arcDeriv h vt σ - κ σ * vn σ) * arcDeriv h c σ + arcDeriv h dc σ)) * h σ +
        (doubleWell (c σ) + (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) *
          stretchEvolutionRate h κ vt vn σ) =
      ((fieldForceT α ε h c σ * vt σ + fieldForceN α ε h κ c σ * vn σ) * h σ +
        (α * fieldChemPotential ε h c σ) * δc_rel σ * h σ) +
      deriv (fun s ↦ α * ε ^ 2 * arcDeriv h c s * dc s - α * chemStress ε h c s * vt s) σ := by
  have hflux : HasDerivAt
      (fun s ↦ α * ε ^ 2 * arcDeriv h c s * dc s - α * chemStress ε h c s * vt s) _ σ :=
    ((hadc.hasDerivAt.const_mul (α * ε ^ 2)).mul hdc.hasDerivAt).sub
      ((hP.hasDerivAt.const_mul α).mul hvt.hasDerivAt)
  unfold fieldForceT fieldForceN fieldChemPotential
  rw [hflux.deriv, chemStress_eq, ← mul_arcDeriv2_eq_deriv h c hh,
    ← mul_arcDeriv_eq_deriv h dc hh, ← mul_arcDeriv_eq_deriv h (chemStress ε h c) hh,
    ← mul_arcDeriv_eq_deriv h vt hh, ← sub_mul_eq_stretchEvolutionRate h κ vt vn σ, hdc_eq]
  ring

/-- Periodic integral first-variation identity for the Cahn-Hilliard field energy on a loop. -/
theorem integral_fieldVariation_eq (α ε : ℝ) {h κ c ξ η : ℝ → ℝ}
    (hh : ∀ σ ∈ uIcc 0 (2 * π), h σ ≠ 0) (hξ : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ ξ σ)
    (hP : ∀ σ ∈ uIcc 0 (2 * π), DifferentiableAt ℝ (chemStress ε h c) σ)
    (hint_var : IntervalIntegrable (fun σ ↦ -α * chemStress ε h c σ *
      stretchEvolutionRate h κ ξ η σ) volume 0 (2 * π))
    (hint_force : IntervalIntegrable (fun σ ↦
      (fieldForceT α ε h c σ * ξ σ + fieldForceN α ε h κ c σ * η σ) * h σ) volume 0 (2 * π))
    (hper : α * chemStress ε h c (2 * π) * ξ (2 * π) = α * chemStress ε h c 0 * ξ 0) :
    (∫ σ in 0..(2 * π), -α * chemStress ε h c σ * stretchEvolutionRate h κ ξ η σ) =
      ∫ σ in 0..(2 * π), (fieldForceT α ε h c σ * ξ σ + fieldForceN α ε h κ c σ * η σ) * h σ := by
  rw [eq_comm, ← sub_eq_zero, ← intervalIntegral.integral_sub hint_force hint_var]
  exact integral_eq_zero_of_eq_deriv_of_two_pi_eq (F := fun s ↦ α * chemStress ε h c s * ξ s)
    (fun σ hσ ↦ ((hP σ hσ).const_mul α).mul (hξ σ hσ))
    (fun σ hσ ↦ by
      linarith [neg_chemStress_mul_stretchEvolutionRate_eq_sub_deriv α ε κ η (hh σ hσ)
        (hP σ hσ) (hξ σ hσ)])
    (hint_force.sub hint_var) hper

end Papers.arxiv_2602_22977
