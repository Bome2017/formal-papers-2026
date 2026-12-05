module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Kun Xu, "Wave-Particle
   Decomposition for Kinetic Equations I: Theory and Numerics", arXiv:2606.26915 (v1),
   https://arxiv.org/abs/2606.26915v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ShakhovMaxwellian
public import Papers.arxiv_2606_26915.KineticHorizon
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collision Invariants and Macroscopic Moment Balance Laws

This module formalizes the velocity-moment structure and macroscopic PDE balance laws of
Sections 2.1–2.4 of Liu and Xu (`arXiv:2606.26915v1`, `wpd.tex`), establishing:
- Collision invariants $\boldsymbol{\psi}(\boldsymbol{\xi}) = (1, \boldsymbol{\xi},
  \frac{1}{2}\lVert\boldsymbol{\xi}\rVert^2)$, conservative moments
  $\mathbf{U} = (\rho, \rho\boldsymbol{u}, \rho E)$, peculiar heat-flux moment
  (`eq:heat_flux_def`), and conservative invariance together with Prandtl heat-flux relaxation
  for the Maxwellian and Shakhov relaxation targets (`eq:target_conservation_general`,
  `eq:shakhov_conservation`).
- Differentiation under the velocity integral (`moment_transport_divergence_eq`), proving
  $\partial_t \langle \psi h \rangle + \nabla_{\boldsymbol{x}} \cdot \langle \boldsymbol{\xi}\psi h
  \rangle = \langle \psi D_t h \rangle$.
- Macroscopic PDE moment balance laws for the wave operator $\mathcal{W}_{\mathcal{T}}$
  (`eq:W_moment_equation`, `eq:W_moment_component`) and particle operator
  $\mathcal{P}_{\mathcal{T}}$ (`eq:P_moment_equation`, `eq:P_moment_component`), exact
  cancellation of internal relaxation transfer and local-horizon exchange
  (`eq:wp_moment_exchange`), and the source-free total macroscopic conservation system
  (`eq:macro_conservation`, `eq:total_flux_split`).
-/

public section

namespace Papers.arxiv_2606_26915

open MeasureTheory KineticTransport Filter Topology Set

section CollisionInvariantsAndMoments

/-- Mass collision invariant $\psi_0(\boldsymbol{\xi}) = 1$. -/
def collisionInvariantMass {d : ℕ} (_ξ : EuclideanSpace ℝ (Fin d)) : ℝ := 1

theorem collisionInvariantMass_def {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    collisionInvariantMass ξ = 1 := by
  unfold collisionInvariantMass; rfl

/-- $m$-th momentum collision invariant $\psi_m(\boldsymbol{\xi}) = \xi_m$. -/
def collisionInvariantMomentum {d : ℕ} (m : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ξ.ofLp m

theorem collisionInvariantMomentum_def {d : ℕ} (m : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    collisionInvariantMomentum m ξ = ξ.ofLp m := by
  unfold collisionInvariantMomentum; rfl

/-- Kinetic energy collision invariant
$\psi_{d+1}(\boldsymbol{\xi}) = \frac{1}{2}\lVert \boldsymbol{\xi} \rVert^2$. -/
noncomputable def collisionInvariantEnergy {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖ξ‖ ^ 2

theorem collisionInvariantEnergy_def {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    collisionInvariantEnergy ξ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  unfold collisionInvariantEnergy; rfl

/-- Velocity-space moment bracket $\langle \phi \rangle = \int_{\mathbb{R}^d} \phi(\boldsymbol{\xi})
\,\mathrm{d}\boldsymbol{\xi}$. -/
noncomputable def velocityMoment {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), φ ξ

theorem velocityMoment_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    velocityMoment φ = ∫ ξ : EuclideanSpace ℝ (Fin d), φ ξ := by
  unfold velocityMoment; rfl

/-- Macroscopic mass density $\rho = \langle f \rangle$. -/
noncomputable def massDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  velocityMoment f

theorem massDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    massDensity f = ∫ ξ : EuclideanSpace ℝ (Fin d), f ξ := by
  unfold massDensity velocityMoment; rfl

theorem massDensity_const_mul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    massDensity (fun ξ ↦ c * f ξ) = c * massDensity f := by
  unfold massDensity velocityMoment
  exact integral_const_mul c f

/-- Macroscopic momentum density $(\rho u)_m = \langle \xi_m f \rangle$. -/
noncomputable def momentumDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : Fin d) : ℝ :=
  velocityMoment (fun ξ ↦ collisionInvariantMomentum m ξ * f ξ)

theorem momentumDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : Fin d) :
    momentumDensity f m = ∫ ξ : EuclideanSpace ℝ (Fin d), ξ.ofLp m * f ξ := by
  unfold momentumDensity velocityMoment collisionInvariantMomentum; rfl

/-- Macroscopic total energy density
$\rho E = \langle \frac{1}{2}\lVert \boldsymbol{\xi} \rVert^2 f \rangle$. -/
noncomputable def totalEnergyDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  velocityMoment (fun ξ ↦ collisionInvariantEnergy ξ * f ξ)

theorem totalEnergyDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalEnergyDensity f = ∫ ξ : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * f ξ := by
  unfold totalEnergyDensity velocityMoment collisionInvariantEnergy; rfl

/-- Macroscopic peculiar heat-flux moment
$q_m = \langle \frac{1}{2}\lVert \boldsymbol{\xi} - \boldsymbol{u}\rVert^2
(\xi_m - u_m) f \rangle$ (`wpd.tex`, Eq. `(eq:heat_flux_def)`). -/
noncomputable def peculiarHeatFlux {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (m : Fin d) : ℝ :=
  velocityMoment (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - u‖ ^ 2 * (ξ - u).ofLp m * f ξ)

/-- Macroscopic mass flux component $F_l^\rho = \langle \xi_l f \rangle$. -/
noncomputable def massFlux {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d) : ℝ :=
  velocityMoment (fun ξ ↦ ξ.ofLp l * f ξ)

theorem massFlux_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d) :
    massFlux f l = ∫ ξ : EuclideanSpace ℝ (Fin d), ξ.ofLp l * f ξ := by
  unfold massFlux velocityMoment; rfl

theorem massFlux_const_mul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d) :
    massFlux (fun ξ ↦ c * f ξ) l = c * massFlux f l := by
  unfold massFlux velocityMoment
  have h : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp l * (c * f ξ)) =
      fun ξ ↦ c * (ξ.ofLp l * f ξ) := by ext ξ; ring
  rw [h, integral_const_mul]

/-- Macroscopic momentum flux component $F_{ml}^{\rho u} = \langle \xi_m \xi_l f \rangle$. -/
noncomputable def momentumFlux {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (m l : Fin d) : ℝ :=
  velocityMoment (fun ξ ↦ ξ.ofLp m * ξ.ofLp l * f ξ)

theorem momentumFlux_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (m l : Fin d) :
    momentumFlux f m l = ∫ ξ : EuclideanSpace ℝ (Fin d), ξ.ofLp m * ξ.ofLp l * f ξ := by
  unfold momentumFlux velocityMoment; rfl

theorem momentumFlux_const_mul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (m l : Fin d) :
    momentumFlux (fun ξ ↦ c * f ξ) m l = c * momentumFlux f m l := by
  unfold momentumFlux velocityMoment
  have h : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp m * ξ.ofLp l * (c * f ξ)) =
      fun ξ ↦ c * (ξ.ofLp m * ξ.ofLp l * f ξ) := by ext ξ; ring
  rw [h, integral_const_mul]

/-- Macroscopic energy flux component
$F_l^{\rho E} = \langle \frac{1}{2}\lVert \boldsymbol{\xi} \rVert^2 \xi_l f \rangle$. -/
noncomputable def energyFlux {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d) : ℝ :=
  velocityMoment (fun ξ ↦ collisionInvariantEnergy ξ * ξ.ofLp l * f ξ)

theorem energyFlux_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d) :
    energyFlux f l =
      ∫ ξ : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * ξ.ofLp l * f ξ := by
  unfold energyFlux velocityMoment collisionInvariantEnergy; rfl

theorem energyFlux_const_mul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d) :
    energyFlux (fun ξ ↦ c * f ξ) l = c * energyFlux f l := by
  unfold energyFlux velocityMoment
  have h : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ collisionInvariantEnergy ξ * ξ.ofLp l * (c * f ξ)) =
      fun ξ ↦ c * (collisionInvariantEnergy ξ * ξ.ofLp l * f ξ) := by ext ξ; ring
  rw [h, integral_const_mul]

/-- Mass conservation of the $d$-dimensional global Maxwellian
(`eq:target_conservation_general`). -/
theorem massDensity_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {RT : ℝ} (hRT : 0 < RT) :
    massDensity (globalMaxwellian ρ u RT) = ρ := by
  unfold massDensity velocityMoment
  exact integral_globalMaxwellian ρ u hRT

/-- Momentum conservation of the $d$-dimensional global Maxwellian
(`eq:target_conservation_general`). -/
theorem momentumDensity_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {RT : ℝ} (hRT : 0 < RT) (m : Fin d) :
    momentumDensity (globalMaxwellian ρ u RT) m = ρ * u.ofLp m := by
  unfold momentumDensity velocityMoment collisionInvariantMomentum
  exact integral_coord_mul_globalMaxwellian ρ u hRT m

/-- Energy conservation of the $d$-dimensional global Maxwellian
(`eq:target_conservation_general`). -/
theorem totalEnergyDensity_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {RT : ℝ} (hRT : 0 < RT) :
    totalEnergyDensity (globalMaxwellian ρ u RT) =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + ((d : ℝ) / 2) * ρ * RT := by
  unfold totalEnergyDensity velocityMoment collisionInvariantEnergy
  exact integral_kineticEnergy_mul_globalMaxwellian ρ u hRT

/-- Mass conservation of the 3D Shakhov relaxation target (`eq:shakhov_conservation`). -/
theorem massDensity_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) :
    massDensity (shakhovTarget Pr ρ u T R q) = ρ := by
  unfold massDensity velocityMoment
  exact integral_shakhovTarget Pr hρ u hT hR q

/-- Momentum conservation of the 3D Shakhov relaxation target (`eq:shakhov_conservation`). -/
theorem momentumDensity_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    momentumDensity (shakhovTarget Pr ρ u T R q) m = ρ * u.ofLp m := by
  unfold momentumDensity velocityMoment collisionInvariantMomentum
  exact integral_coord_mul_shakhovTarget Pr hρ u hT hR q m

/-- Energy conservation of the 3D Shakhov relaxation target (`eq:shakhov_conservation`). -/
theorem totalEnergyDensity_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) :
    totalEnergyDensity (shakhovTarget Pr ρ u T R q) =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + (3 / 2 : ℝ) * ρ * (R * T) := by
  unfold totalEnergyDensity velocityMoment collisionInvariantEnergy
  exact integral_kineticEnergy_mul_shakhovTarget Pr hρ u hT hR q

/-- Heat-flux moment relaxation of the 3D Shakhov target (`wpd.tex`, Eqs. `(eq:shakhov_target)`
and `(eq:heat_flux_def)`): $\langle \frac{1}{2}|\boldsymbol{c}|^2 c_m \mathcal{G}_{\mathrm{Shakhov}}
\rangle = (1 - \Pr) q_m$. -/
theorem peculiarHeatFlux_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    peculiarHeatFlux (shakhovTarget Pr ρ u T R q) u m = (1 - Pr) * q.ofLp m := by
  unfold peculiarHeatFlux velocityMoment
  exact integral_heatFlux_mul_shakhovTarget Pr hρ u hT hR q m

/-- Exact conservative moment equivalence $\langle \boldsymbol{\psi} \mathcal{G}_{\mathrm{Shakhov}}
\rangle = \langle \boldsymbol{\psi} \mathcal{M} \rangle$ (`eq:shakhov_conservation`). -/
theorem shakhovTarget_conservative_invariance (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) :
    massDensity (shakhovTarget Pr ρ u T R q) = massDensity (globalMaxwellian ρ u (R * T)) ∧
      (∀ m : Fin 3, momentumDensity (shakhovTarget Pr ρ u T R q) m =
        momentumDensity (globalMaxwellian ρ u (R * T)) m) ∧
      totalEnergyDensity (shakhovTarget Pr ρ u T R q) =
        totalEnergyDensity (globalMaxwellian ρ u (R * T)) := by
  have hRT : 0 < R * T := mul_pos hR hT
  refine ⟨?_, fun m ↦ ?_, ?_⟩
  · rw [massDensity_shakhovTarget Pr hρ u hT hR q, massDensity_globalMaxwellian ρ u hRT]
  · rw [momentumDensity_shakhovTarget Pr hρ u hT hR q m,
      momentumDensity_globalMaxwellian ρ u hRT m]
  · rw [totalEnergyDensity_shakhovTarget Pr hρ u hT hR q,
      totalEnergyDensity_globalMaxwellian ρ u hRT]
    norm_num

/-- Conservative moment matching $\langle \boldsymbol{\psi}\mathcal{G}_{\mathrm{Shakhov}}\rangle
= \langle \boldsymbol{\psi} f \rangle$ (`wpd.tex`, Eq. `(eq:shakhov_conservation)`): when the
macroscopic parameters $(\rho, \boldsymbol{u}, T)$ are determined by the conservative moments of
$f$, the Shakhov target shares the exact mass, momentum, and total energy densities of $f$. -/
theorem shakhovTarget_matches_distribution_moments (Pr : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3))
    (hmass : massDensity f = ρ)
    (hmom : ∀ m : Fin 3, momentumDensity f m = ρ * u.ofLp m)
    (henergy : totalEnergyDensity f = (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + (3 / 2 : ℝ) * ρ * (R * T)) :
    massDensity (shakhovTarget Pr ρ u T R q) = massDensity f ∧
      (∀ m : Fin 3, momentumDensity (shakhovTarget Pr ρ u T R q) m = momentumDensity f m) ∧
      totalEnergyDensity (shakhovTarget Pr ρ u T R q) = totalEnergyDensity f := by
  exact ⟨(massDensity_shakhovTarget Pr hρ u hT hR q).trans hmass.symm,
    fun m ↦ (momentumDensity_shakhovTarget Pr hρ u hT hR q m).trans (hmom m).symm,
    (totalEnergyDensity_shakhovTarget Pr hρ u hT hR q).trans henergy.symm⟩

end CollisionInvariantsAndMoments

section MomentAdditivityAndExchange

/-- Additive splitting of mass density under $f = \mathcal{W} + \mathcal{P}$
(`eq:total_flux_split`). -/
theorem massDensity_add {d : ℕ} {W P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : Integrable W volume) (hP : Integrable P volume) :
    massDensity (fun ξ ↦ W ξ + P ξ) = massDensity W + massDensity P := by
  unfold massDensity velocityMoment
  exact integral_add hW hP

/-- Additive splitting of momentum density under $f = \mathcal{W} + \mathcal{P}$
(`eq:total_flux_split`). -/
theorem momentumDensity_add {d : ℕ} {W P : EuclideanSpace ℝ (Fin d) → ℝ} (m : Fin d)
    (hW : Integrable (fun ξ ↦ collisionInvariantMomentum m ξ * W ξ) volume)
    (hP : Integrable (fun ξ ↦ collisionInvariantMomentum m ξ * P ξ) volume) :
    momentumDensity (fun ξ ↦ W ξ + P ξ) m = momentumDensity W m + momentumDensity P m := by
  unfold momentumDensity velocityMoment
  simp_rw [mul_add]
  exact integral_add hW hP

/-- Additive splitting of total energy density under $f = \mathcal{W} + \mathcal{P}$
(`eq:total_flux_split`). -/
theorem totalEnergyDensity_add {d : ℕ} {W P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : Integrable (fun ξ ↦ collisionInvariantEnergy ξ * W ξ) volume)
    (hP : Integrable (fun ξ ↦ collisionInvariantEnergy ξ * P ξ) volume) :
    totalEnergyDensity (fun ξ ↦ W ξ + P ξ) = totalEnergyDensity W + totalEnergyDensity P := by
  unfold totalEnergyDensity velocityMoment
  simp_rw [mul_add]
  exact integral_add hW hP

/-- Additive splitting of mass flux $\mathbf{F}^\rho = \mathbf{F}_{\mathcal{W}}^\rho +
\mathbf{F}_{\mathcal{P}}^\rho$ (`eq:total_flux_split`). -/
theorem massFlux_add {d : ℕ} {W P : EuclideanSpace ℝ (Fin d) → ℝ} (l : Fin d)
    (hW : Integrable (fun ξ ↦ ξ.ofLp l * W ξ) volume)
    (hP : Integrable (fun ξ ↦ ξ.ofLp l * P ξ) volume) :
    massFlux (fun ξ ↦ W ξ + P ξ) l = massFlux W l + massFlux P l := by
  unfold massFlux velocityMoment
  simp_rw [mul_add]
  exact integral_add hW hP

/-- Additive splitting of momentum flux $\mathbf{F}^{\rho\boldsymbol{u}} =
\mathbf{F}_{\mathcal{W}}^{\rho\boldsymbol{u}} + \mathbf{F}_{\mathcal{P}}^{\rho\boldsymbol{u}}$
(`eq:total_flux_split`). -/
theorem momentumFlux_add {d : ℕ} {W P : EuclideanSpace ℝ (Fin d) → ℝ} (m l : Fin d)
    (hW : Integrable (fun ξ ↦ ξ.ofLp m * ξ.ofLp l * W ξ) volume)
    (hP : Integrable (fun ξ ↦ ξ.ofLp m * ξ.ofLp l * P ξ) volume) :
    momentumFlux (fun ξ ↦ W ξ + P ξ) m l = momentumFlux W m l + momentumFlux P m l := by
  unfold momentumFlux velocityMoment
  simp_rw [mul_add]
  exact integral_add hW hP

/-- Additive splitting of energy flux $\mathbf{F}^{\rho E} =
\mathbf{F}_{\mathcal{W}}^{\rho E} + \mathbf{F}_{\mathcal{P}}^{\rho E}$
(`eq:total_flux_split`). -/
theorem energyFlux_add {d : ℕ} {W P : EuclideanSpace ℝ (Fin d) → ℝ} (l : Fin d)
    (hW : Integrable (fun ξ ↦ collisionInvariantEnergy ξ * ξ.ofLp l * W ξ) volume)
    (hP : Integrable (fun ξ ↦ collisionInvariantEnergy ξ * ξ.ofLp l * P ξ) volume) :
    energyFlux (fun ξ ↦ W ξ + P ξ) l = energyFlux W l + energyFlux P l := by
  unfold energyFlux velocityMoment
  simp_rw [mul_add]
  exact integral_add hW hP

/-- Exact cancellation of internal relaxation transfer and local-horizon exchange between the
wave and particle macroscopic moment balances (`wpd.tex`, Eq. `(eq:wp_moment_exchange)`):
when $\mathbf{U} = \mathbf{U}_{\mathcal{W}} + \mathbf{U}_{\mathcal{P}}$,
$$\left(\frac{\mathbf{U} - \mathbf{U}_{\mathcal{W}}}{\tau_0}
  - \langle \boldsymbol{\psi}\mathcal{B}_{\mathcal{T}} \rangle\right)
+ \left(-\frac{\mathbf{U}_{\mathcal{P}}}{\tau_0}
  + \langle \boldsymbol{\psi}\mathcal{B}_{\mathcal{T}} \rangle\right) = 0.$$ -/
theorem wp_moment_exchange_cancellation {U UW UP τ0 Bmoment : ℝ}
    (hsplit : U = UW + UP) :
    ((U - UW) / τ0 - Bmoment) + (-UP / τ0 + Bmoment) = 0 := by
  rw [hsplit]
  ring

end MomentAdditivityAndExchange

section PDEMomentBalances

/-- Spatial directional derivative along the $l$-th coordinate axis
$\partial_{x_l} u(\boldsymbol{x})$. -/
noncomputable def spatialCoordDeriv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) : ℝ :=
  deriv (fun r : ℝ ↦ u (x + r • EuclideanSpace.single l 1)) 0

/-- Spatial divergence $\nabla_{\boldsymbol{x}} \cdot \mathbf{F}(\boldsymbol{x})
= \sum_{l=1}^d \partial_{x_l} F_l(\boldsymbol{x})$. -/
noncomputable def spatialDivergence {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l : Fin d, spatialCoordDeriv (fun y ↦ F y l) x l

/-- Local dominated Fréchet-differentiability condition ensuring differentiation under the
velocity-space integral for $\langle \psi h \rangle$ and $\langle \boldsymbol{\xi}\psi h \rangle$
at $(\boldsymbol{x}_0, t_0)$. -/
def HasDominatedMomentDeriv {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) : Prop :=
  AEStronglyMeasurable ψ volume ∧
    Integrable (fun ξ ↦ ψ ξ * h x₀ ξ t₀) volume ∧
    (∀ l : Fin d, Integrable (fun ξ ↦ ξ.ofLp l * ψ ξ * h x₀ ξ t₀) volume) ∧
    ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable bound volume ∧
      (∀ p ∈ Metric.ball (x₀, t₀) δ, AEStronglyMeasurable (fun ξ ↦ h p.1 ξ p.2) volume) ∧
      AEStronglyMeasurable
        (fun ξ ↦ fderiv ℝ (Function.uncurry fun y s ↦ h y ξ s) (x₀, t₀)) volume ∧
      (∀ ξ, ∀ p ∈ Metric.ball (x₀, t₀) δ,
        DifferentiableAt ℝ (Function.uncurry fun y s ↦ h y ξ s) p ∧
          (|ψ ξ| * (1 + ‖ξ‖)) *
            ‖fderiv ℝ (Function.uncurry fun y s ↦ h y ξ s) p‖ ≤ bound ξ)

@[simp]
theorem hasDominatedMomentDeriv_iff {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    HasDominatedMomentDeriv ψ h x₀ t₀ ↔
      AEStronglyMeasurable ψ volume ∧
        Integrable (fun ξ ↦ ψ ξ * h x₀ ξ t₀) volume ∧
        (∀ l : Fin d, Integrable (fun ξ ↦ ξ.ofLp l * ψ ξ * h x₀ ξ t₀) volume) ∧
        ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin d) → ℝ,
          Integrable bound volume ∧
          (∀ p ∈ Metric.ball (x₀, t₀) δ, AEStronglyMeasurable (fun ξ ↦ h p.1 ξ p.2) volume) ∧
          AEStronglyMeasurable
            (fun ξ ↦ fderiv ℝ (Function.uncurry fun y s ↦ h y ξ s) (x₀, t₀)) volume ∧
          (∀ ξ, ∀ p ∈ Metric.ball (x₀, t₀) δ,
            DifferentiableAt ℝ (Function.uncurry fun y s ↦ h y ξ s) p ∧
              (|ψ ξ| * (1 + ‖ξ‖)) *
                ‖fderiv ℝ (Function.uncurry fun y s ↦ h y ξ s) p‖ ≤ bound ξ) := by
  unfold HasDominatedMomentDeriv
  rfl

private lemma norm_euclidean_single_one {d : ℕ} (l : Fin d) :
    ‖(EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin d,
        ‖(EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp k‖ ^ 2 =
          if k = l then (1 : ℝ) else 0 := by
      intro k
      have hk : (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp k =
          if k = l then 1 else 0 := by
        change Pi.single (M := fun _ : Fin d ↦ ℝ) l (1 : ℝ) k = if k = l then 1 else 0
        exact Pi.single_apply l (1 : ℝ) k
      rw [hk]
      split_ifs <;> norm_num
    simp_rw [hterm]
    simp
  have hnn : 0 ≤ ‖(EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ := norm_nonneg _
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith

private lemma abs_coord_le_norm {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    |ξ.ofLp l| ≤ ‖ξ‖ := by
  have hsq : |ξ.ofLp l| ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : |ξ.ofLp l| ^ 2 = ‖ξ.ofLp l‖ ^ 2 := by rw [Real.norm_eq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖ξ.ofLp k‖) (Finset.mem_univ l)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg ξ) (by nlinarith)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]; exact hfa.add hfs_int
    · simp_rw [Finset.sum_insert ha]; rw [integral_add hfa hfs_int, hfs_eq]

/-- Linearity of `spatialDivergence` on coordinatewise differentiable flux fields. -/
theorem spatialDivergence_add {d : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ∀ l : Fin d,
      DifferentiableAt ℝ (fun r : ℝ ↦ F₁ (x₀ + r • EuclideanSpace.single l 1) l) 0)
    (h₂ : ∀ l : Fin d,
      DifferentiableAt ℝ (fun r : ℝ ↦ F₂ (x₀ + r • EuclideanSpace.single l 1) l) 0) :
    spatialDivergence (fun y l ↦ F₁ y l + F₂ y l) x₀ =
      spatialDivergence F₁ x₀ + spatialDivergence F₂ x₀ := by
  unfold spatialDivergence spatialCoordDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact ((h₁ l).hasDerivAt.add (h₂ l).hasDerivAt).deriv

/-- Differentiation under the velocity integral along molecular trajectories: exports
differentiability of the temporal moment and directional flux moments together with
$$\partial_t \langle \psi h \rangle(\boldsymbol{x}_0, t_0)
  + \nabla_{\boldsymbol{x}} \cdot \langle \boldsymbol{\xi}\psi h \rangle(\boldsymbol{x}_0, t_0)
  = \langle \psi D_t h \rangle(\boldsymbol{x}_0, t_0).$$ -/
theorem moment_transport_divergence_eq {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hdom : HasDominatedMomentDeriv ψ h x₀ t₀) :
    DifferentiableAt ℝ (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * h x₀ ξ s)) t₀ ∧
      (∀ l : Fin d, DifferentiableAt ℝ
        (fun r : ℝ ↦ velocityMoment
          (fun ξ ↦ ξ.ofLp l * ψ ξ * h (x₀ + r • EuclideanSpace.single l 1) ξ t₀)) 0) ∧
      Integrable (fun ξ ↦ ψ ξ * trajectoryDerivative (fun y s ↦ h y ξ s) x₀ ξ t₀) volume ∧
      deriv (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * h x₀ ξ s)) t₀ +
        spatialDivergence (fun y l ↦ velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * h y ξ t₀)) x₀ =
      velocityMoment (fun ξ ↦ ψ ξ * trajectoryDerivative (fun y s ↦ h y ξ s) x₀ ξ t₀) := by
  rcases hdom with ⟨hψ_meas, h_int0, h_flux_int0, δ, hδ, bound, hbound_int, hh_meas, hdf_meas,
    hdiff_bound⟩
  -- 1. Time derivative under the velocity integral
  let Ft : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s ξ ↦ ψ ξ * h x₀ ξ s
  let Ft' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s ξ ↦
    ψ ξ * fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, s) (0, 1)
  have hmem_t : ∀ s ∈ Metric.ball t₀ δ, (x₀, s) ∈ Metric.ball (x₀, t₀) δ := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact Metric.mem_ball.mp hs
  have hFt_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (Ft s) volume := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with s hs
    exact hψ_meas.mul (hh_meas (x₀, s) (hmem_t s hs))
  have hFt'_meas : AEStronglyMeasurable (Ft' t₀) volume := by
    have heval : AEStronglyMeasurable
        (fun ξ ↦ fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, t₀) (0, 1)) volume :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).continuous.comp_aestronglyMeasurable hdf_meas
    exact hψ_meas.mul heval
  have hFt_bound : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t₀ δ, ‖Ft' s ξ‖ ≤ bound ξ := by
    refine Eventually.of_forall fun ξ s hs ↦ ?_
    obtain ⟨_, hb⟩ := hdiff_bound ξ (x₀, s) (hmem_t s hs)
    let df := fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, s)
    have hnorm01 : ‖((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))‖ = 1 := by
      simp [Prod.norm_def]
    have hle1 : ‖df (0, 1)‖ ≤ ‖df‖ := by
      simpa [hnorm01] using df.le_opNorm ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))
    have hle2 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (df (0, 1))]
    calc
      |ψ ξ| * ‖df (0, 1)‖ ≤ |ψ ξ| * ‖df‖ :=
        mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
      _ = (|ψ ξ| * 1) * ‖df‖ := by ring
      _ ≤ (|ψ ξ| * (1 + ‖ξ‖)) * ‖df‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle2 (abs_nonneg _)) (norm_nonneg df)
      _ ≤ bound ξ := hb
  have hFt_diff : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t₀ δ, HasDerivAt (Ft · ξ) (Ft' s ξ) s := by
    refine Eventually.of_forall fun ξ s hs ↦ ?_
    obtain ⟨hd, _⟩ := hdiff_bound ξ (x₀, s) (hmem_t s hs)
    have hp : HasDerivAt (fun r : ℝ ↦ (x₀, r)) (0, (1 : ℝ)) s :=
      (hasDerivAt_const s x₀).prodMk (hasDerivAt_id s)
    have hc : HasDerivAt (fun r : ℝ ↦ h x₀ ξ r)
        (fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, s) (0, 1)) s := by
      simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s hp
    simpa [Ft, Ft'] using hc.const_mul (ψ ξ)
  obtain ⟨hFt'_int, hFt_hasDeriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ hδ) hFt_meas h_int0 hFt'_meas hFt_bound hbound_int hFt_diff
  -- 2. Spatial directional derivatives under the velocity integral
  have hFx_all : ∀ l : Fin d,
      Integrable (fun ξ ↦
        ξ.ofLp l * ψ ξ *
          fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, t₀)
            (EuclideanSpace.single l 1, 0)) volume ∧
      DifferentiableAt ℝ (fun r : ℝ ↦ velocityMoment
        (fun ξ ↦ ξ.ofLp l * ψ ξ * h (x₀ + r • EuclideanSpace.single l 1) ξ t₀)) 0 ∧
      spatialCoordDeriv (fun y ↦ velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * h y ξ t₀)) x₀ l =
        ∫ ξ, ξ.ofLp l * ψ ξ *
          fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, t₀)
            (EuclideanSpace.single l 1, 0) := by
    intro l
    let el : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single l 1
    have hel_norm : ‖el‖ = 1 := norm_euclidean_single_one l
    let Fx : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r ξ ↦ ξ.ofLp l * ψ ξ * h (x₀ + r • el) ξ t₀
    let Fx' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r ξ ↦
      ξ.ofLp l * ψ ξ *
        fderiv ℝ (Function.uncurry fun y u ↦ h y ξ u) (x₀ + r • el, t₀) (el, 0)
    have hcoord_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp l) :=
      (continuous_apply l).comp (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)
    have hcoord_meas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp l) volume :=
      hcoord_cont.aestronglyMeasurable
    have hmem_x : ∀ r ∈ Metric.ball (0 : ℝ) δ, (x₀ + r • el, t₀) ∈ Metric.ball (x₀, t₀) δ := by
      intro r hr
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hel_norm, mul_one]
      simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hFx_meas : ∀ᶠ r in 𝓝 (0 : ℝ), AEStronglyMeasurable (Fx r) volume := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
      dsimp only [Fx]
      exact (hcoord_meas.mul hψ_meas).mul (hh_meas (x₀ + r • el, t₀) (hmem_x r hr))
    have hFx0_int : Integrable (Fx 0) volume := by
      dsimp only [Fx]
      simp_rw [zero_smul, add_zero]
      exact h_flux_int0 l
    have hFx'_meas : AEStronglyMeasurable (Fx' 0) volume := by
      have heval : AEStronglyMeasurable
          (fun ξ ↦ fderiv ℝ (Function.uncurry fun y u ↦ h y ξ u) (x₀, t₀) (el, 0)) volume :=
        (ContinuousLinearMap.apply ℝ ℝ (el, (0 : ℝ))).continuous.comp_aestronglyMeasurable hdf_meas
      dsimp only [Fx']
      simp_rw [zero_smul, add_zero]
      exact (hcoord_meas.mul hψ_meas).mul heval
    have hFx_bound : ∀ᵐ ξ ∂volume, ∀ r ∈ Metric.ball (0 : ℝ) δ, ‖Fx' r ξ‖ ≤ bound ξ := by
      refine Eventually.of_forall fun ξ r hr ↦ ?_
      obtain ⟨_, hb⟩ := hdiff_bound ξ (x₀ + r • el, t₀) (hmem_x r hr)
      let df := fderiv ℝ (Function.uncurry fun y u ↦ h y ξ u) (x₀ + r • el, t₀)
      have hnorm_el0 : ‖(el, (0 : ℝ))‖ = 1 := by simp [Prod.norm_def, hel_norm]
      have hle1 : ‖df (el, 0)‖ ≤ ‖df‖ := by
        simpa [hnorm_el0] using df.le_opNorm (el, (0 : ℝ))
      have hcoord : |ξ.ofLp l| ≤ 1 + ‖ξ‖ := by linarith [abs_coord_le_norm ξ l]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (df (el, 0))]
      calc
        |ξ.ofLp l| * |ψ ξ| * ‖df (el, 0)‖ ≤ (1 + ‖ξ‖) * |ψ ξ| * ‖df‖ := by
          have h12 : |ξ.ofLp l| * |ψ ξ| ≤ (1 + ‖ξ‖) * |ψ ξ| :=
            mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)
          exact mul_le_mul h12 hle1 (norm_nonneg _) (by positivity)
        _ = (|ψ ξ| * (1 + ‖ξ‖)) * ‖df‖ := by ring
        _ ≤ bound ξ := hb
    have hFx_diff : ∀ᵐ ξ ∂volume, ∀ r ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (Fx · ξ) (Fx' r ξ) r := by
      refine Eventually.of_forall fun ξ r hr ↦ ?_
      obtain ⟨hd, _⟩ := hdiff_bound ξ (x₀ + r • el, t₀) (hmem_x r hr)
      have hshift : (fun u : ℝ ↦ h (x₀ + u • el) ξ t₀) =
          fun u ↦ h ((x₀ + r • el) + (u - r) • el) ξ t₀ := by
        ext u; congr 1; module
      have hp : HasDerivAt (fun u : ℝ ↦ ((x₀ + r • el) + (u - r) • el, t₀)) (el, (0 : ℝ)) r := by
        have hx1 : HasDerivAt (fun u : ℝ ↦ (x₀ + r • el) + (u - r) • el) el r := by
          simpa using (((hasDerivAt_id r).sub_const r).smul_const el).const_add (x₀ + r • el)
        exact hx1.prodMk (hasDerivAt_const r t₀)
      have hc : HasDerivAt (fun u : ℝ ↦ h (x₀ + u • el) ξ t₀)
          (fderiv ℝ (Function.uncurry fun y u ↦ h y ξ u) (x₀ + r • el, t₀) (el, 0)) r := by
        rw [hshift]
        simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt_of_eq r hp (by simp)
      simpa [Fx, Fx'] using hc.const_mul (ξ.ofLp l * ψ ξ)
    obtain ⟨hFx'_int, hFx_hasDeriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) hδ) hFx_meas hFx0_int hFx'_meas hFx_bound hbound_int hFx_diff
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Fx', el] at hFx'_int
      simp_rw [zero_smul, add_zero] at hFx'_int
      exact hFx'_int
    · unfold velocityMoment
      exact hFx_hasDeriv.differentiableAt
    · unfold spatialCoordDeriv velocityMoment
      have hderiv0 := hFx_hasDeriv.deriv
      dsimp only [Fx, Fx', el] at hderiv0
      simp_rw [zero_smul, add_zero] at hderiv0
      exact hderiv0
  -- 3. Recombine time and spatial derivatives into the trajectory derivative
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_finset_sum_real Finset.univ
    fun l _ ↦ (hFx_all l).1
  have hpointwise : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ψ ξ * trajectoryDerivative (fun y s ↦ h y ξ s) x₀ ξ t₀ =
        Ft' t₀ ξ + ∑ l : Fin d,
          ξ.ofLp l * ψ ξ *
            fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, t₀)
              (EuclideanSpace.single l 1, 0) := by
    intro ξ
    obtain ⟨hd0, _⟩ := hdiff_bound ξ (x₀, t₀) (Metric.mem_ball_self hδ)
    have hf0 := hd0.hasFDerivAt
    have ht_pt : deriv (fun s ↦ h x₀ ξ s) t₀ =
        fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, t₀) (0, 1) := by
      have hp : HasDerivAt (fun s : ℝ ↦ (x₀, s)) (0, (1 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
      exact (by simpa [Function.comp_def] using hf0.comp_hasDerivAt t₀ hp :
        HasDerivAt (fun s ↦ h x₀ ξ s) _ t₀).deriv
    have hx_pt : ∀ l : Fin d,
        deriv (fun s : ℝ ↦ h (x₀ + s • EuclideanSpace.single l 1) ξ t₀) 0 =
          fderiv ℝ (Function.uncurry fun y r ↦ h y ξ r) (x₀, t₀)
            (EuclideanSpace.single l 1, 0) := fun l ↦ by
      have hxl : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single l (1 : ℝ))
          (EuclideanSpace.single l 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single l (1 : ℝ))).const_add x₀
      have hp : HasDerivAt (fun s : ℝ ↦ (x₀ + s • EuclideanSpace.single l 1, t₀))
          (EuclideanSpace.single l 1, (0 : ℝ)) 0 :=
        hxl.prodMk (hasDerivAt_const (0 : ℝ) t₀)
      exact (by simpa [Function.comp_def] using hf0.comp_hasDerivAt_of_eq 0 hp (by simp) :
        HasDerivAt (fun s : ℝ ↦ h (x₀ + s • EuclideanSpace.single l 1) ξ t₀) _ 0).deriv
    rw [trajectoryDerivative_eq_time_add_space_deriv hf0, ht_pt]
    simp_rw [hx_pt]
    dsimp only [Ft']
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have htraj_int :
      Integrable (fun ξ ↦ ψ ξ * trajectoryDerivative (fun y s ↦ h y ξ s) x₀ ξ t₀) volume :=
    (hFt'_int.add hsum_int).congr (Eventually.of_forall fun ξ ↦ (hpointwise ξ).symm)
  have hFt_diffAt : DifferentiableAt ℝ (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * h x₀ ξ s)) t₀ := by
    unfold velocityMoment
    exact hFt_hasDeriv.differentiableAt
  refine ⟨hFt_diffAt, fun l ↦ (hFx_all l).2.1, htraj_int, ?_⟩
  unfold spatialDivergence
  have hdt_eq : deriv (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * h x₀ ξ s)) t₀ =
      ∫ ξ, Ft' t₀ ξ := hFt_hasDeriv.deriv
  rw [hdt_eq]
  simp_rw [fun l ↦ (hFx_all l).2.2]
  rw [← hsum_eq, ← integral_add hFt'_int hsum_int]
  unfold velocityMoment
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ (hpointwise ξ).symm)

/-- Macroscopic PDE moment balance law for the wave operator $\mathcal{W}_{\mathcal{T}}$
(`wpd.tex`, Eq. `(eq:W_moment_equation)`): combining Proposition 1 (`waveOperator_evolution`)
with differentiation under the velocity integral yields
$$\partial_t \langle \psi \mathcal{W}_{\mathcal{T}} \rangle
  + \nabla_{\boldsymbol{x}} \cdot \langle \boldsymbol{\xi}\psi \mathcal{W}_{\mathcal{T}} \rangle
  = \frac{\langle \psi \mathcal{G}_0 \rangle - \langle \psi \mathcal{W}_{\mathcal{T}} \rangle}
    {\tau_0}
  - \langle \psi \mathcal{B}_{\mathcal{T}} \rangle.$$ -/
theorem waveOperator_pde_moment_balance {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hG : ∀ ξ, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : ∀ ξ, DifferentiableAt ℝ (fun r : ℝ ↦ T (x₀ + r • ξ) ξ (t₀ + r)) 0)
    (hdomW : HasDominatedMomentDeriv ψ (waveOperator G τ T) x₀ t₀)
    (hG_int : Integrable (fun ξ ↦ ψ ξ * G x₀ ξ t₀) volume)
    (hB_int : Integrable (fun ξ ↦ ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume) :
    deriv (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ s)) t₀ +
      spatialDivergence
        (fun y l ↦ velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * waveOperator G τ T y ξ t₀)) x₀ =
      (velocityMoment (fun ξ ↦ ψ ξ * G x₀ ξ t₀) -
        velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ t₀)) / τ x₀ t₀ -
        velocityMoment (fun ξ ↦ ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) := by
  have hW_int : Integrable (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ t₀) volume := hdomW.2.1
  obtain ⟨_, _, _, hdiv⟩ := moment_transport_divergence_eq hdomW
  rw [hdiv]
  have hpt : ∀ ξ, ψ ξ * trajectoryDerivative (fun y s ↦ waveOperator G τ T y ξ s) x₀ ξ t₀ =
      ((ψ ξ * G x₀ ξ t₀) / τ x₀ t₀ - (ψ ξ * waveOperator G τ T x₀ ξ t₀) / τ x₀ t₀) -
        ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀ := by
    intro ξ
    have hev := waveOperator_evolution (hG ξ) hτ hτ_pos (hT_char ξ)
    have hmul : ψ ξ * trajectoryDerivative (fun y s ↦ waveOperator G τ T y ξ s) x₀ ξ t₀ =
        ψ ξ * (G x₀ ξ t₀ / τ x₀ t₀ - horizonBoundaryFlux G τ T x₀ ξ t₀ -
          waveOperator G τ T x₀ ξ t₀ / τ x₀ t₀) := by
      congr 1
      linarith
    rw [hmul]
    ring
  unfold velocityMoment
  simp_rw [hpt]
  have h1 : Integrable (fun ξ ↦ (ψ ξ * G x₀ ξ t₀) / τ x₀ t₀) volume := hG_int.div_const _
  have h2 : Integrable (fun ξ ↦ (ψ ξ * waveOperator G τ T x₀ ξ t₀) / τ x₀ t₀) volume :=
    hW_int.div_const _
  have h12 : Integrable (fun ξ ↦
      (ψ ξ * G x₀ ξ t₀) / τ x₀ t₀ - (ψ ξ * waveOperator G τ T x₀ ξ t₀) / τ x₀ t₀) volume :=
    h1.sub h2
  rw [integral_sub h12 hB_int, integral_sub h1 h2,
    MeasureTheory.integral_div, MeasureTheory.integral_div, sub_div]

/-- Macroscopic PDE moment balance law for the particle operator $\mathcal{P}_{\mathcal{T}}$
(`wpd.tex`, Eq. `(eq:P_moment_equation)`): combining `particleOperator_evolution` with
differentiation under the velocity integral yields
$$\partial_t \langle \psi \mathcal{P}_{\mathcal{T}} \rangle
  + \nabla_{\boldsymbol{x}} \cdot \langle \boldsymbol{\xi}\psi \mathcal{P}_{\mathcal{T}} \rangle
  = -\frac{\langle \psi \mathcal{P}_{\mathcal{T}} \rangle}{\tau_0}
    + \langle \psi \mathcal{B}_{\mathcal{T}} \rangle.$$ -/
theorem particleOperator_pde_moment_balance {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hG : ∀ ξ, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : ∀ ξ, DifferentiableAt ℝ (fun r : ℝ ↦ T (x₀ + r • ξ) ξ (t₀ + r)) 0)
    (hf_diff : ∀ ξ, Differentiable ℝ (Function.uncurry fun z r ↦ f z ξ r))
    (hf_eq : ∀ ξ y s,
      trajectoryDerivative (fun z r ↦ f z ξ r) y ξ s + f y ξ s / τ y s = G y ξ s / τ y s)
    (hdomP : HasDominatedMomentDeriv ψ (particleOperator f τ T) x₀ t₀)
    (hB_int : Integrable (fun ξ ↦ ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume) :
    deriv (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ s)) t₀ +
      spatialDivergence
        (fun y l ↦ velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * particleOperator f τ T y ξ t₀)) x₀ =
      -(velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ t₀) / τ x₀ t₀) +
        velocityMoment (fun ξ ↦ ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) := by
  have hP_int : Integrable (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ t₀) volume := hdomP.2.1
  obtain ⟨_, _, _, hdiv⟩ := moment_transport_divergence_eq hdomP
  rw [hdiv]
  have hpt : ∀ ξ, ψ ξ * trajectoryDerivative (fun y s ↦ particleOperator f τ T y ξ s) x₀ ξ t₀ =
      -((ψ ξ * particleOperator f τ T x₀ ξ t₀) / τ x₀ t₀) +
        ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀ := by
    intro ξ
    have hev := particleOperator_evolution (hG ξ) hτ hτ_pos (hT_char ξ) (hf_diff ξ) (hf_eq ξ)
    have hmul : ψ ξ * trajectoryDerivative (fun y s ↦ particleOperator f τ T y ξ s) x₀ ξ t₀ =
        ψ ξ * (horizonBoundaryFlux G τ T x₀ ξ t₀ - particleOperator f τ T x₀ ξ t₀ / τ x₀ t₀) := by
      congr 1
      linarith
    rw [hmul]
    ring
  unfold velocityMoment
  simp_rw [hpt]
  have hnegP : Integrable (fun ξ ↦ -((ψ ξ * particleOperator f τ T x₀ ξ t₀) / τ x₀ t₀)) volume :=
    (hP_int.div_const _).neg
  rw [integral_add hnegP hB_int, integral_neg, MeasureTheory.integral_div]

/-- Source-free total macroscopic PDE conservation law (`wpd.tex`, Eq. `(eq:macro_conservation)`):
summing `waveOperator_pde_moment_balance` and `particleOperator_pde_moment_balance` for any
collision invariant $\psi$ satisfying target conservation
$\langle \psi \mathcal{G}_0 \rangle = \langle \psi \mathcal{W}_{\mathcal{T}} \rangle
+ \langle \psi \mathcal{P}_{\mathcal{T}} \rangle$ cancels both the local-horizon exchange
$\mp\langle \psi \mathcal{B}_{\mathcal{T}} \rangle$ and the collision relaxation transfer, and
combines the temporal derivatives and spatial divergences onto the total conservative state and
total flux:
$$\partial_t \bigl(\langle \psi \mathcal{W}_{\mathcal{T}} \rangle
    + \langle \psi \mathcal{P}_{\mathcal{T}} \rangle\bigr)
  + \nabla_{\boldsymbol{x}} \cdot \bigl(\langle \boldsymbol{\xi}\psi \mathcal{W}_{\mathcal{T}}
    \rangle + \langle \boldsymbol{\xi}\psi \mathcal{P}_{\mathcal{T}} \rangle\bigr) = 0.$$ -/
theorem total_pde_moment_conservation {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hG : ∀ ξ, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : ∀ ξ, DifferentiableAt ℝ (fun r : ℝ ↦ T (x₀ + r • ξ) ξ (t₀ + r)) 0)
    (hf_diff : ∀ ξ, Differentiable ℝ (Function.uncurry fun z r ↦ f z ξ r))
    (hf_eq : ∀ ξ y s,
      trajectoryDerivative (fun z r ↦ f z ξ r) y ξ s + f y ξ s / τ y s = G y ξ s / τ y s)
    (hdomW : HasDominatedMomentDeriv ψ (waveOperator G τ T) x₀ t₀)
    (hdomP : HasDominatedMomentDeriv ψ (particleOperator f τ T) x₀ t₀)
    (hG_int : Integrable (fun ξ ↦ ψ ξ * G x₀ ξ t₀) volume)
    (hB_int : Integrable (fun ξ ↦ ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (htarget : velocityMoment (fun ξ ↦ ψ ξ * G x₀ ξ t₀) =
      velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ t₀) +
        velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ t₀)) :
    deriv (fun s ↦
        velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ s) +
          velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ s)) t₀ +
      spatialDivergence (fun y l ↦
        velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * waveOperator G τ T y ξ t₀) +
          velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * particleOperator f τ T y ξ t₀)) x₀ =
      0 := by
  obtain ⟨hWt, hWx, _, _⟩ := moment_transport_divergence_eq hdomW
  obtain ⟨hPt, hPx, _, _⟩ := moment_transport_divergence_eq hdomP
  have hdt_add : deriv (fun s ↦
      velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ s) +
        velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ s)) t₀ =
      deriv (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ s)) t₀ +
        deriv (fun s ↦ velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ s)) t₀ :=
    (hWt.hasDerivAt.add hPt.hasDerivAt).deriv
  have hdiv_add := spatialDivergence_add
    (F₁ := fun y l ↦ velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * waveOperator G τ T y ξ t₀))
    (F₂ := fun y l ↦ velocityMoment (fun ξ ↦ ξ.ofLp l * ψ ξ * particleOperator f τ T y ξ t₀))
    hWx hPx
  rw [hdt_add, hdiv_add]
  have hW := waveOperator_pde_moment_balance hG hτ hτ_pos hT_char hdomW hG_int hB_int
  have hP := particleOperator_pde_moment_balance hG hτ hτ_pos hT_char hf_diff hf_eq hdomP hB_int
  have hcancel := wp_moment_exchange_cancellation
    (U := velocityMoment (fun ξ ↦ ψ ξ * G x₀ ξ t₀))
    (UW := velocityMoment (fun ξ ↦ ψ ξ * waveOperator G τ T x₀ ξ t₀))
    (UP := velocityMoment (fun ξ ↦ ψ ξ * particleOperator f τ T x₀ ξ t₀))
    (τ0 := τ x₀ t₀)
    (Bmoment := velocityMoment (fun ξ ↦ ψ ξ * horizonBoundaryFlux G τ T x₀ ξ t₀))
    htarget
  rw [neg_div] at hcancel
  linarith

/-- Component-form wave moment balance equations (`wpd.tex`, Eq. `(eq:W_moment_component)`):
specialization of `waveOperator_pde_moment_balance` to mass ($\psi = 1$), momentum
($\psi = \xi_m$), and kinetic energy ($\psi = \frac{1}{2}\lVert\boldsymbol{\xi}\rVert^2$),
recovering the three component equations in terms of `massDensity`, `momentumDensity`,
`totalEnergyDensity`, `massFlux`, `momentumFlux`, and `energyFlux`. -/
theorem waveOperator_component_balances {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (m : Fin d)
    (hG : ∀ ξ, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : ∀ ξ, DifferentiableAt ℝ (fun r : ℝ ↦ T (x₀ + r • ξ) ξ (t₀ + r)) 0)
    (hdom_mass : HasDominatedMomentDeriv collisionInvariantMass (waveOperator G τ T) x₀ t₀)
    (hdom_mom : HasDominatedMomentDeriv (collisionInvariantMomentum m) (waveOperator G τ T) x₀ t₀)
    (hdom_en : HasDominatedMomentDeriv collisionInvariantEnergy (waveOperator G τ T) x₀ t₀)
    (hG_mass : Integrable (fun ξ ↦ G x₀ ξ t₀) volume)
    (hG_mom : Integrable (fun ξ ↦ collisionInvariantMomentum m ξ * G x₀ ξ t₀) volume)
    (hG_en : Integrable (fun ξ ↦ collisionInvariantEnergy ξ * G x₀ ξ t₀) volume)
    (hB_mass : Integrable (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (hB_mom : Integrable
      (fun ξ ↦ collisionInvariantMomentum m ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (hB_en : Integrable
      (fun ξ ↦ collisionInvariantEnergy ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume) :
    (deriv (fun s ↦ massDensity (fun ξ ↦ waveOperator G τ T x₀ ξ s)) t₀ +
        spatialDivergence (fun y l ↦ massFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) l) x₀ =
      (massDensity (fun ξ ↦ G x₀ ξ t₀) -
        massDensity (fun ξ ↦ waveOperator G τ T x₀ ξ t₀)) / τ x₀ t₀ -
        massDensity (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀)) ∧
    (deriv (fun s ↦ momentumDensity (fun ξ ↦ waveOperator G τ T x₀ ξ s) m) t₀ +
        spatialDivergence (fun y l ↦ momentumFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) m l) x₀ =
      (momentumDensity (fun ξ ↦ G x₀ ξ t₀) m -
        momentumDensity (fun ξ ↦ waveOperator G τ T x₀ ξ t₀) m) / τ x₀ t₀ -
        momentumDensity (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀) m) ∧
    (deriv (fun s ↦ totalEnergyDensity (fun ξ ↦ waveOperator G τ T x₀ ξ s)) t₀ +
        spatialDivergence (fun y l ↦ energyFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) l) x₀ =
      (totalEnergyDensity (fun ξ ↦ G x₀ ξ t₀) -
        totalEnergyDensity (fun ξ ↦ waveOperator G τ T x₀ ξ t₀)) / τ x₀ t₀ -
        totalEnergyDensity (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := waveOperator_pde_moment_balance hG hτ hτ_pos hT_char hdom_mass
      (by dsimp only [collisionInvariantMass]; simp_rw [one_mul]; exact hG_mass)
      (by dsimp only [collisionInvariantMass]; simp_rw [one_mul]; exact hB_mass)
    simpa only [collisionInvariantMass, one_mul, mul_one, massDensity, massFlux] using h
  · have h := waveOperator_pde_moment_balance hG hτ hτ_pos hT_char hdom_mom hG_mom hB_mom
    have hfl : (fun y l ↦ velocityMoment
        (fun ξ ↦ ξ.ofLp l * collisionInvariantMomentum m ξ * waveOperator G τ T y ξ t₀)) =
        fun y l ↦ momentumFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) m l := by
      ext y l
      unfold momentumFlux velocityMoment collisionInvariantMomentum
      congr 1; ext ξ; ring
    rw [hfl] at h
    exact h
  · have h := waveOperator_pde_moment_balance hG hτ hτ_pos hT_char hdom_en hG_en hB_en
    have hfl : (fun y l ↦ velocityMoment
        (fun ξ ↦ ξ.ofLp l * collisionInvariantEnergy ξ * waveOperator G τ T y ξ t₀)) =
        fun y l ↦ energyFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) l := by
      ext y l
      unfold energyFlux velocityMoment
      congr 1; ext ξ; ring
    rw [hfl] at h
    exact h

/-- Component-form particle moment balance equations (`wpd.tex`, Eq. `(eq:P_moment_component)`):
specialization of `particleOperator_pde_moment_balance` to mass ($\psi = 1$), momentum
($\psi = \xi_m$), and kinetic energy ($\psi = \frac{1}{2}\lVert\boldsymbol{\xi}\rVert^2$). -/
theorem particleOperator_component_balances {d : ℕ}
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (m : Fin d)
    (hG : ∀ ξ, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : ∀ ξ, DifferentiableAt ℝ (fun r : ℝ ↦ T (x₀ + r • ξ) ξ (t₀ + r)) 0)
    (hf_diff : ∀ ξ, Differentiable ℝ (Function.uncurry fun z r ↦ f z ξ r))
    (hf_eq : ∀ ξ y s,
      trajectoryDerivative (fun z r ↦ f z ξ r) y ξ s + f y ξ s / τ y s = G y ξ s / τ y s)
    (hdom_mass : HasDominatedMomentDeriv collisionInvariantMass (particleOperator f τ T) x₀ t₀)
    (hdom_mom :
      HasDominatedMomentDeriv (collisionInvariantMomentum m) (particleOperator f τ T) x₀ t₀)
    (hdom_en : HasDominatedMomentDeriv collisionInvariantEnergy (particleOperator f τ T) x₀ t₀)
    (hB_mass : Integrable (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (hB_mom : Integrable
      (fun ξ ↦ collisionInvariantMomentum m ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (hB_en : Integrable
      (fun ξ ↦ collisionInvariantEnergy ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume) :
    (deriv (fun s ↦ massDensity (fun ξ ↦ particleOperator f τ T x₀ ξ s)) t₀ +
        spatialDivergence (fun y l ↦ massFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) l) x₀ =
      -(massDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀) / τ x₀ t₀) +
        massDensity (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀)) ∧
    (deriv (fun s ↦ momentumDensity (fun ξ ↦ particleOperator f τ T x₀ ξ s) m) t₀ +
        spatialDivergence
          (fun y l ↦ momentumFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) m l) x₀ =
      -(momentumDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀) m / τ x₀ t₀) +
        momentumDensity (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀) m) ∧
    (deriv (fun s ↦ totalEnergyDensity (fun ξ ↦ particleOperator f τ T x₀ ξ s)) t₀ +
        spatialDivergence (fun y l ↦ energyFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) l) x₀ =
      -(totalEnergyDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀) / τ x₀ t₀) +
        totalEnergyDensity (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := particleOperator_pde_moment_balance hG hτ hτ_pos hT_char hf_diff hf_eq hdom_mass
      (by dsimp only [collisionInvariantMass]; simp_rw [one_mul]; exact hB_mass)
    simpa only [collisionInvariantMass, one_mul, mul_one, massDensity, massFlux] using h
  · have h := particleOperator_pde_moment_balance hG hτ hτ_pos hT_char hf_diff hf_eq
      hdom_mom hB_mom
    have hfl : (fun y l ↦ velocityMoment
        (fun ξ ↦ ξ.ofLp l * collisionInvariantMomentum m ξ * particleOperator f τ T y ξ t₀)) =
        fun y l ↦ momentumFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) m l := by
      ext y l
      unfold momentumFlux velocityMoment collisionInvariantMomentum
      congr 1; ext ξ; ring
    rw [hfl] at h
    exact h
  · have h := particleOperator_pde_moment_balance hG hτ hτ_pos hT_char hf_diff hf_eq
      hdom_en hB_en
    have hfl : (fun y l ↦ velocityMoment
        (fun ξ ↦ ξ.ofLp l * collisionInvariantEnergy ξ * particleOperator f τ T y ξ t₀)) =
        fun y l ↦ energyFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) l := by
      ext y l
      unfold energyFlux velocityMoment
      congr 1; ext ξ; ring
    rw [hfl] at h
    exact h

/-- Non-vacuity witness for `HasDominatedMomentDeriv`: a non-degenerate Maxwellian field
$h(\boldsymbol{x}, \boldsymbol{\xi}, t) = \mathcal{M}_{\rho, 0, T}(\boldsymbol{\xi})$ with
$T > 0$ satisfies `HasDominatedMomentDeriv` for `collisionInvariantMass`. -/
theorem hasDominatedMomentDeriv_const_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    HasDominatedMomentDeriv collisionInvariantMass
      (fun _ ξ _ ↦ globalMaxwellian ρ 0 T ξ) x₀ t₀ := by
  have hM_cont : Continuous (globalMaxwellian ρ (0 : EuclideanSpace ℝ (Fin d)) T) := by
    have hfn : globalMaxwellian ρ (0 : EuclideanSpace ℝ (Fin d)) T =
        fun ξ ↦ ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ - 0‖ ^ 2 / (2 * T)) :=
      funext fun ξ ↦ globalMaxwellian_apply ρ 0 T ξ
    rw [hfn]
    fun_prop
  have h1_int : Integrable (globalMaxwellian (1 : ℝ) (0 : EuclideanSpace ℝ (Fin d)) T) volume := by
    by_contra h1not
    linarith [integral_undef h1not,
      integral_globalMaxwellian (1 : ℝ) (0 : EuclideanSpace ℝ (Fin d)) hT]
  have hM_int : Integrable (globalMaxwellian ρ (0 : EuclideanSpace ℝ (Fin d)) T) volume := by
    refine (h1_int.const_mul ρ).congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [globalMaxwellian_apply, globalMaxwellian_apply]
    ring
  have hM_mom_int : ∀ l : Fin d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ξ.ofLp l * globalMaxwellian ρ 0 T ξ) volume := by
    intro l
    have hsq_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (ξ.ofLp l) ^ 2 * globalMaxwellian 1 0 T ξ) volume := by
      by_contra hnot
      have hval := integral_coord_sq_mul_globalMaxwellian (1 : ℝ)
        (0 : EuclideanSpace ℝ (Fin d)) hT l
      simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, one_mul] at hval
      linarith [integral_undef hnot]
    have hmaj : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        |ρ| * (globalMaxwellian 1 0 T ξ + (ξ.ofLp l) ^ 2 * globalMaxwellian 1 0 T ξ)) volume :=
      (h1_int.add hsq_int).const_mul |ρ|
    have hcoord_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp l) :=
      (continuous_apply l).comp (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)
    have hmeas_l : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ξ.ofLp l * globalMaxwellian ρ 0 T ξ) volume :=
      hcoord_cont.aestronglyMeasurable.mul hM_cont.aestronglyMeasurable
    refine hmaj.mono' hmeas_l (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, globalMaxwellian_apply, globalMaxwellian_apply]
    simp only [sub_zero, one_mul]
    have hpi_pos : 0 < 2 * Real.pi * T := by positivity
    have hg_nn : 0 ≤ (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T)) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hpi_pos) _) (Real.exp_nonneg _)
    have hg_abs : |ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T))| =
        |ρ| * ((2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T))) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hg_nn]
    rw [hg_abs]
    have hlin_le : |ξ.ofLp l| ≤ 1 + (ξ.ofLp l) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (ξ.ofLp l)]
    calc
      |ξ.ofLp l| * (|ρ| * ((2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T))))
          = |ρ| * (|ξ.ofLp l| *
              ((2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T)))) := by ring
      _ ≤ |ρ| * ((1 + (ξ.ofLp l) ^ 2) *
            ((2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlin_le hg_nn) (abs_nonneg ρ)
      _ = |ρ| * ((2 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * T)) +
            (ξ.ofLp l) ^ 2 * ((2 * Real.pi * T) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖ξ‖ ^ 2 / (2 * T)))) := by ring
  refine ⟨aestronglyMeasurable_const, ?_, ?_, 1, zero_lt_one, fun _ ↦ 0,
    integrable_zero (EuclideanSpace ℝ (Fin d)) ℝ volume,
    fun _ _ ↦ hM_cont.aestronglyMeasurable, ?_, fun ξ p _ ↦ ?_⟩
  · dsimp only [collisionInvariantMass]
    simp_rw [one_mul]
    exact hM_int
  · intro l
    dsimp only [collisionInvariantMass]
    simp_rw [mul_one]
    exact hM_mom_int l
  · have hzero : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (Function.uncurry fun _ _ ↦ globalMaxwellian ρ 0 T ξ) (x₀, t₀)) =
        fun _ ↦ (0 : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ) := by
      ext ξ : 1
      exact (hasFDerivAt_const (globalMaxwellian ρ 0 T ξ) (x₀, t₀)).fderiv
    rw [hzero]
    exact aestronglyMeasurable_const
  · have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ globalMaxwellian ρ 0 T ξ)
        (0 : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_const (globalMaxwellian ρ 0 T ξ) p
    refine ⟨hc.differentiableAt, ?_⟩
    change (|collisionInvariantMass ξ| * (1 + ‖ξ‖)) *
      ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ globalMaxwellian ρ 0 T ξ) p‖ ≤ 0
    rw [hc.fderiv, norm_zero, mul_zero]

/-- Component-form total macroscopic conservation system (`wpd.tex`, Eq. `(eq:macro_conservation)`
and Eq. `(eq:total_flux_split)`): mass, momentum, and total energy conservation with the wave and
particle conservative densities and fluxes combined inside $\partial_t$ and
$\nabla_{\boldsymbol{x}} \cdot$. -/
theorem total_component_conservation {d : ℕ}
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (m : Fin d)
    (hG : ∀ ξ, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : ∀ ξ, DifferentiableAt ℝ (fun r : ℝ ↦ T (x₀ + r • ξ) ξ (t₀ + r)) 0)
    (hf_diff : ∀ ξ, Differentiable ℝ (Function.uncurry fun z r ↦ f z ξ r))
    (hf_eq : ∀ ξ y s,
      trajectoryDerivative (fun z r ↦ f z ξ r) y ξ s + f y ξ s / τ y s = G y ξ s / τ y s)
    (hdomW_mass : HasDominatedMomentDeriv collisionInvariantMass (waveOperator G τ T) x₀ t₀)
    (hdomP_mass : HasDominatedMomentDeriv collisionInvariantMass (particleOperator f τ T) x₀ t₀)
    (hdomW_mom :
      HasDominatedMomentDeriv (collisionInvariantMomentum m) (waveOperator G τ T) x₀ t₀)
    (hdomP_mom :
      HasDominatedMomentDeriv (collisionInvariantMomentum m) (particleOperator f τ T) x₀ t₀)
    (hdomW_en : HasDominatedMomentDeriv collisionInvariantEnergy (waveOperator G τ T) x₀ t₀)
    (hdomP_en : HasDominatedMomentDeriv collisionInvariantEnergy (particleOperator f τ T) x₀ t₀)
    (hG_mass : Integrable (fun ξ ↦ G x₀ ξ t₀) volume)
    (hG_mom : Integrable (fun ξ ↦ collisionInvariantMomentum m ξ * G x₀ ξ t₀) volume)
    (hG_en : Integrable (fun ξ ↦ collisionInvariantEnergy ξ * G x₀ ξ t₀) volume)
    (hB_mass : Integrable (fun ξ ↦ horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (hB_mom : Integrable
      (fun ξ ↦ collisionInvariantMomentum m ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (hB_en : Integrable
      (fun ξ ↦ collisionInvariantEnergy ξ * horizonBoundaryFlux G τ T x₀ ξ t₀) volume)
    (htarget_mass : massDensity (fun ξ ↦ G x₀ ξ t₀) =
      massDensity (fun ξ ↦ waveOperator G τ T x₀ ξ t₀) +
        massDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀))
    (htarget_mom : momentumDensity (fun ξ ↦ G x₀ ξ t₀) m =
      momentumDensity (fun ξ ↦ waveOperator G τ T x₀ ξ t₀) m +
        momentumDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀) m)
    (htarget_en : totalEnergyDensity (fun ξ ↦ G x₀ ξ t₀) =
      totalEnergyDensity (fun ξ ↦ waveOperator G τ T x₀ ξ t₀) +
        totalEnergyDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀)) :
    (deriv (fun s ↦
        massDensity (fun ξ ↦ waveOperator G τ T x₀ ξ s) +
          massDensity (fun ξ ↦ particleOperator f τ T x₀ ξ s)) t₀ +
      spatialDivergence (fun y l ↦
        massFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) l +
          massFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) l) x₀ = 0) ∧
    (deriv (fun s ↦
        momentumDensity (fun ξ ↦ waveOperator G τ T x₀ ξ s) m +
          momentumDensity (fun ξ ↦ particleOperator f τ T x₀ ξ s) m) t₀ +
      spatialDivergence (fun y l ↦
        momentumFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) m l +
          momentumFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) m l) x₀ = 0) ∧
    (deriv (fun s ↦
        totalEnergyDensity (fun ξ ↦ waveOperator G τ T x₀ ξ s) +
          totalEnergyDensity (fun ξ ↦ particleOperator f τ T x₀ ξ s)) t₀ +
      spatialDivergence (fun y l ↦
        energyFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) l +
          energyFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) l) x₀ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := total_pde_moment_conservation hG hτ hτ_pos hT_char hf_diff hf_eq
      hdomW_mass hdomP_mass
      (by dsimp only [collisionInvariantMass]; simp_rw [one_mul]; exact hG_mass)
      (by dsimp only [collisionInvariantMass]; simp_rw [one_mul]; exact hB_mass)
      (by simpa only [collisionInvariantMass, one_mul, massDensity] using htarget_mass)
    simpa only [collisionInvariantMass, one_mul, mul_one, massDensity, massFlux] using h
  · have h := total_pde_moment_conservation hG hτ hτ_pos hT_char hf_diff hf_eq
      hdomW_mom hdomP_mom hG_mom hB_mom htarget_mom
    have hfl : (fun y l ↦
        velocityMoment (fun ξ ↦
          ξ.ofLp l * collisionInvariantMomentum m ξ * waveOperator G τ T y ξ t₀) +
        velocityMoment (fun ξ ↦
          ξ.ofLp l * collisionInvariantMomentum m ξ * particleOperator f τ T y ξ t₀)) =
        fun y l ↦ momentumFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) m l +
          momentumFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) m l := by
      ext y l
      unfold momentumFlux velocityMoment collisionInvariantMomentum
      congr 1 <;> (congr 1; ext ξ; ring)
    rw [hfl] at h
    exact h
  · have h := total_pde_moment_conservation hG hτ hτ_pos hT_char hf_diff hf_eq
      hdomW_en hdomP_en hG_en hB_en htarget_en
    have hfl : (fun y l ↦
        velocityMoment (fun ξ ↦
          ξ.ofLp l * collisionInvariantEnergy ξ * waveOperator G τ T y ξ t₀) +
        velocityMoment (fun ξ ↦
          ξ.ofLp l * collisionInvariantEnergy ξ * particleOperator f τ T y ξ t₀)) =
        fun y l ↦ energyFlux (fun ξ ↦ waveOperator G τ T y ξ t₀) l +
          energyFlux (fun ξ ↦ particleOperator f τ T y ξ t₀) l := by
      ext y l
      unfold energyFlux velocityMoment
      congr 1 <;> (congr 1; ext ξ; ring)
    rw [hfl] at h
    exact h

/-- Joint 3D Maxwellian non-vacuity witness for `total_pde_moment_conservation`: on
`EuclideanSpace ℝ (Fin 3)` with $f = \mathcal{G} = \mathcal{M}_{1, 0, 1}$, $\tau \equiv 1 > 0$,
and horizon $\mathcal{T} \equiv 1$, every hypothesis of `total_pde_moment_conservation` holds
simultaneously and yields total mass conservation. -/
theorem total_pde_moment_conservation_maxwellian_witness
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) :
    let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ ξ _ ↦ globalMaxwellian 1 0 1 ξ
    let τ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ _ ↦ 1
    HasDominatedMomentDeriv collisionInvariantMass (waveOperator f τ T) x₀ t₀ ∧
      HasDominatedMomentDeriv collisionInvariantMass (particleOperator f τ T) x₀ t₀ ∧
      deriv (fun s ↦
          velocityMoment (fun ξ ↦ collisionInvariantMass ξ * waveOperator f τ T x₀ ξ s) +
            velocityMoment (fun ξ ↦ collisionInvariantMass ξ * particleOperator f τ T x₀ ξ s)) t₀ +
        spatialDivergence (fun y l ↦
          velocityMoment (fun ξ ↦ ξ.ofLp l * collisionInvariantMass ξ * waveOperator f τ T y ξ t₀) +
            velocityMoment
              (fun ξ ↦ ξ.ofLp l * collisionInvariantMass ξ * particleOperator f τ T y ξ t₀)) x₀ =
        0 := by
  intro f τ T
  have hscale : ∀ (c : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)),
      c * globalMaxwellian 1 0 1 ξ = globalMaxwellian c 0 1 ξ := by
    intro c ξ
    rw [globalMaxwellian_apply, globalMaxwellian_apply]
    ring
  have hPhi1 : ∀ (y ξ : EuclideanSpace ℝ (Fin 3)) (s σ : ℝ),
      cumulativeCollisionFreq τ y ξ s σ = σ := by
    intro y ξ s σ
    rw [cumulativeCollisionFreq_def]
    simp [τ]
  let cW : ℝ := ∫ σ in (0 : ℝ)..1, Real.exp (-σ)
  let cP : ℝ := Real.exp (-1)
  have hW_eq : waveOperator f τ T = fun _ ξ _ ↦ globalMaxwellian cW 0 1 ξ := by
    ext y ξ s
    rw [waveOperator_def]
    simp_rw [relaxationKernel_def, hPhi1]
    dsimp only [f, τ, T, cW]
    simp_rw [div_one]
    rw [intervalIntegral.integral_const_mul, mul_comm, hscale]
  have hP_eq : particleOperator f τ T = fun _ ξ _ ↦ globalMaxwellian cP 0 1 ξ := by
    ext y ξ s
    rw [particleOperator_def, hPhi1]
    dsimp only [f, T, cP]
    rw [hscale]
  have hB_eq : ∀ ξ, horizonBoundaryFlux f τ T x₀ ξ t₀ = globalMaxwellian cP 0 1 ξ := by
    intro ξ
    rw [horizonBoundaryFlux_def, relaxationKernel_def, hPhi1]
    have hdt0 : trajectoryDerivative (fun y s ↦ T y ξ s) x₀ ξ t₀ = 0 := by
      rw [trajectoryDerivative_def]
      exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv
    rw [hdt0]
    dsimp only [f, τ, T, cP]
    rw [sub_zero, mul_one, div_one, mul_comm, hscale]
  have hdomW : HasDominatedMomentDeriv collisionInvariantMass (waveOperator f τ T) x₀ t₀ := by
    rw [hW_eq]
    exact hasDominatedMomentDeriv_const_globalMaxwellian cW one_pos x₀ t₀
  have hdomP : HasDominatedMomentDeriv collisionInvariantMass (particleOperator f τ T) x₀ t₀ := by
    rw [hP_eq]
    exact hasDominatedMomentDeriv_const_globalMaxwellian cP one_pos x₀ t₀
  refine ⟨hdomW, hdomP, ?_⟩
  have hcW_val : cW = 1 - Real.exp (-1) := by
    dsimp only [cW]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun v : ℝ ↦ -Real.exp (-v)) (Real.exp (-u)) u := by
      intro u _
      have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      exact (hexp.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (neg_neg _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u)).intervalIntegrable 0 1)]
    simp; ring
  have hdom1 := hasDominatedMomentDeriv_const_globalMaxwellian (1 : ℝ) one_pos x₀ t₀
  have hdomcP := hasDominatedMomentDeriv_const_globalMaxwellian cP one_pos x₀ t₀
  refine total_pde_moment_conservation
    (fun _ ↦ contDiff_const) contDiff_const (fun _ _ ↦ one_pos)
    (fun _ ↦ differentiableAt_const 1) (fun _ ↦ differentiable_const _)
    (fun ξ y s ↦ ?_) hdomW hdomP hdom1.2.1 (by simp_rw [hB_eq]; exact hdomcP.2.1) ?_
  · have htd : trajectoryDerivative (fun z r ↦ f z ξ r) y ξ s = 0 := by
      rw [trajectoryDerivative_def]
      exact (hasDerivAt_const (0 : ℝ) (globalMaxwellian 1 0 1 ξ)).deriv
    rw [htd, zero_add]
  · simp_rw [collisionInvariantMass_def, one_mul]
    change massDensity (fun ξ ↦ f x₀ ξ t₀) =
      massDensity (fun ξ ↦ waveOperator f τ T x₀ ξ t₀) +
        massDensity (fun ξ ↦ particleOperator f τ T x₀ ξ t₀)
    dsimp only [f]
    rw [hW_eq, hP_eq, massDensity_globalMaxwellian 1 0 one_pos,
      massDensity_globalMaxwellian cW 0 one_pos, massDensity_globalMaxwellian cP 0 one_pos,
      hcW_val]
    dsimp only [cP]
    ring

end PDEMomentBalances

end Papers.arxiv_2606_26915
