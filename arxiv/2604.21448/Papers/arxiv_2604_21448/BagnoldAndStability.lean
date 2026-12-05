module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Sachith Dunatunga, Ken
   Kamrin, "Continuum granular flow model with restitution-derived viscoelastic damping",
   arXiv:2604.21448 (v3), https://arxiv.org/abs/2604.21448v3, DOI:
   https://doi.org/10.1103/gcml-wkmk. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21448.Constitutive
public import Papers.arxiv_2604_21448.RestitutionModel
public import Papers.arxiv_2604_21448.StressUpdate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady Bagnold Flow, MPM Discretization Conservation, and Von Neumann Stability

Formalizes Section 4.2 (`\label{subsec:bagnold}`, lines 773–801), Section 4.3 static repose
equilibrium (line 856), Appendix A.1 (`\label{subsec:mp_discretization}`, lines 986–1070), and
Appendix A.2 (`\label{app:critical_time_step}`, lines 1071–1089) of Chandra, Dunatunga, and Kamrin
(2026), `arXiv:2604.21448v3`:

1. Steady inclined-plane Bagnold velocity profile (`eq:bagnold`) and depth-averaged velocity
   (`eq:bagnold_avg`): 3D spatial momentum balance (`eq:mass_momentum_balance`), static repose
   admissibility for `tan Θ ≤ μs`, exact `μ(I)` viscoplastic flow-rule satisfaction for
   `μs < tan Θ < μ₂`, ODE uniqueness of the velocity profile, and complete mathematical
   invariance under arbitrary viscoelastic bulk/shear viscosities `(ϑ, η)` and restitution `e`.
2. Material Point Method (MPM) discretization properties (Appendix A.1): symmetry, positive
   semidefiniteness, and partition-of-unity row-sum lumping of the consistent mass matrix
   (`eq:mpm-mass-matrix`), nodal mass and linear momentum conservation
   (`eq:initial_nodal_velocity`), and exact mass-conservation ODE integration for particle volume
   and density (`eq:initial_velocity`).
3. Explicit-MPM Von Neumann Fourier stability analysis and critical time increment `Δt_{cr}`
   (Appendix A.2): exact complex spectral-radius characterization `‖z‖ ≤ 1` across all spatial
   Fourier modes `θ ∈ ℝ` iff `0 ≤ Δt ≤ criticalTimeStep h ρ M ϑ`, elastic CFL recovery at `ϑ = 0`,
   strict decrease in `ϑ`, and pure viscous parabolic limit `h^2 ρ / (2 ϑ)` as `M → 0⁺`.

All declarations are proved under standard Lean axioms.

## Main declarations

- Steady inclined-plane Bagnold flow: `inclinedGravity`, `bagnoldStress`,
  `bagnoldStress_invariants`, `bagnoldStress_momentum_balance`, `bagnoldStress_static_repose_iff`,
  `bagnoldVelocity`, `bagnoldVelocity_div_sqrt`, `hasDerivAt_bagnoldVelocity`,
  `bagnoldFlow_satisfies_constitutive_and_viscosity_indep`, `bagnoldVelocity_unique`,
  `bagnoldDepthAvgVelocity`, `bagnoldDepthAvgVelocity_div_sqrt`,
  `integral_bagnoldVelocity_eq_depthAvg`.
- MPM discretization conservation: `mpmConsistentMassMatrix`, `isSymm_mpmConsistentMassMatrix`,
  `mpmConsistentMassMatrix_quad_nonneg`, `mpmNodalMass`, `mpmConsistentMassMatrix_rowSum`,
  `mpmNodalMass_sum_eq`, `mpmNodalVelocity`, `mpmNodalMomentum_sum_eq`,
  `mpmParticleVelocityGradient`, `mpmVolumeUpdate`, `mpmDensityUpdate`,
  `mpmDensityUpdate_satisfies_massODE`, `mpmFlipVelocityUpdate`, `mpmFlipPositionUpdate`,
  `frobenius_inner_symm_eq_infinitesimalStrain`.
- Von Neumann stability and critical time step: `meshNondimViscosity`, `criticalTimeStep`,
  `criticalTimeStep_eq_rationalized`, `criticalTimeStep_zero`, `strictAntiOn_criticalTimeStep`,
  `tendsto_criticalTimeStep_viscous_limit`, `discreteLaplacianSymbol`, `vonNeumannAmpMatrix`,
  `vonNeumannAmpMatrix_spectral_stable_iff`.

## Source correspondence

* `article.tex` (`arXiv:2604.21448v3`):
  - Section 4.2 (`\label{subsec:bagnold}`, `eq:bagnold`, `eq:bagnold_avg`, lines 773–801) and
    Section 4.3 (line 856): `inclinedGravity`, `bagnoldStress`, `bagnoldStress_momentum_balance`,
    `bagnoldStress_static_repose_iff`, `bagnoldVelocity`, `bagnoldDepthAvgVelocity`,
    `bagnoldFlow_satisfies_constitutive_and_viscosity_indep`, `bagnoldVelocity_unique`,
    `integral_bagnoldVelocity_eq_depthAvg`.
  - Appendix A.1 (`\label{subsec:mp_discretization}`, `eq:momentum_balance_weak_residual`,
    `eq:mpm-mass-matrix`, `eq:velocity_gradient`, `eq:initial_velocity`,
    `eq:initial_nodal_velocity`, `eq:mpm-position-update`, lines 986–1070):
    `mpmConsistentMassMatrix`, `mpmNodalMass`, `mpmNodalVelocity`, `mpmParticleVelocityGradient`,
    `mpmVolumeUpdate`, `mpmDensityUpdate`, `mpmDensityUpdate_satisfies_massODE`,
    `mpmFlipVelocityUpdate`, `mpmFlipPositionUpdate`,
    `frobenius_inner_symm_eq_infinitesimalStrain`.
  - Appendix A.2 (`\label{app:critical_time_step}`, lines 1071–1089): `meshNondimViscosity`,
    `criticalTimeStep`, `criticalTimeStep_zero`, `strictAntiOn_criticalTimeStep`,
    `tendsto_criticalTimeStep_viscous_limit`, `vonNeumannAmpMatrix`,
    `vonNeumannAmpMatrix_spectral_stable_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21448

open Filter Set Matrix Elasticity MeasureTheory
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Steady Inclined-Plane Bagnold Flow and Restitution Independence -/

/-- Tilted gravitational body-force vector `(g sin Θ, -g cos Θ, 0)` on a plane of inclination `Θ`.
-/
def inclinedGravity (g Θ : ℝ) : Fin 3 → ℝ :=
  ![g * Real.sin Θ, -g * Real.cos Θ, 0]

theorem inclinedGravity_def (g Θ : ℝ) :
    inclinedGravity g Θ = ![g * Real.sin Θ, -g * Real.cos Θ, 0] := by rfl

/-- Steady lithostatic-shear Cauchy stress tensor `σ(y)` at height `y` in an inclined granular
layer of thickness `H` and bulk density `φ ρs`. -/
def bagnoldStress (φ ρs g H Θ y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := φ * ρs * g * Real.cos Θ * (H - y)
  let τ := φ * ρs * g * Real.sin Θ * (H - y)
  Matrix.of ![![-p, τ, 0], ![τ, -p, 0], ![0, 0, -p]]

theorem bagnoldStress_def (φ ρs g H Θ y : ℝ) :
    bagnoldStress φ ρs g H Θ y =
      let p := φ * ρs * g * Real.cos Θ * (H - y)
      let τ := φ * ρs * g * Real.sin Θ * (H - y)
      Matrix.of ![![-p, τ, 0], ![τ, -p, 0], ![0, 0, -p]] := by rfl

/-- Symmetry, traction-free surface condition at `y = H`, mean compressive pressure, equivalent
deviatoric stress, and shear-to-normal stress ratio `τ / p = tan Θ` for `bagnoldStress`. -/
theorem bagnoldStress_invariants {φ ρs g H Θ y : ℝ} (hφ : 0 < φ) (hρs : 0 < ρs) (hg : 0 < g)
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) (hy : y ∈ Set.Ico 0 H) :
    let σ := bagnoldStress φ ρs g H Θ y
    let p := φ * ρs * g * Real.cos Θ * (H - y)
    let τ := φ * ρs * g * Real.sin Θ * (H - y)
    σ.IsSymm ∧
      bagnoldStress φ ρs g H Θ H = 0 ∧
      0 < p ∧ 0 < τ ∧
      meanPressure σ = p ∧
      equivDeviatoricStress σ = τ ∧
      equivDeviatoricStress σ / meanPressure σ = Real.tan Θ := by
  dsimp only
  set p := φ * ρs * g * Real.cos Θ * (H - y)
  set τ := φ * ρs * g * Real.sin Θ * (H - y)
  have hcos : 0 < Real.cos Θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hΘ.1], hΘ.2⟩
  have hsin : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ.1 (by linarith [Real.pi_pos, hΘ.2])
  have hHy : 0 < H - y := sub_pos.mpr hy.2
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hsymm : (bagnoldStress φ ρs g H Θ y).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bagnoldStress_def]
  have htop : bagnoldStress φ ρs g H Θ H = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bagnoldStress_def]
  have hp_eq : meanPressure (bagnoldStress φ ρs g H Θ y) = p := by
    rw [meanPressure_def, Elasticity.tensorInvariant1_def, bagnoldStress_def]
    dsimp only
    simp [Matrix.trace, Fin.sum_univ_three]
    dsimp [p]; ring
  have hτ_eq : equivDeviatoricStress (bagnoldStress φ ρs g H Θ y) = τ := by
    rw [equivDeviatoricStress_def, Elasticity.deviatoricInvariant2_def]
    have hdev : Elasticity.deviatoric (bagnoldStress φ ρs g H Θ y) =
        Matrix.of ![![0, τ, 0], ![τ, 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Elasticity.deviatoric_apply, bagnoldStress_def, Matrix.trace, Fin.sum_univ_three] <;>
        ring
    rw [hdev]
    have htr : (Matrix.of ![![0, τ, 0], ![τ, 0, 0], ![0, 0, 0]] *
        Matrix.of ![![0, τ, 0], ![τ, 0, 0], ![0, 0, 0]]).trace = 2 * τ ^ 2 := by
      simp [Matrix.trace, Fin.sum_univ_three]; ring
    rw [htr]
    have hsq : (1 / 2 : ℝ) * (2 * τ ^ 2) = τ ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hτ_pos.le]
  refine ⟨hsymm, htop, hp_pos, hτ_pos, hp_eq, hτ_eq, ?_⟩
  rw [hp_eq, hτ_eq, Real.tan_eq_sin_div_cos]
  dsimp [p, τ]
  field_simp [hφ.ne', hρs.ne', hg.ne', hcos.ne', hHy.ne']

/-- Three-dimensional steady linear momentum balance (`eq:mass_momentum_balance`): for the spatial
stress field `x ↦ bagnoldStress φ ρs g H Θ (x 1)` on `ℝ³`, `∇ · σ + (φ ρs) b = 0` holds
componentwise everywhere. -/
theorem bagnoldStress_momentum_balance (φ ρs g H Θ : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    ∃ dσ : Fin 3 → ℝ,
      (∀ j : Fin 3,
        HasDerivAt (fun s ↦ bagnoldStress φ ρs g H Θ (Function.update x j s 1) i j)
          (dσ j) (x j)) ∧
      (∑ j : Fin 3, dσ j) + φ * ρs * inclinedGravity g Θ i = 0 := by
  fin_cases i
  · refine ⟨![0, -(φ * ρs * g * Real.sin Θ), 0], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change HasDerivAt (fun _ ↦ -(φ * ρs * g * Real.cos Θ * (H - x 1))) 0 (x 0)
        exact hasDerivAt_const _ _
      · change HasDerivAt (fun s ↦ φ * ρs * g * Real.sin Θ * (H - s))
          (-(φ * ρs * g * Real.sin Θ)) (x 1)
        refine (((hasDerivAt_const (x 1) H).sub (hasDerivAt_id' (x 1))).const_mul
          (φ * ρs * g * Real.sin Θ)).congr_deriv ?_
        ring
      · change HasDerivAt (fun _ ↦ (0 : ℝ)) 0 (x 2)
        exact hasDerivAt_const _ _
    · simp [Fin.sum_univ_three, inclinedGravity_def]; ring
  · refine ⟨![0, φ * ρs * g * Real.cos Θ, 0], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change HasDerivAt (fun _ ↦ φ * ρs * g * Real.sin Θ * (H - x 1)) 0 (x 0)
        exact hasDerivAt_const _ _
      · change HasDerivAt (fun s ↦ -(φ * ρs * g * Real.cos Θ * (H - s)))
          (φ * ρs * g * Real.cos Θ) (x 1)
        refine (((hasDerivAt_const (x 1) H).sub (hasDerivAt_id' (x 1))).const_mul
          (φ * ρs * g * Real.cos Θ)).neg.congr_deriv ?_
        ring
      · change HasDerivAt (fun _ ↦ (0 : ℝ)) 0 (x 2)
        exact hasDerivAt_const _ _
    · simp [Fin.sum_univ_three, inclinedGravity_def]; ring
  · refine ⟨![0, 0, 0], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change HasDerivAt (fun _ ↦ (0 : ℝ)) 0 (x 0)
        exact hasDerivAt_const _ _
      · change HasDerivAt (fun _ ↦ (0 : ℝ)) 0 (x 1)
        exact hasDerivAt_const _ _
      · change HasDerivAt (fun _ ↦ -(φ * ρs * g * Real.cos Θ * (H - x 1))) 0 (x 2)
        exact hasDerivAt_const _ _
    · simp [Fin.sum_univ_three, inclinedGravity_def]

/-- Static repose criterion (`article.tex:856`): at zero shear rate `γ̇^p = 0`, `bagnoldStress`
satisfies `IsYieldKKT` with `μ(0) = μs` on `[0, H)` if and only if `tan Θ ≤ μs`. -/
theorem bagnoldStress_static_repose_iff {μs μ2 I0 d ρs φ g H Θ y : ℝ}
    (hφ : 0 < φ) (hρs : 0 < ρs) (hg : 0 < g)
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) (hy : y ∈ Set.Ico 0 H) :
    let σ := bagnoldStress φ ρs g H Θ y
    let p := meanPressure σ
    let τ := equivDeviatoricStress σ
    IsYieldKKT (muOfI μs μ2 I0 (inertialNumber d ρs p 0)) p τ 0 ↔ Real.tan Θ ≤ μs := by
  dsimp only
  obtain ⟨_, _, hp_pos, _, hp_eq, hτ_eq, hrat⟩ := bagnoldStress_invariants hφ hρs hg hΘ hy
  have hI0 : inertialNumber d ρs (meanPressure (bagnoldStress φ ρs g H Θ y)) 0 = 0 := by
    rw [inertialNumber_def, hp_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos),
      zero_mul]
  have hμ : muOfI μs μ2 I0 0 = μs := by
    rw [muOfI_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  rw [hI0, hμ, isYieldKKT_iff]
  have htan : equivDeviatoricStress (bagnoldStress φ ρs g H Θ y) =
      Real.tan Θ * meanPressure (bagnoldStress φ ρs g H Θ y) :=
    (div_eq_iff (by rw [hp_eq]; exact hp_pos.ne')).mp hrat
  rw [htan, hp_eq]
  exact ⟨fun ⟨_, _, hle⟩ ↦ le_of_mul_le_mul_right hle hp_pos,
    fun hle ↦ ⟨zero_mul _, le_rfl, mul_le_mul_of_nonneg_right hle hp_pos.le⟩⟩

/-- Steady-state Bagnold horizontal velocity profile `v_x(y)` on an inclined plane (`eq:bagnold`).
-/
def bagnoldVelocity (ξ μs μ2 g H φ ρs Θ y : ℝ) : ℝ :=
  Real.sqrt (g * H) * ((2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
    Real.sqrt (φ * ρs * Real.cos Θ) *
    ((H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) / H ^ (1 / 2 : ℝ)))

theorem bagnoldVelocity_def (ξ μs μ2 g H φ ρs Θ y : ℝ) :
    bagnoldVelocity ξ μs μ2 g H φ ρs Θ y =
      Real.sqrt (g * H) * ((2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
        Real.sqrt (φ * ρs * Real.cos Θ) *
        ((H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) / H ^ (1 / 2 : ℝ))) := by rfl

/-- Exact normalized Bagnold velocity formula `v_x(y) / √(g H)` matching `eq:bagnold`. -/
theorem bagnoldVelocity_div_sqrt {ξ μs μ2 g H φ ρs Θ y : ℝ} (hg : 0 < g) (hH : 0 < H) :
    bagnoldVelocity ξ μs μ2 g H φ ρs Θ y / Real.sqrt (g * H) =
      (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
        Real.sqrt (φ * ρs * Real.cos Θ) *
        ((H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) / H ^ (1 / 2 : ℝ)) := by
  rw [bagnoldVelocity_def, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (mul_pos hg hH)).ne']

/-- No-slip base boundary condition `bagnoldVelocity ... 0 = 0`. -/
theorem bagnoldVelocity_zero (ξ μs μ2 g H φ ρs Θ : ℝ) :
    bagnoldVelocity ξ μs μ2 g H φ ρs Θ 0 = 0 := by
  rw [bagnoldVelocity_def, sub_zero, sub_self, zero_div, mul_zero, mul_zero]

private lemma bagnoldVelocity_simplified (ξ μs μ2 : ℝ) {g H : ℝ} (φ ρs Θ y : ℝ)
    (hg : 0 ≤ g) (hH : 0 < H) :
    bagnoldVelocity ξ μs μ2 g H φ ρs Θ y =
      (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
        Real.sqrt (φ * ρs * g * Real.cos Θ) *
        (H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) := by
  rw [bagnoldVelocity_def, ← Real.sqrt_eq_rpow, Real.sqrt_mul hg]
  have hsH : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  have hmul_sqrt : Real.sqrt g * Real.sqrt (φ * ρs * Real.cos Θ) =
      Real.sqrt (φ * ρs * g * Real.cos Θ) := by
    rw [← Real.sqrt_mul hg]
    congr 1; ring
  calc Real.sqrt g * Real.sqrt H *
        (2 / 3 * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
          Real.sqrt (φ * ρs * Real.cos Θ) *
          ((H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) / Real.sqrt H))
      = (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
          (Real.sqrt g * Real.sqrt (φ * ρs * Real.cos Θ)) *
          (H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) * (Real.sqrt H / Real.sqrt H) := by ring
    _ = (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
          Real.sqrt (φ * ρs * g * Real.cos Θ) *
          (H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)) := by
          rw [hmul_sqrt, div_self hsH, mul_one]

/-- Vertical shear-rate derivative `v_x'(y)` of `bagnoldVelocity` for `y < H`. -/
theorem hasDerivAt_bagnoldVelocity {ξ μs μ2 g H φ ρs Θ y : ℝ}
    (hg : 0 ≤ g) (hH : 0 < H) (hφρ : 0 ≤ φ * ρs * Real.cos Θ) (hy : y < H) :
    HasDerivAt (bagnoldVelocity ξ μs μ2 g H φ ρs Θ)
      (ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
        Real.sqrt (φ * ρs * g * Real.cos Θ * (H - y))) y := by
  have hHy : 0 < H - y := sub_pos.mpr hy
  have hsub : HasDerivAt (fun s : ℝ ↦ H - s) (-1) y := by
    refine ((hasDerivAt_const y H).sub (hasDerivAt_id' y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * (H - y) ^ ((3 / 2 : ℝ) - 1)) (H - y) :=
    Real.hasDerivAt_rpow_const (Or.inl hHy.ne')
  have hcomp := hrpow.comp y hsub
  set C := (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
    Real.sqrt (φ * ρs * g * Real.cos Θ)
  have hmain := ((hasDerivAt_const y (H ^ (3 / 2 : ℝ))).sub hcomp).const_mul C
  refine hmain.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp only [Pi.sub_apply, Function.comp_apply]
    exact bagnoldVelocity_simplified ξ μs μ2 φ ρs Θ s hg hH
  · have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have hφρg : 0 ≤ φ * ρs * g * Real.cos Θ := by
      calc (0 : ℝ) ≤ (φ * ρs * Real.cos Θ) * g := mul_nonneg hφρ hg
        _ = φ * ρs * g * Real.cos Θ := by ring
    rw [hexp, ← Real.sqrt_eq_rpow]
    dsimp [C]
    rw [Real.sqrt_mul hφρg]
    ring

/-- Steady inclined-plane Bagnold flow satisfies the exact 3D `μ(I)` viscoplastic flow rule and
yield equation at every interior depth `y ∈ (0, H)`, with `D^{ve} = 0` and vanishing viscous stress
`viscousStress ϑ η D^{ve} = 0` for **all** bulk and shear viscosities `(ϑ, η)` (hence completely
independent of the coefficient of restitution `e`). -/
theorem bagnoldFlow_satisfies_constitutive_and_viscosity_indep
    {μs μ2 I0 d ρs φ g H Θ y : ℝ} (hI0 : 0 < I0) (hd : 0 < d)
    (hρs : 0 < ρs) (hφ : 0 < φ) (hg : 0 < g) (hH : 0 < H)
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) (htan_lo : μs < Real.tan Θ)
    (htan_hi : Real.tan Θ < μ2) (hy : y ∈ Set.Ioo 0 H) (ϑ η : ℝ) :
    let ξ := inertialFactorXi I0 d ρs
    let γDot := ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
      Real.sqrt (φ * ρs * g * Real.cos Θ * (H - y))
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, γDot, 0], ![0, 0, 0], ![0, 0, 0]]
    let D := Matrix.infinitesimalStrain L
    let σ := bagnoldStress φ ρs g H Θ y
    let Dp := plasticFlowRateTensor σ γDot
    let Dve := D - Dp
    let p := meanPressure σ
    let τ := equivDeviatoricStress σ
    let I := inertialNumber d ρs p γDot
    HasDerivAt (bagnoldVelocity ξ μs μ2 g H φ ρs Θ) γDot y ∧
      0 < γDot ∧
      D = Dp ∧
      Dve = 0 ∧
      viscousStress ϑ η Dve = 0 ∧
      τ = muOfI μs μ2 I0 I * p ∧
      IsYieldKKT (muOfI μs μ2 I0 I) p τ γDot := by
  dsimp only
  have hcos : 0 < Real.cos Θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hΘ.1], hΘ.2⟩
  have hφρ : 0 ≤ φ * ρs * Real.cos Θ := by positivity
  set ξ := inertialFactorXi I0 d ρs
  set pVal := φ * ρs * g * Real.cos Θ * (H - y)
  set γDot := ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) * Real.sqrt pVal
  have hderiv := hasDerivAt_bagnoldVelocity (ξ := ξ) (μs := μs) (μ2 := μ2) hg.le hH hφρ hy.2
  obtain ⟨_, _, hp_pos, hτ_pos, hp_eq, hτ_eq, hrat⟩ :=
    bagnoldStress_invariants hφ hρs hg hΘ ⟨hy.1.le, hy.2⟩
  have hdρ : 0 < d ^ 2 * ρs := by positivity
  have hξ_pos : 0 < ξ := by dsimp [ξ]; rw [inertialFactorXi_def]; positivity
  have hrat_tan : 0 < (Real.tan Θ - μs) / (μ2 - Real.tan Θ) :=
    div_pos (sub_pos.mpr htan_lo) (sub_pos.mpr htan_hi)
  have hγ_pos : 0 < γDot := mul_pos (mul_pos hξ_pos hrat_tan) (Real.sqrt_pos.mpr hp_pos)
  set L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, γDot, 0], ![0, 0, 0], ![0, 0, 0]]
  set D := Matrix.infinitesimalStrain L
  set σ := bagnoldStress φ ρs g H Θ y
  set Dp := plasticFlowRateTensor σ γDot
  have hDDp : D = Dp := by
    set τVal := φ * ρs * g * Real.sin Θ * (H - y)
    have hdev :
        Elasticity.deviatoric σ = Matrix.of ![![0, τVal, 0], ![τVal, 0, 0], ![0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Elasticity.deviatoric_apply, σ, bagnoldStress_def, Matrix.trace,
          Fin.sum_univ_three] <;>
        ring
    have hcancel : γDot / (2 * τVal) * τVal = γDot / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hτ_pos.ne']
    dsimp [D, Dp]
    rw [plasticFlowRateTensor_def]; dsimp only
    rw [hτ_eq, hdev, ite_eq_right_iff.mpr fun h ↦ absurd h hτ_pos.ne']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.infinitesimalStrain_apply, L, hcancel] <;> ring
  have hDve : D - Dp = 0 := sub_eq_zero.mpr hDDp
  have hvisc : viscousStress ϑ η (D - Dp) = 0 := by
    rw [hDve, viscousStress_def, trace_zero, mul_zero, zero_smul, Elasticity.deviatoric_zero,
      smul_zero, add_zero]
  have hI_eq : inertialNumber d ρs (meanPressure σ) γDot =
      I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) := by
    rw [hp_eq, inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos),
      Real.sqrt_div hdρ.le]
    dsimp [γDot, ξ]
    rw [inertialFactorXi_def]
    have hs1 : Real.sqrt (d ^ 2 * ρs) ≠ 0 := (Real.sqrt_pos.mpr hdρ).ne'
    have hs2 : Real.sqrt pVal ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    calc I0 / Real.sqrt (d ^ 2 * ρs) * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) * Real.sqrt pVal *
          (Real.sqrt (d ^ 2 * ρs) / Real.sqrt pVal)
        = I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
            (Real.sqrt (d ^ 2 * ρs) / Real.sqrt (d ^ 2 * ρs)) *
            (Real.sqrt pVal / Real.sqrt pVal) := by ring
      _ = I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) := by
          rw [div_self hs1, div_self hs2, mul_one, mul_one]
  have hI_pos : 0 < inertialNumber d ρs (meanPressure σ) γDot := by
    rw [hI_eq]; exact mul_pos hI0 hrat_tan
  have hμ_eq : muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot) = Real.tan Θ := by
    rw [muOfI_eq_div_add μs μ2 hI_pos hI0, hI_eq]
    have hsub2 : 0 < μ2 - Real.tan Θ := sub_pos.mpr htan_hi
    have hden_pos : 0 < I0 + I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) :=
      add_pos hI0 (mul_pos hI0 hrat_tan)
    suffices hfrac :
        (μ2 - μs) * (I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ))) /
          (I0 + I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ))) = Real.tan Θ - μs by
      rw [add_comm _ I0, hfrac]; ring
    rw [div_eq_iff hden_pos.ne']
    calc (μ2 - μs) * (I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)))
        = I0 * ((μ2 - μs) * (Real.tan Θ - μs) / (μ2 - Real.tan Θ)) := by ring
      _ = (Real.tan Θ - μs) * (I0 + I0 * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ))) := by
          rw [mul_add, ← mul_assoc, mul_comm (Real.tan Θ - μs) I0]
          have h1 : I0 * (Real.tan Θ - μs) +
              I0 * (Real.tan Θ - μs) * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) =
              I0 * ((μ2 - μs) * (Real.tan Θ - μs) / (μ2 - Real.tan Θ)) := by
            rw [← mul_one_add, one_add_div hsub2.ne']
            ring
          exact h1.symm
  have hyield : equivDeviatoricStress σ =
      muOfI μs μ2 I0 (inertialNumber d ρs (meanPressure σ) γDot) * meanPressure σ := by
    rw [hμ_eq]
    exact (div_eq_iff (by rw [hp_eq]; exact hp_pos.ne')).mp hrat
  refine ⟨hderiv, hγ_pos, hDDp, hDve, hvisc, hyield, ?_⟩
  rw [isYieldKKT_iff]
  exact ⟨by rw [hyield, sub_self, mul_zero], hγ_pos.le, by rw [hyield]⟩

/-- Uniqueness of the steady inclined-plane Bagnold velocity profile: any continuous velocity
profile `w` on `[0, H]` with no-slip base `w 0 = 0` and non-negative shear rate `w'(y) ≥ 0`
satisfying the `μ(I)` yield equation against `bagnoldStress` on `(0, H)` equals `bagnoldVelocity`
identically on `[0, H]`. -/
theorem bagnoldVelocity_unique {μs μ2 I0 d ρs φ g H Θ : ℝ} {w w' : ℝ → ℝ}
    (hI0 : 0 < I0) (hd : 0 < d) (hρs : 0 < ρs) (hφ : 0 < φ)
    (hg : 0 < g) (hH : 0 < H) (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2))
    (htan_lo : μs < Real.tan Θ) (htan_hi : Real.tan Θ < μ2)
    (hw_cont : ContinuousOn w (Set.Icc 0 H)) (hw0 : w 0 = 0)
    (hw_deriv : ∀ y ∈ Set.Ioo 0 H, HasDerivAt w (w' y) y)
    (hw'_nn : ∀ y ∈ Set.Ioo 0 H, 0 ≤ w' y)
    (hyield : ∀ y ∈ Set.Ioo 0 H,
      let σ := bagnoldStress φ ρs g H Θ y
      let p := meanPressure σ
      equivDeviatoricStress σ = muOfI μs μ2 I0 (inertialNumber d ρs p (w' y)) * p) :
    ∀ y ∈ Set.Icc 0 H, w y = bagnoldVelocity (inertialFactorXi I0 d ρs) μs μ2 g H φ ρs Θ y := by
  set ξ := inertialFactorXi I0 d ρs
  set vB := bagnoldVelocity ξ μs μ2 g H φ ρs Θ
  have hvB_cont : ContinuousOn vB (Set.Icc 0 H) := by
    have heq : Set.EqOn
        (fun y ↦ (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
          Real.sqrt (φ * ρs * g * Real.cos Θ) * (H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)))
        vB (Set.Icc 0 H) :=
      fun y _ ↦ (bagnoldVelocity_simplified ξ μs μ2 φ ρs Θ y hg.le hH).symm
    refine ContinuousOn.congr ?_ heq.symm
    refine continuousOn_const.mul (continuousOn_const.sub ?_)
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hdiff_deriv_zero : ∀ y ∈ Set.Ioo 0 H, HasDerivAt (fun s ↦ w s - vB s) 0 y := by
    intro y hy
    obtain ⟨hderivB, hγB_pos, _, _, _, hyieldB, _⟩ :=
      bagnoldFlow_satisfies_constitutive_and_viscosity_indep hI0 hd hρs hφ hg hH hΘ
        htan_lo htan_hi hy 0 0
    obtain ⟨_, _, hp_pos, _, hp_eq, _, _⟩ :=
      bagnoldStress_invariants hφ hρs hg hΘ ⟨hy.1.le, hy.2⟩
    set σ := bagnoldStress φ ρs g H Θ y
    set p := meanPressure σ
    have hp_pos' : 0 < p := hp_eq ▸ hp_pos
    have hμ_eq :
        muOfI μs μ2 I0 (inertialNumber d ρs p (w' y)) =
          muOfI μs μ2 I0 (inertialNumber d ρs p
            (ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
              Real.sqrt (φ * ρs * g * Real.cos Θ * (H - y)))) := by
      have hw_y := hyield y hy
      exact mul_right_cancel₀ hp_pos'.ne' (hw_y.symm.trans hyieldB)
    have hμ_lt : μs < μ2 := htan_lo.trans htan_hi
    have hw'_pos : 0 < w' y := by
      rcases eq_or_lt_of_le (hw'_nn y hy) with h0 | hpos
      · exfalso
        have hIw0 : inertialNumber d ρs p (w' y) = 0 := by
          rw [← h0, inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos'),
            zero_mul]
        have hμw : muOfI μs μ2 I0 (inertialNumber d ρs p (w' y)) = μs := by
          rw [hIw0, muOfI_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        have hIB_pos : 0 < inertialNumber d ρs p
            (ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
              Real.sqrt (φ * ρs * g * Real.cos Θ * (H - y))) := by
          rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos')]
          exact mul_pos hγB_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hp_pos'))
        have hmem := muOfI_mem_Ioo hμ_lt hIB_pos hI0
        rw [← hμ_eq, hμw] at hmem
        exact lt_irrefl μs hmem.1
      · exact hpos
    have hIw_pos : 0 < inertialNumber d ρs p (w' y) := by
      rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos')]
      exact mul_pos hw'_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hp_pos'))
    have hIB_pos : 0 < inertialNumber d ρs p
        (ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
          Real.sqrt (φ * ρs * g * Real.cos Θ * (H - y))) := by
      rw [inertialNumber_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos')]
      exact mul_pos hγB_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hp_pos'))
    have hI_inj := (strictMonoOn_muOfI hμ_lt hI0).injOn hIw_pos hIB_pos hμ_eq
    rw [inertialNumber_def, inertialNumber_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos'),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_pos')] at hI_inj
    have hrad_ne : Real.sqrt (d ^ 2 * ρs / p) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (by positivity) hp_pos')).ne'
    have hw'_eq := mul_right_cancel₀ hrad_ne hI_inj
    refine ((hw_deriv y hy).sub hderivB).congr_deriv ?_
    rw [hw'_eq, sub_self]
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · rw [hw0]; dsimp [vB]; rw [bagnoldVelocity_zero]
  · have hsub_cont : ContinuousOn (fun s ↦ w s - vB s) (Set.Icc 0 y) :=
      (hw_cont.sub hvB_cont).mono (Set.Icc_subset_Icc_right hy.2)
    have hsub_diff : DifferentiableOn ℝ (fun s ↦ w s - vB s) (Set.Ioo 0 y) := fun s hs ↦
      (hdiff_deriv_zero s ⟨hs.1, hs.2.trans_le hy.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_deriv_eq_slope (fun s ↦ w s - vB s) hy_pos hsub_cont hsub_diff
    have hc_zero : deriv (fun s ↦ w s - vB s) c = 0 :=
      (hdiff_deriv_zero c ⟨hc_mem.1, hc_mem.2.trans_le hy.2⟩).deriv
    have hvB0 : vB 0 = 0 := bagnoldVelocity_zero _ _ _ _ _ _ _ _
    rw [hc_zero, hw0, hvB0, sub_self, sub_zero, eq_comm, div_eq_zero_iff] at hc_eq
    exact sub_eq_zero.mp (hc_eq.resolve_right (sub_ne_zero.mpr hy_pos.ne'))

/-- Depth-averaged Bagnold horizontal velocity `v̄_x` (`eq:bagnold_avg`). -/
def bagnoldDepthAvgVelocity (ξ μs μ2 g H φ ρs Θ : ℝ) : ℝ :=
  Real.sqrt (g * H) * ((2 / 5 : ℝ) * ξ * H * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
    Real.sqrt (φ * ρs * Real.cos Θ))

theorem bagnoldDepthAvgVelocity_def (ξ μs μ2 g H φ ρs Θ : ℝ) :
    bagnoldDepthAvgVelocity ξ μs μ2 g H φ ρs Θ =
      Real.sqrt (g * H) * ((2 / 5 : ℝ) * ξ * H * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
        Real.sqrt (φ * ρs * Real.cos Θ)) := by rfl

/-- Exact normalized depth-averaged Bagnold velocity `v̄_x / √(g H)` matching `eq:bagnold_avg`. -/
theorem bagnoldDepthAvgVelocity_div_sqrt {ξ μs μ2 g H φ ρs Θ : ℝ} (hg : 0 < g) (hH : 0 < H) :
    bagnoldDepthAvgVelocity ξ μs μ2 g H φ ρs Θ / Real.sqrt (g * H) =
      (2 / 5 : ℝ) * ξ * H * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
        Real.sqrt (φ * ρs * Real.cos Θ) := by
  rw [bagnoldDepthAvgVelocity_def, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (mul_pos hg hH)).ne']

/-- Exact depth-average integral identity `(1 / H) ∫₀^H v_x(y) dy = bagnoldDepthAvgVelocity`
(`eq:bagnold_avg`). -/
theorem integral_bagnoldVelocity_eq_depthAvg {ξ μs μ2 g H φ ρs Θ : ℝ}
    (hg : 0 ≤ g) (hH : 0 < H) :
    H⁻¹ * ∫ y in (0 : ℝ)..H, bagnoldVelocity ξ μs μ2 g H φ ρs Θ y =
      bagnoldDepthAvgVelocity ξ μs μ2 g H φ ρs Θ := by
  set C := (2 / 3 : ℝ) * ξ * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
    Real.sqrt (φ * ρs * g * Real.cos Θ)
  let F : ℝ → ℝ := fun y ↦ C * (H ^ (3 / 2 : ℝ) * y + (2 / 5 : ℝ) * (H - y) ^ (5 / 2 : ℝ))
  have hF_cont : ContinuousOn F (Set.Icc 0 H) := by
    refine continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add ?_)
    refine continuousOn_const.mul ?_
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hF_deriv : ∀ y ∈ Set.Ioo 0 H,
      HasDerivAt F (bagnoldVelocity ξ μs μ2 g H φ ρs Θ y) y := by
    intro y hy
    have hHy : 0 < H - y := sub_pos.mpr hy.2
    have hsub : HasDerivAt (fun s : ℝ ↦ H - s) (-1) y := by
      refine ((hasDerivAt_const y H).sub (hasDerivAt_id' y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (5 / 2 : ℝ))
        ((5 / 2 : ℝ) * (H - y) ^ ((5 / 2 : ℝ) - 1)) (H - y) :=
      Real.hasDerivAt_rpow_const (Or.inl hHy.ne')
    have h1 : HasDerivAt (fun s : ℝ ↦ H ^ (3 / 2 : ℝ) * s) (H ^ (3 / 2 : ℝ) * 1) y :=
      (hasDerivAt_id' y).const_mul (H ^ (3 / 2 : ℝ))
    have h2 := (hrpow.comp y hsub).const_mul (2 / 5 : ℝ)
    refine ((h1.add h2).const_mul C).congr_deriv ?_
    have hexp : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [hexp, bagnoldVelocity_simplified ξ μs μ2 φ ρs Θ y hg hH]
    dsimp [C]
    ring
  have hint_cont : ContinuousOn (bagnoldVelocity ξ μs μ2 g H φ ρs Θ) (Set.uIcc 0 H) := by
    rw [Set.uIcc_of_le hH.le]
    have heq : Set.EqOn
        (fun y ↦ C * (H ^ (3 / 2 : ℝ) - (H - y) ^ (3 / 2 : ℝ)))
        (bagnoldVelocity ξ μs μ2 g H φ ρs Θ) (Set.Icc 0 H) :=
      fun y _ ↦ (bagnoldVelocity_simplified ξ μs μ2 φ ρs Θ y hg hH).symm
    refine ContinuousOn.congr ?_ heq.symm
    refine continuousOn_const.mul (continuousOn_const.sub ?_)
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH.le hF_cont hF_deriv
    hint_cont.intervalIntegrable
  rw [hFTC]
  dsimp only [F]
  rw [sub_self, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0), mul_zero, add_zero,
    mul_zero, zero_add, sub_zero]
  have hH_pow : H ^ (3 / 2 : ℝ) * H = H ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hH.ne']
    norm_num
  have hH_div : H⁻¹ * H ^ (5 / 2 : ℝ) = H * Real.sqrt H := by
    have h1 : H ^ (5 / 2 : ℝ) = H * (H * H ^ (1 / 2 : ℝ)) := by
      calc H ^ (5 / 2 : ℝ) = H ^ ((3 / 2 : ℝ) + 1) := by norm_num
        _ = H ^ (3 / 2 : ℝ) * H := Real.rpow_add_one hH.ne' _
        _ = H ^ ((1 / 2 : ℝ) + 1) * H := by norm_num
        _ = (H ^ (1 / 2 : ℝ) * H) * H := by rw [Real.rpow_add_one hH.ne']
        _ = H * (H * H ^ (1 / 2 : ℝ)) := by ring
    rw [h1, ← Real.sqrt_eq_rpow, inv_mul_cancel_left₀ hH.ne']
  have hsqrt_prod : Real.sqrt (g * H) * Real.sqrt (φ * ρs * Real.cos Θ) =
      Real.sqrt H * Real.sqrt (φ * ρs * g * Real.cos Θ) := by
    calc Real.sqrt (g * H) * Real.sqrt (φ * ρs * Real.cos Θ)
        = Real.sqrt H * (Real.sqrt g * Real.sqrt (φ * ρs * Real.cos Θ)) := by
            rw [Real.sqrt_mul hg]; ring
      _ = Real.sqrt H * Real.sqrt (φ * ρs * g * Real.cos Θ) := by
            rw [← Real.sqrt_mul hg]; congr 2; ring
  calc H⁻¹ * (C * (H ^ (3 / 2 : ℝ) * H) - C * (2 / 5 * H ^ (5 / 2 : ℝ)))
      = (3 / 5 : ℝ) * C * (H⁻¹ * H ^ (5 / 2 : ℝ)) := by rw [hH_pow]; ring
    _ = (2 / 5 : ℝ) * ξ * H * ((Real.tan Θ - μs) / (μ2 - Real.tan Θ)) *
          (Real.sqrt H * Real.sqrt (φ * ρs * g * Real.cos Θ)) := by
          rw [hH_div]; dsimp [C]; ring
    _ = bagnoldDepthAvgVelocity ξ μs μ2 g H φ ρs Θ := by
          rw [bagnoldDepthAvgVelocity_def, ← hsqrt_prod]; ring

/-! ### 2. Material Point Method (MPM) Discretization Conservation (Appendix A.1) -/

section MPMDiscretization

/-- MPM consistent mass matrix `m_{IJ} = ∑_p S_{Ip} S_{Jp} m_p` (`eq:mpm-mass-matrix`). -/
def mpmConsistentMassMatrix {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ) (mp : ιP → ℝ) :
    Matrix ιN ιN ℝ :=
  Matrix.of fun I J ↦ ∑ p : ιP, S I p * S J p * mp p

theorem mpmConsistentMassMatrix_def {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ)
    (mp : ιP → ℝ) :
    mpmConsistentMassMatrix S mp = Matrix.of fun I J ↦ ∑ p : ιP, S I p * S J p * mp p := by rfl

@[simp]
theorem mpmConsistentMassMatrix_apply {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ)
    (mp : ιP → ℝ) (I J : ιN) :
    mpmConsistentMassMatrix S mp I J = ∑ p : ιP, S I p * S J p * mp p := by rfl

/-- Symmetry of the MPM consistent mass matrix. -/
theorem isSymm_mpmConsistentMassMatrix {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ)
    (mp : ιP → ℝ) :
    (mpmConsistentMassMatrix S mp).IsSymm := by
  ext I J
  simp only [transpose_apply, mpmConsistentMassMatrix_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Non-negativity of the consistent-mass quadratic form `∑_{I,J} w_I m_{IJ} w_J ≥ 0` for
non-negative particle masses `m_p ≥ 0`. -/
theorem mpmConsistentMassMatrix_quad_nonneg {ιN ιP : Type*} [Fintype ιN] [Fintype ιP]
    (S : ιN → ιP → ℝ) {mp : ιP → ℝ} (hmp : ∀ p, 0 ≤ mp p) (w : ιN → ℝ) :
    0 ≤ ∑ I : ιN, ∑ J : ιN, w I * mpmConsistentMassMatrix S mp I J * w J := by
  have hid : (∑ I : ιN, ∑ J : ιN, w I * mpmConsistentMassMatrix S mp I J * w J) =
      ∑ p : ιP, mp p * (∑ I : ιN, S I p * w I) ^ 2 := by
    calc ∑ I : ιN, ∑ J : ιN, w I * mpmConsistentMassMatrix S mp I J * w J
        = ∑ I : ιN, ∑ p : ιP, ∑ J : ιN, mp p * ((S I p * w I) * (S J p * w J)) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp only [mpmConsistentMassMatrix_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
      _ = ∑ p : ιP, ∑ I : ιN, ∑ J : ιN, mp p * ((S I p * w I) * (S J p * w J)) := Finset.sum_comm
      _ = ∑ p : ιP, mp p * (∑ I : ιN, S I p * w I) ^ 2 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [sq, Finset.sum_mul]
  rw [hid]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hmp p) (sq_nonneg _)

/-- Lumped nodal mass `m_I = ∑_p S_{Ip} m_p` (`eq:initial_nodal_velocity`). -/
def mpmNodalMass {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ) (mp : ιP → ℝ) (I : ιN) : ℝ :=
  ∑ p : ιP, S I p * mp p

theorem mpmNodalMass_def {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ) (mp : ιP → ℝ)
    (I : ιN) :
    mpmNodalMass S mp I = ∑ p : ιP, S I p * mp p := by rfl

@[simp]
theorem mpmNodalMass_apply {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ) (mp : ιP → ℝ)
    (I : ιN) :
    mpmNodalMass S mp I = ∑ p : ιP, S I p * mp p := by rfl

/-- Under a nodal partition of unity `∑_J S_{Jp} = 1`, row-summing `mpmConsistentMassMatrix`
recovers the lumped nodal mass `mpmNodalMass`, and summing `mpmNodalMass` conserves total particle
mass `∑_I m_I = ∑_p m_p`. -/
theorem mpmConsistentMassMatrix_rowSum {ιN ιP : Type*} [Fintype ιN] [Fintype ιP]
    {S : ιN → ιP → ℝ} (mp : ιP → ℝ) (hpou : ∀ p : ιP, ∑ J : ιN, S J p = 1) :
    (∀ I : ιN, ∑ J : ιN, mpmConsistentMassMatrix S mp I J = mpmNodalMass S mp I) ∧
      ∑ I : ιN, mpmNodalMass S mp I = ∑ p : ιP, mp p := by
  refine ⟨fun I ↦ ?_, ?_⟩
  · simp only [mpmConsistentMassMatrix_apply, mpmNodalMass_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have : ∑ x : ιN, S I p * S x p * mp p = S I p * (∑ x : ιN, S x p) * mp p := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [this, hpou p, mul_one]
  · simp only [mpmNodalMass_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_mul, hpou p, one_mul]

/-- Alias extracting total mass conservation `∑_I m_I = ∑_p m_p`. -/
theorem mpmNodalMass_sum_eq {ιN ιP : Type*} [Fintype ιN] [Fintype ιP]
    {S : ιN → ιP → ℝ} (mp : ιP → ℝ) (hpou : ∀ p : ιP, ∑ I : ιN, S I p = 1) :
    ∑ I : ιN, mpmNodalMass S mp I = ∑ p : ιP, mp p :=
  (mpmConsistentMassMatrix_rowSum mp hpou).2

/-- Particle-to-grid mapped nodal velocity `v_I = (1 / m_I) ∑_p S_{Ip} m_p v_p`
(`eq:initial_nodal_velocity`). -/
def mpmNodalVelocity {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ) (mp : ιP → ℝ)
    (vp : ιP → Fin 3 → ℝ) (I : ιN) : Fin 3 → ℝ :=
  (mpmNodalMass S mp I)⁻¹ • ∑ p : ιP, (S I p * mp p) • vp p

theorem mpmNodalVelocity_def {ιN ιP : Type*} [Fintype ιP] (S : ιN → ιP → ℝ) (mp : ιP → ℝ)
    (vp : ιP → Fin 3 → ℝ) (I : ιN) :
    mpmNodalVelocity S mp vp I =
      (mpmNodalMass S mp I)⁻¹ • ∑ p : ιP, (S I p * mp p) • vp p := by rfl

/-- Exact conservation of total linear momentum in the MPM particle-to-grid transfer
`∑_I m_I v_I = ∑_p m_p v_p` whenever active nodes have non-zero mass and `S` forms a partition of
unity. -/
theorem mpmNodalMomentum_sum_eq {ιN ιP : Type*} [Fintype ιN] [Fintype ιP]
    {S : ιN → ιP → ℝ} {mp : ιP → ℝ} (vp : ιP → Fin 3 → ℝ)
    (hpou : ∀ p : ιP, ∑ I : ιN, S I p = 1)
    (hact : ∀ I p, S I p * mp p ≠ 0 → mpmNodalMass S mp I ≠ 0) :
    ∑ I : ιN, mpmNodalMass S mp I • mpmNodalVelocity S mp vp I =
      ∑ p : ιP, mp p • vp p := by
  have hnode : ∀ I : ιN,
      mpmNodalMass S mp I • mpmNodalVelocity S mp vp I =
        ∑ p : ιP, (S I p * mp p) • vp p := by
    intro I
    rw [mpmNodalVelocity_def]
    by_cases hm : mpmNodalMass S mp I = 0
    · rw [hm, zero_smul]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h0 : S I p * mp p = 0 := by
        by_contra hne
        exact hact I p hne hm
      rw [h0, zero_smul]
    · exact smul_inv_smul₀ hm _
  simp_rw [hnode]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ x : ιN, S x p * mp p * vp p k = (∑ x : ιN, S x p) * (mp p * vp p k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [this, hpou p, one_mul]

/-- MPM particle velocity gradient `L_p = ∑_I ∇S_{Ip} ⊗ v_I` (`eq:velocity_gradient`, with standard
spatial velocity gradient convention `(∇v)_{ij} = ∂_j v_i`). -/
def mpmParticleVelocityGradient {ιN : Type*} [Fintype ιN] (gradS : ιN → Fin 3 → ℝ)
    (vNode : ιN → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∑ I : ιN, vNode I i * gradS I j

theorem mpmParticleVelocityGradient_def {ιN : Type*} [Fintype ιN] (gradS : ιN → Fin 3 → ℝ)
    (vNode : ιN → Fin 3 → ℝ) :
    mpmParticleVelocityGradient gradS vNode =
      Matrix.of fun i j ↦ ∑ I : ιN, vNode I i * gradS I j := by rfl

/-- Exact exponential MPM particle volume update `V^{n+1}_p = V^n_p exp(Δt tr(L^{n+1}_p))`
(`eq:initial_velocity`). -/
def mpmVolumeUpdate (Vn Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Vn * Real.exp (Δt * L.trace)

theorem mpmVolumeUpdate_def (Vn Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    mpmVolumeUpdate Vn Δt L = Vn * Real.exp (Δt * L.trace) := by rfl

/-- Updated MPM particle bulk density `ρ^{n+1}_p = m_p / V^{n+1}_p` (`eq:initial_velocity`). -/
def mpmDensityUpdate (mp Vn Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  mp / mpmVolumeUpdate Vn Δt L

theorem mpmDensityUpdate_def (mp Vn Δt : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    mpmDensityUpdate mp Vn Δt L = mp / mpmVolumeUpdate Vn Δt L := by rfl

/-- `mpmDensityUpdate` and `mpmVolumeUpdate` solve the exact continuum mass-conservation ODE
`ρ̇ + ρ tr(L) = 0` (`eq:mass_momentum_balance`) under constant `L` and conserve particle mass
`ρ^{n+1}_p V^{n+1}_p = m_p`. -/
theorem mpmDensityUpdate_satisfies_massODE {mp Vn : ℝ} (hVn : Vn ≠ 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mpmVolumeUpdate Vn s L) (mpmVolumeUpdate Vn t L * L.trace) t ∧
      HasDerivAt (fun s ↦ mpmDensityUpdate mp Vn s L)
        (-(mpmDensityUpdate mp Vn t L * L.trace)) t ∧
      mpmDensityUpdate mp Vn t L * mpmVolumeUpdate Vn t L = mp := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * L.trace) L.trace t := by
    simpa using (hasDerivAt_id' t).mul_const L.trace
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s * L.trace))
      (Real.exp (t * L.trace) * L.trace) t := by
    refine ((Real.hasDerivAt_exp (t * L.trace)).comp t hlin).congr_deriv ?_; ring
  have hV : HasDerivAt (fun s ↦ mpmVolumeUpdate Vn s L) (mpmVolumeUpdate Vn t L * L.trace) t := by
    refine (hexp.const_mul Vn).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (mpmVolumeUpdate_def Vn s L).symm) |>.congr_deriv ?_
    rw [mpmVolumeUpdate_def]; ring
  have hVt_ne : mpmVolumeUpdate Vn t L ≠ 0 :=
    mul_ne_zero hVn (Real.exp_ne_zero _)
  have hρ : HasDerivAt (fun s ↦ mpmDensityUpdate mp Vn s L)
      (-(mpmDensityUpdate mp Vn t L * L.trace)) t := by
    have hd := (hasDerivAt_const t mp).div hV hVt_ne
    refine hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (mpmDensityUpdate_def mp Vn s L).symm) |>.congr_deriv ?_
    rw [mpmDensityUpdate_def, div_mul_eq_mul_div, ← neg_div,
      div_eq_div_iff (pow_ne_zero 2 hVt_ne) hVt_ne]
    ring
  refine ⟨hV, hρ, ?_⟩
  rw [mpmDensityUpdate_def, div_mul_cancel₀ _ hVt_ne]

/-- FLIP particle velocity update `v^{n+1}_p = v^n_p + Δt ∑_I N_{Ip} a^{n+1}_I`
(`eq:mpm-position-update`). -/
def mpmFlipVelocityUpdate {ιN : Type*} [Fintype ιN] (vp : Fin 3 → ℝ) (Δt : ℝ) (N : ιN → ℝ)
    (aNode : ιN → Fin 3 → ℝ) : Fin 3 → ℝ :=
  vp + Δt • ∑ I : ιN, N I • aNode I

theorem mpmFlipVelocityUpdate_def {ιN : Type*} [Fintype ιN] (vp : Fin 3 → ℝ) (Δt : ℝ)
    (N : ιN → ℝ) (aNode : ιN → Fin 3 → ℝ) :
    mpmFlipVelocityUpdate vp Δt N aNode = vp + Δt • ∑ I : ιN, N I • aNode I := by rfl

/-- FLIP particle position update `x^{n+1}_p = x^n_p + Δt ∑_I N_{Ip} v^{n+1}_I`
(`eq:mpm-position-update`). -/
def mpmFlipPositionUpdate {ιN : Type*} [Fintype ιN] (xp : Fin 3 → ℝ) (Δt : ℝ) (N : ιN → ℝ)
    (vNodeNext : ιN → Fin 3 → ℝ) : Fin 3 → ℝ :=
  xp + Δt • ∑ I : ιN, N I • vNodeNext I

theorem mpmFlipPositionUpdate_def {ιN : Type*} [Fintype ιN] (xp : Fin 3 → ℝ) (Δt : ℝ)
    (N : ιN → ℝ) (vNodeNext : ιN → Fin 3 → ℝ) :
    mpmFlipPositionUpdate xp Δt N vNodeNext = xp + Δt • ∑ I : ιN, N I • vNodeNext I := by rfl

/-- For any symmetric Cauchy stress `σ`, the full-gradient weak-form inner product `⟪σ, G⟫_ℝ`
(`eq:momentum_balance_weak_residual`, `article.tex:1002`) coincides with the symmetric-gradient
contraction `⟪σ, Matrix.infinitesimalStrain G⟫_ℝ`. -/
theorem frobenius_inner_symm_eq_infinitesimalStrain {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪σ, G⟫_ℝ = ⟪σ, Matrix.infinitesimalStrain G⟫_ℝ := by
  calc ⟪σ, G⟫_ℝ
      = ⟪Elasticity.applyMatrix Elasticity.symmIdentity σ, G⟫_ℝ := by
          rw [Elasticity.applyMatrix_symmIdentity_of_isSymm hσ]
    _ = ⟪σ, Elasticity.applyMatrix Elasticity.symmIdentity G⟫_ℝ :=
          (Elasticity.frobenius_inner_applyMatrix_of_hasMajorSymm
            Elasticity.hasMajorSymm_symmIdentity σ G).symm
    _ = ⟪σ, Matrix.infinitesimalStrain G⟫_ℝ := by
          rw [Elasticity.applyMatrix_symmIdentity]

end MPMDiscretization

/-! ### 3. Von Neumann Stability and Critical Time Step (Appendix A.2) -/

/-- Mesh-scaled non-dimensional bulk viscosity `ϑ̂ = ϑ / (h √(M ρ))` (`article.tex:1080`). -/
def meshNondimViscosity (ϑ h M ρ : ℝ) : ℝ :=
  ϑ / (h * Real.sqrt (M * ρ))

theorem meshNondimViscosity_def (ϑ h M ρ : ℝ) :
    meshNondimViscosity ϑ h M ρ = ϑ / (h * Real.sqrt (M * ρ)) := by rfl

@[simp]
theorem meshNondimViscosity_apply (ϑ h M ρ : ℝ) :
    meshNondimViscosity ϑ h M ρ = ϑ / (h * Real.sqrt (M * ρ)) := by rfl

/-- Explicit-scheme critical time increment `Δt_{cr} = h √(ρ / M) (√(ϑ̂^2 + 1) - ϑ̂)`
(`article.tex:1076`). -/
def criticalTimeStep (h ρ M ϑ : ℝ) : ℝ :=
  let ϑHat := meshNondimViscosity ϑ h M ρ
  h * Real.sqrt (ρ / M) * (Real.sqrt (ϑHat ^ 2 + 1) - ϑHat)

theorem criticalTimeStep_def (h ρ M ϑ : ℝ) :
    criticalTimeStep h ρ M ϑ =
      let ϑHat := meshNondimViscosity ϑ h M ρ
      h * Real.sqrt (ρ / M) * (Real.sqrt (ϑHat ^ 2 + 1) - ϑHat) := by rfl

/-- Rationalized positive-denominator closed form
`criticalTimeStep h ρ M ϑ = h^2 ρ / (√(ϑ^2 + h^2 M ρ) + ϑ)` for `0 < h, ρ, M`. -/
theorem criticalTimeStep_eq_rationalized {h ρ M : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hM : 0 < M)
    (ϑ : ℝ) :
    criticalTimeStep h ρ M ϑ = h ^ 2 * ρ / (Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) + ϑ) := by
  rw [criticalTimeStep_def]
  dsimp only
  set x := meshNondimViscosity ϑ h M ρ
  have hx_lt : |x| < Real.sqrt (x ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have hx_den : 0 < Real.sqrt (x ^ 2 + 1) + x := by linarith [neg_le_abs x]
  have hconj : Real.sqrt (x ^ 2 + 1) - x = 1 / (Real.sqrt (x ^ 2 + 1) + x) := by
    rw [eq_div_iff hx_den.ne']
    have hsq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    nlinarith
  rw [hconj]
  set S := h * Real.sqrt (M * ρ)
  have hS_pos : 0 < S := mul_pos hh (Real.sqrt_pos.mpr (mul_pos hM hρ))
  have hS_sq : S ^ 2 = h ^ 2 * M * ρ := by
    dsimp [S]
    rw [mul_pow, Real.sq_sqrt (mul_pos hM hρ).le]
    ring
  have hx_S : S * x = ϑ := by
    dsimp [S, x]
    rw [meshNondimViscosity_def, mul_div_cancel₀ _ hS_pos.ne']
  have hsqrt_S : S * Real.sqrt (x ^ 2 + 1) = Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) := by
    rw [← Real.sqrt_sq hS_pos.le, ← Real.sqrt_mul (sq_nonneg S)]
    congr 1
    calc S ^ 2 * (x ^ 2 + 1) = (S * x) ^ 2 + S ^ 2 := by ring
      _ = ϑ ^ 2 + h ^ 2 * M * ρ := by rw [hx_S, hS_sq]
  have hnum_S : h * Real.sqrt (ρ / M) * S = h ^ 2 * ρ := by
    dsimp [S]
    have hmul : Real.sqrt (ρ / M) * Real.sqrt (M * ρ) = ρ := by
      rw [← Real.sqrt_mul (div_nonneg hρ.le hM.le)]
      have h1 : ρ / M * (M * ρ) = ρ ^ 2 := by
        rw [div_mul_eq_mul_div, div_eq_iff hM.ne']; ring
      rw [h1, Real.sqrt_sq hρ.le]
    calc h * Real.sqrt (ρ / M) * (h * Real.sqrt (M * ρ))
        = h ^ 2 * (Real.sqrt (ρ / M) * Real.sqrt (M * ρ)) := by ring
      _ = h ^ 2 * ρ := by rw [hmul]
  have hden2 : 0 < Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) + ϑ := by
    rw [← hsqrt_S, ← hx_S, ← mul_add]
    exact mul_pos hS_pos hx_den
  calc h * Real.sqrt (ρ / M) * (1 / (Real.sqrt (x ^ 2 + 1) + x))
      = (h * Real.sqrt (ρ / M) * S) / (S * (Real.sqrt (x ^ 2 + 1) + x)) := by
          field_simp [hx_den.ne', hS_pos.ne']
    _ = h ^ 2 * ρ / (Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) + ϑ) := by
          rw [hnum_S, mul_add, hsqrt_S, hx_S]

/-- Elastic CFL recovery (`article.tex:1082`): at `ϑ = 0` (and continuously as `ϑ → 0`),
`criticalTimeStep h ρ M ϑ = h √(ρ / M)`. -/
theorem criticalTimeStep_zero {h ρ M : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hM : 0 < M) :
    criticalTimeStep h ρ M 0 = h * Real.sqrt (ρ / M) ∧
      Tendsto (criticalTimeStep h ρ M) (𝓝 0) (𝓝 (h * Real.sqrt (ρ / M))) := by
  have h0 : criticalTimeStep h ρ M 0 = h * Real.sqrt (ρ / M) := by
    rw [criticalTimeStep_def, meshNondimViscosity_def, zero_div]
    simp
  refine ⟨h0, ?_⟩
  rw [← h0]
  have hc : Continuous (fun ϑ : ℝ ↦ h ^ 2 * ρ / (Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) + ϑ)) := by
    refine continuous_const.div ?_ fun ϑ ↦ ?_
    · exact (Real.continuous_sqrt.comp
        ((continuous_pow 2).add continuous_const)).add continuous_id
    · have hlt : |ϑ| < Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg ϑ) (lt_add_of_pos_right _ (by positivity))
      linarith [neg_le_abs ϑ]
  have ht := hc.tendsto 0
  rw [← criticalTimeStep_eq_rationalized hh hρ hM 0] at ht
  exact ht.congr fun ϑ ↦ (criticalTimeStep_eq_rationalized hh hρ hM ϑ).symm

/-- Strict decrease of `criticalTimeStep h ρ M ϑ` with respect to bulk viscosity `ϑ` on `[0, ∞)`
(`article.tex:1082`). -/
theorem strictAntiOn_criticalTimeStep {h ρ M : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hM : 0 < M) :
    StrictAntiOn (criticalTimeStep h ρ M) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [criticalTimeStep_eq_rationalized hh hρ hM x, criticalTimeStep_eq_rationalized hh hρ hM y]
  have hx_den : 0 < Real.sqrt (x ^ 2 + h ^ 2 * M * ρ) + x :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hx
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy.le 2
  have hsqrt_le : Real.sqrt (x ^ 2 + h ^ 2 * M * ρ) ≤ Real.sqrt (y ^ 2 + h ^ 2 * M * ρ) :=
    Real.sqrt_le_sqrt (by linarith)
  exact div_lt_div_of_pos_left (by positivity) hx_den (by linarith)

/-- Purely viscous parabolic stability limit (`article.tex:1084`): for `0 < h, ρ, ϑ`,
`lim_{M → 0⁺} criticalTimeStep h ρ M ϑ = h^2 ρ / (2 ϑ)`. -/
theorem tendsto_criticalTimeStep_viscous_limit {h ρ ϑ : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ) (hϑ : 0 < ϑ) :
    Tendsto (fun M : ℝ ↦ criticalTimeStep h ρ M ϑ) (𝓝[>] 0) (𝓝 (h ^ 2 * ρ / (2 * ϑ))) := by
  have hc : ContinuousAt
      (fun M : ℝ ↦ h ^ 2 * ρ / (Real.sqrt (ϑ ^ 2 + h ^ 2 * M * ρ) + ϑ)) 0 := by
    refine continuousAt_const.div ?_ ?_
    · refine (Real.continuous_sqrt.continuousAt.comp ?_).add continuousAt_const
      exact continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
    · rw [mul_zero, zero_mul, add_zero, Real.sqrt_sq hϑ.le]
      linarith
  have hval : h ^ 2 * ρ / (Real.sqrt (ϑ ^ 2 + h ^ 2 * 0 * ρ) + ϑ) = h ^ 2 * ρ / (2 * ϑ) := by
    rw [mul_zero, zero_mul, add_zero, Real.sqrt_sq hϑ.le, ← two_mul]
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [hval] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  exact (criticalTimeStep_eq_rationalized hh hρ hM ϑ).symm

/-- Discrete 1D spatial negative-Laplacian Fourier symbol `(4 / h^2) sin^2(θ / 2)` for mesh spacing
`h` and wavenumber angle `θ`. -/
def discreteLaplacianSymbol (h θ : ℝ) : ℝ :=
  (4 / h ^ 2) * Real.sin (θ / 2) ^ 2

theorem discreteLaplacianSymbol_def (h θ : ℝ) :
    discreteLaplacianSymbol h θ = (4 / h ^ 2) * Real.sin (θ / 2) ^ 2 := by rfl

/-- Explicit-MPM (symplectic-Euler) `2 × 2` Von Neumann Fourier amplification matrix for the
viscoelastic wave equation `ρ u_tt = M u_xx + ϑ u_xxt` on mesh size `h` and step `Δt`. -/
def vonNeumannAmpMatrix (h ρ M ϑ Δt θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lam := discreteLaplacianSymbol h θ
  let ωSq := (M / ρ) * lam
  let c := (ϑ / ρ) * lam
  Matrix.of ![![1 - ωSq * Δt ^ 2, Δt * (1 - c * Δt)], ![-ωSq * Δt, 1 - c * Δt]]

theorem vonNeumannAmpMatrix_def (h ρ M ϑ Δt θ : ℝ) :
    vonNeumannAmpMatrix h ρ M ϑ Δt θ =
      let lam := discreteLaplacianSymbol h θ
      let ωSq := (M / ρ) * lam
      let c := (ϑ / ρ) * lam
      Matrix.of ![![1 - ωSq * Δt ^ 2, Δt * (1 - c * Δt)], ![-ωSq * Δt, 1 - c * Δt]] := by rfl

private lemma quad_roots_unitDisk_of_jury {T D : ℝ} (hD1 : D ≤ 1) (hsum1 : -1 - D ≤ T)
    (hsum2 : T ≤ 1 + D) {z : ℂ} (hz : z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0) :
    ‖z‖ ≤ 1 := by
  by_cases hdisc' : 0 ≤ T ^ 2 - 4 * D
  · set s := Real.sqrt (T ^ 2 - 4 * D)
    have hs_sq : s ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc'
    set r1 : ℝ := (T + s) / 2
    set r2 : ℝ := (T - s) / 2
    have hfac : (z - (r1 : ℂ)) * (z - (r2 : ℂ)) = 0 := by
      have hid : (r1 : ℂ) + (r2 : ℂ) = (T : ℂ) := by
        have hid_r : r1 + r2 = T := by dsimp [r1, r2]; ring
        exact_mod_cast hid_r
      have hmul : (r1 : ℂ) * (r2 : ℂ) = (D : ℂ) := by
        have hmul_r : r1 * r2 = D := by dsimp [r1, r2]; nlinarith [hs_sq]
        exact_mod_cast hmul_r
      calc (z - (r1 : ℂ)) * (z - (r2 : ℂ))
          = z ^ 2 - ((r1 : ℂ) + (r2 : ℂ)) * z + (r1 : ℂ) * (r2 : ℂ) := by ring
        _ = z ^ 2 - (T : ℂ) * z + (D : ℂ) := by rw [hid, hmul]
        _ = 0 := hz
    have habs_T : |T| ≤ 1 + D := abs_le.mpr ⟨by linarith, hsum2⟩
    have h2T : 0 ≤ 2 - |T| := by linarith
    have hs_le : s ≤ 2 - |T| := by
      have hsq_le : T ^ 2 - 4 * D ≤ (2 - |T|) ^ 2 := by
        have : |T| ^ 2 = T ^ 2 := sq_abs T
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨h2T, hsq_le⟩
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have h_le_T : -|T| ≤ T ∧ T ≤ |T| := ⟨neg_abs_le T, le_abs_self T⟩
    rcases mul_eq_zero.mp hfac with hz1 | hz2
    · rw [sub_eq_zero.mp hz1, Complex.norm_real, Real.norm_eq_abs, abs_le]
      dsimp [r1]; constructor <;> linarith
    · rw [sub_eq_zero.mp hz2, Complex.norm_real, Real.norm_eq_abs, abs_le]
      dsimp [r2]; constructor <;> linarith
  · have hpos : 0 < 4 * D - T ^ 2 := by linarith
    set ω := Real.sqrt (4 * D - T ^ 2) / 2
    have hω_sq : ω ^ 2 = D - T ^ 2 / 4 := by
      dsimp [ω]; rw [div_pow, Real.sq_sqrt hpos.le]; ring
    let rPlus : ℂ := ⟨T / 2, ω⟩
    let rMinus : ℂ := ⟨T / 2, -ω⟩
    have hfac : (z - rPlus) * (z - rMinus) = 0 := by
      have hsum_c : rPlus + rMinus = (T : ℂ) := by
        apply Complex.ext <;> simp [rPlus, rMinus]
      have hmul_c : rPlus * rMinus = (D : ℂ) := by
        apply Complex.ext
        · simp [rPlus, rMinus]; nlinarith [hω_sq]
        · simp [rPlus, rMinus]; ring
      calc (z - rPlus) * (z - rMinus)
          = z ^ 2 - (rPlus + rMinus) * z + rPlus * rMinus := by ring
        _ = z ^ 2 - (T : ℂ) * z + (D : ℂ) := by rw [hsum_c, hmul_c]
        _ = 0 := hz
    have hD_nn : 0 ≤ D := by nlinarith [sq_nonneg T]
    rcases mul_eq_zero.mp hfac with hz1 | hz2
    · rw [sub_eq_zero.mp hz1]
      have hnsq : ‖rPlus‖ ^ 2 = D := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [rPlus]; nlinarith [hω_sq]
      nlinarith [norm_nonneg rPlus]
    · rw [sub_eq_zero.mp hz2]
      have hnsq : ‖rMinus‖ ^ 2 = D := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [rMinus]; nlinarith [hω_sq]
      nlinarith [norm_nonneg rMinus]

/-- Exact Von Neumann Fourier stability characterization of `criticalTimeStep`: for `0 < h, ρ, M`,
`0 ≤ ϑ`, and `0 ≤ Δt`, every complex eigenvalue root `z ∈ ℂ` of
`z^2 - tr(G(θ)) z + det(G(θ)) = 0` for `G(θ) = vonNeumannAmpMatrix h ρ M ϑ Δt θ` lies in the closed
unit disk `‖z‖ ≤ 1` across **all** Fourier angles `θ ∈ ℝ` if and only if
`Δt ≤ criticalTimeStep h ρ M ϑ`. -/
theorem vonNeumannAmpMatrix_spectral_stable_iff {h ρ M ϑ Δt : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ) (hM : 0 < M) (hϑ : 0 ≤ ϑ) (hΔt : 0 ≤ Δt) :
    (∀ θ : ℝ, ∀ z : ℂ,
      let G := vonNeumannAmpMatrix h ρ M ϑ Δt θ
      z ^ 2 - (G.trace : ℂ) * z + (G.det : ℂ) = 0 → ‖z‖ ≤ 1) ↔
      Δt ≤ criticalTimeStep h ρ M ϑ := by
  have htr_det : ∀ θ : ℝ,
      let lam := discreteLaplacianSymbol h θ
      let ωSq := (M / ρ) * lam
      let c := (ϑ / ρ) * lam
      (vonNeumannAmpMatrix h ρ M ϑ Δt θ).trace = 2 - c * Δt - ωSq * Δt ^ 2 ∧
        (vonNeumannAmpMatrix h ρ M ϑ Δt θ).det = 1 - c * Δt := by
    intro θ
    dsimp only
    rw [vonNeumannAmpMatrix_def]
    dsimp only
    refine ⟨?_, ?_⟩
    · simp [Matrix.trace, Fin.sum_univ_two]; ring
    · simp [Matrix.det_fin_two]; ring
  have hquad_crit : Δt ≤ criticalTimeStep h ρ M ϑ ↔
      (M / ρ) * (4 / h ^ 2) * Δt ^ 2 + 2 * (ϑ / ρ) * (4 / h ^ 2) * Δt ≤ 4 := by
    rw [criticalTimeStep_def]
    dsimp only
    set x := meshNondimViscosity ϑ h M ρ
    set cfl := h * Real.sqrt (ρ / M)
    have hcfl_pos : 0 < cfl := mul_pos hh (Real.sqrt_pos.mpr (div_pos hρ hM))
    have hcfl_sq : cfl ^ 2 = h ^ 2 * ρ / M := by
      dsimp [cfl]; rw [mul_pow, Real.sq_sqrt (div_nonneg hρ.le hM.le)]; ring
    have hx_cfl : x * cfl = ϑ / M := by
      dsimp [x, cfl]
      rw [meshNondimViscosity_def]
      have hdiv : Real.sqrt (ρ / M) / Real.sqrt (M * ρ) = 1 / M := by
        rw [Real.sqrt_div hρ.le, Real.sqrt_mul hM.le]
        have hsρ : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
        have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
        have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
        field_simp [hsρ, hsM]
        linarith
      calc ϑ / (h * Real.sqrt (M * ρ)) * (h * Real.sqrt (ρ / M))
          = ϑ * (Real.sqrt (ρ / M) / Real.sqrt (M * ρ)) * (h / h) := by ring
        _ = ϑ / M := by rw [hdiv, div_self hh.ne']; ring
    have hpoly_eq :
        (M / ρ) * (4 / h ^ 2) * Δt ^ 2 + 2 * (ϑ / ρ) * (4 / h ^ 2) * Δt ≤ 4 ↔
          (Δt + x * cfl) ^ 2 ≤ (x ^ 2 + 1) * cfl ^ 2 := by
      rw [hx_cfl]
      constructor <;> intro hineq
      · have h1 : Δt ^ 2 + 2 * (ϑ / M) * Δt - h ^ 2 * ρ / M ≤ 0 := by
          have hmul : (ρ * h ^ 2 / (4 * M)) *
              ((M / ρ) * (4 / h ^ 2) * Δt ^ 2 + 2 * (ϑ / ρ) * (4 / h ^ 2) * Δt - 4) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have hid : (ρ * h ^ 2 / (4 * M)) *
              ((M / ρ) * (4 / h ^ 2) * Δt ^ 2 + 2 * (ϑ / ρ) * (4 / h ^ 2) * Δt - 4) =
              Δt ^ 2 + 2 * (ϑ / M) * Δt - h ^ 2 * ρ / M := by
            field_simp [hh.ne', hρ.ne', hM.ne']
          linarith
        have h2 : (x ^ 2 + 1) * cfl ^ 2 = (ϑ / M) ^ 2 + h ^ 2 * ρ / M := by
          calc (x ^ 2 + 1) * cfl ^ 2 = (x * cfl) ^ 2 + cfl ^ 2 := by ring
            _ = (ϑ / M) ^ 2 + h ^ 2 * ρ / M := by rw [hx_cfl, hcfl_sq]
        rw [h2]; nlinarith
      · have h2 : (x ^ 2 + 1) * cfl ^ 2 = (ϑ / M) ^ 2 + h ^ 2 * ρ / M := by
          calc (x ^ 2 + 1) * cfl ^ 2 = (x * cfl) ^ 2 + cfl ^ 2 := by ring
            _ = (ϑ / M) ^ 2 + h ^ 2 * ρ / M := by rw [hx_cfl, hcfl_sq]
        rw [h2] at hineq
        have h1 : Δt ^ 2 + 2 * (ϑ / M) * Δt - h ^ 2 * ρ / M ≤ 0 := by nlinarith
        have hmul : (4 * M / (ρ * h ^ 2)) *
            (Δt ^ 2 + 2 * (ϑ / M) * Δt - h ^ 2 * ρ / M) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
        have hid : (4 * M / (ρ * h ^ 2)) *
            (Δt ^ 2 + 2 * (ϑ / M) * Δt - h ^ 2 * ρ / M) =
            (M / ρ) * (4 / h ^ 2) * Δt ^ 2 + 2 * (ϑ / ρ) * (4 / h ^ 2) * Δt - 4 := by
          field_simp [hh.ne', hρ.ne', hM.ne']
        linarith
    rw [hpoly_eq]
    have hx_nn : 0 ≤ x := by
      dsimp [x]; rw [meshNondimViscosity_def]; positivity
    have hrhs_eq : Real.sqrt ((x ^ 2 + 1) * cfl ^ 2) = cfl * Real.sqrt (x ^ 2 + 1) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hcfl_pos.le, mul_comm]
    constructor
    · intro hle
      have hsum_le : Δt + x * cfl ≤ cfl * Real.sqrt (x ^ 2 + 1) := by linarith
      have hsum_nn : 0 ≤ Δt + x * cfl := by positivity
      have hsq := pow_le_pow_left₀ hsum_nn hsum_le 2
      have hsq_rhs : (cfl * Real.sqrt (x ^ 2 + 1)) ^ 2 = (x ^ 2 + 1) * cfl ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
      linarith
    · intro hsq_le
      have hsum_nn : 0 ≤ Δt + x * cfl := by positivity
      have hle_sqrt : Δt + x * cfl ≤ Real.sqrt ((x ^ 2 + 1) * cfl ^ 2) := by
        rw [← Real.sqrt_sq hsum_nn]
        exact Real.sqrt_le_sqrt hsq_le
      rw [hrhs_eq] at hle_sqrt
      linarith
  constructor
  · intro hstab
    rw [hquad_crit]
    by_contra hgt
    push Not at hgt
    obtain ⟨htr_pi, hdet_pi⟩ := htr_det Real.pi
    have hlam_pi : discreteLaplacianSymbol h Real.pi = 4 / h ^ 2 := by
      rw [discreteLaplacianSymbol_def, Real.sin_pi_div_two, one_pow, mul_one]
    change (vonNeumannAmpMatrix h ρ M ϑ Δt Real.pi).trace = _ at htr_pi
    change (vonNeumannAmpMatrix h ρ M ϑ Δt Real.pi).det = _ at hdet_pi
    rw [hlam_pi] at htr_pi hdet_pi
    set T := (vonNeumannAmpMatrix h ρ M ϑ Δt Real.pi).trace
    set D := (vonNeumannAmpMatrix h ρ M ϑ Δt Real.pi).det
    have h1TD : 1 + T + D < 0 := by rw [htr_pi, hdet_pi]; linarith
    have hdisc_gt : (T + 2) ^ 2 < T ^ 2 - 4 * D := by nlinarith
    have hdisc_pos : 0 < T ^ 2 - 4 * D := lt_of_le_of_lt (sq_nonneg _) hdisc_gt
    have habs_lt : |T + 2| < Real.sqrt (T ^ 2 - 4 * D) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
    set rMinus := (T - Real.sqrt (T ^ 2 - 4 * D)) / 2
    have hr_lt : rMinus < -1 := by
      have := le_abs_self (T + 2)
      dsimp [rMinus]; linarith
    have hz_root : (rMinus : ℂ) ^ 2 - (T : ℂ) * (rMinus : ℂ) + (D : ℂ) = 0 := by
      have hr_root : rMinus ^ 2 - T * rMinus + D = 0 := by
        dsimp [rMinus]
        have hsq := Real.sq_sqrt hdisc_pos.le
        nlinarith
      exact_mod_cast hr_root
    have hnorm_le := hstab Real.pi (rMinus : ℂ) hz_root
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hnorm_le
    linarith
  · intro hle θ z _ hz
    have hnyq := hquad_crit.mp hle
    obtain ⟨htr, hdet⟩ := htr_det θ
    change (vonNeumannAmpMatrix h ρ M ϑ Δt θ).trace = _ at htr
    change (vonNeumannAmpMatrix h ρ M ϑ Δt θ).det = _ at hdet
    set lam := discreteLaplacianSymbol h θ
    have hlam_nn : 0 ≤ lam := by
      dsimp [lam]; rw [discreteLaplacianSymbol_def]; positivity
    have hlam_le : lam ≤ 4 / h ^ 2 := by
      dsimp [lam]; rw [discreteLaplacianSymbol_def]
      have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ 1 := by
        have := Real.sin_sq_le_one (θ / 2); linarith
      exact mul_le_of_le_one_right (by positivity) hsin_sq
    set ωSq := (M / ρ) * lam
    set c := (ϑ / ρ) * lam
    have hω_nn : 0 ≤ ωSq := mul_nonneg (div_nonneg hM.le hρ.le) hlam_nn
    have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg hϑ hρ.le) hlam_nn
    have hω_le : ωSq ≤ (M / ρ) * (4 / h ^ 2) :=
      mul_le_mul_of_nonneg_left hlam_le (div_nonneg hM.le hρ.le)
    have hc_le : c ≤ (ϑ / ρ) * (4 / h ^ 2) :=
      mul_le_mul_of_nonneg_left hlam_le (div_nonneg hϑ hρ.le)
    have hmode : ωSq * Δt ^ 2 + 2 * c * Δt ≤ 4 := by
      have h1 : ωSq * Δt ^ 2 ≤ (M / ρ) * (4 / h ^ 2) * Δt ^ 2 :=
        mul_le_mul_of_nonneg_right hω_le (sq_nonneg Δt)
      have h2 : 2 * c * Δt ≤ 2 * ((ϑ / ρ) * (4 / h ^ 2)) * Δt :=
        mul_le_mul_of_nonneg_right (by linarith) hΔt
      linarith
    have hcΔt_le2 : c * Δt ≤ 2 := by
      have : 0 ≤ ωSq * Δt ^ 2 := mul_nonneg hω_nn (sq_nonneg Δt)
      linarith
    set T := (vonNeumannAmpMatrix h ρ M ϑ Δt θ).trace
    set D := (vonNeumannAmpMatrix h ρ M ϑ Δt θ).det
    have hD1 : D ≤ 1 := by rw [hdet]; nlinarith [mul_nonneg hc_nn hΔt]
    have hsum1 : -1 - D ≤ T := by rw [htr, hdet]; linarith
    have hsum2 : T ≤ 1 + D := by rw [htr, hdet]; nlinarith [mul_nonneg hω_nn (sq_nonneg Δt)]
    exact quad_roots_unitDisk_of_jury hD1 hsum1 hsum2 hz

end Papers.arxiv_2604_21448
