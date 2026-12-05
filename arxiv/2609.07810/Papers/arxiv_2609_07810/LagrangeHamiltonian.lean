module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E Aydiner, "Equation of Motion for
   Thermodynamic Systems and Their Dynamical Equivalence with Mechanical and Electrical
   Systems", arXiv:2609.07810 (v1), https://arxiv.org/abs/2609.07810. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lagrangian and Hamiltonian Formulation of the Thermodynamic System

This module formalizes Section 3 of E Aydiner, *Equation of Motion for Thermodynamic Systems and
Their Dynamical Equivalence with Mechanical and Electrical Systems* (`arXiv:2609.07810v1`),
developing the conservative limit (`R = 0`), energy conservation, Lagrangian and Euler–Lagrange
formulation, canonical momentum and Hamiltonian via Legendre transformation, Hamilton's equations,
and the canonical correspondence among mechanical, electrical, and thermodynamic systems.

## Main declarations

- `nondissipativeThermoEoM`: nondissipative homogeneous thermodynamic equation of motion
  `M * φ'' + K * φ = 0` (`R = 0`).
- `kineticTerm`, `potentialTerm`, `conservativeEnergy`: kinetic-like energy `(1 / 2) * M * v ^ 2`,
  potential-like energy `(1 / 2) * K * q ^ 2`, and conserved total energy `E_th = T_th + V_th`.
- `hasDerivAt_conservativeEnergy`, `conservativeEnergy_eq_initial`: time derivative
  `φ'(t) * (M * φ''(t) + K * φ(t))` and conservation along global solutions on `ℝ`.
- `quadraticLagrangian`, `hasDerivAt_quadraticLagrangian_vel`,
  `hasDerivAt_quadraticLagrangian_coord`, `euler_lagrange_thermo_iff`: quadratic Lagrangian
  `L_th = T_th - V_th`, its partial derivatives, and equivalence of the Euler–Lagrange equation
  with `M * φ'' + K * φ = 0`.
- `canonicalMomentum`, `quadraticHamiltonian`, `legendre_transform_eq_quadraticHamiltonian`,
  `hamilton_equations_thermo_iff`: canonical momentum `p_φ = M * φ'`, Legendre-transformed
  Hamiltonian `H_th = p_φ ^ 2 / (2 * M) + (1 / 2) * K * φ ^ 2`, and equivalence of Hamilton's
  equations with the Euler–Lagrange dynamics.
- `mechCanonicalParams`, `elecCanonicalParams`, `thermoCanonicalParams`,
  `three_systems_canonical_correspondence`: parameter specializations and unified correspondence
  across mechanical `(m, k)`, electrical `(L, C)` with restoring coefficient `1 / C`, and
  thermodynamic `(M, K)` systems.

## Source correspondence

All references are to `ata.tex` (`arXiv:2609.07810v1`,
Section , lines 1225–1550):

- Nondissipative limit `R = 0` and homogeneous equation of motion
  `\ref{eq:ther_motion_homogeneous}`:
  `nondissipativeThermoEoM`, `dissipative_eq_nondissipative_of_zero_resistance`.
- Energy conservation `\ref{eq:ther_energy_conservation}`–`\ref{eq:ther_total_energy}`:
  `kineticTerm`, `potentialTerm`, `conservativeEnergy`, `hasDerivAt_conservativeEnergy`,
  `hasDerivAt_conservativeEnergy_eq_zero`, `conservativeEnergy_eq_initial`.
- Thermodynamic Lagrangian and Euler–Lagrange equation
  `\ref{eq:ther_lagrangian}`–`\ref{eq:ther_euler_lagrange}`:
  `quadraticLagrangian`, `hasDerivAt_quadraticLagrangian_vel`,
  `hasDerivAt_quadraticLagrangian_coord`, `thermoEulerLagrangeResidual`,
  `hasDerivAt_momentum_along_traj`, `euler_lagrange_thermo_iff`.
- Canonical momentum and Hamiltonian `\ref{eq:ther_canonical_momentum}`–`\ref{eq:ther_hamiltonian}`:
  `canonicalMomentum`, `quadraticHamiltonian`, `legendre_transform_eq_quadraticHamiltonian`,
  `quadraticHamiltonian_comp_momentum`, `hasDerivAt_quadraticHamiltonian_momentum`,
  `hasDerivAt_quadraticHamiltonian_coord`, `hamilton_equations_thermo_iff`.
- Energy and canonical correspondence tables
  `\ref{tab:energy_correspondence}` and `\ref{tab:canonical-correspondence}`:
  `dissipativePower`, `externalPowerInput`, `canonicalPair`, `mechCanonicalParams`,
  `elecCanonicalParams`, `thermoCanonicalParams`, `mech_lagrangian_eq`, `elec_lagrangian_eq`,
  `thermo_lagrangian_eq`, `elec_hamiltonian_eq`, `thermo_hamiltonian_eq`,
  `three_systems_canonical_correspondence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07810

/-! ### Nondissipative Limit and Energy Conservation -/

/-- The nondissipative (`R = 0`) homogeneous second-order equation of motion `M * φ'' + K * φ = 0`
for an effective inertial coefficient `M`, restoring coefficient `K`, generalized coordinate `φ`,
and generalized acceleration `φ''`. -/
def nondissipativeThermoEoM (M K φ φ'' : ℝ) : Prop :=
  M * φ'' + K * φ = 0

theorem nondissipativeThermoEoM_def (M K φ φ'' : ℝ) :
    nondissipativeThermoEoM M K φ φ'' ↔ M * φ'' + K * φ = 0 :=
  Iff.rfl

@[simp, grind =]
theorem nondissipativeThermoEoM_iff (M K φ φ'' : ℝ) :
    nondissipativeThermoEoM M K φ φ'' ↔ M * φ'' + K * φ = 0 :=
  Iff.rfl

/-- Setting the dissipative resistance coefficient `R` to zero reduces the homogeneous damped
equation `M * φ'' + R * φ' + K * φ = 0` to `nondissipativeThermoEoM M K φ φ''`. -/
theorem dissipative_eq_nondissipative_of_zero_resistance {M R K φ φ' φ'' : ℝ} (hR : R = 0) :
    M * φ'' + R * φ' + K * φ = 0 ↔ nondissipativeThermoEoM M K φ φ'' := by
  simp [nondissipativeThermoEoM, hR]

/-- Kinetic-like energy contribution `(1 / 2) * M * v ^ 2` associated with inertial coefficient `M`
and generalized velocity `v`. -/
noncomputable def kineticTerm (M v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * M * v ^ 2

theorem kineticTerm_def (M v : ℝ) :
    kineticTerm M v = (1 / 2 : ℝ) * M * v ^ 2 :=
  rfl

@[simp, grind =]
theorem kineticTerm_apply (M v : ℝ) :
    kineticTerm M v = (1 / 2 : ℝ) * M * v ^ 2 :=
  rfl

/-- Potential-like energy contribution `(1 / 2) * K * q ^ 2` associated with restoring coefficient
`K` and generalized coordinate `q`. -/
noncomputable def potentialTerm (K q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * K * q ^ 2

theorem potentialTerm_def (K q : ℝ) :
    potentialTerm K q = (1 / 2 : ℝ) * K * q ^ 2 :=
  rfl

@[simp, grind =]
theorem potentialTerm_apply (K q : ℝ) :
    potentialTerm K q = (1 / 2 : ℝ) * K * q ^ 2 :=
  rfl

/-- Conserved total effective energy `E = T + V = (1 / 2) * M * v ^ 2 + (1 / 2) * K * q ^ 2` in
the nondissipative limit. -/
noncomputable def conservativeEnergy (M K q v : ℝ) : ℝ :=
  kineticTerm M v + potentialTerm K q

theorem conservativeEnergy_def (M K q v : ℝ) :
    conservativeEnergy M K q v = kineticTerm M v + potentialTerm K q :=
  rfl

@[simp, grind =]
theorem conservativeEnergy_apply (M K q v : ℝ) :
    conservativeEnergy M K q v = (1 / 2 : ℝ) * M * v ^ 2 + (1 / 2 : ℝ) * K * q ^ 2 :=
  rfl

/-- When both the inertial coefficient `M` and restoring coefficient `K` are nonnegative, the
total conservative energy `conservativeEnergy M K q v` is nonnegative. -/
theorem conservativeEnergy_nonneg {M K q v : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 ≤ conservativeEnergy M K q v := by
  simp only [conservativeEnergy_apply]
  positivity

/-- Along a differentiable velocity trajectory `φ'`, the time derivative of the kinetic-like term
`(1 / 2) * M * (φ' t) ^ 2` equals `M * φ'' t * φ' t`. -/
theorem hasDerivAt_kineticTerm_along_traj (M : ℝ) {φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hφ' : HasDerivAt φ' (φ'' t) t) :
    HasDerivAt (fun τ ↦ kineticTerm M (φ' τ)) (M * φ'' t * φ' t) t := by
  have hsq : HasDerivAt (fun τ ↦ φ' τ ^ 2) ((2 : ℕ) * φ' t ^ (2 - 1) * φ'' t) t :=
    hφ'.pow 2
  have hmul := hsq.const_mul ((1 / 2 : ℝ) * M)
  refine hmul.congr_deriv ?_
  norm_num
  ring

/-- Along a differentiable coordinate trajectory `φ`, the time derivative of the potential-like
term `(1 / 2) * K * (φ t) ^ 2` equals `K * φ t * φ' t`. -/
theorem hasDerivAt_potentialTerm_along_traj (K : ℝ) {φ φ' : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun τ ↦ potentialTerm K (φ τ)) (K * φ t * φ' t) t := by
  have hsq : HasDerivAt (fun τ ↦ φ τ ^ 2) ((2 : ℕ) * φ t ^ (2 - 1) * φ' t) t :=
    hφ.pow 2
  have hmul := hsq.const_mul ((1 / 2 : ℝ) * K)
  refine hmul.congr_deriv ?_
  norm_num
  ring

/-- Along a twice-differentiable trajectory `φ`, the time derivative of the effective energy
`conservativeEnergy M K (φ t) (φ' t)` equals `φ' t * (M * φ'' t + K * φ t)`. -/
theorem hasDerivAt_conservativeEnergy (M K : ℝ) {φ φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t) :
    HasDerivAt (fun τ ↦ conservativeEnergy M K (φ τ) (φ' τ))
      (φ' t * (M * φ'' t + K * φ t)) t := by
  have hsum := (hasDerivAt_kineticTerm_along_traj M hφ').add
    (hasDerivAt_potentialTerm_along_traj K hφ)
  refine hsum.congr_deriv ?_
  ring

/-- At any instant `t` where `M * φ'' t + K * φ t = 0`, the time derivative of
`conservativeEnergy M K (φ t) (φ' t)` vanishes. -/
theorem hasDerivAt_conservativeEnergy_eq_zero {M K : ℝ} {φ φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t)
    (heom : M * φ'' t + K * φ t = 0) :
    HasDerivAt (fun τ ↦ conservativeEnergy M K (φ τ) (φ' τ)) 0 t := by
  have h := hasDerivAt_conservativeEnergy M K hφ hφ'
  rwa [heom, mul_zero] at h

/-- Energy conservation in the nondissipative limit: along any global solution `φ` on `ℝ` of
`M * φ'' t + K * φ t = 0`, the total energy `conservativeEnergy M K (φ t) (φ' t)` equals its
initial value `conservativeEnergy M K (φ 0) (φ' 0)` for all `t : ℝ`. -/
theorem conservativeEnergy_eq_initial {M K : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (heom : ∀ t, M * φ'' t + K * φ t = 0) (t : ℝ) :
    conservativeEnergy M K (φ t) (φ' t) = conservativeEnergy M K (φ 0) (φ' 0) := by
  have h0 : ∀ τ, HasDerivAt (fun s ↦ conservativeEnergy M K (φ s) (φ' s)) 0 τ :=
    fun τ ↦ hasDerivAt_conservativeEnergy_eq_zero (hφ τ) (hφ' τ) (heom τ)
  exact is_const_of_deriv_eq_zero (fun τ ↦ (h0 τ).differentiableAt)
    (fun τ ↦ (h0 τ).deriv) t 0

/-! ### Thermodynamic Lagrangian and Euler–Lagrange Equation -/

/-- Standard quadratic Lagrangian `L = T - V = (1 / 2) * M * v ^ 2 - (1 / 2) * K * q ^ 2`
governing the nondissipative second-order system. -/
noncomputable def quadraticLagrangian (M K q v : ℝ) : ℝ :=
  kineticTerm M v - potentialTerm K q

theorem quadraticLagrangian_def (M K q v : ℝ) :
    quadraticLagrangian M K q v = kineticTerm M v - potentialTerm K q :=
  rfl

@[simp, grind =]
theorem quadraticLagrangian_apply (M K q v : ℝ) :
    quadraticLagrangian M K q v = (1 / 2 : ℝ) * M * v ^ 2 - (1 / 2 : ℝ) * K * q ^ 2 :=
  rfl

/-- Partial derivative of `quadraticLagrangian M K q v` with respect to generalized velocity `v`
equals `M * v`. -/
theorem hasDerivAt_quadraticLagrangian_vel (M K q v : ℝ) :
    HasDerivAt (fun w ↦ quadraticLagrangian M K q w) (M * v) v := by
  have hv : HasDerivAt (fun w : ℝ ↦ w) 1 v := hasDerivAt_id v
  have hkin := @hasDerivAt_kineticTerm_along_traj M (fun w ↦ w) (fun _ ↦ 1) v hv
  have hsub := hkin.sub_const (potentialTerm K q)
  refine hsub.congr_deriv ?_
  ring

/-- Partial derivative of `quadraticLagrangian M K q v` with respect to generalized coordinate `q`
equals `-K * q`. -/
theorem hasDerivAt_quadraticLagrangian_coord (M K q v : ℝ) :
    HasDerivAt (fun x ↦ quadraticLagrangian M K x v) (-K * q) q := by
  have hq : HasDerivAt (fun x : ℝ ↦ x) 1 q := hasDerivAt_id q
  have hpot := @hasDerivAt_potentialTerm_along_traj K (fun x ↦ x) (fun _ ↦ 1) q hq
  have hsub := hpot.const_sub (kineticTerm M v)
  refine hsub.congr_deriv ?_
  ring

/-- Euler–Lagrange residual `(d / dt) (∂L / ∂v) - (∂L / ∂q) = M * φ'' - (-K * φ)` for the
quadratic Lagrangian `quadraticLagrangian M K`. -/
noncomputable def thermoEulerLagrangeResidual (M K φ φ'' : ℝ) : ℝ :=
  M * φ'' - (-K * φ)

theorem thermoEulerLagrangeResidual_def (M K φ φ'' : ℝ) :
    thermoEulerLagrangeResidual M K φ φ'' = M * φ'' - (-K * φ) :=
  rfl

@[simp, grind =]
theorem thermoEulerLagrangeResidual_apply (M K φ φ'' : ℝ) :
    thermoEulerLagrangeResidual M K φ φ'' = M * φ'' + K * φ := by
  simp [thermoEulerLagrangeResidual]

/-- Along a differentiable velocity trajectory `φ'`, the time derivative of the velocity partial
derivative `∂L / ∂v = M * φ' t` equals `M * φ'' t`. -/
theorem hasDerivAt_momentum_along_traj (M : ℝ) {φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hφ' : HasDerivAt φ' (φ'' t) t) :
    HasDerivAt (fun τ ↦ M * φ' τ) (M * φ'' t) t :=
  hφ'.const_mul M

/-- The Euler–Lagrange equation `(d / dt) (∂L / ∂φ') - (∂L / ∂φ) = 0` for `quadraticLagrangian`
is equivalent to the homogeneous equation of motion `M * φ'' t + K * φ t = 0`. -/
theorem euler_lagrange_thermo_iff (M K : ℝ) (φ φ'' : ℝ → ℝ) (t : ℝ) :
    thermoEulerLagrangeResidual M K (φ t) (φ'' t) = 0 ↔ M * φ'' t + K * φ t = 0 := by
  simp [thermoEulerLagrangeResidual]

/-! ### Canonical Momentum and Hamiltonian via Legendre Transformation -/

/-- Canonical momentum `p = ∂L / ∂v = M * v` conjugate to the generalized coordinate. -/
noncomputable def canonicalMomentum (M v : ℝ) : ℝ :=
  M * v

theorem canonicalMomentum_def (M v : ℝ) :
    canonicalMomentum M v = M * v :=
  rfl

@[simp, grind =]
theorem canonicalMomentum_apply (M v : ℝ) :
    canonicalMomentum M v = M * v :=
  rfl

/-- Inverting the canonical momentum relation `p = M * v` when `M ≠ 0` recovers `v = p / M`. -/
theorem velocity_of_canonicalMomentum {M v : ℝ} (hM : M ≠ 0) :
    canonicalMomentum M v / M = v := by
  simp [canonicalMomentum, mul_div_cancel_left₀ v hM]

/-- Evaluating the canonical momentum at velocity `p / M` when `M ≠ 0` recovers `p`. -/
theorem canonicalMomentum_of_velocity {M p : ℝ} (hM : M ≠ 0) :
    canonicalMomentum M (p / M) = p := by
  simp [canonicalMomentum, mul_div_cancel₀ p hM]

/-- Quadratic Hamiltonian `H(q, p) = p ^ 2 / (2 * M) + (1 / 2) * K * q ^ 2` obtained from
`quadraticLagrangian` via the Legendre transformation. -/
noncomputable def quadraticHamiltonian (M K q p : ℝ) : ℝ :=
  p ^ 2 / (2 * M) + (1 / 2 : ℝ) * K * q ^ 2

theorem quadraticHamiltonian_def (M K q p : ℝ) :
    quadraticHamiltonian M K q p = p ^ 2 / (2 * M) + (1 / 2 : ℝ) * K * q ^ 2 :=
  rfl

@[simp, grind =]
theorem quadraticHamiltonian_apply (M K q p : ℝ) :
    quadraticHamiltonian M K q p = p ^ 2 / (2 * M) + (1 / 2 : ℝ) * K * q ^ 2 :=
  rfl

/-- For `M ≠ 0`, the Legendre transformation `p * (p / M) - L(q, p / M)` of
`quadraticLagrangian` equals `quadraticHamiltonian M K q p`. -/
theorem legendre_transform_eq_quadraticHamiltonian {M : ℝ} (hM : M ≠ 0) (K q p : ℝ) :
    p * (p / M) - quadraticLagrangian M K q (p / M) = quadraticHamiltonian M K q p := by
  simp only [quadraticLagrangian_apply, quadraticHamiltonian_apply]
  field_simp [hM]
  ring

/-- Along the velocity-momentum relation `p = M * v`, the Legendre transform
`p * v - L(q, v)` equals the total energy `conservativeEnergy M K q v`. -/
theorem legendre_transform_along_velocity (M K q v : ℝ) :
    canonicalMomentum M v * v - quadraticLagrangian M K q v = conservativeEnergy M K q v := by
  simp only [canonicalMomentum_apply, quadraticLagrangian_apply, conservativeEnergy_apply]
  ring

/-- For `M ≠ 0`, substituting `p = canonicalMomentum M v` into `quadraticHamiltonian M K q p`
recovers `conservativeEnergy M K q v`. -/
theorem quadraticHamiltonian_comp_momentum {M : ℝ} (hM : M ≠ 0) (K q v : ℝ) :
    quadraticHamiltonian M K q (canonicalMomentum M v) = conservativeEnergy M K q v := by
  simp only [quadraticHamiltonian_apply, canonicalMomentum_apply, conservativeEnergy_apply]
  have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM
  rw [div_add' _ _ _ h2M, div_eq_iff h2M]
  ring

/-- For `M ≠ 0`, the partial derivative of `quadraticHamiltonian M K q p` with respect to
canonical momentum `p` equals `p / M`. -/
theorem hasDerivAt_quadraticHamiltonian_momentum {M : ℝ} (hM : M ≠ 0) (K q p : ℝ) :
    HasDerivAt (fun r ↦ quadraticHamiltonian M K q r) (p / M) p := by
  have hp : HasDerivAt (fun r : ℝ ↦ r) 1 p := hasDerivAt_id p
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) ((2 : ℕ) * p ^ (2 - 1) * 1) p := hp.pow 2
  have hdiv := hsq.div_const (2 * M)
  have hadd := hdiv.add_const ((1 / 2 : ℝ) * K * q ^ 2)
  refine hadd.congr_deriv ?_
  norm_num
  field_simp [hM]

/-- The partial derivative of `quadraticHamiltonian M K q p` with respect to generalized
coordinate `q` equals `K * q`. -/
theorem hasDerivAt_quadraticHamiltonian_coord (M K q p : ℝ) :
    HasDerivAt (fun x ↦ quadraticHamiltonian M K x p) (K * q) q := by
  have hq : HasDerivAt (fun x : ℝ ↦ x) 1 q := hasDerivAt_id q
  have hpot := @hasDerivAt_potentialTerm_along_traj K (fun x ↦ x) (fun _ ↦ 1) q hq
  have hadd := hpot.const_add (p ^ 2 / (2 * M))
  refine hadd.congr_deriv ?_
  ring

/-- Equivalence between Hamilton's canonical equations (`φ' t = p t / M` and `p' t = -K * φ t`,
i.e., `HasDerivAt φ (∂H/∂p) t` and `HasDerivAt p (-∂H/∂φ) t`) and the second-order Euler–Lagrange
dynamics (`p t = canonicalMomentum M (φ' t)`, `p' t = M * φ'' t`, and `M * φ'' t + K * φ t = 0`)
along global trajectories on `ℝ` when `M ≠ 0`. -/
theorem hamilton_equations_thermo_iff {M K : ℝ} (hM : M ≠ 0)
    {φ φ' φ'' p p' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hp : ∀ t, HasDerivAt p (p' t) t) :
    (∀ t, HasDerivAt φ (p t / M) t ∧ HasDerivAt p (-K * φ t) t) ↔
      (∀ t, p t = canonicalMomentum M (φ' t) ∧ p' t = M * φ'' t ∧
        nondissipativeThermoEoM M K (φ t) (φ'' t)) := by
  constructor
  · intro hHam t
    have hp_eq : ∀ τ, p τ = M * φ' τ := by
      intro τ
      have hτ : φ' τ = p τ / M := (hφ τ).unique (hHam τ).1
      rw [hτ, mul_div_cancel₀ (p τ) hM]
    have hpeq : p = fun τ ↦ M * φ' τ := funext hp_eq
    have hp_deriv : HasDerivAt p (M * φ'' t) t := by
      rw [hpeq]
      exact (hφ' t).const_mul M
    have hp'_eq : p' t = M * φ'' t := (hp t).unique hp_deriv
    have hp'_neg : p' t = -K * φ t := (hp t).unique (hHam t).2
    refine ⟨?_, hp'_eq, ?_⟩
    · simp only [canonicalMomentum_apply]
      exact hp_eq t
    · simp only [nondissipativeThermoEoM_iff]
      linarith
  · intro hEL t
    obtain ⟨hp_eq, hp'_eq, heom⟩ := hEL t
    simp only [canonicalMomentum_apply] at hp_eq
    simp only [nondissipativeThermoEoM_iff] at heom
    refine ⟨?_, ?_⟩
    · refine (hφ t).congr_deriv ?_
      rw [hp_eq, mul_div_cancel_left₀ (φ' t) hM]
    · refine (hp t).congr_deriv ?_
      linarith

/-- Conservation of the Hamiltonian along any global solution of Hamilton's equations on `ℝ`. -/
theorem quadraticHamiltonian_eq_initial {M K : ℝ} (hM : M ≠ 0)
    {φ φ' φ'' p p' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (hHam : ∀ t, HasDerivAt φ (p t / M) t ∧ HasDerivAt p (-K * φ t) t) (t : ℝ) :
    quadraticHamiltonian M K (φ t) (p t) = quadraticHamiltonian M K (φ 0) (p 0) := by
  have hEL := (hamilton_equations_thermo_iff hM hφ hφ' hp).mp hHam
  rw [(hEL t).1, (hEL 0).1, quadraticHamiltonian_comp_momentum hM,
    quadraticHamiltonian_comp_momentum hM]
  exact conservativeEnergy_eq_initial hφ hφ' (fun τ ↦ (hEL τ).2.2) t

/-! ### Mechanical, Electrical, and Thermodynamic Canonical Correspondence -/

/-- Dissipative power `R * v ^ 2` for effective resistance/damping `R` and generalized
velocity `v`. -/
noncomputable def dissipativePower (R v : ℝ) : ℝ :=
  R * v ^ 2

@[simp, grind =]
theorem dissipativePower_apply (R v : ℝ) :
    dissipativePower R v = R * v ^ 2 :=
  rfl

/-- Generalized external power input `F * v` for generalized driving force `F` and generalized
velocity `v`. -/
noncomputable def externalPowerInput (F v : ℝ) : ℝ :=
  F * v

@[simp, grind =]
theorem externalPowerInput_apply (F v : ℝ) :
    externalPowerInput F v = F * v :=
  rfl

/-- Canonical phase-space pair `(q, p)` with `p = canonicalMomentum M v = M * v`. -/
noncomputable def canonicalPair (M q v : ℝ) : ℝ × ℝ :=
  (q, canonicalMomentum M v)

@[simp, grind =]
theorem canonicalPair_apply (M q v : ℝ) :
    canonicalPair M q v = (q, M * v) :=
  rfl

/-- Inertial and restoring parameters `(m, k)` of a mechanical harmonic oscillator. -/
def mechCanonicalParams (m k : ℝ) : ℝ × ℝ :=
  (m, k)

@[simp, grind =]
theorem mechCanonicalParams_apply (m k : ℝ) :
    mechCanonicalParams m k = (m, k) :=
  rfl

/-- Inertial and restoring parameters `(L, 1 / C)` of an electrical LC circuit with inductance
`L` and capacitance `C`. -/
noncomputable def elecCanonicalParams (L C : ℝ) : ℝ × ℝ :=
  (L, 1 / C)

@[simp, grind =]
theorem elecCanonicalParams_apply (L C : ℝ) :
    elecCanonicalParams L C = (L, 1 / C) :=
  rfl

/-- Inertial and restoring parameters `(M, K)` of an effective thermodynamic oscillator. -/
def thermoCanonicalParams (M K : ℝ) : ℝ × ℝ :=
  (M, K)

@[simp, grind =]
theorem thermoCanonicalParams_apply (M K : ℝ) :
    thermoCanonicalParams M K = (M, K) :=
  rfl

/-- Mechanical specialization of `quadraticLagrangian`:
`(1 / 2) * m * x' ^ 2 - (1 / 2) * k * x ^ 2`. -/
theorem mech_lagrangian_eq (m k x x' : ℝ) :
    quadraticLagrangian (mechCanonicalParams m k).1 (mechCanonicalParams m k).2 x x' =
      (1 / 2 : ℝ) * m * x' ^ 2 - (1 / 2 : ℝ) * k * x ^ 2 := by
  simp

/-- Electrical specialization of `potentialTerm`: `q ^ 2 / (2 * C)`. -/
theorem elec_potentialTerm_eq (L C q : ℝ) :
    potentialTerm (elecCanonicalParams L C).2 q = q ^ 2 / (2 * C) := by
  simp only [elecCanonicalParams_apply, potentialTerm_apply]
  ring

/-- Electrical specialization of `quadraticLagrangian`: `(1 / 2) * L * q' ^ 2 - q ^ 2 / (2 * C)`. -/
theorem elec_lagrangian_eq (L C q q' : ℝ) :
    quadraticLagrangian (elecCanonicalParams L C).1 (elecCanonicalParams L C).2 q q' =
      (1 / 2 : ℝ) * L * q' ^ 2 - q ^ 2 / (2 * C) := by
  simp only [elecCanonicalParams_apply, quadraticLagrangian_apply]
  ring

/-- Thermodynamic specialization of `quadraticLagrangian`:
`(1 / 2) * M * φ' ^ 2 - (1 / 2) * K * φ ^ 2`. -/
theorem thermo_lagrangian_eq (M K φ φ' : ℝ) :
    quadraticLagrangian (thermoCanonicalParams M K).1 (thermoCanonicalParams M K).2 φ φ' =
      (1 / 2 : ℝ) * M * φ' ^ 2 - (1 / 2 : ℝ) * K * φ ^ 2 := by
  simp

/-- Mechanical specialization of `quadraticHamiltonian`:
`px ^ 2 / (2 * m) + (1 / 2) * k * x ^ 2`. -/
theorem mech_hamiltonian_eq (m k x px : ℝ) :
    quadraticHamiltonian (mechCanonicalParams m k).1 (mechCanonicalParams m k).2 x px =
      px ^ 2 / (2 * m) + (1 / 2 : ℝ) * k * x ^ 2 := by
  simp

/-- Electrical specialization of `quadraticHamiltonian`:
`pq ^ 2 / (2 * L) + q ^ 2 / (2 * C)`. -/
theorem elec_hamiltonian_eq (L C q pq : ℝ) :
    quadraticHamiltonian (elecCanonicalParams L C).1 (elecCanonicalParams L C).2 q pq =
      pq ^ 2 / (2 * L) + q ^ 2 / (2 * C) := by
  simp only [elecCanonicalParams_apply, quadraticHamiltonian_apply]
  ring

/-- Thermodynamic specialization of `quadraticHamiltonian`:
`pφ ^ 2 / (2 * M) + (1 / 2) * K * φ ^ 2`. -/
theorem thermo_hamiltonian_eq (M K φ pφ : ℝ) :
    quadraticHamiltonian (thermoCanonicalParams M K).1 (thermoCanonicalParams M K).2 φ pφ =
      pφ ^ 2 / (2 * M) + (1 / 2 : ℝ) * K * φ ^ 2 := by
  simp

/-- Unified canonical correspondence across mechanical `(m, k)`, electrical `(L, C)`, and
thermodynamic `(M, K)` systems in the nondissipative limit: all three systems realize the same
quadratic Lagrangian, canonical momentum, canonical phase-space pair, and Legendre-transformed
Hamiltonian. -/
theorem three_systems_canonical_correspondence
    (m k x x' px L C q q' pq M K φ φ' pφ : ℝ) :
    let pm := mechCanonicalParams m k
    let pe := elecCanonicalParams L C
    let pt := thermoCanonicalParams M K
    (quadraticLagrangian pm.1 pm.2 x x' = (1 / 2 : ℝ) * m * x' ^ 2 - (1 / 2 : ℝ) * k * x ^ 2 ∧
      canonicalMomentum pm.1 x' = m * x' ∧
      canonicalPair pm.1 x x' = (x, m * x') ∧
      quadraticHamiltonian pm.1 pm.2 x px = px ^ 2 / (2 * m) + (1 / 2 : ℝ) * k * x ^ 2) ∧
    (quadraticLagrangian pe.1 pe.2 q q' = (1 / 2 : ℝ) * L * q' ^ 2 - q ^ 2 / (2 * C) ∧
      canonicalMomentum pe.1 q' = L * q' ∧
      canonicalPair pe.1 q q' = (q, L * q') ∧
      quadraticHamiltonian pe.1 pe.2 q pq = pq ^ 2 / (2 * L) + q ^ 2 / (2 * C)) ∧
    (quadraticLagrangian pt.1 pt.2 φ φ' = (1 / 2 : ℝ) * M * φ' ^ 2 - (1 / 2 : ℝ) * K * φ ^ 2 ∧
      canonicalMomentum pt.1 φ' = M * φ' ∧
      canonicalPair pt.1 φ φ' = (φ, M * φ') ∧
      quadraticHamiltonian pt.1 pt.2 φ pφ = pφ ^ 2 / (2 * M) + (1 / 2 : ℝ) * K * φ ^ 2) := by
  dsimp only
  refine ⟨⟨mech_lagrangian_eq m k x x', rfl, rfl, mech_hamiltonian_eq m k x px⟩,
    ⟨elec_lagrangian_eq L C q q', rfl, rfl, elec_hamiltonian_eq L C q pq⟩,
    ⟨thermo_lagrangian_eq M K φ φ', rfl, rfl, thermo_hamiltonian_eq M K φ pφ⟩⟩

end Papers.arxiv_2609_07810
