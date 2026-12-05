module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier A. Almonacid, Nilima Nigam, James M.
   Wakeling, "On the dynamical stability of skeletal muscle", arXiv:2601.05275 (v1),
   https://arxiv.org/abs/2601.05275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05275.MultiBodyModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Limit, Method of Lines Discretization, and Musculoskeletal Reynolds Number

Formalizes Section 2.2 of Almonacid, Nigam, and Wakeling (`arXiv:2601.05275v1`):

- **Free-right-end `N`-mass system (`freeEndStretch`, `freeEndStrainRate`, `freeEndMassAcc`,
  `hasDerivAt_freeEndStretch`)**: discrete stretches `(2.10)`, strain rates `(2.11)`,
  time-derivative consistency `ε̇ᵢ = (1 / ε̇₀) dλᵢ/dt`, and mass-normalized accelerations `(2.9)`
  with fixed left end `u₀ = 0` and external boundary load `F_{ext}` on the `N`-th mass.
- **Continuum limits and Method-of-Lines (MOL) spatial discretization
  (`tendsto_backwardDiff_stretch`, `tendsto_backwardDiff_strainRate`,
  `claim1_mol_discretization_eq_ode`, `claim1_mol_discretization_time_dependent`,
  `mol_backward_diff_first_order_error`, `mol_forward_diff_first_order_error`)**: proves genuine
  `Δx → 0` continuum limits for stretch and strain rate, Claim 1 for both
  spatial snapshots and time-dependent differentiable fields, and `O(Δx)` spatial consistency
  bounds for `C^{1,1}` fields.
- **Nondimensionalization and musculoskeletal Reynolds number (`musculoskeletalReynolds`,
  `nondimInertialCoeff_eq_musculoskeletalReynolds`, `nondimDisp`, `nondimForce`,
  `hasDerivAt_nondimDisp_space`, `hasDerivAt_nondimDisp_time_second`,
  `hasDerivAt_nondimForce_space`, `nondim_pde_balance_iff`, `nondim_pde_iff`,
  `nondim_static_equilibrium_iff`, `witness_claim1_and_nondim_pde`)**: equations `(2.17)`–`(2.22)`,
  proving function-level equivalence between the dimensional PDE `(2.14)` and the nondimensional
  PDE `(2.22)`, invariance of static equilibria under density/length/strain-rate scaling, and an
  unconditional non-degenerate witness on physiological parameters.

## Main declarations

- `Papers.arxiv_2601_05275.freeEndGridSpacing`, `Papers.arxiv_2601_05275.linearMassDensity`,
  `Papers.arxiv_2601_05275.freeEndStretch`, `Papers.arxiv_2601_05275.freeEndStrainRate`,
  `Papers.arxiv_2601_05275.hasDerivAt_freeEndStretch`,
  `Papers.arxiv_2601_05275.freeEndMassAcc`: free-right-end discrete kinematics and ODEs
  `(2.9)`–`(2.11)`.
- `Papers.arxiv_2601_05275.tendsto_backwardDiff_stretch`,
  `Papers.arxiv_2601_05275.tendsto_backwardDiff_strainRate`: continuum limits as `Δx → 0`.
- `Papers.arxiv_2601_05275.molGridNode`, `Papers.arxiv_2601_05275.backwardDiff`,
  `Papers.arxiv_2601_05275.forwardDiff`, `Papers.arxiv_2601_05275.molFluxVector`,
  `Papers.arxiv_2601_05275.claim1_mol_discretization_eq_ode`,
  `Papers.arxiv_2601_05275.claim1_mol_discretization_time_dependent`: exact Method-of-Lines
  discretization equivalence (Claim 1).
- `Papers.arxiv_2601_05275.mol_backward_diff_first_order_error`,
  `Papers.arxiv_2601_05275.mol_forward_diff_first_order_error`: first-order `O(Δx)` consistency
  of backward and forward spatial differences.
- `Papers.arxiv_2601_05275.musculoskeletalReynolds`,
  `Papers.arxiv_2601_05275.musculoskeletalReynolds_eq_inertial_over_viscous`,
  `Papers.arxiv_2601_05275.nondimInertialCoeff_eq_musculoskeletalReynolds`,
  `Papers.arxiv_2601_05275.nondimDisp`, `Papers.arxiv_2601_05275.nondimForce`,
  `Papers.arxiv_2601_05275.hasDerivAt_nondimForce_space`,
  `Papers.arxiv_2601_05275.nondim_pde_balance_iff`, `Papers.arxiv_2601_05275.nondim_pde_iff`,
  `Papers.arxiv_2601_05275.nondim_static_equilibrium_iff`,
  `Papers.arxiv_2601_05275.witness_claim1_and_nondim_pde`: nondimensionalization, musculoskeletal
  Reynolds number `Re_{MSK}`, static equilibrium invariance, and physiological witness.

## Source correspondence

Corresponds to `stability-paper.tex`, Section 2.2
(`The continuum limit`), equations `(2.9)`–`(2.22)`, and Claim 1.

## Formalization notes

Equation `(2.21)` (`stability-paper.tex:328`) prints `F₀` in place of `σ₀` in the denominator of
the left-hand side (`ρ₀ (L_M^{opt})² ε̇₀² / σ₀ = ρ₀ (L_M^{opt})² ε̇₀ / (σ₀ / ε̇₀)`); the algebraic
identity with `σ₀` is proved in `musculoskeletalReynolds_eq_inertial_over_viscous`.
-/

@[expose] public section

namespace Papers.arxiv_2601_05275

/-! ### 1. Free-Right-End Discrete System and Method-of-Lines Equivalence (Claim 1) -/

/-- Spatial grid spacing `Δx = L_M^{opt} / N` for `N` contractile segments. -/
noncomputable def freeEndGridSpacing (optLength : ℝ) (N : ℕ) : ℝ :=
  optLength / (N : ℝ)

/-- Linear mass density `ρ_{0,L} = m / L_M^{opt}` (mass per unit optimal length). -/
noncomputable def linearMassDensity (totalMass optLength : ℝ) : ℝ :=
  totalMass / optLength

theorem freeEndGridSpacing_def (optLength : ℝ) (N : ℕ) :
    freeEndGridSpacing optLength N = optLength / (N : ℝ) := rfl

theorem linearMassDensity_def (totalMass optLength : ℝ) :
    linearMassDensity totalMass optLength = totalMass / optLength := rfl

theorem freeEndGridSpacing_pos {optLength : ℝ} (hL : 0 < optLength) {N : ℕ} (hN : 0 < N) :
    0 < freeEndGridSpacing optLength N :=
  div_pos hL (Nat.cast_pos.mpr hN)

theorem linearMassDensity_pos {totalMass optLength : ℝ} (hm : 0 < totalMass) (hL : 0 < optLength) :
    0 < linearMassDensity totalMass optLength :=
  div_pos hm hL

/-- Segment mass divided by grid spacing equals linear density:
`(m / N) / (L_M^{opt} / N) = ρ_{0,L}`. -/
theorem segmentMass_div_gridSpacing_eq_linearMassDensity (totalMass optLength : ℝ)
    {N : ℕ} (hN : N ≠ 0) (hL : optLength ≠ 0) :
    (totalMass / (N : ℝ)) / freeEndGridSpacing optLength N =
      linearMassDensity totalMass optLength := by
  rw [freeEndGridSpacing_def, linearMassDensity_def]
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp

/-- Nodal displacement vector `(u₀, u₁, ..., u_N)` with fixed left end `u₀ = 0` and free right
end `u_N`. -/
def freeEndNodalDisp (N : ℕ) (u : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if h : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else 0

@[simp]
theorem freeEndNodalDisp_zero (N : ℕ) (u : Fin N → ℝ) :
    freeEndNodalDisp N u 0 = 0 := by
  simp [freeEndNodalDisp]

@[simp]
theorem freeEndNodalDisp_succ (N : ℕ) (u : Fin N → ℝ) (i : Fin N) :
    freeEndNodalDisp N u i.succ = u i := by
  simp [freeEndNodalDisp]

/-- Discrete stretch `λᵢ = 1 + (uᵢ - u_{i-1}) / Δx` in the unstretched reference (`λ_M = 1`,
equation `(2.10)`). -/
noncomputable def freeEndStretch (optLength : ℝ) (N : ℕ) (u : Fin N → ℝ) (k : Fin N) : ℝ :=
  1 + (freeEndNodalDisp N u k.succ - freeEndNodalDisp N u k.castSucc) /
    freeEndGridSpacing optLength N

/-- Discrete strain rate `ε̇ᵢ = (vᵢ - v_{i-1}) / (ε̇₀ Δx)` (equation `(2.11)`). -/
noncomputable def freeEndStrainRate (optLength maxStrainRate : ℝ) (N : ℕ)
    (v : Fin N → ℝ) (k : Fin N) : ℝ :=
  (freeEndNodalDisp N v k.succ - freeEndNodalDisp N v k.castSucc) /
    (maxStrainRate * freeEndGridSpacing optLength N)

private lemma hasDerivAt_freeEndNodalDisp {N : ℕ}
    {u : ℝ → Fin N → ℝ} {v : Fin N → ℝ} {t : ℝ}
    (hu : ∀ i : Fin N, HasDerivAt (fun s ↦ u s i) (v i) t) (k : Fin (N + 1)) :
    HasDerivAt (fun s ↦ freeEndNodalDisp N (u s) k) (freeEndNodalDisp N v k) t := by
  by_cases h1 : 0 < k.1
  · have hfun : (fun s ↦ freeEndNodalDisp N (u s) k) = fun s ↦ u s ⟨k.1 - 1, by omega⟩ := by
      funext s; simp [freeEndNodalDisp, h1]
    have hval : freeEndNodalDisp N v k = v ⟨k.1 - 1, by omega⟩ := by
      simp [freeEndNodalDisp, h1]
    rw [hfun, hval]
    exact hu ⟨k.1 - 1, by omega⟩
  · have hfun : (fun s ↦ freeEndNodalDisp N (u s) k) = fun _ ↦ 0 := by
      funext s; simp [freeEndNodalDisp, h1]
    have hval : freeEndNodalDisp N v k = 0 := by
      simp [freeEndNodalDisp, h1]
    rw [hfun, hval]
    exact hasDerivAt_const t 0

/-- Time-derivative consistency `ε̇ᵢ(t) = (1 / ε̇₀) dλᵢ/dt` connecting `freeEndStretch` and
`freeEndStrainRate` along a differentiable displacement trajectory. -/
theorem hasDerivAt_freeEndStretch {optLength maxStrainRate : ℝ} {N : ℕ}
    {u : ℝ → Fin N → ℝ} {v : Fin N → ℝ} {t : ℝ}
    (hu : ∀ i : Fin N, HasDerivAt (fun s ↦ u s i) (v i) t) (k : Fin N) :
    HasDerivAt (fun s ↦ (1 / maxStrainRate) * freeEndStretch optLength N (u s) k)
      (freeEndStrainRate optLength maxStrainRate N v k) t := by
  have hd_diff := (hasDerivAt_freeEndNodalDisp hu k.succ).sub
    (hasDerivAt_freeEndNodalDisp hu k.castSucc)
  have hd_stretch : HasDerivAt (fun s ↦ freeEndStretch optLength N (u s) k)
      ((freeEndNodalDisp N v k.succ - freeEndNodalDisp N v k.castSucc) /
        freeEndGridSpacing optLength N) t := by
    have hadd := (hasDerivAt_const t (1 : ℝ)).add
      (hd_diff.div_const (freeEndGridSpacing optLength N))
    rw [zero_add] at hadd
    exact hadd
  have hd_scaled := hd_stretch.const_mul (1 / maxStrainRate)
  have hval : (1 / maxStrainRate) *
      ((freeEndNodalDisp N v k.succ - freeEndNodalDisp N v k.castSucc) /
        freeEndGridSpacing optLength N) =
      freeEndStrainRate optLength maxStrainRate N v k := by
    rw [freeEndStrainRate]
    ring
  rwa [hval] at hd_scaled

/-- Acceleration `üᵢ` of mass `i ∈ {1, ..., N}` in the free-right-end ODE system `(2.9)` under
external boundary load `F_{ext}`. -/
noncomputable def freeEndMassAcc (p : HillMuscleParams) (extForce : ℝ)
    (u v : Fin p.numSegments → ℝ) (k : Fin p.numSegments) : ℝ :=
  let dx := freeEndGridSpacing p.optLength p.numSegments
  let rhoL := linearMassDensity p.totalMass p.optLength
  let fk := hillForce p (freeEndStretch p.optLength p.numSegments u k)
    (freeEndStrainRate p.optLength p.maxStrainRate p.numSegments v k)
  if hk : k.1 + 1 < p.numSegments then
    let fk1 := hillForce p
      (freeEndStretch p.optLength p.numSegments u ⟨k.1 + 1, hk⟩)
      (freeEndStrainRate p.optLength p.maxStrainRate p.numSegments v ⟨k.1 + 1, hk⟩)
    (fk1 - fk) / (rhoL * dx)
  else
    (extForce - fk) / (rhoL * dx)

/-- Uniform Method-of-Lines spatial grid node `x_k = k Δx ∈ [0, L_M^{opt}]` for `k = 0, ..., N`. -/
noncomputable def molGridNode (optLength : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k.1 : ℝ) * freeEndGridSpacing optLength N

theorem molGridNode_zero (optLength : ℝ) (N : ℕ) :
    molGridNode optLength N 0 = 0 := by
  simp [molGridNode]

theorem molGridNode_last (optLength : ℝ) {N : ℕ} (hN : N ≠ 0) :
    molGridNode optLength N (Fin.last N) = optLength := by
  rw [molGridNode, Fin.val_last, freeEndGridSpacing_def]
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp

/-- First-order backward spatial difference `(g(x_i) - g(x_{i-1})) / Δx` for `i = 1, ..., N`. -/
noncomputable def backwardDiff (dx : ℝ) {N : ℕ} (g : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  (g k.succ - g k.castSucc) / dx

/-- First-order forward spatial difference `(Φ_{i+1} - Φᵢ) / Δx` for `i = 1, ..., N`, using the
Neumann/Robin boundary value `Φ_{N+1} = F_{ext}` stored at `Φ (Fin.last N)`. -/
noncomputable def forwardDiff (dx : ℝ) {N : ℕ} (flux : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  (flux k.succ - flux k.castSucc) / dx

/-- Segment-plus-boundary force vector `(F₁, ..., F_N, F_{ext})` for the Method-of-Lines flux
discretization of equation `(2.14)` with boundary condition `(2.15b)`. -/
noncomputable def molFluxVector (p : HillMuscleParams) (extForce : ℝ)
    (u v : Fin p.numSegments → ℝ) (j : Fin (p.numSegments + 1)) : ℝ :=
  if hj : j.1 < p.numSegments then
    hillForce p
      (freeEndStretch p.optLength p.numSegments u ⟨j.1, hj⟩)
      (freeEndStrainRate p.optLength p.maxStrainRate p.numSegments v ⟨j.1, hj⟩)
  else
    extForce

/-- **Claim 1:** For any continuous field `u(x, t)` satisfying
`u(0, t) = 0`, sampling `uᵢ(t) = u(xᵢ, t)` on the uniform grid `xᵢ = i Δx` and applying first-order
backward differences for stretch/strain rate together with first-order forward differences for
`∂_x F` and boundary flux `F_{N+1} = F_{ext}` reproduces the `N`-mass ODE system `(2.9)`–`(2.11)`
identically. -/
theorem claim1_mol_discretization_eq_ode (p : HillMuscleParams) (extForce : ℝ)
    (uField vField : ℝ → ℝ) (hu0 : uField 0 = 0) (hv0 : vField 0 = 0) :
    let dx := freeEndGridSpacing p.optLength p.numSegments
    let rhoL := linearMassDensity p.totalMass p.optLength
    let uVec : Fin p.numSegments → ℝ :=
      fun i ↦ uField (molGridNode p.optLength p.numSegments i.succ)
    let vVec : Fin p.numSegments → ℝ :=
      fun i ↦ vField (molGridNode p.optLength p.numSegments i.succ)
    (∀ k : Fin p.numSegments,
      1 + backwardDiff dx (fun j ↦ uField (molGridNode p.optLength p.numSegments j)) k =
        freeEndStretch p.optLength p.numSegments uVec k) ∧
    (∀ k : Fin p.numSegments,
      (1 / p.maxStrainRate) *
          backwardDiff dx (fun j ↦ vField (molGridNode p.optLength p.numSegments j)) k =
        freeEndStrainRate p.optLength p.maxStrainRate p.numSegments vVec k) ∧
    (∀ k : Fin p.numSegments,
      forwardDiff dx (molFluxVector p extForce uVec vVec) k / rhoL =
        freeEndMassAcc p extForce uVec vVec k) := by
  dsimp only
  have hu_node : ∀ j : Fin (p.numSegments + 1),
      uField (molGridNode p.optLength p.numSegments j) =
        freeEndNodalDisp p.numSegments
          (fun i ↦ uField (molGridNode p.optLength p.numSegments i.succ)) j := by
    intro j
    rcases j with ⟨_ | m, hm⟩
    · simp [molGridNode_zero, hu0]
    · have hm' : m < p.numSegments := by omega
      have hidx : (⟨m + 1, hm⟩ : Fin (p.numSegments + 1)) = (⟨m, hm'⟩ : Fin p.numSegments).succ :=
        rfl
      rw [hidx, freeEndNodalDisp_succ]
  have hv_node : ∀ j : Fin (p.numSegments + 1),
      vField (molGridNode p.optLength p.numSegments j) =
        freeEndNodalDisp p.numSegments
          (fun i ↦ vField (molGridNode p.optLength p.numSegments i.succ)) j := by
    intro j
    rcases j with ⟨_ | m, hm⟩
    · simp [molGridNode_zero, hv0]
    · have hm' : m < p.numSegments := by omega
      have hidx : (⟨m + 1, hm⟩ : Fin (p.numSegments + 1)) = (⟨m, hm'⟩ : Fin p.numSegments).succ :=
        rfl
      rw [hidx, freeEndNodalDisp_succ]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [backwardDiff, freeEndStretch, hu_node k.succ, hu_node k.castSucc]
  · rw [backwardDiff, freeEndStrainRate, hv_node k.succ, hv_node k.castSucc]
    ring
  · simp only [forwardDiff, molFluxVector, freeEndMassAcc, Fin.val_castSucc, Fin.val_succ, k.isLt,
      ↓reduceDIte]
    by_cases hk : k.1 + 1 < p.numSegments
    · simp only [hk, ↓reduceDIte]
      rw [div_div, mul_comm]
    · simp only [hk, ↓reduceDIte]
      rw [div_div, mul_comm]

private lemma tendsto_backwardDiff_deriv {u : ℝ → ℝ} {ux x : ℝ}
    (hu : HasDerivAt (fun ξ ↦ u ξ) ux x) :
    Filter.Tendsto (fun dx : ℝ ↦ (u x - u (x - dx)) / dx) (nhdsWithin 0 {0}ᶜ) (nhds ux) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hu
  have hneg : Filter.Tendsto (fun dx : ℝ ↦ -dx) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with dx hdx
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hdx
  have hcomp := hslope.comp hneg
  have heq : (fun dx : ℝ ↦ (-dx)⁻¹ • (u (x + -dx) - u x)) =
      fun dx : ℝ ↦ (u x - u (x - dx)) / dx := by
    funext dx
    rw [smul_eq_mul, inv_neg, ← sub_eq_add_neg, div_eq_mul_inv]
    ring
  exact heq ▸ hcomp

/-- Continuum limit of the backward-difference discrete stretch `1 + (u(x) - u(x - Δx)) / Δx` as
`Δx → 0`, recovering the one-dimensional stretch `λ = 1 + ∂_x u`. -/
theorem tendsto_backwardDiff_stretch {u : ℝ → ℝ} {ux x : ℝ}
    (hu : HasDerivAt (fun ξ ↦ u ξ) ux x) :
    Filter.Tendsto (fun dx : ℝ ↦ 1 + (u x - u (x - dx)) / dx)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 + ux)) :=
  tendsto_const_nhds.add (tendsto_backwardDiff_deriv hu)

/-- Continuum limit of the backward-difference discrete strain rate
`(1 / ε̇₀) * (v(x) - v(x - Δx)) / Δx` as `Δx → 0`, recovering `(∂_x v) / ε̇₀`. -/
theorem tendsto_backwardDiff_strainRate {maxStrainRate : ℝ} {v : ℝ → ℝ} {vx x : ℝ}
    (hv : HasDerivAt (fun ξ ↦ v ξ) vx x) :
    Filter.Tendsto (fun dx : ℝ ↦ (1 / maxStrainRate) * ((v x - v (x - dx)) / dx))
      (nhdsWithin 0 {0}ᶜ) (nhds (vx / maxStrainRate)) := by
  have hmul := (tendsto_backwardDiff_deriv hv).const_mul (1 / maxStrainRate)
  have hval : (1 / maxStrainRate) * vx = vx / maxStrainRate := by ring
  rwa [hval] at hmul

/-- Time-dependent Method-of-Lines discretization equivalence: for a time-differentiable
displacement field `u(x, t)` with velocity `v(x, t) = ∂_t u(x, t)` and fixed left boundary
`u(0, t) = 0`, uniform grid sampling recovers the discrete stretches, the time-derivative
identity `ε̇ᵢ(t) = (1 / ε̇₀) dλᵢ/dt`, and the free-right-end ODE accelerations identically. -/
theorem claim1_mol_discretization_time_dependent (p : HillMuscleParams) (extForce : ℝ)
    (u v : ℝ → ℝ → ℝ) (hu0 : ∀ t, u 0 t = 0)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ u x s) (v x t) t) :
    let dx := freeEndGridSpacing p.optLength p.numSegments
    let rhoL := linearMassDensity p.totalMass p.optLength
    let uVec : ℝ → Fin p.numSegments → ℝ :=
      fun t i ↦ u (molGridNode p.optLength p.numSegments i.succ) t
    let vVec : ℝ → Fin p.numSegments → ℝ :=
      fun t i ↦ v (molGridNode p.optLength p.numSegments i.succ) t
    (∀ t : ℝ, ∀ k : Fin p.numSegments,
      1 + backwardDiff dx (fun j ↦ u (molGridNode p.optLength p.numSegments j) t) k =
        freeEndStretch p.optLength p.numSegments (uVec t) k) ∧
    (∀ t : ℝ, ∀ k : Fin p.numSegments,
      HasDerivAt
        (fun s ↦ (1 / p.maxStrainRate) * freeEndStretch p.optLength p.numSegments (uVec s) k)
        (freeEndStrainRate p.optLength p.maxStrainRate p.numSegments (vVec t) k) t) ∧
    (∀ t : ℝ, ∀ k : Fin p.numSegments,
      forwardDiff dx (molFluxVector p extForce (uVec t) (vVec t)) k / rhoL =
        freeEndMassAcc p extForce (uVec t) (vVec t) k) := by
  dsimp only
  have hv0 : ∀ t : ℝ, v 0 t = 0 := by
    intro t
    have hconst : HasDerivAt (fun s ↦ u 0 s) 0 t := by
      have hfun : (fun s ↦ u 0 s) = fun _ ↦ 0 := funext hu0
      rw [hfun]
      exact hasDerivAt_const t 0
    exact (hderiv 0 t).unique hconst
  refine ⟨fun t k ↦ ?_, fun t k ↦ ?_, fun t k ↦ ?_⟩
  · exact (claim1_mol_discretization_eq_ode p extForce (fun x ↦ u x t) (fun x ↦ v x t)
      (hu0 t) (hv0 t)).1 k
  · exact hasDerivAt_freeEndStretch
      (fun i ↦ hderiv (molGridNode p.optLength p.numSegments i.succ) t) k
  · exact (claim1_mol_discretization_eq_ode p extForce (fun x ↦ u x t) (fun x ↦ v x t)
      (hu0 t) (hv0 t)).2.2 k

/-- First-order `O(h)` consistency of the backward difference `(f(a + h) - f(a)) / h` with
`f'(a + h)` when `f'` has Lipschitz variation `L` on `[a, a + h]`. -/
theorem mol_backward_diff_first_order_error {f f' : ℝ → ℝ} {a h L : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f (Set.Icc a (a + h)))
    (hderiv : ∀ x ∈ Set.Ioo a (a + h), HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Ioo a (a + h), |f' x - f' (a + h)| ≤ L * h) :
    |(f (a + h) - f a) / h - f' (a + h)| ≤ L * h := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h) hcont hderiv
  have hsub : a + h - a = h := by ring
  rw [hsub] at hξ_eq
  rw [← hξ_eq]
  exact hlip ξ hξ_mem

/-- First-order `O(h)` consistency of the forward difference `(f(a + h) - f(a)) / h` with
`f'(a)` when `f'` has Lipschitz variation `L` on `[a, a + h]`. -/
theorem mol_forward_diff_first_order_error {f f' : ℝ → ℝ} {a h L : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f (Set.Icc a (a + h)))
    (hderiv : ∀ x ∈ Set.Ioo a (a + h), HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Ioo a (a + h), |f' x - f' a| ≤ L * h) :
    |(f (a + h) - f a) / h - f' a| ≤ L * h := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h) hcont hderiv
  have hsub : a + h - a = h := by ring
  rw [hsub] at hξ_eq
  rw [← hξ_eq]
  exact hlip ξ hξ_mem

/-! ### 2. Nondimensionalization and the Musculoskeletal Reynolds Number -/

/-- The musculoskeletal Reynolds number `Re_{MSK} = ρ₀ (L_M^{opt})² ε̇₀² / σ₀` (equation `(2.21)`),
measuring the ratio of inertial forces to viscous muscle forces. -/
noncomputable def musculoskeletalReynolds (volDensity optLength maxStrainRate maxStress : ℝ) : ℝ :=
  volDensity * optLength ^ 2 * maxStrainRate ^ 2 / maxStress

theorem musculoskeletalReynolds_def (volDensity optLength maxStrainRate maxStress : ℝ) :
    musculoskeletalReynolds volDensity optLength maxStrainRate maxStress =
      volDensity * optLength ^ 2 * maxStrainRate ^ 2 / maxStress := rfl

/-- Ratio form `Re_{MSK} = (ρ₀ (L_M^{opt})² ε̇₀) / (σ₀ / ε̇₀)` highlighting inertial-to-viscous
scaling (equation `(2.21)`). -/
theorem musculoskeletalReynolds_eq_inertial_over_viscous
    (volDensity optLength maxStrainRate maxStress : ℝ) (hε : maxStrainRate ≠ 0) :
    musculoskeletalReynolds volDensity optLength maxStrainRate maxStress =
      (volDensity * optLength ^ 2 * maxStrainRate) / (maxStress / maxStrainRate) := by
  rw [musculoskeletalReynolds_def]
  field_simp

/-- Dimensional reduction of the nondimensionalized inertial coefficient `(2.19)` via
cross-sectional area `CSA`: `ρ_{0,L} (L_M^{opt})² ε̇₀² / F₀ = Re_{MSK}` when `ρ_{0,L} = ρ₀ · CSA`
and `F₀ = σ₀ · CSA` (equations `(2.19)`–`(2.22)`). -/
theorem nondimInertialCoeff_eq_musculoskeletalReynolds
    (volDensity optLength maxStrainRate maxStress csa : ℝ) (hcsa : csa ≠ 0) :
    ((volDensity * csa) * optLength ^ 2 * maxStrainRate ^ 2) / (maxStress * csa) =
      musculoskeletalReynolds volDensity optLength maxStrainRate maxStress := by
  rw [musculoskeletalReynolds_def]
  field_simp

/-- Dimensionless displacement `û(x̂, t̂) = u(L_M^{opt} x̂, t̂ / ε̇₀) / L_M^{opt}`
(equation `(2.18)`). -/
noncomputable def nondimDisp (optLength maxStrainRate : ℝ) (u : ℝ → ℝ → ℝ)
    (xHat tHat : ℝ) : ℝ :=
  u (optLength * xHat) (tHat / maxStrainRate) / optLength

/-- Spatial derivative invariance: `∂_{x̂} û(x̂, t̂) = ∂_x u(L_M^{opt} x̂, t̂ / ε̇₀)`. -/
theorem hasDerivAt_nondimDisp_space {optLength maxStrainRate xHat tHat ux : ℝ}
    (hL : optLength ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : HasDerivAt (fun x ↦ u x (tHat / maxStrainRate)) ux (optLength * xHat)) :
    HasDerivAt (fun ξ ↦ nondimDisp optLength maxStrainRate u ξ tHat) ux xHat := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ optLength * ξ) optLength xHat := by
    simpa using (hasDerivAt_id xHat).const_mul optLength
  have hcomp : HasDerivAt (fun ξ ↦ u (optLength * ξ) (tHat / maxStrainRate))
      (ux * optLength) xHat := hu.comp xHat hlin
  have hdiv : HasDerivAt (fun ξ ↦ u (optLength * ξ) (tHat / maxStrainRate) / optLength)
      ((ux * optLength) / optLength) xHat := hcomp.div_const optLength
  rwa [mul_div_cancel_right₀ _ hL] at hdiv

/-- First temporal derivative rescaling: `∂_{t̂} û(x̂, t̂) = (1 / (L_M^{opt} ε̇₀)) ∂_t u`. -/
theorem hasDerivAt_nondimDisp_time {optLength maxStrainRate xHat tHat ut : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hu : HasDerivAt (fun t ↦ u (optLength * xHat) t) ut (tHat / maxStrainRate)) :
    HasDerivAt (fun τ ↦ nondimDisp optLength maxStrainRate u xHat τ)
      (ut / (optLength * maxStrainRate)) tHat := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ / maxStrainRate) (1 / maxStrainRate) tHat := by
    simpa using (hasDerivAt_id tHat).div_const maxStrainRate
  have hcomp : HasDerivAt (fun τ ↦ u (optLength * xHat) (τ / maxStrainRate))
      (ut * (1 / maxStrainRate)) tHat := hu.comp tHat hlin
  have hdiv : HasDerivAt (fun τ ↦ u (optLength * xHat) (τ / maxStrainRate) / optLength)
      ((ut * (1 / maxStrainRate)) / optLength) tHat := hcomp.div_const optLength
  have hval : (ut * (1 / maxStrainRate)) / optLength = ut / (optLength * maxStrainRate) := by
    ring
  rwa [hval] at hdiv

/-- Second temporal derivative rescaling:
`∂_{t̂}² û(x̂, t̂) = (1 / (L_M^{opt} ε̇₀²)) ∂_t² u(L_M^{opt} x̂, t̂ / ε̇₀)`. -/
theorem hasDerivAt_nondimDisp_time_second {optLength maxStrainRate tHat utt : ℝ}
    {utField : ℝ → ℝ}
    (hut : HasDerivAt utField utt (tHat / maxStrainRate)) :
    HasDerivAt (fun τ ↦ utField (τ / maxStrainRate) / (optLength * maxStrainRate))
      (utt / (optLength * maxStrainRate ^ 2)) tHat := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ / maxStrainRate) (1 / maxStrainRate) tHat := by
    simpa using (hasDerivAt_id tHat).div_const maxStrainRate
  have hcomp : HasDerivAt (fun τ ↦ utField (τ / maxStrainRate))
      (utt * (1 / maxStrainRate)) tHat := hut.comp tHat hlin
  have hdiv : HasDerivAt (fun τ ↦ utField (τ / maxStrainRate) / (optLength * maxStrainRate))
      ((utt * (1 / maxStrainRate)) / (optLength * maxStrainRate)) tHat :=
    hcomp.div_const (optLength * maxStrainRate)
  have hval : (utt * (1 / maxStrainRate)) / (optLength * maxStrainRate) =
      utt / (optLength * maxStrainRate ^ 2) := by
    ring
  rwa [hval] at hdiv

/-- Equivalence between the dimensional momentum balance `ρ_{0,L} ∂_t² u = ∂_x F`
(equation `(2.14)`) and the nondimensional balance `Re_{MSK} ∂_{t̂}² û = ∂_{x̂} F̂`
(equation `(2.22)`). -/
theorem nondim_pde_balance_iff
    {volDensity optLength maxStrainRate maxStress csa utt Fx : ℝ}
    (hL : optLength ≠ 0) (hε : maxStrainRate ≠ 0) (hσ : maxStress ≠ 0) (hcsa : csa ≠ 0) :
    let rhoL := volDensity * csa
    let f0 := maxStress * csa
    let reMsk := musculoskeletalReynolds volDensity optLength maxStrainRate maxStress
    let uHatTT := utt / (optLength * maxStrainRate ^ 2)
    let fHatX := (optLength * Fx) / f0
    rhoL * utt = Fx ↔ reMsk * uHatTT = fHatX := by
  dsimp only [musculoskeletalReynolds]
  constructor
  · intro h
    have h1 : volDensity * csa * utt = Fx := h
    calc (volDensity * optLength ^ 2 * maxStrainRate ^ 2 / maxStress) *
          (utt / (optLength * maxStrainRate ^ 2))
        = (volDensity * csa * utt) * optLength / (maxStress * csa) := by field_simp
      _ = Fx * optLength / (maxStress * csa) := by rw [h1]
      _ = optLength * Fx / (maxStress * csa) := by ring
  · intro h
    have hmul : (volDensity * csa * utt) * optLength / (maxStress * csa) =
        optLength * Fx / (maxStress * csa) := by
      calc (volDensity * csa * utt) * optLength / (maxStress * csa)
          = (volDensity * optLength ^ 2 * maxStrainRate ^ 2 / maxStress) *
              (utt / (optLength * maxStrainRate ^ 2)) := by field_simp
        _ = optLength * Fx / (maxStress * csa) := h
    have hnum : (volDensity * csa * utt) * optLength = optLength * Fx := by
      have hf0 : maxStress * csa ≠ 0 := mul_ne_zero hσ hcsa
      exact (div_left_inj₀ hf0).mp hmul
    exact mul_left_cancel₀ hL (by linarith)

/-- Dimensionless force field `F̂(x̂, t̂) = F(L_M^{opt} x̂, t̂ / ε̇₀) / F₀`. -/
noncomputable def nondimForce (optLength maxStrainRate f0 : ℝ) (F : ℝ → ℝ → ℝ)
    (xHat tHat : ℝ) : ℝ :=
  F (optLength * xHat) (tHat / maxStrainRate) / f0

theorem nondimForce_def (optLength maxStrainRate f0 : ℝ) (F : ℝ → ℝ → ℝ) (xHat tHat : ℝ) :
    nondimForce optLength maxStrainRate f0 F xHat tHat =
      F (optLength * xHat) (tHat / maxStrainRate) / f0 := rfl

/-- Spatial derivative rescaling for the dimensionless force:
`∂_{x̂} F̂(x̂, t̂) = (L_M^{opt} / F₀) ∂_x F(L_M^{opt} x̂, t̂ / ε̇₀)`. -/
theorem hasDerivAt_nondimForce_space {optLength maxStrainRate f0 xHat tHat Fx : ℝ}
    {F : ℝ → ℝ → ℝ}
    (hF : HasDerivAt (fun x ↦ F x (tHat / maxStrainRate)) Fx (optLength * xHat)) :
    HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate f0 F ξ tHat)
      ((optLength / f0) * Fx) xHat := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ optLength * ξ) optLength xHat := by
    simpa using (hasDerivAt_id xHat).const_mul optLength
  have hcomp : HasDerivAt (fun ξ ↦ F (optLength * ξ) (tHat / maxStrainRate))
      (Fx * optLength) xHat := hF.comp xHat hlin
  have hdiv : HasDerivAt (fun ξ ↦ F (optLength * ξ) (tHat / maxStrainRate) / f0)
      ((Fx * optLength) / f0) xHat := hcomp.div_const f0
  have hval : (Fx * optLength) / f0 = (optLength / f0) * Fx := by ring
  rwa [hval] at hdiv

/-- Function-level equivalence between the dimensional momentum balance `ρ_{0,L} ∂_t² u = ∂_x F`
and the nondimensional balance `Re_{MSK} ∂_{t̂}² û = ∂_{x̂} F̂`, certifying that `∂_{t̂}² û` and
`∂_{x̂} F̂` are the actual derivatives of `nondimDisp` and `nondimForce`. -/
theorem nondim_pde_iff
    {volDensity optLength maxStrainRate maxStress csa xHat tHat utt Fx : ℝ}
    (hL : optLength ≠ 0) (hε : maxStrainRate ≠ 0) (hσ : maxStress ≠ 0) (hcsa : csa ≠ 0)
    {u ut F : ℝ → ℝ → ℝ}
    (hu : ∀ t, HasDerivAt (fun s ↦ u (optLength * xHat) s) (ut (optLength * xHat) t) t)
    (hut : HasDerivAt (fun t ↦ ut (optLength * xHat) t) utt (tHat / maxStrainRate))
    (hF : HasDerivAt (fun x ↦ F x (tHat / maxStrainRate)) Fx (optLength * xHat)) :
    let uHatTT := utt / (optLength * maxStrainRate ^ 2)
    let fHatX := (optLength / (maxStress * csa)) * Fx
    HasDerivAt (fun τ ↦ deriv (fun s ↦ nondimDisp optLength maxStrainRate u xHat s) τ)
      uHatTT tHat ∧
    HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) F ξ tHat)
      fHatX xHat ∧
    ((volDensity * csa) * utt = Fx ↔
      musculoskeletalReynolds volDensity optLength maxStrainRate maxStress *
        deriv (fun τ ↦ deriv (fun s ↦ nondimDisp optLength maxStrainRate u xHat s) τ) tHat =
        deriv (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) F ξ tHat) xHat) := by
  dsimp only
  have hderiv_u : (fun τ ↦ deriv (fun s ↦ nondimDisp optLength maxStrainRate u xHat s) τ) =
      fun τ ↦ ut (optLength * xHat) (τ / maxStrainRate) / (optLength * maxStrainRate) := by
    funext τ
    exact (hasDerivAt_nondimDisp_time (hu (τ / maxStrainRate))).deriv
  have huTT : HasDerivAt (fun τ ↦ deriv (fun s ↦ nondimDisp optLength maxStrainRate u xHat s) τ)
      (utt / (optLength * maxStrainRate ^ 2)) tHat := by
    rw [hderiv_u]
    exact hasDerivAt_nondimDisp_time_second hut
  have hfX : HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) F ξ tHat)
      ((optLength / (maxStress * csa)) * Fx) xHat :=
    hasDerivAt_nondimForce_space hF
  refine ⟨huTT, hfX, ?_⟩
  rw [huTT.deriv, hfX.deriv]
  have hbal := nondim_pde_balance_iff (volDensity := volDensity) (utt := utt) (Fx := Fx)
    hL hε hσ hcsa
  dsimp only at hbal
  have hfEq : (optLength / (maxStress * csa)) * Fx = optLength * Fx / (maxStress * csa) := by ring
  rw [hfEq]
  exact hbal

/-- Static equilibrium invariance: when `∂_t² u = 0`, the nondimensional momentum balance
`Re_{MSK} ∂_{t̂}² û = ∂_{x̂} F̂` reduces to `∂_x F = 0`, independent of volumetric density `ρ₀`,
optimal length `L_M^{opt}`, and maximum strain rate `ε̇₀`. -/
theorem nondim_static_equilibrium_iff
    {volDensity optLength maxStrainRate maxStress csa Fx : ℝ}
    (hL : optLength ≠ 0) (hσ : maxStress ≠ 0) (hcsa : csa ≠ 0) :
    let reMsk := musculoskeletalReynolds volDensity optLength maxStrainRate maxStress
    let uHatTT := (0 : ℝ) / (optLength * maxStrainRate ^ 2)
    let fHatX := (optLength / (maxStress * csa)) * Fx
    reMsk * uHatTT = fHatX ↔ Fx = 0 := by
  dsimp only
  rw [zero_div, mul_zero]
  have hcoeff : optLength / (maxStress * csa) ≠ 0 := div_ne_zero hL (mul_ne_zero hσ hcsa)
  constructor
  · intro h
    exact (mul_eq_zero.mp h.symm).resolve_left hcoeff
  · intro h
    rw [h, mul_zero]

/-- Unconditional non-degenerate physiological witness instantiating
`claim1_mol_discretization_time_dependent` and `nondim_pde_iff` on `benchmarkHillMuscleParams`
with the smooth displacement field `u(x, t) = x t²` and balanced force field
`F(x, t) = (ρ₀ · CSA) x²`. -/
theorem witness_claim1_and_nondim_pde :
    let p := benchmarkHillMuscleParams
    let volDensity : ℝ := 1060
    let maxStress : ℝ := 200000
    let csa : ℝ := 525 / 200000
    let extForce : ℝ := 100
    let u : ℝ → ℝ → ℝ := fun x t ↦ x * t ^ 2
    let ut : ℝ → ℝ → ℝ := fun x t ↦ 2 * x * t
    let F : ℝ → ℝ → ℝ := fun x _ ↦ (volDensity * csa) * x ^ 2
    let dx := freeEndGridSpacing p.optLength p.numSegments
    let rhoL := linearMassDensity p.totalMass p.optLength
    let uVec : ℝ → Fin p.numSegments → ℝ :=
      fun t i ↦ u (molGridNode p.optLength p.numSegments i.succ) t
    let vVec : ℝ → Fin p.numSegments → ℝ :=
      fun t i ↦ ut (molGridNode p.optLength p.numSegments i.succ) t
    ((∀ t : ℝ, ∀ k : Fin p.numSegments,
        1 + backwardDiff dx (fun j ↦ u (molGridNode p.optLength p.numSegments j) t) k =
          freeEndStretch p.optLength p.numSegments (uVec t) k) ∧
      (∀ t : ℝ, ∀ k : Fin p.numSegments,
        HasDerivAt
          (fun s ↦ (1 / p.maxStrainRate) * freeEndStretch p.optLength p.numSegments (uVec s) k)
          (freeEndStrainRate p.optLength p.maxStrainRate p.numSegments (vVec t) k) t) ∧
      (∀ t : ℝ, ∀ k : Fin p.numSegments,
        forwardDiff dx (molFluxVector p extForce (uVec t) (vVec t)) k / rhoL =
          freeEndMassAcc p extForce (uVec t) (vVec t) k)) ∧
    0 < musculoskeletalReynolds volDensity p.optLength p.maxStrainRate maxStress ∧
    deriv (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u (1 / 2) s) τ) 1 ≠ 0 ∧
    musculoskeletalReynolds volDensity p.optLength p.maxStrainRate maxStress *
      deriv (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u (1 / 2) s) τ) 1 =
      deriv (fun ξ ↦ nondimForce p.optLength p.maxStrainRate (maxStress * csa) F ξ 1)
        (1 / 2) := by
  dsimp only
  have hu0 : ∀ t : ℝ, (0 : ℝ) * t ^ 2 = 0 := fun t ↦ by ring
  have hderiv : ∀ x t : ℝ, HasDerivAt (fun s ↦ x * s ^ 2) (2 * x * t) t := by
    intro x t
    have hpow := (hasDerivAt_pow 2 t).const_mul x
    have hval : x * ((2 : ℕ) * t ^ (2 - 1)) = 2 * x * t := by norm_num; ring
    rwa [hval] at hpow
  have hclaim1 := claim1_mol_discretization_time_dependent benchmarkHillMuscleParams 100
    (fun x t ↦ x * t ^ 2) (fun x t ↦ 2 * x * t) hu0 hderiv
  have hL : benchmarkHillMuscleParams.optLength ≠ 0 :=
    ne_of_gt benchmarkHillMuscleParams.optLength_pos
  have hε : benchmarkHillMuscleParams.maxStrainRate ≠ 0 :=
    ne_of_gt benchmarkHillMuscleParams.maxStrainRate_pos
  have hσ : (200000 : ℝ) ≠ 0 := by norm_num
  have hcsa : (525 / 200000 : ℝ) ≠ 0 := by norm_num
  let x₀ : ℝ := benchmarkHillMuscleParams.optLength * (1 / 2)
  have hut : HasDerivAt (fun t ↦ 2 * x₀ * t) (2 * x₀)
      (1 / benchmarkHillMuscleParams.maxStrainRate) := by
    simpa using (hasDerivAt_id (1 / benchmarkHillMuscleParams.maxStrainRate)).const_mul (2 * x₀)
  have hF : HasDerivAt (fun x ↦ (1060 * (525 / 200000 : ℝ)) * x ^ 2)
      ((1060 * (525 / 200000 : ℝ)) * (2 * x₀)) x₀ := by
    have hpow := (hasDerivAt_pow 2 x₀).const_mul (1060 * (525 / 200000 : ℝ))
    have hval : (1060 * (525 / 200000 : ℝ)) * ((2 : ℕ) * x₀ ^ (2 - 1)) =
        (1060 * (525 / 200000 : ℝ)) * (2 * x₀) := by
      norm_num
    rwa [hval] at hpow
  have hpde := nondim_pde_iff (volDensity := 1060) (xHat := 1 / 2) (tHat := 1)
    (u := fun x t ↦ x * t ^ 2) (ut := fun x t ↦ 2 * x * t)
    (F := fun x _ ↦ (1060 * (525 / 200000 : ℝ)) * x ^ 2)
    hL hε hσ hcsa (fun t ↦ hderiv x₀ t) hut hF
  dsimp only at hpde
  refine ⟨hclaim1, ?_, ?_, ?_⟩
  · rw [musculoskeletalReynolds_def]
    norm_num
  · rw [hpde.1.deriv]
    norm_num [x₀]
  · exact hpde.2.2.mp rfl

end Papers.arxiv_2601_05275
