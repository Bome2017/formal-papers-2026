module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15112.Defs
public import Papers.arxiv_2603_15112.DiscreteBalanceLaw
public import Papers.arxiv_2603_15112.DiscreteGradient
public import Papers.arxiv_2603_15112.HelmholtzThermodynamics
public import Papers.arxiv_2603_15112.RealGasEuler

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# KEEP-DG Numerical Flux and GEoS-KEEP Conservation Theorems

Formalization of Sections 4.2–4.3 and the exact density-wave solution of Section 5.2 of
`arXiv:2603.15112v1` under standard Lean axioms: kinetic-energy jump expansions and the Ranocha
momentum condition, the KEEP-DG flux in `(ρ, v, β)` variables, the end-to-end GEoS-KEEP theorem,
and the 1D density-wave exact solution.

## Main declarations

- `kineticEnergyWorkTerm`, `kineticEnergyWorkTerm_weak_null_consistent`,
  `ranochaMomentumCondition`, `kineticEnergy_jump_identity`,
  `satisfiesGeneralizedTadmor_kineticEnergy_of_ranochaMomentum`: kinetic-energy jump expansion and
  Ranocha momentum condition.
- `rhoBetaOfState`, `densityMean`, `internalEnergyMean`, `keepDGFlux`,
  `keepDGFlux_ranochaMomentumCondition`, `entropy_tadmor_of_keepDGFlux`, `keepDGFlux_geos_keep`,
  `keepDGFlux_satisfiesTadmorCondition`: KEEP-DG flux and GEoS-KEEP theorem.
- `densityWaveProfile`, `densityWaveState`, `densityWave_isConservationLawSolution`: exact
  density-wave solution (Eq. (44), Section 5.2).

## Source correspondence

- `shortened_sections/fluxes.tex`: Sections 4.2–4.3.
- `shortened_sections/experiments.tex`: Section 5.2 (Eq. (44), lines 36–43).

## Formalization Notes

None in Sections 4.2–4.3 and 5.2.
(See `FluxAnalysis.lean` for Section 4.4 Propositions 1 and 3.)
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15112

open NumericalAnalysis.SummationByParts
open scoped InnerProductSpace

/-! ### 1. Kinetic-Energy Jump Expansion and Ranocha Momentum Condition -/

/-- Numerical work term `[c_k^i ΔG_k^i] = avg v_i * Δp`. -/
def kineticEnergyWorkTerm {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  factoredWorkTerm (avg (fun w ↦ consVelocity w i)) p u v

/-- Evaluation formula for `kineticEnergyWorkTerm`. -/
@[simp, grind =]
theorem kineticEnergyWorkTerm_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    kineticEnergyWorkTerm p i u v = avg (fun w ↦ consVelocity w i) u v * jump p u v := by
  rw [kineticEnergyWorkTerm, factoredWorkTerm_apply]

/-- Weak discrete null-consistency of `kineticEnergyWorkTerm` (Definition 3,
`shortened_sections/discrete.tex:124-132`, Section 4.2). -/
theorem kineticEnergyWorkTerm_weak_null_consistent {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hU : IsOpen U)
    (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : DifferentiableOn ℝ p U) (i : Fin d) :
    SatisfiesWeakDiscreteNullConsistency U consKineticEnergy (kineticEnergyResidual p i)
      (fun w ↦ consVelocity w i) p (kineticEnergyWorkTerm p i) := by
  rw [satisfiesWeakDiscreteNullConsistency_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact isAntiSymmetricFlux_factoredWorkTerm p
      (fun u _ v _ ↦ avg_comm (fun w ↦ consVelocity w i) u v)
  · refine isConsistentWorkTerm_factoredWorkTerm hU
      (fun u _ ↦ avg_self (fun w ↦ consVelocity w i) u) ?_ hp
    intro u hu
    have hcont := (contDiffAt_consVelocity (hρ u hu)).continuousAt
    have hcomp : ContinuousAt (fun w ↦ consVelocity w i) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hcont
    have havg : avg (fun w ↦ consVelocity w i) u =
        fun v ↦ (2⁻¹ : ℝ) * (consVelocity v i + consVelocity u i) := by
      ext v; simp [avg_apply, smul_eq_mul]
    rw [havg]
    exact continuousAt_const.mul (hcomp.add continuousAt_const)
  · intro u hu v hv hjump
    have hmom : consVelocity u = consVelocity v := by
      rw [jump_apply, sub_eq_zero] at hjump
      have hm := congrArg consMomentum hjump
      simpa [gradient_consKineticEnergy (hρ v hv), gradient_consKineticEnergy (hρ u hu),
        consMomentum_consVec] using hm.symm
    have hvi : consVelocity u i = consVelocity v i := congrArg (fun w ↦ w i) hmom
    rw [kineticEnergyWorkTerm_apply, jump_apply, kineticEnergyResidual_apply,
      kineticEnergyResidual_apply, avg_apply, smul_eq_mul, ← hvi, jump_apply]
    ring

/-- Ranocha kinetic-energy momentum condition:
`f_{m}^i = f_{ρ}^i v̄ + p̄ e_i`. -/
def ranochaMomentumCondition {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (fh : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →
      EuclideanSpace ℝ (Fin (d + 2)))
    (u v : EuclideanSpace ℝ (Fin (d + 2))) : Prop :=
  consMomentum (fh u v) =
    consDensity (fh u v) • avg consVelocity u v + avg p u v • EuclideanSpace.single i 1

@[simp, grind =]
theorem ranochaMomentumCondition_iff {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (fh : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →
      EuclideanSpace ℝ (Fin (d + 2)))
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    ranochaMomentumCondition p i fh u v ↔
      consMomentum (fh u v) =
        consDensity (fh u v) • avg consVelocity u v + avg p u v • EuclideanSpace.single i 1 := by
  rfl

/-- Exact algebraic residual of the generalized Tadmor condition for kinetic energy in `[ρ, v, p]`
variables (`shortened_sections/fluxes.tex:58-84`). -/
theorem kineticEnergy_jump_identity {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (fh : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →
      EuclideanSpace ℝ (Fin (d + 2)))
    {u v : EuclideanSpace ℝ (Fin (d + 2))} (hρu : consDensity u ≠ 0) (hρv : consDensity v ≠ 0) :
    jump (kineticEnergyResidual p i) u v -
        ⟪fh u v, jump (gradient consKineticEnergy) u v⟫_ℝ -
        kineticEnergyWorkTerm p i u v =
      ⟪consDensity (fh u v) • avg consVelocity u v + avg p u v • EuclideanSpace.single i 1 -
          consMomentum (fh u v), jump consVelocity u v⟫_ℝ := by
  rw [jump_apply, kineticEnergyResidual_apply, kineticEnergyResidual_apply,
    kineticEnergyWorkTerm_apply, jump_apply, jump_apply, gradient_consKineticEnergy hρu,
    gradient_consKineticEnergy hρv, consVec_sub, inner_eq_cons_components, consDensity_consVec,
    consMomentum_consVec, consTotalEnergy_consVec, sub_self, mul_zero, add_zero]
  have hdv : (-(1 / 2 : ℝ) * ‖consVelocity v‖ ^ 2 - -(1 / 2) * ‖consVelocity u‖ ^ 2) =
      -⟪avg consVelocity u v, jump consVelocity u v⟫_ℝ := by
    rw [avg_apply, jump_apply, inner_smul_left, RCLike.conj_to_real, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_comm (consVelocity u) (consVelocity v),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h_prod : p v * consVelocity v i - p u * consVelocity u i -
      avg (fun w ↦ consVelocity w i) u v * (p v - p u) =
      avg p u v * (consVelocity v i - consVelocity u i) := by
    simp only [avg_apply, smul_eq_mul]; ring
  have h_e : avg p u v * (consVelocity v i - consVelocity u i) =
      ⟪avg p u v • EuclideanSpace.single i (1 : ℝ), jump consVelocity u v⟫_ℝ := by
    rw [real_inner_comm, inner_single_right_eq, jump_apply, PiLp.sub_apply]
  rw [hdv, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real, ← h_e]
  have hjv : consVelocity v - consVelocity u = jump consVelocity u v := (jump_apply _ _ _).symm
  rw [hjv]
  linarith

/-- Any symmetric consistent flux satisfying the Ranocha momentum condition satisfies the
generalized Tadmor condition for kinetic energy with work term `kineticEnergyWorkTerm`. -/
theorem satisfiesGeneralizedTadmor_kineticEnergy_of_ranochaMomentum {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hU : IsOpen U)
    (hρ : ∀ u ∈ U, consDensity u ≠ 0)
    {p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hp : ContDiffOn ℝ 1 p U) (i : Fin d)
    {fh : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2)) →
      EuclideanSpace ℝ (Fin (d + 2))}
    (hsym : IsSymmetricFlux U fh) (hcons : IsConsistentFlux U (realGasEulerFlux p i) fh)
    (hranocha : ∀ u ∈ U, ∀ v ∈ U, ranochaMomentumCondition p i fh u v) :
    SatisfiesGeneralizedTadmor U (realGasEulerFlux p)
      (kineticEnergySecondaryStructure hU hρ hp) i fh (kineticEnergyWorkTerm p i) := by
  rw [satisfiesGeneralizedTadmor_iff]
  refine ⟨hsym, hcons, ?_, ?_⟩
  · have hweak := kineticEnergyWorkTerm_weak_null_consistent hU hρ (hp.differentiableOn (by simp)) i
    rw [satisfiesWeakDiscreteNullConsistency_iff] at hweak ⊢
    simp only [kineticEnergySecondaryStructure_q, kineticEnergySecondaryStructure_Fq,
      kineticEnergySecondaryStructure_Gq, kineticEnergySecondaryStructure_cq]
    refine ⟨hweak.1, hweak.2.1, fun u hu v hv hgrad ↦ ?_⟩
    rw [jump_apply, kineticEnergy_fluxResidual_eq p i (hρ u hu),
      kineticEnergy_fluxResidual_eq p i (hρ v hv), ← jump_apply]
    exact hweak.2.2 u hu v hv hgrad
  · intro u hu v hv
    simp only [kineticEnergySecondaryStructure_q, kineticEnergySecondaryStructure_Fq]
    rw [jump_apply, kineticEnergy_fluxResidual_eq p i (hρ u hu),
      kineticEnergy_fluxResidual_eq p i (hρ v hv)]
    have hid := kineticEnergy_jump_identity p i fh (hρ u hu) (hρ v hv)
    rw [hranocha u hu v hv, sub_self, inner_zero_left, jump_apply, jump_apply] at hid
    exact sub_eq_iff_eq_add.mpr (by rw [jump_apply]; linarith)

/-! ### 2. KEEP-DG Flux and End-to-End GEoS-KEEP Theorem -/

/-- Auxiliary thermodynamic state `(ρ(u), β(u))` with `β = 1 / T`. -/
def rhoBetaOfState {d : ℕ} (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (consDensity u) (T u)⁻¹

/-- Evaluation formula for `rhoBetaOfState`. -/
theorem rhoBetaOfState_apply {d : ℕ} (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    rhoBetaOfState T u = vec2 (consDensity u) (T u)⁻¹ := by rfl

@[simp, grind =]
theorem rhoBetaOfState_zero {d : ℕ} (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    rhoBetaOfState T u 0 = consDensity u := by
  rw [rhoBetaOfState_apply, vec2_zero]

@[simp, grind =]
theorem rhoBetaOfState_one {d : ℕ} (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 2))) :
    rhoBetaOfState T u 1 = (T u)⁻¹ := by
  rw [rhoBetaOfState_apply, vec2_one]

/-- KEEP-DG density mean `ρ̃ = dg_ρ(pβ) / dg_ρ(gβ)`. -/
def densityMean {d : ℕ}
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 /
    dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0

/-- Evaluation formula for `densityMean`. -/
@[simp, grind =]
theorem densityMean_apply {d : ℕ}
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    densityMean dgPBeta dgGBeta T u v =
      dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 /
        dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 := by rfl

/-- KEEP-DG specific internal-energy mean `ẽ = dg_β(gβ) - dg_β(pβ) / ρ̃`. -/
def internalEnergyMean {d : ℕ}
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 1 -
    dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 1 /
      densityMean dgPBeta dgGBeta T u v

/-- Evaluation formula for `internalEnergyMean`. -/
@[simp, grind =]
theorem internalEnergyMean_apply {d : ℕ}
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    internalEnergyMean dgPBeta dgGBeta T u v =
      dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 1 -
        dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 1 /
          densityMean dgPBeta dgGBeta T u v := by rfl

/-- KEEP-DG numerical flux:
`f_ρ^i = ρ̃ v̄_i`, `f_m^i = f_ρ^i v̄ + p̄ e_i`,
`f_E^i = f_ρ^i ẽ + f_ρ^i (‖v̄‖² - (1/2) avg(‖v‖²)) + (2 v̄_i p̄ - avg(v_i p))`. -/
def keepDGFlux {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  let fRho := densityMean dgPBeta dgGBeta T u v * avg (fun w ↦ consVelocity w i) u v
  let fMom := fRho • avg consVelocity u v + avg p u v • EuclideanSpace.single i 1
  let fEng := fRho * internalEnergyMean dgPBeta dgGBeta T u v +
      fRho * (‖avg consVelocity u v‖ ^ 2 - (1 / 2 : ℝ) * avg (fun w ↦ ‖consVelocity w‖ ^ 2) u v) +
      (2 * avg (fun w ↦ consVelocity w i) u v * avg p u v -
        avg (fun w ↦ consVelocity w i * p w) u v)
  consVec fRho fMom fEng

/-- Density component of `keepDGFlux`. -/
@[simp, grind =]
theorem keepDGFlux_density {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) =
      densityMean dgPBeta dgGBeta T u v * avg (fun w ↦ consVelocity w i) u v := by
  rw [keepDGFlux, consDensity_consVec]

/-- Momentum component of `keepDGFlux`. -/
@[simp, grind =]
theorem keepDGFlux_momentum {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    consMomentum (keepDGFlux p dgPBeta dgGBeta T i u v) =
      consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) • avg consVelocity u v +
        avg p u v • EuclideanSpace.single i 1 := by
  rw [keepDGFlux, consMomentum_consVec, consDensity_consVec]

/-- Total-energy component of `keepDGFlux`. -/
@[simp, grind =]
theorem keepDGFlux_totalEnergy {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy (keepDGFlux p dgPBeta dgGBeta T i u v) =
      consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) *
          internalEnergyMean dgPBeta dgGBeta T u v +
        consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) *
          (‖avg consVelocity u v‖ ^ 2 - (1 / 2 : ℝ) * avg (fun w ↦ ‖consVelocity w‖ ^ 2) u v) +
        (2 * avg (fun w ↦ consVelocity w i) u v * avg p u v -
          avg (fun w ↦ consVelocity w i * p w) u v) := by
  rw [keepDGFlux, consTotalEnergy_consVec, consDensity_consVec]

/-- `keepDGFlux` unconditionally satisfies the Ranocha kinetic-energy momentum condition
(Eq. (39), `shortened_sections/fluxes.tex:86`). -/
theorem keepDGFlux_ranochaMomentumCondition {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (i : Fin d)
    (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    ranochaMomentumCondition p i (keepDGFlux p dgPBeta dgGBeta T i) u v := by
  rw [ranochaMomentumCondition_iff, keepDGFlux_momentum]

/-- Pointwise Tadmor entropy-conservation identity for `keepDGFlux`
(`shortened_sections/fluxes.tex:101-175`): if `dgPBeta` and `dgGBeta` satisfy the
discrete-gradient mean-value property for `pβ` and `gβ` between `rhoBetaOfState T u` and
`rhoBetaOfState T v` with nonzero `ρ`-components, then
`Δψ_s^i(u, v) = ⟨keepDGFlux u v, Δη(u, v)⟩`. -/
theorem entropy_tadmor_of_keepDGFlux {d : ℕ} (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2))
    (i : Fin d) {u v : EuclideanSpace ℝ (Fin (d + 2))}
    (hTu : T u ≠ 0) (hTv : T v ≠ 0)
    (hpu : p u = helmholtzPressure A (vec2 (consDensity u) (T u)))
    (hpv : p v = helmholtzPressure A (vec2 (consDensity v) (T v)))
    (hdgP : ⟪dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v),
        rhoBetaOfState T v - rhoBetaOfState T u⟫_ℝ =
      pBetaOfRhoBeta A (rhoBetaOfState T v) - pBetaOfRhoBeta A (rhoBetaOfState T u))
    (hdgG : ⟪dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v),
        rhoBetaOfState T v - rhoBetaOfState T u⟫_ℝ =
      gBetaOfRhoBeta A (rhoBetaOfState T v) - gBetaOfRhoBeta A (rhoBetaOfState T u))
    (hP0 : dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0)
    (hG0 : dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0) :
    jump (realGasEntropyResidual A T i) u v =
      ⟪keepDGFlux p dgPBeta dgGBeta T i u v, jump (realGasEntropyVar A T) u v⟫_ℝ := by
  let β : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun w ↦ (T w)⁻¹
  let v_ : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin d) := consVelocity
  let vi : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun w ↦ consVelocity w i
  let g_ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ :=
    fun w ↦ helmholtzGibbs A (vec2 (consDensity w) (T w))
  have hpβ : ∀ w, w ∈ ({u, v} : Set (EuclideanSpace ℝ (Fin (d + 2)))) →
      pBetaOfRhoBeta A (rhoBetaOfState T w) = p w * β w := by
    intro w hw
    rw [pBetaOfRhoBeta_apply, rhoBetaOfState_apply, rhoBetaToRhoT_vec2, vec2_one]
    rcases hw with rfl | rfl
    · rw [hpu, inv_inv]
    · rw [hpv, inv_inv]
  have hgβ : ∀ w, gBetaOfRhoBeta A (rhoBetaOfState T w) = g_ w * β w := fun w ↦ by
    rw [gBetaOfRhoBeta_apply, rhoBetaOfState_apply, rhoBetaToRhoT_vec2, vec2_one,
      inv_inv]
  have hpsi : jump (realGasEntropyResidual A T i) u v =
      jump (fun w ↦ vi w * p w * β w) u v := by
    rw [jump_apply, jump_apply, realGasEntropyResidual_apply, realGasEntropyResidual_apply,
      hpu, hpv]
    simp [vi, β, div_eq_mul_inv]
  have hη : jump (realGasEntropyVar A T) u v =
      consVec (jump (fun w ↦ g_ w * β w - (1 / 2 : ℝ) * ‖v_ w‖ ^ 2 * β w) u v)
        (jump (fun w ↦ β w • v_ w) u v) (-jump β u v) := by
    rw [jump_apply, realGasEntropyVar_apply, realGasEntropyVar_apply, consVec_sub]
    congr 1
    · simp only [jump_apply, g_, v_, β, div_eq_mul_inv]; ring
    · rw [jump_apply]
    · simp only [jump_apply, β]; ring
  have h_inner_flux : ⟪keepDGFlux p dgPBeta dgGBeta T i u v, jump (realGasEntropyVar A T) u v⟫_ℝ =
      consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) *
          jump (fun w ↦ g_ w * β w - (1 / 2 : ℝ) * ‖v_ w‖ ^ 2 * β w) u v +
        ⟪consMomentum (keepDGFlux p dgPBeta dgGBeta T i u v), jump (fun w ↦ β w • v_ w) u v⟫_ℝ -
        consTotalEnergy (keepDGFlux p dgPBeta dgGBeta T i u v) * jump β u v := by
    rw [hη, inner_eq_cons_components, consDensity_consVec, consMomentum_consVec,
      consTotalEnergy_consVec]; ring
  have h_mom : ⟪consMomentum (keepDGFlux p dgPBeta dgGBeta T i u v),
      jump (fun w ↦ β w • v_ w) u v⟫_ℝ =
      consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) *
          (‖avg v_ u v‖ ^ 2 * jump β u v +
            avg β u v * ⟪avg v_ u v, jump v_ u v⟫_ℝ) +
        avg p u v * jump (fun w ↦ vi w * β w) u v := by
    rw [keepDGFlux_momentum, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have h1 : ⟪avg v_ u v, jump (fun w ↦ β w • v_ w) u v⟫_ℝ =
        ‖avg v_ u v‖ ^ 2 * jump β u v + avg β u v * ⟪avg v_ u v, jump v_ u v⟫_ℝ := by
      rw [jump_apply, inner_sub_right, inner_smul_right, inner_smul_right]
      have hsub : β v * ⟪avg v_ u v, v_ v⟫_ℝ - β u * ⟪avg v_ u v, v_ u⟫_ℝ =
          (β v - β u) * ((1 / 2 : ℝ) * (⟪avg v_ u v, v_ v⟫_ℝ + ⟪avg v_ u v, v_ u⟫_ℝ)) +
            ((1 / 2 : ℝ) * (β v + β u)) * ⟪avg v_ u v, v_ v - v_ u⟫_ℝ := by
        rw [inner_sub_right]; ring
      have havg_v : (1 / 2 : ℝ) * (⟪avg v_ u v, v_ v⟫_ℝ + ⟪avg v_ u v, v_ u⟫_ℝ) =
          ‖avg v_ u v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (avg v_ u v)]
        conv_rhs => rhs; rw [avg_apply]
        rw [inner_smul_right, inner_add_right, add_comm]; ring
      rw [hsub, havg_v]
      simp only [jump_apply, avg_apply, smul_eq_mul, one_div]; ring
    have h2 : ⟪avg p u v • EuclideanSpace.single i (1 : ℝ),
        jump (fun w ↦ β w • v_ w) u v⟫_ℝ =
        avg p u v * jump (fun w ↦ vi w * β w) u v := by
      rw [real_inner_comm, inner_single_right_eq, jump_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, jump_apply]
      dsimp only [vi, v_]
      simp [mul_comm]
    rw [h1, h2]
  have h_norm_jump : jump (fun w ↦ (1 / 2 : ℝ) * ‖v_ w‖ ^ 2 * β w) u v =
      (1 / 2 : ℝ) * avg (fun w ↦ ‖v_ w‖ ^ 2) u v * jump β u v +
        avg β u v * ⟪avg v_ u v, jump v_ u v⟫_ℝ := by
    have hjn : jump (fun w ↦ (1 / 2 : ℝ) * ‖v_ w‖ ^ 2) u v = ⟪avg v_ u v, jump v_ u v⟫_ℝ := by
      rw [jump_apply, avg_apply, jump_apply, inner_smul_left, RCLike.conj_to_real,
        inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_comm (v_ u) (v_ v), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hjm := jump_mul (fun w ↦ (1 / 2 : ℝ) * ‖v_ w‖ ^ 2) β u v
    simp only [hjn] at hjm
    have heq : (fun w ↦ (1 / 2 : ℝ) * ‖v_ w‖ ^ 2 * β w) =
        fun w ↦ ((1 / 2 : ℝ) * ‖v_ w‖ ^ 2) * β w := rfl
    rw [heq, hjm]
    have havg_half : avg (fun w ↦ (1 / 2 : ℝ) * ‖v_ w‖ ^ 2) u v =
        (1 / 2 : ℝ) * avg (fun w ↦ ‖v_ w‖ ^ 2) u v := by
      simp [avg_apply, smul_eq_mul]; ring
    rw [havg_half]; ring
  have h_pβ_jump : avg p u v * jump (fun w ↦ vi w * β w) u v -
      (2 * avg vi u v * avg p u v - avg (fun w ↦ vi w * p w) u v) * jump β u v =
      jump (fun w ↦ vi w * p w * β w) u v - avg vi u v * jump (fun w ↦ p w * β w) u v := by
    simp only [jump_apply, avg_apply, smul_eq_mul]; ring
  have h_expand_p : jump (fun w ↦ p w * β w) u v =
      dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 * jump consDensity u v +
        dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 1 * jump β u v := by
    rw [jump_apply, ← hpβ v (by simp), ← hpβ u (by simp), ← hdgP,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [rhoBetaOfState_zero, rhoBetaOfState_one, jump_apply, β, mul_comm]
  have h_expand_g : jump (fun w ↦ g_ w * β w) u v =
      dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 * jump consDensity u v +
        dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 1 * jump β u v := by
    rw [jump_apply, ← hgβ v, ← hgβ u, ← hdgG,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [rhoBetaOfState_zero, rhoBetaOfState_one, jump_apply, β, mul_comm]
  have h_main_cancel : avg vi u v * jump (fun w ↦ p w * β w) u v -
      consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) * jump (fun w ↦ g_ w * β w) u v +
      consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) *
        internalEnergyMean dgPBeta dgGBeta T u v * jump β u v = 0 := by
    rw [h_expand_p, h_expand_g, keepDGFlux_density, internalEnergyMean_apply, densityMean_apply]
    field_simp [hP0, hG0]; ring
  rw [hpsi, h_inner_flux, h_mom, keepDGFlux_totalEnergy]
  have hsplit : jump (fun w ↦ g_ w * β w - (1 / 2 : ℝ) * ‖v_ w‖ ^ 2 * β w) u v =
      jump (fun w ↦ g_ w * β w) u v - jump (fun w ↦ (1 / 2 : ℝ) * ‖v_ w‖ ^ 2 * β w) u v := by
    simp only [jump_apply]; ring
  rw [hsplit, h_norm_jump]
  linear_combination -h_pβ_jump + h_main_cancel

/-- End-to-end **GEoS-KEEP theorem** (`shortened_sections/fluxes.tex:177`):
for any `C^2` Helmholtz EoS `A` on an open state set `U` with consistent temperature map `T`,
any symmetric discrete gradients `dgPBeta`, `dgGBeta` of `pβ` and `gβ` in `(ρ, β)` variables
whose `ρ`-components never vanish yield a `keepDGFlux` that is:
1. symmetric (`IsSymmetricFlux`),
2. consistent with `realGasEulerFlux p i` (`IsConsistentFlux`),
3. entropy-conserving (`Δψ_s^i = ⟨f_h^i, Δη⟩`),
4. kinetic-energy-consistent (`SatisfiesGeneralizedTadmor` for `consKineticEnergy` with work term
   `avg v_i * Δp`). -/
theorem keepDGFlux_geos_keep {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hρ : ∀ u ∈ U, consDensity u ≠ 0) (hT : ∀ u ∈ U, T u ≠ 0)
    (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    (hp : ∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u)))
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hdgP : IsSymmetricDiscreteGradientOn Z (pBetaOfRhoBeta A) dgPBeta)
    (hdgG : IsSymmetricDiscreteGradientOn Z (gBetaOfRhoBeta A) dgGBeta)
    (hP0 : ∀ u ∈ U, ∀ v ∈ U, dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0)
    (hG0 : ∀ u ∈ U, ∀ v ∈ U, dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0)
    (hdiag_nondeg : ∀ u ∈ U,
      partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0)
    (i : Fin d) :
    IsSymmetricFlux U (keepDGFlux p dgPBeta dgGBeta T i) ∧
    IsConsistentFlux U (realGasEulerFlux p i) (keepDGFlux p dgPBeta dgGBeta T i) ∧
    (∀ u ∈ U, ∀ v ∈ U,
      jump (realGasEntropyResidual A T i) u v =
        ⟪keepDGFlux p dgPBeta dgGBeta T i u v, jump (realGasEntropyVar A T) u v⟫_ℝ) ∧
    SatisfiesGeneralizedTadmor U (realGasEulerFlux p)
      (kineticEnergySecondaryStructure hU hρ
        ((contDiffOn_realGasPressure hU hTSet hA hTDiff hTmem).congr fun w hw ↦ hp w hw))
      i (keepDGFlux p dgPBeta dgGBeta T i) (kineticEnergyWorkTerm p i) := by
  have hdgP_iff := (isSymmetricDiscreteGradientOn_iff _ _ _).mp hdgP
  have hdgG_iff := (isSymmetricDiscreteGradientOn_iff _ _ _).mp hdgG
  have hsym : IsSymmetricFlux U (keepDGFlux p dgPBeta dgGBeta T i) := by
    intro u hu v hv
    have hP_sym := hdgP_iff.2 _ (hZmem u hu) _ (hZmem v hv)
    have hG_sym := hdgG_iff.2 _ (hZmem u hu) _ (hZmem v hv)
    have hρ_sym : densityMean dgPBeta dgGBeta T u v = densityMean dgPBeta dgGBeta T v u := by
      simp only [densityMean_apply, hP_sym, hG_sym]
    have he_sym : internalEnergyMean dgPBeta dgGBeta T u v =
        internalEnergyMean dgPBeta dgGBeta T v u := by
      simp only [internalEnergyMean_apply, hP_sym, hG_sym, hρ_sym]
    rw [keepDGFlux, keepDGFlux, hρ_sym, he_sym,
      avg_comm (fun w ↦ consVelocity w i) u v, avg_comm consVelocity u v, avg_comm p u v,
      avg_comm (fun w ↦ ‖consVelocity w‖ ^ 2) u v,
      avg_comm (fun w ↦ consVelocity w i * p w) u v]
  have hcons : IsConsistentFlux U (realGasEulerFlux p i) (keepDGFlux p dgPBeta dgGBeta T i) := by
    intro u hu
    have hzu : rhoBetaOfState T u ∈ Z := hZmem u hu
    have hcP : dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T u) =
        gradient (pBetaOfRhoBeta A) (rhoBetaOfState T u) := hdgP_iff.1.consistent hzu
    have hcG : dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T u) =
        gradient (gBetaOfRhoBeta A) (rhoBetaOfState T u) := hdgG_iff.1.consistent hzu
    have hρu : consDensity u ≠ 0 := hρ u hu
    have hTu : T u ≠ 0 := hT u hu
    have hτmem : vec2 (consDensity u) (T u) ∈ TSet := hTmem u hu
    have hP0_diag : dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T u) 0 =
        partialSpace 0 (pBetaOfRhoBeta A) (vec2 (consDensity u) (T u)⁻¹) := by
      rw [hcP, gradient_apply_eq_partialSpace]; rfl
    have hG0_diag : dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T u) 0 =
        partialSpace 0 (gBetaOfRhoBeta A) (vec2 (consDensity u) (T u)⁻¹) := by
      rw [hcG, gradient_apply_eq_partialSpace]; rfl
    have hP1_diag : dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T u) 1 =
        partialSpace 1 (pBetaOfRhoBeta A) (vec2 (consDensity u) (T u)⁻¹) := by
      rw [hcP, gradient_apply_eq_partialSpace]; rfl
    have hG1_diag : dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T u) 1 =
        partialSpace 1 (gBetaOfRhoBeta A) (vec2 (consDensity u) (T u)⁻¹) := by
      rw [hcG, gradient_apply_eq_partialSpace]; rfl
    have hρ_diag : densityMean dgPBeta dgGBeta T u u = consDensity u := by
      rw [densityMean_apply, hP0_diag, hG0_diag,
        partialSpace_zero_pBeta_eq_rho_mul_gBeta hTSet hA hτmem hTu,
        mul_div_cancel_right₀ _ (by simpa [rhoBetaOfState_apply] using hdiag_nondeg u hu)]
    have he_diag : internalEnergyMean dgPBeta dgGBeta T u u =
        helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) := by
      rw [internalEnergyMean_apply, hρ_diag, hP1_diag, hG1_diag,
        partialSpace_one_gBeta_sub_div_rho_eq_internalEnergy hTSet hA hτmem hρu hTu]
    rw [keepDGFlux, realGasEulerFlux_apply, hρ_diag, he_diag,
      avg_self (fun w ↦ consVelocity w i) u, avg_self consVelocity u, avg_self p u,
      avg_self (fun w ↦ ‖consVelocity w‖ ^ 2) u, avg_self (fun w ↦ consVelocity w i * p w) u]
    have hm : consDensity u * consVelocity u i = consMomentum u i := by
      rw [consVelocity_apply, mul_div_cancel₀ _ hρu]
    have hsm : (consDensity u * consVelocity u i) • consVelocity u =
        consVelocity u i • consMomentum u := by
      rw [mul_comm, mul_smul, smul_consVelocity hρu]
    have hsm' : consMomentum u i • consVelocity u = consVelocity u i • consMomentum u := by
      rw [← hm, hsm]
    rw [hm, hsm']
    congr 1
    rw [← hm, consTotalEnergy_eq_internal_add_kinetic, heq u hu,
      consKineticEnergy_eq_half_mul_norm_sq hρu]
    ring
  have htad : ∀ u ∈ U, ∀ v ∈ U,
      jump (realGasEntropyResidual A T i) u v =
        ⟪keepDGFlux p dgPBeta dgGBeta T i u v, jump (realGasEntropyVar A T) u v⟫_ℝ := by
    intro u hu v hv
    exact entropy_tadmor_of_keepDGFlux A p T dgPBeta dgGBeta i (hT u hu) (hT v hv)
      (hp u hu) (hp v hv)
      (by simpa only [jump_apply] using hdgP_iff.1.mean_value (hZmem u hu) (hZmem v hv))
      (by simpa only [jump_apply] using hdgG_iff.1.mean_value (hZmem u hu) (hZmem v hv))
      (hP0 u hu v hv) (hG0 u hu v hv)
  have hgt := satisfiesGeneralizedTadmor_kineticEnergy_of_ranochaMomentum hU hρ
    ((contDiffOn_realGasPressure hU hTSet hA hTDiff hTmem).congr fun w hw ↦ hp w hw)
    i hsym hcons (fun u _ v _ ↦ keepDGFlux_ranochaMomentumCondition p dgPBeta dgGBeta T i u v)
  exact ⟨hsym, hcons, htad, hgt⟩

/-- When `(realGasEntropy A T, realGasEntropyFlux A T)` is packaged as an `EntropyPair`,
`keepDGFlux` satisfies `SatisfiesTadmorCondition` under the same hypotheses
as `keepDGFlux_geos_keep`. -/
theorem keepDGFlux_satisfiesTadmorCondition {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {p T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hρ : ∀ u ∈ U, consDensity u ≠ 0) (hT : ∀ u ∈ U, T u ≠ 0)
    (hTDiff : ContDiffOn ℝ 1 T U)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    (hp : ∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u)))
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hdgP : IsSymmetricDiscreteGradientOn Z (pBetaOfRhoBeta A) dgPBeta)
    (hdgG : IsSymmetricDiscreteGradientOn Z (gBetaOfRhoBeta A) dgGBeta)
    (hP0 : ∀ u ∈ U, ∀ v ∈ U, dgPBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0)
    (hG0 : ∀ u ∈ U, ∀ v ∈ U, dgGBeta (rhoBetaOfState T u) (rhoBetaOfState T v) 0 ≠ 0)
    (hdiag_nondeg : ∀ u ∈ U, partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0)
    (hs_conv : StrictConvexOn ℝ U (realGasEntropy A T))
    (hs_C2 : ContDiffOn ℝ 2 (realGasEntropy A T) U)
    (i : Fin d) :
    let E : EntropyPair U (realGasEulerFlux p) := {
      s := realGasEntropy A T
      F := realGasEntropyFlux A T
      strictConvexOn_s := hs_conv
      contDiffOn_s := hs_C2
      contDiffOn_F := contDiffOn_realGasEntropyFlux hU hTSet hρ hA hTDiff hTmem
      primal_compat := realGasEntropy_primal_compat hU hTSet hA hρ hT hTDiff hTmem heq hp
    }
    SatisfiesTadmorCondition U (realGasEulerFlux p) E i (keepDGFlux p dgPBeta dgGBeta T i) := by
  dsimp only
  have hgk := keepDGFlux_geos_keep hU hTSet hA hρ hT hTDiff hTmem hZmem heq hp hdgP hdgG
    hP0 hG0 hdiag_nondeg i
  rw [satisfiesTadmorCondition_iff]
  refine ⟨hgk.1, hgk.2.1, fun u hu v hv ↦ ?_⟩
  have hAAt : ∀ w ∈ U, DifferentiableAt ℝ A (vec2 (consDensity w) (T w)) := fun w hw ↦
    (hA.differentiableOn (by norm_num)).differentiableAt (hTSet.mem_nhds (hTmem w hw))
  have hTAt : ∀ w ∈ U, DifferentiableAt ℝ T w := fun w hw ↦
    (hTDiff.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw)
  have hres : ∀ w ∈ U,
      entropyFluxPotential (realGasEntropy A T) (realGasEulerFlux p) (realGasEntropyFlux A T) i w =
        realGasEntropyResidual A T i w := fun w hw ↦ by
    rw [entropyFluxPotential_apply, ← fluxResidual_apply]
    exact realGasEntropy_fluxResidual_eq hU A p T i hw (hρ w hw) (hT w hw) (hAAt w hw)
      (hTAt w hw) heq (hp w hw)
  have hgrad : ∀ w ∈ U, gradient (realGasEntropy A T) w = realGasEntropyVar A T w := fun w hw ↦
    gradient_realGasEntropy hU A T hw (hρ w hw) (hT w hw) (hAAt w hw) (hTAt w hw) heq
  rw [jump_apply, hres u hu, hres v hv, jump_apply, hgrad u hu, hgrad v hv]
  simpa only [jump_apply] using hgk.2.2.1 u hu v hv

/-! ### 3. Section 5.2: Exact Transcritical Density-Wave Solution -/

/-- Advected 1D density-wave profile `ρ(x, t) = ρ₀(x₀ - v₀ t)`
(`shortened_sections/experiments.tex:39-43`). -/
def densityWaveProfile (ρ₀ : ℝ → ℝ) (v₀ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  ρ₀ (x 0 - v₀ * t)

/-- Evaluation formula for `densityWaveProfile`. -/
@[simp, grind =]
theorem densityWaveProfile_apply (ρ₀ : ℝ → ℝ) (v₀ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    densityWaveProfile ρ₀ v₀ x t = ρ₀ (x 0 - v₀ * t) := by rfl

/-- Exact 1D Euler state for the density wave with constant velocity `v₀`, constant pressure `p₀`,
and arbitrary EoS specific internal energy `eIsobar : ℝ → ℝ` at `p = p₀`
(`shortened_sections/experiments.tex:38-43`). -/
def densityWaveState (ρ₀ : ℝ → ℝ) (eIsobar : ℝ → ℝ) (v₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := densityWaveProfile ρ₀ v₀ x t
  consVec ρ (WithLp.toLp 2 ![ρ * v₀]) (ρ * eIsobar ρ + (1 / 2 : ℝ) * ρ * v₀ ^ 2)

/-- Evaluation formula for `densityWaveState`. -/
theorem densityWaveState_apply (ρ₀ : ℝ → ℝ) (eIsobar : ℝ → ℝ) (v₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    densityWaveState ρ₀ eIsobar v₀ x t =
      let ρ := densityWaveProfile ρ₀ v₀ x t
      consVec ρ (WithLp.toLp 2 ![ρ * v₀]) (ρ * eIsobar ρ + (1 / 2 : ℝ) * ρ * v₀ ^ 2) := by rfl

/-- Density of `densityWaveState`. -/
@[simp, grind =]
theorem densityWaveState_density (ρ₀ : ℝ → ℝ) (eIsobar : ℝ → ℝ) (v₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    consDensity (densityWaveState ρ₀ eIsobar v₀ x t) = densityWaveProfile ρ₀ v₀ x t := by
  rw [densityWaveState_apply, consDensity_consVec]

/-- Velocity of `densityWaveState` is identically `v₀` whenever `ρ₀ > 0`. -/
theorem densityWaveState_velocity (ρ₀ : ℝ → ℝ) (eIsobar : ℝ → ℝ) (v₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} {t : ℝ} (hρ : densityWaveProfile ρ₀ v₀ x t ≠ 0) :
    consVelocity (densityWaveState ρ₀ eIsobar v₀ x t) = WithLp.toLp 2 ![v₀] := by
  ext i; fin_cases i
  rw [consVelocity_apply, densityWaveState_density, densityWaveState_apply, consMomentum_consVec,
    densityWaveProfile_apply]
  exact mul_div_cancel_left₀ _ (by simpa [densityWaveProfile_apply] using hρ)

/-- Advected density wave with constant velocity `v₀` and constant pressure `p₀` is an exact
smooth solution to the 1D real-gas Euler equations for any `C^1` EoS
(`shortened_sections/experiments.tex:43`). -/
theorem densityWave_isConservationLawSolution {U : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ₀ : ℝ → ℝ} (hρ₀_C1 : ContDiff ℝ 1 ρ₀) (hρ₀_pos : ∀ s, 0 < ρ₀ s)
    {eIsobar : ℝ → ℝ} (he_C1 : ContDiffOn ℝ 1 eIsobar (Set.range ρ₀))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) (v₀ p₀ tf : ℝ) (htf : 0 < tf)
    (hU : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t ∈ Set.Icc 0 tf,
      densityWaveState ρ₀ eIsobar v₀ x t ∈ U)
    (hp : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t ∈ Set.Icc 0 tf,
      p (densityWaveState ρ₀ eIsobar v₀ x t) = p₀) :
    IsConservationLawSolution U (realGasEulerFlux p) tf
      (densityWaveState ρ₀ eIsobar v₀) := by
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun ξ ↦
    consVec (ρ₀ ξ) ((ρ₀ ξ * v₀) • EuclideanSpace.single (0 : Fin 1) 1)
      (ρ₀ ξ * eIsobar (ρ₀ ξ) + (1 / 2 : ℝ) * ρ₀ ξ * v₀ ^ 2)
  have hS_eq : ∀ ξ, S ξ =
      consVec (ρ₀ ξ) (WithLp.toLp 2 ![ρ₀ ξ * v₀])
        (ρ₀ ξ * eIsobar (ρ₀ ξ) + (1 / 2 : ℝ) * ρ₀ ξ * v₀ ^ 2) := by
    intro ξ; dsimp only [S]; congr 1; apply PiLp.ext; intro j; fin_cases j; simp
  have he_comp : ContDiff ℝ 1 (fun ξ ↦ eIsobar (ρ₀ ξ)) :=
    contDiffOn_univ.mp (he_C1.comp hρ₀_C1.contDiffOn fun s _ ↦ Set.mem_range_self s)
  have hS_C1 : ContDiff ℝ 1 S := by
    have hfun : S = fun ξ ↦
        consEquiv 1 (ρ₀ ξ,
          (ρ₀ ξ * v₀) • EuclideanSpace.single (0 : Fin 1) 1,
          ρ₀ ξ * eIsobar (ρ₀ ξ) + (1 / 2 : ℝ) * ρ₀ ξ * v₀ ^ 2) := by
      funext ξ; rw [← consVec_def]
    rw [hfun]
    refine (consEquiv 1).toContinuousLinearEquiv.contDiff.of_le le_top |>.comp ?_
    exact hρ₀_C1.prodMk (((hρ₀_C1.mul contDiff_const).smul contDiff_const).prodMk
      ((hρ₀_C1.mul he_comp).add ((contDiff_const.mul hρ₀_C1).mul contDiff_const)))
  have hξ_C1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0 - v₀ * p.2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.of_le le_top |>.comp contDiff_fst).sub
      (contDiff_const.mul contDiff_snd)
  have hcomp_eq : Function.uncurry (densityWaveState ρ₀ eIsobar v₀) =
      S ∘ fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0 - v₀ * p.2 := by
    ext ⟨x, t⟩ i; simp [Function.uncurry, densityWaveState, densityWaveProfile, hS_eq]
  rw [isConservationLawSolution_iff, isSmoothSpacetimeField_iff]
  refine ⟨⟨htf, ?_, hU⟩, ?_⟩
  · rw [hcomp_eq]
    exact (hS_C1.comp hξ_C1).contDiffOn
  · intro x t ht
    have hS_diff : DifferentiableAt ℝ S (x 0 - v₀ * t) :=
      (hS_C1.differentiable one_ne_zero) _
    have ht_deriv : HasDerivAt (fun τ ↦ densityWaveState ρ₀ eIsobar v₀ x τ)
        ((-v₀) • deriv S (x 0 - v₀ * t)) t := by
      have hlin : HasDerivAt (fun τ ↦ x 0 - v₀ * τ) (-v₀) t := by
        refine hasDerivAt_iff_hasFDerivAt.mpr
          (((hasFDerivAt_const (x 0) t).fun_sub ((hasFDerivAt_id t).const_mul v₀)).congr_fderiv
            (ContinuousLinearMap.ext fun y ↦ ?_))
        simp [smul_eq_mul]; ring
      have hc := hS_diff.hasDerivAt.scomp t hlin
      have hfun_t : S ∘ (fun τ ↦ x 0 - v₀ * τ) = fun τ ↦ densityWaveState ρ₀ eIsobar v₀ x τ :=
        funext fun τ ↦ by simp [densityWaveState, densityWaveProfile, hS_eq]
      rw [hfun_t] at hc
      exact hc
    have hpt_time : partialTimeWithin tf (fun τ ↦ densityWaveState ρ₀ eIsobar v₀ x τ) t =
        (-v₀) • deriv S (x 0 - v₀ * t) := by
      rw [partialTimeWithin_apply, ht_deriv.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc htf t (Set.Ioc_subset_Icc_self ht))]
    have hflux_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
        realGasEulerFlux p 0 (densityWaveState ρ₀ eIsobar v₀ y t) =
          v₀ • S (y 0 - v₀ * t) + consVec 0 (p₀ • EuclideanSpace.single 0 1) (v₀ * p₀) := by
      intro y
      have hρy : densityWaveProfile ρ₀ v₀ y t ≠ 0 := (hρ₀_pos _).ne'
      have hvy : consVelocity (densityWaveState ρ₀ eIsobar v₀ y t) 0 = v₀ := by
        rw [densityWaveState_velocity ρ₀ eIsobar v₀ hρy]; simp
      have hpy : p (densityWaveState ρ₀ eIsobar v₀ y t) = p₀ :=
        hp y t (Set.Ioc_subset_Icc_self ht)
      rw [realGasEulerFlux_apply, hvy, hpy, densityWaveState_apply]
      dsimp only
      rw [consMomentum_consVec, consTotalEnergy_consVec, consVec_smul, consVec_add]
      congr 1
      · simp [densityWaveProfile]; ring
      · ext j; fin_cases j; simp [densityWaveProfile]
      · simp [densityWaveProfile]; ring
    have hS_x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ S (y 0 - v₀ * t))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (deriv S (x 0 - v₀ * t))) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - v₀ * t)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) - 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fun_sub
          (hasFDerivAt_const (v₀ * t) x)
      rw [sub_zero] at hlin
      have hc := hS_diff.hasDerivAt.hasFDerivAt.comp x hlin
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun δy ↦ ?_)
      simp [ContinuousLinearMap.smulRight_apply]
    have hflux_x : HasFDerivAt
        (fun y ↦ realGasEulerFlux p 0 (densityWaveState ρ₀ eIsobar v₀ y t))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
          (v₀ • deriv S (x 0 - v₀ * t))) x := by
      have hfun : (fun y ↦ realGasEulerFlux p 0 (densityWaveState ρ₀ eIsobar v₀ y t)) =
          fun y ↦ v₀ • S (y 0 - v₀ * t) + consVec 0 (p₀ • EuclideanSpace.single 0 1) (v₀ * p₀) :=
        funext hflux_eq
      rw [hfun]
      have h1 := (hS_x.const_smul v₀).add_const
        (consVec 0 (p₀ • EuclideanSpace.single 0 1) (v₀ * p₀))
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun δy ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [smul_comm]
    rw [Fin.sum_univ_one, hpt_time, partialSpace_apply, hflux_x.fderiv]
    simp [ContinuousLinearMap.smulRight_apply]

end Papers.arxiv_2603_15112
