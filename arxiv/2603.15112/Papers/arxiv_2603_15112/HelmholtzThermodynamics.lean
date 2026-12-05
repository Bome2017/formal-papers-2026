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

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Papers.arxiv_2603_15112.Defs
public import Papers.arxiv_2603_15112.DiscreteGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Helmholtz-Energy Thermodynamics and Conservative Euler State Bridge

This module bridges conservative compressible Euler states in `EuclideanSpace ℝ (Fin (d + 2))` to
the canonical triple representation of `PaperLib.Analysis.CompressibleEuler.EntropyPair`, and
formalizes the Helmholtz-energy equation-of-state thermodynamics of `arXiv:2603.15112v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_15112.consEquiv`, `Papers.arxiv_2603_15112.consVec`,
  `Papers.arxiv_2603_15112.consDensity`, `Papers.arxiv_2603_15112.consMomentum`,
  `Papers.arxiv_2603_15112.consTotalEnergy`, `Papers.arxiv_2603_15112.consVelocity`,
  `Papers.arxiv_2603_15112.consKineticEnergy`,
  `Papers.arxiv_2603_15112.consInternalEnergyDensity`,
  `Papers.arxiv_2603_15112.consSpecificInternalEnergy`,
  `Papers.arxiv_2603_15112.hasFDerivAt_consKineticEnergy`,
  `Papers.arxiv_2603_15112.gradient_consKineticEnergy`,
  `Papers.arxiv_2603_15112.contDiffOn_consKineticEnergy`,
  `Papers.arxiv_2603_15112.hasFDerivAt_consInternalEnergyDensity`.
- `Papers.arxiv_2603_15112.helmholtzEntropy`, `Papers.arxiv_2603_15112.helmholtzPressure`,
  `Papers.arxiv_2603_15112.helmholtzInternalEnergy`,
  `Papers.arxiv_2603_15112.helmholtzGibbs`, `Papers.arxiv_2603_15112.helmholtzSoundSpeedSq`,
  `Papers.arxiv_2603_15112.helmholtz_legendre`,
  `Papers.arxiv_2603_15112.helmholtz_gibbs_eq_add_div`,
  `Papers.arxiv_2603_15112.hasFDerivAt_helmholtz`,
  `Papers.arxiv_2603_15112.helmholtzInternalEnergy_strictMono_temp`,
  `Papers.arxiv_2603_15112.helmholtzSoundSpeedSq_eq_isentropic_deriv`.
- `Papers.arxiv_2603_15112.rhoBetaToRhoT`, `Papers.arxiv_2603_15112.rhoTToRhoBeta`,
  `Papers.arxiv_2603_15112.pBetaOfRhoBeta`, `Papers.arxiv_2603_15112.gBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.specificVolumeHelmholtz`,
  `Papers.arxiv_2603_15112.contDiffOn_pBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.contDiffOn_gBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.partialSpace_zero_pBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.partialSpace_zero_gBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.partialSpace_one_pBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.partialSpace_one_gBetaOfRhoBeta`,
  `Papers.arxiv_2603_15112.partialSpace_zero_pBeta_eq_rho_mul_gBeta`,
  `Papers.arxiv_2603_15112.partialSpace_one_gBeta_sub_div_rho_eq_internalEnergy`,
  `Papers.arxiv_2603_15112.deriv_specificVolumeHelmholtz`,
  `Papers.arxiv_2603_15112.snd_deriv_specificVolumeHelmholtz`.

## Source correspondence

- `shortened_sections/fluxes.tex`: conservative variables and kinetic-energy gradient
  `\label{eq:euler}`, `\label{eq:kgrad}`.
- `shortened_appendix/thermodynamics.tex`: `\label{app:thermo}`,
  temperature uniqueness, and `\label{eq:speedofsound}`.
- `shortened_appendix/prop_prfs.tex`: `(ρ, β)` partial derivatives and specific-volume second
  derivative identities for consistency and density-mean positivity.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_15112

open CompressibleEuler
open scoped InnerProductSpace Topology

/-! ### 1. Conservative State Bridge to `CompressibleEuler.EntropyPair` -/

/-- Canonical `ℝ`-linear equivalence `(ℝ × ℝ^d × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2))`. -/
def consEquiv (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  CompressibleEuler.consToFin.trans (EuclideanSpace.equiv (Fin (d + 2)) ℝ).symm.toLinearEquiv

/-- Definitional unfolding lemma for `consEquiv`. -/
theorem consEquiv_def (d : ℕ) :
    consEquiv d = CompressibleEuler.consToFin.trans
      (EuclideanSpace.equiv (Fin (d + 2)) ℝ).symm.toLinearEquiv := by rfl

/-- Pack density `ρ`, momentum `m`, and total energy `E` into `EuclideanSpace ℝ (Fin (d + 2))`. -/
def consVec {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) := consEquiv d (ρ, m, E)

/-- Definitional unfolding lemma for `consVec`. -/
theorem consVec_def {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    consVec ρ m E = consEquiv d (ρ, m, E) := by rfl

/-- Zero-index coordinate of `consVec ρ m E`. -/
@[simp, grind =]
theorem consVec_zero_idx {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    consVec ρ m E 0 = ρ := by rw [consVec_def, consEquiv_def]; exact consToFin_zero_idx (ρ, m, E)

/-- Momentum coordinate `i.castSucc.succ` of `consVec ρ m E`. -/
@[simp, grind =]
theorem consVec_momentum_idx {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) (i : Fin d) :
    consVec ρ m E i.castSucc.succ = m i := by
  rw [consVec_def, consEquiv_def]; exact consToFin_momentum_idx (ρ, m, E) i

/-- Last-index coordinate of `consVec ρ m E`. -/
@[simp, grind =]
theorem consVec_last_idx {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    consVec ρ m E (Fin.last (d + 1)) = E := by
  rw [consVec_def, consEquiv_def]; exact consToFin_last_idx (ρ, m, E)

/-- Mass density component `ρ` of a conservative state vector `u ∈ ℝ^(d + 2)`. -/
def consDensity {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ := ((consEquiv d).symm u).1

/-- Momentum density component `m` of a conservative state vector `u ∈ ℝ^(d + 2)`. -/
def consMomentum {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin d) :=
  ((consEquiv d).symm u).2.1

/-- Total energy density component `E` of a conservative state vector `u ∈ ℝ^(d + 2)`. -/
def consTotalEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ := ((consEquiv d).symm u).2.2

/-- Definitional unfolding lemma for `consDensity`. -/
theorem consDensity_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consDensity u = ((consEquiv d).symm u).1 := by rfl

/-- Definitional unfolding lemma for `consMomentum`. -/
theorem consMomentum_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consMomentum u = ((consEquiv d).symm u).2.1 := by rfl

/-- Definitional unfolding lemma for `consTotalEnergy`. -/
theorem consTotalEnergy_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy u = ((consEquiv d).symm u).2.2 := by rfl

/-- Coordinate formula `consDensity u = u 0`. -/
theorem consDensity_eq_zero_idx {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consDensity u = u 0 := by
  rw [consDensity_def, consEquiv_def]; exact finToCons_fst (EuclideanSpace.equiv (Fin (d + 2)) ℝ u)

/-- Coordinate formula `consMomentum u i = u i.castSucc.succ`. -/
theorem consMomentum_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    consMomentum u i = u i.castSucc.succ := by
  rw [consMomentum_def, consEquiv_def]
  exact finToCons_momentum_apply (EuclideanSpace.equiv (Fin (d + 2)) ℝ u) i

/-- Coordinate formula `consTotalEnergy u = u (Fin.last (d + 1))`. -/
theorem consTotalEnergy_eq_last_idx {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy u = u (Fin.last (d + 1)) := by
  rw [consTotalEnergy_def, consEquiv_def]
  exact finToCons_energy (EuclideanSpace.equiv (Fin (d + 2)) ℝ u)

/-- Projection of `consVec` onto density. -/
@[simp, grind =]
theorem consDensity_consVec {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    consDensity (consVec ρ m E) = ρ := by
  rw [consDensity_def, consVec_def, LinearEquiv.symm_apply_apply]

/-- Projection of `consVec` onto momentum. -/
@[simp, grind =]
theorem consMomentum_consVec {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    consMomentum (consVec ρ m E) = m := by
  rw [consMomentum_def, consVec_def, LinearEquiv.symm_apply_apply]

/-- Projection of `consVec` onto total energy. -/
@[simp, grind =]
theorem consTotalEnergy_consVec {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    consTotalEnergy (consVec ρ m E) = E := by
  rw [consTotalEnergy_def, consVec_def, LinearEquiv.symm_apply_apply]

/-- Triple decomposition of `(consEquiv d).symm u`. -/
theorem consEquiv_symm_eq {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    (consEquiv d).symm u = (consDensity u, consMomentum u, consTotalEnergy u) := by rfl

/-- Reconstruction identity for conservative state vectors. -/
@[simp, grind =]
theorem consVec_eta {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consVec (consDensity u) (consMomentum u) (consTotalEnergy u) = u := by
  rw [consVec_def, ← consEquiv_symm_eq, LinearEquiv.apply_symm_apply]

/-- Additivity of `consVec`. -/
@[simp, grind =]
theorem consVec_add {d : ℕ} (ρ₁ : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (E₁ ρ₂ : ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (E₂ : ℝ) :
    consVec ρ₁ m₁ E₁ + consVec ρ₂ m₂ E₂ = consVec (ρ₁ + ρ₂) (m₁ + m₂) (E₁ + E₂) := by
  rw [consVec_def, consVec_def, consVec_def, ← map_add]; rfl

/-- Subtractivity of `consVec`. -/
@[simp, grind =]
theorem consVec_sub {d : ℕ} (ρ₁ : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (E₁ ρ₂ : ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (E₂ : ℝ) :
    consVec ρ₁ m₁ E₁ - consVec ρ₂ m₂ E₂ = consVec (ρ₁ - ρ₂) (m₁ - m₂) (E₁ - E₂) := by
  rw [consVec_def, consVec_def, consVec_def, ← map_sub]; rfl

/-- Scalar homogeneity of `consVec`. -/
@[simp, grind =]
theorem consVec_smul {d : ℕ} (c ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    c • consVec ρ m E = consVec (c * ρ) (c • m) (c * E) := by
  rw [consVec_def, consVec_def, ← map_smul]; rfl

/-- Zero vector expressed via `consVec`. -/
@[simp, grind =]
theorem consVec_zero {d : ℕ} : consVec 0 (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  rw [consVec_def]; exact map_zero (consEquiv d)

/-- Negation of `consVec`. -/
@[simp, grind =]
theorem consVec_neg {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    -consVec ρ m E = consVec (-ρ) (-m) (-E) := by
  rw [consVec_def, consVec_def, ← map_neg]; rfl

/-- Inner-product preservation under `consEquiv`. -/
theorem inner_consEquiv_eq_consInner {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    ⟪consEquiv d U, consEquiv d V⟫_ℝ = CompressibleEuler.consInner U V := by
  rw [consEquiv_def, EuclideanSpace.inner_eq_star_dotProduct]
  change (consToFin V) ⬝ᵥ (consToFin U) = consInner U V
  rw [consToFin_dotProduct, consInner_comm]

/-- Explicit inner product of two `consVec` vectors. -/
@[simp, grind =]
theorem inner_consVec {d : ℕ} (ρ₁ : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (E₁ ρ₂ : ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (E₂ : ℝ) :
    ⟪consVec ρ₁ m₁ E₁, consVec ρ₂ m₂ E₂⟫_ℝ = ρ₁ * ρ₂ + ⟪m₁, m₂⟫_ℝ + E₁ * E₂ := by
  rw [consVec_def, consVec_def, inner_consEquiv_eq_consInner, consInner_mk]

/-- Inner product of conservative state vectors expanded in `(ρ, m, E)` components. -/
theorem inner_eq_cons_components {d : ℕ} (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    ⟪u, v⟫_ℝ = consDensity u * consDensity v + ⟪consMomentum u, consMomentum v⟫_ℝ +
      consTotalEnergy u * consTotalEnergy v := by
  conv_lhs => rw [← consVec_eta u, ← consVec_eta v]
  exact inner_consVec _ _ _ _ _ _

/-- Fluid velocity `v(u) = m / ρ` via `CompressibleEuler.velocityOfCons`. -/
def consVelocity {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin d) :=
  CompressibleEuler.velocityOfCons ((consEquiv d).symm u)

/-- Definitional unfolding lemma for `consVelocity`. -/
theorem consVelocity_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consVelocity u = CompressibleEuler.velocityOfCons ((consEquiv d).symm u) := by rfl

/-- Coordinate evaluation `consVelocity u i = consMomentum u i / consDensity u`. -/
@[simp, grind =]
theorem consVelocity_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    consVelocity u i = consMomentum u i / consDensity u := by
  rw [consVelocity_def, velocityOfCons_apply, consMomentum_def, consDensity_def]

/-- Scaling representation `consVelocity u = (consDensity u)⁻¹ • consMomentum u`. -/
theorem consVelocity_eq_inv_smul {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consVelocity u = (consDensity u)⁻¹ • consMomentum u := by
  rw [consVelocity_def, velocityOfCons_def, consDensity_def, consMomentum_def]

/-- Recovery of momentum `ρ • v = m` for nonzero density `ρ ≠ 0`. -/
theorem smul_consVelocity {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) : consDensity u • consVelocity u = consMomentum u :=
  CompressibleEuler.smul_velocityOfCons hρ

/-- Kinetic energy density `k(u) = ‖m‖² / (2ρ)` via `CompressibleEuler.kineticEnergyOfCons`. -/
def consKineticEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  CompressibleEuler.kineticEnergyOfCons ((consEquiv d).symm u)

/-- Definitional unfolding lemma for `consKineticEnergy`. -/
theorem consKineticEnergy_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consKineticEnergy u = CompressibleEuler.kineticEnergyOfCons ((consEquiv d).symm u) := by rfl

/-- Component formula `consKineticEnergy u = ‖consMomentum u‖² / (2 * consDensity u)`. -/
theorem consKineticEnergy_eq_div {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consKineticEnergy u = ‖consMomentum u‖ ^ 2 / (2 * consDensity u) := by
  rw [consKineticEnergy_def, kineticEnergyOfCons_def, consMomentum_def, consDensity_def]

/-- Velocity-norm formula `k(u) = (1 / 2) * ρ * ‖v‖²` for `ρ ≠ 0`. -/
theorem consKineticEnergy_eq_half_mul_norm_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) :
    consKineticEnergy u = (1 / 2) * consDensity u * ‖consVelocity u‖ ^ 2 :=
  CompressibleEuler.kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ

/-- Volumetric internal energy `ρ e = E - k(u)` via `CompressibleEuler.internalEnergyOfCons`. -/
def consInternalEnergyDensity {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  CompressibleEuler.internalEnergyOfCons ((consEquiv d).symm u)

/-- Definitional unfolding lemma for `consInternalEnergyDensity`. -/
theorem consInternalEnergyDensity_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consInternalEnergyDensity u =
      CompressibleEuler.internalEnergyOfCons ((consEquiv d).symm u) := by rfl

/-- Decomposition `E = ρ e + k` of total energy into volumetric internal and kinetic energy. -/
theorem consTotalEnergy_eq_internal_add_kinetic {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consTotalEnergy u = consInternalEnergyDensity u + consKineticEnergy u :=
  CompressibleEuler.totalEnergy_eq_internal_add_kinetic ((consEquiv d).symm u)

/-- Specific internal energy `e(u) = (E - k(u)) / ρ`. -/
def consSpecificInternalEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  consInternalEnergyDensity u / consDensity u

/-- Evaluation formula for `consSpecificInternalEnergy`. -/
@[simp, grind =]
theorem consSpecificInternalEnergy_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    consSpecificInternalEnergy u = consInternalEnergyDensity u / consDensity u := by rfl

private def consEquivCLE (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  (consEquiv d).toContinuousLinearEquiv

private def consMomCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).comp
      (consEquivCLE d).symm.toContinuousLinearMap)

private lemma consDensity_eq_innerSL (d : ℕ) :
    (consDensity (d := d)) = innerSL ℝ (consVec 1 0 0) :=
  funext fun u ↦ by rw [innerSL_apply_apply, inner_eq_cons_components]; simp

private lemma consTotalEnergy_eq_innerSL (d : ℕ) :
    (consTotalEnergy (d := d)) = innerSL ℝ (consVec 0 0 1) :=
  funext fun u ↦ by rw [innerSL_apply_apply, inner_eq_cons_components]; simp

/-- Smoothness of `consDensity`. -/
theorem contDiff_consDensity {d : ℕ} : ContDiff ℝ ⊤ (consDensity (d := d)) := by
  rw [consDensity_eq_innerSL]; exact (innerSL ℝ (consVec (d := d) 1 0 0)).contDiff

/-- Smoothness of `consMomentum`. -/
theorem contDiff_consMomentum {d : ℕ} : ContDiff ℝ ⊤ (consMomentum (d := d)) :=
  (consMomCLM d).contDiff

/-- Smoothness of `consTotalEnergy`. -/
theorem contDiff_consTotalEnergy {d : ℕ} : ContDiff ℝ ⊤ (consTotalEnergy (d := d)) := by
  rw [consTotalEnergy_eq_innerSL]; exact (innerSL ℝ (consVec (d := d) 0 0 1)).contDiff

/-- Fréchet derivative of `consDensity`. -/
theorem hasFDerivAt_consDensity {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    HasFDerivAt consDensity (innerSL ℝ (consVec 1 0 0)) u := by
  rw [consDensity_eq_innerSL]; exact (innerSL ℝ (consVec (d := d) 1 0 0)).hasFDerivAt

/-- Fréchet derivative of `consTotalEnergy`. -/
theorem hasFDerivAt_consTotalEnergy {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    HasFDerivAt consTotalEnergy (innerSL ℝ (consVec 0 0 1)) u := by
  rw [consTotalEnergy_eq_innerSL]; exact (innerSL ℝ (consVec (d := d) 0 0 1)).hasFDerivAt

/-- Fréchet derivative of `consMomentum`. -/
theorem hasFDerivAt_consMomentum {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 2))) :
    HasFDerivAt consMomentum
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).comp
          (consEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap)) u :=
  (consMomCLM d).hasFDerivAt

/-- Fréchet derivative of `consInternalEnergyDensity` at any state with `ρ ≠ 0`. -/
theorem hasFDerivAt_consInternalEnergyDensity {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) :
    HasFDerivAt consInternalEnergyDensity
      (innerSL ℝ (consVec ((1 / 2) * ‖consVelocity u‖ ^ 2) (-consVelocity u) 1)) u := by
  have hcomp := (CompressibleEuler.hasFDerivAt_internalEnergyOfCons (U := (consEquiv d).symm u)
    hρ).comp u (consEquivCLE d).symm.hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, consInnerCLM_apply, innerSL_apply_apply]
  change consInner ((1 / 2) * ‖consVelocity u‖ ^ 2, -consVelocity u, 1) ((consEquiv d).symm δu) =
    ⟪consVec ((1 / 2) * ‖consVelocity u‖ ^ 2) (-consVelocity u) 1, δu⟫_ℝ
  rw [inner_eq_cons_components, consDensity_consVec, consMomentum_consVec, consTotalEnergy_consVec,
    consInner_def, consDensity_def, consMomentum_def, consTotalEnergy_def]

/-- Fréchet derivative of `consKineticEnergy` at any state with `ρ ≠ 0`. -/
theorem hasFDerivAt_consKineticEnergy {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) :
    HasFDerivAt consKineticEnergy
      (innerSL ℝ (consVec (-(1 / 2) * ‖consVelocity u‖ ^ 2) (consVelocity u) 0)) u := by
  have hfun : (consKineticEnergy (d := d)) =
      fun v ↦ consTotalEnergy v - consInternalEnergyDensity v :=
    funext fun v ↦ by linarith [consTotalEnergy_eq_internal_add_kinetic v]
  rw [hfun]
  refine ((hasFDerivAt_consTotalEnergy u).sub
    (hasFDerivAt_consInternalEnergyDensity hρ)).congr_fderiv (ContinuousLinearMap.ext fun δu ↦ ?_)
  simp only [FunLike.coe_sub, Pi.sub_apply, innerSL_apply_apply,
    inner_eq_cons_components, consDensity_consVec, consMomentum_consVec, consTotalEnergy_consVec,
    inner_zero_left, inner_neg_left]
  ring

/-- Euclidean gradient of kinetic energy density: `∇k(u) = (-(1/2)‖v‖², v, 0)` for `ρ ≠ 0`. -/
theorem gradient_consKineticEnergy {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) :
    gradient consKineticEnergy u =
      consVec (-(1 / 2) * ‖consVelocity u‖ ^ 2) (consVelocity u) 0 :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_consKineticEnergy hρ)).gradient

/-- `C^2` regularity of `consKineticEnergy` on `{u | consDensity u ≠ 0}`. -/
theorem contDiffOn_consKineticEnergy {d : ℕ} :
    ContDiffOn ℝ 2 (consKineticEnergy (d := d)) {u | consDensity u ≠ 0} := by
  have hfun : (consKineticEnergy (d := d)) =
      fun u ↦ ‖consMomentum u‖ ^ 2 / (2 * consDensity u) :=
    funext fun u ↦ consKineticEnergy_eq_div u
  rw [hfun]
  exact (((contDiff_norm_sq ℝ).comp contDiff_consMomentum).contDiffOn.of_le le_top).div
    ((contDiff_const.mul contDiff_consDensity).contDiffOn.of_le le_top)
    fun _ hu ↦ mul_ne_zero two_ne_zero hu

/-! ### 2. Helmholtz-Energy Thermodynamics -/

/-- Specific entropy `σ(τ) = -∂A/∂T(τ)` derived from specific Helmholtz energy `A(ρ, T)`. -/
def helmholtzEntropy (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -partialSpace 1 A τ

/-- Evaluation formula for `helmholtzEntropy`. -/
@[simp, grind =]
theorem helmholtzEntropy_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzEntropy A τ = -partialSpace 1 A τ := by rfl

/-- Thermodynamic pressure `p(τ) = ρ² ∂A/∂ρ(τ)` derived from specific Helmholtz energy `A`. -/
def helmholtzPressure (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (τ 0) ^ 2 * partialSpace 0 A τ

/-- Evaluation formula for `helmholtzPressure`. -/
@[simp, grind =]
theorem helmholtzPressure_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPressure A τ = (τ 0) ^ 2 * partialSpace 0 A τ := by rfl

/-- Specific internal energy `e(τ) = A(τ) - T ∂A/∂T(τ)` derived from `A`. -/
def helmholtzInternalEnergy (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (τ : EuclideanSpace ℝ (Fin 2)) : ℝ := A τ - τ 1 * partialSpace 1 A τ

/-- Evaluation formula for `helmholtzInternalEnergy`. -/
@[simp, grind =]
theorem helmholtzInternalEnergy_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzInternalEnergy A τ = A τ - τ 1 * partialSpace 1 A τ := by rfl

/-- Specific Gibbs energy `g(τ) = A(τ) + ρ ∂A/∂ρ(τ)` derived from `A`. -/
def helmholtzGibbs (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A τ + τ 0 * partialSpace 0 A τ

/-- Evaluation formula for `helmholtzGibbs`. -/
@[simp, grind =]
theorem helmholtzGibbs_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzGibbs A τ = A τ + τ 0 * partialSpace 0 A τ := by rfl

/-- Squared speed of sound `c²(τ)` expressed via first and second partial derivatives of `A`. -/
def helmholtzSoundSpeedSq (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (τ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * τ 0 * partialSpace 0 A τ + (τ 0) ^ 2 * partialSpace 0 (partialSpace 0 A) τ -
    (τ 0 * partialSpace 1 (partialSpace 0 A) τ) ^ 2 / partialSpace 1 (partialSpace 1 A) τ

/-- Evaluation formula for `helmholtzSoundSpeedSq`. -/
@[simp, grind =]
theorem helmholtzSoundSpeedSq_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    (τ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzSoundSpeedSq A τ =
      2 * τ 0 * partialSpace 0 A τ + (τ 0) ^ 2 * partialSpace 0 (partialSpace 0 A) τ -
        (τ 0 * partialSpace 1 (partialSpace 0 A) τ) ^ 2 /
          partialSpace 1 (partialSpace 1 A) τ := by rfl

/-- Legendre transformation identity `A(τ) = e(τ) - T σ(τ)`. -/
theorem helmholtz_legendre (A : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : EuclideanSpace ℝ (Fin 2)) :
    A τ = helmholtzInternalEnergy A τ - τ 1 * helmholtzEntropy A τ := by
  simp only [helmholtzInternalEnergy_apply, helmholtzEntropy_apply]; ring

/-- Gibbs energy relation `g(τ) = A(τ) + p(τ) / ρ` for `ρ ≠ 0`. -/
theorem helmholtz_gibbs_eq_add_div (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    {τ : EuclideanSpace ℝ (Fin 2)} (hρ : τ 0 ≠ 0) :
    helmholtzGibbs A τ = A τ + helmholtzPressure A τ / τ 0 := by
  rw [helmholtzGibbs_apply, helmholtzPressure_apply, pow_two, mul_assoc, mul_div_cancel_left₀ _ hρ]

/-- Expanded Gibbs energy relation `g(τ) = e(τ) + p(τ) / ρ - T σ(τ)` for `ρ ≠ 0`. -/
theorem helmholtz_gibbs_eq_internal_add_pressure_div_sub (A : EuclideanSpace ℝ (Fin 2) → ℝ)
    {τ : EuclideanSpace ℝ (Fin 2)} (hρ : τ 0 ≠ 0) :
    helmholtzGibbs A τ =
      helmholtzInternalEnergy A τ + helmholtzPressure A τ / τ 0 - τ 1 * helmholtzEntropy A τ := by
  rw [helmholtz_gibbs_eq_add_div A hρ, helmholtz_legendre A τ]; ring

private lemma vec2_eq_smul_single (x y : ℝ) :
    vec2 x y = x • EuclideanSpace.single (0 : Fin 2) 1 +
      y • EuclideanSpace.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp

private lemma hasDerivAt_vec2 {x y : ℝ → ℝ} {x' y' t₀ : ℝ}
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t ↦ vec2 (x t) (y t)) (vec2 x' y') t₀ := by
  have hfun : (fun t ↦ vec2 (x t) (y t)) =
      fun t ↦ x t • EuclideanSpace.single (0 : Fin 2) 1 +
        y t • EuclideanSpace.single (1 : Fin 2) 1 := funext fun t ↦ vec2_eq_smul_single (x t) (y t)
  rw [hfun, vec2_eq_smul_single x' y']
  exact (hx.smul_const _).fun_add (hy.smul_const _)

private lemma fderiv_vec2_apply {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (τ dτ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ g τ dτ = partialSpace 0 g τ * dτ 0 + partialSpace 1 g τ * dτ 1 := by
  conv_lhs => rw [← vec2_eta dτ, vec2_eq_smul_single]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← partialSpace_apply,
    ← partialSpace_apply]; ring

private lemma hasDerivAt_comp_vec2 {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x y : ℝ → ℝ} {x' y' t₀ : ℝ} (hg : DifferentiableAt ℝ g (vec2 (x t₀) (y t₀)))
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t ↦ g (vec2 (x t) (y t)))
      (partialSpace 0 g (vec2 (x t₀) (y t₀)) * x' +
        partialSpace 1 g (vec2 (x t₀) (y t₀)) * y') t₀ := by
  have hc := hg.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_vec2 hx hy)
  rwa [fderiv_vec2_apply, vec2_zero, vec2_one] at hc

private lemma contDiffAt_partialSpace_of_contDiffAt {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ : EuclideanSpace ℝ (Fin 2)} (hA : ContDiffAt ℝ 2 A τ) (i : Fin 2) :
    ContDiffAt ℝ 1 (partialSpace i A) τ := by
  have hfun : partialSpace i A =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ A :=
    funext fun x ↦ partialSpace_apply i A x
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp
    τ (hA.fderiv_right (m := 1) (by norm_num))

/-- Schwarz symmetry of mixed second partial derivatives on an open set where `A` is `C^2`. -/
theorem partialSpace_comm_of_contDiffOn {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {τ : EuclideanSpace ℝ (Fin 2)} (hτ : τ ∈ TSet) (i j : Fin 2) :
    partialSpace i (partialSpace j A) τ = partialSpace j (partialSpace i A) τ := by
  have hAt : ContDiffAt ℝ 2 A τ := hA.contDiffAt (hOpen.mem_nhds hτ)
  have hf : DifferentiableAt ℝ (fderiv ℝ A) τ :=
    (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval : ∀ a b : Fin 2, partialSpace a (partialSpace b A) τ =
      fderiv ℝ (fderiv ℝ A) τ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    let L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))
    have hfun : partialSpace b A = L ∘ fderiv ℝ A := funext fun x ↦ partialSpace_apply b A x
    have hcomp : HasFDerivAt (partialSpace b A) (L.comp (fderiv ℝ (fderiv ℝ A) τ)) τ := by
      rw [hfun]; exact L.hasFDerivAt.comp τ hf.hasFDerivAt
    rw [partialSpace_apply, hcomp.fderiv]; rfl
  rw [heval i j, heval j i, (hAt.isSymmSndFDerivAt (by simp)).eq]

/-- Differential of Helmholtz energy:
`dA(τ)(dτ) = (p(τ) / ρ²) dτ₀ - σ(τ) dτ₁` for differentiable `A` and `ρ ≠ 0`. -/
theorem hasFDerivAt_helmholtz {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ : EuclideanSpace ℝ (Fin 2)} (hA : DifferentiableAt ℝ A τ) (hρ : τ 0 ≠ 0) :
    HasFDerivAt A
      (innerSL ℝ (vec2 (helmholtzPressure A τ / (τ 0) ^ 2) (-helmholtzEntropy A τ))) τ := by
  refine hA.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun dτ ↦ ?_)
  rw [fderiv_vec2_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [star_trivial, vec2_zero, vec2_one, helmholtzPressure_apply, helmholtzEntropy_apply]
  field_simp [hρ]

/-- Evaluation form of the Helmholtz energy differential. -/
theorem fderiv_helmholtz_apply {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {τ : EuclideanSpace ℝ (Fin 2)} (hA : DifferentiableAt ℝ A τ) (hρ : τ 0 ≠ 0)
    (dτ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ A τ dτ =
      (helmholtzPressure A τ / (τ 0) ^ 2) * dτ 0 - helmholtzEntropy A τ * dτ 1 := by
  rw [(hasFDerivAt_helmholtz hA hρ).fderiv, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, vec2_zero, vec2_one]; ring

/-- Strict monotonicity of `T ↦ e(ρ, T)` on an open convex temperature interval `I_T` when
`∂e/∂T > 0` throughout `I_T`. -/
theorem helmholtzInternalEnergy_strictMono_temp {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_T : Set ℝ} (hOpen : IsOpen I_T) (hConv : Convex ℝ I_T) (ρ : ℝ)
    (hdiff : ∀ T ∈ I_T, DifferentiableAt ℝ (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) T ∧
      0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) T) :
    StrictMonoOn (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) I_T :=
  strictMonoOn_of_deriv_pos hConv (fun T hT ↦ (hdiff T hT).1.continuousAt.continuousWithinAt)
    fun T hT ↦ (hdiff T (hOpen.interior_eq ▸ hT)).2

/-- Injectivity of `T ↦ e(ρ, T)` on an open convex temperature interval `I_T` under `∂e/∂T > 0`. -/
theorem helmholtzInternalEnergy_injOn_temp {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_T : Set ℝ} (hOpen : IsOpen I_T) (hConv : Convex ℝ I_T) (ρ : ℝ)
    (hdiff : ∀ T ∈ I_T, DifferentiableAt ℝ (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) T ∧
      0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) T) :
    Set.InjOn (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) I_T :=
  (helmholtzInternalEnergy_strictMono_temp hOpen hConv ρ hdiff).injOn

/-- Uniqueness of `T ∈ I_T` solving `E - k = ρ * e(ρ, T)` for `ρ ≠ 0` when `∂e/∂T > 0`. -/
theorem helmholtzInternalEnergy_temp_unique {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_T : Set ℝ} (hOpen : IsOpen I_T) (hConv : Convex ℝ I_T) {ρ E k T₁ T₂ : ℝ}
    (hρ : ρ ≠ 0) (hT₁ : T₁ ∈ I_T) (hT₂ : T₂ ∈ I_T)
    (hdiff : ∀ T ∈ I_T, DifferentiableAt ℝ (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) T ∧
      0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 ρ t)) T)
    (h₁ : E - k = ρ * helmholtzInternalEnergy A (vec2 ρ T₁))
    (h₂ : E - k = ρ * helmholtzInternalEnergy A (vec2 ρ T₂)) : T₁ = T₂ :=
  helmholtzInternalEnergy_injOn_temp hOpen hConv ρ hdiff hT₁ hT₂
    (mul_left_cancel₀ hρ (h₁.symm.trans h₂))

/-- Isentropic density derivative of pressure equals `helmholtzSoundSpeedSq`. -/
theorem helmholtzSoundSpeedSq_eq_isentropic_deriv
    {TSet : Set (EuclideanSpace ℝ (Fin 2))} (hOpen : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {Tfun : ℝ → ℝ} {ρ₀ : ℝ} (hmem : vec2 ρ₀ (Tfun ρ₀) ∈ TSet)
    (hTdiff : DifferentiableAt ℝ Tfun ρ₀)
    (hisentropic : deriv (fun ρ ↦ helmholtzEntropy A (vec2 ρ (Tfun ρ))) ρ₀ = 0)
    (hATT : partialSpace 1 (partialSpace 1 A) (vec2 ρ₀ (Tfun ρ₀)) ≠ 0) :
    deriv (fun ρ ↦ helmholtzPressure A (vec2 ρ (Tfun ρ))) ρ₀ =
      helmholtzSoundSpeedSq A (vec2 ρ₀ (Tfun ρ₀)) := by
  let τ₀ := vec2 ρ₀ (Tfun ρ₀)
  have hAt : ContDiffAt ℝ 2 A τ₀ := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hdiff0 : DifferentiableAt ℝ (partialSpace 0 A) τ₀ :=
    (contDiffAt_partialSpace_of_contDiffAt hAt 0).differentiableAt one_ne_zero
  have hdiff1 : DifferentiableAt ℝ (partialSpace 1 A) τ₀ :=
    (contDiffAt_partialSpace_of_contDiffAt hAt 1).differentiableAt one_ne_zero
  have hdσ : HasDerivAt (fun ρ ↦ helmholtzEntropy A (vec2 ρ (Tfun ρ)))
      (-(partialSpace 0 (partialSpace 1 A) τ₀ * 1 +
        partialSpace 1 (partialSpace 1 A) τ₀ * deriv Tfun ρ₀)) ρ₀ :=
    (hasDerivAt_comp_vec2 hdiff1 (hasDerivAt_id' ρ₀) hTdiff.hasDerivAt).fun_neg
  have hT' : deriv Tfun ρ₀ =
      -partialSpace 1 (partialSpace 0 A) τ₀ / partialSpace 1 (partialSpace 1 A) τ₀ := by
    have hzero := hdσ.deriv.symm.trans hisentropic
    rw [partialSpace_comm_of_contDiffOn hOpen hA hmem 0 1, mul_one] at hzero
    rw [eq_div_iff hATT]; linarith
  have hdp : HasDerivAt (fun ρ ↦ helmholtzPressure A (vec2 ρ (Tfun ρ)))
      ((2 * ρ₀ ^ (2 - 1) * 1) * partialSpace 0 A τ₀ +
        ρ₀ ^ 2 * (partialSpace 0 (partialSpace 0 A) τ₀ * 1 +
          partialSpace 1 (partialSpace 0 A) τ₀ * deriv Tfun ρ₀)) ρ₀ := by
    have hfun : (fun ρ ↦ helmholtzPressure A (vec2 ρ (Tfun ρ))) =
        fun ρ ↦ ρ ^ 2 * partialSpace 0 A (vec2 ρ (Tfun ρ)) :=
      funext fun ρ ↦ by rw [helmholtzPressure_apply, vec2_zero]
    rw [hfun]
    exact ((hasDerivAt_id' ρ₀).fun_pow 2).fun_mul
      (hasDerivAt_comp_vec2 hdiff0 (hasDerivAt_id' ρ₀) hTdiff.hasDerivAt)
  rw [hdp.deriv, hT', helmholtzSoundSpeedSq_apply]
  simp only [τ₀, vec2_zero]
  field_simp [hATT]; ring

/-! ### 3. `(ρ, β)` Variables, Partial Derivatives, and Specific-Volume Second Derivatives -/

/-- Coordinate map `(ρ, β) ↦ (ρ, β⁻¹)` from density and inverse temperature to `(ρ, T)`. -/
def rhoBetaToRhoT (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := vec2 (z 0) (z 1)⁻¹

/-- Definitional unfolding lemma for `rhoBetaToRhoT`. -/
theorem rhoBetaToRhoT_def (z : EuclideanSpace ℝ (Fin 2)) :
    rhoBetaToRhoT z = vec2 (z 0) (z 1)⁻¹ := by rfl

/-- Coordinate map `(ρ, T) ↦ (ρ, T⁻¹)` from density and temperature to `(ρ, β)`. -/
def rhoTToRhoBeta (τ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := vec2 (τ 0) (τ 1)⁻¹

/-- Definitional unfolding lemma for `rhoTToRhoBeta`. -/
theorem rhoTToRhoBeta_def (τ : EuclideanSpace ℝ (Fin 2)) :
    rhoTToRhoBeta τ = vec2 (τ 0) (τ 1)⁻¹ := by rfl

/-- First coordinate of `rhoBetaToRhoT z`. -/
@[simp, grind =]
theorem rhoBetaToRhoT_zero (z : EuclideanSpace ℝ (Fin 2)) : rhoBetaToRhoT z 0 = z 0 := by
  rw [rhoBetaToRhoT_def, vec2_zero]

/-- Second coordinate of `rhoBetaToRhoT z`. -/
@[simp, grind =]
theorem rhoBetaToRhoT_one (z : EuclideanSpace ℝ (Fin 2)) : rhoBetaToRhoT z 1 = (z 1)⁻¹ := by
  rw [rhoBetaToRhoT_def, vec2_one]

/-- Evaluation of `rhoBetaToRhoT` on `vec2 ρ β`. -/
@[simp, grind =]
theorem rhoBetaToRhoT_vec2 (ρ β : ℝ) : rhoBetaToRhoT (vec2 ρ β) = vec2 ρ β⁻¹ := by
  rw [rhoBetaToRhoT_def, vec2_zero, vec2_one]

/-- First coordinate of `rhoTToRhoBeta τ`. -/
@[simp, grind =]
theorem rhoTToRhoBeta_zero (τ : EuclideanSpace ℝ (Fin 2)) : rhoTToRhoBeta τ 0 = τ 0 := by
  rw [rhoTToRhoBeta_def, vec2_zero]

/-- Second coordinate of `rhoTToRhoBeta τ`. -/
@[simp, grind =]
theorem rhoTToRhoBeta_one (τ : EuclideanSpace ℝ (Fin 2)) : rhoTToRhoBeta τ 1 = (τ 1)⁻¹ := by
  rw [rhoTToRhoBeta_def, vec2_one]

/-- Evaluation of `rhoTToRhoBeta` on `vec2 ρ T`. -/
@[simp, grind =]
theorem rhoTToRhoBeta_vec2 (ρ T : ℝ) : rhoTToRhoBeta (vec2 ρ T) = vec2 ρ T⁻¹ := by
  rw [rhoTToRhoBeta_def, vec2_zero, vec2_one]

/-- Left inverse identity `rhoBetaToRhoT (rhoTToRhoBeta τ) = τ`. -/
@[simp, grind =]
theorem rhoBetaToRhoT_rhoTToRhoBeta (τ : EuclideanSpace ℝ (Fin 2)) :
    rhoBetaToRhoT (rhoTToRhoBeta τ) = τ := by ext i; fin_cases i <;> simp

/-- Right inverse identity `rhoTToRhoBeta (rhoBetaToRhoT z) = z`. -/
@[simp, grind =]
theorem rhoTToRhoBeta_rhoBetaToRhoT (z : EuclideanSpace ℝ (Fin 2)) :
    rhoTToRhoBeta (rhoBetaToRhoT z) = z := by ext i; fin_cases i <;> simp

/-- Scaled pressure `p(ρ, β⁻¹) * β` as a function of `(ρ, β)`. -/
def pBetaOfRhoBeta (A : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  helmholtzPressure A (rhoBetaToRhoT z) * z 1

/-- Evaluation formula for `pBetaOfRhoBeta`. -/
@[simp, grind =]
theorem pBetaOfRhoBeta_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    pBetaOfRhoBeta A z = helmholtzPressure A (rhoBetaToRhoT z) * z 1 := by rfl

/-- Scaled Gibbs energy `g(ρ, β⁻¹) * β` as a function of `(ρ, β)`. -/
def gBetaOfRhoBeta (A : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  helmholtzGibbs A (rhoBetaToRhoT z) * z 1

/-- Evaluation formula for `gBetaOfRhoBeta`. -/
@[simp, grind =]
theorem gBetaOfRhoBeta_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    gBetaOfRhoBeta A z = helmholtzGibbs A (rhoBetaToRhoT z) * z 1 := by rfl

/-- Helmholtz energy as a function of specific volume `v = 1 / ρ` at fixed temperature `T`. -/
def specificVolumeHelmholtz (A : EuclideanSpace ℝ (Fin 2) → ℝ) (T v : ℝ) : ℝ := A (vec2 v⁻¹ T)

/-- Evaluation formula for `specificVolumeHelmholtz`. -/
@[simp, grind =]
theorem specificVolumeHelmholtz_apply (A : EuclideanSpace ℝ (Fin 2) → ℝ) (T v : ℝ) :
    specificVolumeHelmholtz A T v = A (vec2 v⁻¹ T) := by rfl

private lemma contDiffAt_rhoBetaToRhoT {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) :
    ContDiffAt ℝ 1 rhoBetaToRhoT z := by
  have hfun : rhoBetaToRhoT = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w) • EuclideanSpace.single (0 : Fin 2) 1 +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w)⁻¹ • EuclideanSpace.single (1 : Fin 2) 1 :=
    funext fun w ↦ vec2_eq_smul_single (w 0) (w 1)⁻¹
  rw [hfun]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.of_le le_top).smul
    contDiffAt_const).add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.of_le le_top).inv hz).smul
      contDiffAt_const)

private lemma contDiffAt_pBetaOfRhoBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) (hmem : rhoBetaToRhoT z ∈ TSet) :
    ContDiffAt ℝ 1 (pBetaOfRhoBeta A) z := by
  have hAt : ContDiffAt ℝ 2 A (rhoBetaToRhoT z) := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hp : ContDiffAt ℝ 1 (helmholtzPressure A) (rhoBetaToRhoT z) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.of_le le_top).pow 2).mul
      (contDiffAt_partialSpace_of_contDiffAt hAt 0)
  exact (hp.comp z (contDiffAt_rhoBetaToRhoT hz)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.of_le le_top)

private lemma contDiffAt_gBetaOfRhoBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 ≠ 0) (hmem : rhoBetaToRhoT z ∈ TSet) :
    ContDiffAt ℝ 1 (gBetaOfRhoBeta A) z := by
  have hAt : ContDiffAt ℝ 2 A (rhoBetaToRhoT z) := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hg : ContDiffAt ℝ 1 (helmholtzGibbs A) (rhoBetaToRhoT z) :=
    (hAt.of_le (by norm_num)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.of_le le_top).mul
        (contDiffAt_partialSpace_of_contDiffAt hAt 0))
  exact (hg.comp z (contDiffAt_rhoBetaToRhoT hz)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.of_le le_top)

/-- `C^1` regularity of `pBetaOfRhoBeta A` on any set `Z` mapped into an open `C^2` domain of `A`
with nonzero inverse temperature. -/
theorem contDiffOn_pBetaOfRhoBeta {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (hZ : ∀ z ∈ Z, z 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet) :
    ContDiffOn ℝ 1 (pBetaOfRhoBeta A) Z := fun z hz ↦
  (contDiffAt_pBetaOfRhoBeta hOpen hA (hZ z hz).1 (hZ z hz).2).contDiffWithinAt

/-- `C^1` regularity of `gBetaOfRhoBeta A` on any set `Z` mapped into an open `C^2` domain of `A`
with nonzero inverse temperature. -/
theorem contDiffOn_gBetaOfRhoBeta {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (hZ : ∀ z ∈ Z, z 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet) :
    ContDiffOn ℝ 1 (gBetaOfRhoBeta A) Z := fun z hz ↦
  (contDiffAt_gBetaOfRhoBeta hOpen hA (hZ z hz).1 (hZ z hz).2).contDiffWithinAt

private lemma partialSpace_zero_eq_of_hasDerivAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x y v : ℝ} (hg : DifferentiableAt ℝ g (vec2 x y))
    (hd : HasDerivAt (fun r ↦ g (vec2 r y)) v x) : partialSpace 0 g (vec2 x y) = v := by
  have h1 := hasDerivAt_comp_vec2 hg (hasDerivAt_id' x) (hasDerivAt_const x y)
  simp only [mul_one, mul_zero, add_zero] at h1; exact h1.unique hd

private lemma partialSpace_one_eq_of_hasDerivAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x y v : ℝ} (hg : DifferentiableAt ℝ g (vec2 x y))
    (hd : HasDerivAt (fun b ↦ g (vec2 x b)) v y) : partialSpace 1 g (vec2 x y) = v := by
  have h1 := hasDerivAt_comp_vec2 hg (hasDerivAt_const y x) (hasDerivAt_id' y)
  simp only [mul_zero, zero_add, mul_one] at h1; exact h1.unique hd

/-- Exact `ρ`-partial derivative of `pβ` in `(ρ, β)` variables. -/
theorem partialSpace_zero_pBetaOfRhoBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hT : T ≠ 0) :
    partialSpace 0 (pBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      (2 * ρ * partialSpace 0 A (vec2 ρ T) +
        ρ ^ 2 * partialSpace 0 (partialSpace 0 A) (vec2 ρ T)) / T := by
  have hAt : ContDiffAt ℝ 2 A (vec2 ρ T) := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hdiff0 := (contDiffAt_partialSpace_of_contDiffAt hAt 0).differentiableAt one_ne_zero
  have hdiffP := (contDiffAt_pBetaOfRhoBeta hOpen hA (z := vec2 ρ T⁻¹)
    (by simpa only [vec2_one] using inv_ne_zero hT)
    (by simpa [rhoBetaToRhoT_vec2, inv_inv] using hmem)).differentiableAt one_ne_zero
  have hfun : (fun r ↦ pBetaOfRhoBeta A (vec2 r T⁻¹)) =
      fun r ↦ (r ^ 2 * partialSpace 0 A (vec2 r T)) * T⁻¹ :=
    funext fun r ↦ by simp [pBetaOfRhoBeta_apply, helmholtzPressure_apply]
  have hd := (((hasDerivAt_id' ρ).fun_pow 2).fun_mul
    (hasDerivAt_comp_vec2 hdiff0 (hasDerivAt_id' ρ) (hasDerivAt_const ρ T))).mul_const T⁻¹
  rw [← hfun] at hd
  rw [partialSpace_zero_eq_of_hasDerivAt hdiffP hd]; ring

/-- Exact `ρ`-partial derivative of `gβ` in `(ρ, β)` variables. -/
theorem partialSpace_zero_gBetaOfRhoBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hT : T ≠ 0) :
    partialSpace 0 (gBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      (2 * partialSpace 0 A (vec2 ρ T) +
        ρ * partialSpace 0 (partialSpace 0 A) (vec2 ρ T)) / T := by
  have hAt : ContDiffAt ℝ 2 A (vec2 ρ T) := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hdiffA := hAt.differentiableAt (by norm_num)
  have hdiff0 := (contDiffAt_partialSpace_of_contDiffAt hAt 0).differentiableAt one_ne_zero
  have hdiffG := (contDiffAt_gBetaOfRhoBeta hOpen hA (z := vec2 ρ T⁻¹)
    (by simpa only [vec2_one] using inv_ne_zero hT)
    (by simpa [rhoBetaToRhoT_vec2, inv_inv] using hmem)).differentiableAt one_ne_zero
  have hfun : (fun r ↦ gBetaOfRhoBeta A (vec2 r T⁻¹)) =
      fun r ↦ (A (vec2 r T) + r * partialSpace 0 A (vec2 r T)) * T⁻¹ :=
    funext fun r ↦ by simp [gBetaOfRhoBeta_apply, helmholtzGibbs_apply]
  have hd := ((hasDerivAt_comp_vec2 hdiffA (hasDerivAt_id' ρ) (hasDerivAt_const ρ T)).fun_add
    ((hasDerivAt_id' ρ).fun_mul
      (hasDerivAt_comp_vec2 hdiff0 (hasDerivAt_id' ρ) (hasDerivAt_const ρ T)))).mul_const T⁻¹
  rw [← hfun] at hd
  rw [partialSpace_zero_eq_of_hasDerivAt hdiffG hd]; ring

/-- Exact `β`-partial derivative of `pβ` in `(ρ, β)` variables. -/
theorem partialSpace_one_pBetaOfRhoBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hT : T ≠ 0) :
    partialSpace 1 (pBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      ρ ^ 2 * partialSpace 0 A (vec2 ρ T) -
        ρ ^ 2 * T * partialSpace 1 (partialSpace 0 A) (vec2 ρ T) := by
  have hAt : ContDiffAt ℝ 2 A (vec2 ρ T) := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hdiff0 := (contDiffAt_partialSpace_of_contDiffAt hAt 0).differentiableAt one_ne_zero
  have hdiffP := (contDiffAt_pBetaOfRhoBeta hOpen hA (z := vec2 ρ T⁻¹)
    (by simpa only [vec2_one] using inv_ne_zero hT)
    (by simpa [rhoBetaToRhoT_vec2, inv_inv] using hmem)).differentiableAt one_ne_zero
  have hfun : (fun b ↦ pBetaOfRhoBeta A (vec2 ρ b)) =
      fun b ↦ (ρ ^ 2 * partialSpace 0 A (vec2 ρ b⁻¹)) * b :=
    funext fun b ↦ by simp [pBetaOfRhoBeta_apply, helmholtzPressure_apply]
  have hA0 := hasDerivAt_comp_vec2 (x := fun _ ↦ ρ) (y := fun b ↦ b⁻¹)
    (by simpa [inv_inv] using hdiff0) (hasDerivAt_const T⁻¹ ρ) (hasDerivAt_inv (inv_ne_zero hT))
  have hd := (hA0.const_mul (ρ ^ 2)).fun_mul (hasDerivAt_id' T⁻¹)
  rw [← hfun] at hd
  rw [partialSpace_one_eq_of_hasDerivAt hdiffP hd]; simp only [inv_inv]
  field_simp [hT]; ring

/-- Exact `β`-partial derivative of `gβ` in `(ρ, β)` variables. -/
theorem partialSpace_one_gBetaOfRhoBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hT : T ≠ 0) :
    partialSpace 1 (gBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      A (vec2 ρ T) - T * partialSpace 1 A (vec2 ρ T) +
        ρ * partialSpace 0 A (vec2 ρ T) -
        ρ * T * partialSpace 1 (partialSpace 0 A) (vec2 ρ T) := by
  have hAt : ContDiffAt ℝ 2 A (vec2 ρ T) := hA.contDiffAt (hOpen.mem_nhds hmem)
  have hdiffA := hAt.differentiableAt (by norm_num)
  have hdiff0 := (contDiffAt_partialSpace_of_contDiffAt hAt 0).differentiableAt one_ne_zero
  have hdiffG := (contDiffAt_gBetaOfRhoBeta hOpen hA (z := vec2 ρ T⁻¹)
    (by simpa only [vec2_one] using inv_ne_zero hT)
    (by simpa [rhoBetaToRhoT_vec2, inv_inv] using hmem)).differentiableAt one_ne_zero
  have hfun : (fun b ↦ gBetaOfRhoBeta A (vec2 ρ b)) =
      fun b ↦ (A (vec2 ρ b⁻¹) + ρ * partialSpace 0 A (vec2 ρ b⁻¹)) * b :=
    funext fun b ↦ by simp [gBetaOfRhoBeta_apply, helmholtzGibbs_apply]
  have hinv := hasDerivAt_inv (inv_ne_zero hT)
  have hA1 := hasDerivAt_comp_vec2 (x := fun _ ↦ ρ) (y := fun b ↦ b⁻¹)
    (by simpa [inv_inv] using hdiffA) (hasDerivAt_const T⁻¹ ρ) hinv
  have hA0 := hasDerivAt_comp_vec2 (x := fun _ ↦ ρ) (y := fun b ↦ b⁻¹)
    (by simpa [inv_inv] using hdiff0) (hasDerivAt_const T⁻¹ ρ) hinv
  have hd := (hA1.fun_add (hA0.const_mul ρ)).fun_mul (hasDerivAt_id' T⁻¹)
  rw [← hfun] at hd
  rw [partialSpace_one_eq_of_hasDerivAt hdiffG hd]; simp only [inv_inv]
  field_simp [hT]; ring

/-- Consistency ratio identity `∂_ρ(pβ) = ρ * ∂_ρ(gβ)`. -/
theorem partialSpace_zero_pBeta_eq_rho_mul_gBeta {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hT : T ≠ 0) :
    partialSpace 0 (pBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      ρ * partialSpace 0 (gBetaOfRhoBeta A) (vec2 ρ T⁻¹) := by
  rw [partialSpace_zero_pBetaOfRhoBeta hOpen hA hmem hT,
    partialSpace_zero_gBetaOfRhoBeta hOpen hA hmem hT]; ring

/-- Consistency identity `∂_β(gβ) - ∂_β(pβ) / ρ = e(ρ, T)`. -/
theorem partialSpace_one_gBeta_sub_div_rho_eq_internalEnergy
    {TSet : Set (EuclideanSpace ℝ (Fin 2))} (hOpen : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : ρ ≠ 0) (hT : T ≠ 0) :
    partialSpace 1 (gBetaOfRhoBeta A) (vec2 ρ T⁻¹) -
      partialSpace 1 (pBetaOfRhoBeta A) (vec2 ρ T⁻¹) / ρ =
      helmholtzInternalEnergy A (vec2 ρ T) := by
  rw [partialSpace_one_gBetaOfRhoBeta hOpen hA hmem hT,
    partialSpace_one_pBetaOfRhoBeta hOpen hA hmem hT, helmholtzInternalEnergy_apply, vec2_one]
  have hdiv : (ρ ^ 2 * partialSpace 0 A (vec2 ρ T) -
        ρ ^ 2 * T * partialSpace 1 (partialSpace 0 A) (vec2 ρ T)) / ρ =
      ρ * partialSpace 0 A (vec2 ρ T) - ρ * T * partialSpace 1 (partialSpace 0 A) (vec2 ρ T) := by
    rw [div_eq_iff hρ]; ring
  rw [hdiv]; ring

/-- First derivative of specific-volume Helmholtz energy: `∂A/∂(1/ρ) = -p(ρ, T)`. -/
theorem deriv_specificVolumeHelmholtz {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : ρ ≠ 0) :
    deriv (specificVolumeHelmholtz A T) ρ⁻¹ = -(helmholtzPressure A (vec2 ρ T)) := by
  have hdiffA := (hA.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by norm_num)
  have hd := hasDerivAt_comp_vec2 (x := fun v ↦ v⁻¹) (y := fun _ ↦ T)
    (by simpa [inv_inv] using hdiffA) (hasDerivAt_inv (inv_ne_zero hρ)) (hasDerivAt_const ρ⁻¹ T)
  have hfun : specificVolumeHelmholtz A T = fun v ↦ A (vec2 v⁻¹ T) :=
    funext fun v ↦ specificVolumeHelmholtz_apply A T v
  rw [hfun, hd.deriv, helmholtzPressure_apply, vec2_zero]; simp only [inv_inv]
  field_simp [hρ]; ring

/-- Second derivative of specific-volume Helmholtz energy:
`∂²A/∂(1/ρ)² = ρ³ (2 ∂A/∂ρ + ρ ∂²A/∂ρ²)`. -/
theorem snd_deriv_specificVolumeHelmholtz {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : ρ ≠ 0) :
    deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹ =
      ρ ^ 3 * (2 * partialSpace 0 A (vec2 ρ T) +
        ρ * partialSpace 0 (partialSpace 0 A) (vec2 ρ T)) := by
  have hdiff0 := (contDiffAt_partialSpace_of_contDiffAt (hA.contDiffAt (hOpen.mem_nhds hmem))
    0).differentiableAt one_ne_zero
  have hcont : ContinuousAt (fun v : ℝ ↦ vec2 v⁻¹ T) ρ⁻¹ := by
    have hfun : (fun v : ℝ ↦ vec2 v⁻¹ T) = fun v ↦ v⁻¹ • EuclideanSpace.single (0 : Fin 2) 1 +
        T • EuclideanSpace.single (1 : Fin 2) 1 := funext fun v ↦ vec2_eq_smul_single v⁻¹ T
    rw [hfun]
    exact ((continuousAt_inv₀ (inv_ne_zero hρ)).smul continuousAt_const).add continuousAt_const
  have hev : deriv (specificVolumeHelmholtz A T) =ᶠ[𝓝 ρ⁻¹]
      fun v ↦ -((v⁻¹) ^ 2 * partialSpace 0 A (vec2 v⁻¹ T)) := by
    have hmem_nhds := hcont.preimage_mem_nhds (hOpen.mem_nhds (by simpa [inv_inv] using hmem))
    filter_upwards [hmem_nhds, eventually_ne_nhds (inv_ne_zero hρ)] with v hv_mem hv_ne
    simpa only [inv_inv, helmholtzPressure_apply, vec2_zero] using
      deriv_specificVolumeHelmholtz hOpen hA hv_mem (inv_ne_zero hv_ne)
  have hinv := hasDerivAt_inv (inv_ne_zero hρ)
  have hA0 := hasDerivAt_comp_vec2 (x := fun v ↦ v⁻¹) (y := fun _ ↦ T)
    (by simpa [inv_inv] using hdiff0) hinv (hasDerivAt_const ρ⁻¹ T)
  rw [hev.deriv_eq, ((hinv.fun_pow 2).fun_mul hA0).fun_neg.deriv]; simp only [inv_inv]
  field_simp [hρ]; ring

/-- Specific-volume second derivative identity for `∂_ρ(pβ)`:
`∂_ρ(pβ)(ρ, T⁻¹) = (1 / (ρ² T)) ∂²A/∂(1/ρ)²`. -/
theorem partialSpace_zero_pBeta_eq_specificVolume_snd_deriv
    {TSet : Set (EuclideanSpace ℝ (Fin 2))} (hOpen : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : ρ ≠ 0) (hT : T ≠ 0) :
    partialSpace 0 (pBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      (1 / (ρ ^ 2 * T)) * deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹ := by
  rw [partialSpace_zero_pBetaOfRhoBeta hOpen hA hmem hT,
    snd_deriv_specificVolumeHelmholtz hOpen hA hmem hρ]
  field_simp [hρ, hT]

/-- Specific-volume second derivative identity for `∂_ρ(gβ)`:
`∂_ρ(gβ)(ρ, T⁻¹) = (1 / (ρ³ T)) ∂²A/∂(1/ρ)²`. -/
theorem partialSpace_zero_gBeta_eq_specificVolume_snd_deriv
    {TSet : Set (EuclideanSpace ℝ (Fin 2))} (hOpen : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : ρ ≠ 0) (hT : T ≠ 0) :
    partialSpace 0 (gBetaOfRhoBeta A) (vec2 ρ T⁻¹) =
      (1 / (ρ ^ 3 * T)) * deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹ := by
  rw [partialSpace_zero_gBetaOfRhoBeta hOpen hA hmem hT,
    snd_deriv_specificVolumeHelmholtz hOpen hA hmem hρ]
  field_simp [hρ, hT]

/-- Positivity of `∂_ρ(pβ)` when `ρ > 0`, `T > 0`, and `∂²A/∂(1/ρ)² > 0`. -/
theorem partialSpace_zero_pBeta_pos {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : 0 < ρ) (hT : 0 < T)
    (hconv : 0 < deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹) :
    0 < partialSpace 0 (pBetaOfRhoBeta A) (vec2 ρ T⁻¹) := by
  rw [partialSpace_zero_pBeta_eq_specificVolume_snd_deriv hOpen hA hmem hρ.ne' hT.ne']
  exact mul_pos (one_div_pos.mpr (mul_pos (pow_pos hρ 2) hT)) hconv

/-- Positivity of `∂_ρ(gβ)` when `ρ > 0`, `T > 0`, and `∂²A/∂(1/ρ)² > 0`. -/
theorem partialSpace_zero_gBeta_pos {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hOpen : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ T : ℝ} (hmem : vec2 ρ T ∈ TSet) (hρ : 0 < ρ) (hT : 0 < T)
    (hconv : 0 < deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹) :
    0 < partialSpace 0 (gBetaOfRhoBeta A) (vec2 ρ T⁻¹) := by
  rw [partialSpace_zero_gBeta_eq_specificVolume_snd_deriv hOpen hA hmem hρ.ne' hT.ne']
  exact mul_pos (one_div_pos.mpr (mul_pos (pow_pos hρ 3) hT)) hconv

end Papers.arxiv_2603_15112
