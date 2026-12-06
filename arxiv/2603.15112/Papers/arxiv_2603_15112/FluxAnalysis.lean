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
public import Papers.arxiv_2603_15112.RealGasKeepFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Flux Analysis for the KEEP-DG Numerical Flux

Formalization of Propositions 1–3 of `arXiv:2603.15112v1` (Section 4.4 and Appendix D.1–D.3)
under standard Lean axioms: consistency of the KEEP-DG flux under nondegeneracy of
`∂(gβ)/∂ρ` (with a counterexample showing nondegeneracy cannot be omitted), symmetry of the
KEEP-DG flux for symmetric discrete gradients, positivity of the symmetrized Itoh-Abe density
mean under strict specific-volume convexity `∂²A/∂(1/ρ)² > 0` (with counterexamples for mere
convexity and boundary vanishing of `∂²A/∂(1/ρ)²`), and a simultaneous non-vacuity witness.

## Main declarations

- `densityMean_self`, `internalEnergyMean_self`, `keepDGFlux_isConsistentFlux`,
  `keepDGFlux_isConsistentFlux_of_snd_deriv_ne_zero`: Proposition 1 (consistency) under
  nondegeneracy of `∂(gβ)/∂ρ` or `∂²A/∂(1/ρ)² ≠ 0`.
- `prop1_consistency_counterexample`: counterexample showing consistency fails without
  nondegeneracy of `∂(gβ)/∂ρ` even under positive pressure `p > 0`.
- `densityMean_symm`, `internalEnergyMean_symm`, `keepDGFlux_isSymmetricFlux`,
  `keepDGFlux_isSymmetricFlux_of_discreteGradient`: Proposition 2 (symmetry).
- `siadg_zero_pBeta_pos`, `siadg_zero_gBeta_pos`, `densityMean_pos_siadg`: Proposition 3
  (density mean positivity) for `siadg` under `∂²A/∂(1/ρ)² > 0`.
- `prop3_densityMean_pos_counterexample_convex`,
  `prop3_densityMean_pos_counterexample_strictConvex_diag`: counterexamples with `p > 0` for
  mere convexity and strict convexity with vanishing second derivative on the diagonal.
- `fluxAnalysis_nonvacuous`: simultaneous non-vacuity witness for Propositions 1–3.
-/

namespace Papers.arxiv_2603_15112

public section
noncomputable section

open NumericalAnalysis.SummationByParts

/-! ## Shared Private Helpers for Counterexamples and Witnesses -/

private def posPhysicalStates : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}

private def posThermoDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {τ | 0 < τ.ofLp 0 ∧ 0 < τ.ofLp 1}

private lemma isOpen_posPhysicalStates : IsOpen posPhysicalStates := by
  have hopen1 : IsOpen {u : EuclideanSpace ℝ (Fin 3) | 0 < consDensity u} :=
    isOpen_Ioi.preimage contDiff_consDensity.continuous
  have hcont_int : ContinuousOn (consInternalEnergyDensity (d := 1))
      {u : EuclideanSpace ℝ (Fin 3) | 0 < consDensity u} := by
    have heq_fun : (consInternalEnergyDensity (d := 1)) =
        fun u ↦ consTotalEnergy u - consKineticEnergy u := by
      ext u
      rw [consTotalEnergy_eq_internal_add_kinetic u]
      ring
    rw [heq_fun]
    exact contDiff_consTotalEnergy.continuous.continuousOn.sub
      ((contDiffOn_consKineticEnergy.continuousOn).mono fun _ (hu : 0 < _) ↦ hu.ne')
  exact hcont_int.isOpen_inter_preimage hopen1 isOpen_Ioi

private lemma isOpen_posThermoDomain : IsOpen posThermoDomain :=
  (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private lemma hasFDerivAt_proj_apply (i : Fin 2) (τ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) τ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma contDiffOn_log_coord (i : Fin 2) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (τ.ofLp i)) posThermoDomain := by
  intro τ hτ
  have hne : τ.ofLp i ≠ 0 := by fin_cases i <;> [exact hτ.1.ne'; exact hτ.2.ne']
  exact ((Real.contDiffAt_log.mpr hne).comp τ
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).contDiffWithinAt

private lemma pos_density_temp_of_mem {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ posPhysicalStates) :
    0 < consDensity u ∧ 0 < consSpecificInternalEnergy u :=
  ⟨hu.1, by rw [consSpecificInternalEnergy_apply]; exact div_pos hu.2 hu.1⟩

private lemma mem_posThermoDomain_of_posPhysical {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ posPhysicalStates) :
    vec2 (consDensity u) (consSpecificInternalEnergy u) ∈ posThermoDomain ∧
      rhoBetaOfState consSpecificInternalEnergy u ∈ posThermoDomain := by
  obtain ⟨hρu, hTu⟩ := pos_density_temp_of_mem hu
  exact ⟨⟨by rw [vec2_zero]; exact hρu, by rw [vec2_one]; exact hTu⟩,
    ⟨by rw [rhoBetaOfState_zero]; exact hρu,
      by rw [rhoBetaOfState_one]; exact inv_pos.mpr hTu⟩⟩

private lemma siadg_symm_on_posThermoDomain {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : ContDiffOn ℝ 2 A posThermoDomain) :
    IsSymmetricDiscreteGradientOn posThermoDomain (pBetaOfRhoBeta A)
        (siadg (pBetaOfRhoBeta A)) ∧
      IsSymmetricDiscreteGradientOn posThermoDomain (gBetaOfRhoBeta A)
        (siadg (gBetaOfRhoBeta A)) := by
  have hsub : ∀ z ∈ posThermoDomain, z.ofLp 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ posThermoDomain :=
    fun z hz ↦ ⟨hz.2.ne', ⟨by simp [rhoBetaToRhoT_zero, hz.1],
      by simp [rhoBetaToRhoT_one, inv_pos.mpr hz.2]⟩⟩
  exact ⟨isSymmetricDiscreteGradientOn_siadg isOpen_Ioi (convex_Ioi 0) isOpen_Ioi (convex_Ioi 0)
      (contDiffOn_pBetaOfRhoBeta isOpen_posThermoDomain hA hsub),
    isSymmetricDiscreteGradientOn_siadg isOpen_Ioi (convex_Ioi 0) isOpen_Ioi (convex_Ioi 0)
      (contDiffOn_gBetaOfRhoBeta isOpen_posThermoDomain hA hsub)⟩

/-! ## Proposition 1: Consistency -/

/-- Diagonal consistency of `densityMean` when `∂(gβ)/∂ρ ≠ 0`. -/
theorem densityMean_self {d : ℕ} {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hT : T u ≠ 0) (hTmem : vec2 (consDensity u) (T u) ∈ TSet)
    (hZmem : rhoBetaOfState T u ∈ Z)
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hdgP : IsDiscreteGradientOn Z (pBetaOfRhoBeta A) dgPBeta)
    (hdgG : IsDiscreteGradientOn Z (gBetaOfRhoBeta A) dgGBeta)
    (hdiag_nondeg : partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0) :
    densityMean dgPBeta dgGBeta T u u = consDensity u := by
  rw [densityMean_apply, hdgP.consistent hZmem, hdgG.consistent hZmem,
    gradient_apply_eq_partialSpace, gradient_apply_eq_partialSpace,
    rhoBetaOfState_apply, partialSpace_zero_pBeta_eq_rho_mul_gBeta hTSet hA hTmem hT,
    ← rhoBetaOfState_apply]
  exact mul_div_cancel_right₀ (consDensity u) hdiag_nondeg

/-- Diagonal consistency of `internalEnergyMean` when `∂(gβ)/∂ρ ≠ 0`. -/
theorem internalEnergyMean_self {d : ℕ} {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {u : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ : consDensity u ≠ 0) (hT : T u ≠ 0)
    (hTmem : vec2 (consDensity u) (T u) ∈ TSet) (hZmem : rhoBetaOfState T u ∈ Z)
    (heq : consInternalEnergyDensity u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)))
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hdgP : IsDiscreteGradientOn Z (pBetaOfRhoBeta A) dgPBeta)
    (hdgG : IsDiscreteGradientOn Z (gBetaOfRhoBeta A) dgGBeta)
    (hdiag_nondeg : partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0) :
    internalEnergyMean dgPBeta dgGBeta T u u = consSpecificInternalEnergy u := by
  rw [internalEnergyMean_apply,
    densityMean_self hTSet hA T hT hTmem hZmem hdgP hdgG hdiag_nondeg,
    hdgP.consistent hZmem, hdgG.consistent hZmem,
    gradient_apply_eq_partialSpace, gradient_apply_eq_partialSpace, rhoBetaOfState_apply,
    partialSpace_one_gBeta_sub_div_rho_eq_internalEnergy hTSet hA hTmem hρ hT,
    consSpecificInternalEnergy_apply, heq, mul_div_cancel_left₀ _ hρ]

/-- Proposition 1 (consistency of `keepDGFlux`): for any discrete gradients `dgPBeta`, `dgGBeta`
on `Z` and any `C^2` Helmholtz energy `A` on `TSet` satisfying internal-energy compatibility and
nondegeneracy `∂(gβ)/∂ρ ≠ 0` on `U`, `keepDGFlux p dgPBeta dgGBeta T i` is consistent with
`realGasEulerFlux p i`. -/
theorem keepDGFlux_isConsistentFlux {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {TSet Z : Set (EuclideanSpace ℝ (Fin 2))} (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hρ : ∀ u ∈ U, consDensity u ≠ 0) (hT : ∀ u ∈ U, T u ≠ 0)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hdgP : IsDiscreteGradientOn Z (pBetaOfRhoBeta A) dgPBeta)
    (hdgG : IsDiscreteGradientOn Z (gBetaOfRhoBeta A) dgGBeta)
    (hdiag_nondeg : ∀ u ∈ U, partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0)
    (i : Fin d) :
    IsConsistentFlux U (realGasEulerFlux p i) (keepDGFlux p dgPBeta dgGBeta T i) := by
  rw [isConsistentFlux_iff]
  intro u hu
  rw [← consVec_eta (keepDGFlux p dgPBeta dgGBeta T i u u),
    ← consVec_eta (realGasEulerFlux p i u)]
  have hdm := densityMean_self hTSet hA T (hT u hu) (hTmem u hu) (hZmem u hu) hdgP hdgG
    (hdiag_nondeg u hu)
  have hem := internalEnergyMean_self hTSet hA T (hρ u hu) (hT u hu) (hTmem u hu) (hZmem u hu)
    (heq u hu) hdgP hdgG (hdiag_nondeg u hu)
  have hvel_smul : consDensity u * (consVelocity u).ofLp i = (consMomentum u).ofLp i :=
    congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) (smul_consVelocity (hρ u hu))
  have hcd : consDensity (keepDGFlux p dgPBeta dgGBeta T i u u) =
      consDensity (realGasEulerFlux p i u) := by
    rw [keepDGFlux_density, realGasEulerFlux_density, hdm, avg_self]
    exact hvel_smul
  have hcm : consMomentum (keepDGFlux p dgPBeta dgGBeta T i u u) =
      consMomentum (realGasEulerFlux p i u) := by
    rw [keepDGFlux_momentum, realGasEulerFlux_momentum, avg_self, avg_self,
      keepDGFlux_density, hdm, avg_self, hvel_smul, consVelocity_apply,
      consVelocity_eq_inv_smul, smul_smul, div_eq_mul_inv]
  have hce : consTotalEnergy (keepDGFlux p dgPBeta dgGBeta T i u u) =
      consTotalEnergy (realGasEulerFlux p i u) := by
    rw [keepDGFlux_totalEnergy, realGasEulerFlux_totalEnergy, keepDGFlux_density, hdm, hem,
      consSpecificInternalEnergy_apply, avg_self consVelocity,
      avg_self (fun w ↦ ‖consVelocity w‖ ^ 2), avg_self (fun w ↦ (consVelocity w).ofLp i),
      avg_self p, avg_self (fun w ↦ (consVelocity w).ofLp i * p w),
      consTotalEnergy_eq_internal_add_kinetic u, consKineticEnergy_eq_half_mul_norm_sq (hρ u hu)]
    have hρu : consDensity u ≠ 0 := hρ u hu
    field_simp
    ring
  rw [hcd, hcm, hce]

/-- Proposition 1 (consistency of `keepDGFlux`) assuming `0 < consDensity u`, `0 < T u`, and
nonvanishing second specific-volume derivative `∂²A/∂(1/ρ)² ≠ 0`. -/
theorem keepDGFlux_isConsistentFlux_of_snd_deriv_ne_zero {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {TSet Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hρ : ∀ u ∈ U, 0 < consDensity u) (hT : ∀ u ∈ U, 0 < T u)
    (hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (heq : ∀ w ∈ U, consInternalEnergyDensity w =
      consDensity w * helmholtzInternalEnergy A (vec2 (consDensity w) (T w)))
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (hdgP : IsDiscreteGradientOn Z (pBetaOfRhoBeta A) dgPBeta)
    (hdgG : IsDiscreteGradientOn Z (gBetaOfRhoBeta A) dgGBeta)
    (hsnd : ∀ u ∈ U,
      deriv (deriv (specificVolumeHelmholtz A (T u))) (consDensity u)⁻¹ ≠ 0)
    (i : Fin d) :
    IsConsistentFlux U (realGasEulerFlux p i) (keepDGFlux p dgPBeta dgGBeta T i) := by
  refine keepDGFlux_isConsistentFlux hTSet hA p (fun u hu ↦ (hρ u hu).ne')
    (fun u hu ↦ (hT u hu).ne') hTmem hZmem heq hdgP hdgG ?_ i
  intro u hu
  rw [rhoBetaOfState_apply, partialSpace_zero_gBeta_eq_specificVolume_snd_deriv hTSet hA
    (hTmem u hu) (hρ u hu).ne' (hT u hu).ne']
  have hfac : 1 / (consDensity u ^ 3 * T u) ≠ 0 := by
    have := hρ u hu; have := hT u hu
    exact (by positivity : 0 < 1 / (consDensity u ^ 3 * T u)).ne'
  exact mul_ne_zero hfac (hsnd u hu)

private lemma helmholtz_counterexample_partials (τ : EuclideanSpace ℝ (Fin 2))
    (hτ₀ : τ.ofLp 0 ≠ 0) (hτ₁ : τ.ofLp 1 ≠ 0) :
    let A : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ -x.ofLp 1 * (x.ofLp 0)⁻¹ - x.ofLp 1 * Real.log (x.ofLp 1)
    partialSpace 0 A τ = τ.ofLp 1 * (τ.ofLp 0 ^ 2)⁻¹ ∧
      partialSpace 1 A τ = -(τ.ofLp 0)⁻¹ - (Real.log (τ.ofLp 1) + 1) := by
  intro A
  have hp0 := hasFDerivAt_proj_apply 0 τ
  have hp1 := hasFDerivAt_proj_apply 1 τ
  have hinv := (hasFDerivAt_inv hτ₀).comp τ hp0
  have hlog := (Real.hasDerivAt_log hτ₁).hasFDerivAt.comp τ hp1
  have hA : HasFDerivAt A _ τ := (hp1.neg.mul hinv).sub (hp1.mul hlog)
  refine ⟨by rw [partialSpace_apply, hA.fderiv]; simp,
    by rw [partialSpace_apply, hA.fderiv]; simp; field_simp; ring⟩

/-- Counterexample for Proposition 1 showing why `∂(gβ)/∂ρ ≠ 0` (`eq:determinant`) is needed:
the `C^∞` Helmholtz energy `A(ρ, T) = -T / ρ - T log T` on the open physical domain
`U = {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}` satisfies all compatibility,
positive-pressure (`p = T > 0`), and symmetric discrete-gradient hypotheses (via `siadg`), yet
`∂(gβ)/∂ρ = 0` and `∂(pβ)/∂ρ = 0` vanish simultaneously so `densityMean` becomes singular `0/0`,
evaluating to `0` under totalized real division and causing `keepDGFlux` consistency to fail. -/
theorem prop1_consistency_counterexample :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (TSet Z : Set (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) → ℝ) (p T : EuclideanSpace ℝ (Fin 3) → ℝ)
      (dgP dgG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ IsOpen TSet ∧ IsOpen Z ∧
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) A TSet ∧
      (∀ u ∈ U, 0 < consDensity u ∧ 0 < T u) ∧
      ContDiffOn ℝ 1 T U ∧
      (∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet ∧ rhoBetaOfState T u ∈ Z) ∧
      (∀ u ∈ U, consInternalEnergyDensity u =
        consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u))) ∧
      (∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u))) ∧
      (∀ u ∈ U, 0 < p u) ∧
      IsSymmetricDiscreteGradientOn Z (pBetaOfRhoBeta A) dgP ∧
      IsSymmetricDiscreteGradientOn Z (gBetaOfRhoBeta A) dgG ∧
      (∀ u ∈ U, partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) = 0) ∧
      (∀ u ∈ U, densityMean dgP dgG T u u = 0) ∧
      U.Nonempty ∧
      ¬ IsConsistentFlux U (realGasEulerFlux p 0) (keepDGFlux p dgP dgG T 0) := by
  let A : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun τ ↦ -τ.ofLp 1 * (τ.ofLp 0)⁻¹ - τ.ofLp 1 * Real.log (τ.ofLp 1)
  let T : EuclideanSpace ℝ (Fin 3) → ℝ := consSpecificInternalEnergy
  let p : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun u ↦ helmholtzPressure A (vec2 (consDensity u) (T u))
  have hA_smooth : ContDiffOn ℝ (⊤ : WithTop ℕ∞) A posThermoDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.neg.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.inv
        fun (τ : EuclideanSpace ℝ (Fin 2)) (hτ : τ ∈ posThermoDomain) ↦ hτ.1.ne')).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
        (contDiffOn_log_coord 1))
  have hT_C1 : ContDiffOn ℝ 1 T posPhysicalStates := by
    have heq_fun : T = fun u ↦ (consTotalEnergy u - consKineticEnergy u) / consDensity u := by
      ext u
      rw [show T u = consSpecificInternalEnergy u from rfl, consSpecificInternalEnergy_apply,
        consTotalEnergy_eq_internal_add_kinetic u]
      ring
    rw [heq_fun]
    exact ((contDiff_consTotalEnergy.contDiffOn.of_le (by simp)).sub
      ((contDiffOn_consKineticEnergy.mono fun u (hu : u ∈ posPhysicalStates) ↦ hu.1.ne').of_le
        (by simp))).div (contDiff_consDensity.contDiffOn.of_le (by simp)) fun _ hu ↦ hu.1.ne'
  have heq : ∀ u ∈ posPhysicalStates, consInternalEnergyDensity u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) := by
    intro u hu
    obtain ⟨hρu, hTu⟩ := pos_density_temp_of_mem hu
    have hpart := helmholtz_counterexample_partials (vec2 (consDensity u) (T u))
      (by rw [vec2_zero]; exact hρu.ne') (by rw [vec2_one]; exact hTu.ne')
    have he_eq : helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) = T u := by
      rw [helmholtzInternalEnergy_apply, hpart.2]
      simp only [A, vec2_zero, vec2_one]
      ring
    rw [he_eq, show T u = consInternalEnergyDensity u / consDensity u from
      consSpecificInternalEnergy_apply u, mul_div_cancel₀ _ hρu.ne']
  have hp_pos : ∀ u ∈ posPhysicalStates, 0 < p u := by
    intro u hu
    obtain ⟨hρu, hTu⟩ := pos_density_temp_of_mem hu
    have hpart := helmholtz_counterexample_partials (vec2 (consDensity u) (T u))
      (by rw [vec2_zero]; exact hρu.ne') (by rw [vec2_one]; exact hTu.ne')
    have hp_eq : p u = T u := by
      dsimp only [p]
      rw [helmholtzPressure_apply, hpart.1]
      simp only [vec2_zero, vec2_one]
      have hρne := hρu.ne'
      field_simp
    rw [hp_eq]
    exact hTu
  obtain ⟨hdgP_symm, hdgG_symm⟩ := siadg_symm_on_posThermoDomain (hA_smooth.of_le (by simp))
  have hgBeta_eq : ∀ z ∈ posThermoDomain, gBetaOfRhoBeta A z = Real.log (z.ofLp 1) := by
    intro z hz
    have hpart := helmholtz_counterexample_partials (rhoBetaToRhoT z)
      (by simp [rhoBetaToRhoT_zero, hz.1.ne'])
      (by simp [rhoBetaToRhoT_one, (inv_pos.mpr hz.2).ne'])
    rw [gBetaOfRhoBeta_apply, helmholtzGibbs_apply, hpart.1]
    simp only [A, rhoBetaToRhoT_zero, rhoBetaToRhoT_one, Real.log_inv]
    have hz0 := hz.1.ne'; have hz1 := hz.2.ne'
    field_simp
    ring
  have hpartial_zero : ∀ u ∈ posPhysicalStates,
      partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) = 0 := by
    intro u hu
    let z := rhoBetaOfState T u
    have hz := (mem_posThermoDomain_of_posPhysical hu).2
    have hev : gBetaOfRhoBeta A =ᶠ[nhds z] fun w ↦ Real.log (w.ofLp 1) :=
      Filter.eventuallyEq_of_mem (isOpen_posThermoDomain.mem_nhds hz) hgBeta_eq
    have hlog := (Real.hasDerivAt_log hz.2.ne').hasFDerivAt.comp z (hasFDerivAt_proj_apply 1 z)
    have hlog' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (w.ofLp 1)) _ z :=
      hlog
    rw [partialSpace_apply, hev.fderiv_eq, hlog'.fderiv]
    simp
  have hdm_zero : ∀ u ∈ posPhysicalStates,
      densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u u = 0 := by
    intro u hu
    rw [densityMean_apply,
      show (siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u) (rhoBetaOfState T u)).ofLp 0 = 0 from by
        rw [siadg_zero_apply]
        simp only [ite_true, vec2_eta, hpartial_zero u hu]
        ring]
    exact div_zero _
  let u₀ : EuclideanSpace ℝ (Fin 3) :=
    consVec 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (3 / 2)
  have hu₀_dens : consDensity u₀ = 1 := consDensity_consVec _ _ _
  have hu₀_mom : consMomentum u₀ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    consMomentum_consVec _ _ _
  have hu₀_kin : consKineticEnergy u₀ = 1 / 2 := by
    rw [consKineticEnergy_eq_div, hu₀_mom, hu₀_dens, PiLp.norm_single]
    norm_num
  have hu₀_mem : u₀ ∈ posPhysicalStates := by
    have htot := consTotalEnergy_eq_internal_add_kinetic u₀
    rw [consTotalEnergy_consVec, hu₀_kin] at htot
    exact ⟨by rw [hu₀_dens]; norm_num, by linarith⟩
  have hnot_cons : ¬ IsConsistentFlux posPhysicalStates (realGasEulerFlux p 0)
      (keepDGFlux p (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T 0) := by
    intro hcons
    have hdiag := congrArg consDensity ((isConsistentFlux_iff _ _ _).mp hcons u₀ hu₀_mem)
    rw [keepDGFlux_density, realGasEulerFlux_density, hdm_zero u₀ hu₀_mem, zero_mul,
      hu₀_mom] at hdiag
    simp only [PiLp.single_apply, ite_true] at hdiag
    norm_num at hdiag
  exact ⟨posPhysicalStates, posThermoDomain, posThermoDomain, A, p, T,
    siadg (pBetaOfRhoBeta A), siadg (gBetaOfRhoBeta A), isOpen_posPhysicalStates,
    isOpen_posThermoDomain, isOpen_posThermoDomain, hA_smooth,
    fun _ hu ↦ pos_density_temp_of_mem hu, hT_C1, fun _ hu ↦ mem_posThermoDomain_of_posPhysical hu,
    heq, fun _ _ ↦ rfl, hp_pos, hdgP_symm, hdgG_symm, hpartial_zero, hdm_zero, ⟨u₀, hu₀_mem⟩,
    hnot_cons⟩

/-! ## Proposition 2: Symmetry -/

/-- Symmetry of `densityMean` whenever both discrete gradients are symmetric on `Z`. -/
theorem densityMean_symm {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {Z : Set (EuclideanSpace ℝ (Fin 2))}
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (hdgP : IsSymmetricFlux Z dgPBeta) (hdgG : IsSymmetricFlux Z dgGBeta) :
    IsSymmetricFlux U (densityMean dgPBeta dgGBeta T) := by
  rw [isSymmetricFlux_iff]
  intro u hu v hv
  rw [densityMean_apply, densityMean_apply,
    hdgP.apply (hZmem u hu) (hZmem v hv), hdgG.apply (hZmem u hu) (hZmem v hv)]

/-- Symmetry of `internalEnergyMean` whenever both discrete gradients are symmetric on `Z`. -/
theorem internalEnergyMean_symm {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {Z : Set (EuclideanSpace ℝ (Fin 2))}
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (hdgP : IsSymmetricFlux Z dgPBeta) (hdgG : IsSymmetricFlux Z dgGBeta) :
    IsSymmetricFlux U (internalEnergyMean dgPBeta dgGBeta T) := by
  rw [isSymmetricFlux_iff]
  intro u hu v hv
  have hdm := (densityMean_symm T hZmem hdgP hdgG).apply hu hv
  rw [internalEnergyMean_apply, internalEnergyMean_apply,
    hdgP.apply (hZmem u hu) (hZmem v hv), hdgG.apply (hZmem u hu) (hZmem v hv), hdm]

/-- Proposition 2 (symmetry of `keepDGFlux`): if `dgPBeta` and `dgGBeta` are symmetric on `Z`,
then `keepDGFlux p dgPBeta dgGBeta T i` is symmetric on `U`. -/
theorem keepDGFlux_isSymmetricFlux {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {Z : Set (EuclideanSpace ℝ (Fin 2))} (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (hdgP : IsSymmetricFlux Z dgPBeta) (hdgG : IsSymmetricFlux Z dgGBeta) (i : Fin d) :
    IsSymmetricFlux U (keepDGFlux p dgPBeta dgGBeta T i) := by
  rw [isSymmetricFlux_iff]
  intro u hu v hv
  rw [← consVec_eta (keepDGFlux p dgPBeta dgGBeta T i u v),
    ← consVec_eta (keepDGFlux p dgPBeta dgGBeta T i v u)]
  have hdm := (densityMean_symm T hZmem hdgP hdgG).apply hu hv
  have hem := (internalEnergyMean_symm T hZmem hdgP hdgG).apply hu hv
  have hcd : consDensity (keepDGFlux p dgPBeta dgGBeta T i u v) =
      consDensity (keepDGFlux p dgPBeta dgGBeta T i v u) := by
    rw [keepDGFlux_density, keepDGFlux_density, hdm, avg_comm]
  have hcm : consMomentum (keepDGFlux p dgPBeta dgGBeta T i u v) =
      consMomentum (keepDGFlux p dgPBeta dgGBeta T i v u) := by
    rw [keepDGFlux_momentum, keepDGFlux_momentum, hcd, avg_comm consVelocity u v, avg_comm p u v]
  have hce : consTotalEnergy (keepDGFlux p dgPBeta dgGBeta T i u v) =
      consTotalEnergy (keepDGFlux p dgPBeta dgGBeta T i v u) := by
    rw [keepDGFlux_totalEnergy, keepDGFlux_totalEnergy, hcd, hem,
      avg_comm consVelocity u v, avg_comm (fun w ↦ ‖consVelocity w‖ ^ 2) u v,
      avg_comm (fun w ↦ (consVelocity w).ofLp i) u v, avg_comm p u v,
      avg_comm (fun w ↦ (consVelocity w).ofLp i * p w) u v]
  rw [hcd, hcm, hce]

/-- Proposition 2 (symmetry of `keepDGFlux`) stated for symmetric discrete gradients on `Z`. -/
theorem keepDGFlux_isSymmetricFlux_of_discreteGradient {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (p : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {gp gg : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dgPBeta dgGBeta : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)}
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (hZmem : ∀ u ∈ U, rhoBetaOfState T u ∈ Z)
    (hdgP : IsSymmetricDiscreteGradientOn Z gp dgPBeta)
    (hdgG : IsSymmetricDiscreteGradientOn Z gg dgGBeta) (i : Fin d) :
    IsSymmetricFlux U (keepDGFlux p dgPBeta dgGBeta T i) :=
  keepDGFlux_isSymmetricFlux p T hZmem
    ((isSymmetricDiscreteGradientOn_iff Z gp dgPBeta).mp hdgP).2
    ((isSymmetricDiscreteGradientOn_iff Z gg dgGBeta).mp hdgG).2 i

/-! ## Proposition 3: Density Mean Positivity -/

private lemma isOpen_rhoBetaDomain {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) :
    IsOpen {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet} := by
  have hopen1 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 ≠ 0} :=
    isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have heq : rhoBetaToRhoT = fun z ↦
      z.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (z.ofLp 1)⁻¹ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z i
    rw [rhoBetaToRhoT_def, vec2_def]
    fin_cases i <;> simp
  have hcont : ContinuousOn rhoBetaToRhoT {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 ≠ 0} := by
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn.smul
      continuousOn_const).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn.inv₀
        fun _ hz ↦ hz).smul continuousOn_const)
  exact hcont.isOpen_inter_preimage hopen1 hTSet

private lemma hasDerivAt_vec2_const (T : ℝ) (ξ : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ vec2 ρ T⁻¹) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ξ := by
  have hline : (fun ρ : ℝ ↦ vec2 ρ T⁻¹) =
      fun ρ ↦ ρ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        T⁻¹ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext ρ i
    rw [vec2_def]
    fin_cases i <;> simp
  rw [hline]
  simpa using ((hasDerivAt_id ξ).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (T⁻¹ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma slope_pos_of_partialSpace_pos {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ 1 f {z | z.ofLp 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet})
    {ρ₁ ρ₂ T : ℝ} (hne : ρ₁ ≠ ρ₂) (hT : T ≠ 0)
    (hmem : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, vec2 ρ T ∈ TSet)
    (hpos : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, 0 < partialSpace 0 f (vec2 ρ T⁻¹)) :
    0 < (f (vec2 ρ₂ T⁻¹) - f (vec2 ρ₁ T⁻¹)) / (ρ₂ - ρ₁) := by
  let a := min ρ₁ ρ₂
  let b := max ρ₁ ρ₂
  have hab : a < b := min_lt_max.mpr hne
  have hIcc_eq : Set.Icc a b = Set.uIcc ρ₁ ρ₂ := Set.Icc_min_max
  let Z0 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z.ofLp 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet}
  have hZ0_open : IsOpen Z0 := isOpen_rhoBetaDomain hTSet
  have hmap : ∀ ρ ∈ Set.Icc a b, vec2 ρ T⁻¹ ∈ Z0 := fun ρ hρ ↦
    ⟨by simp [vec2_one, inv_ne_zero hT],
      by rw [rhoBetaToRhoT_vec2, inv_inv]; exact hmem ρ (hIcc_eq ▸ hρ)⟩
  have hcont_g : ContinuousOn (fun ρ ↦ f (vec2 ρ T⁻¹)) (Set.Icc a b) :=
    hf.continuousOn.comp (continuous_iff_continuousAt.mpr
      fun ξ ↦ (hasDerivAt_vec2_const T ξ).continuousAt).continuousOn hmap
  have hderiv_g : ∀ ξ ∈ Set.Ioo a b,
      HasDerivAt (fun ρ ↦ f (vec2 ρ T⁻¹)) (partialSpace 0 f (vec2 ξ T⁻¹)) ξ := by
    intro ξ hξ
    have hf_at := (hf.differentiableOn one_ne_zero).differentiableAt
      (hZ0_open.mem_nhds (hmap ξ (Set.Ioo_subset_Icc_self hξ)))
    simpa [Function.comp_def, partialSpace_apply] using
      hf_at.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_vec2_const T ξ)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun ρ ↦ f (vec2 ρ T⁻¹))
    (fun ξ ↦ partialSpace 0 f (vec2 ξ T⁻¹)) hab hcont_g hderiv_g
  have hξ_pos : 0 < (f (vec2 b T⁻¹) - f (vec2 a T⁻¹)) / (b - a) := by
    rw [← hslope]
    exact hpos ξ (hIcc_eq ▸ Set.Ioo_subset_Icc_self hξ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [a, b, min_eq_left hlt.le, max_eq_right hlt.le] using hξ_pos
  · have hswap : (f (vec2 ρ₂ T⁻¹) - f (vec2 ρ₁ T⁻¹)) / (ρ₂ - ρ₁) =
        (f (vec2 b T⁻¹) - f (vec2 a T⁻¹)) / (b - a) := by
      simp only [a, b, min_eq_right hgt.le, max_eq_left hgt.le]
      rw [← neg_div_neg_eq]
      ring_nf
    rw [hswap]
    exact hξ_pos

private lemma siadg_zero_pos_of_partialSpace_pos {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ 1 f {z | z.ofLp 1 ≠ 0 ∧ rhoBetaToRhoT z ∈ TSet})
    {ρ₁ ρ₂ T₁ T₂ : ℝ} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hmem : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, vec2 ρ T₁ ∈ TSet ∧ vec2 ρ T₂ ∈ TSet)
    (hpos1 : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, 0 < partialSpace 0 f (vec2 ρ T₁⁻¹))
    (hpos2 : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, 0 < partialSpace 0 f (vec2 ρ T₂⁻¹)) :
    0 < (siadg f (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹)).ofLp 0 := by
  rw [siadg_zero_apply]
  simp only [vec2_zero, vec2_one]
  by_cases hρ_eq : ρ₁ = ρ₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hρ_eq h]
    linarith [hpos1 ρ₁ Set.left_mem_uIcc, hpos2 ρ₁ Set.left_mem_uIcc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρ_eq]
    have hs1 := slope_pos_of_partialSpace_pos hTSet hf hρ_eq hT₁
      (fun ρ hρ ↦ (hmem ρ hρ).1) hpos1
    have hs2 := slope_pos_of_partialSpace_pos hTSet hf hρ_eq hT₂
      (fun ρ hρ ↦ (hmem ρ hρ).2) hpos2
    linarith

/-- Proposition 3 (first component): strict positivity of the first coordinate of `siadg` for
`pBetaOfRhoBeta A` when `∂²A/∂(1/ρ)² > 0` on `Set.uIcc ρ₁ ρ₂ ×ˢ {T₁, T₂}`. -/
theorem siadg_zero_pBeta_pos {TSet : Set (EuclideanSpace ℝ (Fin 2))} (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ₁ ρ₂ T₁ T₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hmem : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, vec2 ρ T₁ ∈ TSet ∧ vec2 ρ T₂ ∈ TSet)
    (hconv : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, ∀ T ∈ ({T₁, T₂} : Set ℝ),
      0 < deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹) :
    0 < (siadg (pBetaOfRhoBeta A) (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹)).ofLp 0 := by
  have hρ_pos : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, 0 < ρ := fun ρ hρ ↦
    (Set.mem_uIcc.mp hρ).elim (fun h ↦ hρ₁.trans_le h.1) (fun h ↦ hρ₂.trans_le h.1)
  exact siadg_zero_pos_of_partialSpace_pos hTSet (contDiffOn_pBetaOfRhoBeta hTSet hA fun _ hz ↦ hz)
    hT₁.ne' hT₂.ne' hmem
    (fun ρ hρ ↦ partialSpace_zero_pBeta_pos hTSet hA (hmem ρ hρ).1 (hρ_pos ρ hρ) hT₁
      (hconv ρ hρ T₁ (by simp)))
    (fun ρ hρ ↦ partialSpace_zero_pBeta_pos hTSet hA (hmem ρ hρ).2 (hρ_pos ρ hρ) hT₂
      (hconv ρ hρ T₂ (by simp)))

/-- Proposition 3 (first component): strict positivity of the first coordinate of `siadg` for
`gBetaOfRhoBeta A` when `∂²A/∂(1/ρ)² > 0` on `Set.uIcc ρ₁ ρ₂ ×ˢ {T₁, T₂}`. -/
theorem siadg_zero_gBeta_pos {TSet : Set (EuclideanSpace ℝ (Fin 2))} (hTSet : IsOpen TSet)
    {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    {ρ₁ ρ₂ T₁ T₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hmem : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, vec2 ρ T₁ ∈ TSet ∧ vec2 ρ T₂ ∈ TSet)
    (hconv : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, ∀ T ∈ ({T₁, T₂} : Set ℝ),
      0 < deriv (deriv (specificVolumeHelmholtz A T)) ρ⁻¹) :
    0 < (siadg (gBetaOfRhoBeta A) (vec2 ρ₁ T₁⁻¹) (vec2 ρ₂ T₂⁻¹)).ofLp 0 := by
  have hρ_pos : ∀ ρ ∈ Set.uIcc ρ₁ ρ₂, 0 < ρ := fun ρ hρ ↦
    (Set.mem_uIcc.mp hρ).elim (fun h ↦ hρ₁.trans_le h.1) (fun h ↦ hρ₂.trans_le h.1)
  exact siadg_zero_pos_of_partialSpace_pos hTSet (contDiffOn_gBetaOfRhoBeta hTSet hA fun _ hz ↦ hz)
    hT₁.ne' hT₂.ne' hmem
    (fun ρ hρ ↦ partialSpace_zero_gBeta_pos hTSet hA (hmem ρ hρ).1 (hρ_pos ρ hρ) hT₁
      (hconv ρ hρ T₁ (by simp)))
    (fun ρ hρ ↦ partialSpace_zero_gBeta_pos hTSet hA (hmem ρ hρ).2 (hρ_pos ρ hρ) hT₂
      (hconv ρ hρ T₂ (by simp)))

/-- Proposition 3 (density mean positivity): using `siadg`, if `u₁, u₂` have positive density
and temperature and `∂²A/∂(1/ρ)² > 0` on `Set.uIcc (consDensity u₁) (consDensity u₂) ×ˢ
{T u₁, T u₂}`, then
`0 < densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂`. -/
theorem densityMean_pos_siadg {d : ℕ} {TSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hTSet : IsOpen TSet) {A : EuclideanSpace ℝ (Fin 2) → ℝ} (hA : ContDiffOn ℝ 2 A TSet)
    (T : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin (d + 2))}
    (hρ₁ : 0 < consDensity u₁) (hρ₂ : 0 < consDensity u₂)
    (hT₁ : 0 < T u₁) (hT₂ : 0 < T u₂)
    (hmem : ∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂),
      vec2 ρ (T u₁) ∈ TSet ∧ vec2 ρ (T u₂) ∈ TSet)
    (hconv : ∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂),
      ∀ temp ∈ ({T u₁, T u₂} : Set ℝ),
        0 < deriv (deriv (specificVolumeHelmholtz A temp)) ρ⁻¹) :
    0 < densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ := by
  rw [densityMean_apply, rhoBetaOfState_apply, rhoBetaOfState_apply]
  exact div_pos (siadg_zero_pBeta_pos hTSet hA hρ₁ hρ₂ hT₁ hT₂ hmem hconv)
    (siadg_zero_gBeta_pos hTSet hA hρ₁ hρ₂ hT₁ hT₂ hmem hconv)

private lemma contDiffOn_consSpecificInternalEnergy_of_pos
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ u ∈ U, 0 < consDensity u) :
    ContDiffOn ℝ 1 (consSpecificInternalEnergy (d := 1)) U := by
  have heq_fun : (consSpecificInternalEnergy (d := 1)) =
      fun u ↦ (consTotalEnergy u - consKineticEnergy u) / consDensity u := by
    ext u
    rw [consSpecificInternalEnergy_apply, consTotalEnergy_eq_internal_add_kinetic u]
    ring
  rw [heq_fun]
  exact ((contDiff_consTotalEnergy.contDiffOn.of_le (by simp)).sub
    ((contDiffOn_consKineticEnergy.mono fun u hu ↦ (hU u hu).ne').of_le
      (by simp))).div (contDiff_consDensity.contDiffOn.of_le (by simp))
    fun u hu ↦ (hU u hu).ne'

private lemma partialSpace_zero_vec2_eq_hasDerivAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ T v : ℝ} (hg : DifferentiableAt ℝ g (vec2 ρ T))
    (hd : HasDerivAt (fun r ↦ g (vec2 r T)) v ρ) : partialSpace 0 g (vec2 ρ T) = v := by
  have hline : HasDerivAt (fun r ↦ vec2 r T) (EuclideanSpace.single (0 : Fin 2) 1) ρ := by
    have hfun : (fun r ↦ vec2 r T) =
        fun r ↦ r • EuclideanSpace.single (0 : Fin 2) 1 +
          T • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext r j; fin_cases j <;> simp
    rw [hfun]
    simpa using ((hasDerivAt_id' ρ).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (T • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt ρ hline
  change HasDerivAt (fun r ↦ g (vec2 r T)) _ ρ at hcomp
  rw [partialSpace_apply, ← hcomp.deriv, hd.deriv]

private lemma partialSpace_one_vec2_eq_hasDerivAt {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ T v : ℝ} (hg : DifferentiableAt ℝ g (vec2 ρ T))
    (hd : HasDerivAt (fun t ↦ g (vec2 ρ t)) v T) : partialSpace 1 g (vec2 ρ T) = v := by
  have hline : HasDerivAt (fun t ↦ vec2 ρ t) (EuclideanSpace.single (1 : Fin 2) 1) T := by
    have hfun : (fun t ↦ vec2 ρ t) =
        fun t ↦ ρ • EuclideanSpace.single (0 : Fin 2) 1 +
          t • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext t j; fin_cases j <;> simp
    rw [hfun]
    simpa using (((hasDerivAt_id' T).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (ρ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt T hline
  change HasDerivAt (fun t ↦ g (vec2 ρ t)) _ T at hcomp
  rw [partialSpace_apply, ← hcomp.deriv, hd.deriv]

private lemma differentiableAt_partialSpace_of_contDiffAt_two
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {τ : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hAt : ContDiffAt ℝ 2 g τ) : DifferentiableAt ℝ (partialSpace i g) τ := by
  have hfun : partialSpace i g =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ g :=
    funext fun w ↦ partialSpace_apply i g w
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i
    (1 : ℝ))).contDiff.contDiffAt.comp τ (hAt.fderiv_right (m := 1) (by norm_num))).differentiableAt
    one_ne_zero

/-- Counterexample for Proposition 3 under mere convexity: `prop_prfs.tex:42,50` uses strict
convexity `∂²A/∂(1/ρ)² > 0`. For `A(τ) = -(τ 1) * (τ 0)⁻¹ - (τ 1) * log (τ 1)` (`= -T/ρ - T log T`)
on the open physical domain `U = {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}` and
`T(u) = (E - k)/ρ`, `A` is `C^∞` with `e = T`, `∂e/∂T = 1 > 0`, `p = T > 0`, `∂²A/∂T² = -1/T ≠ 0`,
`c² = T/ρ² > 0`, and affine (hence convex) in `v = 1/ρ`, yet `∂²A/∂v² = 0` causes both `siadg`
density-components to vanish even for distinct densities `consDensity u₁ ≠ consDensity u₂`,
giving `densityMean = 0` (`0/0 = 0` under totalized division). -/
theorem prop3_densityMean_pos_counterexample_convex :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (TSet : Set (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u₁ u₂ : EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ IsOpen TSet ∧ ContDiffOn ℝ (⊤ : WithTop ℕ∞) A TSet ∧
      u₁ ∈ U ∧ u₂ ∈ U ∧ consDensity u₁ ≠ consDensity u₂ ∧
      (∀ u ∈ U, 0 < consDensity u ∧ 0 < T u) ∧
      ContDiffOn ℝ 1 T U ∧
      (∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet) ∧
      (∀ u ∈ U, consInternalEnergyDensity u =
        consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u))) ∧
      (∀ τ ∈ TSet, 0 < helmholtzPressure A τ) ∧
      (∀ τ ∈ TSet,
        0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 (τ.ofLp 0) t)) (τ.ofLp 1)) ∧
      (∀ τ ∈ TSet, partialSpace 1 (partialSpace 1 A) τ ≠ 0) ∧
      (∀ τ ∈ TSet, 0 < helmholtzSoundSpeedSq A τ) ∧
      (∀ temp : ℝ, ConvexOn ℝ (Set.Ioi 0) (specificVolumeHelmholtz A temp)) ∧
      0 < consDensity u₁ ∧ 0 < consDensity u₂ ∧ 0 < T u₁ ∧ 0 < T u₂ ∧
      (∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂),
        vec2 ρ (T u₁) ∈ TSet ∧ vec2 ρ (T u₂) ∈ TSet) ∧
      (siadg (pBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 ∧
      (siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 ∧
      densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ = 0 ∧
      ¬ 0 < densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ := by
  let A : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun τ ↦ -τ.ofLp 1 * (τ.ofLp 0)⁻¹ - τ.ofLp 1 * Real.log (τ.ofLp 1)
  let T : EuclideanSpace ℝ (Fin 3) → ℝ := consSpecificInternalEnergy
  let u₁ : EuclideanSpace ℝ (Fin 3) := consVec 1 0 1
  let u₂ : EuclideanSpace ℝ (Fin 3) := consVec 2 0 1
  have hA_smooth : ContDiffOn ℝ (⊤ : WithTop ℕ∞) A posThermoDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.neg.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.inv
        fun (τ : EuclideanSpace ℝ (Fin 2)) (hτ : τ ∈ posThermoDomain) ↦ hτ.1.ne')).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
        (contDiffOn_log_coord 1))
  have hA_C2 : ContDiffOn ℝ 2 A posThermoDomain := hA_smooth.of_le (by simp)
  have hT_C1 : ContDiffOn ℝ 1 T posPhysicalStates :=
    contDiffOn_consSpecificInternalEnergy_of_pos fun _ hu ↦ hu.1
  have he_val : ∀ ρ temp : ℝ, ρ ≠ 0 → temp ≠ 0 →
      helmholtzInternalEnergy A (vec2 ρ temp) = temp := by
    intro ρ temp hρ htemp
    have hpart := helmholtz_counterexample_partials (vec2 ρ temp)
      (by rw [vec2_zero]; exact hρ) (by rw [vec2_one]; exact htemp)
    rw [helmholtzInternalEnergy_apply, hpart.2]
    simp only [A, vec2_zero, vec2_one]
    ring
  have heq : ∀ u ∈ posPhysicalStates, consInternalEnergyDensity u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) := by
    intro u hu
    obtain ⟨hρu, hTu⟩ := pos_density_temp_of_mem hu
    rw [he_val (consDensity u) (T u) hρu.ne' hTu.ne',
      show T u = consInternalEnergyDensity u / consDensity u from
        consSpecificInternalEnergy_apply u,
      mul_div_cancel₀ _ hρu.ne']
  have hp_pos : ∀ τ ∈ posThermoDomain, 0 < helmholtzPressure A τ := by
    intro τ hτ
    have hpart := helmholtz_counterexample_partials τ hτ.1.ne' hτ.2.ne'
    rw [helmholtzPressure_apply, hpart.1]
    have hp_eq : τ.ofLp 0 ^ 2 * (τ.ofLp 1 * (τ.ofLp 0 ^ 2)⁻¹) = τ.ofLp 1 := by
      field_simp [hτ.1.ne']
    rw [hp_eq]
    exact hτ.2
  have hde_pos : ∀ τ ∈ posThermoDomain,
      0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 (τ.ofLp 0) t)) (τ.ofLp 1) := by
    intro τ hτ
    have hev : (fun t ↦ helmholtzInternalEnergy A (vec2 (τ.ofLp 0) t)) =ᶠ[nhds (τ.ofLp 1)] id := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ.2] with t ht
      exact he_val (τ.ofLp 0) t hτ.1.ne' ht.ne'
    rw [hev.deriv_eq, deriv_id]
    exact zero_lt_one
  have hpart0_eq : ∀ {ρ temp : ℝ}, 0 < ρ → 0 < temp →
      partialSpace 0 A (vec2 ρ temp) = temp * (ρ ^ 2)⁻¹ := by
    intro ρ temp hρ htemp
    have hpart := helmholtz_counterexample_partials (vec2 ρ temp)
      (by simpa [vec2_zero] using hρ.ne') (by simpa [vec2_one] using htemp.ne')
    simpa [A, vec2_zero, vec2_one] using hpart.1
  have hpart1_eq : ∀ {ρ temp : ℝ}, 0 < ρ → 0 < temp →
      partialSpace 1 A (vec2 ρ temp) = -ρ⁻¹ - (Real.log temp + 1) := by
    intro ρ temp hρ htemp
    have hpart := helmholtz_counterexample_partials (vec2 ρ temp)
      (by simpa [vec2_zero] using hρ.ne') (by simpa [vec2_one] using htemp.ne')
    simpa [A, vec2_zero, vec2_one] using hpart.2
  have hATT_eq : ∀ τ ∈ posThermoDomain,
      partialSpace 1 (partialSpace 1 A) τ = -(τ.ofLp 1)⁻¹ := by
    intro τ hτ
    have hAt : ContDiffAt ℝ 2 A (vec2 (τ.ofLp 0) (τ.ofLp 1)) := by
      rw [vec2_eta]
      exact hA_C2.contDiffAt (isOpen_posThermoDomain.mem_nhds hτ)
    have hdiff1 := differentiableAt_partialSpace_of_contDiffAt_two 1 hAt
    have hev : (fun t ↦ partialSpace 1 A (vec2 (τ.ofLp 0) t)) =ᶠ[nhds (τ.ofLp 1)]
        fun t ↦ -(τ.ofLp 0)⁻¹ - (Real.log t + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ.2] with t ht
      exact hpart1_eq hτ.1 ht
    have hd : HasDerivAt (fun t ↦ partialSpace 1 A (vec2 (τ.ofLp 0) t)) (-(τ.ofLp 1)⁻¹)
        (τ.ofLp 1) := by
      have h1 := ((hasDerivAt_const (τ.ofLp 1) (-(τ.ofLp 0)⁻¹)).fun_sub
        ((Real.hasDerivAt_log hτ.2.ne').fun_add (hasDerivAt_const (τ.ofLp 1) (1 : ℝ))))
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq hev
      ring
    have hres := partialSpace_one_vec2_eq_hasDerivAt hdiff1 hd
    rwa [vec2_eta] at hres
  have hATT_ne : ∀ τ ∈ posThermoDomain, partialSpace 1 (partialSpace 1 A) τ ≠ 0 := by
    intro τ hτ
    rw [hATT_eq τ hτ]
    exact neg_ne_zero.mpr (inv_ne_zero hτ.2.ne')
  have hc2_pos : ∀ τ ∈ posThermoDomain, 0 < helmholtzSoundSpeedSq A τ := by
    intro τ hτ
    have hAt : ContDiffAt ℝ 2 A (vec2 (τ.ofLp 0) (τ.ofLp 1)) := by
      rw [vec2_eta]
      exact hA_C2.contDiffAt (isOpen_posThermoDomain.mem_nhds hτ)
    have hdiff0 := differentiableAt_partialSpace_of_contDiffAt_two 0 hAt
    have h00 : partialSpace 0 (partialSpace 0 A) τ = -2 * τ.ofLp 1 * (τ.ofLp 0 ^ 3)⁻¹ := by
      have hev : (fun r ↦ partialSpace 0 A (vec2 r (τ.ofLp 1))) =ᶠ[nhds (τ.ofLp 0)]
          fun r ↦ τ.ofLp 1 * (r ^ 2)⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hτ.1] with r hr
        exact hpart0_eq hr hτ.2
      have hinv2 : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-2 * (τ.ofLp 0 ^ 3)⁻¹) (τ.ofLp 0) := by
        have hi := ((hasDerivAt_id' (τ.ofLp 0)).fun_pow 2).inv (pow_ne_zero 2 hτ.1.ne')
        refine hi.congr_deriv ?_
        norm_num; field_simp [hτ.1.ne']
      have hd : HasDerivAt (fun r ↦ partialSpace 0 A (vec2 r (τ.ofLp 1)))
          (-2 * τ.ofLp 1 * (τ.ofLp 0 ^ 3)⁻¹) (τ.ofLp 0) := by
        refine ((hinv2.const_mul (τ.ofLp 1)).congr_deriv ?_).congr_of_eventuallyEq hev
        ring
      have hres := partialSpace_zero_vec2_eq_hasDerivAt hdiff0 hd
      rwa [vec2_eta] at hres
    have h10 : partialSpace 1 (partialSpace 0 A) τ = (τ.ofLp 0 ^ 2)⁻¹ := by
      have hev : (fun t ↦ partialSpace 0 A (vec2 (τ.ofLp 0) t)) =ᶠ[nhds (τ.ofLp 1)]
          fun t ↦ t * (τ.ofLp 0 ^ 2)⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hτ.2] with t ht
        exact hpart0_eq hτ.1 ht
      have hd : HasDerivAt (fun t ↦ partialSpace 0 A (vec2 (τ.ofLp 0) t)) ((τ.ofLp 0 ^ 2)⁻¹)
          (τ.ofLp 1) := by
        have h1 := (hasDerivAt_id' (τ.ofLp 1)).mul_const ((τ.ofLp 0 ^ 2)⁻¹)
        refine (h1.congr_deriv ?_).congr_of_eventuallyEq hev
        ring
      have hres := partialSpace_one_vec2_eq_hasDerivAt hdiff0 hd
      rwa [vec2_eta] at hres
    rw [helmholtzSoundSpeedSq_apply, (helmholtz_counterexample_partials τ hτ.1.ne' hτ.2.ne').1,
      h00, h10, hATT_eq τ hτ]
    have hsimp : 2 * τ.ofLp 0 * (τ.ofLp 1 * (τ.ofLp 0 ^ 2)⁻¹) +
        τ.ofLp 0 ^ 2 * (-2 * τ.ofLp 1 * (τ.ofLp 0 ^ 3)⁻¹) -
        (τ.ofLp 0 * (τ.ofLp 0 ^ 2)⁻¹) ^ 2 / -(τ.ofLp 1)⁻¹ = τ.ofLp 1 / τ.ofLp 0 ^ 2 := by
      have h0 := hτ.1.ne'; have h1 := hτ.2.ne'
      field_simp; ring
    rw [hsimp]
    exact div_pos hτ.2 (sq_pos_of_pos hτ.1)
  have hconv : ∀ temp : ℝ, ConvexOn ℝ (Set.Ioi 0) (specificVolumeHelmholtz A temp) := by
    intro temp
    have haff : specificVolumeHelmholtz A temp =
        fun v ↦ -temp * v - temp * Real.log temp := by
      ext v
      rw [specificVolumeHelmholtz_apply]
      simp [A, vec2_zero, vec2_one]
    rw [haff]
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * (-temp * x - temp * Real.log temp) +
          b * (-temp * y - temp * Real.log temp) =
        -temp * (a * x + b * y) - temp * Real.log temp := by
      calc a * (-temp * x - temp * Real.log temp) +
            b * (-temp * y - temp * Real.log temp)
          = -temp * (a * x + b * y) - (a + b) * (temp * Real.log temp) := by ring
        _ = -temp * (a * x + b * y) - temp * Real.log temp := by rw [hab, one_mul]
    exact le_of_eq hlin.symm
  have hu₁_mem : u₁ ∈ posPhysicalStates := by
    have hkin : consKineticEnergy u₁ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₁
    rw [consTotalEnergy_consVec, hkin] at htot
    exact ⟨by rw [consDensity_consVec]; norm_num, by linarith⟩
  have hu₂_mem : u₂ ∈ posPhysicalStates := by
    have hkin : consKineticEnergy u₂ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₂
    rw [consTotalEnergy_consVec, hkin] at htot
    exact ⟨by rw [consDensity_consVec]; norm_num, by linarith⟩
  have hρ_ne : consDensity u₁ ≠ consDensity u₂ := by
    rw [consDensity_consVec, consDensity_consVec]; norm_num
  have hT₁_eq : T u₁ = 1 := by
    have hkin : consKineticEnergy u₁ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₁
    rw [consTotalEnergy_consVec, hkin] at htot
    rw [show T u₁ = consInternalEnergyDensity u₁ / consDensity u₁ from
      consSpecificInternalEnergy_apply u₁, consDensity_consVec]
    linarith
  have hT₂_eq : T u₂ = 1 / 2 := by
    have hkin : consKineticEnergy u₂ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₂
    rw [consTotalEnergy_consVec, hkin] at htot
    rw [show T u₂ = consInternalEnergyDensity u₂ / consDensity u₂ from
      consSpecificInternalEnergy_apply u₂, consDensity_consVec]
    linarith
  have hmem : ∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂),
      vec2 ρ (T u₁) ∈ posThermoDomain ∧ vec2 ρ (T u₂) ∈ posThermoDomain := by
    intro ρ hρ
    rw [consDensity_consVec, consDensity_consVec, Set.uIcc_of_le (by norm_num)] at hρ
    exact ⟨⟨by simp [vec2_zero]; linarith [hρ.1], by simp [vec2_one, hT₁_eq]⟩,
      ⟨by simp [vec2_zero]; linarith [hρ.1], by simp [vec2_one, hT₂_eq]⟩⟩
  have hpBeta_const : ∀ z ∈ posThermoDomain, pBetaOfRhoBeta A z = 1 := by
    intro z hz
    have hpart := helmholtz_counterexample_partials (rhoBetaToRhoT z)
      (by simp [rhoBetaToRhoT_zero, hz.1.ne'])
      (by simp [rhoBetaToRhoT_one, (inv_pos.mpr hz.2).ne'])
    rw [pBetaOfRhoBeta_apply, helmholtzPressure_apply, hpart.1]
    simp only [rhoBetaToRhoT_zero, rhoBetaToRhoT_one]
    have hz0 := hz.1.ne'; have hz1 := hz.2.ne'
    field_simp
  have hgBeta_eq : ∀ z ∈ posThermoDomain, gBetaOfRhoBeta A z = Real.log (z.ofLp 1) := by
    intro z hz
    have hpart := helmholtz_counterexample_partials (rhoBetaToRhoT z)
      (by simp [rhoBetaToRhoT_zero, hz.1.ne'])
      (by simp [rhoBetaToRhoT_one, (inv_pos.mpr hz.2).ne'])
    rw [gBetaOfRhoBeta_apply, helmholtzGibbs_apply, hpart.1]
    simp only [A, rhoBetaToRhoT_zero, rhoBetaToRhoT_one, Real.log_inv]
    have hz0 := hz.1.ne'; have hz1 := hz.2.ne'
    field_simp
    ring
  have hsiadg_P :
      (siadg (pBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 := by
    rw [rhoBetaOfState_apply, rhoBetaOfState_apply, consDensity_consVec, consDensity_consVec,
      hT₁_eq, hT₂_eq, siadg_zero_apply]
    simp only [vec2_zero, vec2_one, inv_one]
    rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
      hpBeta_const (vec2 2 1) ⟨by simp [vec2_zero], by simp [vec2_one]⟩,
      hpBeta_const (vec2 1 1) ⟨by simp [vec2_zero], by simp [vec2_one]⟩,
      hpBeta_const (vec2 2 (1 / 2)⁻¹) ⟨by simp [vec2_zero], by simp [vec2_one]⟩,
      hpBeta_const (vec2 1 (1 / 2)⁻¹) ⟨by simp [vec2_zero], by simp [vec2_one]⟩]
    ring
  have hsiadg_G :
      (siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 := by
    rw [rhoBetaOfState_apply, rhoBetaOfState_apply, consDensity_consVec, consDensity_consVec,
      hT₁_eq, hT₂_eq, siadg_zero_apply]
    simp only [vec2_zero, vec2_one, inv_one]
    rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
      hgBeta_eq (vec2 2 1) ⟨by simp [vec2_zero], by simp [vec2_one]⟩,
      hgBeta_eq (vec2 1 1) ⟨by simp [vec2_zero], by simp [vec2_one]⟩,
      hgBeta_eq (vec2 2 (1 / 2)⁻¹) ⟨by simp [vec2_zero], by simp [vec2_one]⟩,
      hgBeta_eq (vec2 1 (1 / 2)⁻¹) ⟨by simp [vec2_zero], by simp [vec2_one]⟩]
    simp only [vec2_one]
    ring
  have hdm : densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ = 0 := by
    rw [densityMean_apply, hsiadg_P, hsiadg_G, zero_div]
  exact ⟨posPhysicalStates, posThermoDomain, A, T, u₁, u₂, isOpen_posPhysicalStates,
    isOpen_posThermoDomain, hA_smooth, hu₁_mem, hu₂_mem, hρ_ne,
    fun _ hu ↦ pos_density_temp_of_mem hu, hT_C1,
    fun _ hu ↦ (mem_posThermoDomain_of_posPhysical hu).1, heq, hp_pos, hde_pos, hATT_ne, hc2_pos,
    hconv, by rw [consDensity_consVec]; norm_num, by rw [consDensity_consVec]; norm_num,
    by rw [hT₁_eq]; norm_num, by rw [hT₂_eq]; norm_num, hmem, hsiadg_P, hsiadg_G, hdm,
    by rw [hdm]; exact lt_irrefl 0⟩

private lemma strictConvexOn_sub_one_pow_four :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun v : ℝ ↦ (v - 1) ^ 4) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  let u := x - 1
  let w := y - 1
  have huw : u ≠ w := fun h ↦ hxy (by dsimp [u, w] at h; linarith)
  have hlin : a * x + b * y - 1 = a * u + b * w := by
    calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
      _ = a * (x - 1) + b * (y - 1) := by ring
  have h1 : (a * u + b * w) ^ 2 < a * u ^ 2 + b * w ^ 2 := by
    have hdiff : (a * u ^ 2 + b * w ^ 2) - (a * u + b * w) ^ 2 = a * b * (u - w) ^ 2 := by
      have hscale : a * u ^ 2 + b * w ^ 2 = (a + b) * (a * u ^ 2 + b * w ^ 2) := by
        rw [hab, one_mul]
      linarith [show (a + b) * (a * u ^ 2 + b * w ^ 2) - (a * u + b * w) ^ 2 =
        a * b * (u - w) ^ 2 from by ring]
    have := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huw))
    linarith
  have h2 : (a * u + b * w) ^ 4 < (a * u ^ 2 + b * w ^ 2) ^ 2 := by
    have hpow := pow_lt_pow_left₀ h1 (sq_nonneg _) (by decide : 2 ≠ 0)
    linarith [show ((a * u + b * w) ^ 2) ^ 2 = (a * u + b * w) ^ 4 from by ring]
  have h3 : (a * u ^ 2 + b * w ^ 2) ^ 2 ≤ a * u ^ 4 + b * w ^ 4 := by
    have hdiff2 : (a * u ^ 4 + b * w ^ 4) - (a * u ^ 2 + b * w ^ 2) ^ 2 =
        a * b * (u ^ 2 - w ^ 2) ^ 2 := by
      have hscale : a * u ^ 4 + b * w ^ 4 = (a + b) * (a * u ^ 4 + b * w ^ 4) := by
        rw [hab, one_mul]
      linarith [show (a + b) * (a * u ^ 4 + b * w ^ 4) - (a * u ^ 2 + b * w ^ 2) ^ 2 =
        a * b * (u ^ 2 - w ^ 2) ^ 2 from by ring]
    have := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (u ^ 2 - w ^ 2))
    linarith
  simp only [smul_eq_mul]
  rw [hlin]
  exact h2.trans_le h3

/-- Counterexample for Proposition 3 under strict convexity with vanishing diagonal second
derivative: `A(τ) = (τ 1) * (((τ 0)⁻¹ - 1)^4 - (τ 0)⁻¹) - (τ 1) * log (τ 1)` on the open
physical domain `U = {u | 3 / 4 < consDensity u ∧ 0 < consInternalEnergyDensity u}` and
`T(u) = (E - k)/ρ` is `C^∞` on `TSet = {τ | 3 / 4 < τ 0 ∧ 0 < τ 1}`, satisfies `e = T`,
`∂e/∂T = 1 > 0`, `p(τ) = T (1 - 4 ((τ 0)⁻¹ - 1)^3) > 0` (`p = T` at `ρ = 1`),
`∂²A/∂T² = -1/T ≠ 0`, `c² > 0`, and strict convexity in `v = 1/ρ` on `(0, ∞)` for `0 < T`, yet
at `ρ₁ = ρ₂ = 1`, `∂²A/∂v²(1) = 0` makes both `siadg` density-components vanish, giving
`densityMean = 0` (`0/0 = 0` under totalized division). -/
theorem prop3_densityMean_pos_counterexample_strictConvex_diag :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (TSet : Set (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u₁ u₂ : EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ IsOpen TSet ∧ ContDiffOn ℝ (⊤ : WithTop ℕ∞) A TSet ∧
      u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ≠ u₂ ∧
      (∀ u ∈ U, 0 < consDensity u ∧ 0 < T u) ∧
      ContDiffOn ℝ 1 T U ∧
      (∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet) ∧
      (∀ u ∈ U, consInternalEnergyDensity u =
        consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u))) ∧
      (∀ τ ∈ TSet, 0 < helmholtzPressure A τ) ∧
      (∀ τ ∈ TSet,
        0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 (τ.ofLp 0) t)) (τ.ofLp 1)) ∧
      (∀ τ ∈ TSet, partialSpace 1 (partialSpace 1 A) τ ≠ 0) ∧
      (∀ τ ∈ TSet, 0 < helmholtzSoundSpeedSq A τ) ∧
      (∀ temp : ℝ, 0 < temp → StrictConvexOn ℝ (Set.Ioi 0) (specificVolumeHelmholtz A temp)) ∧
      0 < consDensity u₁ ∧ 0 < consDensity u₂ ∧ 0 < T u₁ ∧ 0 < T u₂ ∧
      consDensity u₁ = 1 ∧ consDensity u₂ = 1 ∧
      (∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂),
        vec2 ρ (T u₁) ∈ TSet ∧ vec2 ρ (T u₂) ∈ TSet) ∧
      (∀ temp : ℝ, deriv (deriv (specificVolumeHelmholtz A temp)) 1 = 0) ∧
      (siadg (pBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 ∧
      (siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 ∧
      densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ = 0 ∧
      ¬ 0 < densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ := by
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | 3 / 4 < consDensity u ∧ 0 < consInternalEnergyDensity u}
  let TSet : Set (EuclideanSpace ℝ (Fin 2)) := {τ | 3 / 4 < τ.ofLp 0 ∧ 0 < τ.ofLp 1}
  let A : EuclideanSpace ℝ (Fin 2) → ℝ := fun τ ↦
    τ.ofLp 1 * (((τ.ofLp 0)⁻¹ - 1) ^ 4 - (τ.ofLp 0)⁻¹) - τ.ofLp 1 * Real.log (τ.ofLp 1)
  let T : EuclideanSpace ℝ (Fin 3) → ℝ := consSpecificInternalEnergy
  let u₁ : EuclideanSpace ℝ (Fin 3) := consVec 1 0 1
  let u₂ : EuclideanSpace ℝ (Fin 3) := consVec 1 0 2
  have hU_open : IsOpen U := by
    have hopen1 : IsOpen {u : EuclideanSpace ℝ (Fin 3) | (3 / 4 : ℝ) < consDensity u} :=
      isOpen_Ioi.preimage contDiff_consDensity.continuous
    have hcont_int : ContinuousOn (consInternalEnergyDensity (d := 1))
        {u : EuclideanSpace ℝ (Fin 3) | (3 / 4 : ℝ) < consDensity u} := by
      have heq_fun : (consInternalEnergyDensity (d := 1)) =
          fun u ↦ consTotalEnergy u - consKineticEnergy u := by
        ext u; rw [consTotalEnergy_eq_internal_add_kinetic u]; ring
      rw [heq_fun]
      exact contDiff_consTotalEnergy.continuous.continuousOn.sub
        ((contDiffOn_consKineticEnergy.continuousOn).mono
          fun _ (hu : (3 / 4 : ℝ) < _) ↦ (by linarith [hu] : (0 : ℝ) < _).ne')
    exact hcont_int.isOpen_inter_preimage hopen1 isOpen_Ioi
  have hTSet_open : IsOpen TSet :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hτ0_ne : ∀ τ ∈ TSet, τ.ofLp 0 ≠ 0 :=
    fun _ hτ ↦ (by linarith [hτ.1] : (0 : ℝ) < _).ne'
  have hτ1_ne : ∀ τ ∈ TSet, τ.ofLp 1 ≠ 0 := fun _ hτ ↦ hτ.2.ne'
  have hA_smooth : ContDiffOn ℝ (⊤ : WithTop ℕ∞) A TSet :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
      (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.inv hτ0_ne).sub
        contDiffOn_const).pow 4).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.inv hτ0_ne))).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
        ((contDiffOn_log_coord 1).mono fun _ hτ ↦ ⟨by linarith [hτ.1], hτ.2⟩))
  have hA_C2 : ContDiffOn ℝ 2 A TSet := hA_smooth.of_le (by simp)
  have hT_C1 : ContDiffOn ℝ 1 T U :=
    contDiffOn_consSpecificInternalEnergy_of_pos fun _ hu ↦ by linarith [hu.1]
  have hU_pos : ∀ u ∈ U, 0 < consDensity u ∧ 0 < T u := fun u hu ↦
    ⟨by linarith [hu.1], by
      rw [show T u = consInternalEnergyDensity u / consDensity u from
        consSpecificInternalEnergy_apply u]
      exact div_pos hu.2 (by linarith [hu.1])⟩
  have hTmem : ∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet := fun u hu ↦
    ⟨by simpa [vec2_zero] using hu.1, by simpa [vec2_one] using (hU_pos u hu).2⟩
  have hpartials : ∀ {ρ temp : ℝ}, ρ ≠ 0 → temp ≠ 0 →
      partialSpace 0 A (vec2 ρ temp) =
        temp * (ρ ^ 2)⁻¹ * (1 - 4 * (ρ⁻¹ - 1) ^ 3) ∧
      partialSpace 1 A (vec2 ρ temp) =
        (ρ⁻¹ - 1) ^ 4 - ρ⁻¹ - (Real.log temp + 1) := by
    intro ρ temp hρ htemp
    let τ := vec2 ρ temp
    have hp0 := hasFDerivAt_proj_apply 0 τ
    have hp1 := hasFDerivAt_proj_apply 1 τ
    have hinv := (hasFDerivAt_inv (by simpa [τ, vec2_zero] using hρ)).comp τ hp0
    have hlog := (Real.hasDerivAt_log (by simpa [τ, vec2_one] using htemp)).hasFDerivAt.comp
      τ hp1
    have hA : HasFDerivAt A _ τ :=
      (hp1.mul (((hinv.sub_const 1).pow 4).sub hinv)).sub (hp1.mul hlog)
    refine ⟨?_, ?_⟩
    · rw [partialSpace_apply, hA.fderiv]
      simp [τ, vec2_zero, vec2_one]
      ring
    · rw [partialSpace_apply, hA.fderiv]
      simp [τ, vec2_zero, vec2_one]
      field_simp [htemp]; ring
  have he_val : ∀ {ρ temp : ℝ}, ρ ≠ 0 → temp ≠ 0 →
      helmholtzInternalEnergy A (vec2 ρ temp) = temp := by
    intro ρ temp hρ htemp
    rw [helmholtzInternalEnergy_apply, (hpartials hρ htemp).2]
    simp only [A, vec2_zero, vec2_one]
    ring
  have heq : ∀ u ∈ U, consInternalEnergyDensity u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) := by
    intro u hu
    obtain ⟨hρu, hTu⟩ := hU_pos u hu
    rw [he_val hρu.ne' hTu.ne',
      show T u = consInternalEnergyDensity u / consDensity u from
        consSpecificInternalEnergy_apply u,
      mul_div_cancel₀ _ hρu.ne']
  have hfac_pos : ∀ {ρ : ℝ}, 3 / 4 < ρ → 0 < 1 - 4 * (ρ⁻¹ - 1) ^ 3 := by
    intro ρ hρ
    have hinv_lt : ρ⁻¹ < 4 / 3 := by
      have h34 : (0 : ℝ) < 3 / 4 := by norm_num
      have := inv_strictAnti₀ h34 hρ
      norm_num at this
      exact this
    let w := ρ⁻¹ - 1
    have hw_lt : w < 1 / 3 := by dsimp [w]; linarith
    have hcub : w ^ 3 < 1 / 27 := by
      have hpos_prod : 0 < (1 / 3 - w) * ((w + 1 / 6) ^ 2 + 1 / 12) :=
        mul_pos (by linarith) (by positivity)
      linarith
    have : 4 * w ^ 3 < 1 := by linarith
    exact sub_pos.mpr this
  have hp_pos : ∀ τ ∈ TSet, 0 < helmholtzPressure A τ := by
    intro τ hτ
    have h0 := hτ0_ne τ hτ
    have h1 := hτ1_ne τ hτ
    rw [← vec2_eta τ, helmholtzPressure_apply, (hpartials h0 h1).1]
    simp only [vec2_zero]
    have hp_eq : τ.ofLp 0 ^ 2 *
          (τ.ofLp 1 * (τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3)) =
        τ.ofLp 1 * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) := by
      field_simp [h0]
    rw [hp_eq]
    exact mul_pos hτ.2 (hfac_pos hτ.1)
  have hde_pos : ∀ τ ∈ TSet,
      0 < deriv (fun t ↦ helmholtzInternalEnergy A (vec2 (τ.ofLp 0) t)) (τ.ofLp 1) := by
    intro τ hτ
    have hev : (fun t ↦ helmholtzInternalEnergy A (vec2 (τ.ofLp 0) t)) =ᶠ[nhds (τ.ofLp 1)] id := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ.2] with t ht
      exact he_val (hτ0_ne τ hτ) ht.ne'
    rw [hev.deriv_eq, deriv_id]
    exact zero_lt_one
  have hATT_eq : ∀ τ ∈ TSet, partialSpace 1 (partialSpace 1 A) τ = -(τ.ofLp 1)⁻¹ := by
    intro τ hτ
    have hAt : ContDiffAt ℝ 2 A (vec2 (τ.ofLp 0) (τ.ofLp 1)) := by
      rw [vec2_eta]
      exact hA_C2.contDiffAt (hTSet_open.mem_nhds hτ)
    have hdiff1 := differentiableAt_partialSpace_of_contDiffAt_two 1 hAt
    have hev : (fun t ↦ partialSpace 1 A (vec2 (τ.ofLp 0) t)) =ᶠ[nhds (τ.ofLp 1)]
        fun t ↦ ((τ.ofLp 0)⁻¹ - 1) ^ 4 - (τ.ofLp 0)⁻¹ - (Real.log t + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ.2] with t ht
      exact (hpartials (hτ0_ne τ hτ) ht.ne').2
    have hd : HasDerivAt (fun t ↦ partialSpace 1 A (vec2 (τ.ofLp 0) t)) (-(τ.ofLp 1)⁻¹)
        (τ.ofLp 1) := by
      have h1 := (hasDerivAt_const (τ.ofLp 1) (((τ.ofLp 0)⁻¹ - 1) ^ 4 - (τ.ofLp 0)⁻¹)).fun_sub
        ((Real.hasDerivAt_log hτ.2.ne').fun_add (hasDerivAt_const (τ.ofLp 1) (1 : ℝ)))
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq hev
      ring
    have hres := partialSpace_one_vec2_eq_hasDerivAt hdiff1 hd
    rwa [vec2_eta] at hres
  have hATT_ne : ∀ τ ∈ TSet, partialSpace 1 (partialSpace 1 A) τ ≠ 0 := by
    intro τ hτ
    rw [hATT_eq τ hτ]
    exact neg_ne_zero.mpr (inv_ne_zero hτ.2.ne')
  have hc2_pos : ∀ τ ∈ TSet, 0 < helmholtzSoundSpeedSq A τ := by
    intro τ hτ
    have h0 := hτ0_ne τ hτ
    have h1 := hτ1_ne τ hτ
    have hAt : ContDiffAt ℝ 2 A (vec2 (τ.ofLp 0) (τ.ofLp 1)) := by
      rw [vec2_eta]
      exact hA_C2.contDiffAt (hTSet_open.mem_nhds hτ)
    have hdiff0 := differentiableAt_partialSpace_of_contDiffAt_two 0 hAt
    have h00_val :
        partialSpace 0 (partialSpace 0 A) τ =
          τ.ofLp 1 * (-2 * (τ.ofLp 0 ^ 3)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) +
            12 * (τ.ofLp 0 ^ 4)⁻¹ * ((τ.ofLp 0)⁻¹ - 1) ^ 2) := by
      have hopen_r : IsOpen {r : ℝ | (3 / 4 : ℝ) < r} := isOpen_Ioi
      have hev : (fun r ↦ partialSpace 0 A (vec2 r (τ.ofLp 1))) =ᶠ[nhds (τ.ofLp 0)]
          fun r ↦ τ.ofLp 1 * (r ^ 2)⁻¹ * (1 - 4 * (r⁻¹ - 1) ^ 3) := by
        filter_upwards [hopen_r.mem_nhds hτ.1] with r hr
        exact (hpartials (by linarith [hr] : (0 : ℝ) < r).ne' h1).1
      have hinv2 : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-2 * (τ.ofLp 0 ^ 3)⁻¹) (τ.ofLp 0) := by
        have hi := ((hasDerivAt_id' (τ.ofLp 0)).fun_pow 2).inv (pow_ne_zero 2 h0)
        refine hi.congr_deriv ?_
        norm_num; field_simp [h0]
      have hcub : HasDerivAt (fun r : ℝ ↦ 1 - 4 * (r⁻¹ - 1) ^ 3)
          (12 * (τ.ofLp 0 ^ 2)⁻¹ * ((τ.ofLp 0)⁻¹ - 1) ^ 2) (τ.ofLp 0) := by
        have hp3 := (((hasDerivAt_inv h0).sub_const 1).pow 3).const_mul 4
        have hs := (hasDerivAt_const (τ.ofLp 0) (1 : ℝ)).fun_sub hp3
        refine hs.congr_deriv ?_
        norm_num; field_simp [h0]; ring
      have hprod := (hinv2.const_mul (τ.ofLp 1)).fun_mul hcub
      have hd : HasDerivAt (fun r ↦ partialSpace 0 A (vec2 r (τ.ofLp 1)))
          (τ.ofLp 1 * (-2 * (τ.ofLp 0 ^ 3)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) +
            12 * (τ.ofLp 0 ^ 4)⁻¹ * ((τ.ofLp 0)⁻¹ - 1) ^ 2)) (τ.ofLp 0) := by
        refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
        field_simp [h0]
      have hres := partialSpace_zero_vec2_eq_hasDerivAt hdiff0 hd
      rwa [vec2_eta] at hres
    have h10_val : partialSpace 1 (partialSpace 0 A) τ =
        (τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) := by
      have hev : (fun t ↦ partialSpace 0 A (vec2 (τ.ofLp 0) t)) =ᶠ[nhds (τ.ofLp 1)]
          fun t ↦ t * ((τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hτ.2] with t ht
        rw [(hpartials h0 ht.ne').1]
        ring
      have hd : HasDerivAt (fun t ↦ partialSpace 0 A (vec2 (τ.ofLp 0) t))
          ((τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3)) (τ.ofLp 1) := by
        have h1 := (hasDerivAt_id' (τ.ofLp 1)).mul_const
          ((τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3))
        refine (h1.congr_deriv ?_).congr_of_eventuallyEq hev
        ring
      have hres := partialSpace_one_vec2_eq_hasDerivAt hdiff0 hd
      rwa [vec2_eta] at hres
    have h0_val : partialSpace 0 A τ =
        τ.ofLp 1 * (τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) := by
      have hres := (hpartials h0 h1).1
      rwa [vec2_eta] at hres
    rw [helmholtzSoundSpeedSq_apply, h0_val, h00_val, h10_val, hATT_eq τ hτ]
    have hsimp : 2 * τ.ofLp 0 * (τ.ofLp 1 * (τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3)) +
        τ.ofLp 0 ^ 2 * (τ.ofLp 1 * (-2 * (τ.ofLp 0 ^ 3)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) +
          12 * (τ.ofLp 0 ^ 4)⁻¹ * ((τ.ofLp 0)⁻¹ - 1) ^ 2)) -
        (τ.ofLp 0 * ((τ.ofLp 0 ^ 2)⁻¹ * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3))) ^ 2 / -(τ.ofLp 1)⁻¹ =
        12 * τ.ofLp 1 / τ.ofLp 0 ^ 2 * ((τ.ofLp 0)⁻¹ - 1) ^ 2 +
          τ.ofLp 1 / τ.ofLp 0 ^ 2 * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) ^ 2 := by
      field_simp [h0, h1]; ring
    rw [hsimp]
    have ht1 : 0 ≤ 12 * τ.ofLp 1 / τ.ofLp 0 ^ 2 * ((τ.ofLp 0)⁻¹ - 1) ^ 2 := by
      have := hτ.2
      positivity
    have ht2 : 0 < τ.ofLp 1 / τ.ofLp 0 ^ 2 * (1 - 4 * ((τ.ofLp 0)⁻¹ - 1) ^ 3) ^ 2 :=
      mul_pos (div_pos hτ.2 (sq_pos_of_pos (by linarith [hτ.1] : 0 < τ.ofLp 0)))
        (sq_pos_of_pos (hfac_pos hτ.1))
    linarith
  have hspec_eq : ∀ temp : ℝ,
      specificVolumeHelmholtz A temp =
        fun v : ℝ ↦ temp * ((v - 1) ^ 4 - v) - temp * Real.log temp := by
    intro temp; ext v; rw [specificVolumeHelmholtz_apply]; simp [A, vec2_zero, vec2_one]
  have hstrict_conv : ∀ temp : ℝ, 0 < temp →
      StrictConvexOn ℝ (Set.Ioi 0) (specificVolumeHelmholtz A temp) := by
    intro temp htemp
    rw [hspec_eq temp]
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h4 := strictConvexOn_sub_one_pow_four.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h4 ⊢
    have hmul : temp * ((a * x + b * y - 1) ^ 4) <
        temp * (a * (x - 1) ^ 4 + b * (y - 1) ^ 4) :=
      mul_lt_mul_of_pos_left h4 htemp
    have hlin : temp * ((a * x + b * y - 1) ^ 4 - (a * x + b * y)) - temp * Real.log temp <
        a * (temp * ((x - 1) ^ 4 - x) - temp * Real.log temp) +
          b * (temp * ((y - 1) ^ 4 - y) - temp * Real.log temp) := by
      calc temp * ((a * x + b * y - 1) ^ 4 - (a * x + b * y)) - temp * Real.log temp
          = temp * (a * x + b * y - 1) ^ 4 - temp * (a * x + b * y) -
              (a + b) * (temp * Real.log temp) := by rw [hab, one_mul]; ring
        _ < temp * (a * (x - 1) ^ 4 + b * (y - 1) ^ 4) - temp * (a * x + b * y) -
              (a + b) * (temp * Real.log temp) := by linarith
        _ = a * (temp * ((x - 1) ^ 4 - x) - temp * Real.log temp) +
              b * (temp * ((y - 1) ^ 4 - y) - temp * Real.log temp) := by ring
    exact hlin
  have hsnd_zero : ∀ temp : ℝ, deriv (deriv (specificVolumeHelmholtz A temp)) 1 = 0 := by
    intro temp
    have hd1 : deriv (fun v : ℝ ↦ temp * ((v - 1) ^ 4 - v) - temp * Real.log temp) =
        fun v : ℝ ↦ temp * (4 * (v - 1) ^ 3 - 1) := by
      ext v
      have hdv : HasDerivAt (fun v : ℝ ↦ temp * ((v - 1) ^ 4 - v) - temp * Real.log temp)
          (temp * (4 * (v - 1) ^ 3 - 1)) v := by
        have hd0 := (((((hasDerivAt_id' v).sub_const 1).fun_pow 4).fun_sub
          (hasDerivAt_id' v)).const_mul temp).fun_sub (hasDerivAt_const v (temp * Real.log temp))
        exact hd0.congr_deriv (by norm_num)
      rw [hdv.deriv]
    rw [hspec_eq temp, hd1]
    have hd2 : HasDerivAt (fun v : ℝ ↦ temp * (4 * (v - 1) ^ 3 - 1))
        (temp * (4 * (3 * (1 - 1) ^ 2 * 1))) 1 :=
      ((((((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 3).const_mul 4).sub_const 1).const_mul temp)
    rw [hd2.deriv]
    ring
  have hρ₁_eq : consDensity u₁ = 1 := consDensity_consVec _ _ _
  have hρ₂_eq : consDensity u₂ = 1 := consDensity_consVec _ _ _
  have hu₁_mem : u₁ ∈ U := by
    have hkin : consKineticEnergy u₁ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₁
    rw [consTotalEnergy_consVec, hkin] at htot
    exact ⟨by rw [hρ₁_eq]; norm_num, by linarith⟩
  have hu₂_mem : u₂ ∈ U := by
    have hkin : consKineticEnergy u₂ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₂
    rw [consTotalEnergy_consVec, hkin] at htot
    exact ⟨by rw [hρ₂_eq]; norm_num, by linarith⟩
  have hT₁_eq : T u₁ = 1 := by
    have hkin : consKineticEnergy u₁ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₁
    rw [consTotalEnergy_consVec, hkin] at htot
    rw [show T u₁ = consInternalEnergyDensity u₁ / consDensity u₁ from
      consSpecificInternalEnergy_apply u₁, hρ₁_eq]
    linarith
  have hT₂_eq : T u₂ = 2 := by
    have hkin : consKineticEnergy u₂ = 0 := by
      rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
    have htot := consTotalEnergy_eq_internal_add_kinetic u₂
    rw [consTotalEnergy_consVec, hkin] at htot
    rw [show T u₂ = consInternalEnergyDensity u₂ / consDensity u₂ from
      consSpecificInternalEnergy_apply u₂, hρ₂_eq]
    linarith
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    have hT := congrArg T h
    linarith
  have hmem : ∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂),
      vec2 ρ (T u₁) ∈ TSet ∧ vec2 ρ (T u₂) ∈ TSet := by
    intro ρ hρ
    rw [hρ₁_eq, hρ₂_eq, Set.uIcc_self] at hρ
    rcases Set.mem_singleton_iff.mp hρ with rfl
    exact ⟨⟨by simp [vec2_zero]; norm_num, by simp [vec2_one, hT₁_eq]⟩,
      ⟨by simp [vec2_zero]; norm_num, by simp [vec2_one, hT₂_eq]⟩⟩
  have hpartial_P : ∀ temp : ℝ, 0 < temp →
      partialSpace 0 (pBetaOfRhoBeta A) (vec2 1 temp⁻¹) = 0 := by
    intro temp htemp
    rw [partialSpace_zero_pBeta_eq_specificVolume_snd_deriv hTSet_open hA_C2
      ⟨by simp [vec2_zero]; norm_num, by simpa [vec2_one] using htemp⟩ one_ne_zero htemp.ne',
      inv_one, hsnd_zero temp, mul_zero]
  have hpartial_G : ∀ temp : ℝ, 0 < temp →
      partialSpace 0 (gBetaOfRhoBeta A) (vec2 1 temp⁻¹) = 0 := by
    intro temp htemp
    rw [partialSpace_zero_gBeta_eq_specificVolume_snd_deriv hTSet_open hA_C2
      ⟨by simp [vec2_zero]; norm_num, by simpa [vec2_one] using htemp⟩ one_ne_zero htemp.ne',
      inv_one, hsnd_zero temp, mul_zero]
  have hsiadg_P :
      (siadg (pBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 := by
    rw [rhoBetaOfState_apply, rhoBetaOfState_apply, hρ₁_eq, hρ₂_eq, hT₁_eq, hT₂_eq,
      siadg_zero_apply]
    simp only [vec2_zero, vec2_one, ite_true]
    rw [hpartial_P 1 (by norm_num), hpartial_P 2 (by norm_num)]
    ring
  have hsiadg_G :
      (siadg (gBetaOfRhoBeta A) (rhoBetaOfState T u₁) (rhoBetaOfState T u₂)).ofLp 0 = 0 := by
    rw [rhoBetaOfState_apply, rhoBetaOfState_apply, hρ₁_eq, hρ₂_eq, hT₁_eq, hT₂_eq,
      siadg_zero_apply]
    simp only [vec2_zero, vec2_one, ite_true]
    rw [hpartial_G 1 (by norm_num), hpartial_G 2 (by norm_num)]
    ring
  have hdm : densityMean (siadg (pBetaOfRhoBeta A)) (siadg (gBetaOfRhoBeta A)) T u₁ u₂ = 0 := by
    rw [densityMean_apply, hsiadg_P, hsiadg_G, zero_div]
  exact ⟨U, TSet, A, T, u₁, u₂, hU_open, hTSet_open, hA_smooth, hu₁_mem, hu₂_mem, hu_ne,
    hU_pos, hT_C1, hTmem, heq, hp_pos, hde_pos, hATT_ne, hc2_pos, hstrict_conv,
    by rw [hρ₁_eq]; norm_num, by rw [hρ₂_eq]; norm_num, by rw [hT₁_eq]; norm_num,
    by rw [hT₂_eq]; norm_num, hρ₁_eq, hρ₂_eq, hmem, hsnd_zero, hsiadg_P, hsiadg_G, hdm,
    by rw [hdm]; exact lt_irrefl 0⟩

/-! ## Simultaneous Non-Vacuity Witness -/

/-- Simultaneous non-vacuity witness showing the sharp hypotheses of Propositions 1, 2, and 3
hold together for the `C^∞` Helmholtz energy `A(ρ, T) = T log ρ - T log T` on the open
physical domain `U = {u | 0 < consDensity u ∧ 0 < consInternalEnergyDensity u}`. -/
theorem fluxAnalysis_nonvacuous :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (TSet Z : Set (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) → ℝ) (p T : EuclideanSpace ℝ (Fin 3) → ℝ)
      (dgP dgG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ IsOpen TSet ∧ IsOpen Z ∧ U.Nonempty ∧
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) A TSet ∧
      (∀ u ∈ U, 0 < consDensity u ∧ 0 < T u) ∧
      (∀ u ∈ U, vec2 (consDensity u) (T u) ∈ TSet ∧ rhoBetaOfState T u ∈ Z) ∧
      (∀ u ∈ U, consInternalEnergyDensity u =
        consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u))) ∧
      (∀ u ∈ U, p u = helmholtzPressure A (vec2 (consDensity u) (T u))) ∧
      IsSymmetricDiscreteGradientOn Z (pBetaOfRhoBeta A) dgP ∧
      IsSymmetricDiscreteGradientOn Z (gBetaOfRhoBeta A) dgG ∧
      (∀ u ∈ U, partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0) ∧
      (∀ ρ temp : ℝ, 0 < ρ → 0 < temp →
        0 < deriv (deriv (specificVolumeHelmholtz A temp)) ρ⁻¹) ∧
      IsConsistentFlux U (realGasEulerFlux p 0) (keepDGFlux p dgP dgG T 0) ∧
      IsSymmetricFlux U (keepDGFlux p dgP dgG T 0) ∧
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, 0 < densityMean dgP dgG T u₁ u₂) := by
  let A : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun τ ↦ τ.ofLp 1 * Real.log (τ.ofLp 0) - τ.ofLp 1 * Real.log (τ.ofLp 1)
  let T : EuclideanSpace ℝ (Fin 3) → ℝ := consSpecificInternalEnergy
  let p : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun u ↦ helmholtzPressure A (vec2 (consDensity u) (T u))
  let dgP := siadg (pBetaOfRhoBeta A)
  let dgG := siadg (gBetaOfRhoBeta A)
  have hu₀_mem : consVec 1 (0 : EuclideanSpace ℝ (Fin 1)) 1 ∈ posPhysicalStates :=
    ⟨by rw [consDensity_consVec]; norm_num, by
      have htot := consTotalEnergy_eq_internal_add_kinetic
        (consVec 1 (0 : EuclideanSpace ℝ (Fin 1)) 1)
      have hkin : consKineticEnergy (consVec 1 (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 := by
        rw [consKineticEnergy_eq_div, consMomentum_consVec, norm_zero]; norm_num
      rw [consTotalEnergy_consVec, hkin] at htot
      linarith⟩
  have hA_smooth : ContDiffOn ℝ (⊤ : WithTop ℕ∞) A posThermoDomain :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
      (contDiffOn_log_coord 0)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
        (contDiffOn_log_coord 1))
  have hA_C2 : ContDiffOn ℝ 2 A posThermoDomain := hA_smooth.of_le (by simp)
  have hpartial1 : ∀ τ ∈ posThermoDomain,
      partialSpace 1 A τ = Real.log (τ.ofLp 0) - (Real.log (τ.ofLp 1) + 1) := by
    intro τ hτ
    have hp0 := hasFDerivAt_proj_apply 0 τ
    have hp1 := hasFDerivAt_proj_apply 1 τ
    have hlog0 := (Real.hasDerivAt_log hτ.1.ne').hasFDerivAt.comp τ hp0
    have hlog1 := (Real.hasDerivAt_log hτ.2.ne').hasFDerivAt.comp τ hp1
    have hA : HasFDerivAt A _ τ := (hp1.mul hlog0).sub (hp1.mul hlog1)
    rw [partialSpace_apply, hA.fderiv]
    simp
    field_simp [hτ.2.ne']
    ring
  have heq : ∀ u ∈ posPhysicalStates, consInternalEnergyDensity u =
      consDensity u * helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) := by
    intro u hu
    obtain ⟨hρu, _⟩ := pos_density_temp_of_mem hu
    have he_eq : helmholtzInternalEnergy A (vec2 (consDensity u) (T u)) = T u := by
      rw [helmholtzInternalEnergy_apply,
        hpartial1 (vec2 (consDensity u) (T u)) (mem_posThermoDomain_of_posPhysical hu).1]
      simp only [A, vec2_zero, vec2_one]
      ring
    rw [he_eq, show T u = consInternalEnergyDensity u / consDensity u from
      consSpecificInternalEnergy_apply u, mul_div_cancel₀ _ hρu.ne']
  obtain ⟨hdgP_symm, hdgG_symm⟩ := siadg_symm_on_posThermoDomain hA_C2
  have hsnd_pos : ∀ ρ temp : ℝ, 0 < ρ → 0 < temp →
      0 < deriv (deriv (specificVolumeHelmholtz A temp)) ρ⁻¹ := by
    intro ρ temp hρ htemp
    have hderiv1 : ∀ v ∈ Set.Ioi (0 : ℝ),
        deriv (specificVolumeHelmholtz A temp) v = -temp * v⁻¹ := by
      intro v hv
      have hev : specificVolumeHelmholtz A temp =ᶠ[nhds v]
          fun w ↦ -temp * Real.log w - temp * Real.log temp :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hv) fun w _ ↦ by
          rw [specificVolumeHelmholtz_apply]; simp only [A, vec2_zero, vec2_one, Real.log_inv]; ring
      rw [hev.deriv_eq, (((Real.hasDerivAt_log hv.ne').const_mul (-temp)).sub_const
        (temp * Real.log temp)).deriv]
    have hev_deriv1 : deriv (specificVolumeHelmholtz A temp) =ᶠ[nhds ρ⁻¹]
        fun v ↦ -temp * v⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (inv_pos.mpr hρ)) hderiv1
    rw [hev_deriv1.deriv_eq, ((hasDerivAt_inv (inv_pos.mpr hρ).ne').const_mul (-temp)).deriv,
      show -temp * -(ρ⁻¹ ^ 2)⁻¹ = temp * ρ ^ 2 from by field_simp]
    positivity
  have hnondeg : ∀ u ∈ posPhysicalStates,
      partialSpace 0 (gBetaOfRhoBeta A) (rhoBetaOfState T u) ≠ 0 := by
    intro u hu
    obtain ⟨hρu, hTu⟩ := pos_density_temp_of_mem hu
    rw [rhoBetaOfState_apply]
    exact (partialSpace_zero_gBeta_pos isOpen_posThermoDomain hA_C2
      (mem_posThermoDomain_of_posPhysical hu).1 hρu hTu
      (hsnd_pos (consDensity u) (T u) hρu hTu)).ne'
  have hcons := keepDGFlux_isConsistentFlux_of_snd_deriv_ne_zero isOpen_posThermoDomain hA_C2 p
    (fun _ hu ↦ (pos_density_temp_of_mem hu).1) (fun _ hu ↦ (pos_density_temp_of_mem hu).2)
    (fun _ hu ↦ (mem_posThermoDomain_of_posPhysical hu).1)
    (fun _ hu ↦ (mem_posThermoDomain_of_posPhysical hu).2) heq
    ((isSymmetricDiscreteGradientOn_iff posThermoDomain _ dgP).mp hdgP_symm).1
    ((isSymmetricDiscreteGradientOn_iff posThermoDomain _ dgG).mp hdgG_symm).1
    (fun u hu ↦ (hsnd_pos (consDensity u) (T u) (pos_density_temp_of_mem hu).1
      (pos_density_temp_of_mem hu).2).ne') 0
  have hsymm := keepDGFlux_isSymmetricFlux_of_discreteGradient p T
    (fun _ hu ↦ (mem_posThermoDomain_of_posPhysical hu).2) hdgP_symm hdgG_symm 0
  have hdm_pos : ∀ u₁ ∈ posPhysicalStates, ∀ u₂ ∈ posPhysicalStates,
      0 < densityMean dgP dgG T u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨hρ₁, hT₁⟩ := pos_density_temp_of_mem hu₁
    obtain ⟨hρ₂, hT₂⟩ := pos_density_temp_of_mem hu₂
    have hρ_seg : ∀ ρ ∈ Set.uIcc (consDensity u₁) (consDensity u₂), 0 < ρ := fun ρ hρ ↦
      (Set.mem_uIcc.mp hρ).elim (fun h ↦ hρ₁.trans_le h.1) (fun h ↦ hρ₂.trans_le h.1)
    refine densityMean_pos_siadg isOpen_posThermoDomain hA_C2 T hρ₁ hρ₂ hT₁ hT₂
      (fun ρ hρ ↦ ⟨⟨by rw [vec2_zero]; exact hρ_seg ρ hρ, by rw [vec2_one]; exact hT₁⟩,
        ⟨by rw [vec2_zero]; exact hρ_seg ρ hρ, by rw [vec2_one]; exact hT₂⟩⟩) ?_
    intro ρ hρ temp htemp
    rcases Set.mem_insert_iff.mp htemp with rfl | htemp2
    · exact hsnd_pos ρ (T u₁) (hρ_seg ρ hρ) hT₁
    · rw [Set.mem_singleton_iff.mp htemp2]
      exact hsnd_pos ρ (T u₂) (hρ_seg ρ hρ) hT₂
  exact ⟨posPhysicalStates, posThermoDomain, posThermoDomain, A, p, T, dgP, dgG,
    isOpen_posPhysicalStates, isOpen_posThermoDomain, isOpen_posThermoDomain, ⟨_, hu₀_mem⟩,
    hA_smooth, fun _ hu ↦ pos_density_temp_of_mem hu,
    fun _ hu ↦ mem_posThermoDomain_of_posPhysical hu, heq, fun _ _ ↦ rfl, hdgP_symm, hdgG_symm,
    hnondeg, hsnd_pos, hcons, hsymm, hdm_pos⟩

end

end

end Papers.arxiv_2603_15112
