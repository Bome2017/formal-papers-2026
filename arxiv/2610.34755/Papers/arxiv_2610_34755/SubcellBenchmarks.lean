module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.AcousticTensor
public import Papers.arxiv_2610_34755.SubcellLimiter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multi-Element Subcell-Blending Joint Non-Vacuity and Physical Benchmark Instantiations

This module provides end-to-end joint non-vacuity and physical benchmark instantiations for the
global and local subcell limiters (`Papers.arxiv_2610_34755.SubcellLimiter`) in Lean under
standard Lean axioms:
* `subcell_blending_2x2_joint_nonvacuity`: simultaneous `N = 2` non-vacuity instantiation of
  `thm_SC_companion_blending`, `blended_degreeDependentIndicator_const_recovery`,
  `local_subcell_blend_companion`, and `localBlendedSubcellRHS_global_Y_balance` on both
  `periodicCartesianDGMesh2x2` (`bdryFaces = ∅`) and `openCartesianDGMesh2x2` (`bdryFaces.Nonempty`)
  using distinct admissible non-hydrostatic states and genuinely fractional blending weights;
* Section 7.2.2 five-wave Barton–Romenski copper Riemann problem
  (`rp2CopperEOS`, `rp2StateL`, `rp2StateR`, `rp2_copper_riemann_joint_nonvacuity`);
* Section 7.2.3 seven-wave active-`J` Riemann problem
  (`rp3GasEOS`, `rp3StateL`, `rp3StateR`, `rp3_seven_wave_activeJ_nonvacuity`);
* Section 7.5 elastoplastic cylindrical shock relaxation stiffness and yield-scaling laws
  (`cylindricalPlasticTau1`, `cylindricalNodalSourceRate`, `cylindricalSourceStepBound`,
  `cylindrical_elastoplastic_relaxation_properties`).

## Main declarations

* `Papers.arxiv_2610_34755.subcell_blending_2x2_joint_nonvacuity`.
* `Papers.arxiv_2610_34755.rp2_copper_riemann_joint_nonvacuity`,
  `Papers.arxiv_2610_34755.rp3_seven_wave_activeJ_nonvacuity`,
  `Papers.arxiv_2610_34755.cylindrical_elastoplastic_relaxation_properties`.

## Source correspondence

* Sections 5.1–5.3,
  Section 7.2.2 (`\label{sec:rp2}`, `\eqref{eq:RP2-material}`, `\eqref{eq:RP2-data}`),
  Section 7.2.3 (`\label{sec:rp3}`, `\eqref{eq:RP3-data}`, `\eqref{eq:RP3-distortion-data}`), and
  Section 7.5 (`\label{sec:cylindrical-shock}`, `\eqref{eq:cylindrical-shock-relaxation}`,
  `\eqref{eq:cylindrical-shock-source-step}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState
local notation "SubLFX" => fun N ↦ Fin N → Fin (N + 1) → ℝ
local notation "SubLFY" => fun N ↦ Fin (N + 1) → Fin N → ℝ
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Vec3" => Fin 3 → ℝ

private theorem linear_traj_hasDerivAt_A (U₀ R : ReducedGPRState) (r s : Fin 3) :
    HasDerivAt (fun τ : ℝ ↦ (U₀ + τ • R).A r s) (R.A r s) 0 :=
  (((hasDerivAt_id (0 : ℝ)).mul_const (R.A r s)).const_add (U₀.A r s)).congr_deriv (one_mul _)

private theorem shearInvariant_smul_one (c : ℝ) : shearInvariant (c • (1 : Mat3)) = 0 := by
  have hdev : distortionDev (c • (1 : Mat3)) = 0 := by
    rw [distortionDev_def, distortionMetric_def, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Elasticity.deviatoric_def,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; ring
    · rw [Matrix.one_apply_ne hij]; ring
  rw [shearInvariant_def, hdev, frobeniusNormSq_zero]

/-! ### 1. Multi-Element `2 × 2` Subcell-Blending Joint Non-Vacuity (§5.1–§5.3) -/

section SubcellMeshNonVacuity

private noncomputable def sbGasEOS : StiffenedGasEOS :=
  { ρ₀ := 1, T₀ := 1, c_v := 1, γ := 7 / 5, p_inf := 0, c_s := 1, c_h := 1, τ₁ := 1, τ₂ := 1 }

private noncomputable def sbStateA : ReducedGPRState :=
  { Y := { m := ![2, 0, 0], totalEnergy := 10 }, A := Matrix.diagonal ![2, 1, 1], J := 0 }

private noncomputable def sbStateB : ReducedGPRState :=
  { Y := { m := ![0, 3, 0], totalEnergy := 50 }, A := Matrix.diagonal ![1, 3, 1], J := ![1, 0, 0] }

private theorem sbStates_admissible_and_nonhydrostatic :
    let C := stiffenedGasGPRClosure sbGasEOS
    IsIsochoricSource C.sourceA ∧
    C.IsAdmissible sbStateA ∧
    C.IsAdmissible sbStateB ∧
    shearInvariant sbStateA.A = 6 ∧
    shearInvariant sbStateB.A = 128 / 3 ∧
    sbStateB.J ≠ 0 ∧
    sbStateA ≠ sbStateB := by
  intro C
  have hdetA : sbStateA.A.det = 2 := by
    change (Matrix.diagonal (![2, 1, 1] : Vec3)).det = 2
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hdetB : sbStateB.A.det = 3 := by
    change (Matrix.diagonal (![1, 3, 1] : Vec3)).det = 3
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hρA : recoveredDensity C.ρ₀ sbStateA = 2 := by
    rw [recoveredDensity_def, show C.ρ₀ = 1 from rfl, hdetA, one_mul]
  have hρB : recoveredDensity C.ρ₀ sbStateB = 3 := by
    rw [recoveredDensity_def, show C.ρ₀ = 1 from rfl, hdetB, one_mul]
  have hvA : recoveredVelocity 1 sbStateA = ![1, 0, 0] := by
    rw [recoveredVelocity_def, recoveredDensity_def, hdetA]
    ext r; fin_cases r <;> norm_num [sbStateA]
  have hvB : recoveredVelocity 1 sbStateB = ![0, 1, 0] := by
    rw [recoveredVelocity_def, recoveredDensity_def, hdetB]
    ext r; fin_cases r <;> norm_num [sbStateB]
  have hpsiA : shearInvariant sbStateA.A = 6 := by
    rw [shearInvariant_def, distortionDev_def, distortionMetric_def, frobeniusNormSq_def,
      frobeniusInner_def]
    simp [sbStateA, Elasticity.deviatoric_apply, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hpsiB : shearInvariant sbStateB.A = 128 / 3 := by
    rw [shearInvariant_def, distortionDev_def, distortionMetric_def, frobeniusNormSq_def,
      frobeniusInner_def]
    simp [sbStateB, Elasticity.deviatoric_apply, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hnhA : nonHydroSpecificEnergy ![1, 0, 0] 1 1 sbStateA.A sbStateA.J = 2 := by
    rw [nonHydroSpecificEnergy_def, hpsiA]
    simp [sbStateA, dotProduct, Fin.sum_univ_three]; norm_num
  have hnhB : nonHydroSpecificEnergy ![0, 1, 0] 1 1 sbStateB.A sbStateB.J = 35 / 3 := by
    rw [nonHydroSpecificEnergy_def, hpsiB]
    simp [sbStateB, dotProduct, Fin.sum_univ_three]; norm_num
  have hTA : C.temperature sbStateA = 3 := by
    dsimp [C, sbGasEOS]; rw [hdetA, hvA, hnhA]; dsimp [sbStateA]; norm_num
  have hTB : C.temperature sbStateB = 5 := by
    dsimp [C, sbGasEOS]; rw [hdetB, hvB, hnhB]; dsimp [sbStateB]; norm_num
  have hJne : sbStateB.J ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp [sbStateB] at h
  have hne : sbStateA ≠ sbStateB := fun h ↦ by
    have hd := congrArg (recoveredDensity C.ρ₀) h
    rw [hρA, hρB] at hd; norm_num at hd
  exact ⟨isIsochoricSource_stiffenedGasGPRClosure sbGasEOS,
    (by rw [GPRClosure.isAdmissible_iff]
        exact ⟨zero_lt_one, by linarith [hdetA], by linarith [hTA]⟩),
    (by rw [GPRClosure.isAdmissible_iff]
        exact ⟨zero_lt_one, by linarith [hdetB], by linarith [hTB]⟩),
    hpsiA, hpsiB, hJne, hne⟩

/-- **Multi-element `2 × 2` joint non-vacuity of global and local subcell blending**:
simultaneously instantiates at degree `N = 2` on both `periodicCartesianDGMesh2x2`
(`bdryFaces = ∅`) and `openCartesianDGMesh2x2` (`bdryFaces.Nonempty`), using genuinely fractional
blending weights and distinct admissible non-hydrostatic GPR states:
1. `thm_SC_companion_blending` (global discrete mass and conservative `Y` balances on both periodic
   and open meshes, plus `αK = 0` recovery of `gcdgRHS`);
2. `blended_degreeDependentIndicator_const_recovery` on an admissible equilibrium patch of
   `openCartesianDGMesh2x2`;
3. `local_subcell_blend_companion` and `localBlendedSubcellRHS_global_Y_balance` (global mass and
   conservative `Y` balances under interfacewise local weights on both periodic and open meshes). -/
theorem subcell_blending_2x2_joint_nonvacuity :
    ∃ (C : GPRClosure)
      (tr_bp tr_bo tr_lp tr_lo : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2)
      (U_bp U_bo U_lp U_lo : ℝ → (Fin 2 × Fin 2) → NodalField 2)
      (αK : (Fin 2 × Fin 2) → ℝ)
      (αIntX : (Fin 2 × Fin 2) → SubLFX 2) (αIntY : (Fin 2 × Fin 2) → SubLFY 2)
      (lfX : (Fin 2 × Fin 2) → SubLFX 2) (lfY : (Fin 2 × Fin 2) → SubLFY 2)
      (Ueq : ReducedGPRState),
      IsIsochoricSource C.sourceA ∧
      (∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, C.IsAdmissible (U_bp 0 K i j)) ∧
      shearInvariant (U_bp 0 (0, 0) 0 0).A ≠ 0 ∧
      (U_bp 0 (0, 0) 0 0).J ≠ 0 ∧
      U_bp 0 (0, 0) 0 0 ≠ U_bp 0 (1, 0) 0 0 ∧
      U_bp 0 (0, 0) 0 0 ≠ U_bp 0 (0, 0) 2 0 ∧
      (∀ K : Fin 2 × Fin 2, αK K ∈ Set.Ioo (0 : ℝ) 1) ∧ αK (0, 0) ≠ αK (1, 0) ∧
      (∀ K : Fin 2 × Fin 2, ∀ i : Fin 2, ∀ j : Fin 3, αIntX K i j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ K : Fin 2 × Fin 2, ∀ i : Fin 3, ∀ j : Fin 2, αIntY K i j ∈ Set.Ioo (0 : ℝ) 1) ∧
      openCartesianDGMesh2x2.bdryFaces.Nonempty ∧
      periodicCartesianDGMesh2x2.bdryFaces = ∅ ∧
      IsConformingDGTrace periodicCartesianDGMesh2x2 2 (tr_bp 0) (U_bp 0) ∧
      IsConformingDGTrace openCartesianDGMesh2x2 2 (tr_bo 0) (U_bo 0) ∧
      IsConformingDGTrace periodicCartesianDGMesh2x2 2 (tr_lp 0) (U_lp 0) ∧
      IsConformingDGTrace openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ periodicCartesianDGMesh2x2 2 (U_bp τ)) 0 = 0 ∧
      (∑ K ∈ periodicCartesianDGMesh2x2.elems, ∑ i : Fin 3, ∑ j : Fin 3,
          (periodicCartesianDGMesh2x2.elem K).subcellMass 2 i j •
            (blendedSubcellRHS C (periodicCartesianDGMesh2x2.elem K) 2 (tr_bp 0 K) (lfX K)
              (lfY K) (αK K) (U_bp 0 K) i j).Y) = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ openCartesianDGMesh2x2 2 (U_bo τ)) 0 +
        dgBoundaryMassFlux C.ρ₀ openCartesianDGMesh2x2 2 (tr_bo 0) (U_bo 0) = 0 ∧
      (∑ K ∈ openCartesianDGMesh2x2.elems, ∑ i : Fin 3, ∑ j : Fin 3,
          (openCartesianDGMesh2x2.elem K).subcellMass 2 i j •
            (blendedSubcellRHS C (openCartesianDGMesh2x2.elem K) 2 (tr_bo 0 K) (lfX K)
              (lfY K) (αK K) (U_bo 0 K) i j).Y) =
        -dgBoundaryYFlux C openCartesianDGMesh2x2 2 (tr_bo 0) (U_bo 0) ∧
      (∀ i j : Fin 3,
        blendedSubcellRHS C (periodicCartesianDGMesh2x2.elem (0, 0)) 2 (tr_bp 0 (0, 0))
          (lfX (0, 0)) (lfY (0, 0)) 0 (U_bp 0 (0, 0)) i j =
        gcdgRHS C (periodicCartesianDGMesh2x2.elem (0, 0)) 2 (tr_bp 0 (0, 0)) (U_bp 0 (0, 0))
          i j) ∧
      (C.IsAdmissible Ueq ∧ C.sourceU Ueq = 0 ∧
        let αInd := meshElementIndicator C openCartesianDGMesh2x2 (0, 0) 2 true (10⁻¹ ^ 16) 1
          (1 / 2) (fun _ _ _ ↦ Ueq)
        αInd = 0 ∧ ∀ i j : Fin 3,
          blendedSubcellRHS C (openCartesianDGMesh2x2.elem (0, 0)) 2 (tr_bo 0 (0, 0))
            (lfX (0, 0)) (lfY (0, 0)) αInd (fun _ _ ↦ Ueq) i j =
            gcdgRHS C (openCartesianDGMesh2x2.elem (0, 0)) 2 (tr_bo 0 (0, 0))
              (fun _ _ ↦ Ueq) i j) ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ periodicCartesianDGMesh2x2 2 (U_lp τ)) 0 = 0 ∧
      (∑ K ∈ periodicCartesianDGMesh2x2.elems, ∑ i : Fin 3, ∑ j : Fin 3,
          (periodicCartesianDGMesh2x2.elem K).subcellMass 2 i j •
            (localBlendedSubcellRHS C (periodicCartesianDGMesh2x2.elem K) 2 (tr_lp 0 K) (lfX K)
              (αIntX K) (lfY K) (αIntY K) (U_lp 0 K) i j).Y) = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ openCartesianDGMesh2x2 2 (U_lo τ)) 0 +
        dgBoundaryMassFlux C.ρ₀ openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) = 0 ∧
      (∑ K ∈ openCartesianDGMesh2x2.elems, ∑ i : Fin 3, ∑ j : Fin 3,
          (openCartesianDGMesh2x2.elem K).subcellMass 2 i j •
            (localBlendedSubcellRHS C (openCartesianDGMesh2x2.elem K) 2 (tr_lo 0 K) (lfX K)
              (αIntX K) (lfY K) (αIntY K) (U_lo 0 K) i j).Y) =
        -dgBoundaryYFlux C openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) := by
  rcases sbStates_admissible_and_nonhydrostatic with
    ⟨hiso, hadmA, hadmB, _, hpsiB, hJne, hne⟩
  let C := stiffenedGasGPRClosure sbGasEOS
  let U₀ : (Fin 2 × Fin 2) → NodalField 2 := fun K i _ ↦
    if K.1 = 0 ∧ i = 0 then sbStateB else sbStateA
  let uBdry : (Fin 2 × Fin 2) × RectFace2D → Fin 3 → ReducedGPRState := fun _ _ ↦ sbStateA
  let αK : (Fin 2 × Fin 2) → ℝ := fun K ↦ if K.1 = 0 then 1 / 3 else 1 / 2
  let αIntX : (Fin 2 × Fin 2) → SubLFX 2 := fun K i _ ↦
    if K.1 = 0 then (if i = 0 then 1 / 4 else 3 / 5) else 1 / 3
  let αIntY : (Fin 2 × Fin 2) → SubLFY 2 := fun _ _ j ↦ if j = 0 then 2 / 5 else 1 / 5
  let lfX : (Fin 2 × Fin 2) → SubLFX 2 := fun _ _ _ ↦ 2
  let lfY : (Fin 2 × Fin 2) → SubLFY 2 := fun _ _ _ ↦ 2
  let M_per := periodicCartesianDGMesh2x2
  let M_open := openCartesianDGMesh2x2
  let tr0_per := conformingMeshTraces M_per 2 2 U₀ uBdry
  let tr0_open := conformingMeshTraces M_open 2 2 U₀ uBdry
  let U_bp : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
    U₀ K i j + τ • blendedSubcellRHS C (M_per.elem K) 2 (tr0_per K) (lfX K) (lfY K) (αK K)
      (U₀ K) i j
  let U_bo : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
    U₀ K i j + τ • blendedSubcellRHS C (M_open.elem K) 2 (tr0_open K) (lfX K) (lfY K) (αK K)
      (U₀ K) i j
  let U_lp : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
    U₀ K i j + τ • localBlendedSubcellRHS C (M_per.elem K) 2 (tr0_per K) (lfX K) (αIntX K)
      (lfY K) (αIntY K) (U₀ K) i j
  let U_lo : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
    U₀ K i j + τ • localBlendedSubcellRHS C (M_open.elem K) 2 (tr0_open K) (lfX K) (αIntX K)
      (lfY K) (αIntY K) (U₀ K) i j
  let tr_bp : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
    fun τ ↦ conformingMeshTraces M_per 2 2 (U_bp τ) uBdry
  let tr_bo : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
    fun τ ↦ conformingMeshTraces M_open 2 2 (U_bo τ) uBdry
  let tr_lp : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
    fun τ ↦ conformingMeshTraces M_per 2 2 (U_lp τ) uBdry
  let tr_lo : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
    fun τ ↦ conformingMeshTraces M_open 2 2 (U_lo τ) uBdry
  let Ueq : ReducedGPRState := ⟨⟨0, 1⟩, 1, 0⟩
  have hU_bp0 : U_bp 0 = U₀ := by ext K i j <;> simp [U_bp]
  have hU_bo0 : U_bo 0 = U₀ := by ext K i j <;> simp [U_bo]
  have hU_lp0 : U_lp 0 = U₀ := by ext K i j <;> simp [U_lp]
  have hU_lo0 : U_lo 0 = U₀ := by ext K i j <;> simp [U_lo]
  have hadm0 : ∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, C.IsAdmissible (U₀ K i j) := fun K i j ↦ by
    dsimp [U₀]; split_ifs <;> assumption
  have hdet0 : ∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, (U₀ K i j).A.det ≠ 0 :=
    fun K i j ↦ (hadm0 K i j).2.1.ne'
  have hρ₀ : C.ρ₀ ≠ 0 := (hadm0 (0, 0) 0 0).1.ne'
  have hN2 : (1 : ℕ) ≤ 2 := by decide
  have hbl := thm_SC_companion_blending (C := C) (M_per.elem (0, 0)) hN2 hρ₀ hiso
  have hloc := local_subcell_blend_companion (C := C) hN2 hρ₀ hiso
  have hconf_bp := isConformingDGTrace_conformingMeshTraces M_per 2 2 (U_bp 0) uBdry
  have hconf_bo := isConformingDGTrace_conformingMeshTraces M_open 2 2 (U_bo 0) uBdry
  have hconf_lp := isConformingDGTrace_conformingMeshTraces M_per 2 2 (U_lp 0) uBdry
  have hconf_lo := isConformingDGTrace_conformingMeshTraces M_open 2 2 (U_lo 0) uBdry
  have hbal_bp := hbl.2.2.2.1 M_per tr_bp (fun _ ↦ lfX) (fun _ ↦ lfY) (fun _ ↦ αK) U_bp (t := 0)
    hconf_bp (fun K _ i j ↦ by rw [hU_bp0]; exact hdet0 K i j)
    (fun K _ i j r s ↦ by
      dsimp [tr_bp]; rw [hU_bp0]; exact linear_traj_hasDerivAt_A (U₀ K i j) _ r s)
  have hbal_bo := hbl.2.2.2.1 M_open tr_bo (fun _ ↦ lfX) (fun _ ↦ lfY) (fun _ ↦ αK) U_bo (t := 0)
    hconf_bo (fun K _ i j ↦ by rw [hU_bo0]; exact hdet0 K i j)
    (fun K _ i j r s ↦ by
      dsimp [tr_bo]; rw [hU_bo0]; exact linear_traj_hasDerivAt_A (U₀ K i j) _ r s)
  have hbal_lp := hloc.2.2.2 M_per tr_lp (fun _ ↦ lfX) (fun _ ↦ αIntX) (fun _ ↦ lfY)
    (fun _ ↦ αIntY) U_lp (t := 0) hconf_lp (fun K _ i j ↦ by rw [hU_lp0]; exact hdet0 K i j)
    (fun K _ i j r s ↦ by
      dsimp [tr_lp]; rw [hU_lp0]; exact linear_traj_hasDerivAt_A (U₀ K i j) _ r s)
  have hbal_lo := hloc.2.2.2 M_open tr_lo (fun _ ↦ lfX) (fun _ ↦ αIntX) (fun _ ↦ lfY)
    (fun _ ↦ αIntY) U_lo (t := 0) hconf_lo (fun K _ i j ↦ by rw [hU_lo0]; exact hdet0 K i j)
    (fun K _ i j r s ↦ by
      dsimp [tr_lo]; rw [hU_lo0]; exact linear_traj_hasDerivAt_A (U₀ K i j) _ r s)
  have hY_lp := (localBlendedSubcellRHS_global_Y_balance C M_per hN2 (tr_lp 0) lfX αIntX lfY αIntY
    (U_lp 0) hconf_lp).2 periodicCartesianDGMesh2x2_bdryFaces
  have hY_lo := (localBlendedSubcellRHS_global_Y_balance C M_open hN2 (tr_lo 0) lfX αIntX lfY αIntY
    (U_lo 0) hconf_lo).1
  have hadm_eq : C.IsAdmissible Ueq := by
    have heq := (isAdmissible_stiffenedGas_equilibrium sbGasEOS zero_lt_one zero_lt_one
      zero_lt_one).1
    convert heq using 1; dsimp [Ueq, sbGasEOS]; congr 2; norm_num
  have hsrc_eq : C.sourceU Ueq = 0 := by
    have hdev1 : distortionDev (1 : Mat3) = 0 := by
      rw [distortionDev_def, distortionMetric_def, Matrix.transpose_one, Matrix.mul_one,
        Elasticity.deviatoric_one]
    have hA0 : C.sourceA Ueq = 0 := by
      rw [show C = stiffenedGasGPRClosure sbGasEOS from rfl, stiffenedGasGPRClosure_sourceA]
      dsimp only
      rw [standardDistortionSource_def, show Ueq.A = 1 from rfl, hdev1, Matrix.mul_zero, smul_zero]
    have hJ0 : C.sourceJ Ueq = 0 := by
      let ρ := recoveredDensity sbGasEOS.ρ₀ Ueq
      let v := recoveredVelocity sbGasEOS.ρ₀ Ueq
      let e_h := Ueq.Y.totalEnergy / ρ -
        nonHydroSpecificEnergy v sbGasEOS.c_s sbGasEOS.c_h Ueq.A Ueq.J
      let T := (e_h - sbGasEOS.p_inf / ρ) / sbGasEOS.c_v
      let θ₂ := standardTheta2 sbGasEOS.ρ₀ sbGasEOS.T₀ ρ T sbGasEOS.τ₂ sbGasEOS.c_h
      have hJeq : C.sourceJ Ueq = (-θ₂⁻¹) • ((ρ * sbGasEOS.c_h ^ 2) • Ueq.J) := rfl
      rw [hJeq, show Ueq.J = 0 from rfl, smul_zero, smul_zero]
    ext r s <;> simp [GPRClosure.sourceU_def, hA0, hJ0]
  have hind := blended_degreeDependentIndicator_const_recovery M_open (0, 0) hN2 hρ₀ true
    (by positivity : (0 : ℝ) < 10⁻¹ ^ 16) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (tr_bo 0 (0, 0)) (lfX (0, 0)) (lfY (0, 0)) (fun _ _ _ ↦ Ueq) Ueq hadm_eq.2.1.ne'
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  refine ⟨C, tr_bp, tr_bo, tr_lp, tr_lo, U_bp, U_bo, U_lp, U_lo, αK, αIntX, αIntY, lfX, lfY,
    Ueq, hiso, fun K i j ↦ by rw [hU_bp0]; exact hadm0 K i j,
    by rw [hU_bp0]; dsimp [U₀]; rw [hpsiB]; norm_num,
    by rw [hU_bp0]; dsimp [U₀]; exact hJne,
    by rw [hU_bp0]; dsimp [U₀]; exact hne.symm,
    by rw [hU_bp0]; dsimp [U₀]; exact hne.symm,
    fun K ↦ by dsimp [αK]; split_ifs <;> norm_num,
    by dsimp [αK]; norm_num,
    fun K i j ↦ by dsimp [αIntX]; split_ifs <;> norm_num,
    fun K i j ↦ by dsimp [αIntY]; split_ifs <;> norm_num,
    openCartesianDGMesh2x2_bdryFaces_nonempty, periodicCartesianDGMesh2x2_bdryFaces,
    hconf_bp, hconf_bo, hconf_lp, hconf_lo,
    hbal_bp.2.1 periodicCartesianDGMesh2x2_bdryFaces,
    hbal_bp.2.2.2 periodicCartesianDGMesh2x2_bdryFaces,
    hbal_bo.1, hbal_bo.2.2.1,
    fun i j ↦ (hbl.1 (tr_bp 0 (0, 0)) (lfX (0, 0)) (lfY (0, 0)) (U_bp 0 (0, 0)) i j).2.2.1
      (by rw [hU_bp0]; exact hdet0 (0, 0) i j),
    ⟨hadm_eq, hsrc_eq, hind.2.1, hind.2.2⟩,
    hbal_lp.2 periodicCartesianDGMesh2x2_bdryFaces, hY_lp, hbal_lo.1, hY_lo⟩

end SubcellMeshNonVacuity

/-! ### 2. Intended-Domain Benchmark Instantiations (§7.2.2, §7.2.3, §7.5) -/

section BenchmarkInstantiations

/-- Barton–Romenski copper EOS parameters for the five-wave Riemann problem
(`\eqref{eq:RP2-material}`). -/
noncomputable def rp2CopperEOS : BartonRomenskiEOS :=
  { ρ₀ := 893 / 100, K₀ := (23 / 5 : ℝ) ^ 2 - (4 / 3 : ℝ) * (21 / 10 : ℝ) ^ 2, b₀ := 21 / 10,
    c_h := 0, c_v := 39 / 100000, T₀ := 300, α_B := 1, β_B := 3, γ_B := 2, τ₁ := 1, τ₂ := 1 }
theorem rp2CopperEOS_def : rp2CopperEOS =
    { ρ₀ := 893 / 100, K₀ := (23 / 5 : ℝ) ^ 2 - (4 / 3 : ℝ) * (21 / 10 : ℝ) ^ 2, b₀ := 21 / 10,
      c_h := 0, c_v := 39 / 100000, T₀ := 300, α_B := 1, β_B := 3, γ_B := 2, τ₁ := 1, τ₂ := 1 } :=
  rfl

/-- Homogeneous Barton–Romenski copper closure (`sourceA = 0`, `sourceJ = 0`). -/
noncomputable def rp2CopperHomogeneousClosure : GPRClosure :=
  { bartonRomenskiGPRClosure rp2CopperEOS with sourceA := fun _ ↦ 0, sourceJ := fun _ ↦ 0 }
theorem rp2CopperHomogeneousClosure_def : rp2CopperHomogeneousClosure =
    { bartonRomenskiGPRClosure rp2CopperEOS with sourceA := fun _ ↦ 0, sourceJ := fun _ ↦ 0 } := rfl

/-- Left deformation gradient `F_L` of the copper Riemann problem (`\eqref{eq:RP2-data}`). -/
noncomputable def rp2DeformationGradL : Mat3 :=
  Matrix.of ![![(19 / 20 : ℝ), 0, 0], ![(1 / 20 : ℝ), 1, 0], ![0, 0, 1]]
theorem rp2DeformationGradL_def : rp2DeformationGradL =
    Matrix.of ![![(19 / 20 : ℝ), 0, 0], ![(1 / 20 : ℝ), 1, 0], ![0, 0, 1]] := rfl

/-- Left distortion matrix `A_L = F_L^{-1}` of the copper Riemann problem
(`\eqref{eq:RP2-data}`). -/
noncomputable def rp2DistortionL : Mat3 :=
  Matrix.of ![![(20 / 19 : ℝ), 0, 0], ![-(1 / 19 : ℝ), 1, 0], ![0, 0, 1]]
theorem rp2DistortionL_def : rp2DistortionL =
    Matrix.of ![![(20 / 19 : ℝ), 0, 0], ![-(1 / 19 : ℝ), 1, 0], ![0, 0, 1]] := rfl

/-- Left reduced state of the copper Riemann problem (`v_L = (0, 1, 0)^T`, `s_L = 10^{-3}`). -/
noncomputable def rp2StateL : ReducedGPRState :=
  let ρL := rp2CopperEOS.ρ₀ * (20 / 19 : ℝ); let vL : Vec3 := ![0, 1, 0]
  { Y := { m := ρL • vL
           totalEnergy := ρL * (nonHydroSpecificEnergy vL 0 rp2CopperEOS.c_h rp2DistortionL 0 +
             bartonShearEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.b₀ rp2CopperEOS.β_B ρL rp2DistortionL +
             bartonVolumetricEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.K₀ rp2CopperEOS.α_B
               rp2CopperEOS.c_v rp2CopperEOS.T₀ rp2CopperEOS.γ_B ρL (10⁻¹ ^ 3)) }
    A := rp2DistortionL, J := 0 }
theorem rp2StateL_def : rp2StateL =
    let ρL := rp2CopperEOS.ρ₀ * (20 / 19 : ℝ); let vL : Vec3 := ![0, 1, 0]
    { Y := { m := ρL • vL
             totalEnergy := ρL *
               (nonHydroSpecificEnergy vL 0 rp2CopperEOS.c_h rp2DistortionL 0 +
                 bartonShearEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.b₀ rp2CopperEOS.β_B
                   ρL rp2DistortionL +
                 bartonVolumetricEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.K₀ rp2CopperEOS.α_B
                   rp2CopperEOS.c_v rp2CopperEOS.T₀ rp2CopperEOS.γ_B ρL (10⁻¹ ^ 3)) }
      A := rp2DistortionL, J := 0 } := rfl

/-- Right reference state of the copper Riemann problem (`v_R = 0`, `A_R = I_3`, `s_R = 0`). -/
def rp2StateR : ReducedGPRState := ⟨⟨0, 0⟩, 1, 0⟩
theorem rp2StateR_def : rp2StateR = ⟨⟨0, 0⟩, 1, 0⟩ := rfl

/-- Square cell from the `400 × 4` strip mesh on `[0, 1] × [0, 0.01]`. -/
noncomputable def rp2Elem : CartesianElement2D := ⟨1 / 2, 1 / 200, 1 / 400, 1 / 400⟩
theorem rp2Elem_def : rp2Elem = ⟨1 / 2, 1 / 200, 1 / 400, 1 / 400⟩ := rfl

/-- Non-constant `N = 3` nodal field placing `(rp2StateL, rp2StateR)` on `rp2Elem`. -/
noncomputable def rp2NodalField : NodalField 3 := fun i _ ↦ if i.1 ≤ 1 then rp2StateL else rp2StateR
theorem rp2NodalField_def (i j : Fin 4) :
    rp2NodalField i j = if i.1 ≤ 1 then rp2StateL else rp2StateR := rfl

/-- Element face traces for `rp2NodalField` on `rp2Elem`. -/
noncomputable def rp2Traces : ElementFaceTraces 3 :=
  { uLeft := fun _ ↦ rp2StateL, uRight := fun _ ↦ rp2StateR,
    uBottom := fun i ↦ rp2NodalField i 0, uTop := fun i ↦ rp2NodalField i (Fin.last 3),
    lfLeft := fun _ ↦ 6, lfRight := fun _ ↦ 6, lfBottom := fun _ ↦ 6, lfTop := fun _ ↦ 6 }
theorem rp2Traces_def : rp2Traces =
    { uLeft := fun _ ↦ rp2StateL, uRight := fun _ ↦ rp2StateR,
      uBottom := fun i ↦ rp2NodalField i 0, uTop := fun i ↦ rp2NodalField i (Fin.last 3),
      lfLeft := fun _ ↦ 6, lfRight := fun _ ↦ 6, lfBottom := fun _ ↦ 6, lfTop := fun _ ↦ 6 } := rfl

/-- **Joint intended-domain non-vacuity on the §7.2.2 Barton–Romenski copper Riemann problem**. -/
theorem rp2_copper_riemann_joint_nonvacuity :
    let CBR := bartonRomenskiGPRClosure rp2CopperEOS
    let CHom := rp2CopperHomogeneousClosure
    let lfSubX : SubLFX 3 := fun _ _ ↦ 6; let lfSubY : SubLFY 3 := fun _ _ ↦ 6
    let νR := recoveredDensity rp2CopperEOS.ρ₀ rp2StateR / rp2CopperEOS.ρ₀
    let c0SqR := bartonSoundSpeedSq rp2CopperEOS.K₀ rp2CopperEOS.α_B rp2CopperEOS.γ_B
      rp2CopperEOS.c_v rp2CopperEOS.T₀ νR 0
    rp2DeformationGradL * rp2DistortionL = 1 ∧
    rp2DistortionL.det = 20 / 19 ∧ 0 < rp2DistortionL.det ∧
    distortionDev rp2DistortionL ≠ 0 ∧
    (∀ {n tvec : Vec3}, n ⬝ᵥ n = 1 → tvec ⬝ᵥ tvec = 1 → n ⬝ᵥ tvec = 0 →
      c0SqR = rp2CopperEOS.K₀ ∧
      acousticLargestEig
          (planarAcousticMatrix
            (acousticActionBR c0SqR rp2CopperEOS.b₀ rp2CopperEOS.β_B νR rp2StateR.A n)
            n tvec) =
        (23 / 5 : ℝ) ^ 2) ∧
    IsIsochoricSource CBR.sourceA ∧ IsIsochoricSource CHom.sourceA ∧
    CBR.IsAdmissible rp2StateL ∧ CBR.IsAdmissible rp2StateR ∧
    CHom.IsAdmissible rp2StateL ∧ CHom.IsAdmissible rp2StateR ∧
    rp2StateL ≠ rp2StateR ∧ rp2NodalField 0 0 ≠ rp2NodalField (Fin.last 3) 0 ∧
    (∃ UK : ℝ → ReducedGPRState, UK 0 = rp2StateL ∧
      deriv (fun τ ↦ recoveredDensity CHom.ρ₀ (UK τ)) 0 +
        (rp2Elem.hx * rp2Elem.hy)⁻¹ * ∑ s : RectFace2D, (2 * rp2Elem.faceJac s) *
          gcfvDensityFlux CHom.ρ₀ 6 (UK 0) rp2StateR s.outwardNormal = 0) ∧
    (∀ i j : Fin 4,
      gcdgSubcellRHS CHom rp2Elem 3 rp2Traces rp2NodalField i j =
        gcdgRHS CHom rp2Elem 3 rp2Traces rp2NodalField i j ∧
      blendedSubcellRHS CHom rp2Elem 3 rp2Traces lfSubX lfSubY 0 rp2NodalField i j =
        gcdgRHS CHom rp2Elem 3 rp2Traces rp2NodalField i j) ∧
    (∀ αK : ℝ, ∃ U : ℝ → NodalField 3, U 0 = rp2NodalField ∧ ∀ i j : Fin 4,
      HasDerivAt (fun τ ↦ recoveredDensity CHom.ρ₀ (U τ i j))
        (blendedDensityResidual CHom.ρ₀ rp2Elem 3 rp2Traces lfSubX lfSubY αK (U 0) i j) 0) := by
  intro CBR CHom lfSubX lfSubY νR c0SqR
  have hmul_inv : rp2DeformationGradL * rp2DistortionL = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rp2DeformationGradL_def, rp2DistortionL_def, Matrix.mul_apply, Fin.sum_univ_three];
      norm_num
  have hdetL : rp2DistortionL.det = 20 / 19 := by
    rw [rp2DistortionL_def, Matrix.det_fin_three]; norm_num
  have hdetL_pos : 0 < rp2DistortionL.det := by rw [hdetL]; norm_num
  have hdevL : distortionDev rp2DistortionL ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    rw [distortionDev_def, Elasticity.deviatoric_def, distortionMetric_def, rp2DistortionL_def,
      Fintype.card_fin] at h01
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_three] at h01
  have hisoBR : IsIsochoricSource CBR.sourceA :=
    isIsochoricSource_bartonRomenskiGPRClosure rp2CopperEOS
  have hisoHom : IsIsochoricSource CHom.sourceA := by
    rw [isIsochoricSource_iff]; intro U
    have hsrc : CHom.sourceA U = 0 := rfl; rw [hsrc, frobeniusInner_zero_right]
  have hρ₀_pos : 0 < rp2CopperEOS.ρ₀ := by rw [rp2CopperEOS_def]; norm_num
  have hT₀_pos : 0 < rp2CopperEOS.T₀ := by rw [rp2CopperEOS_def]; norm_num
  have hνR : νR = 1 := by
    dsimp only [νR]
    rw [recoveredDensity_def, show rp2StateR.A = 1 from rfl, Matrix.det_one, mul_one,
      div_self hρ₀_pos.ne']
  have heigR : ∀ {n tvec : Vec3}, n ⬝ᵥ n = 1 → tvec ⬝ᵥ tvec = 1 → n ⬝ᵥ tvec = 0 →
      c0SqR = rp2CopperEOS.K₀ ∧
      acousticLargestEig
          (planarAcousticMatrix
            (acousticActionBR c0SqR rp2CopperEOS.b₀ rp2CopperEOS.β_B νR rp2StateR.A n)
            n tvec) =
        (23 / 5 : ℝ) ^ 2 := by
    intro n tvec hnn htt hnt
    dsimp only [c0SqR]
    rw [hνR, show rp2StateR.A = 1 from rfl]
    exact acousticLargestEig_BR_reference (cL0Sq := (23 / 5 : ℝ) ^ 2) rfl
      (by rw [rp2CopperEOS_def]; norm_num) (by norm_num) hnn htt hnt
  have hadmR : CBR.IsAdmissible rp2StateR := by
    rw [rp2StateR_def]; exact (isAdmissible_bartonRomenski_reference rp2CopperEOS hρ₀_pos hT₀_pos).1
  have hadmL : CBR.IsAdmissible rp2StateL := by
    have hAL : rp2StateL.A = rp2DistortionL := rfl
    have hJL : rp2StateL.J = 0 := rfl
    let ρL := rp2CopperEOS.ρ₀ * (20 / 19 : ℝ)
    have hρL_pos : 0 < ρL := mul_pos hρ₀_pos (by norm_num)
    have hrecρ : recoveredDensity rp2CopperEOS.ρ₀ rp2StateL = ρL := by
      rw [recoveredDensity_def, hAL, hdetL]
    have hrecv : recoveredVelocity rp2CopperEOS.ρ₀ rp2StateL = ![0, 1, 0] := by
      have hmL : rp2StateL.Y.m = ρL • (![0, 1, 0] : Vec3) := rfl
      rw [recoveredVelocity_def, hrecρ, hmL, smul_smul, inv_mul_cancel₀ hρL_pos.ne', one_smul]
    have hEL : rp2StateL.Y.totalEnergy / ρL =
        nonHydroSpecificEnergy ![0, 1, 0] 0 rp2CopperEOS.c_h rp2DistortionL 0 +
          bartonShearEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.b₀ rp2CopperEOS.β_B ρL rp2DistortionL +
          bartonVolumetricEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.K₀ rp2CopperEOS.α_B rp2CopperEOS.c_v
            rp2CopperEOS.T₀ rp2CopperEOS.γ_B ρL (10⁻¹ ^ 3) := by
      change (ρL * _) / ρL = _; exact mul_div_cancel_left₀ _ hρL_pos.ne'
    have hbve : bartonVolumetricEnergy rp2CopperEOS.ρ₀ rp2CopperEOS.K₀ rp2CopperEOS.α_B
        rp2CopperEOS.c_v rp2CopperEOS.T₀ rp2CopperEOS.γ_B ρL (10⁻¹ ^ 3) =
        rp2CopperEOS.K₀ / (2 * rp2CopperEOS.α_B ^ 2) *
          ((ρL / rp2CopperEOS.ρ₀) ^ rp2CopperEOS.α_B - 1) ^ 2 +
          rp2CopperEOS.c_v * rp2CopperEOS.T₀ * (ρL / rp2CopperEOS.ρ₀) ^ rp2CopperEOS.γ_B *
            (Real.exp (10⁻¹ ^ 3 / rp2CopperEOS.c_v) - 1) := rfl
    have hcv_ne : rp2CopperEOS.c_v ≠ 0 := by rw [rp2CopperEOS_def]; norm_num
    have hTL : CBR.temperature rp2StateL = rp2CopperEOS.T₀ *
        (ρL / rp2CopperEOS.ρ₀) ^ rp2CopperEOS.γ_B * Real.exp (10⁻¹ ^ 3 / rp2CopperEOS.c_v) := by
      dsimp only [CBR]
      rw [bartonRomenskiGPRClosure_temperature, hrecρ, hrecv, hAL, hJL, hEL, hbve]
      field_simp [hcv_ne]; ring
    rw [GPRClosure.isAdmissible_iff, bartonRomenskiGPRClosure_rho0, hAL, hTL]
    exact ⟨hρ₀_pos, hdetL_pos, mul_pos (mul_pos hT₀_pos
      (Real.rpow_pos_of_pos (div_pos hρL_pos hρ₀_pos) _)) (Real.exp_pos _)⟩
  have hLR_ne : rp2StateL ≠ rp2StateR := fun h ↦ by
    have hdet_eq := congrArg (fun U : ReducedGPRState ↦ U.A.det) h
    have hAL : rp2StateL.A = rp2DistortionL := rfl; have hAR : rp2StateR.A = 1 := rfl
    rw [hAL, hAR, hdetL, Matrix.det_one] at hdet_eq; norm_num at hdet_eq
  have hnod_ne : rp2NodalField 0 0 ≠ rp2NodalField (Fin.last 3) 0 := by
    rw [rp2NodalField_def, rp2NodalField_def]; simpa using hLR_ne
  have hnod_det : ∀ i j : Fin 4, (rp2NodalField i j).A.det ≠ 0 := fun i j ↦ by
    rw [rp2NodalField_def]
    split_ifs
    · exact hadmL.2.1.ne'
    · exact hadmR.2.1.ne'
  have hρHom_ne : CHom.ρ₀ ≠ 0 := hadmL.1.ne'
  have hbl := thm_SC_companion_blending.{0} (C := CHom) rp2Elem (N := 3) (by decide)
    hρHom_ne hisoHom
  refine ⟨hmul_inv, hdetL, hdetL_pos, hdevL, heigR, hisoBR, hisoHom, hadmL, hadmR, hadmL, hadmR,
    hLR_ne, hnod_ne, ?_, ?_, ?_⟩
  · let F : Finset RectFace2D := Finset.univ
    let volK : ℝ := rp2Elem.hx * rp2Elem.hy
    let area : RectFace2D → ℝ := fun s ↦ 2 * rp2Elem.faceJac s
    have hclosed : IsClosedCellGeometry F area RectFace2D.outwardNormal := by
      rw [isClosedCellGeometry_iff,
        show (F : Finset RectFace2D) = {.left, .right, .bottom, .top} from rfl]
      ext r; simp [area, CartesianElement2D.faceJac_def, RectFace2D.outwardNormal_def]
    let R := gcfvCellRHS F volK area RectFace2D.outwardNormal (fun _ ↦ 6) (fun _ ↦ rp2StateR)
      CHom rp2StateL
    let UK : ℝ → ReducedGPRState := fun τ ↦ rp2StateL + τ • R
    have hUK0 : UK 0 = rp2StateL := by simp [UK]
    have hm_d : deriv (fun τ ↦ (UK τ).Y.m) 0 = R.Y.m :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const R.Y.m).const_add rp2StateL.Y.m).congr_deriv
        (one_smul ℝ R.Y.m)).deriv
    have hE_d : deriv (fun τ ↦ (UK τ).Y.totalEnergy) 0 = R.Y.totalEnergy :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const R.Y.totalEnergy).const_add
        rp2StateL.Y.totalEnergy).congr_deriv (one_mul _)).deriv
    have hA_d : ∀ i j : Fin 3, DifferentiableAt ℝ (fun τ ↦ (UK τ).A i j) 0 ∧
        deriv (fun τ ↦ (UK τ).A i j) 0 = R.A i j := fun i j ↦
      ⟨(linear_traj_hasDerivAt_A rp2StateL R i j).differentiableAt,
        (linear_traj_hasDerivAt_A rp2StateL R i j).deriv⟩
    exact ⟨UK, hUK0, (thm_GC_FV F volK area RectFace2D.outwardNormal hclosed (fun _ ↦ 6)
      (fun _ _ ↦ rp2StateR) CHom hisoHom UK (by rw [hUK0]; exact hadmL)
      (fun i j ↦ (hA_d i j).1) ⟨by rw [hUK0]; exact hm_d, by rw [hUK0]; exact hE_d,
        fun i j ↦ by rw [hUK0]; exact (hA_d i j).2⟩).1⟩
  · intro i j
    exact ⟨((thm_GC_DG_subcell_equivalence rp2Elem (by decide) hρHom_ne).1
      rp2Traces rp2NodalField i j (hnod_det i j)).2,
      (hbl.1 rp2Traces lfSubX lfSubY rp2NodalField i j).2.2.1 (hnod_det i j)⟩
  · intro αK
    let R : NodalField 3 := fun i j ↦
      blendedSubcellRHS CHom rp2Elem 3 rp2Traces lfSubX lfSubY αK rp2NodalField i j
    let U : ℝ → NodalField 3 := fun τ i j ↦ rp2NodalField i j + τ • R i j
    have hU0 : U 0 = rp2NodalField := by ext i j <;> simp [U]
    refine ⟨U, hU0, fun i j ↦ ?_⟩
    have hd := (hbl.2.2.1 (fun _ ↦ rp2Traces) (fun _ ↦ lfSubX) (fun _ ↦ lfSubY) (fun _ ↦ αK) U
      (t := 0) i j (by rw [hU0]; exact hnod_det i j)
      (fun r s ↦ by rw [hU0]; exact linear_traj_hasDerivAt_A (rp2NodalField i j) (R i j) r s)).1
    rwa [← blendedDensityResidual_def] at hd

/-- Ideal-gas homogeneous GPR parameters with active `J` (`\eqref{eq:RP3-data}`). -/
noncomputable def rp3GasEOS : StiffenedGasEOS :=
  { ρ₀ := 1, T₀ := 1, c_v := 1, γ := 7 / 5, p_inf := 0, c_s := 1, c_h := 1,
    τ₁ := 10 ^ 20, τ₂ := 10 ^ 20 }
theorem rp3GasEOS_def : rp3GasEOS =
    { ρ₀ := 1, T₀ := 1, c_v := 1, γ := 7 / 5, p_inf := 0, c_s := 1, c_h := 1,
      τ₁ := 10 ^ 20, τ₂ := 10 ^ 20 } := rfl

/-- Left state of the seven-wave GPR Riemann problem (`\eqref{eq:RP3-distortion-data}`). -/
noncomputable def rp3StateL : ReducedGPRState :=
  { Y := { m := ![0, -(1 / 5 : ℝ), 0], totalEnergy := 63 / 25 }, A := 1, J := 0 }
theorem rp3StateL_def : rp3StateL =
    { Y := { m := ![0, -(1 / 5 : ℝ), 0], totalEnergy := 63 / 25 }, A := 1, J := 0 } := rfl

/-- Right state of the seven-wave GPR Riemann problem (`\eqref{eq:RP3-distortion-data}`). -/
noncomputable def rp3StateR : ReducedGPRState :=
  { Y := { m := ![0, (1 / 10 : ℝ), 0], totalEnergy := 63 / 50 },
    A := ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) • (1 : Mat3), J := 0 }
theorem rp3StateR_def : rp3StateR =
    { Y := { m := ![0, (1 / 10 : ℝ), 0], totalEnergy := 63 / 50 },
      A := ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) • (1 : Mat3), J := 0 } := rfl

/-- **Seven-wave homogeneous active-`J` Riemann benchmark properties**. -/
theorem rp3_seven_wave_activeJ_nonvacuity :
    let C := stiffenedGasGPRClosure rp3GasEOS
    let c0SqL := stiffenedGasSoundSpeedSq rp3GasEOS.γ (C.pressure rp3StateL)
      rp3GasEOS.p_inf (recoveredDensity 1 rp3StateL)
    let c0SqR := stiffenedGasSoundSpeedSq rp3GasEOS.γ (C.pressure rp3StateR)
      rp3GasEOS.p_inf (recoveredDensity 1 rp3StateR)
    let n : Vec3 := ![1, 0, 0]
    let tvec : Vec3 := ![0, 1, 0]
    let muL := acousticLargestEig
      (planarAcousticMatrix (acousticActionSG c0SqL rp3GasEOS.c_s rp3StateL.A n) n tvec)
    let muR := acousticLargestEig
      (planarAcousticMatrix (acousticActionSG c0SqR rp3GasEOS.c_s rp3StateR.A n) n tvec)
    recoveredDensity 1 rp3StateL = 1 ∧ recoveredDensity 1 rp3StateR = 1 / 2 ∧
    recoveredVelocity 1 rp3StateL = ![0, -(1 / 5 : ℝ), 0] ∧
    recoveredVelocity 1 rp3StateR = ![0, (1 / 5 : ℝ), 0] ∧
    C.pressure rp3StateL = 1 ∧ C.pressure rp3StateR = 1 / 2 ∧
    C.IsAdmissible rp3StateL ∧ C.IsAdmissible rp3StateR ∧
    muL = 41 / 15 ∧
    muR = 7 / 5 + (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 4 ∧
    muR < muL ∧
    0 < finiteDeformationLFSpeed 1 0 0 muL muR ∧
    finiteDeformationLFSpeed 1 0 0 muL muR = Real.sqrt (41 / 15) ∧
    finiteDeformationLFSpeed 1 0 0 muL muR <
      activeJLFSpeed 1 rp3GasEOS.c_h rp3GasEOS.c_v 10 0 0 muL muR
        (C.temperature rp3StateL) (C.temperature rp3StateR) rp3StateL.J rp3StateR.J := by
  intro C c0SqL c0SqR n tvec muL muR
  have hdetL : rp3StateL.A.det = 1 := by rw [rp3StateL_def]; exact Matrix.det_one
  have hdetR : rp3StateR.A.det = 1 / 2 := by
    rw [rp3StateR_def]; dsimp only
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hρL : recoveredDensity 1 rp3StateL = 1 := by rw [recoveredDensity_def, hdetL, mul_one]
  have hρR : recoveredDensity 1 rp3StateR = 1 / 2 := by rw [recoveredDensity_def, hdetR, one_mul]
  have hvL : recoveredVelocity 1 rp3StateL = ![0, -(1 / 5 : ℝ), 0] := by
    rw [recoveredVelocity_def, hρL, inv_one, one_smul, rp3StateL_def]
  have hvR : recoveredVelocity 1 rp3StateR = ![0, (1 / 5 : ℝ), 0] := by
    rw [recoveredVelocity_def, hρR, rp3StateR_def]; ext i; fin_cases i <;> norm_num
  have hnhL : nonHydroSpecificEnergy ![0, -(1 / 5 : ℝ), 0] 1 1 rp3StateL.A rp3StateL.J =
      1 / 50 := by
    have h0 : nonHydroSpecificEnergy ![0, -(1 / 5 : ℝ), 0] 1 1 rp3StateL.A rp3StateL.J =
      (1 / 2 : ℝ) * ((![0, -(1 / 5 : ℝ), 0] : Vec3) ⬝ᵥ ![0, -(1 / 5 : ℝ), 0]) +
        (1 / 4 : ℝ) * (1 : ℝ) ^ 2 * shearInvariant ((1 : ℝ) • (1 : Mat3)) +
        (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * ((0 : Vec3) ⬝ᵥ 0) := by rw [one_smul]; rfl
    rw [h0, shearInvariant_smul_one]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hnhR : nonHydroSpecificEnergy ![0, (1 / 5 : ℝ), 0] 1 1 rp3StateR.A rp3StateR.J =
      1 / 50 := by
    have h0 : nonHydroSpecificEnergy ![0, (1 / 5 : ℝ), 0] 1 1 rp3StateR.A rp3StateR.J =
      (1 / 2 : ℝ) * ((![0, (1 / 5 : ℝ), 0] : Vec3) ⬝ᵥ ![0, (1 / 5 : ℝ), 0]) +
        (1 / 4 : ℝ) * (1 : ℝ) ^ 2 * shearInvariant (((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) • (1 : Mat3)) +
        (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * ((0 : Vec3) ⬝ᵥ 0) := rfl
    rw [h0, shearInvariant_smul_one]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hcs : rp3GasEOS.c_s = 1 := rfl
  have hch : rp3GasEOS.c_h = 1 := rfl
  have hρ0 : rp3GasEOS.ρ₀ = 1 := rfl
  have hTL : C.temperature rp3StateL = 5 / 2 := by
    dsimp only [C]; rw [stiffenedGasGPRClosure_temperature, hρ0, hρL, hvL, hcs, hch, hnhL,
      rp3StateL_def, rp3GasEOS_def]; norm_num
  have hTR : C.temperature rp3StateR = 5 / 2 := by
    dsimp only [C]; rw [stiffenedGasGPRClosure_temperature, hρ0, hρR, hvR, hcs, hch, hnhR,
      rp3StateR_def, rp3GasEOS_def]; norm_num
  have hpL : C.pressure rp3StateL = 1 := by
    have hp0 : C.pressure rp3StateL = (rp3GasEOS.γ - 1) * recoveredDensity rp3GasEOS.ρ₀ rp3StateL *
        (rp3StateL.Y.totalEnergy / recoveredDensity rp3GasEOS.ρ₀ rp3StateL -
          nonHydroSpecificEnergy (recoveredVelocity rp3GasEOS.ρ₀ rp3StateL) rp3GasEOS.c_s
            rp3GasEOS.c_h rp3StateL.A rp3StateL.J) - rp3GasEOS.γ * rp3GasEOS.p_inf := rfl
    rw [hp0, hρ0, hρL, hvL, hcs, hch, hnhL, rp3StateL_def, rp3GasEOS_def]; norm_num
  have hpR : C.pressure rp3StateR = 1 / 2 := by
    have hp0 : C.pressure rp3StateR = (rp3GasEOS.γ - 1) * recoveredDensity rp3GasEOS.ρ₀ rp3StateR *
        (rp3StateR.Y.totalEnergy / recoveredDensity rp3GasEOS.ρ₀ rp3StateR -
          nonHydroSpecificEnergy (recoveredVelocity rp3GasEOS.ρ₀ rp3StateR) rp3GasEOS.c_s
            rp3GasEOS.c_h rp3StateR.A rp3StateR.J) - rp3GasEOS.γ * rp3GasEOS.p_inf := rfl
    rw [hp0, hρ0, hρR, hvR, hcs, hch, hnhR, rp3StateR_def, rp3GasEOS_def]; norm_num
  have hc0L : c0SqL = 7 / 5 := by
    dsimp only [c0SqL]
    rw [stiffenedGasSoundSpeedSq_def, hpL, hρL, rp3GasEOS_def]; norm_num
  have hc0R : c0SqR = 7 / 5 := by
    dsimp only [c0SqR]
    rw [stiffenedGasSoundSpeedSq_def, hpR, hρR, rp3GasEOS_def]; norm_num
  have hnn : n ⬝ᵥ n = 1 := by simp [n, dotProduct, Fin.sum_univ_three]
  have htt : tvec ⬝ᵥ tvec = 1 := by simp [tvec, dotProduct, Fin.sum_univ_three]
  have hnt : n ⬝ᵥ tvec = 0 := by simp [n, tvec, dotProduct, Fin.sum_univ_three]
  have hmuL : muL = 41 / 15 := by
    dsimp only [muL]
    rw [hc0L, hcs, show rp3StateL.A = (1 : ℝ) • (1 : Mat3) by rw [rp3StateL_def, one_smul]]
    rw [acousticLargestEig_SG_isotropic (by norm_num) hnn htt hnt]; norm_num
  have hmuR : muR = 7 / 5 + (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 4 := by
    dsimp only [muR]
    rw [hc0R, hcs, show rp3StateR.A = ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) • (1 : Mat3) from rfl]
    rw [acousticLargestEig_SG_isotropic (by positivity) hnn htt hnt, one_pow, mul_one]
  have hmu_lt : muR < muL := by
    have hr_pos : 0 ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hr_lt : (1 / 2 : ℝ) ^ (1 / 3 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hr2_lt : ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < 1 := by nlinarith
    have hr4_lt : ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 4 < 1 := by
      have h0 : 0 ≤ ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    rw [hmuR, hmuL]; linarith
  refine ⟨hρL, hρR, hvL, hvR, hpL, hpR,
    by rw [GPRClosure.isAdmissible_iff, stiffenedGasGPRClosure_rho0, hdetL, hTL, rp3GasEOS_def]
       norm_num,
    by rw [GPRClosure.isAdmissible_iff, stiffenedGasGPRClosure_rho0, hdetR, hTR, rp3GasEOS_def]
       norm_num,
    hmuL, hmuR, hmu_lt, ?_, ?_, ?_⟩
  · simp only [finiteDeformationLFSpeed_def, abs_zero, zero_add, one_mul]
    rw [max_eq_left (Real.sqrt_le_sqrt hmu_lt.le), hmuL]
    exact Real.sqrt_pos.mpr (by norm_num)
  · simp only [finiteDeformationLFSpeed_def, abs_zero, zero_add, one_mul]
    rw [max_eq_left (Real.sqrt_le_sqrt hmu_lt.le), hmuL]
  · rw [finiteDeformationLFSpeed_def, activeJLFSpeed_def, hTL, hTR]
    have hJL : rp3StateL.J = 0 := rfl; have hJR : rp3StateR.J = 0 := rfl
    simp only [hJL, hJR, dotProduct_zero, mul_zero, add_zero, rp3GasEOS_def,
      abs_zero, zero_add, one_mul]
    have hmax1 : max (Real.sqrt muL) (Real.sqrt muR) = Real.sqrt muL :=
      max_eq_left (Real.sqrt_le_sqrt hmu_lt.le)
    have hmax2 :
        max (Real.sqrt (muL + 1 ^ 2 * (5 / 2 / 1))) (Real.sqrt (muR + 1 ^ 2 * (5 / 2 / 1))) =
          Real.sqrt (muL + 1 ^ 2 * (5 / 2 / 1)) :=
      max_eq_left (Real.sqrt_le_sqrt (by linarith))
    rw [hmax1, hmax2, hmuL]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Power-law plastic strain relaxation time (`\eqref{eq:cylindrical-shock-relaxation}`). -/
noncomputable def cylindricalPlasticTau1 (τ₀ σ₀ : ℝ) (np : ℕ) (σ : Mat3) : ℝ :=
  τ₀ * (σ₀ / Real.sqrt (frobeniusNormSq (Elasticity.deviatoric σ))) ^ np
theorem cylindricalPlasticTau1_def (τ₀ σ₀ : ℝ) (np : ℕ) (σ : Mat3) :
    cylindricalPlasticTau1 τ₀ σ₀ np σ =
      τ₀ * (σ₀ / Real.sqrt (frobeniusNormSq (Elasticity.deviatoric σ))) ^ np := rfl

/-- Local elastoplastic distortion source stiffness rate
(`\eqref{eq:cylindrical-shock-source-step}`). -/
noncomputable def cylindricalNodalSourceRate (np : ℕ) (A : Mat3) (τ₁ : ℝ) : ℝ :=
  3 * A.det ^ (5 / 3 : ℝ) * ((np : ℝ) + 1) / τ₁
theorem cylindricalNodalSourceRate_def (np : ℕ) (A : Mat3) (τ₁ : ℝ) :
    cylindricalNodalSourceRate np A τ₁ = 3 * A.det ^ (5 / 3 : ℝ) * ((np : ℝ) + 1) / τ₁ := rfl

/-- Explicit SSP–RK3 elastoplastic source step bound
(`\eqref{eq:cylindrical-shock-source-step}`). -/
noncomputable def cylindricalSourceStepBound (cSrc maxRate : ℝ) : ℝ := cSrc / maxRate
theorem cylindricalSourceStepBound_def (cSrc maxRate : ℝ) :
    cylindricalSourceStepBound cSrc maxRate = cSrc / maxRate := rfl

/-- **Elastoplastic copper relaxation positivity, isochoricity, and yield-scaling properties**. -/
theorem cylindrical_elastoplastic_relaxation_properties (C : GPRClosure) (τ₀ σ₀ cSrc : ℝ)
    (np : ℕ) :
    (∀ {σ A : Mat3}, 0 < τ₀ → 0 < σ₀ → 0 < cSrc →
      0 < frobeniusNormSq (Elasticity.deviatoric σ) →
      0 < A.det →
      0 < cylindricalPlasticTau1 τ₀ σ₀ np σ ∧
      0 < cylindricalNodalSourceRate np A (cylindricalPlasticTau1 τ₀ σ₀ np σ) ∧
      0 < cylindricalSourceStepBound cSrc
        (cylindricalNodalSourceRate np A (cylindricalPlasticTau1 τ₀ σ₀ np σ))) ∧
    IsIsochoricSource (fun U ↦
      standardDistortionSource (cylindricalPlasticTau1 τ₀ σ₀ np (shearStress U.A (C.alphaA U)))
        U.A) ∧
    (σ₀ ≠ 0 → (σ₀ / (4 * σ₀)) ^ 6 = (1 / 4 : ℝ) ^ 6 ∧
      ∀ σ : Mat3, Real.sqrt (frobeniusNormSq (Elasticity.deviatoric σ)) = 4 * σ₀ →
        cylindricalPlasticTau1 τ₀ σ₀ 6 σ = τ₀ * (1 / 4 : ℝ) ^ 6) := by
  refine ⟨?_, isIsochoricSource_standardDistortionSource _, fun hσ0 ↦ ?_⟩
  · intro σ A hτ₀ hσ₀ hcSrc hdev hdet
    have hsqrt : 0 < Real.sqrt (frobeniusNormSq (Elasticity.deviatoric σ)) :=
      Real.sqrt_pos.mpr hdev
    have htau : 0 < cylindricalPlasticTau1 τ₀ σ₀ np σ := by
      rw [cylindricalPlasticTau1_def]; exact mul_pos hτ₀ (pow_pos (div_pos hσ₀ hsqrt) np)
    have hrate : 0 < cylindricalNodalSourceRate np A (cylindricalPlasticTau1 τ₀ σ₀ np σ) := by
      rw [cylindricalNodalSourceRate_def]
      exact div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hdet _)) (by positivity))
        htau
    exact ⟨htau, hrate, by rw [cylindricalSourceStepBound_def]; exact div_pos hcSrc hrate⟩
  · have hpow : (σ₀ / (4 * σ₀)) ^ 6 = (1 / 4 : ℝ) ^ 6 := by congr 1; field_simp [hσ0]
    exact ⟨hpow, fun σ hnorm ↦ by rw [cylindricalPlasticTau1_def, hnorm, hpow]⟩

end BenchmarkInstantiations

end Papers.arxiv_2610_34755
