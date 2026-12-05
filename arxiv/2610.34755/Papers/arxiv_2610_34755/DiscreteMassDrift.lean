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

public import Papers.arxiv_2610_34755.TimeIntegration
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Domain Regularity and Fully Discrete Mass-Drift Instantiations

This module establishes the non-global-Lipschitz obstruction, open-domain `C^3` / `C^∞` regularity
of the stiffened-gas `GC-DG` operators, and concrete multi-element SSP–RK3 mass-drift
instantiations on periodic and open-boundary Cartesian meshes under standard Lean axioms:
* `not_globally_lipschitz_dgGlobalMass`: explicit cubic-scaling proof along `t • I_3` showing
  that `dgGlobalMass` is not globally Lipschitz on the unconstrained nodal state space,
  necessitating localization to an open admissible domain `admissibleDGFieldSet`;
* `admissibleDGFieldSet`, `isOpen_admissibleDGFieldSet`, `contDiffOn_gcdgRHS_stiffenedGas`,
  `contDiffOn_dgBoundaryMassFlux`, and `contDiff_dgGlobalMass`: `C^3` smoothness of the
  stiffened-gas `GC-DG` spatial operator and outward boundary mass flux on the open admissible
  nodal state domain, together with `C^∞` smoothness of the global discrete mass;
* `periodic_bernoulli_relaxation_mass_drift` and `open_equilibrium_mass_drift`: end-to-end
  instantiations of `rem_ssprk3_periodic_global_mass_drift` and
  `rem_ssprk3_local_and_global_mass_drift` on `periodicCartesianDGMesh2x2` (with an exact
  time-varying stiffened-gas Bernoulli thermal-impulse relaxation trajectory) and
  `openCartesianDGMesh2x2` (combining `thm_global_semidiscrete_mass`, `ContDiffOn`, and
  localized SSP–RK3 mass drift).

## Main declarations

* `Papers.arxiv_2610_34755.not_globally_lipschitz_dgGlobalMass`,
  `Papers.arxiv_2610_34755.admissibleDGFieldSet`,
  `Papers.arxiv_2610_34755.isOpen_admissibleDGFieldSet`,
  `Papers.arxiv_2610_34755.contDiffOn_gcdgRHS_stiffenedGas`,
  `Papers.arxiv_2610_34755.contDiffOn_dgBoundaryMassFlux`,
  `Papers.arxiv_2610_34755.contDiff_dgGlobalMass`.
* `Papers.arxiv_2610_34755.periodic_bernoulli_relaxation_mass_drift`,
  `Papers.arxiv_2610_34755.open_equilibrium_mass_drift`.

## Source correspondence

* Section 6 and Remark 6.1, together with the stiffened-gas closure and global
  `CartesianDGMesh` operators.

## Formalization Notes

None in the scope of this module (`arXiv:2610.34755`).
-/

public section

namespace Papers.arxiv_2610_34755

open Matrix Set NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState

/-! ### 1. Non-Global Lipschitz Obstruction and Smoothness on Open Admissible Domains -/

section DomainRegularity

/-- Global LGL mass `dgGlobalMass ρ₀ M N` is NOT globally Lipschitz on the unconstrained state
space whenever `M` has an active element with positive geometry (`0 < hx`, `0 < hy`), `1 ≤ N`,
and `ρ₀ ≠ 0`, demonstrated via cubic determinant scaling `t • I_3`. -/
theorem not_globally_lipschitz_dgGlobalMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CartesianDGMesh κ) {ρ₀ : ℝ} {N : ℕ} (hρ₀ : ρ₀ ≠ 0) (hN : 1 ≤ N)
    (hne : M.elems.Nonempty)
    (hpos : ∀ K ∈ M.elems, 0 < (M.elem K).hx ∧ 0 < (M.elem K).hy) :
    ¬ ∃ L_lip : ℝ, ∀ U V : κ → NodalField N,
      |dgGlobalMass ρ₀ M N U - dgGlobalMass ρ₀ M N V| ≤ L_lip * ‖U - V‖ := by
  rintro ⟨L_lip, hL⟩
  let constField : ℝ → κ → NodalField N :=
    fun t _ _ _ ↦ ⟨0, t • (1 : Matrix (Fin 3) (Fin 3) ℝ), 0⟩
  have hmass_const : ∀ t : ℝ,
      dgGlobalMass ρ₀ M N (constField t) =
        (∑ K ∈ M.elems, (M.elem K).hx * (M.elem K).hy) * ρ₀ * t ^ 3 := by
    intro t
    have hdet : ∀ K i j, recoveredDensity ρ₀ (constField t K i j) = ρ₀ * t ^ 3 := fun _ _ _ ↦ by
      rw [recoveredDensity_def]
      dsimp [constField]
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [dgGlobalMass_def]
    calc ∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (M.elem K).subcellMass N i j * recoveredDensity ρ₀ (constField t K i j)
        = ∑ K ∈ M.elems, (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            (M.elem K).subcellMass N i j) * (ρ₀ * t ^ 3) := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          simp_rw [hdet K, ← Finset.sum_mul]
      _ = (∑ K ∈ M.elems, (M.elem K).hx * (M.elem K).hy) * ρ₀ * t ^ 3 := by
          simp_rw [CartesianElement2D.sum_subcellMass _ hN, ← Finset.sum_mul, mul_assoc]
  let S_area : ℝ := ∑ K ∈ M.elems, (M.elem K).hx * (M.elem K).hy
  have hS_pos : 0 < S_area := Finset.sum_pos
    (fun K hK ↦ mul_pos (hpos K hK).1 (hpos K hK).2) hne
  have hnorm_diff : ∀ t : ℝ, ‖constField t - constField 0‖ ≤ |t| := by
    intro t
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]; intro K
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]; intro i
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]; intro j
    change ‖constField t K i j - constField 0 K i j‖ ≤ |t|
    rw [ReducedGPRState.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [constField, zero_smul, sub_zero, ReducedGPRState.sub_Y, ReducedGPRState.sub_A,
      ReducedGPRState.sub_J, ConsBlock.norm_def, Prod.norm_def]
    refine max_le (by simp) (max_le ?_ (by simp))
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]; intro r
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]; intro s
    change |(t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) r s| ≤ |t|
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [Matrix.one_apply_ne hrs]
  let t : ℝ := max 1 (|L_lip| / (S_area * |ρ₀|) + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbd := hL (constField t) (constField 0)
  rw [hmass_const t, hmass_const 0] at hbd
  have hlhs : |(S_area * ρ₀ * t ^ 3) - (S_area * ρ₀ * 0 ^ 3)| = S_area * |ρ₀| * t ^ 3 := by
    have hpow0 : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [hpow0, mul_zero, sub_zero, abs_mul, abs_mul, abs_of_pos hS_pos,
      abs_of_pos (pow_pos ht_pos 3)]
  rw [hlhs] at hbd
  have hL_nn : 0 ≤ L_lip := by
    have h0 := hL (constField 1) (constField 0)
    rw [hmass_const 1, hmass_const 0] at h0
    by_contra hneg; push Not at hneg
    have hrhs : L_lip * ‖constField 1 - constField 0‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (norm_nonneg _)
    have hpos_lhs : 0 < |S_area * ρ₀ * 1 ^ 3 - S_area * ρ₀ * 0 ^ 3| := by
      have h13 : (1 : ℝ) ^ 3 = 1 := by norm_num
      have h03 : (0 : ℝ) ^ 3 = 0 := by norm_num
      rw [h13, h03, mul_one, mul_zero, sub_zero]
      exact abs_pos.mpr (mul_ne_zero hS_pos.ne' hρ₀)
    linarith
  have hrhs : L_lip * ‖constField t - constField 0‖ ≤ L_lip * t :=
    mul_le_mul_of_nonneg_left ((hnorm_diff t).trans_eq (abs_of_pos ht_pos)) hL_nn
  have hcontra : S_area * |ρ₀| * t ^ 3 ≤ L_lip * t := hbd.trans hrhs
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht2 : t ^ 2 ≥ |L_lip| / (S_area * |ρ₀|) + 1 :=
    (le_max_right _ _).trans (by nlinarith)
  have hSρ : 0 < S_area * |ρ₀| := mul_pos hS_pos (abs_pos.mpr hρ₀)
  have hlt : L_lip < S_area * |ρ₀| * t ^ 2 := by
    have h2 : |L_lip| + S_area * |ρ₀| ≤ S_area * |ρ₀| * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left ht2 hSρ.le
      have hid : S_area * |ρ₀| * (|L_lip| / (S_area * |ρ₀|) + 1) =
          |L_lip| + S_area * |ρ₀| := by field_simp [hSρ.ne']
      linarith
    linarith [le_abs_self L_lip]
  nlinarith [ht_pos]

private noncomputable def stateProjM (r : Fin 3) : ReducedGPRState →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).comp
    (((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
        ConsBlock.equivProd.toLinearIsometry.toContinuousLinearMap).comp
      ((ContinuousLinearMap.fst ℝ ConsBlock _).comp
        ReducedGPRState.equivProd.toLinearIsometry.toContinuousLinearMap))

private noncomputable def stateProjE : ReducedGPRState →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      ConsBlock.equivProd.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.fst ℝ ConsBlock _).comp
      ReducedGPRState.equivProd.toLinearIsometry.toContinuousLinearMap)

private noncomputable def stateProjA (i j : Fin 3) : ReducedGPRState →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → Fin 3 → ℝ) (Fin 3 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ConsBlock _).comp
          ReducedGPRState.equivProd.toLinearIsometry.toContinuousLinearMap)))

private noncomputable def stateProjJ (r : Fin 3) : ReducedGPRState →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).comp
    ((ContinuousLinearMap.snd ℝ (Fin 3 → Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ConsBlock _).comp
        ReducedGPRState.equivProd.toLinearIsometry.toContinuousLinearMap))

private noncomputable def stateProjY : ReducedGPRState →L[ℝ] ConsBlock :=
  (ContinuousLinearMap.fst ℝ ConsBlock _).comp
    ReducedGPRState.equivProd.toLinearIsometry.toContinuousLinearMap

private noncomputable def stateFromCoords :
    ((Fin 3 → ℝ) × ℝ) × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ReducedGPRState :=
  ReducedGPRState.equivProd.symm.toLinearIsometry.toContinuousLinearMap.comp
    (ConsBlock.equivProd.symm.toLinearIsometry.toContinuousLinearMap.prodMap
      (ContinuousLinearMap.id ℝ ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ))))

private theorem stateFromCoords_apply
    (p : ((Fin 3 → ℝ) × ℝ) × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ))) :
    stateFromCoords p = ⟨⟨p.1.1, p.1.2⟩, Matrix.of p.2.1, p.2.2⟩ := rfl

private noncomputable def nodeEvalCLM {κ : Type*} (N : ℕ) (K : κ)
    (i j : Fin (N + 1)) : (κ → NodalField N) →L[ℝ] ReducedGPRState :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ ReducedGPRState) j).comp
    ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + 1) ↦ Fin (N + 1) → ReducedGPRState) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ NodalField N) K))

private theorem contDiff_stateDet : ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ U.A.det) := by
  have hfn : (fun U : ReducedGPRState ↦ U.A.det) = fun U ↦
      stateProjA 0 0 U * stateProjA 1 1 U * stateProjA 2 2 U -
        stateProjA 0 0 U * stateProjA 1 2 U * stateProjA 2 1 U -
        stateProjA 0 1 U * stateProjA 1 0 U * stateProjA 2 2 U +
        stateProjA 0 1 U * stateProjA 1 2 U * stateProjA 2 0 U +
        stateProjA 0 2 U * stateProjA 1 0 U * stateProjA 2 1 U -
        stateProjA 0 2 U * stateProjA 1 1 U * stateProjA 2 0 U := by
    ext U; rw [Matrix.det_fin_three]; rfl
  rw [hfn]
  have hA : ∀ i j : Fin 3, ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ stateProjA i j U) :=
    fun i j ↦ (stateProjA i j).contDiff
  fun_prop

private theorem contDiff_stateCofactor (i j : Fin 3) :
    ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ U.A.cofactor i j) := by
  have hA : ∀ r s : Fin 3, ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ stateProjA r s U) :=
    fun r s ↦ (stateProjA r s).contDiff
  have hadj : ∀ U : ReducedGPRState, U.A.cofactor i j =
      (Matrix.of ![![stateProjA 1 1 U * stateProjA 2 2 U - stateProjA 1 2 U * stateProjA 2 1 U,
          -(stateProjA 0 1 U * stateProjA 2 2 U) + stateProjA 0 2 U * stateProjA 2 1 U,
          stateProjA 0 1 U * stateProjA 1 2 U - stateProjA 0 2 U * stateProjA 1 1 U],
        ![-(stateProjA 1 0 U * stateProjA 2 2 U) + stateProjA 1 2 U * stateProjA 2 0 U,
          stateProjA 0 0 U * stateProjA 2 2 U - stateProjA 0 2 U * stateProjA 2 0 U,
          -(stateProjA 0 0 U * stateProjA 1 2 U) + stateProjA 0 2 U * stateProjA 1 0 U],
        ![stateProjA 1 0 U * stateProjA 2 1 U - stateProjA 1 1 U * stateProjA 2 0 U,
          -(stateProjA 0 0 U * stateProjA 2 1 U) + stateProjA 0 1 U * stateProjA 2 0 U,
          stateProjA 0 0 U * stateProjA 1 1 U - stateProjA 0 1 U * stateProjA 1 0 U]]) j i :=
    fun U ↦ by change U.A.adjugate j i = _; rw [Matrix.adjugate_fin_three]; rfl
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨0, hi⟩ ⟨0, hj⟩) = fun U ↦
        stateProjA 1 1 U * stateProjA 2 2 U - stateProjA 1 2 U * stateProjA 2 1 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨0, hi⟩ ⟨1, hj⟩) = fun U ↦
        -(stateProjA 1 0 U * stateProjA 2 2 U) + stateProjA 1 2 U * stateProjA 2 0 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨0, hi⟩ ⟨2, hj⟩) = fun U ↦
        stateProjA 1 0 U * stateProjA 2 1 U - stateProjA 1 1 U * stateProjA 2 0 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨1, hi⟩ ⟨0, hj⟩) = fun U ↦
        -(stateProjA 0 1 U * stateProjA 2 2 U) + stateProjA 0 2 U * stateProjA 2 1 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨1, hi⟩ ⟨1, hj⟩) = fun U ↦
        stateProjA 0 0 U * stateProjA 2 2 U - stateProjA 0 2 U * stateProjA 2 0 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨1, hi⟩ ⟨2, hj⟩) = fun U ↦
        -(stateProjA 0 0 U * stateProjA 2 1 U) + stateProjA 0 1 U * stateProjA 2 0 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨2, hi⟩ ⟨0, hj⟩) = fun U ↦
        stateProjA 0 1 U * stateProjA 1 2 U - stateProjA 0 2 U * stateProjA 1 1 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨2, hi⟩ ⟨1, hj⟩) = fun U ↦
        -(stateProjA 0 0 U * stateProjA 1 2 U) + stateProjA 0 2 U * stateProjA 1 0 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop
  · have hfn : (fun U : ReducedGPRState ↦ U.A.cofactor ⟨2, hi⟩ ⟨2, hj⟩) = fun U ↦
        stateProjA 0 0 U * stateProjA 1 1 U - stateProjA 0 1 U * stateProjA 1 0 U :=
      funext fun U ↦ hadj U
    rw [hfn]; fun_prop

private theorem distortionDev_entry (A : Matrix (Fin 3) (Fin 3) ℝ) (j k : Fin 3) :
    distortionDev A j k = (∑ a : Fin 3, A a j * A a k) -
      (1 / 3 : ℝ) * ((∑ a : Fin 3, A a 0 * A a 0) + (∑ a : Fin 3, A a 1 * A a 1) +
        (∑ a : Fin 3, A a 2 * A a 2)) * (if j = k then 1 else 0) := by
  rw [distortionDev_def, Elasticity.deviatoric_apply, distortionMetric_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.one_apply, Fintype.card_fin, Fin.sum_univ_three]
  norm_num

private theorem contDiff_stateDistortionDev (j k : Fin 3) :
    ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ distortionDev U.A j k) := by
  have heq : (fun U : ReducedGPRState ↦ distortionDev U.A j k) = fun U ↦
      (stateProjA 0 j U * stateProjA 0 k U + stateProjA 1 j U * stateProjA 1 k U +
        stateProjA 2 j U * stateProjA 2 k U) -
      (1 / 3 : ℝ) * ((stateProjA 0 0 U * stateProjA 0 0 U + stateProjA 1 0 U * stateProjA 1 0 U +
          stateProjA 2 0 U * stateProjA 2 0 U) +
        (stateProjA 0 1 U * stateProjA 0 1 U + stateProjA 1 1 U * stateProjA 1 1 U +
          stateProjA 2 1 U * stateProjA 2 1 U) +
        (stateProjA 0 2 U * stateProjA 0 2 U + stateProjA 1 2 U * stateProjA 1 2 U +
          stateProjA 2 2 U * stateProjA 2 2 U)) * (if j = k then (1 : ℝ) else 0) := by
    ext U; rw [distortionDev_entry, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]; rfl
  rw [heq]
  have hA : ∀ r s : Fin 3, ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ stateProjA r s U) :=
    fun r s ↦ (stateProjA r s).contDiff
  fun_prop

private theorem contDiff_stateShearInvariant :
    ContDiff ℝ ⊤ (fun U : ReducedGPRState ↦ shearInvariant U.A) := by
  have hD := contDiff_stateDistortionDev
  have hsum : (fun U : ReducedGPRState ↦ shearInvariant U.A) = fun U ↦
      ∑ j : Fin 3, ∑ k : Fin 3, distortionDev U.A j k * distortionDev U.A j k := by
    ext U; simp [shearInvariant_def, frobeniusNormSq_def, frobeniusInner_def]
  rw [hsum]; simp_rw [Fin.sum_univ_three]; fun_prop

private theorem contDiffOn_state_of_Y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {n : WithTop ℕ∞}
    {Y_fn : E → ConsBlock} {A : E → Matrix (Fin 3) (Fin 3) ℝ} {J : E → Fin 3 → ℝ}
    (hY : ContDiffOn ℝ n Y_fn Ω) (hA : ∀ i j, ContDiffOn ℝ n (fun x ↦ A x i j) Ω)
    (hJ : ∀ r, ContDiffOn ℝ n (fun x ↦ J x r) Ω) :
    ContDiffOn ℝ n (fun x ↦ (⟨Y_fn x, A x, J x⟩ : ReducedGPRState)) Ω := by
  have hA_pi : ContDiffOn ℝ n (fun x i j ↦ A x i j) Ω :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hA i j
  have hJ_pi : ContDiffOn ℝ n J Ω := contDiffOn_pi.mpr hJ
  have heq : (fun x ↦ (⟨Y_fn x, A x, J x⟩ : ReducedGPRState)) = fun x ↦
      ReducedGPRState.equivProd.symm.toLinearIsometry.toContinuousLinearMap
        (Y_fn x, ((fun i j ↦ A x i j), J x)) := by
    ext x <;> rfl
  rw [heq]
  have hclm : ContDiff ℝ n
      (ReducedGPRState.equivProd.symm.toLinearIsometry.toContinuousLinearMap :
        ConsBlock × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) → ReducedGPRState) :=
    ContinuousLinearMap.contDiff _
  exact hclm.comp_contDiffOn (hY.prodMk (hA_pi.prodMk hJ_pi))

private theorem contDiffOn_consBlock_assembly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {n : WithTop ℕ∞} {m : E → Fin 3 → ℝ} {E_fn : E → ℝ}
    (hm : ∀ r, ContDiffOn ℝ n (fun x ↦ m x r) Ω) (hE : ContDiffOn ℝ n E_fn Ω) :
    ContDiffOn ℝ n (fun x ↦ (⟨m x, E_fn x⟩ : ConsBlock)) Ω :=
  ConsBlock.equivProd.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((contDiffOn_pi.mpr hm).prodMk hE)

private theorem contDiffOn_pair_recoveredDensity_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {u : E → ReducedGPRState}
    (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) :
    ContDiffOn ℝ 3 (fun x ↦ (recoveredDensity ρ₀ (u x))⁻¹) S :=
  (contDiffOn_const.mul (contDiff_stateDet.of_le le_top |>.comp_contDiffOn hu)).inv
    fun x hx ↦ mul_ne_zero hρ₀ (hdet x hx)

private theorem contDiffOn_pair_recoveredVelocity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {u : E → ReducedGPRState}
    (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) (r : Fin 3) :
    ContDiffOn ℝ 3 (fun x ↦ recoveredVelocity ρ₀ (u x) r) S := by
  have hfn : (fun x ↦ recoveredVelocity ρ₀ (u x) r) =
      fun x ↦ (recoveredDensity ρ₀ (u x))⁻¹ * stateProjM r (u x) := by
    ext x; simp [recoveredVelocity_def, stateProjM]
  rw [hfn]
  exact (contDiffOn_pair_recoveredDensity_inv hρ₀ hu hdet).mul
    ((stateProjM r).contDiff.of_le le_top |>.comp_contDiffOn hu)

private theorem contDiffOn_pair_nonHydroSpecificEnergy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (ρ₀ c_s c_h : ℝ) (hρ₀ : ρ₀ ≠ 0)
    {u : E → ReducedGPRState} (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) :
    ContDiffOn ℝ 3 (fun x ↦ nonHydroSpecificEnergy
      (recoveredVelocity ρ₀ (u x)) c_s c_h (u x).A (u x).J) S := by
  have hv := contDiffOn_pair_recoveredVelocity hρ₀ hu hdet
  have hJ : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjJ r (u x)) S :=
    fun r ↦ (stateProjJ r).contDiff.of_le le_top |>.comp_contDiffOn hu
  have hpsi : ContDiffOn ℝ 3 (fun x ↦ shearInvariant (u x).A) S :=
    contDiff_stateShearInvariant.of_le le_top |>.comp_contDiffOn hu
  have hvdot : ContDiffOn ℝ 3
      (fun x ↦ recoveredVelocity ρ₀ (u x) ⬝ᵥ recoveredVelocity ρ₀ (u x)) S := by
    simp_rw [dotProduct, Fin.sum_univ_three]
    exact (((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1))).add ((hv 2).mul (hv 2))
  have hJdot : ContDiffOn ℝ 3 (fun x ↦ (u x).J ⬝ᵥ (u x).J) S := by
    simp_rw [dotProduct, Fin.sum_univ_three]
    exact (((hJ 0).mul (hJ 0)).add ((hJ 1).mul (hJ 1))).add ((hJ 2).mul (hJ 2))
  simp_rw [nonHydroSpecificEnergy_def]
  exact ((contDiffOn_const.mul hvdot).add (contDiffOn_const.mul hpsi)).add
    (contDiffOn_const.mul hJdot)

private theorem contDiffOn_pair_stiffenedTemperature {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0)
    {u : E → ReducedGPRState} (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) :
    ContDiffOn ℝ 3 (fun x ↦ (stiffenedGasGPRClosure P).temperature (u x)) S := by
  have hinv := contDiffOn_pair_recoveredDensity_inv hρ₀ hu hdet
  have hE : ContDiffOn ℝ 3 (fun x ↦ stateProjE (u x)) S :=
    stateProjE.contDiff.of_le le_top |>.comp_contDiffOn hu
  have hnh := contDiffOn_pair_nonHydroSpecificEnergy P.ρ₀ P.c_s P.c_h hρ₀ hu hdet
  simp_rw [stiffenedGasGPRClosure_temperature]
  exact (((hE.mul hinv).sub hnh).sub (contDiffOn_const.mul hinv)).div_const P.c_v

/-- Open admissible nodal state domain on a `CartesianDGMesh` for stiffened-gas parameters `P`:
every active node has `0 < det A` and `0 < temperature U`. -/
def admissibleDGFieldSet {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (P : StiffenedGasEOS) (N : ℕ) : Set (κ → NodalField N) :=
  {U | ∀ K ∈ M.elems, ∀ i j : Fin (N + 1),
    0 < (U K i j).A.det ∧ 0 < (stiffenedGasGPRClosure P).temperature (U K i j)}

theorem admissibleDGFieldSet_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (P : StiffenedGasEOS) (N : ℕ) :
    admissibleDGFieldSet M P N = {U | ∀ K ∈ M.elems, ∀ i j : Fin (N + 1),
      0 < (U K i j).A.det ∧ 0 < (stiffenedGasGPRClosure P).temperature (U K i j)} := by
  rfl

private def stiffenedGasNodeAdm (P : StiffenedGasEOS) : Set ReducedGPRState :=
  {u | 0 < u.A.det ∧ 0 < (stiffenedGasGPRClosure P).temperature u}

theorem isOpen_admissibleDGFieldSet {κ : Type*} [DecidableEq κ]
    (M : CartesianDGMesh κ) (P : StiffenedGasEOS) (N : ℕ) (hρ₀ : P.ρ₀ ≠ 0) :
    IsOpen (admissibleDGFieldSet M P N) := by
  have hdet_open : IsOpen {u : ReducedGPRState | 0 < u.A.det} :=
    isOpen_lt continuous_const contDiff_stateDet.continuous
  have hT_c : ContinuousOn (stiffenedGasGPRClosure P).temperature
      {u : ReducedGPRState | 0 < u.A.det} :=
    (contDiffOn_pair_stiffenedTemperature P hρ₀ contDiffOn_id
      (fun u (hu : 0 < u.A.det) ↦ hu.ne')).continuousOn
  have hnode_open : IsOpen (stiffenedGasNodeAdm P) :=
    hT_c.isOpen_inter_preimage hdet_open isOpen_Ioi
  have hmesh_eq : admissibleDGFieldSet M P N =
      ⋂ K ∈ M.elems, ⋂ i : Fin (N + 1), ⋂ j : Fin (N + 1),
        (fun U : κ → NodalField N ↦ U K i j) ⁻¹' stiffenedGasNodeAdm P := by
    ext U; simp [admissibleDGFieldSet, stiffenedGasNodeAdm]
  rw [hmesh_eq]
  exact isOpen_biInter_finset fun K _ ↦ isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ hnode_open.preimage
      ((continuous_apply j).comp ((continuous_apply i).comp (continuous_apply K)))

private theorem contDiffOn_pair_stiffenedPressure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0)
    {u : E → ReducedGPRState} (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) :
    ContDiffOn ℝ 3 (fun x ↦ (stiffenedGasGPRClosure P).pressure (u x)) S := by
  have hinv := contDiffOn_pair_recoveredDensity_inv hρ₀ hu hdet
  have hρ : ContDiffOn ℝ 3 (fun x ↦ recoveredDensity P.ρ₀ (u x)) S :=
    contDiffOn_const.mul (contDiff_stateDet.of_le le_top |>.comp_contDiffOn hu)
  have hE : ContDiffOn ℝ 3 (fun x ↦ stateProjE (u x)) S :=
    stateProjE.contDiff.of_le le_top |>.comp_contDiffOn hu
  have hnh := contDiffOn_pair_nonHydroSpecificEnergy P.ρ₀ P.c_s P.c_h hρ₀ hu hdet
  have h_eq : (fun x ↦ (stiffenedGasGPRClosure P).pressure (u x)) = fun x ↦
      (P.γ - 1) * recoveredDensity P.ρ₀ (u x) * (stateProjE (u x) *
        (recoveredDensity P.ρ₀ (u x))⁻¹ -
          nonHydroSpecificEnergy (recoveredVelocity P.ρ₀ (u x)) P.c_s P.c_h (u x).A (u x).J) -
      P.γ * P.p_inf := by ext x; rfl
  rw [h_eq]
  exact ((contDiffOn_const.mul hρ).mul ((hE.mul hinv).sub hnh)).sub contDiffOn_const

private theorem contDiffOn_pair_physFluxY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0) {u : E → ReducedGPRState}
    (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) (n : Fin 3 → ℝ) :
    ContDiffOn ℝ 3 (fun x ↦ (stiffenedGasGPRClosure P).physFluxY (u x) n) S := by
  let C := stiffenedGasGPRClosure P
  have hv := contDiffOn_pair_recoveredVelocity hρ₀ hu hdet
  have hρ : ContDiffOn ℝ 3 (fun x ↦ recoveredDensity P.ρ₀ (u x)) S :=
    contDiffOn_const.mul (contDiff_stateDet.of_le le_top |>.comp_contDiffOn hu)
  have hp := contDiffOn_pair_stiffenedPressure P hρ₀ hu hdet
  have hT := contDiffOn_pair_stiffenedTemperature P hρ₀ hu hdet
  have hE : ContDiffOn ℝ 3 (fun x ↦ stateProjE (u x)) S :=
    stateProjE.contDiff.of_le le_top |>.comp_contDiffOn hu
  have hA : ∀ i j : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjA i j (u x)) S :=
    fun i j ↦ (stateProjA i j).contDiff.of_le le_top |>.comp_contDiffOn hu
  have hJ : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjJ r (u x)) S :=
    fun r ↦ (stateProjJ r).contDiff.of_le le_top |>.comp_contDiffOn hu
  have hD : ∀ j k : Fin 3, ContDiffOn ℝ 3 (fun x ↦ distortionDev (u x).A j k) S :=
    fun j k ↦ (contDiff_stateDistortionDev j k).of_le le_top |>.comp_contDiffOn hu
  have hα : ∀ j k : Fin 3, ContDiffOn ℝ 3 (fun x ↦ C.alphaA (u x) j k) S := by
    intro j k
    have heq : (fun x ↦ C.alphaA (u x) j k) = fun x ↦ (recoveredDensity P.ρ₀ (u x) * P.c_s ^ 2) *
        (stateProjA j 0 (u x) * distortionDev (u x).A 0 k +
          stateProjA j 1 (u x) * distortionDev (u x).A 1 k +
          stateProjA j 2 (u x) * distortionDev (u x).A 2 k) := by
      ext x
      have hα_eq : C.alphaA (u x) = (recoveredDensity P.ρ₀ (u x) * P.c_s ^ 2) •
          ((u x).A * distortionDev (u x).A) := rfl
      rw [hα_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three]
      rfl
    rw [heq]
    exact (hρ.mul contDiffOn_const).mul
      ((((hA j 0).mul (hD 0 k)).add ((hA j 1).mul (hD 1 k))).add ((hA j 2).mul (hD 2 k)))
  have hβ : ∀ k : Fin 3, ContDiffOn ℝ 3 (fun x ↦ C.betaJ (u x) k) S := fun k ↦
    (hρ.mul contDiffOn_const).mul (hJ k)
  have hmomTen : ∀ i k : Fin 3, ContDiffOn ℝ 3 (fun x ↦ C.momentumFluxTensor (u x) i k) S := by
    intro i k
    have heq : (fun x ↦ C.momentumFluxTensor (u x) i k) = fun x ↦
        (recoveredDensity P.ρ₀ (u x) * (recoveredVelocity P.ρ₀ (u x) i *
          recoveredVelocity P.ρ₀ (u x) k) + C.pressure (u x) * (if i = k then (1 : ℝ) else 0)) +
          (stateProjA 0 i (u x) * C.alphaA (u x) 0 k +
            stateProjA 1 i (u x) * C.alphaA (u x) 1 k +
            stateProjA 2 i (u x) * C.alphaA (u x) 2 k) + stateProjJ i (u x) * C.betaJ (u x) k := by
      ext x
      simp [C, GPRClosure.momentumFluxTensor_def, Matrix.add_apply, Matrix.smul_apply,
        vecOuter_apply, Matrix.one_apply, smul_eq_mul, shearStress_apply, thermalStress_apply,
        Fin.sum_univ_three]; rfl
    rw [heq]
    have hσ := (((hA 0 i).mul (hα 0 k)).add ((hA 1 i).mul (hα 1 k))).add ((hA 2 i).mul (hα 2 k))
    exact (((hρ.mul ((hv i).mul (hv k))).add (hp.mul contDiffOn_const)).add hσ).add
      ((hJ i).mul (hβ k))
  have henergy : ∀ k : Fin 3, ContDiffOn ℝ 3 (fun x ↦ C.energyFluxVec (u x) k) S := by
    intro k
    have heq : (fun x ↦ C.energyFluxVec (u x) k) = fun x ↦
        (stateProjE (u x) + C.pressure (u x)) * recoveredVelocity P.ρ₀ (u x) k +
          (∑ i : Fin 3, recoveredVelocity P.ρ₀ (u x) i *
            (stateProjA 0 i (u x) * C.alphaA (u x) 0 k +
              stateProjA 1 i (u x) * C.alphaA (u x) 1 k +
              stateProjA 2 i (u x) * C.alphaA (u x) 2 k +
              stateProjJ i (u x) * C.betaJ (u x) k)) +
          C.temperature (u x) * C.betaJ (u x) k := by
      ext x
      simp [C, GPRClosure.energyFluxVec_apply, shearStress_apply, thermalStress_apply,
        Fin.sum_univ_three]; rfl
    rw [heq]
    have hterm : ∀ i : Fin 3, ContDiffOn ℝ 3 (fun x ↦ recoveredVelocity P.ρ₀ (u x) i *
        (stateProjA 0 i (u x) * C.alphaA (u x) 0 k +
          stateProjA 1 i (u x) * C.alphaA (u x) 1 k +
          stateProjA 2 i (u x) * C.alphaA (u x) 2 k +
          stateProjJ i (u x) * C.betaJ (u x) k)) S := fun i ↦
      (hv i).mul (((((hA 0 i).mul (hα 0 k)).add ((hA 1 i).mul (hα 1 k))).add
        ((hA 2 i).mul (hα 2 k))).add ((hJ i).mul (hβ k)))
    have hvisc : ContDiffOn ℝ 3 (fun x ↦ ∑ i : Fin 3, recoveredVelocity P.ρ₀ (u x) i *
        (stateProjA 0 i (u x) * C.alphaA (u x) 0 k +
          stateProjA 1 i (u x) * C.alphaA (u x) 1 k +
          stateProjA 2 i (u x) * C.alphaA (u x) 2 k +
          stateProjJ i (u x) * C.betaJ (u x) k)) S := by
      simp_rw [Fin.sum_univ_three]; exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact (((hE.add hp).mul (hv k)).add hvisc).add (hT.mul (hβ k))
  refine contDiffOn_consBlock_assembly (fun i ↦ ?_) ?_
  · change ContDiffOn ℝ 3 (fun x ↦ (C.physFluxY (u x) n).m i) S
    have heq : (fun x ↦ (C.physFluxY (u x) n).m i) = fun x ↦
        C.momentumFluxTensor (u x) i 0 * n 0 + C.momentumFluxTensor (u x) i 1 * n 1 +
          C.momentumFluxTensor (u x) i 2 * n 2 := by
      ext x; simp [GPRClosure.physFluxY_m, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]
    exact (((hmomTen i 0).mul contDiffOn_const).add ((hmomTen i 1).mul contDiffOn_const)).add
      ((hmomTen i 2).mul contDiffOn_const)
  · change ContDiffOn ℝ 3 (fun x ↦ (C.physFluxY (u x) n).totalEnergy) S
    have heq : (fun x ↦ (C.physFluxY (u x) n).totalEnergy) = fun x ↦
        C.energyFluxVec (u x) 0 * n 0 + C.energyFluxVec (u x) 1 * n 1 +
          C.energyFluxVec (u x) 2 * n 2 := by
      ext x; simp [GPRClosure.physFluxY_totalEnergy, dotProduct, Fin.sum_univ_three]
    rw [heq]
    exact (((henergy 0).mul contDiffOn_const).add ((henergy 1).mul contDiffOn_const)).add
      ((henergy 2).mul contDiffOn_const)

private theorem contDiffOn_pair_cofactorProjector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {u : E → ReducedGPRState}
    (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) (i j : Fin 3) :
    ContDiffOn ℝ 3 (fun x ↦ cofactorProjector (u x).A i j) S := by
  have hcof : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ (u x).A.cofactor r s) S :=
    fun r s ↦ (contDiff_stateCofactor r s).of_le le_top |>.comp_contDiffOn hu
  have hnorm : ContDiffOn ℝ 3 (fun x ↦ frobeniusNormSq (u x).A.cofactor) S := by
    have heq : (fun x ↦ frobeniusNormSq (u x).A.cofactor) = fun x ↦
        ∑ r : Fin 3, ((u x).A.cofactor r 0 * (u x).A.cofactor r 0 +
          (u x).A.cofactor r 1 * (u x).A.cofactor r 1 +
          (u x).A.cofactor r 2 * (u x).A.cofactor r 2) := by
      ext x; simp [frobeniusNormSq_def, frobeniusInner_def, Fin.sum_univ_three]
    rw [heq]; simp_rw [Fin.sum_univ_three]
    have hrow : ∀ r : Fin 3, ContDiffOn ℝ 3
        (fun x ↦ (u x).A.cofactor r 0 * (u x).A.cofactor r 0 +
          (u x).A.cofactor r 1 * (u x).A.cofactor r 1 +
          (u x).A.cofactor r 2 * (u x).A.cofactor r 2) S := fun r ↦
      (((hcof r 0).mul (hcof r 0)).add ((hcof r 1).mul (hcof r 1))).add
        ((hcof r 2).mul (hcof r 2))
    exact ((hrow 0).add (hrow 1)).add (hrow 2)
  have hnorm_ne : ∀ x ∈ S, frobeniusNormSq (u x).A.cofactor ≠ 0 := fun x hx ↦
    ((frobeniusNormSq_pos_iff (u x).A.cofactor).mpr
      (cofactor_ne_zero_of_det_ne_zero (hdet x hx))).ne'
  exact (hnorm.inv hnorm_ne).mul (hcof i j)

private theorem contDiffOn_pair_normalVel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {u : E → ReducedGPRState}
    (hu : ContDiffOn ℝ 3 u S) (hdet : ∀ x ∈ S, (u x).A.det ≠ 0) (n : Fin 3 → ℝ) :
    ContDiffOn ℝ 3 (fun x ↦ normalVel ρ₀ (u x) n) S := by
  have hv := contDiffOn_pair_recoveredVelocity hρ₀ hu hdet
  have heq : (fun x ↦ normalVel ρ₀ (u x) n) = fun x ↦
      recoveredVelocity ρ₀ (u x) 0 * n 0 + recoveredVelocity ρ₀ (u x) 1 * n 1 +
        recoveredVelocity ρ₀ (u x) 2 * n 2 := by
    ext x; simp [normalVel_def, dotProduct, Fin.sum_univ_three]
  rw [heq]
  exact (((hv 0).mul contDiffOn_const).add ((hv 1).mul contDiffOn_const)).add
    ((hv 2).mul contDiffOn_const)

private theorem contDiffOn_pair_gcFluctAMinus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    {uL uR : E → ReducedGPRState} (huL : ContDiffOn ℝ 3 uL S) (huR : ContDiffOn ℝ 3 uR S)
    (hdetL : ∀ x ∈ S, (uL x).A.det ≠ 0) (hdetR : ∀ x ∈ S, (uR x).A.det ≠ 0)
    (n : Fin 3 → ℝ) (i j : Fin 3) :
    ContDiffOn ℝ 3 (fun x ↦ gcFluctAMinus ρ₀ (uL x) (uR x) n i j) S := by
  have hvL := contDiffOn_pair_recoveredVelocity hρ₀ huL hdetL
  have hvR := contDiffOn_pair_recoveredVelocity hρ₀ huR hdetR
  have hAL : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjA r s (uL x)) S :=
    fun r s ↦ (stateProjA r s).contDiff.of_le le_top |>.comp_contDiffOn huL
  have hAR : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjA r s (uR x)) S :=
    fun r s ↦ (stateProjA r s).contDiff.of_le le_top |>.comp_contDiffOn huR
  have hvnL := contDiffOn_pair_normalVel hρ₀ huL hdetL n
  have hvnR := contDiffOn_pair_normalVel hρ₀ huR hdetR n
  have havg_vn : ContDiffOn ℝ 3 (fun x ↦ avgNormalVel ρ₀ (uL x) (uR x) n) S :=
    contDiffOn_const.mul (hvnL.add hvnR)
  have hjump_vn : ContDiffOn ℝ 3 (fun x ↦ jumpNormalVel ρ₀ (uL x) (uR x) n) S := hvnR.sub hvnL
  have hbaseA : ContDiffOn ℝ 3 (fun x ↦ baselineFluctAMinus ρ₀ (uL x) (uR x) n i j) S := by
    have heq : (fun x ↦ baselineFluctAMinus ρ₀ (uL x) (uR x) n i j) = fun x ↦
        (1 / 2 : ℝ) * avgNormalVel ρ₀ (uL x) (uR x) n * (stateProjA i j (uR x) -
          stateProjA i j (uL x)) +
          (1 / 2 : ℝ) * ((stateProjA i 0 (uL x) * (recoveredVelocity ρ₀ (uR x) 0 -
              recoveredVelocity ρ₀ (uL x) 0) +
            stateProjA i 1 (uL x) * (recoveredVelocity ρ₀ (uR x) 1 -
              recoveredVelocity ρ₀ (uL x) 1) +
            stateProjA i 2 (uL x) * (recoveredVelocity ρ₀ (uR x) 2 -
              recoveredVelocity ρ₀ (uL x) 2)) * n j) := by
      ext x
      simp [baselineFluctAMinus_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, vecOuter_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
      rfl
    rw [heq]
    have hmulv := (((hAL i 0).mul ((hvR 0).sub (hvL 0))).add
      ((hAL i 1).mul ((hvR 1).sub (hvL 1)))).add ((hAL i 2).mul ((hvR 2).sub (hvL 2)))
    exact ((contDiffOn_const.mul havg_vn).mul ((hAR i j).sub (hAL i j))).add
      (contDiffOn_const.mul (hmulv.mul contDiffOn_const))
  have hdetL_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn huL
  have hdetR_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn huR
  have hcofL : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ (uL x).A.cofactor r s) S :=
    fun r s ↦ (contDiff_stateCofactor r s).of_le le_top |>.comp_contDiffOn huL
  have hcofR : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ (uR x).A.cofactor r s) S :=
    fun r s ↦ (contDiff_stateCofactor r s).of_le le_top |>.comp_contDiffOn huR
  have hfrob : ∀ {c : E → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ r s, ContDiffOn ℝ 3 (fun x ↦ c x r s) S) →
      ContDiffOn ℝ 3 (fun x ↦ frobeniusInner (c x) ((uR x).A - (uL x).A)) S := by
    intro c hc
    have hsum : (fun x ↦ frobeniusInner (c x) ((uR x).A - (uL x).A)) = fun x ↦
        ∑ r : Fin 3, (c x r 0 * (stateProjA r 0 (uR x) - stateProjA r 0 (uL x)) +
          c x r 1 * (stateProjA r 1 (uR x) - stateProjA r 1 (uL x)) +
          c x r 2 * (stateProjA r 2 (uR x) - stateProjA r 2 (uL x))) := by
      ext x; simp [frobeniusInner_def, Fin.sum_univ_three]; rfl
    rw [hsum]; simp_rw [Fin.sum_univ_three]
    have hrow : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦
        c x r 0 * (stateProjA r 0 (uR x) - stateProjA r 0 (uL x)) +
        c x r 1 * (stateProjA r 1 (uR x) - stateProjA r 1 (uL x)) +
        c x r 2 * (stateProjA r 2 (uR x) - stateProjA r 2 (uL x))) S := fun r ↦
      (((hc r 0).mul ((hAR r 0).sub (hAL r 0))).add
        ((hc r 1).mul ((hAR r 1).sub (hAL r 1)))).add ((hc r 2).mul ((hAR r 2).sub (hAL r 2)))
    exact ((hrow 0).add (hrow 1)).add (hrow 2)
  have hquad : ContDiffOn ℝ 3 (fun x ↦ quadJumpPoly (uL x).A (uR x).A) S := by
    have heq : (fun x ↦ quadJumpPoly (uL x).A (uR x).A) = fun x ↦
        frobeniusInner (uR x).A.cofactor ((uR x).A - (uL x).A) -
          frobeniusInner (uL x).A.cofactor ((uR x).A - (uL x).A) := by
      ext x
      have h1 := frobeniusInner_cofactor_left_sub (uL x).A (uR x).A
      have h3 := frobeniusInner_cofactor_right_sub (uL x).A (uR x).A
      linarith
    rw [heq]; exact (hfrob hcofR).sub (hfrob hcofL)
  have hcubic : ContDiffOn ℝ 3 (fun x ↦ cubicJumpPoly (uL x).A (uR x).A) S := by
    have hD_fn : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ ((uR x).A - (uL x).A) r s) S :=
      fun r s ↦ (hAR r s).sub (hAL r s)
    have hdetD : (fun x ↦ cubicJumpPoly (uL x).A (uR x).A) = fun x ↦
        ((uR x).A - (uL x).A) 0 0 * ((uR x).A - (uL x).A) 1 1 * ((uR x).A - (uL x).A) 2 2 -
        ((uR x).A - (uL x).A) 0 0 * ((uR x).A - (uL x).A) 1 2 * ((uR x).A - (uL x).A) 2 1 -
        ((uR x).A - (uL x).A) 0 1 * ((uR x).A - (uL x).A) 1 0 * ((uR x).A - (uL x).A) 2 2 +
        ((uR x).A - (uL x).A) 0 1 * ((uR x).A - (uL x).A) 1 2 * ((uR x).A - (uL x).A) 2 0 +
        ((uR x).A - (uL x).A) 0 2 * ((uR x).A - (uL x).A) 1 0 * ((uR x).A - (uL x).A) 2 1 -
        ((uR x).A - (uL x).A) 0 2 * ((uR x).A - (uL x).A) 1 1 * ((uR x).A - (uL x).A) 2 0 := by
      ext x; exact Matrix.det_fin_three _
    rw [hdetD]
    exact (((((((hD_fn 0 0).mul (hD_fn 1 1)).mul (hD_fn 2 2)).sub
      (((hD_fn 0 0).mul (hD_fn 1 2)).mul (hD_fn 2 1))).sub
      (((hD_fn 0 1).mul (hD_fn 1 0)).mul (hD_fn 2 2))).add
      (((hD_fn 0 1).mul (hD_fn 1 2)).mul (hD_fn 2 0))).add
      (((hD_fn 0 2).mul (hD_fn 1 0)).mul (hD_fn 2 1))).sub
      (((hD_fn 0 2).mul (hD_fn 1 1)).mul (hD_fn 2 0))
  have hresL : ContDiffOn ℝ 3 (fun x ↦ projResidualL ρ₀ (uL x) (uR x) n) S := by
    have heq : (fun x ↦ projResidualL ρ₀ (uL x) (uR x) n) = fun x ↦
        (1 / 4 : ℝ) * ((uR x).A.det - (uL x).A.det) * jumpNormalVel ρ₀ (uL x) (uR x) n +
          (1 / 4 : ℝ) * avgNormalVel ρ₀ (uL x) (uR x) n *
            (quadJumpPoly (uL x).A (uR x).A - cubicJumpPoly (uL x).A (uR x).A) := by
      ext x; exact projResidualL_eq ρ₀ (uL x) (uR x) n
    rw [heq]
    exact ((contDiffOn_const.mul (hdetR_fn.sub hdetL_fn)).mul hjump_vn).add
      ((contDiffOn_const.mul havg_vn).mul (hquad.sub hcubic))
  exact hbaseA.add (hresL.mul (contDiffOn_pair_cofactorProjector huL hdetL i j))

private theorem contDiffOn_pair_projLFDistortionMinus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (lf : ℝ) {uL uR : E → ReducedGPRState}
    (huL : ContDiffOn ℝ 3 uL S) (huR : ContDiffOn ℝ 3 uR S)
    (hdetL : ∀ x ∈ S, (uL x).A.det ≠ 0) (i j : Fin 3) :
    ContDiffOn ℝ 3 (fun x ↦ projLFDistortionMinus lf (uL x) (uR x) i j) S := by
  have hcofL : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ (uL x).A.cofactor r s) S :=
    fun r s ↦ (contDiff_stateCofactor r s).of_le le_top |>.comp_contDiffOn huL
  have hAL : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjA r s (uL x)) S :=
    fun r s ↦ (stateProjA r s).contDiff.of_le le_top |>.comp_contDiffOn huL
  have hAR : ∀ r s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjA r s (uR x)) S :=
    fun r s ↦ (stateProjA r s).contDiff.of_le le_top |>.comp_contDiffOn huR
  have hdetL_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn huL
  have hdetR_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn huR
  have hgammaL : ContDiffOn ℝ 3 (fun x ↦ lfProjGammaL (uL x).A (uR x).A) S := by
    have hsum : (fun x ↦ frobeniusInner (uL x).A.cofactor ((uR x).A - (uL x).A)) = fun x ↦
        ∑ r : Fin 3, ((uL x).A.cofactor r 0 * (stateProjA r 0 (uR x) - stateProjA r 0 (uL x)) +
          (uL x).A.cofactor r 1 * (stateProjA r 1 (uR x) - stateProjA r 1 (uL x)) +
          (uL x).A.cofactor r 2 * (stateProjA r 2 (uR x) - stateProjA r 2 (uL x))) := by
      ext x; simp [frobeniusInner_def, Fin.sum_univ_three]; rfl
    have hrow : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦
        (uL x).A.cofactor r 0 * (stateProjA r 0 (uR x) - stateProjA r 0 (uL x)) +
        (uL x).A.cofactor r 1 * (stateProjA r 1 (uR x) - stateProjA r 1 (uL x)) +
        (uL x).A.cofactor r 2 * (stateProjA r 2 (uR x) - stateProjA r 2 (uL x))) S := fun r ↦
      (((hcofL r 0).mul ((hAR r 0).sub (hAL r 0))).add
        ((hcofL r 1).mul ((hAR r 1).sub (hAL r 1)))).add ((hcofL r 2).mul ((hAR r 2).sub (hAL r 2)))
    have hfrob : ContDiffOn ℝ 3
        (fun x ↦ frobeniusInner (uL x).A.cofactor ((uR x).A - (uL x).A)) S := by
      rw [hsum]; simp_rw [Fin.sum_univ_three]; exact ((hrow 0).add (hrow 1)).add (hrow 2)
    have heq : (fun x ↦ lfProjGammaL (uL x).A (uR x).A) = fun x ↦
        ((uR x).A.det - (uL x).A.det) -
          frobeniusInner (uL x).A.cofactor ((uR x).A - (uL x).A) := by
      ext x; exact lfProjGammaL_eq (uL x).A (uR x).A
    rw [heq]; exact (hdetR_fn.sub hdetL_fn).sub hfrob
  exact contDiffOn_const.mul (((hAR i j).sub (hAL i j)).add
    (hgammaL.mul (contDiffOn_pair_cofactorProjector huL hdetL i j)))

private theorem contDiffOn_pair_baselineFluctJMinus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0)
    {uL uR : E → ReducedGPRState} (huL : ContDiffOn ℝ 3 uL S) (huR : ContDiffOn ℝ 3 uR S)
    (hdetL : ∀ x ∈ S, (uL x).A.det ≠ 0) (hdetR : ∀ x ∈ S, (uR x).A.det ≠ 0)
    (n : Fin 3 → ℝ) (r : Fin 3) :
    ContDiffOn ℝ 3 (fun x ↦ baselineFluctJMinus (stiffenedGasGPRClosure P)
      (uL x) (uR x) n r) S := by
  have hvL := contDiffOn_pair_recoveredVelocity hρ₀ huL hdetL
  have hvR := contDiffOn_pair_recoveredVelocity hρ₀ huR hdetR
  have hJL : ∀ s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjJ s (uL x)) S :=
    fun s ↦ (stateProjJ s).contDiff.of_le le_top |>.comp_contDiffOn huL
  have hJR : ∀ s : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjJ s (uR x)) S :=
    fun s ↦ (stateProjJ s).contDiff.of_le le_top |>.comp_contDiffOn huR
  have hTL := contDiffOn_pair_stiffenedTemperature P hρ₀ huL hdetL
  have hTR := contDiffOn_pair_stiffenedTemperature P hρ₀ huR hdetR
  have havg_vn : ContDiffOn ℝ 3 (fun x ↦ avgNormalVel P.ρ₀ (uL x) (uR x) n) S :=
    contDiffOn_const.mul ((contDiffOn_pair_normalVel hρ₀ huL hdetL n).add
      (contDiffOn_pair_normalVel hρ₀ huR hdetR n))
  have hdot : ContDiffOn ℝ 3 (fun x ↦
      (uL x).J ⬝ᵥ (recoveredVelocity P.ρ₀ (uR x) - recoveredVelocity P.ρ₀ (uL x))) S := by
    have heq : (fun x ↦
        (uL x).J ⬝ᵥ (recoveredVelocity P.ρ₀ (uR x) - recoveredVelocity P.ρ₀ (uL x))) = fun x ↦
        stateProjJ 0 (uL x) * (recoveredVelocity P.ρ₀ (uR x) 0 - recoveredVelocity P.ρ₀ (uL x) 0) +
        stateProjJ 1 (uL x) * (recoveredVelocity P.ρ₀ (uR x) 1 - recoveredVelocity P.ρ₀ (uL x) 1) +
        stateProjJ 2 (uL x) * (recoveredVelocity P.ρ₀ (uR x) 2 -
          recoveredVelocity P.ρ₀ (uL x) 2) := by
      ext x; simp [dotProduct, Fin.sum_univ_three]; rfl
    rw [heq]
    exact (((hJL 0).mul ((hvR 0).sub (hvL 0))).add ((hJL 1).mul ((hvR 1).sub (hvL 1)))).add
      ((hJL 2).mul ((hvR 2).sub (hvL 2)))
  exact ((contDiffOn_const.mul havg_vn).mul ((hJR r).sub (hJL r))).add
    ((contDiffOn_const.mul (hdot.add (hTR.sub hTL))).mul contDiffOn_const)

private theorem contDiffOn_pair_gcVolumePairMinus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0)
    {uL uR : E → ReducedGPRState} (huL : ContDiffOn ℝ 3 uL S) (huR : ContDiffOn ℝ 3 uR S)
    (hdetL : ∀ x ∈ S, (uL x).A.det ≠ 0) (hdetR : ∀ x ∈ S, (uR x).A.det ≠ 0)
    (n : Fin 3 → ℝ) :
    ContDiffOn ℝ 3 (fun x ↦ gcVolumePairMinus (stiffenedGasGPRClosure P) (uL x) (uR x) n) S := by
  let C := stiffenedGasGPRClosure P
  have hfL := contDiffOn_pair_physFluxY P hρ₀ huL hdetL n
  have hfR := contDiffOn_pair_physFluxY P hρ₀ huR hdetR n
  have hY : ContDiffOn ℝ 3 (fun x ↦ centralYFlux C (uL x) (uR x) n - C.physFluxY (uL x) n) S :=
    ((hfL.add hfR).const_smul (1 / 2 : ℝ)).sub hfL
  exact contDiffOn_state_of_Y hY
    (fun i j ↦ contDiffOn_pair_gcFluctAMinus hρ₀ huL huR hdetL hdetR n i j)
    (fun r ↦ contDiffOn_pair_baselineFluctJMinus P hρ₀ huL huR hdetL hdetR n r)

private theorem contDiffOn_pair_gcfvFluctMinus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0) (lf : ℝ)
    {uL uR : E → ReducedGPRState} (huL : ContDiffOn ℝ 3 uL S) (huR : ContDiffOn ℝ 3 uR S)
    (hdetL : ∀ x ∈ S, (uL x).A.det ≠ 0) (hdetR : ∀ x ∈ S, (uR x).A.det ≠ 0)
    (n : Fin 3 → ℝ) :
    ContDiffOn ℝ 3
      (fun x ↦ gcfvFluctMinus (stiffenedGasGPRClosure P) lf (uL x) (uR x) n) S := by
  let C := stiffenedGasGPRClosure P
  have hfL := contDiffOn_pair_physFluxY P hρ₀ huL hdetL n
  have hfR := contDiffOn_pair_physFluxY P hρ₀ huR hdetR n
  have hYL : ContDiffOn ℝ 3 (fun x ↦ stateProjY (uL x)) S :=
    stateProjY.contDiff.of_le le_top |>.comp_contDiffOn huL
  have hYR : ContDiffOn ℝ 3 (fun x ↦ stateProjY (uR x)) S :=
    stateProjY.contDiff.of_le le_top |>.comp_contDiffOn huR
  have hY : ContDiffOn ℝ 3 (fun x ↦ (centralYFlux C (uL x) (uR x) n - C.physFluxY (uL x) n) +
      (-lf) • ((uR x).Y - (uL x).Y)) S :=
    (((hfL.add hfR).const_smul (1 / 2 : ℝ)).sub hfL).add ((hYR.sub hYL).const_smul (-lf))
  have hA : ∀ i j : Fin 3, ContDiffOn ℝ 3 (fun x ↦
      gcFluctAMinus P.ρ₀ (uL x) (uR x) n i j + projLFDistortionMinus lf (uL x) (uR x) i j) S :=
    fun i j ↦ (contDiffOn_pair_gcFluctAMinus hρ₀ huL huR hdetL hdetR n i j).add
      (contDiffOn_pair_projLFDistortionMinus lf huL huR hdetL i j)
  have hJ : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦
      baselineFluctJMinus C (uL x) (uR x) n r + (-lf) * ((uR x).J r - (uL x).J r)) S :=
    fun r ↦ (contDiffOn_pair_baselineFluctJMinus P hρ₀ huL huR hdetL hdetR n r).add
      (contDiffOn_const.mul (((stateProjJ r).contDiff.of_le le_top |>.comp_contDiffOn huR).sub
        ((stateProjJ r).contDiff.of_le le_top |>.comp_contDiffOn huL)))
  exact contDiffOn_state_of_Y hY hA hJ

private theorem contDiffOn_pair_gcfvDensityFlux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (ρ₀ lf : ℝ) {uL uR : E → ReducedGPRState}
    (huL : ContDiffOn ℝ 3 uL S) (huR : ContDiffOn ℝ 3 uR S)
    (hdetL : ∀ x ∈ S, (uL x).A.det ≠ 0) (hdetR : ∀ x ∈ S, (uR x).A.det ≠ 0)
    (n : Fin 3 → ℝ) :
    ContDiffOn ℝ 3 (fun x ↦ gcfvDensityFlux ρ₀ lf (uL x) (uR x) n) S := by
  have hmL : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjM r (uL x)) S :=
    fun r ↦ (stateProjM r).contDiff.of_le le_top |>.comp_contDiffOn huL
  have hmR : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjM r (uR x)) S :=
    fun r ↦ (stateProjM r).contDiff.of_le le_top |>.comp_contDiffOn huR
  have hdetL_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn huL
  have hdetR_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn huR
  rcases eq_or_ne ρ₀ 0 with rfl | hρ₀
  · have heq : (fun x ↦ gcfvDensityFlux 0 lf (uL x) (uR x) n) = fun _ ↦ 0 := by
      ext x; simp [gcfvDensityFlux_def, centralMassFlux_def, arithAvg_def, physMassFlux_def,
        recoveredDensity_def]
    rw [heq]; exact contDiffOn_const
  · have hmL_dot : ContDiffOn ℝ 3 (fun x ↦ (uL x).Y.m ⬝ᵥ n) S := by
      have heq : (fun x ↦ (uL x).Y.m ⬝ᵥ n) =
          fun x ↦ stateProjM 0 (uL x) * n 0 + stateProjM 1 (uL x) * n 1 +
            stateProjM 2 (uL x) * n 2 := by
        ext x; simp [dotProduct, Fin.sum_univ_three]; rfl
      rw [heq]
      exact (((hmL 0).mul contDiffOn_const).add ((hmL 1).mul contDiffOn_const)).add
        ((hmL 2).mul contDiffOn_const)
    have hmR_dot : ContDiffOn ℝ 3 (fun x ↦ (uR x).Y.m ⬝ᵥ n) S := by
      have heq : (fun x ↦ (uR x).Y.m ⬝ᵥ n) =
          fun x ↦ stateProjM 0 (uR x) * n 0 + stateProjM 1 (uR x) * n 1 +
            stateProjM 2 (uR x) * n 2 := by
        ext x; simp [dotProduct, Fin.sum_univ_three]; rfl
      rw [heq]
      exact (((hmR 0).mul contDiffOn_const).add ((hmR 1).mul contDiffOn_const)).add
        ((hmR 2).mul contDiffOn_const)
    have hcongr : EqOn (fun x ↦ gcfvDensityFlux ρ₀ lf (uL x) (uR x) n)
        (fun x ↦ (1 / 2 : ℝ) * ((uL x).Y.m ⬝ᵥ n + (uR x).Y.m ⬝ᵥ n) -
          lf * (ρ₀ * (uR x).A.det - ρ₀ * (uL x).A.det)) S := fun x hx ↦ by
      dsimp only
      rw [gcfvDensityFlux_def, centralMassFlux_def, arithAvg_def,
        physMassFlux_eq_mul_det_pos hρ₀ (hdetL x hx),
        physMassFlux_eq_mul_det_pos hρ₀ (hdetR x hx), recoveredDensity_def, recoveredDensity_def]
    exact ((contDiffOn_const.mul (hmL_dot.add hmR_dot)).sub
      (contDiffOn_const.mul ((contDiffOn_const.mul hdetR_fn).sub
        (contDiffOn_const.mul hdetL_fn)))).congr hcongr

private theorem contDiffOn_pair_stiffenedSourceU {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (P : StiffenedGasEOS) (hρ₀ : P.ρ₀ ≠ 0)
    (hT₀ : P.T₀ ≠ 0) (hτ₂ : P.τ₂ ≠ 0) (hc_h : P.c_h ≠ 0)
    {u : E → ReducedGPRState} (hu : ContDiffOn ℝ 3 u S)
    (hdet_pos : ∀ x ∈ S, 0 < (u x).A.det)
    (hT_ne : ∀ x ∈ S, (stiffenedGasGPRClosure P).temperature (u x) ≠ 0) :
    ContDiffOn ℝ 3 (fun x ↦ (stiffenedGasGPRClosure P).sourceU (u x)) S := by
  let C := stiffenedGasGPRClosure P
  have hdet_ne : ∀ x ∈ S, (u x).A.det ≠ 0 := fun x hx ↦ (hdet_pos x hx).ne'
  have hA : ∀ i j : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjA i j (u x)) S :=
    fun i j ↦ (stateProjA i j).contDiff.of_le le_top |>.comp_contDiffOn hu
  have hJ : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦ stateProjJ r (u x)) S :=
    fun r ↦ (stateProjJ r).contDiff.of_le le_top |>.comp_contDiffOn hu
  have hD : ∀ j k : Fin 3, ContDiffOn ℝ 3 (fun x ↦ distortionDev (u x).A j k) S :=
    fun j k ↦ (contDiff_stateDistortionDev j k).of_le le_top |>.comp_contDiffOn hu
  have hdet_fn := contDiff_stateDet.of_le le_top |>.comp_contDiffOn hu
  have hrpow : ContDiffOn ℝ 3 (fun x ↦ (u x).A.det ^ (5 / 3 : ℝ)) S :=
    hdet_fn.rpow_const_of_ne hdet_ne
  have hSA : ∀ i j : Fin 3, ContDiffOn ℝ 3 (fun x ↦ C.sourceA (u x) i j) S := by
    intro i j
    have heq : (fun x ↦ C.sourceA (u x) i j) = fun x ↦
        -(3 / P.τ₁ * (u x).A.det ^ (5 / 3 : ℝ)) *
          (stateProjA i 0 (u x) * distortionDev (u x).A 0 j +
            stateProjA i 1 (u x) * distortionDev (u x).A 1 j +
            stateProjA i 2 (u x) * distortionDev (u x).A 2 j) := by
      ext x
      have hpa : ∀ r s : Fin 3, stateProjA r s (u x) = (u x).A r s := fun _ _ ↦ rfl
      simp only [C, stiffenedGasGPRClosure_sourceA, standardDistortionSource_def,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three, hpa]
    rw [heq]
    exact (contDiffOn_const.mul hrpow).neg.mul
      ((((hA i 0).mul (hD 0 j)).add ((hA i 1).mul (hD 1 j))).add ((hA i 2).mul (hD 2 j)))
  have hT := contDiffOn_pair_stiffenedTemperature P hρ₀ hu hdet_ne
  have hρ : ContDiffOn ℝ 3 (fun x ↦ recoveredDensity P.ρ₀ (u x)) S :=
    contDiffOn_const.mul hdet_fn
  have hSJ : ∀ r : Fin 3, ContDiffOn ℝ 3 (fun x ↦ C.sourceJ (u x) r) S := by
    intro r
    have hcongr : EqOn (fun x ↦ C.sourceJ (u x) r) (fun x ↦
        (-(P.ρ₀ * P.T₀ * P.τ₂ * P.c_h ^ 2)⁻¹ * (C.temperature (u x) *
          recoveredDensity P.ρ₀ (u x) * P.c_h ^ 2)) * stateProjJ r (u x)) S := by
      intro x hx
      have hρ_ne : recoveredDensity P.ρ₀ (u x) ≠ 0 := mul_ne_zero hρ₀ (hdet_ne x hx)
      have hT_x : C.temperature (u x) ≠ 0 := hT_ne x hx
      change -(standardTheta2 P.ρ₀ P.T₀ (recoveredDensity P.ρ₀ (u x))
          (C.temperature (u x)) P.τ₂ P.c_h)⁻¹ *
          ((recoveredDensity P.ρ₀ (u x) * P.c_h ^ 2) * stateProjJ r (u x)) = _
      rw [standardTheta2_eq hρ_ne]; field_simp [hρ₀, hT₀, hτ₂, hc_h, hT_x]
    exact ((contDiffOn_const.mul ((hT.mul hρ).mul contDiffOn_const)).mul (hJ r)).congr hcongr
  exact contDiffOn_state_of_Y contDiffOn_const hSA hSJ

private theorem contDiffOn_pair_conformingTrace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CartesianDGMesh κ) (N : ℕ) (lfConst : ℝ)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState)
    (S : Set (κ → NodalField N)) (K : κ) (s : RectFace2D) (q : Fin (N + 1)) :
    ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      (conformingMeshTraces M N lfConst U uBdry K).extState s q) S := by
  have hfn : (fun U : κ → NodalField N ↦
      (conformingMeshTraces M N lfConst U uBdry K).extState s q) =
      if (K, s) ∈ M.intFaces then
        fun U ↦ nodalFaceTrace (U (M.flip (K, s)).1) (M.flip (K, s)).2 q
      else fun _ ↦ uBdry (K, s) q := by
    funext U; rw [conformingMeshTraces_extState]
    by_cases h : (K, s) ∈ M.intFaces <;> simp [h]
  rw [hfn]
  split_ifs
  · cases hfs : (M.flip (K, s)).2 <;> simp only [nodalFaceTrace_def]
    · exact ((nodeEvalCLM N (M.flip (K, s)).1 0 q).contDiff.of_le le_top).contDiffOn
    · exact ((nodeEvalCLM N (M.flip (K, s)).1 (Fin.last N) q).contDiff.of_le le_top).contDiffOn
    · exact ((nodeEvalCLM N (M.flip (K, s)).1 q 0).contDiff.of_le le_top).contDiffOn
    · exact ((nodeEvalCLM N (M.flip (K, s)).1 q (Fin.last N)).contDiff.of_le le_top).contDiffOn
  · exact contDiffOn_const

private theorem contDiffOn_faceSAT {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CartesianDGMesh κ) (P : StiffenedGasEOS) (N : ℕ) (lfConst : ℝ)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState)
    (hρ₀ : P.ρ₀ ≠ 0) (K : κ) (s : RectFace2D) (q : Fin (N + 1))
    {idx : Fin (N + 1)} (target : Fin (N + 1))
    (uInt : (κ → NodalField N) → ReducedGPRState)
    (huInt : ContDiffOn ℝ 3 uInt (admissibleDGFieldSet M P N))
    (hdetInt : ∀ U ∈ admissibleDGFieldSet M P N, (uInt U).A.det ≠ 0)
    (htr : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      (conformingMeshTraces M N lfConst U uBdry K).extState s q) (admissibleDGFieldSet M P N))
    (hdetTr : ∀ U ∈ admissibleDGFieldSet M P N,
      ((conformingMeshTraces M N lfConst U uBdry K).extState s q).A.det ≠ 0)
    (n : Fin 3 → ℝ) :
    ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      if idx = target then gcfvFluctMinus (stiffenedGasGPRClosure P) lfConst (uInt U)
        ((conformingMeshTraces M N lfConst U uBdry K).extState s q) n else 0)
      (admissibleDGFieldSet M P N) := by
  by_cases h : idx = target
  · simp only [h, ↓reduceIte]
    exact contDiffOn_pair_gcfvFluctMinus P hρ₀ lfConst huInt htr hdetInt hdetTr n
  · simp only [h, ↓reduceIte]; exact contDiffOn_const

/-- Smoothness (`ContDiffOn ℝ 3`) of the stiffened-gas `GC-DG` spatial + source operator `gcdgRHS`
on the open admissible nodal state domain `admissibleDGFieldSet M P N` when every index `K : κ` is
an active mesh element (`M.elems = Finset.univ`). -/
theorem contDiffOn_gcdgRHS_stiffenedGas {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CartesianDGMesh κ) (P : StiffenedGasEOS) (N : ℕ) (lfConst : ℝ)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState)
    (hρ₀ : P.ρ₀ ≠ 0) (hT₀ : P.T₀ ≠ 0) (hτ₂ : P.τ₂ ≠ 0) (hc_h : P.c_h ≠ 0)
    (helems : M.elems = Finset.univ)
    (huBdry : ∀ f ∈ M.bdryFaces, ∀ q, (uBdry f q).A.det ≠ 0) :
    ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦ fun K i j ↦
      gcdgRHS (stiffenedGasGPRClosure P) (M.elem K) N
        (conformingMeshTraces M N lfConst U uBdry K) (U K) i j)
      (admissibleDGFieldSet M P N) := by
  let S := admissibleDGFieldSet M P N
  have heval : ∀ (K : κ) (i j : Fin (N + 1)),
      ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦ U K i j) S :=
    fun K i j ↦ ((nodeEvalCLM N K i j).contDiff.of_le le_top).contDiffOn
  have hmem : ∀ K : κ, K ∈ M.elems := fun K ↦ helems ▸ Finset.mem_univ K
  have hdet_node : ∀ (K : κ) (i j : Fin (N + 1)), ∀ U ∈ S, (U K i j).A.det ≠ 0 :=
    fun K i j U hU ↦ (hU K (hmem K) i j).1.ne'
  refine contDiffOn_pi.mpr fun K ↦ contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  have htr : ∀ s q, ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      (conformingMeshTraces M N lfConst U uBdry K).extState s q) S :=
    fun s q ↦ contDiffOn_pair_conformingTrace M N lfConst uBdry S K s q
  have htr_det : ∀ s q (U : κ → NodalField N), U ∈ S →
      ((conformingMeshTraces M N lfConst U uBdry K).extState s q).A.det ≠ 0 := by
    intro s q U hU; rw [conformingMeshTraces_extState]
    split_ifs with hif
    · cases hfs : (M.flip (K, s)).2 <;> simp only [nodalFaceTrace_def] <;>
        exact (hU _ (hmem _) _ _).1.ne'
    · have hpart : (K, s) ∈ M.intFaces ∪ M.bdryFaces := by
        rw [← M.faces_partition]; exact Finset.mem_product.mpr ⟨hmem K, Finset.mem_univ s⟩
      exact huBdry (K, s) ((Finset.mem_union.mp hpart).resolve_left hif) q
  have hvolX : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      (2 * (M.elem K).lambdaX) • ∑ m : Fin (N + 1), gllDiffMatrix N i m •
        gcVolumePairMinus (stiffenedGasGPRClosure P) (U K i j) (U K m j)
          cartesianBasisVec1) S :=
    (ContDiffOn.sum fun m _ ↦ (contDiffOn_pair_gcVolumePairMinus P hρ₀ (heval K i j)
      (heval K m j) (hdet_node K i j) (hdet_node K m j) _).const_smul _).const_smul _
  have hvolY : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      (2 * (M.elem K).lambdaY) • ∑ m : Fin (N + 1), gllDiffMatrix N j m •
        gcVolumePairMinus (stiffenedGasGPRClosure P) (U K i j) (U K i m)
          cartesianBasisVec2) S :=
    (ContDiffOn.sum fun m _ ↦ (contDiffOn_pair_gcVolumePairMinus P hρ₀ (heval K i j)
      (heval K i m) (hdet_node K i j) (hdet_node K i m) _).const_smul _).const_smul _
  have hsL := contDiffOn_faceSAT M P N lfConst uBdry hρ₀ K .left j 0 _ (heval K 0 j)
    (hdet_node K 0 j) (htr .left j) (htr_det .left j) (-cartesianBasisVec1) (idx := i)
  have hsR := contDiffOn_faceSAT M P N lfConst uBdry hρ₀ K .right j (Fin.last N) _
    (heval K (Fin.last N) j) (hdet_node K (Fin.last N) j) (htr .right j) (htr_det .right j)
    cartesianBasisVec1 (idx := i)
  have hsB := contDiffOn_faceSAT M P N lfConst uBdry hρ₀ K .bottom i 0 _ (heval K i 0)
    (hdet_node K i 0) (htr .bottom i) (htr_det .bottom i) (-cartesianBasisVec2) (idx := j)
  have hsT := contDiffOn_faceSAT M P N lfConst uBdry hρ₀ K .top i (Fin.last N) _
    (heval K i (Fin.last N)) (hdet_node K i (Fin.last N)) (htr .top i) (htr_det .top i)
    cartesianBasisVec2 (idx := j)
  have hsatX := (hsL.add hsR).const_smul ((M.elem K).lambdaX / gllRefWeights N i)
  have hsatY := (hsB.add hsT).const_smul ((M.elem K).lambdaY / gllRefWeights N j)
  have hsp : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      gcdgSpatialOp (stiffenedGasGPRClosure P) (M.elem K) N
        (conformingMeshTraces M N lfConst U uBdry K) (U K) i j) S := by
    have heq : (fun U : κ → NodalField N ↦ gcdgSpatialOp (stiffenedGasGPRClosure P) (M.elem K) N
        (conformingMeshTraces M N lfConst U uBdry K) (U K) i j) = fun U ↦
        -((2 * (M.elem K).lambdaX) • ∑ m : Fin (N + 1), gllDiffMatrix N i m •
            gcVolumePairMinus (stiffenedGasGPRClosure P) (U K i j) (U K m j) cartesianBasisVec1 +
          (2 * (M.elem K).lambdaY) • ∑ m : Fin (N + 1), gllDiffMatrix N j m •
            gcVolumePairMinus (stiffenedGasGPRClosure P) (U K i j) (U K i m) cartesianBasisVec2 +
          ((M.elem K).lambdaX / gllRefWeights N i) •
            ((if i = 0 then gcfvFluctMinus (stiffenedGasGPRClosure P) lfConst (U K 0 j)
                ((conformingMeshTraces M N lfConst U uBdry K).extState .left j)
                (-cartesianBasisVec1) else 0) +
             (if i = Fin.last N then gcfvFluctMinus (stiffenedGasGPRClosure P) lfConst
                (U K (Fin.last N) j)
                ((conformingMeshTraces M N lfConst U uBdry K).extState .right j)
                cartesianBasisVec1 else 0)) +
          ((M.elem K).lambdaY / gllRefWeights N j) •
            ((if j = 0 then gcfvFluctMinus (stiffenedGasGPRClosure P) lfConst (U K i 0)
                ((conformingMeshTraces M N lfConst U uBdry K).extState .bottom i)
                (-cartesianBasisVec2) else 0) +
             (if j = Fin.last N then gcfvFluctMinus (stiffenedGasGPRClosure P) lfConst
                (U K i (Fin.last N))
                ((conformingMeshTraces M N lfConst U uBdry K).extState .top i)
                cartesianBasisVec2 else 0))) := by
      funext U
      rw [gcdgSpatialOp_def]
      have hlL : (conformingMeshTraces M N lfConst U uBdry K).lfLeft j = lfConst :=
        conformingMeshTraces_faceLF M N lfConst U uBdry K .left j
      have hlR : (conformingMeshTraces M N lfConst U uBdry K).lfRight j = lfConst :=
        conformingMeshTraces_faceLF M N lfConst U uBdry K .right j
      have hlB : (conformingMeshTraces M N lfConst U uBdry K).lfBottom i = lfConst :=
        conformingMeshTraces_faceLF M N lfConst U uBdry K .bottom i
      have hlT : (conformingMeshTraces M N lfConst U uBdry K).lfTop i = lfConst :=
        conformingMeshTraces_faceLF M N lfConst U uBdry K .top i
      rw [hlL, hlR, hlB, hlT]
      rfl
    rw [heq]; exact (((hvolX.add hvolY).add hsatX).add hsatY).neg
  have hsrc : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      (stiffenedGasGPRClosure P).sourceU (U K i j)) S :=
    contDiffOn_pair_stiffenedSourceU P hρ₀ hT₀ hτ₂ hc_h (heval K i j)
      (fun U hU ↦ (hU K (hmem K) i j).1) (fun U hU ↦ (hU K (hmem K) i j).2.ne')
  simpa only [gcdgRHS_def] using hsp.add hsrc

/-- Smoothness (`ContDiffOn ℝ 3`) of the global outward `DG` boundary mass flux
`dgBoundaryMassFlux` on `admissibleDGFieldSet M P N`. -/
theorem contDiffOn_dgBoundaryMassFlux {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CartesianDGMesh κ) (P : StiffenedGasEOS) (N : ℕ) (lfConst : ℝ)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState)
    (huBdry : ∀ f ∈ M.bdryFaces, ∀ q, (uBdry f q).A.det ≠ 0) :
    ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      dgBoundaryMassFlux P.ρ₀ M N (conformingMeshTraces M N lfConst U uBdry) U)
      (admissibleDGFieldSet M P N) := by
  let S := admissibleDGFieldSet M P N
  have heval : ∀ (K : κ) (i j : Fin (N + 1)),
      ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦ U K i j) S :=
    fun K i j ↦ ((nodeEvalCLM N K i j).contDiff.of_le le_top).contDiffOn
  have hbdry_elem : ∀ f ∈ M.bdryFaces, f.1 ∈ M.elems := fun f hf ↦ by
    have hp : f ∈ M.elems ×ˢ (Finset.univ : Finset RectFace2D) := by
      rw [M.faces_partition]; exact Finset.mem_union_right _ hf
    exact (Finset.mem_product.mp hp).1
  simp_rw [dgBoundaryMassFlux_def]
  refine ContDiffOn.sum fun f hf ↦ ContDiffOn.sum fun q _ ↦ ?_
  have htr := contDiffOn_pair_conformingTrace M N lfConst uBdry S f.1 f.2 q
  have hnodal : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦ nodalFaceTrace (U f.1) f.2 q) S := by
    cases hs : f.2 <;> simp only [nodalFaceTrace_def] <;> exact heval f.1 _ _
  have hdet_in : ∀ U ∈ S, (nodalFaceTrace (U f.1) f.2 q).A.det ≠ 0 := fun U hU ↦ by
    cases hs : f.2 <;> simp only [nodalFaceTrace_def] <;> exact (hU f.1 (hbdry_elem f hf) _ _).1.ne'
  have hdet_ex : ∀ U ∈ S,
      ((conformingMeshTraces M N lfConst U uBdry f.1).extState f.2 q).A.det ≠ 0 := by
    intro U hU; rcases f with ⟨K, s⟩; rw [conformingMeshTraces_extState]
    have hnot : (K, s) ∉ M.intFaces := Finset.disjoint_right.mp M.disjoint_int_bdry hf
    simp only [hnot, ↓reduceIte]
    exact huBdry (K, s) hf q
  have hflux : ContDiffOn ℝ 3 (fun U : κ → NodalField N ↦
      gcfvDensityFlux P.ρ₀ ((conformingMeshTraces M N lfConst U uBdry f.1).faceLF f.2 q)
        (nodalFaceTrace (U f.1) f.2 q)
        ((conformingMeshTraces M N lfConst U uBdry f.1).extState f.2 q)
        f.2.outwardNormal) S := by
    have heq : (fun U : κ → NodalField N ↦
        gcfvDensityFlux P.ρ₀ ((conformingMeshTraces M N lfConst U uBdry f.1).faceLF f.2 q)
          (nodalFaceTrace (U f.1) f.2 q)
          ((conformingMeshTraces M N lfConst U uBdry f.1).extState f.2 q)
          f.2.outwardNormal) = fun U ↦
        gcfvDensityFlux P.ρ₀ lfConst (nodalFaceTrace (U f.1) f.2 q)
          ((conformingMeshTraces M N lfConst U uBdry f.1).extState f.2 q)
          f.2.outwardNormal := by
      ext U; rw [conformingMeshTraces_faceLF]
    rw [heq]
    exact contDiffOn_pair_gcfvDensityFlux P.ρ₀ lfConst hnodal htr hdet_in hdet_ex _
  exact contDiffOn_const.mul hflux

/-- Smoothness (`ContDiff ℝ ⊤`) of the global discrete DG mass `dgGlobalMass ρ₀ M N`. -/
theorem contDiff_dgGlobalMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ₀ : ℝ) (M : CartesianDGMesh κ) (N : ℕ) :
    ContDiff ℝ ⊤ (fun U : κ → NodalField N ↦ dgGlobalMass ρ₀ M N U) := by
  have hsum : (fun U : κ → NodalField N ↦ dgGlobalMass ρ₀ M N U) = fun U ↦
      ∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j * (ρ₀ * (U K i j).A.det) := rfl
  rw [hsum]
  exact ContDiff.sum fun K _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_const.mul (contDiff_stateDet.comp (nodeEvalCLM N K i j).contDiff))

end DomainRegularity

/-! ### 2. End-to-End Multi-Element SSP–RK3 Mass-Drift Instantiations -/

section ConcreteInstantiations

/-- Exact Bernoulli thermal-impulse relaxation trajectory `j(t) = √(2 / (1 + exp(2t)))` solving
`j'(t) = -(1 - (1/2) j(t)^2) j(t)` with `j(0) = 1` and `T(t) = 1 - (1/2) j(t)^2 > 0`. -/
noncomputable def bernoulliImpulse (t : ℝ) : ℝ :=
  Real.sqrt (2 / (1 + Real.exp (2 * t)))

private theorem bernoulliImpulse_sq (t : ℝ) :
    bernoulliImpulse t ^ 2 = 2 / (1 + Real.exp (2 * t)) :=
  Real.sq_sqrt (div_nonneg (by norm_num) (by positivity))

private theorem bernoulliImpulse_pos (t : ℝ) : 0 < bernoulliImpulse t :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (by positivity))

private theorem bernoulliImpulse_hasDerivAt (t : ℝ) :
    HasDerivAt bernoulliImpulse
      (-(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t) t := by
  let g : ℝ → ℝ := fun τ ↦ 2 / (1 + Real.exp (2 * τ))
  have hg_pos : 0 < g t := div_pos (by norm_num) (by positivity)
  have hden : HasDerivAt (fun τ ↦ 1 + Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
    have h2t : HasDerivAt (fun τ ↦ 2 * τ) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h2t
    have hsum := (hasDerivAt_const t (1 : ℝ)).add hexp
    refine hsum.congr_deriv ?_
    ring
  have hg_deriv : HasDerivAt g (-(4 * Real.exp (2 * t)) / (1 + Real.exp (2 * t)) ^ 2) t := by
    refine ((hden.inv (by positivity : 1 + Real.exp (2 * t) ≠ 0)).const_mul (2 : ℝ)).congr_deriv ?_
    ring
  refine (hg_deriv.sqrt hg_pos.ne').congr_deriv ?_
  have hj_ne : bernoulliImpulse t ≠ 0 := (bernoulliImpulse_pos t).ne'
  have hj2 : bernoulliImpulse t ^ 2 = 2 / (1 + Real.exp (2 * t)) := bernoulliImpulse_sq t
  have hden_ne : (1 + Real.exp (2 * t)) ≠ 0 := by positivity
  change -(4 * Real.exp (2 * t)) / (1 + Real.exp (2 * t)) ^ 2 / (2 * bernoulliImpulse t) =
    -(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t
  calc -(4 * Real.exp (2 * t)) / (1 + Real.exp (2 * t)) ^ 2 / (2 * bernoulliImpulse t)
      = -(2 * Real.exp (2 * t)) / ((1 + Real.exp (2 * t)) ^ 2 * bernoulliImpulse t) := by
          field_simp [hj_ne, hden_ne]; ring
    _ = -((1 - (1 / 2 : ℝ) * (2 / (1 + Real.exp (2 * t)))) * (2 / (1 + Real.exp (2 * t)))) /
          bernoulliImpulse t := by field_simp [hj_ne, hden_ne]; ring
    _ = -((1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t ^ 2) /
          bernoulliImpulse t := by rw [hj2]
    _ = -(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t := by
          field_simp [hj_ne]

private theorem bernoulliImpulse_contDiff : ContDiff ℝ 4 bernoulliImpulse := by
  have hden : ContDiff ℝ 4 (fun t : ℝ ↦ 1 + Real.exp (2 * t)) :=
    contDiff_const.add (ContDiff.exp (contDiff_const.mul contDiff_id))
  exact (contDiff_const.div hden (fun t ↦ by positivity)).sqrt
    (fun t ↦ div_ne_zero (by norm_num) (by positivity))

private theorem uniform_gcdgSpatialOp_eq_zero {κ : Type*} [DecidableEq κ]
    (C : GPRClosure) (M : CartesianDGMesh κ) (N : ℕ) (lfConst : ℝ)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState)
    (U : κ → NodalField N) (u₀ : ReducedGPRState)
    (hU : ∀ K i j, U K i j = u₀)
    (hbdry : ∀ f ∈ M.bdryFaces, ∀ q, uBdry f q = u₀)
    (K : κ) (hK : K ∈ M.elems) (i j : Fin (N + 1)) :
    gcdgSpatialOp C (M.elem K) N (conformingMeshTraces M N lfConst U uBdry K) (U K) i j = 0 := by
  have htr : ∀ (s : RectFace2D) (q : Fin (N + 1)),
      (conformingMeshTraces M N lfConst U uBdry K).extState s q = u₀ := by
    intro s q; rw [conformingMeshTraces_extState]
    split_ifs with hif
    · cases hfs : (M.flip (K, s)).2 <;> simp only [nodalFaceTrace_def] <;> exact hU _ _ _
    · have hpart : (K, s) ∈ M.intFaces ∪ M.bdryFaces := by
        rw [← M.faces_partition]; exact Finset.mem_product.mpr ⟨hK, Finset.mem_univ s⟩
      exact hbdry (K, s) ((Finset.mem_union.mp hpart).resolve_left hif) q
  exact gcdgSpatialOp_const_state C (M.elem K) N _ (U K) u₀ (hU K)
    (fun q ↦ htr .left q) (fun q ↦ htr .right q) (fun p ↦ htr .bottom p)
    (fun p ↦ htr .top p) i j

/-- Concrete end-to-end periodic SSP–RK3 mass-drift instantiation on `periodicCartesianDGMesh2x2`
(`4` elements, `N = 1`, unit-parameter stiffened gas) driven by the exact time-varying Bernoulli
thermal-impulse relaxation trajectory `U(t)` satisfying `U'(t) = gcdgRHS C ... U(t)`,
`U 0 ≠ U 1`, `M (U 0) = 4 > 0`, and cubic global mass preservation (`|M(U_h^n) - M(U 0)| ≤ C Δt^3`
with guaranteed open-domain admissibility along every stage and iterate). -/
theorem periodic_bernoulli_relaxation_mass_drift :
    let P : StiffenedGasEOS := ⟨1, 1, 1, 7 / 5, 0, 1, 1, 1, 1⟩
    let C := stiffenedGasGPRClosure P
    let M := periodicCartesianDGMesh2x2
    let Ω := admissibleDGFieldSet M P 1
    let L : ((Fin 2 × Fin 2) → NodalField 1) → ((Fin 2 × Fin 2) → NodalField 1) :=
      fun U K i j ↦ gcdgRHS C (M.elem K) 1
        (conformingMeshTraces M 1 1 U (fun _ _ ↦ ⟨⟨0, 1⟩, 1, 0⟩) K) (U K) i j
    let mass := dgGlobalMass P.ρ₀ M 1
    let U : ℝ → (Fin 2 × Fin 2) → NodalField 1 :=
      fun t _ _ _ ↦ ⟨⟨0, 1⟩, 1, ![bernoulliImpulse t, 0, 0]⟩
    U 0 ≠ U 1 ∧
    mass (U 0) = 4 ∧
    (∃ h₀ > 0, ∃ C_glob ≥ 0, ∀ {Δt : ℝ} {n : ℕ}, Δt ∈ Ioc 0 h₀ → (n : ℝ) * Δt ≤ 1 →
      let U_h : ℕ → (Fin 2 × Fin 2) → NodalField 1 := fun k ↦ (ssprk3Step L Δt)^[k] (U 0)
      (∀ k ≤ n, U_h k ∈ Ω ∧
          (k < n → ssprk3Stage1 L Δt (U_h k) ∈ Ω ∧ ssprk3Stage2 L Δt (U_h k) ∈ Ω)) ∧
        |mass (U_h n) - mass (U 0)| ≤ C_glob * Δt ^ 3 ∧
        |mass (U_h n) - mass (U 0)| / mass (U 0) ≤ (C_glob / mass (U 0)) * Δt ^ 3) := by
  intro P C M Ω L mass U
  have hρ₀ : P.ρ₀ ≠ 0 := one_ne_zero
  have hT₀ : P.T₀ ≠ 0 := one_ne_zero
  have hτ₂ : P.τ₂ ≠ 0 := one_ne_zero
  have hc_h : P.c_h ≠ 0 := one_ne_zero
  have hΩ : IsOpen Ω := isOpen_admissibleDGFieldSet M P 1 hρ₀
  have hL_c3 : ContDiffOn ℝ 3 L Ω :=
    contDiffOn_gcdgRHS_stiffenedGas M P 1 1 (fun _ _ ↦ ⟨⟨0, 1⟩, 1, 0⟩) hρ₀ hT₀ hτ₂ hc_h
      rfl (fun f hf ↦ absurd (periodicCartesianDGMesh2x2_bdryFaces ▸ hf) (Finset.notMem_empty f))
  have hM_c1 : ContDiffOn ℝ 1 mass Ω :=
    (contDiff_dgGlobalMass P.ρ₀ M 1).of_le le_top |>.contDiffOn
  have hU_c4 : ContDiffOn ℝ 4 U (Icc 0 1) := by
    refine ContDiff.contDiffOn (contDiff_pi.mpr fun _ ↦ contDiff_pi.mpr fun _ ↦
      contDiff_pi.mpr fun _ ↦ ?_)
    have hJ : ContDiff ℝ 4 (fun t : ℝ ↦ (![bernoulliImpulse t, 0, 0] : Fin 3 → ℝ)) := by
      refine contDiff_pi.mpr fun r ↦ ?_
      fin_cases r
      · simpa using bernoulliImpulse_contDiff
      · exact contDiff_const
      · exact contDiff_const
    have hbase : ContDiff ℝ 4 (fun t : ℝ ↦ stateFromCoords (((0, 1),
        (fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j), ![bernoulliImpulse t, 0, 0]))) :=
      stateFromCoords.contDiff.of_le le_top |>.comp
        (contDiff_const.prodMk (contDiff_const.prodMk hJ))
    exact hbase
  have hdev1 : distortionDev (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    change Elasticity.deviatoric ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) = 0
    rw [Matrix.transpose_one, Matrix.mul_one, Elasticity.deviatoric_one]
  have hpsi1 : shearInvariant (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [shearInvariant_def, hdev1, frobeniusNormSq_zero]
  have hT_node : ∀ t (K : Fin 2 × Fin 2) (i j : Fin 2),
      C.temperature (U t K i j) = 1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2 := fun t K i j ↦ by
    have hv : recoveredVelocity P.ρ₀ (U t K i j) = 0 := by simp [recoveredVelocity_def, U]
    have hJdot : (U t K i j).J ⬝ᵥ (U t K i j).J = bernoulliImpulse t ^ 2 := by
      simp [U, dotProduct, Fin.sum_univ_three, sq]
    simp [C, stiffenedGasGPRClosure_temperature, recoveredDensity_def, hv,
      nonHydroSpecificEnergy_def, hpsi1, hJdot, P, U]
  have hU_mem : ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ Ω := fun t ht K _ i j ↦ by
    have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith [ht.1])
    have hj2_lt : bernoulliImpulse t ^ 2 ≤ 1 := by
      rw [bernoulliImpulse_sq, div_le_one (by positivity)]; linarith
    refine ⟨by change (1 : Matrix (Fin 3) (Fin 3) ℝ).det > 0; simp, ?_⟩
    rw [hT_node t K i j]; linarith
  have hU_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (L (U t)) (Icc 0 1) t := by
    intro t ht
    let dU : ReducedGPRState :=
      ⟨0, 0, ![-(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t, 0, 0]⟩
    have hL_eq : L (U t) = fun _ _ _ ↦ dU := by
      funext K i j
      have hsp := uniform_gcdgSpatialOp_eq_zero C M 1 1 (fun _ _ ↦ ⟨⟨0, 1⟩, 1, 0⟩) (U t)
        ⟨⟨0, 1⟩, 1, ![bernoulliImpulse t, 0, 0]⟩ (fun _ _ _ ↦ rfl)
        (fun f hf ↦ absurd (periodicCartesianDGMesh2x2_bdryFaces ▸ hf) (Finset.notMem_empty f))
        K (Finset.mem_univ K) i j
      have hrhs : L (U t) K i j = C.sourceU (U t K i j) := by
        change gcdgRHS C (M.elem K) 1 _ (U t K) i j = _
        rw [gcdgRHS_def, hsp, zero_add]
      rw [hrhs]
      have hSA : C.sourceA (U t K i j) = 0 := by
        simp [C, stiffenedGasGPRClosure_sourceA, standardDistortionSource_def,
          show (U t K i j).A = 1 from rfl, hdev1]
      have hT_pos : 0 < C.temperature (U t K i j) := (hU_mem t ht K (Finset.mem_univ K) i j).2
      have hSJ : C.sourceJ (U t K i j) =
          ![-(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t, 0, 0] := by
        change -(standardTheta2 P.ρ₀ P.T₀ (recoveredDensity P.ρ₀ (U t K i j))
            (C.temperature (U t K i j)) P.τ₂ P.c_h)⁻¹ •
            ((recoveredDensity P.ρ₀ (U t K i j) * P.c_h ^ 2) • (U t K i j).J) = _
        have hρ_eq : recoveredDensity P.ρ₀ (U t K i j) = 1 := by
          simp [recoveredDensity_def, show (U t K i j).A = 1 from rfl, P]
        rw [standardTheta2_eq (by rw [hρ_eq]; exact one_ne_zero), hρ_eq, hT_node t K i j]
        ext r
        fin_cases r
        · dsimp [P, U, Matrix.cons_val_zero]
          simp only [one_mul, one_pow, mul_one]
          field_simp [(by rw [← hT_node t K i j]; exact hT_pos.ne' :
            (1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) ≠ 0)]
        · simp [P, U]
        · simp [P, U]
      apply ReducedGPRState.ext
      · rfl
      · exact hSA
      · exact hSJ
    rw [hL_eq]
    have hd_pi : ∀ r : Fin 3, HasDerivAt
        (fun τ : ℝ ↦ (![bernoulliImpulse τ, 0, 0] : Fin 3 → ℝ) r)
        (![-(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t, 0, 0] r) t := by
      intro r; fin_cases r
      · simpa using bernoulliImpulse_hasDerivAt t
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_const t (0 : ℝ)
    have hdJ_f := hasFDerivAt_pi.mpr fun r ↦ (hd_pi r).hasFDerivAt
    have hdJ : HasDerivAt (fun τ : ℝ ↦ (![bernoulliImpulse τ, 0, 0] : Fin 3 → ℝ))
        ![-(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t, 0, 0] t := by
      exact (hasFDerivAt_iff_hasDerivAt.mp hdJ_f).congr_deriv (by
        ext r; simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.toSpanSingleton_apply])
    have hst : HasDerivWithinAt (fun τ : ℝ ↦ U τ (0, 0) 0 0) dU (Icc 0 1) t := by
      have heq1 : (fun τ : ℝ ↦ U τ (0, 0) 0 0) = fun τ ↦ stateFromCoords (((0 : Fin 3 → ℝ), 1),
          (fun r s ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) r s), ![bernoulliImpulse τ, 0, 0]) := rfl
      have heq2 : stateFromCoords (((0 : Fin 3 → ℝ), 0), (fun _ _ ↦ 0),
          ![-(1 - (1 / 2 : ℝ) * bernoulliImpulse t ^ 2) * bernoulliImpulse t, 0, 0]) = dU := by
        ext <;> simp [dU, stateFromCoords_apply]
      have hd_pair := (hasDerivAt_const t ((0 : Fin 3 → ℝ), (1 : ℝ))).hasFDerivAt.prodMk
        ((hasDerivAt_const t (fun r s ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) r s)).hasFDerivAt.prodMk
          hdJ.hasFDerivAt)
      have hfd_comp := stateFromCoords.hasFDerivAt.comp t hd_pair
      have hd_st := (hasFDerivAt_iff_hasDerivAt.mp hfd_comp).congr_deriv (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        exact heq2)
      rw [heq1]; exact hd_st.hasDerivWithinAt
    have hfd_node : ∀ (K : Fin 2 × Fin 2) (i j : Fin 2),
        HasFDerivWithinAt (fun τ ↦ U τ K i j) (ContinuousLinearMap.toSpanSingleton ℝ dU)
          (Icc 0 1) t := fun _ _ _ ↦ hst.hasFDerivWithinAt
    have hfd := hasFDerivWithinAt_pi.mpr fun K ↦ hasFDerivWithinAt_pi.mpr fun i ↦
      hasFDerivWithinAt_pi.mpr fun j ↦ hfd_node K i j
    exact (hasFDerivWithinAt_iff_hasDerivWithinAt.mp hfd).congr_deriv (by
      funext K i j
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul])
  have hmass_const : ∀ t : ℝ, mass (U t) = 4 := fun t ↦ by
    have hdet : ∀ K i j, recoveredDensity P.ρ₀ (U t K i j) = 1 := fun K i j ↦ by
      simp [recoveredDensity_def, U, P]
    rw [show mass (U t) = dgGlobalMass P.ρ₀ M 1 (U t) from rfl, dgGlobalMass_def]
    calc ∑ K ∈ M.elems, ∑ i : Fin 2, ∑ j : Fin 2,
          (M.elem K).subcellMass 1 i j * recoveredDensity P.ρ₀ (U t K i j)
        = ∑ K ∈ M.elems, ∑ i : Fin 2, ∑ j : Fin 2, (M.elem K).subcellMass 1 i j := by
          simp_rw [hdet, mul_one]
      _ = ∑ K ∈ M.elems, (M.elem K).hx * (M.elem K).hy := by
          refine Finset.sum_congr rfl fun K _ ↦ (M.elem K).sum_subcellMass le_rfl
      _ = 4 := by simp [M, periodicCartesianDGMesh2x2_elems, unitSquareElem2x2_def]
  have hM_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (mass ∘ U) 0 (Icc 0 1) t := fun t _ ↦ by
    have hfn : mass ∘ U = fun _ ↦ (4 : ℝ) := funext hmass_const
    rw [hfn]; exact hasDerivWithinAt_const t (Icc 0 1) 4
  have hneq : U 0 ≠ U 1 := by
    intro heq
    have h01 := congrArg (fun V : (Fin 2 × Fin 2) → NodalField 1 ↦ (V (0, 0) 0 0).J 0) heq
    dsimp [U] at h01
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h01
    rw [bernoulliImpulse_sq, bernoulliImpulse_sq] at hsq
    norm_num at hsq
    have hdiv : (1 : ℝ) + Real.exp 2 = 2 := by
      have hpos : (0 : ℝ) < 1 + Real.exp 2 := by positivity
      have := (div_eq_iff hpos.ne').mp hsq.symm
      linarith
    have h2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  obtain ⟨h₀, hh₀, C_glob, hC_nn, hbound⟩ := rem_ssprk3_periodic_global_mass_drift
    one_pos hΩ hL_c3 hM_c1 hU_c4 hU_mem hU_ode hM_deriv
  have hm0 : mass (U 0) = 4 := hmass_const 0
  refine ⟨hneq, hm0, h₀, hh₀, C_glob, hC_nn, fun {Δt n} hΔt hnT ↦ ?_⟩
  have hb := hbound hΔt hnT
  exact ⟨hb.1, hb.2.1, hb.2.2 (by rw [hm0]; norm_num)⟩

/-- Concrete end-to-end open-boundary SSP–RK3 mass-drift instantiation on `openCartesianDGMesh2x2`
(`4` elements, `N = 1`, `8` interior and `8` physical-boundary faces, unit-parameter stiffened gas)
combining `thm_global_semidiscrete_mass`, `ContDiffOn` of `(gcdgRHS, dgBoundaryMassFlux,
dgGlobalMass)` on `admissibleDGFieldSet`, and `rem_ssprk3_local_and_global_mass_drift`. -/
theorem open_equilibrium_mass_drift :
    let P : StiffenedGasEOS := ⟨1, 1, 1, 7 / 5, 0, 1, 1, 1, 1⟩
    let C := stiffenedGasGPRClosure P
    let M := openCartesianDGMesh2x2
    let u₀ : ReducedGPRState := ⟨⟨![1, 0, 0], 3 / 2⟩, 1, 0⟩
    let uBdry : (Fin 2 × Fin 2) × RectFace2D → Fin 2 → ReducedGPRState := fun _ _ ↦ u₀
    let Ω := admissibleDGFieldSet M P 1
    let L : ((Fin 2 × Fin 2) → NodalField 1) → ((Fin 2 × Fin 2) → NodalField 1) :=
      fun U K i j ↦ gcdgRHS C (M.elem K) 1 (conformingMeshTraces M 1 1 U uBdry K) (U K) i j
    let F : ((Fin 2 × Fin 2) → NodalField 1) → ℝ :=
      fun U ↦ dgBoundaryMassFlux P.ρ₀ M 1 (conformingMeshTraces M 1 1 U uBdry) U
    let mass := dgGlobalMass P.ρ₀ M 1
    let U : ℝ → (Fin 2 × Fin 2) → NodalField 1 := fun _ _ _ _ ↦ u₀
    mass (U 0) = 4 ∧
    (∃ h₁ > 0, ∃ C_step ≥ 0, ∀ {t Δt : ℝ}, 0 ≤ t → 0 < Δt → Δt ≤ h₁ → t + Δt ≤ 1 →
      U t ∈ Ω ∧ ssprk3Stage1 L Δt (U t) ∈ Ω ∧ ssprk3Stage2 L Δt (U t) ∈ Ω ∧
        ssprk3Step L Δt (U t) ∈ Ω ∧
        |(mass (ssprk3Step L Δt (U t)) - mass (U t)) + ssprk3BoundaryFluxIncrement L F Δt (U t)| ≤
          C_step * Δt ^ 4) ∧
    (∃ h₂ > 0, ∃ C_traj ≥ 0, ∃ C_glob ≥ 0, ∀ {Δt : ℝ} {n : ℕ}, Δt ∈ Ioc 0 h₂ → (n : ℝ) * Δt ≤ 1 →
      let U_h : ℕ → (Fin 2 × Fin 2) → NodalField 1 := fun k ↦ (ssprk3Step L Δt)^[k] (U 0)
      let B_h : ℝ := ssprk3AccumBoundaryFlux L F (fun _ ↦ Δt) U_h n
      (∀ k ≤ n, U_h k ∈ Ω ∧
          (k < n → ssprk3Stage1 L Δt (U_h k) ∈ Ω ∧ ssprk3Stage2 L Δt (U_h k) ∈ Ω)) ∧
        ‖U_h n - U (n * Δt)‖ ≤ C_traj * Δt ^ 3 ∧
        |B_h - ∫ t in (0 : ℝ)..(n * Δt), F (U t)| ≤ C_traj * Δt ^ 3 ∧
        |mass (U_h n) - mass (U 0) + B_h| ≤ C_glob * Δt ^ 3 ∧
        normalizedMassDrift (mass (U 0)) (mass (U_h n)) B_h ≤
          (C_glob / mass (U 0)) * Δt ^ 3) := by
  intro P C M u₀ uBdry Ω L F mass U
  have hρ₀ : P.ρ₀ ≠ 0 := one_ne_zero
  have hT₀ : P.T₀ ≠ 0 := one_ne_zero
  have hτ₂ : P.τ₂ ≠ 0 := one_ne_zero
  have hc_h : P.c_h ≠ 0 := one_ne_zero
  have hΩ : IsOpen Ω := isOpen_admissibleDGFieldSet M P 1 hρ₀
  have huBdry_det : ∀ f ∈ M.bdryFaces, ∀ q, (uBdry f q).A.det ≠ 0 := fun _ _ _ ↦ by simp [uBdry, u₀]
  have hL_c3 : ContDiffOn ℝ 3 L Ω :=
    contDiffOn_gcdgRHS_stiffenedGas M P 1 1 uBdry hρ₀ hT₀ hτ₂ hc_h rfl huBdry_det
  have hF_c3 : ContDiffOn ℝ 3 F Ω := contDiffOn_dgBoundaryMassFlux M P 1 1 uBdry huBdry_det
  have hM_c1 : ContDiffOn ℝ 1 mass Ω :=
    (contDiff_dgGlobalMass P.ρ₀ M 1).of_le le_top |>.contDiffOn
  have hU_c4 : ContDiffOn ℝ 4 U (Icc 0 1) := contDiffOn_const
  have hdet0 : u₀.A.det = 1 := Matrix.det_one
  have hdev0 : distortionDev u₀.A = 0 := by
    change Elasticity.deviatoric ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) = 0
    rw [Matrix.transpose_one, Matrix.mul_one, Elasticity.deviatoric_one]
  have hT0 : C.temperature u₀ = 1 := by
    have hpsi : shearInvariant u₀.A = 0 := by rw [shearInvariant_def, hdev0, frobeniusNormSq_zero]
    have hv : recoveredVelocity P.ρ₀ u₀ = ![1, 0, 0] := by
      ext r; simp [recoveredVelocity_def, recoveredDensity_def, hdet0, u₀, P]
    have hvdot : recoveredVelocity P.ρ₀ u₀ ⬝ᵥ recoveredVelocity P.ρ₀ u₀ = 1 := by
      rw [hv]; simp [dotProduct, Fin.sum_univ_three]
    simp [C, stiffenedGasGPRClosure_temperature, recoveredDensity_def, hdet0,
      nonHydroSpecificEnergy_def, hvdot, hpsi, u₀, P]; norm_num
  have hU_mem : ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ Ω := fun t _ K _ i j ↦
    ⟨by rw [show (U t K i j).A.det = 1 from hdet0]; exact one_pos,
     by rw [show C.temperature (U t K i j) = 1 from hT0]; exact one_pos⟩
  have hL_zero : ∀ t : ℝ, L (U t) = 0 := fun t ↦ by
    funext K i j
    have hsp := uniform_gcdgSpatialOp_eq_zero C M 1 1 uBdry (U t) u₀ (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) K (Finset.mem_univ K) i j
    have hsrc0 : C.sourceU u₀ = 0 := by
      have hSJ0 : C.sourceJ u₀ = 0 := by
        change (-_) • ((_ * _) • u₀.J) = 0
        rw [show u₀.J = 0 from rfl, smul_zero, smul_zero]
      ext r s
      · rfl
      · rfl
      · simp [C, stiffenedGasGPRClosure_sourceA, standardDistortionSource_def, hdev0]
      · exact congrFun hSJ0 r
    change gcdgRHS C (M.elem K) 1 _ (U t K) i j = 0
    rw [gcdgRHS_def, hsp, zero_add]; exact hsrc0
  have hU_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (L (U t)) (Icc 0 1) t := fun t _ ↦ by
    rw [hL_zero t]; exact hasDerivWithinAt_const t (Icc 0 1) (fun _ _ _ ↦ u₀)
  have hmass_const : ∀ t : ℝ, mass (U t) = 4 := fun t ↦ by
    have hdet : ∀ K i j, recoveredDensity P.ρ₀ (U t K i j) = 1 := fun K i j ↦ by
      rw [recoveredDensity_def, show P.ρ₀ = 1 from rfl, show (U t K i j).A.det = 1 from hdet0,
        mul_one]
    rw [show mass (U t) = dgGlobalMass P.ρ₀ M 1 (U t) from rfl, dgGlobalMass_def]
    calc ∑ K ∈ M.elems, ∑ i : Fin 2, ∑ j : Fin 2,
          (M.elem K).subcellMass 1 i j * recoveredDensity P.ρ₀ (U t K i j)
        = ∑ K ∈ M.elems, ∑ i : Fin 2, ∑ j : Fin 2, (M.elem K).subcellMass 1 i j := by
          simp_rw [hdet, mul_one]
      _ = ∑ K ∈ M.elems, (M.elem K).hx * (M.elem K).hy := by
          refine Finset.sum_congr rfl fun K _ ↦ (M.elem K).sum_subcellMass le_rfl
      _ = 4 := by simp [M, openCartesianDGMesh2x2_elems, unitSquareElem2x2_def]
  have hMU_bal : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (mass ∘ U) (-F (U t)) (Icc 0 1) t := by
    intro t _
    have hiso : IsIsochoricSource C.sourceA := isIsochoricSource_stiffenedGasGPRClosure P
    have hbal := (thm_global_semidiscrete_mass.{0, 0, 0, 0} (C := C) hiso).2.1 M (le_refl 1)
      (fun τ ↦ conformingMeshTraces M 1 1 (U τ) uBdry) U (t := t)
      (isConformingDGTrace_conformingMeshTraces M 1 1 (U t) uBdry)
      (fun K _ i j ↦ by rw [show (U t K i j).A.det = 1 from hdet0]; exact one_ne_zero)
      (fun K _ i j r s ↦ by
        have hode_rs : (gcdgRHS C (M.elem K) 1
            (conformingMeshTraces M 1 1 (U t) uBdry K) (U t K) i j).A r s = 0 :=
          congrFun (congrFun (congrArg ReducedGPRState.A
            (congrFun (congrFun (congrFun (hL_zero t) K) i) j)) r) s
        rw [hode_rs]; exact hasDerivAt_const t (u₀.A r s))
    have hderiv0 : deriv (fun τ ↦ mass (U τ)) t = 0 := by
      have hfn : (fun τ ↦ mass (U τ)) = fun _ ↦ (4 : ℝ) := funext hmass_const
      rw [hfn, deriv_const]
    have hF0 : F (U t) = 0 := by
      have h1 := hbal.1
      change deriv (fun τ ↦ mass (U τ)) t + F (U t) = 0 at h1
      linarith [hderiv0]
    rw [hF0, neg_zero]
    have hfn : mass ∘ U = fun _ ↦ (4 : ℝ) := funext hmass_const
    rw [hfn]; exact hasDerivWithinAt_const t (Icc 0 1) 4
  obtain ⟨hloc, hglob⟩ := rem_ssprk3_local_and_global_mass_drift
    one_pos hΩ hL_c3 hF_c3 hM_c1 hU_c4 hU_mem hU_ode hMU_bal
  have hm0 : mass (U 0) = 4 := hmass_const 0
  refine ⟨hm0, hloc, ?_⟩
  rcases hglob with ⟨h₂, hh₂, C_traj, hC_traj, C_glob, hC_glob, hbound⟩
  refine ⟨h₂, hh₂, C_traj, hC_traj, C_glob, hC_glob, fun {Δt n} hΔt hnT ↦ ?_⟩
  have hb := hbound hΔt hnT
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2 (by rw [hm0]; norm_num)⟩

end ConcreteInstantiations

end Papers.arxiv_2610_34755
