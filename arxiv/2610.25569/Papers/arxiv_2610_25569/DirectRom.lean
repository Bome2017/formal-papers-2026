module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.PodReduction
public import Papers.arxiv_2610_25569.FullOrderImex

/-!
# Direct-ROM Formulation and Macroscopic Balance Comparison

Formalization of Appendix B and the structural comparison with the
Micro-ROM in Section 5.3 of Shiheng Zhang and Jingwei Hu, *A
Reduced-Order Model for the High-Field Vlasov--Poisson--Fokker--Planck System Based on a
Micro--Macro Decomposition* (`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Original kinetic IMEX FOM**:
  `velMoment_fpCollisionMatrix_mulVec_eq_zero_fun`, `IsKineticFomStep`,
  `isKineticFomStep_iff`, `IsKineticFomTrajectory`, `isKineticFomTrajectory_iff`,
  `isKineticFom_density_eq`, `kineticFom_mass_conservation`,
  `isKineticFomTrajectory_density_eq`, `isKineticFomTrajectory_field_eq`,
  `isKineticFomTrajectory_mass_conservation`, `existsUnique_kineticFomStep`,
  `existsUnique_kineticFomTrajectory`.
- **Direct-ROM formulation**: `directRomInitCoeff`,
  `directRomInitCoeff_def`, `directRomInitCoeff_eq_xvInner`,
  `directRomInitCoeff_apply`, `basis_mulVec_directRomInitCoeff`, `directRomRho`,
  `directRomRho_def`, `directRomRho_apply`, `directRomRho_eq_velMoment`,
  `directRomField`, `directRomField_def`, `directRomField_apply`,
  `IsDirectRomNonlinearStep`, `isDirectRomNonlinearStep_iff`,
  `directRomPredictedRho`, `directRomPredictedRho_def`,
  `directRomPredictedRho_apply`, `directRomPredictedRho_eq_velMoment`,
  `directRomPredictedField`, `directRomPredictedField_def`,
  `directRomPredictedField_apply`, `directRomPredictedField_eq_directRomField`,
  `IsDirectRomLinearStep`, `isDirectRomLinearStep_iff`,
  `IsDirectRomNonlinearTrajectory`, `isDirectRomNonlinearTrajectory_iff`,
  `IsDirectRomLinearTrajectory`, `isDirectRomLinearTrajectory_iff`,
  `existsUnique_directRomLinearStep`, `existsUnique_directRomLinearTrajectory`.
- **Nonzero collision moment, predicted--recovered density discrepancy, and structural
  comparison**: `basis_mulVec_reducedCollisionMatrix_mulVec`,
  `velMomentMat_mulVec_reducedCollisionMatrix_mulVec`,
  `velMomentMat_mulVec_reducedCollisionMatrix_eq_neg_residual`,
  `directRomRho_sub_predictedRho_linear_eq`,
  `directRomRho_sub_predictedRho_nonlinear_eq`, `directRom_mass_diff_linear_eq`,
  `microRom_density_eq`, `microRom_mass_conservation`.
- **Concrete domain-authentic witnesses**: `singleCellBasis`, `singleCellBasis_def`,
  `singleCellBasis_apply`, `singleCellBasis_isOrthonormal`,
  `velMomentMat_singleCellBasis_apply`, `reducedCollisionMatrix_singleCellBasis`,
  `velMomentMat_reducedCollisionMatrix_singleCellBasis`,
  `discretePoisson_supported_zero_apply_zero`,
  `directRom_nonzero_collision_moment_witness`,
  `directRom_density_mismatch_paperTestGrid_witness`,
  `directRom_fixed_init_stiff_discrepancy_witness`,
  `paperTestGrid_kineticFomTrajectory_witness`,
  `paperTestGrid_directRom_trajectory_witness`.

## Source correspondence

Coverage of `main_final.tex`:
- Appendix B (, lines 940–984):
  - , , and
     via `velMoment_fpCollisionMatrix_mulVec_eq_zero_fun`,
    `IsKineticFomStep`, `IsKineticFomTrajectory`, `isKineticFom_density_eq`,
    `kineticFom_mass_conservation`, `existsUnique_kineticFomStep`, and
    `existsUnique_kineticFomTrajectory`.
  -  and  via
    `directRomInitCoeff`, `directRomRho`, `directRomField`,
    `IsDirectRomNonlinearStep`, `directRomPredictedRho`,
    `directRomPredictedField`, `IsDirectRomLinearStep`,
    `IsDirectRomNonlinearTrajectory`, `IsDirectRomLinearTrajectory`,
    `existsUnique_directRomLinearStep`, and `existsUnique_directRomLinearTrajectory`.
  - Nonzero Galerkin-projected collision moment and discrepancy between predicted and recovered
    densities via `velMomentMat_mulVec_reducedCollisionMatrix_mulVec`,
    `directRomRho_sub_predictedRho_linear_eq`,
    `directRomRho_sub_predictedRho_nonlinear_eq`,
    `directRom_nonzero_collision_moment_witness`, and
    `directRom_density_mismatch_paperTestGrid_witness`.
- Section 5.3 (, lines 767–783): structural contrast between the
  $1/\varepsilon$-scaled collision-moment density discrepancy in Direct-ROM and the separate
  collision-free macroscopic density evolution in Micro-ROM via `microRom_density_eq`,
  `microRom_mass_conservation`, `directRom_density_mismatch_paperTestGrid_witness`,
  `directRom_fixed_init_stiff_discrepancy_witness`,
  `paperTestGrid_kineticFomTrajectory_witness`, and
  `paperTestGrid_directRom_trajectory_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix ZMod

/-! ### 1. Original Kinetic IMEX Full-Order Model -/

section KineticFom

/-- Function-level zero collision velocity moment (`eq:zero_collision_moment`):
$\langle L[\mathbf{E}] \mathbf{z} \rangle_{\Delta v} = \mathbf{0}$ for every
`z : Fin G.nx × Fin G.nv → ℝ`. -/
theorem velMoment_fpCollisionMatrix_mulVec_eq_zero_fun (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (z : Fin G.nx × Fin G.nv → ℝ) :
    velMoment G (fpCollisionMatrix G E *ᵥ z) = 0 :=
  funext fun p ↦ velMoment_fpCollisionMatrix_mulVec_eq_zero G E z p

/-- One step of the first-order IMEX discretization of the original kinetic equation
(`eq:fom_imex_kinetic`). -/
def IsKineticFomStep (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (fCurr fNext : Fin G.nx × Fin G.nv → ℝ) (ρNext ENext : Fin G.nx → ℝ) : Prop :=
  ρNext = velMoment G fNext ∧
    ENext = discretePoisson G (ρNext - η) ∧
    ∀ pq : Fin G.nx × Fin G.nv,
      (fNext pq - fCurr pq) / dt + (upwindMatrix G *ᵥ fCurr) pq =
        ε⁻¹ * (fpCollisionMatrix G ENext *ᵥ fNext) pq

/-- Equivalence characterization for `IsKineticFomStep`. -/
theorem isKineticFomStep_iff (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (fCurr fNext : Fin G.nx × Fin G.nv → ℝ) (ρNext ENext : Fin G.nx → ℝ) :
    IsKineticFomStep G dt ε η fCurr fNext ρNext ENext ↔
      ρNext = velMoment G fNext ∧
        ENext = discretePoisson G (ρNext - η) ∧
        ∀ pq : Fin G.nx × Fin G.nv,
          (fNext pq - fCurr pq) / dt + (upwindMatrix G *ᵥ fCurr) pq =
            ε⁻¹ * (fpCollisionMatrix G ENext *ᵥ fNext) pq := Iff.rfl

/-- Full time-stepping trajectory predicate for the kinetic IMEX FOM. -/
def IsKineticFomTrajectory (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (f : ℕ → Fin G.nx × Fin G.nv → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) : Prop :=
  ρ 0 = velMoment G (f 0) ∧
    E 0 = discretePoisson G (ρ 0 - η) ∧
    ∀ n : ℕ, IsKineticFomStep G dt ε η (f n) (f (n + 1)) (ρ (n + 1)) (E (n + 1))

/-- Equivalence characterization for `IsKineticFomTrajectory`. -/
theorem isKineticFomTrajectory_iff (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (f : ℕ → Fin G.nx × Fin G.nv → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) :
    IsKineticFomTrajectory G dt ε η f ρ E ↔
      ρ 0 = velMoment G (f 0) ∧
        E 0 = discretePoisson G (ρ 0 - η) ∧
        ∀ n : ℕ, IsKineticFomStep G dt ε η (f n) (f (n + 1)) (ρ (n + 1)) (E (n + 1)) :=
  Iff.rfl

/-- Explicit FOM density update (`eq:fom_imex_density`): taking the velocity moment of
`IsKineticFomStep` eliminates the implicit collision term via
`velMoment_fpCollisionMatrix_mulVec_eq_zero`, yielding
$\boldsymbol{\rho}^{n+1} = \langle \mathbf{f}^n \rangle_{\Delta v} - \Delta t\,
\langle A \mathbf{f}^n \rangle_{\Delta v}$. -/
theorem isKineticFom_density_eq {G : PhaseSpaceGrid} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {fCurr fNext : Fin G.nx × Fin G.nv → ℝ} {ρNext ENext : Fin G.nx → ℝ}
    (hstep : IsKineticFomStep G dt ε η fCurr fNext ρNext ENext) (hdt : dt ≠ 0) :
    ρNext = velMoment G fCurr - dt • velMoment G (upwindMatrix G *ᵥ fCurr) := by
  rcases hstep with ⟨hρ, _, hf⟩
  have hf_eq : fNext = fCurr - dt • (upwindMatrix G *ᵥ fCurr) +
      (dt * ε⁻¹) • (fpCollisionMatrix G ENext *ᵥ fNext) := by
    ext pq
    have hpq := hf pq
    have hmul : dt * ((fNext pq - fCurr pq) / dt + (upwindMatrix G *ᵥ fCurr) pq) =
        dt * (ε⁻¹ * (fpCollisionMatrix G ENext *ᵥ fNext) pq) := congrArg (dt * ·) hpq
    rw [mul_add, mul_div_cancel₀ _ hdt] at hmul
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [hρ, hf_eq, velMoment_add, velMoment_sub, velMoment_smul, velMoment_smul,
    velMoment_fpCollisionMatrix_mulVec_eq_zero_fun, smul_zero, add_zero]

/-- Discrete total mass conservation along a kinetic IMEX FOM step with `dt ≠ 0`:
$\Delta x \sum_p \rho_p^{n+1} = \Delta x \sum_p (\langle \mathbf{f}^n \rangle_{\Delta v})_p$. -/
theorem kineticFom_mass_conservation {G : PhaseSpaceGrid} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {fCurr fNext : Fin G.nx × Fin G.nv → ℝ} {ρNext ENext : Fin G.nx → ℝ}
    (hstep : IsKineticFomStep G dt ε η fCurr fNext ρNext ENext) (hdt : dt ≠ 0) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, velMoment G fCurr p := by
  rw [isKineticFom_density_eq hstep hdt]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_velMoment_upwindMatrix_mulVec_eq_zero, mul_zero, sub_zero]

/-- Every time level of `IsKineticFomTrajectory` satisfies $\rho^n = \langle f^n
\rangle_{\Delta v}$. -/
theorem isKineticFomTrajectory_density_eq {G : PhaseSpaceGrid} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {f : ℕ → Fin G.nx × Fin G.nv → ℝ} {ρ E : ℕ → Fin G.nx → ℝ}
    (htraj : IsKineticFomTrajectory G dt ε η f ρ E) (n : ℕ) :
    ρ n = velMoment G (f n) := by
  cases n with
  | zero => exact htraj.1
  | succ k => exact (htraj.2.2 k).1

/-- Every time level of `IsKineticFomTrajectory` satisfies the discrete Poisson equation. -/
theorem isKineticFomTrajectory_field_eq {G : PhaseSpaceGrid} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {f : ℕ → Fin G.nx × Fin G.nv → ℝ} {ρ E : ℕ → Fin G.nx → ℝ}
    (htraj : IsKineticFomTrajectory G dt ε η f ρ E) (n : ℕ) :
    E n = discretePoisson G (ρ n - η) := by
  cases n with
  | zero => exact htraj.2.1
  | succ k => exact (htraj.2.2 k).2.1

/-- Total discrete mass conservation across all time steps of `IsKineticFomTrajectory` when
`dt ≠ 0`. -/
theorem isKineticFomTrajectory_mass_conservation {G : PhaseSpaceGrid} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {f : ℕ → Fin G.nx × Fin G.nv → ℝ} {ρ E : ℕ → Fin G.nx → ℝ}
    (htraj : IsKineticFomTrajectory G dt ε η f ρ E) (hdt : dt ≠ 0) (n : ℕ) :
    G.dx * ∑ p : Fin G.nx, ρ n p = G.dx * ∑ p : Fin G.nx, ρ 0 p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [kineticFom_mass_conservation (htraj.2.2 k) hdt,
      ← isKineticFomTrajectory_density_eq htraj k, ih]

private noncomputable def kineticFomStepMap (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (fCurr : Fin G.nx × Fin G.nv → ℝ) :
    (Fin G.nx × Fin G.nv → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx → ℝ) :=
  let ρNext := velMoment G fCurr - dt • velMoment G (upwindMatrix G *ᵥ fCurr)
  let ENext := discretePoisson G (ρNext - η)
  let fNext := (fomImplicitMat G dt ε ENext)⁻¹ *ᵥ (fCurr - dt • (upwindMatrix G *ᵥ fCurr))
  (fNext, ρNext, ENext)

private lemma isKineticFomStep_stepMap (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 < dt)
    (hε : 0 < ε) (η : Fin G.nx → ℝ) (fCurr : Fin G.nx × Fin G.nv → ℝ) :
    let sol := kineticFomStepMap G dt ε η fCurr
    IsKineticFomStep G dt ε η fCurr sol.1 sol.2.1 sol.2.2 := by
  dsimp only
  set sol := kineticFomStepMap G dt ε η fCurr
  have hdet : IsUnit (fomImplicitMat G dt ε sol.2.2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fomImplicitMat G hdt.le hε sol.2.2)
  have hlin :
      fomImplicitMat G dt ε sol.2.2 *ᵥ sol.1 = fCurr - dt • (upwindMatrix G *ᵥ fCurr) := by
    change fomImplicitMat G dt ε sol.2.2 *ᵥ
        ((fomImplicitMat G dt ε sol.2.2)⁻¹ *ᵥ (fCurr - dt • (upwindMatrix G *ᵥ fCurr))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hpt : ∀ pq : Fin G.nx × Fin G.nv,
      sol.1 pq - (dt / ε) * (fpCollisionMatrix G sol.2.2 *ᵥ sol.1) pq =
        fCurr pq - dt * (upwindMatrix G *ᵥ fCurr) pq := fun pq ↦ by
    have h := congrFun hlin pq
    rw [fomImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  refine ⟨?_, rfl, fun pq ↦ ?_⟩
  · have hf_eq :
        sol.1 = fCurr - dt • (upwindMatrix G *ᵥ fCurr) +
          (dt / ε) • (fpCollisionMatrix G sol.2.2 *ᵥ sol.1) := by
      ext pq
      have h := hpt pq
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [hf_eq, velMoment_add, velMoment_sub, velMoment_smul, velMoment_smul,
      velMoment_fpCollisionMatrix_mulVec_eq_zero_fun, smul_zero, add_zero]
    rfl
  · have h := hpt pq
    have hdt_ne : dt ≠ 0 := hdt.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp [hdt_ne, hε_ne] at h ⊢
    linarith

/-- Unconditional existence and uniqueness of a one-step solution `(fNext, ρNext, ENext)` to the
original kinetic IMEX FOM step `IsKineticFomStep` whenever `0 < dt` and `0 < ε`. -/
theorem existsUnique_kineticFomStep (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (η : Fin G.nx → ℝ) (fCurr : Fin G.nx × Fin G.nv → ℝ) :
    ∃! next : (Fin G.nx × Fin G.nv → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx → ℝ),
      IsKineticFomStep G dt ε η fCurr next.1 next.2.1 next.2.2 := by
  let sol := kineticFomStepMap G dt ε η fCurr
  refine ⟨sol, isKineticFomStep_stepMap G hdt hε η fCurr, ?_⟩
  rintro ⟨f', ρ', E'⟩ hstep'
  dsimp only at hstep'
  have hρ' : ρ' = sol.2.1 := isKineticFom_density_eq hstep' hdt.ne'
  have hE' : E' = sol.2.2 := by
    rw [hstep'.2.1, hρ']
    rfl
  have hdet : IsUnit (fomImplicitMat G dt ε sol.2.2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fomImplicitMat G hdt.le hε sol.2.2)
  have hf_lin :
      fomImplicitMat G dt ε sol.2.2 *ᵥ f' = fCurr - dt • (upwindMatrix G *ᵥ fCurr) := by
    ext pq
    have hpq := hstep'.2.2 pq
    rw [hE'] at hpq
    rw [fomImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : dt * ((f' pq - fCurr pq) / dt + (upwindMatrix G *ᵥ fCurr) pq) =
        dt * (ε⁻¹ * (fpCollisionMatrix G sol.2.2 *ᵥ f') pq) := congrArg (dt * ·) hpq
    rw [mul_add, mul_div_cancel₀ _ hdt.ne', ← mul_assoc, ← div_eq_mul_inv] at hmul
    linarith
  have hf' : f' = sol.1 := by
    have hinv := congrArg ((fomImplicitMat G dt ε sol.2.2)⁻¹ *ᵥ ·) hf_lin
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
    exact hinv
  exact Prod.ext hf' (Prod.ext hρ' hE')

/-- Unconditional existence and uniqueness of a global kinetic IMEX FOM trajectory
`IsKineticFomTrajectory` starting from `f0` whenever `0 < dt` and `0 < ε`. -/
theorem existsUnique_kineticFomTrajectory (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 < dt)
    (hε : 0 < ε) (η : Fin G.nx → ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ) :
    ∃! traj : (ℕ → Fin G.nx × Fin G.nv → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ),
      traj.1 0 = f0 ∧ IsKineticFomTrajectory G dt ε η traj.1 traj.2.1 traj.2.2 := by
  let recSeq : ℕ → (Fin G.nx × Fin G.nv → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx → ℝ) :=
    Nat.rec (f0, velMoment G f0, discretePoisson G (velMoment G f0 - η)) fun _ prev ↦
      kineticFomStepMap G dt ε η prev.1
  let f : ℕ → Fin G.nx × Fin G.nv → ℝ := fun n ↦ (recSeq n).1
  let ρ : ℕ → Fin G.nx → ℝ := fun n ↦ (recSeq n).2.1
  let E : ℕ → Fin G.nx → ℝ := fun n ↦ (recSeq n).2.2
  have hstep : ∀ n : ℕ,
      IsKineticFomStep G dt ε η (f n) (f (n + 1)) (ρ (n + 1)) (E (n + 1)) := fun n ↦
    isKineticFomStep_stepMap G hdt hε η (f n)
  refine ⟨(f, ρ, E), ⟨rfl, ⟨rfl, rfl, hstep⟩⟩, ?_⟩
  rintro ⟨f', ρ', E'⟩ ⟨hf0, htraj'⟩
  dsimp only at hf0 htraj'
  have heq : ∀ n : ℕ, (f' n, ρ' n, E' n) = (f n, ρ n, E n) := by
    intro n
    induction n with
    | zero =>
      have hρ0 : ρ' 0 = ρ 0 := by rw [htraj'.1, hf0]; rfl
      have hE0 : E' 0 = E 0 := by rw [htraj'.2.1, hρ0]; rfl
      exact Prod.ext hf0 (Prod.ext hρ0 hE0)
    | succ k ih =>
      have hfk : f' k = f k := congrArg Prod.fst ih
      have hk' := htraj'.2.2 k
      rw [hfk] at hk'
      exact (existsUnique_kineticFomStep G hdt hε η (f k)).unique hk' (hstep k)
  refine Prod.ext (funext fun n ↦ congrArg Prod.fst (heq n))
    (Prod.ext (funext fun n ↦ congrArg (fun t ↦ t.2.1) (heq n))
      (funext fun n ↦ congrArg (fun t ↦ t.2.2) (heq n)))

end KineticFom

/-! ### 2. Direct-ROM Formulation -/

section DirectRomDefs

/-- Initial reduced coefficient $a_{f,i}^0 = \langle \boldsymbol{\phi}_{f,i}, \mathbf{f}^0
\rangle_{\Delta x\Delta v}$ obtained by weighted projection onto the Direct-ROM basis $\Phi_f$. -/
noncomputable def directRomInitCoeff (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ)
    (i : Fin r) : ℝ :=
  xvInner G (fun pq ↦ Φf pq i) f0

/-- Function-level definitional formula for `directRomInitCoeff`. -/
theorem directRomInitCoeff_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ) :
    directRomInitCoeff G Φf f0 = fun i : Fin r ↦ xvInner G (fun pq ↦ Φf pq i) f0 := rfl

/-- Pointwise evaluation of `directRomInitCoeff` via `xvInner`. -/
theorem directRomInitCoeff_eq_xvInner (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ) (i : Fin r) :
    directRomInitCoeff G Φf f0 i = xvInner G (fun pq ↦ Φf pq i) f0 := rfl

/-- Pointwise evaluation formula for `directRomInitCoeff`. -/
@[simp, grind =]
theorem directRomInitCoeff_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ) (i : Fin r) :
    directRomInitCoeff G Φf f0 i = (G.dx * G.dv) * dotProduct (fun pq ↦ Φf pq i) f0 := rfl

/-- Reconstructing from `directRomInitCoeff` equals applying the weighted orthogonal
projector `podProj G Φf` to `f0`. -/
theorem basis_mulVec_directRomInitCoeff (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ) :
    Φf *ᵥ directRomInitCoeff G Φf f0 = podProj G Φf *ᵥ f0 := by
  rw [podProj_def, Matrix.qOrthProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [directRomInitCoeff_apply, xvWeightMatrix_def, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Recovered macroscopic density $\boldsymbol{\rho} = \langle \Phi_f \rangle_{\Delta v}
\mathbf{a}_f$ in the Direct-ROM. -/
noncomputable def directRomRho (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (af : Fin r → ℝ) : Fin G.nx → ℝ :=
  velMomentMat G Φf *ᵥ af

/-- Definitional formula for `directRomRho`. -/
theorem directRomRho_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (af : Fin r → ℝ) :
    directRomRho G Φf af = velMomentMat G Φf *ᵥ af := rfl

/-- Pointwise evaluation formula for `directRomRho`. -/
@[simp, grind =]
theorem directRomRho_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (af : Fin r → ℝ) (p : Fin G.nx) :
    directRomRho G Φf af p = (velMomentMat G Φf *ᵥ af) p := rfl

/-- Identification of `directRomRho` with the discrete velocity moment
$\langle \Phi_f \mathbf{a}_f \rangle_{\Delta v}$. -/
theorem directRomRho_eq_velMoment (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (af : Fin r → ℝ) :
    directRomRho G Φf af = velMoment G (Φf *ᵥ af) :=
  (velMoment_mulVec_eq_velMomentMat_mulVec G Φf af).symm

/-- Additivity of `directRomRho`. -/
theorem directRomRho_add (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (a b : Fin r → ℝ) :
    directRomRho G Φf (a + b) = directRomRho G Φf a + directRomRho G Φf b := by
  rw [directRomRho_def, directRomRho_def, directRomRho_def, Matrix.mulVec_add]

/-- Subtractivity of `directRomRho`. -/
theorem directRomRho_sub (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (a b : Fin r → ℝ) :
    directRomRho G Φf (a - b) = directRomRho G Φf a - directRomRho G Φf b := by
  rw [directRomRho_def, directRomRho_def, directRomRho_def, Matrix.mulVec_sub]

/-- Scalar homogeneity of `directRomRho`. -/
theorem directRomRho_smul (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (c : ℝ) (a : Fin r → ℝ) :
    directRomRho G Φf (c • a) = c • directRomRho G Φf a := by
  rw [directRomRho_def, directRomRho_def, Matrix.mulVec_smul]

/-- Recovered electric field $\mathbf{E} = \mathcal{P}(\boldsymbol{\rho} - \boldsymbol{\eta})$
from Direct-ROM coefficients $\mathbf{a}_f$. -/
noncomputable def directRomField (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (η : Fin G.nx → ℝ) (af : Fin r → ℝ) :
    Fin G.nx → ℝ :=
  discretePoisson G (directRomRho G Φf af - η)

/-- Definitional formula for `directRomField`. -/
theorem directRomField_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (η : Fin G.nx → ℝ) (af : Fin r → ℝ) :
    directRomField G Φf η af = discretePoisson G (directRomRho G Φf af - η) := rfl

/-- Pointwise evaluation formula for `directRomField`. -/
theorem directRomField_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (η : Fin G.nx → ℝ) (af : Fin r → ℝ)
    (p : Fin G.nx) :
    directRomField G Φf η af p = discretePoisson G (directRomRho G Φf af - η) p := rfl

/-- Nonlinear Galerkin-projected Direct-ROM step (`eq:pod_rom_imex_new`), evaluating the reduced
collision matrix at the recovered field $\mathbf{E}^{n+1} = \mathcal{P}(\langle \Phi_f
\mathbf{a}_f^{n+1} \rangle_{\Delta v} - \boldsymbol{\eta})$. -/
def IsDirectRomNonlinearStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (aCurr aNext : Fin r → ℝ) : Prop :=
  let ENext := directRomField G Φf η aNext
  ∀ i : Fin r,
    (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) i =
      ε⁻¹ * (reducedCollisionMatrix G Φf ENext *ᵥ aNext) i

/-- Equivalence characterization for `IsDirectRomNonlinearStep`. -/
theorem isDirectRomNonlinearStep_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (aCurr aNext : Fin r → ℝ) :
    IsDirectRomNonlinearStep G Φf dt ε η aCurr aNext ↔
      ∀ i : Fin r,
        (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) i =
          ε⁻¹ * (reducedCollisionMatrix G Φf (directRomField G Φf η aNext) *ᵥ aNext) i :=
  Iff.rfl

/-- Explicit Direct-ROM density predictor (`eq:pod_rom_field_predictor_new`):
$\widehat{\boldsymbol{\rho}}^{\,n+1} = \langle \Phi_f (\mathbf{a}_f^n - \Delta t\,
A_{f,r}\,\mathbf{a}_f^n) \rangle_{\Delta v}$. -/
noncomputable def directRomPredictedRho (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (aCurr : Fin r → ℝ) :
    Fin G.nx → ℝ :=
  directRomRho G Φf (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr))

/-- Definitional formula for `directRomPredictedRho`. -/
theorem directRomPredictedRho_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (aCurr : Fin r → ℝ) :
    directRomPredictedRho G Φf dt aCurr =
      directRomRho G Φf (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr)) := rfl

/-- Pointwise evaluation formula for `directRomPredictedRho`. -/
@[simp, grind =]
theorem directRomPredictedRho_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (aCurr : Fin r → ℝ)
    (p : Fin G.nx) :
    directRomPredictedRho G Φf dt aCurr p =
      (velMomentMat G Φf *ᵥ (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr))) p := rfl

/-- Velocity-moment expression for `directRomPredictedRho` matching
`eq:pod_rom_field_predictor_new`. -/
theorem directRomPredictedRho_eq_velMoment (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (aCurr : Fin r → ℝ) :
    directRomPredictedRho G Φf dt aCurr =
      velMoment G (Φf *ᵥ (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr))) :=
  directRomRho_eq_velMoment G Φf _

/-- Predicted electric field $\widehat{\mathbf{E}}^{\,n+1} =
\mathcal{P}(\widehat{\boldsymbol{\rho}}^{\,n+1} - \boldsymbol{\eta})$ used to linearize the
Direct-ROM collision solve. -/
noncomputable def directRomPredictedField (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (η : Fin G.nx → ℝ)
    (aCurr : Fin r → ℝ) : Fin G.nx → ℝ :=
  discretePoisson G (directRomPredictedRho G Φf dt aCurr - η)

/-- Definitional formula for `directRomPredictedField`. -/
theorem directRomPredictedField_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (η : Fin G.nx → ℝ)
    (aCurr : Fin r → ℝ) :
    directRomPredictedField G Φf dt η aCurr =
      discretePoisson G (directRomPredictedRho G Φf dt aCurr - η) := rfl

/-- Pointwise evaluation formula for `directRomPredictedField`. -/
theorem directRomPredictedField_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (η : Fin G.nx → ℝ)
    (aCurr : Fin r → ℝ) (p : Fin G.nx) :
    directRomPredictedField G Φf dt η aCurr p =
      discretePoisson G (directRomPredictedRho G Φf dt aCurr - η) p := rfl

/-- Expression of `directRomPredictedField` via `directRomField`. -/
theorem directRomPredictedField_eq_directRomField (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (η : Fin G.nx → ℝ)
    (aCurr : Fin r → ℝ) :
    directRomPredictedField G Φf dt η aCurr =
      directRomField G Φf η (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr)) := rfl

/-- Linearized Direct-ROM time step using the predicted field
$\widehat{\mathbf{E}}^{\,n+1} = \mathcal{P}(\widehat{\boldsymbol{\rho}}^{\,n+1} -
\boldsymbol{\eta})$ to assemble $\widehat{L}_{f,r}^{\,n+1}$. -/
def IsDirectRomLinearStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (aCurr aNext : Fin r → ℝ) : Prop :=
  let Ehat := directRomPredictedField G Φf dt η aCurr
  ∀ i : Fin r,
    (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) i =
      ε⁻¹ * (reducedCollisionMatrix G Φf Ehat *ᵥ aNext) i

/-- Equivalence characterization for `IsDirectRomLinearStep`. -/
theorem isDirectRomLinearStep_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (aCurr aNext : Fin r → ℝ) :
    IsDirectRomLinearStep G Φf dt ε η aCurr aNext ↔
      ∀ i : Fin r,
        (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) i =
          ε⁻¹ *
            (reducedCollisionMatrix G Φf (directRomPredictedField G Φf dt η aCurr) *ᵥ aNext) i :=
  Iff.rfl

/-- Full time-stepping trajectory predicate for the nonlinear Direct-ROM (`eq:pod_rom_imex_new`). -/
def IsDirectRomNonlinearTrajectory (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (f0 : Fin G.nx × Fin G.nv → ℝ) (a : ℕ → Fin r → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) : Prop :=
  a 0 = directRomInitCoeff G Φf f0 ∧
    (∀ n : ℕ, ρ n = directRomRho G Φf (a n)) ∧
    (∀ n : ℕ, E n = directRomField G Φf η (a n)) ∧
    ∀ n : ℕ, IsDirectRomNonlinearStep G Φf dt ε η (a n) (a (n + 1))

/-- Equivalence characterization for `IsDirectRomNonlinearTrajectory`. -/
theorem isDirectRomNonlinearTrajectory_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (f0 : Fin G.nx × Fin G.nv → ℝ) (a : ℕ → Fin r → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) :
    IsDirectRomNonlinearTrajectory G Φf dt ε η f0 a ρ E ↔
      a 0 = directRomInitCoeff G Φf f0 ∧
        (∀ n : ℕ, ρ n = directRomRho G Φf (a n)) ∧
        (∀ n : ℕ, E n = directRomField G Φf η (a n)) ∧
        ∀ n : ℕ, IsDirectRomNonlinearStep G Φf dt ε η (a n) (a (n + 1)) := Iff.rfl

/-- Full time-stepping trajectory predicate for the field-predicted linear Direct-ROM. -/
def IsDirectRomLinearTrajectory (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (f0 : Fin G.nx × Fin G.nv → ℝ) (a : ℕ → Fin r → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) : Prop :=
  a 0 = directRomInitCoeff G Φf f0 ∧
    (∀ n : ℕ, ρ n = directRomRho G Φf (a n)) ∧
    (∀ n : ℕ, E n = directRomField G Φf η (a n)) ∧
    ∀ n : ℕ, IsDirectRomLinearStep G Φf dt ε η (a n) (a (n + 1))

/-- Equivalence characterization for `IsDirectRomLinearTrajectory`. -/
theorem isDirectRomLinearTrajectory_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (f0 : Fin G.nx × Fin G.nv → ℝ) (a : ℕ → Fin r → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) :
    IsDirectRomLinearTrajectory G Φf dt ε η f0 a ρ E ↔
      a 0 = directRomInitCoeff G Φf f0 ∧
        (∀ n : ℕ, ρ n = directRomRho G Φf (a n)) ∧
        (∀ n : ℕ, E n = directRomField G Φf η (a n)) ∧
        ∀ n : ℕ, IsDirectRomLinearStep G Φf dt ε η (a n) (a (n + 1)) := Iff.rfl

private lemma isDirectRomLinearStep_iff_linear_system (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsDirectRomLinearStep G Φf dt ε η aCurr aNext ↔
      (1 - (dt / ε) • reducedCollisionMatrix G Φf
          (directRomPredictedField G Φf dt η aCurr)) *ᵥ aNext =
        aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr) := by
  rw [isDirectRomLinearStep_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hscale :
      (ε⁻¹ * (reducedCollisionMatrix G Φf
          (directRomPredictedField G Φf dt η aCurr) *ᵥ aNext) i -
          (reducedAdvectionMatrix G Φf *ᵥ aCurr) i) * dt =
        (dt / ε) * (reducedCollisionMatrix G Φf
          (directRomPredictedField G Φf dt η aCurr) *ᵥ aNext) i -
        dt * (reducedAdvectionMatrix G Φf *ᵥ aCurr) i := by
    rw [div_eq_mul_inv]
    ring
  rw [← eq_sub_iff_add_eq, div_eq_iff hdt, hscale]
  constructor <;> intro h <;> linarith

/-- Existence and uniqueness of a one-step solution to `IsDirectRomLinearStep` whenever `dt ≠ 0`
and the predicted reduced implicit matrix is invertible. -/
theorem existsUnique_directRomLinearStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η : Fin G.nx → ℝ) (aCurr : Fin r → ℝ)
    (hunit : IsUnit (1 - (dt / ε) • reducedCollisionMatrix G Φf
      (directRomPredictedField G Φf dt η aCurr))) :
    ∃! aNext : Fin r → ℝ, IsDirectRomLinearStep G Φf dt ε η aCurr aNext := by
  set M := 1 - (dt / ε) • reducedCollisionMatrix G Φf (directRomPredictedField G Φf dt η aCurr)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let aNext : Fin r → ℝ := M⁻¹ *ᵥ (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr))
  refine ⟨aNext, ?_, ?_⟩
  · dsimp only
    rw [isDirectRomLinearStep_iff_linear_system G Φf hdt ε η aCurr aNext]
    change M *ᵥ (M⁻¹ *ᵥ (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro a' ha'
    rw [isDirectRomLinearStep_iff_linear_system G Φf hdt ε η aCurr a'] at ha'
    have hinv := congrArg (M⁻¹ *ᵥ ·) ha'
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
    exact hinv

/-- Existence and uniqueness of a global field-predicted linear Direct-ROM trajectory
`IsDirectRomLinearTrajectory` whenever `dt ≠ 0` and every reduced implicit collision matrix is
invertible. -/
theorem existsUnique_directRomLinearTrajectory (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η : Fin G.nx → ℝ) (f0 : Fin G.nx × Fin G.nv → ℝ)
    (hunit : ∀ E : Fin G.nx → ℝ, IsUnit (1 - (dt / ε) • reducedCollisionMatrix G Φf E)) :
    ∃! traj : (ℕ → Fin r → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ),
      IsDirectRomLinearTrajectory G Φf dt ε η f0 traj.1 traj.2.1 traj.2.2 := by
  let a : ℕ → Fin r → ℝ :=
    Nat.rec (directRomInitCoeff G Φf f0) fun _ aCurr ↦
      (1 - (dt / ε) • reducedCollisionMatrix G Φf
        (directRomPredictedField G Φf dt η aCurr))⁻¹ *ᵥ
        (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr))
  let ρ : ℕ → Fin G.nx → ℝ := fun n ↦ directRomRho G Φf (a n)
  let E : ℕ → Fin G.nx → ℝ := fun n ↦ directRomField G Φf η (a n)
  have hstep : ∀ n : ℕ, IsDirectRomLinearStep G Φf dt ε η (a n) (a (n + 1)) := by
    intro n
    set M := 1 - (dt / ε) • reducedCollisionMatrix G Φf
      (directRomPredictedField G Φf dt η (a n))
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit _)
    rw [isDirectRomLinearStep_iff_linear_system G Φf hdt ε η (a n) (a (n + 1))]
    change M *ᵥ (M⁻¹ *ᵥ (a n - dt • (reducedAdvectionMatrix G Φf *ᵥ a n))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨(a, ρ, E), ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, hstep⟩, ?_⟩
  rintro ⟨a', ρ', E'⟩ ⟨ha0, hρ', hE', hsteps'⟩
  dsimp only at ha0 hρ' hE' hsteps'
  have ha_eq : a' = a := funext fun n ↦ by
    induction n with
    | zero => exact ha0
    | succ k ih =>
      have hk' := hsteps' k
      rw [ih] at hk'
      exact (existsUnique_directRomLinearStep G Φf hdt ε η (a k) (hunit _)).unique hk' (hstep k)
  have hρ_eq : ρ' = ρ := funext fun n ↦ by rw [hρ' n, ha_eq]
  have hE_eq : E' = E := funext fun n ↦ by rw [hE' n, ha_eq]
  exact Prod.ext ha_eq (Prod.ext hρ_eq hE_eq)

end DirectRomDefs

/-! ### 3. Collision-Moment Discrepancy and Structural Comparison with Micro-ROM -/

section StructuralComparison

/-- Lifting the reduced collision action $\Phi_f (L_{f,r}[\mathbf{E}] \mathbf{a})$ equals the
weighted orthogonal projection $P_r (L[\mathbf{E}] (\Phi_f \mathbf{a}))$. -/
theorem basis_mulVec_reducedCollisionMatrix_mulVec (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) (a : Fin r → ℝ) :
    Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ a) =
      podProj G Φf *ᵥ (fpCollisionMatrix G E *ᵥ (Φf *ᵥ a)) := by
  rw [reducedCollisionMatrix_eq_matrix_mul, podProj_def, Matrix.qOrthProj_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Velocity moment of the Galerkin-projected collision term expressed via `podProj`. -/
theorem velMomentMat_mulVec_reducedCollisionMatrix_mulVec (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) (a : Fin r → ℝ) :
    velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ a) =
      velMoment G (podProj G Φf *ᵥ (fpCollisionMatrix G E *ᵥ (Φf *ᵥ a))) := by
  rw [← velMoment_mulVec_eq_velMomentMat_mulVec, basis_mulVec_reducedCollisionMatrix_mulVec]

/-- Expressing the spurious reduced collision moment in terms of the orthogonal projection
residual $(I - P_r) (L[\mathbf{E}] (\Phi_f \mathbf{a}))$. -/
theorem velMomentMat_mulVec_reducedCollisionMatrix_eq_neg_residual (G : PhaseSpaceGrid) {r : ℕ}
    (Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (E : Fin G.nx → ℝ) (a : Fin r → ℝ) :
    velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ a) =
      -velMoment G ((1 - podProj G Φf) *ᵥ (fpCollisionMatrix G E *ᵥ (Φf *ᵥ a))) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, velMoment_sub,
    velMoment_fpCollisionMatrix_mulVec_eq_zero_fun, zero_sub, neg_neg,
    velMomentMat_mulVec_reducedCollisionMatrix_mulVec]

private lemma directRomRho_sub_predictedRho_of_eq {G : PhaseSpaceGrid} {r : ℕ}
    {Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ} {E : Fin G.nx → ℝ}
    {aCurr aNext : Fin r → ℝ} (hdt : dt ≠ 0)
    (heq : ∀ i : Fin r,
      (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) i =
        ε⁻¹ * (reducedCollisionMatrix G Φf E *ᵥ aNext) i) :
    directRomRho G Φf aNext - directRomPredictedRho G Φf dt aCurr =
      (dt / ε) • (velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext)) := by
  have ha_diff :
      aNext - (aCurr - dt • (reducedAdvectionMatrix G Φf *ᵥ aCurr)) =
        (dt / ε) • (reducedCollisionMatrix G Φf E *ᵥ aNext) := by
    ext i
    have hmul :
        dt * ((aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) i) =
          dt * (ε⁻¹ * (reducedCollisionMatrix G Φf E *ᵥ aNext) i) := congrArg (dt * ·) (heq i)
    rw [mul_add, mul_div_cancel₀ _ hdt] at hmul
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    linarith
  rw [directRomPredictedRho_def, ← directRomRho_sub, ha_diff, directRomRho_smul,
    directRomRho_def]

/-- Discrepancy between recovered and predicted densities in a linearized Direct-ROM step:
$\boldsymbol{\rho}^{n+1} - \widehat{\boldsymbol{\rho}}^{\,n+1} = \frac{\Delta t}{\varepsilon}
\langle \Phi_f \rangle_{\Delta v} \widehat{L}_{f,r}^{\,n+1} \mathbf{a}_f^{n+1}$. -/
theorem directRomRho_sub_predictedRho_linear_eq {G : PhaseSpaceGrid} {r : ℕ}
    {Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {aCurr aNext : Fin r → ℝ}
    (hstep : IsDirectRomLinearStep G Φf dt ε η aCurr aNext) (hdt : dt ≠ 0) :
    directRomRho G Φf aNext - directRomPredictedRho G Φf dt aCurr =
      (dt / ε) • (velMomentMat G Φf *ᵥ
        (reducedCollisionMatrix G Φf (directRomPredictedField G Φf dt η aCurr) *ᵥ aNext)) :=
  directRomRho_sub_predictedRho_of_eq hdt hstep

/-- Discrepancy between recovered and predicted densities in a nonlinear Direct-ROM step:
$\boldsymbol{\rho}^{n+1} - \widehat{\boldsymbol{\rho}}^{\,n+1} = \frac{\Delta t}{\varepsilon}
\langle \Phi_f \rangle_{\Delta v} L_{f,r}^{\,n+1} \mathbf{a}_f^{n+1}$. -/
theorem directRomRho_sub_predictedRho_nonlinear_eq {G : PhaseSpaceGrid} {r : ℕ}
    {Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {aCurr aNext : Fin r → ℝ}
    (hstep : IsDirectRomNonlinearStep G Φf dt ε η aCurr aNext) (hdt : dt ≠ 0) :
    directRomRho G Φf aNext - directRomPredictedRho G Φf dt aCurr =
      (dt / ε) • (velMomentMat G Φf *ᵥ
        (reducedCollisionMatrix G Φf (directRomField G Φf η aNext) *ᵥ aNext)) :=
  directRomRho_sub_predictedRho_of_eq hdt hstep

/-- Total mass change between the recovered and predicted densities in a linearized Direct-ROM
step is scaled by $\Delta t / \varepsilon$. -/
theorem directRom_mass_diff_linear_eq {G : PhaseSpaceGrid} {r : ℕ}
    {Φf : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {aCurr aNext : Fin r → ℝ}
    (hstep : IsDirectRomLinearStep G Φf dt ε η aCurr aNext) (hdt : dt ≠ 0) :
    G.dx * ∑ p : Fin G.nx, directRomRho G Φf aNext p -
        G.dx * ∑ p : Fin G.nx, directRomPredictedRho G Φf dt aCurr p =
      G.dx * (dt / ε) * ∑ p : Fin G.nx,
        (velMomentMat G Φf *ᵥ
          (reducedCollisionMatrix G Φf (directRomPredictedField G Φf dt η aCurr) *ᵥ aNext)) p := by
  have hsub := congrArg (fun u : Fin G.nx → ℝ ↦ G.dx * ∑ p : Fin G.nx, u p)
    (directRomRho_sub_predictedRho_linear_eq hstep hdt)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_sub] at hsub
  rw [hsub]
  ring

/-- Micro-ROM density update ( comparison): the separate macroscopic
equation evolves $\boldsymbol{\rho}^{n+1}$ with an $O(\varepsilon)$ micro flux and zero
$1/\varepsilon$ collision-moment term. -/
theorem microRom_density_eq {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ}
    {η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ} {aCurr aNext : Fin r → ℝ}
    (hstep : IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext)
    (hdt : dt ≠ 0) :
    ρNext = ρCurr - dt • velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) -
      (dt * ε) • (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) := by
  ext p
  have hmacro := congrArg (dt * ·) (hstep.2.1 p)
  rw [mul_add, mul_add, mul_div_cancel₀ _ hdt, mul_zero] at hmacro
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Discrete total mass conservation along a Micro-ROM step with `dt ≠ 0`. -/
theorem microRom_mass_conservation {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ}
    {η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ} {aCurr aNext : Fin r → ℝ}
    (hstep : IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext)
    (hdt : dt ≠ 0) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, ρCurr p := by
  rw [microRom_density_eq hstep hdt]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_velMoment_upwindMatrix_mulVec_eq_zero, ← velMoment_upwindMatrix_mulVec_basis, mul_zero,
    sub_zero]

end StructuralComparison

/-! ### 4. Concrete Domain-Authentic Witnesses -/

section Witnesses

/-- Rank-1 single-cell POD basis matrix supported at `(0, 0)` with amplitude
$(\Delta x\,\Delta v)^{-1/2}$. -/
noncomputable def singleCellBasis (G : PhaseSpaceGrid) :
    Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ :=
  Matrix.of fun pq _ ↦
    if pq.1 = 0 ∧ pq.2 = 0 then (Real.sqrt (G.dx * G.dv))⁻¹ else 0

/-- Definitional formula for `singleCellBasis`. -/
theorem singleCellBasis_def (G : PhaseSpaceGrid) :
    singleCellBasis G = Matrix.of fun pq (_ : Fin 1) ↦
      if pq.1 = 0 ∧ pq.2 = 0 then (Real.sqrt (G.dx * G.dv))⁻¹ else 0 := rfl

/-- Entrywise evaluation formula for `singleCellBasis`. -/
@[simp, grind =]
theorem singleCellBasis_apply (G : PhaseSpaceGrid) (pq : Fin G.nx × Fin G.nv) (i : Fin 1) :
    singleCellBasis G pq i =
      if pq.1 = 0 ∧ pq.2 = 0 then (Real.sqrt (G.dx * G.dv))⁻¹ else 0 := rfl

private lemma sum_singleCellBasis_mul (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    ∑ p : Fin G.nx, ∑ q : Fin G.nv, singleCellBasis G (p, q) 0 * z (p, q) =
      (Real.sqrt (G.dx * G.dv))⁻¹ * z (0, 0) := by
  rw [Finset.sum_eq_single (0 : Fin G.nx), Finset.sum_eq_single (0 : Fin G.nv)]
  · simp
  · intro q _ hq; simp [hq]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ ↦ by simp [hp]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact discrete orthonormality of `singleCellBasis G` on every `PhaseSpaceGrid`. -/
theorem singleCellBasis_isOrthonormal (G : PhaseSpaceGrid) :
    IsDiscreteOrthonormal G (singleCellBasis G) := by
  rw [isDiscreteOrthonormal_iff_xvInner]
  intro i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ite_eq_left rfl, xvInner_apply, dotProduct,
    Fintype.sum_prod_type, sum_singleCellBasis_mul G (fun pq ↦ singleCellBasis G pq 0)]
  have h00 : singleCellBasis G (0, 0) 0 = (Real.sqrt (G.dx * G.dv))⁻¹ := by simp
  have hpos : 0 < G.dx * G.dv := mul_pos G.dx_pos G.dv_pos
  rw [h00, ← sq, inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

/-- Exact velocity moment of `singleCellBasis G`:
`velMomentMat G (singleCellBasis G) p j = if p.val = 0 then Real.sqrt (G.dv / G.dx) else 0`. -/
theorem velMomentMat_singleCellBasis_apply (G : PhaseSpaceGrid) (p : Fin G.nx) (j : Fin 1) :
    velMomentMat G (singleCellBasis G) p j =
      if p.val = 0 then Real.sqrt (G.dv / G.dx) else 0 := by
  rw [velMomentMat_apply]
  by_cases hp : p = 0
  · subst hp
    simp only [Fin.val_zero, ↓reduceIte]
    have hsum : ∑ q : Fin G.nv, singleCellBasis G (0, q) j = (Real.sqrt (G.dx * G.dv))⁻¹ := by
      rw [Finset.sum_eq_single (0 : Fin G.nv)]
      · simp
      · intro q _ hq; simp [hq]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    have hsq : Real.sqrt (G.dv / G.dx) = G.dv * (Real.sqrt (G.dx * G.dv))⁻¹ := by
      rw [← mul_div_mul_right G.dv G.dx G.dv_pos.ne', ← sq, Real.sqrt_div (sq_nonneg G.dv),
        Real.sqrt_sq G.dv_pos.le, mul_comm G.dx G.dv, div_eq_mul_inv]
    rw [hsq]
  · have hpv : p.val ≠ 0 := fun h ↦ hp (Fin.ext (h.trans (Fin.val_zero _).symm))
    simp only [hpv, ↓reduceIte]
    rw [Finset.sum_eq_zero fun q _ ↦ by simp [hp], mul_zero]

/-- Closed-form entry of `reducedCollisionMatrix G (singleCellBasis G) E` when `2 ≤ G.nv`:
$L_r[\mathbf{E}]_{0,0} = -\beta(E_0)^{-1}\,\alpha_1^{-1} / \Delta v^2 < 0$. -/
theorem reducedCollisionMatrix_singleCellBasis (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv)
    (E : Fin G.nx → ℝ) :
    reducedCollisionMatrix G (singleCellBasis G) E 0 0 =
      -((betaFactor G (E 0))⁻¹ * (alphaInterface G 1)⁻¹ / G.dv ^ 2) := by
  rw [reducedCollisionMatrix_apply, xvInner_apply, dotProduct, Fintype.sum_prod_type,
    sum_singleCellBasis_mul, fpCollisionMatrix_mulVec_block, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hq0 : (0 : Fin G.nv).val = 0 := Fin.val_zero G.nv
  have h1lt : 1 < G.nv := by omega
  rw [velMat1_mulVec_zero_of_one_lt G _ hq0 h1lt, velMat2_mulVec_zero_of_one_lt G _ hq0 h1lt]
  have h1val : singleCellBasis G (0, ⟨1, h1lt⟩) 0 = 0 := by simp [Fin.ext_iff]
  have h0val : singleCellBasis G (0, 0) 0 = (Real.sqrt (G.dx * G.dv))⁻¹ := by simp
  rw [h1val, h0val, mul_zero, zero_div, mul_zero, zero_add]
  have hpos : 0 < G.dx * G.dv := mul_pos G.dx_pos G.dv_pos
  calc (G.dx * G.dv) * ((Real.sqrt (G.dx * G.dv))⁻¹ * ((betaFactor G (E 0))⁻¹ *
        (-((alphaInterface G 1)⁻¹ * (Real.sqrt (G.dx * G.dv))⁻¹) / G.dv ^ 2)))
      = ((G.dx * G.dv) * ((Real.sqrt (G.dx * G.dv))⁻¹) ^ 2) *
          (-((betaFactor G (E 0))⁻¹ * (alphaInterface G 1)⁻¹ / G.dv ^ 2)) := by ring
    _ = -((betaFactor G (E 0))⁻¹ * (alphaInterface G 1)⁻¹ / G.dv ^ 2) := by
          rw [inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Closed-form reduced collision velocity moment for `singleCellBasis G` at spatial cell
`0` when `2 ≤ G.nv`. -/
theorem velMomentMat_reducedCollisionMatrix_singleCellBasis (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv)
    (E : Fin G.nx → ℝ) (a : Fin 1 → ℝ) :
    (velMomentMat G (singleCellBasis G) *ᵥ
        (reducedCollisionMatrix G (singleCellBasis G) E *ᵥ a)) 0 =
      -(Real.sqrt (G.dv / G.dx) * ((betaFactor G (E 0))⁻¹ * (alphaInterface G 1)⁻¹ / G.dv ^ 2) *
        a 0) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  rw [velMomentMat_singleCellBasis_apply, Fin.val_zero, ite_eq_left rfl,
    reducedCollisionMatrix_singleCellBasis G hnv E]
  ring

/-- A spatial profile supported solely at cell `0` produces zero electric field at cell `0` under
the periodic discrete Fourier Poisson operator `discretePoisson G`. -/
theorem discretePoisson_supported_zero_apply_zero (G : PhaseSpaceGrid) (c : ℝ) :
    discretePoisson G (fun p : Fin G.nx ↦ if p.val = 0 then c else 0) 0 = 0 := by
  rw [discretePoisson_apply, map_zero, discretePoissonAux_apply, ZMod.invDFT_apply, smul_eq_mul]
  have hdft :
      ∀ k : ZMod G.nx,
        ZMod.dft (fun m : ZMod G.nx ↦
          ((if (⟨m.val, ZMod.val_lt m⟩ : Fin G.nx).val = 0 then c else 0 : ℝ) : ℂ)) k =
          (c : ℂ) := by
    intro k
    rw [ZMod.dft_apply]
    have h0 : ∑ m : ZMod G.nx,
        ZMod.stdAddChar (-(m * k)) •
          ((if (⟨m.val, ZMod.val_lt m⟩ : Fin G.nx).val = 0 then c else 0 : ℝ) : ℂ) =
        ZMod.stdAddChar (-(0 * k)) • (c : ℂ) := by
      rw [Finset.sum_eq_single (0 : ZMod G.nx)]
      · simp
      · intro m _ hm
        have hm0 : m.val ≠ 0 := fun h ↦ hm (ZMod.val_eq_zero m |>.mp h)
        simp [hm0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h0, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_smul]
  have hre :
      ∀ k : ZMod G.nx,
        (discretePoissonMult G k *
          ZMod.dft (fun m : ZMod G.nx ↦
            ((if (⟨m.val, ZMod.val_lt m⟩ : Fin G.nx).val = 0 then c else 0 : ℝ) : ℂ)) k).re =
          0 := by
    intro k
    rw [hdft k, discretePoissonMult_apply]
    set r₁ : ℝ := G.xmax - G.xmin
    set r₂ : ℝ := 2 * Real.pi * centeredWaveNumber G.nx k
    have hprod :
        (-Complex.I * (r₁ : ℂ) / (r₂ : ℂ)) * (c : ℂ) =
          ((-(r₁ / r₂ * c) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hprod]
    simp
  have hcast : ((G.nx : ℂ)⁻¹) = (((G.nx : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  have hsum0 :
      ∑ k : ZMod G.nx,
        (ZMod.stdAddChar (k * 0) •
          (discretePoissonMult G k *
            ZMod.dft (fun m : ZMod G.nx ↦
              ((if (⟨m.val, ZMod.val_lt m⟩ : Fin G.nx).val = 0 then c else 0 : ℝ) : ℂ))
              k)).re =
        0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_zero, AddChar.map_zero_eq_one, one_smul, hre k]
  rw [hsum0, mul_zero]

private lemma singleCellBasis_predictedField_zero (G : PhaseSpaceGrid) (dt : ℝ)
    (aCurr : Fin 1 → ℝ) :
    directRomPredictedField G (singleCellBasis G) dt 0 aCurr 0 = 0 := by
  rw [directRomPredictedField_apply, directRomPredictedRho_def, sub_zero, directRomRho_def]
  have hsupp :
      velMomentMat G (singleCellBasis G) *ᵥ
          (aCurr - dt • (reducedAdvectionMatrix G (singleCellBasis G) *ᵥ aCurr)) =
        fun p : Fin G.nx ↦
          if p.val = 0 then
            Real.sqrt (G.dv / G.dx) *
              (aCurr 0 - dt * (reducedAdvectionMatrix G (singleCellBasis G) *ᵥ aCurr) 0)
          else 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, velMomentMat_singleCellBasis_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsupp]
  exact discretePoisson_supported_zero_apply_zero G _

private lemma singleCellBasis_linear_step_of_eq (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv)
    {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (hadv : dt * reducedAdvectionMatrix G (singleCellBasis G) 0 0 ≠ 1) :
    let Φf := singleCellBasis G
    let κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
    let aCurr : Fin 1 → ℝ :=
      fun _ ↦ (1 + (dt / ε) * κ) / (1 - dt * reducedAdvectionMatrix G Φf 0 0)
    let aNext : Fin 1 → ℝ := fun _ ↦ 1
    IsDirectRomLinearStep G Φf dt ε 0 aCurr aNext := by
  dsimp only
  set Φf := singleCellBasis G
  set α := reducedAdvectionMatrix G Φf 0 0
  set κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
  set aCurr : Fin 1 → ℝ := fun _ ↦ (1 + (dt / ε) * κ) / (1 - dt * α)
  set aNext : Fin 1 → ℝ := fun _ ↦ 1
  set E := directRomPredictedField G Φf dt 0 aCurr
  have h1α : 1 - dt * α ≠ 0 := sub_ne_zero.mpr hadv.symm
  have hE0 : E 0 = 0 := singleCellBasis_predictedField_zero G dt aCurr
  have hbeta0 : betaFactor G (E 0) = 1 := by rw [hE0, betaFactor_apply, mul_zero, Real.exp_zero]
  have hLr : reducedCollisionMatrix G Φf E 0 0 = -κ := by
    rw [reducedCollisionMatrix_singleCellBasis G hnv E, hbeta0, inv_one, one_mul]
  rw [isDirectRomLinearStep_iff]
  intro i
  rw [Subsingleton.elim i 0]
  have hAdvVec : (reducedAdvectionMatrix G Φf *ᵥ aCurr) 0 = α * aCurr 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  have hColVec : (reducedCollisionMatrix G Φf E *ᵥ aNext) 0 = -κ * aNext 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hLr]
  change (aNext 0 - aCurr 0) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) 0 =
    ε⁻¹ * (reducedCollisionMatrix G Φf E *ᵥ aNext) 0
  rw [hAdvVec, hColVec]
  dsimp only [aCurr, aNext]
  field_simp [hdt.ne', hε.ne', h1α]
  ring

private lemma singleCellBasis_mismatch_facts (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv)
    {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε) (aCurr : Fin 1 → ℝ)
    (hstep : IsDirectRomLinearStep G (singleCellBasis G) dt ε 0 aCurr (fun _ ↦ 1)) :
    let Φf := singleCellBasis G
    let κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
    let aNext : Fin 1 → ℝ := fun _ ↦ 1
    let E := directRomPredictedField G Φf dt 0 aCurr
    velMoment G (fpCollisionMatrix G E *ᵥ (Φf *ᵥ aNext)) = 0 ∧
      velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext) ≠ 0 ∧
      directRomRho G Φf aNext ≠ directRomPredictedRho G Φf dt aCurr ∧
      |directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0| =
        (dt * Real.sqrt (G.dv / G.dx) * κ) / ε := by
  dsimp only
  set Φf := singleCellBasis G
  set κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
  set aNext : Fin 1 → ℝ := fun _ ↦ 1
  set E := directRomPredictedField G Φf dt 0 aCurr
  have hE0 : E 0 = 0 := singleCellBasis_predictedField_zero G dt aCurr
  have hbeta0 : betaFactor G (E 0) = 1 := by rw [hE0, betaFactor_apply, mul_zero, Real.exp_zero]
  have hm0 : 0 < Real.sqrt (G.dv / G.dx) := Real.sqrt_pos.mpr (div_pos G.dv_pos G.dx_pos)
  have hκ_pos : 0 < κ := div_pos (inv_pos.mpr (alphaInterface_pos G 1)) (sq_pos_of_pos G.dv_pos)
  have hmom_val :
      (velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext)) 0 =
        -(Real.sqrt (G.dv / G.dx) * κ) := by
    rw [velMomentMat_reducedCollisionMatrix_singleCellBasis G hnv E aNext, hbeta0, inv_one, one_mul]
    simp [aNext, κ]
  have hmom_ne : velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext) ≠ 0 := by
    intro hzero
    have h0 := congr_fun hzero 0
    rw [Pi.zero_apply, hmom_val] at h0
    linarith [mul_pos hm0 hκ_pos]
  have hdiff0 :
      directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0 =
        -((dt * Real.sqrt (G.dv / G.dx) * κ) / ε) := by
    have hsub := congr_fun (directRomRho_sub_predictedRho_linear_eq hstep hdt.ne') 0
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmom_val] at hsub
    rw [hsub]
    ring
  have hdiff_abs :
      |directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0| =
        (dt * Real.sqrt (G.dv / G.dx) * κ) / ε := by
    rw [hdiff0, abs_neg, abs_of_pos (div_pos (mul_pos (mul_pos hdt hm0) hκ_pos) hε)]
  have hrho_ne : directRomRho G Φf aNext ≠ directRomPredictedRho G Φf dt aCurr := by
    intro heq
    have h0 := congr_fun heq 0
    have hpos : 0 < (dt * Real.sqrt (G.dv / G.dx) * κ) / ε :=
      div_pos (mul_pos (mul_pos hdt hm0) hκ_pos) hε
    rw [h0, sub_self, abs_zero] at hdiff_abs
    linarith
  exact ⟨velMoment_fpCollisionMatrix_mulVec_eq_zero_fun G E (Φf *ᵥ aNext),
    hmom_ne, hrho_ne, hdiff_abs⟩

/-- Domain-authentic non-vacuity witness on any `G : PhaseSpaceGrid` with `2 ≤ G.nv`: the rank-1
orthonormal basis `singleCellBasis G` exhibits zero full-space collision velocity moment yet
nonzero Galerkin-projected collision moment and explicit $1/\varepsilon$ scaling of the
predicted--recovered density discrepancy. -/
theorem directRom_nonzero_collision_moment_witness (G : PhaseSpaceGrid) (hnv : 2 ≤ G.nv) :
    let Φf := singleCellBasis G
    let dt := (2 * (1 + |reducedAdvectionMatrix G Φf 0 0|))⁻¹
    let C := dt * Real.sqrt (G.dv / G.dx) * ((alphaInterface G 1)⁻¹ / G.dv ^ 2)
    0 < dt ∧ 0 < C ∧ ∀ {ε : ℝ}, 0 < ε →
      let η : Fin G.nx → ℝ := 0
      let κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
      let aCurr : Fin 1 → ℝ :=
        fun _ ↦ (1 + (dt / ε) * κ) / (1 - dt * reducedAdvectionMatrix G Φf 0 0)
      let aNext : Fin 1 → ℝ := fun _ ↦ 1
      let E := directRomPredictedField G Φf dt η aCurr
      IsDiscreteOrthonormal G Φf ∧
      IsDirectRomLinearStep G Φf dt ε η aCurr aNext ∧
      velMoment G (fpCollisionMatrix G E *ᵥ (Φf *ᵥ aNext)) = 0 ∧
      velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext) ≠ 0 ∧
      directRomRho G Φf aNext ≠ directRomPredictedRho G Φf dt aCurr ∧
      |directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0| = C / ε := by
  dsimp only
  set Φf := singleCellBasis G
  set α := reducedAdvectionMatrix G Φf 0 0
  set dt := (2 * (1 + |α|))⁻¹
  set κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
  have hden_pos : 0 < 2 * (1 + |α|) := by positivity
  have hdt_pos : 0 < dt := inv_pos.mpr hden_pos
  have hadv_lt : dt * α < 1 := by
    have hle1 : α ≤ |α| := le_abs_self α
    have hle2 : dt * α ≤ dt * (1 + |α|) := mul_le_mul_of_nonneg_left (by linarith) hdt_pos.le
    have hhalf : dt * (1 + |α|) = 1 / 2 := by
      dsimp only [dt]
      have h1 : 0 < 1 + |α| := by positivity
      field_simp [h1.ne']
    linarith
  have hm0 : 0 < Real.sqrt (G.dv / G.dx) := Real.sqrt_pos.mpr (div_pos G.dv_pos G.dx_pos)
  have hκ_pos : 0 < κ := div_pos (inv_pos.mpr (alphaInterface_pos G 1)) (sq_pos_of_pos G.dv_pos)
  refine ⟨hdt_pos, mul_pos (mul_pos hdt_pos hm0) hκ_pos, fun {ε} hε ↦ ?_⟩
  have hstep := singleCellBasis_linear_step_of_eq G hnv hdt_pos hε hadv_lt.ne
  have hfacts := singleCellBasis_mismatch_facts G hnv hdt_pos hε _ hstep
  exact ⟨singleCellBasis_isOrthonormal G, hstep, hfacts⟩

private lemma paperTestGrid_nv : paperTestGrid.nv = 128 := rfl
private lemma paperTestGrid_vmin : paperTestGrid.vmin = -12 := rfl

private lemma paperTestGrid_dx : paperTestGrid.dx = 1 / 128 := by
  rw [PhaseSpaceGrid.dx_def]
  change (1 - 0 : ℝ) / ((128 : ℕ) : ℝ) = 1 / 128
  norm_num

private lemma paperTestGrid_dv : paperTestGrid.dv = 3 / 16 := by
  rw [PhaseSpaceGrid.dv_def]
  change (12 - (-12) : ℝ) / ((128 : ℕ) : ℝ) = 3 / 16
  norm_num

private lemma paperTestGrid_vNode_zero : paperTestGrid.vNode 0 = -381 / 32 := by
  rw [PhaseSpaceGrid.vNode_apply, Fin.val_zero, paperTestGrid_vmin, paperTestGrid_dv]
  norm_num

private lemma paperTestGrid_alphaInterface_one :
    alphaInterface paperTestGrid 1 = Real.exp (-567 / 512) := by
  rw [alphaInterface_apply, paperTestGrid_dv, paperTestGrid_vmin]
  congr 1
  norm_num

private lemma paperTestGrid_reducedAdvection_singleCellBasis :
    reducedAdvectionMatrix paperTestGrid (singleCellBasis paperTestGrid) 0 0 = 1524 := by
  rw [reducedAdvectionMatrix_apply, xvInner_apply, dotProduct, Fintype.sum_prod_type,
    sum_singleCellBasis_mul, upwindMatrix_mulVec_apply]
  have hsub_ne : (0 : Fin paperTestGrid.nx) - 1 ≠ 0 := by decide
  have hadd_ne : (0 : Fin paperTestGrid.nx) + 1 ≠ 0 := by decide
  have hsub0 : singleCellBasis paperTestGrid (0 - 1, 0) 0 = 0 := by
    rw [singleCellBasis_apply, ite_eq_right (fun h ↦ hsub_ne h.1)]
  have hadd0 : singleCellBasis paperTestGrid (0 + 1, 0) 0 = 0 := by
    rw [singleCellBasis_apply, ite_eq_right (fun h ↦ hadd_ne h.1)]
  have h00 : singleCellBasis paperTestGrid (0, 0) 0 =
      (Real.sqrt (paperTestGrid.dx * paperTestGrid.dv))⁻¹ := by simp
  rw [hsub0, hadd0, h00, vPos_apply, vNeg_apply, paperTestGrid_vNode_zero]
  have hpos : 0 < paperTestGrid.dx * paperTestGrid.dv :=
    mul_pos paperTestGrid.dx_pos paperTestGrid.dv_pos
  have hfac :
      (paperTestGrid.dx * paperTestGrid.dv) *
          ((Real.sqrt (paperTestGrid.dx * paperTestGrid.dv))⁻¹ *
            ((max (-381 / 32 : ℝ) 0 * ((Real.sqrt (paperTestGrid.dx * paperTestGrid.dv))⁻¹ - 0) -
              max (-(-381 / 32 : ℝ)) 0 *
                (0 - (Real.sqrt (paperTestGrid.dx * paperTestGrid.dv))⁻¹)) /
              paperTestGrid.dx)) =
        ((paperTestGrid.dx * paperTestGrid.dv) *
            ((Real.sqrt (paperTestGrid.dx * paperTestGrid.dv))⁻¹) ^ 2) *
          ((max (-381 / 32 : ℝ) 0 + max (-(-381 / 32 : ℝ)) 0) / paperTestGrid.dx) := by ring
  rw [hfac, inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', one_mul, paperTestGrid_dx]
  norm_num

/-- Concrete benchmark witness on `paperTestGrid` ($N_x = N_v = 128$) at $\Delta t = 10^{-4}$
and arbitrary $\varepsilon > 0$ ( and ):
the predicted--recovered density discrepancy satisfies
$|\rho^{n+1}_0 - \widehat{\rho}^{\,n+1}_0| = C / \varepsilon$ with an explicit positive constant
$C$ independent of $\varepsilon$. -/
theorem directRom_density_mismatch_paperTestGrid_witness {ε : ℝ} (hε : 0 < ε) :
    let G := paperTestGrid
    let Φf := singleCellBasis G
    let dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let η : Fin G.nx → ℝ := 0
    let κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
    let aCurr : Fin 1 → ℝ := fun _ ↦ (1 + (dt / ε) * κ) / (1 - dt * 1524)
    let aNext : Fin 1 → ℝ := fun _ ↦ 1
    let E := directRomPredictedField G Φf dt η aCurr
    let C := (16 / 5625 : ℝ) * Real.sqrt 24 * Real.exp (567 / 512)
    0 < C ∧
      IsDiscreteOrthonormal G Φf ∧
      IsDirectRomLinearStep G Φf dt ε η aCurr aNext ∧
      velMoment G (fpCollisionMatrix G E *ᵥ (Φf *ᵥ aNext)) = 0 ∧
      velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext) ≠ 0 ∧
      directRomRho G Φf aNext ≠ directRomPredictedRho G Φf dt aCurr ∧
      |directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0| = C / ε := by
  dsimp only
  have hnv : 2 ≤ paperTestGrid.nv := by rw [paperTestGrid_nv]; norm_num
  have hdt : (0 : ℝ) < (10 : ℝ) ^ (-4 : ℤ) := by norm_num
  have hadv : (10 : ℝ) ^ (-4 : ℤ) *
      reducedAdvectionMatrix paperTestGrid (singleCellBasis paperTestGrid) 0 0 ≠ 1 := by
    rw [paperTestGrid_reducedAdvection_singleCellBasis]
    norm_num
  have hstep := singleCellBasis_linear_step_of_eq paperTestGrid hnv hdt hε hadv
  have hfacts := singleCellBasis_mismatch_facts paperTestGrid hnv hdt hε _ hstep
  dsimp only at hstep hfacts
  rw [paperTestGrid_reducedAdvection_singleCellBasis] at hstep hfacts
  have hC_eq :
      (10 : ℝ) ^ (-4 : ℤ) * Real.sqrt (paperTestGrid.dv / paperTestGrid.dx) *
          ((alphaInterface paperTestGrid 1)⁻¹ / paperTestGrid.dv ^ 2) =
        (16 / 5625 : ℝ) * Real.sqrt 24 * Real.exp (567 / 512) := by
    rw [paperTestGrid_dx, paperTestGrid_dv, paperTestGrid_alphaInterface_one, ← Real.exp_neg]
    norm_num
    ring
  rw [hC_eq] at hfacts
  have hC_pos : 0 < (16 / 5625 : ℝ) * Real.sqrt 24 * Real.exp (567 / 512) := by positivity
  exact ⟨hC_pos, singleCellBasis_isOrthonormal paperTestGrid, hstep, hfacts⟩

/-- Companion fixed-initial-state witness on `paperTestGrid` at $\Delta t = 10^{-4}$: holding
$a_{\mathrm{curr}} \equiv 1$ independent of $\varepsilon$ still produces a non-vanishing $O(1)$
predicted--recovered density discrepancy bounded away from zero for all $0 < \varepsilon \le
\Delta t\,\kappa$, in contrast to the $O(\varepsilon)$ micro coupling of `microRom_density_eq`.
-/
theorem directRom_fixed_init_stiff_discrepancy_witness {ε : ℝ} (hε : 0 < ε) :
    let G := paperTestGrid
    let Φf := singleCellBasis G
    let dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let η : Fin G.nx → ℝ := 0
    let κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
    let aCurr : Fin 1 → ℝ := fun _ ↦ 1
    let aNext : Fin 1 → ℝ := fun _ ↦ (1 - dt * 1524) / (1 + (dt / ε) * κ)
    let m₀ := Real.sqrt 24
    IsDirectRomLinearStep G Φf dt ε η aCurr aNext ∧
      directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0 =
        -((dt * m₀ * κ * (1 - dt * 1524)) / (ε + dt * κ)) ∧
      (ε ≤ dt * κ →
        (m₀ * (1 - dt * 1524)) / 2 ≤
          |directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0|) := by
  dsimp only
  set G := paperTestGrid
  set Φf := singleCellBasis G
  set dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  set κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
  set aCurr : Fin 1 → ℝ := fun _ ↦ 1
  set aNext : Fin 1 → ℝ := fun _ ↦ (1 - dt * 1524) / (1 + (dt / ε) * κ)
  set E := directRomPredictedField G Φf dt 0 aCurr
  have hnv : 2 ≤ G.nv := by rw [paperTestGrid_nv]; norm_num
  have hdt : 0 < dt := by norm_num [dt]
  have hκ_pos : 0 < κ := div_pos (inv_pos.mpr (alphaInterface_pos G 1)) (sq_pos_of_pos G.dv_pos)
  have hden_pos : 0 < 1 + (dt / ε) * κ := by positivity
  have hE0 : E 0 = 0 := singleCellBasis_predictedField_zero G dt aCurr
  have hbeta0 : betaFactor G (E 0) = 1 := by rw [hE0, betaFactor_apply, mul_zero, Real.exp_zero]
  have hLr : reducedCollisionMatrix G Φf E 0 0 = -κ := by
    rw [reducedCollisionMatrix_singleCellBasis G hnv E, hbeta0, inv_one, one_mul]
  have hstep : IsDirectRomLinearStep G Φf dt ε 0 aCurr aNext := by
    rw [isDirectRomLinearStep_iff]
    intro i
    rw [Subsingleton.elim i 0]
    have hAdvVec : (reducedAdvectionMatrix G Φf *ᵥ aCurr) 0 = 1524 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      change reducedAdvectionMatrix paperTestGrid (singleCellBasis paperTestGrid) 0 0 * 1 = 1524
      rw [paperTestGrid_reducedAdvection_singleCellBasis, mul_one]
    have hColVec : (reducedCollisionMatrix G Φf E *ᵥ aNext) 0 = -κ * aNext 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hLr]
    change (aNext 0 - aCurr 0) / dt + (reducedAdvectionMatrix G Φf *ᵥ aCurr) 0 =
      ε⁻¹ * (reducedCollisionMatrix G Φf E *ᵥ aNext) 0
    rw [hAdvVec, hColVec]
    dsimp only [aCurr, aNext]
    field_simp [hdt.ne', hε.ne', hden_pos.ne']
    ring
  have hm0_eq : Real.sqrt (G.dv / G.dx) = Real.sqrt 24 := by
    rw [paperTestGrid_dx, paperTestGrid_dv]
    norm_num
  have hmom_val :
      (velMomentMat G Φf *ᵥ (reducedCollisionMatrix G Φf E *ᵥ aNext)) 0 =
        -(Real.sqrt 24 * κ * ((1 - dt * 1524) / (1 + (dt / ε) * κ))) := by
    rw [velMomentMat_reducedCollisionMatrix_singleCellBasis G hnv E aNext, hbeta0, inv_one, one_mul,
      hm0_eq]
  have hdiff :
      directRomRho G Φf aNext 0 - directRomPredictedRho G Φf dt aCurr 0 =
        -((dt * Real.sqrt 24 * κ * (1 - dt * 1524)) / (ε + dt * κ)) := by
    have hsub := congr_fun (directRomRho_sub_predictedRho_linear_eq hstep hdt.ne') 0
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmom_val] at hsub
    rw [hsub]
    field_simp [hε.ne', hden_pos.ne']
  refine ⟨hstep, hdiff, fun hle ↦ ?_⟩
  rw [hdiff, abs_neg]
  have hnum_nonneg : 0 ≤ dt * Real.sqrt 24 * κ * (1 - dt * 1524) := by
    have hm_nonneg : 0 ≤ Real.sqrt 24 := Real.sqrt_nonneg _
    have hc_nonneg : 0 ≤ 1 - dt * 1524 := by norm_num [dt]
    positivity
  have hden2 : 0 < ε + dt * κ := by linarith
  rw [abs_of_nonneg (div_nonneg hnum_nonneg hden2.le)]
  have hle2 : ε + dt * κ ≤ 2 * (dt * κ) := by linarith
  have hdiv_le :
      (dt * Real.sqrt 24 * κ * (1 - dt * 1524)) / (2 * (dt * κ)) ≤
        (dt * Real.sqrt 24 * κ * (1 - dt * 1524)) / (ε + dt * κ) :=
    div_le_div_of_nonneg_left hnum_nonneg hden2 hle2
  have heq_half :
      (dt * Real.sqrt 24 * κ * (1 - dt * 1524)) / (2 * (dt * κ)) =
        (Real.sqrt 24 * (1 - dt * 1524)) / 2 := by
    field_simp [hdt.ne', hκ_pos.ne']
  linarith

/-- Concrete multi-step trajectory witness for the original kinetic IMEX FOM on `paperTestGrid`
($N_x = N_v = 128$, $\Delta t = 10^{-4}$, $\varepsilon = 10^{-2}$, $\eta \equiv 1$): starting
from a strictly positive non-uniform initial distribution, the uniquely determined trajectory
`IsKineticFomTrajectory` has strictly positive initial density, nontrivial evolution
`ρ 1 ≠ ρ 0`, and exact discrete mass conservation across all time levels. -/
theorem paperTestGrid_kineticFomTrajectory_witness :
    let G := paperTestGrid
    let dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let ε : ℝ := (10 : ℝ) ^ (-2 : ℤ)
    let η : Fin G.nx → ℝ := fun _ ↦ 1
    let f0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ if pq.1 = 0 ∧ pq.2 = 0 then 2 else 1
    ∃ f ρ E,
      f 0 = f0 ∧
        IsKineticFomTrajectory G dt ε η f ρ E ∧
        (∀ p : Fin G.nx, 0 < ρ 0 p) ∧
        ρ 1 ≠ ρ 0 ∧
        ∀ n : ℕ, G.dx * ∑ p : Fin G.nx, ρ n p = G.dx * ∑ p : Fin G.nx, ρ 0 p := by
  dsimp only
  set G := paperTestGrid
  set dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  set ε : ℝ := (10 : ℝ) ^ (-2 : ℤ)
  set η : Fin G.nx → ℝ := fun _ ↦ 1
  set f0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ if pq.1 = 0 ∧ pq.2 = 0 then 2 else 1
  have hdt : 0 < dt := by norm_num [dt]
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨⟨f, ρ, E⟩, ⟨hf0, htraj⟩, _⟩ := existsUnique_kineticFomTrajectory G hdt hε η f0
  dsimp only at hf0 htraj
  have hρ0_pos : ∀ p : Fin G.nx, 0 < ρ 0 p := fun p ↦ by
    rw [htraj.1, hf0, velMoment_apply]
    refine mul_pos G.dv_pos (Finset.sum_pos (fun q _ ↦ ?_) Finset.univ_nonempty)
    dsimp only [f0]
    split_ifs <;> norm_num
  have hρ1_ne : ρ 1 ≠ ρ 0 := by
    intro hρ_eq
    have hstep0 := isKineticFom_density_eq (htraj.2.2 0) hdt.ne'
    rw [← htraj.1, hf0, Nat.zero_add, hρ_eq] at hstep0
    have h0 := congr_fun hstep0 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hflux0 : velMoment G (upwindMatrix G *ᵥ f0) 0 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hdt.ne'
    have hsub_ne : (0 : Fin G.nx) - 1 ≠ 0 := by decide
    have hadd_ne : (0 : Fin G.nx) + 1 ≠ 0 := by decide
    have hsum_single :
        ∑ q : Fin G.nv, (upwindMatrix G *ᵥ f0) (0, q) = (upwindMatrix G *ᵥ f0) (0, 0) := by
      refine Finset.sum_eq_single (0 : Fin G.nv) (fun q _ hq ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [upwindMatrix_mulVec_apply]
      have h1 : f0 (0, q) = 1 := by simp [f0, hq]
      have h2 : f0 (0 - 1, q) = 1 := by simp [f0, hq]
      have h3 : f0 (0 + 1, q) = 1 := by simp [f0, hq]
      rw [h1, h2, h3]
      ring
    have hup00 : (upwindMatrix G *ᵥ f0) (0, 0) = 1524 := by
      rw [upwindMatrix_mulVec_apply]
      have h1 : f0 (0, 0) = 2 := by simp [f0]
      have h2 : f0 (0 - 1, 0) = 1 := by simp only [f0, hsub_ne, false_and, ↓reduceIte]
      have h3 : f0 (0 + 1, 0) = 1 := by simp only [f0, hadd_ne, false_and, ↓reduceIte]
      rw [h1, h2, h3, vPos_apply, vNeg_apply, paperTestGrid_vNode_zero, paperTestGrid_dx]
      norm_num
    rw [velMoment_apply, hsum_single, hup00, paperTestGrid_dv] at hflux0
    norm_num at hflux0
  exact ⟨f, ρ, E, hf0, htraj, hρ0_pos, hρ1_ne,
    isKineticFomTrajectory_mass_conservation htraj hdt.ne'⟩

private lemma singleCellBasis_field_zero (G : PhaseSpaceGrid) (af : Fin 1 → ℝ) :
    directRomField G (singleCellBasis G) 0 af 0 = 0 := by
  rw [directRomField_apply, sub_zero, directRomRho_def]
  have hsupp :
      velMomentMat G (singleCellBasis G) *ᵥ af =
        fun p : Fin G.nx ↦ if p.val = 0 then Real.sqrt (G.dv / G.dx) * af 0 else 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, velMomentMat_singleCellBasis_apply]
    split_ifs <;> simp
  rw [hsupp]
  exact discretePoisson_supported_zero_apply_zero G _

/-- Concrete multi-step trajectory witness for both the linearized and nonlinear Direct-ROM schemes
on `paperTestGrid` ($N_x = N_v = 128$, $\Delta t = 10^{-4}$, $\eta \equiv 0$, arbitrary
$\varepsilon > 0$): with `Φf := singleCellBasis G` and `f0 := fun pq ↦ Φf pq 0`, the geometric
mode trajectory $a_n = q^n$ with $0 < q < 1$ simultaneously satisfies
`IsDirectRomLinearTrajectory` and `IsDirectRomNonlinearTrajectory` with strictly nonzero,
strictly evolving coefficients at every step. -/
theorem paperTestGrid_directRom_trajectory_witness {ε : ℝ} (hε : 0 < ε) :
    let G := paperTestGrid
    let Φf := singleCellBasis G
    let dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let η : Fin G.nx → ℝ := 0
    let f0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Φf pq 0
    let κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
    let q := (1 - dt * 1524) / (1 + (dt / ε) * κ)
    let a : ℕ → Fin 1 → ℝ := fun n _ ↦ q ^ n
    let ρ : ℕ → Fin G.nx → ℝ := fun n ↦ directRomRho G Φf (a n)
    let E : ℕ → Fin G.nx → ℝ := fun n ↦ directRomField G Φf η (a n)
    IsDiscreteOrthonormal G Φf ∧
      IsDirectRomLinearTrajectory G Φf dt ε η f0 a ρ E ∧
      IsDirectRomNonlinearTrajectory G Φf dt ε η f0 a ρ E ∧
      (∀ n : ℕ, a n ≠ 0) ∧
      ∀ n : ℕ, a (n + 1) ≠ a n := by
  dsimp only
  set G := paperTestGrid
  set Φf := singleCellBasis G
  set dt : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  set η : Fin G.nx → ℝ := 0
  set f0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Φf pq 0
  set κ := (alphaInterface G 1)⁻¹ / G.dv ^ 2
  set q := (1 - dt * 1524) / (1 + (dt / ε) * κ)
  let a : ℕ → Fin 1 → ℝ := fun n _ ↦ q ^ n
  let ρ : ℕ → Fin G.nx → ℝ := fun n ↦ directRomRho G Φf (a n)
  let E : ℕ → Fin G.nx → ℝ := fun n ↦ directRomField G Φf η (a n)
  have hnv : 2 ≤ G.nv := by rw [paperTestGrid_nv]; norm_num
  have hdt : 0 < dt := by norm_num [dt]
  have hκ_pos : 0 < κ := div_pos (inv_pos.mpr (alphaInterface_pos G 1)) (sq_pos_of_pos G.dv_pos)
  have hnum_pos : 0 < 1 - dt * 1524 := by norm_num [dt]
  have hden_pos : 0 < 1 + (dt / ε) * κ := by positivity
  have hq_pos : 0 < q := div_pos hnum_pos hden_pos
  have hq_lt : q < 1 := (div_lt_one hden_pos).mpr (by
    have h1 : 0 < (dt / ε) * κ := by positivity
    have h2 : 0 < dt * 1524 := by norm_num [dt]
    linarith)
  have ha0 : a 0 = directRomInitCoeff G Φf f0 := by
    ext i
    rw [Subsingleton.elim i 0, directRomInitCoeff_eq_xvInner]
    have horth := (isDiscreteOrthonormal_iff_xvInner G Φf).mp (singleCellBasis_isOrthonormal G) 0 0
    simp only [↓reduceIte] at horth
    change q ^ 0 = xvInner G (fun pq ↦ Φf pq 0) (fun pq ↦ Φf pq 0)
    rw [pow_zero, horth]
  have hstep_of_E0 : ∀ (n : ℕ) (E' : Fin G.nx → ℝ), E' 0 = 0 →
      ∀ i : Fin 1, (a (n + 1) i - a n i) / dt + (reducedAdvectionMatrix G Φf *ᵥ a n) i =
        ε⁻¹ * (reducedCollisionMatrix G Φf E' *ᵥ a (n + 1)) i := by
    intro n E' hE' i
    rw [Subsingleton.elim i 0]
    have hbeta0 : betaFactor G (E' 0) = 1 := by
      rw [hE', betaFactor_apply, mul_zero, Real.exp_zero]
    have hLr : reducedCollisionMatrix G Φf E' 0 0 = -κ := by
      rw [reducedCollisionMatrix_singleCellBasis G hnv E', hbeta0, inv_one, one_mul]
    have hAdvVec : (reducedAdvectionMatrix G Φf *ᵥ a n) 0 = 1524 * q ^ n := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      change reducedAdvectionMatrix paperTestGrid (singleCellBasis paperTestGrid) 0 0 * q ^ n = _
      rw [paperTestGrid_reducedAdvection_singleCellBasis]
    have hColVec : (reducedCollisionMatrix G Φf E' *ᵥ a (n + 1)) 0 = -κ * (q ^ n * q) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hLr]
      change -κ * q ^ (n + 1) = -κ * (q ^ n * q)
      rw [pow_succ]
    change (q ^ (n + 1) - q ^ n) / dt + (reducedAdvectionMatrix G Φf *ᵥ a n) 0 =
      ε⁻¹ * (reducedCollisionMatrix G Φf E' *ᵥ a (n + 1)) 0
    rw [hAdvVec, hColVec, pow_succ]
    dsimp only [q]
    field_simp [hdt.ne', hε.ne', hden_pos.ne']
    ring
  have hlin : IsDirectRomLinearTrajectory G Φf dt ε η f0 a ρ E :=
    ⟨ha0, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦
      hstep_of_E0 n _ (singleCellBasis_predictedField_zero G dt (a n))⟩
  have hnonlin : IsDirectRomNonlinearTrajectory G Φf dt ε η f0 a ρ E :=
    ⟨ha0, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦
      hstep_of_E0 n _ (singleCellBasis_field_zero G (a (n + 1)))⟩
  have ha_ne : ∀ n : ℕ, a n ≠ 0 := fun n h0 ↦
    (pow_pos hq_pos n).ne' (congrFun h0 0)
  have ha_step_ne : ∀ n : ℕ, a (n + 1) ≠ a n := fun n heq ↦ by
    have h0 : q ^ (n + 1) = q ^ n := congrFun heq 0
    have hlt : q ^ (n + 1) < q ^ n := by
      rw [pow_succ]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hq_lt (pow_pos hq_pos n)
    exact hlt.ne h0
  exact ⟨singleCellBasis_isOrthonormal G, hlin, hnonlin, ha_ne, ha_step_ne⟩

end Witnesses

end Papers.arxiv_2610_25569
