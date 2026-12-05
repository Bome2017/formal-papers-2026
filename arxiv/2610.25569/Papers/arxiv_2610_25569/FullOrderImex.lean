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

/-!
# Full-Order IMEX Micro--Macro Scheme, Block Decoupling, and Unconditional Solvability

Formalization of Appendix A of Shiheng Zhang and Jingwei Hu,
*A Reduced-Order Model for the High-Field Vlasov--Poisson--Fokker--Planck System Based on a
Micro--Macro Decomposition* (`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Full-order IMEX micro--macro scheme**:
  `IsFomImexMicroEq`, `isFomImexMicroEq_iff`, `IsFomImexMacroEq`,
  `isFomImexMacroEq_iff`, `IsFomImexStep`, `isFomImexStep_iff`,
  `IsFomImexInitial`, `isFomImexInitial_iff`, `IsFomImexTrajectory`,
  `isFomImexTrajectory_iff`, `isFomImexTrajectory_field_eq`,
  `isFomImexTrajectory_of_initial_steps`.
- **Spatial block-diagonal decoupling**:
  `fomCellCollisionMat`, `fomCellCollisionMat_def`, `fomCellCollisionMat_apply`,
  `fomCellImplicitMat`, `fomCellImplicitMat_def`, `fomCellImplicitMat_apply`,
  `fomImplicitMat`, `fomImplicitMat_def`, `fomImplicitMat_apply`,
  `fpCollisionMatrix_mulVec_eq_fomCellCollisionMat`, `fomImplicitMat_mulVec_block`,
  `fomImplicitMat_eq_blockDiagonal`, `isFomImexMicroEq_iff_linear_system`,
  `isFomImexMicroEq_iff_cell_linear_system`.
- **Weighted dissipativity and unconditional solvability**:
  `sum_div_mul_fpFluxDiff_cell_eq`,
  `sum_div_sampledMaxwellian_mul_fpCollisionMatrix_eq`,
  `sum_div_sampledMaxwellian_mul_fpCollisionMatrix_nonpos`,
  `sum_div_unitMaxwellian_mul_fomCellCollisionMat_eq`,
  `sum_div_unitMaxwellian_mul_fomCellCollisionMat_nonpos`,
  `fomCellImplicitMat_mulVec_eq_zero`, `ker_fomCellImplicitMat_eq_bot`,
  `isUnit_fomCellImplicitMat`, `fomImplicitMat_mulVec_eq_zero`,
  `ker_fomImplicitMat_eq_bot`, `isUnit_fomImplicitMat`,
  `existsUnique_fomImexStep`, `existsUnique_fomImexTrajectory`.
- **Mass conservation, high-field limit, and witness**:
  `fomImexMacroEq_mass_conservation`, `fomImex_mass_conservation`,
  `fomImexTrajectory_mass_conservation`, `tendsto_fomImexMacroEq_highFieldLimit`,
  `discretePoisson_single_zero_ne_zero`, `paperTestGrid_fomImexStep_witness`.

## Source correspondence

- `main_final.tex`:
  - Appendix A (, lines 915–938):
    - , , and
       via `IsFomImexMicroEq`, `IsFomImexMacroEq`,
      `IsFomImexStep`, `IsFomImexInitial`, and `IsFomImexTrajectory`.
    - Spatial block-diagonal decoupling into $N_x$ independent $N_v \times N_v$ linear systems
      (lines 936–937) via `fomCellCollisionMat`, `fomCellImplicitMat`,
      `fomImplicitMat`, `fomImplicitMat_eq_blockDiagonal`, and
      `isFomImexMicroEq_iff_cell_linear_system`.
    - Weighted dissipativity, unconditional invertibility, unique solvability, discrete mass
      conservation, and formal high-field limit via
      `sum_div_sampledMaxwellian_mul_fpCollisionMatrix_nonpos`,
      `isUnit_fomCellImplicitMat`, `isUnit_fomImplicitMat`,
      `existsUnique_fomImexStep`, `fomImex_mass_conservation`,
      `fomImexTrajectory_mass_conservation`, and `tendsto_fomImexMacroEq_highFieldLimit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix
open Filter
open scoped Topology

/-! ### 1. Full-Order IMEX Micro--Macro Scheme -/

section FomImexScheme

/-- Full-order IMEX microscopic update equation (`eq:fom_micro_struct_new`). -/
def IsFomImexMicroEq (G : PhaseSpaceGrid) (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ)
    (gCurr gNext : Fin G.nx × Fin G.nv → ℝ) : Prop :=
  ∀ pq : Fin G.nx × Fin G.nv,
    (gNext pq - gCurr pq) / dt + (upwindMatrix G *ᵥ gCurr) pq -
      cellMul (dRhoMaxwellianGrid G ECurr) (velMoment G (upwindMatrix G *ᵥ gCurr)) pq -
      cellMul (dEMaxwellianGrid G ρCurr ECurr)
        (discretePoisson G (velMoment G (upwindMatrix G *ᵥ gCurr))) pq +
      ε⁻¹ * ((upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) pq -
        cellMul (dRhoMaxwellianGrid G ECurr)
          (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) pq -
        cellMul (dEMaxwellianGrid G ρCurr ECurr)
          (discretePoisson G
            (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))) pq) =
      ε⁻¹ * (fpCollisionMatrix G ECurr *ᵥ gNext) pq

/-- Equivalence characterization for `IsFomImexMicroEq`. -/
theorem isFomImexMicroEq_iff (G : PhaseSpaceGrid) (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ)
    (gCurr gNext : Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexMicroEq G dt ε ρCurr ECurr gCurr gNext ↔
      ∀ pq : Fin G.nx × Fin G.nv,
        (gNext pq - gCurr pq) / dt + (upwindMatrix G *ᵥ gCurr) pq -
          cellMul (dRhoMaxwellianGrid G ECurr) (velMoment G (upwindMatrix G *ᵥ gCurr)) pq -
          cellMul (dEMaxwellianGrid G ρCurr ECurr)
            (discretePoisson G (velMoment G (upwindMatrix G *ᵥ gCurr))) pq +
          ε⁻¹ * ((upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) pq -
            cellMul (dRhoMaxwellianGrid G ECurr)
              (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) pq -
            cellMul (dEMaxwellianGrid G ρCurr ECurr)
              (discretePoisson G
                (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))) pq) =
          ε⁻¹ * (fpCollisionMatrix G ECurr *ᵥ gNext) pq := Iff.rfl

/-- Full-order IMEX macroscopic density update equation (`eq:fom_macro_struct_new`). -/
def IsFomImexMacroEq (G : PhaseSpaceGrid) (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ)
    (gNext : Fin G.nx × Fin G.nv → ℝ) : Prop :=
  ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
    velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
    ε * velMoment G (upwindMatrix G *ᵥ gNext) p = 0

/-- Equivalence characterization for `IsFomImexMacroEq`. -/
theorem isFomImexMacroEq_iff (G : PhaseSpaceGrid) (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ)
    (gNext : Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexMacroEq G dt ε ρCurr ECurr ρNext gNext ↔
      ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
        velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
        ε * velMoment G (upwindMatrix G *ᵥ gNext) p = 0 := Iff.rfl

/-- One time step of the full-order IMEX micro--macro scheme (`eq:fom_imex_struct_new`). -/
def IsFomImexStep (G : PhaseSpaceGrid) (dt ε : ℝ) (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ)
    (gCurr gNext : Fin G.nx × Fin G.nv → ℝ) : Prop :=
  IsFomImexMicroEq G dt ε ρCurr ECurr gCurr gNext ∧
    IsFomImexMacroEq G dt ε ρCurr ECurr ρNext gNext ∧
    ENext = discretePoisson G (ρNext - η)

/-- Equivalence characterization for `IsFomImexStep`. -/
@[simp, grind =]
theorem isFomImexStep_iff (G : PhaseSpaceGrid) (dt ε : ℝ)
    (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (gCurr gNext : Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexStep G dt ε η ρCurr ECurr ρNext ENext gCurr gNext ↔
      IsFomImexMicroEq G dt ε ρCurr ECurr gCurr gNext ∧
        IsFomImexMacroEq G dt ε ρCurr ECurr ρNext gNext ∧
        ENext = discretePoisson G (ρNext - η) := Iff.rfl

/-- Initial condition for the full-order IMEX micro--macro scheme from an initial phase-space
distribution $\mathbf{f}^0$: $\boldsymbol{\rho}^0 = \langle \mathbf{f}^0 \rangle_{\Delta v}$,
$\mathbf{E}^0 = \mathcal{P}(\boldsymbol{\rho}^0 - \boldsymbol{\eta})$, and
$\mathbf{g}^0 = (\mathbf{f}^0 - \mathbf{M}^0)/\varepsilon$. -/
def IsFomImexInitial (G : PhaseSpaceGrid) (ε : ℝ) (η : Fin G.nx → ℝ)
    (f0 : Fin G.nx × Fin G.nv → ℝ) (ρ0 E0 : Fin G.nx → ℝ)
    (g0 : Fin G.nx × Fin G.nv → ℝ) : Prop :=
  ρ0 = velMoment G f0 ∧
    E0 = discretePoisson G (ρ0 - η) ∧
    g0 = fun pq ↦ (f0 pq - sampledMaxwellian G ρ0 E0 pq) / ε

/-- Equivalence characterization for `IsFomImexInitial`. -/
@[simp, grind =]
theorem isFomImexInitial_iff (G : PhaseSpaceGrid) (ε : ℝ) (η : Fin G.nx → ℝ)
    (f0 : Fin G.nx × Fin G.nv → ℝ) (ρ0 E0 : Fin G.nx → ℝ)
    (g0 : Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexInitial G ε η f0 ρ0 E0 g0 ↔
      ρ0 = velMoment G f0 ∧ E0 = discretePoisson G (ρ0 - η) ∧
        g0 = fun pq ↦ (f0 pq - sampledMaxwellian G ρ0 E0 pq) / ε := Iff.rfl

/-- Full time-stepping trajectory predicate for the full-order IMEX micro--macro scheme. -/
def IsFomImexTrajectory (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (ρ E : ℕ → Fin G.nx → ℝ) (g : ℕ → Fin G.nx × Fin G.nv → ℝ) : Prop :=
  E 0 = discretePoisson G (ρ 0 - η) ∧ ∀ n : ℕ,
    IsFomImexStep G dt ε η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (g n) (g (n + 1))

/-- Equivalence characterization for `IsFomImexTrajectory`. -/
@[simp, grind =]
theorem isFomImexTrajectory_iff (G : PhaseSpaceGrid) (dt ε : ℝ) (η : Fin G.nx → ℝ)
    (ρ E : ℕ → Fin G.nx → ℝ) (g : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexTrajectory G dt ε η ρ E g ↔
      E 0 = discretePoisson G (ρ 0 - η) ∧ ∀ n : ℕ,
        IsFomImexStep G dt ε η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (g n) (g (n + 1)) := Iff.rfl

/-- Every time level of `IsFomImexTrajectory` satisfies the discrete Poisson relation. -/
theorem isFomImexTrajectory_field_eq (G : PhaseSpaceGrid) {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {ρ E : ℕ → Fin G.nx → ℝ} {g : ℕ → Fin G.nx × Fin G.nv → ℝ}
    (htraj : IsFomImexTrajectory G dt ε η ρ E g) (n : ℕ) :
    E n = discretePoisson G (ρ n - η) := by
  cases n with | zero => exact htraj.1 | succ k => exact (htraj.2 k).2.2

/-- A trajectory initialized by `IsFomImexInitial` and advancing by `IsFomImexStep`
satisfies `IsFomImexTrajectory`. -/
theorem isFomImexTrajectory_of_initial_steps (G : PhaseSpaceGrid) {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {f0 : Fin G.nx × Fin G.nv → ℝ} {ρ E : ℕ → Fin G.nx → ℝ}
    {g : ℕ → Fin G.nx × Fin G.nv → ℝ}
    (hinit : IsFomImexInitial G ε η f0 (ρ 0) (E 0) (g 0))
    (hsteps : ∀ n : ℕ,
      IsFomImexStep G dt ε η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (g n) (g (n + 1))) :
    IsFomImexTrajectory G dt ε η ρ E g :=
  ⟨hinit.2.1, hsteps⟩

end FomImexScheme

/-! ### 2. Spatial Block-Diagonal Decoupling and Weighted Dissipativity -/

section BlockDecouplingAndSolvability

/-- Cellwise velocity-space Fokker--Planck collision matrix
$\beta(E)\,V_1 + \beta(E)^{-1}\,V_2 \in \mathbb{R}^{N_v \times N_v}$ at scalar field value `E`. -/
noncomputable def fomCellCollisionMat (G : PhaseSpaceGrid) (E : ℝ) :
    Matrix (Fin G.nv) (Fin G.nv) ℝ :=
  betaFactor G E • velMat1 G + (betaFactor G E)⁻¹ • velMat2 G

/-- Definitional formula for `fomCellCollisionMat`. -/
theorem fomCellCollisionMat_def (G : PhaseSpaceGrid) (E : ℝ) :
    fomCellCollisionMat G E = betaFactor G E • velMat1 G + (betaFactor G E)⁻¹ • velMat2 G := rfl

/-- Entrywise evaluation formula for `fomCellCollisionMat`. -/
@[simp, grind =]
theorem fomCellCollisionMat_apply (G : PhaseSpaceGrid) (E : ℝ) (q q' : Fin G.nv) :
    fomCellCollisionMat G E q q' =
      betaFactor G E * velMat1 G q q' + (betaFactor G E)⁻¹ * velMat2 G q q' := rfl

/-- Cellwise implicit collision linear-system matrix
$I_{N_v} - \frac{\Delta t}{\varepsilon} (\beta(E)\,V_1 + \beta(E)^{-1}\,V_2)$. -/
noncomputable def fomCellImplicitMat (G : PhaseSpaceGrid) (dt ε E : ℝ) :
    Matrix (Fin G.nv) (Fin G.nv) ℝ :=
  1 - (dt / ε) • fomCellCollisionMat G E

/-- Definitional formula for `fomCellImplicitMat`. -/
theorem fomCellImplicitMat_def (G : PhaseSpaceGrid) (dt ε E : ℝ) :
    fomCellImplicitMat G dt ε E = 1 - (dt / ε) • fomCellCollisionMat G E := rfl

/-- Entrywise evaluation formula for `fomCellImplicitMat`. -/
@[simp, grind =]
theorem fomCellImplicitMat_apply (G : PhaseSpaceGrid) (dt ε E : ℝ) (q q' : Fin G.nv) :
    fomCellImplicitMat G dt ε E q q' =
      (if q = q' then 1 else 0) - (dt / ε) * fomCellCollisionMat G E q q' := by
  simp [fomCellImplicitMat_def, Matrix.one_apply]

/-- Global implicit collision matrix $I_N - \frac{\Delta t}{\varepsilon} L[\mathbf{E}]$. -/
noncomputable def fomImplicitMat (G : PhaseSpaceGrid) (dt ε : ℝ) (E : Fin G.nx → ℝ) :
    Matrix (Fin G.nx × Fin G.nv) (Fin G.nx × Fin G.nv) ℝ :=
  1 - (dt / ε) • fpCollisionMatrix G E

/-- Definitional formula for `fomImplicitMat`. -/
theorem fomImplicitMat_def (G : PhaseSpaceGrid) (dt ε : ℝ) (E : Fin G.nx → ℝ) :
    fomImplicitMat G dt ε E = 1 - (dt / ε) • fpCollisionMatrix G E := rfl

/-- Entrywise evaluation formula for `fomImplicitMat`. -/
@[simp, grind =]
theorem fomImplicitMat_apply (G : PhaseSpaceGrid) (dt ε : ℝ) (E : Fin G.nx → ℝ)
    (pq pq' : Fin G.nx × Fin G.nv) :
    fomImplicitMat G dt ε E pq pq' =
      (if pq = pq' then 1 else 0) - (dt / ε) * fpCollisionMatrix G E pq pq' := by
  simp [fomImplicitMat_def, Matrix.one_apply]

/-- Spatial cell action of `fpCollisionMatrix` via `fomCellCollisionMat`. -/
theorem fpCollisionMatrix_mulVec_eq_fomCellCollisionMat (G : PhaseSpaceGrid) (E : Fin G.nx → ℝ)
    (z : Fin G.nx × Fin G.nv → ℝ) (p : Fin G.nx) (q : Fin G.nv) :
    (fpCollisionMatrix G E *ᵥ z) (p, q) =
      (fomCellCollisionMat G (E p) *ᵥ (fun q' ↦ z (p, q'))) q := by
  rw [fpCollisionMatrix_mulVec_block, fomCellCollisionMat_def]

/-- Spatial cell decoupling of `fomImplicitMat *ᵥ z` via `fomCellImplicitMat`. -/
theorem fomImplicitMat_mulVec_block (G : PhaseSpaceGrid) (dt ε : ℝ) (E : Fin G.nx → ℝ)
    (z : Fin G.nx × Fin G.nv → ℝ) (p : Fin G.nx) (q : Fin G.nv) :
    (fomImplicitMat G dt ε E *ᵥ z) (p, q) =
      (fomCellImplicitMat G dt ε (E p) *ᵥ (fun q' ↦ z (p, q'))) q := by
  rw [fomImplicitMat_def, fomCellImplicitMat_def, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    fpCollisionMatrix_mulVec_eq_fomCellCollisionMat]

/-- Block-diagonal representation of `fomImplicitMat` after commuting the `(x, v)` index
factors. -/
theorem fomImplicitMat_eq_blockDiagonal (G : PhaseSpaceGrid) (dt ε : ℝ) (E : Fin G.nx → ℝ) :
    fomImplicitMat G dt ε E =
      Matrix.reindex (Equiv.prodComm (Fin G.nv) (Fin G.nx))
        (Equiv.prodComm (Fin G.nv) (Fin G.nx))
        (Matrix.blockDiagonal fun p : Fin G.nx ↦ fomCellImplicitMat G dt ε (E p)) := by
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp only [fomImplicitMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
    fomCellImplicitMat_apply, fpCollisionMatrix_apply]
  by_cases hp : p = p'
  · subst hp
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    simp [fomCellCollisionMat_apply]
  · have hpair : (p, q) ≠ (p', q') := fun h ↦ hp (congrArg Prod.fst h)
    simp [hp, hpair]

/-- Global linear-system form of `IsFomImexMicroEq` when `dt ≠ 0`. -/
theorem isFomImexMicroEq_iff_linear_system (G : PhaseSpaceGrid) {dt : ℝ} (hdt : dt ≠ 0)
    (ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (gCurr gNext : Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexMicroEq G dt ε ρCurr ECurr gCurr gNext ↔
      fomImplicitMat G dt ε ECurr *ᵥ gNext =
        fun pq ↦ gCurr pq - dt * ((upwindMatrix G *ᵥ gCurr) pq -
          cellMul (dRhoMaxwellianGrid G ECurr) (velMoment G (upwindMatrix G *ᵥ gCurr)) pq -
          cellMul (dEMaxwellianGrid G ρCurr ECurr)
            (discretePoisson G (velMoment G (upwindMatrix G *ᵥ gCurr))) pq +
          ε⁻¹ * ((upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) pq -
            cellMul (dRhoMaxwellianGrid G ECurr)
              (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) pq -
            cellMul (dEMaxwellianGrid G ρCurr ECurr)
              (discretePoisson G
                (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))) pq)) := by
  rw [isFomImexMicroEq_iff, funext_iff]
  refine forall_congr' fun pq ↦ ?_
  have hmul :
      (fomImplicitMat G dt ε ECurr *ᵥ gNext) pq =
        gNext pq - (dt / ε) * (fpCollisionMatrix G ECurr *ᵥ gNext) pq := by
    rw [fomImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set R : ℝ := (upwindMatrix G *ᵥ gCurr) pq -
    cellMul (dRhoMaxwellianGrid G ECurr) (velMoment G (upwindMatrix G *ᵥ gCurr)) pq -
    cellMul (dEMaxwellianGrid G ρCurr ECurr)
      (discretePoisson G (velMoment G (upwindMatrix G *ᵥ gCurr))) pq +
    ε⁻¹ * ((upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) pq -
      cellMul (dRhoMaxwellianGrid G ECurr)
        (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) pq -
      cellMul (dEMaxwellianGrid G ρCurr ECurr)
        (discretePoisson G
          (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))) pq)
  have h1 :
      (gNext pq - gCurr pq) / dt + (upwindMatrix G *ᵥ gCurr) pq -
          cellMul (dRhoMaxwellianGrid G ECurr) (velMoment G (upwindMatrix G *ᵥ gCurr)) pq -
          cellMul (dEMaxwellianGrid G ρCurr ECurr)
            (discretePoisson G (velMoment G (upwindMatrix G *ᵥ gCurr))) pq +
          ε⁻¹ * ((upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) pq -
            cellMul (dRhoMaxwellianGrid G ECurr)
              (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) pq -
            cellMul (dEMaxwellianGrid G ρCurr ECurr)
              (discretePoisson G
                (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))) pq) =
        (gNext pq - gCurr pq) / dt + R := by
    dsimp only [R]
    ring
  have hscale :
      (ε⁻¹ * (fpCollisionMatrix G ECurr *ᵥ gNext) pq - R) * dt =
        (dt / ε) * (fpCollisionMatrix G ECurr *ᵥ gNext) pq - dt * R := by
    ring
  rw [hmul, h1, ← eq_sub_iff_add_eq, div_eq_iff hdt, hscale]
  constructor <;> intro h <;> linarith

/-- Spatial block-diagonal decoupling of `IsFomImexMicroEq` into `G.nx` independent
`G.nv × G.nv` linear systems when `dt ≠ 0` (Appendix A). -/
theorem isFomImexMicroEq_iff_cell_linear_system (G : PhaseSpaceGrid) {dt : ℝ} (hdt : dt ≠ 0)
    (ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (gCurr gNext : Fin G.nx × Fin G.nv → ℝ) :
    IsFomImexMicroEq G dt ε ρCurr ECurr gCurr gNext ↔
      ∀ p : Fin G.nx,
        fomCellImplicitMat G dt ε (ECurr p) *ᵥ (fun q ↦ gNext (p, q)) =
          fun q ↦ gCurr (p, q) - dt * ((upwindMatrix G *ᵥ gCurr) (p, q) -
            cellMul (dRhoMaxwellianGrid G ECurr)
              (velMoment G (upwindMatrix G *ᵥ gCurr)) (p, q) -
            cellMul (dEMaxwellianGrid G ρCurr ECurr)
              (discretePoisson G (velMoment G (upwindMatrix G *ᵥ gCurr))) (p, q) +
            ε⁻¹ * ((upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) (p, q) -
              cellMul (dRhoMaxwellianGrid G ECurr)
                (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) (p, q) -
              cellMul (dEMaxwellianGrid G ρCurr ECurr)
                (discretePoisson G
                  (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr))) (p, q))) := by
  rw [isFomImexMicroEq_iff_linear_system G hdt ε ρCurr ECurr gCurr gNext, funext_iff,
    Prod.forall]
  refine forall_congr' fun p ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun q ↦ ?_
  rw [fomImplicitMat_mulVec_block]

/-- Exact summation-by-parts identity for the discrete Fokker--Planck flux-difference operator
`fpFluxDiff` paired against `z / M` at spatial cell `p`. -/
theorem sum_div_mul_fpFluxDiff_cell_eq (G : PhaseSpaceGrid) (M z : Fin G.nx × Fin G.nv → ℝ)
    (p : Fin G.nx) :
    ∑ q : Fin G.nv, (z (p, q) / M (p, q)) * fpFluxDiff G M z (p, q) =
      -(∑ q : Fin (G.nv - 1),
        let q₀ : Fin G.nv := ⟨q.val, by omega⟩
        let q₁ : Fin G.nv := ⟨q.val + 1, by omega⟩
        Real.sqrt (M (p, q₀) * M (p, q₁)) *
          (z (p, q₁) / M (p, q₁) - z (p, q₀) / M (p, q₀)) ^ 2) / G.dv ^ 2 := by
  let u : ℕ → ℝ := fun i ↦
    if hi : i < G.nv then z (p, ⟨i, hi⟩) / M (p, ⟨i, hi⟩) else 0
  let J : ℕ → ℝ := fpInterfaceFlux G M z p
  have hcell : ∀ q : Fin G.nv,
      (z (p, q) / M (p, q)) * fpFluxDiff G M z (p, q) =
        (u q.val * J (q.val + 1) - u q.val * J q.val) / G.dv ^ 2 := by
    intro q
    have huq : u q.val = z (p, q) / M (p, q) := by
      simp only [u, dite_eq_left q.isLt, Fin.eta]
    rw [huq, fpFluxDiff_apply, mul_div_assoc', mul_sub]
  simp_rw [hcell, ← Finset.sum_div]
  have hnv : (G.nv - 1) + 1 = G.nv := Nat.sub_add_cancel G.hnv_pos
  have hsum_split :
      ∑ q : Fin G.nv, (u q.val * J (q.val + 1) - u q.val * J q.val) =
        -(∑ i ∈ Finset.range (G.nv - 1), (u (i + 1) - u i) * J (i + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ u i * J (i + 1) - u i * J i) G.nv,
      Finset.sum_sub_distrib, ← hnv, Finset.sum_range_succ, Finset.sum_range_succ']
    have hJ0 : J 0 = 0 := fpInterfaceFlux_zero G M z p
    have hJnv : J (G.nv - 1 + 1) = 0 := by
      rw [hnv]
      exact fpInterfaceFlux_nv G M z p
    rw [hJnv, hJ0, mul_zero, mul_zero, add_zero, add_zero, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_split]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range _ (G.nv - 1)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : 1 ≤ q.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hlt : q.val + 1 < G.nv := by omega
  have hu0 : u q.val = z (p, ⟨q.val, by omega⟩) / M (p, ⟨q.val, by omega⟩) := by
    dsimp only [u]
    rw [dite_eq_left (by omega)]
  have hu1 : u (q.val + 1) = z (p, ⟨q.val + 1, hlt⟩) / M (p, ⟨q.val + 1, hlt⟩) := by
    dsimp only [u]
    rw [dite_eq_left hlt]
  have hJ : J (q.val + 1) =
      Real.sqrt (M (p, ⟨q.val, by omega⟩) * M (p, ⟨q.val + 1, hlt⟩)) *
        (z (p, ⟨q.val + 1, hlt⟩) / M (p, ⟨q.val + 1, hlt⟩) -
          z (p, ⟨q.val, by omega⟩) / M (p, ⟨q.val, by omega⟩)) := by
    dsimp only [J]
    rw [fpInterfaceFlux_of_mem G M z p h1 hlt]
    simp only [Nat.add_sub_cancel]
  rw [hu0, hu1, hJ]
  ring

/-- Exact $M_1^{-1}$-weighted dissipation identity for `fpCollisionMatrix`, where
`M₁ = sampledMaxwellian G (fun _ ↦ 1) E`. -/
theorem sum_div_sampledMaxwellian_mul_fpCollisionMatrix_eq (G : PhaseSpaceGrid)
    (E : Fin G.nx → ℝ) (z : Fin G.nx × Fin G.nv → ℝ) :
    let M₁ := sampledMaxwellian G (fun _ ↦ 1) E
    ∑ pq : Fin G.nx × Fin G.nv, (z pq / M₁ pq) * (fpCollisionMatrix G E *ᵥ z) pq =
      -(∑ p : Fin G.nx, ∑ q : Fin (G.nv - 1),
        let q₀ : Fin G.nv := ⟨q.val, by omega⟩
        let q₁ : Fin G.nv := ⟨q.val + 1, by omega⟩
        Real.sqrt (M₁ (p, q₀) * M₁ (p, q₁)) *
          (z (p, q₁) / M₁ (p, q₁) - z (p, q₀) / M₁ (p, q₀)) ^ 2) / G.dv ^ 2 := by
  intro M₁
  have hfp : fpCollisionMatrix G E *ᵥ z = fpFluxDiff G M₁ z :=
    fpCollisionMatrix_mulVec_eq_fpFluxDiff G E (fun _ ↦ zero_lt_one) z
  rw [Fintype.sum_prod_type]
  simp_rw [hfp, sum_div_mul_fpFluxDiff_cell_eq G M₁ z]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- $M_1^{-1}$-weighted dissipativity inequality for `fpCollisionMatrix`:
$\sum_{p,q} (z_{p,q} / M_{1,p,q}) (L[\mathbf{E}] \mathbf{z})_{p,q} \le 0$. -/
theorem sum_div_sampledMaxwellian_mul_fpCollisionMatrix_nonpos (G : PhaseSpaceGrid)
    (E : Fin G.nx → ℝ) (z : Fin G.nx × Fin G.nv → ℝ) :
    let M₁ := sampledMaxwellian G (fun _ ↦ 1) E
    ∑ pq : Fin G.nx × Fin G.nv, (z pq / M₁ pq) * (fpCollisionMatrix G E *ᵥ z) pq ≤ 0 := by
  intro M₁
  rw [sum_div_sampledMaxwellian_mul_fpCollisionMatrix_eq]
  have hnum :
      0 ≤ ∑ p : Fin G.nx, ∑ q : Fin (G.nv - 1),
        let q₀ : Fin G.nv := ⟨q.val, by omega⟩
        let q₁ : Fin G.nv := ⟨q.val + 1, by omega⟩
        Real.sqrt (M₁ (p, q₀) * M₁ (p, q₁)) *
          (z (p, q₁) / M₁ (p, q₁) - z (p, q₀) / M₁ (p, q₀)) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg G.dv)

/-- Exact $M_1^{-1}$-weighted dissipation identity for `fomCellCollisionMat`. -/
theorem sum_div_unitMaxwellian_mul_fomCellCollisionMat_eq (G : PhaseSpaceGrid) (E : ℝ)
    (w : Fin G.nv → ℝ) :
    ∑ q : Fin G.nv, (w q / unitMaxwellian E (G.vNode q)) * (fomCellCollisionMat G E *ᵥ w) q =
      -(∑ q : Fin (G.nv - 1),
        let q₀ : Fin G.nv := ⟨q.val, by omega⟩
        let q₁ : Fin G.nv := ⟨q.val + 1, by omega⟩
        Real.sqrt (unitMaxwellian E (G.vNode q₀) * unitMaxwellian E (G.vNode q₁)) *
          (w q₁ / unitMaxwellian E (G.vNode q₁) -
            w q₀ / unitMaxwellian E (G.vNode q₀)) ^ 2) / G.dv ^ 2 := by
  let p₀ : Fin G.nx := ⟨0, G.hnx_pos⟩
  let Econst : Fin G.nx → ℝ := fun _ ↦ E
  let z : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ w pq.2
  let M₁ := sampledMaxwellian G (fun _ ↦ 1) Econst
  have hM₁ : ∀ q : Fin G.nv, M₁ (p₀, q) = unitMaxwellian E (G.vNode q) := fun q ↦ by
    dsimp only [M₁, Econst]
    rw [sampledMaxwellian_apply, unitMaxwellian_def]
  have hcol : ∀ q : Fin G.nv, (fomCellCollisionMat G E *ᵥ w) q = fpFluxDiff G M₁ z (p₀, q) :=
    fun q ↦ by
      have h1 := fpCollisionMatrix_mulVec_eq_fomCellCollisionMat G Econst z p₀ q
      have h2 := congrFun (fpCollisionMatrix_mulVec_eq_fpFluxDiff G Econst (fun _ ↦ zero_lt_one) z)
        (p₀, q)
      exact h1.symm.trans h2
  have hsum := sum_div_mul_fpFluxDiff_cell_eq G M₁ z p₀
  simpa only [z, hM₁, ← hcol] using hsum

/-- $M_1^{-1}$-weighted dissipativity inequality for `fomCellCollisionMat`:
$\sum_q (w_q / M_1(E, v_q)) ((\beta(E) V_1 + \beta(E)^{-1} V_2) \mathbf{w})_q \le 0$. -/
theorem sum_div_unitMaxwellian_mul_fomCellCollisionMat_nonpos (G : PhaseSpaceGrid) (E : ℝ)
    (w : Fin G.nv → ℝ) :
    ∑ q : Fin G.nv,
      (w q / unitMaxwellian E (G.vNode q)) * (fomCellCollisionMat G E *ᵥ w) q ≤ 0 := by
  rw [sum_div_unitMaxwellian_mul_fomCellCollisionMat_eq]
  have hnum :
      0 ≤ ∑ q : Fin (G.nv - 1),
        let q₀ : Fin G.nv := ⟨q.val, by omega⟩
        let q₁ : Fin G.nv := ⟨q.val + 1, by omega⟩
        Real.sqrt (unitMaxwellian E (G.vNode q₀) * unitMaxwellian E (G.vNode q₁)) *
          (w q₁ / unitMaxwellian E (G.vNode q₁) -
            w q₀ / unitMaxwellian E (G.vNode q₀)) ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg G.dv)

/-- Trivial kernel of `fomCellImplicitMat`: whenever `0 ≤ dt` and `0 < ε`,
`(1 - (dt / ε) • (β(E) V₁ + β(E)⁻¹ V₂)) *ᵥ w = 0` implies `w = 0`. -/
theorem fomCellImplicitMat_mulVec_eq_zero (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) (E : ℝ) {w : Fin G.nv → ℝ}
    (hw : fomCellImplicitMat G dt ε E *ᵥ w = 0) : w = 0 := by
  have hpt : ∀ q : Fin G.nv, w q = (dt / ε) * (fomCellCollisionMat G E *ᵥ w) q := fun q ↦ by
    have hq := congrFun hw q
    rw [fomCellImplicitMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
    linarith
  have hsum_eq :
      ∑ q : Fin G.nv, w q ^ 2 / unitMaxwellian E (G.vNode q) =
        (dt / ε) * ∑ q : Fin G.nv,
          (w q / unitMaxwellian E (G.vNode q)) * (fomCellCollisionMat G E *ᵥ w) q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq := hpt q
    calc w q ^ 2 / unitMaxwellian E (G.vNode q)
        = (w q / unitMaxwellian E (G.vNode q)) * w q := by ring
      _ = (w q / unitMaxwellian E (G.vNode q)) *
            ((dt / ε) * (fomCellCollisionMat G E *ᵥ w) q) := by rw [hq]
      _ = (dt / ε) *
            ((w q / unitMaxwellian E (G.vNode q)) * (fomCellCollisionMat G E *ᵥ w) q) := by ring
  have hle : ∑ q : Fin G.nv, w q ^ 2 / unitMaxwellian E (G.vNode q) ≤ 0 := by
    rw [hsum_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdt hε.le)
      (sum_div_unitMaxwellian_mul_fomCellCollisionMat_nonpos G E w)
  have hnn : ∀ q ∈ (Finset.univ : Finset (Fin G.nv)),
      0 ≤ w q ^ 2 / unitMaxwellian E (G.vNode q) := fun q _ ↦
    div_nonneg (sq_nonneg (w q)) (unitMaxwellian_pos E (G.vNode q)).le
  have hsum_zero : ∑ q : Fin G.nv, w q ^ 2 / unitMaxwellian E (G.vNode q) = 0 :=
    le_antisymm hle (Finset.sum_nonneg hnn)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum_zero
  ext q
  have hq0 := hsum_zero q (Finset.mem_univ q)
  have hsq : w q ^ 2 = 0 :=
    (div_eq_zero_iff.mp hq0).resolve_right (unitMaxwellian_pos E (G.vNode q)).ne'
  exact sq_eq_zero_iff.mp hsq

/-- Kernel triviality `ker (fomCellImplicitMat G dt ε E).mulVecLin = ⊥` for `0 ≤ dt` and
`0 < ε`. -/
theorem ker_fomCellImplicitMat_eq_bot (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) (E : ℝ) :
    LinearMap.ker (Matrix.mulVecLin (fomCellImplicitMat G dt ε E)) = ⊥ :=
  Matrix.ker_mulVecLin_eq_bot_iff.mpr fun _ hw ↦
    fomCellImplicitMat_mulVec_eq_zero G hdt hε E hw

/-- Unconditional invertibility of each $N_v \times N_v$ cell implicit matrix
`fomCellImplicitMat G dt ε E` for `0 ≤ dt` and `0 < ε`. -/
theorem isUnit_fomCellImplicitMat (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) (E : ℝ) : IsUnit (fomCellImplicitMat G dt ε E) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot]
  exact ker_fomCellImplicitMat_eq_bot G hdt hε E

/-- Trivial kernel of the global implicit collision matrix `fomImplicitMat G dt ε E` for
`0 ≤ dt` and `0 < ε`. -/
theorem fomImplicitMat_mulVec_eq_zero (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) (E : Fin G.nx → ℝ) {z : Fin G.nx × Fin G.nv → ℝ}
    (hz : fomImplicitMat G dt ε E *ᵥ z = 0) : z = 0 := by
  ext ⟨p, q⟩
  have hcell : fomCellImplicitMat G dt ε (E p) *ᵥ (fun q' ↦ z (p, q')) = 0 := by
    ext q'
    rw [← fomImplicitMat_mulVec_block G dt ε E z p q', hz, Pi.zero_apply, Pi.zero_apply]
  have hw := fomCellImplicitMat_mulVec_eq_zero G hdt hε (E p) hcell
  exact congrFun hw q

/-- Kernel triviality `ker (fomImplicitMat G dt ε E).mulVecLin = ⊥` for `0 ≤ dt` and `0 < ε`. -/
theorem ker_fomImplicitMat_eq_bot (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) (E : Fin G.nx → ℝ) :
    LinearMap.ker (Matrix.mulVecLin (fomImplicitMat G dt ε E)) = ⊥ :=
  Matrix.ker_mulVecLin_eq_bot_iff.mpr fun _ hz ↦
    fomImplicitMat_mulVec_eq_zero G hdt hε E hz

/-- Unconditional invertibility of the global implicit collision matrix
`fomImplicitMat G dt ε E` for `0 ≤ dt` and `0 < ε`. -/
theorem isUnit_fomImplicitMat (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) (E : Fin G.nx → ℝ) : IsUnit (fomImplicitMat G dt ε E) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot]
  exact ker_fomImplicitMat_eq_bot G hdt hε E

private noncomputable def fomImexStepMap (G : PhaseSpaceGrid) (dt ε : ℝ)
    (η ρCurr ECurr : Fin G.nx → ℝ) (gCurr : Fin G.nx × Fin G.nv → ℝ) :
    (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx × Fin G.nv → ℝ) :=
  let ag := upwindMatrix G *ᵥ gCurr
  let dFluxG := velMoment G ag
  let aM := upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr
  let dFluxM := velMoment G aM
  let rhs : Fin G.nx × Fin G.nv → ℝ := fun pq ↦
    gCurr pq - dt * (ag pq -
      cellMul (dRhoMaxwellianGrid G ECurr) dFluxG pq -
      cellMul (dEMaxwellianGrid G ρCurr ECurr) (discretePoisson G dFluxG) pq +
      ε⁻¹ * (aM pq -
        cellMul (dRhoMaxwellianGrid G ECurr) dFluxM pq -
        cellMul (dEMaxwellianGrid G ρCurr ECurr) (discretePoisson G dFluxM) pq))
  let gNext := (fomImplicitMat G dt ε ECurr)⁻¹ *ᵥ rhs
  let ρNext := fun p ↦ ρCurr p - dt * (dFluxM p + ε * velMoment G (upwindMatrix G *ᵥ gNext) p)
  let ENext := discretePoisson G (ρNext - η)
  (ρNext, ENext, gNext)

/-- Unconditional existence and uniqueness of a one-step solution `(ρNext, ENext, gNext)` to the
full-order IMEX micro--macro scheme `IsFomImexStep` whenever `0 < dt` and `0 < ε`. -/
theorem existsUnique_fomImexStep (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 < dt)
    (hε : 0 < ε) (η ρCurr ECurr : Fin G.nx → ℝ) (gCurr : Fin G.nx × Fin G.nv → ℝ) :
    ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx × Fin G.nv → ℝ),
      IsFomImexStep G dt ε η ρCurr ECurr next.1 next.2.1 gCurr next.2.2 := by
  have hdet : IsUnit (fomImplicitMat G dt ε ECurr).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fomImplicitMat G hdt.le hε ECurr)
  let sol := fomImexStepMap G dt ε η ρCurr ECurr gCurr
  refine ⟨sol, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl⟩
    · rw [isFomImexMicroEq_iff_linear_system G hdt.ne']
      change fomImplicitMat G dt ε ECurr *ᵥ ((fomImplicitMat G dt ε ECurr)⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · rw [isFomImexMacroEq_iff]
      intro p
      dsimp only [sol, fomImexStepMap]
      field_simp [hdt.ne']
      ring
  · rintro ⟨ρ', E', g'⟩ ⟨hmicro', hmacro', hE'⟩
    have hg' : g' = sol.2.2 := by
      rw [isFomImexMicroEq_iff_linear_system G hdt.ne'] at hmicro'
      have hinv := congrArg ((fomImplicitMat G dt ε ECurr)⁻¹ *ᵥ ·) hmicro'
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
      exact hinv
    have hρ' : ρ' = sol.1 := by
      ext p
      have hp := (isFomImexMacroEq_iff G dt ε ρCurr ECurr ρ' g').mp hmacro' p
      rw [hg'] at hp
      have hmul := congrArg (dt * ·) hp
      rw [mul_add, mul_add, mul_div_cancel₀ _ hdt.ne', mul_zero] at hmul
      have hsol1 : sol.1 p = ρCurr p - dt *
          (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
            ε * velMoment G (upwindMatrix G *ᵥ sol.2.2) p) := rfl
      rw [hsol1]
      linarith
    have hE_eq : E' = sol.2.1 := by
      dsimp only at hE'
      rw [hE', hρ']
      rfl
    exact Prod.ext hρ' (Prod.ext hE_eq hg')

/-- Unconditional existence and uniqueness of a global full-order IMEX trajectory
`IsFomImexTrajectory` starting from prescribed `(ρ0, g0)` whenever `0 < dt` and `0 < ε`. -/
theorem existsUnique_fomImexTrajectory (G : PhaseSpaceGrid) {dt ε : ℝ} (hdt : 0 < dt)
    (hε : 0 < ε) (η ρ0 : Fin G.nx → ℝ) (g0 : Fin G.nx × Fin G.nv → ℝ) :
    ∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx × Fin G.nv → ℝ),
      traj.1 0 = ρ0 ∧ traj.2.2 0 = g0 ∧ IsFomImexTrajectory G dt ε η traj.1 traj.2.1 traj.2.2 := by
  let recSeq : ℕ → (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx × Fin G.nv → ℝ) :=
    Nat.rec (ρ0, discretePoisson G (ρ0 - η), g0) fun _ prev ↦
      fomImexStepMap G dt ε η prev.1 prev.2.1 prev.2.2
  let ρ : ℕ → Fin G.nx → ℝ := fun n ↦ (recSeq n).1
  let E : ℕ → Fin G.nx → ℝ := fun n ↦ (recSeq n).2.1
  let g : ℕ → Fin G.nx × Fin G.nv → ℝ := fun n ↦ (recSeq n).2.2
  have hstep : ∀ n : ℕ,
      IsFomImexStep G dt ε η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (g n) (g (n + 1)) := by
    intro n
    have hdet : IsUnit (fomImplicitMat G dt ε (E n)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fomImplicitMat G hdt.le hε (E n))
    refine ⟨?_, ?_, rfl⟩
    · rw [isFomImexMicroEq_iff_linear_system G hdt.ne']
      change fomImplicitMat G dt ε (E n) *ᵥ ((fomImplicitMat G dt ε (E n))⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · rw [isFomImexMacroEq_iff]
      intro p
      have hnext : ρ (n + 1) p = ρ n p - dt *
          (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G (ρ n) (E n)) p +
            ε * velMoment G (upwindMatrix G *ᵥ g (n + 1)) p) := rfl
      rw [hnext]
      field_simp [hdt.ne']
      ring
  refine ⟨(ρ, E, g), ⟨rfl, rfl, ⟨rfl, hstep⟩⟩, ?_⟩
  rintro ⟨ρ', E', g'⟩ ⟨hρ0, hg0, htraj'⟩
  dsimp only at hρ0 hg0 htraj'
  have heq : ∀ n : ℕ, (ρ' n, E' n, g' n) = (ρ n, E n, g n) := by
    intro n
    induction n with
    | zero =>
      have hE0 : E' 0 = E 0 := by rw [htraj'.1, hρ0]; rfl
      exact Prod.ext hρ0 (Prod.ext hE0 hg0)
    | succ k ih =>
      have hρk : ρ' k = ρ k := congrArg Prod.fst ih
      have hEk : E' k = E k := congrArg (fun t ↦ t.2.1) ih
      have hgk : g' k = g k := congrArg (fun t ↦ t.2.2) ih
      have hk' := htraj'.2 k
      rw [hρk, hEk, hgk] at hk'
      exact (existsUnique_fomImexStep G hdt hε η (ρ k) (E k) (g k)).unique hk' (hstep k)
  refine Prod.ext (funext fun n ↦ congrArg Prod.fst (heq n))
    (Prod.ext (funext fun n ↦ congrArg (fun t ↦ t.2.1) (heq n))
      (funext fun n ↦ congrArg (fun t ↦ t.2.2) (heq n)))

end BlockDecouplingAndSolvability

/-! ### 3. Mass Conservation, High-Field Limit, and Concrete Witness -/

section ConservationAndAsymptoticLimit

/-- Discrete macroscopic mass conservation for `IsFomImexMacroEq` when `dt ≠ 0`:
$\Delta x \sum_p \rho_p^{n+1} = \Delta x \sum_p \rho_p^n$. -/
theorem fomImexMacroEq_mass_conservation (G : PhaseSpaceGrid) {dt : ℝ} (hdt : dt ≠ 0)
    (ε : ℝ) {ρCurr ECurr ρNext : Fin G.nx → ℝ} {gNext : Fin G.nx × Fin G.nv → ℝ}
    (hmacro : IsFomImexMacroEq G dt ε ρCurr ECurr ρNext gNext) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, ρCurr p := by
  have hsum : ∑ p : Fin G.nx, ((ρNext p - ρCurr p) / dt +
      velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
      ε * velMoment G (upwindMatrix G *ᵥ gNext) p) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ (isFomImexMacroEq_iff G dt ε ρCurr ECurr ρNext gNext).mp hmacro p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    sum_velMoment_upwindMatrix_mulVec_eq_zero, sum_velMoment_upwindMatrix_mulVec_eq_zero,
    mul_zero, add_zero, add_zero, div_eq_zero_iff] at hsum
  have hdiff : ∑ p : Fin G.nx, (ρNext p - ρCurr p) = 0 := hsum.resolve_right hdt
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  rw [hdiff]

/-- One-step discrete mass conservation for `IsFomImexStep` when `dt ≠ 0`. -/
theorem fomImex_mass_conservation (G : PhaseSpaceGrid) {dt : ℝ} (hdt : dt ≠ 0)
    (ε : ℝ) {η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ}
    {gCurr gNext : Fin G.nx × Fin G.nv → ℝ}
    (hstep : IsFomImexStep G dt ε η ρCurr ECurr ρNext ENext gCurr gNext) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, ρCurr p :=
  fomImexMacroEq_mass_conservation G hdt ε hstep.2.1

/-- Trajectory-level discrete mass conservation for `IsFomImexTrajectory` when `dt ≠ 0`:
$\Delta x \sum_p \rho_p^n = \Delta x \sum_p \rho_p^0$ for every $n \in \mathbb{N}$. -/
theorem fomImexTrajectory_mass_conservation (G : PhaseSpaceGrid) {dt : ℝ} (hdt : dt ≠ 0)
    (ε : ℝ) {η : Fin G.nx → ℝ} {ρ E : ℕ → Fin G.nx → ℝ}
    {g : ℕ → Fin G.nx × Fin G.nv → ℝ}
    (htraj : IsFomImexTrajectory G dt ε η ρ E g) (n : ℕ) :
    G.dx * ∑ p : Fin G.nx, ρ n p = G.dx * ∑ p : Fin G.nx, ρ 0 p := by
  induction n with
  | zero => rfl
  | succ k ih => exact (fomImex_mass_conservation G hdt ε (htraj.2 k)).trans ih

/-- Asymptotic high-field limit of the full-order IMEX macroscopic update: as $\varepsilon \to 0$
along $\mathcal{N}_{\neq 0}(0)$, if `gNext ε` stays uniformly bounded on the grid, then
$\rho_p^{n+1}$ converges to the forward-Euler KFVS update
$\rho_p^n - \Delta t\,(\langle A \mathbf{M}^n \rangle_{\Delta v})_p$. -/
theorem tendsto_fomImexMacroEq_highFieldLimit (G : PhaseSpaceGrid) {dt : ℝ} (hdt : dt ≠ 0)
    (ρCurr ECurr : Fin G.nx → ℝ) (ρNext : ℝ → Fin G.nx → ℝ)
    (gNext : ℝ → Fin G.nx × Fin G.nv → ℝ)
    (hmacro : ∀ᶠ ε in 𝓝[≠] 0, IsFomImexMacroEq G dt ε ρCurr ECurr (ρNext ε) (gNext ε))
    (hbdd : ∃ C : ℝ, ∀ᶠ ε in 𝓝[≠] 0, ∀ pq : Fin G.nx × Fin G.nv, |gNext ε pq| ≤ C)
    (p : Fin G.nx) :
    Tendsto (fun ε ↦ ρNext ε p) (𝓝[≠] 0)
      (𝓝 (ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p)) := by
  obtain ⟨C, hC⟩ := hbdd
  let B : ℝ := G.dv * ∑ q : Fin G.nv, ∑ pq' : Fin G.nx × Fin G.nv,
    |upwindMatrix G (p, q) pq'| * max C 0
  have hB_bound : ∀ᶠ ε in 𝓝[≠] 0,
      |velMoment G (upwindMatrix G *ᵥ gNext ε) p| ≤ B := by
    refine hC.mono fun ε hε ↦ ?_
    rw [velMoment_apply, abs_mul, abs_of_pos G.dv_pos]
    refine mul_le_mul_of_nonneg_left ?_ G.dv_pos.le
    calc |∑ q : Fin G.nv, (upwindMatrix G *ᵥ gNext ε) (p, q)|
        ≤ ∑ q : Fin G.nv, |(upwindMatrix G *ᵥ gNext ε) (p, q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin G.nv, ∑ pq' : Fin G.nx × Fin G.nv,
            |upwindMatrix G (p, q) pq'| * max C 0 := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [Matrix.mulVec, dotProduct]
          calc |∑ pq' : Fin G.nx × Fin G.nv, upwindMatrix G (p, q) pq' * gNext ε pq'|
              ≤ ∑ pq' : Fin G.nx × Fin G.nv,
                  |upwindMatrix G (p, q) pq' * gNext ε pq'| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ pq' : Fin G.nx × Fin G.nv, |upwindMatrix G (p, q) pq'| * max C 0 := by
                refine Finset.sum_le_sum fun pq' _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left ((hε pq').trans (le_max_left C 0)) (abs_nonneg _)
  have heps_tend :
      Tendsto (fun ε : ℝ ↦ ε * velMoment G (upwindMatrix G *ᵥ gNext ε) p) (𝓝[≠] 0) (𝓝 0) := by
    have hzero_up : Tendsto (fun ε : ℝ ↦ |ε| * B) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ |ε| * B) (𝓝 0) (𝓝 (|0| * B)) :=
        (continuous_abs.mul continuous_const).tendsto 0
      rw [abs_zero, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hzero_dn : Tendsto (fun ε : ℝ ↦ -(|ε| * B)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [neg_zero] using hzero_up.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero_dn hzero_up ?_ ?_
    · refine hB_bound.mono fun ε hε ↦ ?_
      have hle : |ε * velMoment G (upwindMatrix G *ᵥ gNext ε) p| ≤ |ε| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hε (abs_nonneg ε)
      exact neg_le_of_abs_le hle
    · refine hB_bound.mono fun ε hε ↦ ?_
      have hle : |ε * velMoment G (upwindMatrix G *ᵥ gNext ε) p| ≤ |ε| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hε (abs_nonneg ε)
      exact le_of_abs_le hle
  have hlimit_expr :
      Tendsto (fun ε : ℝ ↦
        ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p -
          dt * (ε * velMoment G (upwindMatrix G *ᵥ gNext ε) p))
        (𝓝[≠] 0)
        (𝓝 (ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul heps_tend)
  refine hlimit_expr.congr' (hmacro.mono fun ε hε ↦ ?_)
  have hp := (isFomImexMacroEq_iff G dt ε ρCurr ECurr (ρNext ε) (gNext ε)).mp hε p
  field_simp [hdt] at hp
  linarith

/-- Nonvanishing of `discretePoisson G (Pi.single 0 1)` whenever `3 ≤ G.nx`. -/
theorem discretePoisson_single_zero_ne_zero (G : PhaseSpaceGrid) (hnx : 3 ≤ G.nx) :
    discretePoisson G (Pi.single (0 : Fin G.nx) (1 : ℝ)) ≠ 0 := by
  intro h0
  let q : Fin G.nx → ℝ := Pi.single 0 1
  have haux0 : discretePoissonAux G q = 0 := by
    ext j
    obtain ⟨p, rfl⟩ := (ZMod.finEquiv G.nx).surjective j
    have hre : (discretePoissonAux G q (ZMod.finEquiv G.nx p)).re = 0 := by
      rw [← discretePoisson_apply G q p, h0, Pi.zero_apply]
    have him : (discretePoissonAux G q (ZMod.finEquiv G.nx p)).im = 0 :=
      im_invDFT_discretePoissonAux_eq_zero G q (ZMod.finEquiv G.nx p)
    exact Complex.ext hre him
  have hdft0 := congrArg (fun f ↦ ZMod.dft f (1 : ZMod G.nx)) haux0
  rw [discretePoissonAux_def, ZMod.dft.apply_symm_apply, ZMod.dft.map_zero, Pi.zero_apply] at hdft0
  have hq_c : (fun m : ZMod G.nx ↦ (q ⟨m.val, ZMod.val_lt m⟩ : ℂ)) = Pi.single 0 (1 : ℂ) := by
    ext m
    by_cases hm : m = 0
    · subst hm
      have hfin : (⟨(0 : ZMod G.nx).val, ZMod.val_lt (0 : ZMod G.nx)⟩ : Fin G.nx) = 0 := by
        ext
        simp
      simp [q]
    · have hm_val : (m.val : ℕ) ≠ 0 := by
        intro hval
        exact hm ((ZMod.val_eq_zero m).mp hval)
      have hfin : (⟨m.val, ZMod.val_lt m⟩ : Fin G.nx) ≠ 0 := by
        intro hfin
        exact hm_val (congrArg Fin.val hfin)
      dsimp only [q]
      rw [Pi.single_eq_of_ne hfin, Pi.single_eq_of_ne hm]
      rfl
  rw [hq_c, ZMod.dft_delta (0 : ZMod G.nx) (1 : ZMod G.nx), zero_mul, neg_zero,
    AddChar.map_zero_eq_one, mul_one] at hdft0
  have hval1 : (1 : ZMod G.nx).val = 1 := by
    have : Fact (1 < G.nx) := ⟨by omega⟩
    exact ZMod.val_one G.nx
  have hcw1 : centeredWaveNumber G.nx (1 : ZMod G.nx) = 1 := by
    rw [centeredWaveNumber_apply, hval1, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.cast_one]
  have hmult_ne : discretePoissonMult G (1 : ZMod G.nx) ≠ 0 := by
    rw [discretePoissonMult_apply, hcw1, mul_one]
    have hdx_ne : ((G.xmax - G.xmin : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr G.hxmin_lt).ne'
    have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne'
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hdx_ne) hpi_ne
  exact hmult_ne hdft0

/-- Concrete non-vacuity and nontriviality witness for the full-order IMEX scheme on
`paperTestGrid` ($N_x = N_v = 128$, $\Delta t = 10^{-4}$, $\varepsilon = 10^{-2}$):
constructs a charge-neutral, positive-density initial distribution $\mathbf{f}^0$ with
$\mathbf{E}^0 \neq 0$ and $\mathbf{g}^0 \neq 0$, verifies `IsFomImexInitial`, unique
existence of the one-step FOM update `IsFomImexStep`, invertibility of `fomImplicitMat`,
and strict positivity and conservation of the updated discrete mass. -/
theorem paperTestGrid_fomImexStep_witness :
    let G := paperTestGrid
    let dt : ℝ := (10 : ℝ)⁻¹ ^ 4
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 2
    let η : Fin G.nx → ℝ := fun _ ↦ 1 + (G.nx : ℝ)⁻¹
    let f0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦
      (if pq.1 = 0 then 2 else 1) * (if pq.2.val = 0 then G.dv⁻¹ else 0) +
        ε * dipoleMode G pq 0
    let ρ0 : Fin G.nx → ℝ := fun p ↦ if p = 0 then 2 else 1
    let E0 : Fin G.nx → ℝ := discretePoisson G (ρ0 - η)
    let g0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ (f0 pq - sampledMaxwellian G ρ0 E0 pq) / ε
    0 < dt ∧ 0 < ε ∧ (∀ p : Fin G.nx, 0 < ρ0 p) ∧ (∑ p : Fin G.nx, (ρ0 p - η p) = 0) ∧
      E0 ≠ 0 ∧ g0 ≠ 0 ∧ IsFomImexInitial G ε η f0 ρ0 E0 g0 ∧
      IsUnit (fomImplicitMat G dt ε E0) ∧
      ∃! next : (Fin G.nx → ℝ) × (Fin G.nx → ℝ) × (Fin G.nx × Fin G.nv → ℝ),
        IsFomImexStep G dt ε η ρ0 E0 next.1 next.2.1 g0 next.2.2 ∧
        G.dx * ∑ p : Fin G.nx, next.1 p = G.dx * ∑ p : Fin G.nx, ρ0 p ∧
        0 < G.dx * ∑ p : Fin G.nx, next.1 p := by
  intro G dt ε η f0 ρ0 E0 g0
  have hdt : 0 < dt := by norm_num [dt]
  have hε : 0 < ε := by norm_num [ε]
  have hρ0_pos : ∀ p : Fin G.nx, 0 < ρ0 p := fun p ↦ by
    dsimp only [ρ0]; split_ifs <;> norm_num
  have hnx_val : (G.nx : ℝ) = 128 := by
    have hnx : G.nx = 128 := rfl
    rw [hnx]; norm_num
  have hneut : ∑ p : Fin G.nx, (ρ0 p - η p) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hsum_ρ : ∑ p : Fin G.nx, ρ0 p = 1 + (G.nx : ℝ) := by
      have hrewrite : (fun p : Fin G.nx ↦ ρ0 p) =
          fun p : Fin G.nx ↦ (1 : ℝ) + (if p = 0 then 1 else 0) := by
        ext p; dsimp only [ρ0]; split_ifs <;> ring
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hsum_η : ∑ p : Fin G.nx, η p = (G.nx : ℝ) + 1 := by
      dsimp only [η]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_add, mul_one, mul_inv_cancel₀ (by rw [hnx_val]; norm_num)]
    rw [hsum_ρ, hsum_η]
    ring
  have hE0_ne : E0 ≠ 0 := by
    have hdiff : ρ0 - η =
        fun p : Fin G.nx ↦ (Pi.single (0 : Fin G.nx) (1 : ℝ) : Fin G.nx → ℝ) p +
          -(G.nx : ℝ)⁻¹ := by
      ext p
      by_cases hp : p = 0
      · subst hp; simp [ρ0, η]; ring
      · simp [ρ0, η, hp]
    have hE0_eq : E0 = discretePoisson G (Pi.single (0 : Fin G.nx) (1 : ℝ)) := by
      dsimp only [E0]
      rw [hdiff, discretePoisson_add_const]
    rw [hE0_eq]
    exact discretePoisson_single_zero_ne_zero G (by decide)
  have hinit : IsFomImexInitial G ε η f0 ρ0 E0 g0 := by
    refine ⟨?_, rfl, rfl⟩
    ext p
    rw [velMoment_apply]
    have hq0_term :
        ∑ q : Fin G.nv,
            ((if p = 0 then (2 : ℝ) else 1) * (if q.val = 0 then G.dv⁻¹ else 0) +
              ε * dipoleMode G (p, q) 0) =
          (if p = 0 then 2 else 1) * G.dv⁻¹ +
            ε * ∑ q : Fin G.nv, dipoleMode G (p, q) 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      let q0 : Fin G.nv := ⟨0, G.hnv_pos⟩
      have hsingle : (fun q : Fin G.nv ↦ if q.val = 0 then G.dv⁻¹ else 0) =
          Pi.single q0 G.dv⁻¹ := by
        ext q
        by_cases hq : q.val = 0
        · have hq_eq : q = q0 := Fin.ext hq
          subst hq_eq; simp [q0]
        · have hq_ne : q ≠ q0 := fun h ↦ hq (congrArg Fin.val h)
          rw [ite_eq_right hq, Pi.single_eq_of_ne hq_ne]
      rw [hsingle]
      simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    have hdip : velMoment G (fun pq ↦ dipoleMode G pq 0) p = 0 :=
      dipoleMode_velMoment G (by decide) p
    rw [velMoment_apply] at hdip
    have hsum_dip : ∑ q : Fin G.nv, dipoleMode G (p, q) 0 = 0 :=
      (mul_eq_zero.mp hdip).resolve_left G.dv_ne_zero
    dsimp only [f0]
    rw [hq0_term, hsum_dip, mul_zero, add_zero, ← mul_assoc,
      mul_comm G.dv _, mul_assoc, mul_inv_cancel₀ G.dv_ne_zero, mul_one]
  have hg0_ne : g0 ≠ 0 := by
    intro hg0
    let p₁ : Fin G.nx := ⟨1, by decide⟩
    let q₀ : Fin G.nv := ⟨0, G.hnv_pos⟩
    have hp₁_ne : p₁ ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp [p₁] at hv
    have hdv_val : G.dv = 3 / 16 := by
      have hdv_eq : G.dv = (G.vmax - G.vmin) / (G.nv : ℝ) := G.dv_def
      have hvmin : G.vmin = -12 := rfl
      have hvmax : G.vmax = 12 := rfl
      have hnv : G.nv = 128 := rfl
      rw [hdv_eq, hvmin, hvmax, hnv]
      norm_num
    have hf0_val : f0 (p₁, q₀) = 16 / 3 := by
      simp [f0, hp₁_ne, dipoleMode_apply, q₀, hdv_val]
    have hM_le : sampledMaxwellian G ρ0 E0 (p₁, q₀) ≤ 1 / 2 := by
      rw [sampledMaxwellian_apply]
      have hρ1 : ρ0 p₁ = 1 := by simp [ρ0, hp₁_ne]
      have hexp : Real.exp (-((G.vNode q₀ - E0 p₁) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (G.vNode q₀ - E0 p₁)])
      have hsqrt_ge : 2 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith [Real.two_le_pi]
      rw [hρ1]
      calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q₀ - E0 p₁) ^ 2) / 2)
          ≤ (1 / Real.sqrt (2 * Real.pi)) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ 1 / 2 := by
            rw [mul_one, one_div, one_div]
            exact inv_anti₀ zero_lt_two hsqrt_ge
    have hg0_pt := congrFun hg0 (p₁, q₀)
    dsimp only [g0, Pi.zero_apply] at hg0_pt
    have hnum0 : f0 (p₁, q₀) - sampledMaxwellian G ρ0 E0 (p₁, q₀) = 0 :=
      (div_eq_zero_iff.mp hg0_pt).resolve_right hε.ne'
    linarith
  have hunit : IsUnit (fomImplicitMat G dt ε E0) := isUnit_fomImplicitMat G hdt.le hε E0
  have hmass0 : 0 < G.dx * ∑ p : Fin G.nx, ρ0 p := by
    refine mul_pos G.dx_pos ?_
    exact Finset.sum_pos (fun p _ ↦ hρ0_pos p) Finset.univ_nonempty
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_fomImexStep G hdt hε η ρ0 E0 g0
  have hcons : G.dx * ∑ p : Fin G.nx, sol.1 p = G.dx * ∑ p : Fin G.nx, ρ0 p :=
    fomImex_mass_conservation G hdt.ne' ε hsol
  refine ⟨hdt, hε, hρ0_pos, hneut, hE0_ne, hg0_ne, hinit, hunit, sol, ⟨hsol, hcons, hcons ▸ hmass0⟩,
    ?_⟩
  rintro next ⟨hnext, _, _⟩
  exact huniq next hnext

end ConservationAndAsymptoticLimit

end Papers.arxiv_2610_25569
