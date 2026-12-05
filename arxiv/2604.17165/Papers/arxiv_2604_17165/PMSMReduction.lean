module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxfield Parson-Scherban, Kasra Fallah,
   Navid Rahbariasr, Bernard Steyaert, James Anderson, Matthias Preindl, "On the Unification of
   Optimal Current Reference Theory for Wound Rotor Synchronous Machines", arXiv:2604.17165
   (v1), https://arxiv.org/abs/2604.17165. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17165.Defs

/-!
# Rotor-Current-Constrained Regime (PMSM Reduction) and Unified Regime Classification

Formalization of Section 3.5 (Rotor Current Constrained Regime: PMSM Case) and the unified
five-regime active-constraint decomposition of Section 3 of Parson-Scherban et al., *On the
Unification of Optimal Current Reference Theory for Wound Rotor Synchronous Machines*
(`arXiv:2604.17165v1`).

## Main declarations

- `PMSMParameters`, `ψ_d_eff`, `pmsmOfWRSM`: two-degree-of-freedom Permanent Magnet Synchronous
  Machine model induced by fixing the WRSM rotor current $i_r$ with effective $d$-axis flux
  linkage $\psi_d^{\mathrm{eff}} := L_{rd} i_r + \psi_d$.
- `pmsmTorque`, `pmsmVoltage`, `pmsmReducedLoss`, `IsPMSMFeasible`, `IsPMSMOptimal`: PMSM
  torque, voltage limit, reduced electrical loss, feasibility, and global optimality.
- `wrsm_fixed_ir_torque_iff`, `wrsm_fixed_ir_voltage_iff`, `wrsm_fixed_ir_loss_eq`,
  `wrsm_rotor_constrained_iff_pmsm`, `wrsm_rotor_constrained_opt_iff_pmsm`: exact reduction of
  rotor-constrained WRSM operation ($i_r = 0$ or $i_r = i_{r,\mathrm{r}}$) to the 2-DOF PMSM QCQP.
- `RegimeCruise`, `RegimeLaunch`, `RegimeFastDriving`, `RegimeForcefulFast`,
  `RegimeRotorConstrained`, `unified_regime_classification`: exhaustive and mutually exclusive
  active-constraint classification of all feasible WRSM currents across the five driving regimes.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Papers.arxiv_2604_17165

/-! ### 3.5 Permanent Magnet Synchronous Machine (PMSM) Parameters & Reduction -/

/-- Operating-point parameters for a two-degree-of-freedom Permanent Magnet Synchronous Machine
(PMSM) in stator $(d, q)$ coordinates $i_{dq} = [i_d, i_q]^\top$ (Section 3.5). -/
structure PMSMParameters where
  /-- Stator $d$-axis self-inductance $L_d$. -/
  L_d : ℝ
  /-- Stator $q$-axis self-inductance $L_q$. -/
  L_q : ℝ
  /-- Stator $d$-$q$ cross-coupling inductance $L_{dq}$. -/
  L_dq : ℝ
  /-- Effective permanent-magnet $d$-axis flux linkage $\psi_{\mathrm{pm}}$. -/
  ψ_pm : ℝ
  /-- Stator $q$-axis flux offset $\psi_q$. -/
  ψ_q : ℝ
  /-- Stator $2 \times 2$ copper resistance matrix $R_s$. -/
  R_s : Matrix (Fin 2) (Fin 2) ℝ
  /-- Stator $2 \times 2$ core-loss conductance matrix $G_s$. -/
  G_s : Matrix (Fin 2) (Fin 2) ℝ
  /-- Electrical angular speed $\omega$ ($\omega_e$). -/
  ω : ℝ
  /-- Rated stator current magnitude limit $i_{s,\mathrm{r}}$. -/
  i_s_rated : ℝ
  /-- Maximum stator phase voltage magnitude $v_{\max}$. -/
  v_max : ℝ
  /-- Requested electromagnetic torque per pole pair $T_p$. -/
  T_p : ℝ

/-- Symmetric $2 \times 2$ stator inductance matrix
$L_s = \begin{bmatrix} L_d & L_{dq} \\ L_{dq} & L_q \end{bmatrix}$ of a PMSM (Section 3.5). -/
def PMSMParameters.inductanceMatrix (M : PMSMParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M.L_d, M.L_dq;
     M.L_dq, M.L_q]

theorem PMSMParameters.inductanceMatrix_def (M : PMSMParameters) :
    M.inductanceMatrix = !![M.L_d, M.L_dq; M.L_dq, M.L_q] := rfl

@[simp]
theorem PMSMParameters.inductanceMatrix_apply (M : PMSMParameters) (a b : Fin 2) :
    M.inductanceMatrix a b =
      (!![M.L_d, M.L_dq; M.L_dq, M.L_q] : Matrix (Fin 2) (Fin 2) ℝ) a b := rfl

/-- Stator flux offset vector $\psi_{dq} = [\psi_{\mathrm{pm}}, \psi_q]^\top$ (Section 3.5). -/
def PMSMParameters.fluxOffset (M : PMSMParameters) : Fin 2 → ℝ :=
  ![M.ψ_pm, M.ψ_q]

theorem PMSMParameters.fluxOffset_def (M : PMSMParameters) :
    M.fluxOffset = ![M.ψ_pm, M.ψ_q] := rfl

@[simp]
theorem PMSMParameters.fluxOffset_apply (M : PMSMParameters) (a : Fin 2) :
    M.fluxOffset a = (![M.ψ_pm, M.ψ_q] : Fin 2 → ℝ) a := rfl

/-- Affine stator flux linkage map $\lambda_{dq}(i_{dq}) = L_s i_{dq} + \psi_{dq}$
(Section 3.5). -/
def PMSMParameters.fluxMap (M : PMSMParameters) (i_dq : Fin 2 → ℝ) : Fin 2 → ℝ :=
  M.inductanceMatrix *ᵥ i_dq + M.fluxOffset

theorem PMSMParameters.fluxMap_def (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    M.fluxMap i_dq = M.inductanceMatrix *ᵥ i_dq + M.fluxOffset := rfl

@[simp]
theorem PMSMParameters.fluxMap_zero_coord (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    M.fluxMap i_dq 0 = M.L_d * i_dq 0 + M.L_dq * i_dq 1 + M.ψ_pm := by
  simp [PMSMParameters.fluxMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem PMSMParameters.fluxMap_one_coord (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    M.fluxMap i_dq 1 = M.L_dq * i_dq 0 + M.L_q * i_dq 1 + M.ψ_q := by
  simp [PMSMParameters.fluxMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Effective $d$-axis flux linkage $\psi_d^{\mathrm{eff}} := L_{rd} i_r + \psi_d$ when the WRSM
rotor current is fixed at $i_r$ (Section 3.5, line 406). -/
def ψ_d_eff (P : WRSMParameters) (i_r : ℝ) : ℝ :=
  P.L_rd * i_r + P.ψ_d

theorem ψ_d_eff_def (P : WRSMParameters) (i_r : ℝ) :
    ψ_d_eff P i_r = P.L_rd * i_r + P.ψ_d := rfl

/-- Induced 2-DOF PMSM operating parameters obtained by fixing the WRSM rotor current at $i_r$
and setting $\psi_{\mathrm{pm}} = \psi_d^{\mathrm{eff}}(i_r)$ (Section 3.5). -/
def pmsmOfWRSM (P : WRSMParameters) (i_r : ℝ) : PMSMParameters where
  L_d := P.L_d
  L_q := P.L_q
  L_dq := P.L_dq
  ψ_pm := ψ_d_eff P i_r
  ψ_q := P.ψ_q
  R_s := Matrix.of fun a b : Fin 2 ↦ P.R a.succ b.succ
  G_s := Matrix.of fun a b : Fin 2 ↦ P.G a.succ b.succ
  ω := P.ω
  i_s_rated := P.i_s_rated
  v_max := P.v_max
  T_p := P.T_p

theorem pmsmOfWRSM_def (P : WRSMParameters) (i_r : ℝ) :
    pmsmOfWRSM P i_r =
      { L_d := P.L_d
        L_q := P.L_q
        L_dq := P.L_dq
        ψ_pm := ψ_d_eff P i_r
        ψ_q := P.ψ_q
        R_s := Matrix.of fun a b : Fin 2 ↦ P.R a.succ b.succ
        G_s := Matrix.of fun a b : Fin 2 ↦ P.G a.succ b.succ
        ω := P.ω
        i_s_rated := P.i_s_rated
        v_max := P.v_max
        T_p := P.T_p } := rfl

theorem pmsmOfWRSM_fluxMap_zero_coord (P : WRSMParameters) (i_r i_d i_q : ℝ) :
    (pmsmOfWRSM P i_r).fluxMap ![i_d, i_q] 0 =
      P.toWRSMInductanceModel.fluxMap ![i_r, i_d, i_q] 1 := by
  simp [pmsmOfWRSM_def, ψ_d_eff_def]
  ring

theorem pmsmOfWRSM_fluxMap_one_coord (P : WRSMParameters) (i_r i_d i_q : ℝ) :
    (pmsmOfWRSM P i_r).fluxMap ![i_d, i_q] 1 =
      P.toWRSMInductanceModel.fluxMap ![i_r, i_d, i_q] 2 := by
  simp [pmsmOfWRSM_def]

/-- Electromagnetic torque per pole pair $\tau_p^{\mathrm{PMSM}}(i_{dq}) = i_q \lambda_d -
i_d \lambda_q$ for a PMSM (Section 3.5). -/
def pmsmTorque (M : PMSMParameters) (i_dq : Fin 2 → ℝ) : ℝ :=
  i_dq 1 * M.fluxMap i_dq 0 - i_dq 0 * M.fluxMap i_dq 1

theorem pmsmTorque_def (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    pmsmTorque M i_dq = i_dq 1 * M.fluxMap i_dq 0 - i_dq 0 * M.fluxMap i_dq 1 := rfl

/-- Squared stator voltage magnitude $\omega^2 \|\lambda_{dq}(i_{dq})\|^2$ for a PMSM
(Section 3.5). -/
def pmsmVoltage (M : PMSMParameters) (i_dq : Fin 2 → ℝ) : ℝ :=
  M.ω ^ 2 * ((M.fluxMap i_dq 0) ^ 2 + (M.fluxMap i_dq 1) ^ 2)

theorem pmsmVoltage_def (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    pmsmVoltage M i_dq = M.ω ^ 2 * ((M.fluxMap i_dq 0) ^ 2 + (M.fluxMap i_dq 1) ^ 2) := rfl

/-- Reduced electrical loss $i_{dq}^\top R_s i_{dq} + \omega^2 \lambda_{dq}(i_{dq})^\top G_s
\lambda_{dq}(i_{dq})$ for a PMSM (Section 3.5). -/
def pmsmReducedLoss (M : PMSMParameters) (i_dq : Fin 2 → ℝ) : ℝ :=
  dotProduct i_dq (M.R_s *ᵥ i_dq) +
    M.ω ^ 2 * dotProduct (M.fluxMap i_dq) (M.G_s *ᵥ M.fluxMap i_dq)

theorem pmsmReducedLoss_def (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    pmsmReducedLoss M i_dq =
      dotProduct i_dq (M.R_s *ᵥ i_dq) +
        M.ω ^ 2 * dotProduct (M.fluxMap i_dq) (M.G_s *ᵥ M.fluxMap i_dq) := rfl

/-- Current-space feasibility of $i_{dq} \in \mathbb{R}^2$ for the 2-DOF PMSM optimal current
reference problem (Section 3.5). -/
def IsPMSMFeasible (M : PMSMParameters) (i_dq : Fin 2 → ℝ) : Prop :=
  (i_dq 0) ^ 2 + (i_dq 1) ^ 2 ≤ M.i_s_rated ^ 2 ∧
  pmsmVoltage M i_dq ≤ M.v_max ^ 2 ∧
  pmsmTorque M i_dq = M.T_p

theorem isPMSMFeasible_def (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    IsPMSMFeasible M i_dq ↔
      (i_dq 0) ^ 2 + (i_dq 1) ^ 2 ≤ M.i_s_rated ^ 2 ∧
      pmsmVoltage M i_dq ≤ M.v_max ^ 2 ∧
      pmsmTorque M i_dq = M.T_p := Iff.rfl

@[simp]
theorem isPMSMFeasible_iff (M : PMSMParameters) (i_dq : Fin 2 → ℝ) :
    IsPMSMFeasible M i_dq ↔
      (i_dq 0) ^ 2 + (i_dq 1) ^ 2 ≤ M.i_s_rated ^ 2 ∧
      pmsmVoltage M i_dq ≤ M.v_max ^ 2 ∧
      pmsmTorque M i_dq = M.T_p := Iff.rfl

/-- Global optimality of $i_{dq}^\star \in \mathbb{R}^2$ for the 2-DOF PMSM optimal current
reference problem (Section 3.5). -/
def IsPMSMOptimal (M : PMSMParameters) (i_dq_star : Fin 2 → ℝ) : Prop :=
  IsPMSMFeasible M i_dq_star ∧
  ∀ i_dq : Fin 2 → ℝ, IsPMSMFeasible M i_dq →
    pmsmReducedLoss M i_dq_star ≤ pmsmReducedLoss M i_dq

theorem isPMSMOptimal_def (M : PMSMParameters) (i_dq_star : Fin 2 → ℝ) :
    IsPMSMOptimal M i_dq_star ↔
      IsPMSMFeasible M i_dq_star ∧
      ∀ i_dq : Fin 2 → ℝ, IsPMSMFeasible M i_dq →
        pmsmReducedLoss M i_dq_star ≤ pmsmReducedLoss M i_dq := Iff.rfl

@[simp]
theorem isPMSMOptimal_iff (M : PMSMParameters) (i_dq_star : Fin 2 → ℝ) :
    IsPMSMOptimal M i_dq_star ↔
      IsPMSMFeasible M i_dq_star ∧
      ∀ i_dq : Fin 2 → ℝ, IsPMSMFeasible M i_dq →
        pmsmReducedLoss M i_dq_star ≤ pmsmReducedLoss M i_dq := Iff.rfl

/-! ### Exact Fixed-$i_r$ Reduction Identities -/

/-- Exact torque identity when rotor current is fixed at $i_r$ (Section 3.5). -/
theorem wrsm_fixed_ir_torque_eq (P : WRSMParameters) (i_r i_d i_q : ℝ) :
    torqueQuad P.toWRSMInductanceModel ![i_r, i_d, i_q] =
      pmsmTorque (pmsmOfWRSM P i_r) ![i_d, i_q] := by
  rw [← torque_eq_quad, torque_apply, pmsmTorque_def,
    pmsmOfWRSM_fluxMap_zero_coord, pmsmOfWRSM_fluxMap_one_coord]
  simp

/-- Torque constraint equivalence at fixed rotor current $i_r$ (Section 3.5). -/
theorem wrsm_fixed_ir_torque_iff (P : WRSMParameters) (i_r i_d i_q : ℝ) :
    torqueQuad P.toWRSMInductanceModel ![i_r, i_d, i_q] = P.T_p ↔
      pmsmTorque (pmsmOfWRSM P i_r) ![i_d, i_q] = (pmsmOfWRSM P i_r).T_p := by
  rw [wrsm_fixed_ir_torque_eq]
  rfl

/-- Voltage constraint equivalence at fixed rotor current $i_r$ (Section 3.5). -/
theorem wrsm_fixed_ir_voltage_iff (P : WRSMParameters) (i_r i_d i_q : ℝ) :
    P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap ![i_r, i_d, i_q] 1) ^ 2 +
      (P.toWRSMInductanceModel.fluxMap ![i_r, i_d, i_q] 2) ^ 2) ≤ P.v_max ^ 2 ↔
      pmsmVoltage (pmsmOfWRSM P i_r) ![i_d, i_q] ≤ (pmsmOfWRSM P i_r).v_max ^ 2 := by
  simp only [pmsmVoltage_def, pmsmOfWRSM_fluxMap_zero_coord, pmsmOfWRSM_fluxMap_one_coord]
  rfl

/-- Quadratic voltage-limit equivalence `voltageQuad P ![i_r, i_d, i_q] ≤ 0` at fixed $i_r$
when $\omega \neq 0$ (Section 3.5). -/
theorem wrsm_fixed_ir_voltageQuad_iff (P : WRSMParameters) (hω : P.ω ≠ 0) (i_r i_d i_q : ℝ) :
    voltageQuad P ![i_r, i_d, i_q] ≤ 0 ↔
      pmsmVoltage (pmsmOfWRSM P i_r) ![i_d, i_q] ≤ (pmsmOfWRSM P i_r).v_max ^ 2 := by
  rw [← voltage_constraint_iff_quad P hω, wrsm_fixed_ir_voltage_iff]

/-- Block-diagonal separation between the rotor coordinate $0$ and the stator coordinates
$(1, 2)$ in a $3 \times 3$ loss matrix. -/
def IsRotorStatorBlockDiag (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ a : Fin 2, A 0 a.succ = 0 ∧ A a.succ 0 = 0

theorem isRotorStatorBlockDiag_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsRotorStatorBlockDiag A ↔ ∀ a : Fin 2, A 0 a.succ = 0 ∧ A a.succ 0 = 0 := Iff.rfl

/-- Exact reduced-loss decomposition at fixed rotor current $i_r$: when $R$ and $G$ separate
rotor and stator coordinates with symmetric $G$ and zero DC rotor core-loss conductance
$G_{rr} = 0$, the WRSM reduced loss equals the constant rotor copper loss $R_{rr} i_r^2$ plus
the induced 2-DOF PMSM reduced loss (Section 3.5). -/
theorem wrsm_fixed_ir_loss_eq (P : WRSMParameters)
    (hR_diag : IsRotorStatorBlockDiag P.R)
    (hG_diag : IsRotorStatorBlockDiag P.G)
    (hG_symm : P.G.IsSymm)
    (hG00 : P.G 0 0 = 0)
    (i_r i_d i_q : ℝ) :
    reducedLoss P ![i_r, i_d, i_q] =
      P.R 0 0 * i_r ^ 2 + pmsmReducedLoss (pmsmOfWRSM P i_r) ![i_d, i_q] := by
  have hR01 : P.R 0 1 = 0 := (hR_diag 0).1
  have hR10 : P.R 1 0 = 0 := (hR_diag 0).2
  have hR02 : P.R 0 2 = 0 := (hR_diag 1).1
  have hR20 : P.R 2 0 = 0 := (hR_diag 1).2
  have hG01 : P.G 0 1 = 0 := (hG_diag 0).1
  have hG10 : P.G 1 0 = 0 := (hG_diag 0).2
  have hG02 : P.G 0 2 = 0 := (hG_diag 1).1
  have hG20 : P.G 2 0 = 0 := (hG_diag 1).2
  rw [← totalLoss_eq_reducedLoss P hG_symm]
  simp only [totalLoss_def, pmsmReducedLoss_def, pmsmOfWRSM_def, ψ_d_eff_def,
    PMSMParameters.fluxMap_zero_coord, PMSMParameters.fluxMap_one_coord,
    WRSMInductanceModel.fluxMap_one_coord, WRSMInductanceModel.fluxMap_two_coord,
    dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hR01, hR10, hR02, hR20, hG00, hG01, hG10, hG02, hG20]
  ring

/-- **Rotor-constrained WRSM reduction to PMSM** (Section 3.5): when $0 \le i_{r,\mathrm{r}}$,
fixing the rotor current at either active bound $i_r = 0$ (constraint (C1) binding) or
$i_r = i_{r,\mathrm{r}}$ (constraint (C2) binding) makes WRSM current-space feasibility
equivalent to 2-DOF PMSM feasibility `IsPMSMFeasible (pmsmOfWRSM P i_r)`. -/
theorem wrsm_rotor_constrained_iff_pmsm (P : WRSMParameters)
    (hir_rated : 0 ≤ P.i_r_rated) (his_rated : 0 ≤ P.i_s_rated) (hv_max : 0 ≤ P.v_max)
    (i_d i_q : ℝ) :
    (IsCurrentFeasible P ![0, i_d, i_q] ↔ IsPMSMFeasible (pmsmOfWRSM P 0) ![i_d, i_q]) ∧
    (IsCurrentFeasible P ![P.i_r_rated, i_d, i_q] ↔
      IsPMSMFeasible (pmsmOfWRSM P P.i_r_rated) ![i_d, i_q]) := by
  rw [isCurrentFeasible_iff_sq P his_rated hv_max, isCurrentFeasible_iff_sq P his_rated hv_max]
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨_, _, his, hv, ht⟩
      exact ⟨his, (wrsm_fixed_ir_voltage_iff P 0 i_d i_q).mp hv,
        (wrsm_fixed_ir_torque_iff P 0 i_d i_q).mp ht⟩
    · rintro ⟨his, hv, ht⟩
      exact ⟨le_rfl, by simpa using hir_rated, his,
        (wrsm_fixed_ir_voltage_iff P 0 i_d i_q).mpr hv,
        (wrsm_fixed_ir_torque_iff P 0 i_d i_q).mpr ht⟩
  · constructor
    · rintro ⟨_, _, his, hv, ht⟩
      exact ⟨his, (wrsm_fixed_ir_voltage_iff P P.i_r_rated i_d i_q).mp hv,
        (wrsm_fixed_ir_torque_iff P P.i_r_rated i_d i_q).mp ht⟩
    · rintro ⟨his, hv, ht⟩
      exact ⟨hir_rated, by simp [abs_of_nonneg hir_rated], his,
        (wrsm_fixed_ir_voltage_iff P P.i_r_rated i_d i_q).mpr hv,
        (wrsm_fixed_ir_torque_iff P P.i_r_rated i_d i_q).mpr ht⟩

/-- **Constrained optimality equivalence for the PMSM reduction** (Section 3.5): under separable
rotor/stator loss matrices with $G_{rr} = 0$ and nonnegative current/voltage ratings, optimizing
over WRSM feasible currents with $i_r = 0$ (C1 binding) or $i_r = i_{r,\mathrm{r}}$ (C2 binding)
is equivalent to global optimality `IsPMSMOptimal` in the induced 2-DOF PMSM problem. -/
theorem wrsm_rotor_constrained_opt_iff_pmsm (P : WRSMParameters)
    (hR_diag : IsRotorStatorBlockDiag P.R)
    (hG_diag : IsRotorStatorBlockDiag P.G)
    (hG_symm : P.G.IsSymm)
    (hG00 : P.G 0 0 = 0)
    (hir_rated : 0 ≤ P.i_r_rated) (his_rated : 0 ≤ P.i_s_rated) (hv_max : 0 ≤ P.v_max)
    (id_star iq_star : ℝ) :
    ((IsCurrentFeasible P ![0, id_star, iq_star] ∧
        ∀ i : Fin 3 → ℝ, IsCurrentFeasible P i → i 0 = 0 →
          reducedLoss P ![0, id_star, iq_star] ≤ reducedLoss P i) ↔
      IsPMSMOptimal (pmsmOfWRSM P 0) ![id_star, iq_star]) ∧
    ((IsCurrentFeasible P ![P.i_r_rated, id_star, iq_star] ∧
        ∀ i : Fin 3 → ℝ, IsCurrentFeasible P i → i 0 = P.i_r_rated →
          reducedLoss P ![P.i_r_rated, id_star, iq_star] ≤ reducedLoss P i) ↔
      IsPMSMOptimal (pmsmOfWRSM P P.i_r_rated) ![id_star, iq_star]) := by
  have hiff := fun i_d i_q ↦
    wrsm_rotor_constrained_iff_pmsm P hir_rated his_rated hv_max i_d i_q
  have hloss := fun i_r i_d i_q ↦
    wrsm_fixed_ir_loss_eq P hR_diag hG_diag hG_symm hG00 i_r i_d i_q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(hiff id_star iq_star).1.mp hfeas, fun i_dq hi_dq ↦ ?_⟩
    have hi_vec : i_dq = ![i_dq 0, i_dq 1] := by
      ext a; fin_cases a <;> rfl
    rw [hi_vec] at hi_dq ⊢
    have hle := hmin ![0, i_dq 0, i_dq 1] ((hiff (i_dq 0) (i_dq 1)).1.mpr hi_dq) rfl
    rw [hloss 0 id_star iq_star, hloss 0 (i_dq 0) (i_dq 1)] at hle
    linarith
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(hiff id_star iq_star).1.mpr hfeas, fun i hi hi0 ↦ ?_⟩
    have hi_vec : i = ![0, i 1, i 2] := by
      ext a; fin_cases a
      · exact hi0
      · rfl
      · rfl
    rw [hi_vec] at hi ⊢
    have hle := hmin ![i 1, i 2] ((hiff (i 1) (i 2)).1.mp hi)
    rw [hloss 0 id_star iq_star, hloss 0 (i 1) (i 2)]
    linarith
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(hiff id_star iq_star).2.mp hfeas, fun i_dq hi_dq ↦ ?_⟩
    have hi_vec : i_dq = ![i_dq 0, i_dq 1] := by
      ext a; fin_cases a <;> rfl
    rw [hi_vec] at hi_dq ⊢
    have hle := hmin ![P.i_r_rated, i_dq 0, i_dq 1] ((hiff (i_dq 0) (i_dq 1)).2.mpr hi_dq) rfl
    rw [hloss P.i_r_rated id_star iq_star, hloss P.i_r_rated (i_dq 0) (i_dq 1)] at hle
    linarith
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(hiff id_star iq_star).2.mpr hfeas, fun i hi hir ↦ ?_⟩
    have hi_vec : i = ![P.i_r_rated, i 1, i 2] := by
      ext a; fin_cases a
      · exact hir
      · rfl
      · rfl
    rw [hi_vec] at hi ⊢
    have hle := hmin ![i 1, i 2] ((hiff (i 1) (i 2)).2.mp hi)
    rw [hloss P.i_r_rated id_star iq_star, hloss P.i_r_rated (i 1) (i 2)]
    linarith

/-! ### Unified Five-Regime Active-Constraint Classification -/

/-- **Regime 1 — Torque-Only Regime (Cruise)** (Section 3.1): all four inequality constraints
(C1)–(C4) are strictly slack ($0 < i_r < i_{r,\mathrm{r}}$, $\|i_{dq}\|^2 < i_{s,\mathrm{r}}^2$,
and $i^\top Q_v i + q_v^\top i + c_v < 0$) while torque equality (C5) holds. -/
def RegimeCruise (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  0 < i 0 ∧
  i 0 < P.i_r_rated ∧
  (i 1) ^ 2 + (i 2) ^ 2 < P.i_s_rated ^ 2 ∧
  voltageQuad P i < 0 ∧
  torqueQuad P.toWRSMInductanceModel i = P.T_p

theorem regimeCruise_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    RegimeCruise P i ↔
      0 < i 0 ∧
      i 0 < P.i_r_rated ∧
      (i 1) ^ 2 + (i 2) ^ 2 < P.i_s_rated ^ 2 ∧
      voltageQuad P i < 0 ∧
      torqueQuad P.toWRSMInductanceModel i = P.T_p := Iff.rfl

/-- **Regime 2 — Stator Current Constrained Regime (Launch Control)** (Section 3.2): stator
current limit (C3) binds ($\|i_{dq}\|^2 = i_{s,\mathrm{r}}^2$), rotor limits (C1)–(C2) and
voltage limit (C4) are strictly slack, and torque equality (C5) holds. -/
def RegimeLaunch (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  0 < i 0 ∧
  i 0 < P.i_r_rated ∧
  (i 1) ^ 2 + (i 2) ^ 2 = P.i_s_rated ^ 2 ∧
  voltageQuad P i < 0 ∧
  torqueQuad P.toWRSMInductanceModel i = P.T_p

theorem regimeLaunch_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    RegimeLaunch P i ↔
      0 < i 0 ∧
      i 0 < P.i_r_rated ∧
      (i 1) ^ 2 + (i 2) ^ 2 = P.i_s_rated ^ 2 ∧
      voltageQuad P i < 0 ∧
      torqueQuad P.toWRSMInductanceModel i = P.T_p := Iff.rfl

/-- **Regime 3 — Voltage-Constrained Regime (Fast Driving)** (Section 3.3): voltage limit (C4)
binds ($i^\top Q_v i + q_v^\top i + c_v = 0$), current limits (C1)–(C3) are strictly slack, and
torque equality (C5) holds. -/
def RegimeFastDriving (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  0 < i 0 ∧
  i 0 < P.i_r_rated ∧
  (i 1) ^ 2 + (i 2) ^ 2 < P.i_s_rated ^ 2 ∧
  voltageQuad P i = 0 ∧
  torqueQuad P.toWRSMInductanceModel i = P.T_p

theorem regimeFastDriving_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    RegimeFastDriving P i ↔
      0 < i 0 ∧
      i 0 < P.i_r_rated ∧
      (i 1) ^ 2 + (i 2) ^ 2 < P.i_s_rated ^ 2 ∧
      voltageQuad P i = 0 ∧
      torqueQuad P.toWRSMInductanceModel i = P.T_p := Iff.rfl

/-- **Regime 4 — Fully Constrained Regime (Forceful Fast Driving)** (Section 3.4): both stator
current limit (C3) and voltage limit (C4) bind, rotor limits (C1)–(C2) are strictly slack, and
torque equality (C5) holds. -/
def RegimeForcefulFast (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  0 < i 0 ∧
  i 0 < P.i_r_rated ∧
  (i 1) ^ 2 + (i 2) ^ 2 = P.i_s_rated ^ 2 ∧
  voltageQuad P i = 0 ∧
  torqueQuad P.toWRSMInductanceModel i = P.T_p

theorem regimeForcefulFast_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    RegimeForcefulFast P i ↔
      0 < i 0 ∧
      i 0 < P.i_r_rated ∧
      (i 1) ^ 2 + (i 2) ^ 2 = P.i_s_rated ^ 2 ∧
      voltageQuad P i = 0 ∧
      torqueQuad P.toWRSMInductanceModel i = P.T_p := Iff.rfl

/-- **Regime 5 — Rotor Current Constrained Regime (PMSM Case)** (Section 3.5): $i$ is feasible
and at least one rotor current bound (C1) ($i_r = 0$) or (C2) ($i_r = i_{r,\mathrm{r}}$) binds. -/
def RegimeRotorConstrained (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  IsCurrentFeasible P i ∧ (i 0 = 0 ∨ i 0 = P.i_r_rated)

theorem regimeRotorConstrained_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    RegimeRotorConstrained P i ↔
      IsCurrentFeasible P i ∧ (i 0 = 0 ∨ i 0 = P.i_r_rated) := Iff.rfl

/-- **Unified Regime Classification Theorem** (Section 3): whenever $0 \le i_{r,\mathrm{r}}$,
$0 \le i_{s,\mathrm{r}}$, $0 \le v_{\max}$, and $\omega \neq 0$, every current-space feasible
operating point $i \in \mathbb{R}^3$ (`IsCurrentFeasible P i`) belongs to at least one of the
five active-constraint driving regimes (`RegimeCruise`, `RegimeLaunch`, `RegimeFastDriving`,
`RegimeForcefulFast`, or `RegimeRotorConstrained`). -/
theorem unified_regime_classification (P : WRSMParameters)
    (_hir : 0 ≤ P.i_r_rated) (his : 0 ≤ P.i_s_rated) (hv : 0 ≤ P.v_max)
    (hω : P.ω ≠ 0) {i : Fin 3 → ℝ} (hi : IsCurrentFeasible P i) :
    RegimeCruise P i ∨
    RegimeLaunch P i ∨
    RegimeFastDriving P i ∨
    RegimeForcefulFast P i ∨
    RegimeRotorConstrained P i := by
  have hfeas : IsCurrentFeasible P i := hi
  rcases (isCurrentFeasible_iff_sq P his hv i).mp hi with ⟨hir0, hir_abs, his_le, hv_le_raw, ht⟩
  have hir_le : i 0 ≤ P.i_r_rated := by
    rwa [abs_of_nonneg hir0] at hir_abs
  have hv_le : voltageQuad P i ≤ 0 :=
    (voltage_constraint_iff_quad P hω i).mp hv_le_raw
  rcases eq_or_lt_of_le hir0 with hir_eq0 | hir_pos
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfeas, Or.inl hir_eq0.symm⟩)))
  · rcases eq_or_lt_of_le hir_le with hir_eq_max | hir_lt_max
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfeas, Or.inr hir_eq_max⟩)))
    · rcases eq_or_lt_of_le his_le with his_eq | his_lt
      · rcases eq_or_lt_of_le hv_le with hv_eq | hv_lt
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hir_pos, hir_lt_max, his_eq, hv_eq, ht⟩)))
        · exact Or.inr (Or.inl ⟨hir_pos, hir_lt_max, his_eq, hv_lt, ht⟩)
      · rcases eq_or_lt_of_le hv_le with hv_eq | hv_lt
        · exact Or.inr (Or.inr (Or.inl ⟨hir_pos, hir_lt_max, his_lt, hv_eq, ht⟩))
        · exact Or.inl ⟨hir_pos, hir_lt_max, his_lt, hv_lt, ht⟩

/-- Every point in any of the five active-constraint regimes is current-space feasible
(`IsCurrentFeasible P i`) when $0 \le i_{s,\mathrm{r}}$, $0 \le v_{\max}$, and $\omega \neq 0$. -/
theorem regime_implies_isCurrentFeasible (P : WRSMParameters)
    (his : 0 ≤ P.i_s_rated) (hv : 0 ≤ P.v_max) (hω : P.ω ≠ 0) {i : Fin 3 → ℝ}
    (hreg : RegimeCruise P i ∨ RegimeLaunch P i ∨ RegimeFastDriving P i ∨
      RegimeForcefulFast P i ∨ RegimeRotorConstrained P i) :
    IsCurrentFeasible P i := by
  rcases hreg with h | h | h | h | h
  · rw [isCurrentFeasible_iff_sq P his hv]
    exact ⟨h.1.le, by rw [abs_of_nonneg h.1.le]; exact h.2.1.le, h.2.2.1.le,
      (voltage_constraint_iff_quad P hω i).mpr h.2.2.2.1.le, h.2.2.2.2⟩
  · rw [isCurrentFeasible_iff_sq P his hv]
    exact ⟨h.1.le, by rw [abs_of_nonneg h.1.le]; exact h.2.1.le, h.2.2.1.le,
      (voltage_constraint_iff_quad P hω i).mpr h.2.2.2.1.le, h.2.2.2.2⟩
  · rw [isCurrentFeasible_iff_sq P his hv]
    exact ⟨h.1.le, by rw [abs_of_nonneg h.1.le]; exact h.2.1.le, h.2.2.1.le,
      (voltage_constraint_iff_quad P hω i).mpr h.2.2.2.1.le, h.2.2.2.2⟩
  · rw [isCurrentFeasible_iff_sq P his hv]
    exact ⟨h.1.le, by rw [abs_of_nonneg h.1.le]; exact h.2.1.le, h.2.2.1.le,
      (voltage_constraint_iff_quad P hω i).mpr h.2.2.2.1.le, h.2.2.2.2⟩
  · exact h.1

/-- The five active-constraint regimes are pairwise mutually exclusive. -/
theorem regimes_pairwise_disjoint (P : WRSMParameters) (i : Fin 3 → ℝ) :
    ¬ (RegimeCruise P i ∧ RegimeLaunch P i) ∧
    ¬ (RegimeCruise P i ∧ RegimeFastDriving P i) ∧
    ¬ (RegimeCruise P i ∧ RegimeForcefulFast P i) ∧
    ¬ (RegimeCruise P i ∧ RegimeRotorConstrained P i) ∧
    ¬ (RegimeLaunch P i ∧ RegimeFastDriving P i) ∧
    ¬ (RegimeLaunch P i ∧ RegimeForcefulFast P i) ∧
    ¬ (RegimeLaunch P i ∧ RegimeRotorConstrained P i) ∧
    ¬ (RegimeFastDriving P i ∧ RegimeForcefulFast P i) ∧
    ¬ (RegimeFastDriving P i ∧ RegimeRotorConstrained P i) ∧
    ¬ (RegimeForcefulFast P i ∧ RegimeRotorConstrained P i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; linarith [h1.2.2.1, h2.2.2.1]
  · rintro ⟨h1, h2⟩; linarith [h1.2.2.2.1, h2.2.2.2.1]
  · rintro ⟨h1, h2⟩; linarith [h1.2.2.1, h2.2.2.1]
  · rintro ⟨h1, h2⟩; rcases h2.2 with h0 | hmax <;> linarith [h1.1, h1.2.1]
  · rintro ⟨h1, h2⟩; linarith [h1.2.2.1, h2.2.2.1]
  · rintro ⟨h1, h2⟩; linarith [h1.2.2.2.1, h2.2.2.2.1]
  · rintro ⟨h1, h2⟩; rcases h2.2 with h0 | hmax <;> linarith [h1.1, h1.2.1]
  · rintro ⟨h1, h2⟩; linarith [h1.2.2.1, h2.2.2.1]
  · rintro ⟨h1, h2⟩; rcases h2.2 with h0 | hmax <;> linarith [h1.1, h1.2.1]
  · rintro ⟨h1, h2⟩; rcases h2.2 with h0 | hmax <;> linarith [h1.1, h1.2.1]

end Papers.arxiv_2604_17165
