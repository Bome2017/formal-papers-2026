module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Leonardo Colombo,
   "Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs",
   arXiv:2609.19362 (v1), https://arxiv.org/abs/2609.19362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_19362.ExtendedBarriers

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Algebra.Order.Star.Real

/-!
# Singularity Removal and Fourth-Order Torque-Aware Safety

Formalizes the singularity-removal theorem for the dynamically extended input channel
(Section III-A, Theorem 3.1 and Remark 3.2) and the QP well-posedness, forward-invariance,
collision-avoidance, actuator-bound, and nominal-input-recovery guarantees of the torque-aware
quadratic program (Section III-B, Theorem 3.3) from Omayra Yago Nieto and Leonardo Colombo,
*"Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs"*
(`arXiv:2609.19362v1`).

## Main declarations

- `maxEigenvalue3`, `inv_mulVec_norm_ge_of_posDef`: largest eigenvalue $\lambda_{\max}(J) > 0$
  of a $3 \times 3$ symmetric positive-definite inertia matrix $J \succ 0$ and the spectral
  lower bound $\|J^{-1} u\| \ge \lambda_{\max}(J)^{-1} \|u\|$.
- `pairInputScaleMatrix`, `agentInputScaleMatrix`, `teamInputScaleMatrix`,
  `extendedInputScaledRow`, `fullExtendedInputScaledRow`, `extendedInputEffectiveness`:
  positive-definite characteristic scaling matrices $S_{ij}, S_i, S \succ 0$ and scaled
  input rows $A_{ij}^{\mathrm{ext}, S}(z) = A_{ij}^{\mathrm{ext}}(z) S_{ij}$.
- `singularity_removal_and_uniform_bound`, `reference_relativeDegreeFour`,
  `remark_3_2_singularity_channel`: Theorem 3.1 (`thm:singularity_removal`), uniform relative
  degree four along reference dynamics, and Remark 3.2.
- `scalar_comparison_principle`: nonlinear comparison principle $\dot{y}(t) \ge -\alpha(y(t)),
  y(0) \ge 0 \implies y(t) \ge 0$ for any `ODE.IsExtendedClassK` function $\alpha$.
- `torqueAwareQPObj`, `IsTorqueAwareQPOpt`, `existsUnique_isTorqueAwareQPOpt`: QP objective,
  optimality predicate, and existence/uniqueness of minimizers for positive-definite Hessian
  $H \succ 0$ over closed convex $\mathcal{W}_a(z)$.
- `collisionSafeSet`, `extendedSafeSetH`, `extendedSafeSetF`,
  `extendedSafeSetH_subset_collisionSafeSet`, `torqueAwareQP_safety_and_nominal_recovery`:
  Theorem 3.3 (`thm:sf_safety`), proving forward invariance of $\mathcal{C}_{\mathrm{H}} \cap
  \mathcal{C}_f$, collision avoidance $\|p_i(t) - p_j(t)\| \ge d_{\min}$, thrust bounds
  $f_i(t) \in [f_i^{\min}, f_i^{\max}]$, and exact nominal recovery $w^\star = w^{\mathrm{nom}}$.

## Source correspondence

- `paper.tex`:
  - Eqs. `\eqref{eq:gamma_ext_bound}`, `\eqref{eq:gamma_ext_uniform_bound}`, Theorem 3.1
    (`thm:singularity_removal`), and Remark 3.2 (lines 661–779)
  - Eq. `\eqref{eq:extended_qp}`, safe sets $\mathcal{C}, \mathcal{C}_{\mathrm{H}},
    \mathcal{C}_f$, and Theorem 3.3 (`thm:sf_safety`) (lines 928–1013)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19362

open scoped InnerProductSpace Matrix BigOperators Topology

/-- Largest eigenvalue $\lambda_{\max}(J)$ of a $3 \times 3$ positive-definite symmetric
inertia matrix $J \succ 0$. -/
noncomputable def maxEigenvalue3 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ hJ.1.eigenvalues k)

theorem maxEigenvalue3_def {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    maxEigenvalue3 hJ =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ hJ.1.eigenvalues k) := by rfl

theorem maxEigenvalue3_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    0 < maxEigenvalue3 hJ := by
  have h0 : 0 < hJ.1.eigenvalues 0 := hJ.eigenvalues_pos 0
  exact h0.trans_le (Finset.le_sup' (fun k : Fin 3 ↦ hJ.1.eigenvalues k) (Finset.mem_univ 0))

/-- Spectral upper bound $\|J v\| \le \lambda_{\max}(J) \|v\|$ for a $3 \times 3$
positive-definite symmetric matrix $J \succ 0$. -/
theorem mulVec_norm_le_maxEigenvalue3 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (v : Vec3) :
    ‖WithLp.toLp 2 (J *ᵥ v.ofLp)‖ ≤ maxEigenvalue3 hJ * ‖v‖ := by
  let b := hJ.1.eigenvectorBasis
  have hlam_max_nonneg : 0 ≤ maxEigenvalue3 hJ := (maxEigenvalue3_pos hJ).le
  have hsq : ‖WithLp.toLp 2 (J *ᵥ v.ofLp)‖ ^ 2 ≤ (maxEigenvalue3 hJ * ‖v‖) ^ 2 := by
    have hv_norm : ‖v‖ ^ 2 = ∑ k : Fin 3, (b.repr v k) ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hJv_coord : ∀ k : Fin 3,
        b.repr (WithLp.toLp 2 (J *ᵥ v.ofLp)) k = hJ.1.eigenvalues k * b.repr v k := fun k ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have hsymm : Jᵀ = J := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hJ.1
      have heig : J *ᵥ (b k).ofLp = hJ.1.eigenvalues k • (b k).ofLp :=
        hJ.1.mulVec_eigenvectorBasis k
      have hinner : ⟪b k, WithLp.toLp 2 (J *ᵥ v.ofLp)⟫_ℝ =
          ⟪WithLp.toLp 2 (J *ᵥ (b k).ofLp), v⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hrc : J r c = J c r := by
          have := congr_fun (congr_fun hsymm c) r
          simpa [Matrix.transpose_apply] using this
        rw [hrc]; ring
      rw [hinner, heig]
      have hsmul_lp : (WithLp.toLp 2 (hJ.1.eigenvalues k • (b k).ofLp) : Vec3) =
          hJ.1.eigenvalues k • b k := rfl
      rw [hsmul_lp, inner_smul_left, RCLike.conj_to_real]
    have hJv_norm : ‖WithLp.toLp 2 (J *ᵥ v.ofLp)‖ ^ 2 =
        ∑ k : Fin 3, (hJ.1.eigenvalues k * b.repr v k) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [hJv_coord k, Real.norm_eq_abs, sq_abs]
    rw [hJv_norm, mul_pow, hv_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : 0 ≤ hJ.1.eigenvalues k := (hJ.eigenvalues_pos k).le
    have hk_le : hJ.1.eigenvalues k ≤ maxEigenvalue3 hJ :=
      Finset.le_sup' (fun j : Fin 3 ↦ hJ.1.eigenvalues j) (Finset.mem_univ k)
    have hsq_le : (hJ.1.eigenvalues k) ^ 2 ≤ (maxEigenvalue3 hJ) ^ 2 := by nlinarith
    calc (hJ.1.eigenvalues k * b.repr v k) ^ 2
        = (hJ.1.eigenvalues k) ^ 2 * (b.repr v k) ^ 2 := by ring
      _ ≤ (maxEigenvalue3 hJ) ^ 2 * (b.repr v k) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (J *ᵥ v.ofLp)),
    mul_nonneg hlam_max_nonneg (norm_nonneg v)]

/-- Spectral lower bound $\|J^{-1} u\| \ge \lambda_{\max}(J)^{-1} \|u\|$ for a $3 \times 3$
positive-definite symmetric matrix $J \succ 0$. -/
theorem inv_mulVec_norm_ge_of_posDef {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (u : Vec3) :
    ‖u‖ / maxEigenvalue3 hJ ≤ ‖WithLp.toLp 2 (J⁻¹ *ᵥ u.ofLp)‖ := by
  have : Invertible J := hJ.isUnit.invertible
  have hmul : WithLp.toLp 2 (J *ᵥ (WithLp.toLp 2 (J⁻¹ *ᵥ u.ofLp) : Vec3).ofLp) = u := by
    ext k
    change (J *ᵥ (J⁻¹ *ᵥ u.ofLp)) k = u.ofLp k
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible J, Matrix.one_mulVec]
  have hle := mulVec_norm_le_maxEigenvalue3 hJ (WithLp.toLp 2 (J⁻¹ *ᵥ u.ofLp))
  rw [hmul] at hle
  rw [div_le_iff₀ (maxEigenvalue3_pos hJ)]
  linarith

/-! ### Torque-Aware Singularity Removal (Section III-A, Theorem 3.1) -/

/-- Characteristic diagonal scaling weights $(s_{\nu,i}, s_{\nu,j}, s_{\tau,i}, s_{\tau,i},
s_{\tau,i}, s_{\tau,j}, s_{\tau,j}, s_{\tau,j})$ for edge $(i, j)$. -/
def pairInputScaleVec {N : ℕ} (sNu sTau : Fin N → ℝ) (i j : Fin N) : Fin 8 → ℝ :=
  ![sNu i, sNu j, sTau i, sTau i, sTau i, sTau j, sTau j, sTau j]

/-- Pairwise characteristic scaling matrix
$S_{ij} = \mathrm{diag}(s_{\nu,i}, s_{\nu,j}, s_{\tau,i} I_3, s_{\tau,j} I_3) \succ 0$
(Section III-A). -/
def pairInputScaleMatrix {N : ℕ} (sNu sTau : Fin N → ℝ) (i j : Fin N) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal (pairInputScaleVec sNu sTau i j)

theorem pairInputScaleMatrix_def {N : ℕ} (sNu sTau : Fin N → ℝ) (i j : Fin N) :
    pairInputScaleMatrix sNu sTau i j = Matrix.diagonal (pairInputScaleVec sNu sTau i j) := by
  rfl

theorem pairInputScaleMatrix_posDef {N : ℕ} {sNu sTau : Fin N → ℝ}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k) (i j : Fin N) :
    (pairInputScaleMatrix sNu sTau i j).PosDef := by
  rw [pairInputScaleMatrix_def, Matrix.posDef_diagonal_iff]
  intro r; fin_cases r <;> simp [pairInputScaleVec, hsNu, hsTau]

/-- Single-agent characteristic scaling weights
$(s_{\nu,i}, s_{\tau,i}, s_{\tau,i}, s_{\tau,i})$. -/
def agentInputScaleVec {N : ℕ} (sNu sTau : Fin N → ℝ) (i : Fin N) : Fin 4 → ℝ :=
  ![sNu i, sTau i, sTau i, sTau i]

/-- Agent-wise diagonal scaling block $S_i = \mathrm{diag}(s_{\nu,i}, s_{\tau,i} I_3) \succ 0$
(Section IV-B and Section V). -/
def agentInputScaleMatrix {N : ℕ} (sNu sTau : Fin N → ℝ) (i : Fin N) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (agentInputScaleVec sNu sTau i)

theorem agentInputScaleMatrix_def {N : ℕ} (sNu sTau : Fin N → ℝ) (i : Fin N) :
    agentInputScaleMatrix sNu sTau i = Matrix.diagonal (agentInputScaleVec sNu sTau i) := by rfl

theorem agentInputScaleMatrix_posDef {N : ℕ} {sNu sTau : Fin N → ℝ}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k) (i : Fin N) :
    (agentInputScaleMatrix sNu sTau i).PosDef := by
  rw [agentInputScaleMatrix_def, Matrix.posDef_diagonal_iff]
  intro k; fin_cases k <;> simp [agentInputScaleVec, hsNu, hsTau]

/-- Global characteristic diagonal scaling weights restricting to `agentInputScaleVec` on each
agent block `i`. -/
def teamInputScaleVec {N : ℕ} (sNu sTau : Fin N → ℝ) (r : Fin (4 * N)) : ℝ :=
  agentInputScaleVec sNu sTau ⟨r.1 / 4, by omega⟩ ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩

@[simp]
theorem teamInputScaleVec_agentCoordIndex {N : ℕ} (sNu sTau : Fin N → ℝ) (i : Fin N) (k : Fin 4) :
    teamInputScaleVec sNu sTau (agentCoordIndex i k) = agentInputScaleVec sNu sTau i k := by
  dsimp [teamInputScaleVec]
  have hk : k.1 < 4 := k.isLt
  have hi : (⟨(4 * i.1 + k.1) / 4, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
  have hk' : (⟨(4 * i.1 + k.1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = k :=
    Fin.ext (by dsimp; omega)
  simp only [agentCoordIndex_val]
  rw [hi, hk']

/-- Global block-diagonal scaling matrix $S = \mathrm{diag}(S_1, \dots, S_N) \succ 0$ whose
pairwise restriction is $S_{ij}$ (Section IV). -/
def teamInputScaleMatrix {N : ℕ} (sNu sTau : Fin N → ℝ) :
    Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ :=
  Matrix.diagonal (teamInputScaleVec sNu sTau)

theorem teamInputScaleMatrix_def {N : ℕ} (sNu sTau : Fin N → ℝ) :
    teamInputScaleMatrix sNu sTau = Matrix.diagonal (teamInputScaleVec sNu sTau) := by rfl

theorem teamInputScaleMatrix_posDef {N : ℕ} {sNu sTau : Fin N → ℝ}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k) :
    (teamInputScaleMatrix sNu sTau).PosDef := by
  rw [teamInputScaleMatrix_def, Matrix.posDef_diagonal_iff]
  intro r
  change 0 < agentInputScaleVec sNu sTau ⟨r.1 / 4, by omega⟩
    ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩
  generalize (⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = q
  fin_cases q <;> simp [agentInputScaleVec, hsNu, hsTau]

theorem teamInputScaleMatrix_inv_mulVec_mulVec {N : ℕ} {sNu sTau : Fin N → ℝ}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k) (w : EuclideanSpace ℝ (Fin (4 * N))) :
    WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ
      ((teamInputScaleMatrix sNu sTau)⁻¹ *ᵥ w.ofLp)) = w := by
  have : Invertible (teamInputScaleMatrix sNu sTau) :=
    (teamInputScaleMatrix_posDef hsNu hsTau).isUnit.invertible
  ext r
  change (teamInputScaleMatrix sNu sTau *ᵥ ((teamInputScaleMatrix sNu sTau)⁻¹ *ᵥ w.ofLp)) r =
    w.ofLp r
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

/-- Scaled pairwise extended input row
$A_{ij}^{\mathrm{ext}, S}(z) = A_{ij}^{\mathrm{ext}}(z) S_{ij} \in \mathbb{R}^8$
where $S_{ij} = \mathrm{diag}(s_{\nu,i}, s_{\nu,j}, s_{\tau,i} I_3, s_{\tau,j} I_3)$. -/
noncomputable def extendedInputScaledRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : EuclideanSpace ℝ (Fin 8) :=
  let row := extendedInputRow m J z i j
  WithLp.toLp 2 ![
    row 0 * sNu i,
    row 1 * sNu j,
    row 2 * sTau i,
    row 3 * sTau i,
    row 4 * sTau i,
    row 5 * sTau j,
    row 6 * sTau j,
    row 7 * sTau j
  ]

theorem extendedInputScaledRow_eq_mulVec {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    extendedInputScaledRow m J sNu sTau z i j =
      WithLp.toLp 2 (pairInputScaleMatrix sNu sTau i j *ᵥ (extendedInputRow m J z i j).ofLp) := by
  ext r
  change extendedInputScaledRow m J sNu sTau z i j r =
    (Matrix.diagonal (pairInputScaleVec sNu sTau i j) *ᵥ (extendedInputRow m J z i j).ofLp) r
  rw [Matrix.mulVec_diagonal]
  fin_cases r <;> simp [extendedInputScaledRow, pairInputScaleVec, mul_comm]

theorem inner_extendedInputScaledRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) (wBar : EuclideanSpace ℝ (Fin 8)) :
    ⟪extendedInputScaledRow m J sNu sTau z i j, wBar⟫_ℝ =
      ⟪extendedInputRow m J z i j,
        WithLp.toLp 2 (pairInputScaleMatrix sNu sTau i j *ᵥ wBar.ofLp)⟫_ℝ := by
  rw [extendedInputScaledRow_eq_mulVec]
  simp only [pairInputScaleMatrix_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Scaled full-team extended input row $\bar{A}_{ij}^{\mathrm{ext}}(z) S \in \mathbb{R}^{4N}$. -/
noncomputable def fullExtendedInputScaledRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : EuclideanSpace ℝ (Fin (4 * N)) :=
  WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ (fullExtendedInputRow m J z i j).ofLp)

theorem fullExtendedInputScaledRow_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    fullExtendedInputScaledRow m J sNu sTau z i j =
      WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ (fullExtendedInputRow m J z i j).ofLp) := by
  rfl

theorem inner_fullExtendedInputScaledRow {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N)
    (wBar : EuclideanSpace ℝ (Fin (4 * N))) :
    ⟪fullExtendedInputScaledRow m J sNu sTau z i j, wBar⟫_ℝ =
      ⟪fullExtendedInputRow m J z i j,
        WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBar.ofLp)⟫_ℝ := by
  simp only [fullExtendedInputScaledRow_def, teamInputScaleMatrix_def, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

theorem inner_fullExtendedInputScaledRow_eq_pair {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N)
    (wBar : EuclideanSpace ℝ (Fin (4 * N))) :
    ⟪fullExtendedInputScaledRow m J sNu sTau z i j, wBar⟫_ℝ =
      ⟪extendedInputScaledRow m J sNu sTau z i j,
        pairExtendedInput (teamAgentInput wBar i) (teamAgentInput wBar j)⟫_ℝ := by
  rw [inner_fullExtendedInputScaledRow, inner_fullExtendedInputRow]
  let Sw : EuclideanSpace ℝ (Fin (4 * N)) :=
    WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBar.ofLp)
  have hS_pair : pairExtendedInput (teamAgentInput Sw i) (teamAgentInput Sw j) =
      WithLp.toLp 2 (pairInputScaleMatrix sNu sTau i j *ᵥ
        (pairExtendedInput (teamAgentInput wBar i) (teamAgentInput wBar j)).ofLp) := by
    have hSw : ∀ (p : Fin N) (k : Fin 4),
        Sw (agentCoordIndex p k) = agentInputScaleVec sNu sTau p k * wBar (agentCoordIndex p k) :=
      fun p k ↦ by
        simp [Sw, teamInputScaleMatrix_def, Matrix.mulVec_diagonal]
    ext r
    change (pairExtendedInput (teamAgentInput Sw i) (teamAgentInput Sw j)) r =
      (Matrix.diagonal (pairInputScaleVec sNu sTau i j) *ᵥ
        (pairExtendedInput (teamAgentInput wBar i) (teamAgentInput wBar j)).ofLp) r
    rw [Matrix.mulVec_diagonal]
    fin_cases r <;>
      simp [pairExtendedInput_def, pairInputScaleVec, teamAgentInput_fst, teamAgentInput_snd,
        teamNu_def, agentInputScaleVec, hSw]
  change ⟪extendedInputRow m J z i j,
      pairExtendedInput (teamAgentInput Sw i) (teamAgentInput Sw j)⟫_ℝ = _
  rw [hS_pair, ← inner_extendedInputScaledRow]

/-- Scaled pairwise extended input-effectiveness measure
$\gamma_{ij}^{\mathrm{ext}, S}(z) = \|A_{ij}^{\mathrm{ext}}(z) S_{ij}\|$. -/
noncomputable def extendedInputEffectiveness {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  ‖extendedInputScaledRow m J sNu sTau z i j‖

theorem extendedInputEffectiveness_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    extendedInputEffectiveness m J sNu sTau z i j =
      ‖extendedInputScaledRow m J sNu sTau z i j‖ := by rfl

private lemma extendedInputEffectiveness_sq_ge_agent {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} (hm : ∀ k, 0 < m k)
    (hJ : ∀ k, (J k).PosDef) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    let qip := rotTransposeMulVec (z i).R (relPos (extendedToBase z) i j)
    let qjp := rotTransposeMulVec (z j).R (relPos (extendedToBase z) i j)
    (4 / (m i) ^ 2) * ((sNu i) ^ 2 * (qip 2) ^ 2 +
      ((z i).f ^ 2 * (sTau i) ^ 2 / (maxEigenvalue3 (hJ i)) ^ 2) *
        ((qip 0) ^ 2 + (qip 1) ^ 2)) ≤
      (extendedInputEffectiveness m J sNu sTau z i j) ^ 2 ∧
    (4 / (m j) ^ 2) * ((sNu j) ^ 2 * (qjp 2) ^ 2 +
      ((z j).f ^ 2 * (sTau j) ^ 2 / (maxEigenvalue3 (hJ j)) ^ 2) *
        ((qjp 0) ^ 2 + (qjp 1) ^ 2)) ≤
      (extendedInputEffectiveness m J sNu sTau z i j) ^ 2 := by
  dsimp only
  set pij := relPos (extendedToBase z) i j
  have hagent_bound : ∀ (k : Fin N) (sgn : ℝ), sgn ^ 2 = 1 →
      let qkp := rotTransposeMulVec (z k).R pij
      let ck : Vec3 := WithLp.toLp 2 (((z k).R.1 * hat e3 * (J k)⁻¹)ᵀ *ᵥ pij.ofLp)
      (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2 +
        ((z k).f ^ 2 * (sTau k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
          ((qkp 0) ^ 2 + (qkp 1) ^ 2)) ≤
      (sgn * (2 * ⟪pij, thrustDir (z k).R⟫_ℝ / m k) * sNu k) ^ 2 +
        ((sgn * (2 * (z k).f / m k) * ck 0 * sTau k) ^ 2 +
         (sgn * (2 * (z k).f / m k) * ck 1 * sTau k) ^ 2 +
         (sgn * (2 * (z k).f / m k) * ck 2 * sTau k) ^ 2) := by
    intro k sgn hsgn qkp ck
    have hq2 : ⟪pij, thrustDir (z k).R⟫_ℝ = qkp 2 := by
      have h1 : ⟪pij, rotMulVec (z k).R e3⟫_ℝ = ⟪rotTransposeMulVec (z k).R pij, e3⟫_ℝ := by
        rw [real_inner_comm, inner_rotMulVec_left, real_inner_comm]
      rw [thrustDir_def, h1]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, e3_apply]
      norm_num [qkp]
    have hhat_q : ∀ r : Fin 3, ((hat e3)ᵀ *ᵥ qkp.ofLp) r =
        if r = 0 then qkp 1 else if r = 1 then -qkp 0 else 0 := by
      intro r
      rw [transpose_hat]
      have hmul : ((-hat e3) *ᵥ qkp.ofLp) r = -(cross3 e3 qkp).ofLp r := by
        rw [Matrix.neg_mulVec, Pi.neg_apply, ← hat_mulVec_eq_cross3]
      rw [hmul]
      fin_cases r <;> simp [cross3_def, crossProduct]
    have hck_eq : ck = WithLp.toLp 2 ((J k)⁻¹ *ᵥ ((hat e3)ᵀ *ᵥ qkp.ofLp)) := by
      have : Invertible (J k) := (hJ k).isUnit.invertible
      have hsymm : ((J k)⁻¹)ᵀ = (J k)⁻¹ := by
        have hJs : (J k)ᵀ = J k := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using (hJ k).1
        refine (Matrix.inv_eq_right_inv ?_).symm
        calc J k * ((J k)⁻¹)ᵀ
            = (J k)ᵀ * ((J k)⁻¹)ᵀ := by rw [hJs]
          _ = ((J k)⁻¹ * J k)ᵀ := by rw [Matrix.transpose_mul]
          _ = (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [Matrix.inv_mul_of_invertible]
          _ = 1 := Matrix.transpose_one
      ext r
      change ((((z k).R.1 * hat e3 * (J k)⁻¹)ᵀ) *ᵥ pij.ofLp) r =
        ((J k)⁻¹ *ᵥ ((hat e3)ᵀ *ᵥ (rotTransposeMulVec (z k).R pij).ofLp)) r
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      simp [rotTransposeMulVec_def, Matrix.mulVec_mulVec]
    have hck_norm := inv_mulVec_norm_ge_of_posDef (hJ k) (WithLp.toLp 2 ((hat e3)ᵀ *ᵥ qkp.ofLp))
    rw [← hck_eq] at hck_norm
    have hck_sq : ((qkp 0) ^ 2 + (qkp 1) ^ 2) / (maxEigenvalue3 (hJ k)) ^ 2 ≤
        (ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2 := by
      have hhat_norm_sq : ‖(WithLp.toLp 2 ((hat e3)ᵀ *ᵥ qkp.ofLp) : Vec3)‖ ^ 2 =
          (qkp 0) ^ 2 + (qkp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        change |((hat e3)ᵀ *ᵥ qkp.ofLp) 0| ^ 2 + |((hat e3)ᵀ *ᵥ qkp.ofLp) 1| ^ 2 +
          |((hat e3)ᵀ *ᵥ qkp.ofLp) 2| ^ 2 = (qkp 0) ^ 2 + (qkp 1) ^ 2
        rw [hhat_q 0, hhat_q 1, hhat_q 2]
        simp only [↓reduceIte, Fin.reduceEq, sq_abs, neg_sq]
        ring
      have hck_norm_sq : ‖ck‖ ^ 2 = (ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      have hsq1 : ((qkp 0) ^ 2 + (qkp 1) ^ 2) / (maxEigenvalue3 (hJ k)) ^ 2 ≤
          (ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2 := by
        rw [← hhat_norm_sq, ← hck_norm_sq, ← div_pow]
        have hdiv_nn : 0 ≤ ‖(WithLp.toLp 2 ((hat e3)ᵀ *ᵥ qkp.ofLp) : Vec3)‖ /
            maxEigenvalue3 (hJ k) :=
          div_nonneg (norm_nonneg _) (maxEigenvalue3_pos (hJ k)).le
        nlinarith [norm_nonneg ck, hdiv_nn]
      exact hsq1
    have hmk_ne : m k ≠ 0 := (hm k).ne'
    have hterm1 : (sgn * (2 * ⟪pij, thrustDir (z k).R⟫_ℝ / m k) * sNu k) ^ 2 =
        (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2) := by
      rw [hq2]
      calc (sgn * (2 * qkp 2 / m k) * sNu k) ^ 2
          = sgn ^ 2 * ((4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2)) := by
              field_simp [hmk_ne]; ring
        _ = (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2) := by rw [hsgn, one_mul]
    have hterm2 : (sgn * (2 * (z k).f / m k) * ck 0 * sTau k) ^ 2 +
        (sgn * (2 * (z k).f / m k) * ck 1 * sTau k) ^ 2 +
        (sgn * (2 * (z k).f / m k) * ck 2 * sTau k) ^ 2 =
        (4 / (m k) ^ 2) * ((z k).f ^ 2 * (sTau k) ^ 2) *
          ((ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2) := by
      calc _ = sgn ^ 2 * ((4 / (m k) ^ 2) * ((z k).f ^ 2 * (sTau k) ^ 2) *
            ((ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2)) := by field_simp [hmk_ne]; ring
        _ = (4 / (m k) ^ 2) * ((z k).f ^ 2 * (sTau k) ^ 2) *
            ((ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2) := by rw [hsgn, one_mul]
    rw [hterm1, hterm2]
    have hcoeff_nonneg : 0 ≤ (4 / (m k) ^ 2) * ((z k).f ^ 2 * (sTau k) ^ 2) := by positivity
    have hmul_le := mul_le_mul_of_nonneg_left hck_sq hcoeff_nonneg
    calc (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2 +
          ((z k).f ^ 2 * (sTau k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
            ((qkp 0) ^ 2 + (qkp 1) ^ 2))
        = (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2) +
            (4 / (m k) ^ 2) * ((z k).f ^ 2 * (sTau k) ^ 2) *
              (((qkp 0) ^ 2 + (qkp 1) ^ 2) / (maxEigenvalue3 (hJ k)) ^ 2) := by ring
      _ ≤ (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2) +
            (4 / (m k) ^ 2) * ((z k).f ^ 2 * (sTau k) ^ 2) *
              ((ck 0) ^ 2 + (ck 1) ^ 2 + (ck 2) ^ 2) :=
          add_le_add_right hmul_le _
  have hnorm_sq : (extendedInputEffectiveness m J sNu sTau z i j) ^ 2 =
      ∑ r : Fin 8, (extendedInputScaledRow m J sNu sTau z i j r) ^ 2 := by
    rw [extendedInputEffectiveness, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, Fin.sum_univ_eight]
  simp only [extendedInputScaledRow, extendedInputRow_def, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_⟩
  · have hi := hagent_bound i 1 (by norm_num)
    dsimp only at hi
    set cj : Vec3 := WithLp.toLp 2 (((z j).R.1 * hat e3 * (J j)⁻¹)ᵀ *ᵥ pij.ofLp)
    have hnonneg : 0 ≤ (-((2 * ⟪pij, thrustDir (z j).R⟫_ℝ / m j) * sNu j)) ^ 2 +
        (2 * (z j).f / m j * cj 0 * sTau j) ^ 2 +
        (2 * (z j).f / m j * cj 1 * sTau j) ^ 2 +
        (2 * (z j).f / m j * cj 2 * sTau j) ^ 2 := by positivity
    linarith
  · have hj := hagent_bound j (-1) (by norm_num)
    dsimp only at hj
    set ci : Vec3 := WithLp.toLp 2 (((z i).R.1 * hat e3 * (J i)⁻¹)ᵀ *ᵥ pij.ofLp)
    have hnonneg : 0 ≤ (2 * ⟪pij, thrustDir (z i).R⟫_ℝ / m i * sNu i) ^ 2 +
        (-(2 * (z i).f / m i) * ci 0 * sTau i) ^ 2 +
        (-(2 * (z i).f / m i) * ci 1 * sTau i) ^ 2 +
        (-(2 * (z i).f / m i) * ci 2 * sTau i) ^ 2 := by positivity
    linarith

/-- Theorem 3.1 (`thm:singularity_removal`):
1. If $z \in \mathcal{C}_{ij}$ ($d_{\min} > 0$) and at least one of $f_i$ or $f_j$ is nonzero,
   then $A_{ij}^{\mathrm{ext}}(z) \ne 0$ (uniform relative degree four along the reference
   extended dynamics).
2. If $x \in \Sigma_{ij}^{\mathrm{th}}$ and $f_i \ne 0$, then
   $\gamma_{ij}^{\mathrm{ext}, S}(z) \ge \frac{2 |f_i| s_{\tau,i}}{m_i \lambda_{\max}(J_i)}
   \|p_{ij}\| > 0$ (and symmetrically for agent $j$ when $f_j \ne 0$).
3. On the admissible thrust domain $f_i \in [f_i^{\min}, f_i^{\max}]$ with $f_i^{\min} > 0$,
   $\gamma_{ij}^{\mathrm{ext}, S}(z) \ge \frac{2 d_{\min}}{m_i} \min\left\{s_{\nu,i},
   \frac{f_i^{\min} s_{\tau,i}}{\lambda_{\max}(J_i)}\right\} > 0$ (and symmetrically for $j$). -/
theorem singularity_removal_and_uniform_bound {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {sNu sTau fMin fMax : Fin N → ℝ} {dMin : ℝ}
    (hm : ∀ k, 0 < m k) (hJ : ∀ k, (J k).PosDef)
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k) (hdMin : 0 < dMin)
    {z : Fin N → ExtendedQuadrotorAgent} {i j : Fin N}
    (hz_safe : extendedToBase z ∈ pairwiseSafeSet N dMin i j) :
    ((z i).f ≠ 0 ∨ (z j).f ≠ 0 → extendedInputRow m J z i j ≠ 0) ∧
    (extendedToBase z ∈ thrustSingularSet m i j → (z i).f ≠ 0 →
      (2 * |(z i).f| * sTau i / (m i * maxEigenvalue3 (hJ i))) *
        ‖relPos (extendedToBase z) i j‖ ≤ extendedInputEffectiveness m J sNu sTau z i j ∧
      0 < (2 * |(z i).f| * sTau i / (m i * maxEigenvalue3 (hJ i))) *
        ‖relPos (extendedToBase z) i j‖) ∧
    (extendedToBase z ∈ thrustSingularSet m i j → (z j).f ≠ 0 →
      (2 * |(z j).f| * sTau j / (m j * maxEigenvalue3 (hJ j))) *
        ‖relPos (extendedToBase z) i j‖ ≤ extendedInputEffectiveness m J sNu sTau z i j ∧
      0 < (2 * |(z j).f| * sTau j / (m j * maxEigenvalue3 (hJ j))) *
        ‖relPos (extendedToBase z) i j‖) ∧
    (0 < fMin i → fMin i ≤ (z i).f → (z i).f ≤ fMax i →
      (2 * dMin / m i) * min (sNu i) (fMin i * sTau i / maxEigenvalue3 (hJ i)) ≤
        extendedInputEffectiveness m J sNu sTau z i j ∧
      0 < (2 * dMin / m i) * min (sNu i) (fMin i * sTau i / maxEigenvalue3 (hJ i))) ∧
    (0 < fMin j → fMin j ≤ (z j).f → (z j).f ≤ fMax j →
      (2 * dMin / m j) * min (sNu j) (fMin j * sTau j / maxEigenvalue3 (hJ j)) ≤
        extendedInputEffectiveness m J sNu sTau z i j ∧
      0 < (2 * dMin / m j) * min (sNu j) (fMin j * sTau j / maxEigenvalue3 (hJ j))) := by
  have hpij_ge : dMin ≤ ‖relPos (extendedToBase z) i j‖ :=
    dist_ge_of_mem_pairwiseSafeSet hz_safe
  have hpij_pos : 0 < ‖relPos (extendedToBase z) i j‖ := hdMin.trans_le hpij_ge
  have hsing_agent : ∀ (sNu' sTau' : Fin N → ℝ),
      (∀ k, 0 < sNu' k) → (∀ k, 0 < sTau' k) →
      ∀ k : Fin N, extendedToBase z ∈ thrustSingularSet m i j → (z k).f ≠ 0 →
      (k = i ∨ k = j) →
      (2 * |(z k).f| * sTau' k / (m k * maxEigenvalue3 (hJ k))) *
        ‖relPos (extendedToBase z) i j‖ ≤ extendedInputEffectiveness m J sNu' sTau' z i j ∧
      0 < (2 * |(z k).f| * sTau' k / (m k * maxEigenvalue3 (hJ k))) *
        ‖relPos (extendedToBase z) i j‖ := by
    intro sNu' sTau' _ hsTau' k hsing hfk hijk
    have horth := (mem_thrustSingularSet_iff (hm i).ne' (hm j).ne' (extendedToBase z)).mp hsing
    set qkp := rotTransposeMulVec (z k).R (relPos (extendedToBase z) i j)
    have hq2_zero : qkp 2 = 0 := by
      have h1 : ⟪relPos (extendedToBase z) i j, rotMulVec (z k).R e3⟫_ℝ =
          ⟪qkp, e3⟫_ℝ := by
        rw [real_inner_comm, inner_rotMulVec_left, real_inner_comm]
      have hinner_k : ⟪relPos (extendedToBase z) i j, thrustDir (z k).R⟫_ℝ = 0 := by
        rcases hijk with hk_eq | hk_eq
        · rw [hk_eq]; simpa [extendedToBase_apply] using horth.1
        · rw [hk_eq]; simpa [extendedToBase_apply] using horth.2
      rw [thrustDir_def, h1] at hinner_k
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, e3_apply]
        at hinner_k
      norm_num at hinner_k
      exact hinner_k
    have hq_sq : (qkp 0) ^ 2 + (qkp 1) ^ 2 = ‖relPos (extendedToBase z) i j‖ ^ 2 := by
      have hnorm : ‖qkp‖ ^ 2 = ‖relPos (extendedToBase z) i j‖ ^ 2 := by
        rw [norm_rotTransposeMulVec]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
      simp only [Real.norm_eq_abs, sq_abs, hq2_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at hnorm
      exact hnorm
    have hsq_agent : (4 / (m k) ^ 2) * ((sNu' k) ^ 2 * (qkp 2) ^ 2 +
        ((z k).f ^ 2 * (sTau' k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
          ((qkp 0) ^ 2 + (qkp 1) ^ 2)) ≤
        (extendedInputEffectiveness m J sNu' sTau' z i j) ^ 2 := by
      rcases hijk with hk_eq | hk_eq
      · dsimp only [qkp]; rw [hk_eq]
        exact (extendedInputEffectiveness_sq_ge_agent hm hJ sNu' sTau' z i j).1
      · dsimp only [qkp]; rw [hk_eq]
        exact (extendedInputEffectiveness_sq_ge_agent hm hJ sNu' sTau' z i j).2
    rw [hq2_zero, hq_sq] at hsq_agent
    set lhs := (2 * |(z k).f| * sTau' k / (m k * maxEigenvalue3 (hJ k))) *
      ‖relPos (extendedToBase z) i j‖
    have hlhs_pos : 0 < lhs := by
      have hfk_abs : 0 < |(z k).f| := abs_pos.mpr hfk
      have hmk : 0 < m k := hm k
      have hlk : 0 < maxEigenvalue3 (hJ k) := maxEigenvalue3_pos (hJ k)
      have hstk : 0 < sTau' k := hsTau' k
      positivity
    have hlhs_sq : lhs ^ 2 ≤ (extendedInputEffectiveness m J sNu' sTau' z i j) ^ 2 := by
      have hmk_ne : m k ≠ 0 := (hm k).ne'
      have hlk_ne : maxEigenvalue3 (hJ k) ≠ 0 := (maxEigenvalue3_pos (hJ k)).ne'
      have heq : lhs ^ 2 = (4 / (m k) ^ 2) * ((sNu' k) ^ 2 * 0 ^ 2 +
          ((z k).f ^ 2 * (sTau' k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
            ‖relPos (extendedToBase z) i j‖ ^ 2) := by
        dsimp only [lhs]
        rw [mul_pow, div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [hmk_ne, hlk_ne]
        ring
      rw [heq]; exact hsq_agent
    have heff_nonneg : 0 ≤ extendedInputEffectiveness m J sNu' sTau' z i j := norm_nonneg _
    exact ⟨by nlinarith, hlhs_pos⟩
  have hunif_agent : ∀ k : Fin N, (k = i ∨ k = j) →
      0 < fMin k → fMin k ≤ (z k).f → (z k).f ≤ fMax k →
      (2 * dMin / m k) * min (sNu k) (fMin k * sTau k / maxEigenvalue3 (hJ k)) ≤
        extendedInputEffectiveness m J sNu sTau z i j ∧
      0 < (2 * dMin / m k) * min (sNu k) (fMin k * sTau k / maxEigenvalue3 (hJ k)) := by
    intro k hijk hfMin_pos hfk_ge _
    set qkp := rotTransposeMulVec (z k).R (relPos (extendedToBase z) i j)
    have hq_norm_sq : (qkp 0) ^ 2 + (qkp 1) ^ 2 + (qkp 2) ^ 2 =
        ‖relPos (extendedToBase z) i j‖ ^ 2 := by
      have hnorm : ‖qkp‖ ^ 2 = ‖relPos (extendedToBase z) i j‖ ^ 2 := by
        rw [norm_rotTransposeMulVec]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      exact hnorm
    have hsq_agent : (4 / (m k) ^ 2) * ((sNu k) ^ 2 * (qkp 2) ^ 2 +
        ((z k).f ^ 2 * (sTau k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
          ((qkp 0) ^ 2 + (qkp 1) ^ 2)) ≤
        (extendedInputEffectiveness m J sNu sTau z i j) ^ 2 := by
      rcases hijk with hk_eq | hk_eq
      · dsimp only [qkp]; rw [hk_eq]
        exact (extendedInputEffectiveness_sq_ge_agent hm hJ sNu sTau z i j).1
      · dsimp only [qkp]; rw [hk_eq]
        exact (extendedInputEffectiveness_sq_ge_agent hm hJ sNu sTau z i j).2
    set cMin := min (sNu k) (fMin k * sTau k / maxEigenvalue3 (hJ k))
    have hcMin_pos : 0 < cMin :=
      lt_min (hsNu k) (div_pos (mul_pos hfMin_pos (hsTau k)) (maxEigenvalue3_pos (hJ k)))
    have hcMin_le1 : cMin ^ 2 ≤ (sNu k) ^ 2 := by
      have h1 : cMin ≤ sNu k := min_le_left _ _
      nlinarith [hcMin_pos]
    have hcMin_le2 : cMin ^ 2 ≤ (z k).f ^ 2 * (sTau k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2 := by
      have h1 : cMin ≤ fMin k * sTau k / maxEigenvalue3 (hJ k) := min_le_right _ _
      have h2 : fMin k * sTau k / maxEigenvalue3 (hJ k) ≤
          (z k).f * sTau k / maxEigenvalue3 (hJ k) := by
        gcongr
        · exact (maxEigenvalue3_pos (hJ k)).le
        · exact (hsTau k).le
      have h3 : cMin ≤ (z k).f * sTau k / maxEigenvalue3 (hJ k) := h1.trans h2
      have hsq : cMin ^ 2 ≤ ((z k).f * sTau k / maxEigenvalue3 (hJ k)) ^ 2 := by
        nlinarith [hcMin_pos]
      simpa [mul_pow, div_pow] using hsq
    have hq_nonneg : 0 ≤ (qkp 0) ^ 2 + (qkp 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hquad : cMin ^ 2 * dMin ^ 2 ≤
        (sNu k) ^ 2 * (qkp 2) ^ 2 +
          ((z k).f ^ 2 * (sTau k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
            ((qkp 0) ^ 2 + (qkp 1) ^ 2) := by
      calc cMin ^ 2 * dMin ^ 2
          ≤ cMin ^ 2 * ‖relPos (extendedToBase z) i j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdMin.le hpij_ge 2) (sq_nonneg cMin)
        _ = cMin ^ 2 * (qkp 2) ^ 2 + cMin ^ 2 * ((qkp 0) ^ 2 + (qkp 1) ^ 2) := by
            rw [← hq_norm_sq]; ring
        _ ≤ (sNu k) ^ 2 * (qkp 2) ^ 2 +
              ((z k).f ^ 2 * (sTau k) ^ 2 / (maxEigenvalue3 (hJ k)) ^ 2) *
                ((qkp 0) ^ 2 + (qkp 1) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hcMin_le1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hcMin_le2 hq_nonneg)
    set lhs := (2 * dMin / m k) * cMin
    have hlhs_pos : 0 < lhs := mul_pos (div_pos (mul_pos two_pos hdMin) (hm k)) hcMin_pos
    have hlhs_sq : lhs ^ 2 ≤ (extendedInputEffectiveness m J sNu sTau z i j) ^ 2 := by
      have heq : lhs ^ 2 = (4 / (m k) ^ 2) * (cMin ^ 2 * dMin ^ 2) := by
        dsimp only [lhs]
        rw [mul_pow, div_pow, mul_pow]
        norm_num
        ring
      have h4m : 0 ≤ 4 / (m k) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hquad h4m).trans hsq_agent
    have heff_nonneg : 0 ≤ extendedInputEffectiveness m J sNu sTau z i j := norm_nonneg _
    exact ⟨by nlinarith, hlhs_pos⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hne hzero
    have hunit_eff : extendedInputEffectiveness m J (fun _ ↦ 1) (fun _ ↦ 1) z i j = 0 := by
      have hrow_eq : extendedInputScaledRow m J (fun _ ↦ 1) (fun _ ↦ 1) z i j = 0 := by
        ext r
        fin_cases r <;> simp [extendedInputScaledRow, hzero]
      simp [extendedInputEffectiveness, hrow_eq]
    by_cases hth : extendedToBase z ∈ thrustSingularSet m i j
    · rcases hne with hfi | hfj
      · obtain ⟨hle, hpos⟩ := hsing_agent (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
          (fun _ ↦ zero_lt_one) i hth hfi (Or.inl rfl)
        rw [hunit_eff] at hle; linarith
      · obtain ⟨hle, hpos⟩ := hsing_agent (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
          (fun _ ↦ zero_lt_one) j hth hfj (Or.inr rfl)
        rw [hunit_eff] at hle; linarith
    · apply hth
      rw [mem_thrustSingularSet_iff (hm i).ne' (hm j).ne']
      simp only [extendedToBase_apply]
      refine ⟨?_, ?_⟩
      · have h0 := congr_fun (congr_arg WithLp.ofLp hzero) 0
        exact (by simpa [extendedInputRow_def] using h0 :
          ⟪relPos (extendedToBase z) i j, thrustDir (z i).R⟫_ℝ = 0 ∨ m i = 0).resolve_right
          (hm i).ne'
      · have h1 := congr_fun (congr_arg WithLp.ofLp hzero) 1
        exact (by simpa [extendedInputRow_def] using h1 :
          ⟪relPos (extendedToBase z) i j, thrustDir (z j).R⟫_ℝ = 0 ∨ m j = 0).resolve_right
          (hm j).ne'
  · intro hsing hfi; exact hsing_agent sNu sTau hsNu hsTau i hsing hfi (Or.inl rfl)
  · intro hsing hfj; exact hsing_agent sNu sTau hsNu hsTau j hsing hfj (Or.inr rfl)
  · intro hfMin hfi1 hfi2; exact hunif_agent i (Or.inl rfl) hfMin hfi1 hfi2
  · intro hfMin hfj1 hfj2; exact hunif_agent j (Or.inr rfl) hfMin hfj1 hfj2

/-- Uniform relative degree four along any reference extended quadrotor trajectory (`Δf = 0`,
`Δτ = 0`): derivatives $h_{ij}, \dot{h}_{ij}, h_{ij}^{(2)}, h_{ij}^{(3)}$ do not depend on
$w_{ij} = (\nu_i, \nu_j, \tau_i, \tau_j)$, the fourth derivative satisfies
Eq. `\eqref{eq:h4_affine}`, and the extended-input row $A_{ij}^{\mathrm{ext}}(z(t))$ is nonzero
whenever $z(t) \in \mathcal{C}_{ij}$ ($d_{\min} > 0$) and at least one vehicle has nonzero
thrust. -/
theorem reference_relativeDegreeFour {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3}
    {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ν τ z)
    (hdMin : 0 < dMin) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ pairwiseBarrier dMin (extendedToBase (z s)) i j)
      (hDot (z t) i j) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ hDot (z s) i j)
      (hDDotTrue m (fun _ _ _ ↦ 0) (z t) i j) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ hDDotTrue m (fun _ _ _ ↦ 0) (z s) i j)
      (h3DotTrue m g₀ (fun _ _ _ ↦ 0) (z t) i j) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ h3DotTrue m g₀ (fun _ _ _ ↦ 0) (z s) i j)
      (fourthOrderRefDeriv m J (z t) i j (ν t i, τ t i) (ν t j, τ t j)) (Set.Ici 0) t ∧
    (extendedToBase (z t) ∈ pairwiseSafeSet N dMin i j →
      (z t i).f ≠ 0 ∨ (z t j).f ≠ 0 → extendedInputRow m J (z t) i j ≠ 0) := by
  refine ⟨hasDerivWithinAt_h0 htraj i j ht, hasDerivWithinAt_hDot htraj i j ht,
    hasDerivWithinAt_hDDotTrue htraj i j ht, ?_, ?_⟩
  · have h3 := hasDerivWithinAt_h3DotTrue htraj i j ht
    rwa [h4DotTrueDrift_ref_eq, ← fourthOrderRefDeriv_def] at h3
  · intro hsafe hne
    exact (singularity_removal_and_uniform_bound (sNu := fun _ ↦ 1) (sTau := fun _ ↦ 1)
      (fMin := fun _ ↦ 1) (fMax := fun _ ↦ 1) htraj.base.mass_pos htraj.base.inertia_posDef
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hdMin hsafe).1 hne

/-- Remark 3.2: on the thrust singular set $\Sigma_{ij}^{\mathrm{th}}$, both thrust-acceleration
coefficients of $A_{ij}^{\mathrm{ext}}(z)$ vanish (`0` and `1`), yet the extended input row
remains nonzero whenever $z \in \mathcal{C}_{ij}$ and at least one vehicle has nonzero thrust, so
the active safety control channel shifts strictly to the body torques. -/
theorem remark_3_2_singularity_channel {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {dMin : ℝ}
    (hm : ∀ k, 0 < m k) (hJ : ∀ k, (J k).PosDef) (hdMin : 0 < dMin)
    {z : Fin N → ExtendedQuadrotorAgent} {i j : Fin N}
    (hsing : extendedToBase z ∈ thrustSingularSet m i j) :
    extendedInputRow m J z i j 0 = 0 ∧
    extendedInputRow m J z i j 1 = 0 ∧
    (extendedToBase z ∈ pairwiseSafeSet N dMin i j →
      (z i).f ≠ 0 ∨ (z j).f ≠ 0 → extendedInputRow m J z i j ≠ 0) := by
  have horth := (mem_thrustSingularSet_iff (hm i).ne' (hm j).ne' (extendedToBase z)).mp hsing
  simp only [extendedToBase_apply] at horth
  refine ⟨?_, ?_, fun hsafe hne ↦ ?_⟩
  · simp [extendedInputRow_def, horth.1]
  · simp [extendedInputRow_def, horth.2]
  · exact (singularity_removal_and_uniform_bound (sNu := fun _ ↦ 1) (sTau := fun _ ↦ 1)
      (fMin := fun _ ↦ 1) (fMax := fun _ ↦ 1) hm hJ (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_lt_one) hdMin hsafe).1 hne

/-! ### Scalar Nonlinear Comparison Principle and Theorem 3.3 -/

/-- Nonlinear scalar comparison principle: if $y : \mathbb{R} \to \mathbb{R}$ is
right-differentiable on $[0, \infty)$ with $y(0) \ge 0$ and $\dot{y}(t) \ge -\alpha(y(t))$
for an extended class-$\mathcal{K}$ function $\alpha$, then $y(t) \ge 0$ for all $t \ge 0$. -/
theorem scalar_comparison_principle {y y' α : ℝ → ℝ}
    (hα : ODE.IsExtendedClassK α)
    (hy_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt y (y' t) (Set.Ici 0) t)
    (hy0 : 0 ≤ y 0) (hy_ineq : ∀ t, 0 ≤ t → -α (y t) ≤ y' t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ y t := by
  have hy_cont : ContinuousOn y (Set.Ico 0 (t + 1)) := fun s hs ↦
    (hy_deriv s hs.1).continuousWithinAt.mono fun _ hx ↦ hx.1
  have hy_d : ∀ s ∈ Set.Ico 0 (t + 1), HasDerivWithinAt y (y' s) (Set.Ici s) s := fun s hs ↦
    (hy_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  have hy_sign : ∀ s ∈ Set.Ico 0 (t + 1), y s < 0 → 0 ≤ y' s := fun s hs hys ↦
    (hα.zero_le_neg_of_nonpos hys.le).trans (hy_ineq s hs.1)
  exact ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg hy_cont hy0 hy_d hy_sign t
    ⟨ht, by linarith⟩

/-- Quadratic objective $\frac{1}{2} \|w - w^{\mathrm{nom}}\|_H^2$ of the torque-aware QP
(Eq. `\eqref{eq:extended_qp}`). -/
noncomputable def torqueAwareQPObj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (w wNom : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪w - wNom, WithLp.toLp 2 (H *ᵥ (w - wNom).ofLp)⟫_ℝ

theorem torqueAwareQPObj_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (w wNom : EuclideanSpace ℝ (Fin d)) :
    torqueAwareQPObj H w wNom =
      (1 / 2 : ℝ) * ⟪w - wNom, WithLp.toLp 2 (H *ᵥ (w - wNom).ofLp)⟫_ℝ := by rfl

theorem torqueAwareQPObj_eq_qpObj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (w wNom : EuclideanSpace ℝ (Fin d)) :
    torqueAwareQPObj H w wNom = Optimization.qpObj H 0 (w - wNom).ofLp := by
  rw [torqueAwareQPObj_def, Optimization.qpObj_zero_grad, PiLp.inner_apply]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Optimality predicate for the torque-aware safety-critical quadratic program
(Eq. `\eqref{eq:extended_qp}`). -/
def IsTorqueAwareQPOpt {d M : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (Wa : Set (EuclideanSpace ℝ (Fin d))) (AExt : Fin M → EuclideanSpace ℝ (Fin d))
    (rExtRob : Fin M → ℝ) (wNom wStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  wStar ∈ Wa ∧ (∀ e : Fin M, rExtRob e ≤ ⟪AExt e, wStar⟫_ℝ) ∧
    ∀ w ∈ Wa, (∀ e : Fin M, rExtRob e ≤ ⟪AExt e, w⟫_ℝ) →
      torqueAwareQPObj H wStar wNom ≤ torqueAwareQPObj H w wNom

theorem IsTorqueAwareQPOpt_def {d M : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (Wa : Set (EuclideanSpace ℝ (Fin d))) (AExt : Fin M → EuclideanSpace ℝ (Fin d))
    (rExtRob : Fin M → ℝ) (wNom wStar : EuclideanSpace ℝ (Fin d)) :
    IsTorqueAwareQPOpt H Wa AExt rExtRob wNom wStar =
      (wStar ∈ Wa ∧ (∀ e : Fin M, rExtRob e ≤ ⟪AExt e, wStar⟫_ℝ) ∧
        ∀ w ∈ Wa, (∀ e : Fin M, rExtRob e ≤ ⟪AExt e, w⟫_ℝ) →
          torqueAwareQPObj H wStar wNom ≤ torqueAwareQPObj H w wNom) := by rfl

/-- Existence and uniqueness of the torque-aware QP minimizer `wStar` when $H \succ 0$,
$\mathcal{W}_a$ is closed and convex, and the feasible set is nonempty. -/
theorem existsUnique_isTorqueAwareQPOpt {d M : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {Wa : Set (EuclideanSpace ℝ (Fin d))} {AExt : Fin M → EuclideanSpace ℝ (Fin d)}
    {rExtRob : Fin M → ℝ} {wNom : EuclideanSpace ℝ (Fin d)}
    (hH : H.PosDef) (hWa_conv : Convex ℝ Wa) (hWa_closed : IsClosed Wa)
    (hfeas : ∃ w ∈ Wa, ∀ e : Fin M, rExtRob e ≤ ⟪AExt e, w⟫_ℝ) :
    ∃! wStar : EuclideanSpace ℝ (Fin d),
      IsTorqueAwareQPOpt H Wa AExt rExtRob wNom wStar := by
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {w ∈ Wa | ∀ e : Fin M, rExtRob e ≤ ⟪AExt e, w⟫_ℝ}
  have hF_closed : IsClosed F := by
    have hFeq : F = Wa ∩ ⋂ e : Fin M, {w | rExtRob e ≤ ⟪AExt e, w⟫_ℝ} := by
      ext w; simp [F]
    rw [hFeq]
    exact hWa_closed.inter (isClosed_iInter fun e ↦
      isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hF_conv : Convex ℝ F := by
    rintro w₁ ⟨hw₁, hl₁⟩ w₂ ⟨hw₂, hl₂⟩ a b ha hb hab
    refine ⟨hWa_conv hw₁ hw₂ ha hb hab, fun e ↦ ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc rExtRob e = a * rExtRob e + b * rExtRob e := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * ⟪AExt e, w₁⟫_ℝ + b * ⟪AExt e, w₂⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left (hl₁ e) ha)
            (mul_le_mul_of_nonneg_left (hl₂ e) hb)
  have hcont_obj : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ torqueAwareQPObj H w wNom) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ torqueAwareQPObj H w wNom) =
        fun w ↦ Optimization.qpObj H 0 (w - wNom).ofLp :=
      funext fun w ↦ torqueAwareQPObj_eq_qpObj H w wNom
    rw [heq]
    exact (Optimization.continuous_qpObj H 0).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_id.sub continuous_const))
  obtain ⟨w₀, hw₀_Wa, hw₀_lin⟩ := hfeas
  let α : ℝ := torqueAwareQPObj H w₀ wNom
  let S : Set (EuclideanSpace ℝ (Fin d)) := F ∩ {w | torqueAwareQPObj H w wNom ≤ α}
  have hS_ne : S.Nonempty :=
    ⟨w₀, ⟨hw₀_Wa, hw₀_lin⟩, show torqueAwareQPObj H w₀ wNom ≤ α from le_rfl⟩
  have hS_closed : IsClosed S := hF_closed.inter (isClosed_le hcont_obj continuous_const)
  let K₀ : Set (Fin d → ℝ) := {p | Optimization.qpObj H 0 p ≤ α}
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun p ↦ WithLp.toLp 2 p + wNom
  have hS_sub : S ⊆ φ '' K₀ := fun w hw ↦ by
    refine ⟨(w - wNom).ofLp, ?_, ?_⟩
    · dsimp only [K₀]
      change Optimization.qpObj H 0 (w - wNom).ofLp ≤ α
      rw [← torqueAwareQPObj_eq_qpObj]
      exact hw.2
    · dsimp only [φ]
      rw [WithLp.toLp_ofLp, sub_add_cancel]
  have hS_comp : IsCompact S :=
    ((Optimization.isCompact_qpSublevel_of_posDef hH 0 α).image
      ((PiLp.continuous_toLp 2 _).add continuous_const)).of_isClosed_subset hS_closed hS_sub
  obtain ⟨wStar, hwStar_S, hwStar_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_obj.continuousOn
  have hwStar_opt : IsTorqueAwareQPOpt H Wa AExt rExtRob wNom wStar := by
    refine ⟨hwStar_S.1.1, hwStar_S.1.2, fun w hw_Wa hw_lin ↦ ?_⟩
    by_cases hw_le : torqueAwareQPObj H w wNom ≤ α
    · exact hwStar_min ⟨⟨hw_Wa, hw_lin⟩, hw_le⟩
    · exact hwStar_S.2.trans (le_of_not_ge hw_le)
  refine ⟨wStar, hwStar_opt, fun w' hw'_opt ↦ ?_⟩
  by_contra hne
  have heq_val : torqueAwareQPObj H w' wNom = torqueAwareQPObj H wStar wNom :=
    le_antisymm (hw'_opt.2.2 wStar hwStar_opt.1 hwStar_opt.2.1)
      (hwStar_opt.2.2 w' hw'_opt.1 hw'_opt.2.1)
  have hm_mem : (1 / 2 : ℝ) • wStar + (1 / 2 : ℝ) • w' ∈ F :=
    hF_conv ⟨hwStar_opt.1, hwStar_opt.2.1⟩ ⟨hw'_opt.1, hw'_opt.2.1⟩
      (by norm_num) (by norm_num) (by norm_num)
  have hlp_ne : (wStar - wNom).ofLp ≠ (w' - wNom).ofLp := fun h ↦ hne (by
    ext k
    have hk := congr_fun h k
    simp only [PiLp.sub_apply] at hk
    linarith [hk])
  have hstrict := (Optimization.strictConvexOn_qpObj_of_posDef hH 0).2
    (Set.mem_univ _) (Set.mem_univ _) hlp_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm_lp : ((1 / 2 : ℝ) • wStar + (1 / 2 : ℝ) • w' - wNom).ofLp =
      (1 / 2 : ℝ) • (wStar - wNom).ofLp + (1 / 2 : ℝ) • (w' - wNom).ofLp := by
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hlt : torqueAwareQPObj H ((1 / 2 : ℝ) • wStar + (1 / 2 : ℝ) • w') wNom <
      torqueAwareQPObj H wStar wNom := by
    rw [torqueAwareQPObj_eq_qpObj, hm_lp, torqueAwareQPObj_eq_qpObj]
    rw [torqueAwareQPObj_eq_qpObj, torqueAwareQPObj_eq_qpObj] at heq_val
    simp only [smul_eq_mul] at hstrict
    linarith
  linarith [hwStar_opt.2.2 _ hm_mem.1 hm_mem.2]

/-- Pairwise collision-avoidance safe set $\mathcal{C} = \bigcap_{(i,j) \in \mathcal{E}}
\mathcal{C}_{ij}$ lifted to the extended state space (Section III-B). -/
def collisionSafeSet {N M : ℕ} (edges : Fin M → Fin N × Fin N) (dMin : ℝ) :
    Set (Fin N → ExtendedQuadrotorAgent) :=
  {z | ∀ e : Fin M, extendedToBase z ∈ pairwiseSafeSet N dMin (edges e).1 (edges e).2}

theorem collisionSafeSet_def {N M : ℕ} (edges : Fin M → Fin N × Fin N) (dMin : ℝ) :
    collisionSafeSet edges dMin =
      {z | ∀ e : Fin M, extendedToBase z ∈ pairwiseSafeSet N dMin (edges e).1 (edges e).2} := by
  rfl

@[simp]
theorem mem_collisionSafeSet_iff {N M : ℕ} {edges : Fin M → Fin N × Fin N} {dMin : ℝ}
    {z : Fin N → ExtendedQuadrotorAgent} :
    z ∈ collisionSafeSet edges dMin ↔
      ∀ e : Fin M, extendedToBase z ∈ pairwiseSafeSet N dMin (edges e).1 (edges e).2 := Iff.rfl

/-- Fourth-order HOCBF safe set $\mathcal{C}_{\mathrm{H}} = \bigcap_{(i,j) \in \mathcal{E}}
\bigcap_{k=0}^3 \{z : \eta_{k,ij}(z) \ge 0\}$ (Section III-B). -/
def extendedSafeSetH {N M : ℕ} (m : Fin N → ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (edges : Fin M → Fin N × Fin N) :
    Set (Fin N → ExtendedQuadrotorAgent) :=
  {z | ∀ e : Fin M,
    0 ≤ eta0 dMin z (edges e).1 (edges e).2 ∧
    0 ≤ eta1 dMin α₁ z (edges e).1 (edges e).2 ∧
    0 ≤ eta2 m dMin α₁ α₂ Δf z (edges e).1 (edges e).2 ∧
    0 ≤ eta3 m g₀ dMin α₁ α₂ α₃ Δf z (edges e).1 (edges e).2}

theorem extendedSafeSetH_def {N M : ℕ} (m : Fin N → ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (edges : Fin M → Fin N × Fin N) :
    extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges =
      {z | ∀ e : Fin M,
        0 ≤ eta0 dMin z (edges e).1 (edges e).2 ∧
        0 ≤ eta1 dMin α₁ z (edges e).1 (edges e).2 ∧
        0 ≤ eta2 m dMin α₁ α₂ Δf z (edges e).1 (edges e).2 ∧
        0 ≤ eta3 m g₀ dMin α₁ α₂ α₃ Δf z (edges e).1 (edges e).2} := by rfl

@[simp]
theorem mem_extendedSafeSetH_iff {N M : ℕ} {m : Fin N → ℝ} {g₀ dMin : ℝ} {α₁ α₂ α₃ : ℝ → ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {edges : Fin M → Fin N × Fin N}
    {z : Fin N → ExtendedQuadrotorAgent} :
    z ∈ extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ↔
      ∀ e : Fin M,
        0 ≤ eta0 dMin z (edges e).1 (edges e).2 ∧
        0 ≤ eta1 dMin α₁ z (edges e).1 (edges e).2 ∧
        0 ≤ eta2 m dMin α₁ α₂ Δf z (edges e).1 (edges e).2 ∧
        0 ≤ eta3 m g₀ dMin α₁ α₂ α₃ Δf z (edges e).1 (edges e).2 := Iff.rfl

/-- Thrust-bounds HOCBF safe set $\mathcal{C}_f = \bigcap_{i \in \mathcal{V}} \bigcap_{\sigma
\in \{-, +\}} \{z : g_{i,\sigma}(z) \ge 0,\; \vartheta_{1,i}^\sigma(z) \ge 0\}$
(Section III-B). -/
def extendedSafeSetF {N : ℕ} (fMin fMax : Fin N → ℝ) (αf₁ : ℝ → ℝ) :
    Set (Fin N → ExtendedQuadrotorAgent) :=
  {z | ∀ i : Fin N,
    0 ≤ thrustLowerBarrier (fMin i) (z i) ∧
    0 ≤ thrustUpperBarrier (fMax i) (z i) ∧
    0 ≤ thrustBarrier1Minus (fMin i) αf₁ (z i) ∧
    0 ≤ thrustBarrier1Plus (fMax i) αf₁ (z i)}

theorem extendedSafeSetF_def {N : ℕ} (fMin fMax : Fin N → ℝ) (αf₁ : ℝ → ℝ) :
    extendedSafeSetF fMin fMax αf₁ =
      {z | ∀ i : Fin N,
        0 ≤ thrustLowerBarrier (fMin i) (z i) ∧
        0 ≤ thrustUpperBarrier (fMax i) (z i) ∧
        0 ≤ thrustBarrier1Minus (fMin i) αf₁ (z i) ∧
        0 ≤ thrustBarrier1Plus (fMax i) αf₁ (z i)} := by rfl

@[simp]
theorem mem_extendedSafeSetF_iff {N : ℕ} {fMin fMax : Fin N → ℝ} {αf₁ : ℝ → ℝ}
    {z : Fin N → ExtendedQuadrotorAgent} :
    z ∈ extendedSafeSetF fMin fMax αf₁ ↔
      ∀ i : Fin N,
        0 ≤ thrustLowerBarrier (fMin i) (z i) ∧
        0 ≤ thrustUpperBarrier (fMax i) (z i) ∧
        0 ≤ thrustBarrier1Minus (fMin i) αf₁ (z i) ∧
        0 ≤ thrustBarrier1Plus (fMax i) αf₁ (z i) := Iff.rfl

theorem extendedSafeSetH_subset_collisionSafeSet {N M : ℕ} (m : Fin N → ℝ) (g₀ dMin : ℝ)
    (α₁ α₂ α₃ : ℝ → ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3) (edges : Fin M → Fin N × Fin N) :
    extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ⊆ collisionSafeSet edges dMin :=
  fun _ hz e ↦ mem_pairwiseSafeSet_iff.mpr (by rw [← eta0_def]; exact (hz e).1)

/-- Theorem 3.3 (`thm:sf_safety`): forward invariance of $\mathcal{C}_{\mathrm{H}} \cap
\mathcal{C}_f$, pairwise collision avoidance $\|p_i(t) - p_j(t)\| \ge d_{\min}$, thrust
invariance $f_i(t) \in [f_i^{\min}, f_i^{\max}]$, and exact nominal input recovery
$w^\star = w^{\mathrm{nom}}$ when $H \succ 0$ and $w^{\mathrm{nom}}$ is feasible. -/
theorem torqueAwareQP_safety_and_nominal_recovery {N M : ℕ}
    {m fMin fMax : Fin N → ℝ} {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {g₀ dMin : ℝ} {edges : Fin M → Fin N × Fin N}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {α₁ α₂ α₃ α₄ αf₁ αf₂ : ℝ → ℝ}
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    {H : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ}
    {ρ4 : Fin M → (Fin N → ExtendedQuadrotorAgent) → ℝ}
    {wNom : (Fin N → ExtendedQuadrotorAgent) → EuclideanSpace ℝ (Fin (4 * N))}
    {wStar : ℝ → EuclideanSpace ℝ (Fin (4 * N))}
    {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ
      (fun t i ↦ teamNu (wStar t) i) (fun t i ↦ teamTau (wStar t) i) z)
    (hH : H.PosDef)
    (hα₁ : ODE.IsExtendedClassK α₁) (hα₂ : ODE.IsExtendedClassK α₂)
    (hα₃ : ODE.IsExtendedClassK α₃) (hα₄ : ODE.IsExtendedClassK α₄)
    (hαf₁ : ODE.IsExtendedClassK αf₁) (hαf₂ : ODE.IsExtendedClassK αf₂)
    (hcα₁ : ContDiff ℝ 3 α₁) (hcα₂ : ContDiff ℝ 2 α₂)
    (hcα₃ : ContDiff ℝ 1 α₃) (hcαf₁ : ContDiff ℝ 1 αf₁)
    (hres : ∀ e : Fin M, ∀ t : ℝ, 0 ≤ t →
      |fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ (z t) (edges e).1 (edges e).2| ≤
        ρ4 e (z t))
    (hqp : ∀ t : ℝ, 0 ≤ t →
      IsTorqueAwareQPOpt H
        (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ (z t))
        (fun e ↦ fullExtendedInputRow m J (z t) (edges e).1 (edges e).2)
        (fun e ↦ ρ4 e (z t) -
          fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ (z t) (edges e).1 (edges e).2)
        (wNom (z t)) (wStar t))
    (hinit : z 0 ∈ extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ∩
      extendedSafeSetF fMin fMax αf₁) :
    (∀ t : ℝ, 0 ≤ t →
      z t ∈ extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ∩
        extendedSafeSetF fMin fMax αf₁) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ e : Fin M,
      dMin ≤ ‖relPos (extendedToBase (z t)) (edges e).1 (edges e).2‖) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N, fMin i ≤ (z t i).f ∧ (z t i).f ≤ fMax i) ∧
    (∀ t : ℝ, 0 ≤ t →
      wNom (z t) ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ (z t) →
      (∀ e : Fin M,
        ρ4 e (z t) -
          fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ (z t) (edges e).1 (edges e).2 ≤
          ⟪fullExtendedInputRow m J (z t) (edges e).1 (edges e).2, wNom (z t)⟫_ℝ) →
      wStar t = wNom (z t)) := by
  have hinv_H : ∀ e : Fin M, ∀ t : ℝ, 0 ≤ t →
      0 ≤ eta0 dMin (z t) (edges e).1 (edges e).2 ∧
      0 ≤ eta1 dMin α₁ (z t) (edges e).1 (edges e).2 ∧
      0 ≤ eta2 m dMin α₁ α₂ Δf (z t) (edges e).1 (edges e).2 ∧
      0 ≤ eta3 m g₀ dMin α₁ α₂ α₃ Δf (z t) (edges e).1 (edges e).2 := by
    intro e
    have h3 : ∀ t : ℝ, 0 ≤ t →
        0 ≤ eta3 m g₀ dMin α₁ α₂ α₃ Δf (z t) (edges e).1 (edges e).2 := fun t ht ↦
      scalar_comparison_principle hα₄
        (fun s hs ↦ hasDerivWithinAt_eta3 htraj (α₄ := α₄)
          hcα₁ hcα₂ hcα₃ (edges e).1 (edges e).2 hs)
        (hinit.1 e).2.2.2
        (fun s hs ↦ by
          have hqp_s := (hqp s hs).2.1 e
          have hres_s := (abs_le.mp (hres e s hs)).1
          have hinner :=
            inner_fullExtendedInputRow m J (z s) (edges e).1 (edges e).2 (wStar s)
          dsimp only at hqp_s
          rw [hinner, teamAgentInput_def, teamAgentInput_def] at hqp_s
          linarith) ht
    have h2 : ∀ t : ℝ, 0 ≤ t →
        0 ≤ eta2 m dMin α₁ α₂ Δf (z t) (edges e).1 (edges e).2 := fun t ht ↦
      scalar_comparison_principle hα₃
        (fun s hs ↦ hasDerivWithinAt_eta2 htraj (α₃ := α₃)
          (hcα₁.of_le (by norm_num)) (hcα₂.of_le (by norm_num)) (edges e).1 (edges e).2 hs)
        (hinit.1 e).2.2.1 (fun s hs ↦ by linarith [h3 s hs]) ht
    have h1 : ∀ t : ℝ, 0 ≤ t →
        0 ≤ eta1 dMin α₁ (z t) (edges e).1 (edges e).2 := fun t ht ↦
      scalar_comparison_principle hα₂
        (fun s hs ↦ hasDerivWithinAt_eta1 htraj (α₂ := α₂)
          (hcα₁.of_le (by norm_num)) (edges e).1 (edges e).2 hs)
        (hinit.1 e).2.1 (fun s hs ↦ by linarith [h2 s hs]) ht
    have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ eta0 dMin (z t) (edges e).1 (edges e).2 := fun t ht ↦
      scalar_comparison_principle hα₁
        (fun s hs ↦ hasDerivWithinAt_eta0 htraj α₁ (edges e).1 (edges e).2 hs)
        (hinit.1 e).1 (fun s hs ↦ by linarith [h1 s hs]) ht
    exact fun t ht ↦ ⟨h0 t ht, h1 t ht, h2 t ht, h3 t ht⟩
  have hinv_f : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
      0 ≤ thrustLowerBarrier (fMin i) (z t i) ∧
      0 ≤ thrustUpperBarrier (fMax i) (z t i) ∧
      0 ≤ thrustBarrier1Minus (fMin i) αf₁ (z t i) ∧
      0 ≤ thrustBarrier1Plus (fMax i) αf₁ (z t i) := by
    intro i
    have hθm : ∀ t : ℝ, 0 ≤ t → 0 ≤ thrustBarrier1Minus (fMin i) αf₁ (z t i) := fun t ht ↦
      scalar_comparison_principle hαf₂
        (fun s hs ↦ hasDerivWithinAt_thrustBarrier1Minus htraj (fMin i) (αf₂ := αf₂) hcαf₁ i hs)
        (hinit.2 i).2.2.1
        (fun s hs ↦ by
          have hw := ((mem_admissibleExtendedInputSet_iff.mp (hqp s hs).1).2 i).1
          rw [teamAgentInput_def] at hw
          linarith) ht
    have hθp : ∀ t : ℝ, 0 ≤ t → 0 ≤ thrustBarrier1Plus (fMax i) αf₁ (z t i) := fun t ht ↦
      scalar_comparison_principle hαf₂
        (fun s hs ↦ hasDerivWithinAt_thrustBarrier1Plus htraj (fMax i) (αf₂ := αf₂) hcαf₁ i hs)
        (hinit.2 i).2.2.2
        (fun s hs ↦ by
          have hw := ((mem_admissibleExtendedInputSet_iff.mp (hqp s hs).1).2 i).2
          rw [teamAgentInput_def] at hw
          linarith) ht
    have hgm : ∀ t : ℝ, 0 ≤ t → 0 ≤ thrustLowerBarrier (fMin i) (z t i) := fun t ht ↦
      scalar_comparison_principle hαf₁
        (fun s hs ↦ hasDerivWithinAt_thrustLowerBarrier htraj (fMin i) αf₁ i hs)
        (hinit.2 i).1 (fun s hs ↦ by linarith [hθm s hs]) ht
    have hgp : ∀ t : ℝ, 0 ≤ t → 0 ≤ thrustUpperBarrier (fMax i) (z t i) := fun t ht ↦
      scalar_comparison_principle hαf₁
        (fun s hs ↦ hasDerivWithinAt_thrustUpperBarrier htraj (fMax i) αf₁ i hs)
        (hinit.2 i).2.1 (fun s hs ↦ by linarith [hθp s hs]) ht
    exact fun t ht ↦ ⟨hgm t ht, hgp t ht, hθm t ht, hθp t ht⟩
  have hsafe_set : ∀ t : ℝ, 0 ≤ t →
      z t ∈ extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ∩
        extendedSafeSetF fMin fMax αf₁ := fun t ht ↦
    ⟨fun e ↦ hinv_H e t ht, fun i ↦ hinv_f i t ht⟩
  refine ⟨hsafe_set, ?_, ?_, ?_⟩
  · intro t ht e
    exact dist_ge_of_mem_pairwiseSafeSet
      (extendedSafeSetH_subset_collisionSafeSet m g₀ dMin α₁ α₂ α₃ Δf edges
        (hsafe_set t ht).1 e)
  · intro t ht i
    have hf := (hsafe_set t ht).2 i
    rw [thrustLowerBarrier_def, thrustUpperBarrier_def] at hf
    exact ⟨by linarith [hf.1], by linarith [hf.2.1]⟩
  · intro t ht hnom_Wa hnom_feas
    have hopt := (hqp t ht).2.2 (wNom (z t)) hnom_Wa hnom_feas
    simp only [torqueAwareQPObj, sub_self, inner_zero_left, mul_zero] at hopt
    by_contra hne
    have hvec_ne : (wStar t - wNom (z t)).ofLp ≠ 0 := fun h0 ↦ hne (by
      ext k; have hk := congr_fun h0 k; simpa [sub_eq_zero] using hk)
    have hstrict := hH.re_dotProduct_pos hvec_ne
    rw [RCLike.re_to_real] at hstrict
    have hinner_eq :
        ⟪wStar t - wNom (z t), WithLp.toLp 2 (H *ᵥ (wStar t - wNom (z t)).ofLp)⟫_ℝ =
          star (wStar t - wNom (z t)).ofLp ⬝ᵥ (H *ᵥ (wStar t - wNom (z t)).ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hinner_eq] at hopt
    linarith

end Papers.arxiv_2609_19362
