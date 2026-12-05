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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.Star.Real

/-!
# Wound Rotor Synchronous Machine Optimal Current Reference Model

Core definitions and quadratic reductions from Section 2 of Parson-Scherban et al.,
*On the Unification of Optimal Current Reference Theory for Wound Rotor Synchronous Machines*
(`arXiv:2604.17165v1`).

## Main declarations

- `WRSMInductanceModel`, `WRSMParameters`: local symmetric inductance matrix $L$ ($L_{rq} = 0$),
  flux offset $\psi$, and machine parameters $(R, G, \omega, i_{r,\mathrm{r}}, i_{s,\mathrm{r}},
  v_{\max}, T_p)$.
- `IsFeasible`, `totalLoss`, `IsOptimal`: original problem $(\mathcal{P})$ with constraints
  (C1)–(C6) and objective (O1).
- `R_eff`, `r_eff`, `c_loss`, `reducedLoss`: quadratic electrical loss model (Section 2.4).
- `Q_v`, `q_v`, `c_v`, `voltageQuad`: convex quadratic field-weakening constraint (Section 2.5).
- `Q_τ`, `q_τ`, `torqueQuad`: indefinite quadratic torque constraint (Section 2.6).
- `PWAPartition`: piecewise-affine flux map decomposition across simplex regions (Section 2.3).
-/

@[expose] public section

noncomputable section

open Matrix

namespace Papers.arxiv_2604_17165

/-! ### 2.1 Local Inductance Model -/

/-- Local affine flux-linkage model $\lambda = L i + \psi$ for a Wound Rotor Synchronous Machine
(WRSM) in rotor-stator coordinates $i = [i_r, i_d, i_q]^\top$, with symmetric inductance matrix $L$
and zero rotor-$q$-axis coupling $L_{rq} = 0$ (Section 2.1). -/
structure WRSMInductanceModel where
  /-- Rotor self-inductance $L_r$. -/
  L_r : ℝ
  /-- Stator $d$-axis self-inductance $L_d$. -/
  L_d : ℝ
  /-- Stator $q$-axis self-inductance $L_q$. -/
  L_q : ℝ
  /-- Rotor-to-$d$-axis mutual inductance $L_{rd}$. -/
  L_rd : ℝ
  /-- Stator $d$-$q$ cross-coupling inductance $L_{dq}$. -/
  L_dq : ℝ
  /-- Rotor flux offset $\psi_r$. -/
  ψ_r : ℝ
  /-- Stator $d$-axis flux offset $\psi_d$. -/
  ψ_d : ℝ
  /-- Stator $q$-axis flux offset $\psi_q$. -/
  ψ_q : ℝ

/-- Saliency difference $L_\delta := L_d - L_q$ (Section 2.1). -/
def WRSMInductanceModel.L_δ (M : WRSMInductanceModel) : ℝ :=
  M.L_d - M.L_q

theorem WRSMInductanceModel.L_δ_def (M : WRSMInductanceModel) :
    M.L_δ = M.L_d - M.L_q := rfl

/-- Local $3 \times 3$ symmetric inductance matrix $L$ with $L_{rq} = L_{qr} = 0$ (Section 2.1). -/
def WRSMInductanceModel.inductanceMatrix (M : WRSMInductanceModel) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M.L_r, M.L_rd, 0;
     M.L_rd, M.L_d, M.L_dq;
     0, M.L_dq, M.L_q]

theorem WRSMInductanceModel.inductanceMatrix_def (M : WRSMInductanceModel) :
    M.inductanceMatrix =
      !![M.L_r, M.L_rd, 0;
         M.L_rd, M.L_d, M.L_dq;
         0, M.L_dq, M.L_q] := rfl

@[simp]
theorem WRSMInductanceModel.inductanceMatrix_apply (M : WRSMInductanceModel) (a b : Fin 3) :
    M.inductanceMatrix a b =
      (!![M.L_r, M.L_rd, 0; M.L_rd, M.L_d, M.L_dq; 0, M.L_dq, M.L_q] :
        Matrix (Fin 3) (Fin 3) ℝ) a b := rfl

/-- Symmetry $L^\top = L$ of the local WRSM inductance matrix (Section 2.1). -/
theorem WRSMInductanceModel.inductanceMatrix_isSymm (M : WRSMInductanceModel) :
    M.inductanceMatrix.IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [WRSMInductanceModel.inductanceMatrix_def]

/-- Local flux offset vector $\psi = [\psi_r, \psi_d, \psi_q]^\top$ (Section 2.1). -/
def WRSMInductanceModel.fluxOffset (M : WRSMInductanceModel) : Fin 3 → ℝ :=
  ![M.ψ_r, M.ψ_d, M.ψ_q]

theorem WRSMInductanceModel.fluxOffset_def (M : WRSMInductanceModel) :
    M.fluxOffset = ![M.ψ_r, M.ψ_d, M.ψ_q] := rfl

@[simp]
theorem WRSMInductanceModel.fluxOffset_apply (M : WRSMInductanceModel) (a : Fin 3) :
    M.fluxOffset a = (![M.ψ_r, M.ψ_d, M.ψ_q] : Fin 3 → ℝ) a := rfl

/-- Local affine flux-linkage map $\phi_{\mathrm{loc}}(i) = L i + \psi$ (Section 2.1). -/
def WRSMInductanceModel.fluxMap (M : WRSMInductanceModel) (i : Fin 3 → ℝ) : Fin 3 → ℝ :=
  M.inductanceMatrix *ᵥ i + M.fluxOffset

theorem WRSMInductanceModel.fluxMap_def (M : WRSMInductanceModel) (i : Fin 3 → ℝ) :
    M.fluxMap i = M.inductanceMatrix *ᵥ i + M.fluxOffset := rfl

@[simp]
theorem WRSMInductanceModel.fluxMap_zero_coord (M : WRSMInductanceModel) (i : Fin 3 → ℝ) :
    M.fluxMap i 0 = M.L_r * i 0 + M.L_rd * i 1 + M.ψ_r := by
  simp [WRSMInductanceModel.fluxMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem WRSMInductanceModel.fluxMap_one_coord (M : WRSMInductanceModel) (i : Fin 3 → ℝ) :
    M.fluxMap i 1 = M.L_rd * i 0 + M.L_d * i 1 + M.L_dq * i 2 + M.ψ_d := by
  simp [WRSMInductanceModel.fluxMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem WRSMInductanceModel.fluxMap_two_coord (M : WRSMInductanceModel) (i : Fin 3 → ℝ) :
    M.fluxMap i 2 = M.L_dq * i 1 + M.L_q * i 2 + M.ψ_q := by
  simp [WRSMInductanceModel.fluxMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### 2.2 Optimal Efficiency Reference Generation Problem -/

/-- Full operating-point parameters for the WRSM optimal current reference problem $(\mathcal{P})$
(Section 2.2). -/
structure WRSMParameters extends WRSMInductanceModel where
  /-- Copper resistance matrix $R \in \mathbb{R}^{3 \times 3}$. -/
  R : Matrix (Fin 3) (Fin 3) ℝ
  /-- Core-loss conductance matrix $G \in \mathbb{R}^{3 \times 3}$. -/
  G : Matrix (Fin 3) (Fin 3) ℝ
  /-- Electrical angular speed $\omega$ ($\omega_e$). -/
  ω : ℝ
  /-- Rated rotor current limit $i_{r,\mathrm{r}}$. -/
  i_r_rated : ℝ
  /-- Rated stator current magnitude limit $i_{s,\mathrm{r}}$. -/
  i_s_rated : ℝ
  /-- Maximum stator phase voltage magnitude $v_{\max}$. -/
  v_max : ℝ
  /-- Requested electromagnetic torque per pole pair $T_p$. -/
  T_p : ℝ

/-- Skew-symmetric $d$-$q$ torque coupling matrix
$J = \begin{bmatrix} 0 & 0 & 0 \\ 0 & 0 & -1 \\ 0 & 1 & 0 \end{bmatrix}$ (Section 2.6). -/
def torqueSkewMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, 0, -1;
     0, 1, 0]

theorem torqueSkewMatrix_def :
    torqueSkewMatrix = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := rfl

@[simp]
theorem torqueSkewMatrix_apply (a b : Fin 3) :
    torqueSkewMatrix a b =
      (!![0, 0, 0; 0, 0, -1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) a b := rfl

/-- Electromagnetic torque per pole pair $\tau_p(i, \lambda) = i^\top J \lambda$ (Section 2.6). -/
def torque (i lam : Fin 3 → ℝ) : ℝ :=
  dotProduct i (torqueSkewMatrix *ᵥ lam)

theorem torque_def (i lam : Fin 3 → ℝ) :
    torque i lam = dotProduct i (torqueSkewMatrix *ᵥ lam) := rfl

@[simp]
theorem torque_apply (i lam : Fin 3 → ℝ) :
    torque i lam = i 2 * lam 1 - i 1 * lam 2 := by
  simp [torque_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Total electrical loss objective $i^\top R i + \omega^2 \lambda^\top G \lambda$
(Section 2.2). -/
def totalLoss (P : WRSMParameters) (i lam : Fin 3 → ℝ) : ℝ :=
  dotProduct i (P.R *ᵥ i) + P.ω ^ 2 * dotProduct lam (P.G *ᵥ lam)

theorem totalLoss_def (P : WRSMParameters) (i lam : Fin 3 → ℝ) :
    totalLoss P i lam = dotProduct i (P.R *ᵥ i) + P.ω ^ 2 * dotProduct lam (P.G *ᵥ lam) := rfl

/-- Feasibility of a current-flux pair $(i, \lambda) \in \mathbb{R}^3 \times \mathbb{R}^3$ for
problem $(\mathcal{P})$ under the rotor, stator, voltage, torque, and flux-map constraints
(Section 2.2). -/
def IsFeasible (P : WRSMParameters) (i lam : Fin 3 → ℝ) : Prop :=
  0 ≤ i 0 ∧
  |i 0| ≤ P.i_r_rated ∧
  Real.sqrt ((i 1) ^ 2 + (i 2) ^ 2) ≤ P.i_s_rated ∧
  |P.ω| * Real.sqrt ((lam 1) ^ 2 + (lam 2) ^ 2) ≤ P.v_max ∧
  torque i lam = P.T_p ∧
  lam = P.toWRSMInductanceModel.fluxMap i

theorem isFeasible_def (P : WRSMParameters) (i lam : Fin 3 → ℝ) :
    IsFeasible P i lam ↔
      0 ≤ i 0 ∧
      |i 0| ≤ P.i_r_rated ∧
      Real.sqrt ((i 1) ^ 2 + (i 2) ^ 2) ≤ P.i_s_rated ∧
      |P.ω| * Real.sqrt ((lam 1) ^ 2 + (lam 2) ^ 2) ≤ P.v_max ∧
      torque i lam = P.T_p ∧
      lam = P.toWRSMInductanceModel.fluxMap i := Iff.rfl

/-- Equivalent squared-norm form of `IsFeasible` under nonnegative machine ratings
$i_{s,\mathrm{r}} \ge 0$ and $v_{\max} \ge 0$ (Section 2.2). -/
theorem isFeasible_iff_sq (P : WRSMParameters) (his : 0 ≤ P.i_s_rated) (hv : 0 ≤ P.v_max)
    (i lam : Fin 3 → ℝ) :
    IsFeasible P i lam ↔
      0 ≤ i 0 ∧
      |i 0| ≤ P.i_r_rated ∧
      (i 1) ^ 2 + (i 2) ^ 2 ≤ P.i_s_rated ^ 2 ∧
      P.ω ^ 2 * ((lam 1) ^ 2 + (lam 2) ^ 2) ≤ P.v_max ^ 2 ∧
      torque i lam = P.T_p ∧
      lam = P.toWRSMInductanceModel.fluxMap i := by
  have hsq1 : Real.sqrt ((i 1) ^ 2 + (i 2) ^ 2) ≤ P.i_s_rated ↔
      (i 1) ^ 2 + (i 2) ^ 2 ≤ P.i_s_rated ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨his, h⟩⟩
  have hsq2 : |P.ω| * Real.sqrt ((lam 1) ^ 2 + (lam 2) ^ 2) ≤ P.v_max ↔
      P.ω ^ 2 * ((lam 1) ^ 2 + (lam 2) ^ 2) ≤ P.v_max ^ 2 := by
    have hmul : |P.ω| * Real.sqrt ((lam 1) ^ 2 + (lam 2) ^ 2) =
        Real.sqrt (P.ω ^ 2 * ((lam 1) ^ 2 + (lam 2) ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg P.ω), Real.sqrt_sq_eq_abs]
    rw [hmul, Real.sqrt_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv, h⟩⟩
  simp only [isFeasible_def, hsq1, hsq2]

/-- Global optimality of $(i^\star, \lambda^\star)$ for $(\mathcal{P})$ (Section 2.2). -/
def IsOptimal (P : WRSMParameters) (istar lamstar : Fin 3 → ℝ) : Prop :=
  IsFeasible P istar lamstar ∧
  ∀ i lam : Fin 3 → ℝ, IsFeasible P i lam → totalLoss P istar lamstar ≤ totalLoss P i lam

/-! ### 2.4 Loss Model -/

/-- Effective quadratic loss matrix $R_{\mathrm{eff}} := R + \omega^2 L^\top G L$ (Section 2.4). -/
def R_eff (P : WRSMParameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  P.R + P.ω ^ 2 • (P.inductanceMatrixᵀ * P.G * P.inductanceMatrix)

theorem R_eff_def (P : WRSMParameters) :
    R_eff P = P.R + P.ω ^ 2 • (P.inductanceMatrixᵀ * P.G * P.inductanceMatrix) := rfl

/-- Effective linear loss vector $r_{\mathrm{eff}} := 2 \omega^2 L^\top G \psi$ (Section 2.4). -/
def r_eff (P : WRSMParameters) : Fin 3 → ℝ :=
  (2 * P.ω ^ 2) • (P.inductanceMatrixᵀ *ᵥ (P.G *ᵥ P.fluxOffset))

theorem r_eff_def (P : WRSMParameters) :
    r_eff P = (2 * P.ω ^ 2) • (P.inductanceMatrixᵀ *ᵥ (P.G *ᵥ P.fluxOffset)) := rfl

/-- Constant flux-offset core-loss term $c := \omega^2 \psi^\top G \psi$ (Section 2.4). -/
def c_loss (P : WRSMParameters) : ℝ :=
  P.ω ^ 2 * dotProduct P.fluxOffset (P.G *ᵥ P.fluxOffset)

theorem c_loss_def (P : WRSMParameters) :
    c_loss P = P.ω ^ 2 * dotProduct P.fluxOffset (P.G *ᵥ P.fluxOffset) := rfl

/-- Reduced quadratic loss $\pi(i) = i^\top R_{\mathrm{eff}} i + r_{\mathrm{eff}}^\top i + c$
obtained by substituting $\lambda = L i + \psi$ into the total loss objective (Section 2.4). -/
def reducedLoss (P : WRSMParameters) (i : Fin 3 → ℝ) : ℝ :=
  dotProduct i (R_eff P *ᵥ i) + dotProduct (r_eff P) i + c_loss P

theorem reducedLoss_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    reducedLoss P i = dotProduct i (R_eff P *ᵥ i) + dotProduct (r_eff P) i + c_loss P := rfl

/-- Substituting $\lambda = L i + \psi$ into total electrical loss yields $\pi(i)$ whenever $G$
is symmetric (Section 2.4). -/
theorem totalLoss_eq_reducedLoss (P : WRSMParameters) (hG : P.G.IsSymm) (i : Fin 3 → ℝ) :
    totalLoss P i (P.toWRSMInductanceModel.fluxMap i) = reducedLoss P i := by
  have hG01 : P.G 0 1 = P.G 1 0 := hG.apply 1 0
  have hG02 : P.G 0 2 = P.G 2 0 := hG.apply 2 0
  have hG12 : P.G 1 2 = P.G 2 1 := hG.apply 2 1
  simp only [totalLoss_def, reducedLoss_def, R_eff_def, r_eff_def, c_loss_def,
    WRSMInductanceModel.fluxMap_def, dotProduct, Matrix.mulVec, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three, WRSMInductanceModel.inductanceMatrix_apply,
    WRSMInductanceModel.fluxOffset_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hG01, hG02, hG12]
  ring

/-- Symmetry of $R_{\mathrm{eff}}$ when $R$ and $G$ are symmetric (Section 2.4). -/
theorem R_eff_isSymm (P : WRSMParameters) (hR : P.R.IsSymm) (hG : P.G.IsSymm) :
    (R_eff P).IsSymm := by
  rw [R_eff_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hR.eq, hG.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness $R_{\mathrm{eff}} \succeq 0$ when $R \succeq 0$ and $G \succeq 0$
(Section 2.4). -/
theorem R_eff_posSemidef (P : WRSMParameters) (hR : P.R.PosSemidef) (hG : P.G.PosSemidef) :
    (R_eff P).PosSemidef := by
  rw [R_eff_def]
  have hLGL : (P.inductanceMatrixᵀ * P.G * P.inductanceMatrix).PosSemidef := by
    simpa [Matrix.mul_assoc, conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same P.inductanceMatrix
  exact hR.add (hLGL.smul (sq_nonneg P.ω))

/-- Positive definiteness $R_{\mathrm{eff}} \succ 0$ when $R \succ 0$ and $G \succeq 0$
(Section 3.3). -/
theorem R_eff_posDef (P : WRSMParameters) (hR : P.R.PosDef) (hG : P.G.PosSemidef) :
    (R_eff P).PosDef := by
  have hpsd := R_eff_posSemidef P hR.posSemidef hG
  refine ⟨hpsd.1, fun x hx ↦ ?_⟩
  have hLGL : (P.inductanceMatrixᵀ * P.G * P.inductanceMatrix).PosSemidef := by
    simpa [Matrix.mul_assoc, conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same P.inductanceMatrix
  have h1 := hR.2 hx
  have h2 := (hLGL.smul (sq_nonneg P.ω)).2 x
  calc
    0 < x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * P.R a b * xb := h1
    _ ≤ (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * P.R a b * xb) +
        (x.sum fun a xa ↦ x.sum fun b xb ↦
          star xa * (P.ω ^ 2 • (P.inductanceMatrixᵀ * P.G * P.inductanceMatrix)) a b * xb) :=
      le_add_of_nonneg_right h2
    _ = x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * R_eff P a b * xb := by
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      simp only [R_eff_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring

/-! ### 2.5 Field Weakening Model -/

/-- Quadratic field-weakening matrix $Q_v$ from substituting $\lambda = L i + \psi$ into the
voltage limit (Section 2.5). -/
def Q_v (M : WRSMInductanceModel) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M.L_rd ^ 2, M.L_rd * M.L_d, M.L_rd * M.L_dq;
     M.L_rd * M.L_d, M.L_d ^ 2 + M.L_dq ^ 2, M.L_d * M.L_dq + M.L_dq * M.L_q;
     M.L_rd * M.L_dq, M.L_d * M.L_dq + M.L_dq * M.L_q, M.L_dq ^ 2 + M.L_q ^ 2]

theorem Q_v_def (M : WRSMInductanceModel) :
    Q_v M =
      !![M.L_rd ^ 2, M.L_rd * M.L_d, M.L_rd * M.L_dq;
         M.L_rd * M.L_d, M.L_d ^ 2 + M.L_dq ^ 2, M.L_d * M.L_dq + M.L_dq * M.L_q;
         M.L_rd * M.L_dq, M.L_d * M.L_dq + M.L_dq * M.L_q, M.L_dq ^ 2 + M.L_q ^ 2] := rfl

@[simp]
theorem Q_v_apply (M : WRSMInductanceModel) (a b : Fin 3) :
    Q_v M a b =
      (!![M.L_rd ^ 2, M.L_rd * M.L_d, M.L_rd * M.L_dq;
          M.L_rd * M.L_d, M.L_d ^ 2 + M.L_dq ^ 2, M.L_d * M.L_dq + M.L_dq * M.L_q;
          M.L_rd * M.L_dq, M.L_d * M.L_dq + M.L_dq * M.L_q, M.L_dq ^ 2 + M.L_q ^ 2] :
        Matrix (Fin 3) (Fin 3) ℝ) a b := rfl

/-- Linear field-weakening vector $q_v$ (Section 2.5). -/
def q_v (M : WRSMInductanceModel) : Fin 3 → ℝ :=
  ![2 * (M.L_rd * M.ψ_d),
    2 * (M.L_d * M.ψ_d + M.L_dq * M.ψ_q),
    2 * (M.L_dq * M.ψ_d + M.L_q * M.ψ_q)]

theorem q_v_def (M : WRSMInductanceModel) :
    q_v M =
      ![2 * (M.L_rd * M.ψ_d),
        2 * (M.L_d * M.ψ_d + M.L_dq * M.ψ_q),
        2 * (M.L_dq * M.ψ_d + M.L_q * M.ψ_q)] := rfl

@[simp]
theorem q_v_apply (M : WRSMInductanceModel) (a : Fin 3) :
    q_v M a =
      (![2 * (M.L_rd * M.ψ_d),
         2 * (M.L_d * M.ψ_d + M.L_dq * M.ψ_q),
         2 * (M.L_dq * M.ψ_d + M.L_q * M.ψ_q)] : Fin 3 → ℝ) a := rfl

/-- Scaled voltage threshold $\bar{v} := v_{\max} / |\omega_e|$ (Section 2.5). -/
def v_bar (P : WRSMParameters) : ℝ :=
  P.v_max / |P.ω|

theorem v_bar_def (P : WRSMParameters) :
    v_bar P = P.v_max / |P.ω| := rfl

/-- Constant voltage term $c_v := \psi_d^2 + \psi_q^2 - \bar{v}^2$ (Section 2.5). -/
def c_v (P : WRSMParameters) : ℝ :=
  P.ψ_d ^ 2 + P.ψ_q ^ 2 - (v_bar P) ^ 2

theorem c_v_def (P : WRSMParameters) :
    c_v P = P.ψ_d ^ 2 + P.ψ_q ^ 2 - (v_bar P) ^ 2 := rfl

/-- Quadratic field-weakening polynomial $i^\top Q_v i + q_v^\top i + c_v$ (Section 2.5). -/
def voltageQuad (P : WRSMParameters) (i : Fin 3 → ℝ) : ℝ :=
  dotProduct i (Q_v P.toWRSMInductanceModel *ᵥ i) +
    dotProduct (q_v P.toWRSMInductanceModel) i + c_v P

theorem voltageQuad_def (P : WRSMParameters) (i : Fin 3 → ℝ) :
    voltageQuad P i =
      dotProduct i (Q_v P.toWRSMInductanceModel *ᵥ i) +
        dotProduct (q_v P.toWRSMInductanceModel) i + c_v P := rfl

/-- Exact algebraic identity $\|\lambda_{dq}(i)\|^2 - \bar{v}^2 = i^\top Q_v i + q_v^\top i + c_v$
(Section 2.5). -/
theorem norm_sq_flux_dq_sub_v_bar_sq (P : WRSMParameters) (i : Fin 3 → ℝ) :
    (P.toWRSMInductanceModel.fluxMap i 1) ^ 2 + (P.toWRSMInductanceModel.fluxMap i 2) ^ 2 -
      (v_bar P) ^ 2 = voltageQuad P i := by
  simp [voltageQuad_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three, c_v_def]
  ring

/-- Equivalence between (C4) and the convex quadratic inequality
$i^\top Q_v i + q_v^\top i + c_v \le 0$ for nonzero electrical speed $\omega \neq 0$
(Section 2.5). -/
theorem voltage_constraint_iff_quad (P : WRSMParameters) (hω : P.ω ≠ 0) (i : Fin 3 → ℝ) :
    P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
      (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) ≤ P.v_max ^ 2 ↔ voltageQuad P i ≤ 0 := by
  have hω2_pos : 0 < P.ω ^ 2 := sq_pos_of_ne_zero hω
  have hvbar_sq : P.ω ^ 2 * (v_bar P) ^ 2 = P.v_max ^ 2 := by
    rw [v_bar_def, div_pow, sq_abs, mul_div_cancel₀ _ hω2_pos.ne']
  rw [← norm_sq_flux_dq_sub_v_bar_sq]
  constructor
  · intro h
    have hmul : P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2 - (v_bar P) ^ 2) ≤ 0 := by
      linarith
    exact nonpos_of_mul_nonpos_right hmul hω2_pos
  · intro h
    have hmul : P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2 - (v_bar P) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hω2_pos.le h
    linarith

/-- Symmetry of $Q_v$ (Section 2.5). -/
theorem Q_v_isSymm (M : WRSMInductanceModel) : (Q_v M).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Q_v_apply]

/-- Positive semidefiniteness $Q_v \succeq 0$, certifying convexity of the quadratic field-weakening
constraint (Section 2.5). -/
theorem Q_v_posSemidef (M : WRSMInductanceModel) : (Q_v M).PosSemidef := by
  let L_dq_mat : Matrix (Fin 2) (Fin 3) ℝ :=
    !![M.L_rd, M.L_d, M.L_dq;
       0, M.L_dq, M.L_q]
  have hfac : Q_v M = L_dq_matᵀ * L_dq_mat := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [L_dq_mat, Q_v_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hfac]
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self L_dq_mat

/-! ### 2.6 Torque Model -/

/-- Symmetric quadratic torque matrix
$Q_\tau = \frac{1}{2}(J L + L^\top J^\top) = \begin{bmatrix} 0 & 0 & L_{rd}/2 \\ 0 & -L_{dq} &
L_\delta/2 \\ L_{rd}/2 & L_\delta/2 & L_{dq} \end{bmatrix}$ (Section 2.6). -/
def Q_τ (M : WRSMInductanceModel) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, M.L_rd / 2;
     0, -M.L_dq, M.L_δ / 2;
     M.L_rd / 2, M.L_δ / 2, M.L_dq]

theorem Q_τ_def (M : WRSMInductanceModel) :
    Q_τ M =
      !![0, 0, M.L_rd / 2;
         0, -M.L_dq, M.L_δ / 2;
         M.L_rd / 2, M.L_δ / 2, M.L_dq] := rfl

@[simp]
theorem Q_τ_apply (M : WRSMInductanceModel) (a b : Fin 3) :
    Q_τ M a b =
      (!![0, 0, M.L_rd / 2;
          0, -M.L_dq, M.L_δ / 2;
          M.L_rd / 2, M.L_δ / 2, M.L_dq] : Matrix (Fin 3) (Fin 3) ℝ) a b := rfl

/-- Linear torque vector $q_\tau = J \psi = [0, -\psi_q, \psi_d]^\top$ (Section 2.6). -/
def q_τ (M : WRSMInductanceModel) : Fin 3 → ℝ :=
  ![0, -M.ψ_q, M.ψ_d]

theorem q_τ_def (M : WRSMInductanceModel) :
    q_τ M = ![0, -M.ψ_q, M.ψ_d] := rfl

@[simp]
theorem q_τ_apply (M : WRSMInductanceModel) (a : Fin 3) :
    q_τ M a = (![0, -M.ψ_q, M.ψ_d] : Fin 3 → ℝ) a := rfl

/-- Quadratic electromagnetic torque function $i^\top Q_\tau i + q_\tau^\top i$ (Section 2.6). -/
def torqueQuad (M : WRSMInductanceModel) (i : Fin 3 → ℝ) : ℝ :=
  dotProduct i (Q_τ M *ᵥ i) + dotProduct (q_τ M) i

theorem torqueQuad_def (M : WRSMInductanceModel) (i : Fin 3 → ℝ) :
    torqueQuad M i = dotProduct i (Q_τ M *ᵥ i) + dotProduct (q_τ M) i := rfl

/-- Matrix identity $Q_\tau = \frac{1}{2}(J L + L^\top J^\top)$ (Section 2.6). -/
theorem Q_τ_eq_half_symm (M : WRSMInductanceModel) :
    Q_τ M =
      ((1 / 2 : ℝ)) • (torqueSkewMatrix * M.inductanceMatrix +
        M.inductanceMatrixᵀ * torqueSkewMatrixᵀ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Q_τ_apply, WRSMInductanceModel.L_δ_def, WRSMInductanceModel.inductanceMatrix_apply,
      torqueSkewMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Vector identity $q_\tau = J \psi$ (Section 2.6). -/
theorem q_τ_eq_mulVec (M : WRSMInductanceModel) :
    q_τ M = torqueSkewMatrix *ᵥ M.fluxOffset := by
  ext a
  fin_cases a <;>
    simp [q_τ_apply, WRSMInductanceModel.fluxOffset_apply, torqueSkewMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact quadratic torque identity $\tau_p(i, L i + \psi) = i^\top Q_\tau i + q_\tau^\top i$
(Section 2.6). -/
theorem torque_eq_quad (M : WRSMInductanceModel) (i : Fin 3 → ℝ) :
    torque i (M.fluxMap i) = torqueQuad M i := by
  simp [torqueQuad_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three, WRSMInductanceModel.L_δ_def]
  ring

/-- Symmetry of $Q_\tau$ (Section 2.6). -/
theorem Q_τ_isSymm (M : WRSMInductanceModel) : (Q_τ M).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Q_τ_apply]

/-- Tracelessness $\mathrm{tr}(Q_\tau) = 0$ (Section 2.6). -/
theorem Q_τ_trace_eq_zero (M : WRSMInductanceModel) : (Q_τ M).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, Q_τ_apply]

/-- Indefiniteness of $Q_\tau$: whenever $Q_\tau \neq 0$ (i.e., at least one of $L_{rd}, L_{dq},
L_\delta$ is nonzero), the quadratic form $i \mapsto i^\top Q_\tau i$ takes both strictly positive
and strictly negative values (Section 2.6). -/
theorem Q_τ_indefinite (M : WRSMInductanceModel)
    (hne : M.L_rd ≠ 0 ∨ M.L_dq ≠ 0 ∨ M.L_δ ≠ 0) :
    (∃ u : Fin 3 → ℝ, 0 < dotProduct u (Q_τ M *ᵥ u)) ∧
    (∃ v : Fin 3 → ℝ, dotProduct v (Q_τ M *ᵥ v) < 0) := by
  have hquad : ∀ x : Fin 3 → ℝ,
      dotProduct x (Q_τ M *ᵥ x) =
        M.L_rd * x 0 * x 2 - M.L_dq * (x 1) ^ 2 + M.L_δ * x 1 * x 2 + M.L_dq * (x 2) ^ 2 := by
    intro x
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rcases hne with hrd | hdq | hδ
  · refine ⟨⟨![(1 - M.L_dq) / M.L_rd, 0, 1], ?_⟩, ⟨![(-1 - M.L_dq) / M.L_rd, 0, 1], ?_⟩⟩
    · rw [hquad]; simp [mul_div_cancel₀ (1 - M.L_dq) hrd]
    · rw [hquad]; simp [mul_div_cancel₀ (-1 - M.L_dq) hrd]
  · rcases lt_trichotomy M.L_dq 0 with hneg | hzero | hpos
    · refine ⟨⟨![0, 1, 0], ?_⟩, ⟨![0, 0, 1], ?_⟩⟩
      · rw [hquad]; simp; linarith
      · rw [hquad]; simp; linarith
    · exact absurd hzero hdq
    · refine ⟨⟨![0, 0, 1], ?_⟩, ⟨![0, 1, 0], ?_⟩⟩
      · rw [hquad]; simp; linarith
      · rw [hquad]; simp; linarith
  · rcases lt_trichotomy M.L_δ 0 with hneg | hzero | hpos
    · refine ⟨⟨![0, 1, -1], ?_⟩, ⟨![0, 1, 1], ?_⟩⟩
      · rw [hquad]; simp; linarith
      · rw [hquad]; simp; linarith
    · exact absurd hzero hδ
    · refine ⟨⟨![0, 1, 1], ?_⟩, ⟨![0, 1, -1], ?_⟩⟩
      · rw [hquad]; simp; linarith
      · rw [hquad]; simp; linarith

/-! ### 2.3 Reduced Current-Space Feasibility & Piecewise-Affine (PWA) Decomposition -/

/-- Current-space feasibility of $i \in \mathbb{R}^3$ for $(\mathcal{P})$ after eliminating
$\lambda = L i + \psi$ (Section 2.2–2.6). -/
def IsCurrentFeasible (P : WRSMParameters) (i : Fin 3 → ℝ) : Prop :=
  0 ≤ i 0 ∧
  |i 0| ≤ P.i_r_rated ∧
  Real.sqrt ((i 1) ^ 2 + (i 2) ^ 2) ≤ P.i_s_rated ∧
  |P.ω| * Real.sqrt ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
    (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) ≤ P.v_max ∧
  torqueQuad P.toWRSMInductanceModel i = P.T_p

/-- Equivalent squared-norm form of `IsCurrentFeasible` under nonnegative machine ratings
$i_{s,\mathrm{r}} \ge 0$ and $v_{\max} \ge 0$ (Section 2.2–2.6). -/
theorem isCurrentFeasible_iff_sq (P : WRSMParameters) (his : 0 ≤ P.i_s_rated)
    (hv : 0 ≤ P.v_max) (i : Fin 3 → ℝ) :
    IsCurrentFeasible P i ↔
      0 ≤ i 0 ∧
      |i 0| ≤ P.i_r_rated ∧
      (i 1) ^ 2 + (i 2) ^ 2 ≤ P.i_s_rated ^ 2 ∧
      P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) ≤ P.v_max ^ 2 ∧
      torqueQuad P.toWRSMInductanceModel i = P.T_p := by
  have hsq1 : Real.sqrt ((i 1) ^ 2 + (i 2) ^ 2) ≤ P.i_s_rated ↔
      (i 1) ^ 2 + (i 2) ^ 2 ≤ P.i_s_rated ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨his, h⟩⟩
  have hsq2 : |P.ω| * Real.sqrt ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
      (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) ≤ P.v_max ↔
      P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) ≤ P.v_max ^ 2 := by
    have hmul : |P.ω| * Real.sqrt ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
        (P.toWRSMInductanceModel.fluxMap i 2) ^ 2) =
        Real.sqrt (P.ω ^ 2 * ((P.toWRSMInductanceModel.fluxMap i 1) ^ 2 +
          (P.toWRSMInductanceModel.fluxMap i 2) ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg P.ω), Real.sqrt_sq_eq_abs]
    rw [hmul, Real.sqrt_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv, h⟩⟩
  simp only [IsCurrentFeasible, hsq1, hsq2]

/-- Every current-feasible operating point satisfies nonnegative ratings $0 \le i_{r,\mathrm{r}}$,
$0 \le i_{s,\mathrm{r}}$, and $0 \le v_{\max}$. -/
theorem isCurrentFeasible_ratings_nonneg {P : WRSMParameters} {i : Fin 3 → ℝ}
    (hi : IsCurrentFeasible P i) :
    0 ≤ P.i_r_rated ∧ 0 ≤ P.i_s_rated ∧ 0 ≤ P.v_max := by
  rcases hi with ⟨_, hir, his, hv, _⟩
  exact ⟨(abs_nonneg _).trans hir, (Real.sqrt_nonneg _).trans his,
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans hv⟩

/-- Equivalence between joint $(i, \lambda)$ feasibility in $(\mathcal{P})$ and reduced
current-space feasibility (Section 2.2–2.6). -/
theorem isFeasible_iff_isCurrentFeasible (P : WRSMParameters) (i lam : Fin 3 → ℝ) :
    IsFeasible P i lam ↔ lam = P.toWRSMInductanceModel.fluxMap i ∧ IsCurrentFeasible P i := by
  simp only [isFeasible_def, IsCurrentFeasible, ← torque_eq_quad]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    subst h6
    exact ⟨rfl, h1, h2, h3, h4, h5⟩
  · rintro ⟨rfl, h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, rfl⟩

/-- Piecewise-affine (PWA) flux map partition of a current domain $\mathcal{I} \subset \mathbb{R}^3$
into $N$ polyhedral simplex regions $\mathcal{I}_j = \{i : A_j i \le b_j\}$, each equipped with a
local affine inductance model $(L_j, \psi_j)$ (Section 2.3). -/
structure PWAPartition (N : ℕ) where
  /-- Number of halfspace inequalities per simplex region. -/
  k_ineq : ℕ
  /-- Halfspace normal matrices $A_j$. -/
  A : Fin N → Matrix (Fin k_ineq) (Fin 3) ℝ
  /-- Halfspace right-hand-side vectors $b_j$. -/
  b : Fin N → (Fin k_ineq → ℝ)
  /-- Local affine inductance model on each region $\mathcal{I}_j$. -/
  models : Fin N → WRSMInductanceModel
  /-- Global current domain $\mathcal{I} \subset \mathbb{R}^3$. -/
  domain : Set (Fin 3 → ℝ)
  /-- Covering of $\mathcal{I}$ by the halfspace regions $\mathcal{I}_j$. -/
  cover : domain = ⋃ j : Fin N, {i : Fin 3 → ℝ | ∀ r : Fin k_ineq, (A j *ᵥ i) r ≤ b j r}

/-- Region membership predicate $i \in \mathcal{I}_j = \{i : A_j i \le b_j\}$ (Section 2.3). -/
def PWAPartition.memRegion {N : ℕ} (part : PWAPartition N) (j : Fin N) (i : Fin 3 → ℝ) : Prop :=
  ∀ r : Fin part.k_ineq, (part.A j *ᵥ i) r ≤ part.b j r

/-- Regional WRSM problem parameters obtained by equipping global machine parameters with the
$j$-th simplex's local affine flux model (Section 2.3). -/
def PWAPartition.regionParams {N : ℕ} (part : PWAPartition N) (P : WRSMParameters) (j : Fin N) :
    WRSMParameters :=
  { toWRSMInductanceModel := part.models j
    R := P.R
    G := P.G
    ω := P.ω
    i_r_rated := P.i_r_rated
    i_s_rated := P.i_s_rated
    v_max := P.v_max
    T_p := P.T_p }

/-- Continuity compatibility of a PWA flux map across overlapping simplex boundaries
(Section 2.3). -/
def PWAPartition.IsCompatible {N : ℕ} (part : PWAPartition N) : Prop :=
  ∀ (j₁ j₂ : Fin N) (i : Fin 3 → ℝ),
    part.memRegion j₁ i → part.memRegion j₂ i →
      (part.models j₁).fluxMap i = (part.models j₂).fluxMap i

/-- Global piecewise-affine flux map $\phi_{\mathrm{PWA}} : \mathbb{R}^3 \to \mathbb{R}^3$
defined on `part.domain` by selecting any covering region $\mathcal{I}_j \ni i$ (well-defined
across boundaries whenever `part.IsCompatible` holds) (Section 2.3). -/
def PWAPartition.globalFluxMap {N : ℕ} (part : PWAPartition N) (i : Fin 3 → ℝ) : Fin 3 → ℝ :=
  by
    classical
    exact if h : ∃ j : Fin N, part.memRegion j i then
      (part.models h.choose).fluxMap i
    else 0

/-- On any region $\mathcal{I}_j$ of a compatible PWA partition, `part.globalFluxMap i` agrees
identically with the local affine map `(part.models j).fluxMap i` (Section 2.3). -/
theorem PWAPartition.globalFluxMap_eq_of_memRegion {N : ℕ} (part : PWAPartition N)
    (hcomp : part.IsCompatible) {j : Fin N} {i : Fin 3 → ℝ} (hmem : part.memRegion j i) :
    part.globalFluxMap i = (part.models j).fluxMap i := by
  classical
  have hex : ∃ j' : Fin N, part.memRegion j' i := ⟨j, hmem⟩
  rw [PWAPartition.globalFluxMap, dite_eq_left hex]
  exact hcomp hex.choose j i hex.choose_spec hmem

/-- Global continuity of the piecewise-affine flux map $\phi_{\mathrm{PWA}}$ on $\mathcal{I}$
when `part.IsCompatible` holds (Section 2.3). -/
theorem PWAPartition.continuousOn_globalFluxMap {N : ℕ} (part : PWAPartition N)
    (hcomp : part.IsCompatible) :
    ContinuousOn part.globalFluxMap part.domain := by
  let S : Fin N → Set (Fin 3 → ℝ) := fun j ↦ {i : Fin 3 → ℝ | part.memRegion j i}
  have hcover : part.domain = ⋃ j : Fin N, S j := part.cover
  have hlf : LocallyFinite S := fun x ↦ ⟨Set.univ, Filter.univ_mem, Set.finite_univ.subset
    (Set.subset_univ _)⟩
  have hcl : ∀ j : Fin N, IsClosed (S j) := by
    intro j
    have heq : S j = ⋂ r : Fin part.k_ineq, {i : Fin 3 → ℝ | (part.A j *ᵥ i) r ≤ part.b j r} := by
      ext i; simp [S, PWAPartition.memRegion]
    rw [heq]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
    have heq_mul : (fun i : Fin 3 → ℝ ↦ (part.A j *ᵥ i) r) =
        fun i ↦ part.A j r 0 * i 0 + part.A j r 1 * i 1 + part.A j r 2 * i 2 := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq_mul]
    exact ((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).add
      (continuous_const.mul (continuous_apply 2))
  have hcont : ∀ j : Fin N, ContinuousOn part.globalFluxMap (S j) := by
    intro j
    have heq : Set.EqOn part.globalFluxMap (fun i ↦ (part.models j).fluxMap i) (S j) :=
      fun i hi ↦ part.globalFluxMap_eq_of_memRegion hcomp hi
    refine Continuous.continuousOn ?_ |>.congr heq
    refine continuous_pi fun a ↦ ?_
    have heq_coord : (fun i : Fin 3 → ℝ ↦ (part.models j).fluxMap i a) =
        fun i ↦ (part.models j).inductanceMatrix a 0 * i 0 +
          (part.models j).inductanceMatrix a 1 * i 1 +
          (part.models j).inductanceMatrix a 2 * i 2 + (part.models j).fluxOffset a := by
      ext i
      simp [WRSMInductanceModel.fluxMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        add_assoc]
    rw [heq_coord]
    exact (((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).add
      (continuous_const.mul (continuous_apply 2))).add continuous_const
  rw [hcover]
  exact hlf.continuousOn_iUnion hcl hcont

/-- Global feasibility of $(i, \lambda)$ over the PWA domain $\mathcal{I} = \bigcup_{j=1}^N
\mathcal{I}_j$ (Section 2.3). -/
def PWAPartition.IsGlobalFeasible {N : ℕ} (part : PWAPartition N) (P : WRSMParameters)
    (i lam : Fin 3 → ℝ) : Prop :=
  i ∈ part.domain ∧ ∃ j : Fin N, part.memRegion j i ∧ IsFeasible (part.regionParams P j) i lam

/-- Global PWA feasibility reduces to regional QCQP feasibility in at least one simplex
$\mathcal{I}_j$ (Section 2.3). -/
theorem pwa_global_feasible_iff_exists_region {N : ℕ} (part : PWAPartition N) (P : WRSMParameters)
    (i lam : Fin 3 → ℝ) :
    part.IsGlobalFeasible P i lam ↔
      ∃ j : Fin N, part.memRegion j i ∧ IsFeasible (part.regionParams P j) i lam := by
  refine ⟨fun h ↦ h.2, fun ⟨j, hmem, hfeas⟩ ↦ ⟨?_, j, hmem, hfeas⟩⟩
  rw [part.cover]
  exact Set.mem_iUnion.mpr ⟨j, hmem⟩

/-- Global optimality over the PWA partition $\mathcal{I} = \bigcup_{j=1}^N \mathcal{I}_j$ is
equivalent to regional feasibility in some simplex $j^\star$ and reduced-loss minimality across
all simplices (Section 2.3). -/
theorem pwa_global_opt_iff_min_across_regions {N : ℕ} (part : PWAPartition N) (P : WRSMParameters)
    (hG : P.G.IsSymm) (istar lamstar : Fin 3 → ℝ) :
    (part.IsGlobalFeasible P istar lamstar ∧
      ∀ i lam : Fin 3 → ℝ, part.IsGlobalFeasible P i lam →
        totalLoss P istar lamstar ≤ totalLoss P i lam) ↔
    (∃ jstar : Fin N,
      part.memRegion jstar istar ∧
      lamstar = (part.models jstar).fluxMap istar ∧
      IsCurrentFeasible (part.regionParams P jstar) istar ∧
      ∀ j : Fin N, ∀ i : Fin 3 → ℝ,
        part.memRegion j i → IsCurrentFeasible (part.regionParams P j) i →
          reducedLoss (part.regionParams P jstar) istar ≤
            reducedLoss (part.regionParams P j) i) := by
  have hloss_eq : ∀ (j : Fin N) (i : Fin 3 → ℝ),
      totalLoss P i ((part.models j).fluxMap i) = reducedLoss (part.regionParams P j) i := by
    intro j i
    exact totalLoss_eq_reducedLoss (part.regionParams P j) hG i
  constructor
  · rintro ⟨hglob, hmin⟩
    obtain ⟨jstar, hmem, hfeas⟩ :=
      (pwa_global_feasible_iff_exists_region part P istar lamstar).mp hglob
    obtain ⟨hlam, hcurr⟩ := (isFeasible_iff_isCurrentFeasible _ istar lamstar).mp hfeas
    dsimp only [PWAPartition.regionParams] at hlam
    refine ⟨jstar, hmem, hlam, hcurr, fun j i hi_mem hi_curr ↦ ?_⟩
    have hi_feas : IsFeasible (part.regionParams P j) i ((part.models j).fluxMap i) :=
      (isFeasible_iff_isCurrentFeasible _ i _).mpr ⟨rfl, hi_curr⟩
    have hi_glob : part.IsGlobalFeasible P i ((part.models j).fluxMap i) :=
      (pwa_global_feasible_iff_exists_region part P i _).mpr ⟨j, hi_mem, hi_feas⟩
    have hle := hmin i ((part.models j).fluxMap i) hi_glob
    rw [hlam, hloss_eq jstar istar, hloss_eq j i] at hle
    exact hle
  · rintro ⟨jstar, hmem, hlam, hcurr, hmin⟩
    have hfeas : IsFeasible (part.regionParams P jstar) istar lamstar :=
      (isFeasible_iff_isCurrentFeasible _ istar lamstar).mpr ⟨hlam, hcurr⟩
    refine ⟨(pwa_global_feasible_iff_exists_region part P istar lamstar).mpr
      ⟨jstar, hmem, hfeas⟩, ?_⟩
    intro i lam hi_glob
    obtain ⟨j, hi_mem, hi_feas⟩ := (pwa_global_feasible_iff_exists_region part P i lam).mp hi_glob
    obtain ⟨hi_lam, hi_curr⟩ := (isFeasible_iff_isCurrentFeasible _ i lam).mp hi_feas
    dsimp only [PWAPartition.regionParams] at hi_lam
    have hle := hmin j i hi_mem hi_curr
    rw [hlam, hi_lam, hloss_eq jstar istar, hloss_eq j i]
    exact hle

/-! ### Non-Vacuity Witnesses: Prototype WRSM & Two-Region PWA Partition (Section 4.1) -/

/-- Prototype WRSM parameters from Section 4.1 (Tables I and II, $0\,\mathrm{Nm}$ operating
point at $\omega_e = 500\,\mathrm{rad/s}$), witnessing joint consistency of all model definitions
and positive-definiteness hypotheses on a physical machine. -/
def prototypeWRSM : WRSMParameters where
  L_r := 0.0021
  L_d := 0.0024
  L_q := 0.0008
  L_rd := 0.0021
  L_dq := 0
  ψ_r := 0
  ψ_d := 0
  ψ_q := 0
  R := Matrix.diagonal ![0.004, 0.045, 0.045]
  G := Matrix.diagonal ![0, 0.0033, 0.0092]
  ω := 500
  i_r_rated := 70
  i_s_rated := 200
  v_max := 325
  T_p := 0

/-- Two-region compatible piecewise-affine WRSM flux partition over $\mathbb{R}^3$ modeling
$d$-axis magnetic saturation across $i_d = 10\,\mathrm{A}$: region $0$ ($i_d \le 10$) uses the
unsaturated Table II $d$-axis inductance $L_d = 2.4\,\mathrm{mH}$, while region $1$ ($i_d \ge 10$)
uses a saturated $L_d = 1.2\,\mathrm{mH}$ with flux offset $\psi_d = 0.012\,\mathrm{Wb}$. -/
def prototypePWAPartition : PWAPartition 2 where
  k_ineq := 1
  A := ![!![0, 1, 0], !![0, -1, 0]]
  b := ![fun _ ↦ 10, fun _ ↦ -10]
  models :=
    ![prototypeWRSM.toWRSMInductanceModel,
      { prototypeWRSM.toWRSMInductanceModel with L_d := 0.0012, ψ_d := 0.012 }]
  domain := Set.univ
  cover := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    by_cases h : i 1 ≤ 10
    · refine ⟨0, fun _ ↦ ?_⟩
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    · refine ⟨1, fun _ ↦ ?_⟩
      have hge : -i 1 ≤ -10 := by linarith
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hge

/-- `prototypePWAPartition` satisfies boundary compatibility `IsCompatible` across $i_d = 10$
and yields a continuous global PWA flux map on $\mathbb{R}^3$. -/
theorem prototypePWAPartition_isCompatible_and_continuous :
    prototypePWAPartition.IsCompatible ∧
    ContinuousOn prototypePWAPartition.globalFluxMap prototypePWAPartition.domain := by
  have hcomp : prototypePWAPartition.IsCompatible := by
    intro j₁ j₂ i hj₁ hj₂
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · have hle : i 1 ≤ 10 := by
        simpa [prototypePWAPartition, PWAPartition.memRegion, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hj₁ ⟨0, by norm_num [prototypePWAPartition]⟩
      have hge : -i 1 ≤ -10 := by
        simpa [prototypePWAPartition, PWAPartition.memRegion, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hj₂ ⟨0, by norm_num [prototypePWAPartition]⟩
      have hi1 : i 1 = 10 := by linarith
      ext a; fin_cases a <;> simp [prototypePWAPartition, prototypeWRSM, hi1]; ring
    · have hge : -i 1 ≤ -10 := by
        simpa [prototypePWAPartition, PWAPartition.memRegion, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hj₁ ⟨0, by norm_num [prototypePWAPartition]⟩
      have hle : i 1 ≤ 10 := by
        simpa [prototypePWAPartition, PWAPartition.memRegion, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hj₂ ⟨0, by norm_num [prototypePWAPartition]⟩
      have hi1 : i 1 = 10 := by linarith
      ext a; fin_cases a <;> simp [prototypePWAPartition, prototypeWRSM, hi1]; ring
    · rfl
  exact ⟨hcomp, prototypePWAPartition.continuousOn_globalFluxMap hcomp⟩

/-- The prototype WRSM has strictly positive definite copper resistance matrix $R \succ 0$,
positive semidefinite core-loss matrix $G \succeq 0$, indefinite torque quadratic form $Q_\tau$,
and feasible zero-torque operating point $(0, 0)$. -/
theorem prototypeWRSM_posDef_and_indefinite :
    prototypeWRSM.R.PosDef ∧
    prototypeWRSM.G.PosSemidef ∧
    ((∃ u : Fin 3 → ℝ, 0 < dotProduct u (Q_τ prototypeWRSM.toWRSMInductanceModel *ᵥ u)) ∧
     (∃ v : Fin 3 → ℝ, dotProduct v (Q_τ prototypeWRSM.toWRSMInductanceModel *ᵥ v) < 0)) ∧
    IsFeasible prototypeWRSM 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.PosDef.diagonal fun a ↦ ?_
    fin_cases a <;> norm_num [prototypeWRSM]
  · refine Matrix.PosSemidef.diagonal fun a ↦ ?_
    fin_cases a <;> norm_num [prototypeWRSM]
  · exact Q_τ_indefinite prototypeWRSM.toWRSMInductanceModel
      (Or.inl (by norm_num [prototypeWRSM]))
  · refine ⟨by norm_num [prototypeWRSM], by norm_num [prototypeWRSM], ?_, ?_, ?_, ?_⟩
    · simp [prototypeWRSM]
    · simp [prototypeWRSM]
    · simp [prototypeWRSM]
    · ext a
      fin_cases a <;> simp [prototypeWRSM]

end Papers.arxiv_2604_17165
