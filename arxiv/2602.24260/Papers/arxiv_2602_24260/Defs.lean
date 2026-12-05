module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Goodman, Leonardo Colombo, Juan
   Giribet, "Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative
   Transport of Variable-Inertia Loads with Quadrotors", arXiv:2602.24260 (v1),
   https://arxiv.org/abs/2602.24260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Dynamics.RigidBody.InertiaTensor

/-!
# Shared Definitions for Cooperative Quadrotor Transport with Variable Load Mass and Inertia

This module formalizes the geometric, mechanical, and parametric-estimation definitions from
Sections II and III of Jacob R. Goodman, Leonardo J. Colombo, and Juan I. Giribet,
*Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative Transport of
Variable-Inertia Loads with Quadrotors* (`arXiv:2602.24260v1`):

1. **Inertial and body-frame vector algebra**: vertical unit vector $e_3 = [0, 0, 1]^T$, hat
   isomorphism $\hat{\cdot} : \mathbb{R}^3 \to \mathfrak{so}(3)$ via
   `TauCeti.crossProductMatrix ℝ`, and parallel/perpendicular orthogonal projections onto cable
   directions $q_j \in S^2$.
2. **Multi-quadrotor–load configuration and inertial carriers**: quadrotor center-of-mass positions
   $x_{Q_j} = x_L + R_L r_j - L q_j$, thrust vectors $u_j = f_j R_j e_3$, effective mass
   $m_{\mathrm{eff}}(t) = N m_Q + m_L(t)$, effective inertia tensor
   $\mathbb{J}_{\mathrm{eff}}(t) = \mathbb{J}_L(t) - \sum_{j=1}^N m_Q \hat{r}_j^2$, and
   directional mass matrix $M_L(t) = m_L(t) I_3 + \sum_{j=1}^N m_Q q_j q_j^T$.
3. **Parametric load-mass models and gain-weighted inner product**: constant mass
   $m_\theta(t) = m_0$, orifice leak $m_\theta(t) = (\sqrt{m_0} - \sqrt{\lambda} t)^2$
   (Torricelli's law), viscous leak $m_\theta(t) = m_0 e^{-\lambda t}$ (Hagen–Poiseuille law),
   and the diagonal gain metric $\langle x, y\rangle_K = x^T K y$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24260

open Matrix
open scoped Matrix

/-! ## 1. 3D Vector Algebra, Hat Isomorphism, and Cable Projections -/

/-- The vertical unit basis vector $e_3 = [0, 0, 1]^T \in \mathbb{R}^3$ oriented opposite to
gravitational acceleration (Section II, p. 2). -/
def e3Vec : Fin 3 → ℝ := ![0, 0, 1]

@[simp]
theorem e3Vec_zero : e3Vec 0 = 0 := rfl

@[simp]
theorem e3Vec_one : e3Vec 1 = 0 := rfl

@[simp]
theorem e3Vec_two : e3Vec 2 = 1 := rfl

/-- The vertical basis vector $e_3$ has unit Euclidean dot product $e_3^T e_3 = 1$. -/
@[simp]
theorem dotProduct_e3Vec_self : e3Vec ⬝ᵥ e3Vec = 1 := by
  simp [e3Vec, dotProduct, Fin.sum_univ_three]

/-- The hat map $\hat{\Omega} \in \mathfrak{so}(3)$ mapping $\Omega \in \mathbb{R}^3$ to the
$3 \times 3$ skew-symmetric cross-product matrix `TauCeti.crossProductMatrix ℝ Ω`. -/
abbrev hatMat (Ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ Ω

theorem hatMat_mulVec (Ω v : Fin 3 → ℝ) : hatMat Ω *ᵥ v = Ω ⨯₃ v :=
  TauCeti.crossProductMatrix_mulVec Ω v

theorem transpose_hatMat (Ω : Fin 3 → ℝ) : (hatMat Ω)ᵀ = -hatMat Ω :=
  TauCeti.transpose_crossProductMatrix Ω

/-- For any $r, v \in \mathbb{R}^3$, $\hat{r}^2 v = (r^T v) r - (r^T r) v$. -/
theorem hatMat_sq_mulVec (r v : Fin 3 → ℝ) :
    (hatMat r ^ 2) *ᵥ v = (r ⬝ᵥ v) • r - (r ⬝ᵥ r) • v := by
  rw [sq, ← mulVec_mulVec, hatMat_mulVec, hatMat_mulVec, cross_cross_eq_smul_sub_smul']

/-- Negative squared hat matrix $-\hat{r}^2 = \hat{r}^T \hat{r} = \|r\|^2 I_3 - r r^T$. -/
theorem neg_hatMat_sq (r : Fin 3 → ℝ) :
    -(hatMat r ^ 2) = (r ⬝ᵥ r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecMulVec r r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatMat, TauCeti.crossProductMatrix_apply, sq,
      Fin.sum_univ_three, dotProduct, vecMulVec_apply] <;> ring

/-- For any $r \in \mathbb{R}^3$, $-\hat{r}^2 = \hat{r}^T \hat{r}$ is positive semidefinite. -/
theorem posSemidef_neg_hatMat_sq (r : Fin 3 → ℝ) : (-(hatMat r ^ 2)).PosSemidef := by
  have h : -(hatMat r ^ 2) = (hatMat r)ᵀ * hatMat r := by
    rw [transpose_hatMat, neg_mul, ← sq]
  rw [h]
  exact posSemidef_conjTranspose_mul_self (hatMat r)

/-- Parallel projection matrix $P^\parallel(q) = q q^T$ onto a cable direction $q \in \mathbb{R}^3$
(Section II, p. 3). -/
def cableParallelProjMat (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vecMulVec q q

theorem cableParallelProjMat_def (q : Fin 3 → ℝ) :
    cableParallelProjMat q = vecMulVec q q := rfl

/-- Perpendicular projection matrix $P^\perp(q) = I_3 - q q^T$ onto the plane orthogonal to
$q \in \mathbb{R}^3$ (Section II, p. 3). -/
def cablePerpProjMat (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - vecMulVec q q

theorem cablePerpProjMat_def (q : Fin 3 → ℝ) :
    cablePerpProjMat q = 1 - vecMulVec q q := rfl

/-- Component of control $u \in \mathbb{R}^3$ parallel to cable direction $q \in \mathbb{R}^3$:
$u^\parallel = (q^T u) q = (q q^T) u$ (Section II, p. 3). -/
def controlParallel (q u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (q ⬝ᵥ u) • q

theorem controlParallel_def (q u : Fin 3 → ℝ) :
    controlParallel q u = (q ⬝ᵥ u) • q := rfl

/-- Component of control $u \in \mathbb{R}^3$ perpendicular to cable direction
$q \in \mathbb{R}^3$: $u^\perp = (I_3 - q q^T) u = u - (q^T u) q$ (Section II, p. 3). -/
def controlPerp (q u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  u - (q ⬝ᵥ u) • q

theorem controlPerp_def (q u : Fin 3 → ℝ) :
    controlPerp q u = u - (q ⬝ᵥ u) • q := rfl

/-- Matrix-vector action of `cableParallelProjMat q` equals `controlParallel q u`. -/
@[simp]
theorem cableParallelProjMat_mulVec (q u : Fin 3 → ℝ) :
    cableParallelProjMat q *ᵥ u = controlParallel q u := by
  ext i
  simp [cableParallelProjMat, controlParallel, mulVec, dotProduct, vecMulVec_apply,
    Fin.sum_univ_three]
  ring

/-- Matrix-vector action of `cablePerpProjMat q` equals `controlPerp q u`. -/
@[simp]
theorem cablePerpProjMat_mulVec (q u : Fin 3 → ℝ) :
    cablePerpProjMat q *ᵥ u = controlPerp q u := by
  rw [cablePerpProjMat, sub_mulVec, one_mulVec, ← cableParallelProjMat_def,
    cableParallelProjMat_mulVec, controlPerp, controlParallel]

/-- Every control vector $u \in \mathbb{R}^3$ decomposes as $u = u^\parallel + u^\perp$
(Section II, p. 3). -/
@[simp]
theorem controlParallel_add_controlPerp (q u : Fin 3 → ℝ) :
    controlParallel q u + controlPerp q u = u := by
  simp [controlParallel, controlPerp]

/-- For a unit cable direction $q \in S^2$ ($q^T q = 1$), $-\hat{q}^2 = I_3 - q q^T$. -/
theorem neg_hatMat_sq_eq_cablePerpProjMat {q : Fin 3 → ℝ} (hq : q ⬝ᵥ q = 1) :
    -(hatMat q ^ 2) = cablePerpProjMat q := by
  rw [neg_hatMat_sq, hq, one_smul, cablePerpProjMat]

/-- For a unit cable direction $q \in S^2$, $-q \times (q \times Z) = (I_3 - q q^T) Z$. -/
theorem neg_cross_cross_eq_cablePerpProjMat_mulVec {q : Fin 3 → ℝ} (hq : q ⬝ᵥ q = 1)
    (Z : Fin 3 → ℝ) :
    -(q ⨯₃ (q ⨯₃ Z)) = cablePerpProjMat q *ᵥ Z := by
  rw [← hatMat_mulVec, ← hatMat_mulVec, mulVec_mulVec, ← sq, ← neg_mulVec,
    neg_hatMat_sq_eq_cablePerpProjMat hq]

/-- For $q \in S^2$, `controlPerp q u` is orthogonal to $q$. -/
theorem dotProduct_controlPerp_self {q : Fin 3 → ℝ} (hq : q ⬝ᵥ q = 1) (u : Fin 3 → ℝ) :
    q ⬝ᵥ controlPerp q u = 0 := by
  simp [controlPerp, dotProduct_sub, dotProduct_smul, hq]

/-- `controlParallel q u` has zero cross product with $q$. -/
@[simp]
theorem cross_controlParallel_self (q u : Fin 3 → ℝ) :
    q ⨯₃ controlParallel q u = 0 := by
  simp [controlParallel, cross_self]

/-! ## 2. Multi-Quadrotor–Load Configuration and Inertial Carriers -/

/-- Physical relation defining the $j$-th quadrotor position in the inertial frame from load
position $x_L$, load attitude $R_L$, body-frame attachment point $r_j$, cable length $L$, and
cable direction $q_j \in S^2$: $x_{Q_j} = x_L + R_L r_j - L q_j$ (Section II, p. 2). -/
def quadrotorPosition (xL : Fin 3 → ℝ) (RL : Matrix (Fin 3) (Fin 3) ℝ)
    (rj : Fin 3 → ℝ) (L : ℝ) (qj : Fin 3 → ℝ) : Fin 3 → ℝ :=
  xL + RL *ᵥ rj - L • qj

theorem quadrotorPosition_def (xL : Fin 3 → ℝ) (RL : Matrix (Fin 3) (Fin 3) ℝ)
    (rj : Fin 3 → ℝ) (L : ℝ) (qj : Fin 3 → ℝ) :
    quadrotorPosition xL RL rj L qj = xL + RL *ᵥ rj - L • qj := rfl

/-- Thrust control vector of the $j$-th quadrotor in the inertial frame:
$u_j = f_j R_j e_3 \in \mathbb{R}^3$ (Section II, p. 2). -/
def quadrotorThrustVec (fj : ℝ) (Rj : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fj • (Rj *ᵥ e3Vec)

theorem quadrotorThrustVec_def (fj : ℝ) (Rj : Matrix (Fin 3) (Fin 3) ℝ) :
    quadrotorThrustVec fj Rj = fj • (Rj *ᵥ e3Vec) := rfl

/-- Effective total mass of the multi-quadrotor–load system:
$m_{\mathrm{eff}}(t) := N m_Q + m_L(t)$ (Section II, Eq. (5), p. 3). -/
def effectiveMass (N : ℕ) (mQ mL : ℝ) : ℝ :=
  (N : ℝ) * mQ + mL

@[simp]
theorem effectiveMass_def (N : ℕ) (mQ mL : ℝ) :
    effectiveMass N mQ mL = (N : ℝ) * mQ + mL := rfl

theorem effectiveMass_pos {N : ℕ} {mQ mL : ℝ} (hmQ : 0 ≤ mQ) (hmL : 0 < mL) :
    0 < effectiveMass N mQ mL := by
  unfold effectiveMass
  positivity

/-- Effective rotational inertia matrix of the load and tether attachment points:
$\mathbb{J}_{\mathrm{eff}}(t) := \mathbb{J}_L(t) - \sum_{j=1}^N m_Q \hat{r}_j^2$
(Section II, Eq. (5), p. 3). -/
def effectiveInertia {N : ℕ} (mQ : ℝ) (r : Fin N → Fin 3 → ℝ)
    (JL : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  JL - ∑ j : Fin N, mQ • (hatMat (r j) ^ 2)

theorem effectiveInertia_def {N : ℕ} (mQ : ℝ) (r : Fin N → Fin 3 → ℝ)
    (JL : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveInertia mQ r JL = JL - ∑ j : Fin N, mQ • (hatMat (r j) ^ 2) := rfl

/-- The attachment-point contribution $-\sum_{j=1}^N m_Q \hat{r}_j^2$ equals
`Dynamics.inertiaTensor (fun _ ↦ mQ) r`. -/
theorem effectiveInertia_eq_add_inertiaTensor {N : ℕ} (mQ : ℝ) (r : Fin N → Fin 3 → ℝ)
    (JL : Matrix (Fin 3) (Fin 3) ℝ) :
    effectiveInertia mQ r JL = JL + Dynamics.inertiaTensor (fun _ : Fin N ↦ mQ) r := by
  rw [effectiveInertia, Dynamics.inertiaTensor_eq_neg_sum_sq_crossProductMatrix,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]

/-- If $\mathbb{J}_L$ is symmetric, then $\mathbb{J}_{\mathrm{eff}}$ is symmetric. -/
theorem isSymm_effectiveInertia {N : ℕ} (mQ : ℝ) (r : Fin N → Fin 3 → ℝ)
    {JL : Matrix (Fin 3) (Fin 3) ℝ} (hJL : JL.IsSymm) :
    (effectiveInertia mQ r JL).IsSymm := by
  rw [effectiveInertia_eq_add_inertiaTensor]
  exact hJL.add (Dynamics.isSymm_inertiaTensor (fun _ : Fin N ↦ mQ) r)

/-- If $\mathbb{J}_L$ is positive definite and $m_Q \ge 0$, then $\mathbb{J}_{\mathrm{eff}}$ is
positive definite. -/
theorem posDef_effectiveInertia {N : ℕ} {mQ : ℝ} (hmQ : 0 ≤ mQ) (r : Fin N → Fin 3 → ℝ)
    {JL : Matrix (Fin 3) (Fin 3) ℝ} (hJL : JL.PosDef) :
    (effectiveInertia mQ r JL).PosDef := by
  rw [effectiveInertia_eq_add_inertiaTensor]
  exact hJL.add_posSemidef (Dynamics.inertiaTensor_posSemidef (fun _ ↦ hmQ) r)

/-- Directional load mass matrix after substituting the cable dynamics:
$M_L(t) := m_L(t) I_3 + \sum_{j=1}^N m_Q q_j q_j^T$ (Section II, Eq. (6), p. 3). -/
def directionalMassMatrix {N : ℕ} (mQ mL : ℝ) (q : Fin N → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  mL • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ j : Fin N, mQ • vecMulVec (q j) (q j)

theorem directionalMassMatrix_def {N : ℕ} (mQ mL : ℝ) (q : Fin N → Fin 3 → ℝ) :
    directionalMassMatrix mQ mL q =
      mL • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ∑ j : Fin N, mQ • vecMulVec (q j) (q j) := rfl

/-- Key algebraic identity connecting $m_{\mathrm{eff}} I_3$, $M_L$, and the perpendicular cable
projections: $m_{\mathrm{eff}} I_3 - \sum_{j=1}^N m_Q (I_3 - q_j q_j^T) = M_L$
(Section II, Eq. (6), p. 3). -/
theorem effectiveMass_sub_sum_cablePerpProjMat {N : ℕ} (mQ mL : ℝ) (q : Fin N → Fin 3 → ℝ) :
    effectiveMass N mQ mL • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      ∑ j : Fin N, mQ • cablePerpProjMat (q j) =
    directionalMassMatrix mQ mL q := by
  simp only [effectiveMass, cablePerpProjMat, directionalMassMatrix, smul_sub,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, add_smul, mul_smul]
  abel

/-- The directional mass matrix $M_L$ is always symmetric. -/
theorem isSymm_directionalMassMatrix {N : ℕ} (mQ mL : ℝ) (q : Fin N → Fin 3 → ℝ) :
    (directionalMassMatrix mQ mL q).IsSymm := by
  ext i j
  simp [directionalMassMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, vecMulVec_apply, eq_comm, mul_comm]

/-- When $m_L > 0$ and $m_Q \ge 0$, the directional mass matrix $M_L$ is positive definite. -/
theorem posDef_directionalMassMatrix {N : ℕ} {mQ mL : ℝ} (hmQ : 0 ≤ mQ) (hmL : 0 < mL)
    (q : Fin N → Fin 3 → ℝ) :
    (directionalMassMatrix mQ mL q).PosDef := by
  unfold directionalMassMatrix
  have h1 : (mL • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    PosDef.one.smul hmL
  have h2 : (∑ j : Fin N, mQ • vecMulVec (q j) (q j)).PosSemidef :=
    posSemidef_sum Finset.univ fun j _ ↦ (posSemidef_vecMulVec_self_star (q j)).smul hmQ
  exact h1.add_posSemidef h2

/-! ## 3. Parametric Load Mass Models and Gain Metric (Section III-A) -/

/-- Constant load mass model: $m_\theta(t) = m_0$ for $\theta = m_0 \in \mathbb{R}$
(Section III-A, Item 1, p. 4). -/
def constMassModel (m₀ : ℝ) (_t : ℝ) : ℝ := m₀

@[simp]
theorem constMassModel_apply (m₀ t : ℝ) : constMassModel m₀ t = m₀ := rfl

@[simp]
theorem hasDerivAt_constMassModel (m₀ t : ℝ) :
    HasDerivAt (constMassModel m₀) 0 t :=
  hasDerivAt_const t m₀

/-- Orifice-leak mass model governed by Torricelli's law:
$m_\theta(t) = (\sqrt{m_0} - \sqrt{\lambda} t)^2$ for $\theta = (m_0, \lambda)$
(Section III-A, Item 2, p. 4). -/
def orificeLeakMassModel (m₀ lam t : ℝ) : ℝ :=
  (Real.sqrt m₀ - Real.sqrt lam * t) ^ 2

theorem orificeLeakMassModel_def (m₀ lam t : ℝ) :
    orificeLeakMassModel m₀ lam t = (Real.sqrt m₀ - Real.sqrt lam * t) ^ 2 := rfl

@[simp]
theorem orificeLeakMassModel_zero {m₀ : ℝ} (hm₀ : 0 ≤ m₀) (lam : ℝ) :
    orificeLeakMassModel m₀ lam 0 = m₀ := by
  simp [orificeLeakMassModel, Real.sq_sqrt hm₀]

theorem orificeLeakMassModel_nonneg (m₀ lam t : ℝ) :
    0 ≤ orificeLeakMassModel m₀ lam t :=
  sq_nonneg _

/-- Time derivative $M_\theta(t) = \frac{\partial m_\theta}{\partial t}(t)$ of the orifice-leak
mass model. -/
def orificeLeakMassRate (m₀ lam t : ℝ) : ℝ :=
  -2 * Real.sqrt lam * (Real.sqrt m₀ - Real.sqrt lam * t)

theorem hasDerivAt_orificeLeakMassModel (m₀ lam t : ℝ) :
    HasDerivAt (orificeLeakMassModel m₀ lam) (orificeLeakMassRate m₀ lam t) t := by
  unfold orificeLeakMassModel orificeLeakMassRate
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt m₀ - Real.sqrt lam * s) (-Real.sqrt lam) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.sqrt lam)).const_sub (Real.sqrt m₀)
  convert h1.pow 2 using 1
  ring

/-- The orifice-leak mass model satisfies Torricelli's differential equation
$\dot{m}_\theta(t) = -2 \sqrt{\lambda} \sqrt{m_\theta(t)}$ while
$\sqrt{\lambda} t \le \sqrt{m_0}$. -/
theorem orificeLeakMassRate_eq_torricelli {m₀ lam t : ℝ}
    (ht : Real.sqrt lam * t ≤ Real.sqrt m₀) :
    orificeLeakMassRate m₀ lam t =
      -2 * Real.sqrt lam * Real.sqrt (orificeLeakMassModel m₀ lam t) := by
  unfold orificeLeakMassRate orificeLeakMassModel
  rw [Real.sqrt_sq (sub_nonneg.mpr ht)]

/-- Second time derivative $\frac{\partial^2 m_\theta}{\partial t^2} = 2 \lambda$ of the
orifice-leak mass model (for $\lambda \ge 0$). -/
theorem hasDerivAt_orificeLeakMassRate {m₀ lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (orificeLeakMassRate m₀ lam) (2 * lam) t := by
  unfold orificeLeakMassRate
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt m₀ - Real.sqrt lam * s) (-Real.sqrt lam) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.sqrt lam)).const_sub (Real.sqrt m₀)
  convert h1.const_mul (-2 * Real.sqrt lam) using 1
  calc
    2 * lam = 2 * (Real.sqrt lam * Real.sqrt lam) := by rw [Real.mul_self_sqrt hlam]
    _ = -2 * Real.sqrt lam * -Real.sqrt lam := by ring

/-- Viscous-leak mass model governed by the Hagen–Poiseuille law:
$m_\theta(t) = m_0 e^{-\lambda t}$ for $\theta = (m_0, \lambda)$
(Section III-A, Item 3, p. 4). -/
def viscousLeakMassModel (m₀ lam t : ℝ) : ℝ :=
  m₀ * Real.exp (-lam * t)

theorem viscousLeakMassModel_def (m₀ lam t : ℝ) :
    viscousLeakMassModel m₀ lam t = m₀ * Real.exp (-lam * t) := rfl

@[simp]
theorem viscousLeakMassModel_zero (m₀ lam : ℝ) :
    viscousLeakMassModel m₀ lam 0 = m₀ := by
  simp [viscousLeakMassModel]

theorem viscousLeakMassModel_pos {m₀ : ℝ} (hm₀ : 0 < m₀) (lam t : ℝ) :
    0 < viscousLeakMassModel m₀ lam t :=
  mul_pos hm₀ (Real.exp_pos _)

/-- Time derivative
$M_\theta(t) = \frac{\partial m_\theta}{\partial t}(t) = -\lambda m_0 e^{-\lambda t}$
of the viscous-leak mass model. -/
def viscousLeakMassRate (m₀ lam t : ℝ) : ℝ :=
  -lam * m₀ * Real.exp (-lam * t)

theorem hasDerivAt_viscousLeakMassModel (m₀ lam t : ℝ) :
    HasDerivAt (viscousLeakMassModel m₀ lam) (viscousLeakMassRate m₀ lam t) t := by
  unfold viscousLeakMassModel viscousLeakMassRate
  have h1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  convert (h1.exp.const_mul m₀) using 1
  ring

/-- The viscous-leak mass model has constant relative mass-rate
$\alpha(t) := \dot{m}_L(t) / m_L(t) = -\lambda$ (Section III-A, p. 5). -/
theorem viscousLeak_relativeMassRate {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (lam t : ℝ) :
    viscousLeakMassRate m₀ lam t / viscousLeakMassModel m₀ lam t = -lam := by
  unfold viscousLeakMassRate viscousLeakMassModel
  have hexp : Real.exp (-lam * t) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Gain-weighted inner product $\langle x, y\rangle_K := x^T K y = \sum_{i=1}^k \gamma_i x_i y_i$
for a diagonal learning-rate matrix $K = \mathrm{diag}(\gamma_1, \dots, \gamma_k)$
(Section III-A, p. 4). -/
def gainInner {k : ℕ} (γ x y : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ (diagonal γ *ᵥ y)

theorem gainInner_def {k : ℕ} (γ x y : Fin k → ℝ) :
    gainInner γ x y = x ⬝ᵥ (diagonal γ *ᵥ y) := rfl

theorem gainInner_eq_sum {k : ℕ} (γ x y : Fin k → ℝ) :
    gainInner γ x y = ∑ i : Fin k, γ i * x i * y i := by
  simp only [gainInner, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem gainInner_comm {k : ℕ} (γ x y : Fin k → ℝ) :
    gainInner γ x y = gainInner γ y x := by
  simp only [gainInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Gain-weighted squared norm $\|x\|_K^2 := \langle x, x\rangle_K = \sum_{i=1}^k \gamma_i x_i^2$
(Section III-A, p. 4). -/
def gainNormSq {k : ℕ} (γ x : Fin k → ℝ) : ℝ :=
  gainInner γ x x

theorem gainNormSq_def {k : ℕ} (γ x : Fin k → ℝ) :
    gainNormSq γ x = gainInner γ x x := rfl

theorem gainNormSq_eq_sum {k : ℕ} (γ x : Fin k → ℝ) :
    gainNormSq γ x = ∑ i : Fin k, γ i * x i ^ 2 := by
  simp only [gainNormSq, gainInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coercivity inequality $\|x\|_K^2 \ge \gamma_{\min} \|x\|^2$ for positive learning rates
$\gamma_i \ge \gamma_{\min}$ (Section III-A, p. 4, line 418). -/
theorem mul_dotProduct_le_gainNormSq {k : ℕ} {γ : Fin k → ℝ} {γmin : ℝ}
    (hγ : ∀ i : Fin k, γmin ≤ γ i) (x : Fin k → ℝ) :
    γmin * (x ⬝ᵥ x) ≤ gainNormSq γ x := by
  rw [gainNormSq_eq_sum, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (hγ i) (sq_nonneg (x i))

/-- Effective gravity-compensated load acceleration $w_L := \dot{v}_L + g e_3$
(Section III-A, p. 4, line 388). -/
def effectiveLoadAccel (dvL : Fin 3 → ℝ) (g : ℝ) : Fin 3 → ℝ :=
  dvL + g • e3Vec

@[simp]
theorem effectiveLoadAccel_def (dvL : Fin 3 → ℝ) (g : ℝ) :
    effectiveLoadAccel dvL g = dvL + g • e3Vec := rfl

end Papers.arxiv_2602_24260

end

end
