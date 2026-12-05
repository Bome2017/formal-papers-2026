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

public import Papers.arxiv_2602_24260.Defs

/-!
# Cooperative Multi-Quadrotor–Load Dynamics and Feedback Decoupling Control (Section II)

This module formalizes Section II (*Modelization and Control Design*, pp. 2–4, Eqs. (1)–(14) in
the compiled LaTeX numbering accounting for the unlabelled Eq. (8) for $\Xi_j$) of Jacob R.
Goodman, Leonardo J. Colombo, and Juan I. Giribet, *Observer-Based Estimation and Hydrostatic
Inertia Modeling for Cooperative Transport of Variable-Inertia Loads with Quadrotors*
(`arXiv:2602.24260v1`):

1. **Kinematics and Degrees-of-Freedom / Underactuation Accounting** (Remarks 1–2, Eqs. (1), (5)):
   load and quadrotor attitude kinematics $\dot{R} = R \hat{\Omega}$ preserving
   $R(t)^T R(t) = I_3$, load translational kinematics $\dot{x}_L = v_L$, cable kinematics
   $\dot{q}_j = \omega_j \times q_j$ preserving $q_j(t) \in S^2$, and the velocity and
   acceleration of each quadrotor position $x_{Q_j} = x_L + R_L r_j - L q_j$.
2. **Reduced Controlled Euler–Lagrange Equations** (Eqs. (2)–(5)): load translational and attitude
   dynamics, cable angular-velocity dynamics, quadrotor attitude dynamics, and invariance of the
   cable tangency condition $\omega_j \cdot q_j = 0$.
3. **Cable Second-Derivative Identity and Load Dynamics Reduction** (Eqs. (6)–(8)):
   $\ddot{q}_j = \dot{\omega}_j \times q_j - \|\omega_j\|^2 q_j$, substitution of $L \ddot{q}_j$
   into the load translational equation to obtain the $M_L(t)$ form, the rotational cross-product
   cancellation identity $\hat{r}(\hat{\Omega}^2 + \hat{\dot{\Omega}})r =
   -\hat{r}^2 \dot{\Omega} - \hat{\Omega}\hat{r}^2 \Omega$, and cancellation of
   $\mathbb{J}_{\mathrm{eff}} - \mathbb{J}_L$ in the load attitude equation.
4. **Feedback Control Design and Closed-Loop Decoupling** (Eqs. (9)–(14)): parallel/perpendicular
   decomposition $u_j = u_j^\parallel + u_j^\perp$ under the feedback control law (Eq. (9)), exact
   reduction to the decoupled closed-loop system (Eqs. (10)–(14), for general $N$, $N = 4$, and a
   unified theorem connecting kinematics and reduced Euler–Lagrange equations), and a concrete
   $N = 4$ hovering non-vacuity witness.
5. **Source Discrepancy Witnesses on Genuine Carriers**: concrete witnesses documenting the
   intermediate sign discrepancy in Eq. (6), the $\hat{\Omega}_L^2 r_j$ sign discrepancy in
   Eq. (8), the omitted cable length factor $L$ in Eq. (13), the omitted $\hat{\Omega}_j$ factor
   in Eq. (14), and the degrees-of-freedom / underactuation discrepancy in Section II and Remark 2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24260

open Matrix
open scoped Matrix

/-! ## 1. Kinematics and Degrees-of-Freedom / Underactuation Accounting -/

/-- Degrees of freedom of the rigid load $(\mathrm{SO}(3) \times \mathbb{R}^3)$ (Section II). -/
def loadDOF : ℕ := 6

/-- Degrees of freedom of the $N$ spherical cables $(S^2)^N$ (Section II, p. 2). -/
def cableDOF (N : ℕ) : ℕ := 2 * N

/-- Degrees of freedom of the $N$ quadrotor attitudes $(\mathrm{SO}(3))^N$ (Section II, p. 2). -/
def quadrotorAttitudeDOF (N : ℕ) : ℕ := 3 * N

/-- Number of scalar control inputs ($N$ thrusts and $N$ torque vectors in $\mathbb{R}^3$). -/
def controlInputCount (N : ℕ) : ℕ := 4 * N

/-- Degrees of underactuation $2N + 6$ of the configuration space $Q$ (Section II, Remark 2). -/
def underactuationDegrees (N : ℕ) : ℕ := 2 * N + 6

/-- The unactuated load and cable degrees of freedom sum to $2N + 6$ (`underactuationDegrees N`),
while the total manifold dimension of $Q$ is $5N + 6$ (Section II, Remark 2, pp. 2–3). -/
theorem dof_and_underactuation_accounting (N : ℕ) :
    loadDOF + cableDOF N = underactuationDegrees N ∧
      loadDOF + cableDOF N + quadrotorAttitudeDOF N = 5 * N + 6 ∧
      controlInputCount N = N + 3 * N := by
  dsimp [loadDOF, cableDOF, quadrotorAttitudeDOF, underactuationDegrees, controlInputCount]; omega

/-- Entrywise attitude kinematics $\dot{R}(t) = R(t)\hat{\Omega}$ (Section II, Eqs. (1) and (5)).
-/
def HasAttitudeKinematicsAt (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Ω : Fin 3 → ℝ) (t : ℝ) : Prop :=
  ∀ i j : Fin 3, HasDerivAt (fun s ↦ R s i j) ((R t * hatMat Ω) i j) t

/-- Entrywise transpose kinematics under $\dot{R} = R \hat{\Omega}$ (Eqs. (1) and (5)):
$\frac{d}{dt}(R^T) = -\hat{\Omega} R^T$. -/
theorem hasDerivAt_attitude_transpose {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : Fin 3 → ℝ} {t : ℝ}
    (hR : HasAttitudeKinematicsAt R Ω t) :
    ∀ i k : Fin 3, HasDerivAt (fun s ↦ (R s)ᵀ i k) ((-(hatMat Ω * (R t)ᵀ)) i k) t := by
  intro i k
  refine (hR k i).congr_deriv ?_
  have hT : (R t * hatMat Ω)ᵀ = -(hatMat Ω * (R t)ᵀ) := by
    rw [Matrix.transpose_mul, transpose_hatMat, neg_mul]
  exact congrFun (congrFun hT i) k

/-- Orthogonality preservation under the attitude kinematics $\dot{R} = R \hat{\Omega}$
(Eq. (1) `\label{xred}` and Eq. (5) `\label{Rdynred}`): if $R(t) \in \mathrm{SO}(3)$ and
$\dot{R}(t) = R(t)\hat{\Omega}$, then $\frac{d}{dt}(R(s)^T R(s))|_{s=t} = 0$. -/
theorem hasDerivAt_orthogonalGroup_transpose_mul_self {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : Fin 3 → ℝ} {t : ℝ} (hR : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hkin : HasAttitudeKinematicsAt R Ω t) :
    ∀ i k : Fin 3, HasDerivAt (fun s ↦ ((R s)ᵀ * R s) i k) 0 t := by
  intro i k
  have hsum : HasDerivAt (fun s ↦ ∑ l : Fin 3, (R s)ᵀ i l * R s l k)
      (∑ l : Fin 3, ((-(hatMat Ω * (R t)ᵀ)) i l * R t l k +
        (R t)ᵀ i l * (R t * hatMat Ω) l k)) t :=
    HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_attitude_transpose hkin i l).mul (hkin l k)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [Matrix.mul_apply]
  · have hRtR : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
    have hzero : -(hatMat Ω * (R t)ᵀ) * R t + (R t)ᵀ * (R t * hatMat Ω) = 0 := by
      rw [neg_mul, Matrix.mul_assoc, hRtR, Matrix.mul_one, ← Matrix.mul_assoc, hRtR,
        Matrix.one_mul, neg_add_cancel]
    have hEntry := congrFun (congrFun hzero i) k
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hEntry

/-- Kinematic equations Eq. (1) (`\label{xred}`, Remark 1, p. 3): load kinematics $\dot{x}_L = v_L$,
$\dot{R}_L = R_L \hat{\Omega}_L$ with $R_L(t) \in \mathrm{SO}(3)$, and cable kinematics
$\dot{q}_j = \omega_j \times q_j$ with $q_j(t) \in S^2$. -/
structure SatisfiesKinematicsAt {N : ℕ} (xL vL : ℝ → Fin 3 → ℝ)
    (RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΩL : ℝ → Fin 3 → ℝ)
    (q ω : Fin N → ℝ → Fin 3 → ℝ) (t : ℝ) : Prop where
  hasDerivAt_xL : HasDerivAt xL (vL t) t
  mem_SO3_RL : RL t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  hasAttitudeKinematics_RL : HasAttitudeKinematicsAt RL (ΩL t) t
  unit_cable : ∀ j : Fin N, q j t ⬝ᵥ q j t = 1
  hasDerivAt_cable : ∀ j : Fin N, HasDerivAt (q j) (ω j t ⨯₃ q j t) t

/-- The cable velocity $\dot{q}_j = \omega_j \times q_j$ is orthogonal to $q_j$ (Eq. (1)). -/
@[local simp]
theorem dotProduct_cableVel_self (ωj qj : Fin 3 → ℝ) : (ωj ⨯₃ qj) ⬝ᵥ qj = 0 := by
  rw [dotProduct_comm, dot_cross_self]

/-- Along any solution of $\dot{q}_j = \omega_j \times q_j$, $\frac{d}{dt}(q_j \cdot q_j) = 0$. -/
theorem hasDerivAt_cableNormSq_zero {qj : ℝ → Fin 3 → ℝ} {ωj : Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt qj (ωj ⨯₃ qj t) t) : HasDerivAt (fun s ↦ qj s ⬝ᵥ qj s) 0 t := by
  refine (Dynamics.hasDerivAt_dotProduct hq hq).congr_deriv ?_
  rw [dotProduct_cableVel_self, dot_cross_self, add_zero]

/-- Algebraic expansion $(\hat{\Omega}^2 + \hat{\dot{\Omega}}) r =
\Omega \times (\Omega \times r) + \dot{\Omega} \times r$. -/
theorem hatMat_sq_add_hatMat_mulVec (Ω dΩ r : Fin 3 → ℝ) :
    (hatMat Ω ^ 2 + hatMat dΩ) *ᵥ r = Ω ⨯₃ (Ω ⨯₃ r) + dΩ ⨯₃ r := by
  rw [add_mulVec, sq, ← mulVec_mulVec, hatMat_mulVec, hatMat_mulVec, hatMat_mulVec]

/-- Time derivative of $x_{Q_j}(t) = x_L(t) + R_L(t) r_j - L q_j(t)$ under Eq. (1):
$\dot{x}_{Q_j} = v_L + R_L(\Omega_L \times r_j) - L \dot{q}_j$ (Section II, p. 2). -/
theorem hasDerivAt_quadrotorPosition {xL qj : ℝ → Fin 3 → ℝ} {vL ΩL rj dqj : Fin 3 → ℝ}
    {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {L t : ℝ}
    (hxL : HasDerivAt xL vL t) (hRL : HasAttitudeKinematicsAt RL ΩL t)
    (hqj : HasDerivAt qj dqj t) :
    HasDerivAt (fun s ↦ quadrotorPosition (xL s) (RL s) rj L (qj s))
      (vL + RL t *ᵥ (ΩL ⨯₃ rj) - L • dqj) t := by
  simp only [quadrotorPosition_def]
  have hRr : HasDerivAt (fun s ↦ RL s *ᵥ rj) (RL t *ᵥ (ΩL ⨯₃ rj)) t := by
    refine (Dynamics.hasDerivAt_mulVec_frame hRL (hasDerivAt_const t rj)).congr_deriv ?_
    rw [mulVec_zero, zero_add, ← mulVec_mulVec, hatMat_mulVec]
  exact (hxL.add hRr).sub (hqj.const_smul L)

/-- Second time derivative (inertial acceleration) of the quadrotor center-of-mass position
$\ddot{x}_{Q_j} = \dot{v}_L + R_L((\hat{\Omega}_L^2 + \hat{\dot{\Omega}}_L) r_j) - L \ddot{q}_j$
(Section II, pp. 2–3). -/
theorem hasDerivAt_quadrotorVelocity {vL ΩL dqj : ℝ → Fin 3 → ℝ} {dvL dΩL rj ddqj : Fin 3 → ℝ}
    {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {L t : ℝ}
    (hvL : HasDerivAt vL dvL t) (hRL : HasAttitudeKinematicsAt RL (ΩL t) t)
    (hΩL : HasDerivAt ΩL dΩL t) (hdqj : HasDerivAt dqj ddqj t) :
    HasDerivAt (fun s ↦ vL s + RL s *ᵥ (ΩL s ⨯₃ rj) - L • dqj s)
      (dvL + RL t *ᵥ ((hatMat (ΩL t) ^ 2 + hatMat dΩL) *ᵥ rj) - L • ddqj) t := by
  have hωr : HasDerivAt (fun s ↦ ΩL s ⨯₃ rj) (dΩL ⨯₃ rj) t := by
    refine (Dynamics.hasDerivAt_cross hΩL (hasDerivAt_const t rj)).congr_deriv ?_
    rw [map_zero, add_zero]
  have hRr : HasDerivAt (fun s ↦ RL s *ᵥ (ΩL s ⨯₃ rj))
      (RL t *ᵥ ((hatMat (ΩL t) ^ 2 + hatMat dΩL) *ᵥ rj)) t := by
    refine (Dynamics.hasDerivAt_mulVec_frame hRL hωr).congr_deriv ?_
    rw [← mulVec_mulVec, hatMat_mulVec, ← mulVec_add, hatMat_sq_add_hatMat_mulVec, add_comm]
  exact (hvL.add hRr).sub (hdqj.const_smul L)

/-! ## 2. Reduced Controlled Euler–Lagrange Equations (Eqs. (2)–(5)) -/

/-- Load translational Euler–Lagrange equation Eq. (2) (`\label{vred}`, Section II, p. 3):
$m_{\mathrm{eff}}(\dot{v}_L + g e_3) + \dot{m}_L v_L =
\sum_{j=1}^N (u_j - m_Q R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j + m_Q L \ddot{q}_j)$. -/
def ReducedLoadTranslationalEq {N : ℕ} (mQ mL dmL g L : ℝ)
    (vL dvL : Fin 3 → ℝ) (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL : Fin 3 → ℝ)
    (r ddq u : Fin N → Fin 3 → ℝ) : Prop :=
  effectiveMass N mQ mL • (dvL + g • e3Vec) + dmL • vL =
    ∑ j : Fin N,
      (u j - mQ • (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j)) + (mQ * L) • ddq j)

/-- Load rotational Euler–Lagrange equation Eq. (3) (`\label{OmegaLred}`, Section II, p. 3):
$\mathbb{J}_{\mathrm{eff}} \dot{\Omega}_L + \hat{\Omega}_L \mathbb{J}_{\mathrm{eff}} \Omega_L +
\dot{\mathbb{J}}_L \Omega_L = \sum_{j=1}^N m_Q \hat{r}_j R_L^T
(-g e_3 - \dot{v}_L + L \ddot{q}_j + \tfrac{1}{m_Q} u_j)$. -/
def ReducedLoadAttitudeEq {N : ℕ} (mQ g L : ℝ)
    (JL dJL RL : Matrix (Fin 3) (Fin 3) ℝ) (dvL ΩL dΩL : Fin 3 → ℝ)
    (r ddq u : Fin N → Fin 3 → ℝ) : Prop :=
  effectiveInertia mQ r JL *ᵥ dΩL +
    hatMat ΩL *ᵥ (effectiveInertia mQ r JL *ᵥ ΩL) + dJL *ᵥ ΩL =
    ∑ j : Fin N,
      mQ • (hatMat (r j) *ᵥ (RLᵀ *ᵥ (-(g • e3Vec) - dvL + L • ddq j + (1 / mQ) • u j)))

/-- Right-hand side of the cable angular-velocity equation Eq. (4) (`\label{wjred}`, p. 3):
$\frac{1}{L}\hat{q}_j(\dot{v}_L + R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j +
g e_3 - \frac{1}{m_Q} u_j)$. -/
def cableAngularAccelRHS (mQ g L : ℝ) (dvL : Fin 3 → ℝ)
    (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL rj qj uj : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / L) • (hatMat qj *ᵥ
    (dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec - (1 / mQ) • uj))

/-- Cable angular-velocity Euler–Lagrange equation Eq. (4) (`\label{wjred}`, Section II, p. 3). -/
def ReducedCableDynamicsEq (mQ g L : ℝ) (dvL : Fin 3 → ℝ)
    (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL rj qj dωj uj : Fin 3 → ℝ) : Prop :=
  dωj = cableAngularAccelRHS mQ g L dvL RL ΩL dΩL rj qj uj

/-- Quadrotor attitude Euler–Lagrange equation Eq. (5) (`\label{Rdynred}`, Section II, p. 3):
$\mathbb{J}_Q \dot{\Omega}_j = (\mathbb{J}_Q \Omega_j) \times \Omega_j + M_j$. -/
def QuadrotorAttitudeDynamicsEq (JQ : Matrix (Fin 3) (Fin 3) ℝ) (Ωj dΩj Mj : Fin 3 → ℝ) : Prop :=
  JQ *ᵥ dΩj = (JQ *ᵥ Ωj) ⨯₃ Ωj + Mj

/-- Complete reduced controlled Euler–Lagrange system Eqs. (2)–(5) (Section II, p. 3). -/
structure SatisfiesReducedEulerLagrange {N : ℕ} (mQ mL dmL g L : ℝ)
    (vL dvL : Fin 3 → ℝ) (JL dJL RL JQ : Matrix (Fin 3) (Fin 3) ℝ)
    (ΩL dΩL : Fin 3 → ℝ) (r q ddq dω u ΩQ dΩQ M : Fin N → Fin 3 → ℝ) : Prop where
  loadTrans : ReducedLoadTranslationalEq mQ mL dmL g L vL dvL RL ΩL dΩL r ddq u
  loadAtt : ReducedLoadAttitudeEq mQ g L JL dJL RL dvL ΩL dΩL r ddq u
  cableDyn : ∀ j : Fin N,
    ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL (r j) (q j) (dω j) (u j)
  quadAtt : ∀ j : Fin N, QuadrotorAttitudeDynamicsEq JQ (ΩQ j) (dΩQ j) (M j)

/-- Under Eq. (4), $\dot{\omega}_j$ is orthogonal to $q_j$: $\dot{\omega}_j \cdot q_j = 0$. -/
theorem dotProduct_cableAngularAccelRHS_self (mQ g L : ℝ) (dvL : Fin 3 → ℝ)
    (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL rj qj uj : Fin 3 → ℝ) :
    cableAngularAccelRHS mQ g L dvL RL ΩL dΩL rj qj uj ⬝ᵥ qj = 0 := by
  unfold cableAngularAccelRHS
  rw [hatMat_mulVec, smul_dotProduct, dotProduct_comm, dot_self_cross, smul_eq_mul, mul_zero]

/-- Under $\dot{q}_j = \omega_j \times q_j$ (Eq. (1)) and Eq. (4) (`\label{wjred}`),
$\frac{d}{dt}(\omega_j \cdot q_j) = 0$, preserving tangency $\omega_j \cdot q_j = 0$. -/
theorem hasDerivAt_cableTangency_zero {ωj qj : ℝ → Fin 3 → ℝ} {dωj dvL ΩL dΩL rj uj : Fin 3 → ℝ}
    {mQ g L t : ℝ} {RL : Matrix (Fin 3) (Fin 3) ℝ}
    (hω : HasDerivAt ωj dωj t) (hq : HasDerivAt qj (ωj t ⨯₃ qj t) t)
    (hdω : ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL rj (qj t) dωj uj) :
    HasDerivAt (fun s ↦ ωj s ⬝ᵥ qj s) 0 t := by
  refine (Dynamics.hasDerivAt_dotProduct hω hq).congr_deriv ?_
  rw [hdω, dotProduct_cableAngularAccelRHS_self, dot_self_cross, add_zero]

/-! ## 3. Cable Second-Derivative Identity and Substitution into Load Dynamics -/

/-- Differentiating $\dot{q}_j(t) = \omega_j(t) \times q_j(t)$ yields
$\ddot{q}_j = \dot{\omega}_j \times q_j + (\omega_j \cdot q_j)\omega_j -
(\omega_j \cdot \omega_j) q_j$ (Section II, p. 3, line 316). -/
theorem hasDerivAt_cableVel_general {ωj qj : ℝ → Fin 3 → ℝ} {dωj : Fin 3 → ℝ} {t : ℝ}
    (hω : HasDerivAt ωj dωj t) (hq : HasDerivAt qj (ωj t ⨯₃ qj t) t) :
    HasDerivAt (fun s ↦ ωj s ⨯₃ qj s)
      (dωj ⨯₃ qj t + (ωj t ⬝ᵥ qj t) • ωj t - (ωj t ⬝ᵥ ωj t) • qj t) t := by
  refine (Dynamics.hasDerivAt_cross hω hq).congr_deriv ?_
  rw [cross_cross_eq_smul_sub_smul', add_sub_assoc]

/-- When $\omega_j(t) \cdot q_j(t) = 0$, $\ddot{q}_j = \dot{\omega}_j \times q_j -
\|\omega_j\|^2 q_j$ (Section II, line 316). -/
theorem hasDerivAt_cableVel_of_orthogonal {ωj qj : ℝ → Fin 3 → ℝ} {dωj : Fin 3 → ℝ} {t : ℝ}
    (hω : HasDerivAt ωj dωj t) (hq : HasDerivAt qj (ωj t ⨯₃ qj t) t)
    (horth : ωj t ⬝ᵥ qj t = 0) :
    HasDerivAt (fun s ↦ ωj s ⨯₃ qj s) (dωj ⨯₃ qj t - (ωj t ⬝ᵥ ωj t) • qj t) t := by
  refine (hasDerivAt_cableVel_general hω hq).congr_deriv ?_
  rw [horth, zero_smul, add_zero]

/-- Matrix-vector action of `cablePerpProjMat q` written as $Z - (q q^T) Z$. -/
theorem cablePerpProjMat_mulVec_eq_sub (q Z : Fin 3 → ℝ) :
    cablePerpProjMat q *ᵥ Z = Z - cableParallelProjMat q *ᵥ Z := by
  rw [cablePerpProjMat_def, sub_mulVec, one_mulVec, ← cableParallelProjMat_def]

/-- Matrix-vector action of `directionalMassMatrix mQ mL q` expanded into load and cable terms. -/
theorem directionalMassMatrix_mulVec {N : ℕ} (mQ mL : ℝ) (q : Fin N → Fin 3 → ℝ) (w : Fin 3 → ℝ) :
    directionalMassMatrix mQ mL q *ᵥ w =
      mL • w + ∑ j : Fin N, mQ • (cableParallelProjMat (q j) *ᵥ w) := by
  rw [directionalMassMatrix_def, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
  refine congrArg (mL • w + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_mulVec, cableParallelProjMat_def]

/-- Substituting Eq. (4) (`\label{wjred}`) into
$L \ddot{q}_j = -q_j \times (L \dot{\omega}_j) - L \|\omega_j\|^2 q_j$ for $q_j \in S^2$ and
$L \ne 0$ gives $L \ddot{q}_j = (I_3 - q_j q_j^T)(\dot{v}_L +
R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j + g e_3 - \frac{1}{m_Q} u_j) -
L(\omega_j \cdot \omega_j) q_j$ (Section II, lines 318–322). -/
theorem cableLength_smul_accel_eq {mQ g L : ℝ} (hL : L ≠ 0)
    {RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL rj qj ωj dωj ddqj uj : Fin 3 → ℝ}
    (hq : qj ⬝ᵥ qj = 1) (hddq : ddqj = dωj ⨯₃ qj - (ωj ⬝ᵥ ωj) • qj)
    (hdω : ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL rj qj dωj uj) :
    L • ddqj =
      cablePerpProjMat qj *ᵥ
        (dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec - (1 / mQ) • uj) -
      (L * (ωj ⬝ᵥ ωj)) • qj := by
  set Z := dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec - (1 / mQ) • uj
  have hLdω : L • dωj = qj ⨯₃ Z := by
    rw [hdω, cableAngularAccelRHS, hatMat_mulVec, smul_smul, mul_one_div_cancel hL, one_smul]
  rw [hddq, smul_sub, ← cross_anticomm qj dωj, smul_neg, ← map_smul, hLdω,
    neg_cross_cross_eq_cablePerpProjMat_mulVec hq Z, smul_smul]

/-- Multiplying `cableLength_smul_accel_eq` by $m_Q$ ($m_Q \ne 0$) expands $m_Q L \ddot{q}_j$ in
terms of $P^\perp(q_j)$ and $u_j^\perp$. -/
theorem mass_cableLength_smul_accel_eq {mQ g L : ℝ} (hmQ : mQ ≠ 0) (hL : L ≠ 0)
    {RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL rj qj ωj dωj ddqj uj : Fin 3 → ℝ}
    (hq : qj ⬝ᵥ qj = 1) (hddq : ddqj = dωj ⨯₃ qj - (ωj ⬝ᵥ ωj) • qj)
    (hdω : ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL rj qj dωj uj) :
    (mQ * L) • ddqj =
      mQ • (cablePerpProjMat qj *ᵥ (dvL + g • e3Vec)) +
      mQ • (cablePerpProjMat qj *ᵥ (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj))) -
      controlPerp qj uj - (mQ * L * (ωj ⬝ᵥ ωj)) • qj := by
  rw [mul_smul, cableLength_smul_accel_eq hL hq hddq hdω,
    add_right_comm dvL (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj)) (g • e3Vec),
    mulVec_sub, mulVec_add, mulVec_smul, cablePerpProjMat_mulVec qj uj, smul_sub, smul_sub,
    smul_add, smul_smul, mul_one_div_cancel hmQ, one_smul, smul_smul, mul_assoc]

/-- Repaired reduced load translational dynamics after substituting the cable accelerations into
Eq. (2) (`\label{vred}`) (Section II, repaired Eq. (6) `\label{xLdyn_Lee}`, p. 3):
$M_L(\dot{v}_L + g e_3) + \dot{m}_L v_L =
\sum_{j=1}^N (-m_Q q_j q_j^T R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j +
u_j^\parallel - m_Q L (\omega_j \cdot \omega_j) q_j)$. -/
def ReducedLoadTranslationalLeeEq {N : ℕ} (mQ mL dmL g L : ℝ)
    (vL dvL : Fin 3 → ℝ) (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL : Fin 3 → ℝ)
    (r q ω u : Fin N → Fin 3 → ℝ) : Prop :=
  directionalMassMatrix mQ mL q *ᵥ (dvL + g • e3Vec) + dmL • vL =
    ∑ j : Fin N,
      (-(mQ • (cableParallelProjMat (q j) *ᵥ (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j)))) +
        controlParallel (q j) (u j) - (mQ * L * (ω j ⬝ᵥ ω j)) • q j)

/-- Derivation of `ReducedLoadTranslationalLeeEq` (repaired Eq. (6)) from Eq. (2) (`\label{vred}`)
and Eq. (4) (`\label{wjred}`) using `effectiveMass_sub_sum_cablePerpProjMat`. -/
theorem reducedLoadTranslationalLeeEq_of_eulerLagrange {N : ℕ} {mQ mL dmL g L : ℝ}
    (hmQ : mQ ≠ 0) (hL : L ≠ 0) {vL dvL ΩL dΩL : Fin 3 → ℝ} {RL : Matrix (Fin 3) (Fin 3) ℝ}
    {r q ω dω ddq u : Fin N → Fin 3 → ℝ}
    (hq : ∀ j : Fin N, q j ⬝ᵥ q j = 1)
    (hddq : ∀ j : Fin N, ddq j = dω j ⨯₃ q j - (ω j ⬝ᵥ ω j) • q j)
    (hcable : ∀ j : Fin N,
      ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL (r j) (q j) (dω j) (u j))
    (htrans : ReducedLoadTranslationalEq mQ mL dmL g L vL dvL RL ΩL dΩL r ddq u) :
    ReducedLoadTranslationalLeeEq mQ mL dmL g L vL dvL RL ΩL dΩL r q ω u := by
  unfold ReducedLoadTranslationalLeeEq
  rw [← effectiveMass_sub_sum_cablePerpProjMat, sub_mulVec, smul_mulVec, one_mulVec,
    sum_mulVec, sub_add_eq_add_sub, htrans, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mass_cableLength_smul_accel_eq hmQ hL (hq j) (hddq j) (hcable j), smul_mulVec]
  set Aj := RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j)
  have hA : mQ • (cablePerpProjMat (q j) *ᵥ Aj) - mQ • Aj =
      -(mQ • (cableParallelProjMat (q j) *ᵥ Aj)) := by
    rw [cablePerpProjMat_mulVec_eq_sub, smul_sub]; abel
  have hu : u j - controlPerp (q j) (u j) = controlParallel (q j) (u j) :=
    sub_eq_iff_eq_add.mpr (controlParallel_add_controlPerp (q j) (u j)).symm
  calc
    u j - mQ • Aj + (mQ • (cablePerpProjMat (q j) *ᵥ (dvL + g • e3Vec)) +
        mQ • (cablePerpProjMat (q j) *ᵥ Aj) - controlPerp (q j) (u j) -
        (mQ * L * (ω j ⬝ᵥ ω j)) • q j) -
        mQ • (cablePerpProjMat (q j) *ᵥ (dvL + g • e3Vec)) =
      (mQ • (cablePerpProjMat (q j) *ᵥ Aj) - mQ • Aj) +
        (u j - controlPerp (q j) (u j)) - (mQ * L * (ω j ⬝ᵥ ω j)) • q j := by abel
    _ = -(mQ • (cableParallelProjMat (q j) *ᵥ Aj)) +
        controlParallel (q j) (u j) - (mQ * L * (ω j ⬝ᵥ ω j)) • q j := by rw [hA, hu]

/-- Rotational cross-product cancellation identity used in reducing Eq. (3) (`\label{OmegaLred}`)
to Eq. (7) (`\label{OmegaLdyn_Lee}`):
$\hat{r}(\hat{\Omega}^2 + \hat{\dot{\Omega}}) r =
-\hat{r}^2 \dot{\Omega} - \hat{\Omega}(\hat{r}^2 \Omega)$. -/
theorem hatMat_mul_hatMat_sq_add_hatMat_self (r Ω dΩ : Fin 3 → ℝ) :
    hatMat r *ᵥ ((hatMat Ω ^ 2 + hatMat dΩ) *ᵥ r) =
      -((hatMat r ^ 2) *ᵥ dΩ) - hatMat Ω *ᵥ ((hatMat r ^ 2) *ᵥ Ω) := by
  rw [add_mulVec, mulVec_add, sq, sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [hatMat_mulVec]
  rw [Dynamics.cross_cross_cross_eq_cross_cross r Ω, ← cross_anticomm r Ω,
    ← cross_anticomm r dΩ, map_neg, map_neg, map_neg]
  abel

/-- Rewriting $-(\hat{\Omega}_L^2 + \hat{\dot{\Omega}}_L) r_j =
\hat{r}_j \dot{\Omega}_L - \hat{\Omega}_L^2 r_j$ (Section II, Eq. (8), line 338). -/
theorem neg_hatMat_sq_add_hatMat_mulVec (Ω dΩ r : Fin 3 → ℝ) :
    -((hatMat Ω ^ 2 + hatMat dΩ) *ᵥ r) = hatMat r *ᵥ dΩ - (hatMat Ω ^ 2) *ᵥ r := by
  rw [add_mulVec, hatMat_mulVec, hatMat_mulVec, ← cross_anticomm r dΩ]; abel

/-- Auxiliary vector $\Xi_j$ in the reduced load attitude dynamics Eqs. (7)–(8)
(`\label{OmegaLdyn_Lee}`, Section II, p. 3, lines 336–343):
$\Xi_j := -q_j q_j^T R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j -
q_j q_j^T(\dot{v}_L + g e_3) - L(\omega_j \cdot \omega_j) q_j + \frac{1}{m_Q} u_j^\parallel$. -/
def loadAttitudeAuxVec (mQ g L : ℝ) (dvL : Fin 3 → ℝ)
    (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL rj qj ωj uj : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(cableParallelProjMat qj *ᵥ (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj))) -
    cableParallelProjMat qj *ᵥ (dvL + g • e3Vec) -
    (L * (ωj ⬝ᵥ ωj)) • qj + (1 / mQ) • controlParallel qj uj

/-- Equivalent form of $\Xi_j$ matching Eq. (8) (with the repaired sign $-\hat{\Omega}_L^2 r_j$):
$\Xi_j = q_j q_j^T R_L(\hat{r}_j \dot{\Omega}_L - \hat{\Omega}_L^2 r_j) -
q_j q_j^T(\dot{v}_L + g e_3) - L(\omega_j \cdot \omega_j) q_j + \frac{1}{m_Q} u_j^\parallel$. -/
theorem loadAttitudeAuxVec_eq_hat_sub (mQ g L : ℝ) (dvL : Fin 3 → ℝ)
    (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL rj qj ωj uj : Fin 3 → ℝ) :
    loadAttitudeAuxVec mQ g L dvL RL ΩL dΩL rj qj ωj uj =
      cableParallelProjMat qj *ᵥ (RL *ᵥ (hatMat rj *ᵥ dΩL - (hatMat ΩL ^ 2) *ᵥ rj)) -
        cableParallelProjMat qj *ᵥ (dvL + g • e3Vec) -
        (L * (ωj ⬝ᵥ ωj)) • qj + (1 / mQ) • controlParallel qj uj := by
  unfold loadAttitudeAuxVec
  rw [← neg_hatMat_sq_add_hatMat_mulVec, mulVec_neg, mulVec_neg]

/-- Reduced load rotational dynamics Eq. (7) (`\label{OmegaLdyn_Lee}`, Section II, p. 3):
$\mathbb{J}_L \dot{\Omega}_L + \hat{\Omega}_L \mathbb{J}_L \Omega_L + \dot{\mathbb{J}}_L \Omega_L =
\sum_{j=1}^N m_Q \hat{r}_j R_L^T \Xi_j$. -/
def ReducedLoadAttitudeLeeEq {N : ℕ} (mQ g L : ℝ)
    (JL dJL RL : Matrix (Fin 3) (Fin 3) ℝ) (dvL ΩL dΩL : Fin 3 → ℝ)
    (r q ω u : Fin N → Fin 3 → ℝ) : Prop :=
  JL *ᵥ dΩL + hatMat ΩL *ᵥ (JL *ᵥ ΩL) + dJL *ᵥ ΩL =
    ∑ j : Fin N,
      mQ • (hatMat (r j) *ᵥ
        (RLᵀ *ᵥ loadAttitudeAuxVec mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (u j)))

/-- Derivation of `ReducedLoadAttitudeLeeEq` (Eq. (7) `\label{OmegaLdyn_Lee}`) from Eq. (3)
(`\label{OmegaLred}`) and Eq. (4) (`\label{wjred}`), showing that $-\sum_{j=1}^N m_Q \hat{r}_j^2$
cancels via $R_L^T R_L = I_3$ and `hatMat_mul_hatMat_sq_add_hatMat_self`. -/
theorem reducedLoadAttitudeLeeEq_of_eulerLagrange {N : ℕ} {mQ g L : ℝ} (hL : L ≠ 0)
    {JL dJL RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL : Fin 3 → ℝ}
    {r q ω dω ddq u : Fin N → Fin 3 → ℝ}
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hq : ∀ j : Fin N, q j ⬝ᵥ q j = 1)
    (hddq : ∀ j : Fin N, ddq j = dω j ⨯₃ q j - (ω j ⬝ᵥ ω j) • q j)
    (hcable : ∀ j : Fin N,
      ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL (r j) (q j) (dω j) (u j))
    (hatt : ReducedLoadAttitudeEq mQ g L JL dJL RL dvL ΩL dΩL r ddq u) :
    ReducedLoadAttitudeLeeEq mQ g L JL dJL RL dvL ΩL dΩL r q ω u := by
  unfold ReducedLoadAttitudeLeeEq
  have hRtR : RLᵀ * RL = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hRL.1
  have hLHS : JL *ᵥ dΩL + hatMat ΩL *ᵥ (JL *ᵥ ΩL) + dJL *ᵥ ΩL =
      (effectiveInertia mQ r JL *ᵥ dΩL +
        hatMat ΩL *ᵥ (effectiveInertia mQ r JL *ᵥ ΩL) + dJL *ᵥ ΩL) +
      ∑ j : Fin N, (mQ • ((hatMat (r j) ^ 2) *ᵥ dΩL) +
        mQ • (hatMat ΩL *ᵥ ((hatMat (r j) ^ 2) *ᵥ ΩL))) := by
    simp only [effectiveInertia_def, sub_mulVec, sum_mulVec, smul_mulVec, mulVec_sub,
      mulVec_sum, mulVec_smul, Finset.sum_add_distrib]
    abel
  rw [hLHS, hatt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec : -(g • e3Vec) - dvL + L • ddq j + (1 / mQ) • u j =
      RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j) +
        loadAttitudeAuxVec mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (u j) := by
    rw [cableLength_smul_accel_eq hL (hq j) (hddq j) (hcable j),
      cablePerpProjMat_mulVec_eq_sub,
      add_right_comm dvL (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j)) (g • e3Vec),
      mulVec_sub, mulVec_add, mulVec_smul, cableParallelProjMat_mulVec (q j) (u j)]
    unfold loadAttitudeAuxVec; abel
  rw [hvec, mulVec_add, mulVec_mulVec, hRtR, one_mulVec, mulVec_add,
    hatMat_mul_hatMat_sq_add_hatMat_self, sub_eq_add_neg, smul_add, smul_add, smul_neg, smul_neg]
  abel

/-! ## 4. Feedback Control Design and Closed-Loop Decoupling (Eqs. (9)–(14)) -/

/-- Feedback control law Eq. (9) (`\label{eq: control}`, Section II, p. 3, line 347):
$u_j = \mu_j + \nu_j + m_Q(\dot{v}_L + R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j +
g e_3) + m_Q L (\omega_j \cdot \omega_j) q_j$, where $\mu_j \parallel q_j$ and
$\nu_j \perp q_j$. -/
def feedbackControlLaw (mQ g L : ℝ) (dvL : Fin 3 → ℝ)
    (RL : Matrix (Fin 3) (Fin 3) ℝ) (ΩL dΩL rj qj ωj μj νj : Fin 3 → ℝ) : Fin 3 → ℝ :=
  μj + νj + mQ • (dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec) +
    (mQ * L * (ωj ⬝ᵥ ωj)) • qj

/-- Parallel component $u_j^\parallel$ of the feedback control law Eq. (9) when $q_j \in S^2$,
$\mu_j = (q_j \cdot \mu_j) q_j$, and $q_j \cdot \nu_j = 0$. -/
theorem controlParallel_feedbackControlLaw {mQ g L : ℝ} {RL : Matrix (Fin 3) (Fin 3) ℝ}
    {dvL ΩL dΩL rj qj ωj μj νj : Fin 3 → ℝ}
    (hq : qj ⬝ᵥ qj = 1) (hμ : (qj ⬝ᵥ μj) • qj = μj) (hν : qj ⬝ᵥ νj = 0) :
    controlParallel qj (feedbackControlLaw mQ g L dvL RL ΩL dΩL rj qj ωj μj νj) =
      μj + mQ • (cableParallelProjMat qj *ᵥ
        (dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec)) +
      (mQ * L * (ωj ⬝ᵥ ωj)) • qj := by
  have h1 : cableParallelProjMat qj *ᵥ μj = μj := by
    rw [cableParallelProjMat_mulVec, controlParallel_def, hμ]
  have h2 : cableParallelProjMat qj *ᵥ νj = 0 := by
    rw [cableParallelProjMat_mulVec, controlParallel_def, hν, zero_smul]
  have h3 : cableParallelProjMat qj *ᵥ qj = qj := by
    rw [cableParallelProjMat_mulVec, controlParallel_def, hq, one_smul]
  rw [← cableParallelProjMat_mulVec, feedbackControlLaw, mulVec_add, mulVec_add, mulVec_add,
    mulVec_smul, mulVec_smul, h1, h2, h3, add_zero]

/-- Perpendicular component $u_j^\perp$ of the feedback control law Eq. (9) when $q_j \in S^2$,
$\mu_j = (q_j \cdot \mu_j) q_j$, and $q_j \cdot \nu_j = 0$. -/
theorem controlPerp_feedbackControlLaw {mQ g L : ℝ} {RL : Matrix (Fin 3) (Fin 3) ℝ}
    {dvL ΩL dΩL rj qj ωj μj νj : Fin 3 → ℝ}
    (hq : qj ⬝ᵥ qj = 1) (hμ : (qj ⬝ᵥ μj) • qj = μj) (hν : qj ⬝ᵥ νj = 0) :
    controlPerp qj (feedbackControlLaw mQ g L dvL RL ΩL dΩL rj qj ωj μj νj) =
      νj + mQ • (cablePerpProjMat qj *ᵥ
        (dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec)) := by
  rw [controlPerp_def, ← controlParallel_def, controlParallel_feedbackControlLaw hq hμ hν,
    feedbackControlLaw, cablePerpProjMat_mulVec_eq_sub, smul_sub]
  abel

/-- Under the feedback control law Eq. (9), the auxiliary load-attitude vector $\Xi_j$ reduces to
$\frac{1}{m_Q} \mu_j$ (so $m_Q \Xi_j = \mu_j$). -/
theorem loadAttitudeAuxVec_feedbackControlLaw {mQ g L : ℝ} (hmQ : mQ ≠ 0)
    {RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL rj qj ωj μj νj : Fin 3 → ℝ}
    (hq : qj ⬝ᵥ qj = 1) (hμ : (qj ⬝ᵥ μj) • qj = μj) (hν : qj ⬝ᵥ νj = 0) :
    loadAttitudeAuxVec mQ g L dvL RL ΩL dΩL rj qj ωj
      (feedbackControlLaw mQ g L dvL RL ΩL dΩL rj qj ωj μj νj) = (1 / mQ) • μj := by
  unfold loadAttitudeAuxVec
  rw [controlParallel_feedbackControlLaw hq hμ hν,
    add_right_comm dvL (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj)) (g • e3Vec),
    mulVec_add (cableParallelProjMat qj) (dvL + g • e3Vec),
    smul_add, smul_add, smul_smul, one_div_mul_cancel hmQ, one_smul,
    mul_assoc mQ L (ωj ⬝ᵥ ωj), mul_smul mQ (L * (ωj ⬝ᵥ ωj)) qj, smul_smul,
    one_div_mul_cancel hmQ, one_smul]
  abel

/-- Closed-loop load translational dynamics Eq. (10) (`\label{xdynred2}`, Section II, p. 4): under
the feedback control law Eq. (9), the reduced load translational dynamics simplify to
$m_L(\dot{v}_L + g e_3) + \dot{m}_L v_L = \sum_{j=1}^N \mu_j$. -/
theorem closedLoop_loadTranslational_eq {N : ℕ} {mQ mL dmL g L : ℝ}
    {vL dvL ΩL dΩL : Fin 3 → ℝ} {RL : Matrix (Fin 3) (Fin 3) ℝ}
    {r q ω μ ν u : Fin N → Fin 3 → ℝ}
    (hq : ∀ j : Fin N, q j ⬝ᵥ q j = 1) (hμ : ∀ j : Fin N, (q j ⬝ᵥ μ j) • q j = μ j)
    (hν : ∀ j : Fin N, q j ⬝ᵥ ν j = 0)
    (hu : ∀ j : Fin N,
      u j = feedbackControlLaw mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (μ j) (ν j))
    (hLee : ReducedLoadTranslationalLeeEq mQ mL dmL g L vL dvL RL ΩL dΩL r q ω u) :
    mL • (dvL + g • e3Vec) + dmL • vL = ∑ j : Fin N, μ j := by
  unfold ReducedLoadTranslationalLeeEq at hLee
  rw [directionalMassMatrix_mulVec] at hLee
  have hRHS : ∑ j : Fin N,
      (-(mQ • (cableParallelProjMat (q j) *ᵥ (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j)))) +
        controlParallel (q j) (u j) - (mQ * L * (ω j ⬝ᵥ ω j)) • q j) =
      (∑ j : Fin N, μ j) +
        ∑ j : Fin N, mQ • (cableParallelProjMat (q j) *ᵥ (dvL + g • e3Vec)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu j, controlParallel_feedbackControlLaw (hq j) (hμ j) (hν j),
      add_right_comm dvL (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j)) (g • e3Vec),
      mulVec_add, smul_add]
    abel
  rw [hRHS] at hLee
  exact add_right_cancel (by
    calc mL • (dvL + g • e3Vec) + dmL • vL +
          ∑ j : Fin N, mQ • (cableParallelProjMat (q j) *ᵥ (dvL + g • e3Vec))
      _ = mL • (dvL + g • e3Vec) +
          (∑ j : Fin N, mQ • (cableParallelProjMat (q j) *ᵥ (dvL + g • e3Vec))) + dmL • vL := by
        abel
      _ = (∑ j : Fin N, μ j) +
          ∑ j : Fin N, mQ • (cableParallelProjMat (q j) *ᵥ (dvL + g • e3Vec)) := hLee)

/-- Specialization of `closedLoop_loadTranslational_eq` to $N = 4$ quadrotors (Eq. (10),
line 353): $m_L(\dot{v}_L + g e_3) + \dot{m}_L v_L = \sum_{j=1}^4 \mu_j$. -/
theorem closedLoop_loadTranslational_eq_four {mQ mL dmL g L : ℝ}
    {vL dvL ΩL dΩL : Fin 3 → ℝ} {RL : Matrix (Fin 3) (Fin 3) ℝ}
    {r q ω μ ν u : Fin 4 → Fin 3 → ℝ}
    (hq : ∀ j : Fin 4, q j ⬝ᵥ q j = 1) (hμ : ∀ j : Fin 4, (q j ⬝ᵥ μ j) • q j = μ j)
    (hν : ∀ j : Fin 4, q j ⬝ᵥ ν j = 0)
    (hu : ∀ j : Fin 4,
      u j = feedbackControlLaw mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (μ j) (ν j))
    (hLee : ReducedLoadTranslationalLeeEq mQ mL dmL g L vL dvL RL ΩL dΩL r q ω u) :
    mL • (dvL + g • e3Vec) + dmL • vL = ∑ j : Fin 4, μ j :=
  closedLoop_loadTranslational_eq hq hμ hν hu hLee

/-- Closed-loop load rotational dynamics Eq. (12) (`\label{RLdynred2}`, Section II, p. 4):
$\mathbb{J}_L \dot{\Omega}_L + \hat{\Omega}_L \mathbb{J}_L \Omega_L + \dot{\mathbb{J}}_L \Omega_L =
\sum_{j=1}^N \hat{r}_j R_L^T \mu_j$. -/
theorem closedLoop_loadAttitude_eq {N : ℕ} {mQ g L : ℝ} (hmQ : mQ ≠ 0)
    {JL dJL RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL : Fin 3 → ℝ}
    {r q ω μ ν u : Fin N → Fin 3 → ℝ}
    (hq : ∀ j : Fin N, q j ⬝ᵥ q j = 1) (hμ : ∀ j : Fin N, (q j ⬝ᵥ μ j) • q j = μ j)
    (hν : ∀ j : Fin N, q j ⬝ᵥ ν j = 0)
    (hu : ∀ j : Fin N,
      u j = feedbackControlLaw mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (μ j) (ν j))
    (hLee : ReducedLoadAttitudeLeeEq mQ g L JL dJL RL dvL ΩL dΩL r q ω u) :
    JL *ᵥ dΩL + hatMat ΩL *ᵥ (JL *ᵥ ΩL) + dJL *ᵥ ΩL =
      ∑ j : Fin N, hatMat (r j) *ᵥ (RLᵀ *ᵥ μ j) := by
  unfold ReducedLoadAttitudeLeeEq at hLee
  rw [hLee]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hu j, loadAttitudeAuxVec_feedbackControlLaw hmQ (hq j) (hμ j) (hν j),
    mulVec_smul, mulVec_smul, smul_smul, mul_one_div_cancel hmQ, one_smul]

/-- Specialization of `closedLoop_loadAttitude_eq` to $N = 4$ quadrotors (Eq. (12), line 355). -/
theorem closedLoop_loadAttitude_eq_four {mQ g L : ℝ} (hmQ : mQ ≠ 0)
    {JL dJL RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL : Fin 3 → ℝ}
    {r q ω μ ν u : Fin 4 → Fin 3 → ℝ}
    (hq : ∀ j : Fin 4, q j ⬝ᵥ q j = 1) (hμ : ∀ j : Fin 4, (q j ⬝ᵥ μ j) • q j = μ j)
    (hν : ∀ j : Fin 4, q j ⬝ᵥ ν j = 0)
    (hu : ∀ j : Fin 4,
      u j = feedbackControlLaw mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (μ j) (ν j))
    (hLee : ReducedLoadAttitudeLeeEq mQ g L JL dJL RL dvL ΩL dΩL r q ω u) :
    JL *ᵥ dΩL + hatMat ΩL *ᵥ (JL *ᵥ ΩL) + dJL *ᵥ ΩL =
      ∑ j : Fin 4, hatMat (r j) *ᵥ (RLᵀ *ᵥ μ j) :=
  closedLoop_loadAttitude_eq hmQ hq hμ hν hu hLee

/-- Closed-loop cable dynamics (repaired Eq. (13) `\label{qdynred2}`, Section II, p. 4): under the
feedback control law Eq. (9) with $\mu_j \parallel q_j$, Eq. (4) (`\label{wjred}`) simplifies to
$m_Q L \dot{\omega}_j = -q_j \times \nu_j$. -/
theorem closedLoop_cableDynamics_eq {mQ g L : ℝ} (hmQ : mQ ≠ 0) (hL : L ≠ 0)
    {RL : Matrix (Fin 3) (Fin 3) ℝ} {dvL ΩL dΩL rj qj ωj dωj μj νj uj : Fin 3 → ℝ}
    (hμ : (qj ⬝ᵥ μj) • qj = μj)
    (hu : uj = feedbackControlLaw mQ g L dvL RL ΩL dΩL rj qj ωj μj νj)
    (hcable : ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL rj qj dωj uj) :
    (mQ * L) • dωj = -(qj ⨯₃ νj) := by
  rw [hcable, hu, cableAngularAccelRHS, feedbackControlLaw, hatMat_mulVec]
  have hcancel : dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec -
      (1 / mQ) • (μj + νj +
        mQ • (dvL + RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ rj) + g • e3Vec) +
        (mQ * L * (ωj ⬝ᵥ ωj)) • qj) =
      -((1 / mQ) • μj + (1 / mQ) • νj + (L * (ωj ⬝ᵥ ωj)) • qj) := by
    rw [smul_add, smul_add, smul_add, smul_smul, one_div_mul_cancel hmQ, one_smul,
      mul_assoc mQ L (ωj ⬝ᵥ ωj), mul_smul, smul_smul, one_div_mul_cancel hmQ, one_smul]
    abel
  have hcross_μ : qj ⨯₃ μj = 0 := by rw [← hμ, map_smul, cross_self, smul_zero]
  rw [hcancel, map_neg, map_add, map_add, map_smul, map_smul, map_smul,
    hcross_μ, cross_self, smul_zero, smul_zero, zero_add, add_zero, smul_neg,
    smul_smul, smul_neg, smul_smul]
  have hscalar : (mQ * L) * ((1 / L) * (1 / mQ)) = 1 := by field_simp
  rw [hscalar, one_smul]

/-- Unified closed-loop decoupling theorem connecting the kinematics Eq. (1)
(`SatisfiesKinematicsAt`) and reduced Euler–Lagrange equations Eqs. (2)–(5)
(`SatisfiesReducedEulerLagrange`) under the feedback control law Eq. (9) to all four closed-loop
dynamical equations Eqs. (10), (12), repaired (13), and (14). -/
theorem closedLoop_system_of_eulerLagrange {N : ℕ} {mQ mL dmL g L t : ℝ}
    {xL vL : ℝ → Fin 3 → ℝ} {RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ΩL : ℝ → Fin 3 → ℝ}
    {q ω : Fin N → ℝ → Fin 3 → ℝ} {dvL dΩL : Fin 3 → ℝ}
    {JL dJL JQ : Matrix (Fin 3) (Fin 3) ℝ}
    {r ddq dω u ΩQ dΩQ M μ ν : Fin N → Fin 3 → ℝ}
    (hkin : SatisfiesKinematicsAt xL vL RL ΩL q ω t)
    (hω_deriv : ∀ j : Fin N, HasDerivAt (ω j) (dω j) t)
    (horth : ∀ j : Fin N, ω j t ⬝ᵥ q j t = 0)
    (hddq : ∀ j : Fin N, HasDerivAt (fun s ↦ ω j s ⨯₃ q j s) (ddq j) t)
    (hEL : SatisfiesReducedEulerLagrange mQ mL dmL g L (vL t) dvL JL dJL (RL t) JQ
      (ΩL t) dΩL r (fun j ↦ q j t) ddq dω u ΩQ dΩQ M)
    (hmQ : mQ ≠ 0) (hL : L ≠ 0)
    (hμ : ∀ j : Fin N, (q j t ⬝ᵥ μ j) • q j t = μ j)
    (hν : ∀ j : Fin N, q j t ⬝ᵥ ν j = 0)
    (hu : ∀ j : Fin N,
      u j = feedbackControlLaw mQ g L dvL (RL t) (ΩL t) dΩL (r j) (q j t) (ω j t) (μ j) (ν j)) :
    (mL • (dvL + g • e3Vec) + dmL • vL t = ∑ j : Fin N, μ j) ∧
      (JL *ᵥ dΩL + hatMat (ΩL t) *ᵥ (JL *ᵥ ΩL t) + dJL *ᵥ ΩL t =
        ∑ j : Fin N, hatMat (r j) *ᵥ ((RL t)ᵀ *ᵥ μ j)) ∧
      (∀ j : Fin N, (mQ * L) • dω j = -(q j t ⨯₃ ν j)) ∧
      (∀ j : Fin N, QuadrotorAttitudeDynamicsEq JQ (ΩQ j) (dΩQ j) (M j)) := by
  have hddq_eq : ∀ j : Fin N, ddq j = dω j ⨯₃ q j t - (ω j t ⬝ᵥ ω j t) • q j t := fun j ↦
    (hddq j).unique
      (hasDerivAt_cableVel_of_orthogonal (hω_deriv j) (hkin.hasDerivAt_cable j) (horth j))
  have hTransLee := reducedLoadTranslationalLeeEq_of_eulerLagrange hmQ hL
    hkin.unit_cable hddq_eq hEL.cableDyn hEL.loadTrans
  have hAttLee := reducedLoadAttitudeLeeEq_of_eulerLagrange hL hkin.mem_SO3_RL
    hkin.unit_cable hddq_eq hEL.cableDyn hEL.loadAtt
  exact ⟨closedLoop_loadTranslational_eq hkin.unit_cable hμ hν hu hTransLee,
    closedLoop_loadAttitude_eq hmQ hkin.unit_cable hμ hν hu hAttLee,
    fun j ↦ closedLoop_cableDynamics_eq hmQ hL (hμ j) (hu j) (hEL.cableDyn j),
    hEL.quadAtt⟩

/-- Non-vacuity witness on a genuine hovering $N = 4$ multi-quadrotor–load system ($m_Q = 1$,
$m_L = 4$, $g = 9.8$, $L = 1$, symmetric square attachment geometry, $J_L = J_Q = I_3$, and
hovering thrusts $u_j = (2 g) e_3$ balancing $m_{\mathrm{eff}} g = 8 g$) jointly instantiating
`SatisfiesKinematicsAt`, `SatisfiesReducedEulerLagrange`, and all hypotheses of
`closedLoop_system_of_eulerLagrange`. -/
theorem exists_satisfiesKinematicsAt_and_reducedEulerLagrange (t : ℝ) :
    ∃ (mQ mL dmL g L : ℝ) (xL vL : ℝ → Fin 3 → ℝ) (dvL : Fin 3 → ℝ)
      (RL : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ΩL : ℝ → Fin 3 → ℝ) (dΩL : Fin 3 → ℝ)
      (JL dJL JQ : Matrix (Fin 3) (Fin 3) ℝ)
      (r : Fin 4 → Fin 3 → ℝ) (q ω : Fin 4 → ℝ → Fin 3 → ℝ)
      (ddq dω u ΩQ dΩQ M μ ν : Fin 4 → Fin 3 → ℝ),
      0 < mQ ∧ 0 < mL ∧ 0 < g ∧ 0 < L ∧ JL.PosDef ∧ JQ.PosDef ∧
        Function.Injective r ∧
        SatisfiesKinematicsAt xL vL RL ΩL q ω t ∧
        SatisfiesReducedEulerLagrange mQ mL dmL g L (vL t) dvL JL dJL (RL t) JQ (ΩL t) dΩL
          r (fun j ↦ q j t) ddq dω u ΩQ dΩQ M ∧
        (∀ j : Fin 4, HasDerivAt (ω j) (dω j) t) ∧
        (∀ j : Fin 4, ω j t ⬝ᵥ q j t = 0) ∧
        (∀ j : Fin 4, HasDerivAt (fun s ↦ ω j s ⨯₃ q j s) (ddq j) t) ∧
        (∀ j : Fin 4, (q j t ⬝ᵥ μ j) • q j t = μ j) ∧
        (∀ j : Fin 4, q j t ⬝ᵥ ν j = 0) ∧
        (∀ j : Fin 4,
          u j = feedbackControlLaw mQ g L dvL (RL t) (ΩL t) dΩL (r j) (q j t) (ω j t)
            (μ j) (ν j)) := by
  let r : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]]
  have hhat0 : hatMat 0 = 0 := map_zero _
  refine ⟨1, 4, 0, 9.8, 1, fun _ ↦ 0, fun _ ↦ 0, 0, fun _ ↦ 1, fun _ ↦ 0, 0, 1, 0, 1, r,
    fun _ _ ↦ e3Vec, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ (2 * (9.8 : ℝ)) • e3Vec,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ (9.8 : ℝ) • e3Vec, fun _ ↦ 0, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Matrix.PosDef.one,
    Matrix.PosDef.one, ?_, ?_, ?_, fun _ ↦ hasDerivAt_const t 0, fun _ ↦ by simp,
    fun _ ↦ by simpa using hasDerivAt_const t (0 : Fin 3 → ℝ),
    fun _ ↦ by simp [dotProduct_smul, dotProduct_e3Vec_self], fun _ ↦ by simp, ?_⟩
  · intro i j hij
    have h01 : r i 0 + 2 * r i 1 = r j 0 + 2 * r j 1 := by rw [hij]
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp [r] at h01; done) | (simp [r] at h01; linarith)
  · refine ⟨hasDerivAt_const t 0, Submonoid.one_mem _, fun i j ↦ ?_,
      fun _ ↦ dotProduct_e3Vec_self, fun _ ↦ by simpa using hasDerivAt_const t e3Vec⟩
    simpa [hhat0] using hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  · refine ⟨?_, ?_, fun j ↦ ?_, fun _ ↦ by simp [QuadrotorAttitudeDynamicsEq]⟩
    · unfold ReducedLoadTranslationalEq; ext i
      fin_cases i <;> simp [hhat0]; norm_num
    · unfold ReducedLoadAttitudeEq; ext i
      fin_cases i <;> simp [cross_apply, r, Fin.sum_univ_four]
    · unfold ReducedCableDynamicsEq cableAngularAccelRHS; ext i
      fin_cases i <;> simp [hhat0, cross_apply]
  · intro j; unfold feedbackControlLaw; ext i
    fin_cases i <;> simp [hhat0]; ring

/-! ## 5. Source Discrepancy Witnesses on Genuine Quadrotor Carriers -/

/-- Source discrepancy witness on a genuine 4-quadrotor system ($N = 4$, $m_Q = 1 > 0$,
$m_L = 2 > 0$, $g = 9.8 > 0$, $L = 2 > 0$, $R_L = I_3 \in \mathrm{SO}(3)$, distinct attachment
points $r_j \in \{[1, 0, 0]^T, [1, 1, 0]^T, [1, -1, 0]^T, [1, 2, 0]^T\}$, $q_j = e_3 \in S^2$,
$\Omega_L = 0$, $\dot{\Omega}_L = [0, -1, 0]^T$ so $\dot{\hat{\Omega}}_L r_j = e_3$, and
$\mu_j = \frac{2 g}{4} e_3 \parallel q_j$) showing that under the feedback control law Eq. (9),
the printed $+m_Q q_j q_j^T R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j$ sign in Eq. (6)
leaves a nonzero discrepancy of $8 e_3 \ne 0$ and fails to reduce to Eq. (10)
($m_L(\dot{v}_L + g e_3) + \dot{m}_L v_L = \sum_{j=1}^4 \mu_j$), whereas the repaired
$-m_Q q_j q_j^T R_L(\hat{\Omega}_L^2 + \dot{\hat{\Omega}}_L) r_j$ sign reduces identically to
Eq. (10). -/
theorem errata_xLdyn_Lee_sign_counterexample :
    let mQ : ℝ := 1; let mL : ℝ := 2; let dmL : ℝ := 0; let g : ℝ := 9.8; let L : ℝ := 2
    let vL : Fin 3 → ℝ := 0; let dvL : Fin 3 → ℝ := 0; let RL : Matrix (Fin 3) (Fin 3) ℝ := 1
    let ΩL : Fin 3 → ℝ := 0; let dΩL : Fin 3 → ℝ := ![0, -1, 0]
    let r : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![1, 1, 0], ![1, -1, 0], ![1, 2, 0]]
    let q : Fin 4 → Fin 3 → ℝ := fun _ ↦ e3Vec
    let ω : Fin 4 → Fin 3 → ℝ := fun _ ↦ 0
    let μ : Fin 4 → Fin 3 → ℝ := fun _ ↦ ((2 * g) / 4) • e3Vec
    let ν : Fin 4 → Fin 3 → ℝ := fun _ ↦ 0
    let u : Fin 4 → Fin 3 → ℝ := fun j ↦
      feedbackControlLaw mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (μ j) (ν j)
    0 < mQ ∧ 0 < mL ∧ 0 < g ∧ 0 < L ∧
      RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Function.Injective r ∧
      (∀ j : Fin 4, q j ⬝ᵥ q j = 1) ∧
      (∀ j : Fin 4, (q j ⬝ᵥ μ j) • q j = μ j) ∧
      (∀ j : Fin 4, q j ⬝ᵥ ν j = 0) ∧
      mL • (dvL + g • e3Vec) + dmL • vL = ∑ j : Fin 4, μ j ∧
      ReducedLoadTranslationalLeeEq mQ mL dmL g L vL dvL RL ΩL dΩL r q ω u ∧
      directionalMassMatrix mQ mL q *ᵥ (dvL + g • e3Vec) + dmL • vL ≠
        ∑ j : Fin 4,
          (mQ • (cableParallelProjMat (q j) *ᵥ (RL *ᵥ ((hatMat ΩL ^ 2 + hatMat dΩL) *ᵥ r j))) +
            controlParallel (q j) (u j) - (mQ * L * (ω j ⬝ᵥ ω j)) • q j) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Submonoid.one_mem _, ?_,
    fun _ ↦ dotProduct_e3Vec_self, fun _ ↦ by simp [dotProduct_smul, dotProduct_e3Vec_self],
    fun _ ↦ by simp, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp at h1; done) | (simp at h1; norm_num at h1)
  · ext i
    fin_cases i <;> simp; norm_num
  · unfold ReducedLoadTranslationalLeeEq feedbackControlLaw
    rw [directionalMassMatrix_mulVec]
    ext i
    fin_cases i <;>
      simp [controlParallel_def, cross_apply, sq, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
    norm_num
  · intro hbad
    rw [directionalMassMatrix_mulVec] at hbad
    have h2 := congrFun hbad 2
    revert h2
    simp [controlParallel_def, feedbackControlLaw, cross_apply, sq, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
    norm_num

/-- Source discrepancy witness with $m_Q = 1 > 0$, $g = 9.8 > 0$, $L = 2 \ne 1$,
$R_L = I_3 \in \mathrm{SO}(3)$, nonzero attachment point $r_j = [1, 0, 0]^T$, $q_j = e_3 \in S^2$,
and $\nu_j = [1, 0, 0]^T \perp q_j$ showing that under the cable dynamics Eq. (4) and feedback
control law Eq. (9), the closed-loop cable equation satisfies the repaired relation
$m_Q L \dot{\omega}_j = -q_j \times \nu_j$, whereas the printed Eq. (13)
$m_Q \dot{\omega}_j = -q_j \times \nu_j$ (omitting the cable length factor $L$) fails. -/
theorem errata_qdynred2_length_factor_counterexample :
    let mQ : ℝ := 1; let g : ℝ := 9.8; let L : ℝ := 2
    let dvL : Fin 3 → ℝ := 0; let RL : Matrix (Fin 3) (Fin 3) ℝ := 1
    let ΩL : Fin 3 → ℝ := 0; let dΩL : Fin 3 → ℝ := 0
    let rj : Fin 3 → ℝ := ![1, 0, 0]; let qj : Fin 3 → ℝ := e3Vec; let ωj : Fin 3 → ℝ := 0
    let μj : Fin 3 → ℝ := 0; let νj : Fin 3 → ℝ := ![1, 0, 0]
    let uj : Fin 3 → ℝ := feedbackControlLaw mQ g L dvL RL ΩL dΩL rj qj ωj μj νj
    let dωj : Fin 3 → ℝ := cableAngularAccelRHS mQ g L dvL RL ΩL dΩL rj qj uj
    0 < mQ ∧ 0 < g ∧ 0 < L ∧ RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      rj ≠ 0 ∧ qj ⬝ᵥ qj = 1 ∧ (qj ⬝ᵥ μj) • qj = μj ∧ qj ⬝ᵥ νj = 0 ∧
      ReducedCableDynamicsEq mQ g L dvL RL ΩL dΩL rj qj dωj uj ∧
      (mQ * L) • dωj = -(qj ⨯₃ νj) ∧
      mQ • dωj ≠ -(qj ⨯₃ νj) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, Submonoid.one_mem _, ?_,
    dotProduct_e3Vec_self, by simp, ?_, rfl, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · simp [dotProduct, Fin.sum_univ_three]
  · exact closedLoop_cableDynamics_eq (by norm_num) (by norm_num) (by simp) rfl rfl
  · intro hbad
    have h1 := congrFun hbad 1
    revert h1
    simp [cableAngularAccelRHS, feedbackControlLaw, cross_apply]

/-- Source discrepancy witness on a genuine 4-quadrotor system ($N = 4$, $m_Q = 1 > 0$,
$g = 9.8 > 0$, $L = 1 > 0$, $R_L = I_3 \in \mathrm{SO}(3)$, $\Omega_L = [0, 0, 1]^T$,
$\dot{\Omega}_L = 0$, distinct attachment points
$r_j \in \{[1, 1, 0]^T, [1, 2, 0]^T, [1, -1, 0]^T, [1, 3, 0]^T\}$, $q_j = [1, 0, 0]^T$,
$\mu_j = \nu_j = 0$) showing that under Eq. (9)'s feedback control law, the repaired
`loadAttitudeAuxVec` vanishes identically to $\frac{1}{m_Q} \mu_j = 0$, whereas the printed Eq. (8)
sign $+\hat{\Omega}_L^2 r_j$ yields $\Xi_j^{\mathrm{printed}} = [-2, 0, 0]^T \ne 0$ and a nonzero
net torque discrepancy $[0, 0, 10]^T \ne 0$ in Eq. (12). -/
theorem errata_Xi_sign_counterexample :
    let mQ : ℝ := 1; let g : ℝ := 9.8; let L : ℝ := 1
    let dvL : Fin 3 → ℝ := 0; let RL : Matrix (Fin 3) (Fin 3) ℝ := 1
    let ΩL : Fin 3 → ℝ := ![0, 0, 1]; let dΩL : Fin 3 → ℝ := 0
    let r : Fin 4 → Fin 3 → ℝ := ![![1, 1, 0], ![1, 2, 0], ![1, -1, 0], ![1, 3, 0]]
    let q : Fin 4 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let ω : Fin 4 → Fin 3 → ℝ := fun _ ↦ 0
    let μ : Fin 4 → Fin 3 → ℝ := fun _ ↦ 0; let ν : Fin 4 → Fin 3 → ℝ := fun _ ↦ 0
    let u : Fin 4 → Fin 3 → ℝ := fun j ↦
      feedbackControlLaw mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (μ j) (ν j)
    let Xi_printed : Fin 4 → Fin 3 → ℝ := fun j ↦
      cableParallelProjMat (q j) *ᵥ
        (RL *ᵥ (hatMat (r j) *ᵥ dΩL + (hatMat ΩL ^ 2) *ᵥ r j)) -
        cableParallelProjMat (q j) *ᵥ (dvL + g • e3Vec) -
        (L * (ω j ⬝ᵥ ω j)) • q j + (1 / mQ) • controlParallel (q j) (u j)
    0 < mQ ∧ 0 < g ∧ 0 < L ∧ RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Function.Injective r ∧
      (∀ j : Fin 4, q j ⬝ᵥ q j = 1) ∧ (∀ j : Fin 4, (q j ⬝ᵥ μ j) • q j = μ j) ∧
      (∀ j : Fin 4, q j ⬝ᵥ ν j = 0) ∧
      (∀ j : Fin 4,
        loadAttitudeAuxVec mQ g L dvL RL ΩL dΩL (r j) (q j) (ω j) (u j) = (1 / mQ) • μ j) ∧
      (∀ j : Fin 4, Xi_printed j ≠ (1 / mQ) • μ j) ∧
      ∑ j : Fin 4, mQ • (hatMat (r j) *ᵥ (RLᵀ *ᵥ Xi_printed j)) ≠
        ∑ j : Fin 4, hatMat (r j) *ᵥ (RLᵀ *ᵥ μ j) := by
  dsimp only
  have hq : ∀ _ : Fin 4, (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := fun _ ↦ by
    simp [dotProduct, Fin.sum_univ_three]
  refine ⟨by norm_num, by norm_num, by norm_num, Submonoid.one_mem _, ?_, hq,
    fun _ ↦ by simp, fun _ ↦ by simp,
    fun j ↦ loadAttitudeAuxVec_feedbackControlLaw (by norm_num) (hq j) (by simp) (by simp),
    fun j hbad ↦ ?_, fun hbad ↦ ?_⟩
  · intro i j hij
    have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp at h1; done) | (simp at h1; norm_num at h1)
  · have h0 := congrFun hbad 0
    revert h0
    fin_cases j <;>
      simp [controlParallel_def, feedbackControlLaw, hatMat_sq_mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.vecHead]
  · have h2 := congrFun hbad 2
    revert h2
    simp [controlParallel_def, feedbackControlLaw, hatMat_sq_mulVec, cross_apply,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.vecHead]
    norm_num

/-- Source discrepancy witness for Eq. (14) (`\label{Rjdynred2}`): the printed quadrotor attitude
kinematics $\dot{R}_j = R_j$ (omitting the skew-symmetric factor $\hat{\Omega}_j$ present in
Eq. (5) `\label{Rdynred}`) is incompatible with $R_j(s) \in \mathrm{SO}(3)$ for all
$s \in \mathbb{R}$, since differentiating $(R(s)^T R(s))_{00} = 1$ at $t_0$ yields $2 = 0$. -/
theorem errata_Rjdynred2_attitude_kinematics_counterexample
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ)
    (hSO3 : ∀ s : ℝ, R s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ¬ (∀ i k : Fin 3, HasDerivAt (fun s ↦ R s i k) (R t₀ i k) t₀) := by
  intro hderiv
  have hconst : ∀ s : ℝ, ∑ l : Fin 3, R s l 0 * R s l 0 = 1 := fun s ↦ by
    have hRtR : (R s)ᵀ * R s = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO3 s).1
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hRtR 0) 0
  have h1 : HasDerivAt (fun s ↦ ∑ l : Fin 3, R s l 0 * R s l 0) 0 t₀ :=
    (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)
  have h2 : HasDerivAt (fun s ↦ ∑ l : Fin 3, R s l 0 * R s l 0)
      (∑ l : Fin 3, (R t₀ l 0 * R t₀ l 0 + R t₀ l 0 * R t₀ l 0)) t₀ :=
    HasDerivAt.fun_sum fun l _ ↦ (hderiv l 0).mul (hderiv l 0)
  have huniq : ∑ l : Fin 3, (R t₀ l 0 * R t₀ l 0 + R t₀ l 0 * R t₀ l 0) = 0 := h2.unique h1
  rw [Finset.sum_add_distrib, hconst t₀] at huniq
  norm_num at huniq

/-- Arithmetic witness for the Section II / Remark 2 degrees-of-freedom and underactuation
discrepancy: $\dim Q = 6 + 2N + 3N = 5N + 6 \ne 5N + 1$ for all $N$, and for $N \ge 1$ the deficit
$\dim Q - 4N = N + 6 \ne 2N + 6$. -/
theorem errata_dof_count_witness (N : ℕ) :
    (loadDOF + cableDOF N + quadrotorAttitudeDOF N = 5 * N + 6 ∧ 5 * N + 6 ≠ 5 * N + 1) ∧
      (1 ≤ N → (5 * N + 6) - controlInputCount N = N + 6 ∧
        N + 6 ≠ underactuationDegrees N) := by
  dsimp [loadDOF, cableDOF, quadrotorAttitudeDOF, controlInputCount, underactuationDegrees]
  omega

end Papers.arxiv_2602_24260

end

end
