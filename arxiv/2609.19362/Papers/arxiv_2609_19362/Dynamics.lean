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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadrotor Dynamics, Pairwise Thrust Effectiveness, and Second-Order Safety

Formalizes the multi-quadrotor translational/rotational dynamics on $\mathbb{R}^3 \times
\mathbb{R}^3 \times SO(3) \times \mathbb{R}^3$, pairwise squared-distance safety barrier
$h_{ij}(x)$, second-order HOCBF decomposition $\varphi_{2,ij}$, thrust-effectiveness measure
$\gamma_{ij}^{\mathrm{th}}(x)$, and thrust singular set $\Sigma_{ij}^{\mathrm{th}}$ from
Section II-A of Omayra Yago Nieto and Leonardo Colombo, *"Feasibility and Singularity in
High-Order Safety-Critical Control for Quadrotor UAVs"* (`arXiv:2609.19362v1`).

## Main declarations

- `Vec3`, `Rot3`, `QuadrotorAgent`: rigid-body quadrotor state
  $x_i = (p_i, v_i, R_i, \Omega_i)$.
- `IsQuadrotorTraj`: trajectory predicate encoding Eqs. `\eqref{eq:quad_kin}`–`\eqref{eq:quad_rot}`
  on $[0, \infty)$ together with the standing positivity assumptions $m_i > 0$, $J_i \succ 0$,
  and $g_0 > 0$.
- `pairwiseBarrier`, `pairwiseSafeSet`, `thrustRow`, `thrustEffectiveness`, `thrustSingularSet`:
  Eq. `\eqref{eq:hij}` and Definition 2.1.
- `hasDerivWithinAt_pairwiseBarrier`, `secondOrderHOCBF_decomposition`,
  `abs_secondOrderResidual_le`, `secondOrderHOCBF_singular_independent_of_thrust`:
  Eqs. `\eqref{eq:pairwise_hocbf_uncertain}`–`\eqref{eq:Bij}`, residual bound
  $|\delta_{ij}^{(2)}| \le \rho_{ij}^{(2)}$, and characterization of relative-degree loss on
  $\Sigma_{ij}^{\mathrm{th}}$.

## Source correspondence

- `paper.tex`:
  - Eqs. `\eqref{eq:quad_kin}`, `\eqref{eq:quad_trans}`, `\eqref{eq:quad_rot}` (lines 331–340)
  - Eq. `\eqref{eq:hij}` (lines 366–373)
  - Eqs. `\eqref{eq:pairwise_hocbf_uncertain}`, `\eqref{eq:Bij}` (lines 392–398)
  - Definition 2.1 and singular-set characterization (lines 400–410)
-/

public section

namespace Papers.arxiv_2609_19362

open scoped InnerProductSpace Matrix

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the standard $\ell^2$ norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The special orthogonal group $SO(3)$ of $3 \times 3$ rotation matrices. -/
abbrev Rot3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Action of a rotation matrix $R \in SO(3)$ on a vector $v \in \mathbb{R}^3$. -/
def rotMulVec (R : Rot3) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 (R.1 *ᵥ v.ofLp)

theorem rotMulVec_def (R : Rot3) (v : Vec3) :
    rotMulVec R v = WithLp.toLp 2 (R.1 *ᵥ v.ofLp) := by rfl

@[simp]
theorem rotMulVec_apply (R : Rot3) (v : Vec3) (k : Fin 3) :
    rotMulVec R v k = (R.1 *ᵥ v.ofLp) k := by rfl

@[simp]
theorem rotMulVec_one (v : Vec3) : rotMulVec 1 v = v := by
  ext k; simp [rotMulVec_apply]

@[simp]
theorem rotMulVec_zero (R : Rot3) : rotMulVec R 0 = 0 := by
  ext k; simp

@[simp]
theorem rotMulVec_add (R : Rot3) (u v : Vec3) :
    rotMulVec R (u + v) = rotMulVec R u + rotMulVec R v := by
  ext k; simp [Matrix.mulVec_add]

@[simp]
theorem rotMulVec_sub (R : Rot3) (u v : Vec3) :
    rotMulVec R (u - v) = rotMulVec R u - rotMulVec R v := by
  ext k; simp [Matrix.mulVec_sub]

@[simp]
theorem rotMulVec_smul (R : Rot3) (c : ℝ) (v : Vec3) :
    rotMulVec R (c • v) = c • rotMulVec R v := by
  ext k; simp [Matrix.mulVec_smul]

/-- Transpose action $R^\top v$ for $R \in SO(3)$. -/
def rotTransposeMulVec (R : Rot3) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 (R.1ᵀ *ᵥ v.ofLp)

theorem rotTransposeMulVec_def (R : Rot3) (v : Vec3) :
    rotTransposeMulVec R v = WithLp.toLp 2 (R.1ᵀ *ᵥ v.ofLp) := by rfl

@[simp]
theorem rotTransposeMulVec_apply (R : Rot3) (v : Vec3) (k : Fin 3) :
    rotTransposeMulVec R v k = (R.1ᵀ *ᵥ v.ofLp) k := by rfl

@[simp]
theorem rotTransposeMulVec_rotMulVec (R : Rot3) (v : Vec3) :
    rotTransposeMulVec R (rotMulVec R v) = v := by
  have hmem : R.1 ∈ Matrix.unitaryGroup (Fin 3) ℝ := R.2.1
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
  ext k
  simp only [rotTransposeMulVec_apply, rotMulVec_def, Matrix.mulVec_mulVec, hmem,
    Matrix.one_mulVec]

@[simp]
theorem rotMulVec_rotTransposeMulVec (R : Rot3) (v : Vec3) :
    rotMulVec R (rotTransposeMulVec R v) = v := by
  have hmem : R.1 ∈ Matrix.unitaryGroup (Fin 3) ℝ := R.2.1
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hmem
  ext k
  simp only [rotMulVec_apply, rotTransposeMulVec_def, Matrix.mulVec_mulVec, hmem,
    Matrix.one_mulVec]

@[simp]
theorem inner_rotMulVec_left (R : Rot3) (u v : Vec3) :
    ⟪rotMulVec R u, v⟫_ℝ = ⟪u, rotTransposeMulVec R v⟫_ℝ := by
  simp only [PiLp.inner_apply, rotMulVec_apply, rotTransposeMulVec_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

theorem inner_rotMulVec_rotMulVec (R : Rot3) (u v : Vec3) :
    ⟪rotMulVec R u, rotMulVec R v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_rotMulVec_left, rotTransposeMulVec_rotMulVec]

@[simp]
theorem norm_rotMulVec (R : Rot3) (v : Vec3) :
    ‖rotMulVec R v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_rotMulVec_rotMulVec]

@[simp]
theorem norm_rotTransposeMulVec (R : Rot3) (v : Vec3) :
    ‖rotTransposeMulVec R v‖ = ‖v‖ := by
  calc ‖rotTransposeMulVec R v‖
      = ‖rotMulVec R (rotTransposeMulVec R v)‖ := (norm_rotMulVec R _).symm
    _ = ‖v‖ := by rw [rotMulVec_rotTransposeMulVec]

/-- Skew-symmetric hat matrix $\widehat{a} \in \mathbb{R}^{3 \times 3}$ satisfying
$\widehat{a}\,b = a \times b$. -/
def hat (a : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ a.ofLp

theorem hat_def (a : Vec3) : hat a = TauCeti.crossProductMatrix ℝ a.ofLp := by rfl

theorem hat_apply (a : Vec3) :
    hat a = !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0] := by
  rw [hat_def, TauCeti.crossProductMatrix_apply]

@[simp]
theorem hat_zero : hat 0 = 0 := by
  rw [hat_def, show (0 : Vec3).ofLp = 0 from rfl, map_zero]

/-- Cross product $a \times b \in \mathbb{R}^3$. -/
def cross3 (a b : Vec3) : Vec3 :=
  WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)

theorem cross3_def (a b : Vec3) : cross3 a b = WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) := by rfl

@[simp]
theorem cross3_zero_left (b : Vec3) : cross3 0 b = 0 := by
  ext k; simp [cross3_def]

@[simp]
theorem cross3_zero_right (a : Vec3) : cross3 a 0 = 0 := by
  ext k; simp [cross3_def]

theorem hat_mulVec_eq_cross3 (a b : Vec3) :
    WithLp.toLp 2 (hat a *ᵥ b.ofLp) = cross3 a b := by
  ext k
  change (TauCeti.crossProductMatrix ℝ a.ofLp *ᵥ b.ofLp) k = (a.ofLp ⨯₃ b.ofLp) k
  rw [TauCeti.crossProductMatrix_mulVec]

theorem transpose_hat (a : Vec3) : (hat a)ᵀ = -hat a :=
  TauCeti.transpose_crossProductMatrix a.ofLp

/-- Unit body-vertical vector $e_3 = (0, 0, 1)^\top \in \mathbb{R}^3$. -/
def e3 : Vec3 :=
  WithLp.toLp 2 (Pi.single 2 (1 : ℝ))

theorem e3_def : e3 = WithLp.toLp 2 (Pi.single 2 (1 : ℝ)) := by rfl

@[simp]
theorem e3_apply (k : Fin 3) : e3 k = if k = 2 then 1 else 0 := by
  simp [e3]

/-- Gravity vector $g = -g_0 e_3 \in \mathbb{R}^3$. -/
def gravityVec (g₀ : ℝ) : Vec3 :=
  (-g₀) • e3

theorem gravityVec_def (g₀ : ℝ) : gravityVec g₀ = (-g₀) • e3 := by rfl

@[simp]
theorem gravityVec_apply (g₀ : ℝ) (k : Fin 3) :
    gravityVec g₀ k = if k = 2 then -g₀ else 0 := by
  simp [gravityVec_def]
  split_ifs <;> ring

/-- Rigid-body quadrotor agent state $x_i = (p_i, v_i, R_i, \Omega_i)$. -/
@[ext]
structure QuadrotorAgent where
  /-- Inertial position $p_i \in \mathbb{R}^3$. -/
  p : Vec3
  /-- Inertial velocity $v_i \in \mathbb{R}^3$. -/
  v : Vec3
  /-- Body-to-inertial attitude rotation $R_i \in SO(3)$. -/
  R : Rot3
  /-- Body angular velocity $\Omega_i \in \mathbb{R}^3$. -/
  Ω : Vec3

/-- Body thrust unit direction $\zeta_i = R_i e_3 \in \mathbb{R}^3$. -/
def thrustDir (R : Rot3) : Vec3 :=
  rotMulVec R e3

theorem thrustDir_def (R : Rot3) : thrustDir R = rotMulVec R e3 := by rfl

@[simp]
theorem thrustDir_apply (R : Rot3) (k : Fin 3) : thrustDir R k = R.1 k 2 := by
  simp only [thrustDir_def, rotMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    e3_apply]
  norm_num

@[simp]
theorem norm_thrustDir (R : Rot3) : ‖thrustDir R‖ = 1 := by
  rw [thrustDir_def, norm_rotMulVec, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [e3_apply]

/-- Relative position $p_{ij} = p_i - p_j$. -/
def relPos {N : ℕ} (x : Fin N → QuadrotorAgent) (i j : Fin N) : Vec3 :=
  (x i).p - (x j).p

theorem relPos_def {N : ℕ} (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    relPos x i j = (x i).p - (x j).p := by rfl

@[simp]
theorem relPos_apply {N : ℕ} (x : Fin N → QuadrotorAgent) (i j : Fin N) (k : Fin 3) :
    relPos x i j k = (x i).p k - (x j).p k := by rfl

/-- Relative velocity $v_{ij} = v_i - v_j$. -/
def relVel {N : ℕ} (x : Fin N → QuadrotorAgent) (i j : Fin N) : Vec3 :=
  (x i).v - (x j).v

theorem relVel_def {N : ℕ} (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    relVel x i j = (x i).v - (x j).v := by rfl

@[simp]
theorem relVel_apply {N : ℕ} (x : Fin N → QuadrotorAgent) (i j : Fin N) (k : Fin 3) :
    relVel x i j k = (x i).v k - (x j).v k := by rfl

/-- Pairwise squared-distance safety barrier $h_{ij}(x) = \|p_i - p_j\|^2 - d_{\min}^2$. -/
noncomputable def pairwiseBarrier {N : ℕ} (dMin : ℝ)
    (x : Fin N → QuadrotorAgent) (i j : Fin N) : ℝ :=
  ‖relPos x i j‖ ^ 2 - dMin ^ 2

theorem pairwiseBarrier_def {N : ℕ} (dMin : ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    pairwiseBarrier dMin x i j = ‖relPos x i j‖ ^ 2 - dMin ^ 2 := by rfl

/-- Pairwise safe set $\mathcal{C}_{ij} = \{x : h_{ij}(x) \ge 0\}$. -/
def pairwiseSafeSet (N : ℕ) (dMin : ℝ) (i j : Fin N) : Set (Fin N → QuadrotorAgent) :=
  {x | 0 ≤ pairwiseBarrier dMin x i j}

theorem pairwiseSafeSet_def (N : ℕ) (dMin : ℝ) (i j : Fin N) :
    pairwiseSafeSet N dMin i j = {x | 0 ≤ pairwiseBarrier dMin x i j} := by rfl

@[simp]
theorem mem_pairwiseSafeSet_iff {N : ℕ} {dMin : ℝ} {x : Fin N → QuadrotorAgent} {i j : Fin N} :
    x ∈ pairwiseSafeSet N dMin i j ↔ 0 ≤ pairwiseBarrier dMin x i j := Iff.rfl

theorem dist_ge_of_mem_pairwiseSafeSet {N : ℕ} {dMin : ℝ}
    {x : Fin N → QuadrotorAgent} {i j : Fin N} (hx : x ∈ pairwiseSafeSet N dMin i j) :
    dMin ≤ ‖relPos x i j‖ := by
  have hsq : dMin ^ 2 ≤ ‖relPos x i j‖ ^ 2 := sub_nonneg.mp (mem_pairwiseSafeSet_iff.mp hx)
  nlinarith [norm_nonneg (relPos x i j)]

/-- Pairwise relative-thrust coefficient row
$B_{ij}(x) = 2 \left[\frac{p_{ij}^\top R_i e_3}{m_i}, -\frac{p_{ij}^\top R_j e_3}{m_j}\right]
\in \mathbb{R}^2$. -/
noncomputable def thrustRow {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent)
    (i j : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * ⟪relPos x i j, thrustDir (x i).R⟫_ℝ / m i,
    -(2 * ⟪relPos x i j, thrustDir (x j).R⟫_ℝ / m j)]

theorem thrustRow_def {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    thrustRow m x i j =
      WithLp.toLp 2 ![2 * ⟪relPos x i j, thrustDir (x i).R⟫_ℝ / m i,
        -(2 * ⟪relPos x i j, thrustDir (x j).R⟫_ℝ / m j)] := by rfl

@[simp]
theorem thrustRow_zero {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    thrustRow m x i j 0 = 2 * ⟪relPos x i j, thrustDir (x i).R⟫_ℝ / m i := by rfl

@[simp]
theorem thrustRow_one {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    thrustRow m x i j 1 = -(2 * ⟪relPos x i j, thrustDir (x j).R⟫_ℝ / m j) := by rfl

/-- Pairwise thrust-effectiveness measure $\gamma_{ij}^{\mathrm{th}}(x) = \|B_{ij}(x)\|$
(Definition 2.1). -/
noncomputable def thrustEffectiveness {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent)
    (i j : Fin N) : ℝ :=
  ‖thrustRow m x i j‖

theorem thrustEffectiveness_def {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent)
    (i j : Fin N) :
    thrustEffectiveness m x i j = ‖thrustRow m x i j‖ := by rfl

/-- Pairwise thrust singular set $\Sigma_{ij}^{\mathrm{th}} = \{x : B_{ij}(x) = 0\}$
(Definition 2.1). -/
def thrustSingularSet {N : ℕ} (m : Fin N → ℝ) (i j : Fin N) : Set (Fin N → QuadrotorAgent) :=
  {x | thrustRow m x i j = 0}

theorem thrustSingularSet_def {N : ℕ} (m : Fin N → ℝ) (i j : Fin N) :
    thrustSingularSet m i j = {x | thrustRow m x i j = 0} := by rfl

theorem mem_thrustSingularSet_iff {N : ℕ} {m : Fin N → ℝ} {i j : Fin N}
    (hmi : m i ≠ 0) (hmj : m j ≠ 0) (x : Fin N → QuadrotorAgent) :
    x ∈ thrustSingularSet m i j ↔
      ⟪relPos x i j, thrustDir (x i).R⟫_ℝ = 0 ∧ ⟪relPos x i j, thrustDir (x j).R⟫_ℝ = 0 := by
  simp only [thrustSingularSet_def, Set.mem_ofPred_eq, PiLp.ext_iff, Fin.forall_fin_two,
    thrustRow_zero, thrustRow_one, PiLp.zero_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · have h0' : 2 * ⟪relPos x i j, thrustDir (x i).R⟫_ℝ = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hmi
      linarith
    · have h1' : 2 * ⟪relPos x i j, thrustDir (x j).R⟫_ℝ = 0 :=
        (div_eq_zero_iff.mp (neg_eq_zero.mp h1)).resolve_right hmj
      linarith
  · rintro ⟨h0, h1⟩
    simp [h0, h1]

theorem thrustEffectiveness_eq_zero_iff {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent)
    (i j : Fin N) :
    thrustEffectiveness m x i j = 0 ↔ x ∈ thrustSingularSet m i j :=
  norm_eq_zero

theorem secondOrderHOCBF_thrustRow_ne_zero_iff {N : ℕ} (m : Fin N → ℝ)
    (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    thrustRow m x i j ≠ 0 ↔ x ∉ thrustSingularSet m i j :=
  Iff.rfl

theorem secondOrderHOCBF_singular_independent_of_thrust {N : ℕ} {m : Fin N → ℝ}
    {x : Fin N → QuadrotorAgent} {i j : Fin N}
    (hsing : x ∈ thrustSingularSet m i j) (fi fj : ℝ) :
    thrustRow m x i j 0 * fi + thrustRow m x i j 1 * fj = 0 := by
  have hrow : thrustRow m x i j = 0 := hsing
  simp [hrow]

/-- Smooth trajectory of $N$ quadrotors satisfying Eqs. `\eqref{eq:quad_kin}`–`\eqref{eq:quad_rot}`
on $[0, \infty)$ under positive masses $m_i > 0$, positive-definite inertia tensors $J_i \succ 0$,
positive gravitational constant $g_0 > 0$, thrust inputs $f_i(t)$, torque inputs $\tau_i(t)$,
translational disturbances $\Delta_{f,i}(p_i, v_i)$, and rotational disturbances
$\Delta_{\tau,i}(x_i)$. -/
structure IsQuadrotorTraj {N : ℕ} (m : Fin N → ℝ) (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (g₀ : ℝ) (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (f : ℝ → Fin N → ℝ) (τ : ℝ → Fin N → Vec3) (x : ℝ → Fin N → QuadrotorAgent) : Prop where
  /-- Positive vehicle masses $m_i > 0$. -/
  mass_pos : ∀ i, 0 < m i
  /-- Symmetric positive-definite inertia matrices $J_i \succ 0$. -/
  inertia_posDef : ∀ i, (J i).PosDef
  /-- Positive gravitational acceleration $g_0 > 0$. -/
  gravity_pos : 0 < g₀
  /-- Position kinematics $\dot{p}_i = v_i$. -/
  deriv_p : ∀ i t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ (x s i).p) (x t i).v (Set.Ici 0) t
  /-- Attitude kinematics $\dot{R}_i = R_i \widehat{\Omega}_i$. -/
  deriv_R : ∀ i t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ (x s i).R.1) ((x t i).R.1 * hat (x t i).Ω) (Set.Ici 0) t
  /-- Translational dynamics
  $m_i \dot{v}_i = f_i R_i e_3 + m_i g + \Delta_{f,i}(p_i, v_i)$. -/
  deriv_v : ∀ i t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ (x s i).v)
      ((f t i / m i) • thrustDir (x t i).R + gravityVec g₀ +
        (1 / m i) • Δf i (x t i).p (x t i).v)
      (Set.Ici 0) t
  /-- Rotational dynamics
  $J_i \dot{\Omega}_i + \Omega_i \times J_i \Omega_i = \tau_i + \Delta_{\tau,i}(x_i)$. -/
  deriv_Ω : ∀ i t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ (x s i).Ω)
      (WithLp.toLp 2 ((J i)⁻¹ *ᵥ ((τ t i + Δτ i (x t i) -
        cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp))).ofLp)))
      (Set.Ici 0) t

theorem IsQuadrotorTraj.smul_deriv_v_eq {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {f : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {x : ℝ → Fin N → QuadrotorAgent}
    (htraj : IsQuadrotorTraj m J g₀ Δf Δτ f τ x) (i : Fin N) (t : ℝ) :
    m i • ((f t i / m i) • thrustDir (x t i).R + gravityVec g₀ +
        (1 / m i) • Δf i (x t i).p (x t i).v) =
      f t i • thrustDir (x t i).R + m i • gravityVec g₀ + Δf i (x t i).p (x t i).v := by
  have hmi : m i ≠ 0 := (htraj.mass_pos i).ne'
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hmi, one_smul]

theorem IsQuadrotorTraj.mulVec_deriv_Ω_eq {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {f : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {x : ℝ → Fin N → QuadrotorAgent}
    (htraj : IsQuadrotorTraj m J g₀ Δf Δτ f τ x) (i : Fin N) (t : ℝ) :
    let ΩDot := WithLp.toLp 2 ((J i)⁻¹ *ᵥ ((τ t i + Δτ i (x t i) -
      cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp))).ofLp))
    WithLp.toLp 2 (J i *ᵥ ΩDot.ofLp) +
        cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp)) =
      τ t i + Δτ i (x t i) := by
  have : Invertible (J i) := (htraj.inertia_posDef i).isUnit.invertible
  ext k
  simp only [PiLp.add_apply]
  have hmul : (J i *ᵥ ((J i)⁻¹ *ᵥ ((τ t i + Δτ i (x t i) -
      cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp))).ofLp))) k =
      ((τ t i + Δτ i (x t i) -
        cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp))).ofLp) k := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible (J i), Matrix.one_mulVec]
  change (J i *ᵥ ((J i)⁻¹ *ᵥ ((τ t i + Δτ i (x t i) -
      cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp))).ofLp))) k +
      cross3 (x t i).Ω (WithLp.toLp 2 (J i *ᵥ (x t i).Ω.ofLp)) k =
    (τ t i + Δτ i (x t i)) k
  rw [hmul]
  simp [sub_add_cancel]

/-- First time derivative of the pairwise safety barrier along any quadrotor trajectory:
$\dot{h}_{ij}(t) = 2 \langle p_{ij}(t), v_{ij}(t) \rangle$ (`paper.tex:392`). -/
theorem hasDerivWithinAt_pairwiseBarrier {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {f : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {x : ℝ → Fin N → QuadrotorAgent}
    (htraj : IsQuadrotorTraj m J g₀ Δf Δτ f τ x) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ pairwiseBarrier dMin (x s) i j)
      (2 * ⟪relPos (x t) i j, relVel (x t) i j⟫_ℝ) (Set.Ici 0) t := by
  have hpij : HasDerivWithinAt (fun s ↦ relPos (x s) i j) (relVel (x t) i j) (Set.Ici 0) t :=
    (htraj.deriv_p i t ht).sub (htraj.deriv_p j t ht)
  have hnorm : HasDerivWithinAt (fun s ↦ ⟪relPos (x s) i j, relPos (x s) i j⟫_ℝ)
      (⟪relPos (x t) i j, relVel (x t) i j⟫_ℝ + ⟪relVel (x t) i j, relPos (x t) i j⟫_ℝ)
      (Set.Ici 0) t := hpij.inner ℝ hpij
  have heq : (fun s ↦ pairwiseBarrier dMin (x s) i j) =
      fun s ↦ ⟪relPos (x s) i j, relPos (x s) i j⟫_ℝ - dMin ^ 2 := by
    ext s; simp [pairwiseBarrier_def]
  rw [heq]
  refine (hnorm.sub_const (dMin ^ 2)).congr_deriv ?_
  rw [real_inner_comm (relVel (x t) i j)]; ring

/-- First-order HOCBF
$\varphi_{1,ij}(x) = 2 \langle p_{ij}, v_{ij} \rangle + \alpha_1(h_{ij}(x))$. -/
noncomputable def hocbfPhi1 {N : ℕ} (dMin : ℝ) (α₁ : ℝ → ℝ)
    (x : Fin N → QuadrotorAgent) (i j : Fin N) : ℝ :=
  2 * ⟪relPos x i j, relVel x i j⟫_ℝ + α₁ (pairwiseBarrier dMin x i j)

theorem hocbfPhi1_def {N : ℕ} (dMin : ℝ) (α₁ : ℝ → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    hocbfPhi1 dMin α₁ x i j =
      2 * ⟪relPos x i j, relVel x i j⟫_ℝ + α₁ (pairwiseBarrier dMin x i j) := by rfl

/-- Known/estimated second-order drift term $\widehat{c}_{ij}(x)$ in Eq. `(5)`. -/
noncomputable def secondOrderKnownDrift {N : ℕ} (m : Fin N → ℝ) (dMin : ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (μf : Fin N → Vec3 → Vec3 → Vec3)
    (x : Fin N → QuadrotorAgent) (i j : Fin N) : ℝ :=
  2 * ‖relVel x i j‖ ^ 2 +
    2 * ⟪relPos x i j, (1 / m i) • μf i (x i).p (x i).v -
      (1 / m j) • μf j (x j).p (x j).v⟫_ℝ +
    α₁' (pairwiseBarrier dMin x i j) * (2 * ⟪relPos x i j, relVel x i j⟫_ℝ) +
    α₂ (hocbfPhi1 dMin α₁ x i j)

theorem secondOrderKnownDrift_def {N : ℕ} (m : Fin N → ℝ) (dMin : ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (μf : Fin N → Vec3 → Vec3 → Vec3)
    (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    secondOrderKnownDrift m dMin α₁ α₁' α₂ μf x i j =
      2 * ‖relVel x i j‖ ^ 2 +
        2 * ⟪relPos x i j, (1 / m i) • μf i (x i).p (x i).v -
          (1 / m j) • μf j (x j).p (x j).v⟫_ℝ +
        α₁' (pairwiseBarrier dMin x i j) * (2 * ⟪relPos x i j, relVel x i j⟫_ℝ) +
        α₂ (hocbfPhi1 dMin α₁ x i j) := by rfl

/-- Second-order force-estimation residual $\delta_{ij}^{(2)}(x)$ in Eq. `(5)`. -/
noncomputable def secondOrderResidual {N : ℕ} (m : Fin N → ℝ)
    (df : Fin N → Vec3 → Vec3 → Vec3) (x : Fin N → QuadrotorAgent) (i j : Fin N) : ℝ :=
  2 * ⟪relPos x i j, (1 / m i) • df i (x i).p (x i).v -
    (1 / m j) • df j (x j).p (x j).v⟫_ℝ

theorem secondOrderResidual_def {N : ℕ} (m : Fin N → ℝ)
    (df : Fin N → Vec3 → Vec3 → Vec3) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    secondOrderResidual m df x i j =
      2 * ⟪relPos x i j, (1 / m i) • df i (x i).p (x i).v -
        (1 / m j) • df j (x j).p (x j).v⟫_ℝ := by rfl

/-- Second-order residual envelope $\rho_{ij}^{(2)}(x)$ in Section II-A. -/
noncomputable def secondOrderResidualBound {N : ℕ} (m : Fin N → ℝ)
    (dBar : Fin N → Vec3 → Vec3 → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) : ℝ :=
  2 * ‖relPos x i j‖ * (dBar i (x i).p (x i).v / m i + dBar j (x j).p (x j).v / m j)

theorem secondOrderResidualBound_def {N : ℕ} (m : Fin N → ℝ)
    (dBar : Fin N → Vec3 → Vec3 → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    secondOrderResidualBound m dBar x i j =
      2 * ‖relPos x i j‖ * (dBar i (x i).p (x i).v / m i + dBar j (x j).p (x j).v / m j) := by
  rfl

/-- Second-order HOCBF decomposition (Eq. `\eqref{eq:pairwise_hocbf_uncertain}`): along any
quadrotor trajectory,
$\dot{\varphi}_{1,ij} + \alpha_2(\varphi_{1,ij}) =
\widehat{c}_{ij}(x) + B_{ij}(x) f_{ij} + \delta_{ij}^{(2)}(x)$. -/
theorem secondOrderHOCBF_decomposition {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf μf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {f : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {x : ℝ → Fin N → QuadrotorAgent}
    {α₁ α₁' α₂ : ℝ → ℝ}
    (htraj : IsQuadrotorTraj m J g₀ Δf Δτ f τ x)
    (hα₁ : ∀ s, HasDerivAt α₁ (α₁' s) s) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ hocbfPhi1 dMin α₁ (x s) i j)
      (secondOrderKnownDrift m dMin α₁ α₁' α₂ μf (x t) i j +
        (thrustRow m (x t) i j 0 * f t i + thrustRow m (x t) i j 1 * f t j) +
        secondOrderResidual m (fun k p v ↦ Δf k p v - μf k p v) (x t) i j -
        α₂ (hocbfPhi1 dMin α₁ (x t) i j))
      (Set.Ici 0) t := by
  have hpij : HasDerivWithinAt (fun s ↦ relPos (x s) i j) (relVel (x t) i j) (Set.Ici 0) t :=
    (htraj.deriv_p i t ht).sub (htraj.deriv_p j t ht)
  have hvij : HasDerivWithinAt (fun s ↦ relVel (x s) i j)
      (((f t i / m i) • thrustDir (x t i).R + gravityVec g₀ +
          (1 / m i) • Δf i (x t i).p (x t i).v) -
        ((f t j / m j) • thrustDir (x t j).R + gravityVec g₀ +
          (1 / m j) • Δf j (x t j).p (x t j).v))
      (Set.Ici 0) t :=
    (htraj.deriv_v i t ht).sub (htraj.deriv_v j t ht)
  have hinner_pv : HasDerivWithinAt (fun s ↦ ⟪relPos (x s) i j, relVel (x s) i j⟫_ℝ)
      (⟪relVel (x t) i j, relVel (x t) i j⟫_ℝ +
        ⟪relPos (x t) i j,
          ((f t i / m i) • thrustDir (x t i).R + gravityVec g₀ +
              (1 / m i) • Δf i (x t i).p (x t i).v) -
            ((f t j / m j) • thrustDir (x t j).R + gravityVec g₀ +
              (1 / m j) • Δf j (x t j).p (x t j).v)⟫_ℝ)
      (Set.Ici 0) t :=
    (hpij.inner ℝ hvij).congr_deriv (by rw [add_comm])
  have hhij := hasDerivWithinAt_pairwiseBarrier (dMin := dMin) htraj i j ht
  have hα₁_comp : HasDerivWithinAt (fun s ↦ α₁ (pairwiseBarrier dMin (x s) i j))
      (α₁' (pairwiseBarrier dMin (x t) i j) * (2 * ⟪relPos (x t) i j, relVel (x t) i j⟫_ℝ))
      (Set.Ici 0) t :=
    (hα₁ _).comp_hasDerivWithinAt t hhij
  have hphi_eq : (fun s ↦ hocbfPhi1 dMin α₁ (x s) i j) =
      fun s ↦ 2 * ⟪relPos (x s) i j, relVel (x s) i j⟫_ℝ +
        α₁ (pairwiseBarrier dMin (x s) i j) := by
    ext s; rfl
  rw [hphi_eq]
  refine ((hinner_pv.const_mul 2).add hα₁_comp).congr_deriv ?_
  set ui := (1 / m i) • μf i (x t i).p (x t i).v - (1 / m j) • μf j (x t j).p (x t j).v
  set di := (1 / m i) • (Δf i (x t i).p (x t i).v - μf i (x t i).p (x t i).v) -
    (1 / m j) • (Δf j (x t j).p (x t j).v - μf j (x t j).p (x t j).v)
  have hsplit : ((f t i / m i) • thrustDir (x t i).R + gravityVec g₀ +
      (1 / m i) • Δf i (x t i).p (x t i).v) -
    ((f t j / m j) • thrustDir (x t j).R + gravityVec g₀ +
      (1 / m j) • Δf j (x t j).p (x t j).v) =
      ((f t i / m i) • thrustDir (x t i).R - (f t j / m j) • thrustDir (x t j).R) + ui + di := by
    simp only [ui, di, smul_sub]; abel
  rw [hsplit, inner_add_right, inner_add_right, inner_sub_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [secondOrderKnownDrift_def, thrustRow_zero, thrustRow_one, secondOrderResidual_def,
    ui, di]
  ring

/-- Second-order residual bound $|\delta_{ij}^{(2)}(x)| \le \rho_{ij}^{(2)}(x)$ whenever
$\|d_{f,k}(p_k, v_k)\| \le \bar{\Delta}_k(p_k, v_k)$ and $m_k > 0$. -/
theorem abs_secondOrderResidual_le {N : ℕ} {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {df : Fin N → Vec3 → Vec3 → Vec3} {dBar : Fin N → Vec3 → Vec3 → ℝ}
    (hdf : ∀ k p v, ‖df k p v‖ ≤ dBar k p v)
    (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    |secondOrderResidual m df x i j| ≤ secondOrderResidualBound m dBar x i j := by
  rw [secondOrderResidual_def, secondOrderResidualBound_def]
  have hcs : |⟪relPos x i j, (1 / m i) • df i (x i).p (x i).v -
      (1 / m j) • df j (x j).p (x j).v⟫_ℝ| ≤
      ‖relPos x i j‖ * ‖(1 / m i) • df i (x i).p (x i).v -
        (1 / m j) • df j (x j).p (x j).v‖ :=
    abs_real_inner_le_norm _ _
  have hmi_pos : 0 ≤ 1 / m i := one_div_nonneg.mpr (hm i).le
  have hmj_pos : 0 ≤ 1 / m j := one_div_nonneg.mpr (hm j).le
  have htri : ‖(1 / m i) • df i (x i).p (x i).v - (1 / m j) • df j (x j).p (x j).v‖ ≤
      dBar i (x i).p (x i).v / m i + dBar j (x j).p (x j).v / m j := by
    calc ‖(1 / m i) • df i (x i).p (x i).v - (1 / m j) • df j (x j).p (x j).v‖
        ≤ ‖(1 / m i) • df i (x i).p (x i).v‖ + ‖(1 / m j) • df j (x j).p (x j).v‖ :=
          norm_sub_le _ _
      _ = (1 / m i) * ‖df i (x i).p (x i).v‖ + (1 / m j) * ‖df j (x j).p (x j).v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hmi_pos, Real.norm_of_nonneg hmj_pos]
      _ ≤ (1 / m i) * dBar i (x i).p (x i).v + (1 / m j) * dBar j (x j).p (x j).v :=
          add_le_add (mul_le_mul_of_nonneg_left (hdf i _ _) hmi_pos)
            (mul_le_mul_of_nonneg_left (hdf j _ _) hmj_pos)
      _ = dBar i (x i).p (x i).v / m i + dBar j (x j).p (x j).v / m j := by ring
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp : 0 ≤ 2 * ‖relPos x i j‖ := by positivity
  nlinarith

end Papers.arxiv_2609_19362
