module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   Juan Giribet, Efstratios Stratoglou, "Virtual Constraint for a Quadrotor UAV Enforcing a
   Body-Axis Pointing Direction", arXiv:2602.24268 (v1), https://arxiv.org/abs/2602.24268.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kinematics on $\mathrm{SE}(3)$, Body-Frame Axes, and Radial Unit-Vector Derivatives

Foundational kinematic structures and differential identities on $\mathrm{SE}(3) =
\mathrm{SO}(3) \times \mathbb{R}^3$ for a rigid-body quadrotor UAV, built directly on Mathlib's
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `EuclideanSpace ℝ (Fin 3)`, `TauCeti.crossProductMatrix`,
and `PaperLib.Dynamics.RigidBody.FrameMotion`.

## Main declarations

- **Canonical carriers**: `Papers.arxiv_2602_24268.SO3`, `Papers.arxiv_2602_24268.SE3`,
  `Papers.arxiv_2602_24268.Se3Vec`, `Papers.arxiv_2602_24268.stdBasis`,
  `Papers.arxiv_2602_24268.bodyAxis`, `Papers.arxiv_2602_24268.radialDist`,
  `Papers.arxiv_2602_24268.unitRadial`.
- **Body-frame orthonormal basis API**: `Papers.arxiv_2602_24268.bodyAxis_dotProduct_bodyAxis`,
  `Papers.arxiv_2602_24268.bodyAxis_cross_zero_one`,
  `Papers.arxiv_2602_24268.bodyAxis_cross_one_two`,
  `Papers.arxiv_2602_24268.bodyAxis_cross_two_zero`,
  `Papers.arxiv_2602_24268.bodyAxis_expansion`,
  `Papers.arxiv_2602_24268.sub_proj_bodyAxis_zero`,
  `Papers.arxiv_2602_24268.dotProduct_self_eq_sum_bodyAxis_sq`.
- **Left-trivialized curves & derivatives**: `Papers.arxiv_2602_24268.IsLeftTrivializedCurveOn`,
  `Papers.arxiv_2602_24268.IsLeftTrivializedCurve`,
  `Papers.arxiv_2602_24268.hasDerivAt_bodyAxis`,
  `Papers.arxiv_2602_24268.hasDerivAt_bodyAxis_zero`,
  `Papers.arxiv_2602_24268.hasDerivAt_radialDist`,
  `Papers.arxiv_2602_24268.hasDerivAt_unitRadial`.
- **Counterexample check**: `Papers.arxiv_2602_24268.not_hasDerivAt_bodyAxis_eq_cross_bodyVel`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Sections II & III-A):
- Left-trivialized velocity $(\dot R, \dot p) = (R\widehat\Omega, v)$ and body axes $b_i = R e_i$.
- Radial distance $\rho = \|p\|$, unit radial vector $\hat p = p/\rho$, and
  $\dot{\hat p} = \rho^{-1}(I - \hat p\hat p^\top)v$.
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Canonical $\mathrm{SE}(3)$ carriers and body-frame basis -/

section Carriers

/-- The 3D special orthogonal group $\mathrm{SO}(3)$ as a subgroup of $3 \times 3$ real matrices. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The configuration manifold $\mathrm{SE}(3) = \mathrm{SO}(3) \times \mathbb{R}^3$. -/
abbrev SE3 : Type := SO3 × (Fin 3 → ℝ)

/-- Left-trivialized body velocity $\xi = (\Omega, v) \in \mathfrak{se}(3) \simeq
\mathbb{R}^3 \times \mathbb{R}^3$, where $\Omega$ is body angular velocity and $v$ is spatial
linear velocity. -/
abbrev Se3Vec : Type := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- The `i`-th standard Euclidean basis vector $e_i \in \mathbb{R}^3$ (`i : Fin 3`, corresponding
to $e_1, e_2, e_3$ in 1-based notation). -/
def stdBasis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- Definitional unfolding of `stdBasis`. -/
theorem stdBasis_def (i : Fin 3) : stdBasis i = Pi.single i 1 := rfl

/-- Coordinate evaluation of `stdBasis`. -/
@[simp, grind =]
theorem stdBasis_apply (i j : Fin 3) : stdBasis i j = if j = i then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- Orthonormality of the standard basis vectors $e_i \cdot e_j = \delta_{ij}$. -/
theorem stdBasis_dotProduct (i j : Fin 3) :
    stdBasis i ⬝ᵥ stdBasis j = if i = j then 1 else 0 := by
  simp only [stdBasis_def, dotProduct, Pi.single_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Action of a matrix on `stdBasis i` extracts its `i`-th column. -/
@[simp]
theorem mulVec_stdBasis (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    M *ᵥ stdBasis i = M.col i := by
  simp [stdBasis_def]

/-- Dot product with `stdBasis i` extracts the `i`-th coordinate. -/
@[simp, grind =]
theorem stdBasis_dotProduct_vec (i : Fin 3) (w : Fin 3 → ℝ) :
    stdBasis i ⬝ᵥ w = w i := by
  simp [stdBasis_def]

/-- Dot product on the right with `stdBasis i` extracts the `i`-th coordinate. -/
@[simp, grind =]
theorem vec_dotProduct_stdBasis (w : Fin 3 → ℝ) (i : Fin 3) :
    w ⬝ᵥ stdBasis i = w i := by
  rw [dotProduct_comm, stdBasis_dotProduct_vec]

/-- Cross products of standard basis vectors: $e_0 \times e_1 = e_2$. -/
@[simp]
theorem stdBasis_cross_zero_one : stdBasis 0 ⨯₃ stdBasis 1 = stdBasis 2 := by
  ext k; fin_cases k <;> simp

/-- Cross products of standard basis vectors: $e_1 \times e_2 = e_0$. -/
@[simp]
theorem stdBasis_cross_one_two : stdBasis 1 ⨯₃ stdBasis 2 = stdBasis 0 := by
  ext k; fin_cases k <;> simp

/-- Cross products of standard basis vectors: $e_2 \times e_0 = e_1$. -/
@[simp]
theorem stdBasis_cross_two_zero : stdBasis 2 ⨯₃ stdBasis 0 = stdBasis 1 := by
  ext k; fin_cases k <;> simp

/-- The `i`-th body-fixed axis $b_i := R e_i \in \mathbb{R}^3$ attached to $R \in \mathrm{SO}(3)$.
-/
def bodyAxis (R : SO3) (i : Fin 3) : Fin 3 → ℝ := R.1 *ᵥ stdBasis i

/-- Definitional unfolding of `bodyAxis`. -/
theorem bodyAxis_def (R : SO3) (i : Fin 3) : bodyAxis R i = R.1 *ᵥ stdBasis i := rfl

/-- Evaluation of `bodyAxis R i` at coordinate `k`. -/
@[simp, grind =]
theorem bodyAxis_apply (R : SO3) (i k : Fin 3) : bodyAxis R i k = R.1 k i := by
  simp [bodyAxis_def]

/-- Transpose-rotated vector `Rᵀ *ᵥ w` has coordinates `bodyAxis R i ⬝ᵥ w`. -/
@[simp]
theorem transpose_mulVec_apply (R : SO3) (w : Fin 3 → ℝ) (i : Fin 3) :
    (R.1ᵀ *ᵥ w) i = bodyAxis R i ⬝ᵥ w := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Orthonormality of body-frame axes: $b_i \cdot b_j = \delta_{ij}$. -/
@[simp, grind =]
theorem bodyAxis_dotProduct_bodyAxis (R : SO3) (i j : Fin 3) :
    bodyAxis R i ⬝ᵥ bodyAxis R j = if i = j then 1 else 0 := by
  have horth : R.1ᵀ * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1
  rw [bodyAxis_def, bodyAxis_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, horth, Matrix.one_mulVec, stdBasis_dotProduct]

/-- Right-handed cross product of body axes: $b_0 \times b_1 = b_2$. -/
@[simp]
theorem bodyAxis_cross_zero_one (R : SO3) :
    bodyAxis R 0 ⨯₃ bodyAxis R 1 = bodyAxis R 2 := by
  rw [bodyAxis_def, bodyAxis_def, bodyAxis_def,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, stdBasis_cross_zero_one]

/-- Right-handed cross product of body axes: $b_1 \times b_2 = b_0$. -/
@[simp]
theorem bodyAxis_cross_one_two (R : SO3) :
    bodyAxis R 1 ⨯₃ bodyAxis R 2 = bodyAxis R 0 := by
  rw [bodyAxis_def, bodyAxis_def, bodyAxis_def,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, stdBasis_cross_one_two]

/-- Right-handed cross product of body axes: $b_2 \times b_0 = b_1$. -/
@[simp]
theorem bodyAxis_cross_two_zero (R : SO3) :
    bodyAxis R 2 ⨯₃ bodyAxis R 0 = bodyAxis R 1 := by
  rw [bodyAxis_def, bodyAxis_def, bodyAxis_def,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, stdBasis_cross_two_zero]

/-- Expansion of any vector $w \in \mathbb{R}^3$ in the body frame $\{b_0, b_1, b_2\}$. -/
theorem bodyAxis_expansion (R : SO3) (w : Fin 3 → ℝ) :
    w = (bodyAxis R 0 ⬝ᵥ w) • bodyAxis R 0 + (bodyAxis R 1 ⬝ᵥ w) • bodyAxis R 1 +
      (bodyAxis R 2 ⬝ᵥ w) • bodyAxis R 2 := by
  have h1 : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
  have htw : R.1ᵀ *ᵥ w =
      (bodyAxis R 0 ⬝ᵥ w) • stdBasis 0 + (bodyAxis R 1 ⬝ᵥ w) • stdBasis 1 +
        (bodyAxis R 2 ⬝ᵥ w) • stdBasis 2 := by
    ext k; fin_cases k <;> simp
  calc w = (R.1 * R.1ᵀ) *ᵥ w := by rw [h1, Matrix.one_mulVec]
    _ = R.1 *ᵥ (R.1ᵀ *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (bodyAxis R 0 ⬝ᵥ w) • bodyAxis R 0 + (bodyAxis R 1 ⬝ᵥ w) • bodyAxis R 1 +
          (bodyAxis R 2 ⬝ᵥ w) • bodyAxis R 2 := by
        rw [htw, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_smul, bodyAxis_def, bodyAxis_def, bodyAxis_def]

/-- Orthogonal projection of $w$ onto $\mathrm{span}\{b_1, b_2\}$:
$(I - b_0 b_0^\top) w = (b_1 \cdot w) b_1 + (b_2 \cdot w) b_2$. -/
theorem sub_proj_bodyAxis_zero (R : SO3) (w : Fin 3 → ℝ) :
    w - (bodyAxis R 0 ⬝ᵥ w) • bodyAxis R 0 =
      (bodyAxis R 1 ⬝ᵥ w) • bodyAxis R 1 + (bodyAxis R 2 ⬝ᵥ w) • bodyAxis R 2 := by
  calc w - (bodyAxis R 0 ⬝ᵥ w) • bodyAxis R 0
      = ((bodyAxis R 0 ⬝ᵥ w) • bodyAxis R 0 + (bodyAxis R 1 ⬝ᵥ w) • bodyAxis R 1 +
          (bodyAxis R 2 ⬝ᵥ w) • bodyAxis R 2) - (bodyAxis R 0 ⬝ᵥ w) • bodyAxis R 0 := by
          rw [← bodyAxis_expansion R w]
    _ = (bodyAxis R 1 ⬝ᵥ w) • bodyAxis R 1 + (bodyAxis R 2 ⬝ᵥ w) • bodyAxis R 2 := by abel

/-- Parseval identity in the body frame:
$w \cdot w = (b_0 \cdot w)^2 + (b_1 \cdot w)^2 + (b_2 \cdot w)^2$. -/
theorem dotProduct_self_eq_sum_bodyAxis_sq (R : SO3) (w : Fin 3 → ℝ) :
    w ⬝ᵥ w = (bodyAxis R 0 ⬝ᵥ w) ^ 2 + (bodyAxis R 1 ⬝ᵥ w) ^ 2 +
      (bodyAxis R 2 ⬝ᵥ w) ^ 2 := by
  have h1 : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1
  have hnorm : (R.1ᵀ *ᵥ w) ⬝ᵥ (R.1ᵀ *ᵥ w) = w ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [← hnorm, dotProduct, Fin.sum_univ_three]
  simp only [transpose_mulVec_apply, sq]

/-- Action of $R \in \mathrm{SO}(3)$ on a vector expressed in coordinates:
$R \Omega = \Omega_0 b_0 + \Omega_1 b_1 + \Omega_2 b_2$. -/
theorem mulVec_eq_sum_bodyAxis (R : SO3) (Ω : Fin 3 → ℝ) :
    R.1 *ᵥ Ω = Ω 0 • bodyAxis R 0 + Ω 1 • bodyAxis R 1 + Ω 2 • bodyAxis R 2 := by
  have hΩ : Ω = Ω 0 • stdBasis 0 + Ω 1 • stdBasis 1 + Ω 2 • stdBasis 2 := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hΩ]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, bodyAxis_def, bodyAxis_def, bodyAxis_def]

/-- Cross product $(R \Omega) \times b_0 = \Omega_2 b_1 - \Omega_1 b_2$ (in 1-based indexing:
$(R \Omega) \times b_1 = \Omega_3 b_2 - \Omega_2 b_3$). -/
theorem mulVec_cross_bodyAxis_zero (R : SO3) (Ω : Fin 3 → ℝ) :
    (R.1 *ᵥ Ω) ⨯₃ bodyAxis R 0 = Ω 2 • bodyAxis R 1 - Ω 1 • bodyAxis R 2 := by
  rw [mulVec_eq_sum_bodyAxis R Ω]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    zero_add, ← cross_anticomm (bodyAxis R 0) (bodyAxis R 1), bodyAxis_cross_zero_one,
    bodyAxis_cross_two_zero, smul_neg]
  abel

/-- Triple product
$((R \Omega) \times b_1) \cdot v = \Omega_0 (b_2 \cdot v) - \Omega_2 (b_0 \cdot v)$
(in 1-based indexing: $((R \Omega) \times b_2)^\top v = \Omega_1 v_3 - \Omega_3 v_1$). -/
theorem mulVec_cross_bodyAxis_one_dotProduct (R : SO3) (Ω v : Fin 3 → ℝ) :
    ((R.1 *ᵥ Ω) ⨯₃ bodyAxis R 1) ⬝ᵥ v =
      Ω 0 * (bodyAxis R 2 ⬝ᵥ v) - Ω 2 * (bodyAxis R 0 ⬝ᵥ v) := by
  rw [mulVec_eq_sum_bodyAxis R Ω]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, bodyAxis_cross_zero_one, ← cross_anticomm (bodyAxis R 1) (bodyAxis R 2),
    bodyAxis_cross_one_two, add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]
  ring

/-- Triple product
$((R \Omega) \times b_2) \cdot v = \Omega_1 (b_0 \cdot v) - \Omega_0 (b_1 \cdot v)$
(in 1-based indexing: $((R \Omega) \times b_3)^\top v = \Omega_2 v_1 - \Omega_1 v_2$). -/
theorem mulVec_cross_bodyAxis_two_dotProduct (R : SO3) (Ω v : Fin 3 → ℝ) :
    ((R.1 *ᵥ Ω) ⨯₃ bodyAxis R 2) ⬝ᵥ v =
      Ω 1 * (bodyAxis R 0 ⬝ᵥ v) - Ω 0 * (bodyAxis R 1 ⬝ᵥ v) := by
  rw [mulVec_eq_sum_bodyAxis R Ω]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, ← cross_anticomm (bodyAxis R 2) (bodyAxis R 0), bodyAxis_cross_two_zero,
    bodyAxis_cross_one_two, add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]
  ring

end Carriers

/-! ### 2. Radial distance $\rho = \|p\|$ and unit radial vector $\hat p = p/\rho$ -/

section RadialGeometry

/-- Euclidean $L^2$ norm $\rho(p) = \|p\|_2$ of a position vector $p \in \mathbb{R}^3$, defined via
Mathlib's `EuclideanSpace ℝ (Fin 3)` norm. -/
noncomputable def radialDist (p : Fin 3 → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3))‖

/-- Definitional unfolding of `radialDist`. -/
theorem radialDist_def (p : Fin 3 → ℝ) :
    radialDist p = ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3))‖ := rfl

/-- `radialDist p` is nonnegative. -/
theorem radialDist_nonneg (p : Fin 3 → ℝ) : 0 ≤ radialDist p :=
  norm_nonneg _

/-- Squared Euclidean norm $\rho(p)^2 = p \cdot p$. -/
@[simp]
theorem radialDist_sq (p : Fin 3 → ℝ) : radialDist p ^ 2 = p ⬝ᵥ p := by
  rw [radialDist_def, EuclideanSpace.real_norm_sq_eq, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [sq]

/-- Explicit square-root formula $\rho(p) = \sqrt{p \cdot p}$. -/
theorem radialDist_eq_sqrt_dotProduct (p : Fin 3 → ℝ) :
    radialDist p = Real.sqrt (p ⬝ᵥ p) := by
  rw [← radialDist_sq p, Real.sqrt_sq (radialDist_nonneg p)]

/-- `radialDist p = 0` iff $p = 0$. -/
@[simp]
theorem radialDist_eq_zero_iff (p : Fin 3 → ℝ) : radialDist p = 0 ↔ p = 0 := by
  rw [radialDist_def, norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i, fun h ↦ by simp [h]⟩

/-- `0 < radialDist p` iff $p \neq 0$. -/
theorem radialDist_pos_iff (p : Fin 3 → ℝ) : 0 < radialDist p ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (radialDist_nonneg p), ne_comm,
    not_iff_not, radialDist_eq_zero_iff]

/-- The unit radial vector $\hat p := \rho(p)^{-1} p \in \mathbb{R}^3$. -/
noncomputable def unitRadial (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (radialDist p)⁻¹ • p

/-- Definitional unfolding of `unitRadial`. -/
theorem unitRadial_def (p : Fin 3 → ℝ) : unitRadial p = (radialDist p)⁻¹ • p := rfl

/-- Coordinate evaluation of `unitRadial p`. -/
@[simp, grind =]
theorem unitRadial_apply (p : Fin 3 → ℝ) (i : Fin 3) :
    unitRadial p i = (radialDist p)⁻¹ * p i := rfl

/-- When $p \neq 0$, $\hat p$ has unit Euclidean length $\hat p \cdot \hat p = 1$. -/
theorem unitRadial_dotProduct_self {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    unitRadial p ⬝ᵥ unitRadial p = 1 := by
  have hρ : radialDist p ≠ 0 := (radialDist_pos_iff p).mpr hp |>.ne'
  rw [unitRadial_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← radialDist_sq p]
  field_simp [hρ]

/-- When $p \neq 0$, $\rho(p) \hat p = p$. -/
theorem radialDist_smul_unitRadial {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    radialDist p • unitRadial p = p := by
  have hρ : radialDist p ≠ 0 := (radialDist_pos_iff p).mpr hp |>.ne'
  rw [unitRadial_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Cauchy--Schwarz inequality in terms of `radialDist`: $|x \cdot y| \le \rho(x) \rho(y)$. -/
theorem abs_dotProduct_le_radialDist (x y : Fin 3 → ℝ) :
    |x ⬝ᵥ y| ≤ radialDist x * radialDist y := by
  have hinner :
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [← hinner, radialDist_def, radialDist_def]
  exact abs_real_inner_le_norm _ _

/-- Every body axis has unit Euclidean norm: $\rho(b_i) = 1$. -/
@[simp]
theorem radialDist_bodyAxis (R : SO3) (i : Fin 3) : radialDist (bodyAxis R i) = 1 := by
  simp [radialDist_eq_sqrt_dotProduct]

/-- When $p \neq 0$, the unit radial vector has unit Euclidean norm: $\rho(\hat p) = 1$. -/
theorem radialDist_unitRadial {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    radialDist (unitRadial p) = 1 := by
  rw [radialDist_eq_sqrt_dotProduct, unitRadial_dotProduct_self hp, Real.sqrt_one]

end RadialGeometry

/-! ### 3. Left-trivialized trajectories and kinematic derivatives -/

section KinematicsDerivatives

/-- Predicate stating that $(R(t), p(t), \Omega(t), v(t))$ is a left-trivialized curve on
$S \subseteq \mathbb{R}$: for every $t \in S$, $\dot p(t) = v(t)$ and
$\dot R(t) = R(t)\widehat{\Omega(t)}$. -/
def IsLeftTrivializedCurveOn (S : Set ℝ) (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt p (v t) t ∧
    ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ (R s).1 i j) (((R t).1 * TauCeti.crossProductMatrix ℝ (Ω t)) i j) t

/-- Definitional unfolding of `IsLeftTrivializedCurveOn`. -/
theorem isLeftTrivializedCurveOn_def (S : Set ℝ) (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) :
    IsLeftTrivializedCurveOn S R p Ω v =
      (∀ t ∈ S, HasDerivAt p (v t) t ∧
        ∀ i j : Fin 3,
          HasDerivAt (fun s ↦ (R s).1 i j)
            (((R t).1 * TauCeti.crossProductMatrix ℝ (Ω t)) i j) t) := rfl

/-- Global left-trivialized curve on $\mathbb{R}$ (`IsLeftTrivializedCurveOn Set.univ`). -/
def IsLeftTrivializedCurve (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) : Prop :=
  IsLeftTrivializedCurveOn Set.univ R p Ω v

/-- Definitional unfolding of `IsLeftTrivializedCurve`. -/
theorem isLeftTrivializedCurve_def (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ) :
    IsLeftTrivializedCurve R p Ω v = IsLeftTrivializedCurveOn Set.univ R p Ω v := rfl

/-- Body angular velocity along a left-trivialized curve recovers $\Omega(t)$. -/
theorem bodyAngularVel_eq_of_isLeftTrivializedCurveOn {S : Set ℝ} {R : ℝ → SO3}
    {p Ω v : ℝ → Fin 3 → ℝ} (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S) :
    Dynamics.bodyAngularVel (R t).1 (Dynamics.matrixEntryDeriv (fun s ↦ (R s).1) t) = Ω t := by
  have hR' : Dynamics.matrixEntryDeriv (fun s ↦ (R s).1) t =
      (R t).1 * TauCeti.crossProductMatrix ℝ (Ω t) :=
    Dynamics.matrixEntryDeriv_eq (hc t ht).2
  exact Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix (R t).2.1 hR'

/-- **Body-axis time derivative**: along a left-trivialized curve $\dot R = R\widehat\Omega$, the
`i`-th body axis $b_i(t) = R(t)e_i$ has derivative
$$\dot b_i(t) = R(t)(\Omega(t) \times e_i) = (R(t)\Omega(t)) \times b_i(t).$$ -/
theorem hasDerivAt_bodyAxis {S : Set ℝ} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S) (i : Fin 3) :
    HasDerivAt (fun s ↦ bodyAxis (R s) i) ((R t).1 *ᵥ (Ω t ⨯₃ stdBasis i)) t ∧
      HasDerivAt (fun s ↦ bodyAxis (R s) i) (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) i) t := by
  have h1 : (R t).1 * (R t).1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (R t).2.1
  have h2 : (R t).1ᵀ * ((R t).1 * TauCeti.crossProductMatrix ℝ (Ω t)) =
      TauCeti.crossProductMatrix ℝ (Ω t) := by
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp (R t).2.1, Matrix.one_mul]
  have hd := Dynamics.hasDerivAt_mulVec_of_bodySkewMat_eq (R := fun s ↦ (R s).1) h1 h2
    (hc t ht).2 (hasDerivAt_const t (stdBasis i))
  simp only [zero_add] at hd
  refine ⟨hd, hd.congr_deriv ?_⟩
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (R t).2, bodyAxis_def]

/-- Explicit expansion of $\dot b_0(t)$ (first body axis $\dot b_1$ in 1-based indexing):
$\dot b_0(t) = \Omega_2(t) b_1(t) - \Omega_1(t) b_2(t)$. -/
theorem hasDerivAt_bodyAxis_zero {S : Set ℝ} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ bodyAxis (R s) 0)
      (Ω t 2 • bodyAxis (R t) 1 - Ω t 1 • bodyAxis (R t) 2) t := by
  have hd := (hasDerivAt_bodyAxis hc ht 0).2
  rwa [mulVec_cross_bodyAxis_zero] at hd

/-- **Source erratum 1 counterexample**: at $R(t) = \exp(t \widehat{e_2})$ with constant body
angular velocity $\Omega(t) = e_2$, the derivative of $b_0(t) = R(t)e_0$ at $t = 0$ is $e_1$,
whereas $b_0(0) \times \Omega(0) = e_0 \times e_2 = -e_1 \neq e_1$, refuting the unrotated
opposite-sign identity $\dot b_i = b_i \times \Omega$. -/
theorem not_hasDerivAt_bodyAxis_eq_cross_bodyVel :
    ∃ (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      IsLeftTrivializedCurve R p Ω v ∧
        ¬ HasDerivAt (fun s ↦ bodyAxis (R s) 0) (bodyAxis (R 0) 0 ⨯₃ Ω 0) 0 := by
  let ω : Fin 3 → ℝ := stdBasis 2
  let R : ℝ → SO3 := fun t ↦
    ⟨NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω),
      Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup t ω⟩
  refine ⟨R, fun _ ↦ 0, fun _ ↦ ω, fun _ ↦ 0, ?_, ?_⟩
  · intro t _
    refine ⟨hasDerivAt_const t 0, fun i j ↦ ?_⟩
    exact Dynamics.hasDerivAt_exp_smul_entry (TauCeti.crossProductMatrix ℝ ω) t i j
  · intro hfalse
    have htrue := (hasDerivAt_bodyAxis (S := Set.univ) (R := R) (p := fun _ ↦ 0)
      (Ω := fun _ ↦ ω) (v := fun _ ↦ 0) (fun t _ ↦ ⟨hasDerivAt_const t 0, fun i j ↦
        Dynamics.hasDerivAt_exp_smul_entry (TauCeti.crossProductMatrix ℝ ω) t i j⟩)
      (Set.mem_univ 0) 0).2
    have heq := htrue.unique hfalse
    have hR0 : (R 0).1 = 1 := by simp [R]
    have hb0 : bodyAxis (R 0) 0 = stdBasis 0 := by simp [bodyAxis_def, hR0]
    rw [hb0, hR0, Matrix.one_mulVec] at heq
    have hc1 := congrFun heq 1
    simp [ω] at hc1
    norm_num at hc1

/-- **Derivative of radial distance**: when $\dot p(t) = v(t)$ and $p(t) \neq 0$,
$\dot\rho(t) = \hat p(t) \cdot v(t)$. -/
theorem hasDerivAt_radialDist {p v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hp : HasDerivAt p (v t) t) (hne : p t ≠ 0) :
    HasDerivAt (fun s ↦ radialDist (p s)) (unitRadial (p t) ⬝ᵥ v t) t := by
  have hdot : HasDerivAt (fun s ↦ p s ⬝ᵥ p s) (2 * (p t ⬝ᵥ v t)) t := by
    refine (Dynamics.hasDerivAt_dotProduct hp hp).congr_deriv ?_
    rw [dotProduct_comm (v t) (p t), two_mul]
  have hpos : 0 < p t ⬝ᵥ p t := by
    rw [← radialDist_sq]
    exact sq_pos_of_pos ((radialDist_pos_iff (p t)).mpr hne)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp t hdot
  have hfn : (fun s ↦ radialDist (p s)) = (fun s ↦ Real.sqrt (p s ⬝ᵥ p s)) :=
    funext fun s ↦ radialDist_eq_sqrt_dotProduct (p s)
  rw [hfn]
  refine hsqrt.congr_deriv ?_
  rw [← radialDist_eq_sqrt_dotProduct (p t), unitRadial_def, smul_dotProduct, smul_eq_mul]
  have hρ : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hne |>.ne'
  field_simp [hρ]

/-- **Derivative of unit radial vector**: when $\dot p(t) = v(t)$ and $p(t) \neq 0$,
$$\dot{\hat p}(t) = \frac{1}{\rho(t)}\bigl(v(t) - (\hat p(t) \cdot v(t))\,\hat p(t)\bigr).$$ -/
theorem hasDerivAt_unitRadial {p v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hp : HasDerivAt p (v t) t) (hne : p t ≠ 0) :
    HasDerivAt (fun s ↦ unitRadial (p s))
      ((radialDist (p t))⁻¹ • (v t - (unitRadial (p t) ⬝ᵥ v t) • unitRadial (p t))) t := by
  have hρ_pos : 0 < radialDist (p t) := (radialDist_pos_iff (p t)).mpr hne
  have hρ_ne : radialDist (p t) ≠ 0 := hρ_pos.ne'
  have hρ_deriv := hasDerivAt_radialDist hp hne
  have hinv : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹)
      (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t :=
    hρ_deriv.inv hρ_ne
  have hpi := hasDerivAt_pi.mp hp
  rw [hasDerivAt_pi]
  intro i
  have hprod := HasDerivAt.mul hinv (hpi i)
  refine hprod.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitRadial_apply]
  field_simp [hρ_ne]
  ring

end KinematicsDerivatives

end Papers.arxiv_2602_24268
