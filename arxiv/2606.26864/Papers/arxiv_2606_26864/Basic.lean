module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection",
   arXiv:2606.26864, https://arxiv.org/abs/2606.26864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Linear Connections and Curve Curvatures on $\mathbb{R}^2$

Core definitions and foundational differential-geometric identities for plane curves in the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` endowed with a canonical linear connection
(`cl-connection`), formalizing Section 1 of Muhittin Evren Aydin and Rafael López,
*Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection*
(`arXiv:2606.26864`).

## Main declarations

* `Papers.arxiv_2606_26864.vec2`, `dirVec`, `rot2`, `rot90`: planar Euclidean constructors,
  unit direction vectors $(\cos\theta_0, \sin\theta_0)$, rotations $R_{\theta_0}$, and the
  counterclockwise quarter-turn $J(x, y) = (-y, x)$ on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2606_26864.CLConnection`: a canonical linear connection (`cl-connection`)
  determined by a constant unit vector $W \in \mathbb{R}^2$ and coefficient functions
  $m, n : \mathbb{R}^2 \to \mathbb{R}$.
* `Papers.arxiv_2606_26864.CLConnection.covDeriv`, `torsion`, `metricDeriv`: the covariant
  derivative $\nabla_X Y = \nabla_X^0 Y + m\langle W, Y\rangle X + n\langle X, Y\rangle W$,
  its torsion tensor $\mathcal{T}(X, Y) = m(\langle W, Y\rangle X - \langle W, X\rangle Y)$,
  and metric compatibility defect
  $(\nabla_X\langle\cdot,\cdot\rangle)(Y, Z) = -(m+n)(\langle X,Y\rangle\langle W,Z\rangle
  + \langle X,Z\rangle\langle W,Y\rangle)$.
* `Papers.arxiv_2606_26864.IsUnitSpeedOn`, `unitTangent`, `unitNormal`, `frenetCurvature`:
  arc-length parametrization, Frenet frame $(T, N)$, and Frenet formulas along planar curves.
* `Papers.arxiv_2606_26864.tangentialCurvature`, `geodesicCurvature`, `IsCLGeodesicOn`:
  tangential curvature $\kappa_t = (m + n)\langle W, T\rangle$, geodesic curvature
  $\kappa_g = \sqrt{(\kappa + n\langle W, N\rangle)^2 + (m\langle W, N\rangle - \kappa)^2} \ge 0$,
  and $\nabla$-geodesic characterization.

## Source correspondence

* Equation `(1)`: `CLConnection.covDeriv_def`.
* Equation `(2)`: `CLConnection.torsion_eq`, `CLConnection.metricDeriv_eq`.
* Definition 1.1 (`cl-connection`): `CLConnection`, `CLConnection.ofAngle`.
* Frenet equations & covariant derivatives along $\gamma$:
  `deriv_unitTangent_eq_frenetCurvature_smul_unitNormal`,
  `deriv_unitNormal_eq_neg_frenetCurvature_smul_unitTangent`,
  `CLConnection.covDerivAlong_unitTangent`, `CLConnection.covDerivAlong_unitNormal`.
* Definition 1.2:
  `tangentialCurvature`, `geodesicCurvature`, `IsCLGeodesicOn`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_26864

/-! ### Planar Euclidean Geometry Helpers -/

/-- Construct a point in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` from Cartesian
coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp]
theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl

theorem vec2_eta (v : EuclideanSpace ℝ (Fin 2)) : vec2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

theorem vec2_inj {x₁ y₁ x₂ y₂ : ℝ} (h : vec2 x₁ y₁ = vec2 x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨congrArg (fun v ↦ v 0) h, congrArg (fun v ↦ v 1) h⟩

@[simp]
theorem vec2_zero : vec2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinate formula for the Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

@[simp]
theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [inner_eq_coord]

/-- Coordinate formula for the squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_eq_coord (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

/-- Characterization of unit vectors in `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem norm_eq_one_iff_coord (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = 1 ↔ (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
  constructor
  · intro hv
    rw [← norm_sq_eq_coord, hv, one_pow]
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_coord, h, one_pow]
    nlinarith [norm_nonneg v]

/-- Coordinate projection `p ↦ p 0` on `EuclideanSpace ℝ (Fin 2)` is smooth. -/
theorem contDiff_coord_zero : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
  ((ContinuousLinearMap.proj (0 : Fin 2)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff

/-- Second coordinate projection `p ↦ p 1` on `EuclideanSpace ℝ (Fin 2)` is smooth. -/
theorem contDiff_coord_one : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
  ((ContinuousLinearMap.proj (1 : Fin 2)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff

/-- `vec2` is smooth in both arguments. -/
theorem contDiff_vec2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {f g : α → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun a ↦ vec2 (f a) (g a)) := by
  have h0 : ContDiff ℝ n (fun a ↦ (f a) • vec2 1 0) := hf.smul contDiff_const
  have h1 : ContDiff ℝ n (fun a ↦ (g a) • vec2 0 1) := hg.smul contDiff_const
  convert h0.add h1 using 1
  ext a i
  fin_cases i <;> simp

/-- Unit vector $(\cos \theta_0, \sin \theta_0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def dirVec (θ₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos θ₀) (Real.sin θ₀)

@[simp]
theorem dirVec_apply_zero (θ₀ : ℝ) : dirVec θ₀ 0 = Real.cos θ₀ := rfl

@[simp]
theorem dirVec_apply_one (θ₀ : ℝ) : dirVec θ₀ 1 = Real.sin θ₀ := rfl

@[simp]
theorem norm_dirVec (θ₀ : ℝ) : ‖dirVec θ₀‖ = 1 := by
  rw [norm_eq_one_iff_coord]
  simp [dirVec]

theorem inner_dirVec_self (θ₀ : ℝ) : ⟪dirVec θ₀, dirVec θ₀⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_dirVec, one_pow]

theorem inner_dirVec_dirVec (θ₁ θ₂ : ℝ) :
    ⟪dirVec θ₁, dirVec θ₂⟫ = Real.cos (θ₂ - θ₁) := by
  simp only [dirVec, inner_vec2, Real.cos_sub]
  ring

/-- Counterclockwise rotation $R_{\theta_0}$ about the origin by angle $\theta_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def rot2 (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos θ₀ * v 0 - Real.sin θ₀ * v 1) (Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1)

@[simp]
theorem rot2_apply_zero (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₀ v 0 = Real.cos θ₀ * v 0 - Real.sin θ₀ * v 1 := rfl

@[simp]
theorem rot2_apply_one (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₀ v 1 = Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1 := rfl

@[simp]
theorem rot2_vec2 (θ₀ x y : ℝ) :
    rot2 θ₀ (vec2 x y) = vec2 (Real.cos θ₀ * x - Real.sin θ₀ * y)
      (Real.sin θ₀ * x + Real.cos θ₀ * y) := rfl

theorem rot2_dirVec_zero (θ₀ : ℝ) : rot2 θ₀ (vec2 1 0) = dirVec θ₀ := by
  ext i
  fin_cases i <;> simp [rot2, dirVec]

@[simp]
theorem rot2_dirVec (θ₀ θ : ℝ) : rot2 θ₀ (dirVec θ) = dirVec (θ₀ + θ) := by
  ext i
  fin_cases i
  · simp [rot2, dirVec, Real.cos_add]
  · simp [rot2, dirVec, Real.sin_add]

@[simp]
theorem rot2_zero (v : EuclideanSpace ℝ (Fin 2)) : rot2 0 v = v := by
  ext i
  fin_cases i <;> simp [rot2]

@[simp]
theorem rot2_add (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 (θ₁ + θ₂) v = rot2 θ₁ (rot2 θ₂ v) := by
  ext i
  fin_cases i <;> simp [rot2, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rot2_neg_rot2 (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 (-θ₀) (rot2 θ₀ v) = v := by
  rw [← rot2_add, neg_add_cancel, rot2_zero]

@[simp]
theorem rot2_rot2_neg (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₀ (rot2 (-θ₀) v) = v := by
  rw [← rot2_add, add_neg_cancel, rot2_zero]

@[simp]
theorem inner_rot2_rot2 (θ₀ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot2 θ₀ u, rot2 θ₀ v⟫ = ⟪u, v⟫ := by
  simp only [inner_eq_coord, rot2_apply_zero, rot2_apply_one]
  have hcs := Real.cos_sq_add_sin_sq θ₀
  calc
    (Real.cos θ₀ * u 0 - Real.sin θ₀ * u 1) * (Real.cos θ₀ * v 0 - Real.sin θ₀ * v 1) +
        (Real.sin θ₀ * u 0 + Real.cos θ₀ * u 1) * (Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1)
      = (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * (u 0 * v 0 + u 1 * v 1) := by ring
    _ = 1 * (u 0 * v 0 + u 1 * v 1) := by rw [hcs]
    _ = u 0 * v 0 + u 1 * v 1 := one_mul _

@[simp]
theorem norm_rot2 (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rot2 θ₀ v‖ = ‖v‖ := by
  have hsq : ‖rot2 θ₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_rot2_rot2, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (rot2 θ₀ v), norm_nonneg v]

/-- Counterclockwise quarter-turn $J(x, y) = (-y, x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-v 1) (v 0)

@[simp]
theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := rfl

@[simp]
theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := rfl

@[simp]
theorem rot90_vec2 (x y : ℝ) : rot90 (vec2 x y) = vec2 (-y) x := rfl

@[simp]
theorem rot90_dirVec (θ : ℝ) : rot90 (dirVec θ) = vec2 (-Real.sin θ) (Real.cos θ) := rfl

@[simp]
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  ext i
  fin_cases i <;> simp [rot90]

@[simp]
theorem inner_rot90_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 u, rot90 v⟫ = ⟪u, v⟫ := by
  simp only [inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  ring

@[simp]
theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_rot90_rot90, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

@[simp]
theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  simp only [inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  ring

@[simp]
theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 v, v⟫ = 0 := by
  rw [real_inner_comm, inner_self_rot90]

theorem rot90_add (u v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (u + v) = rot90 u + rot90 v := by
  ext i
  fin_cases i
  · simp [rot90]; ring
  · simp [rot90]

theorem rot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (c • v) = c • rot90 v := by
  ext i
  fin_cases i <;> simp [rot90]

/-- `rot90` as a continuous linear map on `EuclideanSpace ℝ (Fin 2)`. -/
def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := rot90
      map_add' := rot90_add
      map_smul' := fun c v ↦ by simp [rot90_smul] }

@[simp]
theorem rot90CLM_apply (v : EuclideanSpace ℝ (Fin 2)) : rot90CLM v = rot90 v := rfl

/-- Orthonormal basis expansion in `{T, rot90 T}` when `‖T‖ = 1`:
`⟪W, T⟫^2 + ⟪W, rot90 T⟫^2 = ‖W‖^2`. -/
theorem inner_sq_add_inner_rot90_sq {T : EuclideanSpace ℝ (Fin 2)} (hT : ‖T‖ = 1)
    (W : EuclideanSpace ℝ (Fin 2)) :
    ⟪W, T⟫ ^ 2 + ⟪W, rot90 T⟫ ^ 2 = ‖W‖ ^ 2 := by
  have hTsq : (T 0) ^ 2 + (T 1) ^ 2 = 1 := (norm_eq_one_iff_coord T).mp hT
  simp only [inner_eq_coord, rot90_apply_zero, rot90_apply_one, norm_sq_eq_coord]
  calc
    (W 0 * T 0 + W 1 * T 1) ^ 2 + (W 0 * (-T 1) + W 1 * T 0) ^ 2
      = ((T 0) ^ 2 + (T 1) ^ 2) * ((W 0) ^ 2 + (W 1) ^ 2) := by ring
    _ = 1 * ((W 0) ^ 2 + (W 1) ^ 2) := by rw [hTsq]
    _ = (W 0) ^ 2 + (W 1) ^ 2 := one_mul _

/-- Expansion of any vector `W` in the orthonormal frame `{T, rot90 T}` (`‖T‖ = 1`). -/
theorem vec_decomp_tangent_normal {T : EuclideanSpace ℝ (Fin 2)} (hT : ‖T‖ = 1)
    (W : EuclideanSpace ℝ (Fin 2)) :
    W = ⟪W, T⟫ • T + ⟪W, rot90 T⟫ • rot90 T := by
  have hTsq : (T 0) ^ 2 + (T 1) ^ 2 = 1 := (norm_eq_one_iff_coord T).mp hT
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord,
      rot90_apply_zero, rot90_apply_one]
    calc
      W 0 = ((T 0) ^ 2 + (T 1) ^ 2) * W 0 := by rw [hTsq, one_mul]
      _ = (W 0 * T 0 + W 1 * T 1) * T 0 + (W 0 * -T 1 + W 1 * T 0) * -T 1 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord,
      rot90_apply_zero, rot90_apply_one]
    calc
      W 1 = ((T 0) ^ 2 + (T 1) ^ 2) * W 1 := by rw [hTsq, one_mul]
      _ = (W 0 * T 0 + W 1 * T 1) * T 1 + (W 0 * -T 1 + W 1 * T 0) * T 0 := by ring

/-- Recovering a vector `v` from its coordinates in the rotated orthonormal frame
`{dirVec θ₀, rot90 (dirVec θ₀)}`. -/
theorem rot2_eq_inner_dirVec_add (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₀ (vec2 ⟪dirVec θ₀, v⟫ ⟪rot90 (dirVec θ₀), v⟫) = v := by
  ext i
  fin_cases i
  · simp only [inner_eq_coord, dirVec_apply_zero, dirVec_apply_one,
      rot90_apply_zero, rot90_apply_one]
    have hcs := Real.cos_sq_add_sin_sq θ₀
    calc
      Real.cos θ₀ * (Real.cos θ₀ * v 0 + Real.sin θ₀ * v 1) -
          Real.sin θ₀ * (-Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1)
        = (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * v 0 := by ring
      _ = 1 * v 0 := by rw [hcs]
      _ = v 0 := one_mul _
  · simp only [inner_eq_coord, dirVec_apply_zero, dirVec_apply_one,
      rot90_apply_zero, rot90_apply_one]
    have hcs := Real.cos_sq_add_sin_sq θ₀
    calc
      Real.sin θ₀ * (Real.cos θ₀ * v 0 + Real.sin θ₀ * v 1) +
          Real.cos θ₀ * (-Real.sin θ₀ * v 0 + Real.cos θ₀ * v 1)
        = (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * v 1 := by ring
      _ = 1 * v 1 := by rw [hcs]
      _ = v 1 := one_mul _

/-! ### Canonical Linear Connections (Definition 1.1) -/

/-- A canonical linear connection (`cl-connection`, Definition 1.1) on `EuclideanSpace ℝ (Fin 2)`,
determined by a constant unit vector field `W` (`‖W‖ = 1`) and scalar functions
`m, n : EuclideanSpace ℝ (Fin 2) → ℝ` via
$$\nabla_X Y = \nabla_X^0 Y + m\langle W, Y\rangle X + n\langle X, Y\rangle W.$$ -/
@[ext]
structure CLConnection where
  /-- Constant unit vector field $W$ on $\mathbb{R}^2$. -/
  W : EuclideanSpace ℝ (Fin 2)
  /-- Unit-length condition $\|W\| = 1$. -/
  hW : ‖W‖ = 1
  /-- First coefficient function $m : \mathbb{R}^2 \to \mathbb{R}$. -/
  m : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Second coefficient function $n : \mathbb{R}^2 \to \mathbb{R}$. -/
  n : EuclideanSpace ℝ (Fin 2) → ℝ

namespace CLConnection

/-- Construct a `CLConnection` with $W = (\cos \theta_0, \sin \theta_0)$. -/
def ofAngle (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ) : CLConnection where
  W := dirVec θ₀
  hW := norm_dirVec θ₀
  m := m
  n := n

@[simp]
theorem ofAngle_W (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (ofAngle θ₀ m n).W = dirVec θ₀ := rfl

@[simp]
theorem ofAngle_m (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (ofAngle θ₀ m n).m = m := rfl

@[simp]
theorem ofAngle_n (θ₀ : ℝ) (m n : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (ofAngle θ₀ m n).n = n := rfl

/-- Every `CLConnection` admits an angle $\theta_0 \in \mathbb{R}$ with
$W = (\cos\theta_0, \sin\theta_0)$. -/
theorem exists_angle (conn : CLConnection) : ∃ θ₀ : ℝ, conn.W = dirVec θ₀ := by
  have hsq : (conn.W 0) ^ 2 + (conn.W 1) ^ 2 = 1 :=
    (norm_eq_one_iff_coord conn.W).mp conn.hW
  have h0 : conn.W 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (conn.W 1)]
  by_cases h1 : 0 ≤ conn.W 1
  · refine ⟨Real.arccos (conn.W 0), ?_⟩
    ext i
    fin_cases i
    · simp [dirVec, Real.cos_arccos h0.1 h0.2]
    · change conn.W 1 = Real.sin (Real.arccos (conn.W 0))
      rw [Real.sin_arccos]
      have hsq1 : (conn.W 1) ^ 2 = 1 - (conn.W 0) ^ 2 := by linarith
      rw [← hsq1, Real.sqrt_sq h1]
  · push Not at h1
    refine ⟨-Real.arccos (conn.W 0), ?_⟩
    ext i
    fin_cases i
    · simp [dirVec, Real.cos_arccos h0.1 h0.2]
    · change conn.W 1 = Real.sin (-Real.arccos (conn.W 0))
      rw [Real.sin_neg, Real.sin_arccos]
      have hsq1 : (conn.W 1) ^ 2 = 1 - (conn.W 0) ^ 2 := by linarith
      rw [← hsq1, Real.sqrt_sq_eq_abs, abs_of_neg h1, neg_neg]

/-- Covariant derivative $\nabla_X Y$ of vector fields $X, Y : \mathbb{R}^2 \to \mathbb{R}^2$
with respect to a `CLConnection` (`\eqref{e1}`):
$$\nabla_X Y(p) = D Y(p)(X(p)) + m(p)\langle W, Y(p)\rangle X(p) +
n(p)\langle X(p), Y(p)\rangle W.$$ -/
def covDeriv (conn : CLConnection) (X Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ Y p (X p) +
    (conn.m p * ⟪conn.W, Y p⟫) • X p +
    (conn.n p * ⟪X p, Y p⟫) • conn.W

theorem covDeriv_def (conn : CLConnection)
    (X Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    conn.covDeriv X Y p =
      fderiv ℝ Y p (X p) +
        (conn.m p * ⟪conn.W, Y p⟫) • X p +
        (conn.n p * ⟪X p, Y p⟫) • conn.W := rfl

/-- Lie bracket $[X, Y](p) = DY(p)(X(p)) - DX(p)(Y(p))$ of vector fields on $\mathbb{R}^2$. -/
def lieBracket (X Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

/-- Torsion tensor $\mathcal{T}(X, Y) = \nabla_X Y - \nabla_Y X - [X, Y]$ of `conn`. -/
def torsion (conn : CLConnection) (X Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  conn.covDeriv X Y p - conn.covDeriv Y X p - lieBracket X Y p

/-- Explicit torsion formula (`\eqref{e2}`, first line):
$$\mathcal{T}(X, Y)(p) =
m(p)\bigl(\langle W, Y(p)\rangle X(p) - \langle W, X(p)\rangle Y(p)\bigr).$$ -/
theorem torsion_eq (conn : CLConnection)
    (X Y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    conn.torsion X Y p =
      conn.m p • (⟪conn.W, Y p⟫ • X p - ⟪conn.W, X p⟫ • Y p) := by
  simp only [torsion, covDeriv, lieBracket, real_inner_comm (X p) (Y p), smul_sub, mul_smul]
  abel

/-- Covariant derivative of the Euclidean metric $(\nabla_X \langle\cdot,\cdot\rangle)(Y, Z)$
at `p`:
$$X(\langle Y, Z\rangle)(p) - \langle \nabla_X Y(p), Z(p)\rangle -
\langle Y(p), \nabla_X Z(p)\rangle.$$ -/
def metricDeriv (conn : CLConnection)
    (X Y Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun q ↦ ⟪Y q, Z q⟫) p (X p) -
    ⟪conn.covDeriv X Y p, Z p⟫ -
    ⟪Y p, conn.covDeriv X Z p⟫

/-- Explicit metric compatibility formula (`\eqref{e2}`, second line):
$$(\nabla_X \langle\cdot,\cdot\rangle)(Y, Z)(p) = -(m(p) + n(p))\bigl(\langle X(p), Y(p)\rangle
\langle W, Z(p)\rangle + \langle X(p), Z(p)\rangle \langle W, Y(p)\rangle\bigr).$$ -/
theorem metricDeriv_eq (conn : CLConnection)
    (X Y Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2)}
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p) :
    conn.metricDeriv X Y Z p =
      -(conn.m p + conn.n p) *
        (⟪X p, Y p⟫ * ⟪conn.W, Z p⟫ + ⟪X p, Z p⟫ * ⟪conn.W, Y p⟫) := by
  have hinner :
      fderiv ℝ (fun q ↦ ⟪Y q, Z q⟫) p (X p) =
        ⟪Y p, fderiv ℝ Z p (X p)⟫ + ⟪fderiv ℝ Y p (X p), Z p⟫ := by
    rw [(hY.hasFDerivAt.inner ℝ hZ.hasFDerivAt).fderiv]
    simp [fderivInnerCLM_apply]
  simp only [metricDeriv, covDeriv, hinner, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (Y p) (conn.W), real_inner_comm (Y p) (X p)]
  ring

/-- `conn` is symmetric ($\mathcal{T} = 0$) if and only if $m = 0$ identically. -/
theorem torsion_eq_zero_iff (conn : CLConnection) :
    (∀ X Y p, conn.torsion X Y p = 0) ↔ ∀ p, conn.m p = 0 := by
  constructor
  · intro h p
    have h0 := h (fun _ ↦ conn.W) (fun _ ↦ rot90 conn.W) p
    rw [torsion_eq] at h0
    simp only [inner_self_rot90, zero_smul, real_inner_self_eq_norm_sq,
      conn.hW, one_pow, one_smul, smul_eq_zero] at h0
    rcases h0 with hm | hrot
    · exact hm
    · exfalso
      have hrot' : rot90 conn.W = 0 := by
        simpa using congrArg Neg.neg hrot
      have hn : ‖rot90 conn.W‖ = 0 := by rw [hrot', norm_zero]
      rw [norm_rot90, conn.hW] at hn
      exact one_ne_zero hn
  · intro hm X Y p
    rw [torsion_eq, hm p, zero_smul]

/-- `conn` is metric ($\nabla\langle\cdot,\cdot\rangle = 0$) if and only if $m + n = 0$
identically. -/
theorem metricDeriv_eq_zero_iff (conn : CLConnection) :
    (∀ X Y Z, Differentiable ℝ Y → Differentiable ℝ Z → ∀ p, conn.metricDeriv X Y Z p = 0) ↔
      ∀ p, conn.m p + conn.n p = 0 := by
  constructor
  · intro h p
    have h0 := h (fun _ ↦ conn.W) (fun _ ↦ conn.W) (fun _ ↦ conn.W)
      (differentiable_const _) (differentiable_const _) p
    rw [metricDeriv_eq conn _ _ _ (differentiableAt_const _) (differentiableAt_const _)] at h0
    simp only [real_inner_self_eq_norm_sq, conn.hW, one_pow, one_mul, mul_eq_zero,
      neg_eq_zero] at h0
    rcases h0 with hmn | h2
    · exact hmn
    · norm_num at h2
  · intro hmn X Y Z hY hZ p
    rw [metricDeriv_eq conn X Y Z (hY p) (hZ p), hmn p, neg_zero, zero_mul]

/-- Covariant derivative along a curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ of a vector field
$V : \mathbb{R} \to \mathbb{R}^2$ along $\gamma$:
$$\nabla_{\gamma'} V(s) = V'(s) + m(\gamma(s))\langle W, V(s)\rangle \gamma'(s) +
n(\gamma(s))\langle \gamma'(s), V(s)\rangle W.$$ -/
def covDerivAlong (conn : CLConnection) (γ V : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  deriv V s +
    (conn.m (γ s) * ⟪conn.W, V s⟫) • deriv γ s +
    (conn.n (γ s) * ⟪deriv γ s, V s⟫) • conn.W

end CLConnection

/-! ### Unit-Speed Curves, Frenet Frame, and Generalized Curvatures (Definition 1.2) -/

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ is parametrized by arc length (`unit-speed`)
on $I \subseteq \mathbb{R}$ if $\|\gamma'(s)\| = 1$ for every $s \in I$. -/
def IsUnitSpeedOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ‖deriv γ s‖ = 1

/-- Unit tangent vector field $T(s) = \gamma'(s)$ along $\gamma$. -/
def unitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  deriv γ s

/-- Positively oriented unit normal vector field $N(s) = J(\gamma'(s))$ along $\gamma$. -/
def unitNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rot90 (deriv γ s)

/-- Signed Frenet curvature $\kappa(s) = \langle T'(s), N(s)\rangle$ of $\gamma$. -/
def frenetCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ⟪deriv (unitTangent γ) s, unitNormal γ s⟫

@[simp]
theorem unitTangent_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    unitTangent γ s = deriv γ s := rfl

@[simp]
theorem unitNormal_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    unitNormal γ s = rot90 (deriv γ s) := rfl

theorem frenetCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    frenetCurvature γ s = ⟪deriv (unitTangent γ) s, unitNormal γ s⟫ := rfl

theorem inner_unitTangent_unitNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ⟪unitTangent γ s, unitNormal γ s⟫ = 0 :=
  inner_self_rot90 (deriv γ s)

theorem inner_unitNormal_unitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ⟪unitNormal γ s, unitTangent γ s⟫ = 0 :=
  inner_rot90_self (deriv γ s)

theorem norm_unitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hγ : IsUnitSpeedOn γ I) {s : ℝ} (hs : s ∈ I) :
    ‖unitTangent γ s‖ = 1 :=
  hγ s hs

theorem norm_unitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hγ : IsUnitSpeedOn γ I) {s : ℝ} (hs : s ∈ I) :
    ‖unitNormal γ s‖ = 1 := by
  rw [unitNormal_def, norm_rot90, hγ s hs]

theorem inner_unitTangent_self {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hγ : IsUnitSpeedOn γ I) {s : ℝ} (hs : s ∈ I) :
    ⟪unitTangent γ s, unitTangent γ s⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitTangent hγ hs, one_pow]

theorem inner_unitNormal_self {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hγ : IsUnitSpeedOn γ I) {s : ℝ} (hs : s ∈ I) :
    ⟪unitNormal γ s, unitNormal γ s⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitNormal hγ hs, one_pow]

/-- Orthogonality of $T'(s)$ to $T(s)$ along a unit-speed curve on an open set. -/
theorem inner_deriv_unitTangent_unitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : IsOpen I) (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    {s : ℝ} (hs : s ∈ I) :
    ⟪deriv (unitTangent γ) s, unitTangent γ s⟫ = 0 := by
  have hT_diff : DifferentiableAt ℝ (unitTangent γ) s :=
    ((hγ2.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero s hs).differentiableAt
      (hI.mem_nhds hs)
  have hconst : ∀ t ∈ I, ⟪unitTangent γ t, unitTangent γ t⟫ = 1 :=
    fun t ht ↦ inner_unitTangent_self hspeed ht
  have hd_inner : HasDerivAt (fun t ↦ ⟪unitTangent γ t, unitTangent γ t⟫)
      (⟪unitTangent γ s, deriv (unitTangent γ) s⟫ +
        ⟪deriv (unitTangent γ) s, unitTangent γ s⟫) s :=
    hT_diff.hasDerivAt.inner ℝ hT_diff.hasDerivAt
  have hd_zero : deriv (fun t ↦ ⟪unitTangent γ t, unitTangent γ t⟫) s = 0 := by
    have hev : (fun t ↦ ⟪unitTangent γ t, unitTangent γ t⟫) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hconst
    rw [hev.deriv_eq, deriv_const]
  have hcomm : ⟪unitTangent γ s, deriv (unitTangent γ) s⟫ =
      ⟪deriv (unitTangent γ) s, unitTangent γ s⟫ := real_inner_comm _ _
  linarith [hd_inner.deriv]

/-- First Frenet equation: $\nabla_T^0 T = T'(s) = \kappa(s) N(s)$ along a $C^2$ unit-speed
curve. -/
theorem deriv_unitTangent_eq_frenetCurvature_smul_unitNormal
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : IsOpen I) (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    {s : ℝ} (hs : s ∈ I) :
    deriv (unitTangent γ) s = frenetCurvature γ s • unitNormal γ s := by
  have hdecomp := vec_decomp_tangent_normal (hspeed s hs) (deriv (unitTangent γ) s)
  change deriv (unitTangent γ) s =
    ⟪deriv (unitTangent γ) s, unitTangent γ s⟫ • unitTangent γ s +
      ⟪deriv (unitTangent γ) s, unitNormal γ s⟫ • unitNormal γ s at hdecomp
  rw [inner_deriv_unitTangent_unitTangent hI hγ2 hspeed hs, zero_smul, zero_add] at hdecomp
  exact hdecomp

/-- Second Frenet equation: $\nabla_T^0 N = N'(s) = -\kappa(s) T(s)$ along a $C^2$ unit-speed
curve. -/
theorem deriv_unitNormal_eq_neg_frenetCurvature_smul_unitTangent
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : IsOpen I) (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    {s : ℝ} (hs : s ∈ I) :
    deriv (unitNormal γ) s = -frenetCurvature γ s • unitTangent γ s := by
  have hT_diff : DifferentiableAt ℝ (unitTangent γ) s :=
    ((hγ2.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero s hs).differentiableAt
      (hI.mem_nhds hs)
  have hdN : deriv (unitNormal γ) s = rot90 (deriv (unitTangent γ) s) := by
    change deriv (⇑rot90CLM ∘ unitTangent γ) s = rot90CLM (deriv (unitTangent γ) s)
    exact (rot90CLM.hasFDerivAt.comp_hasDerivAt s hT_diff.hasDerivAt).deriv
  rw [hdN, deriv_unitTangent_eq_frenetCurvature_smul_unitNormal hI hγ2 hspeed hs,
    unitNormal_def, rot90_smul, rot90_rot90, smul_neg, neg_smul]
  rfl

/-- Covariant derivative $\nabla_T T$ along a $C^2$ unit-speed curve (Section 1):
$$\nabla_T T = (m+n)\langle W, T\rangle T + (\kappa + n\langle W, N\rangle) N.$$ -/
theorem CLConnection.covDerivAlong_unitTangent (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : IsOpen I) (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    {s : ℝ} (hs : s ∈ I) :
    conn.covDerivAlong γ (unitTangent γ) s =
      ((conn.m (γ s) + conn.n (γ s)) * ⟪conn.W, unitTangent γ s⟫) • unitTangent γ s +
        (frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) • unitNormal γ s := by
  have hW : conn.W =
      ⟪conn.W, unitTangent γ s⟫ • unitTangent γ s +
        ⟪conn.W, unitNormal γ s⟫ • unitNormal γ s :=
    vec_decomp_tangent_normal (hspeed s hs) conn.W
  simp only [CLConnection.covDerivAlong]
  change deriv (unitTangent γ) s +
      (conn.m (γ s) * ⟪conn.W, unitTangent γ s⟫) • unitTangent γ s +
      (conn.n (γ s) * ⟪unitTangent γ s, unitTangent γ s⟫) • conn.W = _
  rw [deriv_unitTangent_eq_frenetCurvature_smul_unitNormal hI hγ2 hspeed hs,
    inner_unitTangent_self hspeed hs, mul_one]
  conv_lhs => arg 2; rw [hW]
  module

/-- Covariant derivative $\nabla_T N$ along a $C^2$ unit-speed curve (Section 1):
$$\nabla_T N = (m\langle W, N\rangle - \kappa) T.$$ -/
theorem CLConnection.covDerivAlong_unitNormal (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : IsOpen I) (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    {s : ℝ} (hs : s ∈ I) :
    conn.covDerivAlong γ (unitNormal γ) s =
      (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) • unitTangent γ s := by
  simp only [CLConnection.covDerivAlong]
  change deriv (unitNormal γ) s +
      (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫) • unitTangent γ s +
      (conn.n (γ s) * ⟪unitTangent γ s, unitNormal γ s⟫) • conn.W = _
  rw [deriv_unitNormal_eq_neg_frenetCurvature_smul_unitTangent hI hγ2 hspeed hs,
    inner_unitTangent_unitNormal, mul_zero, zero_smul, add_zero, sub_smul, neg_smul]
  abel

/-- Tangential curvature $\kappa_t(s) = (m(\gamma(s)) + n(\gamma(s)))\langle W, T(s)\rangle$ of
a unit-speed curve $\gamma$ with respect to `conn` (Definition 1.2(1), `\eqref{d1}`). -/
def tangentialCurvature (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (conn.m (γ s) + conn.n (γ s)) * ⟪conn.W, unitTangent γ s⟫

/-- Geodesic curvature $\kappa_g(s) \ge 0$ of a unit-speed curve $\gamma$ with respect to `conn`
(Definition 1.2(2), `\eqref{d2}`):
$$\kappa_g(s) = \sqrt{(\kappa(s) + n(\gamma(s))\langle W, N(s)\rangle)^2 +
(m(\gamma(s))\langle W, N(s)\rangle - \kappa(s))^2}.$$ -/
def geodesicCurvature (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  Real.sqrt ((frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) ^ 2 +
    (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) ^ 2)

/-- A curve $\gamma$ is a geodesic on $I$ with respect to `conn` if $\kappa_g(s) = 0$ for all
$s \in I$ (Definition 1.2(2)). -/
def IsCLGeodesicOn (conn : CLConnection) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, geodesicCurvature conn γ s = 0

theorem tangentialCurvature_def (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    tangentialCurvature conn γ s =
      (conn.m (γ s) + conn.n (γ s)) * ⟪conn.W, unitTangent γ s⟫ := rfl

theorem geodesicCurvature_def (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    geodesicCurvature conn γ s =
      Real.sqrt ((frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) ^ 2 +
        (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) ^ 2) := rfl

theorem geodesicCurvature_nonneg (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    0 ≤ geodesicCurvature conn γ s :=
  Real.sqrt_nonneg _

theorem geodesicCurvature_sq (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (geodesicCurvature conn γ s) ^ 2 =
      (frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) ^ 2 +
        (conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s) ^ 2 := by
  rw [geodesicCurvature_def, Real.sq_sqrt (by positivity)]

theorem geodesicCurvature_eq_zero_iff (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    geodesicCurvature conn γ s = 0 ↔
      frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫ = 0 ∧
        conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s = 0 := by
  rw [geodesicCurvature_def, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- Geometric characterization of $\nabla$-geodesics (Section 1): $\kappa_g = 0$ on an open
interval $I$ if and only if $\nabla_T T$ is parallel to $T$ and $\nabla_T N = 0$ along $\gamma$. -/
theorem isCLGeodesicOn_iff_covDeriv (conn : CLConnection)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : IsOpen I) (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I) :
    IsCLGeodesicOn conn γ I ↔
      ∀ s ∈ I,
        conn.covDerivAlong γ (unitTangent γ) s =
            tangentialCurvature conn γ s • unitTangent γ s ∧
          conn.covDerivAlong γ (unitNormal γ) s = 0 := by
  constructor
  · intro hgeo s hs
    obtain ⟨h1, h2⟩ := (geodesicCurvature_eq_zero_iff conn γ s).mp (hgeo s hs)
    refine ⟨?_, ?_⟩
    · rw [conn.covDerivAlong_unitTangent hI hγ2 hspeed hs, h1, zero_smul, add_zero,
        tangentialCurvature_def]
    · rw [conn.covDerivAlong_unitNormal hI hγ2 hspeed hs, h2, zero_smul]
  · intro hcov s hs
    obtain ⟨hT, hN⟩ := hcov s hs
    rw [conn.covDerivAlong_unitTangent hI hγ2 hspeed hs, tangentialCurvature_def] at hT
    rw [conn.covDerivAlong_unitNormal hI hγ2 hspeed hs] at hN
    have h1 : frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫ = 0 := by
      have hsmul : (frenetCurvature γ s + conn.n (γ s) * ⟪conn.W, unitNormal γ s⟫) •
          unitNormal γ s = 0 := add_left_cancel (hT.trans (add_zero _).symm)
      rcases smul_eq_zero.mp hsmul with hc | hvec
      · exact hc
      · exfalso
        have hn : ‖unitNormal γ s‖ = 0 := by rw [hvec, norm_zero]
        rw [norm_unitNormal hspeed hs] at hn
        exact one_ne_zero hn
    have h2 : conn.m (γ s) * ⟪conn.W, unitNormal γ s⟫ - frenetCurvature γ s = 0 := by
      rcases smul_eq_zero.mp hN with hc | hvec
      · exact hc
      · exfalso
        have hn : ‖unitTangent γ s‖ = 0 := by rw [hvec, norm_zero]
        rw [norm_unitTangent hspeed hs] at hn
        exact one_ne_zero hn
    exact (geodesicCurvature_eq_zero_iff conn γ s).mpr ⟨h1, h2⟩

end Papers.arxiv_2606_26864

end
