module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqing Pan, Jiwei Jia, Lian Zhang,
   "Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric
   Identities", arXiv:2606.29195, https://arxiv.org/abs/2606.29195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Discrete 3D Surface Geometry and Boole Volume Identity (`arXiv:2606.29195`, Section 3.1–3.2)

This module formalizes the spatial finite element geometry and the Boole quadrature volume identity
for closed triangulated surfaces in `ℝ³` from Section 3.1–3.2 of Pan, Jia, and Zhang
(`arXiv:2606.29195`).

## Main declarations

* `Papers.arxiv_2606_29195.Vec3`, `Papers.arxiv_2606_29195.cross3D`: Euclidean `ℝ³` and its
  cross product with algebraic and inner-product identities.
* `Papers.arxiv_2606_29195.SurfaceMesh3D`, `Papers.arxiv_2606_29195.IsClosedSurfaceMesh`:
  combinatorial closed surface triangulations and alternating edge cancellation
  (`IsClosedSurfaceMesh.sum_edge_alternating`).
* `Papers.arxiv_2606_29195.orientedAreaVec3D`, `Papers.arxiv_2606_29195.triangleArea3D`,
  `Papers.arxiv_2606_29195.unitNormal3D`, `Papers.arxiv_2606_29195.massLumpedInner3D`,
  `Papers.arxiv_2606_29195.massLumpedInner3DVec`, `Papers.arxiv_2606_29195.surfaceGrad3D`,
  `Papers.arxiv_2606_29195.dirichletInner3D`, `Papers.arxiv_2606_29195.dirichletInner3DVec`,
  `Papers.arxiv_2606_29195.surfaceArea3D`, `Papers.arxiv_2606_29195.enclosedVolume3D`,
  `Papers.arxiv_2606_29195.volumeFluxPairing3D`: discrete 3D surface operators.
* `Papers.arxiv_2606_29195.quadInterp3D`, `Papers.arxiv_2606_29195.quadInterpDeriv3D`,
  `Papers.arxiv_2606_29195.hasDerivAt_enclosedVolume3D_quadInterp3D`,
  `Papers.arxiv_2606_29195.booleRule_eq_closedNewtonCotesRule_four`,
  `Papers.arxiv_2606_29195.enclosedVolume3D_sub_eq_boole`: quadratic surface interpolation,
  volume derivative formula, Boole's 5-point Newton–Cotes rule, and the exact discrete volume
  increment identity.
* `Papers.arxiv_2606_29195.octahedronMesh`, `Papers.arxiv_2606_29195.octahedronMap`:
  regular octahedron witness establishing closedness, nondegeneracy, and positive enclosed volume.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2606_29195

/-! ### Three-dimensional Euclidean vectors and cross product -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_vec3_eq (u v : Vec3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Cross product on `Vec3`, induced from `crossProduct` on `Fin 3 → ℝ`. -/
@[expose]
noncomputable def cross3D (a b : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ a) (EuclideanSpace.equiv (Fin 3) ℝ b))

/-- Definitional unfolding of `cross3D`. -/
theorem cross3D_def (a b : Vec3) :
    cross3D a b = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (crossProduct (EuclideanSpace.equiv (Fin 3) ℝ a) (EuclideanSpace.equiv (Fin 3) ℝ b)) :=
  rfl

/-- Zeroth coordinate of `cross3D a b`. -/
@[simp]
theorem cross3D_apply_zero (a b : Vec3) : cross3D a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3D, crossProduct, Matrix.cons_val_zero]

/-- First coordinate of `cross3D a b`. -/
@[simp]
theorem cross3D_apply_one (a b : Vec3) : cross3D a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3D, crossProduct, Matrix.cons_val_zero]

/-- Second coordinate of `cross3D a b`. -/
@[simp]
theorem cross3D_apply_two (a b : Vec3) : cross3D a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3D, crossProduct]

/-- The cross product of any vector with itself vanishes. -/
theorem cross3D_self (a : Vec3) : cross3D a a = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Anticommutativity of `cross3D`. -/
theorem cross3D_anticomm (a b : Vec3) : cross3D a b = -cross3D b a := by
  ext i; fin_cases i <;> simp <;> ring

/-- `cross3D a b` is orthogonal to `a`. -/
theorem inner_cross3D_self_left (a b : Vec3) : inner ℝ (cross3D a b) a = 0 := by
  rw [inner_vec3_eq]; simp; ring

/-- `cross3D a b` is orthogonal to `b`. -/
theorem inner_cross3D_self_right (a b : Vec3) : inner ℝ (cross3D a b) b = 0 := by
  rw [inner_vec3_eq]; simp; ring

/-- Cyclic invariance of the scalar triple product `⟪a, b × c⟫ = ⟪b, c × a⟫`. -/
theorem inner_cross3D_cyclic (a b c : Vec3) :
    inner ℝ a (cross3D b c) = inner ℝ b (cross3D c a) := by
  simp only [inner_vec3_eq, cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]; ring

/-- Left additivity of `cross3D`. -/
theorem cross3D_add_left (a b c : Vec3) : cross3D (a + b) c = cross3D a c + cross3D b c := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of `cross3D`. -/
theorem cross3D_add_right (a b c : Vec3) : cross3D a (b + c) = cross3D a b + cross3D a c := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left subtractivity of `cross3D`. -/
theorem cross3D_sub_left (a b c : Vec3) : cross3D (a - b) c = cross3D a c - cross3D b c := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right subtractivity of `cross3D`. -/
theorem cross3D_sub_right (a b c : Vec3) : cross3D a (b - c) = cross3D a b - cross3D a c := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar linearity of `cross3D`. -/
theorem cross3D_smul_left (r : ℝ) (a b : Vec3) : cross3D (r • a) b = r • cross3D a b := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right scalar linearity of `cross3D`. -/
theorem cross3D_smul_right (r : ℝ) (a b : Vec3) : cross3D a (r • b) = r • cross3D a b := by
  ext i; fin_cases i <;> simp <;> ring

/-! ### Triangulated closed surface meshes -/

/-- A combinatorial triangle mesh with `K` vertices and `J` oriented triangular faces. -/
structure SurfaceMesh3D (K J : ℕ) where
  /-- Ordered vertex indices `(v₀, v₁, v₂)` of each triangle `j : Fin J`. -/
  triVert : Fin J → Fin 3 → Fin K

/-- A triangle mesh is closed when every directed edge `(u, v)` appears with the same total
multiplicity as its opposite `(v, u)` across all oriented boundary cycles. -/
@[expose]
def IsClosedSurfaceMesh {K J : ℕ} (M : SurfaceMesh3D K J) : Prop :=
  ∀ e : Fin K × Fin K,
    (∑ j : Fin J,
      ((if (M.triVert j 0, M.triVert j 1) = e then (1 : ℤ) else 0) +
       (if (M.triVert j 1, M.triVert j 2) = e then 1 else 0) +
       (if (M.triVert j 2, M.triVert j 0) = e then 1 else 0))) =
    (∑ j : Fin J,
      ((if (M.triVert j 1, M.triVert j 0) = e then (1 : ℤ) else 0) +
       (if (M.triVert j 2, M.triVert j 1) = e then 1 else 0) +
       (if (M.triVert j 0, M.triVert j 2) = e then 1 else 0)))

/-- Definitional unfolding of `IsClosedSurfaceMesh`. -/
theorem isClosedSurfaceMesh_def {K J : ℕ} (M : SurfaceMesh3D K J) :
    IsClosedSurfaceMesh M =
      (∀ e : Fin K × Fin K,
        (∑ j : Fin J,
          ((if (M.triVert j 0, M.triVert j 1) = e then (1 : ℤ) else 0) +
           (if (M.triVert j 1, M.triVert j 2) = e then 1 else 0) +
           (if (M.triVert j 2, M.triVert j 0) = e then 1 else 0))) =
        (∑ j : Fin J,
          ((if (M.triVert j 1, M.triVert j 0) = e then (1 : ℤ) else 0) +
           (if (M.triVert j 2, M.triVert j 1) = e then 1 else 0) +
           (if (M.triVert j 0, M.triVert j 2) = e then 1 else 0)))) :=
  rfl

/-- Characterization of `IsClosedSurfaceMesh`. -/
@[simp]
theorem isClosedSurfaceMesh_iff {K J : ℕ} (M : SurfaceMesh3D K J) :
    IsClosedSurfaceMesh M ↔
      ∀ e : Fin K × Fin K,
        (∑ j : Fin J,
          ((if (M.triVert j 0, M.triVert j 1) = e then (1 : ℤ) else 0) +
           (if (M.triVert j 1, M.triVert j 2) = e then 1 else 0) +
           (if (M.triVert j 2, M.triVert j 0) = e then 1 else 0))) =
        (∑ j : Fin J,
          ((if (M.triVert j 1, M.triVert j 0) = e then (1 : ℤ) else 0) +
           (if (M.triVert j 2, M.triVert j 1) = e then 1 else 0) +
           (if (M.triVert j 0, M.triVert j 2) = e then 1 else 0))) :=
  Iff.rfl

private lemma edge_alt_expand {K : ℕ} (ω : Fin K → Fin K → ℝ) (hω : ∀ a b, ω a b = -ω b a)
    (a b : Fin K) :
    ω a b = (1 / 2 : ℝ) * ∑ e : Fin K × Fin K,
      ((if (a, b) = e then (1 : ℝ) else 0) - (if (b, a) = e then (1 : ℝ) else 0)) * ω e.1 e.2 := by
  have h1 : (∑ e : Fin K × Fin K, (if (a, b) = e then (1 : ℝ) else 0) * ω e.1 e.2) = ω a b := by
    simp_rw [eq_comm (a := (a, b)), ite_mul, one_mul, zero_mul]
    simp
  have h2 : (∑ e : Fin K × Fin K, (if (b, a) = e then (1 : ℝ) else 0) * ω e.1 e.2) = ω b a := by
    simp_rw [eq_comm (a := (b, a)), ite_mul, one_mul, zero_mul]
    simp
  simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, hω b a]
  ring

/-- **Closed-mesh edge cancellation**: on a closed surface mesh, the sum of any antisymmetric
edge function `ω` around all oriented triangle boundaries vanishes. -/
theorem IsClosedSurfaceMesh.sum_edge_alternating {K J : ℕ} {M : SurfaceMesh3D K J}
    (hM : IsClosedSurfaceMesh M) (ω : Fin K → Fin K → ℝ) (hω : ∀ a b, ω a b = -ω b a) :
    ∑ j : Fin J,
      (ω (M.triVert j 0) (M.triVert j 1) +
       ω (M.triVert j 1) (M.triVert j 2) +
       ω (M.triVert j 2) (M.triVert j 0)) = 0 := by
  have hterm : ∀ j : Fin J,
      ω (M.triVert j 0) (M.triVert j 1) +
        ω (M.triVert j 1) (M.triVert j 2) +
        ω (M.triVert j 2) (M.triVert j 0) =
      (1 / 2 : ℝ) * ∑ e : Fin K × Fin K,
        (((if (M.triVert j 0, M.triVert j 1) = e then (1 : ℝ) else 0) +
          (if (M.triVert j 1, M.triVert j 2) = e then 1 else 0) +
          (if (M.triVert j 2, M.triVert j 0) = e then 1 else 0)) -
         ((if (M.triVert j 1, M.triVert j 0) = e then (1 : ℝ) else 0) +
          (if (M.triVert j 2, M.triVert j 1) = e then 1 else 0) +
          (if (M.triVert j 0, M.triVert j 2) = e then 1 else 0))) * ω e.1 e.2 := by
    intro j
    rw [edge_alt_expand ω hω (M.triVert j 0) (M.triVert j 1),
      edge_alt_expand ω hω (M.triVert j 1) (M.triVert j 2),
      edge_alt_expand ω hω (M.triVert j 2) (M.triVert j 0)]
    simp_rw [← mul_add, ← Finset.sum_add_distrib, ← add_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∀ e : Fin K × Fin K,
      (∑ j : Fin J,
        (((if (M.triVert j 0, M.triVert j 1) = e then (1 : ℝ) else 0) +
          (if (M.triVert j 1, M.triVert j 2) = e then 1 else 0) +
          (if (M.triVert j 2, M.triVert j 0) = e then 1 else 0)) -
         ((if (M.triVert j 1, M.triVert j 0) = e then (1 : ℝ) else 0) +
          (if (M.triVert j 2, M.triVert j 1) = e then 1 else 0) +
          (if (M.triVert j 0, M.triVert j 2) = e then 1 else 0))) * ω e.1 e.2) = 0 := by
    intro e
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    have he := congrArg (Int.cast (R := ℝ)) (hM e)
    push_cast at he
    rw [he, sub_self, zero_mul]
  simp [hzero]

/-! ### Nodal maps and discrete 3D surface operators -/

/-- Piecewise linear vector-valued nodal map on `K` mesh vertices. -/
abbrev NodalMap3D (K : ℕ) := Fin K → Vec3

/-- Piecewise linear scalar finite element field on `K` mesh vertices. -/
abbrev ScalarField3D (K : ℕ) := Fin K → ℝ

/-- Oriented area vector `𝒥_j(Z) = (z_{j1} - z_{j0}) × (z_{j2} - z_{j0})` of triangle `j`. -/
@[expose]
noncomputable def orientedAreaVec3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (j : Fin J) : Vec3 :=
  cross3D (Z (M.triVert j 1) - Z (M.triVert j 0)) (Z (M.triVert j 2) - Z (M.triVert j 0))

/-- Definitional unfolding of `orientedAreaVec3D`. -/
theorem orientedAreaVec3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    orientedAreaVec3D M Z = fun j ↦
      cross3D (Z (M.triVert j 1) - Z (M.triVert j 0)) (Z (M.triVert j 2) - Z (M.triVert j 0)) :=
  rfl

/-- Pointwise evaluation of `orientedAreaVec3D`. -/
@[simp]
theorem orientedAreaVec3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) (j : Fin J) :
    orientedAreaVec3D M Z j =
      cross3D (Z (M.triVert j 1) - Z (M.triVert j 0)) (Z (M.triVert j 2) - Z (M.triVert j 0)) :=
  rfl

/-- Surface area `|σ_j(Z)| = ½ ‖𝒥_j(Z)‖` of triangle `j`. -/
@[expose]
noncomputable def triangleArea3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (j : Fin J) : ℝ :=
  (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖

/-- Definitional unfolding of `triangleArea3D`. -/
theorem triangleArea3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    triangleArea3D M Z = fun j ↦ (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖ :=
  rfl

/-- Pointwise evaluation of `triangleArea3D`. -/
@[simp]
theorem triangleArea3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) (j : Fin J) :
    triangleArea3D M Z j = (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖ :=
  rfl

/-- Nondegeneracy predicate requiring every triangle `j` to have nonzero oriented area vector. -/
@[expose]
def IsNondegenerateSurface3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) : Prop :=
  ∀ j : Fin J, orientedAreaVec3D M Z j ≠ 0

/-- Definitional unfolding of `IsNondegenerateSurface3D`. -/
theorem isNondegenerateSurface3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    IsNondegenerateSurface3D M Z = (∀ j : Fin J, orientedAreaVec3D M Z j ≠ 0) :=
  rfl

/-- Characterization of `IsNondegenerateSurface3D`. -/
@[simp]
theorem isNondegenerateSurface3D_iff {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    IsNondegenerateSurface3D M Z ↔ ∀ j : Fin J, orientedAreaVec3D M Z j ≠ 0 :=
  Iff.rfl

/-- Elementwise unit normal `n_j(Z) = ‖𝒥_j(Z)‖⁻¹ • 𝒥_j(Z)` on triangle `j`. -/
@[expose]
noncomputable def unitNormal3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (j : Fin J) : Vec3 :=
  ‖orientedAreaVec3D M Z j‖⁻¹ • orientedAreaVec3D M Z j

/-- Definitional unfolding of `unitNormal3D`. -/
theorem unitNormal3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    unitNormal3D M Z = fun j ↦ ‖orientedAreaVec3D M Z j‖⁻¹ • orientedAreaVec3D M Z j :=
  rfl

/-- Pointwise evaluation of `unitNormal3D`. -/
@[simp]
theorem unitNormal3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) (j : Fin J) :
    unitNormal3D M Z j = ‖orientedAreaVec3D M Z j‖⁻¹ • orientedAreaVec3D M Z j :=
  rfl

/-- Scalar mass-lumped inner product `(u, v)^h_{S_Z}` on the discrete surface `S_Z`. -/
@[expose]
noncomputable def massLumpedInner3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (u v : ScalarField3D K) : ℝ :=
  (1 / 3 : ℝ) * ∑ j : Fin J,
    triangleArea3D M Z j * ∑ k : Fin 3, u (M.triVert j k) * v (M.triVert j k)

/-- Definitional unfolding of `massLumpedInner3D`. -/
theorem massLumpedInner3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    massLumpedInner3D M Z = fun u v ↦
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, u (M.triVert j k) * v (M.triVert j k) :=
  rfl

/-- Evaluation of `massLumpedInner3D`. -/
@[simp]
theorem massLumpedInner3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (u v : ScalarField3D K) :
    massLumpedInner3D M Z u v =
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, u (M.triVert j k) * v (M.triVert j k) :=
  rfl

/-- Vector-valued mass-lumped inner product `(U, V)^h_{S_Z}` on the discrete surface `S_Z`. -/
@[expose]
noncomputable def massLumpedInner3DVec {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (U V : NodalMap3D K) : ℝ :=
  (1 / 3 : ℝ) * ∑ j : Fin J,
    triangleArea3D M Z j * ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (V (M.triVert j k))

/-- Definitional unfolding of `massLumpedInner3DVec`. -/
theorem massLumpedInner3DVec_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    massLumpedInner3DVec M Z = fun U V ↦
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (V (M.triVert j k)) :=
  rfl

/-- Evaluation of `massLumpedInner3DVec`. -/
@[simp]
theorem massLumpedInner3DVec_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (U V : NodalMap3D K) :
    massLumpedInner3DVec M Z U V =
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (V (M.triVert j k)) :=
  rfl

/-- Discrete surface gradient `(∇_{S_Z} f)|_{σ_j(Z)}` of a scalar finite element field `f`. -/
@[expose]
noncomputable def surfaceGrad3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (f : ScalarField3D K) (j : Fin J) : Vec3 :=
  ‖orientedAreaVec3D M Z j‖⁻¹ •
    cross3D
      (f (M.triVert j 0) • (Z (M.triVert j 2) - Z (M.triVert j 1)) +
       f (M.triVert j 1) • (Z (M.triVert j 0) - Z (M.triVert j 2)) +
       f (M.triVert j 2) • (Z (M.triVert j 1) - Z (M.triVert j 0)))
      (unitNormal3D M Z j)

/-- Definitional unfolding of `surfaceGrad3D`. -/
theorem surfaceGrad3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    surfaceGrad3D M Z = fun f j ↦
      ‖orientedAreaVec3D M Z j‖⁻¹ •
        cross3D
          (f (M.triVert j 0) • (Z (M.triVert j 2) - Z (M.triVert j 1)) +
           f (M.triVert j 1) • (Z (M.triVert j 0) - Z (M.triVert j 2)) +
           f (M.triVert j 2) • (Z (M.triVert j 1) - Z (M.triVert j 0)))
          (unitNormal3D M Z j) :=
  rfl

/-- Pointwise evaluation of `surfaceGrad3D`. -/
@[simp]
theorem surfaceGrad3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (f : ScalarField3D K) (j : Fin J) :
    surfaceGrad3D M Z f j =
      ‖orientedAreaVec3D M Z j‖⁻¹ •
        cross3D
          (f (M.triVert j 0) • (Z (M.triVert j 2) - Z (M.triVert j 1)) +
           f (M.triVert j 1) • (Z (M.triVert j 0) - Z (M.triVert j 2)) +
           f (M.triVert j 2) • (Z (M.triVert j 1) - Z (M.triVert j 0)))
          (unitNormal3D M Z j) :=
  rfl

/-- Scalar surface Dirichlet inner product `(∇_{S_Z} f, ∇_{S_Z} g)_{S_Z}`. -/
@[expose]
noncomputable def dirichletInner3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (f g : ScalarField3D K) : ℝ :=
  ∑ j : Fin J, triangleArea3D M Z j * inner ℝ (surfaceGrad3D M Z f j) (surfaceGrad3D M Z g j)

/-- Definitional unfolding of `dirichletInner3D`. -/
theorem dirichletInner3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    dirichletInner3D M Z = fun f g ↦
      ∑ j : Fin J, triangleArea3D M Z j * inner ℝ (surfaceGrad3D M Z f j) (surfaceGrad3D M Z g j) :=
  rfl

/-- Evaluation of `dirichletInner3D`. -/
@[simp]
theorem dirichletInner3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (f g : ScalarField3D K) :
    dirichletInner3D M Z f g =
      ∑ j : Fin J, triangleArea3D M Z j * inner ℝ (surfaceGrad3D M Z f j) (surfaceGrad3D M Z g j) :=
  rfl

/-- Componentwise vector surface Dirichlet inner product `(∇_{S_Z} U, ∇_{S_Z} V)_{S_Z}`. -/
@[expose]
noncomputable def dirichletInner3DVec {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (U V : NodalMap3D K) : ℝ :=
  ∑ j : Fin J, triangleArea3D M Z j *
    ∑ l : Fin 3, inner ℝ (surfaceGrad3D M Z (fun v ↦ U v l) j) (surfaceGrad3D M Z (fun v ↦ V v l) j)

/-- Definitional unfolding of `dirichletInner3DVec`. -/
theorem dirichletInner3DVec_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    dirichletInner3DVec M Z = fun U V ↦
      ∑ j : Fin J, triangleArea3D M Z j *
        ∑ l : Fin 3,
          inner ℝ (surfaceGrad3D M Z (fun v ↦ U v l) j) (surfaceGrad3D M Z (fun v ↦ V v l) j) :=
  rfl

/-- Evaluation of `dirichletInner3DVec`. -/
@[simp]
theorem dirichletInner3DVec_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (U V : NodalMap3D K) :
    dirichletInner3DVec M Z U V =
      ∑ j : Fin J, triangleArea3D M Z j *
        ∑ l : Fin 3,
          inner ℝ (surfaceGrad3D M Z (fun v ↦ U v l) j) (surfaceGrad3D M Z (fun v ↦ V v l) j) :=
  rfl

/-- Discrete surface area `A(Z) = ∑_j |σ_j(Z)|`. -/
@[expose]
noncomputable def surfaceArea3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) : ℝ :=
  ∑ j : Fin J, triangleArea3D M Z j

/-- Definitional unfolding of `surfaceArea3D`. -/
theorem surfaceArea3D_def {K J : ℕ} (M : SurfaceMesh3D K J) :
    surfaceArea3D M = fun Z ↦ ∑ j : Fin J, triangleArea3D M Z j :=
  rfl

/-- Evaluation of `surfaceArea3D`. -/
@[simp]
theorem surfaceArea3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    surfaceArea3D M Z = ∑ j : Fin J, triangleArea3D M Z j :=
  rfl

/-- Discrete enclosed volume `V(Z) = (1 / 18) ∑_j ∑_{k=0}^2 z_{jk} · 𝒥_j(Z)`. -/
@[expose]
noncomputable def enclosedVolume3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) : ℝ :=
  (1 / 18 : ℝ) * ∑ j : Fin J, ∑ k : Fin 3, inner ℝ (Z (M.triVert j k)) (orientedAreaVec3D M Z j)

/-- Definitional unfolding of `enclosedVolume3D`. -/
theorem enclosedVolume3D_def {K J : ℕ} (M : SurfaceMesh3D K J) :
    enclosedVolume3D M = fun Z ↦
      (1 / 18 : ℝ) *
        ∑ j : Fin J, ∑ k : Fin 3, inner ℝ (Z (M.triVert j k)) (orientedAreaVec3D M Z j) :=
  rfl

/-- Evaluation of `enclosedVolume3D`. -/
@[simp]
theorem enclosedVolume3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    enclosedVolume3D M Z =
      (1 / 18 : ℝ) *
        ∑ j : Fin J, ∑ k : Fin 3, inner ℝ (Z (M.triVert j k)) (orientedAreaVec3D M Z j) :=
  rfl

/-- Discrete volume-flux pairing `(1 / 6) ∑_j ∑_{k=0}^2 U(q_{jk}) · 𝒥_j(Z)`. -/
@[expose]
noncomputable def volumeFluxPairing3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (U Z : NodalMap3D K) : ℝ :=
  (1 / 6 : ℝ) * ∑ j : Fin J, ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)

/-- Definitional unfolding of `volumeFluxPairing3D`. -/
theorem volumeFluxPairing3D_def {K J : ℕ} (M : SurfaceMesh3D K J) :
    volumeFluxPairing3D M = fun U Z ↦
      (1 / 6 : ℝ) *
        ∑ j : Fin J, ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j) :=
  rfl

/-- Evaluation of `volumeFluxPairing3D`. -/
@[simp]
theorem volumeFluxPairing3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (U Z : NodalMap3D K) :
    volumeFluxPairing3D M U Z =
      (1 / 6 : ℝ) *
        ∑ j : Fin J, ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j) :=
  rfl

/-! ### Quadratic interpolation and Boole's volume identity -/

/-- Quadratic Lagrange interpolation path `X^h(α)` through `X^{m-1}`, `X^m`, `X^{m+1}` at
`α = 0, 1/2, 1`. -/
@[expose]
noncomputable def quadInterp3D {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (α : ℝ) : NodalMap3D K :=
  fun v ↦
    (2 * α ^ 2 - 3 * α + 1) • Xm1 v + (-4 * α ^ 2 + 4 * α) • Xm v + (2 * α ^ 2 - α) • Xp1 v

/-- Definitional unfolding of `quadInterp3D`. -/
theorem quadInterp3D_def {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterp3D Xm1 Xm Xp1 = fun α v ↦
      (2 * α ^ 2 - 3 * α + 1) • Xm1 v + (-4 * α ^ 2 + 4 * α) • Xm v + (2 * α ^ 2 - α) • Xp1 v :=
  rfl

/-- Pointwise evaluation of `quadInterp3D`. -/
@[simp]
theorem quadInterp3D_apply {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (α : ℝ) (v : Fin K) :
    quadInterp3D Xm1 Xm Xp1 α v =
      (2 * α ^ 2 - 3 * α + 1) • Xm1 v + (-4 * α ^ 2 + 4 * α) • Xm v + (2 * α ^ 2 - α) • Xp1 v :=
  rfl

/-- Derivative `∂_α X^h(α)` of the quadratic interpolation path `quadInterp3D`. -/
@[expose]
noncomputable def quadInterpDeriv3D {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (α : ℝ) : NodalMap3D K :=
  fun v ↦ (4 * α - 3) • Xm1 v + (-8 * α + 4) • Xm v + (4 * α - 1) • Xp1 v

/-- Definitional unfolding of `quadInterpDeriv3D`. -/
theorem quadInterpDeriv3D_def {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterpDeriv3D Xm1 Xm Xp1 = fun α v ↦
      (4 * α - 3) • Xm1 v + (-8 * α + 4) • Xm v + (4 * α - 1) • Xp1 v :=
  rfl

/-- Pointwise evaluation of `quadInterpDeriv3D`. -/
@[simp]
theorem quadInterpDeriv3D_apply {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (α : ℝ) (v : Fin K) :
    quadInterpDeriv3D Xm1 Xm Xp1 α v =
      (4 * α - 3) • Xm1 v + (-8 * α + 4) • Xm v + (4 * α - 1) • Xp1 v :=
  rfl

/-- Half-step interpolated geometry `X^{m - 1/2} = X^h(1/4)`. -/
@[expose]
noncomputable def halfStepGeomMinus3D {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) : NodalMap3D K :=
  fun v ↦ (3 / 8 : ℝ) • Xm1 v + (3 / 4 : ℝ) • Xm v - (1 / 8 : ℝ) • Xp1 v

/-- Definitional unfolding of `halfStepGeomMinus3D`. -/
theorem halfStepGeomMinus3D_def {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    halfStepGeomMinus3D Xm1 Xm Xp1 = fun v ↦
      (3 / 8 : ℝ) • Xm1 v + (3 / 4 : ℝ) • Xm v - (1 / 8 : ℝ) • Xp1 v :=
  rfl

/-- Pointwise evaluation of `halfStepGeomMinus3D`. -/
@[simp]
theorem halfStepGeomMinus3D_apply {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K) :
    halfStepGeomMinus3D Xm1 Xm Xp1 v =
      (3 / 8 : ℝ) • Xm1 v + (3 / 4 : ℝ) • Xm v - (1 / 8 : ℝ) • Xp1 v :=
  rfl

/-- Half-step interpolated geometry `X^{m + 1/2} = X^h(3/4)`. -/
@[expose]
noncomputable def halfStepGeomPlus3D {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) : NodalMap3D K :=
  fun v ↦ -(1 / 8 : ℝ) • Xm1 v + (3 / 4 : ℝ) • Xm v + (3 / 8 : ℝ) • Xp1 v

/-- Definitional unfolding of `halfStepGeomPlus3D`. -/
theorem halfStepGeomPlus3D_def {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    halfStepGeomPlus3D Xm1 Xm Xp1 = fun v ↦
      -(1 / 8 : ℝ) • Xm1 v + (3 / 4 : ℝ) • Xm v + (3 / 8 : ℝ) • Xp1 v :=
  rfl

/-- Pointwise evaluation of `halfStepGeomPlus3D`. -/
@[simp]
theorem halfStepGeomPlus3D_apply {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K) :
    halfStepGeomPlus3D Xm1 Xm Xp1 v =
      -(1 / 8 : ℝ) • Xm1 v + (3 / 4 : ℝ) • Xm v + (3 / 8 : ℝ) • Xp1 v :=
  rfl

/-- Value of `quadInterp3D` at `α = 0`. -/
theorem quadInterp3D_zero {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterp3D Xm1 Xm Xp1 0 = Xm1 := by
  funext v; ext i; fin_cases i <;> simp

/-- Value of `quadInterp3D` at `α = 1 / 4`. -/
theorem quadInterp3D_quarter {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterp3D Xm1 Xm Xp1 (1 / 4) = halfStepGeomMinus3D Xm1 Xm Xp1 := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterp3D` at `α = 1 / 2`. -/
theorem quadInterp3D_half {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterp3D Xm1 Xm Xp1 (1 / 2) = Xm := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterp3D` at `α = 3 / 4`. -/
theorem quadInterp3D_threeQuarters {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterp3D Xm1 Xm Xp1 (3 / 4) = halfStepGeomPlus3D Xm1 Xm Xp1 := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterp3D` at `α = 1`. -/
theorem quadInterp3D_one {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterp3D Xm1 Xm Xp1 1 = Xp1 := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterpDeriv3D` at `α = 0`. -/
theorem quadInterpDeriv3D_zero {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterpDeriv3D Xm1 Xm Xp1 0 = fun v ↦ -Xp1 v + (4 : ℝ) • Xm v - (3 : ℝ) • Xm1 v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterpDeriv3D` at `α = 1 / 4`. -/
theorem quadInterpDeriv3D_quarter {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterpDeriv3D Xm1 Xm Xp1 (1 / 4) = fun v ↦ (2 : ℝ) • Xm v - (2 : ℝ) • Xm1 v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterpDeriv3D` at `α = 1 / 2`. -/
theorem quadInterpDeriv3D_half {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterpDeriv3D Xm1 Xm Xp1 (1 / 2) = fun v ↦ Xp1 v - Xm1 v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterpDeriv3D` at `α = 3 / 4`. -/
theorem quadInterpDeriv3D_threeQuarters {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterpDeriv3D Xm1 Xm Xp1 (3 / 4) = fun v ↦ (2 : ℝ) • Xp1 v - (2 : ℝ) • Xm v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Value of `quadInterpDeriv3D` at `α = 1`. -/
theorem quadInterpDeriv3D_one {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) :
    quadInterpDeriv3D Xm1 Xm Xp1 1 = fun v ↦ (3 : ℝ) • Xp1 v - (4 : ℝ) • Xm v + Xm1 v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

private lemma quadInterp3D_coord {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K) (i : Fin 3)
    (α : ℝ) :
    quadInterp3D Xm1 Xm Xp1 α v i =
      (2 * α ^ 2 - 3 * α + 1) * Xm1 v i + (-4 * α ^ 2 + 4 * α) * Xm v i +
        (2 * α ^ 2 - α) * Xp1 v i := by
  simp

private lemma quadInterpDeriv3D_coord {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K)
    (i : Fin 3) (α : ℝ) :
    quadInterpDeriv3D Xm1 Xm Xp1 α v i =
      (4 * α - 3) * Xm1 v i + (-8 * α + 4) * Xm v i + (4 * α - 1) * Xp1 v i := by
  simp

private lemma hasDerivAt_quadInterp3D_coord {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K)
    (i : Fin 3) (α : ℝ) :
    HasDerivAt (fun t ↦ quadInterp3D Xm1 Xm Xp1 t v i) (quadInterpDeriv3D Xm1 Xm Xp1 α v i) α := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * α) α := by
    simpa using hasDerivAt_pow 2 α
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 α := hasDerivAt_id α
  have hc1 : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2 - 3 * t + 1) * Xm1 v i)
      ((4 * α - 3) * Xm1 v i) α := by
    convert (((hsq.const_mul 2).sub (hid.const_mul 3)).add_const 1).mul_const (Xm1 v i) using 1
    ring
  have hc2 : HasDerivAt (fun t : ℝ ↦ (-4 * t ^ 2 + 4 * t) * Xm v i)
      ((-8 * α + 4) * Xm v i) α := by
    convert ((hsq.const_mul (-4)).add (hid.const_mul 4)).mul_const (Xm v i) using 1
    ring
  have hc3 : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2 - t) * Xp1 v i)
      ((4 * α - 1) * Xp1 v i) α := by
    convert ((hsq.const_mul 2).sub hid).mul_const (Xp1 v i) using 1
    ring
  convert (hc1.add hc2).add hc3 using 1
  · ext t; simp
  · simp

private lemma hasDerivAt_triple_coord {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K)
    (u v w : Fin K) (i₁ i₂ i₃ : Fin 3) (α : ℝ) :
    HasDerivAt
      (fun t ↦ quadInterp3D Xm1 Xm Xp1 t u i₁ *
        (quadInterp3D Xm1 Xm Xp1 t v i₂ * quadInterp3D Xm1 Xm Xp1 t w i₃))
      (quadInterpDeriv3D Xm1 Xm Xp1 α u i₁ *
        (quadInterp3D Xm1 Xm Xp1 α v i₂ * quadInterp3D Xm1 Xm Xp1 α w i₃) +
       quadInterp3D Xm1 Xm Xp1 α u i₁ *
        (quadInterpDeriv3D Xm1 Xm Xp1 α v i₂ * quadInterp3D Xm1 Xm Xp1 α w i₃ +
         quadInterp3D Xm1 Xm Xp1 α v i₂ * quadInterpDeriv3D Xm1 Xm Xp1 α w i₃)) α := by
  have hu := hasDerivAt_quadInterp3D_coord Xm1 Xm Xp1 u i₁ α
  have hv := hasDerivAt_quadInterp3D_coord Xm1 Xm Xp1 v i₂ α
  have hw := hasDerivAt_quadInterp3D_coord Xm1 Xm Xp1 w i₃ α
  exact hu.mul (hv.mul hw)

private lemma hasDerivAt_vertex_area_pairing {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K)
    (a b c d : Fin K) (α : ℝ) :
    HasDerivAt
      (fun t ↦ inner ℝ (quadInterp3D Xm1 Xm Xp1 t d)
        (cross3D (quadInterp3D Xm1 Xm Xp1 t b - quadInterp3D Xm1 Xm Xp1 t a)
                 (quadInterp3D Xm1 Xm Xp1 t c - quadInterp3D Xm1 Xm Xp1 t a)))
      (inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α d)
        (cross3D (quadInterp3D Xm1 Xm Xp1 α b - quadInterp3D Xm1 Xm Xp1 α a)
                 (quadInterp3D Xm1 Xm Xp1 α c - quadInterp3D Xm1 Xm Xp1 α a)) +
       inner ℝ (quadInterp3D Xm1 Xm Xp1 α d)
        (cross3D (quadInterpDeriv3D Xm1 Xm Xp1 α b - quadInterpDeriv3D Xm1 Xm Xp1 α a)
                 (quadInterp3D Xm1 Xm Xp1 α c - quadInterp3D Xm1 Xm Xp1 α a) +
         cross3D (quadInterp3D Xm1 Xm Xp1 α b - quadInterp3D Xm1 Xm Xp1 α a)
                 (quadInterpDeriv3D Xm1 Xm Xp1 α c - quadInterpDeriv3D Xm1 Xm Xp1 α a))) α := by
  have h012 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b c 0 1 2 α
  have h010 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b a 0 1 2 α
  have h002 := hasDerivAt_triple_coord Xm1 Xm Xp1 d a c 0 1 2 α
  have h021 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b c 0 2 1 α
  have h020 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b a 0 2 1 α
  have h001 := hasDerivAt_triple_coord Xm1 Xm Xp1 d a c 0 2 1 α
  have h120 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b c 1 2 0 α
  have h120' := hasDerivAt_triple_coord Xm1 Xm Xp1 d b a 1 2 0 α
  have h100 := hasDerivAt_triple_coord Xm1 Xm Xp1 d a c 1 2 0 α
  have h102 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b c 1 0 2 α
  have h102' := hasDerivAt_triple_coord Xm1 Xm Xp1 d b a 1 0 2 α
  have h102'' := hasDerivAt_triple_coord Xm1 Xm Xp1 d a c 1 0 2 α
  have h201 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b c 2 0 1 α
  have h201' := hasDerivAt_triple_coord Xm1 Xm Xp1 d b a 2 0 1 α
  have h201'' := hasDerivAt_triple_coord Xm1 Xm Xp1 d a c 2 0 1 α
  have h210 := hasDerivAt_triple_coord Xm1 Xm Xp1 d b c 2 1 0 α
  have h210' := hasDerivAt_triple_coord Xm1 Xm Xp1 d b a 2 1 0 α
  have h210'' := hasDerivAt_triple_coord Xm1 Xm Xp1 d a c 2 1 0 α
  have hsum :=
    ((((h012.sub h010).sub h002).sub ((h021.sub h020).sub h001)).add
     (((h120.sub h120').sub h100).sub ((h102.sub h102').sub h102''))).add
     (((h201.sub h201').sub h201'').sub ((h210.sub h210').sub h210''))
  convert hsum using 1
  · ext t
    simp only [inner_vec3_eq, cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.sub_apply, Pi.add_apply, Pi.sub_apply]
    ring
  · simp only [inner_vec3_eq, cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.add_apply, PiLp.sub_apply]
    ring

private lemma triangle_volume_deriv_decomp (z₀ z₁ z₂ dz₀ dz₁ dz₂ : Vec3) :
    (inner ℝ dz₀ (cross3D (z₁ - z₀) (z₂ - z₀)) +
     inner ℝ z₀ (cross3D (dz₁ - dz₀) (z₂ - z₀) + cross3D (z₁ - z₀) (dz₂ - dz₀))) +
    (inner ℝ dz₁ (cross3D (z₁ - z₀) (z₂ - z₀)) +
     inner ℝ z₁ (cross3D (dz₁ - dz₀) (z₂ - z₀) + cross3D (z₁ - z₀) (dz₂ - dz₀))) +
    (inner ℝ dz₂ (cross3D (z₁ - z₀) (z₂ - z₀)) +
     inner ℝ z₂ (cross3D (dz₁ - dz₀) (z₂ - z₀) + cross3D (z₁ - z₀) (dz₂ - dz₀))) =
    3 * (inner ℝ dz₀ (cross3D (z₁ - z₀) (z₂ - z₀)) +
         inner ℝ dz₁ (cross3D (z₁ - z₀) (z₂ - z₀)) +
         inner ℝ dz₂ (cross3D (z₁ - z₀) (z₂ - z₀))) -
    3 * (inner ℝ (dz₀ + dz₁) (cross3D z₀ z₁) +
         inner ℝ (dz₁ + dz₂) (cross3D z₁ z₂) +
         inner ℝ (dz₂ + dz₀) (cross3D z₂ z₀)) := by
  simp only [inner_vec3_eq, cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
    PiLp.add_apply, PiLp.sub_apply]
  ring

/-- **Volume derivative formula (`eq:dV-dalpha`)**: along the quadratic interpolation path
`quadInterp3D Xm1 Xm Xp1 α` on a closed surface mesh `M`,
`d/dα V(X^h(α)) = (1/6) ∑_j ∑_{k=0}^2 ∂_α X^h(α)(q_{jk}) · 𝒥_j(X^h(α))`. -/
theorem hasDerivAt_enclosedVolume3D_quadInterp3D {K J : ℕ} {M : SurfaceMesh3D K J}
    (hM : IsClosedSurfaceMesh M) (Xm1 Xm Xp1 : NodalMap3D K) (α : ℝ) :
    HasDerivAt (fun t ↦ enclosedVolume3D M (quadInterp3D Xm1 Xm Xp1 t))
      (volumeFluxPairing3D M (quadInterpDeriv3D Xm1 Xm Xp1 α) (quadInterp3D Xm1 Xm Xp1 α)) α := by
  have htri : ∀ j : Fin J,
      HasDerivAt
        (fun t ↦ ∑ k : Fin 3,
          inner ℝ (quadInterp3D Xm1 Xm Xp1 t (M.triVert j k))
            (orientedAreaVec3D M (quadInterp3D Xm1 Xm Xp1 t) j))
        (3 * (∑ k : Fin 3,
            inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j k))
              (orientedAreaVec3D M (quadInterp3D Xm1 Xm Xp1 α) j)) -
         3 * (inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0) +
                       quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1))
                (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0))
                         (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))) +
              inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1) +
                       quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2))
                (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))
                         (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))) +
              inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2) +
                       quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0))
                (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))
                         (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0))))) α := by
    intro j
    have h0 := hasDerivAt_vertex_area_pairing Xm1 Xm Xp1
      (M.triVert j 0) (M.triVert j 1) (M.triVert j 2) (M.triVert j 0) α
    have h1 := hasDerivAt_vertex_area_pairing Xm1 Xm Xp1
      (M.triVert j 0) (M.triVert j 1) (M.triVert j 2) (M.triVert j 1) α
    have h2 := hasDerivAt_vertex_area_pairing Xm1 Xm Xp1
      (M.triVert j 0) (M.triVert j 1) (M.triVert j 2) (M.triVert j 2) α
    convert (h0.add h1).add h2 using 1
    · ext t; simp [Fin.sum_univ_three, orientedAreaVec3D_apply, add_assoc]
    · simp only [Fin.sum_univ_three, orientedAreaVec3D_apply]
      exact (triangle_volume_deriv_decomp
        (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0))
        (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))
        (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))
        (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0))
        (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1))
        (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2))).symm
  have hall := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ htri j).const_mul (1 / 18 : ℝ)
  let ω : Fin K → Fin K → ℝ := fun u v ↦
    inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α u + quadInterpDeriv3D Xm1 Xm Xp1 α v)
      (cross3D (quadInterp3D Xm1 Xm Xp1 α u) (quadInterp3D Xm1 Xm Xp1 α v))
  have hω_alt : ∀ u v, ω u v = -ω v u := fun u v ↦ by
    rw [show ω u v = inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α u + quadInterpDeriv3D Xm1 Xm Xp1 α v)
          (cross3D (quadInterp3D Xm1 Xm Xp1 α u) (quadInterp3D Xm1 Xm Xp1 α v)) from rfl,
        show ω v u = inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α v + quadInterpDeriv3D Xm1 Xm Xp1 α u)
          (cross3D (quadInterp3D Xm1 Xm Xp1 α v) (quadInterp3D Xm1 Xm Xp1 α u)) from rfl,
        add_comm (quadInterpDeriv3D Xm1 Xm Xp1 α u), cross3D_anticomm, inner_neg_right]
  have hcancel :
      ∑ j : Fin J,
        (inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0) +
                  quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1))
           (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0))
                    (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))) +
         inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1) +
                  quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2))
           (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))
                    (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))) +
         inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2) +
                  quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0))
           (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))
                    (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0)))) = 0 :=
    hM.sum_edge_alternating ω hω_alt
  have hval :
      (1 / 18 : ℝ) *
        ∑ j : Fin J,
          (3 * (∑ k : Fin 3,
              inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j k))
                (orientedAreaVec3D M (quadInterp3D Xm1 Xm Xp1 α) j)) -
           3 * (inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0) +
                         quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1))
                  (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0))
                           (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))) +
                inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 1) +
                         quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2))
                  (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 1))
                           (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))) +
                inner ℝ (quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 2) +
                         quadInterpDeriv3D Xm1 Xm Xp1 α (M.triVert j 0))
                  (cross3D (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 2))
                           (quadInterp3D Xm1 Xm Xp1 α (M.triVert j 0))))) =
      volumeFluxPairing3D M (quadInterpDeriv3D Xm1 Xm Xp1 α) (quadInterp3D Xm1 Xm Xp1 α) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcancel, mul_zero, sub_zero,
      volumeFluxPairing3D_apply]
    ring
  rw [← hval]
  exact hall

private noncomputable def booleUnitRule : Quadrature.UnitRule 5 where
  nodes := Quadrature.equidistantUnitNodes 4
  weights := ![7 / 90, 32 / 90, 12 / 90, 32 / 90, 7 / 90]

private lemma booleUnitRule_isExactOfDegree_five : booleUnitRule.IsExactOfDegree 5 := by
  rw [Quadrature.UnitRule.isExactOfDegree_iff_pow]
  intro k hk
  interval_cases k <;>
    simp [booleUnitRule, Fin.sum_univ_five, Quadrature.equidistantUnitNodes_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma booleUnitRule_eq_closedNewtonCotesRule_four :
    booleUnitRule = Quadrature.closedNewtonCotesRule 4 :=
  Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
    (Quadrature.injective_equidistantUnitNodes 4)
    (booleUnitRule_isExactOfDegree_five.mono (by decide))

/-- **Boole's 5-point closed Newton–Cotes rule**: `Quadrature.closedNewtonCotesRule 4` has
weights `(7/90, 32/90, 12/90, 32/90, 7/90)` at `(0, 1/4, 1/2, 3/4, 1)`. -/
theorem booleRule_eq_closedNewtonCotesRule_four (f : ℝ → ℝ) :
    (Quadrature.closedNewtonCotesRule 4).eval f =
      (7 / 90 : ℝ) * f 0 + (32 / 90 : ℝ) * f (1 / 4) + (12 / 90 : ℝ) * f (1 / 2) +
        (32 / 90 : ℝ) * f (3 / 4) + (7 / 90 : ℝ) * f 1 := by
  rw [← booleUnitRule_eq_closedNewtonCotesRule_four, Quadrature.UnitRule.eval_apply,
    Fin.sum_univ_five]
  simp [booleUnitRule, Quadrature.equidistantUnitNodes_apply]
  norm_num

private noncomputable def quadCoordPoly {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K)
    (v : Fin K) (i : Fin 3) : ℝ[X] :=
  Polynomial.C (Xm1 v i) * (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) +
  Polynomial.C (Xm v i) * (Polynomial.C (-4) * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X) +
  Polynomial.C (Xp1 v i) * (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X)

private lemma eval_quadCoordPoly {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K) (i : Fin 3)
    (α : ℝ) :
    (quadCoordPoly Xm1 Xm Xp1 v i).eval α = quadInterp3D Xm1 Xm Xp1 α v i := by
  simp only [quadCoordPoly, quadInterp3D_coord, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_one]
  ring

private lemma natDegree_quadCoordPoly_le {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K)
    (v : Fin K) (i : Fin 3) :
    (quadCoordPoly Xm1 Xm Xp1 v i).natDegree ≤ 2 := by
  unfold quadCoordPoly
  compute_degree!

private noncomputable def quadDerivCoordPoly {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K)
    (v : Fin K) (i : Fin 3) : ℝ[X] :=
  Polynomial.C (Xm1 v i) * (Polynomial.C 4 * Polynomial.X - Polynomial.C 3) +
  Polynomial.C (Xm v i) * (Polynomial.C (-8) * Polynomial.X + Polynomial.C 4) +
  Polynomial.C (Xp1 v i) * (Polynomial.C 4 * Polynomial.X - 1)

private lemma eval_quadDerivCoordPoly {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K) (v : Fin K) (i : Fin 3)
    (α : ℝ) :
    (quadDerivCoordPoly Xm1 Xm Xp1 v i).eval α = quadInterpDeriv3D Xm1 Xm Xp1 α v i := by
  simp only [quadDerivCoordPoly, quadInterpDeriv3D_coord, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

private lemma natDegree_quadDerivCoordPoly_le {K : ℕ} (Xm1 Xm Xp1 : NodalMap3D K)
    (v : Fin K) (i : Fin 3) :
    (quadDerivCoordPoly Xm1 Xm Xp1 v i).natDegree ≤ 1 := by
  unfold quadDerivCoordPoly
  compute_degree!

private noncomputable def volumeFluxPoly {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xm1 Xm Xp1 : NodalMap3D K) : ℝ[X] :=
  Polynomial.C (1 / 6 : ℝ) * ∑ j : Fin J, ∑ k : Fin 3,
    let q := quadCoordPoly Xm1 Xm Xp1
    let dq := quadDerivCoordPoly Xm1 Xm Xp1
    let v₀ := M.triVert j 0
    let v₁ := M.triVert j 1
    let v₂ := M.triVert j 2
    let vk := M.triVert j k
    dq vk 0 * ((q v₁ 1 - q v₀ 1) * (q v₂ 2 - q v₀ 2) - (q v₁ 2 - q v₀ 2) * (q v₂ 1 - q v₀ 1)) +
    dq vk 1 * ((q v₁ 2 - q v₀ 2) * (q v₂ 0 - q v₀ 0) - (q v₁ 0 - q v₀ 0) * (q v₂ 2 - q v₀ 2)) +
    dq vk 2 * ((q v₁ 0 - q v₀ 0) * (q v₂ 1 - q v₀ 1) - (q v₁ 1 - q v₀ 1) * (q v₂ 0 - q v₀ 0))

private lemma eval_volumeFluxPoly {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xm1 Xm Xp1 : NodalMap3D K) (α : ℝ) :
    (volumeFluxPoly M Xm1 Xm Xp1).eval α =
      volumeFluxPairing3D M (quadInterpDeriv3D Xm1 Xm Xp1 α) (quadInterp3D Xm1 Xm Xp1 α) := by
  simp only [volumeFluxPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_add, Polynomial.eval_sub, eval_quadCoordPoly, eval_quadDerivCoordPoly,
    volumeFluxPairing3D_apply, inner_vec3_eq, orientedAreaVec3D_apply,
    cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two, PiLp.sub_apply]

private lemma natDegree_volumeFluxPoly_le {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xm1 Xm Xp1 : NodalMap3D K) :
    (volumeFluxPoly M Xm1 Xm Xp1).natDegree ≤ 5 := by
  have hdiff : ∀ u w i,
      (quadCoordPoly Xm1 Xm Xp1 u i - quadCoordPoly Xm1 Xm Xp1 w i).natDegree ≤ 2 :=
    fun u w i ↦ (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_quadCoordPoly_le Xm1 Xm Xp1 u i)
        (natDegree_quadCoordPoly_le Xm1 Xm Xp1 w i))
  have hprod2 : ∀ u₁ w₁ i₁ u₂ w₂ i₂,
      ((quadCoordPoly Xm1 Xm Xp1 u₁ i₁ - quadCoordPoly Xm1 Xm Xp1 w₁ i₁) *
       (quadCoordPoly Xm1 Xm Xp1 u₂ i₂ - quadCoordPoly Xm1 Xm Xp1 w₂ i₂)).natDegree ≤ 4 :=
    fun u₁ w₁ i₁ u₂ w₂ i₂ ↦ (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (hdiff u₁ w₁ i₁) (hdiff u₂ w₂ i₂))
  have hterm : ∀ (vk v₀ v₁ v₂ : Fin K) (i₀ i₁ i₂ : Fin 3),
      (quadDerivCoordPoly Xm1 Xm Xp1 vk i₀ *
        ((quadCoordPoly Xm1 Xm Xp1 v₁ i₁ - quadCoordPoly Xm1 Xm Xp1 v₀ i₁) *
         (quadCoordPoly Xm1 Xm Xp1 v₂ i₂ - quadCoordPoly Xm1 Xm Xp1 v₀ i₂) -
         (quadCoordPoly Xm1 Xm Xp1 v₁ i₂ - quadCoordPoly Xm1 Xm Xp1 v₀ i₂) *
         (quadCoordPoly Xm1 Xm Xp1 v₂ i₁ - quadCoordPoly Xm1 Xm Xp1 v₀ i₁))).natDegree ≤ 5 := by
    intro vk v₀ v₁ v₂ i₀ i₁ i₂
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (natDegree_quadDerivCoordPoly_le Xm1 Xm Xp1 vk i₀)
        ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (hprod2 v₁ v₀ i₁ v₂ v₀ i₂) (hprod2 v₁ v₀ i₂ v₂ v₀ i₁))))
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hterm _ _ _ _ 2 0 1))
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (hterm _ _ _ _ 0 1 2) (hterm _ _ _ _ 1 2 0))

/-- **Exact Boole volume identity (`eq:volume-identity-3d`)**: on any closed surface mesh `M`,
the enclosed volume difference `V(X^{m+1}) - V(X^{m-1})` equals the 5-point Boole quadrature
pairing of the quadratic interpolation velocities and surface geometries. -/
theorem enclosedVolume3D_sub_eq_boole {K J : ℕ} {M : SurfaceMesh3D K J}
    (hM : IsClosedSurfaceMesh M) (Xm1 Xm Xp1 : NodalMap3D K) :
    enclosedVolume3D M Xp1 - enclosedVolume3D M Xm1 =
      (7 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ -Xp1 v + (4 : ℝ) • Xm v - (3 : ℝ) • Xm1 v) Xm1 +
        (32 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 : ℝ) • Xm v - (2 : ℝ) • Xm1 v)
            (halfStepGeomMinus3D Xm1 Xm Xp1) +
        (12 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ Xp1 v - Xm1 v) Xm +
        (32 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 : ℝ) • Xp1 v - (2 : ℝ) • Xm v)
            (halfStepGeomPlus3D Xm1 Xm Xp1) +
        (7 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (3 : ℝ) • Xp1 v - (4 : ℝ) • Xm v + Xm1 v) Xp1 := by
  let P := volumeFluxPoly M Xm1 Xm Xp1
  let dV : ℝ → ℝ := fun α ↦
    volumeFluxPairing3D M (quadInterpDeriv3D Xm1 Xm Xp1 α) (quadInterp3D Xm1 Xm Xp1 α)
  have hdV_fn : dV = fun α ↦ P.eval α := funext fun α ↦ (eval_volumeFluxPoly M Xm1 Xm Xp1 α).symm
  have hdV_cont : Continuous dV := by
    simp only [dV, volumeFluxPairing3D_apply, inner_vec3_eq, orientedAreaVec3D_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two, PiLp.sub_apply,
      quadInterp3D_coord, quadInterpDeriv3D_coord]
    fun_prop
  have hftc : ∫ α in (0 : ℝ)..1, dV α =
      enclosedVolume3D M (quadInterp3D Xm1 Xm Xp1 1) -
      enclosedVolume3D M (quadInterp3D Xm1 Xm Xp1 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun α _ ↦ hasDerivAt_enclosedVolume3D_quadInterp3D hM Xm1 Xm Xp1 α)
      (hdV_cont.intervalIntegrable 0 1)
  have hquad : (Quadrature.closedNewtonCotesRule 4).eval dV = ∫ α in (0 : ℝ)..1, dV α := by
    have hex5 : (Quadrature.closedNewtonCotesRule 4).IsExactOfDegree 5 := by
      rw [← booleUnitRule_eq_closedNewtonCotesRule_four]
      exact booleUnitRule_isExactOfDegree_five
    rw [hdV_fn]
    exact hex5 P (natDegree_volumeFluxPoly_le M Xm1 Xm Xp1)
  calc enclosedVolume3D M Xp1 - enclosedVolume3D M Xm1
      = enclosedVolume3D M (quadInterp3D Xm1 Xm Xp1 1) -
          enclosedVolume3D M (quadInterp3D Xm1 Xm Xp1 0) := by
          rw [quadInterp3D_one, quadInterp3D_zero]
    _ = ∫ α in (0 : ℝ)..1, dV α := hftc.symm
    _ = (Quadrature.closedNewtonCotesRule 4).eval dV := hquad.symm
    _ = (7 / 90 : ℝ) *
            volumeFluxPairing3D M (fun v ↦ -Xp1 v + (4 : ℝ) • Xm v - (3 : ℝ) • Xm1 v) Xm1 +
          (32 / 90 : ℝ) *
            volumeFluxPairing3D M (fun v ↦ (2 : ℝ) • Xm v - (2 : ℝ) • Xm1 v)
              (halfStepGeomMinus3D Xm1 Xm Xp1) +
          (12 / 90 : ℝ) *
            volumeFluxPairing3D M (fun v ↦ Xp1 v - Xm1 v) Xm +
          (32 / 90 : ℝ) *
            volumeFluxPairing3D M (fun v ↦ (2 : ℝ) • Xp1 v - (2 : ℝ) • Xm v)
              (halfStepGeomPlus3D Xm1 Xm Xp1) +
          (7 / 90 : ℝ) *
            volumeFluxPairing3D M (fun v ↦ (3 : ℝ) • Xp1 v - (4 : ℝ) • Xm v + Xm1 v) Xp1 := by
          rw [booleRule_eq_closedNewtonCotesRule_four]
          simp only [dV, quadInterp3D_zero, quadInterp3D_quarter, quadInterp3D_half,
            quadInterp3D_threeQuarters, quadInterp3D_one, quadInterpDeriv3D_zero,
            quadInterpDeriv3D_quarter, quadInterpDeriv3D_half, quadInterpDeriv3D_threeQuarters,
            quadInterpDeriv3D_one]

/-! ### Non-vacuity witness: regular octahedron -/

/-- Combinatorial mesh of the regular octahedron with 6 vertices and 8 outward-oriented faces. -/
def octahedronMesh : SurfaceMesh3D 6 8 where
  triVert := ![
    ![0, 2, 4], ![2, 1, 4], ![1, 3, 4], ![3, 0, 4],
    ![2, 0, 5], ![1, 2, 5], ![3, 1, 5], ![0, 3, 5]
  ]

/-- Standard unit-radius embedding of the 6 vertices `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`
of the regular octahedron into `ℝ³`. -/
noncomputable def octahedronMap : NodalMap3D 6 := fun v ↦
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]] v)

/-- The regular octahedron triangulation `octahedronMesh` is a closed surface mesh. -/
theorem isClosedSurfaceMesh_octahedron : IsClosedSurfaceMesh octahedronMesh := by
  intro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- All 8 triangular faces of `(octahedronMesh, octahedronMap)` are nondegenerate. -/
theorem isNondegenerateSurface3D_octahedron :
    IsNondegenerateSurface3D octahedronMesh octahedronMap := by
  intro j h
  have h0 := congrArg (fun x : Vec3 ↦ x 0) h
  fin_cases j <;>
    simp [orientedAreaVec3D_apply, octahedronMesh, octahedronMap,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0

/-- The regular octahedron `(octahedronMesh, octahedronMap)` encloses volume `4 / 3`. -/
theorem enclosedVolume3D_octahedron :
    enclosedVolume3D octahedronMesh octahedronMap = 4 / 3 := by
  simp [enclosedVolume3D_apply, Fin.sum_univ_eight, Fin.sum_univ_three, inner_vec3_eq,
    octahedronMesh, octahedronMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The enclosed volume of `(octahedronMesh, octahedronMap)` is strictly positive. -/
theorem enclosedVolume3D_octahedron_pos :
    0 < enclosedVolume3D octahedronMesh octahedronMap := by
  rw [enclosedVolume3D_octahedron]
  norm_num

end Papers.arxiv_2606_29195
