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

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Spatial Discretization and Quadratic-Interpolation Simpson Area Identity in 2D

Formalization of Section 2.1–2.2 of Zhiqing Pan, Jiwei Jia, and Lian Zhang,
*Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric
Identities* (`arXiv:2606.29195`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29195.Vec2`, `perp2D`: planar Euclidean space `ℝ²` and quarter-turn rotation
  `(x, y) ↦ (-y, x)`.
* `Papers.arxiv_2606_29195.Curve2D`, `ScalarField2D`, `nextIdx`: periodic polygonal curves and
  piecewise-linear scalar fields on `Fin N` (`[NeZero N]`).
* `Papers.arxiv_2606_29195.edgeVec2D`, `edgeLen2D`, `IsNondegenerateCurve2D`, `unitNormal2D`,
  `arclengthDerivScalar2D`, `arclengthDerivVec2D`, `massLumpedInner2D`, `massLumpedInner2DVec`,
  `stiffnessInner2D`, `stiffnessInner2DVec`, `enclosedArea2D`, `areaPairing2D`: discrete spatial
  operators and closed-polygon area identities (`areaPairing2D_self_eq`, `areaPairing2D_symm`).
* `Papers.arxiv_2606_29195.quadInterp2D`, `quadInterpDeriv2D`,
  `hasDerivAt_enclosedArea2D_quadInterp2D`, `simpsonRule_eq_closedNewtonCotesRule_two`,
  `enclosedArea2D_sub_eq_simpson`: quadratic temporal interpolation and the exact Simpson discrete
  area-variation identity over `[t_{m-1}, t_{m+1}]`.
* `Papers.arxiv_2606_29195.unitSquare2D`, `isNondegenerateCurve2D_unitSquare2D`,
  `enclosedArea2D_unitSquare2D`: non-degenerate closed curve witness with unit enclosed area.
-/

public section

namespace Papers.arxiv_2606_29195

/-! ### Planar vectors and perpendicular rotation -/

/-- Two-dimensional Euclidean vector space `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Counterclockwise quarter-turn rotation `(x, y) ↦ (-y, x)` on `ℝ²`.
With this convention, `-perp2D v = (v 1, -v 0)` represents `v^⊥` in the outward unit normal
`n = -(∂_s X)^⊥` of Section 2 of `arXiv:2606.29195`. -/
noncomputable def perp2D (v : Vec2) : Vec2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(v 1), v 0]

theorem perp2D_def :
    perp2D = fun v : Vec2 ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(v 1), v 0] := by rfl

@[simp]
theorem perp2D_apply (v : Vec2) :
    perp2D v = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(v 1), v 0] := by rfl

theorem perp2D_apply_zero (v : Vec2) : perp2D v 0 = -v 1 := by
  simp [perp2D_apply]

theorem perp2D_apply_one (v : Vec2) : perp2D v 1 = v 0 := by
  simp [perp2D_apply]

/-- Coordinate expansion of the planar cross-product pairing `u · (-perp2D v)`. -/
theorem inner_neg_perp2D_eq (u v : Vec2) :
    inner ℝ u (-perp2D v) = u 0 * v 1 - u 1 * v 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Orthogonality of `v` and `-perp2D v`. -/
theorem inner_neg_perp2D_self (v : Vec2) : inner ℝ v (-perp2D v) = 0 := by
  rw [inner_neg_perp2D_eq]
  ring

/-- Skew-symmetry of the planar determinant pairing `u · (-perp2D v)`. -/
theorem inner_neg_perp2D_skew (u v : Vec2) :
    inner ℝ u (-perp2D v) = -inner ℝ v (-perp2D u) := by
  rw [inner_neg_perp2D_eq, inner_neg_perp2D_eq]
  ring

theorem perp2D_zero : perp2D 0 = 0 := by
  ext i
  fin_cases i <;> simp

theorem perp2D_neg (v : Vec2) : perp2D (-v) = -perp2D v := by
  ext i
  fin_cases i <;> simp

theorem perp2D_add (u v : Vec2) : perp2D (u + v) = perp2D u + perp2D v := by
  ext i
  fin_cases i <;> simp ; ring

theorem perp2D_sub (u v : Vec2) : perp2D (u - v) = perp2D u - perp2D v := by
  ext i
  fin_cases i <;> simp ; ring

theorem perp2D_smul (c : ℝ) (v : Vec2) : perp2D (c • v) = c • perp2D v := by
  ext i
  fin_cases i <;> simp

theorem inner_neg_perp2D_add_left (u₁ u₂ v : Vec2) :
    inner ℝ (u₁ + u₂) (-perp2D v) = inner ℝ u₁ (-perp2D v) + inner ℝ u₂ (-perp2D v) := by
  simp only [inner_neg_perp2D_eq, PiLp.add_apply]
  ring

theorem inner_neg_perp2D_sub_left (u₁ u₂ v : Vec2) :
    inner ℝ (u₁ - u₂) (-perp2D v) = inner ℝ u₁ (-perp2D v) - inner ℝ u₂ (-perp2D v) := by
  simp only [inner_neg_perp2D_eq, PiLp.sub_apply]
  ring

theorem inner_neg_perp2D_smul_left (c : ℝ) (u v : Vec2) :
    inner ℝ (c • u) (-perp2D v) = c * inner ℝ u (-perp2D v) := by
  simp only [inner_neg_perp2D_eq, PiLp.smul_apply, smul_eq_mul]
  ring

theorem inner_neg_perp2D_add_right (u v₁ v₂ : Vec2) :
    inner ℝ u (-perp2D (v₁ + v₂)) = inner ℝ u (-perp2D v₁) + inner ℝ u (-perp2D v₂) := by
  simp only [inner_neg_perp2D_eq, PiLp.add_apply]
  ring

theorem inner_neg_perp2D_sub_right (u v₁ v₂ : Vec2) :
    inner ℝ u (-perp2D (v₁ - v₂)) = inner ℝ u (-perp2D v₁) - inner ℝ u (-perp2D v₂) := by
  simp only [inner_neg_perp2D_eq, PiLp.sub_apply]
  ring

theorem inner_neg_perp2D_smul_right (c : ℝ) (u v : Vec2) :
    inner ℝ u (-perp2D (c • v)) = c * inner ℝ u (-perp2D v) := by
  simp only [inner_neg_perp2D_eq, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `perp2D` is an isometry on `Vec2`. -/
theorem norm_perp2D (v : Vec2) : ‖perp2D v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perp2D_apply_zero, perp2D_apply_one, Real.norm_eq_abs, sq_abs]
  ring

/-- `-perp2D` is an isometry on `Vec2`. -/
theorem norm_neg_perp2D (v : Vec2) : ‖-perp2D v‖ = ‖v‖ := by
  rw [norm_neg, norm_perp2D]

/-! ### Periodic indexing and discrete closed polygonal curves -/

/-- Periodic successor index `(j + 1) mod N` on `Fin N` for `N ≠ 0`. -/
def nextIdx {N : ℕ} [NeZero N] (j : Fin N) : Fin N :=
  ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem nextIdx_def {N : ℕ} [NeZero N] :
    (nextIdx (N := N)) = fun j ↦ ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

@[simp]
theorem nextIdx_apply {N : ℕ} [NeZero N] (j : Fin N) :
    nextIdx j = ⟨(j.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by rfl

/-- Periodic shift `nextIdx` on `Fin N` is injective. -/
theorem injective_nextIdx {N : ℕ} [NeZero N] : Function.Injective (nextIdx (N := N)) := by
  intro i j hij
  have hval : (i.1 + 1) % N = (j.1 + 1) % N := congrArg Fin.val hij
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  ext
  by_cases hi1 : i.1 + 1 < N <;> by_cases hj1 : j.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval
    omega
  · have hjeq : j.1 + 1 = N := by omega
    rw [Nat.mod_eq_of_lt hi1, hjeq, Nat.mod_self] at hval
    omega
  · have hieq : i.1 + 1 = N := by omega
    rw [hieq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval
    omega
  · omega

/-- Periodic shift `nextIdx` on `Fin N` is bijective. -/
theorem bijective_nextIdx {N : ℕ} [NeZero N] : Function.Bijective (nextIdx (N := N)) :=
  Finite.injective_iff_bijective.mp injective_nextIdx

/-- Shifting a periodic sum around `Fin N` by `nextIdx` leaves the total sum unchanged. -/
theorem sum_nextIdx {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ j : Fin N, f (nextIdx j) = ∑ j : Fin N, f j :=
  bijective_nextIdx.sum_comp f

/-- Discrete closed polygonal curve in `ℝ²` with `N` vertices (`X j ≈ X(ρ_j)`). -/
abbrev Curve2D (N : ℕ) := Fin N → Vec2

/-- Discrete periodic scalar field on a closed curve with `N` vertices (`u j ≈ u(ρ_j)`). -/
abbrev ScalarField2D (N : ℕ) := Fin N → ℝ

/-! ### Discrete spatial operators (Section 2.1 of `arXiv:2606.29195`) -/

/-- Discrete edge vector `h_j = X_{j+1} - X_j` along `[ρ_j, ρ_{j+1}]`. -/
noncomputable def edgeVec2D {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) : Vec2 :=
  X (nextIdx j) - X j

theorem edgeVec2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    edgeVec2D X = fun j ↦ X (nextIdx j) - X j := by rfl

@[simp]
theorem edgeVec2D_apply {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) :
    edgeVec2D X j = X (nextIdx j) - X j := by rfl

/-- Discrete segment length `|h_j| = ‖X_{j+1} - X_j‖`. -/
noncomputable def edgeLen2D {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) : ℝ :=
  ‖edgeVec2D X j‖

theorem edgeLen2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    edgeLen2D X = fun j ↦ ‖edgeVec2D X j‖ := by rfl

@[simp]
theorem edgeLen2D_apply {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) :
    edgeLen2D X j = ‖edgeVec2D X j‖ := by rfl

theorem edgeLen2D_nonneg {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) :
    0 ≤ edgeLen2D X j :=
  norm_nonneg _

/-- Nondegeneracy predicate requiring every discrete segment of `X` to have nonzero length. -/
def IsNondegenerateCurve2D {N : ℕ} [NeZero N] (X : Curve2D N) : Prop :=
  ∀ j : Fin N, edgeVec2D X j ≠ 0

theorem isNondegenerateCurve2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    IsNondegenerateCurve2D X = (∀ j : Fin N, edgeVec2D X j ≠ 0) := by rfl

@[simp]
theorem isNondegenerateCurve2D_iff {N : ℕ} [NeZero N] (X : Curve2D N) :
    IsNondegenerateCurve2D X ↔ ∀ j : Fin N, edgeVec2D X j ≠ 0 := Iff.rfl

theorem IsNondegenerateCurve2D.edgeLen2D_pos {N : ℕ} [NeZero N] {X : Curve2D N}
    (hX : IsNondegenerateCurve2D X) (j : Fin N) : 0 < edgeLen2D X j :=
  norm_pos_iff.mpr (hX j)

theorem IsNondegenerateCurve2D.edgeLen2D_ne_zero {N : ℕ} [NeZero N] {X : Curve2D N}
    (hX : IsNondegenerateCurve2D X) (j : Fin N) : edgeLen2D X j ≠ 0 :=
  (hX.edgeLen2D_pos j).ne'

/-- Discrete outward unit normal vector `n_j = -(h_j)^⊥ / |h_j|` on `[ρ_j, ρ_{j+1}]`. -/
noncomputable def unitNormal2D {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) : Vec2 :=
  (edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D X j))

theorem unitNormal2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    unitNormal2D X = fun j ↦ (edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D X j)) := by rfl

@[simp]
theorem unitNormal2D_apply {N : ℕ} [NeZero N] (X : Curve2D N) (j : Fin N) :
    unitNormal2D X j = (edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D X j)) := by rfl

theorem IsNondegenerateCurve2D.norm_unitNormal2D {N : ℕ} [NeZero N] {X : Curve2D N}
    (hX : IsNondegenerateCurve2D X) (j : Fin N) : ‖unitNormal2D X j‖ = 1 := by
  rw [unitNormal2D_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (edgeLen2D_nonneg X j), norm_neg_perp2D, ← edgeLen2D_apply,
    inv_mul_cancel₀ (hX.edgeLen2D_ne_zero j)]

/-- Piecewise-constant discrete tangential arclength derivative `∂_s u|_{[ρ_j, ρ_{j+1}]}`. -/
noncomputable def arclengthDerivScalar2D {N : ℕ} [NeZero N] (X : Curve2D N)
    (u : ScalarField2D N) (j : Fin N) : ℝ :=
  (u (nextIdx j) - u j) / edgeLen2D X j

theorem arclengthDerivScalar2D_def {N : ℕ} [NeZero N] (X : Curve2D N) (u : ScalarField2D N) :
    arclengthDerivScalar2D X u = fun j ↦ (u (nextIdx j) - u j) / edgeLen2D X j := by rfl

@[simp]
theorem arclengthDerivScalar2D_apply {N : ℕ} [NeZero N] (X : Curve2D N)
    (u : ScalarField2D N) (j : Fin N) :
    arclengthDerivScalar2D X u j = (u (nextIdx j) - u j) / edgeLen2D X j := by rfl

/-- Piecewise-constant discrete tangential arclength derivative `∂_s U|_{[ρ_j, ρ_{j+1}]}`. -/
noncomputable def arclengthDerivVec2D {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (j : Fin N) : Vec2 :=
  (edgeLen2D X j)⁻¹ • (U (nextIdx j) - U j)

theorem arclengthDerivVec2D_def {N : ℕ} [NeZero N] (X : Curve2D N) (U : Curve2D N) :
    arclengthDerivVec2D X U = fun j ↦ (edgeLen2D X j)⁻¹ • (U (nextIdx j) - U j) := by rfl

@[simp]
theorem arclengthDerivVec2D_apply {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (j : Fin N) :
    arclengthDerivVec2D X U j = (edgeLen2D X j)⁻¹ • (U (nextIdx j) - U j) := by rfl

/-- Mass-lumped discrete `L²` inner product `(u, v)^h_Γ` for scalar fields. -/
noncomputable def massLumpedInner2D {N : ℕ} [NeZero N] (X : Curve2D N)
    (u v : ScalarField2D N) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N, edgeLen2D X j * (u (nextIdx j) * v (nextIdx j) + u j * v j)

theorem massLumpedInner2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    massLumpedInner2D X = fun u v ↦
      (1 / 2 : ℝ) * ∑ j : Fin N, edgeLen2D X j * (u (nextIdx j) * v (nextIdx j) + u j * v j) := by
  rfl

@[simp]
theorem massLumpedInner2D_apply {N : ℕ} [NeZero N] (X : Curve2D N) (u v : ScalarField2D N) :
    massLumpedInner2D X u v =
      (1 / 2 : ℝ) * ∑ j : Fin N, edgeLen2D X j * (u (nextIdx j) * v (nextIdx j) + u j * v j) := by
  rfl

theorem massLumpedInner2D_symm {N : ℕ} [NeZero N] (X : Curve2D N) (u v : ScalarField2D N) :
    massLumpedInner2D X u v = massLumpedInner2D X v u := by
  simp only [massLumpedInner2D_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem massLumpedInner2D_self_nonneg {N : ℕ} [NeZero N] (X : Curve2D N) (u : ScalarField2D N) :
    0 ≤ massLumpedInner2D X u u := by
  rw [massLumpedInner2D_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (edgeLen2D_nonneg X j) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- Mass-lumped discrete `L²` inner product `(U, V)^h_Γ` for vector fields. -/
noncomputable def massLumpedInner2DVec {N : ℕ} [NeZero N] (X : Curve2D N)
    (U V : Curve2D N) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N,
    edgeLen2D X j * (inner ℝ (U (nextIdx j)) (V (nextIdx j)) + inner ℝ (U j) (V j))

theorem massLumpedInner2DVec_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    massLumpedInner2DVec X = fun U V ↦
      (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j * (inner ℝ (U (nextIdx j)) (V (nextIdx j)) + inner ℝ (U j) (V j)) := by
  rfl

@[simp]
theorem massLumpedInner2DVec_apply {N : ℕ} [NeZero N] (X : Curve2D N) (U V : Curve2D N) :
    massLumpedInner2DVec X U V =
      (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j * (inner ℝ (U (nextIdx j)) (V (nextIdx j)) + inner ℝ (U j) (V j)) := by
  rfl

theorem massLumpedInner2DVec_symm {N : ℕ} [NeZero N] (X : Curve2D N) (U V : Curve2D N) :
    massLumpedInner2DVec X U V = massLumpedInner2DVec X V U := by
  simp only [massLumpedInner2DVec_apply, real_inner_comm]

theorem massLumpedInner2DVec_self_nonneg {N : ℕ} [NeZero N] (X : Curve2D N) (U : Curve2D N) :
    0 ≤ massLumpedInner2DVec X U U := by
  rw [massLumpedInner2DVec_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (edgeLen2D_nonneg X j)
    (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)

/-- Discrete tangential stiffness inner product `(∂_s u, ∂_s v)_Γ` for scalar fields. -/
noncomputable def stiffnessInner2D {N : ℕ} [NeZero N] (X : Curve2D N)
    (u v : ScalarField2D N) : ℝ :=
  ∑ j : Fin N, edgeLen2D X j * (arclengthDerivScalar2D X u j * arclengthDerivScalar2D X v j)

theorem stiffnessInner2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    stiffnessInner2D X = fun u v ↦
      ∑ j : Fin N,
        edgeLen2D X j * (arclengthDerivScalar2D X u j * arclengthDerivScalar2D X v j) := by
  rfl

@[simp]
theorem stiffnessInner2D_apply {N : ℕ} [NeZero N] (X : Curve2D N) (u v : ScalarField2D N) :
    stiffnessInner2D X u v =
      ∑ j : Fin N,
        edgeLen2D X j * (arclengthDerivScalar2D X u j * arclengthDerivScalar2D X v j) := by
  rfl

theorem stiffnessInner2D_symm {N : ℕ} [NeZero N] (X : Curve2D N) (u v : ScalarField2D N) :
    stiffnessInner2D X u v = stiffnessInner2D X v u := by
  simp only [stiffnessInner2D_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem stiffnessInner2D_self_nonneg {N : ℕ} [NeZero N] (X : Curve2D N) (u : ScalarField2D N) :
    0 ≤ stiffnessInner2D X u u := by
  rw [stiffnessInner2D_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (edgeLen2D_nonneg X j) (mul_self_nonneg _)

theorem stiffnessInner2D_const_left {N : ℕ} [NeZero N] (X : Curve2D N) (c : ℝ)
    (v : ScalarField2D N) :
    stiffnessInner2D X (fun _ ↦ c) v = 0 := by
  simp [stiffnessInner2D_apply, arclengthDerivScalar2D_apply]

theorem stiffnessInner2D_const_right {N : ℕ} [NeZero N] (X : Curve2D N) (u : ScalarField2D N)
    (c : ℝ) :
    stiffnessInner2D X u (fun _ ↦ c) = 0 := by
  rw [stiffnessInner2D_symm, stiffnessInner2D_const_left]

/-- Discrete tangential stiffness inner product `(∂_s U, ∂_s V)_Γ` for vector fields. -/
noncomputable def stiffnessInner2DVec {N : ℕ} [NeZero N] (X : Curve2D N)
    (U V : Curve2D N) : ℝ :=
  ∑ j : Fin N, edgeLen2D X j * inner ℝ (arclengthDerivVec2D X U j) (arclengthDerivVec2D X V j)

theorem stiffnessInner2DVec_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    stiffnessInner2DVec X = fun U V ↦
      ∑ j : Fin N,
        edgeLen2D X j * inner ℝ (arclengthDerivVec2D X U j) (arclengthDerivVec2D X V j) := by
  rfl

@[simp]
theorem stiffnessInner2DVec_apply {N : ℕ} [NeZero N] (X : Curve2D N) (U V : Curve2D N) :
    stiffnessInner2DVec X U V =
      ∑ j : Fin N,
        edgeLen2D X j * inner ℝ (arclengthDerivVec2D X U j) (arclengthDerivVec2D X V j) := by
  rfl

theorem stiffnessInner2DVec_symm {N : ℕ} [NeZero N] (X : Curve2D N) (U V : Curve2D N) :
    stiffnessInner2DVec X U V = stiffnessInner2DVec X V U := by
  simp only [stiffnessInner2DVec_apply, real_inner_comm]

theorem stiffnessInner2DVec_self_nonneg {N : ℕ} [NeZero N] (X : Curve2D N) (U : Curve2D N) :
    0 ≤ stiffnessInner2DVec X U U := by
  rw [stiffnessInner2DVec_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (edgeLen2D_nonneg X j) real_inner_self_nonneg

/-! ### Enclosed polygonal area and discrete area-variation pairing -/

/-- Signed area enclosed by the closed polygonal curve `X`:
`A(X) = (1 / 2) ∑_j X_j · (-(X_{j+1} - X_j)^⊥)`. -/
noncomputable def enclosedArea2D {N : ℕ} [NeZero N] (X : Curve2D N) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (X j) (-perp2D (edgeVec2D X j))

theorem enclosedArea2D_def {N : ℕ} [NeZero N] :
    (enclosedArea2D (N := N)) = fun X ↦
      (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (X j) (-perp2D (edgeVec2D X j)) := by rfl

@[simp]
theorem enclosedArea2D_apply {N : ℕ} [NeZero N] (X : Curve2D N) :
    enclosedArea2D X =
      (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (X j) (-perp2D (edgeVec2D X j)) := by rfl

/-- Discrete oriented area-variation pairing
`(1 / 2) ∑_j (U_{j+1} + U_j) · (-(X_{j+1} - X_j)^⊥)`, equal to
`∫_𝕀 U(ρ) · [-∂_ρ X(ρ)]^⊥ dρ` for piecewise-linear periodic fields on the uniform grid. -/
noncomputable def areaPairing2D {N : ℕ} [NeZero N] (U X : Curve2D N) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D X j))

theorem areaPairing2D_def {N : ℕ} [NeZero N] :
    (areaPairing2D (N := N)) = fun U X ↦
      (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D X j)) := by rfl

@[simp]
theorem areaPairing2D_apply {N : ℕ} [NeZero N] (U X : Curve2D N) :
    areaPairing2D U X =
      (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D X j)) := by rfl

/-- On a nondegenerate curve `X`, testing the mass-lumped normal-velocity pairing against `1`
recovers `areaPairing2D U X`. -/
theorem half_sum_edgeLen2D_mul_inner_unitNormal2D_eq_areaPairing2D {N : ℕ} [NeZero N]
    {X : Curve2D N} (hX : IsNondegenerateCurve2D X) (U : Curve2D N) :
    (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j * (inner ℝ (U (nextIdx j)) (unitNormal2D X j) +
          inner ℝ (U j) (unitNormal2D X j)) =
      areaPairing2D U X := by
  rw [areaPairing2D_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlen : edgeLen2D X j ≠ 0 := hX.edgeLen2D_ne_zero j
  rw [unitNormal2D_apply, inner_smul_right, inner_smul_right, ← mul_add, ← mul_assoc,
    mul_inv_cancel₀ hlen, one_mul, inner_add_left]

/-- Self-pairing `areaPairing2D X X` equals `2 * enclosedArea2D X`. -/
theorem areaPairing2D_self_eq {N : ℕ} [NeZero N] (X : Curve2D N) :
    areaPairing2D X X = 2 * enclosedArea2D X := by
  rw [areaPairing2D_apply, enclosedArea2D_apply]
  have hterm : ∀ j : Fin N,
      inner ℝ (X (nextIdx j) + X j) (-perp2D (edgeVec2D X j)) =
        2 * inner ℝ (X j) (-perp2D (edgeVec2D X j)) := fun j ↦ by
    have hdecomp : X (nextIdx j) + X j = edgeVec2D X j + (2 : ℝ) • X j := by
      rw [edgeVec2D_apply]
      module
    rw [hdecomp, inner_neg_perp2D_add_left, inner_neg_perp2D_self, zero_add,
      inner_neg_perp2D_smul_left]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Discrete integration-by-parts identity on closed polygons:
`∑_j U_j · (-(V_{j+1} - V_j)^⊥) = ∑_j V_{j+1} · (-(U_{j+1} - U_j)^⊥)`. -/
theorem sum_inner_neg_perp2D_edgeVec2D {N : ℕ} [NeZero N] (U V : Curve2D N) :
    ∑ j : Fin N, inner ℝ (U j) (-perp2D (edgeVec2D V j)) =
      ∑ j : Fin N, inner ℝ (V (nextIdx j)) (-perp2D (edgeVec2D U j)) := by
  have h1 : ∑ j : Fin N, inner ℝ (U j) (-perp2D (edgeVec2D V j)) =
      ∑ j : Fin N, inner ℝ (U j) (-perp2D (V (nextIdx j))) -
        ∑ j : Fin N, inner ℝ (U j) (-perp2D (V j)) := by
    simp only [edgeVec2D_apply, inner_neg_perp2D_sub_right, Finset.sum_sub_distrib]
  have h2 : ∑ j : Fin N, inner ℝ (V (nextIdx j)) (-perp2D (edgeVec2D U j)) =
      ∑ j : Fin N, inner ℝ (V (nextIdx j)) (-perp2D (U (nextIdx j))) -
        ∑ j : Fin N, inner ℝ (V (nextIdx j)) (-perp2D (U j)) := by
    simp only [edgeVec2D_apply, inner_neg_perp2D_sub_right, Finset.sum_sub_distrib]
  rw [h1, h2]
  have hshift1 : ∑ j : Fin N, inner ℝ (U j) (-perp2D (V j)) =
      ∑ j : Fin N, inner ℝ (U (nextIdx j)) (-perp2D (V (nextIdx j))) :=
    (sum_nextIdx fun j ↦ inner ℝ (U j) (-perp2D (V j))).symm
  have hdiag : ∀ j : Fin N,
      inner ℝ (U (nextIdx j)) (-perp2D (V (nextIdx j))) =
        -inner ℝ (V (nextIdx j)) (-perp2D (U (nextIdx j))) := fun j ↦
    inner_neg_perp2D_skew _ _
  have hcross : ∀ j : Fin N,
      inner ℝ (U j) (-perp2D (V (nextIdx j))) =
        -inner ℝ (V (nextIdx j)) (-perp2D (U j)) := fun j ↦
    inner_neg_perp2D_skew _ _
  rw [hshift1]
  simp_rw [hdiag, hcross, Finset.sum_neg_distrib]
  ring

/-- Symmetry of `areaPairing2D` on closed polygons: `areaPairing2D U V = areaPairing2D V U`. -/
theorem areaPairing2D_symm {N : ℕ} [NeZero N] (U V : Curve2D N) :
    areaPairing2D U V = areaPairing2D V U := by
  rw [areaPairing2D_apply, areaPairing2D_apply]
  congr 1
  have h1 : ∑ j : Fin N, inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D V j)) =
      ∑ j : Fin N, inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D V j)) +
        ∑ j : Fin N, inner ℝ (U j) (-perp2D (edgeVec2D V j)) := by
    simp only [inner_neg_perp2D_add_left, Finset.sum_add_distrib]
  have h2 : ∑ j : Fin N, inner ℝ (V (nextIdx j) + V j) (-perp2D (edgeVec2D U j)) =
      ∑ j : Fin N, inner ℝ (V (nextIdx j)) (-perp2D (edgeVec2D U j)) +
        ∑ j : Fin N, inner ℝ (V j) (-perp2D (edgeVec2D U j)) := by
    simp only [inner_neg_perp2D_add_left, Finset.sum_add_distrib]
  rw [h1, h2, sum_inner_neg_perp2D_edgeVec2D U V, sum_inner_neg_perp2D_edgeVec2D V U, add_comm]

theorem areaPairing2D_add_left {N : ℕ} [NeZero N] (U₁ U₂ X : Curve2D N) :
    areaPairing2D (fun j ↦ U₁ j + U₂ j) X = areaPairing2D U₁ X + areaPairing2D U₂ X := by
  simp only [areaPairing2D_apply]
  have h : ∀ j : Fin N,
      inner ℝ ((U₁ (nextIdx j) + U₂ (nextIdx j)) + (U₁ j + U₂ j)) (-perp2D (edgeVec2D X j)) =
        inner ℝ (U₁ (nextIdx j) + U₁ j) (-perp2D (edgeVec2D X j)) +
          inner ℝ (U₂ (nextIdx j) + U₂ j) (-perp2D (edgeVec2D X j)) := fun j ↦ by
    have hr : (U₁ (nextIdx j) + U₂ (nextIdx j)) + (U₁ j + U₂ j) =
        (U₁ (nextIdx j) + U₁ j) + (U₂ (nextIdx j) + U₂ j) := by module
    rw [hr, inner_neg_perp2D_add_left]
  simp_rw [h, Finset.sum_add_distrib]
  ring

theorem areaPairing2D_sub_left {N : ℕ} [NeZero N] (U₁ U₂ X : Curve2D N) :
    areaPairing2D (fun j ↦ U₁ j - U₂ j) X = areaPairing2D U₁ X - areaPairing2D U₂ X := by
  simp only [areaPairing2D_apply]
  have h : ∀ j : Fin N,
      inner ℝ ((U₁ (nextIdx j) - U₂ (nextIdx j)) + (U₁ j - U₂ j)) (-perp2D (edgeVec2D X j)) =
        inner ℝ (U₁ (nextIdx j) + U₁ j) (-perp2D (edgeVec2D X j)) -
          inner ℝ (U₂ (nextIdx j) + U₂ j) (-perp2D (edgeVec2D X j)) := fun j ↦ by
    have hr : (U₁ (nextIdx j) - U₂ (nextIdx j)) + (U₁ j - U₂ j) =
        (U₁ (nextIdx j) + U₁ j) - (U₂ (nextIdx j) + U₂ j) := by module
    rw [hr, inner_neg_perp2D_sub_left]
  simp_rw [h, Finset.sum_sub_distrib]
  ring

theorem areaPairing2D_smul_left {N : ℕ} [NeZero N] (c : ℝ) (U X : Curve2D N) :
    areaPairing2D (fun j ↦ c • U j) X = c * areaPairing2D U X := by
  simp only [areaPairing2D_apply]
  have h : ∀ j : Fin N,
      inner ℝ (c • U (nextIdx j) + c • U j) (-perp2D (edgeVec2D X j)) =
        c * inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D X j)) := fun j ↦ by
    rw [← smul_add, inner_neg_perp2D_smul_left]
  simp_rw [h, ← Finset.mul_sum]
  ring

theorem areaPairing2D_add_right {N : ℕ} [NeZero N] (U X₁ X₂ : Curve2D N) :
    areaPairing2D U (fun j ↦ X₁ j + X₂ j) = areaPairing2D U X₁ + areaPairing2D U X₂ := by
  rw [areaPairing2D_symm, areaPairing2D_add_left, areaPairing2D_symm U X₁, areaPairing2D_symm U X₂]

theorem areaPairing2D_sub_right {N : ℕ} [NeZero N] (U X₁ X₂ : Curve2D N) :
    areaPairing2D U (fun j ↦ X₁ j - X₂ j) = areaPairing2D U X₁ - areaPairing2D U X₂ := by
  rw [areaPairing2D_symm, areaPairing2D_sub_left, areaPairing2D_symm U X₁, areaPairing2D_symm U X₂]

theorem areaPairing2D_smul_right {N : ℕ} [NeZero N] (c : ℝ) (U X : Curve2D N) :
    areaPairing2D U (fun j ↦ c • X j) = c * areaPairing2D U X := by
  rw [areaPairing2D_symm, areaPairing2D_smul_left, areaPairing2D_symm U X]

/-! ### Quadratic temporal interpolation and Simpson area identity (Section 2.2) -/

/-- Quadratic temporal Lagrange interpolation `X^h(α)` on `[0, 1]` passing through `Xm1` at `α = 0`,
`Xm` at `α = 1/2`, and `Xp1` at `α = 1` (equation `(2.8)` of `arXiv:2606.29195`). -/
noncomputable def quadInterp2D {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) : Curve2D N :=
  fun j ↦ (2 * α ^ 2 - 3 * α + 1) • Xm1 j + (-4 * α ^ 2 + 4 * α) • Xm j +
    (2 * α ^ 2 - α) • Xp1 j

theorem quadInterp2D_def {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterp2D Xm1 Xm Xp1 = fun α j ↦
      (2 * α ^ 2 - 3 * α + 1) • Xm1 j + (-4 * α ^ 2 + 4 * α) • Xm j +
        (2 * α ^ 2 - α) • Xp1 j := by rfl

@[simp]
theorem quadInterp2D_apply {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) (j : Fin N) :
    quadInterp2D Xm1 Xm Xp1 α j =
      (2 * α ^ 2 - 3 * α + 1) • Xm1 j + (-4 * α ^ 2 + 4 * α) • Xm j +
        (2 * α ^ 2 - α) • Xp1 j := by rfl

/-- Derivative `∂_α X^h(α)` of the quadratic temporal interpolant `quadInterp2D Xm1 Xm Xp1 α`. -/
noncomputable def quadInterpDeriv2D {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) : Curve2D N :=
  fun j ↦ (4 * α - 3) • Xm1 j + (-8 * α + 4) • Xm j + (4 * α - 1) • Xp1 j

theorem quadInterpDeriv2D_def {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterpDeriv2D Xm1 Xm Xp1 = fun α j ↦
      (4 * α - 3) • Xm1 j + (-8 * α + 4) • Xm j + (4 * α - 1) • Xp1 j := by rfl

@[simp]
theorem quadInterpDeriv2D_apply {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) (j : Fin N) :
    quadInterpDeriv2D Xm1 Xm Xp1 α j =
      (4 * α - 3) • Xm1 j + (-8 * α + 4) • Xm j + (4 * α - 1) • Xp1 j := by rfl

@[simp]
theorem quadInterp2D_zero {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterp2D Xm1 Xm Xp1 0 = Xm1 := by
  funext j
  simp only [quadInterp2D_apply]
  module

theorem quadInterp2D_half {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterp2D Xm1 Xm Xp1 (1 / 2) = Xm := by
  funext j
  simp only [quadInterp2D_apply]
  module

@[simp]
theorem quadInterp2D_one {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterp2D Xm1 Xm Xp1 1 = Xp1 := by
  funext j
  simp only [quadInterp2D_apply]
  module

theorem quadInterpDeriv2D_zero {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterpDeriv2D Xm1 Xm Xp1 0 =
      fun j ↦ -Xp1 j + (4 : ℝ) • Xm j - (3 : ℝ) • Xm1 j := by
  funext j
  simp only [quadInterpDeriv2D_apply]
  module

theorem quadInterpDeriv2D_half {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterpDeriv2D Xm1 Xm Xp1 (1 / 2) = fun j ↦ Xp1 j - Xm1 j := by
  funext j
  simp only [quadInterpDeriv2D_apply]
  module

theorem quadInterpDeriv2D_one {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) :
    quadInterpDeriv2D Xm1 Xm Xp1 1 =
      fun j ↦ (3 : ℝ) • Xp1 j - (4 : ℝ) • Xm j + Xm1 j := by
  funext j
  simp only [quadInterpDeriv2D_apply]
  module

/-- Vertex-wise derivative of `quadInterp2D Xm1 Xm Xp1` with respect to `α`. -/
theorem hasDerivAt_quadInterp2D_vertex {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) (j : Fin N) :
    HasDerivAt (fun t ↦ quadInterp2D Xm1 Xm Xp1 t j) (quadInterpDeriv2D Xm1 Xm Xp1 α j) α := by
  have hc1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - 3 * t + 1) (4 * α - 3) α :=
    ((((hasDerivAt_pow 2 α).const_mul 2).sub ((hasDerivAt_id α).const_mul 3)).add
      (hasDerivAt_const α 1)).congr_deriv (by norm_num; ring)
  have hc2 : HasDerivAt (fun t : ℝ ↦ -4 * t ^ 2 + 4 * t) (-8 * α + 4) α :=
    (((hasDerivAt_pow 2 α).const_mul (-4)).add
      ((hasDerivAt_id α).const_mul 4)).congr_deriv (by norm_num; ring)
  have hc3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - t) (4 * α - 1) α :=
    (((hasDerivAt_pow 2 α).const_mul 2).sub (hasDerivAt_id α)).congr_deriv (by norm_num; ring)
  exact ((hc1.smul_const (Xm1 j)).add (hc2.smul_const (Xm j))).add (hc3.smul_const (Xp1 j))

/-- Curve-valued derivative of `quadInterp2D Xm1 Xm Xp1` with respect to `α`. -/
theorem hasDerivAt_quadInterp2D {N : ℕ} (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) :
    HasDerivAt (quadInterp2D Xm1 Xm Xp1) (quadInterpDeriv2D Xm1 Xm Xp1 α) α :=
  hasDerivAt_pi.mpr (hasDerivAt_quadInterp2D_vertex Xm1 Xm Xp1 α)

/-- Exact derivative of enclosed polygonal area along the quadratic temporal interpolant
(`arXiv:2606.29195`, eq. `(2.12)`):
`(d/dα) A(X^h(α)) = areaPairing2D (∂_α X^h(α)) (X^h(α))`. -/
theorem hasDerivAt_enclosedArea2D_quadInterp2D {N : ℕ} [NeZero N]
    (Xm1 Xm Xp1 : Curve2D N) (α : ℝ) :
    HasDerivAt (fun t ↦ enclosedArea2D (quadInterp2D Xm1 Xm Xp1 t))
      (areaPairing2D (quadInterpDeriv2D Xm1 Xm Xp1 α) (quadInterp2D Xm1 Xm Xp1 α)) α := by
  let X := quadInterp2D Xm1 Xm Xp1
  let X' := quadInterpDeriv2D Xm1 Xm Xp1 α
  have hX : ∀ j : Fin N, HasDerivAt (fun t ↦ X t j) (X' j) α :=
    hasDerivAt_quadInterp2D_vertex Xm1 Xm Xp1 α
  have hEdge : ∀ j : Fin N, HasDerivAt (fun t ↦ edgeVec2D (X t) j) (edgeVec2D X' j) α := fun j ↦
    (hX (nextIdx j)).sub (hX j)
  have hXcoord : ∀ (j : Fin N) (k : Fin 2),
      HasDerivAt (fun t ↦ X t j k) (X' j k) α := fun j k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt α (hX j)
  have hEcoord : ∀ (j : Fin N) (k : Fin 2),
      HasDerivAt (fun t ↦ edgeVec2D (X t) j k) (edgeVec2D X' j k) α := fun j k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt α (hEdge j)
  have hterm : ∀ j : Fin N,
      HasDerivAt (fun t ↦ inner ℝ (X t j) (-perp2D (edgeVec2D (X t) j)))
        (inner ℝ (X α j) (-perp2D (edgeVec2D X' j)) +
          inner ℝ (X' j) (-perp2D (edgeVec2D (X α) j))) α := fun j ↦ by
    have hsub := ((hXcoord j 0).mul (hEcoord j 1)).sub ((hXcoord j 1).mul (hEcoord j 0))
    have hfn : (fun t ↦ inner ℝ (X t j) (-perp2D (edgeVec2D (X t) j))) =
        fun t ↦ X t j 0 * edgeVec2D (X t) j 1 - X t j 1 * edgeVec2D (X t) j 0 := by
      funext t
      exact inner_neg_perp2D_eq _ _
    rw [hfn]
    refine hsub.congr_deriv ?_
    rw [inner_neg_perp2D_eq, inner_neg_perp2D_eq]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  have harea_fn : (fun t ↦ enclosedArea2D (X t)) =
      fun t ↦ (1 / 2 : ℝ) * ∑ j : Fin N, inner ℝ (X t j) (-perp2D (edgeVec2D (X t) j)) := by rfl
  rw [harea_fn]
  refine hhalf.congr_deriv ?_
  rw [Finset.sum_add_distrib, sum_inner_neg_perp2D_edgeVec2D (X α) X', ← Finset.sum_add_distrib]
  simp only [areaPairing2D_apply, inner_neg_perp2D_add_left]
  rfl

private noncomputable def simpsonUnitRule : Quadrature.UnitRule 3 where
  nodes := ![0, (1 / 2 : ℝ), 1]
  weights := ![(1 / 6 : ℝ), (4 / 6 : ℝ), (1 / 6 : ℝ)]

private theorem simpsonUnitRule_nodes :
    simpsonUnitRule.nodes = Quadrature.equidistantUnitNodes 2 := by
  ext i
  fin_cases i <;> simp [simpsonUnitRule, Quadrature.equidistantUnitNodes_apply]

private theorem simpsonUnitRule_exact : simpsonUnitRule.IsExactOfDegree 2 := by
  rw [Quadrature.UnitRule.isExactOfDegree_iff_pow]
  intro k hk
  simp only [Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, simpsonUnitRule,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
  interval_cases k <;> norm_num

/-- Simpson's rule on `[0, 1]` coincides with the 3-point closed Newton–Cotes rule
`Quadrature.closedNewtonCotesRule 2`. -/
theorem simpsonRule_eq_closedNewtonCotesRule_two (f : ℝ → ℝ) :
    (Quadrature.closedNewtonCotesRule 2).eval f =
      (1 / 6 : ℝ) * f 0 + (4 / 6 : ℝ) * f (1 / 2) + (1 / 6 : ℝ) * f 1 := by
  have hinj : Function.Injective simpsonUnitRule.nodes := by
    rw [simpsonUnitRule_nodes]
    exact Quadrature.injective_equidistantUnitNodes 2
  have hrule : simpsonUnitRule = Quadrature.closedNewtonCotesRule 2 := by
    rw [Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree hinj simpsonUnitRule_exact,
      simpsonUnitRule_nodes, Quadrature.closedNewtonCotesRule_def]
  rw [← hrule, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three]
  simp [simpsonUnitRule]

/-- Exact discrete area variation identity over two time steps (`arXiv:2606.29195`, eq. `(2.13)`):
`A^{m+1} - A^{m-1}` equals the Simpson quadrature of `dA/dα` along the quadratic temporal
interpolant `quadInterp2D X^{m-1} X^m X^{m+1}`. -/
theorem enclosedArea2D_sub_eq_simpson {N : ℕ} [NeZero N] (Xm1 Xm Xp1 : Curve2D N) :
    enclosedArea2D Xp1 - enclosedArea2D Xm1 =
      (1 / 6 : ℝ) * areaPairing2D (fun j ↦ -Xp1 j + (4 : ℝ) • Xm j - (3 : ℝ) • Xm1 j) Xm1 +
      (4 / 6 : ℝ) * areaPairing2D (fun j ↦ Xp1 j - Xm1 j) Xm +
      (1 / 6 : ℝ) * areaPairing2D (fun j ↦ (3 : ℝ) • Xp1 j - (4 : ℝ) • Xm j + Xm1 j) Xp1 := by
  let L₀ : Curve2D N := fun j ↦ (-3 : ℝ) • Xm1 j + (4 : ℝ) • Xm j - Xp1 j
  let L₁ : Curve2D N := fun j ↦ (4 : ℝ) • Xm1 j - (8 : ℝ) • Xm j + (4 : ℝ) • Xp1 j
  let Q₀ : Curve2D N := Xm1
  let Q₁ : Curve2D N := fun j ↦ (-3 : ℝ) • Xm1 j + (4 : ℝ) • Xm j - Xp1 j
  let Q₂ : Curve2D N := fun j ↦ (2 : ℝ) • Xm1 j - (4 : ℝ) • Xm j + (2 : ℝ) • Xp1 j
  let c₀ : ℝ := areaPairing2D L₀ Q₀
  let c₁ : ℝ := areaPairing2D L₀ Q₁ + areaPairing2D L₁ Q₀
  let c₂ : ℝ := areaPairing2D L₀ Q₂ + areaPairing2D L₁ Q₁
  let c₃ : ℝ := areaPairing2D L₁ Q₂
  let g : ℝ → ℝ := fun α ↦
    areaPairing2D (quadInterpDeriv2D Xm1 Xm Xp1 α) (quadInterp2D Xm1 Xm Xp1 α)
  have hg_poly : ∀ α : ℝ, g α = c₀ + c₁ * α + c₂ * α ^ 2 + c₃ * α ^ 3 := by
    intro α
    have hL : quadInterpDeriv2D Xm1 Xm Xp1 α = fun j ↦ L₀ j + α • L₁ j := by
      funext j
      simp only [quadInterpDeriv2D_apply, L₀, L₁]
      module
    have hQ : quadInterp2D Xm1 Xm Xp1 α = fun j ↦ (Q₀ j + α • Q₁ j) + α ^ 2 • Q₂ j := by
      funext j
      simp only [quadInterp2D_apply, Q₀, Q₁, Q₂]
      module
    change areaPairing2D (quadInterpDeriv2D Xm1 Xm Xp1 α) (quadInterp2D Xm1 Xm Xp1 α) = _
    rw [hL, hQ]
    simp only [areaPairing2D_add_left, areaPairing2D_smul_left,
      areaPairing2D_add_right, areaPairing2D_smul_right]
    dsimp only [c₀, c₁, c₂, c₃]
    ring
  let F : ℝ → ℝ := fun α ↦
    c₀ * α + (c₁ / 2) * α ^ 2 + (c₂ / 3) * α ^ 3 + (c₃ / 4) * α ^ 4
  have hF : ∀ α : ℝ, HasDerivAt F (g α) α := by
    intro α
    rw [hg_poly α]
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₀ * t) c₀ α := by
      simpa using (hasDerivAt_id α).const_mul c₀
    have hd2 : HasDerivAt (fun t : ℝ ↦ (c₁ / 2) * t ^ 2) (c₁ * α) α :=
      ((hasDerivAt_pow 2 α).const_mul (c₁ / 2)).congr_deriv (by norm_num; ring)
    have hd3 : HasDerivAt (fun t : ℝ ↦ (c₂ / 3) * t ^ 3) (c₂ * α ^ 2) α :=
      ((hasDerivAt_pow 3 α).const_mul (c₂ / 3)).congr_deriv (by norm_num; ring)
    have hd4 : HasDerivAt (fun t : ℝ ↦ (c₃ / 4) * t ^ 4) (c₃ * α ^ 3) α :=
      ((hasDerivAt_pow 4 α).const_mul (c₃ / 4)).congr_deriv (by norm_num; ring)
    exact ((hd1.add hd2).add hd3).add hd4
  let f : ℝ → ℝ := fun α ↦ enclosedArea2D (quadInterp2D Xm1 Xm Xp1 α)
  have hdiff : ∀ α : ℝ, deriv (fun t ↦ f t - F t) α = 0 := fun α ↦ by
    have hd := (hasDerivAt_enclosedArea2D_quadInterp2D Xm1 Xm Xp1 α).sub (hF α)
    rw [sub_self] at hd
    exact hd.deriv
  have hconst : f 1 - F 1 = f 0 - F 0 := is_const_of_deriv_eq_zero
    (fun α ↦ ((hasDerivAt_enclosedArea2D_quadInterp2D Xm1 Xm Xp1 α).sub (hF α)).differentiableAt)
    hdiff 1 0
  have hF_diff : F 1 - F 0 = (Quadrature.closedNewtonCotesRule 2).eval g := by
    rw [simpsonRule_eq_closedNewtonCotesRule_two g, hg_poly 0, hg_poly (1 / 2), hg_poly 1]
    dsimp only [F]
    ring
  have hf_diff : f 1 - f 0 = (Quadrature.closedNewtonCotesRule 2).eval g := by
    linarith
  rw [simpsonRule_eq_closedNewtonCotesRule_two g] at hf_diff
  dsimp only [f, g] at hf_diff
  rw [quadInterp2D_zero, quadInterp2D_half, quadInterp2D_one,
    quadInterpDeriv2D_zero, quadInterpDeriv2D_half, quadInterpDeriv2D_one] at hf_diff
  exact hf_diff

/-! ### Non-vacuity witness: counterclockwise unit square -/

/-- Explicit counterclockwise unit square `(0, 0), (1, 0), (1, 1), (0, 1)` in `ℝ²`
serving as a non-degenerate closed curve witness. -/
noncomputable def unitSquare2D : Curve2D 4 :=
  ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]]

theorem unitSquare2D_def :
    unitSquare2D =
      ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]] := by rfl

@[simp]
theorem unitSquare2D_apply (j : Fin 4) :
    unitSquare2D j =
      (![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]] : Fin 4 → Vec2) j := by rfl

/-- All four edges of `unitSquare2D` are nonzero. -/
theorem isNondegenerateCurve2D_unitSquare2D : IsNondegenerateCurve2D unitSquare2D := by
  intro j
  fin_cases j
  · intro h
    have h0 := congrArg (fun v : Vec2 ↦ v 0) h
    simp [edgeVec2D_apply, unitSquare2D_apply, nextIdx_apply] at h0
  · intro h
    have h1 := congrArg (fun v : Vec2 ↦ v 1) h
    simp [edgeVec2D_apply, unitSquare2D_apply, nextIdx_apply] at h1
  · intro h
    have h0 := congrArg (fun v : Vec2 ↦ v 0) h
    simp [edgeVec2D_apply, unitSquare2D_apply, nextIdx_apply] at h0
  · intro h
    have h1 := congrArg (fun v : Vec2 ↦ v 1) h
    simp [edgeVec2D_apply, unitSquare2D_apply, nextIdx_apply] at h1

/-- The counterclockwise unit square encloses area `1`. -/
theorem enclosedArea2D_unitSquare2D : enclosedArea2D unitSquare2D = 1 := by
  rw [enclosedArea2D_apply, Fin.sum_univ_four]
  simp only [inner_neg_perp2D_eq, edgeVec2D_apply, unitSquare2D_apply, nextIdx_apply]
  simp
  norm_num

/-- Positivity of the enclosed area of `unitSquare2D`. -/
theorem zero_lt_enclosedArea2D_unitSquare2D : 0 < enclosedArea2D unitSquare2D := by
  rw [enclosedArea2D_unitSquare2D]
  norm_num

end Papers.arxiv_2606_29195
