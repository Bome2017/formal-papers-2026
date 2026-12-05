module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric L. Grinberg, "Helly's Theorem--A Very
   Early Introduction", arXiv:2604.01237 (v1), https://arxiv.org/abs/2604.01237v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear Equations, Overdetermined Systems, and Helly's Theorem for Affine Subspaces

This module formalizes the linear-algebraic and affine-geometric sections of Eric L. Grinberg,
*Helly's Theorem--A Very Early Introduction* (`arXiv:2604.01237v1`, §§2–5.1), in Lean with
standard axioms:

1. **Conventions, notations, and overdetermined systems (§§2–3)**: linear equations
   `LinearEquation K n` in `n` unknowns over a scalar ring or field `K`, their associated linear
   forms, solution sets, solution affine subspaces, consistency, degeneracy, nondegeneracy,
   the hyperplane dimension formula `Module.finrank K E.solutionAffineSubspace.direction = n - 1`
   over a field, explicit consistent and inconsistent degenerate examples in three unknowns,
   indexed and finite-set systems of linear equations, and equivalence with matrix-vector equations
   `Matrix.mulVec A x = b`.
2. **The tetrahedral system (§4)**: the four-equation system `tetrahedronSystem` in three real
   unknowns whose solution sets are the three coordinate planes and the slanted plane
   `x + y + z = 1`, its three-equation subsystem solutions (`(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 0)`,
   `(1, 0, 0)`), and the proposition that every three-equation subsystem is consistent while the
   full four-equation system is inconsistent.
3. **Helly's theorem for planes in `ℝ³` and overdetermined sampling (§§2, 5)**: Grinberg's direct
   plane-line-point affine proof (`helly_planes_r3` and `helly_planes_r3_finset`) without invoking
   convex Helly or Radon's theorem, the contrapositive four-equation inconsistency witness for
   overdetermined systems (`exists_inconsistent_four_subsystem_of_inconsistent`), and a concrete
   five-plane intended-domain sanity check (`helly_planes_r3_nonvacuous`).
4. **Follow-up exercises (§5.1)**: the planar entry-level exercise for lines in `ℝ²`
   (`helly_lines_r2` and `helly_lines_r2_finset`), the general affine-subspace Helly theorem
   (`helly_affineSubspaces`) in a finite-dimensional vector space `V` over an arbitrary field `K`
   proved by induction on codimension via `Module.finrank`, and the resulting `(k + 1)`-subsystem
   consistency criterion (`helly_linear_systems` and `helly_linear_systems_finset`) for systems of
   linear equations in `k` unknowns over any field `K` (including unordered fields such as `ℂ` or
   `ZMod p`).

## Main declarations

* `Papers.arxiv_2604_01237.LinearEquation`: a single linear equation in `n` unknowns over `K`.
* `Papers.arxiv_2604_01237.LinearEquation.linearForm`: the left-hand side as a linear form
  `(Fin n → K) →ₗ[K] K`.
* `Papers.arxiv_2604_01237.LinearEquation.solutionAffineSubspace`: the solution set as an
  `AffineSubspace K (Fin n → K)`.
* `Papers.arxiv_2604_01237.LinearEquation.IsConsistent`,
  `Papers.arxiv_2604_01237.LinearEquation.IsDegenerate`,
  `Papers.arxiv_2604_01237.LinearEquation.IsNondegenerate`: consistency and degeneracy
  predicates, with `IsNondegenerate.finrank_direction_solutionAffineSubspace`.
* `Papers.arxiv_2604_01237.inconsistentDegenerateExample`,
  `Papers.arxiv_2604_01237.consistentDegenerateExample`: the explicit degenerate equations
  `0x + 0y + 0z = 1` and `0x + 0y + 0z = 0` in three real unknowns.
* `Papers.arxiv_2604_01237.IsSystemConsistent`,
  `Papers.arxiv_2604_01237.IsEquationSetConsistent`: consistency of indexed and finite-set
  systems of linear equations, plus `isSystemSolution_univ_iff_mulVec` linking to `A.mulVec x = b`.
* `Papers.arxiv_2604_01237.tetrahedronSystem`,
  `Papers.arxiv_2604_01237.tetrahedronSystem_three_consistent_and_inconsistent`,
  `Papers.arxiv_2604_01237.tetrahedronEquationSet_three_consistent_and_inconsistent`: the
  four-plane tetrahedral counterexample to three-equation sufficiency in `ℝ³`.
* `Papers.arxiv_2604_01237.finrank_direction_inf_two_planes_r3`,
  `Papers.arxiv_2604_01237.existsUnique_mem_inf_line_plane_r3`,
  `Papers.arxiv_2604_01237.helly_planes_r3`,
  `Papers.arxiv_2604_01237.helly_planes_r3_finset`,
  `Papers.arxiv_2604_01237.exists_inconsistent_four_subsystem_of_inconsistent`: Helly's theorem
  for planes in `ℝ³` via the plane-line-point argument and its sampling contrapositive.
* `Papers.arxiv_2604_01237.helly_lines_r2`,
  `Papers.arxiv_2604_01237.helly_lines_r2_finset`: Helly's theorem for lines in `ℝ²`.
* `Papers.arxiv_2604_01237.helly_affineSubspaces`,
  `Papers.arxiv_2604_01237.helly_linear_systems`,
  `Papers.arxiv_2604_01237.helly_linear_systems_finset`: Helly's theorem for affine subspaces
  and linear systems in `k` unknowns over an arbitrary field `K`.

## Source correspondence

* `arXiv:2604.01237v1`, §2 ("Overdetermined systems: sampling for consistency"):
  `isSystemSolution_univ_iff_mulVec`, `isSystemConsistent_univ_iff_exists_mulVec`,
  `exists_inconsistent_four_subsystem_of_inconsistent`.
* `arXiv:2604.01237v1`, §3 ("Conventions and notations"):
  `LinearEquation`, `LinearEquation.IsConsistent`, `LinearEquation.IsDegenerate`,
  `LinearEquation.IsNondegenerate`, `inconsistentDegenerateExample`,
  `consistentDegenerateExample`.
* `arXiv:2604.01237v1`, §4 ("A tetrahedral example", `\label{tetrahedron-system}` and unnumbered
  Proposition): `tetrahedronSystem`, `tetrahedronEquationSet`,
  `tetrahedronSystem_three_consistent_and_inconsistent`,
  `tetrahedronEquationSet_three_consistent_and_inconsistent`.
* `arXiv:2604.01237v1`, §5 ("Four equations suffice", Helly for Planes in `ℝ³`):
  `finrank_direction_inf_two_planes_r3`, `existsUnique_mem_inf_line_plane_r3`,
  `helly_planes_r3`, `helly_planes_r3_finset`, `helly_planes_r3_nonvacuous`.
* `arXiv:2604.01237v1`, §5.1 ("Follow-up exercises"):
  `helly_lines_r2`, `helly_lines_r2_finset`, `helly_affineSubspaces`,
  `helly_linear_systems`, `helly_linear_systems_finset`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2604_01237

/-! ### §3 Conventions, linear equations, and affine solution spaces -/

/-- A single linear equation `∑ i, coeffs i * x i = rhs` in `n` unknowns over a type `K` of
scalars. -/
@[ext]
structure LinearEquation (K : Type*) (n : ℕ) where
  /-- The tuple of coefficients of the `n` unknowns. -/
  coeffs : Fin n → K
  /-- The constant right-hand side of the equation. -/
  rhs : K
  deriving DecidableEq

namespace LinearEquation

section CommSemiring

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The left-hand side `x ↦ ∑ i, E.coeffs i * x i` of a linear equation `E`, bundled as a
`K`-linear form on `Fin n → K`. -/
def linearForm (E : LinearEquation K n) : (Fin n → K) →ₗ[K] K where
  toFun x := ∑ i : Fin n, E.coeffs i * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Alias for `LinearEquation.linearForm`, evaluating the left-hand side of `E`. -/
abbrev lhs (E : LinearEquation K n) : (Fin n → K) →ₗ[K] K :=
  E.linearForm

theorem linearForm_def (E : LinearEquation K n) :
    (E.linearForm : (Fin n → K) → K) = fun x ↦ ∑ i : Fin n, E.coeffs i * x i := by
  rfl

@[simp, grind =]
theorem linearForm_apply (E : LinearEquation K n) (x : Fin n → K) :
    E.linearForm x = ∑ i : Fin n, E.coeffs i * x i := by
  rfl

/-- A vector `x : Fin n → K` is a solution of `E` if `∑ i, E.coeffs i * x i = E.rhs`. -/
def IsSolution (E : LinearEquation K n) (x : Fin n → K) : Prop :=
  ∑ i : Fin n, E.coeffs i * x i = E.rhs

theorem isSolution_def (E : LinearEquation K n) (x : Fin n → K) :
    E.IsSolution x = (∑ i : Fin n, E.coeffs i * x i = E.rhs) := by
  rfl

@[simp, grind =]
theorem isSolution_iff (E : LinearEquation K n) (x : Fin n → K) :
    E.IsSolution x ↔ ∑ i : Fin n, E.coeffs i * x i = E.rhs := by
  rfl

theorem isSolution_iff_linearForm_eq (E : LinearEquation K n) (x : Fin n → K) :
    E.IsSolution x ↔ E.linearForm x = E.rhs := by
  rfl

/-- The set of all solutions `x : Fin n → K` to the linear equation `E`. -/
def solutionSet (E : LinearEquation K n) : Set (Fin n → K) :=
  {x | E.IsSolution x}

theorem solutionSet_def (E : LinearEquation K n) :
    E.solutionSet = {x | E.IsSolution x} := by
  rfl

@[simp, grind =]
theorem mem_solutionSet (E : LinearEquation K n) (x : Fin n → K) :
    x ∈ E.solutionSet ↔ E.IsSolution x := by
  rfl

/-- A linear equation is consistent if it admits at least one solution in `Fin n → K`. -/
def IsConsistent (E : LinearEquation K n) : Prop :=
  ∃ x : Fin n → K, E.IsSolution x

theorem isConsistent_def (E : LinearEquation K n) :
    E.IsConsistent = ∃ x : Fin n → K, E.IsSolution x := by
  rfl

@[simp, grind =]
theorem isConsistent_iff (E : LinearEquation K n) :
    E.IsConsistent ↔ ∃ x : Fin n → K, E.IsSolution x := by
  rfl

theorem isConsistent_iff_solutionSet_nonempty (E : LinearEquation K n) :
    E.IsConsistent ↔ E.solutionSet.Nonempty := by
  rfl

/-- A linear equation is degenerate if all coefficients of the unknowns are zero. -/
def IsDegenerate (E : LinearEquation K n) : Prop :=
  E.coeffs = 0

theorem isDegenerate_def (E : LinearEquation K n) :
    E.IsDegenerate = (E.coeffs = 0) := by
  rfl

@[simp, grind =]
theorem isDegenerate_iff (E : LinearEquation K n) :
    E.IsDegenerate ↔ E.coeffs = 0 := by
  rfl

theorem isDegenerate_iff_forall_coeffs_eq_zero (E : LinearEquation K n) :
    E.IsDegenerate ↔ ∀ i : Fin n, E.coeffs i = 0 := by
  rw [isDegenerate_iff, funext_iff]
  rfl

/-- A linear equation is nondegenerate if not all of its coefficients are zero. -/
def IsNondegenerate (E : LinearEquation K n) : Prop :=
  ¬ E.IsDegenerate

theorem isNondegenerate_def (E : LinearEquation K n) :
    E.IsNondegenerate = ¬ E.IsDegenerate := by
  rfl

@[simp, grind =]
theorem isNondegenerate_iff (E : LinearEquation K n) :
    E.IsNondegenerate ↔ ¬ E.IsDegenerate := by
  rfl

theorem isNondegenerate_iff_exists_coeff_ne_zero (E : LinearEquation K n) :
    E.IsNondegenerate ↔ ∃ i : Fin n, E.coeffs i ≠ 0 := by
  rw [isNondegenerate_iff, isDegenerate_iff_forall_coeffs_eq_zero]
  push Not
  rfl

/-- The associated linear form of `E` vanishes if and only if `E` is degenerate. -/
theorem linearForm_eq_zero_iff (E : LinearEquation K n) :
    E.linearForm = 0 ↔ E.IsDegenerate := by
  classical
  rw [isDegenerate_iff_forall_coeffs_eq_zero]
  constructor
  · intro h i
    have hi := DFunLike.congr_fun h (Pi.single i 1)
    simpa [Pi.single_apply] using hi
  · intro h
    ext x
    simp [h]

/-- A nondegenerate linear equation has a nonzero associated linear form. -/
theorem IsNondegenerate.linearForm_ne_zero {E : LinearEquation K n} (hE : E.IsNondegenerate) :
    E.linearForm ≠ 0 := by
  rwa [Ne, linearForm_eq_zero_iff]

/-- A nondegenerate linear equation in `n` unknowns requires at least one unknown (`1 ≤ n`). -/
theorem IsNondegenerate.pos_of_fin {E : LinearEquation K n} (hE : E.IsNondegenerate) :
    1 ≤ n := by
  rcases E.isNondegenerate_iff_exists_coeff_ne_zero.mp hE with ⟨i, _⟩
  exact Nat.succ_le_of_lt i.pos

/-- Over any commutative semiring, a degenerate linear equation `0 = rhs` is consistent if and
only if `rhs = 0`. -/
theorem IsDegenerate.isConsistent_iff {E : LinearEquation K n} (hE : E.IsDegenerate) :
    E.IsConsistent ↔ E.rhs = 0 := by
  rw [isDegenerate_iff_forall_coeffs_eq_zero] at hE
  constructor
  · rintro ⟨x, hx⟩
    rw [isSolution_iff] at hx
    simpa [hE] using hx.symm
  · intro hrhs
    refine ⟨0, ?_⟩
    simp [isSolution_iff, hE, hrhs]

/-- When a degenerate linear equation has zero right-hand side, every vector is a solution. -/
theorem IsDegenerate.solutionSet_eq_univ {E : LinearEquation K n}
    (hE : E.IsDegenerate) (hrhs : E.rhs = 0) :
    E.solutionSet = Set.univ := by
  rw [isDegenerate_iff_forall_coeffs_eq_zero] at hE
  ext x
  simp [hE, hrhs]

/-- When a degenerate linear equation has nonzero right-hand side, its solution set is empty. -/
theorem IsDegenerate.solutionSet_eq_empty {E : LinearEquation K n}
    (hE : E.IsDegenerate) (hrhs : E.rhs ≠ 0) :
    E.solutionSet = ∅ := by
  rw [isDegenerate_iff_forall_coeffs_eq_zero] at hE
  ext x
  simp [hE, hrhs.symm]

end CommSemiring

section CommRing

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The solution set of `E` bundled as an affine subspace of `Fin n → K`, defined as the preimage
of the singleton affine subspace `{E.rhs}` under `E.linearForm.toAffineMap`. -/
def solutionAffineSubspace (E : LinearEquation K n) : AffineSubspace K (Fin n → K) :=
  ({E.rhs} : AffineSubspace K K).comap E.linearForm.toAffineMap

theorem solutionAffineSubspace_def (E : LinearEquation K n) :
    E.solutionAffineSubspace = ({E.rhs} : AffineSubspace K K).comap E.linearForm.toAffineMap := by
  rfl

@[simp]
theorem coe_solutionAffineSubspace (E : LinearEquation K n) :
    (E.solutionAffineSubspace : Set (Fin n → K)) = E.solutionSet := by
  ext x
  simp [solutionAffineSubspace]

@[simp, grind =]
theorem mem_solutionAffineSubspace (E : LinearEquation K n) (x : Fin n → K) :
    x ∈ E.solutionAffineSubspace ↔ E.IsSolution x := by
  rw [← SetLike.mem_coe, coe_solutionAffineSubspace, mem_solutionSet]

theorem solutionAffineSubspace_ne_bot_iff (E : LinearEquation K n) :
    E.solutionAffineSubspace ≠ ⊥ ↔ E.IsConsistent := by
  rw [← AffineSubspace.nonempty_iff_ne_bot, coe_solutionAffineSubspace,
    isConsistent_iff_solutionSet_nonempty]

/-- If `E` is consistent, the direction of its solution affine subspace is the kernel of
`E.linearForm`. -/
theorem IsConsistent.direction_solutionAffineSubspace {E : LinearEquation K n}
    (hE : E.IsConsistent) :
    E.solutionAffineSubspace.direction = LinearMap.ker E.linearForm := by
  have hne : E.solutionAffineSubspace ≠ ⊥ := (E.solutionAffineSubspace_ne_bot_iff).mpr hE
  rw [solutionAffineSubspace, AffineSubspace.direction_comap hne,
    AffineSubspace.direction_singleton, LinearMap.toAffineMap_linear]
  rfl

end CommRing

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- Every nondegenerate linear equation over a field is consistent: if `E.coeffs i₀ ≠ 0`, setting
the `i₀`-th coordinate to `(E.coeffs i₀)⁻¹ * E.rhs` and all other coordinates to `0` solves `E`. -/
theorem IsNondegenerate.isConsistent {E : LinearEquation K n} (hE : E.IsNondegenerate) :
    E.IsConsistent := by
  classical
  rcases E.isNondegenerate_iff_exists_coeff_ne_zero.mp hE with ⟨i₀, hi₀⟩
  refine ⟨Pi.single i₀ ((E.coeffs i₀)⁻¹ * E.rhs), ?_⟩
  rw [isSolution_iff, Finset.sum_eq_single i₀]
  · rw [Pi.single_eq_same, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi₀_mem
    exact False.elim (hi₀_mem (Finset.mem_univ i₀))

/-- The solution affine subspace of a nondegenerate linear equation over a field is nonempty. -/
theorem IsNondegenerate.solutionAffineSubspace_ne_bot {E : LinearEquation K n}
    (hE : E.IsNondegenerate) :
    E.solutionAffineSubspace ≠ ⊥ :=
  (E.solutionAffineSubspace_ne_bot_iff).mpr hE.isConsistent

/-- The direction of the solution affine subspace of a nondegenerate linear equation over a field
is `LinearMap.ker E.linearForm`. -/
theorem IsNondegenerate.direction_solutionAffineSubspace {E : LinearEquation K n}
    (hE : E.IsNondegenerate) :
    E.solutionAffineSubspace.direction = LinearMap.ker E.linearForm :=
  hE.isConsistent.direction_solutionAffineSubspace

/-- Over a field `K`, the solution affine subspace of a nondegenerate linear equation in `n`
unknowns is an affine hyperplane of dimension `n - 1` (note that nondegeneracy automatically
implies `1 ≤ n`). -/
theorem IsNondegenerate.finrank_direction_solutionAffineSubspace {E : LinearEquation K n}
    (hE : E.IsNondegenerate) :
    Module.finrank K E.solutionAffineSubspace.direction = n - 1 := by
  have hn : 1 ≤ n := hE.pos_of_fin
  rw [hE.direction_solutionAffineSubspace]
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hE.linearForm_ne_zero
  rw [Module.finrank_fin_fun] at hker
  omega

/-- Over `ℝ`, a nondegenerate linear equation in `3` unknowns defines an affine plane (direction
of dimension `2`) in `ℝ³`. -/
theorem IsNondegenerate.finrank_direction_r3 {E : LinearEquation ℝ 3} (hE : E.IsNondegenerate) :
    Module.finrank ℝ E.solutionAffineSubspace.direction = 2 :=
  hE.finrank_direction_solutionAffineSubspace

/-- Over `ℝ`, a nondegenerate linear equation in `2` unknowns defines an affine line (direction
of dimension `1`) in `ℝ²`. -/
theorem IsNondegenerate.finrank_direction_r2 {E : LinearEquation ℝ 2} (hE : E.IsNondegenerate) :
    Module.finrank ℝ E.solutionAffineSubspace.direction = 1 :=
  hE.finrank_direction_solutionAffineSubspace

end Field

end LinearEquation

/-! ### Explicit degenerate examples in §3 -/

/-- The inconsistent degenerate linear equation `0x + 0y + 0z = 1` in three real unknowns. -/
def inconsistentDegenerateExample : LinearEquation ℝ 3 :=
  ⟨![0, 0, 0], 1⟩

/-- The equation `0x + 0y + 0z = 1` is degenerate. -/
theorem inconsistentDegenerateExample_isDegenerate :
    inconsistentDegenerateExample.IsDegenerate := by
  rw [LinearEquation.isDegenerate_iff_forall_coeffs_eq_zero]
  intro i
  fin_cases i <;> rfl

/-- The degenerate equation `0x + 0y + 0z = 1` is inconsistent. -/
theorem inconsistentDegenerateExample_not_isConsistent :
    ¬ inconsistentDegenerateExample.IsConsistent := by
  rw [inconsistentDegenerateExample_isDegenerate.isConsistent_iff]
  exact one_ne_zero

/-- The consistent degenerate linear equation `0x + 0y + 0z = 0` in three real unknowns. -/
def consistentDegenerateExample : LinearEquation ℝ 3 :=
  ⟨![0, 0, 0], 0⟩

/-- The equation `0x + 0y + 0z = 0` is degenerate. -/
theorem consistentDegenerateExample_isDegenerate :
    consistentDegenerateExample.IsDegenerate := by
  rw [LinearEquation.isDegenerate_iff_forall_coeffs_eq_zero]
  intro i
  fin_cases i <;> rfl

/-- The degenerate equation `0x + 0y + 0z = 0` is consistent. -/
theorem consistentDegenerateExample_isConsistent :
    consistentDegenerateExample.IsConsistent := by
  rw [consistentDegenerateExample_isDegenerate.isConsistent_iff]
  rfl

/-! ### Systems of linear equations and matrix-vector form (§§2–3) -/

section Systems

variable {K : Type*} {n : ℕ}

/-- The system of `m` linear equations associated to a coefficient matrix `A : Matrix m (Fin n) K`
and right-hand side vector `b : m → K`. -/
def systemOfMatrix {m : Type*} (A : Matrix m (Fin n) K) (b : m → K) : m → LinearEquation K n :=
  fun i ↦ ⟨A i, b i⟩

@[simp, grind =]
theorem systemOfMatrix_coeffs {m : Type*} (A : Matrix m (Fin n) K) (b : m → K) (i : m) :
    (systemOfMatrix A b i).coeffs = A i := by
  rfl

@[simp, grind =]
theorem systemOfMatrix_rhs {m : Type*} (A : Matrix m (Fin n) K) (b : m → K) (i : m) :
    (systemOfMatrix A b i).rhs = b i := by
  rfl

section CommSemiring

variable [CommSemiring K]

/-- A vector `x : Fin n → K` solves the subsystem of an indexed family `T : ι → LinearEquation K n`
restricted to `s : Finset ι` if `x` solves `T i` for every `i ∈ s`. -/
def IsSystemSolution {ι : Type*} (s : Finset ι) (T : ι → LinearEquation K n)
    (x : Fin n → K) : Prop :=
  ∀ i ∈ s, (T i).IsSolution x

theorem isSystemSolution_def {ι : Type*} (s : Finset ι) (T : ι → LinearEquation K n)
    (x : Fin n → K) :
    IsSystemSolution s T x = ∀ i ∈ s, (T i).IsSolution x := by
  rfl

@[simp, grind =]
theorem isSystemSolution_iff {ι : Type*} (s : Finset ι) (T : ι → LinearEquation K n)
    (x : Fin n → K) :
    IsSystemSolution s T x ↔ ∀ i ∈ s, (T i).IsSolution x := by
  rfl

/-- An indexed system `(s, T)` of linear equations is consistent if there exists a common solution
`x : Fin n → K` to all equations `T i` with `i ∈ s`. -/
def IsSystemConsistent {ι : Type*} (s : Finset ι) (T : ι → LinearEquation K n) : Prop :=
  ∃ x : Fin n → K, IsSystemSolution s T x

theorem isSystemConsistent_def {ι : Type*} (s : Finset ι) (T : ι → LinearEquation K n) :
    IsSystemConsistent s T = ∃ x : Fin n → K, IsSystemSolution s T x := by
  rfl

@[simp, grind =]
theorem isSystemConsistent_iff {ι : Type*} (s : Finset ι) (T : ι → LinearEquation K n) :
    IsSystemConsistent s T ↔ ∃ x : Fin n → K, IsSystemSolution s T x := by
  rfl

/-- Consistency is monotone with respect to taking smaller subsystems. -/
theorem IsSystemConsistent.mono {ι : Type*} {s₁ s₂ : Finset ι} {T : ι → LinearEquation K n}
    (hsub : s₁ ⊆ s₂) (hcons : IsSystemConsistent s₂ T) :
    IsSystemConsistent s₁ T := by
  rcases hcons with ⟨x, hx⟩
  exact ⟨x, fun i hi ↦ hx i (hsub hi)⟩

/-- Consistency of a finite set `S` of linear equations in `n` unknowns over `K`. -/
def IsEquationSetConsistent (S : Finset (LinearEquation K n)) : Prop :=
  ∃ x : Fin n → K, ∀ E ∈ S, E.IsSolution x

theorem isEquationSetConsistent_def (S : Finset (LinearEquation K n)) :
    IsEquationSetConsistent S = ∃ x : Fin n → K, ∀ E ∈ S, E.IsSolution x := by
  rfl

@[simp, grind =]
theorem isEquationSetConsistent_iff (S : Finset (LinearEquation K n)) :
    IsEquationSetConsistent S ↔ ∃ x : Fin n → K, ∀ E ∈ S, E.IsSolution x := by
  rfl

theorem isEquationSetConsistent_iff_isSystemConsistent (S : Finset (LinearEquation K n)) :
    IsEquationSetConsistent S ↔ IsSystemConsistent S id := by
  rfl

/-- Consistency of a finite set of linear equations is equivalent to nonemptiness of the
intersection of their solution sets. -/
theorem biInter_solutionSet_nonempty_iff (S : Finset (LinearEquation K n)) :
    (⋂ E ∈ S, E.solutionSet).Nonempty ↔ IsEquationSetConsistent S := by
  simp [Set.Nonempty, IsEquationSetConsistent]

/-- Solving the full linear system `systemOfMatrix A b` is equivalent to solving the matrix-vector
equation `A.mulVec x = b`. -/
theorem isSystemSolution_univ_iff_mulVec {m : Type*} [Fintype m]
    (A : Matrix m (Fin n) K) (b : m → K) (x : Fin n → K) :
    IsSystemSolution Finset.univ (systemOfMatrix A b) x ↔ A.mulVec x = b := by
  simp [IsSystemSolution, systemOfMatrix, Matrix.mulVec, dotProduct, funext_iff]

/-- Consistency of the linear system `systemOfMatrix A b` is equivalent to `b` lying in the image
of `A.mulVec`. -/
theorem isSystemConsistent_univ_iff_exists_mulVec {m : Type*} [Fintype m]
    (A : Matrix m (Fin n) K) (b : m → K) :
    IsSystemConsistent Finset.univ (systemOfMatrix A b) ↔ ∃ x : Fin n → K, A.mulVec x = b := by
  simp_rw [IsSystemConsistent, isSystemSolution_univ_iff_mulVec]

end CommSemiring

section CommRing

variable [CommRing K]

private lemma mem_biInf_affineSubspace_iff {ι V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (P : ι → AffineSubspace K V) (x : V) :
    x ∈ (⨅ i ∈ s, P i : AffineSubspace K V) ↔ ∀ i ∈ s, x ∈ P i := by
  rw [← SetLike.mem_coe, AffineSubspace.coe_iInf]
  simp

@[simp]
theorem biInf_solutionAffineSubspace_ne_bot_iff {ι : Type*} (s : Finset ι)
    (T : ι → LinearEquation K n) :
    (⨅ i ∈ s, (T i).solutionAffineSubspace) ≠ ⊥ ↔ IsSystemConsistent s T := by
  rw [← AffineSubspace.nonempty_iff_ne_bot]
  simp only [Set.Nonempty, SetLike.mem_coe, mem_biInf_affineSubspace_iff,
    LinearEquation.mem_solutionAffineSubspace, isSystemConsistent_iff, isSystemSolution_iff]

/-- Consistency of a finite set of linear equations is equivalent to the infimum of their solution
affine subspaces being non-bottom. -/
theorem biInf_solutionAffineSubspace_finset_ne_bot_iff (S : Finset (LinearEquation K n)) :
    (⨅ E ∈ S, E.solutionAffineSubspace) ≠ ⊥ ↔ IsEquationSetConsistent S := by
  rw [isEquationSetConsistent_iff_isSystemConsistent, ← biInf_solutionAffineSubspace_ne_bot_iff]
  rfl

end CommRing

end Systems

/-! ### §4 A tetrahedral example -/

/-- The tetrahedral system of four linear equations in three real unknowns:
1. `x + 0y + 0z = 0` (`yz`-plane),
2. `0x + y + 0z = 0` (`xz`-plane),
3. `0x + 0y + z = 0` (`xy`-plane),
4. `x + y + z = 1` (slanted plane). -/
def tetrahedronSystem : Fin 4 → LinearEquation ℝ 3
  | 0 => ⟨![1, 0, 0], 0⟩
  | 1 => ⟨![0, 1, 0], 0⟩
  | 2 => ⟨![0, 0, 1], 0⟩
  | 3 => ⟨![1, 1, 1], 1⟩

/-- The finite set of the four equations of `tetrahedronSystem`. -/
noncomputable def tetrahedronEquationSet : Finset (LinearEquation ℝ 3) :=
  Finset.univ.image tetrahedronSystem

/-- Each of the four equations in `tetrahedronSystem` is nondegenerate. -/
theorem tetrahedronSystem_isNondegenerate (i : Fin 4) :
    (tetrahedronSystem i).IsNondegenerate := by
  rw [LinearEquation.isNondegenerate_iff_exists_coeff_ne_zero]
  fin_cases i
  · exact ⟨0, by norm_num [tetrahedronSystem]⟩
  · exact ⟨1, by norm_num [tetrahedronSystem]⟩
  · exact ⟨2, by norm_num [tetrahedronSystem]⟩
  · exact ⟨0, by norm_num [tetrahedronSystem]⟩

/-- Each of the four equations in `tetrahedronSystem` is consistent. -/
theorem tetrahedronSystem_isConsistent (i : Fin 4) :
    (tetrahedronSystem i).IsConsistent :=
  (tetrahedronSystem_isNondegenerate i).isConsistent

/-- The four equations of `tetrahedronSystem` are pairwise distinct. -/
theorem tetrahedronSystem_injective : Function.Injective tetrahedronSystem := by
  intro i j hij
  have h0 := congr_fun (congr_arg LinearEquation.coeffs hij) 0
  have h1 := congr_fun (congr_arg LinearEquation.coeffs hij) 1
  have hr := congr_arg LinearEquation.rhs hij
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronSystem] at h0 h1 hr <;> rfl

/-- `tetrahedronEquationSet` contains exactly `4` distinct linear equations. -/
@[simp]
theorem card_tetrahedronEquationSet : #tetrahedronEquationSet = 4 := by
  classical
  rw [tetrahedronEquationSet, Finset.card_image_of_injective _ tetrahedronSystem_injective,
    Finset.card_fin]

private lemma isSolution_tetrahedron_0 (x : Fin 3 → ℝ) :
    (tetrahedronSystem 0).IsSolution x ↔ x 0 = 0 := by
  simp [tetrahedronSystem, Fin.sum_univ_three]

private lemma isSolution_tetrahedron_1 (x : Fin 3 → ℝ) :
    (tetrahedronSystem 1).IsSolution x ↔ x 1 = 0 := by
  simp [tetrahedronSystem, Fin.sum_univ_three]

private lemma isSolution_tetrahedron_2 (x : Fin 3 → ℝ) :
    (tetrahedronSystem 2).IsSolution x ↔ x 2 = 0 := by
  simp [tetrahedronSystem, Fin.sum_univ_three]

private lemma isSolution_tetrahedron_3 (x : Fin 3 → ℝ) :
    (tetrahedronSystem 3).IsSolution x ↔ x 0 + x 1 + x 2 = 1 := by
  simp [tetrahedronSystem, Fin.sum_univ_three]

/-- Choosing the first three equations `{0, 1, 2}` of `tetrahedronSystem` gives the unique solution
`(0, 0, 0)` (the origin). -/
theorem tetrahedronSystem_solution_012 (x : Fin 3 → ℝ) :
    IsSystemSolution ({0, 1, 2} : Finset (Fin 4)) tetrahedronSystem x ↔ x = ![0, 0, 0] := by
  constructor
  · intro hx
    have h0 := (isSolution_tetrahedron_0 x).mp (hx 0 (by simp))
    have h1 := (isSolution_tetrahedron_1 x).mp (hx 1 (by simp))
    have h2 := (isSolution_tetrahedron_2 x).mp (hx 2 (by simp))
    ext k
    fin_cases k <;> simp [h0, h1, h2]
  · rintro rfl i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (isSolution_tetrahedron_0 _).mpr rfl
    · exact (isSolution_tetrahedron_1 _).mpr rfl
    · exact (isSolution_tetrahedron_2 _).mpr rfl

/-- Choosing equations `{0, 1, 3}` of `tetrahedronSystem` gives the unique solution `(0, 0, 1)`. -/
theorem tetrahedronSystem_solution_013 (x : Fin 3 → ℝ) :
    IsSystemSolution ({0, 1, 3} : Finset (Fin 4)) tetrahedronSystem x ↔ x = ![0, 0, 1] := by
  constructor
  · intro hx
    have h0 := (isSolution_tetrahedron_0 x).mp (hx 0 (by simp))
    have h1 := (isSolution_tetrahedron_1 x).mp (hx 1 (by simp))
    have h3 := (isSolution_tetrahedron_3 x).mp (hx 3 (by simp))
    have h2 : x 2 = 1 := by linarith
    ext k
    fin_cases k <;> simp [h0, h1, h2]
  · rintro rfl i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (isSolution_tetrahedron_0 _).mpr rfl
    · exact (isSolution_tetrahedron_1 _).mpr rfl
    · exact (isSolution_tetrahedron_3 _).mpr (by norm_num)

/-- Choosing equations `{0, 2, 3}` of `tetrahedronSystem` gives the unique solution `(0, 1, 0)`. -/
theorem tetrahedronSystem_solution_023 (x : Fin 3 → ℝ) :
    IsSystemSolution ({0, 2, 3} : Finset (Fin 4)) tetrahedronSystem x ↔ x = ![0, 1, 0] := by
  constructor
  · intro hx
    have h0 := (isSolution_tetrahedron_0 x).mp (hx 0 (by simp))
    have h2 := (isSolution_tetrahedron_2 x).mp (hx 2 (by simp))
    have h3 := (isSolution_tetrahedron_3 x).mp (hx 3 (by simp))
    have h1 : x 1 = 1 := by linarith
    ext k
    fin_cases k <;> simp [h0, h1, h2]
  · rintro rfl i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (isSolution_tetrahedron_0 _).mpr rfl
    · exact (isSolution_tetrahedron_2 _).mpr rfl
    · exact (isSolution_tetrahedron_3 _).mpr (by norm_num)

/-- Choosing equations `{1, 2, 3}` of `tetrahedronSystem` gives the unique solution `(1, 0, 0)`. -/
theorem tetrahedronSystem_solution_123 (x : Fin 3 → ℝ) :
    IsSystemSolution ({1, 2, 3} : Finset (Fin 4)) tetrahedronSystem x ↔ x = ![1, 0, 0] := by
  constructor
  · intro hx
    have h1 := (isSolution_tetrahedron_1 x).mp (hx 1 (by simp))
    have h2 := (isSolution_tetrahedron_2 x).mp (hx 2 (by simp))
    have h3 := (isSolution_tetrahedron_3 x).mp (hx 3 (by simp))
    have h0 : x 0 = 1 := by linarith
    ext k
    fin_cases k <;> simp [h0, h1, h2]
  · rintro rfl i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (isSolution_tetrahedron_1 _).mpr rfl
    · exact (isSolution_tetrahedron_2 _).mpr rfl
    · exact (isSolution_tetrahedron_3 _).mpr (by norm_num)

/-- Every `3`-equation subsystem of the tetrahedral linear system is consistent, whereas the full
`4`-equation system is inconsistent (indexed form). -/
theorem tetrahedronSystem_three_consistent_and_inconsistent :
    (∀ I : Finset (Fin 4), #I = 3 → IsSystemConsistent I tetrahedronSystem) ∧
      ¬ IsSystemConsistent Finset.univ tetrahedronSystem := by
  constructor
  · intro I hI
    have hcompl : #(Iᶜ) = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hI]
    rcases Finset.card_eq_one.mp hcompl with ⟨j, hj⟩
    have hI_eq : I = ({j} : Finset (Fin 4))ᶜ := by
      rw [← hj, compl_compl]
    subst hI_eq
    fin_cases j
    · refine ⟨![1, 0, 0], fun i hi ↦ ?_⟩
      exact (tetrahedronSystem_solution_123 ![1, 0, 0]).mpr rfl i (by revert i hi; decide)
    · refine ⟨![0, 1, 0], fun i hi ↦ ?_⟩
      exact (tetrahedronSystem_solution_023 ![0, 1, 0]).mpr rfl i (by revert i hi; decide)
    · refine ⟨![0, 0, 1], fun i hi ↦ ?_⟩
      exact (tetrahedronSystem_solution_013 ![0, 0, 1]).mpr rfl i (by revert i hi; decide)
    · refine ⟨![0, 0, 0], fun i hi ↦ ?_⟩
      exact (tetrahedronSystem_solution_012 ![0, 0, 0]).mpr rfl i (by revert i hi; decide)
  · rintro ⟨x, hx⟩
    have h0 := (isSolution_tetrahedron_0 x).mp (hx 0 (Finset.mem_univ _))
    have h1 := (isSolution_tetrahedron_1 x).mp (hx 1 (Finset.mem_univ _))
    have h2 := (isSolution_tetrahedron_2 x).mp (hx 2 (Finset.mem_univ _))
    have h3 := (isSolution_tetrahedron_3 x).mp (hx 3 (Finset.mem_univ _))
    linarith

/-- Every `3`-equation subset of `tetrahedronEquationSet` is consistent, whereas
`tetrahedronEquationSet` as a whole is inconsistent (`Finset` form). -/
theorem tetrahedronEquationSet_three_consistent_and_inconsistent :
    (∀ J ⊆ tetrahedronEquationSet, #J = 3 → IsEquationSetConsistent J) ∧
      ¬ IsEquationSetConsistent tetrahedronEquationSet := by
  classical
  obtain ⟨hthree, hfull⟩ := tetrahedronSystem_three_consistent_and_inconsistent
  constructor
  · intro J hJsub hJcard
    let I : Finset (Fin 4) := Finset.univ.filter fun i ↦ tetrahedronSystem i ∈ J
    have himage : I.image tetrahedronSystem = J := by
      ext E
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hE
        have hE' : E ∈ Finset.univ.image tetrahedronSystem := hJsub hE
        rcases Finset.mem_image.mp hE' with ⟨i, _, rfl⟩
        exact ⟨i, hE, rfl⟩
    have hIcard : #I = 3 := by
      rw [← Finset.card_image_of_injective I tetrahedronSystem_injective, himage, hJcard]
    rcases hthree I hIcard with ⟨x, hx⟩
    refine ⟨x, fun E hE ↦ ?_⟩
    rw [← himage] at hE
    rcases Finset.mem_image.mp hE with ⟨i, hi, rfl⟩
    exact hx i hi
  · rintro ⟨x, hx⟩
    apply hfull
    refine ⟨x, fun i _ ↦ hx (tetrahedronSystem i) ?_⟩
    rw [tetrahedronEquationSet]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-! ### §5 Four equations suffice: Helly's theorem for planes in `ℝ³` -/

/-- Helper lemma: if a nonempty affine subspace `A` is not contained in an affine subspace `P` that
meets `A`, then the direction of `A ⊓ P` is a strict submodule of the direction of `A`. -/
private lemma direction_inf_lt_left {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {A P : AffineSubspace K V} {p : V} (hp : p ∈ A ⊓ P) (hnotle : ¬ A ≤ P) :
    (A ⊓ P).direction < A.direction := by
  have hpA : p ∈ A := hp.1
  have hpP : p ∈ P := hp.2
  rw [AffineSubspace.direction_inf_of_mem hpA hpP]
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  apply hnotle
  have hdir : A.direction ≤ P.direction := by
    calc
      A.direction = A.direction ⊓ P.direction := heq.symm
      _ ≤ P.direction := inf_le_right
  exact AffineSubspace.le_of_direction_le hdir ⟨p, hpA, hpP⟩

/-- Helper lemma: if a nonempty affine subspace `A` has `0`-dimensional direction (`direction = ⊥`),
then any affine subspace `P` that meets `A` contains `A` (and indeed `A = {p}` for its unique
point `p`). -/
private lemma le_of_direction_eq_bot_of_nonempty_inf {K V : Type*} [Ring K] [AddCommGroup V]
    [Module K V] {A P : AffineSubspace K V} (hbot : A.direction = ⊥)
    (hmeet : (A ⊓ P : Set V).Nonempty) :
    A ≤ P := by
  rcases hmeet with ⟨p, hp⟩
  exact AffineSubspace.le_of_direction_le (hbot.symm ▸ bot_le) ⟨p, hp.1, hp.2⟩

/-- Cardinality bound for pairs `{a, b}` in a `Finset`. -/
private lemma card_pair_le_two {ι : Type*} [DecidableEq ι] (a b : ι) :
    #({a, b} : Finset ι) ≤ 2 := by
  have h1 := Finset.card_insert_le a ({b} : Finset ι)
  have h2 : #({b} : Finset ι) = 1 := Finset.card_singleton b
  omega

/-- Cardinality bound for triples `{a, b, c}` in a `Finset`. -/
private lemma card_triple_le_three {ι : Type*} [DecidableEq ι] (a b c : ι) :
    #({a, b, c} : Finset ι) ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset ι)
  have h2 := card_pair_le_two b c
  omega

/-- Cardinality bound for quadruples `{a, b, c, d}` in a `Finset`. -/
private lemma card_quadruple_le_four {ι : Type*} [DecidableEq ι] (a b c d : ι) :
    #({a, b, c, d} : Finset ι) ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset ι)
  have h2 := card_triple_le_three b c d
  omega

/-- Two distinct intersecting affine planes in `ℝ³` meet in an affine line, i.e., an affine
subspace whose direction has dimension `1`. -/
theorem finrank_direction_inf_two_planes_r3 {P₁ P₂ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hne : P₁ ≠ P₂)
    (hdim₁ : Module.finrank ℝ P₁.direction = 2)
    (hdim₂ : Module.finrank ℝ P₂.direction = 2)
    (hmeet : ((P₁ ⊓ P₂ : AffineSubspace ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)).Nonempty) :
    Module.finrank ℝ (P₁ ⊓ P₂).direction = 1 := by
  rcases hmeet with ⟨p, hp⟩
  have hp₁ : p ∈ P₁ := hp.1
  have hp₂ : p ∈ P₂ := hp.2
  have hnotle : ¬ P₁ ≤ P₂ := by
    intro hle
    apply hne
    have hdir_eq : P₁.direction = P₂.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hdim₁.trans hdim₂.symm)
    exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨p, hp₁, hp₂⟩
  have hlt : (P₁ ⊓ P₂).direction < P₁.direction := direction_inf_lt_left hp hnotle
  have hfin_lt : Module.finrank ℝ (P₁ ⊓ P₂).direction < 2 := by
    simpa [hdim₁] using Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank ℝ ↥(P₁.direction ⊔ P₂.direction) ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (P₁.direction ⊔ P₂.direction)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq P₁.direction P₂.direction
  have hinf_dir : (P₁ ⊓ P₂).direction = P₁.direction ⊓ P₂.direction :=
    AffineSubspace.direction_inf_of_mem hp₁ hp₂
  rw [← hinf_dir, hdim₁, hdim₂] at hmod
  omega

/-- An affine line `ℓ` in `ℝ³` (`finrank = 1`) and an affine plane `P₃` meeting `ℓ` in strictly
less than the full line (`¬ ℓ ≤ P₃`) intersect in a unique point `Q`. -/
theorem existsUnique_mem_inf_line_plane_r3 {ℓ P₃ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hdim_line : Module.finrank ℝ ℓ.direction = 1)
    (hnotle : ¬ ℓ ≤ P₃)
    (hmeet : ((ℓ ⊓ P₃ : AffineSubspace ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)).Nonempty) :
    ∃! Q : Fin 3 → ℝ, Q ∈ (ℓ ⊓ P₃ : AffineSubspace ℝ (Fin 3 → ℝ)) := by
  rcases hmeet with ⟨Q, hQ⟩
  have hlt : (ℓ ⊓ P₃).direction < ℓ.direction := direction_inf_lt_left hQ hnotle
  have hfin_lt : Module.finrank ℝ (ℓ ⊓ P₃).direction < 1 := by
    simpa [hdim_line] using Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_zero : Module.finrank ℝ (ℓ ⊓ P₃).direction = 0 := Nat.lt_one_iff.mp hfin_lt
  have hbot : (ℓ ⊓ P₃).direction = ⊥ := Submodule.finrank_eq_zero.mp hfin_zero
  have hsub : ((ℓ ⊓ P₃ : AffineSubspace ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)).Subsingleton :=
    AffineSubspace.direction_eq_bot_iff.mp hbot
  exact ⟨Q, hQ, fun R hR ↦ hsub hR hQ⟩

/-- Helper lemma extracting consistency of any subsystem of size `≤ 4` inside `s` from the `4`-set
consistency hypothesis when `4 ≤ #s`. -/
private lemma consistent_of_card_le_four {ι K : Type*} [CommSemiring K] {n : ℕ}
    {s J : Finset ι} {T : ι → LinearEquation K n}
    (hN : 4 ≤ #s) (hJsub : J ⊆ s) (hJcard : #J ≤ 4)
    (hfour : ∀ I ⊆ s, #I = 4 → IsSystemConsistent I T) :
    IsSystemConsistent J T := by
  rcases Finset.exists_subsuperset_card_eq hJsub hJcard hN with ⟨I, hJI, hIs, hIcard⟩
  exact (hfour I hIs hIcard).mono hJI

/-- **Helly for Planes in `ℝ³`**: let `T` be a system of `N ≥ 4` nondegenerate linear equations in
`3` real unknowns indexed by `s : Finset ι`. If every subsystem of `4` equations is consistent,
then the full system is consistent.

Proved directly via the plane-line-point affine argument without invoking convex Helly or Radon's
theorem. -/
theorem helly_planes_r3 {ι : Type*} {s : Finset ι} {T : ι → LinearEquation ℝ 3}
    (hN : 4 ≤ #s)
    (hnondeg : ∀ i ∈ s, (T i).IsNondegenerate)
    (hfour : ∀ I ⊆ s, #I = 4 → IsSystemConsistent I T) :
    IsSystemConsistent s T := by
  classical
  let P : ι → AffineSubspace ℝ (Fin 3 → ℝ) := fun i ↦ (T i).solutionAffineSubspace
  have hs_nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases hs_nonempty with ⟨i₁, hi₁⟩
  -- Case 1: all N solution planes coincide with `P i₁`.
  by_cases hall_eq : ∀ j ∈ s, P j = P i₁
  · rcases (hnondeg i₁ hi₁).isConsistent with ⟨x, hx⟩
    refine ⟨x, fun j hj ↦ ?_⟩
    rw [← LinearEquation.mem_solutionAffineSubspace]
    change x ∈ P j
    rw [hall_eq j hj]
    exact (LinearEquation.mem_solutionAffineSubspace (T i₁) x).mpr hx
  · -- Case 2: there exist `i₁, i₂ ∈ s` whose solution planes `P i₁ ≠ P i₂` are distinct.
    push Not at hall_eq
    rcases hall_eq with ⟨i₂, hi₂, hP_ne⟩
    have hP12_ne : P i₁ ≠ P i₂ := Ne.symm hP_ne
    -- Append two equations to `{i₁, i₂}` to see `P i₁` and `P i₂` meet.
    have hsub12 : ({i₁, i₂} : Finset ι) ⊆ s := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hcons12 : IsSystemConsistent ({i₁, i₂} : Finset ι) T :=
      consistent_of_card_le_four hN hsub12 ((card_pair_le_two i₁ i₂).trans (by omega)) hfour
    let ℓ : AffineSubspace ℝ (Fin 3 → ℝ) := P i₁ ⊓ P i₂
    have hmeet12 : (ℓ : Set (Fin 3 → ℝ)).Nonempty := by
      rcases hcons12 with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      exact ⟨(LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₁ (by simp)),
        (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₂ (by simp))⟩
    -- Two distinct intersecting planes in `ℝ³` meet in a line `ℓ`.
    have hdim_line : Module.finrank ℝ ℓ.direction = 1 :=
      finrank_direction_inf_two_planes_r3 hP12_ne
        (hnondeg i₁ hi₁).finrank_direction_r3
        (hnondeg i₂ hi₂).finrank_direction_r3
        hmeet12
    -- Subcase 2a: every solution plane contains the line `ℓ`.
    by_cases hall_line : ∀ j ∈ s, ℓ ≤ P j
    · rcases hmeet12 with ⟨x, hx⟩
      refine ⟨x, fun j hj ↦ ?_⟩
      exact (LinearEquation.mem_solutionAffineSubspace _ _).mp (hall_line j hj hx)
    · -- Subcase 2b: some plane `P i₃` meets `ℓ` in strictly less than the full line, hence in a
      -- unique point `Q`.
      push Not at hall_line
      rcases hall_line with ⟨i₃, hi₃, hnotle₃⟩
      have hsub123 : ({i₁, i₂, i₃} : Finset ι) ⊆ s := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption
      have hcons123 : IsSystemConsistent ({i₁, i₂, i₃} : Finset ι) T :=
        consistent_of_card_le_four hN hsub123
          ((card_triple_le_three i₁ i₂ i₃).trans (by omega)) hfour
      have hmeet123 : ((ℓ ⊓ P i₃ : AffineSubspace ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)).Nonempty := by
        rcases hcons123 with ⟨x, hx⟩
        refine ⟨x, ⟨?_, ?_⟩, ?_⟩
        · exact (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₁ (by simp))
        · exact (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₂ (by simp))
        · exact (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₃ (by simp))
      rcases existsUnique_mem_inf_line_plane_r3 hdim_line hnotle₃ hmeet123 with
        ⟨Q, _, hQ_uniq⟩
      -- Every solution plane `P j` (`j ∈ s`) must also contain `Q`, since `{i₁, i₂, i₃, j}` has
      -- size `≤ 4` and is therefore consistent, and any solution lies in `ℓ ⊓ P i₃ = {Q}`.
      refine ⟨Q, fun j hj ↦ ?_⟩
      have hsub123j : ({i₁, i₂, i₃, j} : Finset ι) ⊆ s := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> assumption
      rcases consistent_of_card_le_four hN hsub123j
          (card_quadruple_le_four i₁ i₂ i₃ j) hfour with ⟨x, hx⟩
      have hx_in_Q : x ∈ (ℓ ⊓ P i₃ : AffineSubspace ℝ (Fin 3 → ℝ)) :=
        ⟨⟨(LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₁ (by simp)),
          (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₂ (by simp))⟩,
          (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₃ (by simp))⟩
      have hx_eq_Q : x = Q := hQ_uniq x hx_in_Q
      exact hx_eq_Q ▸ hx j (by simp)

/-- Set-based (`Finset`) formulation of **Helly for Planes in `ℝ³`**: if `T` is a finite set of at
least `4` nondegenerate linear equations in `3` real unknowns and every `4`-equation subset of `T`
is consistent, then `T` is consistent. -/
theorem helly_planes_r3_finset {T : Finset (LinearEquation ℝ 3)}
    (hN : 4 ≤ #T)
    (hnondeg : ∀ E ∈ T, E.IsNondegenerate)
    (hfour : ∀ S ⊆ T, #S = 4 → IsEquationSetConsistent S) :
    IsEquationSetConsistent T :=
  helly_planes_r3 (T := id) hN hnondeg hfour

/-- Overdetermined-sampling contrapositive: if a system of `N ≥ 4` nondegenerate linear equations
in `3` real unknowns is inconsistent, then there exists a `4`-equation sample subsystem that
already reveals the inconsistency. -/
theorem exists_inconsistent_four_subsystem_of_inconsistent {ι : Type*} {s : Finset ι}
    {T : ι → LinearEquation ℝ 3}
    (hN : 4 ≤ #s)
    (hnondeg : ∀ i ∈ s, (T i).IsNondegenerate)
    (hincons : ¬ IsSystemConsistent s T) :
    ∃ I ⊆ s, #I = 4 ∧ ¬ IsSystemConsistent I T := by
  by_contra! hfour
  exact hincons (helly_planes_r3 hN hnondeg hfour)

/-- Explicit `5`-equation nondegenerate system in `ℝ³` (`x = 1`, `y = 2`, `z = 3`,
`x + y + z = 6`, `2x - y + z = 3`) serving as a concrete intended-domain sanity witness for
`helly_planes_r3`. -/
def fivePlanesExample : Fin 5 → LinearEquation ℝ 3
  | 0 => ⟨![1, 0, 0], 1⟩
  | 1 => ⟨![0, 1, 0], 2⟩
  | 2 => ⟨![0, 0, 1], 3⟩
  | 3 => ⟨![1, 1, 1], 6⟩
  | 4 => ⟨![2, -1, 1], 3⟩

/-- Concrete non-vacuity and uniqueness witness for `helly_planes_r3`: `fivePlanesExample` consists
of `5` pairwise-distinct nondegenerate equations in `ℝ³`, satisfies all hypotheses of
`helly_planes_r3` simultaneously, and has unique common solution `![1, 2, 3]`. -/
theorem helly_planes_r3_nonvacuous :
    4 ≤ #(Finset.univ : Finset (Fin 5)) ∧
      Function.Injective fivePlanesExample ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 5)), (fivePlanesExample i).IsNondegenerate) ∧
      (∀ I ⊆ (Finset.univ : Finset (Fin 5)), #I = 4 → IsSystemConsistent I fivePlanesExample) ∧
      ∃! x : Fin 3 → ℝ, IsSystemSolution Finset.univ fivePlanesExample x ∧ x = ![1, 2, 3] := by
  have hsol : IsSystemSolution Finset.univ fivePlanesExample ![1, 2, 3] := by
    intro i _
    fin_cases i <;> norm_num [fivePlanesExample, LinearEquation.isSolution_iff, Fin.sum_univ_three]
  refine ⟨by decide, ?_, ?_, ?_, ⟨![1, 2, 3], ⟨hsol, rfl⟩, ?_⟩⟩
  · intro i j hij
    have h0 := congr_fun (congr_arg LinearEquation.coeffs hij) 0
    have h1 := congr_fun (congr_arg LinearEquation.coeffs hij) 1
    have h2 := congr_fun (congr_arg LinearEquation.coeffs hij) 2
    fin_cases i <;> fin_cases j <;>
      simp [fivePlanesExample] at h0 h1 h2 <;> rfl
  · intro i _
    rw [LinearEquation.isNondegenerate_iff_exists_coeff_ne_zero]
    fin_cases i
    · exact ⟨0, by norm_num [fivePlanesExample]⟩
    · exact ⟨1, by norm_num [fivePlanesExample]⟩
    · exact ⟨2, by norm_num [fivePlanesExample]⟩
    · exact ⟨0, by norm_num [fivePlanesExample]⟩
    · exact ⟨0, by norm_num [fivePlanesExample]⟩
  · intro I _ _
    exact ⟨![1, 2, 3], fun i _ ↦ hsol i (Finset.mem_univ i)⟩
  · rintro y ⟨hy, _⟩
    have h0 : y 0 = 1 := by
      simpa [fivePlanesExample, Fin.sum_univ_three] using hy 0 (Finset.mem_univ 0)
    have h1 : y 1 = 2 := by
      simpa [fivePlanesExample, Fin.sum_univ_three] using hy 1 (Finset.mem_univ 1)
    have h2 : y 2 = 3 := by
      simpa [fivePlanesExample, Fin.sum_univ_three] using hy 2 (Finset.mem_univ 2)
    ext k
    fin_cases k <;> simp [h0, h1, h2]

/-! ### §5.1 Follow-up exercises: lines in `ℝ²` and `k` unknowns over an arbitrary field -/

/-- Two distinct intersecting affine lines in `ℝ²` meet in a unique point `Q`. -/
theorem existsUnique_mem_inf_two_lines_r2 {L₁ L₂ : AffineSubspace ℝ (Fin 2 → ℝ)}
    (hne : L₁ ≠ L₂)
    (hdim₁ : Module.finrank ℝ L₁.direction = 1)
    (hdim₂ : Module.finrank ℝ L₂.direction = 1)
    (hmeet : ((L₁ ⊓ L₂ : AffineSubspace ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)).Nonempty) :
    ∃! Q : Fin 2 → ℝ, Q ∈ (L₁ ⊓ L₂ : AffineSubspace ℝ (Fin 2 → ℝ)) := by
  rcases hmeet with ⟨Q, hQ⟩
  have hQ₁ : Q ∈ L₁ := hQ.1
  have hQ₂ : Q ∈ L₂ := hQ.2
  have hnotle : ¬ L₁ ≤ L₂ := by
    intro hle
    apply hne
    have hdir_eq : L₁.direction = L₂.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hdim₁.trans hdim₂.symm)
    exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨Q, hQ₁, hQ₂⟩
  have hlt : (L₁ ⊓ L₂).direction < L₁.direction := direction_inf_lt_left hQ hnotle
  have hfin_lt : Module.finrank ℝ (L₁ ⊓ L₂).direction < 1 := by
    simpa [hdim₁] using Submodule.finrank_lt_finrank_of_lt hlt
  have hbot : (L₁ ⊓ L₂).direction = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hfin_lt)
  have hsub : ((L₁ ⊓ L₂ : AffineSubspace ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)).Subsingleton :=
    AffineSubspace.direction_eq_bot_iff.mp hbot
  exact ⟨Q, hQ, fun R hR ↦ hsub hR hQ⟩

/-- Helper lemma extracting consistency of any subsystem of size `≤ 3` inside `s` from the `3`-set
consistency hypothesis when `3 ≤ #s`. -/
private lemma consistent_of_card_le_three {ι K : Type*} [CommSemiring K] {n : ℕ}
    {s J : Finset ι} {T : ι → LinearEquation K n}
    (hN : 3 ≤ #s) (hJsub : J ⊆ s) (hJcard : #J ≤ 3)
    (hthree : ∀ I ⊆ s, #I = 3 → IsSystemConsistent I T) :
    IsSystemConsistent J T := by
  rcases Finset.exists_subsuperset_card_eq hJsub hJcard hN with ⟨I, hJI, hIs, hIcard⟩
  exact (hthree I hIs hIcard).mono hJI

/-- **Helly for Lines in `ℝ²`**: let `T` be a system of `N ≥ 3` nondegenerate linear equations in
`2` real unknowns indexed by `s : Finset ι`. If every `3`-equation subsystem is consistent, then
the full system is consistent, proved via the geometry of lines in the plane. -/
theorem helly_lines_r2 {ι : Type*} {s : Finset ι} {T : ι → LinearEquation ℝ 2}
    (hN : 3 ≤ #s)
    (hnondeg : ∀ i ∈ s, (T i).IsNondegenerate)
    (hthree : ∀ I ⊆ s, #I = 3 → IsSystemConsistent I T) :
    IsSystemConsistent s T := by
  classical
  let L : ι → AffineSubspace ℝ (Fin 2 → ℝ) := fun i ↦ (T i).solutionAffineSubspace
  have hs_nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases hs_nonempty with ⟨i₁, hi₁⟩
  -- Either all solution lines coincide with `L i₁`, or two distinct lines meet in a unique point.
  by_cases hall_eq : ∀ j ∈ s, L j = L i₁
  · rcases (hnondeg i₁ hi₁).isConsistent with ⟨x, hx⟩
    refine ⟨x, fun j hj ↦ ?_⟩
    rw [← LinearEquation.mem_solutionAffineSubspace]
    change x ∈ L j
    rw [hall_eq j hj]
    exact (LinearEquation.mem_solutionAffineSubspace (T i₁) x).mpr hx
  · push Not at hall_eq
    rcases hall_eq with ⟨i₂, hi₂, hL_ne⟩
    have hL12_ne : L i₁ ≠ L i₂ := Ne.symm hL_ne
    have hsub12 : ({i₁, i₂} : Finset ι) ⊆ s := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hcons12 : IsSystemConsistent ({i₁, i₂} : Finset ι) T :=
      consistent_of_card_le_three hN hsub12 ((card_pair_le_two i₁ i₂).trans (by omega)) hthree
    have hmeet12 : ((L i₁ ⊓ L i₂ : AffineSubspace ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)).Nonempty := by
      rcases hcons12 with ⟨x, hx⟩
      exact ⟨x, (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₁ (by simp)),
        (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₂ (by simp))⟩
    rcases existsUnique_mem_inf_two_lines_r2 hL12_ne
        (hnondeg i₁ hi₁).finrank_direction_r2
        (hnondeg i₂ hi₂).finrank_direction_r2
        hmeet12 with ⟨Q, _, hQ_uniq⟩
    refine ⟨Q, fun j hj ↦ ?_⟩
    have hsub12j : ({i₁, i₂, j} : Finset ι) ⊆ s := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    rcases consistent_of_card_le_three hN hsub12j
        (card_triple_le_three i₁ i₂ j) hthree with ⟨x, hx⟩
    have hx_in_Q : x ∈ (L i₁ ⊓ L i₂ : AffineSubspace ℝ (Fin 2 → ℝ)) :=
      ⟨(LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₁ (by simp)),
        (LinearEquation.mem_solutionAffineSubspace _ _).mpr (hx i₂ (by simp))⟩
    have hx_eq_Q : x = Q := hQ_uniq x hx_in_Q
    exact hx_eq_Q ▸ hx j (by simp)

/-- Set-based (`Finset`) formulation of **Helly for Lines in `ℝ²`**. -/
theorem helly_lines_r2_finset {T : Finset (LinearEquation ℝ 2)}
    (hN : 3 ≤ #T)
    (hnondeg : ∀ E ∈ T, E.IsNondegenerate)
    (hthree : ∀ S ⊆ T, #S = 3 → IsEquationSetConsistent S) :
    IsEquationSetConsistent T :=
  helly_lines_r2 (T := id) hN hnondeg hthree

/-- Helper lemma: if every `m`-element subset of `s` has nonempty affine intersection and
`#J ≤ m ≤ #s`, then `J` has nonempty affine intersection. -/
private lemma nonempty_biInf_of_card_le {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : ι → AffineSubspace K V} {s J : Finset ι} {m : ℕ}
    (hN : m ≤ #s) (hJsub : J ⊆ s) (hJcard : #J ≤ m)
    (hsub_inter : ∀ I ⊆ s, #I = m → ((⨅ i ∈ I, P i : AffineSubspace K V) : Set V).Nonempty) :
    ((⨅ i ∈ J, P i : AffineSubspace K V) : Set V).Nonempty := by
  rcases Finset.exists_subsuperset_card_eq hJsub hJcard hN with ⟨I, hJI, hIs, hIcard⟩
  rcases hsub_inter I hIs hIcard with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [SetLike.mem_coe, mem_biInf_affineSubspace_iff] at hx ⊢
  exact fun i hi ↦ hx i (hJI hi)

/-- **Helly's theorem for affine subspaces**: let `V` be a finite-dimensional vector space over an
arbitrary field `K`, and let `P : ι → AffineSubspace K V` be a family of affine subspaces indexed
by `s : Finset ι` with `Module.finrank K V + 1 ≤ #s`. If every `(Module.finrank K V + 1)`-element
subfamily has nonempty intersection, then the entire family `⨅ i ∈ s, P i` has nonempty
intersection.

Because the proof proceeds purely by induction on vector-space dimension (`Module.finrank K`), it
holds over any field `K` (including unordered or finite fields such as `ℂ` or `ZMod p`, where
convex Helly does not apply). -/
theorem helly_affineSubspaces {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s : Finset ι} {P : ι → AffineSubspace K V}
    (hN : Module.finrank K V + 1 ≤ #s)
    (hinter : ∀ I ⊆ s, #I = Module.finrank K V + 1 →
      ((⨅ i ∈ I, P i : AffineSubspace K V) : Set V).Nonempty) :
    ((⨅ i ∈ s, P i : AffineSubspace K V) : Set V).Nonempty := by
  classical
  set d := Module.finrank K V
  -- Induct on `r ≤ d`: either the full intersection is already nonempty, or there is an
  -- `r`-element subset `J ⊆ s` with nonempty intersection of affine dimension at most `d - r`.
  have hstep : ∀ r : ℕ, r ≤ d →
      ((⨅ i ∈ s, P i : AffineSubspace K V) : Set V).Nonempty ∨
        ∃ J ⊆ s, #J = r ∧ ((⨅ i ∈ J, P i : AffineSubspace K V) : Set V).Nonempty ∧
          Module.finrank K (⨅ i ∈ J, P i : AffineSubspace K V).direction ≤ d - r := by
    intro r hr
    induction r with
    | zero =>
      right
      refine ⟨∅, Finset.empty_subset s, Finset.card_empty, ?_, ?_⟩
      · simp
      · have hle := Submodule.finrank_le (⨅ i ∈ (∅ : Finset ι), P i).direction
        omega
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hr) with hdone | ⟨J, hJsub, hJcard, hJnonempty, hJdim⟩
      · exact Or.inl hdone
      · let AJ : AffineSubspace K V := ⨅ i ∈ J, P i
        have hAJ_dim : Module.finrank K AJ.direction ≤ d - r := hJdim
        by_cases hall : ∀ j ∈ s, AJ ≤ P j
        · left
          rcases hJnonempty with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          rw [SetLike.mem_coe, mem_biInf_affineSubspace_iff]
          exact fun j hj ↦ hall j hj hx
        · right
          push Not at hall
          rcases hall with ⟨j, hj_mem, hnotle⟩
          have hj_notMem_J : j ∉ J := by
            intro hjJ
            exact hnotle (iInf₂_le j hjJ)
          let J' : Finset ι := insert j J
          have hJ'sub : J' ⊆ s := Finset.insert_subset_iff.mpr ⟨hj_mem, hJsub⟩
          have hJ'card : #J' = r + 1 := by
            rw [Finset.card_insert_of_notMem hj_notMem_J, hJcard]
          have hJ'le : #J' ≤ d + 1 := by omega
          have hJ'nonempty : ((⨅ i ∈ J', P i : AffineSubspace K V) : Set V).Nonempty :=
            nonempty_biInf_of_card_le hN hJ'sub hJ'le hinter
          have hbiInf_insert : (⨅ i ∈ J', P i : AffineSubspace K V) = P j ⊓ AJ :=
            Finset.iInf_insert j J P
          have hmeet_inf : ((AJ ⊓ P j : AffineSubspace K V) : Set V).Nonempty := by
            rw [inf_comm, ← hbiInf_insert]
            exact hJ'nonempty
          rcases hmeet_inf with ⟨p, hp⟩
          have hdir_lt : (AJ ⊓ P j).direction < AJ.direction :=
            direction_inf_lt_left hp hnotle
          have hfin_lt : Module.finrank K (AJ ⊓ P j).direction < Module.finrank K AJ.direction :=
            Submodule.finrank_lt_finrank_of_lt hdir_lt
          refine ⟨J', hJ'sub, hJ'card, hJ'nonempty, ?_⟩
          rw [hbiInf_insert, inf_comm]
          omega
  -- Apply `hstep` at `r = d`: `AJ` is a single point `x₀`, and extending `J` by any `j ∈ s` has
  -- cardinality `≤ d + 1`, forcing `x₀ ∈ P j`.
  rcases hstep d le_rfl with hdone | ⟨J, hJsub, hJcard, hJnonempty, hJdim⟩
  · exact hdone
  · let AJ : AffineSubspace K V := ⨅ i ∈ J, P i
    have hAJ_zero : Module.finrank K AJ.direction = 0 := by
      have : Module.finrank K AJ.direction ≤ d - d := hJdim
      omega
    have hbot : AJ.direction = ⊥ := Submodule.finrank_eq_zero.mp hAJ_zero
    rcases hJnonempty with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    rw [SetLike.mem_coe, mem_biInf_affineSubspace_iff]
    intro j hj
    let J' : Finset ι := insert j J
    have hJ'sub : J' ⊆ s := Finset.insert_subset_iff.mpr ⟨hj, hJsub⟩
    have hJ'le : #J' ≤ d + 1 := (Finset.card_insert_le j J).trans (by omega)
    have hJ'nonempty : ((⨅ i ∈ J', P i : AffineSubspace K V) : Set V).Nonempty :=
      nonempty_biInf_of_card_le hN hJ'sub hJ'le hinter
    have hbiInf_insert : (⨅ i ∈ J', P i : AffineSubspace K V) = P j ⊓ AJ :=
      Finset.iInf_insert j J P
    have hmeet : ((AJ ⊓ P j : AffineSubspace K V) : Set V).Nonempty := by
      rw [inf_comm, ← hbiInf_insert]
      exact hJ'nonempty
    exact le_of_direction_eq_bot_of_nonempty_inf hbot hmeet hx₀

/-- **Helly's theorem for systems of linear equations in `k` unknowns over an arbitrary field**:
let `K` be any field and `T : ι → LinearEquation K k` be a family of linear equations indexed by
`s : Finset ι` with `k + 1 ≤ #s`. If every `(k + 1)`-equation subsystem is consistent, then the
full system is consistent.

Because this follows from `helly_affineSubspaces` on `Fin k → K` (`Module.finrank K (Fin k → K) =
k`), it requires neither an ordering on `K` nor nondegeneracy of the individual equations. -/
theorem helly_linear_systems {ι K : Type*} [Field K] {k : ℕ}
    {s : Finset ι} {T : ι → LinearEquation K k}
    (hN : k + 1 ≤ #s)
    (hsub : ∀ I ⊆ s, #I = k + 1 → IsSystemConsistent I T) :
    IsSystemConsistent s T := by
  have hN' : Module.finrank K (Fin k → K) + 1 ≤ #s := by
    simpa [Module.finrank_fin_fun] using hN
  have hinter : ∀ I ⊆ s, #I = Module.finrank K (Fin k → K) + 1 →
      ((⨅ i ∈ I, (T i).solutionAffineSubspace : AffineSubspace K (Fin k → K)) :
        Set (Fin k → K)).Nonempty := by
    intro I hIs hIcard
    rw [Module.finrank_fin_fun] at hIcard
    rw [AffineSubspace.nonempty_iff_ne_bot, biInf_solutionAffineSubspace_ne_bot_iff]
    exact hsub I hIs hIcard
  have hfull := helly_affineSubspaces hN' hinter
  rwa [AffineSubspace.nonempty_iff_ne_bot, biInf_solutionAffineSubspace_ne_bot_iff] at hfull

/-- Set-based (`Finset`) formulation of **Helly's theorem for linear systems in `k` unknowns**
over an arbitrary field `K`. -/
theorem helly_linear_systems_finset {K : Type*} [Field K] {k : ℕ}
    {T : Finset (LinearEquation K k)}
    (hN : k + 1 ≤ #T)
    (hsub : ∀ S ⊆ T, #S = k + 1 → IsEquationSetConsistent S) :
    IsEquationSetConsistent T :=
  helly_linear_systems (T := id) hN hsub

end Papers.arxiv_2604_01237
