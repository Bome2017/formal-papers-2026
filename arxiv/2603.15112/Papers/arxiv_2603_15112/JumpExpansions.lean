module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15112.Defs
public import Papers.arxiv_2603_15112.DifferentialCompatibility
public import Papers.arxiv_2603_15112.DiscreteBalanceLaw
public import Papers.arxiv_2603_15112.DiscreteGradient

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# Method of Jump Expansions and Strong Discrete Null-Consistency

Formalization of the discrete-gradient method of jump expansions from `arXiv:2603.15112v1`
(Section 3.4) under standard Lean axioms: smooth auxiliary variable changes, discrete-gradient
jump expansions, the linear flux system, diagonal invertibility and local unique solvability,
strong discrete null-consistency and its equivalence with solvability, strong-to-weak
null-consistency, flux symmetry, and diagonal subspace consistency.

## Main declarations

- `IsAuxiliaryVarChange`, `IsAuxiliaryVarChange.fderiv_comp_symm`,
  `IsAuxiliaryVarChange.fderiv_symm_comp`, `IsAuxiliaryVarChange.inner_gradient_comp_zInv`,
  `IsAuxiliaryVarChange.gradient_comp_zInv`.
- `dgInVar`, `dgMatrix`, `dgMatrixMulVec`, `dgMatrixTransposeMulVec`, `inner_dgMatrixMulVec`,
  `jump_eq_inner_dgInVar`, `jump_gradient_eq_dgMatrixTransposeMulVec`.
- `jumpExpansionSolutionSet`, `generalized_tadmor_of_mem_jumpExpansionSolutionSet`,
  `dgMatrixMulVec_diag`, `dgMatrix_diag_apply`, `bijective_dgMatrixMulVec_iff_det_ne_zero`,
  `dgMatrix_det_ne_zero_diag`, `exists_nhds_det_dgMatrix_ne_zero`,
  `exists_nhds_unique_jumpExpansionSolution`.
- `SatisfiesStrongDiscreteNullConsistencyAt`,
  `jumpExpansionSolutionSet_nonempty_iff_strongDiscreteNullConsistency`,
  `weak_null_consistency_of_strong`,
  `satisfiesWeakDiscreteNullConsistency_factoredWorkTerm_of_strong`.
- `jumpExpansionSolutionSet_symm`, `jumpExpansion_diag_residual_eq`,
  `mem_jumpExpansionSolutionSet_diag_iff`, `mem_jumpExpansionSolutionSet_diag_iff_eq_flux`,
  `entropyPair_jumpExpansionSolutionSet_diag_unique`,
  `subspace_consistency_of_mem_jumpExpansionSolutionSet_diag`,
  `orthogonal_range_hessian_iff_mem_jumpExpansionSolutionSet_diag`.

## Source correspondence

- `shortened_sections/discrete.tex`: Section 3.4, and Sections 3.4.1–3.4.4.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_15112

open NumericalAnalysis.SummationByParts
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Auxiliary Change of Variables and Chain-Rule Identities -/

/-- Smooth (`C¹`) bijective change of variables `z : U → P` with `C¹` inverse `zInv : P → U`
between subsets `U, P ⊆ ℝ^n`. -/
def IsAuxiliaryVarChange {n : ℕ} (U P : Set (EuclideanSpace ℝ (Fin n)))
    (z zInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 z U ∧ ContDiffOn ℝ 1 zInv P ∧
    (∀ u ∈ U, z u ∈ P ∧ zInv (z u) = u) ∧ (∀ p ∈ P, zInv p ∈ U ∧ z (zInv p) = p)

/-- Characterization of `IsAuxiliaryVarChange`. -/
@[simp, grind =]
theorem isAuxiliaryVarChange_iff {n : ℕ} (U P : Set (EuclideanSpace ℝ (Fin n)))
    (z zInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsAuxiliaryVarChange U P z zInv ↔ ContDiffOn ℝ 1 z U ∧ ContDiffOn ℝ 1 zInv P ∧
      (∀ u ∈ U, z u ∈ P ∧ zInv (z u) = u) ∧ (∀ p ∈ P, zInv p ∈ U ∧ z (zInv p) = p) := by rfl

section VarChangeLemmas

variable {n : ℕ} {U P : Set (EuclideanSpace ℝ (Fin n))}
variable {z zInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Mapping into target domain `P` under an auxiliary change of variables. -/
theorem IsAuxiliaryVarChange.mem_target (hvar : IsAuxiliaryVarChange U P z zInv)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) : z u ∈ P := (hvar.2.2.1 u hu).1

/-- Left-inverse identity `zInv (z u) = u` on `U`. -/
theorem IsAuxiliaryVarChange.left_inv (hvar : IsAuxiliaryVarChange U P z zInv)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) : zInv (z u) = u := (hvar.2.2.1 u hu).2

/-- Mapping back into source domain `U` under the inverse variable change. -/
theorem IsAuxiliaryVarChange.mem_source (hvar : IsAuxiliaryVarChange U P z zInv)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ P) : zInv p ∈ U := (hvar.2.2.2 p hp).1

/-- Right-inverse identity `z (zInv p) = p` on `P`. -/
theorem IsAuxiliaryVarChange.right_inv (hvar : IsAuxiliaryVarChange U P z zInv)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ P) : z (zInv p) = p := (hvar.2.2.2 p hp).2

/-- Differentiability of `z` at any point `u ∈ U` when `U` is open. -/
theorem IsAuxiliaryVarChange.differentiableAt_z (hvar : IsAuxiliaryVarChange U P z zInv)
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) : DifferentiableAt ℝ z u :=
  (hvar.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)

/-- Differentiability of `zInv` at `z u` for `u ∈ U` when `P` is open. -/
theorem IsAuxiliaryVarChange.differentiableAt_zInv (hvar : IsAuxiliaryVarChange U P z zInv)
    (hP : IsOpen P) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) : DifferentiableAt ℝ zInv (z u) :=
  (hvar.2.1.differentiableOn (by simp)).differentiableAt (hP.mem_nhds (hvar.mem_target hu))

/-- Chain-rule inverse identity `Dz(u) ∘ DzInv(z(u)) = id`. -/
theorem IsAuxiliaryVarChange.fderiv_comp_symm (hvar : IsAuxiliaryVarChange U P z zInv)
    (hU : IsOpen U) (hP : IsOpen P) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    (fderiv ℝ z u).comp (fderiv ℝ zInv (z u)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hcomp : z ∘ zInv =ᶠ[𝓝 (z u)] id := by
    filter_upwards [hP.mem_nhds (hvar.mem_target hu)] with p hp; exact hvar.right_inv hp
  have hz : DifferentiableAt ℝ z (zInv (z u)) := by
    rw [hvar.left_inv hu]; exact hvar.differentiableAt_z hU hu
  have hfd := fderiv_comp (z u) hz (hvar.differentiableAt_zInv hP hu)
  rw [hvar.left_inv hu] at hfd; rw [← hfd, hcomp.fderiv_eq, fderiv_id]

/-- Chain-rule inverse identity `DzInv(z(u)) ∘ Dz(u) = id`. -/
theorem IsAuxiliaryVarChange.fderiv_symm_comp (hvar : IsAuxiliaryVarChange U P z zInv)
    (hU : IsOpen U) (hP : IsOpen P) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    (fderiv ℝ zInv (z u)).comp (fderiv ℝ z u) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hcomp : zInv ∘ z =ᶠ[𝓝 u] id := by
    filter_upwards [hU.mem_nhds hu] with x hx; exact hvar.left_inv hx
  have hfd := fderiv_comp u (hvar.differentiableAt_zInv hP hu) (hvar.differentiableAt_z hU hu)
  rw [← hfd, hcomp.fderiv_eq, fderiv_id]

/-- Adjoint chain-rule inverse identity `Dz(u)† ∘ DzInv(z(u))† = id`. -/
theorem IsAuxiliaryVarChange.adjoint_fderiv_comp_symm (hvar : IsAuxiliaryVarChange U P z zInv)
    (hU : IsOpen U) (hP : IsOpen P) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    (fderiv ℝ z u).adjoint.comp (fderiv ℝ zInv (z u)).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
    ← ContinuousLinearMap.comp_apply, hvar.fderiv_symm_comp hU hP hu, ContinuousLinearMap.id_apply]

/-- Adjoint chain-rule inverse identity `DzInv(z(u))† ∘ Dz(u)† = id`. -/
theorem IsAuxiliaryVarChange.adjoint_fderiv_symm_comp (hvar : IsAuxiliaryVarChange U P z zInv)
    (hU : IsOpen U) (hP : IsOpen P) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    (fderiv ℝ zInv (z u)).adjoint.comp (fderiv ℝ z u).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
    ← ContinuousLinearMap.comp_apply, hvar.fderiv_comp_symm hU hP hu, ContinuousLinearMap.id_apply]

/-- The adjoint Jacobian `DzInv(z(u))†` is bijective at every `u ∈ U`. -/
theorem IsAuxiliaryVarChange.bijective_adjoint_fderiv_zInv
    (hvar : IsAuxiliaryVarChange U P z zInv) (hU : IsOpen U) (hP : IsOpen P)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    Function.Bijective (fderiv ℝ zInv (z u)).adjoint :=
  ⟨Function.LeftInverse.injective (g := (fderiv ℝ z u).adjoint) fun x ↦ by
      simpa using congrArg (fun L ↦ L x) (hvar.adjoint_fderiv_comp_symm hU hP hu),
   Function.RightInverse.surjective (g := (fderiv ℝ z u).adjoint) fun x ↦ by
      simpa using congrArg (fun L ↦ L x) (hvar.adjoint_fderiv_symm_comp hU hP hu)⟩

/-- Directional gradient chain rule `⟨∇_z(g ∘ zInv)(z(u)), δz⟩ = ⟨∇g(u), DzInv(z(u)) δz⟩`. -/
theorem IsAuxiliaryVarChange.inner_gradient_comp_zInv (hvar : IsAuxiliaryVarChange U P z zInv)
    (hP : IsOpen P) {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (hg : DifferentiableAt ℝ g u) (δz : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (g ∘ zInv) (z u), δz⟫_ℝ = ⟪gradient g u, fderiv ℝ zInv (z u) δz⟫_ℝ := by
  have hzInv := hvar.differentiableAt_zInv hP hu
  have hg' : DifferentiableAt ℝ g (zInv (z u)) := by rwa [hvar.left_inv hu]
  have hcomp : DifferentiableAt ℝ (g ∘ zInv) (z u) := hg'.comp (z u) hzInv
  rw [← hcomp.hasGradientAt.fderiv_apply, fderiv_comp (z u) hg' hzInv,
    ContinuousLinearMap.comp_apply, hvar.left_inv hu, hg.hasGradientAt.fderiv_apply]

/-- Gradient chain rule `∇(g ∘ zInv)(z(u)) = DzInv(z(u))† (∇g(u))`. -/
theorem IsAuxiliaryVarChange.gradient_comp_zInv (hvar : IsAuxiliaryVarChange U P z zInv)
    (hP : IsOpen P) {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (hg : DifferentiableAt ℝ g u) :
    gradient (g ∘ zInv) (z u) = (fderiv ℝ zInv (z u)).adjoint (gradient g u) :=
  ext_inner_right ℝ fun δz ↦ by
    rw [hvar.inner_gradient_comp_zInv hP hu hg δz, ContinuousLinearMap.adjoint_inner_left]

end VarChangeLemmas

/-! ### 2. Discrete-Gradient Operators, Linear System, and Strong Null-Consistency Definitions -/

section JumpExpansionDefs

variable {n : ℕ}

/-- Discrete gradient evaluated in auxiliary variables `z`: `∇̃_z g(u, v) := ∇̃g(z(u), z(v))`. -/
def dgInVar (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := dg (z u) (z v)

/-- Evaluation formula for `dgInVar`. -/
@[simp, grind =]
theorem dgInVar_apply (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : dgInVar z dg u v = dg (z u) (z v) := by rfl

/-- Discrete-gradient matrix `∇̃_z ξ(u, v) ∈ ℝ^{n × n}` whose `j`-th column is the discrete
gradient `dgXi j (z u) (z v)` of the `j`-th component of `ξ` with respect to `z`. -/
def dgMatrix (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j ↦ dgXi j (z u) (z v) k

/-- Entry formula for `dgMatrix`. -/
@[simp, grind =]
theorem dgMatrix_apply (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) (k j : Fin n) :
    dgMatrix dgXi z u v k j = dgXi j (z u) (z v) k := by rfl

/-- Action `w ↦ ∇̃_z ξ(u, v) w` of the discrete-gradient matrix on `EuclideanSpace ℝ (Fin n)`. -/
def dgMatrixMulVec (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    ((dgMatrix dgXi z u v).mulVec (EuclideanSpace.equiv (Fin n) ℝ w))

/-- Definitional formula for `dgMatrixMulVec`. -/
theorem dgMatrixMulVec_def (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v w : EuclideanSpace ℝ (Fin n)) :
    dgMatrixMulVec dgXi z u v w = (EuclideanSpace.equiv (Fin n) ℝ).symm
      ((dgMatrix dgXi z u v).mulVec (EuclideanSpace.equiv (Fin n) ℝ w)) := by rfl

/-- Coordinate formula for `dgMatrixMulVec`. -/
@[simp, grind =]
theorem dgMatrixMulVec_apply (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v w : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    dgMatrixMulVec dgXi z u v w k = ∑ j : Fin n, dgXi j (z u) (z v) k * w j := by
  simp [dgMatrixMulVec, Matrix.mulVec, dotProduct, dgMatrix_apply]

/-- Transpose action `δz ↦ ∇̃_z ξ(u, v)ᵀ δz` on `EuclideanSpace ℝ (Fin n)`. -/
def dgMatrixTransposeMulVec (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v δz : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    ((dgMatrix dgXi z u v)ᵀ.mulVec (EuclideanSpace.equiv (Fin n) ℝ δz))

/-- Definitional formula for `dgMatrixTransposeMulVec`. -/
theorem dgMatrixTransposeMulVec_def
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v δz : EuclideanSpace ℝ (Fin n)) :
    dgMatrixTransposeMulVec dgXi z u v δz = (EuclideanSpace.equiv (Fin n) ℝ).symm
      ((dgMatrix dgXi z u v)ᵀ.mulVec (EuclideanSpace.equiv (Fin n) ℝ δz)) := by rfl

/-- Coordinate formula for `dgMatrixTransposeMulVec`. -/
@[simp, grind =]
theorem dgMatrixTransposeMulVec_apply
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v δz : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    dgMatrixTransposeMulVec dgXi z u v δz j = ⟪dgXi j (z u) (z v), δz⟫_ℝ := by
  simp [dgMatrixTransposeMulVec, Matrix.mulVec, dotProduct, dgMatrix_apply, PiLp.inner_apply,
    mul_comm]

/-- Adjoint identity `⟨∇̃_z ξ(u, v) w, δz⟩ = ⟨w, ∇̃_z ξ(u, v)ᵀ δz⟩`. -/
theorem inner_dgMatrixMulVec
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v w δz : EuclideanSpace ℝ (Fin n)) :
    ⟪dgMatrixMulVec dgXi z u v w, δz⟫_ℝ = ⟪w, dgMatrixTransposeMulVec dgXi z u v δz⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dgMatrixMulVec_apply,
    dgMatrixTransposeMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Solution set of the jump-expansion linear system at `(u, v)`:
`{w | ∇̃_z ψ_q(u, v) - c_h(u, v) ∇̃_z G_q(u, v) - ∇̃_z ξ(u, v) w = 0}`. -/
def jumpExpansionSolutionSet (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgPsi dgGq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | dgInVar z dgPsi u v - ch u v • dgInVar z dgGq u v - dgMatrixMulVec dgXi z u v w = 0}

/-- Membership characterization for `jumpExpansionSolutionSet`. -/
@[simp, grind =]
theorem mem_jumpExpansionSolutionSet (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgPsi dgGq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v ↔
      dgInVar z dgPsi u v - ch u v • dgInVar z dgGq u v - dgMatrixMulVec dgXi z u v w = 0 := by rfl

/-- Strong discrete null-consistency at `(u, v)`: for every `δz ∈ ker(∇̃_z ξ(u, v)ᵀ)`,
`⟨∇̃_z ψ_q(u, v), δz⟩ = c_h(u, v) ⟨∇̃_z G_q(u, v), δz⟩`. -/
def SatisfiesStrongDiscreteNullConsistencyAt
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgPsi dgGq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ δz : EuclideanSpace ℝ (Fin n), dgMatrixTransposeMulVec dgXi z u v δz = 0 →
    ⟪dgInVar z dgPsi u v, δz⟫_ℝ = ch u v * ⟪dgInVar z dgGq u v, δz⟫_ℝ

/-- Characterization of `SatisfiesStrongDiscreteNullConsistencyAt`. -/
@[simp, grind =]
theorem satisfiesStrongDiscreteNullConsistencyAt_iff
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgPsi dgGq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    SatisfiesStrongDiscreteNullConsistencyAt z dgPsi dgGq dgXi ch u v ↔
      ∀ δz : EuclideanSpace ℝ (Fin n), dgMatrixTransposeMulVec dgXi z u v δz = 0 →
        ⟪dgInVar z dgPsi u v, δz⟫_ℝ = ch u v * ⟪dgInVar z dgGq u v, δz⟫_ℝ := by rfl

end JumpExpansionDefs

/-! ### 3. Jump Expansions, Invertibility, Strong Null-Consistency, and Subspace Consistency -/

section JumpExpansionTheory

variable {d n : ℕ} {U P : Set (EuclideanSpace ℝ (Fin n))}
variable {g q psi Gq cq : EuclideanSpace ℝ (Fin n) → ℝ}
variable {f1 z zInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {dg dgPsi dgGq :
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {dgXi :
  Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Scalar discrete-gradient jump expansion `Δg(u, v) = ⟨∇̃_z g(u, v), Δz(u, v)⟩`. -/
theorem jump_eq_inner_dgInVar (hdg : IsDiscreteGradientOn P (g ∘ zInv) dg)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hzu : z u ∈ P) (hzv : z v ∈ P) (hinv_u : zInv (z u) = u) (hinv_v : zInv (z v) = v) :
    jump g u v = ⟪dgInVar z dg u v, jump z u v⟫_ℝ := by
  have h := hdg.mean_value hzu hzv
  rw [jump_apply, Function.comp_apply, Function.comp_apply, hinv_u, hinv_v] at h
  rw [dgInVar_apply, jump_apply, jump_apply, h]

/-- Vector discrete-gradient jump expansion `Δ(∇q)(u, v) = ∇̃_z ξ(u, v)ᵀ Δz(u, v)`. -/
theorem jump_gradient_eq_dgMatrixTransposeMulVec
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    {u v : EuclideanSpace ℝ (Fin n)}
    (hzu : z u ∈ P) (hzv : z v ∈ P) (hinv_u : zInv (z u) = u) (hinv_v : zInv (z v) = v) :
    jump (gradient q) u v = dgMatrixTransposeMulVec dgXi z u v (jump z u v) := by
  ext j; have h := (hdgXi j).mean_value hzu hzv
  rw [jump_apply, hinv_u, hinv_v] at h
  rw [dgMatrixTransposeMulVec_apply, jump_apply, jump_apply, PiLp.sub_apply, h]

/-- Every solution of the jump-expansion linear system satisfies the scalar generalized Tadmor
identity `Δψ(u, v) - ⟨w, Δ(∇q)(u, v)⟩ = c_h(u, v) ΔG_q(u, v)`. -/
theorem generalized_tadmor_of_mem_jumpExpansionSolutionSet
    (hdgPsi : IsDiscreteGradientOn P (psi ∘ zInv) dgPsi)
    (hdgGq : IsDiscreteGradientOn P (Gq ∘ zInv) dgGq)
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    {u v w : EuclideanSpace ℝ (Fin n)}
    (hzu : z u ∈ P) (hzv : z v ∈ P) (hinv_u : zInv (z u) = u) (hinv_v : zInv (z v) = v)
    (hw : w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v) :
    jump psi u v - ⟪w, jump (gradient q) u v⟫_ℝ = ch u v * jump Gq u v := by
  have h0 : ⟪dgInVar z dgPsi u v - ch u v • dgInVar z dgGq u v -
      dgMatrixMulVec dgXi z u v w, jump z u v⟫_ℝ = 0 := by
    rw [(mem_jumpExpansionSolutionSet ..).mp hw, inner_zero_left]
  rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_dgMatrixMulVec,
    ← jump_eq_inner_dgInVar hdgPsi hzu hzv hinv_u hinv_v,
    ← jump_eq_inner_dgInVar hdgGq hzu hzv hinv_u hinv_v,
    ← jump_gradient_eq_dgMatrixTransposeMulVec hdgXi hzu hzv hinv_u hinv_v] at h0
  linarith

/-- The jump-expansion solution set is contained in the generalized Tadmor hyperplane. -/
theorem jumpExpansionSolutionSet_subset_generalizedTadmorSet
    (hdgPsi : IsDiscreteGradientOn P (psi ∘ zInv) dgPsi)
    (hdgGq : IsDiscreteGradientOn P (Gq ∘ zInv) dgGq)
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    {u v : EuclideanSpace ℝ (Fin n)}
    (hzu : z u ∈ P) (hzv : z v ∈ P) (hinv_u : zInv (z u) = u) (hinv_v : zInv (z v) = v) :
    jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v ⊆
      generalizedTadmorSet q psi (factoredWorkTerm ch Gq) u v :=
  fun _ hw ↦ (mem_generalizedTadmorSet ..).mpr <| by
    rw [factoredWorkTerm_apply]
    exact generalized_tadmor_of_mem_jumpExpansionSolutionSet hdgPsi hdgGq hdgXi hzu hzv hinv_u
      hinv_v hw

private lemma contDiffOn_gradient (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U) :
    ContDiffOn ℝ 1 (gradient q) U := by
  have hlin : ContDiff ℝ 1
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) :=
    ContinuousLinearMap.contDiff _
  exact (hlin.comp_contDiffOn (hq.fderiv_of_isOpen (m := 1) hU (by norm_num))).congr fun _ _ ↦ rfl

private lemma differentiableAt_gradient_coord (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (j : Fin n) :
    DifferentiableAt ℝ (fun x ↦ gradient q x j) u :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp u
    (((contDiffOn_gradient hU hq).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu))

private def dgMatrixLinearMap
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.symm.toLinearMap.comp
    (Matrix.toLin' (dgMatrix dgXi z u v))).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap

private lemma dgMatrixLinearMap_apply (u v w : EuclideanSpace ℝ (Fin n)) :
    dgMatrixLinearMap dgXi z u v w = dgMatrixMulVec dgXi z u v w := rfl

/-- On the diagonal `u = v ∈ U`, the discrete-gradient matrix acts as
`DzInv(z(u))† ∘ H_q(u)`. -/
theorem dgMatrixMulVec_diag (hU : IsOpen U) (hP : IsOpen P) (hvar : IsAuxiliaryVarChange U P z zInv)
    (hq : ContDiffOn ℝ 2 q U) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (w : EuclideanSpace ℝ (Fin n)) :
    dgMatrixMulVec dgXi z u u w = (fderiv ℝ zInv (z u)).adjoint (hessian q u w) := by
  refine ext_inner_right ℝ fun δz ↦ ?_
  rw [inner_dgMatrixMulVec, ContinuousLinearMap.adjoint_inner_left,
    hessian_selfAdjoint hU hq hu, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dgMatrixTransposeMulVec_apply, hconsXi j,
    show (fun p ↦ gradient q (zInv p) j) = (fun x ↦ gradient q x j) ∘ zInv from rfl,
    hvar.inner_gradient_comp_zInv hP hu (differentiableAt_gradient_coord hU hq hu j) δz,
    ← hessian_coord_eq_inner_gradient hU hq hu (fderiv ℝ zInv (z u) δz) j]

/-- Entrywise diagonal representation of `dgMatrix` as the matrix of
`DzInv(z(u))† ∘ H_q(u)` in the standard Euclidean basis. -/
theorem dgMatrix_diag_apply (hU : IsOpen U) (hP : IsOpen P) (hvar : IsAuxiliaryVarChange U P z zInv)
    (hq : ContDiffOn ℝ 2 q U) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (k j : Fin n) :
    dgMatrix dgXi z u u k j =
      ((fderiv ℝ zInv (z u)).adjoint (hessian q u (EuclideanSpace.single j 1))) k := by
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x k)
    (dgMatrixMulVec_diag hU hP hvar hq hu hconsXi (EuclideanSpace.single j 1))
  simpa [dgMatrix_apply, dgMatrixMulVec_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_apply] using h

/-- Bijectivity of `dgMatrixMulVec dgXi z u v` is equivalent to `det(∇̃_z ξ(u, v)) ≠ 0`. -/
theorem bijective_dgMatrixMulVec_iff_det_ne_zero
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    Function.Bijective (dgMatrixMulVec dgXi z u v) ↔ (dgMatrix dgXi z u v).det ≠ 0 := by
  set M := dgMatrix dgXi z u v; set e := EuclideanSpace.equiv (Fin n) ℝ
  have hmul : Function.Bijective (dgMatrixMulVec dgXi z u v) ↔ Function.Bijective M.mulVec := by
    have hcomp : dgMatrixMulVec dgXi z u v = e.symm ∘ M.mulVec ∘ e := rfl
    rw [hcomp]
    refine ⟨fun h ↦ ?_, fun h ↦ e.symm.bijective.comp (h.comp e.bijective)⟩
    have h1 : Function.Bijective (e ∘ (e.symm ∘ M.mulVec ∘ e) ∘ e.symm) :=
      e.bijective.comp (h.comp e.symm.bijective)
    have hfun : e ∘ (e.symm ∘ M.mulVec ∘ e) ∘ e.symm = M.mulVec := by
      ext x i; simp only [Function.comp_apply, e.apply_symm_apply]
    rwa [hfun] at h1
  rw [hmul]; refine ⟨fun hbij hdet ↦ ?_, fun hdet ↦ ?_⟩
  · obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hx0 (hbij.1 (by rw [hMx, Matrix.mulVec_zero]))
  · refine ⟨Function.LeftInverse.injective (g := M⁻¹.mulVec) fun x ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec],
      Function.RightInverse.surjective (g := M⁻¹.mulVec) fun x ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]⟩

/-- Whenever `det(∇̃_z ξ(u, v)) ≠ 0`, the jump-expansion linear system admits a unique solution. -/
theorem existsUnique_mem_jumpExpansionSolutionSet_of_det_ne_zero
    {u v : EuclideanSpace ℝ (Fin n)} (hdet : (dgMatrix dgXi z u v).det ≠ 0) :
    ∃! w : EuclideanSpace ℝ (Fin n), w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v := by
  have hbij := (bijective_dgMatrixMulVec_iff_det_ne_zero dgXi z u v).mpr hdet
  obtain ⟨w, hw⟩ := hbij.2 (dgInVar z dgPsi u v - ch u v • dgInVar z dgGq u v)
  refine ⟨w, (mem_jumpExpansionSolutionSet ..).mpr (sub_eq_zero.mpr hw.symm), fun w' hw' ↦ ?_⟩
  exact hbij.1 ((sub_eq_zero.mp ((mem_jumpExpansionSolutionSet ..).mp hw')).symm.trans hw.symm)

/-- If the Hessian `H_q(u)` is injective at `u ∈ U`, then `dgMatrixMulVec dgXi z u u` is
bijective on the diagonal. -/
theorem bijective_dgMatrixMulVec_diag (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hhess : Function.Injective (hessian q u)) :
    Function.Bijective (dgMatrixMulVec dgXi z u u) := by
  have hinj : Function.Injective (dgMatrixLinearMap dgXi z u u) := fun w₁ w₂ hw ↦ by
    rw [dgMatrixLinearMap_apply, dgMatrixLinearMap_apply,
      dgMatrixMulVec_diag hU hP hvar hq hu hconsXi w₁,
      dgMatrixMulVec_diag hU hP hvar hq hu hconsXi w₂] at hw
    exact hhess ((hvar.bijective_adjoint_fderiv_zInv hU hP hu).1 hw)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- If the Hessian `H_q(u)` is injective at `u ∈ U`, then `det(∇̃_z ξ(u, u)) ≠ 0`. -/
theorem dgMatrix_det_ne_zero_diag (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hhess : Function.Injective (hessian q u)) :
    (dgMatrix dgXi z u u).det ≠ 0 :=
  (bijective_dgMatrixMulVec_iff_det_ne_zero dgXi z u u).mp
    (bijective_dgMatrixMulVec_diag hU hP hvar hq hu hconsXi hhess)

/-- Local non-singularity of `dgMatrix`: if `H_q(u)` is injective at `u ∈ U`, then
`det(∇̃_z ξ(u, v)) ≠ 0` on a neighborhood `V ∈ 𝓝 u`. -/
theorem exists_nhds_det_dgMatrix_ne_zero (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (hhess : Function.Injective (hessian q u)) :
    ∃ V ∈ 𝓝 u, V ⊆ U ∧ ∀ v ∈ V, (dgMatrix dgXi z u v).det ≠ 0 := by
  have hdet0 := dgMatrix_det_ne_zero_diag hU hP hvar hq hu
    (fun j ↦ (hdgXi j).consistent (hvar.mem_target hu)) hhess
  have hpair : ContinuousAt (fun v ↦ (z u, z v)) u :=
    continuousAt_const.prodMk (hvar.differentiableAt_z hU hu).continuousAt
  have hmat : ContinuousAt (fun v ↦ dgMatrix dgXi z u v) u := by
    have hfun : ContinuousAt (fun v (k j : Fin n) ↦ dgMatrix dgXi z u v k j) u := by
      rw [continuousAt_pi]; intro k; rw [continuousAt_pi]; intro j
      have hdg_cont : ContinuousAt (Function.uncurry (dgXi j)) (z u, z u) :=
        (hdgXi j).continuousOn.continuousAt
          ((hP.prod hP).mem_nhds ⟨hvar.mem_target hu, hvar.mem_target hu⟩)
      have hproj : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          dgXi j p.1 p.2 k) (z u, z u) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp hdg_cont
      exact hproj.comp (f := fun v ↦ (z u, z v)) hpair
    exact (continuous_matrixOf.mpr continuous_id).continuousAt.comp hfun
  have hev : ∀ᶠ v in 𝓝 u, (dgMatrix dgXi z u v).det ≠ 0 :=
    ((continuous_id.matrix_det.continuousAt).comp hmat).eventually (isOpen_ne.mem_nhds hdet0)
  exact ⟨U ∩ {v | (dgMatrix dgXi z u v).det ≠ 0}, Filter.inter_mem (hU.mem_nhds hu) hev,
    Set.inter_subset_left, fun _ hv ↦ hv.2⟩

/-- Local unique solvability of the jump-expansion linear system near any point `u ∈ U` where
`H_q(u)` is injective. -/
theorem exists_nhds_unique_jumpExpansionSolution (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (hhess : Function.Injective (hessian q u)) :
    ∃ V ∈ 𝓝 u, V ⊆ U ∧ ∀ v ∈ V, (dgMatrix dgXi z u v).det ≠ 0 ∧
      ∃! w : EuclideanSpace ℝ (Fin n),
        w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v := by
  obtain ⟨V, hV, hVU, hdet⟩ := exists_nhds_det_dgMatrix_ne_zero hU hP hvar hq hdgXi hu hhess
  exact ⟨V, hV, hVU, fun v hv ↦
    ⟨hdet v hv, existsUnique_mem_jumpExpansionSolutionSet_of_det_ne_zero (hdet v hv)⟩⟩

/-- Exact linear-algebra equivalence: the jump-expansion linear system has at least one solution
at `(u, v)` if and only if strong discrete null-consistency holds at `(u, v)`. -/
theorem jumpExpansionSolutionSet_nonempty_iff_strongDiscreteNullConsistency
    (z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgPsi dgGq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dgXi : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ch : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v).Nonempty ↔
      SatisfiesStrongDiscreteNullConsistencyAt z dgPsi dgGq dgXi ch u v := by
  let A := dgMatrixLinearMap dgXi z u v
  let rhs := dgInVar z dgPsi u v - ch u v • dgInVar z dgGq u v
  have hmem_range : (jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v).Nonempty ↔
      rhs ∈ LinearMap.range A :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨w, (sub_eq_zero.mp ((mem_jumpExpansionSolutionSet ..).mp hw)).symm⟩,
     fun ⟨w, hw⟩ ↦ ⟨w, (mem_jumpExpansionSolutionSet ..).mpr (sub_eq_zero.mpr hw.symm)⟩⟩
  have horth : ∀ δz : EuclideanSpace ℝ (Fin n),
      δz ∈ (LinearMap.range A)ᗮ ↔ dgMatrixTransposeMulVec dgXi z u v δz = 0 := fun δz ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h ↦ ?_, fun h _ ⟨w, hw⟩ ↦ by
      rw [← hw, dgMatrixLinearMap_apply, inner_dgMatrixMulVec, h, inner_zero_right]⟩
    have hself := h (A (dgMatrixTransposeMulVec dgXi z u v δz)) ⟨_, rfl⟩
    rw [dgMatrixLinearMap_apply, inner_dgMatrixMulVec] at hself
    exact inner_self_eq_zero.mp hself
  rw [hmem_range, ← Submodule.orthogonal_orthogonal (K := LinearMap.range A),
    Submodule.mem_orthogonal, satisfiesStrongDiscreteNullConsistencyAt_iff]
  refine forall_congr' fun δz ↦ ?_; rw [horth δz, real_inner_comm]
  refine imp_congr_right fun _ ↦ ?_
  rw [show rhs = dgInVar z dgPsi u v - ch u v • dgInVar z dgGq u v from rfl,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, sub_eq_zero]

/-- Strong discrete null-consistency implies weak discrete null-consistency at `(u, v)`. -/
theorem weak_null_consistency_of_strong (hdgPsi : IsDiscreteGradientOn P (psi ∘ zInv) dgPsi)
    (hdgGq : IsDiscreteGradientOn P (Gq ∘ zInv) dgGq)
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    {u v : EuclideanSpace ℝ (Fin n)}
    (hzu : z u ∈ P) (hzv : z v ∈ P) (hinv_u : zInv (z u) = u) (hinv_v : zInv (z v) = v)
    (hstrong : SatisfiesStrongDiscreteNullConsistencyAt z dgPsi dgGq dgXi ch u v) :
    jump (gradient q) u v = 0 → jump psi u v = ch u v * jump Gq u v := fun hξ ↦ by
  have hker : dgMatrixTransposeMulVec dgXi z u v (jump z u v) = 0 := by
    rwa [← jump_gradient_eq_dgMatrixTransposeMulVec hdgXi hzu hzv hinv_u hinv_v]
  have heq := (satisfiesStrongDiscreteNullConsistencyAt_iff ..).mp hstrong (jump z u v) hker
  rwa [← jump_eq_inner_dgInVar hdgPsi hzu hzv hinv_u hinv_v,
    ← jump_eq_inner_dgInVar hdgGq hzu hzv hinv_u hinv_v] at heq

/-- Global strong discrete null-consistency together with symmetry, consistency, and diagonal
continuity of `ch` implies `SatisfiesWeakDiscreteNullConsistency` for the factored work term. -/
theorem satisfiesWeakDiscreteNullConsistency_factoredWorkTerm_of_strong
    (hU : IsOpen U) (hvar : IsAuxiliaryVarChange U P z zInv)
    (hsymCh : IsSymmetricFlux U ch) (hconsCh : IsConsistentFlux U cq ch)
    (hcontCh : ∀ u ∈ U, ContinuousAt (ch u) u) (hGq : DifferentiableOn ℝ Gq U)
    (hdgPsi : IsDiscreteGradientOn P (psi ∘ zInv) dgPsi)
    (hdgGq : IsDiscreteGradientOn P (Gq ∘ zInv) dgGq)
    (hdgXi : ∀ j : Fin n, IsDiscreteGradientOn P (fun p ↦ gradient q (zInv p) j) (dgXi j))
    (hstrong : ∀ u ∈ U, ∀ v ∈ U,
      SatisfiesStrongDiscreteNullConsistencyAt z dgPsi dgGq dgXi ch u v) :
    SatisfiesWeakDiscreteNullConsistency U q psi cq Gq (factoredWorkTerm ch Gq) := by
  rw [satisfiesWeakDiscreteNullConsistency_iff]
  refine ⟨isAntiSymmetricFlux_factoredWorkTerm Gq hsymCh,
    isConsistentWorkTerm_factoredWorkTerm hU hconsCh hcontCh hGq, fun u hu v hv hξ ↦ ?_⟩
  rw [factoredWorkTerm_apply]
  exact weak_null_consistency_of_strong hdgPsi hdgGq hdgXi
    (hvar.mem_target hu) (hvar.mem_target hv) (hvar.left_inv hu) (hvar.left_inv hv)
    (hstrong u hu v hv) hξ

/-- Invariance of the jump-expansion solution set under exchanging `u` and `v` when the discrete
gradients and work-term coefficient are symmetric. -/
theorem jumpExpansionSolutionSet_symm (hsymPsi : IsSymmetricFlux P dgPsi)
    (hsymGq : IsSymmetricFlux P dgGq) (hsymXi : ∀ j : Fin n, IsSymmetricFlux P (dgXi j))
    (hsymCh : IsSymmetricFlux U ch) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (hv : v ∈ U) (hzu : z u ∈ P) (hzv : z v ∈ P) :
    jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u v =
      jumpExpansionSolutionSet z dgPsi dgGq dgXi ch v u := by
  ext w
  have hmat : dgMatrixMulVec dgXi z u v w = dgMatrixMulVec dgXi z v u w := by
    ext k; simp only [dgMatrixMulVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymXi j (z u) hzu (z v) hzv]
  simp only [mem_jumpExpansionSolutionSet, dgInVar_apply,
    hsymPsi (z u) hzu (z v) hzv, hsymGq (z u) hzu (z v) hzv, hsymCh u hu v hv, hmat]

/-- Diagonal factorization of the jump-expansion linear system residual through the invertible
adjoint Jacobian `DzInv(z(u))†` and the Hessian `H_q(u)`. -/
theorem jumpExpansion_diag_residual_eq (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hpsi : DifferentiableOn ℝ psi U) (hGq : DifferentiableOn ℝ Gq U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (psi ∘ zInv) (z u))
    (hconsGq : dgGq (z u) (z u) = gradient (Gq ∘ zInv) (z u))
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hconsCh : ch u u = cq u)
    (hdual : ∀ δu : EuclideanSpace ℝ (Fin n),
      fderiv ℝ psi u δu - ⟪f1 u, fderiv ℝ (gradient q) u δu⟫_ℝ = cq u * fderiv ℝ Gq u δu)
    (w : EuclideanSpace ℝ (Fin n)) :
    dgInVar z dgPsi u u - ch u u • dgInVar z dgGq u u - dgMatrixMulVec dgXi z u u w =
      (fderiv ℝ zInv (z u)).adjoint (hessian q u (f1 u - w)) := by
  have hpsi_at := hpsi.differentiableAt (hU.mem_nhds hu)
  have hGq_at := hGq.differentiableAt (hU.mem_nhds hu)
  have hdual_vec : gradient psi u - cq u • gradient Gq u = hessian q u (f1 u) :=
    ext_inner_right ℝ fun δu ↦ by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        ← hpsi_at.hasGradientAt.fderiv_apply, ← hGq_at.hasGradientAt.fderiv_apply,
        hessian_selfAdjoint hU hq hu, hessian_apply]; linarith [hdual δu]
  rw [dgInVar_apply, dgInVar_apply, hconsPsi, hconsGq, hconsCh,
    hvar.gradient_comp_zInv hP hu hpsi_at, hvar.gradient_comp_zInv hP hu hGq_at,
    dgMatrixMulVec_diag hU hP hvar hq hu hconsXi w,
    ← map_smul, ← map_sub, ← map_sub, hdual_vec, ← map_sub]

/-- Diagonal characterization of the jump-expansion solution set: `w` solves the linear system at
`(u, u)` if and only if `H_q(u) (f1(u) - w) = 0`. -/
theorem mem_jumpExpansionSolutionSet_diag_iff (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hpsi : DifferentiableOn ℝ psi U) (hGq : DifferentiableOn ℝ Gq U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (psi ∘ zInv) (z u))
    (hconsGq : dgGq (z u) (z u) = gradient (Gq ∘ zInv) (z u))
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hconsCh : ch u u = cq u)
    (hdual : ∀ δu : EuclideanSpace ℝ (Fin n),
      fderiv ℝ psi u δu - ⟪f1 u, fderiv ℝ (gradient q) u δu⟫_ℝ = cq u * fderiv ℝ Gq u δu)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u u ↔ hessian q u (f1 u - w) = 0 := by
  rw [mem_jumpExpansionSolutionSet, jumpExpansion_diag_residual_eq hU hP hvar hq hpsi hGq hu
    hconsPsi hconsGq hconsXi hconsCh hdual w]
  exact ⟨fun h ↦ (hvar.bijective_adjoint_fderiv_zInv hU hP hu).1 (by rwa [map_zero]),
    fun h ↦ by rw [h, map_zero]⟩

/-- Multi-dimensional form of `mem_jumpExpansionSolutionSet_diag_iff` directly taking
`SatisfiesGeneralizedDualCompatibility`. -/
theorem mem_jumpExpansionSolutionSet_diag_iff_of_dual
    {f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {psiVec GqVec cqVec : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hP : IsOpen P) (hvar : IsAuxiliaryVarChange U P z zInv)
    (hq : ContDiffOn ℝ 2 q U) (j : Fin d)
    (hpsi : DifferentiableOn ℝ (psiVec j) U) (hGq : DifferentiableOn ℝ (GqVec j) U)
    (hdual : SatisfiesGeneralizedDualCompatibility U f q psiVec GqVec cqVec)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (psiVec j ∘ zInv) (z u))
    (hconsGq : dgGq (z u) (z u) = gradient (GqVec j ∘ zInv) (z u))
    (hconsXi : ∀ k : Fin n, dgXi k (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) k) (z u))
    (hconsCh : ch u u = cqVec j u) (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u u ↔ hessian q u (f j u - w) = 0 :=
  mem_jumpExpansionSolutionSet_diag_iff hU hP hvar hq hpsi hGq hu hconsPsi hconsGq hconsXi
    hconsCh ((satisfiesGeneralizedDualCompatibility_iff ..).mp hdual j u hu) w

/-- When `H_q(u)` is injective at `u ∈ U`, the unique diagonal solution of the jump-expansion
linear system is the exact physical flux `f1 u`. -/
theorem mem_jumpExpansionSolutionSet_diag_iff_eq_flux (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hpsi : DifferentiableOn ℝ psi U) (hGq : DifferentiableOn ℝ Gq U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (psi ∘ zInv) (z u))
    (hconsGq : dgGq (z u) (z u) = gradient (Gq ∘ zInv) (z u))
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hconsCh : ch u u = cq u)
    (hdual : ∀ δu : EuclideanSpace ℝ (Fin n),
      fderiv ℝ psi u δu - ⟪f1 u, fderiv ℝ (gradient q) u δu⟫_ℝ = cq u * fderiv ℝ Gq u δu)
    (hhess : Function.Injective (hessian q u)) (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u u ↔ w = f1 u := by
  rw [mem_jumpExpansionSolutionSet_diag_iff hU hP hvar hq hpsi hGq hu hconsPsi hconsGq hconsXi
    hconsCh hdual w]
  exact ⟨fun h ↦ (sub_eq_zero.mp (hhess (by rwa [map_zero]))).symm,
    fun h ↦ by rw [h, sub_self, map_zero]⟩

/-- For an entropy pair `E` with injective Hessian at `u ∈ U`, the unique diagonal solution of
the entropy jump-expansion linear system is the physical flux `f j u`. -/
theorem entropyPair_jumpExpansionSolutionSet_diag_unique
    {f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (E : EntropyPair U f) (j : Fin d) (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (entropyFluxPotential E.s f E.F j ∘ zInv) (z u))
    (hconsXi : ∀ k : Fin n, dgXi k (z u) (z u) = gradient (fun p ↦ gradient E.s (zInv p) k) (z u))
    (hhess : Function.Injective (hessian E.s u)) (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi 0 u u ↔ w = f j u := by
  have hpsi : DifferentiableOn ℝ (entropyFluxPotential E.s f E.F j) U := by
    have hcd : ContDiffOn ℝ 1 (entropyFluxPotential E.s f E.F j) U := by
      rw [show entropyFluxPotential E.s f E.F j = fun x ↦ ⟪gradient E.s x, f j x⟫_ℝ - E.F j x
        from funext fun x ↦ entropyFluxPotential_apply E.s f E.F j x]
      exact ((contDiffOn_gradient hU E.contDiffOn_s).inner ℝ (hf j)).sub (E.contDiffOn_F j)
    exact hcd.differentiableOn (by simp)
  have hdual : ∀ δu : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (entropyFluxPotential E.s f E.F j) u δu - ⟪f j u, fderiv ℝ (gradient E.s) u δu⟫_ℝ =
        (0 : EuclideanSpace ℝ (Fin n) → ℝ) u * fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) u δu :=
    fun δu ↦ by
      have h := (satisfiesEntropyDualCompatibility_iff ..).mp
        (E.satisfiesEntropyDualCompatibility hU hf) j u hu δu
      simp [h]
  have h0 : jumpExpansionSolutionSet z dgPsi dgGq dgXi 0 u u =
      jumpExpansionSolutionSet z dgPsi 0 dgXi 0 u u := by
    ext x; simp [mem_jumpExpansionSolutionSet]
  rw [h0]
  exact mem_jumpExpansionSolutionSet_diag_iff_eq_flux (Gq := 0) (cq := 0) hU hP hvar
    E.contDiffOn_s hpsi (differentiableOn_const (0 : ℝ)) hu hconsPsi
    (by simp [Function.comp_def]) hconsXi rfl hdual hhess w

/-- Subspace consistency on the column space of `∇_u ξ(u)`: at `u = v ∈ U`, `w` solves the
jump-expansion linear system if and only if `f1(u) - w` is orthogonal to every component gradient
`∇((∇q)_k)(u)`. -/
theorem subspace_consistency_of_mem_jumpExpansionSolutionSet_diag (hU : IsOpen U) (hP : IsOpen P)
    (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hpsi : DifferentiableOn ℝ psi U) (hGq : DifferentiableOn ℝ Gq U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (psi ∘ zInv) (z u))
    (hconsGq : dgGq (z u) (z u) = gradient (Gq ∘ zInv) (z u))
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hconsCh : ch u u = cq u)
    (hdual : ∀ δu : EuclideanSpace ℝ (Fin n),
      fderiv ℝ psi u δu - ⟪f1 u, fderiv ℝ (gradient q) u δu⟫_ℝ = cq u * fderiv ℝ Gq u δu)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u u ↔
      ∀ k : Fin n, ⟪gradient (fun x ↦ gradient q x k) u, f1 u - w⟫_ℝ = 0 := by
  rw [mem_jumpExpansionSolutionSet_diag_iff hU hP hvar hq hpsi hGq hu hconsPsi hconsGq hconsXi
    hconsCh hdual w, PiLp.ext_iff]
  exact forall_congr' fun k ↦ by
    rw [hessian_coord_eq_inner_gradient hU hq hu (f1 u - w) k]; rfl

/-- Geometric subspace consistency: at `u = v ∈ U`, `w` solves the jump-expansion linear system
if and only if `w` and `f1 u` have identical projections onto `range(H_q(u))`. -/
theorem orthogonal_range_hessian_iff_mem_jumpExpansionSolutionSet_diag (hU : IsOpen U)
    (hP : IsOpen P) (hvar : IsAuxiliaryVarChange U P z zInv) (hq : ContDiffOn ℝ 2 q U)
    (hpsi : DifferentiableOn ℝ psi U) (hGq : DifferentiableOn ℝ Gq U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hconsPsi : dgPsi (z u) (z u) = gradient (psi ∘ zInv) (z u))
    (hconsGq : dgGq (z u) (z u) = gradient (Gq ∘ zInv) (z u))
    (hconsXi : ∀ j : Fin n, dgXi j (z u) (z u) = gradient (fun p ↦ gradient q (zInv p) j) (z u))
    (hconsCh : ch u u = cq u)
    (hdual : ∀ δu : EuclideanSpace ℝ (Fin n),
      fderiv ℝ psi u δu - ⟪f1 u, fderiv ℝ (gradient q) u δu⟫_ℝ = cq u * fderiv ℝ Gq u δu)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ jumpExpansionSolutionSet z dgPsi dgGq dgXi ch u u ↔
      ∀ v ∈ LinearMap.range (hessian q u).toLinearMap, ⟪v, w⟫_ℝ = ⟪v, f1 u⟫_ℝ := by
  rw [mem_jumpExpansionSolutionSet_diag_iff hU hP hvar hq hpsi hGq hu hconsPsi hconsGq hconsXi
    hconsCh hdual w]
  refine ⟨fun h v ⟨y, hy⟩ ↦ ?_, fun h ↦ ext_inner_left ℝ fun y ↦ by
    rw [inner_zero_right, ← hessian_selfAdjoint hU hq hu, inner_sub_right,
      h (hessian q u y) ⟨y, rfl⟩, sub_self]⟩
  have h0 : ⟪hessian q u y, f1 u - w⟫_ℝ = 0 := by
    rw [hessian_selfAdjoint hU hq hu, h, inner_zero_right]
  rw [← hy]
  change ⟪hessian q u y, w⟫_ℝ = ⟪hessian q u y, f1 u⟫_ℝ
  rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm

end JumpExpansionTheory

end Papers.arxiv_2603_15112
