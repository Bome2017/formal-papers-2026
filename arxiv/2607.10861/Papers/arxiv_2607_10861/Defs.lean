module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.TangentCone.Chart

/-!
# Ambient Hilbert Submanifold, Constraint, Retraction, and Objective Carriers

Core real Hilbert-space carriers and intrinsic ambient-submanifold APIs for Yongcun Song,
Luhao Xue, Xiaoming Yuan, and Hangrui Yue, *Optimization on Affine-Transversal Hilbert
Submanifolds: Part I -- Theoretical Foundations* (`arXiv:2607.10861`,
`Part_I_Final.tex`).

All ambient and constraint spaces are arbitrary real Hilbert spaces with no finite-dimensionality
hypothesis.

## Main declarations

- **Ambient submanifold and tangent spaces (§1.1, §2)**:
  - `Papers.arxiv_2607_10861.EmbeddedHilbertSubmanifold`
  - `Papers.arxiv_2607_10861.EmbeddedHilbertSubmanifold.tangentSpace`
  - `Papers.arxiv_2607_10861.EmbeddedHilbertSubmanifold.isClosed_tangentSpace`
  - `Papers.arxiv_2607_10861.EmbeddedHilbertSubmanifold.completeSpace_tangentSpace`
  - `Papers.arxiv_2607_10861.EmbeddedHilbertSubmanifold.closedComplemented_tangentSpace`
  - `Papers.arxiv_2607_10861.EmbeddedHilbertSubmanifold.topologicalClosure_tangentSpace`
- **Projections and global retractions (§2)**:
  - `Papers.arxiv_2607_10861.SubmanifoldProjection`
  - `Papers.arxiv_2607_10861.SubmanifoldProjection.proj_comp_proj`
  - `Papers.arxiv_2607_10861.SubmanifoldProjection.proj_apply_proj`
  - `Papers.arxiv_2607_10861.SubmanifoldProjection.isSelfAdjoint_proj_iff`
  - `Papers.arxiv_2607_10861.GlobalRetraction`
  - `Papers.arxiv_2607_10861.GlobalRetraction.secondOrderForm`
  - `Papers.arxiv_2607_10861.GlobalRetraction.tangentSecondOrderOp`
  - `Papers.arxiv_2607_10861.GlobalRetraction.tangentSecondOrderOp_eq_secondOrderForm`
  - `Papers.arxiv_2607_10861.GlobalRetraction.isSymm_secondOrderForm`
  - `Papers.arxiv_2607_10861.GlobalRetraction.isSymm_tangentSecondOrderOp`
  - `Papers.arxiv_2607_10861.GlobalRetraction.norm_tangentSecondOrderOp_le_iff`
  - `Papers.arxiv_2607_10861.GlobalRetraction.differentiable`
  - `Papers.arxiv_2607_10861.GlobalRetraction.differentiable_fderiv`
- **Objective functional and affine constraint (§1.1, §3.1)**:
  - `Papers.arxiv_2607_10861.CoerciveObjective`
  - `Papers.arxiv_2607_10861.CoerciveObjective.ambGrad`
  - `Papers.arxiv_2607_10861.CoerciveObjective.ambHess`
  - `Papers.arxiv_2607_10861.CoerciveObjective.isSelfAdjoint_ambHess`
  - `Papers.arxiv_2607_10861.AffineConstraint`
  - `Papers.arxiv_2607_10861.AffineConstraint.isClosed_ker_op`
  - `Papers.arxiv_2607_10861.AffineConstraint.range_op_eq_top`
  - `Papers.arxiv_2607_10861.AffineConstraint.adjoint_bounded_below`
  - `Papers.arxiv_2607_10861.affineSlice`

## Source correspondence

- Section 1.1 (`subsec:model`): `CoerciveObjective`, `AffineConstraint`, `affineSlice`.
- Section 2 (`sec:geometric-prelim`): `EmbeddedHilbertSubmanifold`, `tangentSpace`,
  `SubmanifoldProjection`, `GlobalRetraction`, `secondOrderForm`, `tangentSecondOrderOp`.
- Section 3.1 (Equation `norm of B*` and Hilbert-space splitting):
  `AffineConstraint.isClosed_ker_op`, `AffineConstraint.range_op_eq_top`,
  `AffineConstraint.adjoint_bounded_below`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open scoped InnerProductSpace ContDiff

/-- An embedded `C^2` Hilbert submanifold of a real Hilbert space `E`, specified by its carrier
set together with `C^2` ambient slice charts flattening the carrier onto closed linear subspaces
around every point. -/
@[ext]
structure EmbeddedHilbertSubmanifold (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] where
  /-- The underlying subset of the ambient Hilbert space. -/
  carrier : Set E
  /-- Local `C^2` slice charts flattening `carrier` onto closed linear subspaces. -/
  exists_sliceChart : ∀ x ∈ carrier, ∃ (L : Submodule ℝ E) (e : OpenPartialHomeomorph E E),
    IsClosed (L : Set E) ∧ x ∈ e.source ∧
    (∀ z ∈ e.source, ContDiffAt ℝ 2 (e : E → E) z) ∧
    (∀ z ∈ e.target, ContDiffAt ℝ 2 (e.symm : E → E) z) ∧
    TauCeti.IsSliceChart e (L : Set E) carrier

/-- A twice continuously differentiable, bounded-below, coercive objective functional
`J : E → ℝ` whose gradient and Hessian map bounded subsets to bounded subsets. -/
@[ext]
structure CoerciveObjective (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] where
  /-- The scalar objective functional `J : E → ℝ`. -/
  val : E → ℝ
  /-- Global `C^2` regularity of `val`. -/
  contDiff : ContDiff ℝ 2 val
  /-- Lower boundedness of `val` on `E`. -/
  bddBelow : BddBelow (Set.range val)
  /-- Coercivity via boundedness of every sublevel set `{x : E | val x ≤ α}`. -/
  sublevel_bounded : ∀ α : ℝ, Bornology.IsBounded {x : E | val x ≤ α}
  /-- Boundedness of the gradient map on bounded subsets of `E`. -/
  grad_boundedOn : ∀ S : Set E, Bornology.IsBounded S → Bornology.IsBounded (gradient val '' S)
  /-- Boundedness of the Hessian map on bounded subsets of `E`. -/
  hess_boundedOn : ∀ S : Set E, Bornology.IsBounded S →
    Bornology.IsBounded ((fun x ↦ fderiv ℝ (gradient val) x) '' S)

/-- A surjective continuous linear operator `B : E →L[ℝ] Y` and prescribed right-hand side
`c : Y`, defining the affine constraint `B x = c`. -/
@[ext]
structure AffineConstraint (E Y : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] where
  /-- The bounded linear constraint operator `B : E →L[ℝ] Y`. -/
  op : E →L[ℝ] Y
  /-- The prescribed right-hand side `c : Y`. -/
  rhs : Y
  /-- Surjectivity of the constraint operator `B`. -/
  surjective : Function.Surjective op

section AmbientSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace EmbeddedHilbertSubmanifold

/-- The intrinsic tangent space of an embedded Hilbert submanifold `M` at `x`, defined as the
linear span of Mathlib's tangent cone `tangentConeAt ℝ M.carrier x`. -/
def tangentSpace (M : EmbeddedHilbertSubmanifold E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ (tangentConeAt ℝ M.carrier x)

/-- Defining formula for `EmbeddedHilbertSubmanifold.tangentSpace`. -/
theorem tangentSpace_def (M : EmbeddedHilbertSubmanifold E) (x : E) :
    M.tangentSpace x = Submodule.span ℝ (tangentConeAt ℝ M.carrier x) :=
  rfl

/-- At every point `x ∈ M.carrier`, the tangent space `M.tangentSpace x` is a closed subspace of
the ambient Hilbert space `E`. -/
theorem isClosed_tangentSpace {M : EmbeddedHilbertSubmanifold E} {x : E} (hx : x ∈ M.carrier) :
    IsClosed (M.tangentSpace x : Set E) := by
  obtain ⟨L, e, hL, hxe, he, hes, hslice⟩ := M.exists_sliceChart x hx
  have hed : DifferentiableAt ℝ (e : E → E) x :=
    (he x hxe).differentiableAt (by norm_num)
  have hesd : DifferentiableAt ℝ (e.symm : E → E) (e x) :=
    (hes (e x) (e.map_source hxe)).differentiableAt (by norm_num)
  obtain ⟨A, hA⟩ := OpenPartialHomeomorph.exists_hasFDerivAt_of_chart e hxe hed hesd
  rw [tangentSpace_def, hslice.span_tangentConeAt_eq_comap hL hxe hx hA]
  exact hL.preimage A.continuous

/-- At every point `x ∈ M.carrier`, `M.tangentSpace x` is a complete subspace of `E`. -/
theorem completeSpace_tangentSpace {M : EmbeddedHilbertSubmanifold E} {x : E}
    (hx : x ∈ M.carrier) : CompleteSpace (M.tangentSpace x) :=
  (isClosed_tangentSpace hx).completeSpace_coe

/-- At every point `x ∈ M.carrier`, `M.tangentSpace x` is topologically complemented in `E`. -/
theorem closedComplemented_tangentSpace {M : EmbeddedHilbertSubmanifold E} {x : E}
    (hx : x ∈ M.carrier) : (M.tangentSpace x).ClosedComplemented := by
  have : CompleteSpace (M.tangentSpace x) := completeSpace_tangentSpace hx
  exact (M.tangentSpace x).isTopCompl_orthogonal.closedComplemented

/-- At every point `x ∈ M.carrier`, the topological closure of `M.tangentSpace x` equals
`M.tangentSpace x`. -/
theorem topologicalClosure_tangentSpace {M : EmbeddedHilbertSubmanifold E} {x : E}
    (hx : x ∈ M.carrier) : (M.tangentSpace x).topologicalClosure = M.tangentSpace x :=
  (isClosed_tangentSpace hx).submodule_topologicalClosure_eq

end EmbeddedHilbertSubmanifold

/-- A field of bounded linear projections `P_x : E →L[ℝ] E` onto the tangent spaces
`M.tangentSpace x` of an embedded Hilbert submanifold `M`, not assumed self-adjoint. -/
@[ext]
structure SubmanifoldProjection (M : EmbeddedHilbertSubmanifold E) where
  /-- The bounded linear projection operator at `x ∈ E`. -/
  proj : E → E →L[ℝ] E
  /-- Range containment in the tangent space at every manifold point. -/
  proj_mem : ∀ x ∈ M.carrier, ∀ u : E, proj x u ∈ M.tangentSpace x
  /-- Idempotence on the tangent space at every manifold point. -/
  proj_id : ∀ x ∈ M.carrier, ∀ v ∈ M.tangentSpace x, proj x v = v

namespace SubmanifoldProjection

/-- A submanifold projection at `x ∈ M.carrier` is idempotent as a continuous linear map. -/
theorem proj_comp_proj {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M) {x : E}
    (hx : x ∈ M.carrier) : P.proj x ∘L P.proj x = P.proj x := by
  ext u
  exact P.proj_id x hx _ (P.proj_mem x hx u)

/-- Applying `P.proj x` twice at a manifold point yields the same vector as applying it once. -/
@[simp]
theorem proj_apply_proj {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M) {x : E}
    (hx : x ∈ M.carrier) (u : E) : P.proj x (P.proj x u) = P.proj x u :=
  P.proj_id x hx _ (P.proj_mem x hx u)

/-- At `x ∈ M.carrier`, a submanifold projection `P.proj x` is self-adjoint if and only if it
coincides with the orthogonal projection onto `(M.tangentSpace x).topologicalClosure`. -/
theorem isSelfAdjoint_proj_iff {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    {x : E} (hx : x ∈ M.carrier) :
    IsSelfAdjoint (P.proj x) ↔ P.proj x = (M.tangentSpace x).topologicalClosure.starProjection := by
  constructor
  · intro hSA
    ext u
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.le_topologicalClosure _ (P.proj_mem x hx u)) fun w hw ↦ ?_
    have hw' : w ∈ M.tangentSpace x := (M.topologicalClosure_tangentSpace hx).le hw
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hSA.adjoint_eq,
      P.proj_id x hx w hw', sub_self]
  · intro h
    rw [h]
    exact isSelfAdjoint_starProjection _

end SubmanifoldProjection

/-- A globally defined `C^2` retraction on an embedded Hilbert submanifold `M`: at each
`x ∈ M.carrier`, `retract x : E → E` is `C^2`, sends `0` to `x`, has derivative the identity
on `M.tangentSpace x` at `0`, and maps `M.tangentSpace x` into `M.carrier`. -/
@[ext]
structure GlobalRetraction (M : EmbeddedHilbertSubmanifold E) where
  /-- The retraction map at base point `x ∈ E`. -/
  retract : E → E → E
  /-- Global `C^2` regularity in the tangent variable for each `x ∈ M.carrier`. -/
  contDiff : ∀ x ∈ M.carrier, ContDiff ℝ 2 (retract x)
  /-- Base-point preservation `R_x(0) = x`. -/
  retract_zero : ∀ x ∈ M.carrier, retract x 0 = x
  /-- First-order consistency `DR_x(0)[v] = v` for `v ∈ T_x M`. -/
  fderiv_retract_zero : ∀ x ∈ M.carrier, ∀ v ∈ M.tangentSpace x, fderiv ℝ (retract x) 0 v = v
  /-- Manifold-value property `R_x(v) ∈ M` for `v ∈ T_x M`. -/
  retract_mem : ∀ x ∈ M.carrier, ∀ v ∈ M.tangentSpace x, retract x v ∈ M.carrier

namespace GlobalRetraction

/-- The ambient second-order Fréchet derivative `D^2 R_x(0)` of a global retraction `R` at `x`. -/
noncomputable def secondOrderForm {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (x : E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (R.retract x)) 0

/-- Defining formula for `GlobalRetraction.secondOrderForm`. -/
theorem secondOrderForm_def {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (x : E) : R.secondOrderForm x = fderiv ℝ (fderiv ℝ (R.retract x)) 0 :=
  rfl

/-- The intrinsic tangent second-order form `ℓ_x` of a global retraction `R` at `x`, obtained by
precomposing `secondOrderForm R x` on both inputs with the orthogonal projection onto
`(M.tangentSpace x).topologicalClosure`. -/
noncomputable def tangentSecondOrderOp {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (R.secondOrderForm x).bilinearComp
    (M.tangentSpace x).topologicalClosure.starProjection
    (M.tangentSpace x).topologicalClosure.starProjection

/-- Defining formula for `GlobalRetraction.tangentSecondOrderOp`. -/
theorem tangentSecondOrderOp_def {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (x : E) :
    R.tangentSecondOrderOp x =
      (R.secondOrderForm x).bilinearComp
        (M.tangentSpace x).topologicalClosure.starProjection
        (M.tangentSpace x).topologicalClosure.starProjection :=
  rfl

/-- Evaluation of `GlobalRetraction.tangentSecondOrderOp` on ambient vectors. -/
@[simp]
theorem tangentSecondOrderOp_apply {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (x u v : E) :
    R.tangentSecondOrderOp x u v =
      R.secondOrderForm x
        ((M.tangentSpace x).topologicalClosure.starProjection u)
        ((M.tangentSpace x).topologicalClosure.starProjection v) :=
  rfl

/-- On tangent vectors, `tangentSecondOrderOp` agrees with `secondOrderForm`. -/
theorem tangentSecondOrderOp_eq_secondOrderForm {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) {x u v : E} (hu : u ∈ M.tangentSpace x)
    (hv : v ∈ M.tangentSpace x) :
    R.tangentSecondOrderOp x u v = R.secondOrderForm x u v := by
  have hu' : (M.tangentSpace x).topologicalClosure.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hu)
  have hv' : (M.tangentSpace x).topologicalClosure.starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hv)
  rw [tangentSecondOrderOp_apply, hu', hv']

/-- Symmetry of the second-order Fréchet derivative `secondOrderForm R x` at `x ∈ M.carrier`. -/
theorem isSymm_secondOrderForm {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    {x : E} (hx : x ∈ M.carrier) (u v : E) :
    R.secondOrderForm x u v = R.secondOrderForm x v u :=
  (R.contDiff x hx).contDiffAt.isSymmSndFDerivAt (by simp) u v

/-- Symmetry of the tangent second-order operator `tangentSecondOrderOp R x` at
`x ∈ M.carrier`. -/
theorem isSymm_tangentSecondOrderOp {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    {x : E} (hx : x ∈ M.carrier) (u v : E) :
    R.tangentSecondOrderOp x u v = R.tangentSecondOrderOp x v u := by
  simp only [tangentSecondOrderOp_apply]
  exact R.isSymm_secondOrderForm hx _ _

/-- Characterization of the operator norm bound `‖R.tangentSecondOrderOp x‖ ≤ C` in terms of
evaluations on `M.tangentSpace x` when `x ∈ M.carrier`. -/
theorem norm_tangentSecondOrderOp_le_iff {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) {x : E} (hx : x ∈ M.carrier) {C : ℝ} (hC : 0 ≤ C) :
    ‖R.tangentSecondOrderOp x‖ ≤ C ↔
      ∀ u ∈ M.tangentSpace x, ∀ v ∈ M.tangentSpace x,
        ‖R.secondOrderForm x u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  constructor
  · intro h u hu v hv
    rw [← R.tangentSecondOrderOp_eq_secondOrderForm hu hv]
    exact (R.tangentSecondOrderOp x).le_of_opNorm₂_le_of_le h le_rfl le_rfl
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound₂ _ hC fun u v ↦ ?_
    have hu : (M.tangentSpace x).topologicalClosure.starProjection u ∈ M.tangentSpace x :=
      (M.topologicalClosure_tangentSpace hx).le (Submodule.starProjection_apply_mem _ u)
    have hv : (M.tangentSpace x).topologicalClosure.starProjection v ∈ M.tangentSpace x :=
      (M.topologicalClosure_tangentSpace hx).le (Submodule.starProjection_apply_mem _ v)
    calc
      ‖R.tangentSecondOrderOp x u v‖
        = ‖R.secondOrderForm x
            ((M.tangentSpace x).topologicalClosure.starProjection u)
            ((M.tangentSpace x).topologicalClosure.starProjection v)‖ := rfl
      _ ≤ C * ‖(M.tangentSpace x).topologicalClosure.starProjection u‖ *
            ‖(M.tangentSpace x).topologicalClosure.starProjection v‖ := h _ hu _ hv
      _ ≤ C * ‖u‖ * ‖v‖ := by
        gcongr
        · exact Submodule.norm_starProjection_apply_le _ u
        · exact Submodule.norm_starProjection_apply_le _ v

/-- For every `x ∈ M.carrier`, `R.retract x` is everywhere Fréchet differentiable. -/
theorem differentiable {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) {x : E}
    (hx : x ∈ M.carrier) : Differentiable ℝ (R.retract x) :=
  (R.contDiff x hx).differentiable (by norm_num)

/-- For every `x ∈ M.carrier`, `fderiv ℝ (R.retract x)` is everywhere Fréchet differentiable. -/
theorem differentiable_fderiv {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) {x : E}
    (hx : x ∈ M.carrier) : Differentiable ℝ (fderiv ℝ (R.retract x)) :=
  ((R.contDiff x hx).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

end GlobalRetraction

namespace CoerciveObjective

/-- The ambient Hilbert gradient `grad J(x)` of a `CoerciveObjective`. -/
noncomputable def ambGrad (J : CoerciveObjective E) (x : E) : E :=
  gradient J.val x

/-- Defining formula for `CoerciveObjective.ambGrad`. -/
theorem ambGrad_def (J : CoerciveObjective E) (x : E) : J.ambGrad x = gradient J.val x :=
  rfl

/-- The ambient Hilbert Hessian `Hess J(x) : E →L[ℝ] E` of a `CoerciveObjective`, defined as
the Fréchet derivative of `gradient J.val`. -/
noncomputable def ambHess (J : CoerciveObjective E) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient J.val) x

/-- Defining formula for `CoerciveObjective.ambHess`. -/
theorem ambHess_def (J : CoerciveObjective E) (x : E) :
    J.ambHess x = fderiv ℝ (gradient J.val) x :=
  rfl

/-- The objective `J.val` is everywhere differentiable. -/
theorem differentiable_val (J : CoerciveObjective E) : Differentiable ℝ J.val :=
  J.contDiff.differentiable (by norm_num)

/-- At every `x : E`, `J.val` admits `J.ambGrad x` as its Hilbert gradient. -/
theorem hasGradientAt_val (J : CoerciveObjective E) (x : E) :
    HasGradientAt J.val (J.ambGrad x) x :=
  (J.differentiable_val x).hasGradientAt

private noncomputable def rieszSymmCLM : StrongDual ℝ E →L[ℝ] E :=
  { toLinearMap :=
      { toFun := (InnerProductSpace.toDual ℝ E).symm
        map_add' := fun f g ↦ map_add (InnerProductSpace.toDual ℝ E).symm f g
        map_smul' := fun c f ↦ by simp }
    cont := (InnerProductSpace.toDual ℝ E).symm.continuous }

/-- At every `x : E`, the ambient gradient `J.ambGrad` is Fréchet differentiable with derivative
`J.ambHess x`. -/
theorem hasFDerivAt_ambGrad (J : CoerciveObjective E) (x : E) :
    HasFDerivAt J.ambGrad (J.ambHess x) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ J.val) x :=
    ((J.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hcomp : HasFDerivAt (gradient J.val)
      ((rieszSymmCLM (E := E)).comp (fderiv ℝ (fderiv ℝ J.val) x)) x :=
    (rieszSymmCLM (E := E)).hasFDerivAt.comp x hd.hasFDerivAt
  have hfn : J.ambGrad = gradient J.val := rfl
  rw [hfn, ambHess_def, hcomp.fderiv]
  exact hcomp

/-- The quadratic form of `J.ambHess x` agrees with the second Fréchet derivative of `J.val`. -/
theorem inner_ambHess_left (J : CoerciveObjective E) (x u v : E) :
    ⟪J.ambHess x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ J.val) x u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ J.val) x :=
    ((J.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hcomp : HasFDerivAt (gradient J.val)
      ((rieszSymmCLM (E := E)).comp (fderiv ℝ (fderiv ℝ J.val) x)) x :=
    (rieszSymmCLM (E := E)).hasFDerivAt.comp x hd.hasFDerivAt
  rw [ambHess_def, hcomp.fderiv]
  exact InnerProductSpace.toDual_symm_apply

/-- Since `J.val` is `C^2`, the ambient Hessian `J.ambHess x` is self-adjoint at every `x : E`. -/
theorem isSelfAdjoint_ambHess (J : CoerciveObjective E) (x : E) :
    IsSelfAdjoint (J.ambHess x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_ambHess_left, real_inner_comm, inner_ambHess_left]
  exact J.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) u v

end CoerciveObjective

end AmbientSpace

section Constraint

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

namespace AffineConstraint

/-- The kernel of `B.op` is a closed linear subspace of `E`. -/
theorem isClosed_ker_op (B : AffineConstraint E Y) :
    IsClosed (LinearMap.ker (B.op : E →ₗ[ℝ] Y) : Set E) :=
  B.op.isClosed_ker

/-- The range of `B.op` is the whole space `Y`. -/
theorem range_op_eq_top (B : AffineConstraint E Y) :
    LinearMap.range (B.op : E →ₗ[ℝ] Y) = ⊤ :=
  LinearMap.range_eq_top.mpr B.surjective

/-- Because `B.op` is a surjective bounded linear operator between Hilbert spaces, its adjoint
`B.op.adjoint` is bounded below: there exists `C > 0` with `C * ‖δ‖ ≤ ‖B.op.adjoint δ‖` for all
`δ : Y`. -/
theorem adjoint_bounded_below (B : AffineConstraint E Y) :
    ∃ C > 0, ∀ δ : Y, C * ‖δ‖ ≤ ‖B.op.adjoint δ‖ := by
  obtain ⟨K, hK, hpre⟩ := B.op.exists_preimage_norm_le B.surjective
  refine ⟨K⁻¹, inv_pos.mpr hK, fun δ ↦ ?_⟩
  by_cases hδ : δ = 0
  · simp [hδ]
  · obtain ⟨x, hxop, hxn⟩ := hpre δ
    have hnorm : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
    have hsq : ‖δ‖ * ‖δ‖ ≤ ‖B.op.adjoint δ‖ * (K * ‖δ‖) := by
      calc
        ‖δ‖ * ‖δ‖ = ⟪δ, δ⟫_ℝ := (real_inner_self_eq_norm_mul_norm δ).symm
        _ = ⟪δ, B.op x⟫_ℝ := by rw [hxop]
        _ = ⟪B.op.adjoint δ, x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left B.op x δ).symm
        _ ≤ ‖B.op.adjoint δ‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ ‖B.op.adjoint δ‖ * (K * ‖δ‖) := by gcongr
    have hle : ‖δ‖ ≤ ‖B.op.adjoint δ‖ * K := by
      nlinarith [norm_nonneg (B.op.adjoint δ)]
    exact (inv_mul_le_iff₀ hK).mpr (by linarith)

end AffineConstraint

/-- The closed affine slice `{x : E | B.op x = B.rhs}`. -/
def affineSlice (B : AffineConstraint E Y) : Set E :=
  {x : E | B.op x = B.rhs}

/-- Defining formula for `affineSlice`. -/
theorem affineSlice_def (B : AffineConstraint E Y) :
    affineSlice B = {x : E | B.op x = B.rhs} :=
  rfl

/-- Membership characterization for `affineSlice`. -/
@[simp]
theorem mem_affineSlice_iff {B : AffineConstraint E Y} {x : E} :
    x ∈ affineSlice B ↔ B.op x = B.rhs :=
  Iff.rfl

/-- The affine slice `affineSlice B` is closed in `E`. -/
theorem isClosed_affineSlice (B : AffineConstraint E Y) : IsClosed (affineSlice B) :=
  isClosed_singleton.preimage B.op.continuous

end Constraint

end Papers.arxiv_2607_10861
