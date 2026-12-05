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

public import Papers.arxiv_2607_10861.Retraction
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Optimization.TrustRegion.QuadraticModel

/-!
# Computing the Derivatives of the Pullback Objective

Formalization of Section 4 of Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue,
*Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*
(`arXiv:2607.10861`, `Part_I_Final.tex`):

1. Pullback (lifted) objective functional `J_x^B(ξ) = J(R_x^B(ξ))` `(4.1)`, its `C^2`
   regularity on `V_x^B`, and its intrinsic gradient `grad J_x^B(0)` and Hessian
   `Hess J_x^B(0)` on `T_x M^B`.
2. Auxiliary symmetric bounded bilinear form `b_x` and Riesz operator `π_x`.
3. First- and second-order directional derivative identities `(4.4)` along `C^2` local retraction
   curves `c^B(α) = R_x(α v - P_x B^* δ(α v))`.
4. Theorem 4.1 (`thm: taylor`): identification of `grad J_x^B(0)` with `grad J^B(x)` and the
   weak ambient gradient `(grad J(x), v)_E`, self-adjointness and explicit representation
   `Hess J(x) + π_x` of `Hess J_x^B(0)` by polarization, and second-order Taylor expansions of
   `J_x^B` at `0` in both intrinsic and ambient forms.

## Main declarations

- **Pullback objective and intrinsic derivatives (§4)**:
  - `Papers.arxiv_2607_10861.feasibleRetract_zero`
  - `Papers.arxiv_2607_10861.pullbackObj`
  - `Papers.arxiv_2607_10861.pullbackObj_zero`
  - `Papers.arxiv_2607_10861.pullbackSub`
  - `Papers.arxiv_2607_10861.contDiffOn_pullbackSub_of_spec`
  - `Papers.arxiv_2607_10861.contDiffOn_pullbackSub`
  - `Papers.arxiv_2607_10861.contDiffAt_pullbackSub_zero`
  - `Papers.arxiv_2607_10861.pullbackGrad`
  - `Papers.arxiv_2607_10861.pullbackHessOp`
- **Auxiliary bilinear form and Riesz operator (§4)**:
  - `Papers.arxiv_2607_10861.pullbackBilinearForm`
  - `Papers.arxiv_2607_10861.isSymm_pullbackBilinearForm`
  - `Papers.arxiv_2607_10861.pullbackRieszOp`
  - `Papers.arxiv_2607_10861.inner_pullbackRieszOp_left`
  - `Papers.arxiv_2607_10861.isSelfAdjoint_pullbackRieszOp`
  - `Papers.arxiv_2607_10861.inner_pullbackRieszOp_eq`
- **Directional derivative identities along local curves (`(4.4)`)**:
  - `Papers.arxiv_2607_10861.isOpen_curveBall`
  - `Papers.arxiv_2607_10861.contDiffOn_retractCurve_of_spec`
  - `Papers.arxiv_2607_10861.contDiffOn_pullbackCurve_of_spec`
  - `Papers.arxiv_2607_10861.deriv_pullbackCurve_of_spec`
  - `Papers.arxiv_2607_10861.iteratedDeriv_two_pullbackCurve_of_spec`
- **Theorem 4.1 (`thm: taylor`)**:
  - `Papers.arxiv_2607_10861.inner_pullbackGrad_eq_ambGrad`
  - `Papers.arxiv_2607_10861.pullbackGrad_coe_eq_riemannianGrad`
  - `Papers.arxiv_2607_10861.inner_riemannianGrad_eq_pullbackGrad`
  - `Papers.arxiv_2607_10861.isSymmetric_pullbackHessOp`
  - `Papers.arxiv_2607_10861.isSelfAdjoint_pullbackHessOp`
  - `Papers.arxiv_2607_10861.inner_pullbackHessOp_eq`
  - `Papers.arxiv_2607_10861.pullbackSub_taylor_isLittleO`
  - `Papers.arxiv_2607_10861.pullbackSub_taylor_isLittleO_ambient`

## Source correspondence

- Equation `(4.1)` (`eqn:JxB`): `pullbackObj`, `pullbackSub`.
- Auxiliary bilinear form `b_x` and operator `π_x`: `pullbackBilinearForm`,
  `isSymm_pullbackBilinearForm`, `pullbackRieszOp`, `isSelfAdjoint_pullbackRieszOp`,
  `inner_pullbackRieszOp_eq`.
- Equation `(4.4)` (`eqn:second-order directional derivative of JxB`):
  `deriv_pullbackCurve_of_spec`, `iteratedDeriv_two_pullbackCurve_of_spec`.
- Theorem 4.1 (`thm: taylor`):
  - Part (1), equation `(4.2)`: `inner_pullbackGrad_eq_ambGrad`,
    `pullbackGrad_coe_eq_riemannianGrad`, `inner_riemannianGrad_eq_pullbackGrad`.
  - Part (2), equation `(4.3)`: `isSelfAdjoint_pullbackHessOp`, `inner_pullbackHessOp_eq`.
  - Part (3): `pullbackSub_taylor_isLittleO`, `pullbackSub_taylor_isLittleO_ambient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped Gradient InnerProductSpace ContDiff

section Pullback

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Evaluating the implicit local retraction `feasibleRetract R P B x` at `0` recovers `x`. -/
@[simp]
theorem feasibleRetract_zero {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    feasibleRetract R P B x 0 = x := by
  rw [feasibleRetract_def, (implicitCorrection_spec R P B hx hL).2.1,
    map_zero, map_zero, sub_zero, R.retract_zero x hx.1]

/-- The lifted (pullback) objective functional `J_x^B(ξ) = J(R_x^B(ξ))` defined in `(4.1)`
(`eqn:JxB`). -/
noncomputable def pullbackObj (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x ξ : E) : ℝ :=
  J.val (feasibleRetract R P B x ξ)

/-- Defining formula for `pullbackObj`. -/
theorem pullbackObj_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x ξ : E) :
    pullbackObj J R P B x ξ = J.val (feasibleRetract R P B x ξ) :=
  rfl

/-- At `ξ = 0`, `pullbackObj J R P B x 0` equals `J.val x` when `x ∈ feasibleSet M B` and `L_x`
is invertible. -/
@[simp]
theorem pullbackObj_zero (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    pullbackObj J R P B x 0 = J.val x := by
  rw [pullbackObj_def, feasibleRetract_zero R P B hx hL]

/-- Restriction of the pullback objective `pullbackObj J R P B x` to the feasible tangent space
`feasibleTangent M B x`. -/
noncomputable def pullbackSub (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : feasibleTangent M B x → ℝ :=
  fun v ↦ pullbackObj J R P B x (v : E)

/-- Defining formula for `pullbackSub`. -/
theorem pullbackSub_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) :
    pullbackSub J R P B x = fun v : feasibleTangent M B x ↦ pullbackObj J R P B x (v : E) :=
  rfl

/-- Evaluation of `pullbackSub`. -/
theorem pullbackSub_apply (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) (v : feasibleTangent M B x) :
    pullbackSub J R P B x v = pullbackObj J R P B x (v : E) :=
  rfl

/-- At `0 : feasibleTangent M B x`, `pullbackSub` evaluates to `J.val x`. -/
@[simp]
theorem pullbackSub_zero (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    pullbackSub J R P B x 0 = J.val x := by
  rw [pullbackSub_apply, ZeroMemClass.coe_zero, pullbackObj_zero J R P B hx hL]

/-- Specification-generic `C^2` regularity on `Metric.ball 0 r` of the lifted objective induced
by any `C^2` correction `δ : E → Y`. -/
theorem contDiffOn_pullbackSub_of_spec (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) {r : ℝ} {δ : E → Y}
    (hδ : ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ δ (v : E)) (Metric.ball 0 r)) :
    ContDiffOn ℝ 2
      (fun v : feasibleTangent M B x ↦
        J.val (R.retract x ((v : E) - P.proj x (B.op.adjoint (δ (v : E))))))
      (Metric.ball 0 r) := by
  let L : Y →L[ℝ] E := (P.proj x).comp B.op.adjoint
  have hsub : ContDiffOn ℝ 2
      (fun v : feasibleTangent M B x ↦ (v : E) - L (δ (v : E))) (Metric.ball 0 r) :=
    (feasibleTangent M B x).subtypeL.contDiff.contDiffOn.sub
      (L.contDiff.contDiffOn.comp hδ fun _ _ ↦ Set.mem_univ _)
  have hret : ContDiffOn ℝ 2
      (fun v : feasibleTangent M B x ↦ R.retract x ((v : E) - L (δ (v : E))))
      (Metric.ball 0 r) :=
    (R.contDiff x hx).contDiffOn.comp hsub fun _ _ ↦ Set.mem_univ _
  exact J.contDiff.contDiffOn.comp hret fun _ _ ↦ Set.mem_univ _

/-- The tangent-restricted pullback `pullbackSub J R P B x` is `C^2` on the open ball of radius
`implicitRadius R P B x` whenever `x ∈ feasibleSet M B` and `L_x` is invertible. -/
theorem contDiffOn_pullbackSub (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    ContDiffOn ℝ 2 (pullbackSub J R P B x) (Metric.ball 0 (implicitRadius R P B x)) := by
  simpa only [pullbackSub_def, pullbackObj_def, feasibleRetract_def] using
    contDiffOn_pullbackSub_of_spec J R P B hx.1 (implicitCorrection_spec R P B hx hL).1

/-- The tangent-restricted pullback `pullbackSub J R P B x` is `C^2` at the origin
`0 : feasibleTangent M B x`. -/
theorem contDiffAt_pullbackSub_zero (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    ContDiffAt ℝ 2 (pullbackSub J R P B x) 0 :=
  (contDiffOn_pullbackSub J R P B hx hL).contDiffAt
    (Metric.ball_mem_nhds 0 (implicitRadius_pos R P B hx hL))

/-- The intrinsic pullback gradient `grad J_x^B(0) ∈ T_x M^B` of `J_x^B` at `0`. Returns `0` if
`feasibleTangent M B x` is not complete. -/
noncomputable def pullbackGrad (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : feasibleTangent M B x := by
  classical
  exact if h : CompleteSpace (feasibleTangent M B x) then
    have : CompleteSpace (feasibleTangent M B x) := h
    gradient (fun v : feasibleTangent M B x ↦ pullbackObj J R P B x (v : E)) 0
  else 0

/-- Defining formula for `pullbackGrad` when `feasibleTangent M B x` is complete. -/
theorem pullbackGrad_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) [hC : CompleteSpace (feasibleTangent M B x)] :
    pullbackGrad J R P B x =
      gradient (fun v : feasibleTangent M B x ↦ pullbackObj J R P B x (v : E)) 0 := by
  classical
  simp only [pullbackGrad, hC, ↓reduceDIte]

/-- Totalized-value guard for `pullbackGrad` when `feasibleTangent M B x` is not complete. -/
theorem pullbackGrad_eq_zero_of_not_completeSpace (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) (hC : ¬ CompleteSpace (feasibleTangent M B x)) :
    pullbackGrad J R P B x = 0 := by
  classical
  simp only [pullbackGrad, hC, ↓reduceDIte]

/-- The intrinsic pullback Hessian operator `Hess J_x^B(0) : T_x M^B →L[ℝ] T_x M^B` at `0`.
Returns `0` if `feasibleTangent M B x` is not complete. -/
noncomputable def pullbackHessOp (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : feasibleTangent M B x →L[ℝ] feasibleTangent M B x := by
  classical
  exact if h : CompleteSpace (feasibleTangent M B x) then
    have : CompleteSpace (feasibleTangent M B x) := h
    fderiv ℝ (gradient (fun v : feasibleTangent M B x ↦ pullbackObj J R P B x (v : E))) 0
  else 0

/-- Defining formula for `pullbackHessOp` when `feasibleTangent M B x` is complete. -/
theorem pullbackHessOp_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) [hC : CompleteSpace (feasibleTangent M B x)] :
    pullbackHessOp J R P B x =
      fderiv ℝ (gradient (fun v : feasibleTangent M B x ↦ pullbackObj J R P B x (v : E))) 0 := by
  classical
  simp only [pullbackHessOp, hC, ↓reduceDIte]

/-- Totalized-value guard for `pullbackHessOp` when `feasibleTangent M B x` is not complete. -/
theorem pullbackHessOp_eq_zero_of_not_completeSpace (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) (hC : ¬ CompleteSpace (feasibleTangent M B x)) :
    pullbackHessOp J R P B x = 0 := by
  classical
  simp only [pullbackHessOp, hC, ↓reduceDIte]

end Pullback

section BilinearRiesz

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Auxiliary bounded bilinear form `b_x(u₁, u₂) = ⟪grad J(x), Λ_x(ℓ_x(P_x u₁, P_x u₂))⟫`
defined in Section 4. -/
noncomputable def pullbackBilinearForm (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let A : E →L[ℝ] E →L[ℝ] E := (R.tangentSecondOrderOp x).bilinearComp (P.proj x) (P.proj x)
  let Φ : E →L[ℝ] ℝ := (innerSL ℝ (J.ambGrad x)).comp (ambientCorrectionOp P B x)
  LinearMap.mkContinuous₂
    { toFun := fun u₁ ↦
        { toFun := fun u₂ ↦ Φ (A u₁ u₂)
          map_add' := fun u₂ v₂ ↦ by simp only [map_add]
          map_smul' := fun c u₂ ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun u₁ v₁ ↦ by ext u₂; simp only [map_add, add_apply,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c u₁ ↦ by ext u₂; simp only [map_smul, smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }
    (‖Φ‖ * ‖A‖) fun u₁ u₂ ↦ by
      calc
        ‖Φ (A u₁ u₂)‖ ≤ ‖Φ‖ * ‖A u₁ u₂‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * (‖A‖ * ‖u₁‖ * ‖u₂‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm₂ u₁ u₂) (norm_nonneg Φ)
        _ = ‖Φ‖ * ‖A‖ * ‖u₁‖ * ‖u₂‖ := by ring

/-- Evaluation of `pullbackBilinearForm`. -/
@[simp]
theorem pullbackBilinearForm_apply (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x u₁ u₂ : E) :
    pullbackBilinearForm J R P B x u₁ u₂ =
      ⟪J.ambGrad x,
        ambientCorrectionOp P B x (R.tangentSecondOrderOp x (P.proj x u₁) (P.proj x u₂))⟫_ℝ :=
  rfl

/-- Symmetry of the auxiliary bilinear form `pullbackBilinearForm` at every `x ∈ M.carrier`. -/
theorem isSymm_pullbackBilinearForm (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ M.carrier) (u₁ u₂ : E) :
    pullbackBilinearForm J R P B x u₁ u₂ = pullbackBilinearForm J R P B x u₂ u₁ := by
  simp only [pullbackBilinearForm_apply, R.isSymm_tangentSecondOrderOp hx]

/-- The bounded linear Riesz operator `π_x : E →L[ℝ] E` associated to `pullbackBilinearForm`,
satisfying `⟪π_x u₁, u₂⟫ = b_x(u₁, u₂)`. -/
noncomputable def pullbackRieszOp (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
    (pullbackBilinearForm J R P B x)

/-- Defining formula for `pullbackRieszOp`. -/
theorem pullbackRieszOp_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) :
    pullbackRieszOp J R P B x =
      (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
        (pullbackBilinearForm J R P B x) :=
  rfl

/-- Defining Riesz inner-product identity `⟪π_x u₁, u₂⟫ = b_x(u₁, u₂)`. -/
@[simp]
theorem inner_pullbackRieszOp_left (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x u₁ u₂ : E) :
    ⟪pullbackRieszOp J R P B x u₁, u₂⟫_ℝ = pullbackBilinearForm J R P B x u₁ u₂ := by
  rw [pullbackRieszOp_def, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- Self-adjointness of `pullbackRieszOp` at every `x ∈ M.carrier`. -/
theorem isSelfAdjoint_pullbackRieszOp (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) :
    IsSelfAdjoint (pullbackRieszOp J R P B x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u₁ u₂
  change ⟪pullbackRieszOp J R P B x u₁, u₂⟫_ℝ = ⟪u₁, pullbackRieszOp J R P B x u₂⟫_ℝ
  rw [inner_pullbackRieszOp_left, real_inner_comm, inner_pullbackRieszOp_left]
  exact isSymm_pullbackBilinearForm J R P B hx u₁ u₂

/-- Right inner-product identity `⟪u₁, π_x u₂⟫ = b_x(u₁, u₂)` at `x ∈ M.carrier`. -/
theorem inner_pullbackRieszOp_right (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ M.carrier) (u₁ u₂ : E) :
    ⟪u₁, pullbackRieszOp J R P B x u₂⟫_ℝ = pullbackBilinearForm J R P B x u₁ u₂ := by
  rw [real_inner_comm, inner_pullbackRieszOp_left, isSymm_pullbackBilinearForm J R P B hx]

/-- On tangent vectors `u₁, u₂ ∈ M.tangentSpace x`, `P.proj x` acts as the identity, so
`⟪π_x u₁, u₂⟫ = ⟪grad J(x), Λ_x(ℓ_x(u₁, u₂))⟫`. -/
theorem inner_pullbackRieszOp_eq (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ M.carrier) {u₁ u₂ : E} (hu₁ : u₁ ∈ M.tangentSpace x)
    (hu₂ : u₂ ∈ M.tangentSpace x) :
    ⟪pullbackRieszOp J R P B x u₁, u₂⟫_ℝ =
      ⟪J.ambGrad x, ambientCorrectionOp P B x (R.tangentSecondOrderOp x u₁ u₂)⟫_ℝ := by
  rw [inner_pullbackRieszOp_left, pullbackBilinearForm_apply, P.proj_id x hx u₁ hu₁,
    P.proj_id x hx u₂ hu₂]

end BilinearRiesz

section DirectionalCurves

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The domain `{α : ℝ | α • v ∈ Metric.ball 0 r}` along a tangent ray is open in `ℝ`. -/
theorem isOpen_curveBall {M : EmbeddedHilbertSubmanifold E} (B : AffineConstraint E Y)
    (x : E) (v : feasibleTangent M B x) (r : ℝ) :
    IsOpen {α : ℝ | α • v ∈ Metric.ball (0 : feasibleTangent M B x) r} :=
  Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)

/-- Local `C^2` regularity of the retraction curve `c^B(α) = R_x(α v - P_x B^* δ(α v))` on the
open interval `{α | α • ⟨v, hv⟩ ∈ Metric.ball 0 r}`. -/
theorem contDiffOn_retractCurve_of_spec {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ M.carrier) {r : ℝ} {δ : E → Y}
    (hδ : ContDiffOn ℝ 2 (fun u : feasibleTangent M B x ↦ δ (u : E)) (Metric.ball 0 r))
    {v : E} (hv : v ∈ feasibleTangent M B x) :
    ContDiffOn ℝ 2
      (fun α : ℝ ↦ R.retract x (α • v - P.proj x (B.op.adjoint (δ (α • v)))))
      {α : ℝ | α • (⟨v, hv⟩ : feasibleTangent M B x) ∈ Metric.ball 0 r} := by
  let v₀ : feasibleTangent M B x := ⟨v, hv⟩
  let S : Set ℝ := {α : ℝ | α • v₀ ∈ Metric.ball 0 r}
  let L : Y →L[ℝ] E := (P.proj x).comp B.op.adjoint
  have hsmul : ContDiffOn ℝ 2 (fun α : ℝ ↦ α • v₀) S :=
    (contDiff_id.smul contDiff_const).contDiffOn
  have hη : ContDiffOn ℝ 2 (fun α : ℝ ↦ δ (α • v)) S :=
    hδ.comp hsmul fun _ hα ↦ hα
  have hξ : ContDiffOn ℝ 2 (fun α : ℝ ↦ α • v - L (δ (α • v))) S :=
    (contDiff_id.smul contDiff_const).contDiffOn.sub
      (L.contDiff.contDiffOn.comp hη fun _ _ ↦ Set.mem_univ _)
  exact (R.contDiff x hx).contDiffOn.comp hξ fun _ _ ↦ Set.mem_univ _

/-- Local `C^2` regularity of the scalar pullback curve `g(α) = J(c^B(α))` on the open interval
`{α | α • ⟨v, hv⟩ ∈ Metric.ball 0 r}`. -/
theorem contDiffOn_pullbackCurve_of_spec (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) {r : ℝ} {δ : E → Y}
    (hδ : ContDiffOn ℝ 2 (fun u : feasibleTangent M B x ↦ δ (u : E)) (Metric.ball 0 r))
    {v : E} (hv : v ∈ feasibleTangent M B x) :
    ContDiffOn ℝ 2
      (fun α : ℝ ↦ J.val (R.retract x (α • v - P.proj x (B.op.adjoint (δ (α • v))))))
      {α : ℝ | α • (⟨v, hv⟩ : feasibleTangent M B x) ∈ Metric.ball 0 r} :=
  J.contDiff.contDiffOn.comp (contDiffOn_retractCurve_of_spec R P B hx hδ hv)
    fun _ _ ↦ Set.mem_univ _

/-- First-order directional derivative identity `g'(α) = ⟪grad J(c^B(α)), (c^B)'(α)⟫` along any
`C^2` local retraction curve `c^B(α)`. -/
theorem deriv_pullbackCurve_of_spec (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) {r : ℝ} {δ : E → Y}
    (hδ : ContDiffOn ℝ 2 (fun u : feasibleTangent M B x ↦ δ (u : E)) (Metric.ball 0 r))
    {v : E} (hv : v ∈ feasibleTangent M B x) {α : ℝ}
    (hα : α • (⟨v, hv⟩ : feasibleTangent M B x) ∈ Metric.ball 0 r) :
    let cB : ℝ → E := fun s ↦ R.retract x (s • v - P.proj x (B.op.adjoint (δ (s • v))))
    deriv (fun s ↦ J.val (cB s)) α = ⟪J.ambGrad (cB α), deriv cB α⟫_ℝ := by
  intro cB
  have hcB_cdOn := contDiffOn_retractCurve_of_spec R P B hx hδ hv
  have hcB_cdAt : ContDiffAt ℝ 2 cB α :=
    hcB_cdOn.contDiffAt ((isOpen_curveBall B x ⟨v, hv⟩ r).mem_nhds hα)
  have hcB_diff : DifferentiableAt ℝ cB α := hcB_cdAt.differentiableAt (by decide)
  have hd : HasDerivAt (fun s ↦ J.val (cB s))
      ((InnerProductSpace.toDual ℝ E (J.ambGrad (cB α))) (deriv cB α)) α :=
    (J.hasGradientAt_val (cB α)).hasFDerivAt.comp_hasDerivAt α hcB_diff.hasDerivAt
  simpa only [InnerProductSpace.toDual_apply_apply] using hd.deriv

/-- Second-order directional derivative identity `(4.4)` (`eqn:second-order directional derivative
of JxB`):
`g''(α) = ⟪Hess J(c^B(α))[(c^B)'(α)], (c^B)'(α)⟫ + ⟪grad J(c^B(α)), (c^B)''(α)⟫`
along any `C^2` local retraction curve `c^B(α)`. -/
theorem iteratedDeriv_two_pullbackCurve_of_spec (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) {r : ℝ} {δ : E → Y}
    (hδ : ContDiffOn ℝ 2 (fun u : feasibleTangent M B x ↦ δ (u : E)) (Metric.ball 0 r))
    {v : E} (hv : v ∈ feasibleTangent M B x) {α : ℝ}
    (hα : α • (⟨v, hv⟩ : feasibleTangent M B x) ∈ Metric.ball 0 r) :
    let cB : ℝ → E := fun s ↦ R.retract x (s • v - P.proj x (B.op.adjoint (δ (s • v))))
    iteratedDeriv 2 (fun s ↦ J.val (cB s)) α =
      ⟪J.ambHess (cB α) (deriv cB α), deriv cB α⟫_ℝ +
        ⟪J.ambGrad (cB α), iteratedDeriv 2 cB α⟫_ℝ := by
  intro cB
  have hSopen : IsOpen {s : ℝ | s • (⟨v, hv⟩ : feasibleTangent M B x) ∈ Metric.ball 0 r} :=
    isOpen_curveBall B x ⟨v, hv⟩ r
  have hcB_cdOn := contDiffOn_retractCurve_of_spec R P B hx hδ hv
  have hcB_cdAt : ContDiffAt ℝ 2 cB α := hcB_cdOn.contDiffAt (hSopen.mem_nhds hα)
  have hcB_diff : DifferentiableAt ℝ cB α := hcB_cdAt.differentiableAt (by decide)
  have hderiv_ev : deriv (fun s ↦ J.val (cB s)) =ᶠ[𝓝 α]
      fun s ↦ ⟪J.ambGrad (cB s), deriv cB s⟫_ℝ := by
    filter_upwards [hSopen.mem_nhds hα] with s hs
    exact deriv_pullbackCurve_of_spec J R P B hx hδ hv hs
  have hgrad_d : HasDerivAt (fun s ↦ J.ambGrad (cB s)) (J.ambHess (cB α) (deriv cB α)) α :=
    (J.hasFDerivAt_ambGrad (cB α)).comp_hasDerivAt α hcB_diff.hasDerivAt
  have hcB2_diff : DifferentiableAt ℝ (deriv cB) α :=
    (hcB_cdAt.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hinner_d : HasDerivAt (fun s ↦ ⟪J.ambGrad (cB s), deriv cB s⟫_ℝ)
      (⟪J.ambGrad (cB α), deriv (deriv cB) α⟫_ℝ + ⟪J.ambHess (cB α) (deriv cB α), deriv cB α⟫_ℝ)
      α :=
    hgrad_d.inner ℝ hcB2_diff.hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hinner_d.deriv,
    ← iteratedDeriv_one (f := cB), ← iteratedDeriv_succ, add_comm]

end DirectionalCurves

section Theorem4_1

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Helper: directional derivative of `pullbackSub` along `α ↦ α • v` at `0` recovers
`⟪pullbackGrad J R P B x, v⟫`. -/
private theorem deriv_pullbackSub_ray_zero (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    deriv (fun α : ℝ ↦ pullbackSub J R P B x (α • v)) 0 =
      ⟪pullbackGrad J R P B x, v⟫_ℝ := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  have hdiff : DifferentiableAt ℝ (pullbackSub J R P B x) 0 :=
    (contDiffAt_pullbackSub_zero J R P B hx hL).differentiableAt (by decide)
  have hgrad : HasGradientAt (pullbackSub J R P B x) (pullbackGrad J R P B x) 0 := by
    rw [pullbackGrad_def]
    exact hdiff.hasGradientAt
  have hray : HasDerivAt (fun α : ℝ ↦ α • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hgrad' : HasGradientAt (pullbackSub J R P B x) (pullbackGrad J R P B x) ((0 : ℝ) • v) := by
    simpa only [zero_smul] using hgrad
  have hd := hgrad'.hasFDerivAt.comp_hasDerivAt 0 hray
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd.deriv

/-- Helper: second directional derivative of `pullbackSub` along `α ↦ α • v` at `0` recovers
`⟪pullbackHessOp J R P B x v, v⟫`. -/
private theorem iteratedDeriv_two_pullbackSub_ray_zero (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    iteratedDeriv 2 (fun α : ℝ ↦ pullbackSub J R P B x (α • v)) 0 =
      ⟪pullbackHessOp J R P B x v, v⟫_ℝ := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  have hcdOn := contDiffOn_pullbackSub J R P B hx hL
  have hrpos : 0 < implicitRadius R P B x := implicitRadius_pos R P B hx hL
  have hSopen : IsOpen {α : ℝ | α • v ∈ Metric.ball (0 : feasibleTangent M B x)
      (implicitRadius R P B x)} :=
    isOpen_curveBall B x v (implicitRadius R P B x)
  have h0S : (0 : ℝ) ∈ {α : ℝ | α • v ∈ Metric.ball (0 : feasibleTangent M B x)
      (implicitRadius R P B x)} := by
    simpa only [Set.mem_ofPred_eq, zero_smul] using Metric.mem_ball_self hrpos
  have hderiv_ev : deriv (fun α : ℝ ↦ pullbackSub J R P B x (α • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun α : ℝ ↦ ⟪gradient (pullbackSub J R P B x) (α • v), v⟫_ℝ := by
    filter_upwards [hSopen.mem_nhds h0S] with α hα
    have hcd_α : ContDiffAt ℝ 2 (pullbackSub J R P B x) (α • v) :=
      hcdOn.contDiffAt (Metric.isOpen_ball.mem_nhds hα)
    have hdiff_α : DifferentiableAt ℝ (pullbackSub J R P B x) (α • v) :=
      hcd_α.differentiableAt (by decide)
    have hray : HasDerivAt (fun s : ℝ ↦ s • v) v α := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id α).smul_const v
    have hd := hdiff_α.hasGradientAt.hasFDerivAt.comp_hasDerivAt α hray
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hd.deriv
  have hcd0 : ContDiffAt ℝ 2 (pullbackSub J R P B x) 0 :=
    contDiffAt_pullbackSub_zero J R P B hx hL
  have hgrad_diff : DifferentiableAt ℝ (gradient (pullbackSub J R P B x)) 0 :=
    Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      ((hcd0.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  have hhess_at : HasFDerivAt (gradient (pullbackSub J R P B x))
      (pullbackHessOp J R P B x) ((0 : ℝ) • v) := by
    rw [zero_smul, pullbackHessOp_def]
    exact hgrad_diff.hasFDerivAt
  have hray0 : HasDerivAt (fun α : ℝ ↦ α • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hinner_d := (hhess_at.comp_hasDerivAt 0 hray0).inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hinner_eq : deriv (fun α : ℝ ↦ ⟪gradient (pullbackSub J R P B x) (α • v), v⟫_ℝ) 0 =
      ⟪pullbackHessOp J R P B x v, v⟫_ℝ := by
    simpa only [Function.comp_def, inner_zero_right, zero_add] using hinner_d.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hinner_eq]

/-- Theorem 4.1 (`thm: taylor`), part (1), weak ambient gradient identity `(4.2)`:
`⟪grad J_x^B(0), v⟫_x = ⟪grad J(x), v⟫_E` for every `v ∈ T_x M^B`. -/
theorem inner_pullbackGrad_eq_ambGrad (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible)
    (v : feasibleTangent M B x) :
    ⟪pullbackGrad J R P B x, v⟫_ℝ = ⟪J.ambGrad x, (v : E)⟫_ℝ := by
  have hspec := implicitCorrection_spec R P B hx hL
  have hrpos : 0 < implicitRadius R P B x := implicitRadius_pos R P B hx hL
  have h0 : (0 : ℝ) • v ∈ Metric.ball (0 : feasibleTangent M B x) (implicitRadius R P B x) := by
    simpa only [zero_smul] using Metric.mem_ball_self hrpos
  have h1 := deriv_pullbackCurve_of_spec J R P B hx.1 hspec.1 v.2 h0
  have h2 := feasibleRetract_second_deriv R P B hx hL v.2
  simp only [feasibleRetract_def] at h2
  have hcurve_eq :
      (fun α : ℝ ↦ J.val (R.retract x (α • (v : E) -
          P.proj x (B.op.adjoint (implicitCorrection R P B x (α • (v : E))))))) =
        fun α : ℝ ↦ pullbackSub J R P B x (α • v) := by
    ext α
    simp only [pullbackSub_apply, pullbackObj_def, feasibleRetract_def, Submodule.coe_smul]
  dsimp only at h1
  rw [hcurve_eq, deriv_pullbackSub_ray_zero J R P B hx hL v, h2.2.1, h2.2.2.1] at h1
  exact h1

/-- Theorem 4.1 (`thm: taylor`), part (1): the intrinsic pullback gradient `grad J_x^B(0)`
coincides with the ambient-induced Riemannian gradient `grad J^B(x)` in `E`. -/
theorem pullbackGrad_coe_eq_riemannianGrad (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) :
    (pullbackGrad J R P B x : E) = riemannianGrad J M B x := by
  let gR : feasibleTangent M B x := ⟨riemannianGrad J M B x, riemannianGrad_mem hx.1⟩
  let diff : feasibleTangent M B x := pullbackGrad J R P B x - gR
  have hzero : ⟪(diff : E), (diff : E)⟫_ℝ = 0 := by
    change ⟪(pullbackGrad J R P B x : E) - riemannianGrad J M B x, (diff : E)⟫_ℝ = 0
    have hcoe : ⟪pullbackGrad J R P B x, diff⟫_ℝ = ⟪(pullbackGrad J R P B x : E), (diff : E)⟫_ℝ :=
      rfl
    rw [inner_sub_left, ← hcoe, inner_pullbackGrad_eq_ambGrad J R P B hx hL diff,
      inner_riemannianGrad_eq diff.2, ← J.ambGrad_def, sub_self]
  have hdiff0 : (diff : E) = 0 := inner_self_eq_zero.mp hzero
  exact sub_eq_zero.mp hdiff0

/-- Theorem 4.1 (`thm: taylor`), part (1), full chain `(4.2)`:
`⟪grad J^B(x), v⟫_E = ⟪grad J_x^B(0), v⟫_x` for every `v ∈ T_x M^B`. -/
theorem inner_riemannianGrad_eq_pullbackGrad (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ⟪riemannianGrad J M B x, (v : E)⟫_ℝ = ⟪pullbackGrad J R P B x, v⟫_ℝ := by
  rw [← pullbackGrad_coe_eq_riemannianGrad J R P B hx hL]
  rfl

/-- Theorem 4.1 (`thm: taylor`), part (2): the pullback Hessian `Hess J_x^B(0)` is symmetric
on `T_x M^B`. -/
theorem isSymmetric_pullbackHessOp (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    (pullbackHessOp J R P B x : feasibleTangent M B x →ₗ[ℝ] feasibleTangent M B x).IsSymmetric := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  rw [pullbackHessOp_def, ← Optimization.gradHessian_def]
  exact Optimization.isSymmetric_gradHessian (contDiffAt_pullbackSub_zero J R P B hx hL) le_rfl

/-- Theorem 4.1 (`thm: taylor`), part (2): the pullback Hessian `Hess J_x^B(0)` is self-adjoint
on `T_x M^B`. -/
theorem isSelfAdjoint_pullbackHessOp (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
    IsSelfAdjoint (pullbackHessOp J R P B x) := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact isSymmetric_pullbackHessOp J R P B hx hL

/-- Diagonal quadratic-form identity for `pullbackHessOp`:
`⟪Hess J_x^B(0)[v], v⟫_x = ⟪(Hess J(x) + π_x) v, v⟫_E` for all `v ∈ T_x M^B`. -/
private theorem inner_pullbackHessOp_self (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ⟪pullbackHessOp J R P B x v, v⟫_ℝ =
      ⟪(J.ambHess x + pullbackRieszOp J R P B x) (v : E), (v : E)⟫_ℝ := by
  have hspec := implicitCorrection_spec R P B hx hL
  have hrpos : 0 < implicitRadius R P B x := implicitRadius_pos R P B hx hL
  have h0 : (0 : ℝ) • v ∈ Metric.ball (0 : feasibleTangent M B x) (implicitRadius R P B x) := by
    simpa only [zero_smul] using Metric.mem_ball_self hrpos
  have h1 := iteratedDeriv_two_pullbackCurve_of_spec J R P B hx.1 hspec.1 v.2 h0
  have h2 := feasibleRetract_second_deriv R P B hx hL v.2
  have hcurve_eq :
      (fun α : ℝ ↦ J.val (R.retract x (α • (v : E) -
          P.proj x (B.op.adjoint (implicitCorrection R P B x (α • (v : E))))))) =
        fun α : ℝ ↦ pullbackSub J R P B x (α • v) := by
    ext α
    simp only [pullbackSub_apply, pullbackObj_def, feasibleRetract_def, Submodule.coe_smul]
  dsimp only at h1
  rw [hcurve_eq, iteratedDeriv_two_pullbackSub_ray_zero J R P B hx hL v] at h1
  have hcB0 : feasibleRetract R P B x ((0 : ℝ) • (v : E)) = x := h2.2.1
  have hcB1 : deriv (fun α : ℝ ↦ feasibleRetract R P B x (α • (v : E))) 0 = (v : E) := h2.2.2.1
  have hcB2 : iteratedDeriv 2 (fun α : ℝ ↦ feasibleRetract R P B x (α • (v : E))) 0 =
      ambientCorrectionOp P B x (R.tangentSecondOrderOp x (v : E) (v : E)) := h2.2.2.2.1
  change _ = ⟪J.ambHess (feasibleRetract R P B x ((0 : ℝ) • (v : E)))
      (deriv (fun α : ℝ ↦ feasibleRetract R P B x (α • (v : E))) 0),
      deriv (fun α : ℝ ↦ feasibleRetract R P B x (α • (v : E))) 0⟫_ℝ +
    ⟪J.ambGrad (feasibleRetract R P B x ((0 : ℝ) • (v : E))),
      iteratedDeriv 2 (fun α : ℝ ↦ feasibleRetract R P B x (α • (v : E))) 0⟫_ℝ at h1
  rw [hcB0, hcB1, hcB2] at h1
  have hvM : (v : E) ∈ M.tangentSpace x := feasibleTangent_le_tangentSpace M B x v.2
  rw [← inner_pullbackRieszOp_eq J R P B hx.1 hvM hvM] at h1
  simpa only [add_apply, inner_add_left] using h1

/-- Theorem 4.1 (`thm: taylor`), part (2), equation `(4.3)` (`eqn:second-order direvative of
JxB`): for all `v, u ∈ T_x M^B`,
`⟪Hess J_x^B(0)[v], u⟫_x = ⟪(Hess J(x) + π_x) v, u⟫_E`. -/
theorem inner_pullbackHessOp_eq (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible)
    (v u : feasibleTangent M B x) :
    ⟪pullbackHessOp J R P B x v, u⟫_ℝ =
      ⟪(J.ambHess x + pullbackRieszOp J R P B x) (v : E), (u : E)⟫_ℝ := by
  let H₁ := pullbackHessOp J R P B x
  let H₂ := J.ambHess x + pullbackRieszOp J R P B x
  have hsym₁_raw := isSymmetric_pullbackHessOp J R P B hx hL
  have hSA₂ : IsSelfAdjoint H₂ :=
    (J.isSelfAdjoint_ambHess x).add (isSelfAdjoint_pullbackRieszOp J R P B hx.1)
  have hsym₁ : ⟪H₁ u, v⟫_ℝ = ⟪H₁ v, u⟫_ℝ := by
    have h := hsym₁_raw u v
    simp only [ContinuousLinearMap.coe_coe] at h
    exact h.trans (real_inner_comm (H₁ v) u)
  have hsym₂ : ⟪H₂ (u : E), (v : E)⟫_ℝ = ⟪H₂ (v : E), (u : E)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hSA₂.adjoint_eq, real_inner_comm]
  have hpol₁ : 2 * ⟪H₁ v, u⟫_ℝ = ⟪H₁ (v + u), v + u⟫_ℝ - ⟪H₁ v, v⟫_ℝ - ⟪H₁ u, u⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right, hsym₁]
    ring
  have hpol₂ : 2 * ⟪H₂ (v : E), (u : E)⟫_ℝ =
      ⟪H₂ ((v + u : feasibleTangent M B x) : E), ((v + u : feasibleTangent M B x) : E)⟫_ℝ -
        ⟪H₂ (v : E), (v : E)⟫_ℝ - ⟪H₂ (u : E), (u : E)⟫_ℝ := by
    simp only [Submodule.coe_add, map_add, inner_add_left, inner_add_right, hsym₂]
    ring
  have hdiag_vu := inner_pullbackHessOp_self J R P B hx hL (v + u)
  have hdiag_v := inner_pullbackHessOp_self J R P B hx hL v
  have hdiag_u := inner_pullbackHessOp_self J R P B hx hL u
  linarith

private theorem continuousAt_gradHessian_pullbackSub (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {w : feasibleTangent M B x}
    (hw : w ∈ Metric.ball (0 : feasibleTangent M B x) (implicitRadius R P B x)) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
    ContinuousAt (Optimization.gradHessian (pullbackSub J R P B x)) w := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  have hcd_w : ContDiffAt ℝ 2 (pullbackSub J R P B x) w :=
    (contDiffOn_pullbackSub J R P B hx hL).contDiffAt (Metric.isOpen_ball.mem_nhds hw)
  let e : StrongDual ℝ (feasibleTangent M B x) →L[ℝ] feasibleTangent M B x :=
    (InnerProductSpace.toDual ℝ (feasibleTangent M B x)).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_cd : ContDiffAt ℝ 1 (gradient (pullbackSub J R P B x)) w := by
    have hcomp : gradient (pullbackSub J R P B x) = e ∘ fderiv ℝ (pullbackSub J R P B x) := rfl
    rw [hcomp]
    exact e.contDiff.contDiffAt.comp w (hcd_w.fderiv_right (m := 1) (by decide))
  have hf_cont : ContinuousAt (fderiv ℝ (gradient (pullbackSub J R P B x))) w :=
    (hgrad_cd.fderiv_right (m := 0) (by decide)).continuousAt
  have hgh : fderiv ℝ (gradient (pullbackSub J R P B x)) =
      Optimization.gradHessian (pullbackSub J R P B x) :=
    funext fun z ↦ (Optimization.gradHessian_def _ z).symm
  rwa [hgh] at hf_cont

/-- Theorem 4.1 (`thm: taylor`), part (3), intrinsic form:
`J_x^B(v) = J(x) + ⟪grad J^B(x), v⟫_E + (1 / 2) ⟪Hess J_x^B(0)[v], v⟫_x + o(‖v‖^2)`. -/
theorem pullbackSub_taylor_isLittleO (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) :
    (fun v : feasibleTangent M B x ↦
      pullbackObj J R P B x (v : E) -
        (J.val x + ⟪riemannianGrad J M B x, (v : E)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x v, v⟫_ℝ)) =o[𝓝 0]
      fun v ↦ ‖v‖ ^ 2 := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  let r : ℝ := implicitRadius R P B x
  have hrpos : 0 < r := implicitRadius_pos R P B hx hL
  let Ω : Set (feasibleTangent M B x) := Metric.ball 0 r
  let L : feasibleTangent M B x → ℝ := pullbackSub J R P B x
  have hcdOn : ContDiffOn ℝ 2 L Ω := contDiffOn_pullbackSub J R P B hx hL
  have hH_contOn : ContinuousOn (Optimization.gradHessian L) Ω := fun w hw ↦
    (continuousAt_gradHessian_pullbackSub J R P B hx hL hw).continuousWithinAt
  have hH_cont0 : ContinuousAt (Optimization.gradHessian L) 0 :=
    continuousAt_gradHessian_pullbackSub J R P B hx hL (Metric.mem_ball_self hrpos)
  have htend : Tendsto
      (fun v : feasibleTangent M B x ↦ (1 / 2 : ℝ) * Optimization.segmentOscillation
        (Optimization.gradHessian L) 0 v)
      (𝓝 0) (𝓝 0) := by
    have hosc := Optimization.tendsto_segmentOscillation_zero
      (l := 𝓝 (0 : feasibleTangent M B x)) hH_cont0 tendsto_const_nhds tendsto_id
    simpa only [mul_zero, id_eq] using tendsto_const_nhds.mul hosc
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hball_ev : ∀ᶠ v in 𝓝 (0 : feasibleTangent M B x), v ∈ Ω :=
    Metric.ball_mem_nhds 0 hrpos
  have hosc_ev : ∀ᶠ v in 𝓝 (0 : feasibleTangent M B x),
      (1 / 2 : ℝ) * Optimization.segmentOscillation (Optimization.gradHessian L) 0 v ≤ c :=
    htend.eventually (Metric.ball_mem_nhds 0 hc) |>.mono fun v hv ↦ by
      rw [Real.dist_eq, sub_zero] at hv
      exact (le_abs_self _).trans hv.le
  filter_upwards [hball_ev, hosc_ev] with v hvΩ hvosc
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 + τ • v ∈ Ω := fun τ hτ ↦ by
    rw [zero_add]
    have hmem : τ • v ∈ Metric.ball (0 : feasibleTangent M B x) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
      rw [Metric.mem_ball, dist_zero_right] at hvΩ
      exact (mul_le_of_le_one_left (norm_nonneg v) hτ.2).trans_lt hvΩ
    exact hmem
  have hL_diff : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (0 + τ • v) := fun τ hτ ↦
    (hcdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg τ hτ))).differentiableAt (by decide)
  have hgrad_diff : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (0 + τ • v) :=
    fun τ hτ ↦ Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      (((hcdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg τ hτ))).fderiv_right (m := 1)
        (by decide)).differentiableAt (by decide))
  have hbound := Optimization.abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation
    (convex_ball 0 r) (Metric.mem_ball_self hrpos) (by simpa only [zero_add] using hvΩ)
    hH_contOn hL_diff hgrad_diff
  have hq : Optimization.quadraticModel (L 0) (∇ L 0) (Optimization.gradHessian L 0) 0 (0 + v) =
      J.val x + ⟪riemannianGrad J M B x, (v : E)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x v, v⟫_ℝ := by
    rw [Optimization.quadraticModel_def, add_sub_cancel_left]
    have hL0 : L 0 = J.val x := pullbackSub_zero J R P B hx hL
    have hg0 : ∇ L 0 = pullbackGrad J R P B x := (pullbackGrad_def J R P B x).symm
    have hH0 : Optimization.gradHessian L 0 = pullbackHessOp J R P B x := by
      dsimp only [L]
      rw [Optimization.gradHessian_def, pullbackHessOp_def, pullbackSub_def]
    rw [hL0, hg0, hH0, ← inner_riemannianGrad_eq_pullbackGrad J R P B hx hL v,
      real_inner_comm v (pullbackHessOp J R P B x v)]
  rw [zero_add] at hq hbound
  rw [hq] at hbound
  have hnorm_sq : ‖‖v‖ ^ 2‖ = ‖v‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg ‖v‖)
  calc
    ‖pullbackObj J R P B x (v : E) -
        (J.val x + ⟪riemannianGrad J M B x, (v : E)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x v, v⟫_ℝ)‖
      = |L v - (J.val x + ⟪riemannianGrad J M B x, (v : E)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x v, v⟫_ℝ)| := rfl
    _ ≤ (1 / 2 : ℝ) * Optimization.segmentOscillation (Optimization.gradHessian L) 0 v *
          ‖v‖ ^ 2 := hbound
    _ ≤ c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hvosc (sq_nonneg ‖v‖)
    _ = c * ‖‖v‖ ^ 2‖ := by rw [hnorm_sq]

/-- Theorem 4.1 (`thm: taylor`), part (3), ambient form:
`J_x^B(v) = J(x) + ⟪grad J(x), v⟫_E + (1 / 2) ⟪(Hess J(x) + π_x) v, v⟫_E + o(‖v‖^2)`. -/
theorem pullbackSub_taylor_isLittleO_ambient (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) :
    (fun v : feasibleTangent M B x ↦
      pullbackObj J R P B x (v : E) -
        (J.val x + ⟪J.ambGrad x, (v : E)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(J.ambHess x + pullbackRieszOp J R P B x) (v : E), (v : E)⟫_ℝ)) =o[𝓝 0]
      fun v ↦ ‖v‖ ^ 2 := by
  refine (pullbackSub_taylor_isLittleO J R P B hx hL).congr' ?_ EventuallyEq.rfl
  filter_upwards with v
  rw [inner_riemannianGrad_eq_pullbackGrad J R P B hx hL v,
    inner_pullbackGrad_eq_ambGrad J R P B hx hL v,
    inner_pullbackHessOp_eq J R P B hx hL v v]

end Theorem4_1

end Papers.arxiv_2607_10861
