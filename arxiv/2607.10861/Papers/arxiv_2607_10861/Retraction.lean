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

public import Papers.arxiv_2607_10861.Operators
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Implicit Local Retraction and Feasible Tangent Projection

Formalization of Sections 3.2 and 3.3 of Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue,
*Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*
(`arXiv:2607.10861`, `Part_I_Final.tex`):

1. Implicit `C^2` local retraction `R_x^B(v) = R_x(v - P_x B^* δ_x(v))` (Lemma 3.1) and its
   first- and second-order directional derivatives `(c^B)''(0) = Λ_x(ℓ_x(v, v))` (Theorem 3.1).
2. Feasible tangent projection `P_x^B = P_x - P_x B^* L_x⁻¹ B P_x`, range inclusion,
   idempotence, and orthogonal self-adjointness when `P_x` is orthogonal (Proposition 3.2).

## Main declarations

- **Implicit retraction and derivatives (§3.2)**:
  - `Papers.arxiv_2607_10861.exists_implicitCorrection`
  - `Papers.arxiv_2607_10861.implicitRadius`
  - `Papers.arxiv_2607_10861.implicitCorrection`
  - `Papers.arxiv_2607_10861.feasibleRetract`
  - `Papers.arxiv_2607_10861.implicitRadius_pos`
  - `Papers.arxiv_2607_10861.implicitCorrection_spec`
  - `Papers.arxiv_2607_10861.feasibleRetract_second_deriv_of_spec`
  - `Papers.arxiv_2607_10861.feasibleRetract_second_deriv`
- **Feasible tangent projection (§3.3)**:
  - `Papers.arxiv_2607_10861.feasibleProj_mem`
  - `Papers.arxiv_2607_10861.feasibleProj_id`
  - `Papers.arxiv_2607_10861.feasibleProj_comp_feasibleProj`
  - `Papers.arxiv_2607_10861.feasibleProj_apply_feasibleProj`
  - `Papers.arxiv_2607_10861.isSelfAdjoint_feasibleProj`
  - `Papers.arxiv_2607_10861.feasibleProj_eq_starProjection`

## Source correspondence

- Lemma 3.1 (`lem:construction of retraction`): `exists_implicitCorrection`,
  `implicitRadius`, `implicitCorrection`, `implicitRadius_pos`, `implicitCorrection_spec`.
- Theorem 3.1 (`thm:retraction second-order derivative`):
  `feasibleRetract`, `feasibleRetract_second_deriv_of_spec`, `feasibleRetract_second_deriv`.
- Proposition 3.2 (`prop:projection to TxMb`): `feasibleProj_mem`, `feasibleProj_id`,
  `feasibleProj_comp_feasibleProj`, `feasibleProj_apply_feasibleProj`,
  `isSelfAdjoint_feasibleProj`, `feasibleProj_eq_starProjection`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace ContDiff

section Retraction

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Smooth constraint equation `F_x(v, δ) = B R_x(v - P_x B^* δ)` used in Lemma 3.1. -/
private noncomputable def constraintEq {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : (feasibleTangent M B x × Y) → Y :=
  fun p ↦ B.op (R.retract x ((p.1 : E) - P.proj x (B.op.adjoint p.2)))

private theorem contDiff_constraintEq {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hxM : x ∈ M.carrier) : ContDiff ℝ 2 (constraintEq R P B x) := by
  let L₁ : (feasibleTangent M B x × Y) →L[ℝ] E :=
    (feasibleTangent M B x).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) -
      (P.proj x).comp (B.op.adjoint.comp (ContinuousLinearMap.snd ℝ _ _))
  have hfun : constraintEq R P B x = B.op ∘ (R.retract x) ∘ L₁ := by
    ext ⟨v, δ⟩
    simp [constraintEq, L₁]
  rw [hfun]
  exact B.op.contDiff.comp ((R.contDiff x hxM).comp L₁.contDiff)

private theorem hasFDerivAt_constraintEq_zero {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hxM : x ∈ M.carrier) :
    HasFDerivAt (constraintEq R P B x)
      (B.op.comp ((fderiv ℝ (R.retract x) 0).comp
        ((feasibleTangent M B x).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) -
          (P.proj x).comp (B.op.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))))
      (0, 0) := by
  let L₁ : (feasibleTangent M B x × Y) →L[ℝ] E :=
    (feasibleTangent M B x).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) -
      (P.proj x).comp (B.op.adjoint.comp (ContinuousLinearMap.snd ℝ _ _))
  have hfun : constraintEq R P B x = fun p ↦ B.op (R.retract x (L₁ p)) := by
    ext ⟨v, δ⟩
    simp [constraintEq, L₁]
  rw [hfun]
  have hR0 : HasFDerivAt (R.retract x) (fderiv ℝ (R.retract x) 0) (L₁ (0, 0)) := by
    rw [show L₁ (0, 0) = 0 from map_zero L₁]
    exact (R.differentiable hxM 0).hasFDerivAt
  exact B.op.hasFDerivAt.comp (0, 0) (hR0.comp (0, 0) L₁.hasFDerivAt)

private theorem fderiv_constraintEq_zero_comp_inr {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hxM : x ∈ M.carrier) :
    (fderiv ℝ (constraintEq R P B x) (0, 0)) ∘L
        ContinuousLinearMap.inr ℝ (feasibleTangent M B x) Y =
      -(couplingOp P B x) := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hxM
  rw [(hasFDerivAt_constraintEq_zero R P B hxM).fderiv]
  ext δ
  change B.op ((fderiv ℝ (R.retract x) 0) ((0 : E) - P.proj x (B.op.adjoint δ))) =
    -B.op (P.proj x (B.op.adjoint δ))
  have hv : P.proj x (B.op.adjoint δ) ∈ M.tangentSpace x := P.proj_mem x hxM _
  rw [zero_sub, map_neg, R.fderiv_retract_zero x hxM _ hv, map_neg]

/-- Lemma 3.1 (`lem:construction of retraction`): for any `x ∈ feasibleSet M B` where `L_x` is
invertible, there exist `r_x > 0` and a `C^2` mapping `δ_x : E → Y` (with `ContDiffOn ℝ 2` on
the ball of radius `r_x` in `feasibleTangent M B x`) satisfying `δ_x 0 = 0` and
`R_x(v - P_x B^* δ_x(v)) ∈ feasibleSet M B` for all `v ∈ feasibleTangent M B x` with
`‖v‖ < r_x`. -/
theorem exists_implicitCorrection {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    ∃ r_x > 0, ∃ δ_x : E → Y,
      ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ δ_x (v : E)) (Metric.ball 0 r_x) ∧
      δ_x 0 = 0 ∧
      ∀ v ∈ feasibleTangent M B x, ‖v‖ < r_x →
        B.op (R.retract x (v - P.proj x (B.op.adjoint (δ_x v)))) = B.rhs ∧
        R.retract x (v - P.proj x (B.op.adjoint (δ_x v))) ∈ feasibleSet M B := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  have hF : ContDiffOn ℝ 2 (constraintEq R P B x) Set.univ :=
    (contDiff_constraintEq R P B hx.1).contDiffOn
  have hinv_neg : (-(couplingOp P B x)).IsInvertible := by
    obtain ⟨e, he⟩ := hL
    refine ⟨ContinuousLinearEquiv.equivOfInverse (-(e : Y →L[ℝ] Y)) (-(e.symm : Y →L[ℝ] Y))
      (fun y ↦ by simp) (fun y ↦ by simp), ?_⟩
    rw [ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse, he]
  have hi : (fderiv ℝ (constraintEq R P B x) (0, 0) ∘L
      ContinuousLinearMap.inr ℝ (feasibleTangent M B x) Y).IsInvertible := by
    rw [fderiv_constraintEq_zero_comp_inr R P B hx.1]
    exact hinv_neg
  obtain ⟨U, hUopen, h0U, hcdU⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hF isOpen_univ (Set.mem_univ (0, 0))
      (by decide) hi
  let ψ : feasibleTangent M B x → Y :=
    ((hF.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (0, 0)))).implicitFunction
      (by decide) hi)
  have hψ_self : ψ 0 = 0 :=
    ContDiffAt.implicitFunction_apply_self
      (hF.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (0, 0)))) (by decide) hi
  have hψ_ev : ∀ᶠ v in 𝓝 (0 : feasibleTangent M B x),
      constraintEq R P B x (v, ψ v) = constraintEq R P B x (0, 0) :=
    ContDiffAt.eventually_apply_implicitFunction
      (hF.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (0, 0)))) (by decide) hi
  have hnhds : U ∩ {v | constraintEq R P B x (v, ψ v) = constraintEq R P B x (0, 0)} ∈
      𝓝 (0 : feasibleTangent M B x) :=
    Filter.inter_mem (hUopen.mem_nhds h0U) hψ_ev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let pr : E →L[ℝ] feasibleTangent M B x :=
    { toLinearMap :=
        { toFun := fun v ↦ ⟨(feasibleTangent M B x).topologicalClosure.starProjection v,
            (topologicalClosure_feasibleTangent B hx.1).le (Submodule.starProjection_apply_mem _ v)⟩
          map_add' := fun u v ↦ Subtype.ext (map_add _ u v)
          map_smul' := fun c u ↦ Subtype.ext (map_smul _ c u) }
      cont :=
        (feasibleTangent M B x).topologicalClosure.starProjection.continuous.subtype_mk _ }
  let δ : E → Y := fun v ↦ ψ (pr v)
  have hδ_eq : ∀ v : feasibleTangent M B x, δ (v : E) = ψ v := by
    intro v
    simp only [δ]
    congr 1
    apply Subtype.ext
    change (feasibleTangent M B x).topologicalClosure.starProjection (v : E) = v
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ v.2)
  refine ⟨r, hr, δ, ?_, ?_, ?_⟩
  · exact hcdU.mono (fun v hv ↦ (hball hv).1) |>.congr fun v _ ↦ hδ_eq v
  · rw [show (0 : E) = ((0 : feasibleTangent M B x) : E) from rfl, hδ_eq 0, hψ_self]
  · intro v hv hvn
    have hmem : (⟨v, hv⟩ : feasibleTangent M B x) ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, dist_zero_right] using hvn
    have heq := (hball hmem).2
    rw [hδ_eq ⟨v, hv⟩]
    have hbase : constraintEq R P B x (0, 0) = B.rhs := by
      simpa [constraintEq, R.retract_zero x hx.1] using hx.2
    change B.op (R.retract x (v - P.proj x (B.op.adjoint (ψ ⟨v, hv⟩)))) =
        constraintEq R P B x (0, 0) at heq
    rw [hbase] at heq
    refine ⟨heq, ?_, heq⟩
    exact R.retract_mem x hx.1 _
      (Submodule.sub_mem _ (feasibleTangent_le_tangentSpace M B x hv) (P.proj_mem x hx.1 _))

/-- Canonical local retraction radius `r_x > 0` produced by Lemma 3.1 at `x ∈ feasibleSet M B`
when `L_x` is invertible. -/
noncomputable def implicitRadius {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : ℝ := by
  classical
  exact if h : x ∈ feasibleSet M B ∧ (couplingOp P B x).IsInvertible then
    (exists_implicitCorrection R P B h.1 h.2).choose
  else 1

/-- Canonical `C^2` implicit correction `δ_x : E → Y` produced by Lemma 3.1 at
`x ∈ feasibleSet M B` when `L_x` is invertible. -/
noncomputable def implicitCorrection {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : E → Y := by
  classical
  exact fun v ↦
    if h : x ∈ feasibleSet M B ∧ (couplingOp P B x).IsInvertible then
      (exists_implicitCorrection R P B h.1 h.2).choose_spec.2.choose v
    else 0

/-- Implicit local retraction `R_x^B(v) = R_x(v - P_x B^* δ_x(v))` defined in `(3.12)`. -/
noncomputable def feasibleRetract {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x v : E) : E :=
  R.retract x (v - P.proj x (B.op.adjoint (implicitCorrection R P B x v)))

/-- Defining formula for `feasibleRetract`. -/
theorem feasibleRetract_def {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x v : E) :
    feasibleRetract R P B x v =
      R.retract x (v - P.proj x (B.op.adjoint (implicitCorrection R P B x v))) :=
  rfl

/-- Positivity of `implicitRadius` at every feasible point where `L_x` is invertible. -/
theorem implicitRadius_pos {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    0 < implicitRadius R P B x := by
  classical
  unfold implicitRadius
  split_ifs with h
  · exact (exists_implicitCorrection R P B h.1 h.2).choose_spec.1
  · exact absurd ⟨hx, hL⟩ h

/-- Regularity, origin value, and constraint satisfaction of `implicitCorrection` on
`V_x^B(r_x)`. -/
theorem implicitCorrection_spec {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible) :
    ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ implicitCorrection R P B x (v : E))
        (Metric.ball 0 (implicitRadius R P B x)) ∧
      implicitCorrection R P B x 0 = 0 ∧
      ∀ v ∈ feasibleTangent M B x, ‖v‖ < implicitRadius R P B x →
        B.op (feasibleRetract R P B x v) = B.rhs ∧
        feasibleRetract R P B x v ∈ feasibleSet M B := by
  classical
  have hspec := (exists_implicitCorrection R P B hx hL).choose_spec.2.choose_spec
  have hrad : implicitRadius R P B x = (exists_implicitCorrection R P B hx hL).choose := by
    simp [implicitRadius, And.intro hx hL]
  have hfun : ∀ u, implicitCorrection R P B x u =
      (exists_implicitCorrection R P B hx hL).choose_spec.2.choose u := fun u ↦ by
    simp [implicitCorrection, And.intro hx hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrad]
    exact hspec.1.congr fun v _ ↦ hfun v
  · rw [hfun 0]
    exact hspec.2.1
  · intro v hv hvn
    rw [feasibleRetract_def, hfun v]
    rw [hrad] at hvn
    exact hspec.2.2 v hv hvn

/-- Theorem 3.1 (`thm:retraction second-order derivative`), specification-generic form:
for any `C^2` local implicit correction `δ` on `V_x^B(r)` (`0 < r`) with `δ 0 = 0` and
`B (R_x(v - P_x B^* δ(v))) = c`, the induced curve `c^B(α) = R_x(α v - P_x B^* δ(α v))` satisfies
feasibility on `V_x^B(r)`, `c^B(0) = x`, `(c^B)'(0) = v`, and
`(c^B)''(0) = Λ_x(ℓ_x(v, v))` (`ambientCorrectionOp P B x (R.tangentSecondOrderOp x v v)`). -/
theorem feasibleRetract_second_deriv_of_spec {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible)
    {r : ℝ} (hr : 0 < r) {δ : E → Y}
    (hδ_cd : ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ δ (v : E)) (Metric.ball 0 r))
    (hδ_zero : δ 0 = 0)
    (hδ_eq : ∀ v ∈ feasibleTangent M B x, ‖v‖ < r →
      B.op (R.retract x (v - P.proj x (B.op.adjoint (δ v)))) = B.rhs)
    {v : E} (hv : v ∈ feasibleTangent M B x) :
    (∀ u ∈ feasibleTangent M B x, ‖u‖ < r →
      R.retract x (u - P.proj x (B.op.adjoint (δ u))) ∈ feasibleSet M B) ∧
    (let cB : ℝ → E := fun α ↦ R.retract x (α • v - P.proj x (B.op.adjoint (δ (α • v))))
     cB 0 = x ∧
     deriv cB 0 = v ∧
     iteratedDeriv 2 cB 0 = ambientCorrectionOp P B x (R.tangentSecondOrderOp x v v) ∧
     iteratedDeriv 2 cB 0 =
       ambientCorrectionOp P B x (iteratedDeriv 2 (fun α : ℝ ↦ R.retract x (α • v)) 0)) := by
  refine ⟨fun u hu hun ↦ ⟨R.retract_mem x hx.1 _
    (Submodule.sub_mem _ (feasibleTangent_le_tangentSpace M B x hu) (P.proj_mem x hx.1 _)),
    hδ_eq u hu hun⟩, ?_⟩
  let v₀ : feasibleTangent M B x := ⟨v, hv⟩
  let L : Y →L[ℝ] E := (P.proj x).comp B.op.adjoint
  let η : ℝ → Y := fun α ↦ δ ((α • v₀ : feasibleTangent M B x) : E)
  let ξ : ℝ → E := fun α ↦ α • v - L (η α)
  let cB : ℝ → E := fun α ↦ R.retract x (ξ α)
  have hε : ∃ ε > 0, ∀ α : ℝ, |α| < ε → α • v₀ ∈ Metric.ball (0 : feasibleTangent M B x) r := by
    by_cases hv0 : v = 0
    · refine ⟨1, zero_lt_one, fun α _ ↦ ?_⟩
      simp [v₀, hv0, hr]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      refine ⟨r / ‖v‖, div_pos hr hvpos, fun α hα ↦ ?_⟩
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, v₀]
      exact (lt_div_iff₀ hvpos).mp hα
  obtain ⟨ε, hεpos, hεmem⟩ := hε
  have hη_cdOn : ContDiffOn ℝ 2 η (Metric.ball (0 : ℝ) ε) := by
    have hsmulOn : ContDiffOn ℝ 2 (fun α : ℝ ↦ α • v₀) (Metric.ball (0 : ℝ) ε) :=
      (contDiff_id.smul contDiff_const).contDiffOn
    refine hδ_cd.comp hsmulOn fun α hα ↦ hεmem α ?_
    simpa [Metric.mem_ball, Real.dist_eq] using hα
  have hη_cdAt : ContDiffAt ℝ 2 η 0 :=
    hη_cdOn.contDiffAt (Metric.ball_mem_nhds (0 : ℝ) hεpos)
  have hξ_cdAt : ContDiffAt ℝ 2 ξ 0 :=
    (contDiff_id.smul contDiff_const).contDiffAt.sub (L.contDiff.contDiffAt.comp 0 hη_cdAt)
  have hξ0 : ξ 0 = 0 := by
    simp [ξ, η, L, hδ_zero]
  have hR_cdAt : ContDiffAt ℝ 2 (R.retract x) (ξ 0) := (R.contDiff x hx.1).contDiffAt
  have hcB_cdAt : ContDiffAt ℝ 2 cB 0 := hR_cdAt.comp 0 hξ_cdAt
  have hconst_ev : (fun α ↦ B.op (cB α)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ B.rhs := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hεpos] with α hα
    have hball : α • v₀ ∈ Metric.ball (0 : feasibleTangent M B x) r :=
      hεmem α (by simpa [Metric.mem_ball, Real.dist_eq] using hα)
    have hvn : ‖α • v‖ < r := by simpa [v₀, Metric.mem_ball, dist_zero_right] using hball
    exact hδ_eq (α • v) (Submodule.smul_mem _ α hv) hvn
  have hcB0 : cB 0 = x := by
    simp [cB, hξ0, R.retract_zero x hx.1]
  have hη_diff : DifferentiableAt ℝ η 0 := hη_cdAt.differentiableAt (by decide)
  have hξ_deriv : deriv ξ 0 = v - L (deriv η 0) := by
    have h1 : HasDerivAt (fun α : ℝ ↦ α • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasDerivAt (fun α : ℝ ↦ L (η α)) (L (deriv η 0)) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hη_diff.hasDerivAt
    exact (h1.sub h2).deriv
  have hcB_deriv : deriv cB 0 = v - L (deriv η 0) := by
    have hRdiff : DifferentiableAt ℝ (R.retract x) (ξ 0) := (R.differentiable hx.1) (ξ 0)
    have hc : HasDerivAt cB ((fderiv ℝ (R.retract x) 0) (deriv ξ 0)) 0 := by
      have hc' : HasDerivAt (R.retract x ∘ ξ) ((fderiv ℝ (R.retract x) (ξ 0)) (deriv ξ 0)) 0 :=
        hRdiff.hasFDerivAt.comp_hasDerivAt 0 (hξ_cdAt.differentiableAt (by decide)).hasDerivAt
      rw [hξ0] at hc'
      exact hc'
    rw [hc.deriv, hξ_deriv]
    exact R.fderiv_retract_zero x hx.1 _
      (Submodule.sub_mem _ (feasibleTangent_le_tangentSpace M B x hv) (P.proj_mem x hx.1 _))
  have hBcB1 : B.op (deriv cB 0) = 0 := by
    have hd : HasDerivAt (fun α ↦ B.op (cB α)) (B.op (deriv cB 0)) 0 :=
      B.op.hasFDerivAt.comp_hasDerivAt 0 (hcB_cdAt.differentiableAt (by decide)).hasDerivAt
    have hd0 : HasDerivAt (fun α ↦ B.op (cB α)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) B.rhs).congr_of_eventuallyEq hconst_ev
    exact hd.unique hd0
  have hη0' : deriv η 0 = 0 := by
    rw [hcB_deriv, map_sub, (mem_feasibleTangent_iff.mp hv).2, zero_sub, neg_eq_zero] at hBcB1
    have hLη : couplingOp P B x (deriv η 0) = 0 := hBcB1
    have hinv := congrArg (couplingOp P B x).inverse hLη
    rwa [hL.inverse_apply_self, map_zero] at hinv
  have hξ1 : deriv ξ 0 = v := by rw [hξ_deriv, hη0', map_zero, sub_zero]
  have hcB1 : deriv cB 0 = v := by rw [hcB_deriv, hη0', map_zero, sub_zero]
  have hξ_d2 : iteratedDeriv 2 ξ 0 = -L (iteratedDeriv 2 η 0) := by
    have hη_diff_ev : ∀ᶠ α in 𝓝 (0 : ℝ), DifferentiableAt ℝ η α :=
      (hη_cdOn.differentiableOn (by decide)).eventually_differentiableAt
        (Metric.ball_mem_nhds (0 : ℝ) hεpos)
    have h2ev : (fun α ↦ deriv (fun s ↦ s • v - L (η s)) α) =ᶠ[𝓝 (0 : ℝ)]
        fun α ↦ v - L (deriv η α) := by
      filter_upwards [hη_diff_ev] with α hα
      have ha : HasDerivAt (fun s : ℝ ↦ s • v) v α := by
        simpa using (hasDerivAt_id α).smul_const v
      exact (ha.sub (L.hasFDerivAt.comp_hasDerivAt α hα.hasDerivAt)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd_ev : deriv ξ =ᶠ[𝓝 (0 : ℝ)] fun α ↦ v - L (deriv η α) := h2ev
    rw [hd_ev.deriv_eq]
    have hderiv2 : DifferentiableAt ℝ (deriv η) 0 :=
      (hη_cdAt.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
    have hsub : HasDerivAt (fun α ↦ v - L (deriv η α)) (-L (deriv (deriv η) 0)) 0 := by
      have h0 : HasDerivAt (fun _ : ℝ ↦ v) 0 0 := hasDerivAt_const 0 v
      have h1 : HasDerivAt (fun α ↦ L (deriv η α)) (L (deriv (deriv η) 0)) 0 :=
        L.hasFDerivAt.comp_hasDerivAt 0 hderiv2.hasDerivAt
      simpa using h0.fun_sub h1
    rw [hsub.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hcB_d2_raw : iteratedDeriv 2 cB 0 =
      R.secondOrderForm x v v - L (iteratedDeriv 2 η 0) := by
    have hfaa := iteratedDeriv_vcomp_two (𝕜 := ℝ) hR_cdAt hξ_cdAt
    rw [hξ0, hξ1, hξ_d2, iteratedFDeriv_two_apply] at hfaa
    have hneg : fderiv ℝ (R.retract x) 0 (-L (iteratedDeriv 2 η 0)) =
        -fderiv ℝ (R.retract x) 0 (L (iteratedDeriv 2 η 0)) := map_neg _ _
    have hRf : fderiv ℝ (R.retract x) 0 (L (iteratedDeriv 2 η 0)) = L (iteratedDeriv 2 η 0) :=
      R.fderiv_retract_zero x hx.1 _ (P.proj_mem x hx.1 _)
    change iteratedDeriv 2 cB 0 =
      R.secondOrderForm x v v + fderiv ℝ (R.retract x) 0 (-L (iteratedDeriv 2 η 0)) at hfaa
    rw [hfaa, hneg, hRf, sub_eq_add_neg]
  have hBcB2 : B.op (iteratedDeriv 2 cB 0) = 0 := by
    have hfaa := iteratedDeriv_vcomp_two (𝕜 := ℝ) B.op.contDiff.contDiffAt hcB_cdAt
    have hB2 : iteratedFDeriv ℝ 2 (B.op : E → Y) (cB 0) (fun _ ↦ deriv cB 0) = 0 := by
      rw [iteratedFDeriv_two_apply]
      have hfconst : fderiv ℝ (B.op : E → Y) = fun _ ↦ B.op :=
        funext fun _ ↦ ContinuousLinearMap.fderiv B.op
      rw [hfconst, fderiv_fun_const]
      simp
    rw [hB2, zero_add, ContinuousLinearMap.fderiv] at hfaa
    have hconst2 : iteratedDeriv 2 (fun α ↦ B.op (cB α)) 0 = 0 := by
      have hev2 : iteratedDeriv 2 (fun α ↦ B.op (cB α)) 0 =
          iteratedDeriv 2 (fun _ : ℝ ↦ B.rhs) 0 := Filter.EventuallyEq.iteratedDeriv_eq 2 hconst_ev
      rw [hev2, iteratedDeriv_const]
      simp
    change iteratedDeriv 2 (B.op ∘ cB) 0 = _ at hconst2
    rw [hconst2] at hfaa
    exact hfaa.symm
  have hη0'' : iteratedDeriv 2 η 0 =
      (couplingOp P B x).inverse (B.op (R.secondOrderForm x v v)) := by
    rw [hcB_d2_raw, map_sub, sub_eq_zero] at hBcB2
    have hLη2 : couplingOp P B x (iteratedDeriv 2 η 0) = B.op (R.secondOrderForm x v v) :=
      hBcB2.symm
    have hinv := congrArg (couplingOp P B x).inverse hLη2
    rwa [hL.inverse_apply_self] at hinv
  have hcB2 : iteratedDeriv 2 cB 0 =
      ambientCorrectionOp P B x (R.tangentSecondOrderOp x v v) := by
    rw [hcB_d2_raw, hη0'', R.tangentSecondOrderOp_eq_secondOrderForm
      (feasibleTangent_le_tangentSpace M B x hv) (feasibleTangent_le_tangentSpace M B x hv)]
    simp [L, ambientCorrectionOp_apply]
  have hcurve2 : iteratedDeriv 2 (fun α : ℝ ↦ R.retract x (α • v)) 0 =
      R.tangentSecondOrderOp x v v := by
    have hsmul_cd : ContDiffAt ℝ 2 (fun α : ℝ ↦ α • v) 0 :=
      (contDiff_id.smul contDiff_const).contDiffAt
    have hfaa := iteratedDeriv_vcomp_two (𝕜 := ℝ) (R.contDiff x hx.1).contDiffAt hsmul_cd
    have hd1 : deriv (fun α : ℝ ↦ α • v) 0 = v := by
      simpa using (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v :
        HasDerivAt (fun α : ℝ ↦ α • v) v 0).deriv
    have hd2 : iteratedDeriv 2 (fun α : ℝ ↦ α • v) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hderiv : deriv (fun α : ℝ ↦ α • v) = fun _ ↦ v := by
        ext α
        exact (by simpa using (hasDerivAt_id α).smul_const v :
          HasDerivAt (fun s : ℝ ↦ s • v) v α).deriv
      rw [hderiv, deriv_const]
    change iteratedDeriv 2 (fun α : ℝ ↦ R.retract x (α • v)) 0 = _
    rw [show (fun α : ℝ ↦ R.retract x (α • v)) = R.retract x ∘ fun α : ℝ ↦ α • v from rfl,
      hfaa, hd1, hd2, zero_smul, map_zero, add_zero, iteratedFDeriv_two_apply]
    rw [R.tangentSecondOrderOp_eq_secondOrderForm
      (feasibleTangent_le_tangentSpace M B x hv) (feasibleTangent_le_tangentSpace M B x hv),
      R.secondOrderForm_def]
  exact ⟨hcB0, hcB1, hcB2, by
    change iteratedDeriv 2 cB 0 = _
    rw [hcB2, hcurve2]⟩

/-- Theorem 3.1 (`thm:retraction second-order derivative`): properties and second-order directional
derivative `(c^B)''(0) = Λ_x(ℓ_x(v, v))` of the canonical implicit local retraction
`feasibleRetract R P B x`. -/
theorem feasibleRetract_second_deriv {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible)
    {v : E} (hv : v ∈ feasibleTangent M B x) :
    (∀ u ∈ feasibleTangent M B x, ‖u‖ < implicitRadius R P B x →
      feasibleRetract R P B x u ∈ feasibleSet M B) ∧
    (let cB : ℝ → E := fun α ↦ feasibleRetract R P B x (α • v)
     cB 0 = x ∧
     deriv cB 0 = v ∧
     iteratedDeriv 2 cB 0 = ambientCorrectionOp P B x (R.tangentSecondOrderOp x v v) ∧
     iteratedDeriv 2 cB 0 =
       ambientCorrectionOp P B x (iteratedDeriv 2 (fun α : ℝ ↦ R.retract x (α • v)) 0)) := by
  have hspec := implicitCorrection_spec R P B hx hL
  exact feasibleRetract_second_deriv_of_spec R P B hx hL (implicitRadius_pos R P B hx hL)
    hspec.1 hspec.2.1 (fun u hu hun ↦ (hspec.2.2 u hu hun).1) hv

end Retraction

section FeasibleProjection

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Proposition 3.2 (`prop:projection to TxMb`), range inclusion `(3.20)`:
`feasibleProj P B x u ∈ feasibleTangent M B x` for every `u : E` when `x ∈ M.carrier` and
`L_x` is invertible. -/
theorem feasibleProj_mem {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u : E) :
    feasibleProj P B x u ∈ feasibleTangent M B x := by
  rw [mem_feasibleTangent_iff, feasibleProj_apply]
  refine ⟨Submodule.sub_mem _ (P.proj_mem x hx u) (P.proj_mem x hx _), ?_⟩
  rw [map_sub]
  change B.op (P.proj x u) - (couplingOp P B x) ((couplingOp P B x).inverse (B.op (P.proj x u))) = 0
  rw [hL.self_apply_inverse, sub_self]

/-- Proposition 3.2 (`prop:projection to TxMb`), identity on `T_x M^B` `(3.21)`:
`feasibleProj P B x v = v` for every `v ∈ feasibleTangent M B x` when `x ∈ M.carrier`. -/
theorem feasibleProj_id {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x v : E} (hx : x ∈ M.carrier)
    (hv : v ∈ feasibleTangent M B x) : feasibleProj P B x v = v := by
  rw [feasibleProj_apply, P.proj_id x hx v (feasibleTangent_le_tangentSpace M B x hv),
    (mem_feasibleTangent_iff.mp hv).2, map_zero, map_zero, map_zero, sub_zero]

/-- Proposition 3.2 (`prop:projection to TxMb`), idempotence as a continuous linear map:
`feasibleProj P B x ∘L feasibleProj P B x = feasibleProj P B x`. -/
theorem feasibleProj_comp_feasibleProj {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    feasibleProj P B x ∘L feasibleProj P B x = feasibleProj P B x := by
  ext u
  exact feasibleProj_id P B hx (feasibleProj_mem P B hx hL u)

/-- Applying `feasibleProj P B x` twice yields the same vector as applying it once. -/
theorem feasibleProj_apply_feasibleProj {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u : E) :
    feasibleProj P B x (feasibleProj P B x u) = feasibleProj P B x u :=
  DFunLike.congr_fun (feasibleProj_comp_feasibleProj P B hx hL) u

private theorem isSelfAdjoint_inverse_of_isSelfAdjoint {A : Y →L[ℝ] Y} (hA : A.IsInvertible)
    (hSA : IsSelfAdjoint A) : IsSelfAdjoint A.inverse := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hSA ⊢
  intro u v
  change ⟪A.inverse u, v⟫_ℝ = ⟪u, A.inverse v⟫_ℝ
  have hu : A (A.inverse u) = u := hA.self_apply_inverse u
  have hv : A (A.inverse v) = v := hA.self_apply_inverse v
  calc
    ⟪A.inverse u, v⟫_ℝ = ⟪A.inverse u, A (A.inverse v)⟫_ℝ := by rw [hv]
    _ = ⟪A (A.inverse u), A.inverse v⟫_ℝ := (hSA (A.inverse u) (A.inverse v)).symm
    _ = ⟪u, A.inverse v⟫_ℝ := by rw [hu]

/-- Proposition 3.2 (`prop:projection to TxMb`), orthogonal case: if `P.proj x` is self-adjoint
at `x ∈ M.carrier` and `L_x` is invertible, then `feasibleProj P B x` is self-adjoint (hence the
orthogonal projection onto `(feasibleTangent M B x).topologicalClosure`). -/
theorem isSelfAdjoint_feasibleProj {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E}
    (hL : (couplingOp P B x).IsInvertible) (hSA : IsSelfAdjoint (P.proj x)) :
    IsSelfAdjoint (feasibleProj P B x) := by
  have hLSA : IsSelfAdjoint (couplingOp P B x) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [ContinuousLinearMap.coe_coe, couplingOp_apply]
    calc
      ⟪B.op (P.proj x (B.op.adjoint u)), v⟫_ℝ
        = ⟪P.proj x (B.op.adjoint u), B.op.adjoint v⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right B.op (P.proj x (B.op.adjoint u)) v).symm
      _ = ⟪B.op.adjoint u, P.proj x (B.op.adjoint v)⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_right (P.proj x), hSA.adjoint_eq]
      _ = ⟪u, B.op (P.proj x (B.op.adjoint v))⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left B.op _ u
  have hLinvSA : IsSelfAdjoint (couplingOp P B x).inverse :=
    isSelfAdjoint_inverse_of_isSelfAdjoint hL hLSA
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, feasibleProj_apply, inner_sub_left, inner_sub_right]
  have h1 : ⟪P.proj x u, v⟫_ℝ = ⟪u, P.proj x v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hSA.adjoint_eq]
  have h2 : ⟪P.proj x (B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x u)))), v⟫_ℝ =
      ⟪u, P.proj x (B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x v))))⟫_ℝ := by
    calc
      ⟪P.proj x (B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x u)))), v⟫_ℝ
        = ⟪B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x u))), P.proj x v⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hSA.adjoint_eq]
      _ = ⟪(couplingOp P B x).inverse (B.op (P.proj x u)), B.op (P.proj x v)⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left B.op _ _
      _ = ⟪B.op (P.proj x u), (couplingOp P B x).inverse (B.op (P.proj x v))⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hLinvSA.adjoint_eq]
      _ = ⟪P.proj x u, B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x v)))⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right B.op _ _).symm
      _ = ⟪u, P.proj x (B.op.adjoint ((couplingOp P B x).inverse (B.op (P.proj x v))))⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hSA.adjoint_eq]
  rw [h1, h2]

/-- In the orthogonal-projection case at `x ∈ M.carrier` with `L_x` invertible, `feasibleProj P B x`
coincides with `(feasibleTangent M B x).topologicalClosure.starProjection`. -/
theorem feasibleProj_eq_starProjection {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (hSA : IsSelfAdjoint (P.proj x)) :
    feasibleProj P B x = (feasibleTangent M B x).topologicalClosure.starProjection := by
  ext u
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.le_topologicalClosure _ (feasibleProj_mem P B hx hL u)) fun w hw ↦ ?_
  have hw' : w ∈ feasibleTangent M B x := (topologicalClosure_feasibleTangent B hx).le hw
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
    (isSelfAdjoint_feasibleProj P B hL hSA).adjoint_eq,
    feasibleProj_id P B hx hw', sub_self]

end FeasibleProjection

end Papers.arxiv_2607_10861
