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

public import Papers.arxiv_2607_10861.UniformCoercivity
public import Papers.arxiv_2607_10861.Derivatives

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Uniform Retraction Radius and Regularity

Formalization of Section 5.3 (`Part_I_Final.tex`) of Song, Xue,
Yuan, and Yue, *Optimization on Affine-Transversal Hilbert Submanifolds: Part I*
(`arXiv:2607.10861`): Theorems 5.1--5.2 (`thm:uniform radius for solution`,
`thm:uniform radius for C2`), Remark `(5.24)`--`(5.25)`, canonical uniform retraction `R_x^B`, and
the `𝓝 0` bridge to Sections 3--4.

## Main declarations

- `constraintPartialDeriv`, `neg_constraintPartialDeriv_eq`, `constraintPartialDeriv_zero`,
  `exists_uniformCorrection_contDiff`, `exists_uniformCorrection`
- `uniformRetractRadius`, `uniformCorrectionRadius`, `uniformCorrection`, `uniformRetract`,
  `uniformRetract_def`, `uniformRetractRadius_pos`, `uniformCorrectionRadius_pos`,
  `exists_uniformRetract_bounds`, `uniformRetract_uniform_bounds`, `uniform_norm_sub_proj_le`,
  `uniformRetract_spec`
- `uniformRetract_eventuallyEq_feasibleRetract`, `contDiffOn_uniformPullbackSub`,
  `hasGradientAt_uniformPullbackSub_zero`, `gradient_uniformPullbackSub_zero_coe`,
  `fderiv_gradient_uniformPullbackSub_zero`, `uniformRetract_second_deriv`

## Source correspondence

- Theorem 5.1 (`thm:uniform radius for solution`): `exists_uniformCorrection`.
- Theorem 5.2 (`thm:uniform radius for C2`) & Remark `(5.24)`--`(5.25)`:
  `constraintPartialDeriv`, `exists_uniformCorrection_contDiff`, `exists_uniformRetract_bounds`,
  `uniformRetract_uniform_bounds`, `uniform_norm_sub_proj_le`, `uniformRetract_spec`.
- §3--4 bridge: `uniformRetract_eventuallyEq_feasibleRetract` through `uniformRetract_second_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace ContDiff NNReal

section UniformRadiusHelpers

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private noncomputable def constraintArg {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) :
    (feasibleTangent M B x × Y) →L[ℝ] E :=
  (feasibleTangent M B x).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) -
    (P.proj x).comp (B.op.adjoint.comp (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def constraintEq {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) :
    (feasibleTangent M B x × Y) → Y :=
  fun p ↦ B.op (R.retract x (constraintArg P B x p))

/-- Partial Fréchet derivative `∂F_x/∂δ (v, δ) = -B ∘ DR_x(v - P_x B^* δ) ∘ P_x B^*`. -/
noncomputable def constraintPartialDeriv {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x v : E) (δ : Y) : Y →L[ℝ] Y :=
  -(B.op.comp ((fderiv ℝ (R.retract x) (v - P.proj x (B.op.adjoint δ))).comp
    ((P.proj x).comp B.op.adjoint)))

/-- Defining formula for `constraintPartialDeriv`. -/
theorem constraintPartialDeriv_def {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x v : E) (δ : Y) :
    constraintPartialDeriv R P B x v δ = -(B.op.comp
      ((fderiv ℝ (R.retract x) (v - P.proj x (B.op.adjoint δ))).comp
        ((P.proj x).comp B.op.adjoint))) := rfl

/-- Evaluation of `constraintPartialDeriv`. -/
@[simp]
theorem constraintPartialDeriv_apply {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x v : E) (δ η : Y) :
    constraintPartialDeriv R P B x v δ η = -B.op
      (fderiv ℝ (R.retract x) (v - P.proj x (B.op.adjoint δ)) (P.proj x (B.op.adjoint η))) := rfl

/-- Negated partial derivative `-∂F_x/∂δ (v, δ)` equals `B ∘ DR_x(v - P_x B^* δ) ∘ P_x B^*`. -/
theorem neg_constraintPartialDeriv_eq {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x v : E) (δ : Y) :
    -(constraintPartialDeriv R P B x v δ) = B.op.comp
      ((fderiv ℝ (R.retract x) (v - P.proj x (B.op.adjoint δ))).comp
        ((P.proj x).comp B.op.adjoint)) := by ext η; simp [constraintPartialDeriv_apply]

/-- At `(0, 0)` and `x ∈ M.carrier`, `∂F_x/∂δ (0, 0) = -L_x`. -/
theorem constraintPartialDeriv_zero {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hxM : x ∈ M.carrier) :
    constraintPartialDeriv R P B x 0 0 = -(couplingOp P B x) := by
  ext η; simp only [constraintPartialDeriv_apply, neg_apply, couplingOp_apply, map_zero, sub_zero]
  rw [R.fderiv_retract_zero x hxM _ (P.proj_mem x hxM _)]

private theorem contDiff_constraintEq {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hxM : x ∈ M.carrier) :
    ContDiff ℝ 2 (constraintEq R P B x) :=
  B.op.contDiff.comp ((R.contDiff x hxM).comp (constraintArg P B x).contDiff)

private theorem fderiv_constraintEq_comp_inr {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hxM : x ∈ M.carrier) (v : feasibleTangent M B x) (δ : Y) :
    (fderiv ℝ (constraintEq R P B x) (v, δ)) ∘L ContinuousLinearMap.inr ℝ _ Y =
      constraintPartialDeriv R P B x (v : E) δ := by
  have hd : HasFDerivAt (constraintEq R P B x) _ (v, δ) := B.op.hasFDerivAt.comp (v, δ)
    ((R.differentiable hxM (constraintArg P B x (v, δ))).hasFDerivAt.comp (v, δ)
      (constraintArg P B x).hasFDerivAt)
  rw [hd.fderiv]; ext η
  change B.op ((fderiv ℝ (R.retract x) ((v : E) - P.proj x (B.op.adjoint δ)))
    ((0 : E) - P.proj x (B.op.adjoint η))) = _
  rw [zero_sub, map_neg, map_neg]; rfl

private theorem norm_retract_sub_le {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    {x : E} (hxM : x ∈ M.carrier) {σ K₁ : ℝ}
    (hDR : ∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ →
      ∀ w ∈ M.tangentSpace x, ‖fderiv ℝ (R.retract x) u w‖ ≤ K₁ * ‖w‖)
    {v : E} (hv : v ∈ M.tangentSpace x) (hvσ : ‖v‖ ≤ σ) : ‖R.retract x v - x‖ ≤ K₁ * ‖v‖ := by
  have hφ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ R.retract x (s • v))
      (fderiv ℝ (R.retract x) (t • v) v) (Set.Icc 0 1) t := fun t _ ↦
    ((R.differentiable hxM (t • v)).hasFDerivAt.comp_hasDerivAt t
      (by simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ (R.retract x) (t • v) v‖ ≤ K₁ * ‖v‖ := fun t ht ↦
    hDR (t • v) (Submodule.smul_mem _ t hv) (by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans hvσ) v hv
  simpa [R.retract_zero x hxM] using norm_image_sub_le_of_norm_deriv_le_segment_01' hφ' hbd

private theorem norm_fderiv_retract_sub_zero_apply_le {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) {x : E} (hxM : x ∈ M.carrier) {σ K₂ : ℝ}
    (hD2R : ∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ → ∀ w₁ ∈ M.tangentSpace x,
      ∀ w₂ ∈ M.tangentSpace x, ‖fderiv ℝ (fderiv ℝ (R.retract x)) u w₁ w₂‖ ≤ K₂ * ‖w₁‖ * ‖w₂‖)
    {u w : E} (hu : u ∈ M.tangentSpace x) (huσ : ‖u‖ ≤ σ) (hw : w ∈ M.tangentSpace x) :
    ‖(fderiv ℝ (R.retract x) u - fderiv ℝ (R.retract x) 0) w‖ ≤ K₂ * ‖u‖ * ‖w‖ := by
  let evalw : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E w
  have hφ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ fderiv ℝ (R.retract x) (s • u) w)
      (fderiv ℝ (fderiv ℝ (R.retract x)) (t • u) u w) (Set.Icc 0 1) t := fun t _ ↦
    (evalw.hasFDerivAt.comp_hasDerivAt t
      ((R.differentiable_fderiv hxM (t • u)).hasFDerivAt.comp_hasDerivAt t
        (by simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const u))).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (R.retract x)) (t • u) u w‖ ≤ K₂ * ‖u‖ * ‖w‖ := fun t ht ↦
    hD2R (t • u) (Submodule.smul_mem _ t hu) (by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2.le).trans huσ) u hu w hw
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' hφ' hbd

private theorem norm_sub_proj_adjoint_le {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} {Δ_s r ε K_P : ℝ}
    (hKP : 0 ≤ K_P) (hPx : ‖P.proj x‖ ≤ K_P) (hΔrε : Δ_s + K_P * ‖B.op‖ * r ≤ ε)
    {v : E} (hvΔ : ‖v‖ < Δ_s) {δ : Y} (hδr : ‖δ‖ ≤ r) : ‖v - P.proj x (B.op.adjoint δ)‖ ≤ ε :=
  (norm_sub_le _ _).trans ((add_le_add hvΔ.le (((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hPx ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (ContinuousLinearMap.adjoint.norm_map B.op).le hδr (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _) hKP)).trans_eq (mul_assoc _ _ _).symm)).trans hΔrε)

private theorem norm_constraintPartialDeriv_sub_neg_couplingOp_le
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hxM : x ∈ M.carrier) {ε σ K₂ K_P K_L : ℝ}
    (hε : 0 < ε) (hεσ : ε ≤ σ) (hK₂ : 0 < K₂) (hKP : 0 < K_P) (hKL : 0 < K_L)
    (hPx : ‖P.proj x‖ ≤ K_P) (hD2R : ∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ → ∀ w₁ ∈ M.tangentSpace x,
      ∀ w₂ ∈ M.tangentSpace x, ‖fderiv ℝ (fderiv ℝ (R.retract x)) u w₁ w₂‖ ≤ K₂ * ‖w₁‖ * ‖w₂‖)
    (hBε : ‖B.op‖ ^ 2 * K_P * K₂ * ε ≤ 1 / (2 * K_L)) {v : E} (hv : v ∈ feasibleTangent M B x)
    {δ : Y} (huε : ‖v - P.proj x (B.op.adjoint δ)‖ ≤ ε) :
    ‖constraintPartialDeriv R P B x v δ - (-(couplingOp P B x))‖ ≤ 1 / (2 * K_L) := by
  rw [← constraintPartialDeriv_zero R P B hxM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  let u := v - P.proj x (B.op.adjoint δ); let w := P.proj x (B.op.adjoint η)
  have huM : u ∈ M.tangentSpace x :=
    Submodule.sub_mem _ (feasibleTangent_le_tangentSpace M B x hv) (P.proj_mem x hxM _)
  have hwM : w ∈ M.tangentSpace x := P.proj_mem x hxM _
  have hw_le : ‖w‖ ≤ K_P * ‖B.op‖ * ‖η‖ := ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hPx ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (ContinuousLinearMap.adjoint.norm_map B.op).le le_rfl (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _) hKP.le)).trans_eq (mul_assoc _ _ _).symm
  have hdiff_eq : (constraintPartialDeriv R P B x v δ - constraintPartialDeriv R P B x 0 0) η =
      -B.op ((fderiv ℝ (R.retract x) u - fderiv ℝ (R.retract x) 0) w) := by
    simp only [sub_apply, constraintPartialDeriv_apply, map_zero, sub_zero, map_sub]; abel
  rw [hdiff_eq, norm_neg]
  calc ‖B.op ((fderiv ℝ (R.retract x) u - fderiv ℝ (R.retract x) 0) w)‖
    _ ≤ ‖B.op‖ * (K₂ * ‖u‖ * ‖w‖) := (ContinuousLinearMap.le_opNorm _ _).trans (by
        gcongr; exact norm_fderiv_retract_sub_zero_apply_le R hxM hD2R huM (huε.trans hεσ) hwM)
    _ ≤ ‖B.op‖ * (K₂ * ε * (K_P * ‖B.op‖ * ‖η‖)) := by gcongr
    _ = (‖B.op‖ ^ 2 * K_P * K₂ * ε) * ‖η‖ := by ring
    _ ≤ (1 / (2 * K_L)) * ‖η‖ := by gcongr

private theorem contDiffOn_of_continuousOn_solution {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {x : E} (hxM : x ∈ M.carrier) {Δ_s : ℝ} (δT : feasibleTangent M B x → Y)
    (hcont : ContinuousOn δT (Metric.ball 0 Δ_s))
    (heq : ∀ v ∈ Metric.ball (0 : feasibleTangent M B x) Δ_s,
      constraintEq R P B x (v, δT v) = B.rhs)
    (hinv : ∀ v ∈ Metric.ball (0 : feasibleTangent M B x) Δ_s,
      (constraintPartialDeriv R P B x (v : E) (δT v)).IsInvertible) :
    ContDiffOn ℝ 2 δT (Metric.ball 0 Δ_s) := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hxM
  have hF : ContDiffOn ℝ 2 (constraintEq R P B x) Set.univ :=
    (contDiff_constraintEq R P B hxM).contDiffOn
  intro v₀ hv₀
  have hi : (fderiv ℝ (constraintEq R P B x) (v₀, δT v₀) ∘L
      ContinuousLinearMap.inr ℝ (feasibleTangent M B x) Y).IsInvertible := by
    rw [fderiv_constraintEq_comp_inr R P B hxM v₀ (δT v₀)]; exact hinv v₀ hv₀
  obtain ⟨U, hUopen, hv₀U, hψ_cd⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
    hF isOpen_univ (Set.mem_univ (v₀, δT v₀)) (by decide) hi
  let hFAt := hF.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (v₀, δT v₀)))
  let ψ := hFAt.implicitFunction (by decide) hi
  have heq_ev : δT =ᶠ[𝓝 v₀] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv₀,
      (continuousAt_id.prodMk (hcont.continuousAt (Metric.isOpen_ball.mem_nhds hv₀))).eventually
        (hFAt.eventually_apply_eq_iff_implicitFunction (by decide) hi)] with v hv hiff
    simp only [id_eq] at hiff
    exact (hiff.mp (by rw [heq v hv, heq v₀ hv₀])).symm
  exact ((hψ_cd.contDiffAt (hUopen.mem_nhds hv₀U)).congr_of_eventuallyEq heq_ev).contDiffWithinAt

end UniformRadiusHelpers

section UniformRadiusTheorems

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Theorem 5.2 (`thm:uniform radius for C2`) and Remark `(5.24)`--`(5.25)`: on any bounded
subset `S ⊆ feasibleSet M B`, produces uniform radii `Δ_s > 0`, `r > 0`, a family `δ : E → E → Y`
that is `C^2` on `V_x^B(Δ_s)` for all `x ∈ S`, and uniform constants `ε, σ, K₁, K₂, K_P, K_L > 0`
witnessing contraction, uniqueness, feasibility, `‖v - P_x B^* δ‖ ≤ ε ≤ σ`, and Neumann
invertibility `‖(∂F_x/∂δ)⁻¹‖ ≤ 2 K_L`. -/
theorem exists_uniformCorrection_contDiff {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ Δ_s > 0, ∃ r > 0, ∃ δ : E → E → Y,
      ∃ ε > 0, ∃ σ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ K_P > 0, ∃ K_L > 0, ε ≤ σ ∧ ∀ x ∈ S,
        ‖P.proj x‖ ≤ K_P ∧ (couplingOp P B x).IsInvertible ∧ ‖(couplingOp P B x).inverse‖ ≤ K_L ∧
        (∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ →
          (∀ w ∈ M.tangentSpace x, ‖fderiv ℝ (R.retract x) u w‖ ≤ K₁ * ‖w‖) ∧
          (∀ w₁ ∈ M.tangentSpace x, ∀ w₂ ∈ M.tangentSpace x,
            ‖fderiv ℝ (fderiv ℝ (R.retract x)) u w₁ w₂‖ ≤ K₂ * ‖w₁‖ * ‖w₂‖)) ∧
        ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ δ x (v : E)) (Metric.ball 0 Δ_s) ∧
        δ x 0 = 0 ∧
        (∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ‖δ x v‖ < r ∧
          ‖v - P.proj x (B.op.adjoint (δ x v))‖ ≤ ε ∧
          B.op (R.retract x (v - P.proj x (B.op.adjoint (δ x v)))) = B.rhs ∧
          R.retract x (v - P.proj x (B.op.adjoint (δ x v))) ∈ feasibleSet M B ∧
          (constraintPartialDeriv R P B x v (δ x v)).IsInvertible ∧
          ‖(constraintPartialDeriv R P B x v (δ x v)).inverse‖ ≤ 2 * K_L) ∧
        (∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ∀ δ' : Y, ‖δ'‖ ≤ r →
          ‖v - P.proj x (B.op.adjoint δ')‖ ≤ ε ∧
          (constraintPartialDeriv R P B x v δ').IsInvertible ∧
          ‖(constraintPartialDeriv R P B x v δ').inverse‖ ≤ 2 * K_L ∧
          (B.op (R.retract x (v - P.proj x (B.op.adjoint δ'))) = B.rhs → δ' = δ x v)) := by
  have hSM : S ⊆ M.carrier := hSf.trans (feasibleSet_subset M B)
  obtain ⟨K_P, hKP, hPx_bd⟩ := hP.exists_opNorm_le hSM hSb
  obtain ⟨K_L, hKL, hL_bd⟩ := hCoer.exists_opNorm_inverse_le hSf hSb
  obtain ⟨σ, hσ, K₁, hK₁, K₂, hK₂, hR_bd⟩ := (isRetractionUniformlyBounded_iff R).mp hR S hSM hSb
  by_cases hY : Nontrivial Y
  · have hBpos : 0 < ‖B.op‖ := by
      obtain ⟨y, hy⟩ := exists_ne (0 : Y); obtain ⟨e, he⟩ := B.surjective y
      exact norm_pos_iff.mpr fun h0 ↦ hy (by simpa [h0] using he.symm)
    let r := min (σ / (2 * K_P * ‖B.op‖)) (1 / (4 * K₂ * K_L * K_P ^ 2 * ‖B.op‖ ^ 3))
    let Δ_s := min (σ / 2)
      (min (1 / (4 * K₂ * K_L * K_P * ‖B.op‖ ^ 2)) (r / (2 * K₁ * K_L * ‖B.op‖)))
    let ε := min σ (1 / (2 * K_L * ‖B.op‖ ^ 2 * K_P * K₂))
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hΔ : 0 < Δ_s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hε : 0 < ε := lt_min hσ (by positivity); have hεσ : ε ≤ σ := min_le_left _ _
    have hΔσ2 : Δ_s ≤ σ / 2 := min_le_left _ _
    have hΔeps : Δ_s ≤ 1 / (4 * K₂ * K_L * K_P * ‖B.op‖ ^ 2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hΔr : Δ_s ≤ r / (2 * K₁ * K_L * ‖B.op‖) := (min_le_right _ _).trans (min_le_right _ _)
    have hrσ : K_P * ‖B.op‖ * r ≤ σ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
    have hrε : K_P * ‖B.op‖ * r ≤ 1 / (4 * K₂ * K_L * K_P * ‖B.op‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    have hΔrε : Δ_s + K_P * ‖B.op‖ * r ≤ ε :=
      le_min (by linarith) ((add_le_add hΔeps hrε).trans_eq (by field_simp; ring))
    have hBε : ‖B.op‖ ^ 2 * K_P * K₂ * ε ≤ 1 / (2 * K_L) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    let Ψ : E → E → Y → Y := fun x v δ ↦ (couplingOp P B x).inverse
      (B.op (R.retract x (v - P.proj x (B.op.adjoint δ))) - B.rhs + couplingOp P B x δ)
    have hΨ_lip : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s →
        ∀ δ₁ ∈ Metric.closedBall (0 : Y) r, ∀ δ₂ ∈ Metric.closedBall (0 : Y) r,
          dist (Ψ x v δ₁) (Ψ x v δ₂) ≤ (1 / 2 : ℝ) * dist δ₁ δ₂ := by
      intro x hxS v hv hvΔ δ₁ hδ₁ δ₂ hδ₂; have hxF := hSf hxS
      let g : Y → Y := fun δ ↦
        B.op (R.retract x (v - P.proj x (B.op.adjoint δ))) + couplingOp P B x δ
      have hg_deriv : ∀ δ ∈ Metric.closedBall (0 : Y) r,
          HasFDerivWithinAt g (constraintPartialDeriv R P B x v δ + couplingOp P B x)
            (Metric.closedBall 0 r) δ := fun δ _ ↦ by
        let L : Y →L[ℝ] E := (P.proj x).comp B.op.adjoint
        have hB_d := B.op.hasFDerivAt.comp δ ((R.differentiable hxF.1 _).hasFDerivAt.comp δ
          (by simpa using (hasFDerivAt_const v δ).fun_sub L.hasFDerivAt))
        rw [show B.op.comp ((fderiv ℝ (R.retract x) (v - L δ)).comp (-L)) =
            constraintPartialDeriv R P B x v δ by ext η; simp [L, constraintPartialDeriv_apply]]
          at hB_d
        exact (hB_d.add (couplingOp P B x).hasFDerivAt).hasFDerivWithinAt
      have hg_bd : ∀ δ ∈ Metric.closedBall (0 : Y) r,
          ‖constraintPartialDeriv R P B x v δ + couplingOp P B x‖ ≤ 1 / (2 * K_L) := fun δ hδ ↦ by
        have huε := norm_sub_proj_adjoint_le P B hKP.le (hPx_bd x hxS) hΔrε hvΔ
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hδ)
        rw [show constraintPartialDeriv R P B x v δ + couplingOp P B x =
            constraintPartialDeriv R P B x v δ - (-(couplingOp P B x)) by abel]
        exact norm_constraintPartialDeriv_sub_neg_couplingOp_le R P B hxF.1 hε hεσ hK₂ hKP hKL
          (hPx_bd x hxS) (fun u hu huσ ↦ (hR_bd x hxS u hu huσ).2) hBε hv huε
      have hmvt := (convex_closedBall (0 : Y) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hg_deriv hg_bd hδ₂ hδ₁
      rw [dist_eq_norm, dist_eq_norm, show Ψ x v δ₁ - Ψ x v δ₂ =
        (couplingOp P B x).inverse (g δ₁ - g δ₂) by simp only [Ψ, g, ← map_sub]; congr 1; abel]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hL_bd x hxS).2 hmvt (norm_nonneg _) hKL.le)).trans_eq (by field_simp)
    have hΨ_zero : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ‖Ψ x v 0‖ < r / 2 := by
      intro x hxS v hv hvΔ; have hxF := hSf hxS
      have hRxv := norm_retract_sub_le R hxF.1 (fun u hu huσ ↦ (hR_bd x hxS u hu huσ).1)
        (feasibleTangent_le_tangentSpace M B x hv) (hvΔ.le.trans (hΔσ2.trans (half_le_self hσ.le)))
      rw [show Ψ x v 0 = (couplingOp P B x).inverse (B.op (R.retract x v - x)) by
        simp only [Ψ, map_zero, sub_zero, add_zero, map_sub]
        rw [show B.rhs = B.op x from (mem_feasibleSet_iff.mp hxF).2.symm]]
      calc ‖(couplingOp P B x).inverse (B.op (R.retract x v - x))‖
        _ ≤ K_L * (‖B.op‖ * (K₁ * ‖v‖)) := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hL_bd x hxS).2 ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left hRxv (norm_nonneg _))) (norm_nonneg _) hKL.le)
        _ < K_L * (‖B.op‖ * (K₁ * (r / (2 * K₁ * K_L * ‖B.op‖)))) := by
            gcongr; exact hvΔ.trans_le hΔr
        _ = r / 2 := by field_simp
    have hΨ_maps : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s →
        Set.MapsTo (Ψ x v) (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
      intro x hxS v hv hvΔ δ hδ
      have hlip := hΨ_lip x hxS v hv hvΔ δ hδ 0 (Metric.mem_closedBall_self hr.le)
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      rw [Metric.mem_closedBall, dist_zero_right] at hδ ⊢
      have htri := norm_add_le (Ψ x v δ - Ψ x v 0) (Ψ x v 0); rw [sub_add_cancel] at htri
      linarith [hΨ_zero x hxS v hv hvΔ]
    have hΨ_contr : ∀ (x : E) (hxS : x ∈ S) (v : E) (hv : v ∈ feasibleTangent M B x)
        (hvΔ : ‖v‖ < Δ_s), ContractingWith (1 / 2 : ℝ≥0) ((hΨ_maps x hxS v hv hvΔ).restrict
          (Ψ x v) (Metric.closedBall 0 r) (Metric.closedBall 0 r)) := fun x hxS v hv hvΔ ↦ by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
      change dist (Ψ x v (a : Y)) (Ψ x v (b : Y)) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (a : Y) (b : Y)
      simpa using hΨ_lip x hxS v hv hvΔ a.1 a.2 b.1 b.2
    let δ : E → E → Y := fun x v ↦ by
      classical
      exact if h : x ∈ S ∧ v ∈ feasibleTangent M B x ∧ ‖v‖ < Δ_s then
        ContractingWith.efixedPoint' (Ψ x v) Metric.isClosed_closedBall.isComplete
          (hΨ_maps x h.1 v h.2.1 h.2.2) (hΨ_contr x h.1 v h.2.1 h.2.2) 0
          (Metric.mem_closedBall_self hr.le) (edist_ne_top 0 (Ψ x v 0))
      else 0
    have hδ_spec : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s →
        δ x v ∈ Metric.closedBall (0 : Y) r ∧ Function.IsFixedPt (Ψ x v) (δ x v) ∧
        ‖δ x v‖ < r := fun x hxS v hv hvΔ ↦ by
      classical
      let M₀ : IsComplete (Metric.closedBall (0 : Y) r) := Metric.isClosed_closedBall.isComplete
      have hδeq : δ x v = ContractingWith.efixedPoint' (Ψ x v) M₀ (hΨ_maps x hxS v hv hvΔ)
          (hΨ_contr x hxS v hv hvΔ) 0 (Metric.mem_closedBall_self hr.le)
          (edist_ne_top 0 (Ψ x v 0)) := by
        change (if h : x ∈ S ∧ v ∈ feasibleTangent M B x ∧ ‖v‖ < Δ_s then _ else 0) = _
        split_ifs with h; · rfl
        exact False.elim (h ⟨hxS, hv, hvΔ⟩)
      have hmem : δ x v ∈ Metric.closedBall (0 : Y) r :=
        hδeq.symm ▸ ContractingWith.efixedPoint_mem' M₀ _ _ _ _
      have hfix : Function.IsFixedPt (Ψ x v) (δ x v) :=
        hδeq.symm ▸ ContractingWith.efixedPoint_isFixedPt' M₀ _ _ _ _
      have hlip0 := hΨ_lip x hxS v hv hvΔ (δ x v) hmem 0 (Metric.mem_closedBall_self hr.le)
      rw [hfix.eq, dist_eq_norm, dist_zero_right] at hlip0
      have htri := norm_add_le (Ψ x v (δ x v) - Ψ x v 0) (Ψ x v 0)
      rw [sub_add_cancel, hfix.eq] at htri
      exact ⟨hmem, hfix, by linarith [hΨ_zero x hxS v hv hvΔ]⟩
    have hδ_solve : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s →
        B.op (R.retract x (v - P.proj x (B.op.adjoint (δ x v)))) = B.rhs := by
      intro x hxS v hv hvΔ
      have hinv := congrArg (couplingOp P B x) (hδ_spec x hxS v hv hvΔ).2.1.eq
      rw [(hL_bd x hxS).1.self_apply_inverse] at hinv
      exact sub_eq_zero.mp (add_right_cancel (hinv.trans (zero_add _).symm))
    have hδ_uniq : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ∀ δ' : Y, ‖δ'‖ ≤ r →
        B.op (R.retract x (v - P.proj x (B.op.adjoint δ'))) = B.rhs → δ' = δ x v := by
      intro x hxS v hv hvΔ δ' hδ'r hBeq
      have hfix' : Ψ x v δ' = δ' := by
        simp only [Ψ, hBeq, sub_self, zero_add]; exact (hL_bd x hxS).1.inverse_apply_self δ'
      have hdist := hΨ_lip x hxS v hv hvΔ δ' (by simpa [Metric.mem_closedBall] using hδ'r)
        (δ x v) (hδ_spec x hxS v hv hvΔ).1
      rw [hfix', (hδ_spec x hxS v hv hvΔ).2.1.eq, dist_eq_norm] at hdist
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    have hδ_cont : ∀ x ∈ S,
        ContinuousOn (fun v : feasibleTangent M B x ↦ δ x (v : E)) (Metric.ball 0 Δ_s) := by
      intro x hxS v₀ hv₀
      have hL_cont : Continuous (fun v : feasibleTangent M B x ↦ Ψ x (v : E) (δ x (v₀ : E))) :=
        (couplingOp P B x).inverse.continuous.comp (((B.op.continuous.comp ((R.contDiff x
          (hSf hxS).1).continuous.comp (continuous_subtype_val.sub continuous_const))).sub
          continuous_const).add continuous_const)
      rw [Metric.continuousWithinAt_iff]; intro η hη
      obtain ⟨ρ, hρpos, hρ⟩ :=
        Metric.continuousAt_iff.mp (hL_cont.continuousAt (x := v₀)) (η / 2) (half_pos hη)
      refine ⟨ρ, hρpos, fun v hv hvdist ↦ ?_⟩
      have hv_b : ‖(v : E)‖ < Δ_s := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have hv₀' : ‖(v₀ : E)‖ < Δ_s := by simpa [Metric.mem_ball, dist_zero_right] using hv₀
      have hlip := hΨ_lip x hxS v v.2 hv_b (δ x v) (hδ_spec x hxS v v.2 hv_b).1
        (δ x v₀) (hδ_spec x hxS v₀ v₀.2 hv₀').1
      rw [(hδ_spec x hxS v v.2 hv_b).2.1.eq] at hlip
      have hρv := hρ hvdist
      rw [(hδ_spec x hxS v₀ v₀.2 hv₀').2.1.eq] at hρv
      have htri := dist_triangle (δ x v) (Ψ x v (δ x v₀)) (δ x v₀)
      linarith
    have hNeumann : ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ∀ δ' : Y, ‖δ'‖ ≤ r →
        ‖v - P.proj x (B.op.adjoint δ')‖ ≤ ε ∧
        (constraintPartialDeriv R P B x v δ').IsInvertible ∧
        ‖(constraintPartialDeriv R P B x v δ').inverse‖ ≤ 2 * K_L := by
      intro x hxS v hv hvΔ δ' hδ'r; have hL := hL_bd x hxS
      have huε := norm_sub_proj_adjoint_le P B hKP.le (hPx_bd x hxS) hΔrε hvΔ hδ'r
      have hdiff := norm_constraintPartialDeriv_sub_neg_couplingOp_le R P B (hSf hxS).1
        hε hεσ hK₂ hKP hKL (hPx_bd x hxS) (fun u hu huσ ↦ (hR_bd x hxS u hu huσ).2) hBε hv huε
      have hneg1 : (-(couplingOp P B x)) ∘L (-(couplingOp P B x).inverse) = .id ℝ Y := by
        simp [hL.1.self_comp_inverse]
      have hneg2 : (-(couplingOp P B x).inverse) ∘L (-(couplingOp P B x)) = .id ℝ Y := by
        simp [hL.1.inverse_comp_self]
      have hnegL_inv : (-(couplingOp P B x)).IsInvertible := .of_inverse hneg1 hneg2
      have hnegL_norm : ‖(-(couplingOp P B x)).inverse‖ ≤ K_L := by
        rw [ContinuousLinearMap.inverse_eq hneg1 hneg2, norm_neg]; exact hL.2
      have hmul : K_L * ‖constraintPartialDeriv R P B x v δ' - (-(couplingOp P B x))‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hdiff hKL.le).trans_eq (by field_simp)
      have hlt1 := hmul.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
      have h2KL : K_L / (1 - K_L *
          ‖constraintPartialDeriv R P B x v δ' - (-(couplingOp P B x))‖) ≤ 2 * K_L := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact ⟨huε, hnegL_inv.of_mul_norm_sub_lt hnegL_norm hlt1,
        (hnegL_inv.norm_inverse_le_of_mul_norm_sub_lt hnegL_norm hlt1).trans h2KL⟩
    refine ⟨Δ_s, hΔ, r, hr, δ, ε, hε, σ, hσ, K₁, hK₁, K₂, hK₂, K_P, hKP, K_L, hKL, hεσ,
      fun x hxS ↦ ?_⟩
    have hxF := hSf hxS
    refine ⟨hPx_bd x hxS, (hL_bd x hxS).1, (hL_bd x hxS).2, hR_bd x hxS,
      contDiffOn_of_continuousOn_solution R P B hxF.1 _ (hδ_cont x hxS)
        (fun v hv ↦ hδ_solve x hxS v v.2 (by simpa [Metric.mem_ball, dist_zero_right] using hv))
        (fun v hv ↦ (hNeumann x hxS v v.2 (by simpa [Metric.mem_ball, dist_zero_right] using hv)
          (δ x v) (hδ_spec x hxS v v.2
            (by simpa [Metric.mem_ball, dist_zero_right] using hv)).2.2.le).2.1),
      (hδ_uniq x hxS 0 (Submodule.zero_mem _) (by simpa using hΔ) 0 (by simpa using hr.le)
        (by simp [R.retract_zero x hxF.1, (mem_feasibleSet_iff.mp hxF).2])).symm,
      fun v hv hvΔ ↦ ?_, fun v hv hvΔ δ' hδ'r ↦ ?_⟩
    · have hspec := hδ_spec x hxS v hv hvΔ
      have hneu := hNeumann x hxS v hv hvΔ (δ x v) hspec.2.2.le
      have hsolve := hδ_solve x hxS v hv hvΔ
      exact ⟨hspec.2.2, hneu.1, hsolve, ⟨R.retract_mem x hxF.1 _ (Submodule.sub_mem _
        (feasibleTangent_le_tangentSpace M B x hv) (P.proj_mem x hxF.1 _)), hsolve⟩,
        hneu.2.1, hneu.2.2⟩
    · have hneu := hNeumann x hxS v hv hvΔ δ' hδ'r
      exact ⟨hneu.1, hneu.2.1, hneu.2.2, hδ_uniq x hxS v hv hvΔ δ' hδ'r⟩
  · have hSubY : Subsingleton Y := not_nontrivial_iff_subsingleton.mp hY
    refine ⟨σ / 2, half_pos hσ, 1, zero_lt_one, fun _ _ ↦ 0, σ, hσ, σ, hσ, K₁, hK₁, K₂, hK₂,
      K_P, hKP, K_L, hKL, le_rfl, fun x hxS ↦ ⟨hPx_bd x hxS, (hL_bd x hxS).1, (hL_bd x hxS).2,
        hR_bd x hxS, contDiffOn_const, rfl, fun v hv hvΔ ↦ ⟨by simp,
          by simpa using hvΔ.le.trans (half_le_self hσ.le), Subsingleton.elim _ _,
          ⟨R.retract_mem x (hSf hxS).1 _ (Submodule.sub_mem _
            (feasibleTangent_le_tangentSpace M B x hv) (P.proj_mem x (hSf hxS).1 _)),
            Subsingleton.elim _ _⟩, ⟨ContinuousLinearEquiv.refl ℝ Y, Subsingleton.elim _ _⟩,
          by rw [show (constraintPartialDeriv R P B x v 0).inverse = 0 from Subsingleton.elim _ _,
            norm_zero]; positivity⟩,
        fun v _ hvΔ δ' _ ↦ ⟨by
            simpa [Subsingleton.elim δ' 0] using hvΔ.le.trans (half_le_self hσ.le),
          ⟨ContinuousLinearEquiv.refl ℝ Y, Subsingleton.elim _ _⟩,
          by rw [show (constraintPartialDeriv R P B x v δ').inverse = 0 from Subsingleton.elim _ _,
            norm_zero]; positivity, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- Theorem 5.1 (`thm:uniform radius for solution`): on any bounded `S ⊆ feasibleSet M B`,
yields uniform `Δ_s, r > 0` and for each `x ∈ S` a unique continuous `δ_x : V_x^B(Δ_s) → S_r`
with `δ_x(0) = 0` and `B R_x(v - P_x B^* δ_x(v)) = c`. -/
theorem exists_uniformCorrection {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ Δ_s > 0, ∃ r > 0, ∀ x ∈ S, ∃ δ : E → Y,
      ContinuousOn (fun v : feasibleTangent M B x ↦ δ (v : E)) (Metric.ball 0 Δ_s) ∧ δ 0 = 0 ∧
      (∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ‖δ v‖ ≤ r ∧
        B.op (R.retract x (v - P.proj x (B.op.adjoint (δ v)))) = B.rhs ∧
        R.retract x (v - P.proj x (B.op.adjoint (δ v))) ∈ feasibleSet M B) ∧
      (∀ δ' : E → Y, (∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ‖δ' v‖ ≤ r ∧
          B.op (R.retract x (v - P.proj x (B.op.adjoint (δ' v)))) = B.rhs) →
        ∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → δ' v = δ v) := by
  obtain ⟨Δ_s, hΔ, r, hr, δ, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
    exists_uniformCorrection_contDiff R P B hSf hSb hCoer hP hR
  refine ⟨Δ_s, hΔ, r, hr, fun x hxS ↦ ?_⟩
  obtain ⟨_, _, _, _, hcd, h0, hmain, huniq⟩ := hspec x hxS
  refine ⟨δ x, hcd.continuousOn, h0, fun v hv hvΔ ↦ ?_, fun δ' hδ' v hv hvΔ ↦ ?_⟩
  · obtain ⟨hltr, _, hBeq, hmem, _⟩ := hmain v hv hvΔ; exact ⟨hltr.le, hBeq, hmem⟩
  · exact (huniq v hv hvΔ (δ' v) (hδ' v hv hvΔ).1).2.2.2 (hδ' v hv hvΔ).2

/-- Canonical uniform retraction radius `Δ_s > 0` on a bounded subset `S ⊆ feasibleSet M B`. -/
noncomputable def uniformRetractRadius {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (S : Set E) : ℝ := by
  classical
  exact if h : S ⊆ feasibleSet M B ∧ Bornology.IsBounded S ∧ IsUniformlyCoercive P B ∧
      IsProjBoundedContinuous P ∧ IsRetractionUniformlyBounded R then
    (exists_uniformCorrection_contDiff R P B h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose else 1

/-- Canonical uniform correction radius `r > 0` on a bounded subset `S ⊆ feasibleSet M B`. -/
noncomputable def uniformCorrectionRadius {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) : ℝ := by
  classical
  exact if h : S ⊆ feasibleSet M B ∧ Bornology.IsBounded S ∧ IsUniformlyCoercive P B ∧
      IsProjBoundedContinuous P ∧ IsRetractionUniformlyBounded R then
    (exists_uniformCorrection_contDiff R P B h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2).choose_spec.2.choose else 1

/-- Canonical uniform `C^2` implicit correction `δ_x : E → Y` on `V_x^B(Δ_s)` for `x ∈ S`. -/
noncomputable def uniformCorrection {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (S : Set E) (x v : E) : Y := by
  classical
  exact if h : S ⊆ feasibleSet M B ∧ Bornology.IsBounded S ∧ IsUniformlyCoercive P B ∧
      IsProjBoundedContinuous P ∧ IsRetractionUniformlyBounded R then
    (exists_uniformCorrection_contDiff R P B h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2).choose_spec.2.choose_spec.2.choose x v else 0

/-- Canonical uniform local retraction `R_x^B(v) = R_x(v - P_x B^* δ_x(v))` on `V_x^B(Δ_s)`. -/
noncomputable def uniformRetract {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (S : Set E) (x v : E) : E :=
  R.retract x (v - P.proj x (B.op.adjoint (uniformCorrection R P B S x v)))

/-- Defining formula for `uniformRetract`. -/
theorem uniformRetract_def {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (S : Set E) (x v : E) :
    uniformRetract R P B S x v =
      R.retract x (v - P.proj x (B.op.adjoint (uniformCorrection R P B S x v))) := rfl

/-- Positivity of `uniformRetractRadius`. -/
theorem uniformRetractRadius_pos {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    0 < uniformRetractRadius R P B S := by
  classical
  rw [uniformRetractRadius]; split_ifs with h
  · exact (exists_uniformCorrection_contDiff R P B hSf hSb hCoer hP hR).choose_spec.1
  · exact False.elim (h ⟨hSf, hSb, hCoer, hP, hR⟩)

/-- Positivity of `uniformCorrectionRadius`. -/
theorem uniformCorrectionRadius_pos {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    0 < uniformCorrectionRadius R P B S := by
  classical
  rw [uniformCorrectionRadius]; split_ifs with h
  · exact (exists_uniformCorrection_contDiff R P B hSf hSb hCoer hP hR).choose_spec.2.choose_spec.1
  · exact False.elim (h ⟨hSf, hSb, hCoer, hP, hR⟩)

/-- Bundled uniform bounds exposing `(Δ_s, r, ε, σ, K₁, K₂, K_P, K_L, δ_x)` explicitly. -/
theorem exists_uniformRetract_bounds {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ Δ_s > 0, ∃ r > 0, ∃ ε > 0, ∃ σ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ K_P > 0, ∃ K_L > 0,
      ∃ δ : E → E → Y, Δ_s = uniformRetractRadius R P B S ∧
        r = uniformCorrectionRadius R P B S ∧ δ = uniformCorrection R P B S ∧ ε ≤ σ ∧
        ∀ x ∈ S, ‖P.proj x‖ ≤ K_P ∧ (couplingOp P B x).IsInvertible ∧
          ‖(couplingOp P B x).inverse‖ ≤ K_L ∧
          (∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ →
            (∀ w ∈ M.tangentSpace x, ‖fderiv ℝ (R.retract x) u w‖ ≤ K₁ * ‖w‖) ∧
            (∀ w₁ ∈ M.tangentSpace x, ∀ w₂ ∈ M.tangentSpace x,
              ‖fderiv ℝ (fderiv ℝ (R.retract x)) u w₁ w₂‖ ≤ K₂ * ‖w₁‖ * ‖w₂‖)) ∧
          ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ δ x (v : E)) (Metric.ball 0 Δ_s) ∧
          δ x 0 = 0 ∧
          (∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ‖δ x v‖ < r ∧
            ‖v - P.proj x (B.op.adjoint (δ x v))‖ ≤ ε ∧
            B.op (R.retract x (v - P.proj x (B.op.adjoint (δ x v)))) = B.rhs ∧
            R.retract x (v - P.proj x (B.op.adjoint (δ x v))) ∈ feasibleSet M B ∧
            (constraintPartialDeriv R P B x v (δ x v)).IsInvertible ∧
            ‖(constraintPartialDeriv R P B x v (δ x v)).inverse‖ ≤ 2 * K_L) ∧
          (∀ v ∈ feasibleTangent M B x, ‖v‖ < Δ_s → ∀ δ' : Y, ‖δ'‖ ≤ r →
            ‖v - P.proj x (B.op.adjoint δ')‖ ≤ ε ∧
            (constraintPartialDeriv R P B x v δ').IsInvertible ∧
            ‖(constraintPartialDeriv R P B x v δ').inverse‖ ≤ 2 * K_L ∧
            (B.op (R.retract x (v - P.proj x (B.op.adjoint δ'))) = B.rhs → δ' = δ x v)) := by
  classical
  have h : S ⊆ feasibleSet M B ∧ Bornology.IsBounded S ∧ IsUniformlyCoercive P B ∧
      IsProjBoundedContinuous P ∧ IsRetractionUniformlyBounded R := ⟨hSf, hSb, hCoer, hP, hR⟩
  have h1 := (exists_uniformCorrection_contDiff R P B hSf hSb hCoer hP hR).choose_spec
  have h2 := h1.2.choose_spec
  obtain ⟨ε, hε, σ, hσ, K₁, hK₁, K₂, hK₂, K_P, hKP, K_L, hKL, hεσ, hspec⟩ := h2.2.choose_spec
  refine ⟨_, h1.1, _, h2.1, ε, hε, σ, hσ, K₁, hK₁, K₂, hK₂, K_P, hKP, K_L, hKL, _,
    by rw [uniformRetractRadius]; split_ifs; rfl,
    by rw [uniformCorrectionRadius]; split_ifs; rfl,
    by ext x v; rw [uniformCorrection]; split_ifs; rfl, hεσ, hspec⟩

/-- Uniform operator and derivative bounds on `uniformRetractRadius` and `uniformRetract`. -/
theorem uniformRetract_uniform_bounds {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ ε > 0, ∃ σ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∃ K_P > 0, ∃ K_L > 0, ε ≤ σ ∧
      ∀ x ∈ S, ‖P.proj x‖ ≤ K_P ∧ (couplingOp P B x).IsInvertible ∧
        ‖(couplingOp P B x).inverse‖ ≤ K_L ∧
        (∀ u ∈ M.tangentSpace x, ‖u‖ ≤ σ →
          (∀ w ∈ M.tangentSpace x, ‖fderiv ℝ (R.retract x) u w‖ ≤ K₁ * ‖w‖) ∧
          (∀ w₁ ∈ M.tangentSpace x, ∀ w₂ ∈ M.tangentSpace x,
            ‖fderiv ℝ (fderiv ℝ (R.retract x)) u w₁ w₂‖ ≤ K₂ * ‖w₁‖ * ‖w₂‖)) ∧
        (∀ v ∈ feasibleTangent M B x, ‖v‖ < uniformRetractRadius R P B S →
          ‖uniformCorrection R P B S x v‖ < uniformCorrectionRadius R P B S ∧
          ‖v - P.proj x (B.op.adjoint (uniformCorrection R P B S x v))‖ ≤ ε ∧
          B.op (uniformRetract R P B S x v) = B.rhs ∧
          uniformRetract R P B S x v ∈ feasibleSet M B ∧
          (constraintPartialDeriv R P B x v (uniformCorrection R P B S x v)).IsInvertible ∧
          ‖(constraintPartialDeriv R P B x v
            (uniformCorrection R P B S x v)).inverse‖ ≤ 2 * K_L) ∧
        (∀ v ∈ feasibleTangent M B x, ‖v‖ < uniformRetractRadius R P B S →
          ∀ δ' : Y, ‖δ'‖ ≤ uniformCorrectionRadius R P B S →
            ‖v - P.proj x (B.op.adjoint δ')‖ ≤ ε ∧
            (constraintPartialDeriv R P B x v δ').IsInvertible ∧
            ‖(constraintPartialDeriv R P B x v δ').inverse‖ ≤ 2 * K_L) := by
  obtain ⟨Δ_s, _, r, _, ε, hε, σ, hσ, K₁, hK₁, K₂, hK₂, K_P, hKP, K_L, hKL,
      δ, hΔeq, hreq, hδeq, hεσ, hspec⟩ := exists_uniformRetract_bounds R P B hSf hSb hCoer hP hR
  subst hΔeq hreq hδeq
  refine ⟨ε, hε, σ, hσ, K₁, hK₁, K₂, hK₂, K_P, hKP, K_L, hKL, hεσ, fun x hxS ↦ ?_⟩
  obtain ⟨hPx, hL, hKLx, hDR, _, _, hmain, huniq⟩ := hspec x hxS
  exact ⟨hPx, hL, hKLx, hDR, hmain, fun v hv hvΔ δ' hδ'r ↦
    ⟨(huniq v hv hvΔ δ' hδ'r).1, (huniq v hv hvΔ δ' hδ'r).2.1, (huniq v hv hvΔ δ' hδ'r).2.2.1⟩⟩

/-- Uniform tangent-argument estimate `(5.24)`: `‖v - P_x B^* δ_x(v)‖ ≤ ε ≤ σ` on `S`. -/
theorem uniform_norm_sub_proj_le {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ ε > 0, ∃ σ > 0, ε ≤ σ ∧
      ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ < uniformRetractRadius R P B S →
        ‖v - P.proj x (B.op.adjoint (uniformCorrection R P B S x v))‖ ≤ ε := by
  obtain ⟨ε, hε, σ, hσ, _, _, _, _, _, _, _, _, hεσ, hspec⟩ :=
    uniformRetract_uniform_bounds R P B hSf hSb hCoer hP hR
  exact ⟨ε, hε, σ, hσ, hεσ, fun x hxS v hv hvΔ ↦ ((hspec x hxS).2.2.2.2.1 v hv hvΔ).2.1⟩

/-- Full specification of `uniformCorrection` and `uniformRetract` (`C^2`, bounds, uniqueness). -/
theorem uniformRetract_spec {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ ε > 0, ∃ K_L > 0, ∀ x ∈ S,
      ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ uniformCorrection R P B S x (v : E))
        (Metric.ball 0 (uniformRetractRadius R P B S)) ∧
      ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ uniformRetract R P B S x (v : E))
        (Metric.ball 0 (uniformRetractRadius R P B S)) ∧
      uniformCorrection R P B S x 0 = 0 ∧ uniformRetract R P B S x 0 = x ∧
      (∀ v ∈ feasibleTangent M B x, ‖v‖ < uniformRetractRadius R P B S →
        ‖uniformCorrection R P B S x v‖ < uniformCorrectionRadius R P B S ∧
        ‖v - P.proj x (B.op.adjoint (uniformCorrection R P B S x v))‖ ≤ ε ∧
        B.op (uniformRetract R P B S x v) = B.rhs ∧
        uniformRetract R P B S x v ∈ feasibleSet M B ∧
        (constraintPartialDeriv R P B x v (uniformCorrection R P B S x v)).IsInvertible ∧
        ‖(constraintPartialDeriv R P B x v
          (uniformCorrection R P B S x v)).inverse‖ ≤ 2 * K_L) ∧
      (∀ v ∈ feasibleTangent M B x, ‖v‖ < uniformRetractRadius R P B S →
        ∀ δ' : Y, ‖δ'‖ ≤ uniformCorrectionRadius R P B S →
          B.op (R.retract x (v - P.proj x (B.op.adjoint δ'))) = B.rhs →
          δ' = uniformCorrection R P B S x v) := by
  obtain ⟨Δ_s, _, r, _, ε, hε, _, _, _, _, _, _, _, _, K_L, hKL,
      δ, hΔeq, hreq, hδeq, _, hspec⟩ := exists_uniformRetract_bounds R P B hSf hSb hCoer hP hR
  subst hΔeq hreq hδeq; refine ⟨ε, hε, K_L, hKL, fun x hxS ↦ ?_⟩
  obtain ⟨_, _, _, _, hcd, h0, hmain, huniq⟩ := hspec x hxS; have hxF := hSf hxS
  let L : Y →L[ℝ] E := (P.proj x).comp B.op.adjoint
  exact ⟨hcd,
    (R.contDiff x hxF.1).contDiffOn.comp ((feasibleTangent M B x).subtypeL.contDiff.contDiffOn.sub
      (L.contDiff.contDiffOn.comp hcd fun _ _ ↦ Set.mem_univ _)) fun _ _ ↦ Set.mem_univ _,
    h0, by rw [uniformRetract_def, h0, map_zero, map_zero, sub_zero, R.retract_zero x hxF.1],
    hmain, fun v hv hvΔ δ' hδ'r hBeq ↦ (huniq v hv hvΔ δ' hδ'r).2.2.2 hBeq⟩

end UniformRadiusTheorems

section BridgeToSections3And4

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Near `0`, `uniformRetract R P B S x` agrees eventually with `feasibleRetract R P B x`. -/
theorem uniformRetract_eventuallyEq_feasibleRetract {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S) :
    (fun v : feasibleTangent M B x ↦ uniformRetract R P B S x (v : E)) =ᶠ[𝓝 0]
      fun v : feasibleTangent M B x ↦ feasibleRetract R P B x (v : E) := by
  have hxF := hSf hx; have hL := hCoer.isCouplingInvertible x hxF
  have himp := implicitCorrection_spec R P B hxF hL; have hrx := implicitRadius_pos R P B hxF hL
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  have ht : Tendsto (fun v : feasibleTangent M B x ↦ implicitCorrection R P B x (v : E))
      (𝓝 0) (𝓝 0) := by
    simpa only [ZeroMemClass.coe_zero, himp.2.1] using
      (himp.1.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hrx)).tendsto
  filter_upwards [Metric.ball_mem_nhds 0 (uniformRetractRadius_pos R P B hSf hSb hCoer hP hR),
    Metric.ball_mem_nhds 0 hrx, (ht.eventually (Metric.ball_mem_nhds 0
      (uniformCorrectionRadius_pos R P B hSf hSb hCoer hP hR))).mono fun v hv ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hv] with v hvΔ hvrx hvδ
  rw [Metric.mem_ball, dist_zero_right] at hvΔ hvrx
  have hsolve := (himp.2.2 (v : E) v.2 hvrx).1; rw [feasibleRetract_def] at hsolve
  rw [uniformRetract_def, feasibleRetract_def,
    (hspec x hx).2.2.2.2.2 (v : E) v.2 hvΔ (implicitCorrection R P B x (v : E)) hvδ.le hsolve]

/-- The uniform lifted objective `v ↦ J(R_x^B(v))` is `C^2` on `V_x^B(Δ_s)` for every `x ∈ S`. -/
theorem contDiffOn_uniformPullbackSub (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S) :
    ContDiffOn ℝ 2 (fun v : feasibleTangent M B x ↦ J.val (uniformRetract R P B S x (v : E)))
      (Metric.ball 0 (uniformRetractRadius R P B S)) := by
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  exact J.contDiff.contDiffOn.comp (hspec x hx).2.1 fun _ _ ↦ Set.mem_univ _

/-- Gradient of `v ↦ J(uniformRetract R P B S x v)` at `0` equals `pullbackGrad J R P B x`. -/
theorem hasGradientAt_uniformPullbackSub_zero (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B (hSf hx).1
    HasGradientAt (fun v : feasibleTangent M B x ↦ J.val (uniformRetract R P B S x (v : E)))
      (pullbackGrad J R P B x) 0 := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B (hSf hx).1
  have hgrad : HasGradientAt (pullbackSub J R P B x) (pullbackGrad J R P B x) 0 := by
    rw [pullbackGrad_def]
    exact ((contDiffAt_pullbackSub_zero J R P B (hSf hx)
      (hCoer.isCouplingInvertible x (hSf hx))).differentiableAt (by decide)).hasGradientAt
  exact hgrad.congr_of_eventuallyEq
    ((uniformRetract_eventuallyEq_feasibleRetract R P B hSf hSb hCoer hP hR hx).mono fun v hv ↦ by
      dsimp only at hv ⊢; rw [pullbackSub_apply, pullbackObj_def, hv])

/-- Ambient gradient of `J ∘ uniformRetract` at `0` equals `riemannianGrad J M B x`. -/
theorem gradient_uniformPullbackSub_zero_coe (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B (hSf hx).1
    ((gradient (fun v : feasibleTangent M B x ↦ J.val (uniformRetract R P B S x (v : E))) 0 :
        feasibleTangent M B x) : E) = riemannianGrad J M B x := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B (hSf hx).1
  exact (congrArg Subtype.val
    (hasGradientAt_uniformPullbackSub_zero J R P B hSf hSb hCoer hP hR hx).gradient).trans
    (pullbackGrad_coe_eq_riemannianGrad J R P B (hSf hx) (hCoer.isCouplingInvertible x (hSf hx)))

/-- Hessian `fderiv ℝ (gradient (J ∘ uniformRetract)) 0` equals `pullbackHessOp J R P B x`. -/
theorem fderiv_gradient_uniformPullbackSub_zero (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B (hSf hx).1
    fderiv ℝ (gradient
      (fun v : feasibleTangent M B x ↦ J.val (uniformRetract R P B S x (v : E)))) 0 =
      pullbackHessOp J R P B x := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B (hSf hx).1
  have hev : (fun v : feasibleTangent M B x ↦ J.val (uniformRetract R P B S x (v : E))) =ᶠ[𝓝 0]
      pullbackSub J R P B x :=
    (uniformRetract_eventuallyEq_feasibleRetract R P B hSf hSb hCoer hP hR hx).mono fun v hv ↦ by
      dsimp only at hv ⊢; rw [pullbackSub_apply, pullbackObj_def, hv]
  have hgrad_ev :
      gradient (fun v : feasibleTangent M B x ↦ J.val (uniformRetract R P B S x (v : E))) =ᶠ[𝓝 0]
        gradient (pullbackSub J R P B x) := by
    filter_upwards [hev.eventuallyEq_nhds] with v hv
    change (InnerProductSpace.toDual ℝ (feasibleTangent M B x)).symm (fderiv ℝ _ v) =
      (InnerProductSpace.toDual ℝ (feasibleTangent M B x)).symm (fderiv ℝ _ v)
    rw [hv.fderiv_eq]
  exact hgrad_ev.fderiv_eq.trans (pullbackHessOp_def J R P B x).symm

/-- Theorem 3.1 specialized to `uniformRetract R P B S` on `V_x^B(Δ_s)` for every `x ∈ S`. -/
theorem uniformRetract_second_deriv {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S)
    {v : E} (hv : v ∈ feasibleTangent M B x) :
    (∀ u ∈ feasibleTangent M B x, ‖u‖ < uniformRetractRadius R P B S →
      uniformRetract R P B S x u ∈ feasibleSet M B) ∧
    (let cB : ℝ → E := fun α ↦ uniformRetract R P B S x (α • v)
     cB 0 = x ∧ deriv cB 0 = v ∧
     iteratedDeriv 2 cB 0 = ambientCorrectionOp P B x (R.tangentSecondOrderOp x v v) ∧
     iteratedDeriv 2 cB 0 =
       ambientCorrectionOp P B x (iteratedDeriv 2 (fun α : ℝ ↦ R.retract x (α • v)) 0)) := by
  have hxF := hSf hx; obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  obtain ⟨hcd, _, h0, _, hmain, _⟩ := hspec x hx
  exact feasibleRetract_second_deriv_of_spec R P B hxF (hCoer.isCouplingInvertible x hxF)
    (uniformRetractRadius_pos R P B hSf hSb hCoer hP hR) hcd h0
    (fun u hu huΔ ↦ (hmain u hu huΔ).2.2.1) hv

end BridgeToSections3And4

end Papers.arxiv_2607_10861
