module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00298.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Beneficial Single-Example Data Deletion under Covariate Shift (`arXiv:2605.00298v1`)

Parametric integral smoothness of the population test risk `L(w) = ∫ ℓ(w; z) dP_test(z)`,
implicit-function differentiation of the deletion-path minimizer `w_i(t)`, expectation identity
for the first-order path derivative at `t = 0`, uniform Lipschitz and second-derivative curvature
bounds along `t ∈ [0, 1]`, and the main beneficial-deletion theorem for regularized empirical risk
minimization from Section VI and Appendix A of Budhraja, Gangrade, Olshevsky, and Saligrama,
*Data Deletion Can Help in Adaptive RL* (`arXiv:2605.00298v1`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_00298.gradient_testRisk`, `norm_gradient_testRisk_le`,
  `hessianOp_testRisk`, `norm_hessianOp_testRisk_le`, `contDiff_two_testRisk`: parametric integral
  differentiation and `C²` regularity of `testRisk ℓ P_test`.
* `Papers.arxiv_2605_00298.hasDerivAt_pathMinimizer`, `deriv_pathMinimizer`,
  `deriv_pathMinimizer_zero`, `norm_deriv_pathMinimizer_le`: two-sided derivative formula
  `w_i'(t) = H_{i,t}⁻¹ ∇ℓ(w_i(t); z_i)` and norm bound `‖w_i'(t)‖ ≤ G / α` on `[0, 1]`.
* `Papers.arxiv_2605_00298.hasDerivAt_pathTestLoss`, `expected_deriv_pathTestLoss_zero`,
  `deletionDescentScalar_eq_inner_gradient_regularizer`: path test-loss derivative `f_i'(t)` and
  expectation `(1 / N) ∑_i f_i'(0) = -(λ / N) D`.
* `Papers.arxiv_2605_00298.norm_deriv_pathMinimizer_sub_le`,
  `abs_deriv_pathTestLoss_sub_le`, `abs_hasDerivAt_deriv_pathTestLoss_le`,
  `differentiableAt_and_abs_deriv_deriv_pathTestLoss_le`: `C²` Lipschitz bound on `f_i'` and `C³`
  pointwise twice-differentiability with `|f_i''(t)| ≤ C`.
* `Papers.arxiv_2605_00298.beneficial_deletion`: strict decrease in expected post-deletion test
  loss `E_{i ~ U([N])}[L(ŵ_{-i})] < L(ŵ)` when `λ D > C N / 2` under `C²` assumptions alone.

## Source correspondence

* Section VI Assumptions `as:smooth`–`as:strong convexity` & Theorem `thm:main`
  (`root.tex:677-741`): `gradient_testRisk`–`contDiff_two_testRisk`,
  `deletionDescentScalar_eq_inner_gradient_regularizer`, `beneficial_deletion`.
* Appendix A Lemma `lem:wprime` (`eq:wprime`, `root.tex:1092-1119`): `hasDerivAt_pathMinimizer`,
  `deriv_pathMinimizer`, `deriv_pathMinimizer_zero`, `norm_deriv_pathMinimizer_le`.
* Appendix A Lemma `lem: first der bound` (`eq:Delta1`, `root.tex:1121-1145`):
  `hasDerivAt_pathTestLoss`, `deriv_pathTestLoss`, `expected_deriv_pathTestLoss_zero`.
* Appendix A Lemma `lem:second der bound` (`eq:second-bound`, `root.tex:1147-1228`):
  `norm_deriv_pathMinimizer_sub_le`, `abs_deriv_pathTestLoss_sub_le`,
  `abs_hasDerivAt_deriv_pathTestLoss_le`, `differentiableAt_deriv_pathMinimizer`,
  `differentiableAt_deriv_pathTestLoss`, `differentiableAt_and_abs_deriv_deriv_pathTestLoss_le`.
* Appendix A Proof of Theorem `thm:main` (`root.tex:1230-1272`): `deletionLossDiff_le`,
  `expected_deletionLossDiff_le`, `beneficial_deletion`.

## Formalization Notes

* Appendix A Lemma `lem:second der bound` (`root.tex:1179-1182`) invokes the third derivative
  `∇³F_{S,t,i}` under `C²` Lipschitz-Hessian assumptions (`as:smooth`, `as:reg`). Without `C³`,
  `f_i'` need not be pointwise differentiable everywhere on `[0, 1]` (see `Counterexamples.lean`),
  even though `f_i'` is `C`-Lipschitz on `[0, 1]` under `C²` alone (`abs_deriv_pathTestLoss_sub_le`)
  and Theorem `thm:main` (`beneficial_deletion`) holds unconditionally under `C²` via the
  Fundamental Theorem of Calculus. Under `C³`, `f_i'` is genuinely differentiable everywhere on
  `[0, 1]` with `|f_i''(t)| ≤ C` (`differentiableAt_and_abs_deriv_deriv_pathTestLoss_le`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ContDiff

/-! ### Parametric Integral Smoothness of Population Test Risk -/

private theorem aestronglyMeasurable_fderiv_apply {d : ℕ} {Z E : Type*}
    [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Z} {Φ : EuclideanSpace ℝ (Fin d) → Z → E}
    (hmeas : ∀ w, AEStronglyMeasurable (fun z ↦ Φ w z) μ)
    (hdiff : ∀ w z, DifferentiableAt ℝ (fun u ↦ Φ u z) w)
    (w v : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun u ↦ Φ u z) w v) μ := by
  let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hh_ne : ∀ n, h n ≠ 0 := fun n ↦ inv_ne_zero (by positivity)
  have hh_tendsto : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hh_ne)
    simpa [h, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n z ↦ (h n)⁻¹ • (Φ (w + h n • v) z - Φ w z))
    (fun n ↦ ((hmeas (w + h n • v)).sub (hmeas w)).const_smul (h n)⁻¹) ?_
  refine Eventually.of_forall fun z ↦ ?_
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (w + t • v) z) (fderiv ℝ (fun u ↦ Φ u z) w v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hdiff' : HasFDerivAt (fun u ↦ Φ u z) (fderiv ℝ (fun u ↦ Φ u z) w)
        (w + (0 : ℝ) • v) := by
      simpa using (hdiff w z).hasFDerivAt
    exact hdiff'.comp_hasDerivAt 0 hlin
  have hslope := hcomp.tendsto_slope_zero.comp hh_tendsto
  simpa [Function.comp_def, zero_add] using hslope

private theorem aestronglyMeasurable_gradient_loss {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : Measure Z} {G H β : ℝ}
    (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) μ)
    (w : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun z ↦ gradient (fun u ↦ ℓ u z) w) μ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoord : ∀ k : Fin d,
      AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun u ↦ ℓ u z) w (b k)) μ := fun k ↦
    aestronglyMeasurable_fderiv_apply (fun u ↦ (hInt u).aestronglyMeasurable)
      (fun u z ↦ ((hL.contDiff z).differentiable (by norm_num)).differentiableAt) w (b k)
  have hrepr : (fun z ↦ gradient (fun u ↦ ℓ u z) w) =
      fun z ↦ ∑ k : Fin d, (fderiv ℝ (fun u ↦ ℓ u z) w (b k)) • b k := by
    funext z
    symm
    have hsum := b.sum_repr' (gradient (fun u ↦ ℓ u z) w)
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdual : fderiv ℝ (fun u ↦ ℓ u z) w (b k) = ⟪b k, gradient (fun u ↦ ℓ u z) w⟫ := by
      rw [real_inner_comm]
      simp [gradient]
    rw [hdual]
  have hrepr_pi : (fun z ↦ gradient (fun u ↦ ℓ u z) w) =
      ∑ k : Fin d, fun z ↦ (fderiv ℝ (fun u ↦ ℓ u z) w (b k)) • b k := by
    rw [hrepr]
    funext z
    simp
  rw [hrepr_pi]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ (hcoord k).smul_const (b k)

private theorem aestronglyMeasurable_hessianOp_loss {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : Measure Z} {G H β : ℝ}
    (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) μ)
    (w : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun z ↦ hessianOp (fun u ↦ ℓ u z) w) μ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcol : ∀ k : Fin d,
      AEStronglyMeasurable (fun z ↦ hessianOp (fun u ↦ ℓ u z) w (b k)) μ := fun k ↦ by
    simpa [hessianOp_apply_eq_fderiv] using
      aestronglyMeasurable_fderiv_apply
        (fun u ↦ aestronglyMeasurable_gradient_loss hL hInt u)
        (fun u z ↦ (differentiable_gradient_of_contDiff_two (hL.contDiff z)).differentiableAt)
        w (b k)
  have hrepr : (fun z ↦ hessianOp (fun u ↦ ℓ u z) w) =
      ∑ k : Fin d, fun z ↦
        ContinuousLinearMap.smulRight (innerSL ℝ (b k)) (hessianOp (fun u ↦ ℓ u z) w (b k)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    simp only [Finset.sum_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    conv_lhs => rw [← b.sum_repr' v, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
  rw [hrepr]
  refine Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ ?_
  let L_k : EuclideanSpace ℝ (Fin d) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (innerSL ℝ (b k))
  exact L_k.continuous.comp_aestronglyMeasurable (hcol k)

private theorem hasFDerivAt_testRisk {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (testRisk ℓ P_test)
      (∫ z, fderiv ℝ (fun u ↦ ℓ u z) w ∂P_test) w := by
  have hmeas_grad := aestronglyMeasurable_gradient_loss hL hInt w
  have hmeas_fderiv : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun u ↦ ℓ u z) w) P_test := by
    have heq : (fun z ↦ fderiv ℝ (fun u ↦ ℓ u z) w) =
        fun z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (fun u ↦ ℓ u z) w) := by
      funext z
      simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous
      |>.comp_aestronglyMeasurable hmeas_grad
  rw [testRisk_def]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x z ↦ fderiv ℝ (fun u ↦ ℓ u z) x) (s := Set.univ) (bound := fun _ ↦ G)
    Filter.univ_mem (Eventually.of_forall fun x ↦ (hInt x).aestronglyMeasurable) (hInt w)
    hmeas_fderiv ?_ (integrable_const G) ?_
  · refine Eventually.of_forall fun z x _ ↦ ?_
    have hfg : fderiv ℝ (fun u ↦ ℓ u z) x =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (fun u ↦ ℓ u z) x) := by
      simp [gradient]
    rw [hfg, LinearIsometryEquiv.norm_map]
    exact hL.grad_norm_le x z
  · exact Eventually.of_forall fun z x _ ↦
      ((hL.contDiff z).differentiable (by norm_num)).differentiableAt.hasFDerivAt

/-- Gradient under the integral sign `∇L(w) = ∫ ∇ℓ(w; z) dP_test(z)` for the population test
risk. -/
theorem gradient_testRisk {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (testRisk ℓ P_test) w = ∫ z, gradient (fun u ↦ ℓ u z) w ∂P_test := by
  have hf := (hasFDerivAt_testRisk hL hInt w).fderiv
  let sym := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  change sym.toLinearIsometry (fderiv ℝ (testRisk ℓ P_test) w) = _
  rw [hf, ← sym.toLinearIsometry.integral_comp_comm]
  rfl

/-- Uniform gradient bound `‖∇L(w)‖ ≤ G` inherited by the population test risk. -/
theorem norm_gradient_testRisk_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (testRisk ℓ P_test) w‖ ≤ G := by
  rw [gradient_testRisk hL hInt w]
  have hint_norm : Integrable (fun z ↦ ‖gradient (fun u ↦ ℓ u z) w‖) P_test := by
    refine (integrable_const (max G 0)).mono'
      (aestronglyMeasurable_gradient_loss hL hInt w).norm ?_
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (hL.grad_norm_le w z).trans (le_max_left G 0)
  calc ‖∫ z, gradient (fun u ↦ ℓ u z) w ∂P_test‖
      ≤ ∫ z, ‖gradient (fun u ↦ ℓ u z) w‖ ∂P_test := norm_integral_le_integral_norm _
    _ ≤ ∫ _, G ∂P_test := integral_mono hint_norm (integrable_const G) fun z ↦ hL.grad_norm_le w z
    _ = G := by simp

private theorem integrable_hessianOp_loss {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ hessianOp (fun u ↦ ℓ u z) w) P_test := by
  refine (integrable_const (max H 0)).mono' (aestronglyMeasurable_hessianOp_loss hL hInt w) ?_
  exact Eventually.of_forall fun z ↦ (hL.hessian_norm_le w z).trans (le_max_left H 0)

private theorem hasFDerivAt_gradient_testRisk {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient (testRisk ℓ P_test))
      (∫ z, hessianOp (fun u ↦ ℓ u z) w ∂P_test) w := by
  have hgrad_eq : gradient (testRisk ℓ P_test) =
      fun x ↦ ∫ z, gradient (fun u ↦ ℓ u z) x ∂P_test := by
    funext x; exact gradient_testRisk hL hInt x
  have hint_grad : Integrable (fun z ↦ gradient (fun u ↦ ℓ u z) w) P_test := by
    refine (integrable_const (max G 0)).mono' (aestronglyMeasurable_gradient_loss hL hInt w) ?_
    exact Eventually.of_forall fun z ↦ (hL.grad_norm_le w z).trans (le_max_left G 0)
  rw [hgrad_eq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x z ↦ hessianOp (fun u ↦ ℓ u z) x) (s := Set.univ) (bound := fun _ ↦ H)
    Filter.univ_mem
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_gradient_loss hL hInt x)
    hint_grad (aestronglyMeasurable_hessianOp_loss hL hInt w)
    (Eventually.of_forall fun z x _ ↦ hL.hessian_norm_le x z)
    (integrable_const H) ?_
  exact Eventually.of_forall fun z x _ ↦ by
    rw [hessianOp_apply_eq_fderiv]
    exact (differentiable_gradient_of_contDiff_two (hL.contDiff z)).differentiableAt.hasFDerivAt

/-- Operator-valued Hessian integral identity `∇²L(w) = ∫ ∇²ℓ(w; z) dP_test(z)` for the population
test risk. -/
theorem hessianOp_testRisk_eq_integral {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (testRisk ℓ P_test) w = ∫ z, hessianOp (fun u ↦ ℓ u z) w ∂P_test := by
  rw [hessianOp_apply_eq_fderiv]
  exact (hasFDerivAt_gradient_testRisk hL hInt w).fderiv

/-- Vector-applied Hessian integral identity `∇²L(w) v = ∫ ∇²ℓ(w; z) v dP_test(z)` for the
population test risk. -/
theorem hessianOp_testRisk {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w v : EuclideanSpace ℝ (Fin d)) :
    hessianOp (testRisk ℓ P_test) w v = ∫ z, hessianOp (fun u ↦ ℓ u z) w v ∂P_test := by
  rw [hessianOp_testRisk_eq_integral hL hInt w,
    ContinuousLinearMap.integral_apply (integrable_hessianOp_loss hL hInt w) v]

/-- Uniform Hessian operator-norm bound `‖∇²L(w)‖_op ≤ H` inherited by the population test risk. -/
theorem norm_hessianOp_testRisk_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOp (testRisk ℓ P_test) w‖ ≤ H := by
  rw [hessianOp_testRisk_eq_integral hL hInt w]
  calc ‖∫ z, hessianOp (fun u ↦ ℓ u z) w ∂P_test‖
      ≤ ∫ z, ‖hessianOp (fun u ↦ ℓ u z) w‖ ∂P_test := norm_integral_le_integral_norm _
    _ ≤ ∫ _, H ∂P_test := integral_mono (integrable_hessianOp_loss hL hInt w).norm
        (integrable_const H) fun z ↦ hL.hessian_norm_le w z
    _ = H := by simp

/-- Twice continuous differentiability `ContDiff ℝ 2 (testRisk ℓ P_test)` of the population test
risk under smooth loss and integrability. -/
theorem contDiff_two_testRisk {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β : ℝ} (hL : SmoothLoss ℓ G H β) (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test) :
    ContDiff ℝ 2 (testRisk ℓ P_test) := by
  have hdiff_L : Differentiable ℝ (testRisk ℓ P_test) := fun w ↦
    (hasFDerivAt_testRisk hL hInt w).differentiableAt
  have hdiff_grad : Differentiable ℝ (gradient (testRisk ℓ P_test)) := fun w ↦
    (hasFDerivAt_gradient_testRisk hL hInt w).differentiableAt
  have hcont_hess : Continuous (fderiv ℝ (gradient (testRisk ℓ P_test))) := by
    refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
    refine ⟨ε / (β + 1), div_pos hε (by linarith [hL.β_nonneg]), fun u hu ↦ ?_⟩
    rw [dist_eq_norm, ← hessianOp_apply_eq_fderiv, ← hessianOp_apply_eq_fderiv,
      hessianOp_testRisk_eq_integral hL hInt u, hessianOp_testRisk_eq_integral hL hInt w,
      ← integral_sub (integrable_hessianOp_loss hL hInt u) (integrable_hessianOp_loss hL hInt w)]
    have hdiff_int := (integrable_hessianOp_loss hL hInt u).sub
      (integrable_hessianOp_loss hL hInt w)
    have hle : ‖∫ z, (hessianOp (fun y ↦ ℓ y z) u - hessianOp (fun y ↦ ℓ y z) w) ∂P_test‖ ≤
        β * ‖u - w‖ := by
      calc ‖∫ z, (hessianOp (fun y ↦ ℓ y z) u - hessianOp (fun y ↦ ℓ y z) w) ∂P_test‖
          ≤ ∫ z, ‖hessianOp (fun y ↦ ℓ y z) u - hessianOp (fun y ↦ ℓ y z) w‖ ∂P_test :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, β * ‖u - w‖ ∂P_test := integral_mono hdiff_int.norm
            (integrable_const _) fun z ↦ hL.hessian_lipschitz u w z
        _ = β * ‖u - w‖ := by simp
    rw [dist_eq_norm] at hu
    have hβpos : 0 < β + 1 := by linarith [hL.β_nonneg]
    have hmul : (β + 1) * ‖u - w‖ < ε := by
      simpa [mul_comm] using (lt_div_iff₀ hβpos).mp hu
    nlinarith [norm_nonneg (u - w), hL.β_nonneg]
  have hC1_grad : ContDiff ℝ 1 (gradient (testRisk ℓ P_test)) :=
    contDiff_one_iff_fderiv.mpr ⟨hdiff_grad, hcont_hess⟩
  have hC1_fderiv : ContDiff ℝ 1 (fderiv ℝ (testRisk ℓ P_test)) := by
    have heq : fderiv ℝ (testRisk ℓ P_test) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ∘
          gradient (testRisk ℓ P_test) := by
      funext w
      simp [gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).contDiff.comp hC1_grad
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (testRisk ℓ P_test)
  exact contDiff_succ_iff_fderiv.mpr ⟨hdiff_L, by simp, hC1_fderiv⟩

/-! ### Path Minimizer Derivative and Norm Bound -/

private theorem hasDerivAt_pathMinimizer_of_open_nhd {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) {t₀ : ℝ}
    (ht_lo : -(α / (2 * (max H 0 + 1))) < t₀)
    (ht_hi : t₀ < 1 + α / (2 * (max H 0 + 1))) :
    HasDerivAt (pathMinimizer ℓ R lam S i)
      (hessianInv (pathObjective ℓ R lam S i t₀) (pathMinimizer ℓ R lam S i t₀)
        (gradient (fun w ↦ ℓ w (S i)) (pathMinimizer ℓ R lam S i t₀))) t₀ := by
  let δ : ℝ := α / (2 * (max H 0 + 1))
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hU_nhds : U ∈ 𝓝 t₀ := Ioo_mem_nhds ht_lo ht_hi
  have hα2 : 0 < α / 2 := half_pos hα
  let w := pathMinimizer ℓ R lam S i
  let w₀ := w t₀
  let F := pathObjective ℓ R lam S i
  let g := fun u ↦ gradient (fun x ↦ ℓ x (S i)) u
  have hSC_U : ∀ s ∈ U, IsStronglyConvexHessian (F s) (α / 2) := fun s hs ↦
    stronglyConvex_pathObjective_of_open_nhd hL hR hSC hα S i hs.1 hs.2
  have hgrad_zero : ∀ s ∈ U, gradient (F s) (w s) = 0 := fun s hs ↦ by
    have hw_eq : w s = globalMinimizer (F s) := by simp [w, F, pathMinimizer_def]
    rw [hw_eq]
    exact gradient_globalMinimizer (contDiff_pathObjective hL hR lam S i s) (hSC_U s hs) hα2
  have ht₀_U : t₀ ∈ U := ⟨ht_lo, ht_hi⟩
  have hlip_U : ∀ s ∈ U, ‖w s - w₀‖ ≤ (2 * max G 0 / α) * |s - t₀| := by
    intro s hs
    have hlb := gradient_norm_lower_bound_of_stronglyConvex
      (contDiff_pathObjective hL hR lam S i s) (hSC_U s hs) w₀ (w s)
    have hdiff_grad : gradient (F s) (w s) - gradient (F s) w₀ = (s - t₀) • g w₀ := by
      rw [hgrad_zero s hs, zero_sub]
      have h1 := gradient_pathObjective hL hR lam S i s w₀
      have h2 := gradient_pathObjective hL hR lam S i t₀ w₀
      rw [hgrad_zero t₀ ht₀_U] at h2
      have hsub : gradient (empiricalObjective ℓ R lam S) w₀ = t₀ • g w₀ :=
        sub_eq_zero.mp h2.symm
      rw [h1, hsub, neg_sub, ← sub_smul]
    rw [hdiff_grad, norm_smul, Real.norm_eq_abs] at hlb
    have hg_le : ‖g w₀‖ ≤ max G 0 := (hL.grad_norm_le w₀ (S i)).trans (le_max_left G 0)
    have h1 : α / 2 * ‖w s - w₀‖ ≤ |s - t₀| * max G 0 :=
      hlb.trans (mul_le_mul_of_nonneg_left hg_le (abs_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  have hw_bigO : (fun s ↦ w s - w₀) =O[𝓝 t₀] (fun s ↦ s - t₀) := by
    refine IsBigO.of_bound (2 * max G 0 / α) ?_
    filter_upwards [hU_nhds] with s hs
    simpa [Real.norm_eq_abs] using hlip_U s hs
  have hw_tendsto : Tendsto w (𝓝 t₀) (𝓝 w₀) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact hw_bigO.trans_tendsto (by simpa using (tendsto_id (x := 𝓝 t₀)).sub_const t₀)
  have hfderiv_F₀ : HasFDerivAt (gradient (F t₀)) (hessianOp (F t₀) w₀) w₀ := by
    rw [hessianOp_apply_eq_fderiv]
    exact (differentiable_gradient_of_contDiff_two
      (contDiff_pathObjective hL hR lam S i t₀)).differentiableAt.hasFDerivAt
  have ho1 : (fun s ↦ gradient (F t₀) (w s) - hessianOp (F t₀) w₀ (w s - w₀)) =o[𝓝 t₀]
      (fun s ↦ s - t₀) := by
    have hcomp := (hfderiv_F₀.isLittleO.comp_tendsto hw_tendsto).trans_isBigO hw_bigO
    have hw₀_grad : gradient (F t₀) w₀ = 0 := hgrad_zero t₀ ht₀_U
    simpa [Function.comp_def, hw₀_grad, map_sub] using hcomp
  have hg_cont : Continuous g := contDiff_one_gradient_of_contDiff_two (hL.contDiff (S i))
    |>.continuous
  have ho2 : (fun s ↦ (s - t₀) • (g (w s) - g w₀)) =o[𝓝 t₀] (fun s ↦ s - t₀) := by
    have hg_o : (fun s ↦ g (w s) - g w₀) =o[𝓝 t₀] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      simpa using (hg_cont.tendsto w₀).comp hw_tendsto |> tendsto_sub_nhds_zero_iff.mpr
    simpa using (isBigO_refl (fun s : ℝ ↦ s - t₀) (𝓝 t₀)).smul_isLittleO hg_o
  have hgrad_rel : (fun s ↦ gradient (F t₀) (w s)) =ᶠ[𝓝 t₀] fun s ↦ (s - t₀) • g (w s) := by
    filter_upwards [hU_nhds] with s hs
    have h1 := gradient_pathObjective hL hR lam S i t₀ (w s)
    have h2 := gradient_pathObjective hL hR lam S i s (w s)
    rw [hgrad_zero s hs] at h2
    have hsub : gradient (empiricalObjective ℓ R lam S) (w s) = s • g (w s) :=
      sub_eq_zero.mp h2.symm
    rw [h1, hsub, ← sub_smul]
  have ho3 : (fun s ↦ hessianOp (F t₀) w₀ (w s - w₀) - (s - t₀) • g w₀) =o[𝓝 t₀]
      (fun s ↦ s - t₀) := by
    have ho1' : (fun s ↦ (s - t₀) • g (w s) - hessianOp (F t₀) w₀ (w s - w₀)) =o[𝓝 t₀]
        (fun s ↦ s - t₀) :=
      ho1.congr' (hgrad_rel.sub (EventuallyEq.refl _ _)) (EventuallyEq.refl _ _)
    have hsub := ho2.sub ho1'
    refine hsub.congr' ?_ (EventuallyEq.refl _ _)
    refine Eventually.of_forall fun s ↦ ?_
    simp [smul_sub]
  let Hinv := hessianInv (F t₀) w₀
  have ho4 := (Hinv.isBigO_comp _ _).trans_isLittleO ho3
  rw [hasDerivAt_iff_isLittleO]
  refine ho4.congr' ?_ (EventuallyEq.refl _ _)
  refine Eventually.of_forall fun s ↦ ?_
  dsimp only
  rw [Hinv.map_sub, Hinv.map_smul, hessianInv_hessianOp (hSC_U t₀ ht₀_U) hα2 w₀ (w s - w₀)]

/-- Two-sided derivative formula `w_i'(t) = H_{i,t}⁻¹ ∇ℓ(w_i(t); z_i)` for the deletion-path
minimizer at every `t ∈ [0, 1]`, including the endpoints `t = 0` and `t = 1`. -/
theorem hasDerivAt_pathMinimizer {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (pathMinimizer ℓ R lam S i)
      (hessianInv (pathObjective ℓ R lam S i t) (pathMinimizer ℓ R lam S i t)
        (gradient (fun w ↦ ℓ w (S i)) (pathMinimizer ℓ R lam S i t))) t := by
  have hδ : 0 < α / (2 * (max H 0 + 1)) := by positivity
  exact hasDerivAt_pathMinimizer_of_open_nhd hL hR hSC hα S i
    (by linarith [ht.1]) (by linarith [ht.2])

/-- Explicit formula `deriv (w_i) t = H_{i,t}⁻¹ ∇ℓ(w_i(t); z_i)` on `[0, 1]`. -/
theorem deriv_pathMinimizer {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deriv (pathMinimizer ℓ R lam S i) t =
      hessianInv (pathObjective ℓ R lam S i t) (pathMinimizer ℓ R lam S i t)
        (gradient (fun w ↦ ℓ w (S i)) (pathMinimizer ℓ R lam S i t)) :=
  (hasDerivAt_pathMinimizer hL hR hSC hα S i ht).deriv

/-- Initial velocity formula `w_i'(0) = H_0⁻¹ ∇ℓ(ŵ; z_i)` at `t = 0`. -/
theorem deriv_pathMinimizer_zero {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) :
    deriv (pathMinimizer ℓ R lam S i) 0 =
      hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
        (gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simpa using deriv_pathMinimizer hL hR hSC hα S i h0

/-- Uniform velocity bound `‖w_i'(t)‖ ≤ G / α` along `[0, 1]`. -/
theorem norm_deriv_pathMinimizer_le {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖deriv (pathMinimizer ℓ R lam S i) t‖ ≤ G / α := by
  rw [deriv_pathMinimizer hL hR hSC hα S i ht]
  have hSC_t := stronglyConvex_pathObjective_of_mem_Icc hL hR hSC S i ht
  have hinv := norm_hessianInv_le hSC_t hα (pathMinimizer ℓ R lam S i t)
  have hgrad := hL.grad_norm_le (pathMinimizer ℓ R lam S i t) (S i)
  calc ‖hessianInv (pathObjective ℓ R lam S i t) (pathMinimizer ℓ R lam S i t)
        (gradient (fun w ↦ ℓ w (S i)) (pathMinimizer ℓ R lam S i t))‖
      ≤ ‖hessianInv (pathObjective ℓ R lam S i t) (pathMinimizer ℓ R lam S i t)‖ *
          ‖gradient (fun w ↦ ℓ w (S i)) (pathMinimizer ℓ R lam S i t)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 / α) * G := mul_le_mul hinv hgrad (norm_nonneg _) (by positivity)
    _ = G / α := one_div_mul_eq_div α G

/-- `(G / α)`-Lipschitz continuity `‖w_i(t) - w_i(s)‖ ≤ (G / α) |t - s|` of the deletion-path
minimizer on `[0, 1]`. -/
theorem norm_pathMinimizer_sub_le {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖pathMinimizer ℓ R lam S i t - pathMinimizer ℓ R lam S i s‖ ≤ G / α * |t - s| := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun r hr ↦ (hasDerivAt_pathMinimizer hL hR hSC hα S i hr).differentiableAt)
    (fun r hr ↦ norm_deriv_pathMinimizer_le hL hR hSC hα S i hr) hs ht
  simpa [Real.norm_eq_abs] using h

/-! ### Expected First-Order Derivative along the Deletion Path -/

private theorem hasDerivAt_pathTestLoss_of_open_nhd {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) (i : Fin N) {t : ℝ}
    (ht_lo : -(α / (2 * (max H 0 + 1))) < t)
    (ht_hi : t < 1 + α / (2 * (max H 0 + 1))) :
    HasDerivAt (pathTestLoss ℓ R P_test lam S i)
      ⟪gradient (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i t),
        deriv (pathMinimizer ℓ R lam S i) t⟫ t := by
  have hw := hasDerivAt_pathMinimizer_of_open_nhd hL hR hSC hα S i ht_lo ht_hi
  have hw' : HasDerivAt (pathMinimizer ℓ R lam S i) (deriv (pathMinimizer ℓ R lam S i) t) t := by
    rwa [hw.deriv]
  have hL_diff : DifferentiableAt ℝ (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i t) :=
    ((contDiff_two_testRisk hL hInt).differentiable (by norm_num)).differentiableAt
  have hcomp := hL_diff.hasFDerivAt.comp_hasDerivAt t hw'
  have hinner : fderiv ℝ (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i t)
      (deriv (pathMinimizer ℓ R lam S i) t) =
      ⟪gradient (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i t),
        deriv (pathMinimizer ℓ R lam S i) t⟫ := by
    simp [gradient]
  rw [pathTestLoss_def, ← hinner]
  exact hcomp

/-- Chain-rule derivative `f_i'(t) = ⟨∇L(w_i(t)), w_i'(t)⟩` of the deletion-path test loss on
`[0, 1]`. -/
theorem hasDerivAt_pathTestLoss {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (pathTestLoss ℓ R P_test lam S i)
      ⟪gradient (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i t),
        deriv (pathMinimizer ℓ R lam S i) t⟫ t := by
  have hδ : 0 < α / (2 * (max H 0 + 1)) := by positivity
  exact hasDerivAt_pathTestLoss_of_open_nhd hL hR hSC hα hInt S i
    (by linarith [ht.1]) (by linarith [ht.2])

/-- Explicit formula `deriv (f_i) t = ⟨∇L(w_i(t)), w_i'(t)⟩` on `[0, 1]`. -/
theorem deriv_pathTestLoss {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deriv (pathTestLoss ℓ R P_test lam S i) t =
      ⟪gradient (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i t),
        deriv (pathMinimizer ℓ R lam S i) t⟫ :=
  (hasDerivAt_pathTestLoss hL hR hSC hα hInt S i ht).deriv

/-- Expected first-order derivative identity
`(1 / N) ∑_{i=1}^N f_i'(0) = -(λ / N) D` at `t = 0`. -/
theorem expected_deriv_pathTestLoss_zero {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hα : 0 < α)
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, deriv (pathTestLoss ℓ R P_test lam S i) 0 =
      -(lam / (N : ℝ)) * deletionDescentScalar ℓ R P_test lam S := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  apply mul_left_cancel₀ hN_ne
  rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
  have hsum : ∑ i : Fin N, deriv (pathTestLoss ℓ R P_test lam S i) 0 =
      -lam * deletionDescentScalar ℓ R P_test lam S := by
    calc ∑ i : Fin N, deriv (pathTestLoss ℓ R P_test lam S i) 0
        = ∑ i : Fin N, ⟪gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S),
            hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
              (gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S))⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [deriv_pathTestLoss hL hR hSC hα hInt S i h0, pathMinimizer_zero,
            deriv_pathMinimizer_zero hL hR hSC hα S i]
      _ = ⟪gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S),
            hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
              (∑ i : Fin N, gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S))⟫ := by
          rw [← inner_sum, map_sum]
      _ = -lam * deletionDescentScalar ℓ R P_test lam S := by
          rw [deletionDescentScalar_def, map_smul, inner_smul_right]
          field_simp [hlam_ne]
  rw [hsum]
  field_simp [hN_ne]

/-- Equivalent regularizer-gradient form `D = ⟨∇L(ŵ), H_0⁻¹ ∇R(ŵ)⟩` of the deletion descent
scalar using first-order optimality `∇F_S(ŵ) = 0`. -/
theorem deletionDescentScalar_eq_inner_gradient_regularizer {d N : ℕ} {Z : Type*}
    [MeasurableSpace Z] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {P_test : Measure Z}
    {G H β H_R β_R lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α)
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (S : Fin N → Z) :
    deletionDescentScalar ℓ R P_test lam S =
      ⟪gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S),
        hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
          (gradient R (fullMinimizer ℓ R lam S))⟫ := by
  have hopt : gradient (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S) = 0 := by
    rw [fullMinimizer_def]
    exact gradient_globalMinimizer (contDiff_empiricalObjective hL hR lam S)
      ((allSamplesStronglyConvex_iff _ _ _ _).mp hSC N S) hα
  rw [gradient_empiricalObjective hL hR lam S] at hopt
  have hsum : ∑ i : Fin N, gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S) =
      -(lam • gradient R (fullMinimizer ℓ R lam S)) := eq_neg_of_add_eq_zero_left hopt
  have hsmul : (-1 / lam) • ∑ i : Fin N, gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S) =
      gradient R (fullMinimizer ℓ R lam S) := by
    rw [hsum, smul_neg, smul_smul]
    have h1 : -((-1 / lam) * lam) = 1 := by field_simp [hlam.ne']
    rw [← neg_smul, h1, one_smul]
  rw [deletionDescentScalar_def, hsmul]

/-! ### Uniform Lipschitz First-Derivative and Curvature Bounds -/

private theorem norm_gradient_sub_le_of_hessianOp_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℝ}
    (hf : ContDiff ℝ 2 f) (hH : ∀ w, ‖hessianOp f w‖ ≤ H)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f u - gradient f v‖ ≤ H * ‖u - v‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (differentiable_gradient_of_contDiff_two hf).differentiableAt)
    (fun x _ ↦ by rw [← hessianOp_apply_eq_fderiv]; exact hH x) (Set.mem_univ v) (Set.mem_univ u)

private theorem norm_pathHessian_sub_le {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α) (hlam : 0 ≤ lam)
    (S : Fin N → Z) (i : Fin N) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t‖ ≤
      (H + ((N : ℝ) * β + lam * β_R) * (G / α)) * |t - s| := by
  let w := pathMinimizer ℓ R lam S i
  have h1 : hessianOp (pathObjective ℓ R lam S i s) (w s) -
      hessianOp (pathObjective ℓ R lam S i t) (w s) =
      (t - s) • hessianOp (fun u ↦ ℓ u (S i)) (w s) := by
    rw [hessianOp_pathObjective hL hR lam S i s (w s),
      hessianOp_pathObjective hL hR lam S i t (w s)]
    rw [sub_sub_sub_cancel_left, ← sub_smul]
  have hnorm1 : ‖hessianOp (pathObjective ℓ R lam S i s) (w s) -
      hessianOp (pathObjective ℓ R lam S i t) (w s)‖ ≤ H * |t - s| := by
    rw [h1, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL.hessian_norm_le (w s) (S i)) (abs_nonneg _)
  have hdecomp : ∀ u, hessianOp (pathObjective ℓ R lam S i t) u =
      (∑ j : Fin N, (if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) u) +
        lam • hessianOp R u := by
    intro u
    classical
    rw [hessianOp_pathObjective hL hR lam S i t u, hessianOp_empiricalObjective hL hR lam S u]
    have hsplit : ∑ j : Fin N, (if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) u =
        (∑ j : Fin N, hessianOp (fun x ↦ ℓ x (S j)) u) -
          t • hessianOp (fun x ↦ ℓ x (S i)) u := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ hessianOp (fun x ↦ ℓ x (S j)) u)
          (Finset.mem_univ i)]
      simp only [↓reduceIte, sub_smul, one_smul]
      have herase : ∑ x ∈ Finset.univ.erase i,
          (if x = i then (1 : ℝ) - t else 1) • hessianOp (fun y ↦ ℓ y (S x)) u =
          ∑ x ∈ Finset.univ.erase i, hessianOp (fun y ↦ ℓ y (S x)) u := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]
      rw [herase]; abel
    rw [hsplit]; abel
  have hnorm2 : ‖hessianOp (pathObjective ℓ R lam S i t) (w s) -
      hessianOp (pathObjective ℓ R lam S i t) (w t)‖ ≤
      ((N : ℝ) * β + lam * β_R) * ‖w s - w t‖ := by
    rw [hdecomp (w s), hdecomp (w t), add_sub_add_comm, ← Finset.sum_sub_distrib, ← smul_sub]
    have hsum_le : ‖∑ j : Fin N, ((if j = i then 1 - t else 1) •
        hessianOp (fun x ↦ ℓ x (S j)) (w s) -
        (if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w t))‖ ≤
        (N : ℝ) * (β * ‖w s - w t‖) := by
      calc ‖∑ j : Fin N, ((if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w s) -
              (if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w t))‖
          ≤ ∑ j : Fin N, ‖(if j = i then 1 - t else 1) •
              (hessianOp (fun x ↦ ℓ x (S j)) (w s) - hessianOp (fun x ↦ ℓ x (S j)) (w t))‖ := by
            refine (norm_sum_le Finset.univ _).trans_eq ?_
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← smul_sub]
        _ ≤ ∑ _ : Fin N, (β * ‖w s - w t‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hc : |if j = i then 1 - t else 1| ≤ 1 := by
              split_ifs
              · rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
              · simp
            calc |if j = i then 1 - t else 1| *
                  ‖hessianOp (fun x ↦ ℓ x (S j)) (w s) - hessianOp (fun x ↦ ℓ x (S j)) (w t)‖
                ≤ 1 * (β * ‖w s - w t‖) :=
                  mul_le_mul hc (hL.hessian_lipschitz (w s) (w t) (S j)) (norm_nonneg _) zero_le_one
              _ = β * ‖w s - w t‖ := one_mul _
        _ = (N : ℝ) * (β * ‖w s - w t‖) := by simp
    have hreg_le : ‖lam • (hessianOp R (w s) - hessianOp R (w t))‖ ≤ lam * (β_R * ‖w s - w t‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
      exact mul_le_mul_of_nonneg_left (hR.hessian_lipschitz (w s) (w t)) hlam
    calc ‖(∑ j : Fin N, ((if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w s) -
            (if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w t))) +
          lam • (hessianOp R (w s) - hessianOp R (w t))‖
        ≤ ‖∑ j : Fin N, ((if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w s) -
            (if j = i then 1 - t else 1) • hessianOp (fun x ↦ ℓ x (S j)) (w t))‖ +
          ‖lam • (hessianOp R (w s) - hessianOp R (w t))‖ := norm_add_le _ _
      _ ≤ (N : ℝ) * (β * ‖w s - w t‖) + lam * (β_R * ‖w s - w t‖) := add_le_add hsum_le hreg_le
      _ = ((N : ℝ) * β + lam * β_R) * ‖w s - w t‖ := by ring
  have hw_lip : ‖w s - w t‖ ≤ G / α * |t - s| := by
    rw [abs_sub_comm]
    exact norm_pathMinimizer_sub_le hL hR hSC hα S i hs ht
  have hβ_bar_nonneg : 0 ≤ (N : ℝ) * β + lam * β_R := by
    have := hL.β_nonneg; have := hR.β_R_nonneg; positivity
  rw [pathHessian_def, pathHessian_def]
  calc ‖hessianOp (pathObjective ℓ R lam S i s) (w s) -
        hessianOp (pathObjective ℓ R lam S i t) (w t)‖
      ≤ ‖hessianOp (pathObjective ℓ R lam S i s) (w s) -
          hessianOp (pathObjective ℓ R lam S i t) (w s)‖ +
        ‖hessianOp (pathObjective ℓ R lam S i t) (w s) -
          hessianOp (pathObjective ℓ R lam S i t) (w t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ H * |t - s| + ((N : ℝ) * β + lam * β_R) * (G / α * |t - s|) :=
        add_le_add hnorm1 (hnorm2.trans (mul_le_mul_of_nonneg_left hw_lip hβ_bar_nonneg))
    _ = (H + ((N : ℝ) * β + lam * β_R) * (G / α)) * |t - s| := by ring

/-- Lipschitz continuity bound on `w_i'` along `[0, 1]` under `C²` smoothness alone. -/
theorem norm_deriv_pathMinimizer_sub_le {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α) (hlam : 0 ≤ lam)
    (S : Fin N → Z) (i : Fin N) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖deriv (pathMinimizer ℓ R lam S i) t - deriv (pathMinimizer ℓ R lam S i) s‖ ≤
      (2 * H * G / α ^ 2 + ((N : ℝ) * β + lam * β_R) * G ^ 2 / α ^ 3) * |t - s| := by
  have hG_nonneg : 0 ≤ G := (norm_nonneg _).trans (hL.grad_norm_le 0 (S i))
  have hH_nonneg : 0 ≤ H := (norm_nonneg _).trans (hL.hessian_norm_le 0 (S i))
  let w := pathMinimizer ℓ R lam S i
  let w' := deriv w
  let F_t := pathObjective ℓ R lam S i t
  let F_s := pathObjective ℓ R lam S i s
  have hSC_t := stronglyConvex_pathObjective_of_mem_Icc hL hR hSC S i ht
  have hSC_s := stronglyConvex_pathObjective_of_mem_Icc hL hR hSC S i hs
  have hHt_wt : hessianOp F_t (w t) (w' t) = gradient (fun u ↦ ℓ u (S i)) (w t) := by
    rw [show w' t = hessianInv F_t (w t) (gradient (fun u ↦ ℓ u (S i)) (w t)) from
      deriv_pathMinimizer hL hR hSC hα S i ht]
    exact hessianOp_hessianInv hSC_t hα (w t) _
  have hHs_ws : hessianOp F_s (w s) (w' s) = gradient (fun u ↦ ℓ u (S i)) (w s) := by
    rw [show w' s = hessianInv F_s (w s) (gradient (fun u ↦ ℓ u (S i)) (w s)) from
      deriv_pathMinimizer hL hR hSC hα S i hs]
    exact hessianOp_hessianInv hSC_s hα (w s) _
  have hres : w' t - w' s =
      hessianInv F_t (w t)
        ((gradient (fun u ↦ ℓ u (S i)) (w t) - gradient (fun u ↦ ℓ u (S i)) (w s)) +
          (pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t) (w' s)) := by
    rw [← hessianInv_hessianOp hSC_t hα (w t) (w' t - w' s)]
    congr 1
    rw [map_sub, hHt_wt, ← hHs_ws, sub_apply, pathHessian_def, pathHessian_def]
    abel
  have hg_diff : ‖gradient (fun u ↦ ℓ u (S i)) (w t) - gradient (fun u ↦ ℓ u (S i)) (w s)‖ ≤
      H * (G / α * |t - s|) := by
    have h1 := norm_gradient_sub_le_of_hessianOp_le (hL.contDiff (S i))
      (fun u ↦ hL.hessian_norm_le u (S i)) (w t) (w s)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (norm_pathMinimizer_sub_le hL hR hSC hα S i ht hs) hH_nonneg)
  have hH_diff : ‖(pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t) (w' s)‖ ≤
      ((H + ((N : ℝ) * β + lam * β_R) * (G / α)) * |t - s|) * (G / α) := by
    calc ‖(pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t) (w' s)‖
        ≤ ‖pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t‖ * ‖w' s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((H + ((N : ℝ) * β + lam * β_R) * (G / α)) * |t - s|) * (G / α) :=
          mul_le_mul (norm_pathHessian_sub_le hL hR hSC hα hlam S i ht hs)
            (norm_deriv_pathMinimizer_le hL hR hSC hα S i hs) (norm_nonneg _)
            (by have := hL.β_nonneg; have := hR.β_R_nonneg; positivity)
  rw [hres]
  calc ‖hessianInv F_t (w t)
        ((gradient (fun u ↦ ℓ u (S i)) (w t) - gradient (fun u ↦ ℓ u (S i)) (w s)) +
          (pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t) (w' s))‖
      ≤ ‖hessianInv F_t (w t)‖ *
          ‖(gradient (fun u ↦ ℓ u (S i)) (w t) - gradient (fun u ↦ ℓ u (S i)) (w s)) +
            (pathHessian ℓ R lam S i s - pathHessian ℓ R lam S i t) (w' s)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 / α) * (H * (G / α * |t - s|) +
          ((H + ((N : ℝ) * β + lam * β_R) * (G / α)) * |t - s|) * (G / α)) :=
        mul_le_mul (norm_hessianInv_le hSC_t hα (w t))
          ((norm_add_le _ _).trans (add_le_add hg_diff hH_diff)) (norm_nonneg _) (by positivity)
    _ = (2 * H * G / α ^ 2 + ((N : ℝ) * β + lam * β_R) * G ^ 2 / α ^ 3) * |t - s| := by ring

/-- Uniform `C`-Lipschitz bound `|f_i'(t) - f_i'(s)| ≤ C |t - s|` on the first derivative of the
path test loss across `[0, 1]` under `C²` smoothness alone. -/
theorem abs_deriv_pathTestLoss_sub_le {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) (i : Fin N) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (pathTestLoss ℓ R P_test lam S i) t - deriv (pathTestLoss ℓ R P_test lam S i) s| ≤
      curvatureBoundConst N G H β β_R lam α * |t - s| := by
  have hG_nonneg : 0 ≤ G := (norm_nonneg _).trans (hL.grad_norm_le 0 (S i))
  have hH_nonneg : 0 ≤ H := (norm_nonneg _).trans (hL.hessian_norm_le 0 (S i))
  let L := testRisk ℓ P_test
  let w := pathMinimizer ℓ R lam S i
  let w' := deriv w
  rw [deriv_pathTestLoss hL hR hSC hα hInt S i ht, deriv_pathTestLoss hL hR hSC hα hInt S i hs]
  have hsplit : ⟪gradient L (w t), w' t⟫ - ⟪gradient L (w s), w' s⟫ =
      ⟪gradient L (w t) - gradient L (w s), w' t⟫ + ⟪gradient L (w s), w' t - w' s⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have hterm1 : |⟪gradient L (w t) - gradient L (w s), w' t⟫| ≤
      (H * G ^ 2 / α ^ 2) * |t - s| := by
    have hL_lip := norm_gradient_sub_le_of_hessianOp_le (contDiff_two_testRisk hL hInt)
      (norm_hessianOp_testRisk_le hL hInt) (w t) (w s)
    have h1 : ‖gradient L (w t) - gradient L (w s)‖ ≤ H * (G / α * |t - s|) :=
      hL_lip.trans (mul_le_mul_of_nonneg_left
        (norm_pathMinimizer_sub_le hL hR hSC hα S i ht hs) hH_nonneg)
    calc |⟪gradient L (w t) - gradient L (w s), w' t⟫|
        ≤ ‖gradient L (w t) - gradient L (w s)‖ * ‖w' t‖ := abs_real_inner_le_norm _ _
      _ ≤ (H * (G / α * |t - s|)) * (G / α) :=
          mul_le_mul h1 (norm_deriv_pathMinimizer_le hL hR hSC hα S i ht) (norm_nonneg _)
            (by positivity)
      _ = (H * G ^ 2 / α ^ 2) * |t - s| := by ring
  have hterm2 : |⟪gradient L (w s), w' t - w' s⟫| ≤
      G * ((2 * H * G / α ^ 2 + ((N : ℝ) * β + lam * β_R) * G ^ 2 / α ^ 3) * |t - s|) := by
    calc |⟪gradient L (w s), w' t - w' s⟫|
        ≤ ‖gradient L (w s)‖ * ‖w' t - w' s‖ := abs_real_inner_le_norm _ _
      _ ≤ G * ((2 * H * G / α ^ 2 + ((N : ℝ) * β + lam * β_R) * G ^ 2 / α ^ 3) * |t - s|) :=
          mul_le_mul (norm_gradient_testRisk_le hL hInt (w s))
            (norm_deriv_pathMinimizer_sub_le hL hR hSC hα hlam S i ht hs)
            (norm_nonneg _) hG_nonneg
  rw [hsplit, curvatureBoundConst_def]
  calc |⟪gradient L (w t) - gradient L (w s), w' t⟫ + ⟪gradient L (w s), w' t - w' s⟫|
      ≤ |⟪gradient L (w t) - gradient L (w s), w' t⟫| + |⟪gradient L (w s), w' t - w' s⟫| :=
        abs_add_le _ _
    _ ≤ (H * G ^ 2 / α ^ 2) * |t - s| +
          G * ((2 * H * G / α ^ 2 + ((N : ℝ) * β + lam * β_R) * G ^ 2 / α ^ 3) * |t - s|) :=
        add_le_add hterm1 hterm2
    _ = (3 * H * G ^ 2 / α ^ 2 + G ^ 3 / α ^ 3 * ((N : ℝ) * β + lam * β_R)) * |t - s| := by ring

/-- Pointwise second-derivative bound `|f₂| ≤ C` at any point `t ∈ [0, 1]` where `f_i'` admits a
derivative `f₂`, under `C²` smoothness alone. -/
theorem abs_hasDerivAt_deriv_pathTestLoss_le {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) (i : Fin N) {t f₂ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : HasDerivAt (deriv (pathTestLoss ℓ R P_test lam S i)) f₂ t) :
    |f₂| ≤ curvatureBoundConst N G H β β_R lam α := by
  let g := deriv (pathTestLoss ℓ R P_test lam S i)
  let step : ℕ → ℝ := fun n ↦ if t ≤ 1 / 2 then t + ((n : ℝ) + 2)⁻¹ else t - ((n : ℝ) + 2)⁻¹
  have hstep_mem : ∀ n, step n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    have hpos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [step]
    split_ifs with h
    · exact ⟨by linarith [ht.1], by linarith⟩
    · exact ⟨by linarith, by linarith [ht.2]⟩
  have hstep_ne : ∀ n, step n ≠ t := by
    intro n
    have hpos : ((n : ℝ) + 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    dsimp [step]
    split_ifs <;> intro heq <;> apply hpos <;> linarith
  have hstep_tendsto : Tendsto step atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hstep_ne)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    dsimp [step]
    split_ifs
    · simpa using tendsto_const_nhds.add hinv
    · simpa using tendsto_const_nhds.sub hinv
  have hslope_abs : Tendsto (fun n ↦ |slope g t (step n)|) atTop (𝓝 |f₂|) :=
    (continuous_abs.tendsto f₂).comp (hf₂.tendsto_slope.comp hstep_tendsto)
  refine le_of_tendsto hslope_abs (Eventually.of_forall fun n ↦ ?_)
  rw [slope_def_field, abs_div]
  have hpos : 0 < |step n - t| := abs_pos.mpr (sub_ne_zero.mpr (hstep_ne n))
  rw [div_le_iff₀ hpos]
  exact abs_deriv_pathTestLoss_sub_le hL hR hSC hα hlam hInt S i (hstep_mem n) ht

private theorem differentiable_hessianOp_of_contDiff_three {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ (hessianOp f) := by
  have h2 : ContDiff ℝ 2 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ (3 : WithTop ℕ∞))
  let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  have hgrad : ContDiff ℝ 2 (gradient f) := iso.contDiff.comp h2
  have h1 : ContDiff ℝ 1 (hessianOp f) := by
    rw [hessianOp_def]
    exact hgrad.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  exact h1.differentiable (by simp)

/-- Under additional `C³` smoothness of `ℓ(·; z)` and `R`, the deletion-path velocity `w_i'` is
genuinely differentiable at every `t ∈ [0, 1]`. -/
theorem differentiableAt_deriv_pathMinimizer {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (hL3 : ∀ z, ContDiff ℝ 3 (fun w ↦ ℓ w z)) (hR3 : ContDiff ℝ 3 R)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (pathMinimizer ℓ R lam S i)) t := by
  let δ : ℝ := α / (2 * (max H 0 + 1))
  have hδ : 0 < δ := by positivity
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hU_nhds : U ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hα2 : 0 < α / 2 := half_pos hα
  let w := pathMinimizer ℓ R lam S i
  let w' := deriv w
  let g := fun s ↦ gradient (fun u ↦ ℓ u (S i)) (w s)
  let H_op := fun s ↦ pathHessian ℓ R lam S i s
  have hw_diff : DifferentiableAt ℝ w t :=
    (hasDerivAt_pathMinimizer hL hR hSC hα S i ht).differentiableAt
  have hg_diff : DifferentiableAt ℝ g t :=
    (differentiable_gradient_of_contDiff_two (hL.contDiff (S i))).differentiableAt.comp t hw_diff
  have hH_FS_diff : Differentiable ℝ (hessianOp (empiricalObjective ℓ R lam S)) := by
    have heq : hessianOp (empiricalObjective ℓ R lam S) =
        fun u ↦ (∑ j : Fin N, hessianOp (fun x ↦ ℓ x (S j)) u) + lam • hessianOp R u := by
      funext u
      exact hessianOp_empiricalObjective hL hR lam S u
    rw [heq]
    intro u
    exact (DifferentiableAt.fun_sum fun j _ ↦
      differentiable_hessianOp_of_contDiff_three (hL3 (S j)) u).add
      ((differentiable_hessianOp_of_contDiff_three hR3 u).const_smul lam)
  have hH_op_diff : DifferentiableAt ℝ H_op t := by
    have heq : H_op = fun s ↦ hessianOp (empiricalObjective ℓ R lam S) (w s) -
        s • hessianOp (fun x ↦ ℓ x (S i)) (w s) := by
      funext s
      dsimp [H_op, w]
      rw [pathHessian_def]
      exact hessianOp_pathObjective hL hR lam S i s (w s)
    rw [heq]
    exact (hH_FS_diff.differentiableAt.comp t hw_diff).sub
      (differentiableAt_id.smul
        ((differentiable_hessianOp_of_contDiff_three (hL3 (S i))).differentiableAt.comp t hw_diff))
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ g s - H_op s (w' t)
  have hφ_diff : DifferentiableAt ℝ φ t :=
    hg_diff.sub (hH_op_diff.clm_apply (differentiableAt_const (w' t)))
  have hSC_t := stronglyConvex_pathObjective_of_mem_Icc hL hR hSC S i ht
  have hφ_t : φ t = 0 := by
    dsimp [φ, g, H_op]
    rw [pathHessian_def, show w' t = hessianInv (pathObjective ℓ R lam S i t) (w t)
      (gradient (fun u ↦ ℓ u (S i)) (w t)) from deriv_pathMinimizer hL hR hSC hα S i ht,
      hessianOp_hessianInv hSC_t hα (w t) _, sub_self]
  have hφ_o : (fun s ↦ φ s - (s - t) • deriv φ t) =o[𝓝 t] (fun s ↦ s - t) := by
    simpa [hφ_t] using hφ_diff.hasDerivAt.isLittleO
  have hφ_O : φ =O[𝓝 t] (fun s ↦ s - t) := by
    simpa [hφ_t] using hφ_diff.hasDerivAt.isBigO_sub
  let Hinv := fun s ↦ hessianInv (pathObjective ℓ R lam S i s) (w s)
  have hres_U : ∀ s ∈ U, w' s - w' t = Hinv s (φ s) := by
    intro s hs
    have hSC_s := stronglyConvex_pathObjective_of_open_nhd hL hR hSC hα S i hs.1 hs.2
    have hw's : w' s = Hinv s (g s) :=
      (hasDerivAt_pathMinimizer_of_open_nhd hL hR hSC hα S i hs.1 hs.2).deriv
    rw [← hessianInv_hessianOp hSC_s hα2 (w s) (w' s - w' t)]
    congr 1
    rw [map_sub, hw's, hessianOp_hessianInv hSC_s hα2 (w s) (g s), ← pathHessian_def]
  have hdiff_inv_o : (fun s ↦ Hinv s (φ s) - Hinv t (φ s)) =o[𝓝 t] (fun s ↦ s - t) := by
    have hbound : (fun s ↦ Hinv s (φ s) - Hinv t (φ s)) =O[𝓝 t]
        (fun s ↦ ‖H_op t - H_op s‖ * ‖φ s‖) := by
      refine IsBigO.of_bound (2 / α ^ 2) ?_
      filter_upwards [hU_nhds] with s hs
      have hSC_s := stronglyConvex_pathObjective_of_open_nhd hL hR hSC hα S i hs.1 hs.2
      have hid : Hinv s (φ s) - Hinv t (φ s) =
          Hinv t ((H_op t - H_op s) (Hinv s (φ s))) := by
        rw [sub_apply, (Hinv t).map_sub (H_op t (Hinv s (φ s))) (H_op s (Hinv s (φ s)))]
        have h1 : Hinv t (H_op t (Hinv s (φ s))) = Hinv s (φ s) := by
          dsimp [Hinv, H_op]
          rw [pathHessian_def]
          exact hessianInv_hessianOp hSC_t hα (w t) _
        have h2 : H_op s (Hinv s (φ s)) = φ s := by
          dsimp [Hinv, H_op]
          rw [pathHessian_def]
          exact hessianOp_hessianInv hSC_s hα2 (w s) _
        rw [h1, h2]
      rw [hid]
      have hinv_t := norm_hessianInv_le hSC_t hα (w t)
      have hinv_s := norm_hessianInv_le hSC_s hα2 (w s)
      calc ‖Hinv t ((H_op t - H_op s) (Hinv s (φ s)))‖
          ≤ ‖Hinv t‖ * (‖H_op t - H_op s‖ * (‖Hinv s‖ * ‖φ s‖)) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (1 / α) * (‖H_op t - H_op s‖ * ((1 / (α / 2)) * ‖φ s‖)) := by
            gcongr
        _ = 2 / α ^ 2 * ‖‖H_op t - H_op s‖ * ‖φ s‖‖ := by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            field_simp
    have hH_o : (fun s ↦ ‖H_op t - H_op s‖) =o[𝓝 t] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have hc : Tendsto (fun s ↦ H_op t - H_op s) (𝓝 t) (𝓝 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := H_op t)).sub hH_op_diff.continuousAt.tendsto
      simpa using hc.norm
    have hprod_o : (fun s ↦ ‖H_op t - H_op s‖ * ‖φ s‖) =o[𝓝 t] (fun s ↦ s - t) := by
      simpa using hH_o.mul_isBigO hφ_O.norm_left
    exact hbound.trans_isLittleO hprod_o
  have hlin_o : (fun s ↦ Hinv t (φ s) - (s - t) • Hinv t (deriv φ t)) =o[𝓝 t] (fun s ↦ s - t) := by
    simpa [map_sub, map_smul] using ((Hinv t).isBigO_comp _ _).trans_isLittleO hφ_o
  have htot_o : (fun s ↦ w' s - w' t - (s - t) • Hinv t (deriv φ t)) =o[𝓝 t] (fun s ↦ s - t) := by
    refine (hdiff_inv_o.add hlin_o).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [hU_nhds] with s hs
    rw [hres_U s hs]; abel
  exact (hasDerivAt_iff_isLittleO.mpr htot_o).differentiableAt

/-- Under additional `C³` smoothness of `ℓ(·; z)` and `R`, the first derivative `f_i'` of the path
test loss is genuinely differentiable at every `t ∈ [0, 1]`. -/
theorem differentiableAt_deriv_pathTestLoss {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (hL3 : ∀ z, ContDiff ℝ 3 (fun w ↦ ℓ w z)) (hR3 : ContDiff ℝ 3 R)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (pathTestLoss ℓ R P_test lam S i)) t := by
  let δ : ℝ := α / (2 * (max H 0 + 1))
  have hδ : 0 < δ := by positivity
  have hU_nhds : Set.Ioo (-δ) (1 + δ) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have heq : deriv (pathTestLoss ℓ R P_test lam S i) =ᶠ[𝓝 t]
      fun s ↦ ⟪gradient (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i s),
        deriv (pathMinimizer ℓ R lam S i) s⟫ := by
    filter_upwards [hU_nhds] with s hs
    exact (hasDerivAt_pathTestLoss_of_open_nhd hL hR hSC hα hInt S i hs.1 hs.2).deriv
  have hw_diff : DifferentiableAt ℝ (pathMinimizer ℓ R lam S i) t :=
    (hasDerivAt_pathMinimizer hL hR hSC hα S i ht).differentiableAt
  have hgradL_diff : DifferentiableAt ℝ
      (fun s ↦ gradient (testRisk ℓ P_test) (pathMinimizer ℓ R lam S i s)) t :=
    (differentiable_gradient_of_contDiff_two (contDiff_two_testRisk hL hInt)).differentiableAt.comp
      t hw_diff
  have hw'_diff := differentiableAt_deriv_pathMinimizer hL hR hSC hα hL3 hR3 S i ht
  exact (hgradL_diff.inner ℝ hw'_diff).congr_of_eventuallyEq heq

/-- Under `C³` smoothness of `ℓ(·; z)` and `R`, `f_i'` is differentiable at every `t ∈ [0, 1]` and
its second derivative satisfies `|f_i''(t)| ≤ C`. -/
theorem differentiableAt_and_abs_deriv_deriv_pathTestLoss_le {d N : ℕ} {Z : Type*}
    [MeasurableSpace Z] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (hL3 : ∀ z, ContDiff ℝ 3 (fun w ↦ ℓ w z)) (hR3 : ContDiff ℝ 3 R)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (pathTestLoss ℓ R P_test lam S i)) t ∧
      |deriv (deriv (pathTestLoss ℓ R P_test lam S i)) t| ≤
        curvatureBoundConst N G H β β_R lam α := by
  have hdiff := differentiableAt_deriv_pathTestLoss hL hR hSC hα hInt hL3 hR3 S i ht
  exact ⟨hdiff, abs_hasDerivAt_deriv_pathTestLoss_le hL hR hSC hα hlam hInt S i ht hdiff.hasDerivAt⟩

/-! ### Beneficial Single-Example Data Deletion -/

/-- Pointwise deletion test-loss change upper bound `Δ_i ≤ f_i'(0) + C / 2` under `C²` smoothness
alone. -/
theorem deletionLossDiff_le {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) (i : Fin N) :
    deletionLossDiff ℓ R P_test lam S i ≤
      deriv (pathTestLoss ℓ R P_test lam S i) 0 +
        curvatureBoundConst N G H β β_R lam α / 2 := by
  let f := pathTestLoss ℓ R P_test lam S i
  let C := curvatureBoundConst N G H β β_R lam α
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf'_cont : ContinuousOn (deriv f) (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε / (max C 0 + 1), div_pos hε (by positivity), fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := abs_deriv_pathTestLoss_sub_le hL hR hSC hα hlam hInt S i hs ht
    have hle : C * |s - t| ≤ (max C 0 + 1) * |s - t| := by
      have : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hlt : (max C 0 + 1) * |s - t| < ε := by
      simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < max C 0 + 1)).mp hdist
    linarith
  have hf'_int : IntervalIntegrable (deriv f) volume 0 1 :=
    hf'_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, deriv f t = deletionLossDiff ℓ R P_test lam S i := by
    have h := intervalIntegral.integral_deriv_eq_sub
      (fun t ht ↦ (hasDerivAt_pathTestLoss hL hR hSC hα hInt S i
        (by rwa [Set.uIcc_of_le zero_le_one] at ht)).differentiableAt) hf'_int
    simpa [f, pathTestLoss_one, pathTestLoss_zero, deletionLossDiff_apply] using h
  have hlin_int : IntervalIntegrable (fun t ↦ deriv f 0 + C * t) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, deriv f t ≤ ∫ t in (0 : ℝ)..1, (deriv f 0 + C * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hf'_int hlin_int fun t ht ↦ ?_
    have hlip := abs_deriv_pathTestLoss_sub_le hL hR hSC hα hlam hInt S i ht h0
    rw [sub_zero, abs_of_nonneg ht.1] at hlip
    linarith [(abs_le.mp hlip).2]
  have hrhs : ∫ t in (0 : ℝ)..1, (deriv f 0 + C * t) = deriv f 0 + C / 2 := by
    have hanti : ∀ t : ℝ, HasDerivAt (fun r ↦ deriv f 0 * r + C / 2 * (r * r))
        (deriv f 0 + C * t) t := fun t ↦ by
      have h1 := (hasDerivAt_id t).const_mul (deriv f 0)
      have h2 := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (C / 2)
      convert h1.add h2 using 1
      · ext r; simp
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t) hlin_int]
    ring
  rw [← hftc, ← hrhs]
  exact hmono

/-- Expected deletion test-loss change upper bound
`E_{i ~ U([N])}[L(ŵ_{-i})] - L(ŵ) ≤ -(λ / N) D + C / 2` under `C²` smoothness alone. -/
theorem expected_deletionLossDiff_le {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hα : 0 < α)
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (S : Fin N → Z) :
    expectedDeletedTestLoss ℓ R P_test lam S -
        testRisk ℓ P_test (fullMinimizer ℓ R lam S) ≤
      -(lam / (N : ℝ)) * deletionDescentScalar ℓ R P_test lam S +
        curvatureBoundConst N G H β β_R lam α / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hlhs : expectedDeletedTestLoss ℓ R P_test lam S -
      testRisk ℓ P_test (fullMinimizer ℓ R lam S) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, deletionLossDiff ℓ R P_test lam S i := by
    rw [expectedDeletedTestLoss_def]
    simp only [deletionLossDiff_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [hN_ne]
  rw [hlhs]
  have hsum_le : ∑ i : Fin N, deletionLossDiff ℓ R P_test lam S i ≤
      ∑ i : Fin N, (deriv (pathTestLoss ℓ R P_test lam S i) 0 +
        curvatureBoundConst N G H β β_R lam α / 2) :=
    Finset.sum_le_sum fun i _ ↦ deletionLossDiff_le hL hR hSC hα hlam.le hInt S i
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  refine hmul_le.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add,
    expected_deriv_pathTestLoss_zero hN hlam hα hL hR hSC hInt S]
  congr 1
  field_simp [hN_ne]

/-- Beneficial single-example data deletion: under `C²` smooth loss and regularizer, uniform
`α`-strong convexity, and the dominance condition `C N / 2 < λ D`, deleting a uniformly chosen
training example strictly reduces the expected population test risk. -/
theorem beneficial_deletion {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} [IsProbabilityMeasure P_test]
    {G H β H_R β_R lam α : ℝ} {S : Fin N → Z}
    (hN : 0 < N) (hlam : 0 < lam) (hα : 0 < α)
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α)
    (hInt : ∀ w, Integrable (fun z ↦ ℓ w z) P_test)
    (hcond : curvatureBoundConst N G H β β_R lam α * (N : ℝ) / 2 <
      lam * deletionDescentScalar ℓ R P_test lam S) :
    expectedDeletedTestLoss ℓ R P_test lam S <
      testRisk ℓ P_test (fullMinimizer ℓ R lam S) := by
  have hle := expected_deletionLossDiff_le hN hlam hα hL hR hSC hInt S
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hneg : -(lam / (N : ℝ)) * deletionDescentScalar ℓ R P_test lam S +
      curvatureBoundConst N G H β β_R lam α / 2 < 0 := by
    have hdiv : (curvatureBoundConst N G H β β_R lam α * (N : ℝ) / 2 -
        lam * deletionDescentScalar ℓ R P_test lam S) / (N : ℝ) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hcond) hN_pos
    have heq : (curvatureBoundConst N G H β β_R lam α * (N : ℝ) / 2 -
        lam * deletionDescentScalar ℓ R P_test lam S) / (N : ℝ) =
        -(lam / (N : ℝ)) * deletionDescentScalar ℓ R P_test lam S +
          curvatureBoundConst N G H β β_R lam α / 2 := by
      field_simp [hN_pos.ne']; ring
    rwa [← heq]
  linarith

end Papers.arxiv_2605_00298
