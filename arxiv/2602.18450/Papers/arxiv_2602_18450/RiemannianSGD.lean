module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Asymptotic
   Semantic Collapse in Hierarchical Optimization", arXiv:2602.18450 (v1),
   https://arxiv.org/abs/2602.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.RiemannianGradient.Smoothness
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2602_18450.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Coordinate-Free Riemannian Stochastic Gradient Descent

Formalizes the coordinate-free Riemannian stochastic gradient descent convergence theory for
Theorem 1 of Faruk Alpay and Bugra Kilictas, *Asymptotic Semantic
Collapse in Hierarchical Optimization* (`arXiv:2602.18450v1`), directly on the discrete manifold
iterations `riemannianStochasticIter` and `geodesicLogStochasticIter`:

1. **Gradient vanishing and Lipschitz growth of `nodeLoss`**: on a complete Riemannian manifold,
   if `nodeLoss a` has `L`-Lipschitz Riemannian gradient (`HasRiemannianLipschitzGrad`), then
   `mgradient I (nodeLoss a) a = 0` and `‖mgradient I (nodeLoss a) y‖ ≤ L * dist a y`.
2. **One-step Lyapunov descent inequality**: combining `Optimization.riemannianDescent_le` with
   the gradient-norm growth bound gives
   `nodeLoss a (riemannianStochasticStep I a x α ξ) ≤ (1 + L ^ 3 * α ^ 2) * nodeLoss a x`
   `- α * ‖mgradient I (nodeLoss a) x‖ ^ 2 + L * α ^ 2 * ‖ξ‖ ^ 2`
   `+ α * inner ℝ (mgradient I (nodeLoss a) x) ξ`.
3. **Coordinate-free Riemannian martingale noise**: `IsRiemannianMartingaleNoise` packages state
   adaptedness, `ℱ_{n+1}`-measurability and `L²` integrability of the tangent noise, and zero
   conditional expectation against continuous vector fields in `L²`, with an orthonormal-frame
   constructor `isRiemannianMartingaleNoise_of_isometryFrame`.
4. **Almost-sure manifold convergence**: `tendsto_ae_riemannianStochasticIter` applies
   `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto` to prove
   `riemannianStochasticIter ... → a` almost surely under `HasRiemannianPL` and
   `IsRobbinsMonroStepSize`, and `tendsto_ae_geodesicLogStochasticIter_of_mgradient_eq` deduces
   convergence of `geodesicLogStochasticIter` via exact step-size reparametrization.
5. **Euclidean / finite-dimensional inner-product-space specialization**: explicit formulas for
   `mgradient`, `riemannianMinLog`, `HasRiemannianLipschitzGrad`, `HasRiemannianPL`, and
   almost-sure convergence of both iterations on any finite-dimensional real inner product space.

## Main declarations

* `Papers.arxiv_2602_18450.mgradient_nodeLoss_self`,
  `Papers.arxiv_2602_18450.norm_mgradient_nodeLoss_le_mul_dist`,
  `Papers.arxiv_2602_18450.nodeLoss_riemannianStochasticStep_le`.
* `Papers.arxiv_2602_18450.IsRiemannianMartingaleNoise`,
  `Papers.arxiv_2602_18450.isRiemannianMartingaleNoise_of_isometryFrame`.
* `Papers.arxiv_2602_18450.tendsto_ae_riemannianStochasticIter`,
  `Papers.arxiv_2602_18450.geodesicLogStochasticIter_eq_riemannianStochasticIter`,
  `Papers.arxiv_2602_18450.tendsto_ae_geodesicLogStochasticIter_of_mgradient_eq`.
* `Papers.arxiv_2602_18450.mgradient_nodeLoss_innerProductSpace`,
  `Papers.arxiv_2602_18450.riemannianMinLog_innerProductSpace`,
  `Papers.arxiv_2602_18450.hasRiemannianLipschitzGrad_nodeLoss_innerProductSpace`,
  `Papers.arxiv_2602_18450.hasRiemannianPL_nodeLoss_innerProductSpace`,
  `Papers.arxiv_2602_18450.tendsto_ae_riemannianStochasticIter_innerProductSpace`,
  `Papers.arxiv_2602_18450.tendsto_ae_geodesicLogStochasticIter_innerProductSpace`.

All theorems are proved under standard Lean axioms.

## Source correspondence

* Section 2.1 (Eq. (3)) & Section 3.1 (Theorem 1):
  `mgradient_nodeLoss_self`, `norm_mgradient_nodeLoss_le_mul_dist`,
  `nodeLoss_riemannianStochasticStep_le`, `IsRiemannianMartingaleNoise`,
  `tendsto_ae_riemannianStochasticIter`, `geodesicLogStochasticIter_eq_riemannianStochasticIter`,
  `tendsto_ae_geodesicLogStochasticIter_of_mgradient_eq`,
  `isRiemannianMartingaleNoise_of_isometryFrame`, and the finite-dimensional inner product space
  specializations.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Optimization ProbabilityTheory Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold MeasureTheory ProbabilityTheory
  RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_18450

/-! ### 1. Gradient Bounds and One-Step Descent for `nodeLoss` -/

section GradientAndDescent

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)] [IsManifold I ∞ M]

/-- At the anchor `a`, the Riemannian gradient of `nodeLoss a` vanishes whenever `nodeLoss a` is
differentiable at `a`, because `a` is a global minimizer. -/
theorem mgradient_nodeLoss_self {a : M} (hf : MDifferentiableAt I 𝓘(ℝ) (nodeLoss a) a) :
    mgradient I (nodeLoss a) a = 0 := by
  rw [mgradient_eq_zero_iff]
  ext v
  obtain ⟨γ, hγ0, hγ_cd, hγ_vel⟩ := exists_contMDiffAt_curveVelocity_eq (I := I) le_rfl a v 0
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ_cd.mdifferentiableAt one_ne_zero
  have hfa : MDifferentiableAt I 𝓘(ℝ) (nodeLoss a) (γ 0) := hγ0 ▸ hf
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (nodeLoss a ∘ γ) 0
      ((mfderiv I 𝓘(ℝ) (nodeLoss a) (γ 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0))) :=
    hfa.hasMFDerivAt.comp 0 (hasMFDerivAt_curveVelocity hγ_md)
  have hderiv : HasDerivAt (nodeLoss a ∘ γ) (mvfderiv I (nodeLoss a) a v) 0 := by
    let g' : ℝ →L[ℝ] ℝ :=
      (mfderiv I 𝓘(ℝ) (nodeLoss a) (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0))
    have hcomp' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (nodeLoss a ∘ γ) 0 g' := hcomp
    have hfd : HasFDerivAt (nodeLoss a ∘ γ) g' 0 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp'
    refine hfd.hasDerivAt.congr_deriv ?_
    change (mfderiv I 𝓘(ℝ) (nodeLoss a) (γ 0))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0)) 1) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, hγ0, hγ_vel,
      mvfderiv_apply_eq_mfderiv_apply]
  have hloc : IsLocalMin (nodeLoss a ∘ γ) 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [hγ0, nodeLoss_self]
      exact nodeLoss_nonneg a (γ t)
  exact hderiv.deriv.symm.trans hloc.deriv_eq_zero

variable {I} [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- If `nodeLoss a` has `L`-Lipschitz Riemannian gradient on a complete Riemannian manifold, then
`‖grad (nodeLoss a) y‖ ≤ L * dist a y` for all `y : M`. -/
theorem norm_mgradient_nodeLoss_le_mul_dist {a : M} {L : ℝ}
    (hf_lip : HasRiemannianLipschitzGrad I (nodeLoss a) L) (y : M) :
    ‖mgradient I (nodeLoss a) y‖ ≤ L * dist a y := by
  let v : TangentSpace I a := riemannianMinLog I M a y
  obtain ⟨P, hP⟩ := exists_linearIsometryEquiv_mgradient_sub_le hf_lip a v
  have hself : mgradient I (nodeLoss a) a = 0 :=
    mgradient_nodeLoss_self I (hf_lip.mdifferentiable a)
  rw [hself, map_zero, zero_sub, norm_neg, riemannianExp_riemannianMinLog a y,
    norm_riemannianMinLog a y] at hP
  exact hP

/-- **One-step Lyapunov descent inequality** for `riemannianStochasticStep` when `nodeLoss a` has
`L`-Lipschitz Riemannian gradient on a complete Riemannian manifold. -/
theorem nodeLoss_riemannianStochasticStep_le {a : M} {L : ℝ}
    (hf_lip : HasRiemannianLipschitzGrad I (nodeLoss a) L)
    (x : M) (α : ℝ) (ξ : TangentSpace I x) :
    nodeLoss a (riemannianStochasticStep I a x α ξ) ≤
      (1 + L ^ 3 * α ^ 2) * nodeLoss a x - α * ‖mgradient I (nodeLoss a) x‖ ^ 2 +
        L * α ^ 2 * ‖ξ‖ ^ 2 + α * inner ℝ (mgradient I (nodeLoss a) x) ξ := by
  let g : TangentSpace I x := mgradient I (nodeLoss a) x
  let v : TangentSpace I x := -α • g + α • ξ
  have hdesc := Optimization.riemannianDescent_le hf_lip x v
  have hv_eq : v = α • (ξ - g) := by
    dsimp only [v]
    rw [smul_sub, neg_smul, add_comm, sub_eq_add_neg]
  have hinner : inner ℝ g v = -α * ‖g‖ ^ 2 + α * inner ℝ g ξ := by
    dsimp only [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hdiff_sq : ‖ξ - g‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
    have h1 : ‖ξ - g‖ ^ 2 = ‖ξ‖ ^ 2 - 2 * inner ℝ ξ g + ‖g‖ ^ 2 := norm_sub_sq_real ξ g
    have h2 : 0 ≤ ‖ξ + g‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h2
    linarith
  have hv_sq : ‖v‖ ^ 2 ≤ α ^ 2 * (2 * ‖ξ‖ ^ 2 + 2 * ‖g‖ ^ 2) := by
    rw [hv_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg α)
  have hg_norm : ‖g‖ ≤ L * dist a x := norm_mgradient_nodeLoss_le_mul_dist hf_lip x
  have hg_sq : ‖g‖ ^ 2 ≤ L ^ 2 * nodeLoss a x := by
    have hsq := pow_le_pow_left₀ (norm_nonneg g) hg_norm 2
    rw [mul_pow, ← nodeLoss_def] at hsq
    exact hsq
  have hL_nn : 0 ≤ L := hf_lip.nonneg
  have hquad : (L / 2) * ‖v‖ ^ 2 ≤ L * α ^ 2 * ‖ξ‖ ^ 2 + L ^ 3 * α ^ 2 * nodeLoss a x := by
    calc
      (L / 2) * ‖v‖ ^ 2 ≤ (L / 2) * (α ^ 2 * (2 * ‖ξ‖ ^ 2 + 2 * ‖g‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hv_sq (div_nonneg hL_nn zero_le_two)
      _ = L * α ^ 2 * ‖ξ‖ ^ 2 + L * α ^ 2 * ‖g‖ ^ 2 := by ring
      _ ≤ L * α ^ 2 * ‖ξ‖ ^ 2 + L * α ^ 2 * (L ^ 2 * nodeLoss a x) := by
        gcongr
      _ = L * α ^ 2 * ‖ξ‖ ^ 2 + L ^ 3 * α ^ 2 * nodeLoss a x := by ring
  change nodeLoss a (riemannianExp I M x v) ≤ _
  linarith [hdesc, hinner, hquad]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
/-- Continuity of `y ↦ ⟨y, mgradient I f y⟩` as a section into `TangentBundle I M` from `C¹`
regularity on a smooth Riemannian manifold. -/
private lemma continuous_mgradient_of_contMDiff {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    Continuous (fun y : M ↦ (TotalSpace.mk' E y (mgradient I f y) : TangentBundle I M)) := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hcd : ContMDiff I I.tangent 0
      (fun y : M ↦ (TotalSpace.mk' E y (mgradient I f y) : TangentBundle I M)) :=
    contMDiff_mgradient (I := I) (n := 0) (by simpa only [zero_add] using hf)
  exact hcd.continuous

end GradientAndDescent

/-! ### 2. Coordinate-Free Riemannian Martingale Noise -/

section MartingaleNoise

/-- **Coordinate-free Riemannian martingale-difference noise** along a manifold trajectory
`x : ℕ → Ω → M` adapted to `ℱ`: at step `n`, `‖ξ n · (x n ·)‖` is `ℱ_{n+1}`-strongly measurable
and `L²`-integrable, and for every continuous vector field `V` on `M`, the inner product
`⟪V(x n ·), ξ n · (x n ·)⟫` is `ℱ_{n+1}`-strongly measurable and has zero `ℱ_n`-conditional
expectation whenever `‖V(x n ·)‖ ∈ L²(P)`. -/
structure IsRiemannianMartingaleNoise
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace M]
    (x : ℕ → Ω → M) (ξ : ℕ → Ω → (y : M) → TangentSpace I y)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop where
  adapted_state : ∀ n : ℕ, Measurable[ℱ n] (x n)
  stronglyMeasurable_norm_succ :
    ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (fun w ↦ ‖ξ n w (x n w)‖)
  memLp_norm : ∀ n : ℕ, MemLp (fun w ↦ ‖ξ n w (x n w)‖) 2 P
  stronglyMeasurable_inner_succ :
    ∀ (n : ℕ) (V : ∀ y : M, TangentSpace I y),
      Continuous (fun y ↦ (TotalSpace.mk' E y (V y) : TangentBundle I M)) →
      StronglyMeasurable[ℱ (n + 1)] (fun w ↦ inner ℝ (V (x n w)) (ξ n w (x n w)))
  condExp_inner_ae_eq_zero :
    ∀ (n : ℕ) (V : ∀ y : M, TangentSpace I y),
      Continuous (fun y ↦ (TotalSpace.mk' E y (V y) : TangentBundle I M)) →
      MemLp (fun w ↦ ‖V (x n w)‖) 2 P →
      condExp (ℱ n) P (fun w ↦ inner ℝ (V (x n w)) (ξ n w (x n w))) =ᵐ[P] 0

/-- Scaling a coordinate-free Riemannian martingale-difference noise field by a real constant `c`
preserves `IsRiemannianMartingaleNoise`. -/
theorem IsRiemannianMartingaleNoise.smul_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace M]
    {x : ℕ → Ω → M} {ξ : ℕ → Ω → (y : M) → TangentSpace I y}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hξ : IsRiemannianMartingaleNoise I M x ξ ℱ P) (c : ℝ) :
    IsRiemannianMartingaleNoise I M x (fun n w y ↦ c • ξ n w y) ℱ P where
  adapted_state := hξ.adapted_state
  stronglyMeasurable_norm_succ n := by
    have heq : (fun w ↦ ‖c • ξ n w (x n w)‖) = fun w ↦ |c| * ‖ξ n w (x n w)‖ := by
      ext w
      rw [norm_smul, Real.norm_eq_abs]
    rw [heq]
    exact stronglyMeasurable_const.mul (hξ.stronglyMeasurable_norm_succ n)
  memLp_norm n := by
    have heq : (fun w ↦ ‖c • ξ n w (x n w)‖) = fun w ↦ |c| * ‖ξ n w (x n w)‖ := by
      ext w
      rw [norm_smul, Real.norm_eq_abs]
    rw [heq]
    exact (hξ.memLp_norm n).const_mul |c|
  stronglyMeasurable_inner_succ n V hV := by
    have heq : (fun w ↦ inner ℝ (V (x n w)) (c • ξ n w (x n w))) =
        fun w ↦ c * inner ℝ (V (x n w)) (ξ n w (x n w)) := by
      ext w
      exact real_inner_smul_right (V (x n w)) (ξ n w (x n w)) c
    rw [heq]
    exact stronglyMeasurable_const.mul (hξ.stronglyMeasurable_inner_succ n V hV)
  condExp_inner_ae_eq_zero n V hV hV_L2 := by
    have heq : (fun w ↦ inner ℝ (V (x n w)) (c • ξ n w (x n w))) =
        c • fun w ↦ inner ℝ (V (x n w)) (ξ n w (x n w)) := by
      ext w
      exact real_inner_smul_right (V (x n w)) (ξ n w (x n w)) c
    rw [heq]
    refine (condExp_smul c (fun w ↦ inner ℝ (V (x n w)) (ξ n w (x n w))) (ℱ n)).trans ?_
    filter_upwards [hξ.condExp_inner_ae_eq_zero n V hV hV_L2] with w hw
    simp [hw]

/-- **Orthonormal-frame constructor for `IsRiemannianMartingaleNoise`**: pulling back an
`F`-valued martingale-difference noise sequence `η` along a continuous family of linear
isometries `frame y : F ≃ₗᵢ[ℝ] TangentSpace I y` produces a coordinate-free
`IsRiemannianMartingaleNoise`. -/
theorem isRiemannianMartingaleNoise_of_isometryFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [MeasurableSpace M] [BorelSpace M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ}
    (frame : (y : M) → F ≃ₗᵢ[ℝ] TangentSpace I y)
    (hframe_cont : ∀ u : F,
      Continuous (fun y ↦ (TotalSpace.mk' E y (frame y u) : TangentBundle I M)))
    {x : ℕ → Ω → M} (hx_meas : ∀ n : ℕ, Measurable[ℱ n] (x n))
    {η : ℕ → Ω → F}
    (hη_meas : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (η n))
    (hη_L2 : ∀ n : ℕ, MemLp (η n) 2 P)
    (hη_mart : ∀ (n : ℕ) (Z : Ω → F),
      StronglyMeasurable[ℱ n] Z → MemLp Z 2 P →
      condExp (ℱ n) P (fun w ↦ inner ℝ (Z w) (η n w)) =ᵐ[P] 0) :
    IsRiemannianMartingaleNoise I M x (fun n w y ↦ frame y (η n w)) ℱ P := by
  have : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let b := stdOrthonormalBasis ℝ F
  have hW_cont : ∀ (V : ∀ y : M, TangentSpace I y),
      Continuous (fun y ↦ (TotalSpace.mk' E y (V y) : TangentBundle I M)) →
      Continuous (fun y ↦ (frame y).symm (V y)) := by
    intro V hV
    have hcoord : ∀ j : Fin (Module.finrank ℝ F),
        Continuous (fun y ↦ inner ℝ (frame y (b j)) (V y)) :=
      fun j ↦ (hframe_cont (b j)).inner_bundle hV
    have heq : (fun y ↦ (frame y).symm (V y)) =
        fun y ↦ ∑ j : Fin (Module.finrank ℝ F), inner ℝ (frame y (b j)) (V y) • b j := by
      ext y
      have hrepr := (b.sum_repr' ((frame y).symm (V y))).symm
      refine hrepr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      have adj : inner ℝ (b j) ((frame y).symm (V y)) = inner ℝ (frame y (b j)) (V y) := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          (frame y).inner_map_map (b j) ((frame y).symm (V y)) |>.symm
      rw [adj]
    rw [heq]
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ F)),
        Continuous (fun y : M ↦ ∑ j ∈ s, inner ℝ (frame y (b j)) (V y) • b j) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [continuous_const]
      | insert j s hj ih =>
        have hterm : Continuous (fun y ↦ inner ℝ (frame y (b j)) (V y) • b j) :=
          (hcoord j).smul continuous_const
        have heq_ins : (fun y : M ↦ ∑ k ∈ insert j s, inner ℝ (frame y (b k)) (V y) • b k) =
            (fun y ↦ inner ℝ (frame y (b j)) (V y) • b j) +
              (fun y ↦ ∑ k ∈ s, inner ℝ (frame y (b k)) (V y) • b k) := by
          ext y
          exact Finset.sum_insert hj
        rw [heq_ins]
        exact hterm.add ih
    exact hsum Finset.univ
  refine
    { adapted_state := hx_meas
      stronglyMeasurable_norm_succ := fun n ↦ by
        have heq : (fun w ↦ ‖frame (x n w) (η n w)‖) = fun w ↦ ‖η n w‖ := by
          ext w
          exact (frame (x n w)).norm_map (η n w)
        rw [heq]
        exact (hη_meas n).norm
      memLp_norm := fun n ↦ by
        have heq : (fun w ↦ ‖frame (x n w) (η n w)‖) = fun w ↦ ‖η n w‖ := by
          ext w
          exact (frame (x n w)).norm_map (η n w)
        rw [heq]
        exact (hη_L2 n).norm
      stronglyMeasurable_inner_succ := fun n V hV ↦ by
        let W : M → F := fun y ↦ (frame y).symm (V y)
        let Z : Ω → F := fun w ↦ W (x n w)
        have hZ_meas : StronglyMeasurable[ℱ n] Z :=
          (hW_cont V hV).stronglyMeasurable.comp_measurable (hx_meas n)
        have hZ_succ : StronglyMeasurable[ℱ (n + 1)] Z := hZ_meas.mono (ℱ.mono n.le_succ)
        have heq : (fun w ↦ inner ℝ (V (x n w)) (frame (x n w) (η n w))) =
            fun w ↦ inner ℝ (Z w) (η n w) := by
          ext w
          simpa only [Z, W, LinearIsometryEquiv.symm_apply_apply] using
            ((frame (x n w)).symm.inner_map_map (V (x n w)) (frame (x n w) (η n w))).symm
        rw [heq]
        exact hZ_succ.inner (hη_meas n)
      condExp_inner_ae_eq_zero := fun n V hV hV_L2 ↦ by
        let W : M → F := fun y ↦ (frame y).symm (V y)
        let Z : Ω → F := fun w ↦ W (x n w)
        have hZ_meas : StronglyMeasurable[ℱ n] Z :=
          (hW_cont V hV).stronglyMeasurable.comp_measurable (hx_meas n)
        have hZ_L2 : MemLp Z 2 P := by
          refine hV_L2.mono' (hZ_meas.mono (ℱ.le n)).aestronglyMeasurable
            (ae_of_all _ fun w ↦ ?_)
          exact ((frame (x n w)).symm.norm_map (V (x n w))).le
        have heq : (fun w ↦ inner ℝ (V (x n w)) (frame (x n w) (η n w))) =
            fun w ↦ inner ℝ (Z w) (η n w) := by
          ext w
          simpa only [Z, W, LinearIsometryEquiv.symm_apply_apply] using
            ((frame (x n w)).symm.inner_map_map (V (x n w)) (frame (x n w) (η n w))).symm
        rw [heq]
        exact hη_mart n Z hZ_meas hZ_L2 }

/-- Auxiliary conditional-expectation pull-out for inner products of an `ℱ_n`-measurable `L²`
vector `Z` with an `L²` martingale difference `η n` satisfying `P[η n | ℱ n] =ᵐ[P] 0`. -/
private lemma condExp_inner_eq_zero_of_condExp_eq_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {η : ℕ → Ω → F}
    (hη_L2 : ∀ n : ℕ, MemLp (η n) 2 P)
    (hη_ce : ∀ n : ℕ, condExp (ℱ n) P (η n) =ᵐ[P] 0)
    (n : ℕ) (Z : Ω → F) (hZ_meas : StronglyMeasurable[ℱ n] Z) (hZ_L2 : MemLp Z 2 P) :
    condExp (ℱ n) P (fun w ↦ inner ℝ (Z w) (η n w)) =ᵐ[P] 0 := by
  have hZη_int : Integrable (fun w ↦ inner ℝ (Z w) (η n w)) P := by
    have hsm : AEStronglyMeasurable (fun w ↦ inner ℝ (Z w) (η n w)) P :=
      (hZ_meas.mono (ℱ.le n)).aestronglyMeasurable.inner (hη_L2 n).aestronglyMeasurable
    have hmaj : Integrable (fun w ↦ ‖Z w‖ ^ 2 + ‖η n w‖ ^ 2) P :=
      hZ_L2.norm.integrable_sq.add (hη_L2 n).norm.integrable_sq
    refine hmaj.mono' hsm (ae_of_all _ fun w ↦ ?_)
    have hcs : |inner ℝ (Z w) (η n w)| ≤ ‖Z w‖ * ‖η n w‖ := abs_real_inner_le_norm _ _
    have ham : 2 * (‖Z w‖ * ‖η n w‖) ≤ ‖Z w‖ ^ 2 + ‖η n w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖Z w‖ - ‖η n w‖)]
    have hprod : 0 ≤ ‖Z w‖ * ‖η n w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs]
    linarith
  have hpull : condExp (ℱ n) P (fun w ↦ (innerSL ℝ (Z w)) (η n w)) =ᵐ[P]
      fun w ↦ (innerSL ℝ (Z w)) (condExp (ℱ n) P (η n) w) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hZ_meas hZη_int
      ((hη_L2 n).integrable one_le_two)
  refine hpull.trans ?_
  filter_upwards [hη_ce n] with w hw
  change inner ℝ (Z w) (condExp (ℱ n) P (η n) w) = 0
  rw [hw, Pi.zero_apply, inner_zero_right]

end MartingaleNoise

/-! ### 3. Almost-Sure Convergence of Coordinate-Free Riemannian SGD -/

section Convergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Main Theorem 1 (Coordinate-free Riemannian SGD convergence)**:
On a complete Riemannian manifold `M`, if `nodeLoss a` has `L`-Lipschitz Riemannian gradient and
satisfies the Riemannian Polyak–Łojasiewicz inequality `HasRiemannianPL I (nodeLoss a) 0 (2 * μ)`,
`α` is a Robbins–Monro step-size sequence, `dist a (x₀ ·) ∈ L²(P)`, and `ξ` is a coordinate-free
Riemannian martingale-difference noise with bounded conditional second moment along the
iterates `x_n = riemannianStochasticIter I a α (fun k y ↦ ξ k w y) (x₀ w) n`, then
`x_n → a` almost surely. -/
theorem tendsto_ae_riemannianStochasticIter
    [MeasurableSpace M] [BorelSpace M]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {a : M} {α : ℕ → ℝ} {ξ : ℕ → Ω → (y : M) → TangentSpace I y} {x₀ : Ω → M}
    {L μ σ : ℝ}
    (hf_lip : HasRiemannianLipschitzGrad I (nodeLoss a) L)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ))
    (ha : IsRobbinsMonroStepSize α)
    (hx₀_L2 : MemLp (fun w ↦ dist a (x₀ w)) 2 P)
    (hξ : IsRiemannianMartingaleNoise I M
      (fun n w ↦ riemannianStochasticIter I a α (fun k y ↦ ξ k w y) (x₀ w) n) ξ ℱ P)
    (hξ_var : ∀ n : ℕ,
      condExp (ℱ n) P (fun w ↦ ‖ξ n w
        (riemannianStochasticIter I a α (fun k y ↦ ξ k w y) (x₀ w) n)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ σ ^ 2) :
    ∀ᵐ w ∂P, Tendsto
      (fun n ↦ riemannianStochasticIter I a α (fun k y ↦ ξ k w y) (x₀ w) n) atTop (𝓝 a) := by
  let X : ℕ → Ω → M :=
    fun n w ↦ riemannianStochasticIter I a α (fun k y ↦ ξ k w y) (x₀ w) n
  let g_vec : ∀ y : M, TangentSpace I y := fun y ↦ mgradient I (nodeLoss a) y
  have : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hg_cont : Continuous (fun y : M ↦ (TotalSpace.mk' E y (g_vec y) : TangentBundle I M)) :=
    continuous_mgradient_of_contMDiff hf_lip.contMDiff
  have hg_norm_cont : Continuous (fun y : M ↦ ‖g_vec y‖) :=
    continuous_norm_mgradient hf_lip.contMDiff
  have hX_dist_L2 : ∀ n : ℕ, MemLp (fun w ↦ dist a (X n w)) 2 P := by
    intro n
    induction n with
    | zero => exact hx₀_L2
    | succ k ih =>
      have hmeas_k1 : Measurable (X (k + 1)) :=
        (hξ.adapted_state (k + 1)).mono (ℱ.le (k + 1)) le_rfl
      have hdist_meas : AEStronglyMeasurable (fun w ↦ dist a (X (k + 1) w)) P :=
        ((continuous_const.dist continuous_id).measurable.comp hmeas_k1).aestronglyMeasurable
      let rhs : Ω → ℝ := fun w ↦ (1 + |α k| * L) * dist a (X k w) + |α k| * ‖ξ k w (X k w)‖
      have hrhs_L2 : MemLp rhs 2 P :=
        (ih.const_mul (1 + |α k| * L)).add ((hξ.memLp_norm k).const_mul |α k|)
      refine hrhs_L2.mono' hdist_meas (ae_of_all _ fun w ↦ ?_)
      have hstep : X (k + 1) w = riemannianExp I M (X k w)
          (-α k • g_vec (X k w) + α k • ξ k w (X k w)) := by
        simp only [X, riemannianStochasticIter_succ, riemannianStochasticStep_def, g_vec]
      have htri : dist a (X (k + 1) w) ≤ dist a (X k w) + dist (X k w) (X (k + 1) w) :=
        dist_triangle _ _ _
      have hexp : dist (X k w) (X (k + 1) w) ≤
          ‖-α k • g_vec (X k w) + α k • ξ k w (X k w)‖ := by
        rw [hstep]
        exact dist_riemannianExp_le (X k w) _
      have htan : ‖-α k • g_vec (X k w) + α k • ξ k w (X k w)‖ ≤
          |α k| * (L * dist a (X k w)) + |α k| * ‖ξ k w (X k w)‖ := by
        calc
          ‖-α k • g_vec (X k w) + α k • ξ k w (X k w)‖
              ≤ ‖-α k • g_vec (X k w)‖ + ‖α k • ξ k w (X k w)‖ := norm_add_le _ _
          _ = |α k| * ‖g_vec (X k w)‖ + |α k| * ‖ξ k w (X k w)‖ := by
            rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs]
          _ ≤ |α k| * (L * dist a (X k w)) + |α k| * ‖ξ k w (X k w)‖ := by
            gcongr
            exact norm_mgradient_nodeLoss_le_mul_dist hf_lip (X k w)
      rw [Real.norm_of_nonneg dist_nonneg]
      linarith
  let V : ℕ → Ω → ℝ := fun n w ↦ nodeLoss a (X n w)
  let β : ℕ → Ω → ℝ := fun n _ ↦ L ^ 3 * α n ^ 2
  let D : ℕ → Ω → ℝ := fun n w ↦ α n * ‖g_vec (X n w)‖ ^ 2
  let ξ' : ℕ → Ω → ℝ := fun n _ ↦ L * α n ^ 2 * σ ^ 2
  have hV_adp : StronglyAdapted ℱ V := fun n ↦ by
    have hcont_V : Continuous (nodeLoss a : M → ℝ) :=
      (continuous_const.dist continuous_id).pow 2
    exact (hcont_V.measurable.comp (hξ.adapted_state n)).stronglyMeasurable
  have hD_adp : StronglyAdapted ℱ D := fun n ↦ by
    have hcont_D : Continuous (fun y : M ↦ α n * ‖g_vec y‖ ^ 2) :=
      continuous_const.mul (hg_norm_cont.pow 2)
    exact (hcont_D.measurable.comp (hξ.adapted_state n)).stronglyMeasurable
  have hV_int : ∀ n : ℕ, Integrable (V n) P := fun n ↦ (hX_dist_L2 n).integrable_sq
  have hL_nn : 0 ≤ L := hf_lip.nonneg
  have hD_int : ∀ n : ℕ, Integrable (D n) P := fun n ↦ by
    refine ((hV_int n).const_mul (α n * L ^ 2)).mono'
      ((hD_adp n).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    have hg_sq : ‖g_vec (X n w)‖ ^ 2 ≤ L ^ 2 * V n w := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_mgradient_nodeLoss_le_mul_dist hf_lip (X n w)) 2
      rw [mul_pow] at hsq
      exact hsq
    have hD_nn : 0 ≤ D n w := mul_nonneg (ha.nonneg n) (sq_nonneg _)
    rw [Real.norm_of_nonneg hD_nn]
    calc
      α n * ‖g_vec (X n w)‖ ^ 2 ≤ α n * (L ^ 2 * V n w) :=
        mul_le_mul_of_nonneg_left hg_sq (ha.nonneg n)
      _ = α n * L ^ 2 * V n w := by ring
  have hξ_sq_int : ∀ n : ℕ, Integrable (fun w ↦ ‖ξ n w (X n w)‖ ^ 2) P :=
    fun n ↦ (hξ.memLp_norm n).integrable_sq
  have hg_L2 : ∀ n : ℕ, MemLp (fun w ↦ ‖g_vec (X n w)‖) 2 P := fun n ↦ by
    have hsm : AEStronglyMeasurable (fun w ↦ ‖g_vec (X n w)‖) P :=
      (hg_norm_cont.measurable.comp
        ((hξ.adapted_state n).mono (ℱ.le n) le_rfl)).aestronglyMeasurable
    refine ((hX_dist_L2 n).const_mul L).mono' hsm (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_mgradient_nodeLoss_le_mul_dist hf_lip (X n w)
  have hinner_int : ∀ n : ℕ, Integrable (fun w ↦ inner ℝ (g_vec (X n w)) (ξ n w (X n w))) P :=
    fun n ↦ by
      have hsm : AEStronglyMeasurable (fun w ↦ inner ℝ (g_vec (X n w)) (ξ n w (X n w))) P :=
        ((hξ.stronglyMeasurable_inner_succ n g_vec hg_cont).mono
          (ℱ.le (n + 1))).aestronglyMeasurable
      have hmaj : Integrable (fun w ↦ ‖g_vec (X n w)‖ ^ 2 + ‖ξ n w (X n w)‖ ^ 2) P :=
        (hg_L2 n).integrable_sq.add (hξ_sq_int n)
      refine hmaj.mono' hsm (ae_of_all _ fun w ↦ ?_)
      have hcs : |inner ℝ (g_vec (X n w)) (ξ n w (X n w))| ≤
          ‖g_vec (X n w)‖ * ‖ξ n w (X n w)‖ := abs_real_inner_le_norm _ _
      have ham : 2 * (‖g_vec (X n w)‖ * ‖ξ n w (X n w)‖) ≤
          ‖g_vec (X n w)‖ ^ 2 + ‖ξ n w (X n w)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g_vec (X n w)‖ - ‖ξ n w (X n w)‖)]
      have hprod : 0 ≤ ‖g_vec (X n w)‖ * ‖ξ n w (X n w)‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs]
      linarith
  have hasm : IsAlmostSupermartingale V β D ξ' ℱ P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_adp, fun _ ↦ stronglyMeasurable_const, hD_adp, fun _ ↦ stronglyMeasurable_const,
      hV_int, fun _ ↦ ae_of_all _ fun _ ↦ nodeLoss_nonneg _ _,
      fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg (pow_nonneg hL_nn 3) (sq_nonneg _),
      fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg (ha.nonneg n) (sq_nonneg _),
      fun n ↦ ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg hL_nn (sq_nonneg _)) (sq_nonneg _),
      fun n ↦ ?_⟩
    let A₁ : Ω → ℝ := fun w ↦ (1 + L ^ 3 * α n ^ 2) * V n w - D n w
    let A₂ : Ω → ℝ := fun w ↦ L * α n ^ 2 * ‖ξ n w (X n w)‖ ^ 2
    let A₃ : Ω → ℝ := fun w ↦ α n * inner ℝ (g_vec (X n w)) (ξ n w (X n w))
    have hA₁_meas : StronglyMeasurable[ℱ n] A₁ :=
      (stronglyMeasurable_const.mul (hV_adp n)).sub (hD_adp n)
    have hA₁_int : Integrable A₁ P := ((hV_int n).const_mul _).sub (hD_int n)
    have hA₂_int : Integrable A₂ P := (hξ_sq_int n).const_mul _
    have hA₃_int : Integrable A₃ P := (hinner_int n).const_mul _
    have hpwise : V (n + 1) ≤ᵐ[P] fun w ↦ (A₁ w + A₂ w) + A₃ w :=
      ae_of_all _ fun w ↦ by
        have hstep := nodeLoss_riemannianStochasticStep_le hf_lip (X n w) (α n) (ξ n w (X n w))
        simpa only [V, X, A₁, A₂, A₃, g_vec, riemannianStochasticIter_succ] using hstep
    have hmono : condExp (ℱ n) P (V (n + 1)) ≤ᵐ[P]
        condExp (ℱ n) P (fun w ↦ (A₁ w + A₂ w) + A₃ w) :=
      condExp_mono (hV_int (n + 1)) ((hA₁_int.add hA₂_int).add hA₃_int) hpwise
    have hsplit1 : condExp (ℱ n) P (fun w ↦ (A₁ w + A₂ w) + A₃ w) =ᵐ[P]
        condExp (ℱ n) P (fun w ↦ A₁ w + A₂ w) + condExp (ℱ n) P A₃ :=
      condExp_add (hA₁_int.add hA₂_int) hA₃_int (ℱ n)
    have hsplit2 : condExp (ℱ n) P (fun w ↦ A₁ w + A₂ w) =ᵐ[P]
        condExp (ℱ n) P A₁ + condExp (ℱ n) P A₂ :=
      condExp_add hA₁_int hA₂_int (ℱ n)
    have hce1 : condExp (ℱ n) P A₁ = A₁ :=
      condExp_of_stronglyMeasurable (ℱ.le n) hA₁_meas hA₁_int
    have hce2 : condExp (ℱ n) P A₂ ≤ᵐ[P] ξ' n := by
      have hsmul : condExp (ℱ n) P A₂ =ᵐ[P]
          (L * α n ^ 2) • condExp (ℱ n) P (fun w ↦ ‖ξ n w (X n w)‖ ^ 2) :=
        condExp_smul (L * α n ^ 2) (fun w ↦ ‖ξ n w (X n w)‖ ^ 2) (ℱ n)
      filter_upwards [hsmul, hξ_var n] with w hw1 hw2
      rw [hw1]
      exact mul_le_mul_of_nonneg_left hw2 (mul_nonneg hL_nn (sq_nonneg _))
    have hce3 : condExp (ℱ n) P A₃ =ᵐ[P] 0 := by
      have hsmul : condExp (ℱ n) P A₃ =ᵐ[P]
          α n • condExp (ℱ n) P (fun w ↦ inner ℝ (g_vec (X n w)) (ξ n w (X n w))) :=
        condExp_smul (α n) (fun w ↦ inner ℝ (g_vec (X n w)) (ξ n w (X n w))) (ℱ n)
      filter_upwards [hsmul, hξ.condExp_inner_ae_eq_zero n g_vec hg_cont (hg_L2 n)]
        with w hw1 hw2
      simp only [hw1, Pi.smul_apply, smul_eq_mul]
      rw [hw2, Pi.zero_apply, mul_zero]
    filter_upwards [hmono, hsplit1, hsplit2, hce2, hce3] with w hm hs1 hs2 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at hs1 hs2 h3 ⊢
    rw [hs1, hs2, hce1, h3, add_zero] at hm
    dsimp only [A₁, β, ξ'] at hm h2 ⊢
    linarith
  have hβ_sum : ∀ᵐ w ∂P, Summable (fun n ↦ β n w) :=
    ae_of_all _ fun _ ↦ (ha.summable_sq.mul_left (L ^ 3))
  have hξ'_sum : ∀ᵐ w ∂P, Summable (fun n ↦ ξ' n w) :=
    ae_of_all _ fun _ ↦ (ha.summable_sq.mul_left L).mul_right (σ ^ 2)
  have hrs := hasm.ae_summable_and_exists_tendsto hβ_sum hξ'_sum
  filter_upwards [hrs.1, hrs.2] with w hD_sum ⟨v, hv_nn, hv_lim⟩
  have hμ_pos : 0 < μ := by linarith [hpl.m_pos]
  have hαV_sum : Summable (fun n ↦ α n * V n w) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha.nonneg n) (nodeLoss_nonneg _ _))
      (fun n ↦ ?_) (hD_sum.mul_left (1 / (4 * μ)))
    have hpl_n := hpl.le_norm_sq (X n w)
    rw [sub_zero] at hpl_n
    have hle : (4 * μ) * (α n * V n w) ≤ D n w := by
      have h1 : α n * (2 * (2 * μ) * V n w) ≤ α n * ‖g_vec (X n w)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpl_n (ha.nonneg n)
      dsimp only [D, g_vec]
      linarith
    have h4μ_pos : 0 < 4 * μ := by positivity
    calc
      α n * V n w = (1 / (4 * μ)) * ((4 * μ) * (α n * V n w)) := by
        field_simp [h4μ_pos.ne']
      _ ≤ (1 / (4 * μ)) * D n w := mul_le_mul_of_nonneg_left hle (by positivity)
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    have hev : ∀ᶠ n in atTop, v / 2 ≤ V n w := by
      filter_upwards [hv_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))] with n hn
      exact hn.le
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    have htail_sum : Summable (fun k ↦ α (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ha.nonneg (k + N)) (fun k ↦ ?_)
        (((summable_nat_add_iff N).mpr hαV_sum).mul_left (2 / v))
      have hk := hN (k + N) (Nat.le_add_left N k)
      have hmul : (v / 2) * α (k + N) ≤ α (k + N) * V (k + N) w := by
        calc
          (v / 2) * α (k + N) = α (k + N) * (v / 2) := by ring
          _ ≤ α (k + N) * V (k + N) w := mul_le_mul_of_nonneg_left hk (ha.nonneg (k + N))
      calc
        α (k + N) = (2 / v) * ((v / 2) * α (k + N)) := by field_simp [hv_pos.ne']
        _ ≤ (2 / v) * (α (k + N) * V (k + N) w) := mul_le_mul_of_nonneg_left hmul (by positivity)
    exact ha.not_summable ((summable_nat_add_iff N).mp htail_sum)
  rw [hv_zero] at hv_lim
  rw [tendsto_iff_dist_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (V n w)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hv_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  dsimp only [V, X]
  rw [nodeLoss_def, Real.sqrt_sq dist_nonneg, dist_comm]

/-- **Exact step-size reparametrization equivalence** between `geodesicLogStochasticIter` and
`riemannianStochasticIter` whenever
`mgradient I (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog I M y a` holds everywhere on `M`. -/
theorem geodesicLogStochasticIter_eq_riemannianStochasticIter
    {a : M}
    (hgrad : ∀ y : M, mgradient I (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog I M y a)
    (α : ℕ → ℝ) (η : ℕ → (y : M) → TangentSpace I y) (x₀ : M) (n : ℕ) :
    geodesicLogStochasticIter I a α (fun k y ↦ α k • η k y) x₀ n =
      riemannianStochasticIter I a (fun k ↦ α k / 2) (fun k y ↦ (2 : ℝ) • η k y) x₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [geodesicLogStochasticIter_succ, riemannianStochasticIter_succ, ih]
    rw [geodesicLogStochasticStep_def, riemannianStochasticStep_def, hgrad]
    congr 1
    rw [smul_smul, smul_smul]
    have hc1 : -(α k / 2) * (-2 : ℝ) = α k := by ring
    have hc2 : (α k / 2) * (2 : ℝ) = α k := by ring
    rw [hc1, hc2]

/-- **Main Theorem 2 (Coordinate-free geodesic-logarithm SGD convergence)**:
under the exact gradient-logarithm relation
`mgradient I (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog I M y a`,
Lipschitz gradient, PL inequality, Robbins–Monro step sizes, and coordinate-free
martingale-difference noise,
`geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n → a` almost surely. -/
theorem tendsto_ae_geodesicLogStochasticIter_of_mgradient_eq
    [MeasurableSpace M] [BorelSpace M]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {a : M} {α : ℕ → ℝ} {ξ : ℕ → Ω → (y : M) → TangentSpace I y} {x₀ : Ω → M}
    {L μ σ : ℝ}
    (hgrad : ∀ y : M, mgradient I (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog I M y a)
    (hf_lip : HasRiemannianLipschitzGrad I (nodeLoss a) L)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ))
    (ha : IsRobbinsMonroStepSize α)
    (hx₀_L2 : MemLp (fun w ↦ dist a (x₀ w)) 2 P)
    (hξ : IsRiemannianMartingaleNoise I M
      (fun n w ↦ geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n) ξ ℱ P)
    (hξ_var : ∀ n : ℕ,
      condExp (ℱ n) P (fun w ↦ ‖ξ n w
        (geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ σ ^ 2) :
    ∀ᵐ w ∂P, Tendsto
      (fun n ↦ geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n)
      atTop (𝓝 a) := by
  have heq :
      (fun n w ↦ geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n) =
      (fun n w ↦ riemannianStochasticIter I a (fun k ↦ α k / 2)
        (fun k y ↦ (2 : ℝ) • ξ k w y) (x₀ w) n) := by
    funext n w
    exact geodesicLogStochasticIter_eq_riemannianStochasticIter I hgrad α (fun k y ↦ ξ k w y)
      (x₀ w) n
  have ha' : IsRobbinsMonroStepSize (fun k ↦ α k / 2) := by
    simpa [div_eq_mul_inv, mul_comm] using ha.const_mul (by norm_num : (0 : ℝ) < 1 / 2)
  have hξ' : IsRiemannianMartingaleNoise I M
      (fun n w ↦ riemannianStochasticIter I a (fun k ↦ α k / 2)
        (fun k y ↦ (2 : ℝ) • ξ k w y) (x₀ w) n)
      (fun n w y ↦ (2 : ℝ) • ξ n w y) ℱ P := by
    rw [← heq]
    exact hξ.smul_const 2
  have hξ'_var : ∀ n : ℕ,
      condExp (ℱ n) P (fun w ↦ ‖(2 : ℝ) • ξ n w
        (riemannianStochasticIter I a (fun k ↦ α k / 2)
          (fun k y ↦ (2 : ℝ) • ξ k w y) (x₀ w) n)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ (2 * σ) ^ 2 := by
    intro n
    have hfun : (fun w ↦ ‖(2 : ℝ) • ξ n w
          (riemannianStochasticIter I a (fun k ↦ α k / 2)
            (fun k y ↦ (2 : ℝ) • ξ k w y) (x₀ w) n)‖ ^ 2) =
        (4 : ℝ) • fun w ↦ ‖ξ n w
          (geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n)‖ ^ 2 := by
      ext w
      have hpt := congrFun (congrFun heq n) w
      rw [← hpt, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      norm_num
    rw [hfun]
    have hsmul := condExp_smul (μ := P) (4 : ℝ)
      (fun w ↦ ‖ξ n w (geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n)‖ ^ 2)
      (ℱ n)
    filter_upwards [hsmul, hξ_var n] with w hw1 hw2
    rw [hw1]
    calc
      (4 : ℝ) * condExp (ℱ n) P (fun w ↦ ‖ξ n w
          (geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n)‖ ^ 2) w
          ≤ 4 * σ ^ 2 := mul_le_mul_of_nonneg_left hw2 (by norm_num)
      _ = (2 * σ) ^ 2 := by ring
  have hconv := tendsto_ae_riemannianStochasticIter I hf_lip hpl ha' hx₀_L2 hξ' hξ'_var
  filter_upwards [hconv] with w hw
  have hpt :
      (fun n ↦ geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ k w y) (x₀ w) n) =
        fun n ↦ riemannianStochasticIter I a (fun k ↦ α k / 2)
          (fun k y ↦ (2 : ℝ) • ξ k w y) (x₀ w) n :=
    funext fun n ↦ congrFun (congrFun heq n) w
  rwa [hpt]

end Convergence

/-! ### 4. Finite-Dimensional Inner Product Space Specialization -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On any finite-dimensional real inner product space `F`, the Riemannian gradient of `nodeLoss a`
at `y` equals `(2 : ℝ) • (y - a)`. -/
theorem mgradient_nodeLoss_innerProductSpace (a y : F) :
    mgradient 𝓘(ℝ, F) (nodeLoss a) y = (2 : ℝ) • (y - a) := by
  have hloss : nodeLoss a = fun z : F ↦ ‖z - a‖ ^ 2 := by
    ext z
    rw [nodeLoss_def, dist_comm, dist_eq_norm]
  have hd : HasFDerivAt (fun z : F ↦ ‖z - a‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - a)) y := by
    have hsub : HasFDerivAt (fun z : F ↦ z - a) (ContinuousLinearMap.id ℝ F) y :=
      (hasFDerivAt_id y).sub_const a
    have hnsq := (hasStrictFDerivAt_norm_sq (y - a)).hasFDerivAt.comp y hsub
    rw [ContinuousLinearMap.comp_id, two_smul, ← two_smul ℝ] at hnsq
    exact hnsq
  rw [hloss, mgradient_eq_gradient]
  change (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fun z : F ↦ ‖z - a‖ ^ 2) y) = _
  rw [hd.fderiv]
  have hdual :
      (2 : ℝ) • innerSL ℝ (y - a) = (InnerProductSpace.toDual ℝ F) ((2 : ℝ) • (y - a)) := by
    ext u
    rw [smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [hdual, (InnerProductSpace.toDual ℝ F).symm_apply_apply]

/-- On any finite-dimensional real inner product space `F`, the minimizing Riemannian logarithm
`riemannianMinLog 𝓘(ℝ, F) F p q` equals `q - p` (via `NormedSpace.fromTangentSpace p`). -/
theorem riemannianMinLog_innerProductSpace (p q : F) :
    riemannianMinLog 𝓘(ℝ, F) F p q = (NormedSpace.fromTangentSpace p).symm (q - p) := by
  have hexp : riemannianExp 𝓘(ℝ, F) F p (riemannianMinLog 𝓘(ℝ, F) F p q) = q :=
    riemannianExp_riemannianMinLog p q
  rw [riemannianExp_model_space] at hexp
  have hsub : NormedSpace.fromTangentSpace p (riemannianMinLog 𝓘(ℝ, F) F p q) = q - p :=
    eq_sub_of_add_eq' hexp
  exact (NormedSpace.fromTangentSpace p).symm_apply_eq.mpr hsub

/-- On any finite-dimensional real inner product space `F`, `nodeLoss a` has `2`-Lipschitz
Riemannian gradient. -/
theorem hasRiemannianLipschitzGrad_nodeLoss_innerProductSpace (a : F) :
    HasRiemannianLipschitzGrad 𝓘(ℝ, F) (nodeLoss a) 2 := by
  have hloss : nodeLoss a = fun z : F ↦ ‖z - a‖ ^ 2 := by
    ext z
    rw [nodeLoss_def, dist_comm, dist_eq_norm]
  have hcd : ContDiff ℝ 1 (nodeLoss a) := by
    rw [hloss]
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top)
  refine hasRiemannianLipschitzGrad_of_innerProductSpace (by norm_num) hcd fun x y ↦ ?_
  have hg : ∀ z : F, gradient (nodeLoss a) z = (2 : ℝ) • (z - a) := fun z ↦ by
    have hm := mgradient_nodeLoss_innerProductSpace a z
    rwa [mgradient_eq_gradient] at hm
  rw [hg x, hg y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hsub : (x - a) - (y - a) = x - y := by abel
  rw [hsub]

/-- On any finite-dimensional real inner product space `F`, `nodeLoss a` satisfies the Riemannian
Polyak–Łojasiewicz inequality `HasRiemannianPL 𝓘(ℝ, F) (nodeLoss a) 0 2`. -/
theorem hasRiemannianPL_nodeLoss_innerProductSpace (a : F) :
    HasRiemannianPL 𝓘(ℝ, F) (nodeLoss a) 0 2 := by
  refine ⟨by norm_num, fun y ↦ ?_⟩
  let v : TangentSpace 𝓘(ℝ, F) y := (2 : ℝ) • (y - a)
  have hv : ‖v‖ = ‖(2 : ℝ) • (y - a)‖ := norm_tangentSpace_vectorSpace
  change 2 * (2 : ℝ) * (nodeLoss a y - 0) ≤ ‖mgradient 𝓘(ℝ, F) (nodeLoss a) y‖ ^ 2
  rw [mgradient_nodeLoss_innerProductSpace a y]
  change 2 * (2 : ℝ) * (nodeLoss a y - 0) ≤ ‖v‖ ^ 2
  rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, nodeLoss_def, dist_comm,
    dist_eq_norm]
  linarith

/-- Linear isometry frame `y ↦ (NormedSpace.fromTangentSpace y).symm` on a finite-dimensional
real inner product space `F`. -/
private def innerProductSpaceFrame (y : F) : F ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, F) y where
  toLinearEquiv := (NormedSpace.fromTangentSpace y).symm.toLinearEquiv
  norm_map' u := by
    have h := norm_tangentSpace_vectorSpace (F := F)
      (v := (NormedSpace.fromTangentSpace y).symm u)
    change ‖(NormedSpace.fromTangentSpace y).symm u‖ = ‖u‖
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

omit [FiniteDimensional ℝ F] in
private lemma continuous_innerProductSpaceFrame (u : F) :
    Continuous (fun y : F ↦
      (TotalSpace.mk' F y (innerProductSpaceFrame y u) : TangentBundle 𝓘(ℝ, F) F)) := by
  have heq : (fun y : F ↦
      (TotalSpace.mk' F y (innerProductSpaceFrame y u) : TangentBundle 𝓘(ℝ, F) F)) =
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm ∘ (fun y : F ↦ (y, u)) := by
    ext y <;> rfl
  rw [heq]
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- **Euclidean / inner-product-space specialization of Theorem 1 (`riemannianStochasticIter`)**:
for any finite-dimensional real inner product space `F`, Robbins–Monro step sizes `α`, `L²` initial
state `x₀`, and `L²` martingale-difference noise `η` with bounded conditional second moment,
`riemannianStochasticIter 𝓘(ℝ, F) a α (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (η k w))
(x₀ w) n → a` almost surely. -/
theorem tendsto_ae_riemannianStochasticIter_innerProductSpace
    [MeasurableSpace F] [BorelSpace F]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {a : F} {α : ℕ → ℝ} {η : ℕ → Ω → F} {x₀ : Ω → F} {σ : ℝ}
    (ha : IsRobbinsMonroStepSize α)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    (hη_meas : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (η n))
    (hη_L2 : ∀ n : ℕ, MemLp (η n) 2 P)
    (hη_ce : ∀ n : ℕ, condExp (ℱ n) P (η n) =ᵐ[P] 0)
    (hη_var : ∀ n : ℕ, condExp (ℱ n) P (fun w ↦ ‖η n w‖ ^ 2) ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    ∀ᵐ w ∂P, Tendsto
      (fun n ↦ riemannianStochasticIter 𝓘(ℝ, F) a α
        (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (η k w)) (x₀ w) n) atTop (𝓝 a) := by
  let X : ℕ → Ω → F :=
    fun n w ↦ riemannianStochasticIter 𝓘(ℝ, F) a α
      (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (η k w)) (x₀ w) n
  have hX_meas : ∀ n : ℕ, Measurable[ℱ n] (X n) := by
    intro n
    induction n with
    | zero => exact hx₀_meas.measurable
    | succ k ih =>
      have hsucc : X (k + 1) = fun w ↦
          X k w + (-α k • ((2 : ℝ) • (X k w - a)) + α k • η k w) := by
        ext w
        dsimp only [X]
        rw [riemannianStochasticIter_succ, riemannianStochasticStep_def, riemannianExp_model_space,
          mgradient_nodeLoss_innerProductSpace]
        simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      rw [hsucc]
      have hXk : StronglyMeasurable[ℱ (k + 1)] (X k) :=
        (ih.mono (ℱ.mono k.le_succ) le_rfl).stronglyMeasurable
      exact (hXk.add (((hXk.sub stronglyMeasurable_const).const_smul (2 : ℝ)).const_smul
        (-α k) |>.add ((hη_meas k).const_smul (α k)))).measurable
  have hx₀_dist_L2 : MemLp (fun w ↦ dist a (x₀ w)) 2 P := by
    have hsm : AEStronglyMeasurable (fun w ↦ dist a (x₀ w)) P :=
      (continuous_const.dist continuous_id).measurable.aestronglyMeasurable.comp_measurable
        (hx₀_meas.measurable.mono (ℱ.le 0) le_rfl)
    refine (hx₀_L2.norm.add (memLp_const ‖a‖)).mono' hsm (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    exact norm_sub_le (x₀ w) a
  have hξ := isRiemannianMartingaleNoise_of_isometryFrame 𝓘(ℝ, F)
    (innerProductSpaceFrame (F := F)) (continuous_innerProductSpaceFrame (F := F))
    hX_meas hη_meas hη_L2 (condExp_inner_eq_zero_of_condExp_eq_zero hη_L2 hη_ce)
  have hξ_var : ∀ n : ℕ,
      condExp (ℱ n) P (fun w ↦ ‖innerProductSpaceFrame (X n w) (η n w)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ σ ^ 2 := by
    intro n
    have heq : (fun w ↦ ‖innerProductSpaceFrame (X n w) (η n w)‖ ^ 2) =
        fun w ↦ ‖η n w‖ ^ 2 := by
      ext w
      rw [(innerProductSpaceFrame (X n w)).norm_map (η n w)]
    rw [heq]
    exact hη_var n
  have hpl : HasRiemannianPL 𝓘(ℝ, F) (nodeLoss a) 0 (2 * 1) := by
    simpa only [mul_one] using hasRiemannianPL_nodeLoss_innerProductSpace a
  exact tendsto_ae_riemannianStochasticIter 𝓘(ℝ, F)
    (hasRiemannianLipschitzGrad_nodeLoss_innerProductSpace a) hpl ha hx₀_dist_L2 hξ hξ_var

/-- **Euclidean / inner-product-space specialization of Theorem 2 (`geodesicLogStochasticIter`)**:
for any finite-dimensional real inner product space `F`, Robbins–Monro step sizes `α`, `L²` initial
state `x₀`, and `L²` martingale-difference noise `η` with bounded conditional second moment,
`geodesicLogStochasticIter 𝓘(ℝ, F) a α (fun k y ↦ (NormedSpace.fromTangentSpace y).symm
(α k • η k w)) (x₀ w) n → a` almost surely. -/
theorem tendsto_ae_geodesicLogStochasticIter_innerProductSpace
    [MeasurableSpace F] [BorelSpace F]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {a : F} {α : ℕ → ℝ} {η : ℕ → Ω → F} {x₀ : Ω → F} {σ : ℝ}
    (ha : IsRobbinsMonroStepSize α)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 P)
    (hη_meas : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (η n))
    (hη_L2 : ∀ n : ℕ, MemLp (η n) 2 P)
    (hη_ce : ∀ n : ℕ, condExp (ℱ n) P (η n) =ᵐ[P] 0)
    (hη_var : ∀ n : ℕ, condExp (ℱ n) P (fun w ↦ ‖η n w‖ ^ 2) ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    ∀ᵐ w ∂P, Tendsto
      (fun n ↦ geodesicLogStochasticIter 𝓘(ℝ, F) a α
        (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (α k • η k w)) (x₀ w) n)
      atTop (𝓝 a) := by
  have hgrad : ∀ y : F,
      mgradient 𝓘(ℝ, F) (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog 𝓘(ℝ, F) F y a := by
    intro y
    rw [mgradient_nodeLoss_innerProductSpace, riemannianMinLog_innerProductSpace, ← map_smul]
    have hsm : (-2 : ℝ) • (a - y) = (2 : ℝ) • (y - a) := by
      rw [← neg_sub y a, smul_neg, neg_smul, neg_neg]
    rw [hsm]
    rfl
  let ξ : ℕ → Ω → (y : F) → TangentSpace 𝓘(ℝ, F) y :=
    fun n w y ↦ (NormedSpace.fromTangentSpace y).symm (η n w)
  have hiter_eq : ∀ (w : Ω) (n : ℕ),
      geodesicLogStochasticIter 𝓘(ℝ, F) a α
        (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (α k • η k w)) (x₀ w) n =
      geodesicLogStochasticIter 𝓘(ℝ, F) a α (fun k y ↦ α k • ξ k w y) (x₀ w) n := by
    intro w n
    congr 2
  let X : ℕ → Ω → F :=
    fun n w ↦ geodesicLogStochasticIter 𝓘(ℝ, F) a α (fun k y ↦ α k • ξ k w y) (x₀ w) n
  have hX_meas : ∀ n : ℕ, Measurable[ℱ n] (X n) := by
    intro n
    induction n with
    | zero => exact hx₀_meas.measurable
    | succ k ih =>
      have hsucc : X (k + 1) = fun w ↦
          X k w + (α k • (a - X k w) + α k • η k w) := by
        ext w
        dsimp only [X, ξ]
        rw [geodesicLogStochasticIter_succ, geodesicLogStochasticStep_def,
          riemannianExp_model_space, riemannianMinLog_innerProductSpace, map_add, map_smul,
          map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [hsucc]
      have hXk : StronglyMeasurable[ℱ (k + 1)] (X k) :=
        (ih.mono (ℱ.mono k.le_succ) le_rfl).stronglyMeasurable
      exact (hXk.add (((stronglyMeasurable_const.sub hXk).const_smul (α k)).add
        ((hη_meas k).const_smul (α k)))).measurable
  have hx₀_dist_L2 : MemLp (fun w ↦ dist a (x₀ w)) 2 P := by
    have hsm : AEStronglyMeasurable (fun w ↦ dist a (x₀ w)) P :=
      (continuous_const.dist continuous_id).measurable.aestronglyMeasurable.comp_measurable
        (hx₀_meas.measurable.mono (ℱ.le 0) le_rfl)
    refine (hx₀_L2.norm.add (memLp_const ‖a‖)).mono' hsm (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    exact norm_sub_le (x₀ w) a
  have hξ : IsRiemannianMartingaleNoise 𝓘(ℝ, F) F X ξ ℱ P :=
    isRiemannianMartingaleNoise_of_isometryFrame 𝓘(ℝ, F)
      (innerProductSpaceFrame (F := F)) (continuous_innerProductSpaceFrame (F := F))
      hX_meas hη_meas hη_L2 (condExp_inner_eq_zero_of_condExp_eq_zero hη_L2 hη_ce)
  have hξ_var : ∀ n : ℕ,
      condExp (ℱ n) P (fun w ↦ ‖ξ n w (X n w)‖ ^ 2) ≤ᵐ[P] fun _ ↦ σ ^ 2 := by
    intro n
    have heq : (fun w ↦ ‖ξ n w (X n w)‖ ^ 2) = fun w ↦ ‖η n w‖ ^ 2 := by
      ext w
      dsimp only [ξ]
      rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]
    exact hη_var n
  have hpl : HasRiemannianPL 𝓘(ℝ, F) (nodeLoss a) 0 (2 * 1) := by
    simpa only [mul_one] using hasRiemannianPL_nodeLoss_innerProductSpace a
  have hconv := tendsto_ae_geodesicLogStochasticIter_of_mgradient_eq 𝓘(ℝ, F) hgrad
    (hasRiemannianLipschitzGrad_nodeLoss_innerProductSpace a) hpl ha hx₀_dist_L2 hξ hξ_var
  filter_upwards [hconv] with w hw
  simpa only [hiter_eq w] using hw

end InnerProductSpace

end Papers.arxiv_2602_18450

end
