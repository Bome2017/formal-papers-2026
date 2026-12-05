module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Püschel, "Metric-Free Riemannian
   Optimization", arXiv:2606.09465v2, https://arxiv.org/abs/2606.09465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RiemannianRetraction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Analysis.NormedSpace.MetricGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# Metric-Free Riemannian Optimization: Gradients, Transports, and Search Directions

Formalization of Sections 2.1–2.3, 4.1, and 4.2 of Jonas Püschel, *Metric-Free Riemannian
Optimization* (`arXiv:2606.09465v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_09465.strongMgradient`,
  `Papers.arxiv_2606_09465.fromTangentSpace_strongMgradient_eq_gradient`,
  `Papers.arxiv_2606_09465.weakRiemannian_not_exists_mgradient`,
  `Papers.arxiv_2606_09465.changeOfMetric_riesz_rep`,
  `Papers.arxiv_2606_09465.withMetric_mgradient_change`: strong (Hilbert) and finite-dimensional
  Riemannian gradients, weak-Riemannian counterexample, Hilbert-space Euclidean identification, and
  pointwise/bundle metric-change identities.
* `Papers.arxiv_2606_09465.eucLineStep`, `Papers.arxiv_2606_09465.riemLineStep`,
  `Papers.arxiv_2606_09465.riemLineStep_euclidean_eq`: Euclidean and Riemannian retraction
  line-search steps.
* `Papers.arxiv_2606_09465.mfSplitPairing`, `Papers.arxiv_2606_09465.riemDiffPairing`,
  `Papers.arxiv_2606_09465.riemSplitPairing`,
  `Papers.arxiv_2606_09465.riemDiffPairing_eq_riemSplitPairing`,
  `Papers.arxiv_2606_09465.quadraticScalarRetraction_riemDiffPairing_ne_riemSplitPairing`:
  transported gradient-difference vs. split inner-product and metric-free pairings, isometric
  coincidence, and non-isometric counterexample.
* `Papers.arxiv_2606_09465.secondDeriv_metricInner_invariant`,
  `Papers.arxiv_2606_09465.conformalScalarGeodesic_secondDeriv_ne_fderiv`: invariance of the
  ambient second Fréchet derivative under constant Euclidean metric change vs. genuine metric
  dependence of geodesic second derivatives under a spatially varying metric.
* `Papers.arxiv_2606_09465.strongRiemDescent_iff_mfDescent`,
  `Papers.arxiv_2606_09465.strongRiemSuffDescent_iff_strongMfSuffDescent`,
  `Papers.arxiv_2606_09465.strongRiemAngleCond_iff_strongMfAngleCond`,
  `Papers.arxiv_2606_09465.riemDescent_iff_mfDescent`,
  `Papers.arxiv_2606_09465.riemSuffDescent_iff_mfSuffDescent`,
  `Papers.arxiv_2606_09465.riemAngleCond_iff_mfAngleCond`: strong-Hilbert and finite-dimensional
  equivalences for descent, sufficient descent, and angle conditions, together with Hilbert-space
  Euclidean bridges.

## Source correspondence

Source: `arXiv:2606.09465v2`, Sections 2.1–2.3, 4.1, and 4.2.
* Riemannian gradient (Equation (1)) and metric change (Sections 2.1 and 4.1):
  `mvfderiv_apply_eq_norm_sq_of_forall_inner_eq`, `eq_of_forall_inner_eq_mvfderiv`,
  `weakRiemannian_not_exists_mgradient`, `fderiv_gradient_eq_norm_sq`,
  `strongMgradient`, `inner_strongMgradient`, `mvfderiv_apply_strongMgradient`,
  `mvfderiv_mgradient_eq_norm_sq`, `changeOfMetric_riesz_rep`, `strongMgradient_changeOfMetric`,
  `withMetric_mgradient_change`.
* Retractions and vector transports (Sections 2.2–2.3, Equations (2)–(10)):
  `eucLineStep`, `riemLineStep`, `riemLineStep_euclidean_eq`, imported via
  `Optimization.Retraction` and `Optimization.VectorTransport`, specialized in
  `riemDiffPairing_parallelTransport_eq_riemSplitPairing` and `s2ExpRetraction`. In Section 2.3
  (prose following Equation (10)), the text asserts that for the Riemannian exponential map the
  differentiated retraction transport coincides with parallel transport; on positively curved
  manifolds this fails for vectors orthogonal to a nonzero step, as shown by
  `s2ExpRetraction_diffTransport_erratum` on `S²` at `p₀ = (1, 0, 0)` along `v₀ = (0, π/2, 0)`
  where `w₀ = (0, 0, 1)` is shrunk to norm `2 / π ≠ 1` while parallel transport preserves norm `1`.
* Transported vs. split pairings (Example 4.1, Equations (14a)–(14c)): `mfSplitPairing`,
  `riemDiffPairing`, `riemSplitPairing`, `riemDiffPairing_eq_riemSplitPairing`,
  `riemSplitPairing_strongMgradient_eq_mfSplitPairing`, `riemSplitPairing_eq_mfSplitPairing`,
  `euc_riemDiffPairing_eq_riemSplitPairing`,
  `quadraticScalarRetraction_riemDiffPairing_ne_riemSplitPairing`.
* Second-order quantities (Remark 4.2): `eucHessOp`, `metricHessOp`,
  `secondDeriv_metricInner_invariant`, `conformalScalarGeodesic_secondDeriv_ne_fderiv`.
* Search direction conditions (Section 4.2, Equations (15a)–(17c)): `eucDescent`, `mfDescent`,
  `strongRiemDescent`, `riemDescent`, `eucSuffDescent`, `strongRiemSuffDescent`,
  `strongMfSuffDescent`, `riemSuffDescent`, `mfSuffDescent`, `eucAngleCond`,
  `strongRiemAngleCond`, `strongMfAngleCond`, `riemAngleCond`, `mfAngleCond`, and their
  equivalence theorems.
-/

public section

noncomputable section

open Bundle Manifold Optimization TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2606_09465

/-! ### 1. Riemannian Gradients and Change of Metric -/

section GradientIdentities

section WeakOrGeneral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Directional derivative along any Riesz representative `g` of `mvfderiv I f x` is `‖g‖ ^ 2`. -/
theorem mvfderiv_apply_eq_norm_sq_of_forall_inner_eq {f : M → ℝ} {x : M}
    {g : TangentSpace I x} (hg : ∀ v : TangentSpace I x, inner ℝ g v = mvfderiv I f x v) :
    mvfderiv I f x g = ‖g‖ ^ 2 := by rw [← hg g, real_inner_self_eq_norm_sq]

/-- Uniqueness of Riesz representatives of `mvfderiv I f x` on a Riemannian bundle. -/
theorem eq_of_forall_inner_eq_mvfderiv {f : M → ℝ} {x : M} {g₁ g₂ : TangentSpace I x}
    (h₁ : ∀ v : TangentSpace I x, inner ℝ g₁ v = mvfderiv I f x v)
    (h₂ : ∀ v : TangentSpace I x, inner ℝ g₂ v = mvfderiv I f x v) : g₁ = g₂ :=
  ext_inner_right ℝ fun v ↦ (h₁ v).trans (h₂ v).symm

end WeakOrGeneral

/-- Non-existence of Riemannian gradients on weak (incomplete) Riemannian manifolds: there exists
an incomplete inner product space `E`, a smooth linear functional `f : E → ℝ` with nonzero
derivative at `0`, and a point `x : E` admitting no Riesz representative of `mvfderiv 𝓘(ℝ, E) f x`
in `TangentSpace 𝓘(ℝ, E) x`. -/
theorem weakRiemannian_not_exists_mgradient :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (f : E → ℝ) (x : E),
      ¬ CompleteSpace E ∧ MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f ∧ fderiv ℝ f x ≠ 0 ∧
      ¬ ∃ g : TangentSpace 𝓘(ℝ, E) x,
        ∀ v : TangentSpace 𝓘(ℝ, E) x, inner ℝ g v = mvfderiv 𝓘(ℝ, E) f x v := by
  let V0 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Submodule.span ℝ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℝ))
  obtain ⟨ℓ, hℓ_ne, hemp⟩ := NormedSpace.metricGradientSet_c00_eq_empty
  have hnotcomp : ¬ CompleteSpace V0 := by
    intro _
    have hs := InnerProductSpace.metricGradientSet_eq_singleton ℓ
    exact Set.singleton_ne_empty _ (hs.symm.trans hemp)
  have hf_diff : MDifferentiable 𝓘(ℝ, V0) 𝓘(ℝ) (fun y : V0 ↦ ℓ y) := fun y ↦
    ℓ.differentiableAt.mdifferentiableAt
  have hfd_ne : fderiv ℝ (fun y : V0 ↦ ℓ y) 0 ≠ 0 := by
    rw [ℓ.fderiv]
    intro h0
    exact hℓ_ne (by simp [h0])
  refine ⟨V0, inferInstance, inferInstance, fun y ↦ ℓ y, 0, hnotcomp, hf_diff, hfd_ne, ?_⟩
  rintro ⟨g, hg⟩
  let η : V0 := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : V0) g
  have hℓ_eq : ℓ = InnerProductSpace.toDualMap ℝ V0 η := by
    ext w
    have hgw := hg ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : V0)).symm w)
    have hinner :
        inner ℝ η w = inner ℝ g ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : V0)).symm w) := rfl
    have hmv : mvfderiv 𝓘(ℝ, V0) (fun y : V0 ↦ ℓ y) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : V0)).symm w) = ℓ w := by
      rw [mvfderiv_eq_fderiv]
      exact congrArg (fun φ : V0 →L[ℝ] ℝ ↦ φ w) ℓ.fderiv
    change ℓ w = inner ℝ η w
    exact hmv.symm.trans (hgw.symm.trans hinner.symm)
  have hmem : η ∈ NormedSpace.metricGradientSet ℓ := by
    rw [hℓ_eq, InnerProductSpace.metricGradientSet_toDualMap]
    exact Set.mem_singleton η
  rw [hemp] at hmem
  exact hmem

section StrongRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [∀ x : M, CompleteSpace (TangentSpace I x)]

/-- Strong (Hilbert) Riemannian gradient of `f : M → ℝ` at `x` without finite-dimensionality. -/
def strongMgradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I f x)

/-- Definitional expansion of `strongMgradient`. -/
theorem strongMgradient_def (f : M → ℝ) (x : M) : strongMgradient I f x =
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I f x) := by rfl

/-- Riesz representation identity for `strongMgradient`. -/
@[simp, grind =] theorem inner_strongMgradient (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (strongMgradient I f x) v = mvfderiv I f x v := by
  rw [strongMgradient_def]; exact InnerProductSpace.toDual_symm_apply

/-- Directional derivative expressed as the inner product with `strongMgradient`. -/
theorem mvfderiv_eq_inner_strongMgradient (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = inner ℝ (strongMgradient I f x) v := (inner_strongMgradient I f x v).symm

/-- Directional derivative along `strongMgradient` equals its squared norm. -/
theorem mvfderiv_apply_strongMgradient (f : M → ℝ) (x : M) :
    mvfderiv I f x (strongMgradient I f x) = ‖strongMgradient I f x‖ ^ 2 := by
  rw [mvfderiv_eq_inner_strongMgradient, real_inner_self_eq_norm_sq]

/-- Uniqueness characterization of `strongMgradient`. -/
theorem eq_strongMgradient_iff {f : M → ℝ} {x : M} {w : TangentSpace I x} :
    w = strongMgradient I f x ↔ ∀ v : TangentSpace I x, inner ℝ w v = mvfderiv I f x v :=
  ⟨fun h v ↦ h ▸ inner_strongMgradient I f x v,
    fun h ↦ eq_of_forall_inner_eq_mvfderiv I h (inner_strongMgradient I f x)⟩

end StrongRiemannian

section FiniteDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Directional derivative expressed via the finite-dimensional Riemannian gradient `mgradient`. -/
theorem mvfderiv_eq_inner_mgradient (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = inner ℝ (mgradient I f x) v := (TauCeti.Manifold.inner_mgradient v).symm

/-- Directional derivative along `mgradient` equals its squared norm. -/
theorem mvfderiv_mgradient_eq_norm_sq (f : M → ℝ) (x : M) :
    mvfderiv I f x (mgradient I f x) = ‖mgradient I f x‖ ^ 2 := by
  rw [TauCeti.Manifold.mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]

/-- Coincidence of `strongMgradient` and `mgradient` on complete finite-dimensional fibers. -/
theorem strongMgradient_eq_mgradient [∀ x : M, CompleteSpace (TangentSpace I x)]
    (f : M → ℝ) (x : M) : strongMgradient I f x = mgradient I f x :=
  (TauCeti.Manifold.eq_mgradient_iff).mpr (inner_strongMgradient I f x)

end FiniteDim

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fréchet derivative on a real Hilbert space expressed via `gradient`. -/
theorem fderiv_eq_inner_gradient (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = inner ℝ (gradient f x) v := (inner_gradient_left (f := f) (x := x)).symm

/-- Directional derivative along `gradient f x` equals `‖gradient f x‖ ^ 2`. -/
theorem fderiv_gradient_eq_norm_sq (f : E → ℝ) (x : E) :
    fderiv ℝ f x (gradient f x) = ‖gradient f x‖ ^ 2 := by
  rw [fderiv_eq_inner_gradient, real_inner_self_eq_norm_sq]

/-- Identification of `strongMgradient 𝓘(ℝ, E) f x` with `gradient f x` on a real Hilbert space. -/
theorem fromTangentSpace_strongMgradient_eq_gradient (f : E → ℝ) (x : E) :
    NormedSpace.fromTangentSpace x (strongMgradient 𝓘(ℝ, E) f x) = gradient f x := by
  apply ext_inner_right ℝ; intro v
  let w : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm v
  have hin : inner ℝ (NormedSpace.fromTangentSpace x (strongMgradient 𝓘(ℝ, E) f x)) v =
      inner ℝ (strongMgradient 𝓘(ℝ, E) f x) w := by
    change inner ℝ (NormedSpace.fromTangentSpace x (strongMgradient 𝓘(ℝ, E) f x))
        (NormedSpace.fromTangentSpace x w) = _; rfl
  rw [hin, inner_strongMgradient, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, inner_gradient_left]

/-- Identification of `mgradient 𝓘(ℝ, E) f x` with `gradient f x` in finite dimensions. -/
theorem fromTangentSpace_mgradient_eq_gradient [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, E) f x) = gradient f x := by
  apply ext_inner_right ℝ; intro v
  let w : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm v
  have hin : inner ℝ (NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, E) f x)) v =
      inner ℝ (mgradient 𝓘(ℝ, E) f x) w := by
    change inner ℝ (NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, E) f x))
        (NormedSpace.fromTangentSpace x w) = _; rfl
  rw [hin, TauCeti.Manifold.inner_mgradient, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, inner_gradient_left]

end Euclidean

end GradientIdentities

section LineSearchSteps

/-- Euclidean line-search step `x + α • d` (Equation (2)). -/
def eucLineStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) (α : ℝ) : E :=
  x + α • d

/-- Definitional expansion of `eucLineStep`. -/
theorem eucLineStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (eucLineStep : E → E → ℝ → E) = fun x d α ↦ x + α • d := by rfl

/-- Evaluation of `eucLineStep`. -/
@[simp, grind =] theorem eucLineStep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) (α : ℝ) : eucLineStep x d α = x + α • d := by rfl

/-- Riemannian retraction line-search step `R x (α • d)` (Equation (6)). -/
def riemLineStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (R : Retraction I M) (x : M) (d : TangentSpace I x) (α : ℝ) : M :=
  R x (α • d)

/-- Definitional expansion of `riemLineStep`. -/
theorem riemLineStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (R : Retraction I M) :
    riemLineStep R = fun x d α ↦ R x (α • d) := by rfl

/-- Evaluation of `riemLineStep`. -/
@[simp, grind =] theorem riemLineStep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (R : Retraction I M) (x : M) (d : TangentSpace I x) (α : ℝ) :
    riemLineStep R x d α = R x (α • d) := by rfl

/-- On a normed space `E`, `riemLineStep (Retraction.euclidean E)` recovers `eucLineStep`. -/
theorem riemLineStep_euclidean_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) (α : ℝ) :
    riemLineStep (Retraction.euclidean E) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) α =
      eucLineStep x d α := by
  rw [riemLineStep_apply, Retraction.euclidean_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, eucLineStep_apply]

end LineSearchSteps

section PointwiseMetricChange
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Inner product `⟪v, w⟫_M := ⟪M v, w⟫` induced by `Mop : V ≃L[ℝ] V`. -/
def metricInner (Mop : V ≃L[ℝ] V) (v w : V) : ℝ := inner ℝ (Mop v) w

/-- Definitional expansion of `metricInner`. -/
theorem metricInner_def (Mop : V ≃L[ℝ] V) : metricInner Mop = fun v w ↦ inner ℝ (Mop v) w := by
  rfl

/-- Evaluation of `metricInner`. -/
@[simp, grind =] theorem metricInner_apply (Mop : V ≃L[ℝ] V) (v w : V) :
    metricInner Mop v w = inner ℝ (Mop v) w := by rfl

/-- Symmetry of `metricInner` when `Mop` is symmetric with respect to the ambient inner product. -/
theorem metricInner_symm {Mop : V ≃L[ℝ] V}
    (hSym : ∀ u w : V, inner ℝ (Mop u) w = inner ℝ u (Mop w)) (v w : V) :
    metricInner Mop v w = metricInner Mop w v := by
  rw [metricInner_apply, metricInner_apply, hSym v w, real_inner_comm]

/-- Nondegeneracy of `metricInner` when `Mop` is strictly positive on nonzero vectors. -/
theorem eq_of_forall_metricInner_eq {Mop : V ≃L[ℝ] V}
    (hPos : ∀ u : V, u ≠ 0 → 0 < inner ℝ (Mop u) u) {u w : V}
    (h : ∀ v : V, metricInner Mop u v = metricInner Mop w v) : u = w := by
  by_contra hne
  have h0 : metricInner Mop (u - w) (u - w) = 0 := by
    rw [metricInner_apply, map_sub, inner_sub_left, sub_eq_zero]; exact h (u - w)
  exact (hPos (u - w) (sub_ne_zero.mpr hne)).ne' h0

/-- Pointwise change-of-metric Riesz representation: `Mop.symm g_a` uniquely represents `ℓ` in
`metricInner Mop`, and `ℓ v = ⟪g_a, v⟫ = ⟪Mop.symm g_a, v⟫_Mop`. -/
theorem changeOfMetric_riesz_rep {Mop : V ≃L[ℝ] V}
    (hPos : ∀ u : V, u ≠ 0 → 0 < inner ℝ (Mop u) u) (ℓ : V →L[ℝ] ℝ) {g_a : V}
    (hga : ∀ v : V, inner ℝ g_a v = ℓ v) :
    (∀ v : V, metricInner Mop (Mop.symm g_a) v = ℓ v) ∧
      (∀ w : V, (∀ v : V, metricInner Mop w v = ℓ v) ↔ w = Mop.symm g_a) ∧
      (∀ v : V, ℓ v = inner ℝ g_a v ∧ inner ℝ g_a v = metricInner Mop (Mop.symm g_a) v) := by
  have hgb : ∀ v : V, metricInner Mop (Mop.symm g_a) v = ℓ v := fun v ↦ by
    rw [metricInner_apply, Mop.apply_symm_apply, hga v]
  exact ⟨hgb, fun w ↦ ⟨fun hw ↦ eq_of_forall_metricInner_eq hPos fun v ↦
    (hw v).trans (hgb v).symm, fun hw v ↦ hw ▸ hgb v⟩,
    fun v ↦ ⟨(hga v).symm, (hga v).trans (hgb v).symm⟩⟩

/-- Specialization of `changeOfMetric_riesz_rep` to `strongMgradient` on `TangentSpace I x`. -/
theorem strongMgradient_changeOfMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ x : M, CompleteSpace (TangentSpace I x)]
    (f : M → ℝ) (x : M) (Mop : TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hPos : ∀ u : TangentSpace I x, u ≠ 0 → 0 < inner ℝ (Mop u) u) :
    let g_a := strongMgradient I f x; let g_b := Mop.symm g_a
    (∀ w : TangentSpace I x,
      (∀ v : TangentSpace I x, metricInner Mop w v = mvfderiv I f x v) ↔ w = g_b) ∧
      (∀ v : TangentSpace I x,
        mvfderiv I f x v = inner ℝ g_a v ∧ inner ℝ g_a v = metricInner Mop g_b v) :=
  (changeOfMetric_riesz_rep hPos (mvfderiv I f x) (inner_strongMgradient I f x)).2

end PointwiseMetricChange

section WithMetricChange
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Bundle change-of-metric identity via `TauCeti.WithMetric`: for metrics related by
`g_b.inner x v w = g_a.inner x (M_op x v) w`, `M_op x` maps the `g_b`-gradient to the
`g_a`-gradient and `Df(x)[v] = g_a(grad_a, v) = g_b(grad_b, v)`. -/
theorem withMetric_mgradient_change (g_a g_b : ContMDiffRiemannianMetric I n E
    (fun x : M ↦ TangentSpace I x))
    (M_op : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (hrel : ∀ x (v w : TangentSpace I x), g_b.inner x v w = g_a.inner x (M_op x v) w)
    (f : M → ℝ) (x : M) :
    let grad_a := mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g_a x)
    let grad_b := mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g_b x)
    M_op x grad_b = grad_a ∧
      ∀ v : TangentSpace I x,
        mvfderiv I f x v = g_a.inner x grad_a v ∧ mvfderiv I f x v = g_b.inner x grad_b v := by
  intro grad_a grad_b
  have hgrad : ∀ (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
      (v : TangentSpace I x),
      g.inner x (mfderiv I I TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g x)
        (mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric g x))) v = mvfderiv I f x v := by
    intro g v
    have h1 := TauCeti.Manifold.inner_mgradient (I := I)
      (f := f ∘ TauCeti.WithMetric.ofWithMetric) (x := TauCeti.WithMetric.toWithMetric g x)
      (mfderiv I I (TauCeti.WithMetric.toWithMetric g) x v)
    rwa [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h1
  let ga : TangentSpace I x :=
    mfderiv I I TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g_a x) grad_a
  let gb : TangentSpace I x :=
    mfderiv I I TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g_b x) grad_b
  have hga_eq : ga = grad_a :=
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (TauCeti.WithMetric.toWithMetric g_a x) grad_a
  have hgb_eq : gb = grad_b :=
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (TauCeti.WithMetric.toWithMetric g_b x) grad_b
  have hga : ∀ v : TangentSpace I x, g_a.inner x ga v = mvfderiv I f x v := hgrad g_a
  have hgb : ∀ v : TangentSpace I x, g_b.inner x gb v = mvfderiv I f x v := hgrad g_b
  have hEq : M_op x gb = ga := by
    by_contra hne
    have hpos := g_a.pos x (M_op x gb - ga) (sub_ne_zero.mpr hne)
    have hzero : g_a.inner x (M_op x gb - ga) (M_op x gb - ga) = 0 := by
      rw [g_a.symm, map_sub, sub_eq_zero]
      calc g_a.inner x (M_op x gb - ga) (M_op x gb)
          = g_a.inner x (M_op x gb) (M_op x gb - ga) := g_a.symm x _ _
        _ = g_b.inner x gb (M_op x gb - ga) := (hrel x gb _).symm
        _ = mvfderiv I f x (M_op x gb - ga) := hgb _
        _ = g_a.inner x ga (M_op x gb - ga) := (hga _).symm
        _ = g_a.inner x (M_op x gb - ga) ga := g_a.symm x _ _
    exact hpos.ne' hzero
  exact ⟨hga_eq ▸ hgb_eq ▸ hEq, fun v ↦ ⟨(hga_eq ▸ hga v).symm, (hgb_eq ▸ hgb v).symm⟩⟩

end WithMetricChange

/-! ### 2. Transported Difference vs. Split Pairing -/

section Example1

section ManifoldPairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Metric-free split pairing: `Df(R_x(v))[T_{x,v}(d)] - Df(x)[d]`. -/
def mfSplitPairing {R : Retraction I M} (f : M → ℝ) (T : VectorTransport R)
    (x : M) (v d : TangentSpace I x) : ℝ := mvfderiv I f (R x v) (T x v d) - mvfderiv I f x d

/-- Definitional expansion of `mfSplitPairing`. -/
theorem mfSplitPairing_def {R : Retraction I M} (f : M → ℝ) (T : VectorTransport R) :
    mfSplitPairing f T = fun x v d ↦ mvfderiv I f (R x v) (T x v d) - mvfderiv I f x d := by rfl

/-- Evaluation of `mfSplitPairing`. -/
@[simp, grind =] theorem mfSplitPairing_apply {R : Retraction I M} (f : M → ℝ)
    (T : VectorTransport R) (x : M) (v d : TangentSpace I x) :
    mfSplitPairing f T x v d = mvfderiv I f (R x v) (T x v d) - mvfderiv I f x d := by rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Direct Riemannian transported-difference pairing: `⟪g' - T_{x,v}(g), T_{x,v}(d)⟫`. -/
def riemDiffPairing {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v g d : TangentSpace I x) (g' : TangentSpace I (R x v)) : ℝ :=
  inner ℝ (g' - T x v g) (T x v d)

/-- Definitional expansion of `riemDiffPairing`. -/
theorem riemDiffPairing_def {R : Retraction I M} (T : VectorTransport R) :
    riemDiffPairing T = fun x v g d g' ↦ inner ℝ (g' - T x v g) (T x v d) := by rfl

/-- Evaluation of `riemDiffPairing`. -/
@[simp, grind =] theorem riemDiffPairing_apply {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v g d : TangentSpace I x) (g' : TangentSpace I (R x v)) :
    riemDiffPairing T x v g d g' = inner ℝ (g' - T x v g) (T x v d) := by rfl

/-- Split Riemannian pairing: `⟪g', T_{x,v}(d)⟫ - ⟪g, d⟫`. -/
def riemSplitPairing {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v g d : TangentSpace I x) (g' : TangentSpace I (R x v)) : ℝ :=
  inner ℝ g' (T x v d) - inner ℝ g d

/-- Definitional expansion of `riemSplitPairing`. -/
theorem riemSplitPairing_def {R : Retraction I M} (T : VectorTransport R) :
    riemSplitPairing T = fun x v g d g' ↦ inner ℝ g' (T x v d) - inner ℝ g d := by rfl

/-- Evaluation of `riemSplitPairing`. -/
@[simp, grind =] theorem riemSplitPairing_apply {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v g d : TangentSpace I x) (g' : TangentSpace I (R x v)) :
    riemSplitPairing T x v g d g' = inner ℝ g' (T x v d) - inner ℝ g d := by rfl

/-- Isometric vector transports equate `riemDiffPairing` and `riemSplitPairing`. -/
theorem riemDiffPairing_eq_riemSplitPairing {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) :
    riemDiffPairing T x v g d g' = riemSplitPairing T x v g d g' := by
  rw [riemDiffPairing_apply, riemSplitPairing_apply, inner_sub_left, hT.inner_eq]

/-- Equivalence of `riemSplitPairing` and `mfSplitPairing` for `strongMgradient`. -/
theorem riemSplitPairing_strongMgradient_eq_mfSplitPairing
    [∀ y : M, CompleteSpace (TangentSpace I y)] {R : Retraction I M} (T : VectorTransport R)
    (f : M → ℝ) (x : M) (v d : TangentSpace I x) :
    riemSplitPairing T x v (strongMgradient I f x) d (strongMgradient I f (R x v)) =
      mfSplitPairing f T x v d := by
  rw [riemSplitPairing_apply, mfSplitPairing_apply, inner_strongMgradient, inner_strongMgradient]

/-- Equivalence of `riemSplitPairing` and `mfSplitPairing` for `mgradient`. -/
theorem riemSplitPairing_eq_mfSplitPairing [FiniteDimensional ℝ E] {R : Retraction I M}
    (T : VectorTransport R) (f : M → ℝ) (x : M) (v d : TangentSpace I x) :
    riemSplitPairing T x v (mgradient I f x) d (mgradient I f (R x v)) =
      mfSplitPairing f T x v d := by
  rw [riemSplitPairing_apply, mfSplitPairing_apply, TauCeti.Manifold.inner_mgradient,
    TauCeti.Manifold.inner_mgradient]

end ManifoldPairing

/-- Coincidence of `riemDiffPairing` and `riemSplitPairing` under geodesic parallel transport. -/
theorem riemDiffPairing_parallelTransport_eq_riemSplitPairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (Retraction.riemannianExp I M hcomp x v)) :
    riemDiffPairing (VectorTransport.parallelTransport I M hcomp) x v g d g' =
      riemSplitPairing (VectorTransport.parallelTransport I M hcomp) x v g d g' :=
  riemDiffPairing_eq_riemSplitPairing
    (isIsometricVectorTransport_parallelTransport hcomp) x v g d g'

/-- Euclidean specialization of `riemDiffPairing` and `riemSplitPairing`. -/
theorem euc_riemDiffPairing_eq_riemSplitPairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v g d g' : E) :
    let v₀ : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
    let g₀ : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm g
    let d₀ : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d
    let g'₀ : TangentSpace 𝓘(ℝ, E) (Retraction.euclidean E x v₀) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Retraction.euclidean E x v₀)).symm g'
    riemDiffPairing (VectorTransport.euclidean E) x v₀ g₀ d₀ g'₀ = inner ℝ (g' - g) d ∧
      riemSplitPairing (VectorTransport.euclidean E) x v₀ g₀ d₀ g'₀ =
        inner ℝ g' d - inner ℝ g d := by
  refine ⟨?_, ?_⟩
  · rw [riemDiffPairing_apply, VectorTransport.euclidean_apply, VectorTransport.euclidean_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, ← map_sub]
    rfl
  · rw [riemSplitPairing_apply, VectorTransport.euclidean_apply,
      ContinuousLinearEquiv.apply_symm_apply]; rfl

/-- Non-isometric counterexample: for `quadraticScalarRetraction.diffTransport` on `ℝ`,
`riemDiffPairing = -9 ≠ -1 = riemSplitPairing` at `x = 0, v = 1, g = 1, d = 1, g' = 0`. -/
theorem quadraticScalarRetraction_riemDiffPairing_ne_riemSplitPairing :
    let R := quadraticScalarRetraction; let T := R.diffTransport; let x : ℝ := 0
    let v : TangentSpace 𝓘(ℝ, ℝ) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1
    let g : TangentSpace 𝓘(ℝ, ℝ) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1
    let d : TangentSpace 𝓘(ℝ, ℝ) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1
    let g' : TangentSpace 𝓘(ℝ, ℝ) (R x v) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (R x v)).symm 0
    riemDiffPairing T x v g d g' = -9 ∧ riemSplitPairing T x v g d g' = -1 ∧
      riemDiffPairing T x v g d g' ≠ riemSplitPairing T x v g d g' := by
  intro R T x v g d g'
  have hT : NormedSpace.fromTangentSpace (𝕜 := ℝ) (R x v) (T x v d) = 3 := by
    rw [quadraticScalarRetraction_diffTransport_apply x v d]
    change (1 + 2 * (1 : ℝ)) * (1 : ℝ) = 3; norm_num
  have hin : ∀ (y : ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ) y), inner ℝ a b =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y a * NormedSpace.fromTangentSpace (𝕜 := ℝ) y b :=
    fun _ a b ↦ mul_comm _ _
  have h1 : riemDiffPairing T x v g d g' = -9 := by
    rw [riemDiffPairing_apply, hin, map_sub, hT]
    simp only [g', ContinuousLinearEquiv.apply_symm_apply]; norm_num
  have h2 : riemSplitPairing T x v g d g' = -1 := by
    rw [riemSplitPairing_apply, hin, hin, hT]
    simp only [g', g, d, ContinuousLinearEquiv.apply_symm_apply]; norm_num
  exact ⟨h1, h2, by linarith⟩

end Example1

/-! ### 3. Second-Order Quantities Under Metric Change -/

section Remark1Hessian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean Hessian operator `∇² f(x) : E →L[ℝ] E`. -/
def eucHessOp (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x)

/-- Definitional expansion of `eucHessOp`. -/
theorem eucHessOp_def (f : E → ℝ) (x : E) : eucHessOp f x =
    InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) := by rfl

/-- Riesz bilinear pairing of `eucHessOp` with the second Fréchet derivative. -/
@[simp, grind =] theorem eucHessOp_apply (f : E → ℝ) (x v w : E) :
    inner ℝ (eucHessOp f x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [eucHessOp_def]; exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w

/-- `S`-metric Hessian operator `∇²_S f(x) = S⁻¹ ∘ ∇² f(x)`. -/
def metricHessOp (S : E ≃L[ℝ] E) (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  S.symm.toContinuousLinearMap ∘L eucHessOp f x

/-- Definitional expansion of `metricHessOp`. -/
theorem metricHessOp_def (S : E ≃L[ℝ] E) (f : E → ℝ) (x : E) :
    metricHessOp S f x = S.symm.toContinuousLinearMap ∘L eucHessOp f x := by rfl

/-- Evaluation of `metricHessOp`. -/
@[simp, grind =] theorem metricHessOp_apply (S : E ≃L[ℝ] E) (f : E → ℝ) (x v : E) :
    metricHessOp S f x v = S.symm (eucHessOp f x v) := by rfl

/-- Changing to a constant inner product `metricInner S` preserves `fderiv ℝ (fderiv ℝ f) x v w`
and uniquely transforms the Hessian operator by `S.symm`. -/
theorem secondDeriv_metricInner_invariant (S : E ≃L[ℝ] E)
    (hPos : ∀ u : E, u ≠ 0 → 0 < inner ℝ (S u) u) (f : E → ℝ) (x v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = metricInner S (metricHessOp S f x v) w ∧
      metricInner S (metricHessOp S f x v) w = inner ℝ (eucHessOp f x v) w ∧
      (∀ H_S : E →L[ℝ] E,
        (∀ u z : E, metricInner S (H_S u) z = fderiv ℝ (fderiv ℝ f) x u z) ↔
          H_S = metricHessOp S f x) := by
  have hs : ∀ u z : E, metricInner S (metricHessOp S f x u) z = fderiv ℝ (fderiv ℝ f) x u z :=
    fun u z ↦ by rw [metricInner_apply, metricHessOp_apply, S.apply_symm_apply, eucHessOp_apply]
  refine ⟨(hs v w).symm, (hs v w).trans (eucHessOp_apply f x v w).symm, fun H_S ↦ ⟨fun hH ↦
    ContinuousLinearMap.ext fun u ↦ eq_of_forall_metricInner_eq hPos fun z ↦
      (hH u z).trans (hs u z).symm, fun hH u z ↦ hH ▸ hs u z⟩⟩

/-- Along the unit-speed geodesic `γ t = Real.log (1 + t)` of the spatially varying scalar
Riemannian metric `g_x(u, v) = Real.exp (2 * x) * u * v` (`γ 0 = 0`, `deriv γ 0 = 1`), the
coordinate function `f = id` has geodesic second derivative `deriv (deriv (f ∘ γ)) 0 = -1`,
differing from its Euclidean second derivative `0` (`fderiv ℝ (fderiv ℝ f) 0 1 1 = 0`). -/
theorem conformalScalarGeodesic_secondDeriv_ne_fderiv :
    let f : ℝ → ℝ := id
    let γ : ℝ → ℝ := fun t ↦ Real.log (1 + t)
    γ 0 = 0 ∧ deriv γ 0 = 1 ∧
      (∀ t : ℝ, -1 < t → Real.exp (2 * γ t) * (deriv γ t) ^ 2 = 1) ∧
      (∀ t : ℝ, -1 < t → deriv (deriv γ) t + (deriv γ t) ^ 2 = 0) ∧
      deriv (deriv (f ∘ id)) 0 = 0 ∧
      fderiv ℝ (fderiv ℝ f) 0 1 1 = 0 ∧
      deriv (deriv (f ∘ γ)) 0 = -1 ∧
      deriv (deriv (f ∘ γ)) 0 ≠ fderiv ℝ (fderiv ℝ f) 0 1 1 := by
  intro f γ
  have hγ_deriv : ∀ s : ℝ, -1 < s → HasDerivAt γ (1 + s)⁻¹ s := fun s hs ↦ by
    have hpos : 0 < 1 + s := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := (hasDerivAt_id s).const_add 1
    exact ((Real.hasDerivAt_log hpos.ne').comp s hlin).congr_deriv (mul_one _)
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hd0 : deriv γ 0 = 1 := by simpa using (hγ_deriv 0 (by norm_num)).deriv
  have hunit : ∀ t : ℝ, -1 < t → Real.exp (2 * γ t) * (deriv γ t) ^ 2 = 1 := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    have hexp : Real.exp (2 * γ t) = (1 + t) ^ 2 := by
      dsimp only [γ]; rw [two_mul, Real.exp_add, Real.exp_log hpos, sq]
    rw [(hγ_deriv t ht).deriv, hexp, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne')]
  have hdd : ∀ t : ℝ, -1 < t → HasDerivAt (deriv γ) (-((1 + t) ^ 2)⁻¹) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hinv : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-1 / (1 + t) ^ 2) t := hlin.inv hpos.ne'
    have hev : deriv γ =ᶠ[nhds t] fun u : ℝ ↦ (1 + u)⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using (hγ_deriv u hu).deriv
    exact (hinv.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hgeo : ∀ t : ℝ, -1 < t → deriv (deriv γ) t + (deriv γ t) ^ 2 = 0 := fun t ht ↦ by
    rw [(hdd t ht).deriv, (hγ_deriv t ht).deriv, inv_pow, neg_add_cancel]
  have heuc_dd : deriv (deriv (f ∘ id)) 0 = 0 := by
    have hid : deriv (f ∘ id) = fun _ : ℝ ↦ (1 : ℝ) := funext fun u ↦ deriv_id u
    rw [hid, deriv_const]
  have hfderiv2 : fderiv ℝ (fderiv ℝ f) 0 1 1 = 0 := by
    have hf1 : fderiv ℝ f = fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ := funext fun _ ↦ fderiv_id
    rw [hf1, (hasFDerivAt_const (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ)).fderiv]; rfl
  have hdd0 : deriv (deriv (f ∘ γ)) 0 = -1 := by
    change deriv (deriv γ) 0 = -1; rw [(hdd 0 (by norm_num)).deriv]; norm_num
  exact ⟨hγ0, hd0, hunit, hgeo, heuc_dd, hfderiv2, hdd0, by linarith⟩

end Remark1Hessian

/-! ### 4. Search Direction Conditions -/

section SearchDirections

section EuclideanDirections
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean descent condition: `⟪∇f(x), d⟫ < 0`. -/
def eucDescent (f : E → ℝ) (x d : E) : Prop := inner ℝ (gradient f x) d < 0

/-- Definitional expansion of `eucDescent`. -/
theorem eucDescent_def (f : E → ℝ) (x d : E) :
    eucDescent f x d = (inner ℝ (gradient f x) d < 0) := by rfl

/-- Characterization of `eucDescent`. -/
@[simp, grind =] theorem eucDescent_iff (f : E → ℝ) (x d : E) :
    eucDescent f x d ↔ inner ℝ (gradient f x) d < 0 := by exact Iff.rfl

/-- Metric-free Fréchet-derivative characterization of `eucDescent`. -/
theorem eucDescent_iff_fderiv (f : E → ℝ) (x d : E) :
    eucDescent f x d ↔ fderiv ℝ f x d < 0 := by rw [eucDescent_iff, inner_gradient_left]

/-- Euclidean sufficient descent condition: `⟪∇f(x), d⟫ ≤ -c * ‖∇f(x)‖ ^ 2`. -/
def eucSuffDescent (f : E → ℝ) (c : ℝ) (x d : E) : Prop :=
  inner ℝ (gradient f x) d ≤ -c * ‖gradient f x‖ ^ 2

/-- Definitional expansion of `eucSuffDescent`. -/
theorem eucSuffDescent_def (f : E → ℝ) (c : ℝ) (x d : E) :
    eucSuffDescent f c x d = (inner ℝ (gradient f x) d ≤ -c * ‖gradient f x‖ ^ 2) := by rfl

/-- Characterization of `eucSuffDescent`. -/
@[simp, grind =] theorem eucSuffDescent_iff (f : E → ℝ) (c : ℝ) (x d : E) :
    eucSuffDescent f c x d ↔ inner ℝ (gradient f x) d ≤ -c * ‖gradient f x‖ ^ 2 := by rfl

/-- Fréchet-derivative characterization of `eucSuffDescent`. -/
theorem eucSuffDescent_iff_fderiv (f : E → ℝ) (c : ℝ) (x d : E) :
    eucSuffDescent f c x d ↔ fderiv ℝ f x d ≤ -c * fderiv ℝ f x (gradient f x) := by
  rw [eucSuffDescent_iff, inner_gradient_left, fderiv_gradient_eq_norm_sq]

/-- Euclidean angle condition: `c * (‖∇f(x)‖ * ‖d‖) ≤ -⟪∇f(x), d⟫`. -/
def eucAngleCond (f : E → ℝ) (c : ℝ) (x d : E) : Prop :=
  c * (‖gradient f x‖ * ‖d‖) ≤ -inner ℝ (gradient f x) d

/-- Definitional expansion of `eucAngleCond`. -/
theorem eucAngleCond_def (f : E → ℝ) (c : ℝ) (x d : E) :
    eucAngleCond f c x d = (c * (‖gradient f x‖ * ‖d‖) ≤ -inner ℝ (gradient f x) d) := by rfl

/-- Characterization of `eucAngleCond`. -/
@[simp, grind =] theorem eucAngleCond_iff (f : E → ℝ) (c : ℝ) (x d : E) :
    eucAngleCond f c x d ↔ c * (‖gradient f x‖ * ‖d‖) ≤ -inner ℝ (gradient f x) d := by rfl

/-- Fréchet-derivative characterization of `eucAngleCond`. -/
theorem eucAngleCond_iff_fderiv (f : E → ℝ) (c : ℝ) (x d : E) :
    eucAngleCond f c x d ↔
      c * (Real.sqrt (fderiv ℝ f x (gradient f x)) * ‖d‖) ≤ -fderiv ℝ f x d := by
  rw [eucAngleCond_iff, inner_gradient_left, fderiv_gradient_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Quotient form of `eucAngleCond` for nonzero gradient and search direction. -/
theorem eucAngleCond_iff_div {f : E → ℝ} {c : ℝ} {x d : E}
    (hg : gradient f x ≠ 0) (hd : d ≠ 0) :
    eucAngleCond f c x d ↔ c ≤ -inner ℝ (gradient f x) d / (‖gradient f x‖ * ‖d‖) := by
  rw [eucAngleCond_iff, le_div_iff₀ (mul_pos (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hd))]

end EuclideanDirections

section ManifoldDirections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Metric-free descent condition: `Df(x)[d] < 0`. -/
def mfDescent (f : M → ℝ) (x : M) (d : TangentSpace I x) : Prop := mvfderiv I f x d < 0

/-- Definitional expansion of `mfDescent`. -/
theorem mfDescent_def (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    mfDescent I f x d = (mvfderiv I f x d < 0) := by rfl

/-- Characterization of `mfDescent`. -/
@[simp, grind =] theorem mfDescent_iff (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    mfDescent I f x d ↔ mvfderiv I f x d < 0 := by rfl

section StrongManifoldDirections
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [∀ x : M, CompleteSpace (TangentSpace I x)]

/-- Riemannian descent condition on a strong (Hilbert) Riemannian manifold. -/
def strongRiemDescent (f : M → ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  inner ℝ (strongMgradient I f x) d < 0

/-- Definitional expansion of `strongRiemDescent`. -/
theorem strongRiemDescent_def (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemDescent I f x d = (inner ℝ (strongMgradient I f x) d < 0) := by rfl

/-- Characterization of `strongRiemDescent`. -/
@[simp, grind =] theorem strongRiemDescent_iff (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemDescent I f x d ↔ inner ℝ (strongMgradient I f x) d < 0 := by rfl

/-- Equivalence of `strongRiemDescent` and `mfDescent`. -/
theorem strongRiemDescent_iff_mfDescent (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemDescent I f x d ↔ mfDescent I f x d := by
  rw [strongRiemDescent_iff, mfDescent_iff, inner_strongMgradient]

/-- Riemannian sufficient descent condition on a strong (Hilbert) Riemannian manifold. -/
def strongRiemSuffDescent (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  inner ℝ (strongMgradient I f x) d ≤ -c * ‖strongMgradient I f x‖ ^ 2

/-- Definitional expansion of `strongRiemSuffDescent`. -/
theorem strongRiemSuffDescent_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemSuffDescent I f c x d =
      (inner ℝ (strongMgradient I f x) d ≤ -c * ‖strongMgradient I f x‖ ^ 2) := by rfl

/-- Characterization of `strongRiemSuffDescent`. -/
@[simp, grind =] theorem strongRiemSuffDescent_iff (f : M → ℝ) (c : ℝ) (x : M)
    (d : TangentSpace I x) : strongRiemSuffDescent I f c x d ↔
      inner ℝ (strongMgradient I f x) d ≤ -c * ‖strongMgradient I f x‖ ^ 2 := by rfl

/-- Metric-free sufficient descent condition on a strong (Hilbert) Riemannian manifold. -/
def strongMfSuffDescent (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  mvfderiv I f x d ≤ -c * mvfderiv I f x (strongMgradient I f x)

/-- Definitional expansion of `strongMfSuffDescent`. -/
theorem strongMfSuffDescent_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    strongMfSuffDescent I f c x d =
      (mvfderiv I f x d ≤ -c * mvfderiv I f x (strongMgradient I f x)) := by rfl

/-- Characterization of `strongMfSuffDescent`. -/
@[simp, grind =] theorem strongMfSuffDescent_iff (f : M → ℝ) (c : ℝ) (x : M)
    (d : TangentSpace I x) : strongMfSuffDescent I f c x d ↔
      mvfderiv I f x d ≤ -c * mvfderiv I f x (strongMgradient I f x) := by rfl

/-- Equivalence of `strongRiemSuffDescent` and `strongMfSuffDescent`. -/
theorem strongRiemSuffDescent_iff_strongMfSuffDescent (f : M → ℝ) (c : ℝ) (x : M)
    (d : TangentSpace I x) :
    strongRiemSuffDescent I f c x d ↔ strongMfSuffDescent I f c x d := by
  rw [strongRiemSuffDescent_iff, strongMfSuffDescent_iff, inner_strongMgradient,
    mvfderiv_apply_strongMgradient]

/-- Riemannian angle condition on a strong (Hilbert) Riemannian manifold. -/
def strongRiemAngleCond (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  c * (‖strongMgradient I f x‖ * ‖d‖) ≤ -inner ℝ (strongMgradient I f x) d

/-- Definitional expansion of `strongRiemAngleCond`. -/
theorem strongRiemAngleCond_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemAngleCond I f c x d =
      (c * (‖strongMgradient I f x‖ * ‖d‖) ≤ -inner ℝ (strongMgradient I f x) d) := by rfl

/-- Characterization of `strongRiemAngleCond`. -/
@[simp, grind =] theorem strongRiemAngleCond_iff (f : M → ℝ) (c : ℝ) (x : M)
    (d : TangentSpace I x) : strongRiemAngleCond I f c x d ↔
      c * (‖strongMgradient I f x‖ * ‖d‖) ≤ -inner ℝ (strongMgradient I f x) d := by rfl

/-- Metric-free angle condition on a strong (Hilbert) Riemannian manifold. -/
def strongMfAngleCond (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  c * (Real.sqrt (mvfderiv I f x (strongMgradient I f x)) * ‖d‖) ≤ -mvfderiv I f x d

/-- Definitional expansion of `strongMfAngleCond`. -/
theorem strongMfAngleCond_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    strongMfAngleCond I f c x d =
      (c * (Real.sqrt (mvfderiv I f x (strongMgradient I f x)) * ‖d‖) ≤ -mvfderiv I f x d) := by rfl

/-- Characterization of `strongMfAngleCond`. -/
@[simp, grind =] theorem strongMfAngleCond_iff (f : M → ℝ) (c : ℝ) (x : M)
    (d : TangentSpace I x) : strongMfAngleCond I f c x d ↔
      c * (Real.sqrt (mvfderiv I f x (strongMgradient I f x)) * ‖d‖) ≤ -mvfderiv I f x d := by rfl

/-- Equivalence of `strongRiemAngleCond` and `strongMfAngleCond`. -/
theorem strongRiemAngleCond_iff_strongMfAngleCond (f : M → ℝ) (c : ℝ) (x : M)
    (d : TangentSpace I x) :
    strongRiemAngleCond I f c x d ↔ strongMfAngleCond I f c x d := by
  rw [strongRiemAngleCond_iff, strongMfAngleCond_iff, inner_strongMgradient,
    mvfderiv_apply_strongMgradient, Real.sqrt_sq (norm_nonneg _)]

end StrongManifoldDirections

section FiniteDimDirections
variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Finite-dimensional Riemannian descent condition: `⟪grad f(x), d⟫_x < 0`. -/
def riemDescent (f : M → ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  inner ℝ (mgradient I f x) d < 0

/-- Definitional expansion of `riemDescent`. -/
theorem riemDescent_def (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    riemDescent I f x d = (inner ℝ (mgradient I f x) d < 0) := by rfl

/-- Characterization of `riemDescent`. -/
@[simp, grind =] theorem riemDescent_iff (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    riemDescent I f x d ↔ inner ℝ (mgradient I f x) d < 0 := by rfl

/-- Equivalence of `riemDescent` and `mfDescent`. -/
theorem riemDescent_iff_mfDescent (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    riemDescent I f x d ↔ mfDescent I f x d := by
  rw [riemDescent_iff, mfDescent_iff, TauCeti.Manifold.inner_mgradient]

/-- Finite-dimensional Riemannian sufficient descent condition. -/
def riemSuffDescent (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  inner ℝ (mgradient I f x) d ≤ -c * ‖mgradient I f x‖ ^ 2

/-- Definitional expansion of `riemSuffDescent`. -/
theorem riemSuffDescent_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    riemSuffDescent I f c x d =
      (inner ℝ (mgradient I f x) d ≤ -c * ‖mgradient I f x‖ ^ 2) := by rfl

/-- Characterization of `riemSuffDescent`. -/
@[simp, grind =] theorem riemSuffDescent_iff (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    riemSuffDescent I f c x d ↔ inner ℝ (mgradient I f x) d ≤ -c * ‖mgradient I f x‖ ^ 2 := by rfl

/-- Finite-dimensional metric-free sufficient descent condition. -/
def mfSuffDescent (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  mvfderiv I f x d ≤ -c * mvfderiv I f x (mgradient I f x)

/-- Definitional expansion of `mfSuffDescent`. -/
theorem mfSuffDescent_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    mfSuffDescent I f c x d = (mvfderiv I f x d ≤ -c * mvfderiv I f x (mgradient I f x)) := by rfl

/-- Characterization of `mfSuffDescent`. -/
@[simp, grind =] theorem mfSuffDescent_iff (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    mfSuffDescent I f c x d ↔ mvfderiv I f x d ≤ -c * mvfderiv I f x (mgradient I f x) := by rfl

/-- Equivalence of `riemSuffDescent` and `mfSuffDescent`. -/
theorem riemSuffDescent_iff_mfSuffDescent (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    riemSuffDescent I f c x d ↔ mfSuffDescent I f c x d := by
  rw [riemSuffDescent_iff, mfSuffDescent_iff, TauCeti.Manifold.inner_mgradient,
    mvfderiv_mgradient_eq_norm_sq]

/-- Sufficient descent with `0 < c` and nonzero gradient implies strict descent. -/
theorem riemSuffDescent_implies_riemDescent {f : M → ℝ} {c : ℝ} {x : M} {d : TangentSpace I x}
    (hsd : riemSuffDescent I f c x d) (hc : 0 < c) (hg : mgradient I f x ≠ 0) :
    riemDescent I f x d := by
  have hnorm : 0 < ‖mgradient I f x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  rw [riemDescent_iff]; exact ((riemSuffDescent_iff I f c x d).mp hsd).trans_lt (by nlinarith)

/-- Finite-dimensional Riemannian angle condition. -/
def riemAngleCond (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  c * (‖mgradient I f x‖ * ‖d‖) ≤ -inner ℝ (mgradient I f x) d

/-- Definitional expansion of `riemAngleCond`. -/
theorem riemAngleCond_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    riemAngleCond I f c x d =
      (c * (‖mgradient I f x‖ * ‖d‖) ≤ -inner ℝ (mgradient I f x) d) := by rfl

/-- Characterization of `riemAngleCond`. -/
@[simp, grind =] theorem riemAngleCond_iff (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    riemAngleCond I f c x d ↔ c * (‖mgradient I f x‖ * ‖d‖) ≤ -inner ℝ (mgradient I f x) d := by rfl

/-- Finite-dimensional metric-free angle condition. -/
def mfAngleCond (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  c * (Real.sqrt (mvfderiv I f x (mgradient I f x)) * ‖d‖) ≤ -mvfderiv I f x d

/-- Definitional expansion of `mfAngleCond`. -/
theorem mfAngleCond_def (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    mfAngleCond I f c x d =
      (c * (Real.sqrt (mvfderiv I f x (mgradient I f x)) * ‖d‖) ≤ -mvfderiv I f x d) := by rfl

/-- Characterization of `mfAngleCond`. -/
@[simp, grind =] theorem mfAngleCond_iff (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    mfAngleCond I f c x d ↔
      c * (Real.sqrt (mvfderiv I f x (mgradient I f x)) * ‖d‖) ≤ -mvfderiv I f x d := by rfl

/-- Equivalence of `riemAngleCond` and `mfAngleCond`. -/
theorem riemAngleCond_iff_mfAngleCond (f : M → ℝ) (c : ℝ) (x : M) (d : TangentSpace I x) :
    riemAngleCond I f c x d ↔ mfAngleCond I f c x d := by
  rw [riemAngleCond_iff, mfAngleCond_iff, TauCeti.Manifold.inner_mgradient,
    mvfderiv_mgradient_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Quotient form of `riemAngleCond` for nonzero gradient and search direction. -/
theorem riemAngleCond_iff_div {f : M → ℝ} {c : ℝ} {x : M} {d : TangentSpace I x}
    (hg : mgradient I f x ≠ 0) (hd : d ≠ 0) :
    riemAngleCond I f c x d ↔ c ≤ -inner ℝ (mgradient I f x) d / (‖mgradient I f x‖ * ‖d‖) := by
  rw [riemAngleCond_iff, le_div_iff₀ (mul_pos (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hd))]

/-- Quotient form of `mfAngleCond` for nonzero gradient and search direction. -/
theorem mfAngleCond_iff_div {f : M → ℝ} {c : ℝ} {x : M} {d : TangentSpace I x}
    (hg : mgradient I f x ≠ 0) (hd : d ≠ 0) :
    mfAngleCond I f c x d ↔
      c ≤ -mvfderiv I f x d / (Real.sqrt (mvfderiv I f x (mgradient I f x)) * ‖d‖) := by
  rw [← riemAngleCond_iff_mfAngleCond, riemAngleCond_iff_div I hg hd,
    TauCeti.Manifold.inner_mgradient, mvfderiv_mgradient_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Angle condition with `0 < c` and nonzero gradient and direction implies strict descent. -/
theorem riemAngleCond_implies_riemDescent {f : M → ℝ} {c : ℝ} {x : M} {d : TangentSpace I x}
    (ha : riemAngleCond I f c x d) (hc : 0 < c) (hg : mgradient I f x ≠ 0) (hd : d ≠ 0) :
    riemDescent I f x d := by
  have hpos : 0 < c * (‖mgradient I f x‖ * ‖d‖) :=
    mul_pos hc (mul_pos (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hd))
  have hle : c * (‖mgradient I f x‖ * ‖d‖) ≤ -inner ℝ (mgradient I f x) d := ha
  rw [riemDescent_iff]; linarith

/-- Cauchy–Schwarz upper bound `c ≤ 1` for `riemAngleCond` on nonzero vectors. -/
theorem riemAngleCond_le_one {f : M → ℝ} {c : ℝ} {x : M} {d : TangentSpace I x}
    (ha : riemAngleCond I f c x d) (hg : mgradient I f x ≠ 0) (hd : d ≠ 0) : c ≤ 1 := by
  have hpos : 0 < ‖mgradient I f x‖ * ‖d‖ := mul_pos (norm_pos_iff.mpr hg) (norm_pos_iff.mpr hd)
  have hcs : -inner ℝ (mgradient I f x) d ≤ ‖mgradient I f x‖ * ‖d‖ := by
    calc -inner ℝ (mgradient I f x) d = inner ℝ (-mgradient I f x) d := by rw [inner_neg_left]
      _ ≤ ‖-mgradient I f x‖ * ‖d‖ := real_inner_le_norm _ _
      _ = ‖mgradient I f x‖ * ‖d‖ := by rw [norm_neg]
  exact le_of_mul_le_mul_right (by simpa [one_mul] using
    (ha : c * (‖mgradient I f x‖ * ‖d‖) ≤ _).trans hcs) hpos

end FiniteDimDirections

end ManifoldDirections

section EuclideanDirectionBridges
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_fromTangentSpace_symm (x d : E) :
    ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d‖ = ‖d‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d)) = _
  simp

variable [CompleteSpace E]

private lemma inner_strongMgradient_euc (f : E → ℝ) (x : E) (w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (strongMgradient 𝓘(ℝ, E) f x) w =
      inner ℝ (gradient f x) (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w) := by
  change inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (strongMgradient 𝓘(ℝ, E) f x))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w) = _
  rw [fromTangentSpace_strongMgradient_eq_gradient]

private lemma norm_strongMgradient_euc (f : E → ℝ) (x : E) :
    ‖strongMgradient 𝓘(ℝ, E) f x‖ = ‖gradient f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_strongMgradient_euc,
    fromTangentSpace_strongMgradient_eq_gradient]

/-- Equivalence of `eucDescent` and `strongRiemDescent` on any real Hilbert space. -/
theorem eucDescent_iff_strongRiemDescent (f : E → ℝ) (x d : E) :
    eucDescent f x d ↔
      strongRiemDescent 𝓘(ℝ, E) f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucDescent_iff, strongRiemDescent_iff, inner_strongMgradient_euc,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Equivalence of `eucSuffDescent` and `strongRiemSuffDescent` on any real Hilbert space. -/
theorem eucSuffDescent_iff_strongRiemSuffDescent (f : E → ℝ) (c : ℝ) (x d : E) :
    eucSuffDescent f c x d ↔
      strongRiemSuffDescent 𝓘(ℝ, E) f c x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucSuffDescent_iff, strongRiemSuffDescent_iff, inner_strongMgradient_euc,
    ContinuousLinearEquiv.apply_symm_apply, norm_strongMgradient_euc]

/-- Equivalence of `eucAngleCond` and `strongRiemAngleCond` on any real Hilbert space. -/
theorem eucAngleCond_iff_strongRiemAngleCond (f : E → ℝ) (c : ℝ) (x d : E) :
    eucAngleCond f c x d ↔
      strongRiemAngleCond 𝓘(ℝ, E) f c x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucAngleCond_iff, strongRiemAngleCond_iff, inner_strongMgradient_euc,
    ContinuousLinearEquiv.apply_symm_apply, norm_strongMgradient_euc, norm_fromTangentSpace_symm]

end EuclideanDirectionBridges

/-- Metric-change invariance of descent directions across `TauCeti.WithMetric` copies. -/
theorem riemDescent_withMetric_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g_a g_b : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) (d : TangentSpace I x) :
    riemDescent I (f ∘ TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric g_a x)
        (mfderiv I I (TauCeti.WithMetric.toWithMetric g_a) x d) ↔
      riemDescent I (f ∘ TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric g_b x)
        (mfderiv I I (TauCeti.WithMetric.toWithMetric g_b) x d) := by
  rw [riemDescent_iff_mfDescent, riemDescent_iff_mfDescent, mfDescent_iff, mfDescent_iff,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

end SearchDirections

/-! ### 5. Differentiated Exponential Retraction vs. Parallel Transport on S² -/

section SphereErratum

local instance instFactFinrankFin3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- Ambient base point `p₀ = (1, 0, 0) ∈ S²`. -/
def s2BasePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

/-- Exponential retraction on `S²`. -/
abbrev s2ExpRetraction : Retraction (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Retraction.riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace

private lemma s2_orth (y : EuclideanSpace ℝ (Fin 3)) (hy : y 0 = 0) :
    y ∈ (ℝ ∙ (s2BasePoint : EuclideanSpace ℝ (Fin 3)))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [s2BasePoint, dotProduct, Fin.sum_univ_three, hy]

/-- Tangent vector `v₀ ∈ T_{p₀} S²` representing `(0, π/2, 0)`. -/
def s2VecV : TangentSpace (𝓡 2) s2BasePoint :=
  (TauCeti.sphereTangentEquiv s2BasePoint).symm
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, Real.pi / 2, 0], s2_orth _ (by simp)⟩

/-- Tangent vector `w₀ ∈ T_{p₀} S²` representing `(0, 0, 1)`. -/
def s2VecW : TangentSpace (𝓡 2) s2BasePoint :=
  (TauCeti.sphereTangentEquiv s2BasePoint).symm
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1], s2_orth _ (by simp)⟩

private lemma mvfderiv_coe_s2VecV : mvfderiv (𝓡 2) ((↑) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) s2BasePoint s2VecV =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, Real.pi / 2, 0] := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]; simp [s2VecV]

private lemma mvfderiv_coe_s2VecW : mvfderiv (𝓡 2) ((↑) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) s2BasePoint s2VecW =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1] := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]; simp [s2VecW]

private lemma norm_s2VecW : ‖s2VecW‖ = 1 := by
  rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_coe_s2VecW, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

private lemma norm_s2Vec_add (s : ℝ) :
    ‖s2VecV + s • s2VecW‖ = Real.sqrt ((Real.pi / 2) ^ 2 + s ^ 2) := by
  rw [TauCeti.norm_tangentSpace_sphere, map_add, map_smul, mvfderiv_coe_s2VecV,
    mvfderiv_coe_s2VecW, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

/-- On `S²` at `p₀ = (1, 0, 0)` along `v₀ = (0, π/2, 0)`, the differentiated exponential
retraction shrinks the unit vector `w₀ = (0, 0, 1)` to norm `2 / π`, whereas parallel transport
preserves norm `1`. -/
theorem s2ExpRetraction_diffTransport_erratum :
    ‖s2ExpRetraction.diffTransport s2BasePoint s2VecV s2VecW‖ = 2 / Real.pi ∧
      ‖VectorTransport.parallelTransport (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace s2BasePoint s2VecV s2VecW‖ = 1 ∧
      ‖s2VecW‖ = 1 ∧ ¬ IsIsometricVectorTransport s2ExpRetraction.diffTransport ∧
      s2ExpRetraction.diffTransport ≠ VectorTransport.parallelTransport (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace := by
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1; let E3 := EuclideanSpace ℝ (Fin 3)
  let c : ℝ → TangentSpace (𝓡 2) s2BasePoint := fun s ↦ s2VecV + s • s2VecW
  have hc : HasDerivAt c s2VecW 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const s2VecW).const_add s2VecV
  have hderiv_lhs : HasDerivAt (fun s : ℝ ↦ (s2ExpRetraction s2BasePoint (c s) : E3))
      (mvfderiv (𝓡 2) ((↑) : S2 → E3) (s2ExpRetraction s2BasePoint s2VecV)
        (s2ExpRetraction.diffTransport s2BasePoint s2VecV s2VecW)) 0 := by
    have hR := (s2ExpRetraction.mdifferentiableAt_fiber s2BasePoint s2VecV).hasMFDerivAt
    have hc0 : c 0 = s2VecV := by simp [c]
    have hpt : ∀ (u : TangentSpace (𝓡 2) s2BasePoint) (_ : u = s2VecV),
        mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) s2BasePoint) (𝓡 2) (s2ExpRetraction s2BasePoint) u
          (tangentSpaceCast 𝓘(ℝ, TangentSpace (𝓡 2) s2BasePoint) s2VecV u s2VecW) =
        s2ExpRetraction.diffTransport s2BasePoint s2VecV s2VecW := by
      rintro u rfl; exact (s2ExpRetraction.diffTransport_apply _ _ _).symm
    have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (s2ExpRetraction s2BasePoint ∘ c) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (s2ExpRetraction.diffTransport s2BasePoint s2VecV s2VecW)) := by
      refine ((hc0 ▸ hR).comp 0 hc.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
      apply ContinuousLinearMap.ext; intro t
      have hsm : mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) s2BasePoint) (𝓡 2) (s2ExpRetraction s2BasePoint)
          (c 0) ((show ℝ from t) • s2VecW) = (show ℝ from t) •
          mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) s2BasePoint) (𝓡 2) (s2ExpRetraction s2BasePoint) (c 0)
            (tangentSpaceCast 𝓘(ℝ, TangentSpace (𝓡 2) s2BasePoint) s2VecV (c 0) s2VecW) :=
        map_smul _ _ _
      change mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) s2BasePoint) (𝓡 2) (s2ExpRetraction s2BasePoint)
        (c 0) ((show ℝ from t) • s2VecW) = _
      rw [hsm, hpt (c 0) hc0]; rfl
    have hres := TauCeti.Manifold.hasDerivAt_comp_curve ((contMDiff_coe_sphere (n := 2) (E := E3)
      (m := 1)).mdifferentiable one_ne_zero _) hcurve
    have hm : ∀ (y : S2) (_ : y = s2ExpRetraction s2BasePoint s2VecV)
        (u : TangentSpace (𝓡 2) (s2ExpRetraction s2BasePoint s2VecV)),
        mvfderiv (𝓡 2) ((↑) : S2 → E3) y u = mvfderiv (𝓡 2) ((↑) : S2 → E3)
          (s2ExpRetraction s2BasePoint s2VecV) u := by rintro y rfl u; rfl
    rw [hm _ (by simp [c]) _] at hres; exact hres
  let r : ℝ → ℝ := fun s ↦ Real.sqrt ((Real.pi / 2) ^ 2 + s ^ 2)
  have hr0 : r 0 = Real.pi / 2 := by simp [r, Real.sqrt_sq (by positivity : 0 ≤ Real.pi / 2)]
  have hr_deriv : HasDerivAt r 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) ^ 2 + s ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add ((Real.pi / 2) ^ 2)
    simpa [r] using hsq.sqrt (by positivity)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (r s)) 0 0 := by
    simpa [Function.comp_def, mul_zero] using (Real.hasDerivAt_cos (r 0)).comp 0 hr_deriv
  have hsinc : HasDerivAt (fun s : ℝ ↦ Real.sin (r s) / r s) 0 0 :=
    (((Real.hasDerivAt_sin (r 0)).comp 0 hr_deriv).div hr_deriv
      (by rw [hr0]; positivity)).congr_deriv (by simp)
  have hsinc0 : Real.sin (r 0) / r 0 = 2 / Real.pi := by
    rw [hr0, Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero]
  have hvec : HasDerivAt (fun s : ℝ ↦ mvfderiv (𝓡 2) ((↑) : S2 → E3) s2BasePoint (c s))
      (mvfderiv (𝓡 2) ((↑) : S2 → E3) s2BasePoint s2VecW) 0 :=
    (mvfderiv (𝓡 2) ((↑) : S2 → E3) s2BasePoint).hasFDerivAt.comp_hasDerivAt 0 hc
  have hderiv_rhs : HasDerivAt (fun s : ℝ ↦ (s2ExpRetraction s2BasePoint (c s) : E3))
      ((2 / Real.pi) • mvfderiv (𝓡 2) ((↑) : S2 → E3) s2BasePoint s2VecW) 0 := by
    have hfn : (fun s : ℝ ↦ (s2ExpRetraction s2BasePoint (c s) : E3)) = fun s : ℝ ↦ Real.cos (r s) •
        (s2BasePoint : E3) + (Real.sin (r s) / r s) • mvfderiv (𝓡 2) ((↑) : S2 → E3)
          s2BasePoint (c s) := by
      funext s; rw [s2ExpRetraction, Retraction.riemannianExp_apply,
        TauCeti.coe_riemannianExp_sphere, norm_s2Vec_add s]
    rw [hfn]; exact ((hcos.smul_const (s2BasePoint : E3)).add (hsinc.smul hvec)).congr_deriv
      (by rw [hsinc0, zero_smul, zero_smul, zero_add, add_zero])
  have hmvf := hderiv_lhs.unique hderiv_rhs
  have hnorm_diff : ‖s2ExpRetraction.diffTransport s2BasePoint s2VecV s2VecW‖ = 2 / Real.pi := by
    rw [TauCeti.norm_tangentSpace_sphere, hmvf, norm_smul, Real.norm_of_nonneg (by positivity),
      ← TauCeti.norm_tangentSpace_sphere, norm_s2VecW, mul_one]
  have hnorm_pt : ‖VectorTransport.parallelTransport (𝓡 2) S2
      TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace s2BasePoint s2VecV s2VecW‖ = 1 := by
    rw [(isIsometricVectorTransport_parallelTransport (I := 𝓡 2) (M := S2)
      TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace).norm_eq, norm_s2VecW]
  have hne_val : (2 / Real.pi : ℝ) ≠ 1 :=
    ne_of_lt ((div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  exact ⟨hnorm_diff, hnorm_pt, norm_s2VecW,
    fun hiso ↦ hne_val (hnorm_diff.symm.trans ((hiso.norm_eq s2BasePoint s2VecV s2VecW).trans
      norm_s2VecW)),
    fun heq ↦ hne_val (hnorm_diff.symm.trans (by rw [heq, hnorm_pt]))⟩

end SphereErratum

end Papers.arxiv_2606_09465

end
