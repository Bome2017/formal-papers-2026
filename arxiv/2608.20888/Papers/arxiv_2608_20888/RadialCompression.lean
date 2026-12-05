module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "Almost Positive Sectional
   Curvature with Bounded Geometry on $S^2\times S^2$", arXiv:2608.20888,
   https://arxiv.org/abs/2608.20888. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.KlingenbergInjectivity
public import Papers.arxiv_2608_20888.AlmostConcave
public import Papers.arxiv_2608_20888.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Pullback Isometry Invariance, Fixed 4-Ball $U$, and Radial Compression

This module formalizes the final pullback step of Section 6 of Yuhang Liu, *Almost Positive
Sectional Curvature with Bounded Geometry on $S^2 \times S^2$* (`arXiv:2608.20888`):

* The pullback metric $g_\varepsilon = F_\tau^* \widehat g_\tau$ (`eq:final-def`) along a smooth
  diffeomorphism and its full isometry invariance (sectional curvature, subset and total
  Riemannian volumes, diameter, and injectivity radius).
* The fixed smooth open geodesic 4-ball $U = B_{g_0}(q, r_U) \subset M = S^2 \times S^2$ whose
  closure lies inside a normal coordinate neighborhood of $q = (N, N)$, together with a smooth
  diffeomorphism between $U$ and the open unit 4-ball in $\mathbb{R}^4$.
* For every $\rho > 0$, a global smooth diffeomorphism $F_\tau : M \to M$ satisfying
  $F_\tau(U) \subset B_{g_0}(q, \rho/2)$ (`eq:compress-U`), constructed via a smooth radial
  compression $\Phi(v) = \mu(\|v\|^2) v$ on $T_q M$ that equals the identity outside a compact
  ball inside the normal domain and avoids any polar singularity at the origin.

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».pullbackMetric`: pullback $\Phi^* g$ of a smooth Riemannian metric
  along a smooth diffeomorphism $\Phi : N \simeqₘ^\infty N$.
* `Papers.«arxiv-2608.20888».fixedBallRadius`: fixed positive radius $r_U > 0$ with
  $\overline{B_{g_0}(q, r_U)}$ contained inside a normal coordinate ball around $q$.
* `Papers.«arxiv-2608.20888».fixedOpenBall`: the fixed smooth open 4-ball
  $U = B_{g_0}(q, r_U) \subset M$.

## Main results

* `pullbackMetric_inner`, `linearIndependent_mfderiv_diffeomorph`,
  `sectionalCurvature_pullbackMetric`, `riemannianSetVol_pullbackMetric`,
  `riemannianTotalVol_pullbackMetric`, `riemannianDiam_pullbackMetric`,
  `riemannianInjRadius_pullbackMetric`: full isometry invariance of the pullback metric.
* `fixedOpenBall_isSmoothFourBall`: $U$ is smoothly diffeomorphic to the standard open unit 4-ball
  in $\mathbb{R}^4$.
* `exists_radialCompression`: for every $\rho > 0$, there exists $F : M \simeqₘ^\infty M$ mapping
  $U$ into $B_{g_0}(q, \rho/2)$ (`eq:compress-U`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2608_20888

/-! ### 1. Pullback metric and full isometry invariance (`eq:final-def`) -/

section PullbackIsometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The differential of a smooth diffeomorphism preserves linear independence of tangent pairs. -/
theorem linearIndependent_mfderiv_diffeomorph
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) (x : N) {u v : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![mfderiv I I Φ x u, mfderiv I I Φ x v] := by
  have hinj : Function.Injective (mfderiv I I Φ x).toLinearMap :=
    (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
  have hcomp : (mfderiv I I Φ x).toLinearMap ∘ ![u, v] =
      ![mfderiv I I Φ x u, mfderiv I I Φ x v] := by
    funext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact huv.map' (mfderiv I I Φ x).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ N]

/-- Pullback metric $\Phi^* g$ of a smooth Riemannian metric `g` along a smooth diffeomorphism
`Φ : N ≃ₘ^∞⟮I, I⟯ N`. -/
def pullbackMetric
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x) :=
  g.pullback Φ (by simpa using Φ.contMDiff)
    (fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective)

/-- Definitional unfolding of `pullbackMetric`. -/
theorem pullbackMetric_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    pullbackMetric g Φ =
      g.pullback Φ (by simpa using Φ.contMDiff)
        (fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective) := by
  rw [pullbackMetric]

/-- Inner product of the pullback metric `pullbackMetric g Φ`. -/
@[simp]
theorem pullbackMetric_inner
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) (x : N) (v w : TangentSpace I x) :
    (pullbackMetric g Φ).inner x v w =
      g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  rw [pullbackMetric_def, Bundle.ContMDiffRiemannianMetric.pullback_inner]

/-- Sectional curvature invariance under pullback by a smooth diffeomorphism. -/
theorem sectionalCurvature_pullbackMetric [T2Space N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) (x : N) (u v : TangentSpace I x) :
    (pullbackMetric g Φ).sectionalCurvature x u v =
      g.sectionalCurvature (Φ x) (mfderiv I I Φ x u) (mfderiv I I Φ x v) := by
  rw [pullbackMetric_def, Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def,
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def]
  exact g.sectionalCurvature_pullback_of_isInvertible (by simpa using Φ.contMDiff)
    (fun y ↦ Φ.isInvertible_mfderiv (by simp) (x := y)) x u v

/-- Underlying `WithMetric` diffeomorphism induced by `Φ : N ≃ₘ^∞⟮I, I⟯ N` from
`WithMetric (pullbackMetric g Φ)` to `WithMetric g`. -/
private def pullbackWithMetricDiffeo
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    TauCeti.WithMetric (pullbackMetric g Φ) ≃ₘ^∞⟮I, I⟯ TauCeti.WithMetric g :=
  ((TauCeti.WithMetric.diffeomorph (pullbackMetric g Φ) ∞).trans Φ).trans
    (TauCeti.WithMetric.diffeomorph g ∞).symm

/-- Pointwise evaluation of `pullbackWithMetricDiffeo`. -/
private theorem pullbackWithMetricDiffeo_apply
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) (x : TauCeti.WithMetric (pullbackMetric g Φ)) :
    pullbackWithMetricDiffeo g Φ x = TauCeti.WithMetric.toWithMetric g (Φ x.ofWithMetric) := by
  simp only [pullbackWithMetricDiffeo, Diffeomorph.coe_trans, Function.comp_apply,
    TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.coe_diffeomorph_symm]

/-- Differential of `pullbackWithMetricDiffeo` agrees with `mfderiv I I Φ`. -/
private theorem mfderiv_pullbackWithMetricDiffeo
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) (x : TauCeti.WithMetric (pullbackMetric g Φ))
    (v : TangentSpace I x) :
    mfderiv I I (pullbackWithMetricDiffeo g Φ) x v = mfderiv I I Φ x.ofWithMetric v := by
  have hfun : (pullbackWithMetricDiffeo g Φ :
      TauCeti.WithMetric (pullbackMetric g Φ) → TauCeti.WithMetric g) =
      (TauCeti.WithMetric.toWithMetric g ∘ Φ) ∘ TauCeti.WithMetric.ofWithMetric :=
    funext (pullbackWithMetricDiffeo_apply g Φ)
  rw [hfun, TauCeti.WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  have hmd₁ : MDifferentiableAt I I (TauCeti.WithMetric.toWithMetric g) (Φ x.ofWithMetric) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) (g := g)).mdifferentiable
      (by simp) (Φ x.ofWithMetric)
  have hmd₂ : MDifferentiableAt I I Φ x.ofWithMetric :=
    Φ.contMDiff.mdifferentiable (by simp) x.ofWithMetric
  rw [mfderiv_comp_apply x.ofWithMetric hmd₁ hmd₂ v,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]

/-- Smooth Riemannian isometry from `WithMetric (pullbackMetric g Φ)` to `WithMetric g`. -/
private def pullbackWithMetricIsometry
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    TauCeti.RiemannianIsometry I I
      (TauCeti.WithMetric (pullbackMetric g Φ)) (TauCeti.WithMetric g) where
  toDiffeomorph := pullbackWithMetricDiffeo g Φ
  inner_mfderiv' x v w := by
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      mfderiv_pullbackWithMetricDiffeo, mfderiv_pullbackWithMetricDiffeo,
      pullbackWithMetricDiffeo_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
    exact (pullbackMetric_inner g Φ x.ofWithMetric v w).symm

/-- Subset Riemannian volume invariance under pullback by a smooth diffeomorphism. -/
theorem riemannianSetVol_pullbackMetric [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) (S : Set N) :
    riemannianSetVol (pullbackMetric g Φ) (Φ ⁻¹' S) = riemannianSetVol g S := by
  rw [riemannianSetVol_def, riemannianSetVol_def]
  let Ψ := pullbackWithMetricIsometry g Φ
  have hΨ_apply : ∀ x, Ψ x = TauCeti.WithMetric.toWithMetric g (Φ x.ofWithMetric) :=
    pullbackWithMetricDiffeo_apply g Φ
  have hmp : MeasurePreserving Ψ
      (TauCeti.riemannianVolume I (TauCeti.WithMetric (pullbackMetric g Φ)))
      (TauCeti.riemannianVolume I (TauCeti.WithMetric g)) :=
    Ψ.measurePreserving_riemannianVolume
  have hpre : Ψ ⁻¹' (TauCeti.WithMetric.toWithMetric g '' S) =
      TauCeti.WithMetric.toWithMetric (pullbackMetric g Φ) '' (Φ ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y, hyS, hyx⟩
      rw [hΨ_apply] at hyx
      refine ⟨x.ofWithMetric, ?_, TauCeti.WithMetric.toWithMetric_ofWithMetric _ x⟩
      change Φ x.ofWithMetric ∈ S
      have hEq : y = Φ x.ofWithMetric := TauCeti.WithMetric.toWithMetric_injective g hyx
      rwa [← hEq]
    · rintro ⟨y, hyS, rfl⟩
      refine ⟨Φ y, hyS, ?_⟩
      rw [hΨ_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hvol := hmp.measure_preimage_emb Ψ.toDiffeomorph.toHomeomorph.measurableEmbedding
    (TauCeti.WithMetric.toWithMetric g '' S)
  rw [hpre] at hvol
  exact congrArg ENNReal.toReal hvol

/-- Total Riemannian volume invariance under pullback by a smooth diffeomorphism. -/
theorem riemannianTotalVol_pullbackMetric [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    riemannianTotalVol (pullbackMetric g Φ) = riemannianTotalVol g := by
  rw [← riemannianSetVol_univ, ← riemannianSetVol_univ, ← Set.preimage_univ (f := Φ)]
  exact riemannianSetVol_pullbackMetric g Φ Set.univ

/-- Riemannian diameter invariance under pullback by a smooth diffeomorphism. -/
theorem riemannianDiam_pullbackMetric [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    riemannianDiam (pullbackMetric g Φ) = riemannianDiam g := by
  rw [riemannianDiam_def, riemannianDiam_def]
  let _ := metricSpaceOfMetric (pullbackMetric g Φ)
  let _ := metricSpaceOfMetric g
  have _ := isRiemannianManifold_ofMetric (pullbackMetric g Φ)
  have _ := isRiemannianManifold_ofMetric g
  let Ψ := pullbackWithMetricIsometry g Φ
  have hiso : Isometry Ψ := IsometryClass.isometry Ψ
  have hrange : Set.range Ψ = Set.univ := (EquivLike.surjective Ψ).range_eq
  rw [← hiso.diam_range, hrange]

/-- Riemannian injectivity radius invariance under pullback by a smooth diffeomorphism. -/
theorem riemannianInjRadius_pullbackMetric [I.Boundaryless] [T2Space N] [CompactSpace N]
    [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (Φ : N ≃ₘ^∞⟮I, I⟯ N) :
    riemannianInjRadius (pullbackMetric g Φ) = riemannianInjRadius g := by
  rw [riemannianInjRadius_def, riemannianInjRadius_def]
  let _ := metricSpaceOfMetric (pullbackMetric g Φ)
  let _ := metricSpaceOfMetric g
  have _ := isRiemannianManifold_ofMetric (pullbackMetric g Φ)
  have _ := isRiemannianManifold_ofMetric g
  exact (RiemannianGeometry.injectivityRadius_eq_of_riemannianIsometry
    (pullbackWithMetricIsometry g Φ)).symm

end PullbackIsometry

/-! ### 2. Smooth radial compression diffeomorphism on an inner product space -/

section RadialDiffeo

/-- Radial scaling profile `μ(s) = λ + (1 - λ) smoothTransition ((s - rU^2) / (rOuter^2 - rU^2))`
interpolating smoothly and monotonically from `λ` (for `s ≤ rU^2`) to `1` (for `s ≥ rOuter^2`). -/
private def radMu (rU rOuter lam s : ℝ) : ℝ :=
  lam + (1 - lam) * Real.smoothTransition ((s - rU ^ 2) / (rOuter ^ 2 - rU ^ 2))

private theorem contDiff_radMu (rU rOuter lam : ℝ) : ContDiff ℝ ∞ (radMu rU rOuter lam) :=
  contDiff_const.add <| contDiff_const.mul <|
    Real.smoothTransition.contDiff.comp <|
      (contDiff_id.sub contDiff_const).div_const (rOuter ^ 2 - rU ^ 2)

private theorem radMu_ge {rU rOuter lam : ℝ} (hlam1 : lam < 1) (s : ℝ) :
    lam ≤ radMu rU rOuter lam s := by
  unfold radMu; nlinarith [Real.smoothTransition.nonneg ((s - rU ^ 2) / (rOuter ^ 2 - rU ^ 2))]

private theorem radMu_le_one {rU rOuter lam : ℝ} (hlam1 : lam < 1) (s : ℝ) :
    radMu rU rOuter lam s ≤ 1 := by
  unfold radMu; nlinarith [Real.smoothTransition.le_one ((s - rU ^ 2) / (rOuter ^ 2 - rU ^ 2))]

private theorem radMu_pos {rU rOuter lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (s : ℝ) :
    0 < radMu rU rOuter lam s :=
  lt_of_lt_of_le hlam0 (radMu_ge hlam1 s)

private theorem monotone_radMu {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam1 : lam < 1) :
    Monotone (radMu rU rOuter lam) := by
  have hden : 0 < rOuter ^ 2 - rU ^ 2 := by nlinarith
  intro s₁ s₂ hs
  unfold radMu
  have hχ : Real.smoothTransition ((s₁ - rU ^ 2) / (rOuter ^ 2 - rU ^ 2)) ≤
      Real.smoothTransition ((s₂ - rU ^ 2) / (rOuter ^ 2 - rU ^ 2)) :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hs _) hden.le)
  nlinarith

private theorem deriv_radMu_nonneg {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam1 : lam < 1) (s : ℝ) :
    0 ≤ deriv (radMu rU rOuter lam) s :=
  (monotone_radMu hpos hlt hlam1).deriv_nonneg

private theorem radMu_of_le {rU rOuter lam s : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hs : s ≤ rU ^ 2) :
    radMu rU rOuter lam s = lam := by
  have hden : 0 < rOuter ^ 2 - rU ^ 2 := by nlinarith
  have h0 : Real.smoothTransition ((s - rU ^ 2) / (rOuter ^ 2 - rU ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  simp [radMu, h0]

private theorem radMu_of_ge {rU rOuter lam s : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hs : rOuter ^ 2 ≤ s) :
    radMu rU rOuter lam s = 1 := by
  have hden : 0 < rOuter ^ 2 - rU ^ 2 := by nlinarith
  have h1 : Real.smoothTransition ((s - rU ^ 2) / (rOuter ^ 2 - rU ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))
  simp [radMu, h1]

section RadialMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Smooth radial compression map `v ↦ μ(‖v‖^2) • v` on a real inner product space `V`. -/
private def radMap (rU rOuter lam : ℝ) (v : V) : V :=
  radMu rU rOuter lam (‖v‖ ^ 2) • v

private theorem contDiff_radMap (rU rOuter lam : ℝ) :
    ContDiff ℝ ∞ (radMap (V := V) rU rOuter lam) :=
  ((contDiff_radMu rU rOuter lam).comp (contDiff_norm_sq ℝ)).smul contDiff_id

private theorem radMap_of_ge {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    {v : V} (hv : rOuter ≤ ‖v‖) :
    radMap rU rOuter lam v = v := by
  simp [radMap, radMu_of_ge hpos hlt (show rOuter ^ 2 ≤ ‖v‖ ^ 2 by nlinarith)]

private theorem radMap_of_le {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    {v : V} (hv : ‖v‖ ≤ rU) :
    radMap rU rOuter lam v = lam • v := by
  simp [radMap, radMu_of_le hpos hlt (show ‖v‖ ^ 2 ≤ rU ^ 2 by nlinarith [norm_nonneg v])]

private theorem norm_radMap {rU rOuter lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (v : V) :
    ‖radMap rU rOuter lam v‖ = radMu rU rOuter lam (‖v‖ ^ 2) * ‖v‖ := by
  rw [radMap, norm_smul, Real.norm_of_nonneg (radMu_pos hlam0 hlam1 _).le]

private theorem norm_radMap_le {rU rOuter lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (v : V) :
    ‖radMap rU rOuter lam v‖ ≤ ‖v‖ := by
  rw [norm_radMap hlam0 hlam1]
  nlinarith [radMu_le_one hlam1 (rU := rU) (rOuter := rOuter) (‖v‖ ^ 2), norm_nonneg v]

/-- Scalar radial radius map `t ↦ t * μ(t^2)` is strictly increasing on `[0, ∞)`. -/
private theorem strictMonoOn_radius {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictMonoOn (fun t : ℝ ↦ t * radMu rU rOuter lam (t ^ 2)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ h12
  have ht₁' : 0 ≤ t₁ := ht₁
  have hμ_le := monotone_radMu hpos hlt hlam1 (show t₁ ^ 2 ≤ t₂ ^ 2 by nlinarith)
  have hμ_pos := radMu_pos hlam0 hlam1 (rU := rU) (rOuter := rOuter) (t₁ ^ 2)
  nlinarith

private theorem bijective_radMap {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Function.Bijective (radMap (V := V) rU rOuter lam) := by
  have hsm := strictMonoOn_radius hpos hlt hlam0 hlam1
  constructor
  · intro v₁ v₂ hv
    have hnorm : ‖v₁‖ * radMu rU rOuter lam (‖v₁‖ ^ 2) =
        ‖v₂‖ * radMu rU rOuter lam (‖v₂‖ ^ 2) := by
      have hn := congrArg norm hv
      rw [norm_radMap hlam0 hlam1, norm_radMap hlam0 hlam1] at hn; linarith
    have hneq : ‖v₁‖ = ‖v₂‖ := hsm.injOn (norm_nonneg v₁) (norm_nonneg v₂) hnorm
    have hμpos : radMu rU rOuter lam (‖v₁‖ ^ 2) ≠ 0 := (radMu_pos hlam0 hlam1 _).ne'
    exact smul_right_injective V hμpos (by simpa [radMap, hneq] using hv)
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [radMap, hw]⟩
    · set h : ℝ → ℝ := fun t ↦ t * radMu rU rOuter lam (t ^ 2)
      have hcont : Continuous h :=
        continuous_id.mul ((contDiff_radMu rU rOuter lam).continuous.comp (continuous_pow 2))
      set M : ℝ := max ‖w‖ rOuter
      have hM0 : 0 ≤ M := le_trans (norm_nonneg w) (le_max_left _ _)
      have hM_ge : rOuter ≤ M := le_max_right _ _
      have hM_val : h M = M := by
        simp [h, radMu_of_ge hpos hlt (show rOuter ^ 2 ≤ M ^ 2 by nlinarith)]
      have hmem : ‖w‖ ∈ Set.Icc (h 0) (h M) := by
        rw [show h 0 = 0 by simp [h], hM_val]; exact ⟨norm_nonneg w, le_max_left _ _⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hM0 hcont.continuousOn hmem
      set μ : ℝ := radMu rU rOuter lam (t ^ 2)
      have hμ_pos : 0 < μ := radMu_pos hlam0 hlam1 (t ^ 2)
      refine ⟨μ⁻¹ • w, ?_⟩
      have hnv : ‖μ⁻¹ • w‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le),
          ← (ht : t * μ = ‖w‖), inv_mul_eq_iff_eq_mul₀ hμ_pos.ne']; ring
      rw [radMap, hnv]
      change μ • (μ⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]

variable [FiniteDimensional ℝ V]

/-- Every point differential of `radMap` is coercive, hence invertible in finite dimensions. -/
private theorem exists_hasFDerivAt_cle_radMap {rU rOuter lam : ℝ} (hpos : 0 < rU)
    (hlt : rU < rOuter) (hlam0 : 0 < lam) (hlam1 : lam < 1) (v : V) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt (radMap rU rOuter lam) (L : V →L[ℝ] V) v := by
  have hnsq : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) (2 • innerSL ℝ v) v := by
    simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id v).norm_sq
  have hμ_diff : HasDerivAt (radMu rU rOuter lam) (deriv (radMu rU rOuter lam) (‖v‖ ^ 2))
      (‖v‖ ^ 2) :=
    ((contDiff_radMu rU rOuter lam).differentiable (by simp) (‖v‖ ^ 2)).hasDerivAt
  have hμ_comp : HasFDerivAt (radMu rU rOuter lam ∘ fun x : V ↦ ‖x‖ ^ 2)
      (deriv (radMu rU rOuter lam) (‖v‖ ^ 2) • (2 • innerSL ℝ v)) v :=
    hμ_diff.comp_hasFDerivAt v hnsq
  set A : V →L[ℝ] V :=
    (deriv (radMu rU rOuter lam) (‖v‖ ^ 2) • (2 • innerSL ℝ v)).smulRight v +
      radMu rU rOuter lam (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ V
  have hA : HasFDerivAt (radMap rU rOuter lam) A v := by
    have hsmul : HasFDerivAt (radMap rU rOuter lam)
        (radMu rU rOuter lam (‖v‖ ^ 2) • ContinuousLinearMap.id ℝ V +
          (deriv (radMu rU rOuter lam) (‖v‖ ^ 2) • (2 • innerSL ℝ v)).smulRight v) v :=
      hμ_comp.smul (hasFDerivAt_id v)
    simpa only [A, add_comm] using hsmul
  have hinj : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hAu : A u = 0 := hu
    have hinner : ⟪A u, u⟫_ℝ = 0 := by rw [hAu, inner_zero_left]
    have hcalc : ⟪A u, u⟫_ℝ =
        2 * deriv (radMu rU rOuter lam) (‖v‖ ^ 2) * ⟪v, u⟫_ℝ ^ 2 +
          radMu rU rOuter lam (‖v‖ ^ 2) * ‖u‖ ^ 2 := by
      simp only [A, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm u v]; ring
    have hderiv_nn := deriv_radMu_nonneg hpos hlt hlam1 (‖v‖ ^ 2)
    have hμ_ge := radMu_ge hlam1 (rU := rU) (rOuter := rOuter) (‖v‖ ^ 2)
    have hnorm0 : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪v, u⟫_ℝ, sq_nonneg ‖u‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  let L : V ≃L[ℝ] V :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      ).toContinuousLinearEquiv
  exact ⟨L, (show (L : V →L[ℝ] V) = A by ext; rfl).symm ▸ hA⟩

/-- Smooth global radial compression diffeomorphism on a finite-dimensional real inner product
space `V`. -/
private def radDiffeomorph {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
  let e : V ≃ V := Equiv.ofBijective (radMap rU rOuter lam) (bijective_radMap hpos hlt hlam0 hlam1)
  have hcd_symm : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    set v : V := e.symm w
    obtain ⟨L, hL⟩ := exists_hasFDerivAt_cle_radMap (V := V) hpos hlt hlam0 hlam1 v
    have hcd_v : ContDiffAt ℝ ∞ (radMap rU rOuter lam) v :=
      (contDiff_radMap rU rOuter lam).contDiffAt
    have hloc := hcd_v.to_localInverse hL (by simp)
    have heq : ∀ᶠ y in 𝓝 (radMap rU rOuter lam v),
        e.symm y = hcd_v.localInverse hL (by simp) y := by
      simpa [ContDiffAt.localInverse] using
        (hcd_v.hasStrictFDerivAt hL (by simp)).localInverse_unique (g := e.symm)
          (Filter.Eventually.of_forall fun x ↦ e.symm_apply_apply x)
    rw [show radMap rU rOuter lam v = w from e.apply_symm_apply w] at hloc heq
    exact hloc.congr_of_eventuallyEq heq
  { toEquiv := e
    contMDiff_toFun := (contDiff_radMap rU rOuter lam).contMDiff
    contMDiff_invFun := hcd_symm.contMDiff }

private theorem radDiffeomorph_apply {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (v : V) :
    radDiffeomorph hpos hlt hlam0 hlam1 v = radMap rU rOuter lam v := rfl

private theorem radDiffeomorph_symm_of_ge {rU rOuter lam : ℝ} (hpos : 0 < rU) (hlt : rU < rOuter)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {w : V} (hw : rOuter ≤ ‖w‖) :
    (radDiffeomorph hpos hlt hlam0 hlam1).symm w = w := by
  apply (radDiffeomorph hpos hlt hlam0 hlam1).injective
  change radDiffeomorph hpos hlt hlam0 hlam1 ((radDiffeomorph hpos hlt hlam0 hlam1).symm w) =
    radDiffeomorph hpos hlt hlam0 hlam1 w
  rw [(radDiffeomorph hpos hlt hlam0 hlam1).apply_symm_apply, radDiffeomorph_apply,
    radMap_of_ge hpos hlt hw]

private theorem norm_radDiffeomorph_symm_lt {rU rOuter lam rNorm : ℝ} (hpos : 0 < rU)
    (hlt : rU < rOuter) (hOuter : rOuter < rNorm) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {w : V} (hw : ‖w‖ < rNorm) :
    ‖(radDiffeomorph hpos hlt hlam0 hlam1).symm w‖ < rNorm := by
  by_cases hge : rOuter ≤ ‖w‖
  · rwa [radDiffeomorph_symm_of_ge hpos hlt hlam0 hlam1 hge]
  · push Not at hge
    by_contra hcontra
    push Not at hcontra
    have hfix : radDiffeomorph hpos hlt hlam0 hlam1
        ((radDiffeomorph hpos hlt hlam0 hlam1).symm w) =
        (radDiffeomorph hpos hlt hlam0 hlam1).symm w :=
      radMap_of_ge hpos hlt (le_trans hOuter.le hcontra)
    rw [(radDiffeomorph hpos hlt hlam0 hlam1).apply_symm_apply] at hfix
    rw [← hfix] at hcontra; linarith

end RadialMap

end RadialDiffeo

/-! ### 3. Polymorphic normal-ball diffeomorphism and radial gluing helpers -/

section NormalBallHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]

/-- Any open subset `U` of a manifold `Y` pulled back along a diffeomorphism `D : Y ≃ₘ^∞ X` from
a normal ball `exp_p(B(0, rU))` of a 4-dimensional Riemannian manifold `X` is smoothly
diffeomorphic to the open unit 4-ball in `ℝ^4`. -/
private theorem exists_diffeomorph_unitBall4_of_isNormalDomain
    {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
    (D : Y ≃ₘ^∞⟮IY, I⟯ X) (U : TopologicalSpace.Opens Y)
    {p : X} {rU : ℝ} (hrU : 0 < rU)
    (hNorm : TauCeti.Manifold.IsNormalDomain I X p (Metric.ball 0 rU))
    (hU : ∀ y : Y, y ∈ (U : Set Y) ↔
      D y ∈ TauCeti.Manifold.riemannianExp I X p '' Metric.ball 0 rU)
    (hdim : Module.finrank ℝ (TangentSpace I p) = 4) :
    Nonempty (U ≃ₘ^∞⟮IY, 𝓡 4⟯
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)))) := by
  let V := TangentSpace I p
  let B4 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, Metric.isOpen_ball⟩
  let b : OrthonormalBasis (Fin 4) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let iso : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := b.repr
  let logMap := TauCeti.Manifold.riemannianLog I X p (Metric.ball 0 rU)
  let expMap := TauCeti.Manifold.riemannianExp I X p
  have hto_mem : ∀ y : U,
      rU⁻¹ • iso (logMap (D y.1)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro y
    have hmem : logMap (D y.1) ∈ Metric.ball (0 : V) rU :=
      TauCeti.Manifold.riemannianLog_mem ((hU y.1).mp y.2)
    rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrU.le), iso.norm_map]
    exact (inv_mul_lt_one₀ hrU).mpr hmem
  have hinv_ball : ∀ z : B4, rU • iso.symm z.1 ∈ Metric.ball (0 : V) rU := by
    intro z
    have hz : ‖z.1‖ < 1 := by
      have hz' : z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := z.2
      rwa [Metric.mem_ball, dist_zero_right] at hz'
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hrU.le,
      iso.symm.norm_map]
    nlinarith
  let toFun : U → B4 := fun y ↦ ⟨rU⁻¹ • iso (logMap (D y.1)), hto_mem y⟩
  let invFun : B4 → U := fun z ↦
    ⟨D.symm (expMap (rU • iso.symm z.1)), by
      change D.symm (expMap (rU • iso.symm z.1)) ∈ (U : Set Y)
      rw [hU, D.apply_symm_apply]
      exact ⟨_, hinv_ball z, rfl⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro y
    apply Subtype.ext
    dsimp only [invFun, toFun, expMap, logMap]
    rw [map_smul, iso.symm_apply_apply, smul_smul, mul_inv_cancel₀ hrU.ne', one_smul,
      TauCeti.Manifold.riemannianExp_riemannianLog ((hU y.1).mp y.2), D.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro z
    apply Subtype.ext
    dsimp only [invFun, toFun, expMap, logMap]
    rw [D.apply_symm_apply, hNorm.riemannianLog_riemannianExp (hinv_ball z),
      map_smul, iso.apply_symm_apply, smul_smul, inv_mul_cancel₀ hrU.ne', one_smul]
  have hcd_to : ContMDiff IY (𝓡 4) ∞ toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    intro y
    have hlin : ContMDiff 𝓘(ℝ, V) (𝓡 4) ∞ (fun v : V ↦ rU⁻¹ • iso v) :=
      ((iso.toContinuousLinearMap.contDiff (n := ∞)).const_smul rU⁻¹).contMDiff
    have hlog_at : ContMDiffAt I 𝓘(ℝ, V) ∞ logMap (D y.1) :=
      hNorm.contMDiffOn_riemannianLog.contMDiffAt (hNorm.isOpen_image.mem_nhds ((hU y.1).mp y.2))
    have hD_at : ContMDiffAt IY I ∞ (fun w : U ↦ D w.1) y :=
      (D.contMDiff.comp contMDiff_subtype_val).contMDiffAt
    exact hlin.contMDiffAt.comp y (hlog_at.comp y hD_at)
  have hcd_inv : ContMDiff (𝓡 4) IY ∞ invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    intro z
    have hlin_vec : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞
        (fun w : EuclideanSpace ℝ (Fin 4) ↦ rU • iso.symm w) :=
      ((iso.symm.toContinuousLinearMap.contDiff (n := ∞)).const_smul rU).contMDiff
    have hlin : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ (fun w : B4 ↦ rU • iso.symm w.1) :=
      hlin_vec.comp contMDiff_subtype_val
    have hexp_at : ContMDiffAt 𝓘(ℝ, V) I ∞ expMap (rU • iso.symm z.1) := by
      have hpd := hNorm.toPartialDiffeomorph.contMDiffOn
      rw [hNorm.toPartialDiffeomorph_source, hNorm.coe_toPartialDiffeomorph] at hpd
      exact hpd.contMDiffAt (Metric.isOpen_ball.mem_nhds (hinv_ball z))
    exact D.symm.contMDiff.contMDiffAt.comp z (hexp_at.comp z hlin.contMDiffAt)
  exact ⟨{
    toEquiv := ⟨toFun, invFun, hleft, hright⟩
    contMDiff_toFun := hcd_to
    contMDiff_invFun := hcd_inv }⟩

/-- Smoothness of gluing a tangent-space map `Ψ` supported inside `closedBall 0 rOuter` onto a
manifold `X` via normal coordinates on `ball 0 rNorm`. -/
private theorem contMDiff_glueNormalBall [I.Boundaryless]
    {p : X} {rOuter rNorm : ℝ} (hOut : rOuter < rNorm)
    (hNorm : TauCeti.Manifold.IsNormalDomain I X p (Metric.ball 0 rNorm))
    (Ψ : TangentSpace I p → TangentSpace I p)
    (hΨ_smooth : ContMDiff 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p) ∞ Ψ)
    (hΨ_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I p) rNorm,
      Ψ v ∈ Metric.ball (0 : TangentSpace I p) rNorm)
    (hΨ_id : ∀ v : TangentSpace I p, rOuter ≤ ‖v‖ → Ψ v = v)
    [DecidablePred (· ∈ TauCeti.Manifold.riemannianExp I X p '' Metric.ball 0 rNorm)] :
    ContMDiff I I ∞ (fun x : X ↦
      if x ∈ TauCeti.Manifold.riemannianExp I X p '' Metric.ball 0 rNorm then
        TauCeti.Manifold.riemannianExp I X p
          (Ψ (TauCeti.Manifold.riemannianLog I X p (Metric.ball 0 rNorm) x))
      else x) := by
  let V := TangentSpace I p
  let U_norm : Set X := TauCeti.Manifold.riemannianExp I X p '' Metric.ball 0 rNorm
  let K_outer : Set X := TauCeti.Manifold.riemannianExp I X p '' Metric.closedBall 0 rOuter
  let logMap := TauCeti.Manifold.riemannianLog I X p (Metric.ball 0 rNorm)
  let expMap := TauCeti.Manifold.riemannianExp I X p
  have hU_open : IsOpen U_norm := hNorm.isOpen_image
  have hK_closed : IsClosed K_outer := by
    have hsub : Metric.closedBall (0 : V) rOuter ⊆ TauCeti.Manifold.expDomain I X p :=
      (Metric.closedBall_subset_ball hOut).trans hNorm.subset_expDomain
    exact (TauCeti.Manifold.isCompact_riemannianExp_image_closedBall p hsub).isClosed
  have hK_sub : K_outer ⊆ U_norm := Set.image_mono (Metric.closedBall_subset_ball hOut)
  intro x
  by_cases hx : x ∈ U_norm
  · have hlog : logMap x ∈ Metric.ball (0 : V) rNorm := TauCeti.Manifold.riemannianLog_mem hx
    have hlog_at : ContMDiffAt I 𝓘(ℝ, V) ∞ logMap x :=
      hNorm.contMDiffOn_riemannianLog.contMDiffAt (hU_open.mem_nhds hx)
    have hexp_at : ContMDiffAt 𝓘(ℝ, V) I ∞ expMap (Ψ (logMap x)) := by
      have hpd := hNorm.toPartialDiffeomorph.contMDiffOn
      rw [hNorm.toPartialDiffeomorph_source, hNorm.coe_toPartialDiffeomorph] at hpd
      exact hpd.contMDiffAt (Metric.isOpen_ball.mem_nhds (hΨ_ball _ hlog))
    have hcomp : ContMDiffAt I I ∞ (fun y ↦ expMap (Ψ (logMap y))) x :=
      hexp_at.comp x (hΨ_smooth.contMDiffAt.comp x hlog_at)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hx] with y hy
    change (if y ∈ U_norm then expMap (Ψ (logMap y)) else y) = expMap (Ψ (logMap y))
    simp only [hy, ↓reduceIte]
  · have hxK : x ∈ K_outerᶜ := fun h ↦ hx (hK_sub h)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with y hy
    change (if y ∈ U_norm then expMap (Ψ (logMap y)) else y) = y
    by_cases hyU : y ∈ U_norm
    · have hnotK : logMap y ∉ Metric.closedBall (0 : V) rOuter := fun hmem ↦
        hy ⟨logMap y, hmem, TauCeti.Manifold.riemannianExp_riemannianLog hyU⟩
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotK
      simp only [hyU, ↓reduceIte]
      rw [hΨ_id _ hnotK.le]
      exact TauCeti.Manifold.riemannianExp_riemannianLog hyU
    · simp only [hyU, ↓reduceIte]

/-- Glues the tangent-space radial compression diffeomorphism onto `X` inside a normal ball
`ball 0 rNorm`, producing a global smooth diffeomorphism `F : X ≃ₘ^∞ X` that acts as `v ↦ lam • v`
on `exp_p(ball 0 rU)`. -/
private theorem exists_normalBall_radialDiffeo [I.Boundaryless]
    {p : X} {rU rOuter rNorm lam : ℝ}
    (hrU : 0 < rU) (hlt : rU < rOuter) (hOut : rOuter < rNorm)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hNorm : TauCeti.Manifold.IsNormalDomain I X p (Metric.ball 0 rNorm)) :
    ∃ F : X ≃ₘ^∞⟮I, I⟯ X,
      ∀ v ∈ Metric.ball (0 : TangentSpace I p) rU,
        F (TauCeti.Manifold.riemannianExp I X p v) =
          TauCeti.Manifold.riemannianExp I X p (lam • v) := by
  classical
  set V := TangentSpace I p
  let Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
    radDiffeomorph (hpos := hrU) (hlt := hlt) (hlam0 := hlam0) (hlam1 := hlam1)
  set U_norm : Set X := TauCeti.Manifold.riemannianExp I X p '' Metric.ball 0 rNorm
  let logMap := TauCeti.Manifold.riemannianLog I X p (Metric.ball 0 rNorm)
  let expMap := TauCeti.Manifold.riemannianExp I X p
  let F_fun : X → X := fun x ↦ if x ∈ U_norm then expMap (Φ (logMap x)) else x
  let F_inv : X → X := fun x ↦ if x ∈ U_norm then expMap (Φ.symm (logMap x)) else x
  have hΦ_ball : ∀ v ∈ Metric.ball (0 : V) rNorm, Φ v ∈ Metric.ball (0 : V) rNorm := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    exact lt_of_le_of_lt (norm_radMap_le hlam0 hlam1 v) hv
  have hΦ_symm_ball : ∀ w ∈ Metric.ball (0 : V) rNorm, Φ.symm w ∈ Metric.ball (0 : V) rNorm := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    exact norm_radDiffeomorph_symm_lt hrU hlt hOut hlam0 hlam1 hw
  have hleft : Function.LeftInverse F_inv F_fun := by
    intro x
    by_cases hx : x ∈ U_norm
    · have hΦv := hΦ_ball _ (TauCeti.Manifold.riemannianLog_mem hx)
      have hFx_mem : expMap (Φ (logMap x)) ∈ U_norm := ⟨_, hΦv, rfl⟩
      simp only [F_fun, F_inv, hx, ↓reduceIte, hFx_mem, expMap, logMap]
      rw [hNorm.riemannianLog_riemannianExp hΦv, Φ.symm_apply_apply,
        TauCeti.Manifold.riemannianExp_riemannianLog hx]
    · simp only [F_fun, F_inv, hx, ↓reduceIte]
  have hright : Function.RightInverse F_inv F_fun := by
    intro x
    by_cases hx : x ∈ U_norm
    · have hΦv := hΦ_symm_ball _ (TauCeti.Manifold.riemannianLog_mem hx)
      have hFx_mem : expMap (Φ.symm (logMap x)) ∈ U_norm := ⟨_, hΦv, rfl⟩
      simp only [F_fun, F_inv, hx, ↓reduceIte, hFx_mem, expMap, logMap]
      rw [hNorm.riemannianLog_riemannianExp hΦv, Φ.apply_symm_apply,
        TauCeti.Manifold.riemannianExp_riemannianLog hx]
    · simp only [F_fun, F_inv, hx, ↓reduceIte]
  have hF_smooth : ContMDiff I I ∞ F_fun :=
    contMDiff_glueNormalBall hOut hNorm Φ Φ.contMDiff hΦ_ball
      (fun v hv ↦ radMap_of_ge hrU hlt hv)
  have hF_inv_smooth : ContMDiff I I ∞ F_inv :=
    contMDiff_glueNormalBall hOut hNorm Φ.symm Φ.symm.contMDiff hΦ_symm_ball
      (fun w hw ↦ radDiffeomorph_symm_of_ge hrU hlt hlam0 hlam1 hw)
  refine ⟨{
    toEquiv := ⟨F_fun, F_inv, hleft, hright⟩
    contMDiff_toFun := hF_smooth
    contMDiff_invFun := hF_inv_smooth }, ?_⟩
  intro v hv
  have hv_norm : ‖v‖ < rU := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv_rNorm : v ∈ Metric.ball (0 : V) rNorm :=
    Metric.ball_subset_ball (le_trans hlt.le hOut.le) hv
  have hexp_mem : expMap v ∈ U_norm := ⟨v, hv_rNorm, rfl⟩
  change F_fun (expMap v) = expMap (lam • v)
  simp only [F_fun, hexp_mem, ↓reduceIte, expMap, logMap]
  rw [hNorm.riemannianLog_riemannianExp hv_rNorm, radDiffeomorph_apply,
    radMap_of_le hrU hlt hv_norm.le]

end NormalBallHelpers

/-! ### 4. Fixed smooth open 4-ball $U$ and radial compression on $M = S^2 \times S^2$ -/

section FixedBallAndCompression

/-- The base point $q = (N, N)$ viewed in `TauCeti.WithMetric g0`. -/
private def qBaseWM : TauCeti.WithMetric g0 := TauCeti.WithMetric.toWithMetric g0 qBase

private theorem exists_rNorm_qBase :
    let _ := metricSpaceOfMetric g0
    ∃ r : ℝ, 0 < r ∧
      TauCeti.Manifold.IsNormalDomain I_M (TauCeti.WithMetric g0) qBaseWM (Metric.ball 0 r) := by
  let _ := metricSpaceOfMetric g0
  have _ := isRiemannianManifold_ofMetric g0
  exact TauCeti.Manifold.exists_isNormalDomain_ball (I := I_M) (M := TauCeti.WithMetric g0) qBaseWM

/-- Radius of a fixed normal coordinate ball around `qBase` in `(M, g0)`. -/
private def rNorm : ℝ := Classical.choose exists_rNorm_qBase

private theorem rNorm_pos : 0 < rNorm := (Classical.choose_spec exists_rNorm_qBase).1

private theorem isNormalDomain_rNorm :
    let _ := metricSpaceOfMetric g0
    TauCeti.Manifold.IsNormalDomain I_M (TauCeti.WithMetric g0) qBaseWM (Metric.ball 0 rNorm) :=
  (Classical.choose_spec exists_rNorm_qBase).2

/-- Fixed positive radius $r_U > 0$ for the smooth open 4-ball $U = B_{g_0}(q, r_U) \subset M$,
chosen as `rNorm / 4` so that $\overline{B_{g_0}(q, r_U)}$ lies strictly inside the normal
coordinate ball around $q$. -/
def fixedBallRadius : ℝ := rNorm / 4

private theorem fixedBallRadius_def : fixedBallRadius = rNorm / 4 := by rw [fixedBallRadius]

/-- The fixed ball radius $r_U$ is strictly positive. -/
theorem fixedBallRadius_pos : 0 < fixedBallRadius := by
  rw [fixedBallRadius_def]; linarith [rNorm_pos]

/-- Outer transition radius `rNorm / 2`, satisfying `0 < fixedBallRadius < rOuter < rNorm`. -/
private def rOuter : ℝ := rNorm / 2

private theorem fixedBallRadius_lt_rOuter : fixedBallRadius < rOuter := by
  rw [fixedBallRadius_def, rOuter]; linarith [rNorm_pos]

private theorem rOuter_lt_rNorm : rOuter < rNorm := by rw [rOuter]; linarith [rNorm_pos]

/-- The fixed smooth open geodesic 4-ball $U = B_{g_0}(q, r_U) \subset M = S^2 \times S^2$. -/
def fixedOpenBall : TopologicalSpace.Opens M :=
  ⟨{x : M |
      (let _ := metricSpaceOfMetric g0
       dist (TauCeti.WithMetric.toWithMetric g0 qBase) (TauCeti.WithMetric.toWithMetric g0 x)) <
        fixedBallRadius},
    by
      let _ := metricSpaceOfMetric g0
      have heq :
          {x : M | dist qBaseWM (TauCeti.WithMetric.toWithMetric g0 x) < fixedBallRadius} =
            (TauCeti.WithMetric.toWithMetric g0) ⁻¹' Metric.ball qBaseWM fixedBallRadius := by
        ext x; simp [Metric.mem_ball, dist_comm]
      change IsOpen {x : M | dist qBaseWM (TauCeti.WithMetric.toWithMetric g0 x) < fixedBallRadius}
      rw [heq]
      exact Metric.isOpen_ball.preimage (TauCeti.WithMetric.continuous_toWithMetric (g := g0))⟩

/-- Membership characterization for `fixedOpenBall`. -/
@[simp]
theorem mem_fixedOpenBall (x : M) :
    x ∈ fixedOpenBall ↔
      (let _ := metricSpaceOfMetric g0
       dist (TauCeti.WithMetric.toWithMetric g0 qBase) (TauCeti.WithMetric.toWithMetric g0 x) <
         fixedBallRadius) := by
  rw [fixedOpenBall]; rfl

/-- The geodesic ball `B_{g₀}(qBase, r)` in `WithMetric g0` equals the exponential image of the
tangent ball `Metric.ball 0 r` whenever `r ≤ rNorm`. -/
private theorem image_riemannianExp_ball_eq {r : ℝ} (hr : r ≤ rNorm) :
    let _ := metricSpaceOfMetric g0
    TauCeti.Manifold.riemannianExp I_M (TauCeti.WithMetric g0) qBaseWM '' Metric.ball 0 r =
      Metric.ball qBaseWM r := by
  let _ := metricSpaceOfMetric g0
  have _ := isRiemannianManifold_ofMetric g0
  rw [isNormalDomain_rNorm.image_riemannianExp_ball (Metric.ball_subset_ball hr)]
  ext y; simp [Metric.mem_ball]

/-- The tangent space `TangentSpace I_M qBaseWM` has real dimension 4. -/
private theorem finrank_tangentSpace_qBaseWM :
    Module.finrank ℝ (TangentSpace I_M qBaseWM) = 4 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

/-- The fixed open geodesic ball $U = B_{g_0}(q, r_U) \subset M$ is smoothly diffeomorphic to the
standard open unit 4-ball in $\mathbb{R}^4$. -/
theorem fixedOpenBall_isSmoothFourBall :
    Nonempty (fixedOpenBall ≃ₘ^∞⟮I_M, 𝓡 4⟯
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)))) := by
  let _ := metricSpaceOfMetric g0
  have _ := isRiemannianManifold_ofMetric g0
  have hle : fixedBallRadius ≤ rNorm := le_trans fixedBallRadius_lt_rOuter.le rOuter_lt_rNorm.le
  have hNormU := isNormalDomain_rNorm.ball (Metric.ball_subset_ball hle) fixedBallRadius_pos
  have hImgU := image_riemannianExp_ball_eq hle
  refine exists_diffeomorph_unitBall4_of_isNormalDomain
    ((TauCeti.WithMetric.diffeomorph g0 ∞).symm) fixedOpenBall
    fixedBallRadius_pos hNormU ?_ finrank_tangentSpace_qBaseWM
  intro x
  rw [SetLike.mem_coe, mem_fixedOpenBall, hImgU, TauCeti.WithMetric.coe_diffeomorph_symm,
    Metric.mem_ball, dist_comm]
  rfl

/-- Radial compression diffeomorphism (`eq:compress-U`): for every `ρ > 0`, there exists a global
smooth diffeomorphism `F : M ≃ₘ^∞⟮I_M, I_M⟯ M` compressing the fixed open 4-ball `fixedOpenBall`
into the geodesic ball $B_{g_0}(q, \rho/2)$. -/
theorem exists_radialCompression {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : M ≃ₘ^∞⟮I_M, I_M⟯ M,
      ∀ x ∈ (fixedOpenBall : Set M),
        (let _ := metricSpaceOfMetric g0
         dist (TauCeti.WithMetric.toWithMetric g0 qBase)
           (TauCeti.WithMetric.toWithMetric g0 (F x)) < ρ / 2) := by
  let _ := metricSpaceOfMetric g0
  have _ := isRiemannianManifold_ofMetric g0
  have hrU : 0 < fixedBallRadius := fixedBallRadius_pos
  have hlt : fixedBallRadius < rOuter := fixedBallRadius_lt_rOuter
  have hOut : rOuter < rNorm := rOuter_lt_rNorm
  set lam : ℝ := min (1 / 2) (ρ / (4 * fixedBallRadius))
  have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hρ (by linarith))
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_rU : lam * fixedBallRadius < ρ / 2 := by
    have hmul : lam * fixedBallRadius ≤ ρ / 4 := by
      calc lam * fixedBallRadius
          ≤ (ρ / (4 * fixedBallRadius)) * fixedBallRadius :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hrU.le
        _ = ρ / 4 := by field_simp [hrU.ne']
    linarith
  obtain ⟨F_wm, hF_wm⟩ :=
    exists_normalBall_radialDiffeo hrU hlt hOut hlam0 hlam1 isNormalDomain_rNorm
  let F : M ≃ₘ^∞⟮I_M, I_M⟯ M :=
    ((TauCeti.WithMetric.diffeomorph g0 ∞).symm.trans F_wm).trans
      (TauCeti.WithMetric.diffeomorph g0 ∞)
  refine ⟨F, fun x hx ↦ ?_⟩
  have hx_in_imgU : TauCeti.WithMetric.toWithMetric g0 x ∈
      TauCeti.Manifold.riemannianExp I_M (TauCeti.WithMetric g0) qBaseWM ''
        Metric.ball 0 fixedBallRadius := by
    rw [image_riemannianExp_ball_eq (le_trans hlt.le hOut.le), Metric.mem_ball, dist_comm]
    exact (mem_fixedOpenBall x).mp hx
  obtain ⟨v, hv_ball, hv_eq⟩ := hx_in_imgU
  have hv_norm : ‖v‖ < fixedBallRadius := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hFx_wm : TauCeti.WithMetric.toWithMetric g0 (F x) =
      TauCeti.Manifold.riemannianExp I_M (TauCeti.WithMetric g0) qBaseWM (lam • v) := by
    have hFx : F x = (F_wm (TauCeti.WithMetric.toWithMetric g0 x)).ofWithMetric := by
      simp only [F, Diffeomorph.coe_trans, Function.comp_apply,
        TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.coe_diffeomorph_symm]
    rw [hFx, TauCeti.WithMetric.toWithMetric_ofWithMetric, ← hv_eq, hF_wm v hv_ball]
  have hlamv_ball : lam • v ∈ Metric.ball (0 : TangentSpace I_M qBaseWM) rNorm := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam0.le]
    nlinarith [norm_nonneg v]
  change dist qBaseWM (TauCeti.WithMetric.toWithMetric g0 (F x)) < ρ / 2
  rw [hFx_wm, isNormalDomain_rNorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hlamv_ball,
    norm_smul, Real.norm_of_nonneg hlam0.le]
  exact lt_trans (mul_lt_mul_of_pos_left hv_norm hlam0) hlam_rU

end FixedBallAndCompression

end Papers.arxiv_2608_20888
