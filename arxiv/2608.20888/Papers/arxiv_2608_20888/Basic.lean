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

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.ProductCurvature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional
import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Sphere.Connected

/-!
# Ambient $S^2 \times S^2$, Product Curvature, and Conformal Curvature

This module formalizes the geometric setup and foundational curvature identities from Sections 1–2
of Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry on $S^2 \times S^2$*
(`arXiv:2608.20888`), together with reusable `TauCeti.WithMetric` Riemannian geometry accessors
(intrinsic metric space, diameter, injectivity radius, total volume, and set volume) and
product-manifold gradient and Hessian splitting lemmas for separated sums
`f₁ ∘ Prod.fst + f₂ ∘ Prod.snd`.

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».S2`, `M`, `E_M`, `I_M`: the unit two-sphere $S^2 \subset \mathbb{R}^3$,
  the ambient product manifold $M = S^2 \times S^2$, and its model space and corners.
* `Papers.«arxiv-2608.20888».hRound`, `g0`: the smooth unit round metric $h$ on $S^2$ and the
  product metric $g_0 = h \oplus h$ on $M$.
* `Papers.«arxiv-2608.20888».metricSpaceOfMetric`, `riemannianDiam`, `riemannianInjRadius`,
  `riemannianTotalVol`, `riemannianSetVol`: intrinsic metric-space, diameter, injectivity-radius,
  and Riemannian volume wrappers on `TauCeti.WithMetric g`.
* `Papers.«arxiv-2608.20888».conformalMetric`: the conformal rescaling $e^{2f} g$ of a smooth
  Riemannian metric $g$.

## Main results

* `sectionalCurvature_g0_orthonormal`: product curvature formula on $g_0$-orthonormal pairs.
* `sectionalCurvature_g0_bounds`: $0 \le \sec_{g_0} \le 1$ on all two-planes.
* `sectionalCurvature_g0_eq_zero_iff`: characterization of zero-curvature (mixed) planes.
* `exp_two_mul_sectionalCurvature_conformalMetric`: conformal sectional curvature identity.
* `gradient_plane_terms_ge`, `gradient_plane_terms_le`: lower and upper bounds on the first-order
  conformal gradient terms $df(e_1)^2 + df(e_2)^2 - |\nabla f|^2$.
* `exists_orthonormal_same_sectionalCurvature`: Gram–Schmidt orthonormalization preserving any
  smooth metric's sectional curvature on the two-plane.
* `mgradient_add_prod`, `norm_sq_mgradient_add_prod`, `hessian_add_prod`: gradient and Hessian
  splitting for separated sums on Riemannian products.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti

namespace Papers.arxiv_2608_20888

/-! ### 1. Ambient manifold $M = S^2 \times S^2$ and product metric $g_0 = h \oplus h$ -/

/-- The unit two-sphere $S^2 \subset \mathbb{R}^3$. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The ambient four-manifold $M = S^2 \times S^2$. -/
abbrev M : Type := S2 × S2

/-- The model Euclidean space $\mathbb{R}^2 \times \mathbb{R}^2$ for $M = S^2 \times S^2$. -/
abbrev E_M : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- The model with corners for $M = S^2 \times S^2$ induced by the stereographic atlas on $S^2$. -/
abbrev I_M : ModelWithCorners ℝ E_M
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  (𝓡 2).prod (𝓡 2)

/-- Dimension fact `finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1` for the stereographic atlas
on `S2`. -/
scoped instance instFactFinrankFin3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

/-- The unit two-sphere `S2` is connected. -/
scoped instance instConnectedSpaceS2 : ConnectedSpace S2 :=
  TauCeti.connectedSpace_euclideanSphere (m := 3) (by decide)

/-- The unit two-sphere `S2` is nontrivial (contains antipodal points). -/
scoped instance instNontrivialS2 : Nontrivial S2 := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hmem₁ : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_iff_norm.mpr he
  have hmem₂ : -e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he])
  refine ⟨⟨⟨e, hmem₁⟩, ⟨-e, hmem₂⟩, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun p : S2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0) h
  simp [e] at h0
  linarith

/-- `M = S2 × S2` is connected. -/
theorem connectedSpace_M : ConnectedSpace M := inferInstance

/-- `M = S2 × S2` is compact. -/
theorem compactSpace_M : CompactSpace M := inferInstance

/-- `M = S2 × S2` is Hausdorff. -/
theorem t2Space_M : T2Space M := inferInstance

/-- `M = S2 × S2` is second-countable. -/
theorem secondCountableTopology_M : SecondCountableTopology M := inferInstance

/-- `M = S2 × S2` is nonempty. -/
theorem nonempty_M : Nonempty M := inferInstance

/-- `M = S2 × S2` is nontrivial. -/
theorem nontrivial_M : Nontrivial M := inferInstance

/-- The smooth unit round metric $h$ on $S^2$. -/
def hRound :
    Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S2 ↦ TangentSpace (𝓡 2) x) :=
  (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top

/-- Definitional unfolding of `hRound`. -/
theorem hRound_def :
    hRound =
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top := by
  rw [hRound]

/-- `hRound` agrees with the canonical installed round inner product on `TangentSpace (𝓡 2) x`. -/
theorem hRound_inner (x : S2) (v w : TangentSpace (𝓡 2) x) :
    hRound.inner x v w = inner ℝ v w := by
  rw [hRound_def, Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
    TauCeti.inner_tangentSpace_sphere]

/-- The smooth product metric $g_0 = h \oplus h$ on $M = S^2 \times S^2$. -/
def g0 :
    Bundle.ContMDiffRiemannianMetric I_M ∞ E_M (fun p : M ↦ TangentSpace I_M p) :=
  hRound.prodTangentSpace hRound

/-- Definitional unfolding of `g0`. -/
theorem g0_def : g0 = hRound.prodTangentSpace hRound := by
  rw [g0]

/-- The inner product of `g0` splits orthogonally across the two $S^2$ factors. -/
theorem g0_inner (p : M) (v w : TangentSpace I_M p) :
    g0.inner p v w =
      hRound.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        hRound.inner p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [g0_def, Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner]

/-- `g0` agrees pointwise with the installed product Riemannian bundle inner product on `M`. -/
theorem g0_inner_eq_inner (p : M) (v w : TangentSpace I_M p) :
    g0.inner p v w = inner ℝ v w := by
  rw [g0_inner, hRound_inner, hRound_inner, TauCeti.Manifold.inner_tangentSpace_prod]

/-- The canonical product `RiemannianBundle` instance on `M = S2 × S2` equals `g0`. -/
theorem riemannianBundle_prod_sphere_eq_g0 :
    RiemannianBundle.g (E := fun p : M ↦ TangentSpace I_M p) = g0.toRiemannianMetric := by
  rw [TauCeti.Manifold.riemannianBundleProd_g, g0_def,
    Bundle.ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric, hRound_def,
    Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
  rfl

/-! ### 2. Canonical `WithMetric` metric-space, diameter, injectivity radius, and volume helpers -/

section WithMetricHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Intrinsic Riemannian `MetricSpace` on `TauCeti.WithMetric g` for a compact preconnected
Hausdorff smooth manifold `N`. Exposed as reducible so that its induced topology remains
definitionally equal to the manifold topology on `TauCeti.WithMetric g`. -/
@[expose, instance_reducible]
def metricSpaceOfMetric [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    MetricSpace (TauCeti.WithMetric g) :=
  let _ : T2Space (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space
  let _ : NormalSpace (TauCeti.WithMetric g) := inferInstance
  let _ : PreconnectedSpace (TauCeti.WithMetric g) :=
    preconnectedSpace_iff_univ.mpr <| by
      rw [← (TauCeti.WithMetric.homeomorph g).symm.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _
        (TauCeti.WithMetric.homeomorph g).symm.continuous.continuousOn
  TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)

/-- `metricSpaceOfMetric g` satisfies `IsRiemannianManifold I (TauCeti.WithMetric g)`. -/
theorem isRiemannianManifold_ofMetric [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    let _ := metricSpaceOfMetric g
    IsRiemannianManifold I (TauCeti.WithMetric g) := by
  let _ := metricSpaceOfMetric g
  exact ⟨fun _ _ ↦ rfl⟩

/-- `TauCeti.WithMetric g` with `metricSpaceOfMetric g` is complete when `N` is compact. -/
theorem completeSpace_ofMetric [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    let _ := metricSpaceOfMetric g
    CompleteSpace (TauCeti.WithMetric g) := by
  let _ := metricSpaceOfMetric g
  exact complete_of_compact

/-- Intrinsic Riemannian diameter of `(N, g)`. -/
def riemannianDiam [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) : ℝ :=
  let _ := metricSpaceOfMetric g
  Metric.diam (Set.univ : Set (TauCeti.WithMetric g))

/-- Definitional unfolding of `riemannianDiam`. -/
theorem riemannianDiam_def [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    riemannianDiam g =
      (let _ := metricSpaceOfMetric g
       Metric.diam (Set.univ : Set (TauCeti.WithMetric g))) := by
  rw [riemannianDiam]

/-- The intrinsic Riemannian diameter is nonnegative. -/
theorem riemannianDiam_nonneg [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    0 ≤ riemannianDiam g := by
  rw [riemannianDiam_def]
  let _ := metricSpaceOfMetric g
  exact Metric.diam_nonneg

/-- On a compact preconnected Hausdorff nontrivial smooth manifold, the intrinsic Riemannian
diameter is strictly positive. -/
theorem riemannianDiam_pos [T2Space N] [CompactSpace N] [PreconnectedSpace N] [Nontrivial N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    0 < riemannianDiam g := by
  rw [riemannianDiam_def]
  let _ := metricSpaceOfMetric g
  obtain ⟨x, y, hxy⟩ := exists_pair_ne N
  have hne : TauCeti.WithMetric.toWithMetric g x ≠ TauCeti.WithMetric.toWithMetric g y :=
    fun h ↦ hxy (TauCeti.WithMetric.toWithMetric_injective g h)
  exact lt_of_lt_of_le (dist_pos.mpr hne)
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))

/-- Intrinsic Riemannian injectivity radius of `(N, g)`. -/
def riemannianInjRadius [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) : ℝ≥0∞ :=
  let _ := metricSpaceOfMetric g
  TauCeti.Manifold.injectivityRadius I (TauCeti.WithMetric g)

/-- Definitional unfolding of `riemannianInjRadius`. -/
theorem riemannianInjRadius_def [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    riemannianInjRadius g =
      (let _ := metricSpaceOfMetric g
       TauCeti.Manifold.injectivityRadius I (TauCeti.WithMetric g)) := by
  rw [riemannianInjRadius]

/-- On a compact preconnected Hausdorff boundaryless smooth manifold, the injectivity radius is
strictly positive. -/
theorem riemannianInjRadius_pos [I.Boundaryless] [T2Space N] [CompactSpace N]
    [PreconnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    0 < riemannianInjRadius g := by
  rw [riemannianInjRadius_def]
  let _ := metricSpaceOfMetric g
  have _ := isRiemannianManifold_ofMetric g
  exact TauCeti.Manifold.injectivityRadius_pos_of_compactSpace (I := I)
    (M := TauCeti.WithMetric g)

/-- Total Riemannian volume of `(N, g)`. -/
def riemannianTotalVol [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) : ℝ :=
  TauCeti.riemannianTotalVolume I (TauCeti.WithMetric g)

/-- Definitional unfolding of `riemannianTotalVol`. -/
theorem riemannianTotalVol_def [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    riemannianTotalVol g = TauCeti.riemannianTotalVolume I (TauCeti.WithMetric g) := by
  rw [riemannianTotalVol]

/-- Total Riemannian volume is nonnegative. -/
theorem riemannianTotalVol_nonneg [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    0 ≤ riemannianTotalVol g := by
  rw [riemannianTotalVol_def]
  exact TauCeti.riemannianTotalVolume_nonneg (I := I) (M := TauCeti.WithMetric g)

/-- On a nonempty compact smooth manifold, the total Riemannian volume is strictly positive. -/
theorem riemannianTotalVol_pos [CompactSpace N] [Nonempty N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    0 < riemannianTotalVol g := by
  rw [riemannianTotalVol_def]
  have _ : Nonempty (TauCeti.WithMetric g) :=
    Nonempty.map (TauCeti.WithMetric.toWithMetric g) inferInstance
  exact TauCeti.riemannianTotalVolume_pos (I := I) (M := TauCeti.WithMetric g)

/-- Riemannian volume of a subset `S ⊆ N` with respect to `g`. -/
def riemannianSetVol [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (S : Set N) : ℝ :=
  (TauCeti.riemannianVolume I (TauCeti.WithMetric g)
    (TauCeti.WithMetric.toWithMetric g '' S)).toReal

/-- Definitional unfolding of `riemannianSetVol`. -/
theorem riemannianSetVol_def [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (S : Set N) :
    riemannianSetVol g S =
      (TauCeti.riemannianVolume I (TauCeti.WithMetric g)
        (TauCeti.WithMetric.toWithMetric g '' S)).toReal := by
  rw [riemannianSetVol]

/-- The Riemannian volume of any subset is nonnegative. -/
theorem riemannianSetVol_nonneg [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (S : Set N) :
    0 ≤ riemannianSetVol g S :=
  ENNReal.toReal_nonneg

/-- The Riemannian volume of `Set.univ` equals `riemannianTotalVol g`. -/
@[simp]
theorem riemannianSetVol_univ [CompactSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    riemannianSetVol g Set.univ = riemannianTotalVol g := by
  rw [riemannianSetVol_def, riemannianTotalVol_def, TauCeti.riemannianTotalVolume_def,
    Measure.real_def, Set.image_univ]
  have hsurj : Function.Surjective (TauCeti.WithMetric.toWithMetric g) :=
    fun y ↦ ⟨y.ofWithMetric, TauCeti.WithMetric.toWithMetric_ofWithMetric g y⟩
  rw [hsurj.range_eq]

end WithMetricHelpers

/-! ### 3. Section 2: Product curvature on $(M, g_0)$ -/

/-- The round metric `hRound` on `S2` has constant sectional curvature `1`. -/
theorem sectionalCurvature_hRound (x : S2) {u v : TangentSpace (𝓡 2) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    hRound.sectionalCurvature x u v = 1 := by
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
    hRound (by rw [hRound_def, Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl)]
  exact ((TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt x).sectionalCurvature_eq
    u v huv

/-- For any tangent vectors `u, v` on `S2`, `K_h(u, v) * det Gram(u, v) = det Gram(u, v)`. -/
private theorem sectionalCurvature_sphere_mul_det_gram (x : S2) (u v : TangentSpace (𝓡 2) x) :
    (CovariantDerivative.leviCivitaConnection (𝓡 2) S2).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) x u v *
      (Matrix.gram ℝ ![u, v]).det =
      (Matrix.gram ℝ ![u, v]).det := by
  by_cases huv : LinearIndependent ℝ ![u, v]
  · rw [((TauCeti.hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt x).sectionalCurvature_eq
      u v huv, one_mul]
  · have hdet : (Matrix.gram ℝ ![u, v]).det = 0 :=
      not_not.mp (Matrix.det_gram_ne_zero_iff_linearIndependent.not.mpr huv)
    rw [hdet, mul_zero]

/-- General Gram-determinant formula for the sectional curvature of `g0 = h ⊕ h` on `M`. -/
theorem sectionalCurvature_g0_eq_div (p : M) (u v : TangentSpace I_M p) :
    let u₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
    let u₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
    let v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
    let v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
    g0.sectionalCurvature p u v =
      ((Matrix.gram ℝ ![u₁, v₁]).det + (Matrix.gram ℝ ![u₂, v₂]).det) /
        (Matrix.gram ℝ ![u, v]).det := by
  dsimp only
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
      g0 riemannianBundle_prod_sphere_eq_g0,
    TauCeti.Manifold.sectionalCurvature_leviCivitaConnection_prod,
    sectionalCurvature_sphere_mul_det_gram, sectionalCurvature_sphere_mul_det_gram]

/-- Product curvature formula (`eq:product-curvature`): on a $g_0$-orthonormal pair `X, Y`,
$\sec_{g_0}(X, Y) = |X_1 \wedge Y_1|_h^2 + |X_2 \wedge Y_2|_h^2$. -/
theorem sectionalCurvature_g0_orthonormal (p : M) {X Y : TangentSpace I_M p}
    (hXY : Orthonormal ℝ ![X, Y]) :
    let X₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p X).1
    let X₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p X).2
    let Y₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p Y).1
    let Y₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p Y).2
    g0.sectionalCurvature p X Y =
      (Matrix.gram ℝ ![X₁, Y₁]).det + (Matrix.gram ℝ ![X₂, Y₂]).det := by
  dsimp only
  rw [sectionalCurvature_g0_eq_div, Matrix.gram_eq_one_iff_orthonormal.mpr hXY, Matrix.det_one,
    div_one]

/-- Nonnegativity of a `2 × 2` real Gram determinant. -/
private theorem det_gram_fin_two_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u v : V) :
    0 ≤ (Matrix.gram ℝ ![u, v]).det := by
  rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcs := real_inner_mul_inner_self_le u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  nlinarith

/-- Product curvature bounds (`eq:product-bounds`): $0 \le \sec_{g_0}(u, v) \le 1$ on every
two-plane of $M = S^2 \times S^2$. -/
theorem sectionalCurvature_g0_bounds (p : M) {u v : TangentSpace I_M p}
    (huv : LinearIndependent ℝ ![u, v]) :
    0 ≤ g0.sectionalCurvature p u v ∧ g0.sectionalCurvature p u v ≤ 1 := by
  set u₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
  set u₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
  set v₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
  have hdet_pos : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  have hdet₁ : 0 ≤ (Matrix.gram ℝ ![u₁, v₁]).det := det_gram_fin_two_nonneg u₁ v₁
  have hdet₂ : 0 ≤ (Matrix.gram ℝ ![u₂, v₂]).det := det_gram_fin_two_nonneg u₂ v₂
  rw [sectionalCurvature_g0_eq_div]
  refine ⟨div_nonneg (add_nonneg hdet₁ hdet₂) hdet_pos.le, (div_le_one hdet_pos).mpr ?_⟩
  rw [TauCeti.Manifold.det_gram_tangentSpace_prod p u v]
  linarith [TauCeti.Manifold.det_gram_tangentSpace_prod_cross_nonneg p u v]

/-- Characterization of zero-curvature (mixed) planes for `g0`: on a $g_0$-orthonormal pair
`X, Y`, $\sec_{g_0}(X, Y) = 0$ iff both factor Gram determinants vanish. -/
theorem sectionalCurvature_g0_eq_zero_iff (p : M) {X Y : TangentSpace I_M p}
    (hXY : Orthonormal ℝ ![X, Y]) :
    let X₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p X).1
    let X₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p X).2
    let Y₁ := (TauCeti.Manifold.tangentSpaceProdEquiv p Y).1
    let Y₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p Y).2
    g0.sectionalCurvature p X Y = 0 ↔
      (Matrix.gram ℝ ![X₁, Y₁]).det = 0 ∧ (Matrix.gram ℝ ![X₂, Y₂]).det = 0 := by
  dsimp only
  rw [sectionalCurvature_g0_orthonormal p hXY,
    add_eq_zero_iff_of_nonneg (det_gram_fin_two_nonneg _ _) (det_gram_fin_two_nonneg _ _)]

/-! ### 4. Section 2: Conformal curvature and Gram–Schmidt invariance -/

section ConformalCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The smooth conformal metric $\widetilde{g} = e^{2f} g$ associated to a smooth function
$f : N \to \mathbb{R}$. -/
def conformalMetric
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x) :=
  g.rescale (fun x ↦ Real.exp (2 * f x))
    ((Real.contDiff_exp.of_le le_top).contMDiff.comp (contMDiff_const.mul hf))
    (fun x ↦ Real.exp_pos (2 * f x))

/-- Definitional unfolding of `conformalMetric`. -/
theorem conformalMetric_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    conformalMetric g hf =
      g.rescale (fun x ↦ Real.exp (2 * f x))
        ((Real.contDiff_exp.of_le le_top).contMDiff.comp (contMDiff_const.mul hf))
        (fun x ↦ Real.exp_pos (2 * f x)) := by
  rw [conformalMetric]

/-- Inner product of the conformal metric `conformalMetric g hf`. -/
@[simp]
theorem conformalMetric_inner
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : N) (v w : TangentSpace I x) :
    (conformalMetric g hf).inner x v w = Real.exp (2 * f x) * g.inner x v w := by
  rw [conformalMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner]

variable [FiniteDimensional ℝ E]

/-- Conformal curvature formula (`eq:conformal-curvature`): for $\widetilde{g} = e^{2f} g$ and
a $g$-orthonormal pair `e₁, e₂`,
$e^{2f}\sec_{\widetilde{g}}(e_1, e_2) = \sec_g(e_1, e_2) - \mathrm{Hess}_g f(e_1, e_1) -
\mathrm{Hess}_g f(e_2, e_2) + df(e_1)^2 + df(e_2)^2 - |\nabla^g f|_g^2$. -/
theorem exp_two_mul_sectionalCurvature_conformalMetric [T2Space N]
    [inst : RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : N) {e₁ e₂ : TangentSpace I x} (he : Orthonormal ℝ ![e₁, e₂]) :
    Real.exp (2 * f x) * (conformalMetric g hf).sectionalCurvature x e₁ e₂ =
      g.sectionalCurvature x e₁ e₂ -
        TauCeti.Manifold.hessian I f x e₁ e₁ - TauCeti.Manifold.hessian I f x e₂ e₂ +
        mvfderiv I f x e₁ ^ 2 + mvfderiv I f x e₂ ^ 2 -
        ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 := by
  obtain ⟨_⟩ := inst
  subst hg
  have hres :=
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_leviCivitaConnection_rescale_of_orthonormal
      g ((Real.contDiff_exp.of_le le_top).contMDiff.comp (contMDiff_const.mul hf))
      (fun y ↦ Real.exp_pos (2 * f y)) (φ := f) (fun _ ↦ rfl) x e₁ e₂ he
  rw [conformalMetric_def, Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def, hres,
    ← Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def]
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [mul_inv_cancel_left₀ (Real.exp_pos (2 * f x)).ne']

/-- First-order gradient term lower bound (`eq:gradient-worst`):
$-|\nabla f|^2 \le df(e_1)^2 + df(e_2)^2 - |\nabla f|^2$. -/
theorem gradient_plane_terms_ge [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (f : N → ℝ) (x : N) (e₁ e₂ : TangentSpace I x) :
    -‖TauCeti.Manifold.mgradient I f x‖ ^ 2 ≤
      mvfderiv I f x e₁ ^ 2 + mvfderiv I f x e₂ ^ 2 -
        ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 := by
  linarith [sq_nonneg (mvfderiv I f x e₁), sq_nonneg (mvfderiv I f x e₂)]

/-- First-order gradient term upper bound (Bessel's inequality on an orthonormal pair):
$df(e_1)^2 + df(e_2)^2 - |\nabla f|^2 \le 0$. -/
theorem gradient_plane_terms_le [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (f : N → ℝ) (x : N) {e₁ e₂ : TangentSpace I x} (he : Orthonormal ℝ ![e₁, e₂]) :
    mvfderiv I f x e₁ ^ 2 + mvfderiv I f x e₂ ^ 2 -
      ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 ≤ 0 := by
  set v := TauCeti.Manifold.mgradient I f x
  have h1 : mvfderiv I f x e₁ = inner ℝ v e₁ := (TauCeti.Manifold.inner_mgradient e₁).symm
  have h2 : mvfderiv I f x e₂ = inner ℝ v e₂ := (TauCeti.Manifold.inner_mgradient e₂).symm
  have he1 : ‖e₁‖ = 1 := he.1 0
  have he2 : ‖e₂‖ = 1 := he.1 1
  have he12 : inner ℝ e₁ e₂ = 0 := he.2 (by decide : (0 : Fin 2) ≠ 1)
  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
  have hw : 0 ≤ inner ℝ (v - inner ℝ v e₁ • e₁ - inner ℝ v e₂ • e₂)
      (v - inner ℝ v e₁ • e₁ - inner ℝ v e₂ • e₂) :=
    real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    he12, he21, real_inner_comm e₁ v, real_inner_comm e₂ v,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he1, he2, mul_one, sq_abs] at hw
  rw [h1, h2, real_inner_comm e₁ v, real_inner_comm e₂ v]
  nlinarith

/-- Rescaling either spanning vector by a nonzero scalar preserves `g.sectionalCurvature`. -/
theorem sectionalCurvature_smul_smul [T2Space N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (x : N) (u v : TangentSpace I x) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    g.sectionalCurvature x (a • u) (b • v) = g.sectionalCurvature x u v := by
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def,
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def]
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.leviCivitaConnection I N).sectionalCurvature_smul_smul
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v a b ha hb

/-- Adding a multiple of `u` to `v` preserves `g.sectionalCurvature`. -/
theorem sectionalCurvature_add_smul_right [T2Space N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (x : N) (u v : TangentSpace I x) (a : ℝ) :
    g.sectionalCurvature x u (v + a • u) = g.sectionalCurvature x u v := by
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def,
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def]
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact (CovariantDerivative.leviCivitaConnection I N).sectionalCurvature_add_smul_right
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v a

/-- Gram–Schmidt orthonormalization of a linearly independent tangent pair: given
`LinearIndependent ℝ ![u, v]`, there exist orthonormal vectors `e₁, e₂` spanning the same two-plane
such that `g'.sectionalCurvature x u v = g'.sectionalCurvature x e₁ e₂` for every smooth metric
`g'` on `N`. -/
theorem exists_orthonormal_same_sectionalCurvature [T2Space N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    (x : N) {u v : TangentSpace I x} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ e₁ e₂ : TangentSpace I x,
      Orthonormal ℝ ![e₁, e₂] ∧
      Submodule.span ℝ ({e₁, e₂} : Set (TangentSpace I x)) =
        Submodule.span ℝ ({u, v} : Set (TangentSpace I x)) ∧
      ∀ g' : Bundle.ContMDiffRiemannianMetric I ∞ E (fun y : N ↦ TangentSpace I y),
        g'.sectionalCurvature x u v = g'.sectionalCurvature x e₁ e₂ := by
  have hu0 : u ≠ 0 := huv.ne_zero (0 : Fin 2)
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  set a : ℝ := ‖u‖⁻¹
  have ha : a ≠ 0 := inv_ne_zero hnu
  set e₁ : TangentSpace I x := a • u
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hnu]
  set c : ℝ := -inner ℝ e₁ v * a
  set w : TangentSpace I x := v + c • u
  have hw_eq : w = v - inner ℝ e₁ v • e₁ := by
    simp only [w, c, e₁, smul_smul, neg_mul, sub_eq_add_neg, neg_smul]
  have hw0 : w ≠ 0 := by
    intro hwz
    have hv_eq : v = (-c) • u := by
      have hsub := eq_neg_of_add_eq_zero_left hwz
      simpa only [neg_smul] using hsub
    exact ((LinearIndependent.pair_iff' hu0).mp huv) (-c) hv_eq.symm
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  set b : ℝ := ‖w‖⁻¹
  have hb : b ≠ 0 := inv_ne_zero hnw
  set e₂ : TangentSpace I x := b • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hnw]
  have horth : inner ℝ e₁ e₂ = 0 := by
    rw [show e₂ = b • w from rfl, real_inner_smul_right, hw_eq, inner_sub_right,
      real_inner_smul_right, inner_self_eq_one_of_norm_eq_one he₁_norm, mul_one, sub_self, mul_zero]
  have he_ortho : Orthonormal ℝ ![e₁, e₂] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact he₁_norm
      · exact he₂_norm
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact horth
      · change inner ℝ e₂ e₁ = 0
        rw [real_inner_comm]
        exact horth
      · exact absurd rfl hij
  have hspan : Submodule.span ℝ ({e₁, e₂} : Set (TangentSpace I x)) =
      Submodule.span ℝ ({u, v} : Set (TangentSpace I x)) := by
    have hu_eq : u = a⁻¹ • e₁ := by rw [show e₁ = a • u from rfl, inv_smul_smul₀ ha]
    have hv_eq : v = b⁻¹ • e₂ + (-c * a⁻¹) • e₁ := by
      rw [show e₂ = b • w from rfl, inv_smul_smul₀ hb, show w = v + c • u from rfl,
        show e₁ = a • u from rfl, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      module
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert u {v}))
      · exact Submodule.smul_mem _ b
          (Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl))
            (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert u {v}))))
    · rw [Submodule.span_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hzu | hzv
      · rw [hzu, hu_eq]
        exact Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (Set.mem_insert e₁ {e₂}))
      · rw [Set.mem_singleton_iff.mp hzv, hv_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ b⁻¹ (Submodule.subset_span (Set.mem_insert_of_mem e₁ rfl)))
          (Submodule.smul_mem _ (-c * a⁻¹) (Submodule.subset_span (Set.mem_insert e₁ {e₂})))
  refine ⟨e₁, e₂, he_ortho, hspan, fun g' ↦ ?_⟩
  rw [show e₁ = a • u from rfl, show e₂ = b • (v + c • u) from rfl,
    sectionalCurvature_smul_smul g' x u (v + c • u) ha hb,
    sectionalCurvature_add_smul_right g' x u v c]

end ConformalCurvature

/-! ### 5. Product gradient and Hessian of separated sums -/

section ProductSeparatedSum

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Differential of a separated sum `fun q ↦ f₁ q.1 + f₂ q.2` on a product manifold. -/
theorem mvfderiv_add_prod
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {p : M₁ × M₂}
    (hf₁ : MDifferentiableAt I₁ 𝓘(ℝ) f₁ p.1) (hf₂ : MDifferentiableAt I₂ 𝓘(ℝ) f₂ p.2)
    (u : TangentSpace (I₁.prod I₂) p) :
    mvfderiv (I₁.prod I₂) (fun q ↦ f₁ q.1 + f₂ q.2) p u =
      mvfderiv I₁ f₁ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p u).1 +
        mvfderiv I₂ f₂ p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p u).2 := by
  have h1 : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) (f₁ ∘ Prod.fst) p :=
    hf₁.comp p mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) (f₂ ∘ Prod.snd) p :=
    hf₂.comp p mdifferentiableAt_snd
  change mvfderiv (I₁.prod I₂) ((f₁ ∘ Prod.fst) + (f₂ ∘ Prod.snd)) p u = _
  rw [mvfderiv_add h1 h2, add_apply, TauCeti.mvfderiv_comp_fst_apply,
    TauCeti.mvfderiv_comp_snd_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Gradient splitting for a separated sum `fun q ↦ f₁ q.1 + f₂ q.2` on a Riemannian product. -/
theorem mgradient_add_prod [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {p : M₁ × M₂}
    (hf₁ : MDifferentiableAt I₁ 𝓘(ℝ) f₁ p.1) (hf₂ : MDifferentiableAt I₂ 𝓘(ℝ) f₂ p.2) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        (TauCeti.Manifold.mgradient (I₁.prod I₂) (fun q ↦ f₁ q.1 + f₂ q.2) p) =
      (TauCeti.Manifold.mgradient I₁ f₁ p.1, TauCeti.Manifold.mgradient I₂ f₂ p.2) := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.Manifold.inner_mgradient, mvfderiv_add_prod hf₁ hf₂,
    TauCeti.Manifold.inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]

/-- Squared gradient norm splitting for a separated sum on a Riemannian product. -/
theorem norm_sq_mgradient_add_prod [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} {p : M₁ × M₂}
    (hf₁ : MDifferentiableAt I₁ 𝓘(ℝ) f₁ p.1) (hf₂ : MDifferentiableAt I₂ 𝓘(ℝ) f₂ p.2) :
    ‖TauCeti.Manifold.mgradient (I₁.prod I₂) (fun q ↦ f₁ q.1 + f₂ q.2) p‖ ^ 2 =
      ‖TauCeti.Manifold.mgradient I₁ f₁ p.1‖ ^ 2 + ‖TauCeti.Manifold.mgradient I₂ f₂ p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_prod,
    mgradient_add_prod hf₁ hf₂, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Hessian splitting for a separated sum `fun q ↦ f₁ q.1 + f₂ q.2` on a Riemannian product. -/
theorem hessian_add_prod [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂]
    [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ}
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 2 f₁) (hf₂ : ContMDiff I₂ 𝓘(ℝ) 2 f₂)
    (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p) :
    TauCeti.Manifold.hessian (I₁.prod I₂) (fun q ↦ f₁ q.1 + f₂ q.2) p u v =
      TauCeti.Manifold.hessian I₁ f₁ p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 +
        TauCeti.Manifold.hessian I₂ f₂ p.2
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 := by
  have hf₁' : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 (f₁ ∘ Prod.fst) :=
    hf₁.comp (contMDiff_fst (I := I₁) (J := I₂) (M := M₁) (N := M₂))
  have hf₂' : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 (f₂ ∘ Prod.snd) :=
    hf₂.comp (contMDiff_snd (I := I₁) (J := I₂) (M := M₁) (N := M₂))
  change TauCeti.Manifold.hessian (I₁.prod I₂) ((f₁ ∘ Prod.fst) + (f₂ ∘ Prod.snd)) p u v = _
  rw [TauCeti.Manifold.hessian_add (I₁.prod I₂) hf₁' hf₂',
    TauCeti.Manifold.hessian_comp_fst hf₁.contMDiffAt,
    TauCeti.Manifold.hessian_comp_snd hf₂.contMDiffAt]

end ProductSeparatedSum

end Papers.arxiv_2608_20888
