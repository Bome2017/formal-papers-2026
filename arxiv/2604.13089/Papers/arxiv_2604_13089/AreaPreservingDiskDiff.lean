module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Diffeomorphism.Group

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Area-Preserving Diffeomorphisms of the Closed Unit 2-Disc with $L^2$-Metric

This module constructs the canonical $L^2$-metric group of area-preserving smooth
diffeomorphisms of the closed unit $2$-disk (`main.tex:283`) in Section 1.7 of Alexander
Shnirelman's paper *On the Structure of Asymptotic Space of the Lobachevsky Plane*
(`arXiv:2604.13089v1`):

- **`EuclideanDisk2` and `disk2Measure`**: the closed unit $2$-disk `Metric.closedBall 0 1` in
  `EuclideanSpace ℝ (Fin 2)` equipped with Tau Ceti's smooth boundary-manifold structure `𝓡∂ 2`
  and canonical $2$-dimensional Lebesgue area measure.
- **`areaPreservingDiskSubgroup` and `AreaPreservingDiskPath`**: smooth area-preserving
  diffeomorphisms, smooth area-preserving paths $\gamma_t$, Eulerian velocity
  $\partial_t \gamma_t(x)$, and $L^2$ path length
  $\int_0^1 (\int_{D^2} \|\partial_t \gamma_t(x)\|^2\, dx)^{1/2}\, dt$.
- **`AreaPreservingDiskDiff` (`MetricSpace` & `areaPreservingDiskDiff_nontrivial`)**: the
  identity-component subgroup equipped with the intrinsic right-invariant $L^2$ path-length
  `MetricSpace` instance and a non-vacuous rotation witness at positive distance from `1`.

## Main declarations

- `Papers.«arxiv-2604.13089».EuclideanDisk2`, `Papers.«arxiv-2604.13089».Disk2Diff`,
  `Papers.«arxiv-2604.13089».disk2Measure`,
  `Papers.«arxiv-2604.13089».areaPreservingDiskSubgroup`,
  `Papers.«arxiv-2604.13089».AreaPreservingDiskPath`,
  `Papers.«arxiv-2604.13089».areaPreservingDiskIdComp`,
  `Papers.«arxiv-2604.13089».AreaPreservingDiskDiff`,
  `Papers.«arxiv-2604.13089».areaPreservingL2Dist`,
  `Papers.«arxiv-2604.13089».instMetricSpaceAreaPreservingDiskDiff`,
  `Papers.«arxiv-2604.13089».areaPreservingDiskRot`,
  `Papers.«arxiv-2604.13089».areaPreservingDiskDiff_nontrivial`.

## Source correspondence

- `main.tex`, Section 1.7 (`lines 281–284`).
-/

namespace Papers.arxiv_2604_13089

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Topology EuclideanSpace

/-- The closed unit $2$-disk $D^2 \subset \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), carrying
Tau Ceti's smooth manifold-with-boundary structure modelled on `𝓡∂ 2`. -/
abbrev EuclideanDisk2 : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Smooth self-diffeomorphisms of `EuclideanDisk2`. -/
abbrev Disk2Diff : Type := EuclideanDisk2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanDisk2

/-- Canonical $2$-dimensional Lebesgue area measure on `EuclideanDisk2`, pulled back along the
subtype inclusion into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def disk2Measure : Measure EuclideanDisk2 :=
  Measure.comap Subtype.val volume

private lemma measurableEmbedding_disk2 :
    MeasurableEmbedding (Subtype.val : EuclideanDisk2 → EuclideanSpace ℝ (Fin 2)) :=
  MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet

private instance instIsFiniteMeasureDisk2 : IsFiniteMeasure disk2Measure := by
  refine ⟨?_⟩
  rw [disk2Measure, measurableEmbedding_disk2.comap_apply, Set.image_univ,
    Subtype.range_coe_subtype]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top

private lemma disk2Measure_real_univ_pos : 0 < disk2Measure.real Set.univ := by
  have hpos : 0 < disk2Measure Set.univ := by
    rw [disk2Measure, measurableEmbedding_disk2.comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    exact Metric.measure_closedBall_pos volume 0 zero_lt_one
  rw [Measure.real_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Subgroup of area-preserving smooth diffeomorphisms of `EuclideanDisk2`. -/
noncomputable def areaPreservingDiskSubgroup : Subgroup Disk2Diff where
  carrier := { φ : Disk2Diff | MeasurePreserving φ disk2Measure disk2Measure }
  one_mem' := MeasurePreserving.id disk2Measure
  mul_mem' {φ ψ} hφ hψ := by
    change MeasurePreserving ⇑(φ * ψ) disk2Measure disk2Measure
    rw [Diffeomorph.coe_mul]
    exact hφ.comp hψ
  inv_mem' {φ} hφ := by
    change MeasurePreserving ⇑(φ⁻¹) disk2Measure disk2Measure
    rw [Diffeomorph.coe_inv]
    let e : EuclideanDisk2 ≃ᵐ EuclideanDisk2 := φ.toHomeomorph.toMeasurableEquiv
    have he : MeasurePreserving e disk2Measure disk2Measure := hφ
    simpa [e] using MeasurePreserving.symm e he

/-- A smooth path of area-preserving diffeomorphisms connecting `φ₀` to `φ₁` in
`areaPreservingDiskSubgroup`, bundling joint smoothness of both the forward and inverse families
on `ℝ × EuclideanDisk2`. -/
structure AreaPreservingDiskPath (φ₀ φ₁ : areaPreservingDiskSubgroup) where
  /-- Time-indexed family of area-preserving diffeomorphisms. -/
  γ : ℝ → areaPreservingDiskSubgroup
  /-- Start condition `γ 0 = φ₀`. -/
  map_zero : γ 0 = φ₀
  /-- End condition `γ 1 = φ₁`. -/
  map_one : γ 1 = φ₁
  /-- Joint smoothness of `(t, x) ↦ γ t x`. -/
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
    (fun p : ℝ × EuclideanDisk2 ↦ (γ p.1 : Disk2Diff) p.2)
  /-- Joint smoothness of `(t, x) ↦ (γ t).symm x`. -/
  smooth_symm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
    (fun p : ℝ × EuclideanDisk2 ↦ ((γ p.1 : Disk2Diff).symm) p.2)

/-- Ambient $\mathbb{R}^2$ evaluation of a smooth area-preserving path. -/
noncomputable def AreaPreservingDiskPath.evalVec {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (t : ℝ) (x : EuclideanDisk2) :
    EuclideanSpace ℝ (Fin 2) :=
  ((P.γ t : Disk2Diff) x : EuclideanSpace ℝ (Fin 2))

/-- Instantaneous Eulerian velocity $\partial_t \gamma_t(x) \in \mathbb{R}^2$ of a path
`P : AreaPreservingDiskPath φ₀ φ₁`. -/
noncomputable def AreaPreservingDiskPath.vel {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (t : ℝ) (x : EuclideanDisk2) :
    EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (fun s ↦ P.evalVec s x) t (1 : ℝ)

/-- Instantaneous $L^2$ speed $\left(\int_{D^2} \|\partial_t \gamma_t(x)\|^2\, dx\right)^{1/2}$. -/
noncomputable def AreaPreservingDiskPath.sliceL2Norm {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (t : ℝ) : ℝ :=
  (∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure) ^ (1 / 2 : ℝ)

/-- Total $L^2$ path length
$\int_0^1 \left(\int_{D^2} \|\partial_t \gamma_t(x)\|^2\, dx\right)^{1/2} dt$. -/
noncomputable def AreaPreservingDiskPath.length {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) : ℝ :=
  ∫ t in (0 : ℝ)..1, P.sliceL2Norm t

namespace AreaPreservingDiskPath

private lemma contMDiff_evalVec {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : ℝ × EuclideanDisk2 ↦ P.evalVec p.1 p.2) :=
  TauCeti.contMDiff_iff_comp_subtypeVal_closedBall.mp P.smooth

private lemma hasFDerivAt_evalVec {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (t : ℝ) (x : EuclideanDisk2) :
    HasFDerivAt (fun s ↦ P.evalVec s x) (fderiv ℝ (fun s ↦ P.evalVec s x) t) t := by
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun s ↦ P.evalVec s x) :=
    P.contMDiff_evalVec.comp (contMDiff_id.prodMk contMDiff_const)
  exact (hasMFDerivAt_iff_hasFDerivAt.mp
    ((hcurve t).mdifferentiableAt (by simp)).hasMFDerivAt).differentiableAt.hasFDerivAt

private lemma hasDerivAt_evalVec {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (t : ℝ) (x : EuclideanDisk2) :
    HasDerivAt (fun s ↦ P.evalVec s x) (P.vel t x) t :=
  (P.hasFDerivAt_evalVec t x).hasDerivAt

private lemma vel_eq_mfderiv {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (t : ℝ) (x : EuclideanDisk2) :
    P.vel t x =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun p : ℝ × EuclideanDisk2 ↦ P.evalVec p.1 p.2) (t, x)
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hF := P.contMDiff_evalVec
  have hFd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p : ℝ × EuclideanDisk2 ↦ P.evalVec p.1 p.2) (t, x) :=
    (hF (t, x)).mdifferentiableAt (by simp)
  have hpath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (fun s : ℝ ↦ (s, x)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) x t)
  have hcomp := hFd.hasMFDerivAt.comp t hpath
  have hmf := hcomp.mfderiv
  rw [mfderiv_eq_fderiv] at hmf
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L (1 : ℝ)) hmf

private lemma continuous_vel {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) :
    Continuous (fun p : ℝ × EuclideanDisk2 ↦ P.vel p.1 p.2) := by
  have : IsManifold (𝓡∂ 2) 1 EuclideanDisk2 := IsManifold.of_le le_top
  have htm : Continuous (tangentMap (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p : ℝ × EuclideanDisk2 ↦ P.evalVec p.1 p.2)) :=
    P.contMDiff_evalVec.continuous_tangentMap (by simp)
  have hzero : Continuous
      (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) :
        EuclideanDisk2 → TangentBundle (𝓡∂ 2) EuclideanDisk2) :=
    (Bundle.contMDiff_zeroSection ℝ _ (IB := 𝓡∂ 2) (n := 1)).continuous
  have hclk : Continuous (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := (1 : ℕ∞ω)).2 contDiff_const).continuous
  have heq : Continuous (fun p : ℝ × EuclideanDisk2 ↦
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡∂ 2) EuclideanDisk2).symm
        (⟨p.1, (1 : ℝ)⟩,
          Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p.2)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡∂ 2)
      (M' := EuclideanDisk2) (n := 1)).continuous.comp
      ((hclk.comp continuous_fst).prodMk (hzero.comp continuous_snd))
  have hfin : Continuous (fun p : ℝ × EuclideanDisk2 ↦
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (tangentMap (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun q : ℝ × EuclideanDisk2 ↦ P.evalVec q.1 q.2)
          ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡∂ 2) EuclideanDisk2).symm
            (⟨p.1, (1 : ℝ)⟩,
              Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p.2)))).2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph _).continuous.comp (htm.comp heq))
  refine hfin.congr fun p ↦ ?_
  rw [vel_eq_mfderiv]
  rfl

private lemma continuous_integral_disk2_of_continuous {g : ℝ → EuclideanDisk2 → ℝ}
    (hg : Continuous (fun p : ℝ × EuclideanDisk2 ↦ g p.1 p.2))
    (hgnn : ∀ p : ℝ × EuclideanDisk2, 0 ≤ g p.1 p.2) :
    Continuous (fun t : ℝ ↦ ∫ x : EuclideanDisk2, g t x ∂disk2Measure) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcomp : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ (Set.univ : Set EuclideanDisk2)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨p₀, -, hp₀⟩ := hcomp.exists_isMaxOn
    ⟨(t₀, ⟨0, mem_closedBall_zero_iff.mpr (by norm_num)⟩),
      ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩⟩
    hg.continuousOn
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const (F := g) (l := 𝓝 t₀) ?_ ?_ ?_
  · exact Eventually.of_forall fun t ↦
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ⟨g p₀.1 p₀.2, ?_⟩
    filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (hgnn (t, x))]
    exact hp₀ ⟨ht, Set.mem_univ x⟩
  · exact Eventually.of_forall fun x ↦
      (hg.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

private lemma continuous_sliceL2Norm {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) : Continuous P.sliceL2Norm := by
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure) :=
    continuous_integral_disk2_of_continuous ((P.continuous_vel.norm).pow 2)
      fun _ ↦ sq_nonneg _
  change Continuous (fun t ↦ (∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure) ^ (1 / 2 : ℝ))
  exact hint_cont.rpow_const fun _ ↦ Or.inr (by norm_num)

private lemma length_nonneg {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) : 0 ≤ P.length := by
  dsimp [length]
  refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
  dsimp [sliceL2Norm]
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _

private def refl (φ : areaPreservingDiskSubgroup) : AreaPreservingDiskPath φ φ where
  γ _ := φ
  map_zero := rfl
  map_one := rfl
  smooth := (φ : Disk2Diff).contMDiff.comp contMDiff_snd
  smooth_symm := (φ : Disk2Diff).symm.contMDiff.comp contMDiff_snd

private lemma length_refl (φ : areaPreservingDiskSubgroup) : (refl φ).length = 0 := by
  have hvel : ∀ t x, (refl φ).vel t x = 0 := fun t x ↦ by
    dsimp [vel, evalVec, refl]
    simp
  dsimp [length, sliceL2Norm]
  simp [hvel]

private def rev {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) : AreaPreservingDiskPath φ₁ φ₀ where
  γ t := P.γ (1 - t)
  map_zero := by simpa using P.map_one
  map_one := by simpa using P.map_zero
  smooth :=
    P.smooth.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd)
  smooth_symm :=
    P.smooth_symm.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd)

private lemma length_rev {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) : (rev P).length = P.length := by
  have hvel : ∀ t x, (rev P).vel t x = -P.vel (1 - t) x := fun t x ↦ by
    have hfd : HasFDerivAt (fun s ↦ P.evalVec (1 - s) x)
        ((fderiv ℝ (fun s ↦ P.evalVec s x) (1 - t)).comp (-ContinuousLinearMap.id ℝ ℝ)) t :=
      (P.hasFDerivAt_evalVec (1 - t) x).comp t ((hasFDerivAt_id t).const_sub 1)
    change fderiv ℝ (fun s ↦ P.evalVec (1 - s) x) t (1 : ℝ) =
      -(fderiv ℝ (fun s ↦ P.evalVec s x) (1 - t) (1 : ℝ))
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      map_neg]
  have hslice : ∀ t, (rev P).sliceL2Norm t = P.sliceL2Norm (1 - t) := fun t ↦ by
    dsimp [sliceL2Norm]
    simp_rw [hvel, norm_neg]
  dsimp [length]
  simp_rw [hslice]
  rw [intervalIntegral.integral_comp_sub_left (f := P.sliceL2Norm) (1 : ℝ) (a := 0) (b := 1),
    sub_self, sub_zero]

private lemma contMDiff_smoothTransition_affine (a b : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanDisk2 ↦ Real.smoothTransition (a * p.1 + b)) :=
  ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).contMDiff).comp contMDiff_fst

private noncomputable def concat {φ₁ φ₂ φ₃ : areaPreservingDiskSubgroup}
    (P₁₂ : AreaPreservingDiskPath φ₁ φ₂) (P₂₃ : AreaPreservingDiskPath φ₂ φ₃) :
    AreaPreservingDiskPath φ₁ φ₃ :=
  let θ₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t + 0)
  let θ₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t + (-2))
  { γ := fun t ↦ (P₂₃.γ (θ₂ t) * φ₂⁻¹) * P₁₂.γ (θ₁ t)
    map_zero := by
      have h1 : θ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h2 : θ₂ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp [h1, h2, P₁₂.map_zero, P₂₃.map_zero]
    map_one := by
      have h1 : θ₁ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have h2 : θ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      simp [h1, h2, P₁₂.map_one, P₂₃.map_one]
    smooth := by
      have hθ₁ := contMDiff_smoothTransition_affine 3 0
      have hθ₂ := contMDiff_smoothTransition_affine 3 (-2)
      have hp1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          (fun p : ℝ × EuclideanDisk2 ↦ (P₁₂.γ (θ₁ p.1) : Disk2Diff) p.2) :=
        P₁₂.smooth.comp (hθ₁.prodMk contMDiff_snd)
      have hp2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          (fun p : ℝ × EuclideanDisk2 ↦
            (P₂₃.γ (θ₂ p.1) : Disk2Diff)
              (((φ₂⁻¹ : areaPreservingDiskSubgroup) : Disk2Diff)
                ((P₁₂.γ (θ₁ p.1) : Disk2Diff) p.2))) :=
        P₂₃.smooth.comp (hθ₂.prodMk ((φ₂⁻¹ : areaPreservingDiskSubgroup).1.contMDiff.comp hp1))
      simpa [Subgroup.coe_mul, Diffeomorph.mul_apply] using hp2
    smooth_symm := by
      have hθ₁ := contMDiff_smoothTransition_affine 3 0
      have hθ₂ := contMDiff_smoothTransition_affine 3 (-2)
      have hp2s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          (fun p : ℝ × EuclideanDisk2 ↦ ((P₂₃.γ (θ₂ p.1) : Disk2Diff).symm) p.2) :=
        P₂₃.smooth_symm.comp (hθ₂.prodMk contMDiff_snd)
      have hmid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          (fun p : ℝ × EuclideanDisk2 ↦
            (φ₂ : Disk2Diff) (((P₂₃.γ (θ₂ p.1) : Disk2Diff).symm) p.2)) :=
        (φ₂ : Disk2Diff).contMDiff.comp hp2s
      have hfin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          (fun p : ℝ × EuclideanDisk2 ↦
            ((P₁₂.γ (θ₁ p.1) : Disk2Diff).symm)
              ((φ₂ : Disk2Diff) (((P₂₃.γ (θ₂ p.1) : Disk2Diff).symm) p.2))) :=
        P₁₂.smooth_symm.comp (hθ₁.prodMk hmid)
      refine hfin.congr fun p ↦ ?_
      change (((P₂₃.γ (θ₂ p.1) * φ₂⁻¹) * P₁₂.γ (θ₁ p.1) : Disk2Diff).symm) p.2 = _
      rfl }

private lemma length_concat {φ₁ φ₂ φ₃ : areaPreservingDiskSubgroup}
    (P₁₂ : AreaPreservingDiskPath φ₁ φ₂) (P₂₃ : AreaPreservingDiskPath φ₂ φ₃) :
    (concat P₁₂ P₂₃).length = P₁₂.length + P₂₃.length := by
  let θ₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t + 0)
  let θ₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t + (-2))
  have hθ₁_diff : Differentiable ℝ θ₁ :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) |>.comp
      ((differentiable_id.const_mul 3).add_const 0)
  have hθ₂_diff : Differentiable ℝ θ₂ :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) |>.comp
      ((differentiable_id.const_mul 3).add_const (-2))
  have hθ₁_nonneg : ∀ t, 0 ≤ deriv θ₁ t :=
    fun _ ↦ (Real.smoothTransition.monotone.comp fun _ _ h ↦ by linarith).deriv_nonneg
  have hθ₂_nonneg : ∀ t, 0 ≤ deriv θ₂ t :=
    fun _ ↦ (Real.smoothTransition.monotone.comp fun _ _ h ↦ by linarith).deriv_nonneg
  have hleft_eq : ∀ t < (2 / 3 : ℝ), (concat P₁₂ P₂₃).sliceL2Norm t =
      P₁₂.sliceL2Norm (θ₁ t) * deriv θ₁ t := by
    intro t ht
    have hvel_eq : ∀ x : EuclideanDisk2,
        (concat P₁₂ P₂₃).vel t x = deriv θ₁ t • P₁₂.vel (θ₁ t) x := by
      intro x
      have hev : (fun s ↦ (concat P₁₂ P₂₃).evalVec s x) =ᶠ[𝓝 t]
          fun s ↦ P₁₂.evalVec (θ₁ s) x := by
        filter_upwards [gt_mem_nhds ht] with s hs
        have h20 : θ₂ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        change ((((P₂₃.γ (θ₂ s) * φ₂⁻¹) * P₁₂.γ (θ₁ s) : Disk2Diff) x :
            EuclideanSpace ℝ (Fin 2))) =
          ((P₁₂.γ (θ₁ s) : Disk2Diff) x : EuclideanSpace ℝ (Fin 2))
        simp [h20, P₂₃.map_zero]
      have hfd : HasFDerivAt (fun s ↦ P₁₂.evalVec (θ₁ s) x)
          ((fderiv ℝ (fun s ↦ P₁₂.evalVec s x) (θ₁ t)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv θ₁ t))) t :=
        (P₁₂.hasFDerivAt_evalVec (θ₁ t) x).comp t (hθ₁_diff t).hasDerivAt.hasFDerivAt
      change fderiv ℝ (fun s ↦ (concat P₁₂ P₂₃).evalVec s x) t (1 : ℝ) =
        deriv θ₁ t • fderiv ℝ (fun s ↦ P₁₂.evalVec s x) (θ₁ t) (1 : ℝ)
      rw [hev.fderiv_eq, hfd.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply,
        show (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • deriv θ₁ t = deriv θ₁ t • (1 : ℝ) by simp, map_smul]
    dsimp [sliceL2Norm]
    simp_rw [hvel_eq, norm_smul, Real.norm_of_nonneg (hθ₁_nonneg t), mul_pow, integral_const_mul]
    rw [Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
      show ((deriv θ₁ t ^ 2) ^ (1 / 2 : ℝ)) = deriv θ₁ t by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hθ₁_nonneg t)],
      mul_comm]
  have hright_eq : ∀ t > (1 / 3 : ℝ), (concat P₁₂ P₂₃).sliceL2Norm t =
      P₂₃.sliceL2Norm (θ₂ t) * deriv θ₂ t := by
    intro t ht
    have hvel_eq : ∀ x : EuclideanDisk2,
        (concat P₁₂ P₂₃).vel t x = deriv θ₂ t • P₂₃.vel (θ₂ t) x := by
      intro x
      have hev : (fun s ↦ (concat P₁₂ P₂₃).evalVec s x) =ᶠ[𝓝 t]
          fun s ↦ P₂₃.evalVec (θ₂ s) x := by
        filter_upwards [lt_mem_nhds ht] with s hs
        have h11 : θ₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        change ((((P₂₃.γ (θ₂ s) * φ₂⁻¹) * P₁₂.γ (θ₁ s) : Disk2Diff) x :
            EuclideanSpace ℝ (Fin 2))) =
          ((P₂₃.γ (θ₂ s) : Disk2Diff) x : EuclideanSpace ℝ (Fin 2))
        simp [h11, P₁₂.map_one]
      have hfd : HasFDerivAt (fun s ↦ P₂₃.evalVec (θ₂ s) x)
          ((fderiv ℝ (fun s ↦ P₂₃.evalVec s x) (θ₂ t)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv θ₂ t))) t :=
        (P₂₃.hasFDerivAt_evalVec (θ₂ t) x).comp t (hθ₂_diff t).hasDerivAt.hasFDerivAt
      change fderiv ℝ (fun s ↦ (concat P₁₂ P₂₃).evalVec s x) t (1 : ℝ) =
        deriv θ₂ t • fderiv ℝ (fun s ↦ P₂₃.evalVec s x) (θ₂ t) (1 : ℝ)
      rw [hev.fderiv_eq, hfd.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply,
        show (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • deriv θ₂ t = deriv θ₂ t • (1 : ℝ) by simp, map_smul]
    dsimp [sliceL2Norm]
    simp_rw [hvel_eq, norm_smul, Real.norm_of_nonneg (hθ₂_nonneg t), mul_pow, integral_const_mul]
    rw [Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
      show ((deriv θ₂ t ^ 2) ^ (1 / 2 : ℝ)) = deriv θ₂ t by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hθ₂_nonneg t)],
      mul_comm]
  have hcont := (concat P₁₂ P₂₃).continuous_sliceL2Norm
  have hsplit : (concat P₁₂ P₂₃).length =
      (∫ t in (0 : ℝ)..(1 / 2), (concat P₁₂ P₂₃).sliceL2Norm t) +
        (∫ t in (1 / 2 : ℝ)..1, (concat P₁₂ P₂₃).sliceL2Norm t) := by
    dsimp [length]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hL : (∫ t in (0 : ℝ)..(1 / 2), (concat P₁₂ P₂₃).sliceL2Norm t) = P₁₂.length := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), (concat P₁₂ P₂₃).sliceL2Norm t) =
        ∫ t in (0 : ℝ)..(1 / 2), P₁₂.sliceL2Norm (θ₁ t) * deriv θ₁ t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hleft_eq t (by linarith [ht.2])
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := θ₁)
      (f' := deriv θ₁) (g := P₁₂.sliceL2Norm) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      hθ₁_diff.continuous.continuousOn (fun x _ ↦ (hθ₁_diff x).hasDerivAt)
      (fun x _ ↦ hθ₁_nonneg x)
    have h0 : θ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h1 : θ₁ (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    change (∫ x in (0 : ℝ)..(1 / 2), (P₁₂.sliceL2Norm ∘ θ₁) x * deriv θ₁ x) = P₁₂.length
    rw [hsub, h0, h1]
    rfl
  have hR : (∫ t in (1 / 2 : ℝ)..1, (concat P₁₂ P₂₃).sliceL2Norm t) = P₂₃.length := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..1, (concat P₁₂ P₂₃).sliceL2Norm t) =
        ∫ t in (1 / 2 : ℝ)..1, P₂₃.sliceL2Norm (θ₂ t) * deriv θ₂ t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hright_eq t (by linarith [ht.1])
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := θ₂)
      (f' := deriv θ₂) (g := P₂₃.sliceL2Norm) (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
      hθ₂_diff.continuous.continuousOn (fun x _ ↦ (hθ₂_diff x).hasDerivAt)
      (fun x _ ↦ hθ₂_nonneg x)
    have h0 : θ₂ (1 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h1 : θ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    change (∫ x in (1 / 2 : ℝ)..1, (P₂₃.sliceL2Norm ∘ θ₂) x * deriv θ₂ x) = P₂₃.length
    rw [hsub, h0, h1]
    rfl
  rw [hsplit, hL, hR]

private lemma l1_sub_le_sqrt_area_mul_length {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) :
    ∫ x : EuclideanDisk2, ‖(φ₁.1 x : EuclideanSpace ℝ (Fin 2)) -
        (φ₀.1 x : EuclideanSpace ℝ (Fin 2))‖ ∂disk2Measure ≤
      Real.sqrt (disk2Measure.real Set.univ) * P.length := by
  let μ := disk2Measure.real Set.univ
  have hμ : 0 < μ := disk2Measure_real_univ_pos
  have hftc : ∀ x : EuclideanDisk2,
      (φ₁.1 x : EuclideanSpace ℝ (Fin 2)) - (φ₀.1 x : EuclideanSpace ℝ (Fin 2)) =
        ∫ t in (0 : ℝ)..1, P.vel t x := by
    intro x
    have hcont : Continuous (fun t ↦ P.vel t x) :=
      P.continuous_vel.comp (continuous_id.prodMk continuous_const)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ P.evalVec s x) (f' := fun s ↦ P.vel s x)
      (fun s _ ↦ P.hasDerivAt_evalVec s x) (hcont.intervalIntegrable 0 1)
    simpa [evalVec, P.map_zero, P.map_one] using hi.symm
  have hpt : ∀ x : EuclideanDisk2,
      ‖(φ₁.1 x : EuclideanSpace ℝ (Fin 2)) - (φ₀.1 x : EuclideanSpace ℝ (Fin 2))‖ ≤
        ∫ t in (0 : ℝ)..1, ‖P.vel t x‖ := by
    intro x
    rw [hftc x]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hlhs_int : Integrable (fun x : EuclideanDisk2 ↦
      ‖(φ₁.1 x : EuclideanSpace ℝ (Fin 2)) - (φ₀.1 x : EuclideanSpace ℝ (Fin 2))‖) disk2Measure :=
    (Continuous.norm ((continuous_subtype_val.comp φ₁.1.continuous).sub
      (continuous_subtype_val.comp φ₀.1.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs_prod : Integrable (Function.uncurry fun t (x : EuclideanDisk2) ↦ ‖P.vel t x‖)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod disk2Measure) := by
    have hcont_n : Continuous (fun p : ℝ × EuclideanDisk2 ↦ ‖P.vel p.1 p.2‖) :=
      P.continuous_vel.norm
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set EuclideanDisk2)) :=
      isCompact_Icc.prod isCompact_univ
    have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set EuclideanDisk2) ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set EuclideanDisk2) :=
      Set.prod_mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self) Subset.rfl
    have hon :=
      (hcont_n.continuousOn.integrableOn_compact hcomp (μ := volume.prod disk2Measure)).mono_set
        hsub
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hon
  have hrhs_int : Integrable (fun x : EuclideanDisk2 ↦ ∫ t in (0 : ℝ)..1, ‖P.vel t x‖)
      disk2Measure := by
    simpa [intervalIntegral.integral_of_le zero_le_one, Set.uIoc_of_le zero_le_one] using
      hrhs_prod.integral_prod_right
  have hstep1 :
      ∫ x : EuclideanDisk2, ‖(φ₁.1 x : EuclideanSpace ℝ (Fin 2)) -
          (φ₀.1 x : EuclideanSpace ℝ (Fin 2))‖ ∂disk2Measure ≤
        ∫ x : EuclideanDisk2, (∫ t in (0 : ℝ)..1, ‖P.vel t x‖) ∂disk2Measure :=
    integral_mono hlhs_int hrhs_int hpt
  have hfub :
      ∫ x : EuclideanDisk2, (∫ t in (0 : ℝ)..1, ‖P.vel t x‖) ∂disk2Measure =
        ∫ t in (0 : ℝ)..1, ∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure :=
    (MeasureTheory.intervalIntegral_integral_swap hrhs_prod).symm
  have hcs : ∀ t : ℝ,
      ∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure ≤ Real.sqrt μ * P.sliceL2Norm t := by
    intro t
    have hv1 : Integrable (fun x : EuclideanDisk2 ↦ ‖P.vel t x‖) disk2Measure :=
      ((P.continuous_vel.norm).comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hv2 : Integrable (fun x : EuclideanDisk2 ↦ ‖P.vel t x‖ ^ 2) disk2Measure :=
      (((P.continuous_vel.norm).pow 2).comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let m : ℝ := (∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) / μ
    have hquad_nn : 0 ≤ ∫ x : EuclideanDisk2, (‖P.vel t x‖ - m) ^ 2 ∂disk2Measure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun x : EuclideanDisk2 ↦ (‖P.vel t x‖ - m) ^ 2) =
        fun x : EuclideanDisk2 ↦ (‖P.vel t x‖ ^ 2 + (-2 * m) * ‖P.vel t x‖) + m ^ 2 := by
      ext x; ring
    have hint_lin :
        ∫ x : EuclideanDisk2, (‖P.vel t x‖ - m) ^ 2 ∂disk2Measure =
          (∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure) +
          (-2 * m) * (∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) + m ^ 2 * μ := by
      rw [hexpand, integral_add (f := fun x ↦ ‖P.vel t x‖ ^ 2 + (-2 * m) * ‖P.vel t x‖)
          (g := fun _ ↦ m ^ 2) (hv2.add (hv1.const_mul (-2 * m))) (integrable_const _),
        integral_add (f := fun x ↦ ‖P.vel t x‖ ^ 2)
          (g := fun x ↦ (-2 * m) * ‖P.vel t x‖) hv2 (hv1.const_mul (-2 * m)),
        integral_const_mul, integral_const, smul_eq_mul,
        mul_comm (disk2Measure.real Set.univ) (m ^ 2)]
    have hsq_le : (∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) ^ 2 ≤
        μ * ∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure := by
      have hdiv_nn : 0 ≤ (∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure) -
          (∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) ^ 2 / μ := by
        have hid : (∫ x : EuclideanDisk2, ‖P.vel t x‖ ^ 2 ∂disk2Measure) -
            (∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) ^ 2 / μ =
            ∫ x : EuclideanDisk2, (‖P.vel t x‖ - m) ^ 2 ∂disk2Measure := by
          rw [hint_lin]
          dsimp [m]
          field_simp [hμ.ne']
          ring
        linarith
      rw [sub_nonneg, div_le_iff₀ hμ] at hdiv_nn
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), Real.sqrt_mul hμ.le] at hsqrt
    dsimp [sliceL2Norm]
    rwa [← Real.sqrt_eq_rpow]
  have hcs_cont : Continuous (fun t : ℝ ↦ ∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) :=
    continuous_integral_disk2_of_continuous P.continuous_vel.norm fun _ ↦ norm_nonneg _
  have hstep2 :
      (∫ t in (0 : ℝ)..1, ∫ x : EuclideanDisk2, ‖P.vel t x‖ ∂disk2Measure) ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt μ * P.sliceL2Norm t :=
    intervalIntegral.integral_mono_on zero_le_one (hcs_cont.intervalIntegrable 0 1)
      ((P.continuous_sliceL2Norm.const_mul _).intervalIntegrable 0 1) fun t _ ↦ hcs t
  rw [intervalIntegral.integral_const_mul] at hstep2
  dsimp [length]
  exact hstep1.trans (hfub ▸ hstep2)

private lemma nonempty_refl_path (φ : areaPreservingDiskSubgroup) :
    Nonempty (AreaPreservingDiskPath φ φ) :=
  ⟨refl φ⟩

private lemma exists_refl_length_zero (φ : areaPreservingDiskSubgroup) :
    ∃ P : AreaPreservingDiskPath φ φ, P.length = 0 :=
  ⟨refl φ, length_refl φ⟩

private lemma exists_rev_length {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) :
    ∃ Q : AreaPreservingDiskPath φ₁ φ₀, Q.length = P.length :=
  ⟨rev P, length_rev P⟩

private lemma exists_concat_length {φ₁ φ₂ φ₃ : areaPreservingDiskSubgroup}
    (P₁₂ : AreaPreservingDiskPath φ₁ φ₂) (P₂₃ : AreaPreservingDiskPath φ₂ φ₃) :
    ∃ Q : AreaPreservingDiskPath φ₁ φ₃, Q.length = P₁₂.length + P₂₃.length :=
  ⟨concat P₁₂ P₂₃, length_concat P₁₂ P₂₃⟩

end AreaPreservingDiskPath

end

public section

open Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Topology EuclideanSpace

/-- Identity-component subgroup `Diff_{area, 0}(D²)` of smooth area-preserving diffeomorphisms
of the closed unit $2$-disk connected to `1` by a smooth area-preserving path. -/
noncomputable def areaPreservingDiskIdComp : Subgroup areaPreservingDiskSubgroup where
  carrier := { φ : areaPreservingDiskSubgroup | Nonempty (AreaPreservingDiskPath 1 φ) }
  one_mem' := AreaPreservingDiskPath.nonempty_refl_path 1
  mul_mem' {φ ψ} hφ hψ := by
    rcases hφ with ⟨Pφ⟩
    rcases hψ with ⟨Pψ⟩
    exact ⟨{
      γ := fun t ↦ Pφ.γ t * Pψ.γ t
      map_zero := by simp [Pφ.map_zero, Pψ.map_zero]
      map_one := by simp [Pφ.map_one, Pψ.map_one]
      smooth := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
            (fun p : ℝ × EuclideanDisk2 ↦ (Pφ.γ p.1 : Disk2Diff) ((Pψ.γ p.1 : Disk2Diff) p.2)) :=
          Pφ.smooth.comp (contMDiff_fst.prodMk Pψ.smooth)
        simpa [Subgroup.coe_mul, Diffeomorph.mul_apply] using h1
      smooth_symm := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
            (fun p : ℝ × EuclideanDisk2 ↦
              ((Pψ.γ p.1 : Disk2Diff).symm) (((Pφ.γ p.1 : Disk2Diff).symm) p.2)) :=
          Pψ.smooth_symm.comp (contMDiff_fst.prodMk Pφ.smooth_symm)
        refine h1.congr fun p ↦ ?_
        change ((Pφ.γ p.1 * Pψ.γ p.1 : Disk2Diff).symm) p.2 = _
        rfl }⟩
  inv_mem' {φ} hφ := by
    rcases hφ with ⟨Pφ⟩
    exact ⟨{
      γ := fun t ↦ (Pφ.γ t)⁻¹
      map_zero := by simp [Pφ.map_zero]
      map_one := by simp [Pφ.map_one]
      smooth := by simpa [Subgroup.coe_inv, Diffeomorph.inv_def] using Pφ.smooth_symm
      smooth_symm := by
        refine Pφ.smooth.congr fun p ↦ ?_
        change (((Pφ.γ p.1)⁻¹ : Disk2Diff).symm) p.2 = (Pφ.γ p.1 : Disk2Diff) p.2
        rfl }⟩

/-- Group `AreaPreservingDiskDiff` of smooth area-preserving diffeomorphisms of the closed unit
$2$-disk (`main.tex:283`). -/
abbrev AreaPreservingDiskDiff : Type := areaPreservingDiskIdComp

private noncomputable def rightMulPath {φ₀ φ₁ : areaPreservingDiskSubgroup}
    (P : AreaPreservingDiskPath φ₀ φ₁) (ψ : areaPreservingDiskSubgroup) :
    AreaPreservingDiskPath (φ₀ * ψ) (φ₁ * ψ) where
  γ t := P.γ t * ψ
  map_zero := by rw [P.map_zero]
  map_one := by rw [P.map_one]
  smooth := by
    have h1 := P.smooth.comp (contMDiff_fst.prodMk ((ψ : Disk2Diff).contMDiff.comp contMDiff_snd))
    simpa [Subgroup.coe_mul, Diffeomorph.mul_apply, Function.comp_def] using h1
  smooth_symm := by
    have h1 := (ψ : Disk2Diff).symm.contMDiff.comp P.smooth_symm
    refine h1.congr fun p ↦ ?_
    change ((P.γ p.1 * ψ : Disk2Diff).symm) p.2 = _
    rfl

private lemma nonempty_areaPreservingDiskPath (φ₀ φ₁ : AreaPreservingDiskDiff) :
    Nonempty (AreaPreservingDiskPath φ₀.1 φ₁.1) := by
  have hmem : φ₁.1 * φ₀.1⁻¹ ∈ areaPreservingDiskIdComp :=
    areaPreservingDiskIdComp.mul_mem φ₁.2 (areaPreservingDiskIdComp.inv_mem φ₀.2)
  rcases hmem with ⟨P⟩
  have hP := rightMulPath P φ₀.1
  rw [one_mul, inv_mul_cancel_right] at hP
  exact ⟨hP⟩

/-- Intrinsic right-invariant $L^2$ path-length metric on `AreaPreservingDiskDiff`
(`main.tex:283`). -/
@[expose] noncomputable def areaPreservingL2Dist (φ₀ φ₁ : AreaPreservingDiskDiff) : ℝ :=
  sInf { P.length | P : AreaPreservingDiskPath φ₀.1 φ₁.1 }

/-- Definitional unfolding of `areaPreservingL2Dist`. -/
theorem areaPreservingL2Dist_def (φ₀ φ₁ : AreaPreservingDiskDiff) :
    areaPreservingL2Dist φ₀ φ₁ = sInf { P.length | P : AreaPreservingDiskPath φ₀.1 φ₁.1 } := rfl

private lemma bddBelow_areaPreservingL2Dist (φ₀ φ₁ : AreaPreservingDiskDiff) :
    BddBelow { P.length | P : AreaPreservingDiskPath φ₀.1 φ₁.1 } :=
  ⟨0, by rintro _ ⟨P, rfl⟩; exact P.length_nonneg⟩

private lemma nonempty_lengthSet (φ₀ φ₁ : AreaPreservingDiskDiff) :
    { P.length | P : AreaPreservingDiskPath φ₀.1 φ₁.1 }.Nonempty := by
  obtain ⟨P⟩ := nonempty_areaPreservingDiskPath φ₀ φ₁
  exact ⟨P.length, P, rfl⟩

private lemma sInf_le_sInf_add_sInf {A B C : Set ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbC : BddBelow C)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ C, c ≤ a + b) :
    sInf C ≤ sInf A + sInf B := by
  have h1 : ∀ b ∈ B, sInf C - b ≤ sInf A := fun b hb ↦
    le_csInf hA fun a ha ↦ by
      obtain ⟨c, hc, hcab⟩ := h a ha b hb
      linarith [csInf_le hbC hc]
  rw [← sub_le_iff_le_add']
  refine le_csInf hB fun b hb ↦ ?_
  linarith [h1 b hb]

private lemma le_mul_csInf_of_forall {c r : ℝ} {A : Set ℝ}
    (hc : 0 ≤ c) (hA : A.Nonempty) (h : ∀ a ∈ A, r ≤ c * a) :
    r ≤ c * sInf A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨a, ha⟩ := hA
    simpa using h a ha
  · have hdiv : r / c ≤ sInf A :=
      le_csInf hA fun a ha ↦ (div_le_iff₀ hc_pos).mpr (by linarith [h a ha])
    have hmul := mul_le_mul_of_nonneg_left hdiv hc
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul

/-- Canonical `MetricSpace` instance on `AreaPreservingDiskDiff` equipped with the intrinsic $L^2$
path-length distance. -/
noncomputable instance instMetricSpaceAreaPreservingDiskDiff :
    MetricSpace AreaPreservingDiskDiff where
  dist := areaPreservingL2Dist
  dist_self φ := by
    apply le_antisymm
    · obtain ⟨P, hP⟩ := AreaPreservingDiskPath.exists_refl_length_zero φ.1
      have hmem : P.length ∈ { Q.length | Q : AreaPreservingDiskPath φ.1 φ.1 } := ⟨P, rfl⟩
      exact (csInf_le (bddBelow_areaPreservingL2Dist φ φ) hmem).trans_eq hP
    · refine le_csInf (nonempty_lengthSet φ φ) ?_
      rintro _ ⟨P, rfl⟩
      exact P.length_nonneg
  dist_comm φ ψ := by
    apply le_antisymm
    · refine le_csInf (nonempty_lengthSet ψ φ) ?_
      rintro _ ⟨P, rfl⟩
      obtain ⟨Q, hQ⟩ := AreaPreservingDiskPath.exists_rev_length P
      have hmem : Q.length ∈ { R.length | R : AreaPreservingDiskPath φ.1 ψ.1 } := ⟨Q, rfl⟩
      rw [← hQ]
      exact csInf_le (bddBelow_areaPreservingL2Dist φ ψ) hmem
    · refine le_csInf (nonempty_lengthSet φ ψ) ?_
      rintro _ ⟨P, rfl⟩
      obtain ⟨Q, hQ⟩ := AreaPreservingDiskPath.exists_rev_length P
      have hmem : Q.length ∈ { R.length | R : AreaPreservingDiskPath ψ.1 φ.1 } := ⟨Q, rfl⟩
      rw [← hQ]
      exact csInf_le (bddBelow_areaPreservingL2Dist ψ φ) hmem
  dist_triangle φ χ ψ := by
    refine sInf_le_sInf_add_sInf (nonempty_lengthSet φ χ) (nonempty_lengthSet χ ψ)
      (bddBelow_areaPreservingL2Dist φ ψ) ?_
    rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩
    obtain ⟨Q, hQ⟩ := AreaPreservingDiskPath.exists_concat_length P₁ P₂
    have hmem : Q.length ∈ { R.length | R : AreaPreservingDiskPath φ.1 ψ.1 } := ⟨Q, rfl⟩
    exact ⟨Q.length, hmem, hQ.le⟩
  eq_of_dist_eq_zero {φ₀ φ₁} h0 := by
    have hμ_pos : 0 < Real.sqrt (disk2Measure.real Set.univ) :=
      Real.sqrt_pos.mpr disk2Measure_real_univ_pos
    have hl1_le : ∫ x : EuclideanDisk2, ‖(φ₁.1.1 x : EuclideanSpace ℝ (Fin 2)) -
        (φ₀.1.1 x : EuclideanSpace ℝ (Fin 2))‖ ∂disk2Measure ≤ 0 := by
      have hle : ∫ x : EuclideanDisk2, ‖(φ₁.1.1 x : EuclideanSpace ℝ (Fin 2)) -
          (φ₀.1.1 x : EuclideanSpace ℝ (Fin 2))‖ ∂disk2Measure ≤
          Real.sqrt (disk2Measure.real Set.univ) * areaPreservingL2Dist φ₀ φ₁ := by
        refine le_mul_csInf_of_forall hμ_pos.le (nonempty_lengthSet φ₀ φ₁) ?_
        rintro _ ⟨P, rfl⟩
        exact P.l1_sub_le_sqrt_area_mul_length
      rwa [h0, mul_zero] at hle
    have hl1_zero : ∫ x : EuclideanDisk2, ‖(φ₁.1.1 x : EuclideanSpace ℝ (Fin 2)) -
        (φ₀.1.1 x : EuclideanSpace ℝ (Fin 2))‖ ∂disk2Measure = 0 :=
      le_antisymm hl1_le (integral_nonneg fun _ ↦ norm_nonneg _)
    by_contra hne
    have hex : ∃ x : EuclideanDisk2, φ₁.1.1 x ≠ φ₀.1.1 x := by
      by_contra hall
      push Not at hall
      exact hne (Subtype.ext (Subtype.ext (Diffeomorph.ext fun x ↦ (hall x).symm)))
    obtain ⟨x₀, hx₀⟩ := hex
    let f : EuclideanDisk2 → ℝ := fun x ↦
      ‖(φ₁.1.1 x : EuclideanSpace ℝ (Fin 2)) - (φ₀.1.1 x : EuclideanSpace ℝ (Fin 2))‖
    have hf_cont : Continuous f :=
      ((continuous_subtype_val.comp φ₁.1.1.continuous).sub
        (continuous_subtype_val.comp φ₀.1.1.continuous)).norm
    have hf0 : 0 < f x₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hx₀))
    have hU_nhds : {x : EuclideanDisk2 | f x₀ / 2 < f x} ∈ 𝓝 x₀ :=
      hf_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hf0))
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨r, hr_pos, hr_sub⟩ := hU_nhds
    let t : ℝ := max (1 / 2) (1 - r / 2)
    have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_nn : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
    let y₀Vec : EuclideanSpace ℝ (Fin 2) := t • (x₀ : EuclideanSpace ℝ (Fin 2))
    have hy₀_norm : ‖y₀Vec‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_nn]
      calc t * ‖(x₀ : EuclideanSpace ℝ (Fin 2))‖ ≤ t * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x₀.2) ht_nn
        _ = t := mul_one t
        _ < 1 := ht_lt
    have hy₀_mem : y₀Vec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_closedBall_zero_iff.mpr hy₀_norm.le
    let y₀ : EuclideanDisk2 := ⟨y₀Vec, hy₀_mem⟩
    have hy₀_dist : dist y₀ x₀ < r := by
      rw [Subtype.dist_eq, dist_eq_norm, show y₀Vec - (x₀ : EuclideanSpace ℝ (Fin 2)) =
          (t - 1) • (x₀ : EuclideanSpace ℝ (Fin 2)) by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ht_lt.le), neg_sub]
      calc (1 - t) * ‖(x₀ : EuclideanSpace ℝ (Fin 2))‖ ≤ (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x₀.2) (sub_nonneg.mpr ht_lt.le)
        _ = 1 - t := mul_one _
        _ ≤ r / 2 := by linarith [le_max_right (1 / 2 : ℝ) (1 - r / 2)]
        _ < r := half_lt_self hr_pos
    have hfy₀ : f x₀ / 2 < f y₀ := hr_sub hy₀_dist
    have hnhds_y : {x : EuclideanDisk2 | f x₀ / 2 < f x} ∈ 𝓝 y₀ :=
      hf_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hfy₀)
    rw [Metric.mem_nhds_iff] at hnhds_y
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds_y
    let s : ℝ := min δ (1 - ‖y₀Vec‖)
    have hs_pos : 0 < s := lt_min hδ_pos (sub_pos.mpr hy₀_norm)
    let S : Set EuclideanDisk2 := Metric.ball y₀ s
    have hS_meas : MeasurableSet S := measurableSet_ball
    have hS_pos : 0 < disk2Measure S := by
      rw [disk2Measure, measurableEmbedding_disk2.comap_apply]
      have himg : Metric.ball y₀Vec s ⊆ Subtype.val '' S := by
        intro z hz
        have hz_norm : ‖z‖ < 1 := by
          have := (mem_ball_iff_norm.mp hz).trans_le (min_le_right δ (1 - ‖y₀Vec‖))
          calc ‖z‖ = ‖(z - y₀Vec) + y₀Vec‖ := by rw [sub_add_cancel]
            _ ≤ ‖z - y₀Vec‖ + ‖y₀Vec‖ := norm_add_le _ _
            _ < (1 - ‖y₀Vec‖) + ‖y₀Vec‖ := by linarith
            _ = 1 := sub_add_cancel _ _
        exact ⟨⟨z, mem_closedBall_zero_iff.mpr hz_norm.le⟩, mem_ball_iff_norm.mp hz, rfl⟩
      exact (Metric.measure_ball_pos volume y₀Vec hs_pos).trans_le (measure_mono himg)
    have hf_int : Integrable f disk2Measure :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlow : (f x₀ / 2) * disk2Measure.real S ≤ ∫ x : EuclideanDisk2, f x ∂disk2Measure := by
      have hset : (f x₀ / 2) * disk2Measure.real S ≤ ∫ x in S, f x ∂disk2Measure := by
        have hconst : ∫ _ in S, (f x₀ / 2) ∂disk2Measure = (f x₀ / 2) * disk2Measure.real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const) hf_int.integrableOn hS_meas fun x hx ↦
          (hδ_sub ((mem_ball.mp hx).trans_le (min_le_left _ _))).le
      exact hset.trans (setIntegral_le_integral hf_int (Eventually.of_forall fun x ↦ norm_nonneg _))
    have hS_real_pos : 0 < disk2Measure.real S := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos hS_pos.ne' (measure_ne_top _ _)
    have hpos_int : 0 < ∫ x : EuclideanDisk2, f x ∂disk2Measure :=
      lt_of_lt_of_le (mul_pos (half_pos hf0) hS_real_pos) hlow
    linarith [hl1_zero]

/-- Characterization of `dist` on `AreaPreservingDiskDiff`. -/
theorem AreaPreservingDiskDiff.dist_eq (φ₀ φ₁ : AreaPreservingDiskDiff) :
    dist φ₀ φ₁ = areaPreservingL2Dist φ₀ φ₁ := rfl

private noncomputable def rot2DLinMap (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
    Real.sin θ * v 0 + Real.cos θ * v 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private lemma rot2DLinMap_comp (θ : ℝ) :
    (rot2DLinMap θ).comp (rot2DLinMap (-θ)) = LinearMap.id := by
  ext v i; fin_cases i <;> simp [rot2DLinMap, Fin.isValue]
  · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
  · linear_combination v 1 * Real.cos_sq_add_sin_sq θ

private noncomputable def rot2DEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv := LinearEquiv.ofLinearMap (rot2DLinMap θ) (rot2DLinMap (-θ))
    (rot2DLinMap_comp θ) (by simpa using rot2DLinMap_comp (-θ))
  norm_map' v := by
    have hsq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have heq : ‖rot2DLinMap θ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hsq, hsq]; simp only [rot2DLinMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.cos_sq_add_sin_sq θ
    change ‖rot2DLinMap θ v‖ = ‖v‖
    nlinarith [norm_nonneg (rot2DLinMap θ v), norm_nonneg v]

private lemma rot2DEquiv_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2DEquiv θ v = WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
      Real.sin θ * v 0 + Real.cos θ * v 1] := rfl

private lemma measurePreserving_rot2DEquiv (α : ℝ) :
    MeasurePreserving ((rot2DEquiv α).unitClosedBallDiffeomorph : Disk2Diff)
      disk2Measure disk2Measure := by
  let d : Disk2Diff := (rot2DEquiv α).unitClosedBallDiffeomorph
  refine ⟨d.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply d.continuous.measurable hs, disk2Measure,
    measurableEmbedding_disk2.comap_apply, measurableEmbedding_disk2.comap_apply]
  have himg : Subtype.val '' (d ⁻¹' s) = rot2DEquiv α ⁻¹' (Subtype.val '' s) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨d x, hx, ?_⟩
      change (d x : EuclideanSpace ℝ (Fin 2)) = rot2DEquiv α x
      dsimp [d]
      rw [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
        LinearIsometry.coe_unitClosedBallMap_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    · rintro ⟨x, hx, hzx⟩
      have hz_norm : ‖z‖ ≤ 1 := by
        have hx1 : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        rw [hzx, LinearIsometryEquiv.norm_map] at hx1
        exact hx1
      refine ⟨⟨z, mem_closedBall_zero_iff.mpr hz_norm⟩, ?_, rfl⟩
      have hdx : d ⟨z, mem_closedBall_zero_iff.mpr hz_norm⟩ = x := by
        ext1
        dsimp [d]
        rw [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
          LinearIsometry.coe_unitClosedBallMap_apply, LinearIsometryEquiv.coe_toLinearIsometry]
        exact hzx.symm
      rwa [Set.mem_preimage, hdx]
  rw [himg, (rot2DEquiv α).measurePreserving.measure_preimage
    (measurableEmbedding_disk2.measurableSet_image.mpr hs).nullMeasurableSet]

private lemma contMDiff_rot2DEquiv (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun p : ℝ × EuclideanDisk2 ↦
        ((rot2DEquiv (c * p.1) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _).unitClosedBallDiffeomorph
          : Disk2Diff) p.2) := by
  rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanDisk2 ↦ Real.cos (c * p.1)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanDisk2 ↦ Real.sin (c * p.1)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
  have hp : ∀ j : Fin 2, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanDisk2 ↦ (p.2 : EuclideanSpace ℝ (Fin 2)) j) :=
    fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff.comp
      ((TauCeti.contMDiff_subtypeVal_closedBall (n := 2) (E := EuclideanSpace ℝ (Fin 2))).comp
        contMDiff_snd)
  have hsum : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : ℝ × EuclideanDisk2 ↦
        (Real.cos (c * p.1) * (p.2 : EuclideanSpace ℝ (Fin 2)) 0 -
            Real.sin (c * p.1) * (p.2 : EuclideanSpace ℝ (Fin 2)) 1) •
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (Real.sin (c * p.1) * (p.2 : EuclideanSpace ℝ (Fin 2)) 0 +
            Real.cos (c * p.1) * (p.2 : EuclideanSpace ℝ (Fin 2)) 1) •
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
    (((hc.mul (hp 0)).sub (hs.mul (hp 1))).smul contMDiff_const).add
      (((hs.mul (hp 0)).add (hc.mul (hp 1))).smul contMDiff_const)
  refine hsum.congr fun p ↦ ?_
  ext i
  change (((rot2DEquiv (c * p.1)).unitClosedBallDiffeomorph : Disk2Diff) p.2 :
    EuclideanSpace ℝ (Fin 2)) i = _
  rw [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
    LinearIsometry.coe_unitClosedBallMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    rot2DEquiv_apply]
  fin_cases i <;> simp

/-- Counterclockwise rotation of `EuclideanDisk2` by angle `θ` as an element of
`AreaPreservingDiskDiff`. -/
noncomputable def areaPreservingDiskRot (θ : ℝ) : AreaPreservingDiskDiff :=
  let φ : areaPreservingDiskSubgroup :=
    ⟨(rot2DEquiv θ).unitClosedBallDiffeomorph, measurePreserving_rot2DEquiv θ⟩
  have hpath : Nonempty (AreaPreservingDiskPath 1 φ) := by
    let rotFamily : ℝ → areaPreservingDiskSubgroup := fun t ↦
      ⟨(rot2DEquiv (t * θ)).unitClosedBallDiffeomorph, measurePreserving_rot2DEquiv (t * θ)⟩
    refine ⟨{
      γ := rotFamily
      map_zero := by
        ext x i
        dsimp only [rotFamily]
        change (((rot2DEquiv (0 * θ)).unitClosedBallDiffeomorph : Disk2Diff) x :
            EuclideanSpace ℝ (Fin 2)) i =
          (x : EuclideanSpace ℝ (Fin 2)) i
        rw [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
          LinearIsometry.coe_unitClosedBallMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
          zero_mul, rot2DEquiv_apply]
        fin_cases i <;> simp [Real.cos_zero, Real.sin_zero]
      map_one := by
        ext x i
        dsimp only [rotFamily, φ]
        change (((rot2DEquiv (1 * θ)).unitClosedBallDiffeomorph : Disk2Diff) x :
            EuclideanSpace ℝ (Fin 2)) i =
          (((rot2DEquiv θ).unitClosedBallDiffeomorph : Disk2Diff) x :
            EuclideanSpace ℝ (Fin 2)) i
        rw [one_mul]
      smooth := by
        refine (contMDiff_rot2DEquiv θ).congr fun p ↦ ?_
        dsimp only [rotFamily]
        rw [mul_comm θ p.1]
      smooth_symm := by
        refine (contMDiff_rot2DEquiv (-θ)).congr fun p ↦ ?_
        ext1
        dsimp only [rotFamily]
        simp only [LinearIsometryEquiv.unitClosedBallDiffeomorph_symm,
          LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
          LinearIsometry.coe_unitClosedBallMap_apply, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [neg_mul, mul_comm p.1 θ]
        rfl }⟩
  ⟨φ, hpath⟩

/-- Pointwise coordinate formula for `areaPreservingDiskRot θ`. -/
theorem coe_areaPreservingDiskRot (θ : ℝ) (x : EuclideanDisk2) :
    ((areaPreservingDiskRot θ).1.1 x : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![Real.cos θ * (x : EuclideanSpace ℝ (Fin 2)) 0 -
        Real.sin θ * (x : EuclideanSpace ℝ (Fin 2)) 1,
        Real.sin θ * (x : EuclideanSpace ℝ (Fin 2)) 0 +
        Real.cos θ * (x : EuclideanSpace ℝ (Fin 2)) 1] := by
  rw [areaPreservingDiskRot]
  dsimp
  rw [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph,
    LinearIsometry.coe_unitClosedBallMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    rot2DEquiv_apply]

/-- Non-vacuous witness showing `AreaPreservingDiskDiff` is nontrivial and contains a diffeomorphism
at strictly positive $L^2$-distance from `1`. -/
theorem areaPreservingDiskDiff_nontrivial :
    Nontrivial AreaPreservingDiskDiff ∧ ∃ φ : AreaPreservingDiskDiff, 0 < dist φ 1 := by
  let φ := areaPreservingDiskRot 1
  have hne : φ ≠ 1 := by
    intro h
    let e₀ : EuclideanDisk2 := ⟨EuclideanSpace.single 0 1,
      mem_closedBall_zero_iff.mpr (by simp [PiLp.norm_single])⟩
    have he := congrArg (fun g : AreaPreservingDiskDiff ↦ (g.1.1 e₀ : EuclideanSpace ℝ (Fin 2)) 0) h
    have hcos : Real.cos 1 < 1 :=
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one).trans_eq Real.cos_zero
    rw [coe_areaPreservingDiskRot] at he
    simp only [Subgroup.coe_one, Diffeomorph.coe_one, id_eq, e₀, PiLp.single_apply,
      Fin.isValue] at he
    norm_num at he
    linarith
  exact ⟨⟨⟨φ, 1, hne⟩⟩, φ, dist_pos.mpr hne⟩

end

end Papers.arxiv_2604_13089
