module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CuspVolume
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Conformal Geometry Formulas and Upper-Half-Space Differential Calculus

Formalizes Section 2 of `arXiv:2604.20343` (`Luo-2026_V2.tex`)
together with the explicit gradient, Laplace–Beltrami, and Riemannian volume identities on the
Poincaré upper half-space model `TauCeti.UpperHalfSpace`.

## Main declarations

* `inner_mgradient_exp_rescale`: conformal inner-product identity `\ref{con0}` for
  `g = e^{2h} g₀`.
* `laplaceBeltrami_exp_rescale`: conformal Laplacian identity `\ref{con1}` for `g = e^{2h} g₀`.
* `uhsBasis`: orthonormal basis of `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` indexed by
  `Fin m ⊕ Unit`.
* `uhsFrame`: pointwise orthonormal frame on `UpperHalfSpace (EuclideanSpace ℝ (Fin m))`.
* `mgradient_upperHalfSpace_comp_coe`, `inner_mgradient_upperHalfSpace_comp_coe`,
  `laplaceBeltrami_upperHalfSpace_comp_coe`: Euclidean-to-hyperbolic differential operator
  identities.
* `laplaceBeltrami_upperHalfSpace_comp_height`: vertical-function Laplace–Beltrami formula.
* Exact coordinate test-function identities for `coordFun`, `logHeightFun`, `arsinhRatioFun`,
  `bartaHeightFun`, and `stripBarrierFun`.
* `riemannianVolume_upperHalfSpace_eq_upperHalfSpaceVolume` and
  `lintegral_riemannianVolume_upperHalfSpace`: coordinate density of the hyperbolic Riemannian
  volume.

## Source correspondence

* `\label{con0}`: `inner_mgradient_exp_rescale`.
* `\label{con1}`: `laplaceBeltrami_exp_rescale`.
* Section 3 test-function calculations (`L169–181`, `L213–246`): coordinate gradient and
  Laplace–Beltrami identities.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold Real Topology

namespace Papers.arxiv_2604_20343

/-! ### Section 1: Conformal Geometry Formulas (`\ref{con0}`, `\ref{con1}`) -/

section ConformalFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Conformal gradient inner-product formula (`\ref{con0}`): for `g = e^{2h} g₀`,
`⟪∇_g F, ∇_g G⟫_g = e^{-2h} ⟪∇_{g₀} F, ∇_{g₀} G⟫_{g₀}`. -/
theorem inner_mgradient_exp_rescale [IsManifold I 1 M]
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) n h) (F G : M → ℝ) (x : M) :
    let f : M → ℝ := fun y ↦ Real.exp (2 * h y)
    let hf : ContMDiff I 𝓘(ℝ) n f :=
      (Real.contDiff_exp.contMDiff.of_le le_top).comp (contMDiff_const.mul hh)
    let hf_pos : ∀ y, 0 < f y := fun _ ↦ Real.exp_pos _
    let g := g₀.rescale f hf hf_pos
    inner ℝ (mgradient I (F ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g x))
      (mgradient I (G ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g x)) =
      Real.exp (-2 * h x) *
        inner ℝ (mgradient I (F ∘ TauCeti.WithMetric.ofWithMetric)
            (TauCeti.WithMetric.toWithMetric g₀ x))
          (mgradient I (G ∘ TauCeti.WithMetric.ofWithMetric)
            (TauCeti.WithMetric.toWithMetric g₀ x)) := by
  intro f hf hf_pos g
  rw [TauCeti.WithMetric.inner_mgradient_rescale (g := g₀) (hf := hf) (hf_pos := hf_pos)]
  simp only [f, ← Real.exp_neg, neg_mul]

private lemma laplaceBeltrami_withMetric_eq [IsManifold I 2 M] (hn : 1 ≤ n)
    (g' : ContMDiffRiemannianMetric I n E (fun y : M ↦ TangentSpace I y))
    {F : M → ℝ} {x : M} (hF : ContMDiffAt I 𝓘(ℝ) 2 F x) :
    (let _ : IsContMDiffRiemannianBundle I 1 E
        (fun y : TauCeti.WithMetric g' ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le hn;
    laplaceBeltrami I (F ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g' x)) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le hn;
    laplaceBeltrami I F x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le hn
  let _ : IsContMDiffRiemannianBundle I 1 E
      (fun y : TauCeti.WithMetric g' ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hiso : TauCeti.IsLocalRiemannianIsometry I I
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → M) := by
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_, fun y v w ↦ ?_⟩
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · exact (TauCeti.WithMetric.inner_def (g := g') y v w).symm
  exact hiso.laplaceBeltrami_comp (x := TauCeti.WithMetric.toWithMetric g' x) hF

private lemma inner_mgradient_withMetric_eq [IsManifold I 1 M]
    (g' : ContMDiffRiemannianMetric I n E (fun y : M ↦ TangentSpace I y))
    {h F : M → ℝ} {x : M} (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (hF : MDifferentiableAt I 𝓘(ℝ) F x) :
    inner ℝ (mgradient I (h ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g' x))
      (mgradient I (F ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g' x)) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
    inner ℝ (mgradient I h x) (mgradient I F x)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  have hiso : TauCeti.IsLocalRiemannianIsometry I I
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → M) := by
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_, fun y v w ↦ ?_⟩
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · exact (TauCeti.WithMetric.inner_def (g := g') y v w).symm
  rw [← hiso.inner_mfderiv (TauCeti.WithMetric.toWithMetric g' x),
    hiso.mfderiv_mgradient_comp hh, hiso.mfderiv_mgradient_comp hF]

/-- Conformal Laplacian formula between `WithMetric (g₀.rescale f ...)` and `WithMetric g₀`. -/
theorem laplaceBeltrami_rescale_withMetric [IsManifold I 2 M]
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (hf_pos : ∀ y, 0 < f y)
    {F : M → ℝ} {x : M} (hF : ContMDiffAt I 𝓘(ℝ) 2 F x) :
    (let _ : IsContMDiffRiemannianBundle I 1 E
        (fun y : TauCeti.WithMetric (g₀.rescale f hf hf_pos) ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le hn;
    laplaceBeltrami I (F ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric (g₀.rescale f hf hf_pos) x)) =
      (f x)⁻¹ *
        ((let _ : IsContMDiffRiemannianBundle I 1 E
            (fun y : TauCeti.WithMetric g₀ ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le hn;
        laplaceBeltrami I (F ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric g₀ x)) +
        ((Module.finrank ℝ E : ℝ) - 2) / (2 * f x) *
          inner ℝ (mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
              (TauCeti.WithMetric.toWithMetric g₀ x))
            (mgradient I (F ∘ TauCeti.WithMetric.ofWithMetric)
              (TauCeti.WithMetric.toWithMetric g₀ x))) := by
  dsimp only
  rw [laplaceBeltrami_withMetric_eq hn (g₀.rescale f hf hf_pos) hF,
    laplaceBeltrami_withMetric_eq hn g₀ hF,
    inner_mgradient_withMetric_eq g₀ (hf.mdifferentiable (one_pos.trans_le hn).ne' x)
      (hF.mdifferentiableAt (by simp))]
  exact g₀.laplaceBeltrami_rescale hn hf hf_pos hF

/-- Conformal Laplace–Beltrami formula (`\ref{con1}`): for `g = e^{2h} g₀` on an
`m`-dimensional manifold,
`Δ_g F = e^{-2h} (Δ_{g₀} F + (m - 2) ⟪∇_{g₀} h, ∇_{g₀} F⟫_{g₀})`. -/
theorem laplaceBeltrami_exp_rescale [IsManifold I 2 M]
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) n h)
    {F : M → ℝ} {x : M} (hF : ContMDiffAt I 𝓘(ℝ) 2 F x) :
    let f : M → ℝ := fun y ↦ Real.exp (2 * h y)
    let hf : ContMDiff I 𝓘(ℝ) n f :=
      (Real.contDiff_exp.contMDiff.of_le le_top).comp (contMDiff_const.mul hh)
    let hf_pos : ∀ y, 0 < f y := fun _ ↦ Real.exp_pos _
    let g := g₀.rescale f hf hf_pos
    (let _ : IsContMDiffRiemannianBundle I 1 E
        (fun y : TauCeti.WithMetric g ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le hn;
    laplaceBeltrami I (F ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g x)) =
      Real.exp (-2 * h x) *
        ((let _ : IsContMDiffRiemannianBundle I 1 E
            (fun y : TauCeti.WithMetric g₀ ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le hn;
        laplaceBeltrami I (F ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric g₀ x)) +
        ((Module.finrank ℝ E : ℝ) - 2) *
          inner ℝ (mgradient I (h ∘ TauCeti.WithMetric.ofWithMetric)
              (TauCeti.WithMetric.toWithMetric g₀ x))
            (mgradient I (F ∘ TauCeti.WithMetric.ofWithMetric)
              (TauCeti.WithMetric.toWithMetric g₀ x))) := by
  intro f hf hf_pos g
  dsimp only
  rw [laplaceBeltrami_rescale_withMetric g₀ hn hf hf_pos hF]
  have hcomp : (f ∘ TauCeti.WithMetric.ofWithMetric) =
      fun y : TauCeti.WithMetric g₀ ↦ Real.exp (2 * (h ∘ TauCeti.WithMetric.ofWithMetric) y) := rfl
  have h2h : MDifferentiableAt I 𝓘(ℝ)
      (fun y : TauCeti.WithMetric g₀ ↦ 2 * (h ∘ TauCeti.WithMetric.ofWithMetric) y)
      (TauCeti.WithMetric.toWithMetric g₀ x) := by
    have hh' : MDifferentiableAt I 𝓘(ℝ) h x := hh.mdifferentiable (one_pos.trans_le hn).ne' x
    exact mdifferentiableAt_const.mul
      (TauCeti.WithMetric.mdifferentiableAt_comp_ofWithMetric_iff.mpr hh')
  have hdf : mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g₀ x) =
      Real.exp (2 * h x) • mgradient I
        (fun y : TauCeti.WithMetric g₀ ↦ 2 * (h ∘ TauCeti.WithMetric.ofWithMetric) y)
        (TauCeti.WithMetric.toWithMetric g₀ x) := by
    rw [hcomp]
    exact mgradient_comp_hasDerivAt (g := Real.exp) (Real.hasDerivAt_exp _) h2h
  have hgrad_2h : mgradient I
        (fun y : TauCeti.WithMetric g₀ ↦ 2 * (h ∘ TauCeti.WithMetric.ofWithMetric) y)
        (TauCeti.WithMetric.toWithMetric g₀ x) =
      (2 : ℝ) • mgradient I (h ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g₀ x) := by
    have : (fun y : TauCeti.WithMetric g₀ ↦ 2 * (h ∘ TauCeti.WithMetric.ofWithMetric) y) =
        (2 : ℝ) • (h ∘ TauCeti.WithMetric.ofWithMetric) := rfl
    rw [this, mgradient_smul]
    rfl
  rw [hdf, hgrad_2h, smul_smul, real_inner_smul_left]
  have hexp : (f x)⁻¹ = Real.exp (-2 * h x) := by
    simp only [f, ← Real.exp_neg, neg_mul]
  rw [hexp]
  change Real.exp (-2 * h x) * (_ + _ / (2 * f x) * (Real.exp (2 * h x) * 2 * _)) = _
  have hfx : f x = Real.exp (2 * h x) := rfl
  rw [hfx]
  field_simp [(Real.exp_pos (2 * h x)).ne']

end ConformalFormulas

/-! ### Section 2: Upper-Half-Space Conformal Metric and Calculus -/

section UpperHalfSpaceCalculus

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- Smoothness of the vertical height coordinate on `TauCeti.UpperHalfSpace E`. -/
theorem contMDiff_height :
    ContMDiff J 𝓘(ℝ) ω (fun x : TauCeti.UpperHalfSpace E ↦ TauCeti.UpperHalfSpace.height x) := by
  have heq : (TauCeti.UpperHalfSpace.height : TauCeti.UpperHalfSpace E → ℝ) =
      (WithLp.sndL 2 ℝ E ℝ) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun x ↦ (TauCeti.UpperHalfSpace.snd_coe x).symm
  rw [heq]
  exact (WithLp.sndL 2 ℝ E ℝ).contDiff.contMDiff.comp TauCeti.UpperHalfSpace.contMDiff_coe

private lemma contMDiff_height_sq :
    ContMDiff J 𝓘(ℝ) ω
      (fun x : TauCeti.UpperHalfSpace E ↦ TauCeti.UpperHalfSpace.height x ^ 2) :=
  contMDiff_height.pow 2

end

/-- Euclidean metric on `TauCeti.UpperHalfSpace E`, obtained by rescaling the hyperbolic metric
by `height x ^ 2`. -/
def euclideanMetricUHS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (WithLp 2 (E × ℝ))
      (fun x : TauCeti.UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  TauCeti.UpperHalfSpace.riemannianMetric.rescale
    (fun x : TauCeti.UpperHalfSpace E ↦ TauCeti.UpperHalfSpace.height x ^ 2)
    contMDiff_height_sq
    fun x ↦ pow_pos (TauCeti.UpperHalfSpace.height_pos x) 2

/-- Hyperbolic metric on `UpperHalfSpace E` expressed as a conformal rescaling of
`euclideanMetricUHS E` by `(height x ^ 2)⁻¹`. -/
def hyperbolicRescaledMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (WithLp 2 (E × ℝ))
      (fun x : TauCeti.UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  (euclideanMetricUHS E).rescale
    (fun x : TauCeti.UpperHalfSpace E ↦ (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹)
    TauCeti.UpperHalfSpace.contMDiff_inv_height_sq
    fun x ↦ inv_pos.mpr (pow_pos (TauCeti.UpperHalfSpace.height_pos x) 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

private lemma euclideanMetricUHS_inner (x : TauCeti.UpperHalfSpace E)
    (v w : TangentSpace J x) :
    (euclideanMetricUHS E).inner x v w =
      inner ℝ (tangentSpaceCastModel J x v) (tangentSpaceCastModel J x w) := by
  rw [euclideanMetricUHS, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    TauCeti.UpperHalfSpace.riemannianMetric_inner]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  field_simp [hht]

private lemma hyperbolicRescaledMetric_inner (x : TauCeti.UpperHalfSpace E)
    (v w : TangentSpace J x) :
    (hyperbolicRescaledMetric E).inner x v w = inner ℝ v w := by
  rw [hyperbolicRescaledMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    euclideanMetricUHS_inner, TauCeti.UpperHalfSpace.inner_def, div_eq_inv_mul]

private lemma extChartAt_upperHalfSpace_apply (x y : TauCeti.UpperHalfSpace E) :
    extChartAt J x y = (y : P) := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe]
  exact TauCeti.UpperHalfSpace.chartAt_apply x y

/-- Transporting the differential of `UpperHalfSpace.coe` to model spaces yields the identity
of `WithLp 2 (E × ℝ)`. -/
theorem tangentSpaceCastModel_mfderiv_coe (x : TauCeti.UpperHalfSpace E)
    (v : TangentSpace J x) :
    tangentSpaceCastModel J (x : P)
        (mfderiv J J (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace E → P) x v) =
      tangentSpaceCastModel J x v := by
  have hmd : MDifferentiableAt J J
      (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace E → P) x :=
    (TauCeti.UpperHalfSpace.contMDiff_coe (E := E)).mdifferentiableAt (by simp)
  rw [hmd.tangentSpaceCastModel_mfderiv_apply v]
  have heq : writtenInExtChartAt J J x
      (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace E → P) =ᶠ[𝓝 (extChartAt J x x)] id := by
    have hmem : extChartAt J x x ∈ (extChartAt J x).target :=
      (extChartAt J x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt J x).target := by
      simpa using (chartAt P x).open_target
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    rw [← extChartAt_upperHalfSpace_apply x]
    exact (extChartAt J x).right_inv hz
  rw [heq.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

private lemma mfderiv_coe_isInvertible (x : TauCeti.UpperHalfSpace E) :
    (mfderiv J J (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace E → P) x).IsInvertible := by
  refine ⟨(tangentSpaceCastModel J x).trans (tangentSpaceCastModel J (x : P)).symm, ?_⟩
  ext v
  apply (tangentSpaceCastModel J (x : P)).injective
  simp only [ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact (tangentSpaceCastModel_mfderiv_coe x v).symm

/-- `mvfderiv J (φ ∘ coe) x v` equals `fderiv ℝ φ (x : P) (tangentSpaceCastModel J x v)`. -/
theorem mvfderiv_upperHalfSpace_comp_coe {φ : P → ℝ} {x : TauCeti.UpperHalfSpace E}
    (hφ : DifferentiableAt ℝ φ (x : P)) (v : TangentSpace J x) :
    mvfderiv J (φ ∘ TauCeti.UpperHalfSpace.coe) x v =
      fderiv ℝ φ (x : P) (tangentSpaceCastModel J x v) := by
  rw [mvfderiv_comp_apply x hφ.mdifferentiableAt
    (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv]
  change fderiv ℝ φ (x : P)
      (NormedSpace.fromTangentSpace (x : P)
        (mfderiv J J TauCeti.UpperHalfSpace.coe x v)) = _
  have hcast : NormedSpace.fromTangentSpace (x : P)
      (mfderiv J J TauCeti.UpperHalfSpace.coe x v) = tangentSpaceCastModel J x v := by
    simpa [NormedSpace.fromTangentSpace] using tangentSpaceCastModel_mfderiv_coe x v
  rw [hcast]

variable [FiniteDimensional ℝ E]

/-- The hyperbolic gradient of `φ ∘ coe` at `x` (where `φ` is differentiable at `(x : P)`) is
`height x ^ 2 • gradient φ (x : P)`. -/
theorem mgradient_upperHalfSpace_comp_coe {φ : P → ℝ} {x : TauCeti.UpperHalfSpace E}
    (hφ : DifferentiableAt ℝ φ (x : P)) :
    tangentSpaceCastModel J x (mgradient J (φ ∘ TauCeti.UpperHalfSpace.coe) x) =
      TauCeti.UpperHalfSpace.height x ^ 2 • gradient φ (x : P) := by
  apply (tangentSpaceCastModel J x).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.inner_def,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hht),
    ← TauCeti.UpperHalfSpace.inner_def, TauCeti.Manifold.inner_mgradient,
    mvfderiv_upperHalfSpace_comp_coe hφ, ← InnerProductSpace.toDual_apply_apply,
    toDual_gradient]

/-- Inner product of two hyperbolic gradients of `φ ∘ coe` and `ψ ∘ coe`. -/
theorem inner_mgradient_upperHalfSpace_comp_coe {φ ψ : P → ℝ} {x : TauCeti.UpperHalfSpace E}
    (hφ : DifferentiableAt ℝ φ (x : P)) (hψ : DifferentiableAt ℝ ψ (x : P)) :
    inner ℝ (mgradient J (φ ∘ TauCeti.UpperHalfSpace.coe) x)
        (mgradient J (ψ ∘ TauCeti.UpperHalfSpace.coe) x) =
      TauCeti.UpperHalfSpace.height x ^ 2 * inner ℝ (gradient φ (x : P)) (gradient ψ (x : P)) := by
  rw [TauCeti.UpperHalfSpace.inner_def, mgradient_upperHalfSpace_comp_coe hφ,
    mgradient_upperHalfSpace_comp_coe hψ, real_inner_smul_left, real_inner_smul_right]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  field_simp [hht]

/-- The hyperbolic Laplace–Beltrami operator of `φ ∘ coe` at `x` in terms of the flat
Euclidean Laplacian `Δ φ (x : P)` and the vertical partial derivative `∂_n φ (x : P)`. -/
theorem laplaceBeltrami_upperHalfSpace_comp_coe {φ : P → ℝ} {x : TauCeti.UpperHalfSpace E}
    (hφ : ContDiffAt ℝ 2 φ (x : P)) :
    laplaceBeltrami J (φ ∘ TauCeti.UpperHalfSpace.coe) x =
      TauCeti.UpperHalfSpace.height x ^ 2 *
        (Δ φ (x : P) - ((Module.finrank ℝ E : ℝ) - 1) / TauCeti.UpperHalfSpace.height x *
          fderiv ℝ φ (x : P) (WithLp.toLp 2 (0, 1))) := by
  have hφM : ContMDiffAt J 𝓘(ℝ) 2 (φ ∘ TauCeti.UpperHalfSpace.coe) x :=
    hφ.contMDiffAt.comp x ((TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top) x)
  let gEuc := euclideanMetricUHS E
  let gHyp := gEuc.rescale
    (fun x : TauCeti.UpperHalfSpace E ↦ (TauCeti.UpperHalfSpace.height x ^ 2)⁻¹)
    TauCeti.UpperHalfSpace.contMDiff_inv_height_sq
    fun x ↦ inv_pos.mpr (pow_pos (TauCeti.UpperHalfSpace.height_pos x) 2)
  have hiso_hyp : TauCeti.IsLocalRiemannianIsometry J J
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gHyp → TauCeti.UpperHalfSpace E) := by
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric.of_le le_top, fun y ↦ ?_, fun y v w ↦ ?_⟩
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · rw [TauCeti.WithMetric.inner_def]
      exact (hyperbolicRescaledMetric_inner y.ofWithMetric _ _).symm
  have hiso_euc : TauCeti.IsLocalRiemannianIsometry J J
      ((TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace E → P) ∘
        (TauCeti.WithMetric.ofWithMetric :
          TauCeti.WithMetric gEuc → TauCeti.UpperHalfSpace E)) := by
    refine ⟨(TauCeti.UpperHalfSpace.contMDiff_coe.comp
        TauCeti.WithMetric.contMDiff_ofWithMetric).of_le le_top,
      fun y ↦ ?_, fun y v w ↦ ?_⟩
    · rw [mfderiv_comp y (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp))
          (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric y).mdifferentiableAt,
        TauCeti.WithMetric.mfderiv_ofWithMetric]
      refine ⟨(tangentSpaceCastModel J y).trans
        (tangentSpaceCastModel J (y.ofWithMetric : P)).symm, ?_⟩
      ext v
      apply (tangentSpaceCastModel J (y.ofWithMetric : P)).injective
      simp only [ContinuousLinearEquiv.coe_coe, Function.comp_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact (tangentSpaceCastModel_mfderiv_coe y.ofWithMetric v).symm
    · rw [mfderiv_comp y (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp))
          (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric y).mdifferentiableAt,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        TauCeti.WithMetric.inner_def]
      dsimp only [gEuc]
      rw [euclideanMetricUHS_inner, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      simp only [NormedSpace.fromTangentSpace]
      rw [tangentSpaceCastModel_mfderiv_coe, tangentSpaceCastModel_mfderiv_coe]
  have hlap_hyp : laplaceBeltrami J (φ ∘ TauCeti.UpperHalfSpace.coe) x =
      (let _ : IsContMDiffRiemannianBundle J 1 P
          (fun y : TauCeti.WithMetric gHyp ↦ TangentSpace J y) :=
        IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ω);
      laplaceBeltrami J
        ((φ ∘ TauCeti.UpperHalfSpace.coe) ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric gHyp x)) := by
    let _ : IsContMDiffRiemannianBundle J 1 P
        (fun y : TauCeti.WithMetric gHyp ↦ TangentSpace J y) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
    exact (hiso_hyp.laplaceBeltrami_comp (x := TauCeti.WithMetric.toWithMetric gHyp x) hφM).symm
  have hlap_euc : Δ φ (x : P) =
      (let _ : IsContMDiffRiemannianBundle J 1 P
          (fun y : TauCeti.WithMetric gEuc ↦ TangentSpace J y) :=
        IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ω);
      laplaceBeltrami J
        ((φ ∘ TauCeti.UpperHalfSpace.coe) ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric gEuc x)) := by
    let _ : IsContMDiffRiemannianBundle J 1 P
        (fun y : TauCeti.WithMetric gEuc ↦ TangentSpace J y) :=
      IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ω)
    have hcomp : ((φ ∘ TauCeti.UpperHalfSpace.coe) ∘
          (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gEuc → _)) =
        φ ∘ (TauCeti.UpperHalfSpace.coe ∘ TauCeti.WithMetric.ofWithMetric) := rfl
    rw [hcomp, hiso_euc.laplaceBeltrami_comp
      (x := TauCeti.WithMetric.toWithMetric gEuc x) hφ.contMDiffAt]
    exact (laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient
      ((hφ.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).symm
  have hcon := laplaceBeltrami_rescale_withMetric gEuc (by simp : (1 : ℕ∞ω) ≤ ω)
    TauCeti.UpperHalfSpace.contMDiff_inv_height_sq
    (fun y ↦ inv_pos.mpr (pow_pos (TauCeti.UpperHalfSpace.height_pos y) 2)) hφM
  have hdim : (Module.finrank ℝ P : ℝ) = Module.finrank ℝ E + 1 := by
    have hfr : Module.finrank ℝ P = Module.finrank ℝ E + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    exact_mod_cast hfr
  have hgrad_f : mgradient J
      ((fun y : TauCeti.UpperHalfSpace E ↦ (TauCeti.UpperHalfSpace.height y ^ 2)⁻¹) ∘
        TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric gEuc x) =
      mfderiv J J (TauCeti.WithMetric.toWithMetric gEuc) x
        ((tangentSpaceCastModel J x).symm
          ((-2 / TauCeti.UpperHalfSpace.height x ^ 3) • WithLp.toLp 2 (0, (1 : ℝ)))) := by
    apply ext_inner_right ℝ
    intro v
    rw [TauCeti.Manifold.inner_mgradient, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      euclideanMetricUHS_inner, ContinuousLinearEquiv.apply_symm_apply]
    have hsnd : (WithLp.sndL 2 ℝ E ℝ) (x : P) = TauCeti.UpperHalfSpace.height x :=
      TauCeti.UpperHalfSpace.snd_coe x
    have hs : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / TauCeti.UpperHalfSpace.height x ^ 3)
        ((WithLp.sndL 2 ℝ E ℝ) (x : P)) := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * TauCeti.UpperHalfSpace.height x)
          (TauCeti.UpperHalfSpace.height x) := by
        simpa [pow_one] using hasDerivAt_pow 2 (TauCeti.UpperHalfSpace.height x)
      rw [hsnd]
      refine (hp.inv (pow_ne_zero 2 (TauCeti.UpperHalfSpace.height_pos x).ne')).congr_deriv ?_
      field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']
    have hd := hs.comp_hasFDerivAt (x : P) (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
    have hfun : (fun y : TauCeti.UpperHalfSpace E ↦ (TauCeti.UpperHalfSpace.height y ^ 2)⁻¹) ∘
          (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gEuc → TauCeti.UpperHalfSpace E) =
        (((fun t : ℝ ↦ (t ^ 2)⁻¹) ∘ ⇑(WithLp.sndL 2 ℝ E ℝ)) ∘ TauCeti.UpperHalfSpace.coe) ∘
          (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gEuc → TauCeti.UpperHalfSpace E) :=
      funext fun y ↦ by simp [TauCeti.UpperHalfSpace.snd_coe]
    rw [hfun, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply (I := J),
      TauCeti.WithMetric.ofWithMetric_toWithMetric,
      mvfderiv_upperHalfSpace_comp_coe hd.differentiableAt, hd.fderiv,
      real_inner_smul_left, WithLp.prod_inner_apply]
    simp only [smul_apply, WithLp.sndL_apply, smul_eq_mul,
      inner_zero_left, zero_add, RCLike.inner_apply, conj_trivial, mul_one]
    rfl
  have hinner_fφ : inner ℝ (mgradient J
        ((fun y : TauCeti.UpperHalfSpace E ↦ (TauCeti.UpperHalfSpace.height y ^ 2)⁻¹) ∘
          TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric gEuc x))
      (mgradient J ((φ ∘ TauCeti.UpperHalfSpace.coe) ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric gEuc x)) =
      (-2 / TauCeti.UpperHalfSpace.height x ^ 3) *
        fderiv ℝ φ (x : P) (WithLp.toLp 2 (0, 1)) := by
    rw [hgrad_f, real_inner_comm, TauCeti.Manifold.inner_mgradient,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      mvfderiv_upperHalfSpace_comp_coe (hφ.differentiableAt (by simp)),
      ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]
  rw [hlap_hyp, hcon, ← hlap_euc, hinner_fφ, hdim]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  field_simp [hht]
  ring

end UpperHalfSpaceCalculus

/-! ### Section 3: Orthonormal Frame and Hyperbolic Test-Function Calculus -/

section UpperHalfSpaceFrameAndTestFunctions

variable (m : ℕ)

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

/-- Canonical orthonormal basis of `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` indexed by
`Fin m ⊕ Unit`, splitting horizontal coordinates `Fin m` and vertical coordinate `Unit`. -/
def uhsBasis : OrthonormalBasis (Fin m ⊕ Unit) ℝ Pm :=
  (EuclideanSpace.basisFun (Fin m) ℝ).prod (OrthonormalBasis.singleton Unit ℝ)

theorem uhsBasis_inl (p : Fin m) :
    uhsBasis m (Sum.inl p) = WithLp.toLp 2 (EuclideanSpace.single p 1, 0) := by
  simp [uhsBasis, EuclideanSpace.basisFun_apply]

theorem uhsBasis_inr :
    uhsBasis m (Sum.inr ()) = WithLp.toLp 2 (0, 1) := by
  simp [uhsBasis]

private def uhsTangentEquiv (x : TauCeti.UpperHalfSpace Em) :
    TangentSpace Jm x ≃ₗ[ℝ] Pm where
  toFun v := (TauCeti.UpperHalfSpace.height x)⁻¹ • tangentSpaceCastModel Jm x v
  invFun w := (tangentSpaceCastModel Jm x).symm (TauCeti.UpperHalfSpace.height x • w)
  map_add' _ _ := by simp [smul_add]
  map_smul' _ _ := by rw [map_smul, smul_comm]; rfl
  left_inv v := by simp [smul_smul, (TauCeti.UpperHalfSpace.height_pos x).ne']
  right_inv w := by simp [smul_smul, (TauCeti.UpperHalfSpace.height_pos x).ne']

/-- Linear isometry equivalence identifying `TangentSpace Jm x` with the model space `Pm`,
scaling by `(height x)⁻¹`. -/
def uhsTangentIso (x : TauCeti.UpperHalfSpace Em) : TangentSpace Jm x ≃ₗᵢ[ℝ] Pm :=
  (uhsTangentEquiv m x).isometryOfInner fun v w ↦ by
    change inner ℝ ((TauCeti.UpperHalfSpace.height x)⁻¹ • tangentSpaceCastModel Jm x v)
        ((TauCeti.UpperHalfSpace.height x)⁻¹ • tangentSpaceCastModel Jm x w) =
      inner ℝ v w
    rw [real_inner_smul_left, real_inner_smul_right, TauCeti.UpperHalfSpace.inner_def,
      div_eq_inv_mul]
    ring

/-- Orthonormal frame on `UpperHalfSpace (EuclideanSpace ℝ (Fin m))` given by
`e_i(x) = height x • uhsBasis m i`. -/
def uhsFrame (x : TauCeti.UpperHalfSpace Em) :
    OrthonormalBasis (Fin m ⊕ Unit) ℝ (TangentSpace Jm x) :=
  (uhsBasis m).map (uhsTangentIso m x).symm

@[simp] theorem tangentSpaceCastModel_uhsFrame_inl (x : TauCeti.UpperHalfSpace Em) (p : Fin m) :
    tangentSpaceCastModel Jm x (uhsFrame m x (Sum.inl p)) =
      TauCeti.UpperHalfSpace.height x • WithLp.toLp 2 (EuclideanSpace.single p 1, 0) := by
  change tangentSpaceCastModel Jm x
      ((tangentSpaceCastModel Jm x).symm
        (TauCeti.UpperHalfSpace.height x • uhsBasis m (Sum.inl p))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, uhsBasis_inl]

@[simp] theorem tangentSpaceCastModel_uhsFrame_inr (x : TauCeti.UpperHalfSpace Em) :
    tangentSpaceCastModel Jm x (uhsFrame m x (Sum.inr ())) =
      TauCeti.UpperHalfSpace.height x • WithLp.toLp 2 (0, 1) := by
  change tangentSpaceCastModel Jm x
      ((tangentSpaceCastModel Jm x).symm
        (TauCeti.UpperHalfSpace.height x • uhsBasis m (Sum.inr ()))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, uhsBasis_inr]

/-- Horizontal coordinate function `x ↦ x_p` (`p : Fin m`) on `UpperHalfSpace`. -/
def coordFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) : ℝ :=
  (x : Pm).fst p

theorem coordFun_apply (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    coordFun m p x = (x : Pm).fst p := by rw [coordFun]

/-- Logarithmic height function `x ↦ ln (height x)` on `UpperHalfSpace`. -/
def logHeightFun (x : TauCeti.UpperHalfSpace Em) : ℝ :=
  Real.log (TauCeti.UpperHalfSpace.height x)

/-- Coordinate ratio function `v_p(x) = x_p / height x` (`p : Fin m`) on `UpperHalfSpace`. -/
def ratioFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) : ℝ :=
  coordFun m p x / TauCeti.UpperHalfSpace.height x

theorem ratioFun_apply (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    ratioFun m p x = coordFun m p x / TauCeti.UpperHalfSpace.height x := by rw [ratioFun]

/-- Inverse hyperbolic sine ratio test function `f_p(x) = arsinh (x_p / height x)`. -/
def arsinhRatioFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) : ℝ :=
  Real.arsinh (ratioFun m p x)

/-- Barta height eigenfunction `v(x) = height x ^ (m / 2)` on `UpperHalfSpace`. -/
def bartaHeightFun (x : TauCeti.UpperHalfSpace Em) : ℝ :=
  TauCeti.UpperHalfSpace.height x ^ ((m : ℝ) / 2)

/-- Strip barrier eigenfunction `v(x) = height x ^ (m / 2) * cos (c * ln (height x / tMid))`. -/
def stripBarrierFun (c tMid : ℝ) (x : TauCeti.UpperHalfSpace Em) : ℝ :=
  TauCeti.UpperHalfSpace.height x ^ ((m : ℝ) / 2) *
    Real.cos (c * Real.log (TauCeti.UpperHalfSpace.height x / tMid))

theorem stripBarrierFun_apply (c tMid : ℝ) (x : TauCeti.UpperHalfSpace Em) :
    stripBarrierFun m c tMid x = TauCeti.UpperHalfSpace.height x ^ ((m : ℝ) / 2) *
      Real.cos (c * Real.log (TauCeti.UpperHalfSpace.height x / tMid)) := by rw [stripBarrierFun]

private def coordCLM (p : Fin m) : Pm →L[ℝ] ℝ :=
  innerSL ℝ (uhsBasis m (Sum.inl p))

private lemma coordCLM_apply (p : Fin m) (q : Pm) : coordCLM m p q = q.fst p := by
  simp only [coordCLM, innerSL_apply_apply, uhsBasis_inl, WithLp.prod_inner_apply,
    inner_zero_left, add_zero, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

/-- Smoothness of `coordFun m p`. -/
theorem contMDiff_coordFun (p : Fin m) :
    ContMDiff Jm 𝓘(ℝ) ω (coordFun m p) := by
  have heq : coordFun m p = (coordCLM m p) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun x ↦ (coordCLM_apply m p x).symm
  rw [heq]
  exact (coordCLM m p).contDiff.contMDiff.comp TauCeti.UpperHalfSpace.contMDiff_coe

/-- Smoothness of `logHeightFun m`. -/
theorem contMDiff_logHeightFun : ContMDiff Jm 𝓘(ℝ) ω (logHeightFun m) := fun x ↦
  ((Real.contDiffAt_log.mpr (TauCeti.UpperHalfSpace.height_pos x).ne').of_le
    le_top).contMDiffAt.comp x (contMDiff_height x)

/-- Smoothness of `ratioFun m p`. -/
theorem contMDiff_ratioFun (p : Fin m) : ContMDiff Jm 𝓘(ℝ) ω (ratioFun m p) := by
  have heq : ratioFun m p = fun y ↦ coordFun m p y * (TauCeti.UpperHalfSpace.height y)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [heq]
  intro x
  refine (contMDiff_coordFun m p x).mul ?_
  exact ((contDiffAt_inv ℝ (TauCeti.UpperHalfSpace.height_pos x).ne').of_le
    le_top).contMDiffAt.comp x (contMDiff_height x)

/-- Smoothness of `arsinhRatioFun m p`. -/
theorem contMDiff_arsinhRatioFun (p : Fin m) : ContMDiff Jm 𝓘(ℝ) ω (arsinhRatioFun m p) :=
  (Real.contDiff_arsinh.of_le le_top).contMDiff.comp (contMDiff_ratioFun m p)

/-- Smoothness of `bartaHeightFun m`. -/
theorem contMDiff_bartaHeightFun : ContMDiff Jm 𝓘(ℝ) ω (bartaHeightFun m) := fun x ↦
  ((ContDiffAt.rpow_const_of_ne contDiffAt_id (TauCeti.UpperHalfSpace.height_pos x).ne').of_le
    le_top).contMDiffAt.comp x (contMDiff_height x)

/-- Smoothness of `stripBarrierFun m c tMid` when `0 < tMid`. -/
theorem contMDiff_stripBarrierFun (c tMid : ℝ) (htMid : 0 < tMid) :
    ContMDiff Jm 𝓘(ℝ) ω (stripBarrierFun m c tMid) := by
  refine (contMDiff_bartaHeightFun m).mul ?_
  refine Real.contDiff_cos.contMDiff.comp (contMDiff_const.mul fun x ↦ ?_)
  have hpos : TauCeti.UpperHalfSpace.height x / tMid ≠ 0 :=
    div_ne_zero (TauCeti.UpperHalfSpace.height_pos x).ne' htMid.ne'
  exact ((Real.contDiffAt_log.mpr hpos).of_le le_top).contMDiffAt.comp x
    (contMDiff_height.div_const tMid x)

/-- Strict positivity of `bartaHeightFun m` everywhere on `UpperHalfSpace`. -/
theorem bartaHeightFun_pos (x : TauCeti.UpperHalfSpace Em) : 0 < bartaHeightFun m x :=
  Real.rpow_pos_of_pos (TauCeti.UpperHalfSpace.height_pos x) _

/-- `Δ_g (φ ∘ height) x = t² φ''(t) - (m - 1) t φ'(t)` via `φ(height x) = (φ ∘ exp)(ln t)`. -/
theorem laplaceBeltrami_upperHalfSpace_comp_height {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (fun y ↦ φ (TauCeti.UpperHalfSpace.height y)) x =
      TauCeti.UpperHalfSpace.height x ^ 2 * deriv (deriv φ) (TauCeti.UpperHalfSpace.height x) -
        ((m : ℝ) - 1) * TauCeti.UpperHalfSpace.height x *
          deriv φ (TauCeti.UpperHalfSpace.height x) := by
  let ψ : Pm → ℝ := fun p ↦ φ p.snd
  have heq : (fun y : TauCeti.UpperHalfSpace Em ↦ φ (TauCeti.UpperHalfSpace.height y)) =
      ψ ∘ TauCeti.UpperHalfSpace.coe := funext fun y ↦ by simp [ψ]
  rw [heq]
  have hopen : IsOpen {p : Pm | 0 < p.snd} :=
    isOpen_lt continuous_const (WithLp.sndL 2 ℝ Em ℝ).continuous
  have hψ_on : ContDiffOn ℝ 2 ψ {p : Pm | 0 < p.snd} :=
    hφ.comp (WithLp.sndL 2 ℝ Em ℝ).contDiff.contDiffOn fun p hp ↦ hp
  have hx_mem : (x : Pm) ∈ {p : Pm | 0 < p.snd} := by
    simpa using TauCeti.UpperHalfSpace.height_pos x
  have hψ_at : ContDiffAt ℝ 2 ψ (x : Pm) := hψ_on.contDiffAt (hopen.mem_nhds hx_mem)
  rw [laplaceBeltrami_upperHalfSpace_comp_coe hψ_at, finrank_euclideanSpace_fin]
  have hsnd_x : (WithLp.sndL 2 ℝ Em ℝ) (x : Pm) = TauCeti.UpperHalfSpace.height x :=
    TauCeti.UpperHalfSpace.snd_coe x
  have hfderiv_ψ : fderiv ℝ ψ (x : Pm) =
      deriv φ (TauCeti.UpperHalfSpace.height x) • WithLp.sndL 2 ℝ Em ℝ := by
    have hdφ : DifferentiableAt ℝ φ ((WithLp.sndL 2 ℝ Em ℝ) (x : Pm)) := by
      rw [hsnd_x]
      exact (hφ.contDiffAt (isOpen_Ioi.mem_nhds (TauCeti.UpperHalfSpace.height_pos x))
        ).differentiableAt (by norm_num)
    have hcomp := (hdφ.hasDerivAt.comp_hasFDerivAt (x : Pm)
      (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt).fderiv
    rw [hsnd_x] at hcomp
    exact hcomp
  have hgrad_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (x : Pm) :=
    (hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap_ψ : Δ ψ (x : Pm) = deriv (deriv φ) (TauCeti.UpperHalfSpace.height x) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (uhsBasis m) hgrad_diff]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    have hinl_zero : ∀ p : Fin m,
        fderiv ℝ (fun y : Pm ↦ fderiv ℝ ψ y (uhsBasis m (Sum.inl p))) (x : Pm)
          (uhsBasis m (Sum.inl p)) = 0 := fun p ↦ by
      have hev : (fun y : Pm ↦ fderiv ℝ ψ y (uhsBasis m (Sum.inl p))) =ᶠ[𝓝 (x : Pm)] 0 := by
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        have hdy : DifferentiableAt ℝ φ ((WithLp.sndL 2 ℝ Em ℝ) y) :=
          (hφ.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)
        have hfdy : fderiv ℝ ψ y = deriv φ y.snd • WithLp.sndL 2 ℝ Em ℝ :=
          (hdy.hasDerivAt.comp_hasFDerivAt y (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt).fderiv
        simp [hfdy, uhsBasis_inl]
      rw [hev.fderiv_eq]
      simp
    have hinr : fderiv ℝ (fun y : Pm ↦ fderiv ℝ ψ y (uhsBasis m (Sum.inr ()))) (x : Pm)
        (uhsBasis m (Sum.inr ())) = deriv (deriv φ) (TauCeti.UpperHalfSpace.height x) := by
      have hev : (fun y : Pm ↦ fderiv ℝ ψ y (uhsBasis m (Sum.inr ()))) =ᶠ[𝓝 (x : Pm)]
          fun y : Pm ↦ deriv φ y.snd := by
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        have hdy : DifferentiableAt ℝ φ ((WithLp.sndL 2 ℝ Em ℝ) y) :=
          (hφ.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)
        have hfdy : fderiv ℝ ψ y = deriv φ y.snd • WithLp.sndL 2 ℝ Em ℝ :=
          (hdy.hasDerivAt.comp_hasFDerivAt y (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt).fderiv
        simp [hfdy, uhsBasis_inr]
      have hdφ' : DifferentiableAt ℝ (deriv φ) ((WithLp.sndL 2 ℝ Em ℝ) (x : Pm)) := by
        rw [hsnd_x]
        exact ((hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
          (isOpen_Ioi.mem_nhds (TauCeti.UpperHalfSpace.height_pos x))).differentiableAt
          one_ne_zero
      have hfd := (hdφ'.hasDerivAt.comp_hasFDerivAt (x : Pm)
        (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt).fderiv
      rw [hev.fderiv_eq, show (fun y : Pm ↦ deriv φ y.snd) =
          deriv φ ∘ WithLp.sndL 2 ℝ Em ℝ from rfl, hfd]
      simp only [smul_apply, WithLp.sndL_apply, uhsBasis_inr, WithLp.toLp_snd, smul_eq_mul,
        mul_one, TauCeti.UpperHalfSpace.snd_coe]
    simp only [hinl_zero, Finset.sum_const_zero, zero_add, hinr]
  rw [hlap_ψ, hfderiv_ψ]
  simp only [smul_apply, WithLp.sndL_apply, WithLp.toLp_snd, smul_eq_mul, mul_one]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  field_simp [hht]

/-! #### Explicit formulas for `coordFun`, `logHeightFun`, `bartaHeightFun`, `stripBarrierFun`,
and `arsinhRatioFun` -/

/-- Components of `∇(coordFun m p)` in the orthonormal frame `uhsFrame m x`. -/
theorem inner_mgradient_coordFun_uhsFrame (p : Fin m) (x : TauCeti.UpperHalfSpace Em)
    (i : Fin m ⊕ Unit) :
    inner ℝ (mgradient Jm (coordFun m p) x) (uhsFrame m x i) =
      match i with
      | Sum.inl q => if p = q then TauCeti.UpperHalfSpace.height x else 0
      | Sum.inr () => 0 := by
  rw [TauCeti.Manifold.inner_mgradient]
  have heq : coordFun m p = (coordCLM m p) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ (coordCLM_apply m p y).symm
  rw [heq, mvfderiv_upperHalfSpace_comp_coe (coordCLM m p).differentiableAt,
    (coordCLM m p).fderiv]
  cases i with
  | inl q =>
    simp only [tangentSpaceCastModel_uhsFrame_inl, map_smul, coordCLM_apply,
      WithLp.toLp_fst, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    split_ifs with h
    · exact mul_one _
    · exact mul_zero _
  | inr u =>
    cases u
    simp only [tangentSpaceCastModel_uhsFrame_inr, map_smul, coordCLM_apply, WithLp.toLp_fst,
      PiLp.zero_apply, smul_zero]

/-- `‖∇(coordFun m p)‖² = height x ^ 2` (`|\nabla x_p|² = x_n²`). -/
theorem norm_sq_mgradient_coordFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    ‖mgradient Jm (coordFun m p) x‖ ^ 2 = TauCeti.UpperHalfSpace.height x ^ 2 := by
  rw [← (uhsFrame m x).sum_sq_norm_inner_left]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_mgradient_coordFun_uhsFrame, Real.norm_eq_abs, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Ne.symm hqp]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- `⟪∇(coordFun m p), ∇u⟫ = height x * ⟪e_p, ∇u⟫ = x_n² ∂_p u`. -/
theorem inner_mgradient_coordFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em)
    {u : TauCeti.UpperHalfSpace Em → ℝ} :
    inner ℝ (mgradient Jm (coordFun m p) x) (mgradient Jm u x) =
      TauCeti.UpperHalfSpace.height x *
        inner ℝ (uhsFrame m x (Sum.inl p)) (mgradient Jm u x) := by
  rw [← (uhsFrame m x).sum_inner_mul_inner]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_mgradient_coordFun_uhsFrame, zero_mul, add_zero]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp only [hqp.symm, ↓reduceIte, zero_mul]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- `Δ_g (coordFun m p) = 0`. -/
theorem laplaceBeltrami_coordFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (coordFun m p) x = 0 := by
  have heq : coordFun m p = (coordCLM m p) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ (coordCLM_apply m p y).symm
  rw [heq, laplaceBeltrami_upperHalfSpace_comp_coe (coordCLM m p).contDiff.contDiffAt]
  have hΔ : Δ ⇑(coordCLM m p) (x : Pm) = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (uhsBasis m)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply,
      show fderiv ℝ ⇑(coordCLM m p) = fun _ : Pm ↦ coordCLM m p from
        funext fun _ ↦ (coordCLM m p).fderiv]
    simp
  rw [hΔ, (coordCLM m p).fderiv, coordCLM_apply, WithLp.toLp_fst, PiLp.zero_apply]
  ring

/-- Components of `∇(logHeightFun m)` in the orthonormal frame `uhsFrame m x`. -/
theorem inner_mgradient_logHeightFun_uhsFrame (x : TauCeti.UpperHalfSpace Em)
    (i : Fin m ⊕ Unit) :
    inner ℝ (mgradient Jm (logHeightFun m) x) (uhsFrame m x i) =
      match i with
      | Sum.inl _ => 0
      | Sum.inr () => 1 := by
  rw [TauCeti.Manifold.inner_mgradient]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  have hsnd : (WithLp.sndL 2 ℝ Em ℝ) (x : Pm) = TauCeti.UpperHalfSpace.height x :=
    TauCeti.UpperHalfSpace.snd_coe x
  have hd0 : HasDerivAt Real.log ((WithLp.sndL 2 ℝ Em ℝ) (x : Pm))⁻¹
      ((WithLp.sndL 2 ℝ Em ℝ) (x : Pm)) :=
    Real.hasDerivAt_log (by rw [hsnd]; exact hht)
  have hd := hd0.comp_hasFDerivAt (x : Pm) (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt
  have heq : logHeightFun m =
      (Real.log ∘ ⇑(WithLp.sndL 2 ℝ Em ℝ)) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ by simp [logHeightFun, TauCeti.UpperHalfSpace.snd_coe]
  rw [heq, mvfderiv_upperHalfSpace_comp_coe hd.differentiableAt, hd.fderiv, hsnd]
  cases i with
  | inl q => simp
  | inr u =>
    cases u
    simp [mul_inv_cancel₀ hht]

/-- `‖∇(logHeightFun m)‖² = 1`. -/
theorem norm_sq_mgradient_logHeightFun (x : TauCeti.UpperHalfSpace Em) :
    ‖mgradient Jm (logHeightFun m) x‖ ^ 2 = 1 := by
  rw [← (uhsFrame m x).sum_sq_norm_inner_left]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_mgradient_logHeightFun_uhsFrame, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, norm_one, one_pow,
    zero_add]

/-- `⟪∇(logHeightFun m), ∇u⟫ = ⟪e_n, ∇u⟫ = x_n ∂_n u`. -/
theorem inner_mgradient_logHeightFun (x : TauCeti.UpperHalfSpace Em)
    {u : TauCeti.UpperHalfSpace Em → ℝ} :
    inner ℝ (mgradient Jm (logHeightFun m) x) (mgradient Jm u x) =
      inner ℝ (uhsFrame m x (Sum.inr ())) (mgradient Jm u x) := by
  rw [← (uhsFrame m x).sum_inner_mul_inner]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_mgradient_logHeightFun_uhsFrame, zero_mul,
    Finset.sum_const_zero, one_mul, zero_add]

/-- `Δ_g (ln (height x)) = -m = 1 - n`. -/
theorem laplaceBeltrami_logHeightFun (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (logHeightFun m) x = -(m : ℝ) := by
  have heq : logHeightFun m = fun y ↦ Real.log (TauCeti.UpperHalfSpace.height y) := rfl
  rw [heq, laplaceBeltrami_upperHalfSpace_comp_height m
    (Real.contDiffOn_log.mono fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ht.ne') x]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  have hd1 : deriv Real.log =ᶠ[𝓝 (TauCeti.UpperHalfSpace.height x)] fun t ↦ t⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (TauCeti.UpperHalfSpace.height_pos x)] with t ht
    exact (Real.hasDerivAt_log ht.ne').deriv
  have hd2 : deriv (deriv Real.log) (TauCeti.UpperHalfSpace.height x) =
      -(TauCeti.UpperHalfSpace.height x ^ 2)⁻¹ := by
    rw [hd1.deriv_eq, (hasDerivAt_inv hht).deriv]
  rw [Real.deriv_log, hd2]
  field_simp [hht]
  ring

private lemma laplaceBeltrami_exp_comp_logHeight (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (f ∘ logHeightFun m) x =
      deriv f (logHeightFun m x) * (-(m : ℝ)) +
        deriv (deriv f) (logHeightFun m x) := by
  rw [TauCeti.Manifold.laplaceBeltrami_comp Jm (s := Set.univ) isOpen_univ hf.contDiffOn
      ((contMDiff_logHeightFun m).of_le le_top) (fun _ ↦ Set.mem_univ _),
    laplaceBeltrami_logHeightFun, norm_sq_mgradient_logHeightFun, mul_one]

/-- `Δ_g (height x ^ (m/2)) = -(m²/4) * height x ^ (m/2)`. -/
theorem laplaceBeltrami_bartaHeightFun (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (bartaHeightFun m) x = -((m : ℝ) ^ 2 / 4) * bartaHeightFun m x := by
  let a : ℝ := (m : ℝ) / 2
  let f : ℝ → ℝ := fun t ↦ Real.exp (a * t)
  have hf : ContDiff ℝ 2 f := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have heq : bartaHeightFun m = f ∘ logHeightFun m := funext fun y ↦ by
    simp only [bartaHeightFun, f, Function.comp_apply, logHeightFun]
    rw [Real.rpow_def_of_pos (TauCeti.UpperHalfSpace.height_pos y), mul_comm]
  have hd1 : deriv f = fun t ↦ a * Real.exp (a * t) := funext fun t ↦ by
    simp [f, mul_comm]
  have hd2 : deriv (deriv f) (logHeightFun m x) = a ^ 2 * f (logHeightFun m x) := by
    rw [hd1]
    simp [f, pow_two, mul_comm, mul_assoc]
  rw [heq, laplaceBeltrami_exp_comp_logHeight m f hf x, hd2, hd1]
  change a * Real.exp (a * logHeightFun m x) * (-(m : ℝ)) +
      a ^ 2 * Real.exp (a * logHeightFun m x) =
    -((m : ℝ) ^ 2 / 4) * Real.exp (a * logHeightFun m x)
  dsimp only [a]
  ring

/-- `Δ_g (stripBarrierFun m c tMid) = -(m²/4 + c²) * stripBarrierFun m c tMid`. -/
theorem laplaceBeltrami_stripBarrierFun (c tMid : ℝ) (htMid : 0 < tMid)
    (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (stripBarrierFun m c tMid) x =
      -((m : ℝ) ^ 2 / 4 + c ^ 2) * stripBarrierFun m c tMid x := by
  let a : ℝ := (m : ℝ) / 2
  let α : ℝ := Real.log tMid
  let f : ℝ → ℝ := fun t ↦ Real.exp (a * t) * Real.cos (c * (t - α))
  have hf : ContDiff ℝ 2 f :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have heq : stripBarrierFun m c tMid = f ∘ logHeightFun m := funext fun y ↦ by
    simp only [stripBarrierFun, f, Function.comp_apply, logHeightFun, α]
    rw [Real.rpow_def_of_pos (TauCeti.UpperHalfSpace.height_pos y), mul_comm a,
      Real.log_div (TauCeti.UpperHalfSpace.height_pos y).ne' htMid.ne']
  have hi_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * (s - α)) c t := fun t ↦ by
    have h0 := (hasDerivAt_const t c).mul ((hasDerivAt_id t).sub (hasDerivAt_const t α))
    have heq_f : ((fun _ : ℝ ↦ c) * (id - fun _ : ℝ ↦ α)) = fun s : ℝ ↦ c * (s - α) := by
      ext s; simp
    rw [heq_f] at h0
    exact h0.congr_deriv (by ring)
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (a * s))
      (Real.exp (a * t) * a) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ a * s) a t :=
      (((hasDerivAt_const t a).mul (hasDerivAt_id t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (a * t)).comp t ha).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcos_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cos (c * (s - α)))
      (-Real.sin (c * (t - α)) * c) t := fun t ↦ by
    have h0 := (Real.hasDerivAt_cos (c * (t - α))).comp t (hi_deriv t)
    have heq_f : (Real.cos ∘ fun s : ℝ ↦ c * (s - α)) =
        fun s : ℝ ↦ Real.cos (c * (s - α)) := by ext s; rfl
    rw [heq_f] at h0
    exact h0
  have hsin_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (c * (s - α)))
      (Real.cos (c * (t - α)) * c) t := fun t ↦ by
    have h0 := (Real.hasDerivAt_sin (c * (t - α))).comp t (hi_deriv t)
    have heq_f : (Real.sin ∘ fun s : ℝ ↦ c * (s - α)) =
        fun s : ℝ ↦ Real.sin (c * (s - α)) := by ext s; rfl
    rw [heq_f] at h0
    exact h0
  have hderiv1 : ∀ t : ℝ, HasDerivAt f
      (a * Real.exp (a * t) * Real.cos (c * (t - α)) -
        c * Real.exp (a * t) * Real.sin (c * (t - α))) t := fun t ↦ by
    refine ((hexp_deriv t).mul (hcos_deriv t)).congr_deriv ?_
    ring
  have hd1 : deriv f = fun t ↦ a * Real.exp (a * t) * Real.cos (c * (t - α)) -
      c * Real.exp (a * t) * Real.sin (c * (t - α)) := funext fun t ↦ (hderiv1 t).deriv
  have hd2 : deriv (deriv f) (logHeightFun m x) =
      (a ^ 2 - c ^ 2) * Real.exp (a * logHeightFun m x) *
          Real.cos (c * (logHeightFun m x - α)) -
        2 * a * c * Real.exp (a * logHeightFun m x) *
          Real.sin (c * (logHeightFun m x - α)) := by
    rw [hd1]
    set t := logHeightFun m x
    have hE := hexp_deriv t
    have hC := hcos_deriv t
    have hS := hsin_deriv t
    have hterm1 : HasDerivAt (fun s ↦ a * Real.exp (a * s) * Real.cos (c * (s - α)))
        ((a * (Real.exp (a * t) * a)) * Real.cos (c * (t - α)) +
          a * Real.exp (a * t) * (-Real.sin (c * (t - α)) * c)) t := by
      exact ((hE.const_mul a).mul hC).congr_deriv (by ring)
    have hterm2 : HasDerivAt (fun s ↦ c * Real.exp (a * s) * Real.sin (c * (s - α)))
        ((c * (Real.exp (a * t) * a)) * Real.sin (c * (t - α)) +
          c * Real.exp (a * t) * (Real.cos (c * (t - α)) * c)) t := by
      exact ((hE.const_mul c).mul hS).congr_deriv (by ring)
    refine ((hterm1.sub hterm2).deriv).trans ?_
    ring
  rw [heq, laplaceBeltrami_exp_comp_logHeight m f hf x, hd2, hd1]
  change _ = -((m : ℝ) ^ 2 / 4 + c ^ 2) *
    (Real.exp (a * logHeightFun m x) * Real.cos (c * (logHeightFun m x - α)))
  dsimp only [a]
  ring

private lemma hasFDerivAt_ratioFun_model (p : Fin m) (q : Pm) (hq : 0 < q.snd) :
    HasFDerivAt (fun y : Pm ↦ y.fst p / y.snd)
      (q.snd⁻¹ • coordCLM m p - (q.fst p / q.snd ^ 2) • WithLp.sndL 2 ℝ Em ℝ) q := by
  have h1 : HasFDerivAt (fun y : Pm ↦ y.fst p) (coordCLM m p) q := by
    have heq : (fun y : Pm ↦ y.fst p) = coordCLM m p := funext fun y ↦ (coordCLM_apply m p y).symm
    rw [heq]; exact (coordCLM m p).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Pm ↦ y.snd) (WithLp.sndL 2 ℝ Em ℝ) q :=
    (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : Pm ↦ y.snd⁻¹)
      (-(q.snd ^ 2)⁻¹ • WithLp.sndL 2 ℝ Em ℝ) q :=
    (hasDerivAt_inv hq.ne').comp_hasFDerivAt q h2
  have hmul := h1.mul hinv
  have heq_f : (fun y : Pm ↦ y.fst p) * (fun y : Pm ↦ y.snd⁻¹) =
      fun y : Pm ↦ y.fst p / y.snd := funext fun y ↦ (div_eq_mul_inv _ _).symm
  rw [heq_f] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hq.ne']
  ring

/-- Components of `∇(arsinhRatioFun m p)` in the orthonormal frame `uhsFrame m x`. -/
theorem inner_mgradient_arsinhRatioFun_uhsFrame (p : Fin m) (x : TauCeti.UpperHalfSpace Em)
    (i : Fin m ⊕ Unit) :
    inner ℝ (mgradient Jm (arsinhRatioFun m p) x) (uhsFrame m x i) =
      match i with
      | Sum.inl q => if p = q then (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ else 0
      | Sum.inr () => -(ratioFun m p x / Real.sqrt (1 + ratioFun m p x ^ 2)) := by
  rw [TauCeti.Manifold.inner_mgradient]
  have hxpos : 0 < (x : Pm).snd := by
    rw [TauCeti.UpperHalfSpace.snd_coe]; exact TauCeti.UpperHalfSpace.height_pos x
  have hrat := hasFDerivAt_ratioFun_model m p (x : Pm) hxpos
  have hd : HasFDerivAt (fun y : Pm ↦ Real.arsinh (y.fst p / y.snd))
      ((Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ •
        ((x : Pm).snd⁻¹ • coordCLM m p - ((x : Pm).fst p / (x : Pm).snd ^ 2) •
          WithLp.sndL 2 ℝ Em ℝ)) (x : Pm) := by
    have hcomp := (Real.hasDerivAt_arsinh ((x : Pm).fst p / (x : Pm).snd)).comp_hasFDerivAt
      (x : Pm) hrat
    refine hcomp.congr_fderiv ?_
    congr 2
    simp [ratioFun, coordFun, TauCeti.UpperHalfSpace.snd_coe]
  have heq : arsinhRatioFun m p =
      (fun y : Pm ↦ Real.arsinh (y.fst p / y.snd)) ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ by simp [arsinhRatioFun, ratioFun, coordFun, TauCeti.UpperHalfSpace.snd_coe]
  rw [heq, mvfderiv_upperHalfSpace_comp_coe hd.differentiableAt, hd.fderiv]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  cases i with
  | inl q =>
    simp only [tangentSpaceCastModel_uhsFrame_inl, smul_apply, sub_apply, coordCLM_apply,
      WithLp.sndL_apply, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, mul_zero, sub_zero,
      TauCeti.UpperHalfSpace.snd_coe]
    split_ifs with h
    · rw [mul_one, inv_mul_cancel₀ hht, mul_one]
    · simp
  | inr u =>
    cases u
    simp only [tangentSpaceCastModel_uhsFrame_inr, smul_apply, sub_apply, coordCLM_apply,
      WithLp.sndL_apply, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      PiLp.zero_apply, smul_zero, mul_zero, zero_sub,
      TauCeti.UpperHalfSpace.snd_coe, smul_eq_mul]
    change _ = -(coordFun m p x / TauCeti.UpperHalfSpace.height x /
      Real.sqrt (1 + ratioFun m p x ^ 2))
    dsimp [coordFun]
    field_simp [hht]

/-- `‖∇(arsinh (x_p / x_n))‖² = 1`. -/
theorem norm_sq_mgradient_arsinhRatioFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    ‖mgradient Jm (arsinhRatioFun m p) x‖ ^ 2 = 1 := by
  rw [← (uhsFrame m x).sum_sq_norm_inner_left]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_mgradient_arsinhRatioFun_uhsFrame, Real.norm_eq_abs, sq_abs]
  have hsum : (∑ q : Fin m, (if p = q then (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ else 0) ^ 2) =
      ((Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹) ^ 2 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp.symm]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  rw [hsum]
  have hpos : 0 < 1 + ratioFun m p x ^ 2 := by positivity
  rw [inv_pow, neg_sq, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']

/-- `⟪∇(arsinh (x_p / x_n)), ∇u⟫ = (1 + v_p²)^(-1/2) (x_n ∂_p u - v_p x_n ∂_n u)`. -/
theorem inner_mgradient_arsinhRatioFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em)
    {u : TauCeti.UpperHalfSpace Em → ℝ} :
    inner ℝ (mgradient Jm (arsinhRatioFun m p) x) (mgradient Jm u x) =
      (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ *
        (inner ℝ (mgradient Jm u x) (uhsFrame m x (Sum.inl p)) -
          ratioFun m p x * inner ℝ (mgradient Jm u x) (uhsFrame m x (Sum.inr ()))) := by
  rw [← (uhsFrame m x).sum_inner_mul_inner]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_mgradient_arsinhRatioFun_uhsFrame]
  have hsum : (∑ q : Fin m,
        (if p = q then (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ else 0) *
          inner ℝ (uhsFrame m x (Sum.inl q)) (mgradient Jm u x)) =
      (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ *
        inner ℝ (uhsFrame m x (Sum.inl p)) (mgradient Jm u x) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp only [hqp.symm, ↓reduceIte, zero_mul]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  rw [hsum, real_inner_comm (mgradient Jm u x), real_inner_comm (mgradient Jm u x)]
  ring

/-- `Δ_g (arsinh (x_p / x_n)) = m * v_p / √(1 + v_p²)`. -/
theorem laplaceBeltrami_arsinhRatioFun (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (arsinhRatioFun m p) x =
      (m : ℝ) * (ratioFun m p x / Real.sqrt (1 + ratioFun m p x ^ 2)) := by
  let φ : Pm → ℝ := fun q ↦ Real.arsinh (q.fst p / q.snd)
  have heq : arsinhRatioFun m p = φ ∘ TauCeti.UpperHalfSpace.coe :=
    funext fun y ↦ by simp [arsinhRatioFun, ratioFun, coordFun, TauCeti.UpperHalfSpace.snd_coe, φ]
  have hopen : IsOpen {q : Pm | 0 < q.snd} :=
    isOpen_lt continuous_const (WithLp.sndL 2 ℝ Em ℝ).continuous
  have hφ_cont : ContDiffOn ℝ 2 φ {q : Pm | 0 < q.snd} := by
    have hrat_on : ContDiffOn ℝ 2 (fun q : Pm ↦ q.fst p / q.snd) {q : Pm | 0 < q.snd} :=
      ((coordCLM m p).contDiff.contDiffOn.congr fun y _ ↦ (coordCLM_apply m p y).symm).div
        (WithLp.sndL 2 ℝ Em ℝ).contDiff.contDiffOn fun y (hy : 0 < y.snd) ↦ hy.ne'
    exact (Real.contDiff_arsinh.of_le le_top).comp_contDiffOn hrat_on
  have hx_mem : (x : Pm) ∈ {q : Pm | 0 < q.snd} := by
    simpa using TauCeti.UpperHalfSpace.height_pos x
  have hx_pos : 0 < (x : Pm).snd := hx_mem
  have hφ_at : ContDiffAt ℝ 2 φ (x : Pm) := hφ_cont.contDiffAt (hopen.mem_nhds hx_mem)
  rw [heq, laplaceBeltrami_upperHalfSpace_comp_coe hφ_at, finrank_euclideanSpace_fin]
  have hfderiv_y : ∀ y ∈ {q : Pm | 0 < q.snd},
      fderiv ℝ φ y = (Real.sqrt (1 + (y.fst p / y.snd) ^ 2))⁻¹ •
        (y.snd⁻¹ • coordCLM m p - (y.fst p / y.snd ^ 2) • WithLp.sndL 2 ℝ Em ℝ) :=
    fun y hy ↦ by
      dsimp only [φ]
      exact ((Real.hasDerivAt_arsinh (y.fst p / y.snd)).comp_hasFDerivAt y
        (hasFDerivAt_ratioFun_model m p y hy)).fderiv
  have hrad_inv_eq : ∀ y : Pm, 0 < y.snd →
      (Real.sqrt (1 + (y.fst p / y.snd) ^ 2))⁻¹ * y.snd⁻¹ =
        (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹ := fun y hy ↦ by
    have h1 : Real.sqrt (1 + (y.fst p / y.snd) ^ 2) * y.snd =
        Real.sqrt (y.snd ^ 2 + y.fst p ^ 2) := by
      calc Real.sqrt (1 + (y.fst p / y.snd) ^ 2) * y.snd
          = Real.sqrt (1 + (y.fst p / y.snd) ^ 2) * Real.sqrt (y.snd ^ 2) := by
            rw [Real.sqrt_sq hy.le]
        _ = Real.sqrt ((1 + (y.fst p / y.snd) ^ 2) * y.snd ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (y.snd ^ 2 + y.fst p ^ 2) := by
            congr 1; field_simp [hy.ne']
    rw [← mul_inv, h1]
  have hgrad_diff : DifferentiableAt ℝ (fderiv ℝ φ) (x : Pm) :=
    (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap_x : Δ φ (x : Pm) =
      (TauCeti.UpperHalfSpace.height x)⁻¹ ^ 2 *
        (ratioFun m p x / Real.sqrt (1 + ratioFun m p x ^ 2)) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (uhsBasis m) hgrad_diff]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    have hinl_ne : ∀ q : Fin m, q ≠ p →
        fderiv ℝ (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inl q))) (x : Pm)
          (uhsBasis m (Sum.inl q)) = 0 := fun q hqp ↦ by
      have hev : (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inl q))) =ᶠ[𝓝 (x : Pm)] 0 := by
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        simp [hfderiv_y y hy, coordCLM_apply, uhsBasis_inl, hqp]
      rw [hev.fderiv_eq]
      simp
    have hpos : 0 < (x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2 := by
      have := sq_pos_of_pos hx_pos
      positivity
    have hcoord : HasFDerivAt (fun y : Pm ↦ y.fst p) (coordCLM m p) (x : Pm) := by
      have heq' : (fun y : Pm ↦ y.fst p) = coordCLM m p :=
        funext fun y ↦ (coordCLM_apply m p y).symm
      rw [heq']; exact (coordCLM m p).hasFDerivAt
    have hsnd : HasFDerivAt (fun y : Pm ↦ y.snd) (WithLp.sndL 2 ℝ Em ℝ) (x : Pm) :=
      (WithLp.sndL 2 ℝ Em ℝ).hasFDerivAt
    let invSqrt : ℝ → ℝ := fun s ↦ (Real.sqrt s)⁻¹
    have hinv_rad : HasFDerivAt (fun y : Pm ↦ (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹)
        ((-(2⁻¹) * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3) •
          ((2 * (x : Pm).snd) • WithLp.sndL 2 ℝ Em ℝ + (2 * (x : Pm).fst p) • coordCLM m p))
        (x : Pm) := by
      have hA : HasFDerivAt (fun y : Pm ↦ y.snd ^ 2)
          ((2 * (x : Pm).snd) • WithLp.sndL 2 ℝ Em ℝ) (x : Pm) := by
        refine ((hasDerivAt_pow 2 (x : Pm).snd).comp_hasFDerivAt (x : Pm) hsnd).congr_fderiv ?_
        ext v; simp
      have hB : HasFDerivAt (fun y : Pm ↦ y.fst p ^ 2)
          ((2 * (x : Pm).fst p) • coordCLM m p) (x : Pm) := by
        refine ((hasDerivAt_pow 2 ((x : Pm).fst p)).comp_hasFDerivAt (x : Pm)
          hcoord).congr_fderiv ?_
        ext v; simp
      have hsq_sum : HasFDerivAt (fun y : Pm ↦ y.snd ^ 2 + y.fst p ^ 2)
          ((2 * (x : Pm).snd) • WithLp.sndL 2 ℝ Em ℝ + (2 * (x : Pm).fst p) • coordCLM m p)
          (x : Pm) := by
        have h0 := hA.add hB
        have heq_sum : ((fun y : Pm ↦ y.snd ^ 2) + fun y : Pm ↦ y.fst p ^ 2) =
            fun y : Pm ↦ y.snd ^ 2 + y.fst p ^ 2 := by ext y; rfl
        rw [heq_sum] at h0
        exact h0
      have hrad_deriv : HasDerivAt invSqrt
          (-(2⁻¹) * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3)
          ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2) := by
        have h1 := ((hasDerivAt_id ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2)).sqrt
          hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
        refine h1.congr_deriv ?_
        have hsne : Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr hpos).ne'
        simp only [id_eq]
        field_simp [hsne]
      have hrad_comp : HasFDerivAt
          (invSqrt ∘ fun y : Pm ↦ y.snd ^ 2 + y.fst p ^ 2)
          ((-(2⁻¹) * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3) •
            ((2 * (x : Pm).snd) • WithLp.sndL 2 ℝ Em ℝ + (2 * (x : Pm).fst p) • coordCLM m p))
          (x : Pm) :=
        hrad_deriv.comp_hasFDerivAt (x : Pm) hsq_sum
      exact hrad_comp
    have hinl_p : fderiv ℝ (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inl p))) (x : Pm)
        (uhsBasis m (Sum.inl p)) =
        -(x : Pm).fst p * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3 := by
      have hev : (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inl p))) =ᶠ[𝓝 (x : Pm)]
          fun y : Pm ↦ (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹ := by
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        rw [hfderiv_y y hy]
        simp only [smul_apply, sub_apply, coordCLM_apply, WithLp.sndL_apply, uhsBasis_inl,
          WithLp.toLp_fst, WithLp.toLp_snd, EuclideanSpace.single, PiLp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero]
        exact hrad_inv_eq y hy
      rw [hev.fderiv_eq, hinv_rad.fderiv]
      simp only [smul_apply, add_apply, WithLp.sndL_apply, coordCLM_apply, uhsBasis_inl,
        WithLp.toLp_fst, WithLp.toLp_snd, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_zero, zero_add, mul_one]
      ring
    have hinr : fderiv ℝ (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inr ()))) (x : Pm)
        (uhsBasis m (Sum.inr ())) =
        (x : Pm).fst p / (x : Pm).snd ^ 2 *
            (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ +
          (x : Pm).fst p * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3 := by
      have hev : (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inr ()))) =ᶠ[𝓝 (x : Pm)]
          fun y : Pm ↦ -(y.fst p / y.snd) * (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹ := by
        filter_upwards [hopen.mem_nhds hx_mem] with y hy
        rw [hfderiv_y y hy]
        simp only [smul_apply, sub_apply, coordCLM_apply, WithLp.sndL_apply, uhsBasis_inr,
          WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, smul_eq_mul]
        have heq_rad := hrad_inv_eq y hy
        calc (Real.sqrt (1 + (y.fst p / y.snd) ^ 2))⁻¹ *
              (y.snd⁻¹ * 0 - y.fst p / y.snd ^ 2 * 1)
            = -(y.fst p / y.snd) * ((Real.sqrt (1 + (y.fst p / y.snd) ^ 2))⁻¹ * y.snd⁻¹) := by
                field_simp [hy.ne']; ring
          _ = -(y.fst p / y.snd) * (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹ := by rw [heq_rad]
      have hmul := (hasFDerivAt_ratioFun_model m p (x : Pm) hx_pos).neg.mul hinv_rad
      have heq_prod :
          ((-fun y : Pm ↦ y.fst p / y.snd) *
              fun y : Pm ↦ (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹) =
            fun y : Pm ↦ -(y.fst p / y.snd) * (Real.sqrt (y.snd ^ 2 + y.fst p ^ 2))⁻¹ := by
        ext y; rfl
      rw [heq_prod] at hmul
      rw [hev.fderiv_eq, hmul.fderiv]
      simp only [add_apply, neg_apply, Pi.neg_apply, smul_apply, sub_apply, WithLp.sndL_apply,
        coordCLM_apply, uhsBasis_inr, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply,
        smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub]
      field_simp [hx_pos.ne']
      ring
    have hsum : (∑ q : Fin m,
          fderiv ℝ (fun y : Pm ↦ fderiv ℝ φ y (uhsBasis m (Sum.inl q))) (x : Pm)
            (uhsBasis m (Sum.inl q))) =
        -(x : Pm).fst p * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3 := by
      rw [Finset.sum_eq_single p]
      · exact hinl_p
      · intro q _ hqp; exact hinl_ne q hqp
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    rw [hsum, hinr]
    have hrad := hrad_inv_eq (x : Pm) hx_pos
    have heq_snd : (x : Pm).snd = TauCeti.UpperHalfSpace.height x :=
      TauCeti.UpperHalfSpace.snd_coe x
    have heq_fst : (x : Pm).fst p = coordFun m p x := rfl
    calc -(x : Pm).fst p * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3 +
          ((x : Pm).fst p / (x : Pm).snd ^ 2 *
              (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ +
            (x : Pm).fst p * (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ ^ 3)
        = (x : Pm).fst p / (x : Pm).snd ^ 2 *
            (Real.sqrt ((x : Pm).snd ^ 2 + (x : Pm).fst p ^ 2))⁻¹ := by ring
      _ = (x : Pm).fst p / (x : Pm).snd ^ 2 *
            ((Real.sqrt (1 + ((x : Pm).fst p / (x : Pm).snd) ^ 2))⁻¹ * (x : Pm).snd⁻¹) := by
          rw [hrad]
      _ = (TauCeti.UpperHalfSpace.height x)⁻¹ ^ 2 *
            (ratioFun m p x / Real.sqrt (1 + ratioFun m p x ^ 2)) := by
          dsimp only [ratioFun]; rw [heq_fst, heq_snd]
          field_simp [(TauCeti.UpperHalfSpace.height_pos x).ne']
  have hfderiv_inr : fderiv ℝ φ (x : Pm) (WithLp.toLp 2 (0, 1)) =
      -(TauCeti.UpperHalfSpace.height x)⁻¹ *
        (ratioFun m p x / Real.sqrt (1 + ratioFun m p x ^ 2)) := by
    rw [hfderiv_y (x : Pm) hx_mem]
    simp only [smul_apply, sub_apply, coordCLM_apply, WithLp.sndL_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, PiLp.zero_apply, smul_eq_mul]
    have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
      (TauCeti.UpperHalfSpace.height_pos x).ne'
    dsimp [ratioFun, coordFun]
    rw [TauCeti.UpperHalfSpace.snd_coe]
    field_simp [hht]
    ring
  rw [hlap_x, hfderiv_inr]
  have hht : TauCeti.UpperHalfSpace.height x ≠ 0 :=
    (TauCeti.UpperHalfSpace.height_pos x).ne'
  field_simp [hht]
  ring

/-- `Δ_g (arsinh (x_p / x_n)) = m * sinh(f_p) / cosh(f_p)`. -/
theorem laplaceBeltrami_arsinhRatioFun_eq_tanh (p : Fin m) (x : TauCeti.UpperHalfSpace Em) :
    laplaceBeltrami Jm (arsinhRatioFun m p) x =
      (m : ℝ) * (Real.sinh (arsinhRatioFun m p x) / Real.cosh (arsinhRatioFun m p x)) := by
  rw [laplaceBeltrami_arsinhRatioFun, arsinhRatioFun, Real.sinh_arsinh, Real.cosh_arsinh]

/-- `⟪∇(arsinh (x_p / x_n)), ∇(Δ_g (arsinh (x_p / x_n)))⟫ = m / (1 + v_p²)`. -/
theorem inner_mgradient_arsinhRatioFun_laplaceBeltrami (p : Fin m)
    (x : TauCeti.UpperHalfSpace Em) :
    inner ℝ (mgradient Jm (arsinhRatioFun m p) x)
        (mgradient Jm (laplaceBeltrami Jm (arsinhRatioFun m p)) x) =
      (m : ℝ) / (1 + ratioFun m p x ^ 2) := by
  have heq : laplaceBeltrami Jm (arsinhRatioFun m p) =
      fun y ↦ (m : ℝ) * Real.tanh (arsinhRatioFun m p y) := funext fun y ↦ by
    rw [laplaceBeltrami_arsinhRatioFun_eq_tanh, Real.tanh_eq_sinh_div_cosh]
  have hdtanh : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * Real.tanh s)
      ((m : ℝ) / Real.cosh (arsinhRatioFun m p x) ^ 2) (arsinhRatioFun m p x) := by
    have h1 : HasDerivAt Real.tanh (Real.cosh (arsinhRatioFun m p x) ^ 2)⁻¹
        (arsinhRatioFun m p x) := by
      have hdiv := (Real.hasDerivAt_sinh (arsinhRatioFun m p x)).div
        (Real.hasDerivAt_cosh (arsinhRatioFun m p x)) (Real.cosh_pos _).ne'
      have heq_t : Real.sinh / Real.cosh = Real.tanh :=
        funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm
      rw [heq_t] at hdiv
      refine hdiv.congr_deriv ?_
      have hcs := Real.cosh_sq_sub_sinh_sq (arsinhRatioFun m p x)
      field_simp [(Real.cosh_pos _).ne']
      linarith
    simpa [div_eq_mul_inv] using h1.const_mul (m : ℝ)
  have hgrad : mgradient Jm (laplaceBeltrami Jm (arsinhRatioFun m p)) x =
      ((m : ℝ) / Real.cosh (arsinhRatioFun m p x) ^ 2) • mgradient Jm (arsinhRatioFun m p) x := by
    rw [heq]
    exact mgradient_comp_hasDerivAt hdtanh
      ((contMDiff_arsinhRatioFun m p).mdifferentiable (by simp) x)
  rw [hgrad, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sq_mgradient_arsinhRatioFun, mul_one, arsinhRatioFun, Real.cosh_arsinh,
    Real.sq_sqrt (by positivity)]

end UpperHalfSpaceFrameAndTestFunctions

/-! ### Section 4: Riemannian Volume and Local Instances on `UpperHalfSpace` -/

section UpperHalfSpaceVolume

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- `UpperHalfSpace E` is locally compact. -/
scoped instance instLocallyCompactSpaceUpperHalfSpace :
    LocallyCompactSpace (TauCeti.UpperHalfSpace E) :=
  (TauCeti.isOpenEmbedding_upperHalfSpace_coe (E := E)).locallyCompactSpace

/-- `UpperHalfSpace E` is `σ`-compact. -/
scoped instance instSigmaCompactSpaceUpperHalfSpace :
    SigmaCompactSpace (TauCeti.UpperHalfSpace E) := by
  have : LocallyCompactSpace (TauCeti.UpperHalfSpace E) :=
    instLocallyCompactSpaceUpperHalfSpace
  have : SecondCountableTopology (TauCeti.UpperHalfSpace E) :=
    (TauCeti.isOpenEmbedding_upperHalfSpace_coe (E := E)).isEmbedding.secondCountableTopology
  exact inferInstance

/-- Borel measurable space on `UpperHalfSpace E`. -/
scoped instance instMeasurableSpaceUpperHalfSpace :
    MeasurableSpace (TauCeti.UpperHalfSpace E) :=
  borel (TauCeti.UpperHalfSpace E)

/-- `UpperHalfSpace E` is a Borel space. -/
scoped instance instBorelSpaceUpperHalfSpace :
    BorelSpace (TauCeti.UpperHalfSpace E) :=
  ⟨rfl⟩

end

/-- `TauCeti.riemannianVolume J (UpperHalfSpace E)` coincides with
`TauCeti.upperHalfSpaceVolume`. -/
theorem riemannianVolume_upperHalfSpace_eq_upperHalfSpaceVolume
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (TauCeti.UpperHalfSpace E)] [BorelSpace (TauCeti.UpperHalfSpace E)] :
    TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (E × ℝ)) (TauCeti.UpperHalfSpace E) =
      TauCeti.upperHalfSpaceVolume (E := E) :=
  rfl

/-- Integral of a nonnegative measurable function over `UpperHalfSpace E` against hyperbolic
Riemannian volume equals its Lebesgue integral on `{p : P | 0 < p.snd}` with weight
`p.snd⁻¹ ^ (finrank ℝ E + 1)`. -/
theorem lintegral_riemannianVolume_upperHalfSpace
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (TauCeti.UpperHalfSpace E)] [BorelSpace (TauCeti.UpperHalfSpace E)]
    {f : WithLp 2 (E × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : TauCeti.UpperHalfSpace E, f (x : WithLp 2 (E × ℝ))
        ∂TauCeti.riemannianVolume 𝓘(ℝ, WithLp 2 (E × ℝ)) (TauCeti.UpperHalfSpace E) =
      ∫⁻ p in {p : WithLp 2 (E × ℝ) | 0 < p.snd},
        ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ E + 1)) * f p ∂volume := by
  let P : Type _ := WithLp 2 (E × ℝ)
  have hmap : Measure.map (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace E → P)
        (TauCeti.riemannianVolume 𝓘(ℝ, P) (TauCeti.UpperHalfSpace E)) =
      (volume : Measure P).withDensity
        (fun p : P ↦ if 0 < p.snd then
          ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ E + 1)) else 0) := by
    ext s hs
    have hpre : MeasurableSet (TauCeti.UpperHalfSpace.coe ⁻¹' s) :=
      hs.preimage TauCeti.UpperHalfSpace.contMDiff_coe.continuous.measurable
    rw [Measure.map_apply TauCeti.UpperHalfSpace.contMDiff_coe.continuous.measurable hs,
      riemannianVolume_upperHalfSpace_eq_upperHalfSpaceVolume E,
      TauCeti.upperHalfSpaceVolume_eq_lintegral hpre]
    have himg : TauCeti.UpperHalfSpace.coe ''
          (TauCeti.UpperHalfSpace.coe ⁻¹' s : Set (TauCeti.UpperHalfSpace E)) =
        s ∩ {p : P | 0 < p.snd} := by
      ext p; simp only [mem_image, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, show 0 < (x : P).snd by
          rw [TauCeti.UpperHalfSpace.snd_coe]
          exact TauCeti.UpperHalfSpace.height_pos x⟩
      · rintro ⟨hps, hp⟩
        refine ⟨TauCeti.UpperHalfSpace.mk p hp, ?_, TauCeti.UpperHalfSpace.coe_mk p hp⟩
        rw [TauCeti.UpperHalfSpace.coe_mk p hp]
        exact hps
    have hopen : MeasurableSet {p : P | 0 < p.snd} :=
      (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).measurableSet
    rw [himg, withDensity_apply _ hs, Set.inter_comm, ← MeasureTheory.setLIntegral_indicator hopen]
    refine setLIntegral_congr_fun hs (fun p _ ↦ ?_)
    by_cases hp : 0 < p.snd <;> simp [hp, indicator]
  rw [← lintegral_map hf TauCeti.UpperHalfSpace.contMDiff_coe.continuous.measurable, hmap]
  have hmeas_w : Measurable (fun p : P ↦ if 0 < p.snd then
      ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ E + 1)) else 0) := by
    have hpos_meas : MeasurableSet {p : P | 0 < p.snd} :=
      (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).measurableSet
    refine Measurable.ite hpos_meas ?_ measurable_const
    exact (((WithLp.sndL 2 ℝ E ℝ).continuous.measurable.inv.pow_const _)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_w hf]
  have hopen : MeasurableSet {p : P | 0 < p.snd} :=
    (isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).measurableSet
  rw [← lintegral_indicator hopen]
  congr 1; ext p; by_cases hp : 0 < p.snd <;> simp [hp, indicator]

end UpperHalfSpaceVolume

end Papers.arxiv_2604_20343

end
