module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Algebra
public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint
public import Papers.arxiv_2610_10813.TransportedFlow
public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.Flow.Basic

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Geometry.GeometricFlowsMinMax.SeeleyExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Adapted Frame, Chart, Dual Coframe, and Flow Transport (`arXiv:2610.10813`)

Formalization of Lemma `lem:adapted` (straightening of the reference control, dual coframe
`\label{eq:coframe}`, affine abnormal coordinate `\label{eq:alinear}`, uniform `C^3` bounds, and
localization) together with the transported fields `\label{eq:X1_identity}` and adapted endpoint
map `\label{eq:SLCEndpoint}` of Boarotto (*Strong Legendre regularity and short-time analysis of
abnormal curves*, `arXiv:2610.10813`), using standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 3.2 and Section 3.3.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Canonical Euclidean chart model and local time-coordinate straightening helpers -/

section ChartModel

/-- Canonical continuous linear equivalence between a finite-dimensional real normed space `E`
and `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
def modelChartEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv
  ).toContinuousLinearEquiv

lemma modelChartEquiv_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    modelChartEquiv E =
      ((Module.finBasis ℝ E).equivFun.trans
        (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv
      ).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
lemma modelChartEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) (i : Fin (Module.finrank ℝ E)) :
    modelChartEquiv E v i = (Module.finBasis ℝ E).repr v i := by
  simp [modelChartEquiv]

/-- Fixed base chart `κ : M → ℝ^n` centered around `q₀`. -/
def adaptedBaseChart {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M) (x : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  modelChartEquiv E (extChartAt I q₀ x)

lemma adaptedBaseChart_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M) :
    adaptedBaseChart I q₀ = fun x ↦ modelChartEquiv E (extChartAt I q₀ x) := by
  rfl

@[simp, grind =]
lemma adaptedBaseChart_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ x : M) :
    adaptedBaseChart I q₀ x = modelChartEquiv E (extChartAt I q₀ x) := by
  rfl

/-- Inverse of the base chart `κ⁻¹ : ℝ^n → M`. -/
def adaptedBaseChartSymm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : M :=
  (extChartAt I q₀).symm ((modelChartEquiv E).symm z)

lemma adaptedBaseChartSymm_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M) :
    adaptedBaseChartSymm I q₀ =
      fun z ↦ (extChartAt I q₀).symm ((modelChartEquiv E).symm z) := by
  rfl

@[simp, grind =]
lemma adaptedBaseChartSymm_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    adaptedBaseChartSymm I q₀ z = (extChartAt I q₀).symm ((modelChartEquiv E).symm z) := by
  rfl

/-- Coordinate expression of a vector field `V` in the Euclidean space `ℝ^n` via
`adaptedBaseChart I q₀`. -/
def chartFieldCoord {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (V : (x : M) → TangentSpace I x)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  modelChartEquiv E (chartField I q₀ V ((modelChartEquiv E).symm z))

lemma chartFieldCoord_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (V : (x : M) → TangentSpace I x) :
    chartFieldCoord I q₀ V =
      fun z ↦ modelChartEquiv E (chartField I q₀ V ((modelChartEquiv E).symm z)) := by
  rfl

@[simp, grind =]
lemma chartFieldCoord_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (V : (x : M) → TangentSpace I x)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ V z =
      modelChartEquiv E (chartField I q₀ V ((modelChartEquiv E).symm z)) := by
  rfl

lemma chartFieldCoord_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ (0 : (x : M) → TangentSpace I x) z = 0 := by
  rw [chartFieldCoord_apply, chartField_apply, VectorField.mpullback_zero, Pi.zero_apply]
  exact map_zero (modelChartEquiv E)

lemma chartFieldCoord_add {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M)
    (V W : (x : M) → TangentSpace I x)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ (V + W) z =
      chartFieldCoord I q₀ V z + chartFieldCoord I q₀ W z := by
  simp only [chartFieldCoord_apply, chartField_apply, VectorField.mpullback_add_apply]
  exact (modelChartEquiv E).map_add _ _

lemma chartFieldCoord_smul {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M) (a : ℝ)
    (V : (x : M) → TangentSpace I x)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ (a • V) z = a • chartFieldCoord I q₀ V z := by
  simp only [chartFieldCoord_apply, chartField_apply, VectorField.mpullback_const_smul_apply]
  exact (modelChartEquiv E).map_smul _ _

lemma chartFieldCoord_controlField {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] {d : ℕ} (q₀ : M)
    (X : Fin d → (x : M) → TangentSpace I x) (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ (controlField X w) z =
      ∑ i : Fin d, w i • chartFieldCoord I q₀ (X i) z := by
  have hcf : chartField I q₀ (controlField X w) ((modelChartEquiv E).symm z) =
      ∑ i : Fin d, w i • chartField I q₀ (X i) ((modelChartEquiv E).symm z) := by
    simp only [chartField_apply, VectorField.mpullback_apply, controlField_apply, map_sum,
      map_smul]
    rfl
  rw [chartFieldCoord_apply, hcf]
  simp only [map_sum, map_smul, chartFieldCoord_apply]

section ChartFieldCoordProps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma contDiffOn_chartField_local {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartField I x₀ V) (extChartAt I x₀).target := by
  rw [chartField_def]
  exact ((hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm (x := x₀)
    (n := ∞) (m := ∞) le_rfl).congr_mono (fun _ _ ↦ rfl)
    (by rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq])

lemma contDiffOn_chartFieldCoord {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (q₀ : M) :
    ContDiffOn ℝ ∞ (chartFieldCoord I q₀ V)
      ((modelChartEquiv E).symm ⁻¹' (extChartAt I q₀).target) :=
  (modelChartEquiv E).contDiff.comp_contDiffOn
    ((contDiffOn_chartField_local hV q₀).comp (modelChartEquiv E).symm.contDiff.contDiffOn
      fun _ hz ↦ hz)

lemma chartFieldCoord_lieBracket {V W : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (hW : ContMDiff I I.tangent ∞ (T% W))
    (q₀ : M) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm z ∈ (extChartAt I q₀).target) :
    VectorField.lieBracket ℝ (chartFieldCoord I q₀ V) (chartFieldCoord I q₀ W) z =
      chartFieldCoord I q₀ (VectorField.mlieBracket I V W) z := by
  let Φ := modelChartEquiv E
  let y : E := Φ.symm z
  have hy_open : (extChartAt I q₀).target ∈ 𝓝 y :=
    (isOpen_extChartAt_target (I := I) q₀).mem_nhds hz
  have hV_diff : DifferentiableAt ℝ (chartField I q₀ V) y :=
    ((contDiffOn_chartField_local hV q₀).contDiffAt hy_open).differentiableAt (by simp)
  have hW_diff : DifferentiableAt ℝ (chartField I q₀ W) y :=
    ((contDiffOn_chartField_local hW q₀).contDiffAt hy_open).differentiableAt (by simp)
  have hfV : fderiv ℝ (chartFieldCoord I q₀ V) z =
      Φ.toContinuousLinearMap.comp
        ((fderiv ℝ (chartField I q₀ V) y).comp Φ.symm.toContinuousLinearMap) := by
    have h0 : chartFieldCoord I q₀ V = Φ ∘ chartField I q₀ V ∘ Φ.symm := rfl
    rw [h0]; exact (Φ.hasFDerivAt.comp z (hV_diff.hasFDerivAt.comp z Φ.symm.hasFDerivAt)).fderiv
  have hfW : fderiv ℝ (chartFieldCoord I q₀ W) z =
      Φ.toContinuousLinearMap.comp
        ((fderiv ℝ (chartField I q₀ W) y).comp Φ.symm.toContinuousLinearMap) := by
    have h0 : chartFieldCoord I q₀ W = Φ ∘ chartField I q₀ W ∘ Φ.symm := rfl
    rw [h0]; exact (Φ.hasFDerivAt.comp z (hW_diff.hasFDerivAt.comp z Φ.symm.hasFDerivAt)).fderiv
  have hlb_chart : VectorField.lieBracket ℝ (chartField I q₀ V) (chartField I q₀ W) y =
      chartField I q₀ (VectorField.mlieBracket I V W) y := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I q₀).symm y := by
      simpa only [I.range_eq_univ, contMDiffWithinAt_univ] using
        contMDiffWithinAt_extChartAt_symm_range q₀ hz
    have hmp := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
      ((hV _).mdifferentiableAt (by simp)) ((hW _).mdifferentiableAt (by simp))
      hsymm_cd (by simp)
    rw [VectorField.mlieBracket_eq_lieBracket] at hmp
    have hch : ∀ U : (x : M) → TangentSpace I x,
        chartField I q₀ U = VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I q₀).symm U :=
      fun U ↦ funext fun _ ↦ chartField_apply I q₀ U _
    rw [hch V, hch W, hch (VectorField.mlieBracket I V W)]
    exact hmp.symm
  change fderiv ℝ (chartFieldCoord I q₀ W) z (chartFieldCoord I q₀ V z) -
      fderiv ℝ (chartFieldCoord I q₀ V) z (chartFieldCoord I q₀ W z) =
    chartFieldCoord I q₀ (VectorField.mlieBracket I V W) z
  rw [hfV, hfW]
  simp only [chartFieldCoord_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, Φ, y]
  rw [← map_sub (modelChartEquiv E)]
  change modelChartEquiv E (fderiv ℝ (chartField I q₀ W) y (chartField I q₀ V y) -
      fderiv ℝ (chartField I q₀ V) y (chartField I q₀ W y)) =
    modelChartEquiv E (chartField I q₀ (VectorField.mlieBracket I V W) y)
  rw [← (congrFun (VectorField.lieBracket_eq (𝕜 := ℝ)
    (V := chartField I q₀ V) (W := chartField I q₀ W)) y), hlb_chart]

lemma contDiffOn_chartFieldCoord_transportedField [T2Space M]
    {X₁ V : (x : M) → TangentSpace I x} (hX₁ : ContMDiff I I.tangent ∞ (T% X₁))
    (hV : ContMDiff I I.tangent ∞ (T% V)) (q₀ : M) {t : ℝ} {I_t : Set ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hI : IsOpen I_t) (hU : IsOpen U)
    (hUtar : U ⊆ (modelChartEquiv E).symm ⁻¹' (extChartAt I q₀).target)
    (hdom : ∀ τ ∈ I_t, ∀ z ∈ U,
      (τ - t, adaptedBaseChartSymm I q₀ z) ∈ TauCeti.flowDomain X₁) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        chartFieldCoord I q₀ (transportedField X₁ V t p.1) p.2)
      (I_t ×ˢ U) := by
  let U₀ : Set E := (modelChartEquiv E).symm '' U
  have hU₀_open : IsOpen U₀ := (modelChartEquiv E).symm.isOpenMap U hU
  have hU₀_tar : U₀ ⊆ (extChartAt I q₀).target := by
    rintro _ ⟨z, hz, rfl⟩; exact hUtar hz
  have hdom₀ : ∀ τ ∈ I_t, ∀ y ∈ U₀,
      (τ - t, (extChartAt I q₀).symm y) ∈ TauCeti.flowDomain X₁ := by
    rintro τ hτ _ ⟨z, hz, rfl⟩; exact hdom τ hτ z hz
  have hcf := contDiffOn_chartField_transportedField hX₁ hV q₀ hI hU₀_open hU₀_tar hdom₀
  have hmap : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        (p.1, (modelChartEquiv E).symm p.2)) (I_t ×ˢ U) :=
    contDiffOn_fst.prodMk ((modelChartEquiv E).symm.contDiff.contDiffOn.comp contDiffOn_snd
      (mapsTo_univ _ _))
  exact (modelChartEquiv E).contDiff.comp_contDiffOn
    (hcf.comp hmap fun p hp ↦ ⟨hp.1, ⟨p.2, hp.2, rfl⟩⟩)

lemma hasDerivAt_chartFieldCoord_transportedField [T2Space M]
    {X₁ V : (x : M) → TangentSpace I x} (hX₁ : ContMDiff I I.tangent ∞ (T% X₁))
    (hV : ContMDiff I I.tangent ∞ (T% V)) (q₀ : M) {t τ : ℝ}
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm z ∈ (extChartAt I q₀).target)
    (htau : (τ - t, adaptedBaseChartSymm I q₀ z) ∈ TauCeti.flowDomain X₁) :
    HasDerivAt
      (fun s ↦ chartFieldCoord I q₀ (transportedField X₁ V t s) z)
      (chartFieldCoord I q₀ (VectorField.mlieBracket I X₁ (transportedField X₁ V t τ)) z)
      τ :=
  (modelChartEquiv E).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_chartField_transportedField hX₁ hV q₀ hz htau)

omit [I.Boundaryless] [IsManifold I ∞ M] in
lemma eq_of_forall_strongDual_eq_adapted {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : G} (h : ∀ ℓ : StrongDual ℝ G, ℓ x = ℓ y) : x = y := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (x - y)
  have h0 : g (x - y) = 0 := by rw [map_sub, h g, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hg.symm.trans h0))

lemma adaptedBaseChart_controlledCurve_eq_add_integral [T2Space M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b c e : ℝ} {γ : ℝ → M} (x₀ : M)
    (hγ : IsControlledCurve X q₀ u a b γ) (hca : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (hsrc : ∀ τ ∈ Icc c e, γ τ ∈ (extChartAt I x₀).source) :
    ∀ s ∈ Icc c e, adaptedBaseChart I x₀ (γ s) = adaptedBaseChart I x₀ (γ c) +
      ∫ τ in c..s, ∑ i : Fin d, u τ i • chartFieldCoord I x₀ (X i)
        (adaptedBaseChart I x₀ (γ τ)) := by
  rcases (isControlledCurve_iff X q₀ u a b γ).mp hγ with ⟨_, hu, -, hγcont, -⟩
  have hsub := Icc_subset_Icc hca heb
  have h_int_E : IntegrableOn (fun τ ↦ ∑ i : Fin d,
      u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) (Icc c e) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hui := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
      (IntegrableOn.mono_set (hu.integrable one_le_two) hsub)
    have hV : ContinuousOn (fun τ ↦ chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) (Icc c e) :=
      (contDiffOn_chartField_local (hX i) x₀).continuousOn.comp
        ((continuousOn_extChartAt x₀).comp (hγcont.mono hsub) hsrc)
        fun τ hτ ↦ (extChartAt I x₀).map_source (hsrc τ hτ)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
    refine (hui.norm.mul_const (max B 0)).mono'
      (hui.aestronglyMeasurable.smul (hV.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
  intro s hs
  have heq := extChartAt_controlledCurve_eq_add_integral hX x₀ hγ hca hce heb hsrc s hs
  have hint_eq : modelChartEquiv E (∫ τ in c..s,
      ∑ i : Fin d, u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) =
      ∫ τ in c..s, modelChartEquiv E
        (∑ i : Fin d, u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) :=
    ((modelChartEquiv E).toContinuousLinearMap.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (h_int_E.mono_set (Icc_subset_Icc_right hs.2)))).symm
  have hcongr : modelChartEquiv E (extChartAt I x₀ (γ s)) =
      modelChartEquiv E (extChartAt I x₀ (γ c)) +
        ∫ τ in c..s, modelChartEquiv E
          (∑ i : Fin d, u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) := by
    rw [heq, map_add, hint_eq]
  rw [adaptedBaseChart_apply, adaptedBaseChart_apply, hcongr]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [map_sum, map_smul, chartFieldCoord_apply, adaptedBaseChart_apply,
    ContinuousLinearEquiv.symm_apply_apply]

lemma adaptedBaseChart_eta_eq_add_integral [T2Space M] {d : ℕ} (hd : 0 < d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ x₀ : M} {v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t)
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ)
    (hdom : ∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain (X ⟨0, hd⟩))
    (hsrc : ∀ τ ∈ Icc 0 t,
      TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ) ∈ (extChartAt I x₀).source) :
    let X₁ := X ⟨0, hd⟩
    let η : ℝ → M := fun τ ↦ TauCeti.flowOf X₁ (t - τ) (γ τ)
    IntegrableOn (fun τ ↦ ∑ i : Fin d,
      v τ i • chartFieldCoord I x₀ (transportedField X₁ (X i) t τ) (adaptedBaseChart I x₀ (η τ)))
      (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, adaptedBaseChart I x₀ (η s) =
      adaptedBaseChart I x₀ (TauCeti.flowOf X₁ t q₀) +
        ∫ τ in (0 : ℝ)..s, ∑ i : Fin d,
          v τ i • chartFieldCoord I x₀ (transportedField X₁ (X i) t τ)
            (adaptedBaseChart I x₀ (η τ)) := by
  intro X₁ η
  have hX₁ := hX ⟨0, hd⟩
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  have hη_dom : ∀ τ ∈ Icc 0 t, (τ - t, η τ) ∈ TauCeti.flowDomain X₁ := fun τ hτ ↦ by
    simpa only [neg_sub] using TauCeti.neg_mem_flowDomain_flowOf h1 (hdom τ hτ)
  obtain ⟨hγ0, hη_cont, hη_int⟩ :=
    (isControlledCurve_e1_iff_transported hd hX ht hv hdom).mp hγ
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let κ := extChartAt I x₀
  have hW_cont : ∀ i : Fin d, ContinuousOn
      (fun τ ↦ chartFieldCoord I x₀ (transportedField X₁ (X i) t τ) (adaptedBaseChart I x₀ (η τ)))
      (Icc 0 t) := fun i τ₀ hτ₀ ↦ by
    have hD_open : IsOpen (((univ : Set ℝ) ×ˢ ((modelChartEquiv E).symm ⁻¹' κ.target)) ∩
        ((fun p : ℝ × F_κ ↦ (p.1 - t, adaptedBaseChartSymm I x₀ p.2)) ⁻¹'
          TauCeti.flowDomain X₁)) := by
      have h1_open : IsOpen ((univ : Set ℝ) ×ˢ ((modelChartEquiv E).symm ⁻¹' κ.target)) :=
        isOpen_univ.prod
          ((isOpen_extChartAt_target x₀).preimage (modelChartEquiv E).symm.continuous)
      have h2_cont : ContinuousOn (fun p : ℝ × F_κ ↦ (p.1 - t, adaptedBaseChartSymm I x₀ p.2))
          ((univ : Set ℝ) ×ˢ ((modelChartEquiv E).symm ⁻¹' κ.target)) :=
        (continuousOn_fst.sub continuousOn_const).prodMk
          ((continuousOn_extChartAt_symm x₀).comp
            ((modelChartEquiv E).symm.continuous.continuousOn.comp continuousOn_snd
              (mapsTo_univ _ _))
            fun _ hp ↦ hp.2)
      exact h2_cont.isOpen_inter_preimage h1_open (TauCeti.isOpen_flowDomain h1)
    obtain ⟨I_t, U, hI_open, hU_open, hτ₀I, hz₀U, hIU⟩ := isOpen_prod_iff.mp hD_open τ₀
      (adaptedBaseChart I x₀ (η τ₀)) ⟨⟨mem_univ _, by
        rw [adaptedBaseChart_apply, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact κ.map_source (hsrc τ₀ hτ₀)⟩,
        by
          change (τ₀ - t, adaptedBaseChartSymm I x₀ (adaptedBaseChart I x₀ (η τ₀))) ∈
            TauCeti.flowDomain X₁
          rw [adaptedBaseChartSymm_apply, adaptedBaseChart_apply,
            ContinuousLinearEquiv.symm_apply_apply, κ.left_inv (hsrc τ₀ hτ₀)]
          exact hη_dom τ₀ hτ₀⟩
    have hcd := contDiffOn_chartFieldCoord_transportedField hX₁ (hX i) x₀ hI_open hU_open
      (fun z hz ↦ (hIU (mk_mem_prod hτ₀I hz)).1.2)
      (fun τ hτ z hz ↦ (hIU (mk_mem_prod hτ hz)).2)
    exact (hcd.continuousOn.continuousAt ((hI_open.prod hU_open).mem_nhds
      ⟨hτ₀I, hz₀U⟩)).comp_continuousWithinAt (f := fun τ ↦ (τ, adaptedBaseChart I x₀ (η τ)))
      (continuousWithinAt_id.prodMk
        ((modelChartEquiv E).continuous.continuousAt.comp_continuousWithinAt
          ((show ContinuousAt (extChartAt I x₀) (η τ₀) from
            (continuousOn_extChartAt x₀).continuousAt
              ((isOpen_extChartAt_source x₀).mem_nhds (hsrc τ₀ hτ₀))).comp_continuousWithinAt
            (hη_cont τ₀ hτ₀))))
  have hW_int : IntegrableOn (fun τ ↦ ∑ i : Fin d,
      v τ i • chartFieldCoord I x₀ (transportedField X₁ (X i) t τ) (adaptedBaseChart I x₀ (η τ)))
      (Icc 0 t) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hvi := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
      (hv.integrable one_le_two)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW_cont i)
    refine (hvi.norm.mul_const (max B 0)).mono'
      (hvi.aestronglyMeasurable.smul ((hW_cont i).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
  refine ⟨hW_int, fun s hs ↦ ?_⟩
  have hK : IsCompact (κ '' (η '' Icc 0 t)) :=
    (isCompact_Icc.image_of_continuousOn hη_cont).image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono fun _ ⟨τ, hτ, hy⟩ ↦ hy ▸ hsrc τ hτ)
  have hKt : κ '' (η '' Icc 0 t) ⊆ κ.target := by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩; exact κ.map_source (hsrc τ hτ)
  obtain ⟨σ, hσ_sm, hσ_one, hσ_comp, hσ_supp, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) (isOpen_extChartAt_target x₀) hKt
  obtain ⟨U_nhds, hU_open, hKU, hU1⟩ := mem_nhdsSet_iff_exists.mp hσ_one
  refine eq_of_forall_strongDual_eq_adapted fun ℓ ↦ ?_
  let ℓ_E : StrongDual ℝ E := ℓ.comp (modelChartEquiv E).toContinuousLinearMap
  obtain ⟨g, hg_sm, -, -, hg_eq⟩ := TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    ((contMDiff_iff_contDiff.mp hσ_sm).mul ℓ_E.contDiff) hσ_comp.mul_right
    ((tsupport_mul_subset_left (f := σ) (g := ℓ_E)).trans hσ_supp)
  have hg_on : ∀ τ ∈ Icc 0 t, g (η τ) = ℓ (adaptedBaseChart I x₀ (η τ)) := fun τ hτ ↦ by
    have hm : κ (η τ) ∈ κ '' (η '' Icc 0 t) := ⟨η τ, ⟨τ, hτ, rfl⟩, rfl⟩
    have h1 := hg_eq (κ (η τ)) (hKt hm)
    rw [κ.left_inv (hsrc τ hτ)] at h1
    rw [h1, hU1 (hKU hm), one_mul]
    rfl
  have hg_der : ∀ τ ∈ Icc 0 t,
      mvfderiv I g (η τ) (transportedField X₁ (controlField X (v τ)) t τ (η τ)) =
      ℓ (∑ i : Fin d, v τ i •
        chartFieldCoord I x₀ (transportedField X₁ (X i) t τ) (adaptedBaseChart I x₀ (η τ))) := by
    intro τ hτ
    have hzm : κ (η τ) ∈ κ '' (η '' Icc 0 t) := ⟨η τ, ⟨τ, hτ, rfl⟩, rfl⟩
    have hg_ev : (g ∘ κ.symm) =ᶠ[𝓝 (κ (η τ))] ℓ_E := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (hKt hzm),
        hU_open.mem_nhds (hKU hzm)] with y hy_tar hy_U
      change g (κ.symm y) = ℓ_E y
      rw [hg_eq y hy_tar, hU1 hy_U, one_mul]
    have hm_fd : mvfderiv I g (η τ) (transportedField X₁ (controlField X (v τ)) t τ (η τ)) =
        fderiv ℝ (g ∘ κ.symm) (κ (η τ))
          (chartField I x₀ (transportedField X₁ (controlField X (v τ)) t τ) (κ (η τ))) := by
      have hfc := TauCeti.fderivWithin_chart_apply_mpullbackWithin (p := g)
        (U := transportedField X₁ (controlField X (v τ)) t τ) (x := x₀) (hKt hzm)
      rw [κ.left_inv (hsrc τ hτ), I.range_eq_univ, fderivWithin_univ,
        VectorField.mpullbackWithin_univ, ← chartField_apply] at hfc
      exact hfc.symm
    rw [hm_fd, hg_ev.fderiv_eq, ℓ_E.fderiv]
    dsimp only [ℓ_E, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have h_ctrl : transportedField X₁ (controlField X (v τ)) t τ =
        fun x ↦ ∑ i : Fin d, v τ i • transportedField X₁ (X i) t τ x := funext fun x ↦ by
      rw [transportedField_apply, VectorField.mpullback_apply, controlField_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, transportedField_apply]
      rfl
    rw [h_ctrl, show κ (η τ) = (modelChartEquiv E).symm (adaptedBaseChart I x₀ (η τ)) by
      rw [adaptedBaseChart_apply, ContinuousLinearEquiv.symm_apply_apply]]
    congr 1
    have hcf : chartField I x₀
          (fun x ↦ ∑ i : Fin d, v τ i • transportedField X₁ (X i) t τ x)
          ((modelChartEquiv E).symm (adaptedBaseChart I x₀ (η τ))) =
        ∑ i : Fin d, v τ i • chartField I x₀ (transportedField X₁ (X i) t τ)
          ((modelChartEquiv E).symm (adaptedBaseChart I x₀ (η τ))) := by
      simp only [chartField_apply, VectorField.mpullback_apply, map_sum, map_smul]
      rfl
    rw [hcf]
    simp only [map_sum, map_smul, chartFieldCoord_apply]
  have h_eq := hη_int g hg_sm s hs
  have h_0 := hη_int g hg_sm 0 (left_mem_Icc.mpr ht)
  rw [intervalIntegral.integral_same, add_zero] at h_0
  have h_g0 : g (η 0) = ℓ (adaptedBaseChart I x₀ (TauCeti.flowOf X₁ t q₀)) := by
    rw [hg_on 0 (left_mem_Icc.mpr ht), show η 0 = TauCeti.flowOf X₁ t q₀ by
      simp [η, sub_zero, hγ0]]
  rw [hg_on s hs, ← h_0, h_g0] at h_eq
  rw [h_eq, map_add,
    ← ℓ.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hW_int.mono_set (Icc_subset_Icc_right hs.2)))]
  congr 1
  exact intervalIntegral.integral_congr fun τ hτ ↦
    hg_der τ ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩

end ChartFieldCoordProps

end ChartModel

section ConstructionHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma pos_dim_of_unit_control {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu0 : ‖u 0‖ = 1) : 0 < d := by
  by_contra h0
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h0
  have hz : u 0 = 0 := Subsingleton.elim _ _
  rw [hz, norm_zero] at hu0
  exact zero_ne_one hu0

omit [T2Space M] in
private lemma contDiff_bump_smul_chartField_local {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) (ρ : ContDiffBump (extChartAt I x₀ x₀))
    (hρ : closedBall (extChartAt I x₀ x₀) ρ.rOut ⊆ (extChartAt I x₀).target) :
    ContDiff ℝ ∞ (fun z : E ↦ ρ z • chartField I x₀ V z) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : E ↦ ρ z • chartField I x₀ V z) (extChartAt I x₀).target :=
    ρ.contDiff.contDiffOn.smul (contDiffOn_chartField_local hV x₀)
  have h2 : ContDiffOn ℝ ∞ (fun z : E ↦ ρ z • chartField I x₀ V z)
      (closedBall (extChartAt I x₀ x₀) ρ.rOut)ᶜ :=
    (contDiffOn_const (c := (0 : E))).congr fun z hz ↦ by
      rw [ρ.zero_of_le_dist (le_of_not_ge (by simpa using hz)), zero_smul]
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z ∈ closedBall (extChartAt I x₀ x₀) ρ.rOut
  · exact h1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hρ hz))
  · exact h2.contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hz)

private lemma exists_smooth_control_extension {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_sm : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1)) :
    ∃ u_ext : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ u_ext ∧ ∀ t ∈ Icc (0 : ℝ) 1, u_ext t = u t := by
  let U := EuclideanSpace ℝ (Fin d)
  let W : ℝ → Π x : U, TangentSpace 𝓘(ℝ, U) x := fun t _ ↦ u t
  have hW : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, U)) 𝓘(ℝ, U).tangent ∞
      (fun q : ℝ × U ↦ TotalSpace.mk' U q.2 (W q.1 q.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro q hq
    rw [Bundle.contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hu_cmd : ContMDiffWithinAt (𝓘(ℝ).prod 𝓘(ℝ, U)) 𝓘(ℝ, U) ∞
        (fun p : ℝ × U ↦ u p.1) (Icc (0 : ℝ) 1 ×ˢ univ) q :=
      (hu_sm q.1 hq.1).contMDiffWithinAt.comp q contMDiffWithinAt_fst (fun p hp ↦ hp.1)
    refine hu_cmd.congr (fun x _ ↦ ?_) ?_
    · change (trivializationAt U (TangentSpace 𝓘(ℝ, U)) q.2
        (TotalSpace.mk' U x.2 (u x.1))).2 = u x.1
      simp
    · change (trivializationAt U (TangentSpace 𝓘(ℝ, U)) q.2
        (TotalSpace.mk' U q.2 (u q.1))).2 = u q.1
      simp
  obtain ⟨X_ext, hX_cd, hX_eq⟩ := TauCeti.Manifold.exists_contMDiff_extend_vectorField_Icc
    (I := 𝓘(ℝ, U)) (M := U) zero_lt_one hW
  refine ⟨fun t ↦ X_ext t 0, ?_, fun t ht ↦ hX_eq t ht 0⟩
  have h0 : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, U)) ∞ (fun t : ℝ ↦ (t, (0 : U))) :=
    contMDiff_id.prodMk contMDiff_const
  exact contMDiff_iff_contDiff.mp
    ((contMDiff_snd_tangentBundle_modelSpace U 𝓘(ℝ, U) (n := ∞)).comp (hX_cd.comp h0))

/-- Local smooth extension of a unit-speed smooth control along `q` off `[0, t_loc]` to an open
neighborhood `O_loc` of `q₀`, with injectivity of `q` on `[0, t_loc]`. -/
theorem exists_smooth_local_ext_control {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu_sm : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1))
    (hu0 : ‖u 0‖ = 1) (hX_indep : LinearIndependent ℝ (fun i ↦ X i q₀)) :
    ∃ t_loc ∈ Ioc (0 : ℝ) 1, ∃ O_loc : Set M, IsOpen O_loc ∧ q₀ ∈ O_loc ∧
      O_loc ⊆ (extChartAt I q₀).source ∧ (∀ s ∈ Icc 0 t_loc, q s ∈ O_loc) ∧
      Set.InjOn q (Icc 0 t_loc) ∧
      ∃ u_M : M → EuclideanSpace ℝ (Fin d),
        ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ u_M O_loc ∧
        ∀ s ∈ Icc 0 t_loc, u_M (q s) = u s := by
  obtain ⟨u_ext, hu_ext_cd, hu_ext_eq⟩ := exists_smooth_control_extension hu_sm
  let z₀ : E := extChartAt I q₀ q₀
  obtain ⟨ρ₀, hρ₀_tar, -⟩ := TauCeti.exists_contDiffBump_extChartAt_subset (I := I) (x := q₀)
    (isOpen_extChartAt_source (I := I) q₀) (mem_extChartAt_source (I := I) q₀)
  let g_vf : Fin d → E → E := fun i z ↦ ρ₀ z • chartField I q₀ (X i) z
  have hg_cd : ∀ i, ContDiff ℝ ∞ (g_vf i) := fun i ↦
    contDiff_bump_smul_chartField_local (hX i) q₀ ρ₀ hρ₀_tar
  let F_ode : ℝ → E → E := fun τ z ↦ ∑ i : Fin d, u_ext τ i • g_vf i z
  have hF_joint : ContDiff ℝ ∞ (uncurry F_ode) :=
    ContDiff.sum fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
        (hu_ext_cd.comp contDiff_fst)).smul ((hg_cd i).comp contDiff_snd)
  have hF_smooth : ∀ τ ∈ Icc (-1 : ℝ) 1, ContDiff ℝ ∞ (F_ode τ) := fun τ _ ↦
    hF_joint.comp (contDiff_const.prodMk contDiff_id)
  have hF_cont : ContinuousOn (uncurry F_ode) (Icc (-1 : ℝ) 1 ×ˢ univ) :=
    hF_joint.continuous.continuousOn
  have hF_deriv_norm : ∃ K : ℝ, ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z : E, ‖fderiv ℝ (F_ode τ) z‖ ≤ K := by
    let D : ℝ × E → (E →L[ℝ] E) := fun p ↦
      (fderiv ℝ (uncurry F_ode) p).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hD_cont : Continuous D :=
      (((hF_joint.continuous_fderiv (by simp)).comp continuous_id).clm_comp continuous_const)
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod
      (isCompact_closedBall z₀ ρ₀.rOut)).exists_bound_of_continuousOn hD_cont.norm.continuousOn
    refine ⟨max K₀ 0, fun τ hτ z ↦ ?_⟩
    by_cases hz : z ∈ closedBall z₀ ρ₀.rOut
    · have hfd : fderiv ℝ (F_ode τ) z = D (τ, z) :=
        ((hF_joint.differentiable (by simp) (τ, z)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_right τ z)).fderiv
      rw [hfd]
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        (hK₀ (τ, z) ⟨hτ, hz⟩).trans (le_max_left K₀ 0)
    · have h0 : F_ode τ =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        have hρy : ρ₀ y = 0 := ρ₀.zero_of_le_dist hy.le
        simp only [F_ode, g_vf, hρy, zero_smul, smul_zero, Finset.sum_const_zero]
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right K₀ 0
  obtain ⟨K, hK⟩ := hF_deriv_norm
  have hF_lip : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z₁ z₂ : E, ‖F_ode τ z₁ - F_ode τ z₂‖ ≤ K * ‖z₁ - z₂‖ :=
    fun τ hτ z₁ z₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF_smooth τ hτ).differentiable (by simp) z)
      (fun z _ ↦ hK τ hτ z) (mem_univ z₂) (mem_univ z₁)
  let z_ext : ℝ → E := ODE.nonautFlow F_ode (-1) 1 0 z₀
  have hz_cont : ContinuousOn z_ext (Icc (-1 : ℝ) 1) :=
    ODE.continuousOn_nonautFlow (by norm_num) hF_cont hF_lip z₀
  have hz_init : z_ext 0 = z₀ := ODE.nonautFlow_init F_ode (by norm_num) z₀
  have hz_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt z_ext (F_ode s (z_ext s)) s := fun s hs ↦
    ODE.hasDerivAt_nonautFlow (by norm_num) hF_cont hF_lip z₀ hs
  have hz_cd : ContDiffOn ℝ ∞ z_ext (Ioo (-1 : ℝ) 1) := by
    refine contDiffOn_infty.mpr fun n ↦ ?_
    induction n with
    | zero => exact contDiffOn_zero.mpr (hz_cont.mono Ioo_subset_Icc_self)
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
        ⟨fun s hs ↦ (hz_deriv s hs).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h, ?_⟩
      have hder : ContDiffOn ℝ n (fun s ↦ F_ode s (z_ext s)) (Ioo (-1 : ℝ) 1) :=
        (hF_joint.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp_contDiffOn
          (contDiffOn_id.prodMk ih)
      exact hder.congr fun s hs ↦ (hz_deriv s hs).deriv
  let v₀ : E := F_ode 0 z₀
  have hv₀_eq : v₀ = ∑ i : Fin d, u 0 i • X i q₀ := by
    dsimp only [v₀, F_ode, g_vf, z₀]
    rw [hu_ext_eq 0 ⟨le_rfl, zero_le_one⟩]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ρ₀.one_of_mem_closedBall (mem_closedBall_self ρ₀.rIn_pos.le), one_smul]
    congr 1
    rw [chartField_apply, ← VectorField.mpullbackWithin_univ (I := 𝓘(ℝ, E)) (I' := I),
      ← I.range_eq_univ]
    exact VectorField.mpullbackWithin_extChartAt_symm_self (X i) q₀
  have hv₀_ne : v₀ ≠ 0 := by
    rw [hv₀_eq]
    intro hsum
    have hcoef := linearIndependent_iff'.mp hX_indep Finset.univ (fun i ↦ u 0 i) hsum
    have hu_zero : u 0 = 0 := by
      ext i; exact hcoef i (Finset.mem_univ i)
    rw [hu_zero, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨φ₀, _, hφ₀⟩ := exists_dual_vector'' ℝ v₀
  let φ : E →L[ℝ] ℝ := (‖v₀‖⁻¹) • φ₀
  have hφ_v₀ : φ v₀ = 1 := by
    have hn : (‖v₀‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
    simp only [φ, smul_apply, smul_eq_mul]
    have h0 : φ₀ v₀ = ‖v₀‖ := by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hφ₀
    rw [h0, inv_mul_cancel₀ hn]
  let f_imp : ℝ × ℝ → ℝ := fun p ↦ φ (z_ext p.2) - p.1
  have hf_imp_cd : ContDiffOn ℝ ∞ f_imp (univ ×ˢ Ioo (-1 : ℝ) 1) :=
    (φ.contDiff.comp_contDiffOn (hz_cd.comp (contDiffOn_snd (s := univ ×ˢ Ioo (-1 : ℝ) 1))
      fun _ hp ↦ hp.2)).sub contDiffOn_fst
  have hderiv_f : HasDerivAt (fun s ↦ φ (z_ext s)) 1 0 := by
    have h1 := φ.hasFDerivAt.comp_hasDerivAt 0 (hz_deriv 0 (by norm_num))
    simpa only [hz_init, ContinuousLinearMap.comp_apply, Function.comp_def, show F_ode 0 z₀ = v₀
      from rfl, hφ_v₀] using h1
  have h_inv : (fderiv ℝ f_imp (φ z₀, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hslice : fderiv ℝ f_imp (φ z₀, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
        ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro w
      have hf_diff : DifferentiableAt ℝ f_imp (φ z₀, 0) :=
        (hf_imp_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, by norm_num⟩)).differentiableAt (by simp)
      have hslice_deriv : HasDerivAt (fun s ↦ f_imp (φ z₀, s))
          (fderiv ℝ f_imp (φ z₀, 0) (0, 1)) 0 :=
        hf_diff.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) (φ z₀)).prodMk (hasDerivAt_id (0 : ℝ)))
      have hslice_deriv' : HasDerivAt (fun s ↦ f_imp (φ z₀, s)) 1 0 := by
        simpa only [f_imp] using hderiv_f.sub_const (φ z₀)
      have heq1 : fderiv ℝ f_imp (φ z₀, 0) (0, 1) = 1 := hslice_deriv.unique hslice_deriv'
      have hw : w = w • (1 : ℝ) := by simp
      rw [hw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        show ((0, w • (1 : ℝ)) : ℝ × ℝ) = w • (0, 1) by simp, map_smul, heq1, smul_eq_mul,
        mul_one]
      rfl
    rw [hslice]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  obtain ⟨W_σ, hW_open, hW_mem, hσ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hf_imp_cd
      (isOpen_univ.prod isOpen_Ioo) ⟨mem_univ _, by norm_num⟩ (by simp) h_inv
  set σ := (hf_imp_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, by norm_num⟩)).implicitFunction (by simp) h_inv
  have hσ_eq : ∀ᶠ s in 𝓝 (0 : ℝ), σ (φ (z_ext s)) = s := by
    have hev := (hf_imp_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by norm_num⟩)).eventually_apply_eq_iff_implicitFunction (by simp) h_inv
    have hcont_map : ContinuousAt (fun s ↦ (φ (z_ext s), s)) 0 := by
      have hz_at := (hz_cont.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
      exact (φ.continuous.continuousAt.comp hz_at).prodMk continuousAt_id
    have hev' : ∀ᶠ s in 𝓝 (0 : ℝ),
        f_imp (φ (z_ext s), s) = f_imp (φ z₀, 0) ↔ σ (φ (z_ext s)) = s :=
      hcont_map.eventually (by simpa only [hz_init] using hev)
    filter_upwards [hev'] with s hs
    have h0 : f_imp (φ (z_ext s), s) = f_imp (φ z₀, 0) := by simp [f_imp, hz_init]
    exact hs.mp h0
  obtain ⟨δ_σ, hδ_σ, hσ_ball⟩ := Metric.eventually_nhds_iff.mp hσ_eq
  let V₀ : Set M := {y ∈ (extChartAt I q₀).source | extChartAt I q₀ y ∈ ball z₀ ρ₀.rIn}
  have hV₀_open : IsOpen V₀ := (continuousOn_extChartAt q₀).isOpen_inter_preimage
    (isOpen_extChartAt_source q₀) isOpen_ball
  let O_loc : Set M := {y ∈ V₀ | φ (extChartAt I q₀ y) ∈ W_σ}
  have hO_loc_open : IsOpen O_loc := by
    have h_cont_φ : ContinuousOn (fun y ↦ φ (extChartAt I q₀ y)) V₀ :=
      φ.continuous.comp_continuousOn ((continuousOn_extChartAt q₀).mono fun _ hy ↦ hy.1)
    exact h_cont_φ.isOpen_inter_preimage hV₀_open hW_open
  have hq₀_mem : q₀ ∈ O_loc := ⟨⟨mem_extChartAt_source q₀, mem_ball_self ρ₀.rIn_pos⟩, hW_mem⟩
  rcases (isControlledCurve_iff X q₀ u 0 1 q).mp hq with ⟨-, -, hq0, hq_cont, -⟩
  obtain ⟨δ_q, hδ_q, hq_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hq_cont 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hq0 ▸ hO_loc_open.mem_nhds hq₀_mem))
  let t_loc : ℝ := min 1 (min (δ_σ / 2) (min (δ_q / 2) (1 / 2)))
  have ht_pos : 0 < t_loc := lt_min zero_lt_one (lt_min (half_pos hδ_σ) (lt_min (half_pos hδ_q)
    (by norm_num)))
  have ht_le_one : t_loc ≤ 1 := min_le_left _ _
  have hq_Oloc : ∀ s ∈ Icc 0 t_loc, q s ∈ O_loc := fun s hs ↦ by
    refine hq_ball ⟨?_, hs.1, hs.2.trans ht_le_one⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_q))))
  have hq_zext : EqOn (fun s ↦ extChartAt I q₀ (q s)) z_ext (Icc 0 t_loc) := by
    have heq_int := extChartAt_controlledCurve_eq_add_integral hX q₀ hq le_rfl ht_pos.le ht_le_one
      (fun s hs ↦ (hq_Oloc s hs).1.1)
    have hderiv_q : ∀ s ∈ Icc 0 t_loc, HasDerivWithinAt (fun τ ↦ extChartAt I q₀ (q τ))
        (F_ode s (extChartAt I q₀ (q s))) (Icc 0 t_loc) s := fun s hs ↦ by
      let g_rhs : ℝ → E := fun τ ↦
        ∑ i : Fin d, u τ i • chartField I q₀ (X i) (extChartAt I q₀ (q τ))
      have hg_cont : ContinuousOn g_rhs (Icc 0 t_loc) := by
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
        have hui : ContinuousOn (fun τ ↦ u τ i) (Icc 0 t_loc) :=
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
            hu_sm.continuousOn).mono (Icc_subset_Icc_right ht_le_one)
        have hch : ContinuousOn (fun τ ↦ chartField I q₀ (X i) (extChartAt I q₀ (q τ)))
            (Icc 0 t_loc) :=
          (contDiffOn_chartField_local (hX i) q₀).continuousOn.comp
            ((continuousOn_extChartAt q₀).comp (hq_cont.mono (Icc_subset_Icc_right ht_le_one))
              fun τ hτ ↦ (hq_Oloc τ hτ).1.1)
            fun τ hτ ↦ (extChartAt I q₀).map_source (hq_Oloc τ hτ).1.1
        exact hui.smul hch
      let g_clamped : ℝ → E := fun τ ↦ g_rhs (projIcc 0 t_loc ht_pos.le τ)
      have hg_clamped_cont : Continuous g_clamped :=
        hg_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := ht_pos.le)))
          fun τ ↦ (projIcc 0 t_loc ht_pos.le τ).2
      have hprim : HasDerivAt (fun τ ↦ z₀ + ∫ r in (0 : ℝ)..τ, g_clamped r) (g_rhs s) s := by
        simpa only [g_clamped, projIcc_of_mem ht_pos.le hs] using
          (hg_clamped_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add z₀
      have hg_eq_F : g_rhs s = F_ode s (extChartAt I q₀ (q s)) := by
        simp only [F_ode, g_vf, g_rhs, hu_ext_eq s ⟨hs.1, hs.2.trans ht_le_one⟩,
          ρ₀.one_of_mem_closedBall (ball_subset_closedBall (hq_Oloc s hs).1.2), one_smul]
      rw [hg_eq_F] at hprim
      refine hprim.hasDerivWithinAt.congr (fun τ hτ ↦ ?_) ?_
      · rw [heq_int τ hτ, hq0]
        exact congrArg (z₀ + ·) (intervalIntegral.integral_congr fun r hr ↦ by
          dsimp only [g_clamped, g_rhs]
          rw [projIcc_of_mem ht_pos.le (uIcc_subset_Icc ⟨le_rfl, ht_pos.le⟩ hτ hr)])
      · rw [heq_int s hs, hq0]
        exact congrArg (z₀ + ·) (intervalIntegral.integral_congr fun r hr ↦ by
          dsimp only [g_clamped, g_rhs]
          rw [projIcc_of_mem ht_pos.le (uIcc_subset_Icc ⟨le_rfl, ht_pos.le⟩ hs hr)])
    have h1 := ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht_pos.le⟩
      (hF_cont.mono (prod_mono (Icc_subset_Icc (by norm_num) ht_le_one) Subset.rfl))
      (fun τ hτ ↦ hF_lip τ ⟨by linarith [hτ.1], hτ.2.trans ht_le_one⟩)
      ((continuousOn_extChartAt q₀).comp (hq_cont.mono (Icc_subset_Icc_right ht_le_one))
        (fun s hs ↦ (hq_Oloc s hs).1.1))
      (by rw [Function.comp_apply, hq0]) hderiv_q
    have h2 := ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht_pos.le⟩
      (hF_cont.mono (prod_mono (Icc_subset_Icc (by norm_num) ht_le_one) Subset.rfl))
      (fun τ hτ ↦ hF_lip τ ⟨by linarith [hτ.1], hτ.2.trans ht_le_one⟩)
      (hz_cont.mono (Icc_subset_Icc (by norm_num) ht_le_one))
      hz_init fun s hs ↦ (hz_deriv s ⟨by linarith [hs.1],
        hs.2.trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
          (lt_of_le_of_lt (min_le_right _ _) (by norm_num))))⟩).hasDerivWithinAt
    exact h1.trans h2.symm
  have hσ_param : ∀ s ∈ Icc 0 t_loc, σ (φ (extChartAt I q₀ (q s))) = s := fun s hs ↦ by
    have hqs := hq_zext hs
    dsimp only at hqs
    rw [hqs]
    exact hσ_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_right _ _).trans_lt
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_σ))))
  let u_M : M → EuclideanSpace ℝ (Fin d) := fun x ↦ u_ext (σ (φ (extChartAt I q₀ x)))
  refine ⟨t_loc, ⟨ht_pos, ht_le_one⟩, O_loc, hO_loc_open, hq₀_mem,
    fun _ hy ↦ hy.1.1, hq_Oloc, ?_, u_M, ?_, fun s hs ↦ ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hq_eq
    have h1 := hσ_param s₁ hs₁
    have h2 := hσ_param s₂ hs₂
    rw [hq_eq] at h1
    exact h1.symm.trans h2
  · have hφ_ex : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ φ (extChartAt I q₀ x)) O_loc := fun x hx ↦
      have hx' : x ∈ (chartAt H q₀).source := by rw [← extChartAt_source (I := I) q₀]; exact hx.1.1
      (φ.contDiff.contMDiff.contMDiffAt.comp x
        (contMDiffAt_extChartAt' hx')).contMDiffWithinAt
    exact (hu_ext_cd.contMDiff.comp_contMDiffOn
      (hσ_cd.contMDiffOn.comp hφ_ex fun _ hx ↦ hx.2))
  · dsimp only [u_M]
    rw [hσ_param s hs]
    exact hu_ext_eq s ⟨hs.1, hs.2.trans ht_le_one⟩

end ConstructionHelpers

end

end Papers.arxiv_2610_10813
