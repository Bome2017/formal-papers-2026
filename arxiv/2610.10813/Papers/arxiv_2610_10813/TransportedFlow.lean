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

public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint
public import Papers.arxiv_2610_10813.Simplices
public import TauCeti.Geometry.Manifold.Flow.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Transported Vector Fields and Variation of Constants (`arXiv:2610.10813`)

Formalization of transported vector fields along maximal flows (`transportedField`), structural
invariance of `X₁`, time-derivative formula,
coordinate regularity of transported fields, and the full variation-of-constants equivalence
`isControlledCurve_e1_iff_transported` and `endpointMap_e1_add_eq_flowOf_transported`, using
standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 2.1 and Section 3.3.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

public section

section Helpers
private lemma eq_of_forall_strongDual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (h : ∀ ℓ : StrongDual ℝ E, ℓ x = ℓ y) : x = y := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (x - y)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, map_sub, h g, sub_self] using hg.symm))
private lemma integrableOn_sum_memLp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {V : Fin d → ℝ → F} {a b c e : ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc a b))) (hsub : Icc c e ⊆ Icc a b)
    (hV : ∀ i, ContinuousOn (V i) (Icc c e)) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, u τ i • V i τ) (Icc c e) :=
  integrable_finsetSum Finset.univ fun i _ ↦ by
    have hc := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
      (hu.integrable one_le_two)).mono_measure (Measure.restrict_mono hsub le_rfl)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV i)
    refine (hc.norm.mul_const (max B 0)).mono' (hc.aestronglyMeasurable.smul
      ((hV i).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
private lemma clm_comp_hasDerivAt {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [TopologicalSpace E₁] [ContinuousSMul ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    [TopologicalSpace E₂] [ContinuousSMul ℝ E₂] (L : E₁ →L[ℝ] E₂) {g : ℝ → E₁} {g' : E₁}
    {t : ℝ} (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ L (g s)) (L g') t := by
  change HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') t at hg
  change HasFDerivAt (fun s ↦ L (g s)) (ContinuousLinearMap.toSpanSingleton ℝ (L g')) t
  rw [hasFDerivAt_iff_isLittleOTVS, Asymptotics.isLittleOTVS_iff_tendsto_inv_smul
    (Eventually.of_forall fun s hs ↦ by simp [sub_eq_zero.mp hs])] at hg ⊢
  have hL : Tendsto (fun s ↦ L ((s - t)⁻¹ • (g s - g t - (s - t) • g'))) (𝓝 t) (𝓝 0) :=
    (L.map_zero ▸ L.continuous.tendsto 0).comp hg
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, map_smul, map_sub, sub_smul] using hL
private lemma hasDerivAt_scomp_sub {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] {g : ℝ → F} {g' : F} {τ : ℝ}
    (hg : HasDerivAt g g' 0) : HasDerivAt (fun s ↦ g (s - τ)) g' τ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
  have hcomp := HasFDerivAt.comp (𝕜 := ℝ) τ
    (by simpa only [sub_self] using hg.hasFDerivAt) hsub.hasFDerivAt
  rwa [show (ContinuousLinearMap.toSpanSingleton ℝ g').comp (ContinuousLinearMap.toSpanSingleton ℝ
    1) = ContinuousLinearMap.toSpanSingleton ℝ g' from by ext; simp] at hcomp
section ManifoldHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
private lemma controlField_e1Vec {d : ℕ} (hd : 0 < d) (X : Fin d → (x : M) → TangentSpace I x)
    (x : M) : controlField X (e1Vec d) x = X ⟨0, hd⟩ x := by
  simp only [e1Vec_def, hd, ↓reduceDIte, controlField_single]
private lemma chartField_controlField {d : ℕ} (y₀ : M) (X : Fin d → (x : M) → TangentSpace I x)
    (w : EuclideanSpace ℝ (Fin d)) (z : E) :
    chartField I y₀ (controlField X w) z = ∑ i : Fin d, w i • chartField I y₀ (X i) z := by
  simp only [chartField_apply, VectorField.mpullback_apply, controlField_apply, map_sum,
    map_smul]; rfl
private lemma chartField_eq_mfderiv [I.Boundaryless] [IsManifold I 1 M] (y₀ : M)
    (V : (x : M) → TangentSpace I x) {x : M} (hx : x ∈ (extChartAt I y₀).source) :
    chartField I y₀ V (extChartAt I y₀ x) = mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) x (V x) := by
  rw [chartField_apply]
  exact VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (I := I) (x := y₀) V hx
    (by rw [I.range_eq_univ]; exact Filter.univ_mem)
private lemma mvfderiv_eq_fderiv_chartField [I.Boundaryless] [IsManifold I 1 M] {f : M → ℝ}
    (V : (x : M) → TangentSpace I x) {y₀ x : M} (hx : x ∈ (extChartAt I y₀).source) :
    mvfderiv I f x (V x) = fderiv ℝ (f ∘ (extChartAt I y₀).symm) (extChartAt I y₀ x)
      (chartField I y₀ V (extChartAt I y₀ x)) := by
  have hfc := TauCeti.fderivWithin_chart_apply_mpullbackWithin (p := f) (U := V) (x := y₀)
    ((extChartAt I y₀).map_source hx)
  rw [(extChartAt I y₀).left_inv hx, I.range_eq_univ, fderivWithin_univ,
    VectorField.mpullbackWithin_univ, ← chartField_apply] at hfc; exact hfc.symm
private lemma contDiffOn_chartField [I.Boundaryless] [IsManifold I ∞ M]
    {V : (x : M) → TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartField I x₀ V) (extChartAt I x₀).target := by
  rw [chartField_def]; exact ((hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
    (x := x₀) (n := ∞) (m := ∞) le_rfl).congr_mono (fun _ _ ↦ rfl)
    (by rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq])
private lemma contMDiffAt_extChartAt_symm' [I.Boundaryless] [IsManifold I ∞ M] (q₀ : M) {z : E}
    (hz : z ∈ (extChartAt I q₀).target) : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I q₀).symm z := by
  simpa only [I.range_eq_univ, contMDiffWithinAt_univ] using
    contMDiffWithinAt_extChartAt_symm_range q₀ hz
private lemma isInvertible_mfderiv_extChartAt' [IsManifold I 1 M] {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x).IsInvertible :=
  let ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) hx; ⟨e, he⟩
private lemma mfderiv_extChartAt_symm_inv [I.Boundaryless] [IsManifold I 1 M] {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) : (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm
    z).IsInvertible ∧ (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z).inverse =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm z) := by
  have hsrc := (extChartAt I x₀).map_target hz
  have hc1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) hsrc
  have hc2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hsrc
  rw [(extChartAt I x₀).right_inv hz, I.range_eq_univ, mfderivWithin_univ] at hc1 hc2
  exact ⟨.of_inverse hc2 hc1, ContinuousLinearMap.inverse_eq hc2 hc1⟩
private lemma mdifferentiableAt_flowOf_pt [CompleteSpace E] [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] {X₁ : (x : M) → TangentSpace I x}
    (h1 : ContMDiff I I.tangent 1 (T% X₁)) {s : ℝ} {x : M}
    (hs : (s, x) ∈ TauCeti.flowDomain X₁) : MDifferentiableAt I I (TauCeti.flowOf X₁ s) x :=
  (TauCeti.contMDiffAt_flowOf_comp le_rfl h1 contMDiffAt_const contMDiffAt_id hs).mdifferentiableAt
    one_ne_zero
end ManifoldHelpers
end Helpers

/-! ### 1. Transported vector fields and flow pullback calculus -/

section TransportedFieldDefs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
/-- Transported vector field `(e^{(t - τ) X₁})_* V = (flowOf X₁ (τ - t))^* V` at `x : M`. -/
def transportedField (X₁ V : (x : M) → TangentSpace I x) (t τ : ℝ) (x : M) : TangentSpace I x :=
  VectorField.mpullback I I (TauCeti.flowOf X₁ (τ - t)) V x
lemma transportedField_def (X₁ V : (x : M) → TangentSpace I x) (t τ : ℝ) :
    transportedField X₁ V t τ = VectorField.mpullback I I (TauCeti.flowOf X₁ (τ - t)) V := by rfl
@[grind =] lemma transportedField_apply (X₁ V : (x : M) → TangentSpace I x) (t τ : ℝ) (x : M) :
    transportedField X₁ V t τ x = VectorField.mpullback I I (TauCeti.flowOf X₁ (τ - t)) V x := by
  rfl
@[simp] lemma transportedField_at_horizon (X₁ V : (x : M) → TangentSpace I x) (t : ℝ) (x : M) :
    transportedField X₁ V t t x = V x := by
  rw [transportedField_apply, sub_self, show TauCeti.flowOf X₁ 0 = id from funext
    (TauCeti.flowOf_zero X₁)]; exact congrFun (VectorField.mpullback_id (I := I)) x
@[simp] lemma transportedField_add (X₁ V W : (x : M) → TangentSpace I x) (t τ : ℝ) (x : M) :
    transportedField X₁ (V + W) t τ x =
      transportedField X₁ V t τ x + transportedField X₁ W t τ x := VectorField.mpullback_add_apply
@[simp] lemma transportedField_smul (X₁ V : (x : M) → TangentSpace I x) (c t τ : ℝ) (x : M) :
    transportedField X₁ (c • V) t τ x = c • transportedField X₁ V t τ x :=
  VectorField.mpullback_const_smul_apply
@[simp] lemma transportedField_zero (X₁ : (x : M) → TangentSpace I x) (t τ : ℝ) (x : M) :
    transportedField X₁ (0 : (y : M) → TangentSpace I y) t τ x = 0 := by
  simp [transportedField_apply, VectorField.mpullback_zero]
private lemma transportedField_controlField {d : ℕ} (X₁ : (x : M) → TangentSpace I x)
    (X : Fin d → (x : M) → TangentSpace I x) (w : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) (x : M) :
    transportedField X₁ (controlField X w) t τ x =
      ∑ i : Fin d, w i • transportedField X₁ (X i) t τ x := by
  rw [transportedField_apply, VectorField.mpullback_apply, controlField_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
end TransportedFieldDefs

section TransportedFieldCalculus
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma flowOf_neg_comp_eventuallyEq_id {X₁ : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) {s : ℝ} {x : M}
    (hs : (s, x) ∈ TauCeti.flowDomain X₁) :
    (TauCeti.flowOf X₁ (-s) ∘ TauCeti.flowOf X₁ s) =ᶠ[𝓝 x] id := by
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
    ((TauCeti.isOpen_flowDomain h1).mem_nhds hs)] with z hz using TauCeti.flowOf_neg_flowOf h1 hz

/-- Invertibility of `mfderiv I I (TauCeti.flowOf X₁ s) x` on `TauCeti.flowDomain X₁`. -/
lemma isInvertible_mfderiv_flowOf {X₁ : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) {s : ℝ} {x : M}
    (hs : (s, x) ∈ TauCeti.flowDomain X₁) :
    (mfderiv I I (TauCeti.flowOf X₁ s) x).IsInvertible ∧
      (mfderiv I I (TauCeti.flowOf X₁ s) x).inverse =
        mfderiv I I (TauCeti.flowOf X₁ (-s)) (TauCeti.flowOf X₁ s x) := by
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  let y := TauCeti.flowOf X₁ s x; have hsy := TauCeti.neg_mem_flowDomain_flowOf h1 hs
  have hf_d := mdifferentiableAt_flowOf_pt h1 hs; have hg_d := mdifferentiableAt_flowOf_pt h1 hsy
  have hcomp1 : (mfderiv I I (TauCeti.flowOf X₁ (-s)) y).comp
      (mfderiv I I (TauCeti.flowOf X₁ s) x) = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [← mfderiv_comp x hg_d hf_d]
    exact (flowOf_neg_comp_eventuallyEq_id hX₁ hs).mfderiv_eq.trans mfderiv_id
  have h2 : (TauCeti.flowOf X₁ s ∘ TauCeti.flowOf X₁ (-s)) =ᶠ[𝓝 y] id := by
    simpa only [neg_neg] using flowOf_neg_comp_eventuallyEq_id hX₁ hsy
  have haux : ∀ {z : M}, TauCeti.flowOf X₁ (-s) y = z →
      MDifferentiableAt I I (TauCeti.flowOf X₁ s) z → (mfderiv I I (TauCeti.flowOf X₁ s) z).comp
        (mfderiv I I (TauCeti.flowOf X₁ (-s)) y) = ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    fun h hz ↦ h ▸ (mfderiv_comp y (h ▸ hz) hg_d).symm.trans (h2.mfderiv_eq.trans mfderiv_id)
  have hcomp2 := haux (TauCeti.flowOf_neg_flowOf h1 hs) hf_d
  exact ⟨.of_inverse hcomp2 hcomp1, ContinuousLinearMap.inverse_eq hcomp2 hcomp1⟩

/-- Forward pushforward representation of `transportedField` on `flowDomain X₁`. -/
theorem transportedField_eq_mfderiv {X₁ V : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) {t τ : ℝ} {x : M}
    (htau : (τ - t, x) ∈ TauCeti.flowDomain X₁) :
    transportedField X₁ V t τ x = mfderiv I I (TauCeti.flowOf X₁ (t - τ))
      (TauCeti.flowOf X₁ (τ - t) x) (V (TauCeti.flowOf X₁ (τ - t) x)) := by
  have hinv := (isInvertible_mfderiv_flowOf hX₁ htau).2; rw [neg_sub] at hinv
  rw [transportedField_apply, VectorField.mpullback_apply, hinv]; rfl

/-- **Structural invariance of `X₁`**:
`transportedField X₁ X₁ t τ x = X₁ x` on `flowDomain X₁`. -/
theorem transportedField_self {X₁ : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) {t τ : ℝ} {x : M}
    (htau : (τ - t, x) ∈ TauCeti.flowDomain X₁) : transportedField X₁ X₁ t τ x = X₁ x := by
  rw [transportedField_apply, VectorField.mpullback_apply,
    ← TauCeti.mfderiv_flowOf_apply_self (hX₁.of_le (by simp)) htau]
  exact (isInvertible_mfderiv_flowOf hX₁ htau).1.inverse_apply_self _

/-- Pullback compatibility of `transportedField` with `VectorField.mlieBracket`. -/
theorem transportedField_mlieBracket {X₁ V W : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W)) {t τ : ℝ} {x : M}
    (htau : (τ - t, x) ∈ TauCeti.flowDomain X₁) :
    transportedField X₁ (VectorField.mlieBracket I V W) t τ x =
      VectorField.mlieBracket I (transportedField X₁ V t τ) (transportedField X₁ W t τ) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  exact VectorField.mpullback_mlieBracket ((hV _).mdifferentiableAt (by simp))
    ((hW _).mdifferentiableAt (by simp))
    (TauCeti.contMDiffAt_flowOf_comp le_top hX₁ contMDiffAt_const contMDiffAt_id htau) (by simp)

private lemma fderiv_extChartAt_comp_flowOf_symm {X₁ : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (q₀ w₀ : M) {s : ℝ} {z : E}
    (hz : z ∈ (extChartAt I q₀).target)
    (hdom : (s, (extChartAt I q₀).symm z) ∈ TauCeti.flowDomain X₁)
    (hsrc₁ : TauCeti.flowOf X₁ s ((extChartAt I q₀).symm z) ∈ (extChartAt I w₀).source) :
    let ψ : E → E := fun z' ↦ extChartAt I w₀ (TauCeti.flowOf X₁ s ((extChartAt I q₀).symm z'))
    fderiv ℝ ψ z = (NormedSpace.fromTangentSpace (ψ z)).toContinuousLinearMap.comp
      (((mfderiv I 𝓘(ℝ, E) (extChartAt I w₀)
          (TauCeti.flowOf X₁ s ((extChartAt I q₀).symm z))).comp
        ((mfderiv I I (TauCeti.flowOf X₁ s) ((extChartAt I q₀).symm z)).comp
          (mfderiv 𝓘(ℝ, E) I (extChartAt I q₀).symm z))).comp
        (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap) := by
  intro ψ
  have hκ₁_d := mdifferentiableAt_extChartAt (I := I) (extChartAt_source (I := I) w₀ ▸ hsrc₁)
  have hfl_d := mdifferentiableAt_flowOf_pt (hX₁.of_le (by simp)) hdom
  rw [show fderiv ℝ ψ z = (NormedSpace.fromTangentSpace (ψ z)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ z).comp
        (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap) from by
    rw [mfderiv_eq_fderiv]; ext v; simp]
  congr 2; exact (mfderiv_comp z (hκ₁_d.comp _ hfl_d)
    ((contMDiffAt_extChartAt_symm' q₀ hz).mdifferentiableAt (by simp))).trans
    (by rw [mfderiv_comp _ hκ₁_d hfl_d, ContinuousLinearMap.comp_assoc])

/-- Derivative at `s = 0` of `s ↦ VectorField.mpullback I I (TauCeti.flowOf X₁ s) V y` is
`[X₁, V](y)`. -/
theorem hasDerivAt_mpullback_flowOf_zero {X₁ V : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (hV : ContMDiff I I.tangent ∞ (T% V)) (y : M) :
    HasDerivAt (fun s ↦ VectorField.mpullback I I (TauCeti.flowOf X₁ s) V y)
      (VectorField.mlieBracket I X₁ V y) 0 := by
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  have hopen := TauCeti.isOpen_flowDomain h1; let κ := extChartAt I y; let z₀ : E := κ y
  let ψ : ℝ → E → E := fun s z ↦ κ (TauCeti.flowOf X₁ s (κ.symm z))
  have hψ_vel : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun s ↦ ψ s z) (chartField I y X₁ z) 0 := by
    filter_upwards [extChartAt_target_mem_nhds y] with z hz
    have hκ_d : MDifferentiableAt I 𝓘(ℝ, E) κ (TauCeti.flowOf X₁ 0 (κ.symm z)) := by
      rw [TauCeti.flowOf_zero]; exact mdifferentiableAt_extChartAt
        (extChartAt_source (I := I) y ▸ κ.map_target hz)
    refine (TauCeti.hasDerivAt_comp_flowOf h1 (TauCeti.mem_flowDomain_zero h1 (κ.symm z))
      hκ_d).congr_deriv ?_
    have hmp := chartField_eq_mfderiv y X₁ (κ.map_target hz); rw [κ.right_inv hz] at hmp
    rw [mvfderiv, TauCeti.flowOf_zero]; exact hmp.symm
  have hA_deriv : HasDerivAt (fun s ↦ fderiv ℝ (ψ s) z₀) (fderiv ℝ (chartField I y X₁) z₀) 0 :=
    ((TauCeti.Manifold.contDiffAt_extChartAt_family (TauCeti.flowOf_zero X₁ y)
      ((TauCeti.contMDiffOn_flowOf le_top hX₁).contMDiffAt (hopen.mem_nhds
        (TauCeti.mem_flowDomain_zero h1 y)))).of_le
      (by simp)).hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hψ_vel
  have hV_diff := ((contDiffOn_chartField hV y).contDiffAt
    (extChartAt_target_mem_nhds y)).differentiableAt (by simp)
  have h_psi0 : ψ 0 z₀ = z₀ := by simp [ψ, z₀, κ]
  have hA0 : fderiv ℝ (ψ 0) z₀ = ContinuousLinearMap.id ℝ E := by
    rw [(TauCeti.Manifold.eventuallyEq_extChartAt_family_of_eq_id
      (Eventually.of_forall (TauCeti.flowOf_zero X₁))).fderiv_eq, fderiv_id]
  have h_clm := hA_deriv.clm_inverse_apply_of_completeSpace (by
    rw [hA0]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩)
    (hV_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hψ_vel.self_of_nhds h_psi0.symm)
  simp only [hA0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    Function.comp_apply, h_psi0] at h_clm
  have h_bracket : fderiv ℝ (chartField I y V) (extChartAt I y y) (chartField I y X₁ z₀) -
      fderiv ℝ (chartField I y X₁) z₀ (chartField I y V z₀) = VectorField.mlieBracket I X₁ V y := by
    have hlb := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm (I := I) X₁ V univ y
    simp only [Set.preimage_univ, Set.univ_inter, I.range_eq_univ,
      VectorField.mlieBracketWithin_univ, VectorField.mpullbackWithin_univ, ← chartField_def,
      VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq] at hlb; exact hlb
  rw [h_bracket] at h_clm; refine h_clm.congr_of_eventuallyEq ?_
  have h_near : ∀ᶠ s in 𝓝 (0 : ℝ),
      (s, y) ∈ TauCeti.flowDomain X₁ ∧ TauCeti.flowOf X₁ s y ∈ κ.source := Filter.inter_mem
    ((continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (hopen.mem_nhds (TauCeti.mem_flowDomain_zero h1 y)))
    ((TauCeti.mdifferentiableAt_flowOf h1 (TauCeti.mem_flowDomain_zero h1
      y)).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) y).mem_nhds
      (by rw [TauCeti.flowOf_zero X₁ y]; exact mem_extChartAt_source (I := I) y)))
  filter_upwards [h_near] with s ⟨hs_dom, hs_src⟩
  have hψ_fder : fderiv ℝ (ψ s) z₀ = (NormedSpace.fromTangentSpace
      (κ (TauCeti.flowOf X₁ s y))).toContinuousLinearMap.comp ((mfderiv I 𝓘(ℝ, E) κ
      (TauCeti.flowOf X₁ s y)).comp ((mfderiv I I (TauCeti.flowOf X₁ s) y).comp
      (tangentSpaceCastModel I y).symm.toContinuousLinearMap)) := by
    have h_app := fderiv_extChartAt_comp_flowOf_symm hX₁ y y (mem_extChartAt_target y)
      (by simpa only [z₀, κ, extChartAt_to_inv] using hs_dom)
      (by simpa only [z₀, κ, extChartAt_to_inv] using hs_src)
    have hid := mfderivWithin_range_extChartAt_symm (I := I) (x := y)
    rw [I.range_eq_univ, mfderivWithin_univ] at hid
    ext v; have hv := DFunLike.congr_fun h_app v
    simp only [z₀, κ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      DFunLike.congr_fun hid ((NormedSpace.fromTangentSpace _).symm v)] at hv ⊢
    have hqy : (extChartAt I y).symm (extChartAt I y y) = y := extChartAt_to_inv y
    generalize (extChartAt I y).symm (extChartAt I y y) = q at hv hqy; subst hqy; exact hv
  have hκ_inv := isInvertible_mfderiv_extChartAt' hs_src
  have hV' : (NormedSpace.fromTangentSpace (κ (TauCeti.flowOf X₁ s y))).symm
      (chartField I y V (ψ s z₀)) =
      mfderiv I 𝓘(ℝ, E) κ (TauCeti.flowOf X₁ s y) (V (TauCeti.flowOf X₁ s y)) := by
    dsimp only [ψ, z₀]; rw [κ.left_inv (mem_extChartAt_source y), chartField_eq_mfderiv y V hs_src]
    exact NormedSpace.fromTangentSpace_symm_apply _ _
  symm; rw [hψ_fder, ContinuousLinearMap.inverse_equiv_comp,
    ContinuousLinearMap.IsInvertible.inverse_comp_of_left hκ_inv,
    ContinuousLinearMap.inverse_comp_equiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hV', hκ_inv.inverse_apply_self]; rfl

/-- **Time derivative of transported field (`\label{eq:derXut}` for `u = e₁`)**:
`d/dτ (transportedField X₁ V t τ x) = [X₁, transportedField X₁ V t τ](x)`. -/
theorem hasDerivAt_transportedField {X₁ V : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (hV : ContMDiff I I.tangent ∞ (T% V))
    {t τ : ℝ} {x : M} (htau : (τ - t, x) ∈ TauCeti.flowDomain X₁) :
    HasDerivAt (fun s ↦ transportedField X₁ V t s x)
      (VectorField.mlieBracket I X₁ (transportedField X₁ V t τ) x) τ := by
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  have hopen := TauCeti.isOpen_flowDomain h1; let y := TauCeti.flowOf X₁ (τ - t) x
  have hshift := hasDerivAt_scomp_sub (τ := τ) (clm_comp_hasDerivAt
    (mfderiv I I (TauCeti.flowOf X₁ (τ - t)) x).inverse (hasDerivAt_mpullback_flowOf_zero hX₁ hV y))
  have h_rhs : (mfderiv I I (TauCeti.flowOf X₁ (τ - t)) x).inverse
      (VectorField.mlieBracket I X₁ V y) = VectorField.mlieBracket I X₁
      (transportedField X₁ V t τ) x := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hfl_at : ContMDiffAt I I ∞ (TauCeti.flowOf X₁ (τ - t)) x :=
      TauCeti.contMDiffAt_flowOf_comp le_top hX₁ contMDiffAt_const contMDiffAt_id htau
    change VectorField.mpullback I I (TauCeti.flowOf X₁ (τ - t))
        (VectorField.mlieBracket I X₁ V) x = _
    rw [VectorField.mpullback_mlieBracket ((hX₁ _).mdifferentiableAt (by simp))
      ((hV _).mdifferentiableAt (by simp)) hfl_at (by simp)]
    exact Filter.EventuallyEq.mlieBracket_vectorField_eq (by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
        (hopen.mem_nhds htau)] with w hw using transportedField_self hX₁ hw)
      Filter.EventuallyEq.rfl
  rw [h_rhs] at hshift; refine hshift.hasFDerivAt.congr_of_eventuallyEq ?_
  have h_near : ∀ᶠ s in 𝓝 τ,
      (s - t, x) ∈ TauCeti.flowDomain X₁ ∧ (s - τ, y) ∈ TauCeti.flowDomain X₁ := Filter.inter_mem
    (((continuousAt_id.sub continuousAt_const).prodMk continuousAt_const).preimage_mem_nhds
      (hopen.mem_nhds htau))
    (((continuousAt_id.sub continuousAt_const).prodMk continuousAt_const).preimage_mem_nhds
      (hopen.mem_nhds (by
        simpa only [Pi.sub_apply, id_eq, sub_self] using TauCeti.mem_flowDomain_zero h1 y)))
  filter_upwards [h_near] with s ⟨_, hsy⟩
  have hadd : (fun w ↦ TauCeti.flowOf X₁ (s - t) w) =ᶠ[𝓝 x]
      (TauCeti.flowOf X₁ (s - τ) ∘ TauCeti.flowOf X₁ (τ - t)) := by
    filter_upwards [Filter.inter_mem ((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (hopen.mem_nhds htau)) ((continuousAt_const.prodMk (TauCeti.contMDiffAt_flowOf_comp le_rfl h1
      contMDiffAt_const contMDiffAt_id htau).continuousAt).preimage_mem_nhds
      (hopen.mem_nhds hsy))] with w ⟨hw1, hw2⟩
    have h_eq := (TauCeti.flowOf_add h1 hw1 hw2).2
    rw [show (τ - t) + (s - τ) = s - t by ring] at h_eq; exact h_eq.symm
  have hpt : TauCeti.flowOf X₁ (s - τ) y = TauCeti.flowOf X₁ (s - t) x := hadd.self_of_nhds.symm
  rw [transportedField_apply, VectorField.mpullback_apply, hadd.mfderiv_eq, mfderiv_comp x
    (mdifferentiableAt_flowOf_pt h1 hsy) (mdifferentiableAt_flowOf_pt h1 htau),
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.IsInvertible.inverse_comp_of_left
    (isInvertible_mfderiv_flowOf hX₁ hsy).1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  dsimp only [Function.comp_apply]; rw [← hpt, VectorField.mpullback_apply]; rfl

/-- Coordinate chart version of `\label{eq:derXut}` for `u = e₁`: time derivative of
`s ↦ chartField I q₀ (transportedField X₁ V t s) z`. -/
theorem hasDerivAt_chartField_transportedField {X₁ V : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (hV : ContMDiff I I.tangent ∞ (T% V))
    (q₀ : M) {t τ : ℝ} {z : E} (hz : z ∈ (extChartAt I q₀).target)
    (htau : (τ - t, (extChartAt I q₀).symm z) ∈ TauCeti.flowDomain X₁) :
    HasDerivAt (fun s ↦ chartField I q₀ (transportedField X₁ V t s) z)
      (chartField I q₀ (VectorField.mlieBracket I X₁ (transportedField X₁ V t τ)) z) τ := by
  let κ := extChartAt I q₀
  have h_eq : ∀ W : (x : M) → TangentSpace I x,
      chartField I q₀ W z = mfderiv I 𝓘(ℝ, E) κ (κ.symm z) (W (κ.symm z)) := fun W ↦ by
    have h := chartField_eq_mfderiv q₀ W (κ.map_target hz); rwa [κ.right_inv hz] at h
  simp_rw [h_eq]; exact clm_comp_hasDerivAt _ (hasDerivAt_transportedField hX₁ hV htau)

/-- Joint `C^∞` regularity of `(τ, z) ↦ chartField I q₀ (transportedField X₁ V t τ) z` on an
open rectangle `I_t ×ˢ U` inside the chart target and flow domain. -/
theorem contDiffOn_chartField_transportedField {X₁ V : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) (hV : ContMDiff I I.tangent ∞ (T% V))
    (q₀ : M) {t : ℝ} {I_t : Set ℝ} {U : Set E} (hI : IsOpen I_t) (hU : IsOpen U)
    (hUtar : U ⊆ (extChartAt I q₀).target)
    (hdom : ∀ τ ∈ I_t, ∀ z ∈ U, (τ - t, (extChartAt I q₀).symm z) ∈ TauCeti.flowDomain X₁) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ chartField I q₀ (transportedField X₁ V t p.1) p.2)
      (I_t ×ˢ U) := by
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  have hopen := TauCeti.isOpen_flowDomain h1; let κ := extChartAt I q₀
  rw [(hI.prod hU).contDiffOn_iff]; rintro ⟨τ₀, z₀⟩ ⟨hτ₀, hz₀⟩
  let y₀ := κ.symm z₀; let w₀ := TauCeti.flowOf X₁ (τ₀ - t) y₀; let κ₁ := extChartAt I w₀
  let ψ : ℝ × E → E := fun p ↦ κ₁ (TauCeti.flowOf X₁ (p.1 - t) (κ.symm p.2))
  have h_dom0 : (τ₀ - t, y₀) ∈ TauCeti.flowDomain X₁ := hdom τ₀ hτ₀ z₀ hz₀
  have h_ψ_at : ContDiffAt ℝ ∞ ψ (τ₀, z₀) := by
    have hcomp := (contMDiffAt_extChartAt (I := I) (n := ∞) (x := w₀)).comp (τ₀, z₀)
      (TauCeti.contMDiffAt_flowOf_comp le_top hX₁ (contMDiffAt_fst.sub contMDiffAt_const)
        ((contMDiffAt_extChartAt_symm' q₀ (hUtar hz₀)).comp (τ₀, z₀) contMDiffAt_snd) h_dom0)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp
  have h_fder_slice : ∀ᶠ p in 𝓝 (τ₀, z₀),
      (fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ ℝ E) = fderiv ℝ (fun z ↦ ψ (p.1, z)) p.2 := by
    filter_upwards [(h_ψ_at.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with p hp
    exact ((fderiv_timeSlice (hp.differentiableAt one_ne_zero)).trans
      (spatialFDeriv_def (𝕜 := ℝ) ψ p.2 p.1)).symm
  have h_inv_at : ((fderiv ℝ ψ (τ₀, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible := by
    rw [h_fder_slice.self_of_nhds, fderiv_extChartAt_comp_flowOf_symm hX₁ q₀ w₀ (hUtar hz₀)
      h_dom0 (mem_extChartAt_source w₀)]
    exact ContinuousLinearMap.isInvertible_equiv.comp (((isInvertible_mfderiv_extChartAt'
      (mem_extChartAt_source w₀)).comp ((isInvertible_mfderiv_flowOf hX₁ h_dom0).1.comp
      (mfderiv_extChartAt_symm_inv (hUtar hz₀)).1)).comp ContinuousLinearMap.isInvertible_equiv)
  have hV_cd : ContDiffAt ℝ ∞ (chartField I w₀ V) (ψ (τ₀, z₀)) := (contDiffOn_chartField hV
    w₀).contDiffAt ((isOpen_extChartAt_target w₀).mem_nhds
    (by change κ₁ w₀ ∈ κ₁.target; exact mem_extChartAt_target w₀))
  refine ((((h_ψ_at.fderiv_right (𝕜 := ℝ) (n := ∞) le_rfl).clm_comp contDiffAt_const).clm_inverse
    h_inv_at).clm_apply (hV_cd.comp (τ₀, z₀) h_ψ_at)).congr_of_eventuallyEq ?_
  have hfl_c : ContinuousAt (fun p : ℝ × E ↦ TauCeti.flowOf X₁ (p.1 - t) (κ.symm p.2))
      (τ₀, z₀) := ((TauCeti.contMDiffOn_flowOf le_rfl h1).continuousOn.continuousAt
    (hopen.mem_nhds h_dom0)).comp_of_eq ((continuousAt_fst.sub continuousAt_const).prodMk
    (((continuousOn_extChartAt_symm q₀).continuousAt
      ((isOpen_extChartAt_target q₀).mem_nhds (hUtar hz₀))).comp continuousAt_snd)) rfl
  filter_upwards [Filter.inter_mem ((hI.prod hU).mem_nhds ⟨hτ₀, hz₀⟩) (hfl_c.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) w₀).mem_nhds (mem_extChartAt_source (I := I) w₀))),
    h_fder_slice] with p ⟨⟨hpτ, hpz⟩, h_src₁⟩ hslice
  have hp_dom : (p.1 - t, κ.symm p.2) ∈ TauCeti.flowDomain X₁ := hdom p.1 hpτ p.2 hpz
  have hV_eq : (NormedSpace.fromTangentSpace (ψ p)).symm (chartField I w₀ V (ψ p)) =
      mfderiv I 𝓘(ℝ, E) κ₁ (TauCeti.flowOf X₁ (p.1 - t) (κ.symm p.2))
        (V (TauCeti.flowOf X₁ (p.1 - t) (κ.symm p.2))) := by
    dsimp only [ψ]; rw [chartField_eq_mfderiv w₀ V h_src₁]; rfl
  have h_f1 := isInvertible_mfderiv_extChartAt' h_src₁
  rw [hslice, fderiv_extChartAt_comp_flowOf_symm hX₁ q₀ w₀ (hUtar hpz) hp_dom h_src₁,
    Function.comp_apply, ContinuousLinearMap.inverse_equiv_comp,
    ContinuousLinearMap.inverse_comp_equiv, ContinuousLinearMap.IsInvertible.inverse_comp_of_left
      h_f1, ContinuousLinearMap.IsInvertible.inverse_comp_of_left
      (isInvertible_mfderiv_flowOf hX₁ hp_dom).1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_symm]
  rw [hV_eq, h_f1.inverse_apply_self, NormedSpace.fromTangentSpace_apply,
    (mfderiv_extChartAt_symm_inv (hUtar hpz)).2]
  have hmp := chartField_eq_mfderiv q₀ (transportedField X₁ V t p.1) (κ.map_target (hUtar hpz))
  rw [κ.right_inv (hUtar hpz)] at hmp; rw [hmp, transportedField_apply, VectorField.mpullback_apply]

private lemma local_flow_chart_integral {X₁ : (x : M) → TangentSpace I x}
    (hX₁ : ContMDiff I I.tangent ∞ (T% X₁)) {t c e sgn : ℝ} (hce : c ≤ e)
    {y₀ : M} {α : ℝ → M} (hα_src : ∀ τ ∈ Icc c e, α τ ∈ (extChartAt I y₀).source)
    (hdom : ∀ τ ∈ Icc c e, (sgn * (τ - t), α τ) ∈ TauCeti.flowDomain X₁)
    {U : ℝ → (x : M) → TangentSpace I x}
    (hU_int : IntegrableOn (fun τ ↦ chartField I y₀ (U τ) (extChartAt I y₀ (α τ))) (Icc c e))
    (hα_eq : ∀ s ∈ Icc c e, extChartAt I y₀ (α s) =
      extChartAt I y₀ (α c) + ∫ τ in c..s, chartField I y₀ (U τ) (extChartAt I y₀ (α τ)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {g : ℝ → ℝ} (hg_int : IntegrableOn g (Icc c e))
    (hg_eq : ∀ τ ∈ Icc c e, g τ = mvfderiv I f (TauCeti.flowOf X₁ (sgn * (τ - t)) (α τ))
      (sgn • X₁ (TauCeti.flowOf X₁ (sgn * (τ - t)) (α τ)) +
        mfderiv I I (TauCeti.flowOf X₁ (sgn * (τ - t))) (α τ) (U τ (α τ)))) :
    ∀ s ∈ Icc c e, f (TauCeti.flowOf X₁ (sgn * (s - t)) (α s)) -
      f (TauCeti.flowOf X₁ (sgn * (c - t)) (α c)) = ∫ τ in c..s, g τ := by
  let κ := extChartAt I y₀; have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  let Φ : ℝ × E → ℝ := fun q ↦ f (TauCeti.flowOf X₁ (sgn * (q.1 - t)) (κ.symm q.2))
  let y_c : ℝ → E := fun s ↦ κ (α s)
  have hy_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hce hU_int).mpr fun s hs ↦ by simpa only [y_c] using hα_eq s hs
  have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) c e :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (E := ℝ)
      (x := fun s : ℝ ↦ s) (g := fun _ ↦ (1 : ℝ)) hce (integrableOn_const
      (hs := measure_Icc_lt_top.ne))).mpr fun _ _ ↦ by simp [intervalIntegral.integral_const]).1
  have hΦ_cd : ∀ q ∈ (fun s ↦ (s, y_c s)) '' uIcc c e, ContDiffAt ℝ 1 Φ q := by
    rintro _ ⟨τ, hτ, rfl⟩; rw [uIcc_of_le hce] at hτ
    have htime : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun q : ℝ × E ↦ sgn * (q.1 - t)) (τ, y_c τ) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
      exact contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_const)
    have hdom_p : (sgn * (τ - t), κ.symm (y_c τ)) ∈ TauCeti.flowDomain X₁ := by
      simpa only [y_c, κ.left_inv (hα_src τ hτ)] using hdom τ hτ
    have hΦ_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 Φ (τ, y_c τ) := ((hf _).comp (τ, y_c τ)
      (TauCeti.contMDiffAt_flowOf_comp le_top hX₁ htime
        ((contMDiffAt_extChartAt_symm' y₀ (κ.map_source (hα_src τ hτ))).comp (τ, y_c τ)
          contMDiffAt_snd) hdom_p)).of_le (by simp)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hΦ_md
  have hΦp_deriv : ∀ᵐ τ ∂volume.restrict (Icc c e), HasDerivAt (fun s ↦ Φ (s, y_c s)) (g τ) τ := by
    filter_upwards [hy_ac.2, ae_restrict_mem measurableSet_Icc] with τ hτ_der hτ
    have hτ_dom := hdom τ hτ; have hα_s := hα_src τ hτ
    have hΦ_diff := (hΦ_cd (τ, y_c τ) ⟨τ, uIcc_of_le hce ▸ hτ, rfl⟩).differentiableAt one_ne_zero
    have htime_der : timeFDeriv Φ τ (y_c τ) = mvfderiv I f (TauCeti.flowOf X₁ (sgn * (τ - t))
        (α τ)) (sgn • X₁ (TauCeti.flowOf X₁ (sgn * (τ - t)) (α τ))) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ sgn * (s - t)) sgn τ := by
        simpa only [mul_one] using ((hasDerivAt_id' τ).sub_const t).const_mul sgn
      have h_s := (TauCeti.hasDerivAt_comp_flowOf h1 hτ_dom
        ((hf _).mdifferentiableAt (by simp))).comp_of_eq τ hlin rfl
      rw [show (fun r ↦ f (TauCeti.flowOf X₁ r (α τ))) ∘ (fun s ↦ sgn * (s - t)) = fun s ↦
          Φ (s, y_c τ) from by ext s; simp only [Function.comp_def, Φ, y_c, κ.left_inv hα_s]] at h_s
      have h_uniq := (hasDerivAt_parameterCurve hΦ_diff).unique h_s
      rwa [mul_comm, ← smul_eq_mul, ← map_smul] at h_uniq
    have hspace_der : spatialFDeriv (𝕜 := ℝ) Φ (y_c τ) τ (chartField I y₀ (U τ) (κ (α τ))) =
        mvfderiv I f (TauCeti.flowOf X₁ (sgn * (τ - t)) (α τ))
          (mfderiv I I (TauCeti.flowOf X₁ (sgn * (τ - t))) (α τ) (U τ (α τ))) := by
      rw [← fderiv_timeSlice hΦ_diff]
      let F_τ : M → ℝ := fun x ↦ f (TauCeti.flowOf X₁ (sgn * (τ - t)) x)
      have hfl_at := mdifferentiableAt_flowOf_pt h1 hτ_dom
      have hF := mvfderiv_eq_fderiv_chartField (f := F_τ) (U τ) hα_s
      rw [show (fun z ↦ Φ (τ, z)) = F_τ ∘ κ.symm from rfl, show y_c τ = κ (α τ) from rfl, ← hF,
        mvfderiv, show F_τ = f ∘ TauCeti.flowOf X₁ (sgn * (τ - t)) from rfl,
        mfderiv_comp (α τ) ((hf _).mdifferentiableAt (by simp)) hfl_at,
        ContinuousLinearMap.comp_apply]; rfl
    refine (TauCeti.hasDerivAt_comp_prodMk hΦ_diff hτ_der).congr_deriv ?_
    rw [htime_der, hspace_der, ← map_add, hg_eq τ hτ]
  have hres := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hce hg_int).mp ⟨(hid_ac.prodMk hy_ac.1).comp_of_contDiffAt hΦ_cd, hΦp_deriv⟩
  intro s hs; have hs_eq := hres s hs; dsimp only [Function.comp_def, Φ, y_c] at hs_eq
  rw [κ.left_inv (hα_src s hs), κ.left_inv (hα_src c (left_mem_Icc.mpr hce))] at hs_eq
  exact sub_eq_iff_eq_add'.mpr hs_eq
end TransportedFieldCalculus

/-! ### 2. Variation of constants for `u ≡ e₁` -/

section VariationOfConstants
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma integrableOn_mvfderiv_controlField {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hu : MemLp u 2 (volume.restrict (Icc a b)))
    {γ : ℝ → M} (hγ_cont : ContinuousOn γ (Icc a b)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IntegrableOn (fun τ ↦ mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))) (Icc a b) := by
  rw [show (fun τ ↦ mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))) = fun τ ↦
    ∑ i : Fin d, u τ i • mvfderiv I f (γ τ) (X i (γ τ)) by ext τ; simp [controlField_apply]]
  exact integrableOn_sum_memLp_smul hu Subset.rfl fun i ↦
    (hf.mvfderiv (hX i) (by simp)).continuous.continuousOn.comp hγ_cont (mapsTo_univ _ _)

private lemma continuousWithinAt_chartField_transportedField_comp
    {X₁ V : (x : M) → TangentSpace I x} (hX₁ : ContMDiff I I.tangent ∞ (T% X₁))
    (hV : ContMDiff I I.tangent ∞ (T% V)) {t : ℝ} {s : Set ℝ} {η : ℝ → M}
    (hη_cont : ContinuousOn η s) {y₀ : M} {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s)
    (hsrc₀ : η τ₀ ∈ (extChartAt I y₀).source) (hdom₀ : (τ₀ - t, η τ₀) ∈ TauCeti.flowDomain X₁) :
    ContinuousWithinAt (fun τ ↦ chartField I y₀ (transportedField X₁ V t τ) (extChartAt I y₀ (η τ)))
      s τ₀ := by
  let κ := extChartAt I y₀
  have hD_open : IsOpen ((univ ×ˢ κ.target) ∩
      ((fun p : ℝ × E ↦ (p.1 - t, κ.symm p.2)) ⁻¹' TauCeti.flowDomain X₁)) :=
    ((continuousOn_fst.sub continuousOn_const).prodMk ((continuousOn_extChartAt_symm y₀).comp
      (continuousOn_snd : ContinuousOn Prod.snd (univ ×ˢ κ.target)) fun _ hp ↦
        hp.2)).isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target y₀))
      (TauCeti.isOpen_flowDomain (hX₁.of_le (by simp)))
  obtain ⟨I_t, U, hI_open, hU_open, hτ₀I, hz₀U, hIU⟩ := isOpen_prod_iff.mp hD_open τ₀ (κ (η τ₀))
    ⟨⟨mem_univ _, κ.map_source hsrc₀⟩, by
      change (τ₀ - t, κ.symm (κ (η τ₀))) ∈ TauCeti.flowDomain X₁; rwa [κ.left_inv hsrc₀]⟩
  exact ((contDiffOn_chartField_transportedField hX₁ hV y₀ hI_open hU_open
    (fun z hz ↦ (hIU (mk_mem_prod hτ₀I hz)).1.2) (fun τ hτ z hz ↦ (hIU (mk_mem_prod hτ
    hz)).2)).continuousOn.continuousAt ((hI_open.prod hU_open).mem_nhds
    ⟨hτ₀I, hz₀U⟩)).comp_continuousWithinAt (f := fun τ ↦ (τ, κ (η τ)))
    (continuousWithinAt_id.prodMk (((continuousOn_extChartAt y₀).continuousAt
      ((isOpen_extChartAt_source y₀).mem_nhds hsrc₀)).comp_continuousWithinAt (hη_cont τ₀ hτ₀)))

private lemma integrableOn_mvfderiv_transportedField {d : ℕ} (hd : 0 < d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (hv : MemLp v 2 (volume.restrict (Icc 0 t)))
    {γ : ℝ → M}
    (hη_cont : ContinuousOn (fun τ ↦ TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ)) (Icc 0 t))
    (hdom : ∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain (X ⟨0, hd⟩))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    let X₁ := X ⟨0, hd⟩; let η : ℝ → M := fun τ ↦ TauCeti.flowOf X₁ (t - τ) (γ τ)
    IntegrableOn (fun τ ↦ mvfderiv I f (η τ)
      (transportedField X₁ (controlField X (v τ)) t τ (η τ))) (Icc 0 t) := by
  intro X₁ η; have hX₁ := hX ⟨0, hd⟩
  have hη_dom : ∀ τ ∈ Icc 0 t, (τ - t, η τ) ∈ TauCeti.flowDomain X₁ := fun τ hτ ↦ by
    simpa only [neg_sub] using TauCeti.neg_mem_flowDomain_flowOf (hX₁.of_le (by simp)) (hdom τ hτ)
  have h_cont_i : ∀ i : Fin d, ContinuousOn (fun τ ↦
      mvfderiv I f (η τ) (transportedField X₁ (X i) t τ (η τ))) (Icc 0 t) := fun i τ₀ hτ₀ ↦ by
    let κ := extChartAt I (η τ₀)
    have hκ_at := (continuousOn_extChartAt (η τ₀)).continuousAt
      ((isOpen_extChartAt_source (I := I) (η τ₀)).mem_nhds (mem_extChartAt_source (I := I) (η τ₀)))
    have hfd_at : ContinuousAt (fderiv ℝ (f ∘ κ.symm)) (κ (η τ₀)) :=
      (((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (η τ₀))).contDiffOn.of_le
        (by simp)).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target (η τ₀))
        le_rfl).continuousAt (extChartAt_target_mem_nhds (I := I) (η τ₀))
    refine ((hfd_at.continuousWithinAt.comp (g := fderiv ℝ (f ∘ κ.symm)) (f := fun τ ↦ κ (η τ))
        (hκ_at.comp_continuousWithinAt (hη_cont τ₀ hτ₀)) (mapsTo_univ _ _)).clm_apply
      (continuousWithinAt_chartField_transportedField_comp hX₁ (hX i) hη_cont hτ₀
        (mem_extChartAt_source (η τ₀)) (hη_dom τ₀ hτ₀))).congr_of_eventuallyEq ?_
      (mvfderiv_eq_fderiv_chartField (f := f) (transportedField X₁ (X i) t τ₀)
        (mem_extChartAt_source (η τ₀)))
    filter_upwards [(hη_cont τ₀ hτ₀).preimage_mem_nhdsWithin ((isOpen_extChartAt_source
      (I := I) (η τ₀)).mem_nhds (mem_extChartAt_source (I := I) (η τ₀)))] with τ hτ
    exact mvfderiv_eq_fderiv_chartField (f := f) (transportedField X₁ (X i) t τ) hτ
  exact (integrableOn_sum_memLp_smul hv Subset.rfl h_cont_i).congr
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ _ ↦ by
      dsimp only; rw [transportedField_controlField, map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]).symm))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma eq_add_intervalIntegral_of_chart_local {t : ℝ} (ht : 0 ≤ t) {α β : ℝ → M}
    (hα_cont : ContinuousOn α (Icc 0 t))
    {f : M → ℝ} (hfc : ContinuousOn (fun r ↦ f (β r)) (Icc 0 t))
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Icc 0 t))
    (hce_eq : ∀ y₀ : M, ∀ c e : ℝ, 0 ≤ c → c ≤ e → e ≤ t →
      (∀ τ ∈ Icc c e, α τ ∈ (extChartAt I y₀).source) →
      ∀ r ∈ Icc c e, f (β r) - f (β c) = ∫ τ in c..r, g τ) :
    ∀ s ∈ Icc 0 t, f (β s) = f (β 0) + ∫ τ in (0 : ℝ)..s, g τ := by
  let H : ℝ → ℝ := fun r ↦ f (β r) - f (β 0) - ∫ τ in (0 : ℝ)..r, g τ
  have hH_cont : ContinuousOn H (Icc 0 t) := (hfc.sub continuousOn_const).sub (by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht ▸ hg_int)
    rwa [uIcc_of_le ht] at h)
  have hS_open : IsOpen {r : Icc (0 : ℝ) t | H r.1 = 0} := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨τ₀, hτ₀⟩ (hτ₀S : H τ₀ = 0)
    obtain ⟨δ, hδ, hα_src⟩ := Metric.mem_nhdsWithin_iff.mp ((hα_cont τ₀ hτ₀).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := I) (α τ₀)).mem_nhds (mem_extChartAt_source (I := I) (α τ₀))))
    refine Filter.mem_of_superset ((isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (mem_ball_self (half_pos hδ))) fun ⟨r, hr⟩ hdist ↦ ?_
    set c := max 0 (τ₀ - δ / 2); set e := min t (τ₀ + δ / 2)
    have hτ₀_ce : τ₀ ∈ Icc c e := ⟨max_le hτ₀.1 (by linarith), le_min hτ₀.2 (by linarith)⟩
    have hr_ce : r ∈ Icc c e := by
      rw [mem_preimage, mem_ball, Real.dist_eq, abs_sub_lt_iff] at hdist
      exact ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩
    have hsrc : ∀ τ ∈ Icc c e, α τ ∈ (extChartAt I (α τ₀)).source := fun τ hτ ↦ hα_src
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact
        ⟨by linarith [hτ.2, min_le_right t (τ₀ + δ / 2)],
          by linarith [hτ.1, le_max_right 0 (τ₀ - δ / 2)]⟩,
        (le_max_left 0 _).trans hτ.1, hτ.2.trans (min_le_left t _)⟩
    have hsub_eq : ∀ s ∈ Icc c e, H s = H c := fun s hs ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left 0 _)).mpr (hg_int.mono_set
          (Icc_subset_Icc_right (hs.1.trans (hs.2.trans (min_le_left t _))))))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hg_int.mono_set
          (Icc_subset_Icc (le_max_left 0 _) (hs.2.trans (min_le_left t _)))))
      have hsc := hce_eq (α τ₀) c e (le_max_left 0 _) (hτ₀_ce.1.trans hτ₀_ce.2)
        (min_le_left t _) hsrc s hs; dsimp only [H]; linarith
    change H r = 0; rw [hsub_eq r hr_ce, ← hsub_eq τ₀ hτ₀_ce, hτ₀S]
  have h_univ : {r : Icc (0 : ℝ) t | H r.1 = 0} = univ := @IsClopen.eq_univ (Icc (0 : ℝ) t) _
    (Subtype.preconnectedSpace isPreconnected_Icc) _
    ⟨isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hH_cont), hS_open⟩
    ⟨⟨0, left_mem_Icc.mpr ht⟩, show H 0 = 0 by simp [H, intervalIntegral.integral_same]⟩
  intro s hs; have hmem : (⟨s, hs⟩ : Icc (0 : ℝ) t) ∈ {r : Icc (0 : ℝ) t | H r.1 = 0} :=
    h_univ ▸ mem_univ _
  change H s = 0 at hmem; dsimp only [H] at hmem; linarith

private lemma extChartAt_eta_eq_add_integral {d : ℕ} (hd : 0 < d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {v : ℝ → EuclideanSpace ℝ (Fin d)} {t c e : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) {γ : ℝ → M}
    (hdom : ∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain (X ⟨0, hd⟩))
    (hca : 0 ≤ c) (hce : c ≤ e) (het : e ≤ t)
    (hη_cont : ContinuousOn (fun τ ↦ TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ)) (Icc 0 t))
    (hη_int : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g → ∀ s ∈ Icc 0 t,
      g (TauCeti.flowOf (X ⟨0, hd⟩) (t - s) (γ s)) = g (TauCeti.flowOf (X ⟨0, hd⟩) t q₀) +
        ∫ τ in (0 : ℝ)..s, mvfderiv I g (TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ))
          (transportedField (X ⟨0, hd⟩) (controlField X (v τ)) t τ
            (TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ)))) (y₀ : M)
    (hsrc : ∀ τ ∈ Icc c e, TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ) ∈ (extChartAt I y₀).source) :
    let X₁ := X ⟨0, hd⟩; let η : ℝ → M := fun τ ↦ TauCeti.flowOf X₁ (t - τ) (γ τ)
    IntegrableOn (fun τ ↦ chartField I y₀ (transportedField X₁ (controlField X (v τ)) t τ)
      (extChartAt I y₀ (η τ))) (Icc c e) ∧
      ∀ s ∈ Icc c e, extChartAt I y₀ (η s) = extChartAt I y₀ (η c) + ∫ τ in c..s,
        chartField I y₀ (transportedField X₁ (controlField X (v τ)) t τ)
          (extChartAt I y₀ (η τ)) := by
  intro X₁ η; have hX₁ := hX ⟨0, hd⟩; let κ := extChartAt I y₀; let W : ℝ → E :=
    fun τ ↦ chartField I y₀ (transportedField X₁ (controlField X (v τ)) t τ) (κ (η τ))
  have hsub : Icc c e ⊆ Icc 0 t := Icc_subset_Icc hca het
  have hη_dom : ∀ τ ∈ Icc 0 t, (τ - t, η τ) ∈ TauCeti.flowDomain X₁ := fun τ hτ ↦ by
    simpa only [neg_sub] using TauCeti.neg_mem_flowDomain_flowOf (hX₁.of_le (by simp)) (hdom τ hτ)
  have hW_int : IntegrableOn W (Icc c e) := (integrableOn_sum_memLp_smul hv hsub fun i τ₀ hτ₀ ↦
    continuousWithinAt_chartField_transportedField_comp hX₁ (hX i) (hη_cont.mono hsub) hτ₀
      (hsrc τ₀ hτ₀) (hη_dom τ₀ (hsub hτ₀))).congr ((ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun τ hτ ↦ by
      dsimp only [W]; rw [chartField_eq_mfderiv y₀ _ (hsrc τ hτ), transportedField_controlField,
        map_sum]; exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, ← chartField_eq_mfderiv y₀ _ (hsrc τ hτ)]; rfl).symm))
  refine ⟨hW_int, fun s hs ↦ ?_⟩
  have hK : IsCompact (κ '' (η '' Icc c e)) :=
    (isCompact_Icc.image_of_continuousOn (hη_cont.mono hsub)).image_of_continuousOn
      ((continuousOn_extChartAt y₀).mono fun _ ⟨τ, hτ, hy⟩ ↦ hy ▸ hsrc τ hτ)
  have hKt : κ '' (η '' Icc c e) ⊆ κ.target := by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩; exact κ.map_source (hsrc τ hτ)
  obtain ⟨σ, hσ_sm, hσ_one, hσ_comp, hσ_supp, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) (isOpen_extChartAt_target y₀) hKt
  obtain ⟨U_nhds, hU_open, hKU, hU1⟩ := mem_nhdsSet_iff_exists.mp hσ_one
  refine eq_of_forall_strongDual_eq fun ℓ ↦ ?_
  obtain ⟨g, hg_sm, -, -, hg_eq⟩ := TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    ((contMDiff_iff_contDiff.mp hσ_sm).mul ℓ.contDiff) hσ_comp.mul_right
    ((tsupport_mul_subset_left (f := σ) (g := ℓ)).trans hσ_supp)
  have hg_on : ∀ τ ∈ Icc c e, g (η τ) = ℓ (κ (η τ)) := fun τ hτ ↦ by
    have hm : κ (η τ) ∈ κ '' (η '' Icc c e) := ⟨η τ, ⟨τ, hτ, rfl⟩, rfl⟩
    have h1 := hg_eq (κ (η τ)) (hKt hm); rw [κ.left_inv (hsrc τ hτ)] at h1
    rw [h1, hU1 (hKU hm), one_mul]
  have hg_der : ∀ τ ∈ Icc c e, mvfderiv I g (η τ)
      (transportedField X₁ (controlField X (v τ)) t τ (η τ)) = ℓ (W τ) := fun τ hτ ↦ by
    have hzm : κ (η τ) ∈ κ '' (η '' Icc c e) := ⟨η τ, ⟨τ, hτ, rfl⟩, rfl⟩
    have hg_ev : (g ∘ κ.symm) =ᶠ[𝓝 (κ (η τ))] ℓ := by
      filter_upwards [(isOpen_extChartAt_target y₀).mem_nhds (hKt hzm),
        hU_open.mem_nhds (hKU hzm)] with y hy_tar hy_U
      change g (κ.symm y) = ℓ y; rw [hg_eq y hy_tar, hU1 hy_U, one_mul]
    rw [mvfderiv_eq_fderiv_chartField (f := g) _ (hsrc τ hτ), hg_ev.fderiv_eq, ℓ.fderiv]
  have hint_0t := integrableOn_mvfderiv_transportedField hd hX hv hη_cont hdom hg_sm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hca).mpr (hint_0t.mono_set
      (Icc_subset_Icc_right (hce.trans het)))) ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hs.1).mpr (hint_0t.mono_set (Icc_subset_Icc hca (hs.2.trans het))))
  have hsub_fc : g (η s) - g (η c) = ∫ τ in c..s, ℓ (W τ) :=
    (show g (η s) - g (η c) = ∫ τ in c..s, mvfderiv I g (η τ)
        (transportedField X₁ (controlField X (v τ)) t τ (η τ)) by
      linarith [hη_int g hg_sm s (hsub hs), hη_int g hg_sm c (hsub ⟨le_rfl, hce⟩), hadj]).trans
      (intervalIntegral.integral_congr fun τ hτ ↦
        hg_der τ ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩)
  rw [hg_on s hs, hg_on c ⟨le_rfl, hce⟩, ℓ.intervalIntegral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hW_int.mono_set (Icc_subset_Icc_right hs.2)))] at hsub_fc
  rw [map_add, ← hsub_fc]; ring

/-- **Variation of constants on manifolds for `u ≡ e₁`**: for a curve `γ : ℝ → M` staying in `(t
- τ, γ τ) ∈ flowDomain X₁` on
`[0, t]`, `γ` is controlled by `e₁ + v` starting at `q₀` iff `η τ := flowOf X₁ (t - τ) (γ τ)`
starts at `flowOf X₁ t q₀`, is continuous on `[0, t]`, and satisfies the integral equation along
`transportedField X₁ (controlField X (v τ)) t τ`. -/
theorem isControlledCurve_e1_iff_transported {d : ℕ} (hd : 0 < d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t)
    (hv : MemLp v 2 (volume.restrict (Icc 0 t))) {γ : ℝ → M}
    (hdom : ∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain (X ⟨0, hd⟩)) :
    let X₁ := X ⟨0, hd⟩; let η : ℝ → M := fun τ ↦ TauCeti.flowOf X₁ (t - τ) (γ τ)
    IsControlledCurve X q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ ↔
      (γ 0 = q₀ ∧ ContinuousOn η (Icc 0 t) ∧
        ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ s ∈ Icc 0 t,
          f (η s) = f (TauCeti.flowOf X₁ t q₀) + ∫ τ in (0 : ℝ)..s, mvfderiv I f (η τ)
            (transportedField X₁ (controlField X (v τ)) t τ (η τ))) := by
  intro X₁ η; have hX₁ := hX ⟨0, hd⟩
  have h1 : ContMDiff I I.tangent 1 (T% X₁) := hX₁.of_le (by simp)
  have hγ_of_η : ∀ τ ∈ Icc 0 t, γ τ = TauCeti.flowOf X₁ (τ - t) (η τ) := fun τ hτ ↦ by
    simpa only [neg_sub] using (TauCeti.flowOf_neg_flowOf h1 (hdom τ hτ)).symm
  have hη_dom : ∀ τ ∈ Icc 0 t, (τ - t, η τ) ∈ TauCeti.flowDomain X₁ := fun τ hτ ↦ by
    simpa only [neg_sub] using TauCeti.neg_mem_flowDomain_flowOf h1 (hdom τ hτ)
  have he1_lp : MemLp (fun τ ↦ e1Vec d + v τ) 2 (volume.restrict (Icc 0 t)) :=
    (memLp_const (e1Vec d)).add hv
  constructor
  · intro hγ
    rcases (isControlledCurve_iff X q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ).mp hγ with
      ⟨_, _, hγ0, hγ_cont, _⟩
    have hη_cont : ContinuousOn η (Icc 0 t) := (TauCeti.contMDiffOn_flowOf le_rfl
      h1).continuousOn.comp ((continuousOn_const.sub continuousOn_id).prodMk hγ_cont) hdom
    refine ⟨hγ0, hη_cont, fun f hf s hs ↦ ?_⟩
    have h_int_f := integrableOn_mvfderiv_transportedField hd hX hv hη_cont hdom hf
    simpa only [η, sub_zero, hγ0] using eq_add_intervalIntegral_of_chart_local ht hγ_cont
      (hf.continuous.continuousOn.comp hη_cont (mapsTo_univ _ _)) h_int_f
      (fun y₀ c e h0c hce het hsrc r hr ↦ by
        have hsub := Icc_subset_Icc h0c het
        have hU_int : IntegrableOn (fun τ ↦ chartField I y₀ (controlField X (e1Vec d + v τ))
            (extChartAt I y₀ (γ τ))) (Icc c e) := by
          simp_rw [chartField_controlField]; exact integrableOn_sum_memLp_smul he1_lp hsub fun i ↦
            (contDiffOn_chartField (hX i) y₀).continuousOn.comp
              ((continuousOn_extChartAt y₀).comp (hγ_cont.mono hsub) hsrc)
              fun τ hτ ↦ (extChartAt I y₀).map_source (hsrc τ hτ)
        have h_eq := local_flow_chart_integral hX₁ (t := t) (sgn := -1) hce hsrc
          (fun τ hτ ↦ by simpa only [neg_one_mul, neg_sub] using hdom τ (hsub hτ)) hU_int
          (fun u hu ↦ by simp_rw [chartField_controlField]; exact
            extChartAt_controlledCurve_eq_add_integral hX y₀ hγ h0c hce het hsrc u hu)
          hf (h_int_f.mono_set hsub) fun τ hτ ↦ by
            have hτ0t := hsub hτ; dsimp only [X₁, η]
            rw [show (-1 : ℝ) * (τ - t) = t - τ by ring, controlField_add, controlField_e1Vec hd,
              transportedField_eq_mfderiv hX₁ (hη_dom τ hτ0t)]
            simp only [map_add, neg_one_smul, map_neg]
            rw [TauCeti.mfderiv_flowOf_apply_self (v := X ⟨0, hd⟩) h1 (hdom τ hτ0t),
              neg_add_cancel_left]; generalize hq : TauCeti.flowOf (X ⟨0, hd⟩) (τ - t)
              (TauCeti.flowOf (X ⟨0, hd⟩) (t - τ) (γ τ)) = q
            have hqg : q = γ τ := hq.symm.trans (hγ_of_η τ hτ0t).symm; subst hqg; rfl
        simpa only [neg_one_mul, neg_sub] using h_eq r hr) s hs
  · rintro ⟨hγ0, hη_cont, hη_int⟩
    have hγ_cont : ContinuousOn γ (Icc 0 t) := ((TauCeti.contMDiffOn_flowOf le_rfl
      h1).continuousOn.comp ((continuousOn_id.sub continuousOn_const).prodMk hη_cont)
      hη_dom).congr hγ_of_η
    refine (isControlledCurve_iff X q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ).mpr
      ⟨ht, he1_lp, hγ0, hγ_cont, fun f hf s hs ↦ ?_⟩
    have h_int_f := integrableOn_mvfderiv_controlField hX he1_lp hγ_cont hf
    simpa only [hγ0] using eq_add_intervalIntegral_of_chart_local ht hη_cont
      (hf.continuous.continuousOn.comp hγ_cont (mapsTo_univ _ _)) h_int_f
      (fun y₀ c e h0c hce het hsrc r hr ↦ by
        have hsub := Icc_subset_Icc h0c het
        obtain ⟨hW_int, hη_eq⟩ := extChartAt_eta_eq_add_integral hd hX hv hdom
          h0c hce het hη_cont hη_int y₀ hsrc
        have h_eq := local_flow_chart_integral hX₁ (t := t) (sgn := 1) hce hsrc
          (fun τ hτ ↦ by rw [one_mul]; exact hη_dom τ (hsub hτ)) hW_int hη_eq hf
          (h_int_f.mono_set hsub) fun τ hτ ↦ by
            have hτ0t := hsub hτ; dsimp only [X₁, η]
            rw [one_mul, one_smul, transportedField_apply, VectorField.mpullback_apply,
              (isInvertible_mfderiv_flowOf hX₁ (hη_dom τ hτ0t)).1.self_apply_inverse,
              ← controlField_e1Vec (X := X) hd, ← controlField_add, ← hγ_of_η τ hτ0t]
        have h_eq' := h_eq r hr; simp only [one_mul] at h_eq'
        rwa [← hγ_of_η r (hsub hr), ← hγ_of_η c (hsub (left_mem_Icc.mpr hce))] at h_eq') s hs

/-- **Adapted endpoint representation**: when `γ` is controlled by
`e₁ + v` on `[0, t]` and remains in `flowDomain X₁`, the transported curve
`η τ := flowOf X₁ (t - τ) (γ τ)` starts at `flowOf X₁ t q₀`, satisfies the transported integral
equation, and meets `γ t = endpointMap` at time `t`. -/
theorem endpointMap_e1_add_eq_flowOf_transported {d : ℕ} (hd : 0 < d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ)
    (hdom : ∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain (X ⟨0, hd⟩)) :
    let X₁ := X ⟨0, hd⟩; let η : ℝ → M := fun τ ↦ TauCeti.flowOf X₁ (t - τ) (γ τ)
    η t = γ t ∧ γ t = endpointMap X q₀ (fun τ ↦ e1Vec d + v τ) t ∧
      η 0 = TauCeti.flowOf X₁ t q₀ ∧ ContinuousOn η (Icc 0 t) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ s ∈ Icc 0 t,
        f (η s) = f (TauCeti.flowOf X₁ t q₀) + ∫ τ in (0 : ℝ)..s, mvfderiv I f (η τ)
          (transportedField X₁ (controlField X (v τ)) t τ (η τ)) := by
  intro X₁ η; rcases (isControlledCurve_iff X q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ).mp hγ with
    ⟨ht, he1v_lp, hγ0, _, _⟩
  have hv : MemLp v 2 (volume.restrict (Icc 0 t)) := (show (fun τ ↦ (e1Vec d + v τ) - e1Vec d) = v
    by ext τ; simp) ▸ he1v_lp.sub (memLp_const (e1Vec d))
  obtain ⟨_, hη_cont, hη_int⟩ := (isControlledCurve_e1_iff_transported hd hX ht hv hdom).mp hγ
  exact ⟨by simp only [η, sub_self, TauCeti.flowOf_zero], (endpointMap_eq_of_isControlledCurve hX
    hγ).symm, by simp only [η, sub_zero, hγ0], hη_cont, hη_int⟩
end VariationOfConstants

end
end Papers.arxiv_2610_10813
