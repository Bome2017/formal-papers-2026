module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.OswaldErrorEstimate
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialFaceBubble
public import Papers.arxiv_2611_13588.PredictionWellPosedness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# A Posteriori Helper Infrastructure: Sobolev Facet Traces and Oswald Dirichlet Matching

Provides foundational Section 4 a posteriori infrastructure on conforming face-to-face simplicial
meshes (`IsConformingMesh Ω mesh σ Q`, `IsFaceToFaceMesh mesh`), under standard Lean axioms:

1. **Sobolev interior-facet jump vanishing**: any `u ∈ W^{1,2}(Ω)` satisfies
   `(w1pToBrokenH1 hmesh u).facetJump F = 0` almost everywhere on `F ∈ interiorMeshFacets Ω mesh`.
2. **Cell face patches and Oswald Dirichlet boundary matching**: `cellFacePatch` (with uniform
   cardinality bound `≤ d + 2`), `oswaldDirichletAvg` matching piecewise-`P_p` Dirichlet data `g_D`
   on `Γ_D`, and membership in `dirichletZeroSubmodule`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Interior-Facet Trace Continuity for `W^{1,2}(Ω)` Functions -/

section InteriorTraceJump

variable {d : ℕ} [NeZero d]

private def facetHyperplaneMap (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (ℝ ∙ simplexOutwardNormal T i)ᗮ →ᵃ[ℝ] Euc[d] where
  toFun y := simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d])
  linear := Submodule.subtype _
  map_vadd' _ _ := by simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]; abel

omit [NeZero d] in
private lemma facetHyperplaneMap_isometry (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    Isometry (facetHyperplaneMap T i) :=
  TauCeti.isometry_smul_add_coe (simplexFacetThreshold T i)

private lemma integrableOn_face_mul_facetTrace {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (i : Fin (d + 1)) {χ : Euc[d] → ℝ} (hχ : Continuous χ) :
    IntegrableOn (fun x ↦ χ x * (w1pToBrokenH1 hmesh u).facetTrace ⟨T, hT⟩ i x)
      (simplexFace T i) μHE[d - 1] := by
  have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_simplexFace_lt_top T i⟩
  have hχ_mem : MemLp χ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) := by
    obtain ⟨M, hM⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hχ.continuousOn
    exact MemLp.of_bound hχ.aestronglyMeasurable M
      ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM))
  exact hχ_mem.integrable_mul ((w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T, hT⟩ i)

omit [NeZero d] in
private lemma setIntegral_test_w1p_eq_zero {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {φ : Euc[d] → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφsub : tsupport φ ⊆ Ω) (v : Euc[d]) :
    ∫ x in Ω, (fderiv ℝ φ x v * TauCeti.W1p.value u x +
        φ x * ⟪v, TauCeti.W1p.gradient u x⟫) = 0 := by
  let ψ : 𝓓(⟨Ω, hmesh.isOpen⟩, ℝ) := ⟨φ, hφ, hφc, hφsub⟩
  have hweak := ((TauCeti.hasWeakFDerivOn_iff.mp
    (TauCeti.W1p.hasWeakFDerivOn u)) v).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hfd : ∀ x, lineDeriv ℝ (ψ : Euc[d] → ℝ) x v = fderiv ℝ φ x v := fun x ↦
    ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt v).lineDeriv
  have hsupp_fd : ∀ x ∉ Ω, fderiv ℝ φ x v * TauCeti.W1p.value u x = 0 := fun x hx ↦ by
    have hx_n : x ∉ tsupport φ := fun h ↦ hx (hφsub h)
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_n
    simp [h0.fderiv_eq]
  have hsupp_val : ∀ x ∉ Ω, φ x * ⟪v, TauCeti.W1p.gradient u x⟫ = 0 := fun x hx ↦ by
    have hx_n : x ∉ tsupport φ := fun h ↦ hx (hφsub h)
    rw [image_eq_zero_of_notMem_tsupport hx_n, zero_mul]
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt
          hmesh.isBounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨M₁, hM₁⟩ := hφc.isCompact.exists_bound_of_continuousOn
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  obtain ⟨M₂, hM₂⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have h1 : MemLp (fun x ↦ fderiv ℝ φ x v) 2 (volume.restrict Ω) :=
    MemLp.of_bound
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
      (max M₁ 0) (.of_forall fun x ↦ by
        by_cases hx : x ∈ tsupport φ
        · exact (hM₁ x hx).trans (le_max_left _ _)
        · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
          simp [h0.fderiv_eq])
  have h2 : MemLp (fun x ↦ φ x • v) 2 (volume.restrict Ω) :=
    MemLp.of_bound (hφ.continuous.smul continuous_const).aestronglyMeasurable (M₂ * ‖v‖)
      (.of_forall fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (by simpa using hM₂ x) (norm_nonneg v))
  have hint1 : Integrable (fun x ↦ fderiv ℝ φ x v * TauCeti.W1p.value u x) (volume.restrict Ω) :=
    h1.integrable_mul (Lp.memLp _)
  have hint2 : Integrable (fun x ↦ φ x * ⟪v, TauCeti.W1p.gradient u x⟫) (volume.restrict Ω) :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 h2
      (Lp.memLp (TauCeti.W1p.gradient u)))).congr (.of_forall fun x ↦ by
      dsimp only; rw [innerSL_apply_apply, real_inner_smul_left])
  rw [integral_add hint1 hint2]
  have heq1 : ∫ x, lineDeriv ℝ (ψ : Euc[d] → ℝ) x v • TauCeti.W1p.value u x =
      ∫ x in Ω, fderiv ℝ φ x v * TauCeti.W1p.value u x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hfd, smul_eq_mul]; exact hsupp_fd x hx]
    congr 1; ext x; rw [hfd, smul_eq_mul]
  have heq2 : ∫ x, (ψ : Euc[d] → ℝ) x • ⟪TauCeti.W1p.gradient u x, v⟫ =
      ∫ x in Ω, φ x * ⟪v, TauCeti.W1p.gradient u x⟫ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [smul_eq_mul, real_inner_comm]; exact hsupp_val x hx]
    congr 1; ext x; rw [smul_eq_mul, real_inner_comm]; rfl
  simp only [innerSL_apply_apply] at hweak
  change (∫ x in Ω, fderiv ℝ φ x v * TauCeti.W1p.value u x) +
    (∫ x in Ω, φ x * ⟪v, TauCeti.W1p.gradient u x⟫) = 0
  linarith [hweak, heq1, heq2]

private lemma setIntegral_simplexFace_eq_hyperplane' (T : MeshSimplex[d]) (i : Fin (d + 1))
    (g : Euc[d] → ℝ) :
    ∫ x in simplexFace T i, g x ∂μHE[d - 1] =
      ∫ y in (facetHyperplaneMap T i) ⁻¹' simplexFace T i, g (facetHyperplaneMap T i y) := by
  have hν := norm_simplexOutwardNormal T i
  have hsub : simplexFace T i ⊆ {x | ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i} :=
    fun x hx ↦ (TauCeti.mem_polyhedronFacet_iff.mp
      (simplexFace_eq_polyhedronFacet T i ▸ hx)).2
  have hmeas_face : MeasurableSet (simplexFace T i) := (isClosed_simplexFace T i).measurableSet
  have h1 := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (F := Euc[d]) hν
    (simplexFacetThreshold T i)
  rw [finrank_euclideanSpace_fin] at h1
  have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) =
      ((μHE[d - 1] : Measure Euc[d]).restrict
        {x | ⟪x, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i}).restrict
        (simplexFace T i) := by
    rw [Measure.restrict_restrict hmeas_face, Set.inter_eq_left.mpr hsub]
  have hmap_eq : (fun y : (ℝ ∙ simplexOutwardNormal T i)ᗮ ↦
      simplexFacetThreshold T i • simplexOutwardNormal T i + (y : Euc[d])) =
      ⇑(facetHyperplaneMap T i) := rfl
  rw [hrestr, h1, hmap_eq]
  exact (facetHyperplaneMap_isometry T i).isClosedEmbedding.measurableEmbedding.setIntegral_map
    g (simplexFace T i)

private lemma mem_openSimplexFace_partner {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) {x : Euc[d]} (hx : x ∈ openSimplexFace F.1 F.2) :
    x ∈ openSimplexFace (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2 := by
  obtain ⟨_, hface, _⟩ := hmesh.interiorPartner_spec hF
  have hxF : x ∈ simplexFace F.1 F.2 := ⟨(mem_closedInterior_iff_barycentricCoord_nonneg F.1 x).mpr
    fun j ↦ if hj : j = F.2 then hj ▸ hx.1.ge else (hx.2 j hj).le, hx.1⟩
  have hxb_pos : 0 < simplexFaceBubble (hmesh.interiorPartner F).1
      (hmesh.interiorPartner F).2 x := by
    rw [← simplexFaceBubble_eq_of_simplexFace_eq hface hxF]
    exact simplexFaceBubble_pos_of_mem_openSimplexFace hx
  have hxP : x ∈ simplexFace (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2 :=
    hface ▸ hxF
  refine ⟨hxP.2, fun j hj ↦ ?_⟩
  by_contra hle; push Not at hle
  have h0 : barycentricCoord (hmesh.interiorPartner F).1 j x = 0 :=
    le_antisymm hle ((mem_closedInterior_iff_barycentricCoord_nonneg _ x).mp hxP.1 j)
  rw [simplexFaceBubble_apply, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    h0] at hxb_pos
  exact lt_irrefl 0 hxb_pos

private lemma facetJump_w1pToBrokenH1_face_integral_zero
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh)
    (hT₁ : F.1 ∈ mesh)
    (hT₂ : (hmesh.interiorPartner F).1 ∈ mesh)
    {x₀ : Euc[d]} {δ : ℝ}
    (hball_T12 : Metric.ball x₀ δ ⊆ F.1.closedInterior ∪ (hmesh.interiorPartner F).1.closedInterior)
    (hball_Ω : Metric.ball x₀ δ ⊆ Ω)
    (hball_not_face₁ : ∀ j ≠ F.2, ∀ x ∈ Metric.ball x₀ δ,
      ⟪x, simplexOutwardNormal F.1 j⟫ < simplexFacetThreshold F.1 j)
    (hball_not_face₂ : ∀ j ≠ (hmesh.interiorPartner F).2, ∀ x ∈ Metric.ball x₀ δ,
      ⟪x, simplexOutwardNormal (hmesh.interiorPartner F).1 j⟫ <
        simplexFacetThreshold (hmesh.interiorPartner F).1 j)
    {φ : Euc[d] → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Metric.ball x₀ δ) :
    ∫ x in simplexFace F.1 F.2,
      φ x * ((w1pToBrokenH1 hmesh u).facetTrace ⟨F.1, hT₁⟩ F.2 x -
        (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
          (hmesh.interiorPartner F).2 x) ∂μHE[d - 1] = 0 := by
  obtain ⟨_, hface, hnorm⟩ := hmesh.interiorPartner_spec hF
  set T₁ := F.1; set i₁ := F.2
  set T₂ := (hmesh.interiorPartner F).1; set i₂ := (hmesh.interiorPartner F).2
  set ν := simplexOutwardNormal T₁ i₁
  set tr₁ := (w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁
  set tr₂ := (w1pToBrokenH1 hmesh u).facetTrace ⟨T₂, hT₂⟩ i₂
  have hzero_Ω := setIntegral_test_w1p_eq_zero hmesh u hφ_cd hφ_comp (hφ_tsupp.trans hball_Ω) ν
  have hT12_ne : T₁ ≠ T₂ := fun heq ↦ by
    have hpt_in : T₁.points i₁ ∉ simplexFace T₁ i₁ := fun h ↦ by
      have hb := h.2
      change barycentricCoord T₁ i₁ (T₁.points i₁) = 0 at hb
      rw [barycentricCoord_apply_vertex, ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim] at hb
      norm_num at hb
    have hi_eq : i₁ = i₂ := by_contra fun hne ↦ by
      have hmem : T₁.points i₁ ∈ simplexFace T₁ i₂ := ⟨T₁.point_mem_closedInterior i₁, by
        change barycentricCoord T₁ i₂ (T₁.points i₁) = 0
        rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr fun h0 ↦ (Ne.symm hne h0).elim]⟩
      have hmem' : T₁.points i₁ ∈ simplexFace T₂ i₂ := heq ▸ hmem
      exact hpt_in (hface ▸ hmem')
    have h2ν : (2 : ℝ) • ν = 0 := by
      rw [two_smul]; nth_rw 2 [← neg_neg ν]; rw [← hnorm, ← heq, ← hi_eq]
      simp [ν]
    have hn := congrArg norm h2ν
    have hν1 : ‖ν‖ = 1 := norm_simplexOutwardNormal T₁ i₁
    rw [norm_smul, norm_zero, Real.norm_ofNat, hν1, mul_one] at hn
    norm_num at hn
  have hdisj_int : Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) :=
    hmesh.disjoint_interior hT₁ hT₂ hT12_ne
  let F_fn : Euc[d] → ℝ := fun x ↦
    fderiv ℝ φ x ν * TauCeti.W1p.value u x + φ x * ⟪ν, TauCeti.W1p.gradient u x⟫
  have hF_zero : ∀ x ∉ Metric.ball x₀ δ, F_fn x = 0 := fun x hx ↦ by
    have hx_n : x ∉ tsupport φ := fun h ↦ hx (hφ_tsupp h)
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_n
    simp [F_fn, h0.fderiv_eq, image_eq_zero_of_notMem_tsupport hx_n]
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt
          hmesh.isBounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨M₁, hM₁⟩ := hφ_comp.isCompact.exists_bound_of_continuousOn
    ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  obtain ⟨M₂, hM₂⟩ := hφ_comp.exists_bound_of_continuous hφ_cd.continuous
  have h1 : MemLp (fun x ↦ fderiv ℝ φ x ν) 2 (volume.restrict Ω) :=
    MemLp.of_bound ((hφ_cd.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable (max M₁ 0) (.of_forall fun x ↦ by
        by_cases hx : x ∈ tsupport φ
        · exact (hM₁ x hx).trans (le_max_left _ _)
        · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
          simp [h0.fderiv_eq])
  have h2 : MemLp (fun x ↦ φ x • ν) 2 (volume.restrict Ω) :=
    MemLp.of_bound (hφ_cd.continuous.smul continuous_const).aestronglyMeasurable (M₂ * ‖ν‖)
      (.of_forall fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (by simpa using hM₂ x) (norm_nonneg ν))
  have hintΩ : IntegrableOn F_fn Ω volume :=
    (h1.integrable_mul (Lp.memLp _)).add ((memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 h2 (Lp.memLp (TauCeti.W1p.gradient u)))).congr
      (.of_forall fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_smul_left]))
  have h_ae_sub : Metric.ball x₀ δ ≤ᵐ[volume]
      interior T₁.closedInterior ∪ interior T₂.closedInterior := by
    rw [ae_subset]
    refine measure_mono_null (t := frontier T₁.closedInterior ∪ frontier T₂.closedInterior)
      (fun x hx ↦ ?_) (measure_union_null
        (volume_frontier_closedInterior_eq_zero T₁)
        (volume_frontier_closedInterior_eq_zero T₂))
    rcases hball_T12 hx.1 with hx1 | hx2
    · exact Or.inl ((isClosed_closedInterior T₁).frontier_eq ▸ ⟨hx1, fun h ↦ hx.2 (Or.inl h)⟩)
    · exact Or.inr ((isClosed_closedInterior T₂).frontier_eq ▸ ⟨hx2, fun h ↦ hx.2 (Or.inr h)⟩)
  have h_eq1 : ∫ x in Ω, F_fn x = ∫ x in Metric.ball x₀ δ, F_fn x := by
    rw [← Set.inter_eq_right.mpr hball_Ω, ← setIntegral_indicator Metric.isOpen_ball.measurableSet]
    refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
    by_cases hx : x ∈ Metric.ball x₀ δ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hF_zero x hx]
  have h_eq2 : ∫ x in Metric.ball x₀ δ, F_fn x =
      ∫ x in interior T₁.closedInterior ∪ interior T₂.closedInterior, F_fn x := by
    have hind1 : ∫ x in Metric.ball x₀ δ, F_fn x =
        ∫ x in interior T₁.closedInterior ∪ interior T₂.closedInterior,
          (Metric.ball x₀ δ).indicator F_fn x := by
      have hae_set : Metric.ball x₀ δ =ᵐ[volume]
          (interior T₁.closedInterior ∪ interior T₂.closedInterior) ∩ Metric.ball x₀ δ := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · exact measure_mono_null
            (fun x (hx : x ∈ Metric.ball x₀ δ \
              ((interior T₁.closedInterior ∪ interior T₂.closedInterior) ∩ Metric.ball x₀ δ)) ↦
              And.intro hx.1 (fun h ↦ hx.2 (And.intro h hx.1)))
            (ae_subset.mp h_ae_sub)
        · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right, measure_empty]
      rw [setIntegral_congr_set hae_set, ← setIntegral_indicator Metric.isOpen_ball.measurableSet]
    rw [hind1]
    refine setIntegral_congr_fun
      (isOpen_interior.union isOpen_interior).measurableSet fun x _ ↦ ?_
    by_cases hx : x ∈ Metric.ball x₀ δ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hF_zero x hx]
  have hΩ_split : ∫ x in Ω, F_fn x =
      (∫ x in simplexOpen T₁, F_fn x) + (∫ x in simplexOpen T₂, F_fn x) := by
    rw [h_eq1, h_eq2, setIntegral_union hdisj_int isOpen_interior.measurableSet
      (hintΩ.mono_set (hmesh.interior_subset hT₁))
      (hintΩ.mono_set (hmesh.interior_subset hT₂)), coe_simplexOpen T₁, coe_simplexOpen T₂]
  have hgg1 := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) (F := Euc[d]) ENNReal.ofNat_ne_top (norm_simplexOutwardNormal T₁)
    (pairwise_ne_simplexOutwardNormal T₁) (isBounded_simplexOpen T₁)
    ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) (hφ_cd.of_le (by simp)) ν
  have hgg2 := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) (F := Euc[d]) ENNReal.ofNat_ne_top (norm_simplexOutwardNormal T₂)
    (pairwise_ne_simplexOutwardNormal T₂) (isBounded_simplexOpen T₂)
    ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) (hφ_cd.of_le (by simp)) ν
  have hsum1 : ∑ j : Fin (d + 1), ⟪ν, simplexOutwardNormal T₁ j⟫ *
      ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal T₁) (simplexFacetThreshold T₁) j,
        φ x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T₁) j ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) x
          ∂μHE[Module.finrank ℝ Euc[d] - 1] =
      ∫ x in simplexFace T₁ i₁, φ x * tr₁ x ∂μHE[d - 1] := by
    rw [Finset.sum_eq_single i₁]
    · rw [real_inner_self_eq_norm_sq, norm_simplexOutwardNormal T₁ i₁, one_pow, one_mul,
        ← BrokenH1Fun.measure_facet_eq T₁ i₁]
      rfl
    · intro j _ hji
      have hvan : ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal T₁)
          (simplexFacetThreshold T₁) j,
          φ x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T₁) j ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) x
            ∂μHE[Module.finrank ℝ Euc[d] - 1] = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [← simplexFace_eq_polyhedronFacet] at hx
        have hx_not : x ∉ Metric.ball x₀ δ := fun hxb ↦
          (hball_not_face₁ j hji x hxb).ne ((barycentricCoord_eq_zero_iff_inner_eq T₁ j x).mp hx.2)
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h ↦ hx_not (hφ_tsupp h)) _
      rw [hvan, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hsum2 : ∑ j : Fin (d + 1), ⟪ν, simplexOutwardNormal T₂ j⟫ *
      ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal T₂) (simplexFacetThreshold T₂) j,
        φ x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T₂) j ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x
          ∂μHE[Module.finrank ℝ Euc[d] - 1] =
      -∫ x in simplexFace T₁ i₁, φ x * tr₂ x ∂μHE[d - 1] := by
    rw [Finset.sum_eq_single i₂]
    · have htr2_int : ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal T₂)
          (simplexFacetThreshold T₂) i₂,
          φ x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T₂) i₂ ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x
            ∂μHE[Module.finrank ℝ Euc[d] - 1] =
          ∫ x in simplexFace T₁ i₁, φ x * tr₂ x ∂μHE[d - 1] := by
        rw [hface, ← BrokenH1Fun.measure_facet_eq T₂ i₂]
        rfl
      rw [htr2_int, hnorm, inner_neg_right, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal T₁ i₁]
      ring
    · intro j _ hji
      have hvan : ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal T₂)
          (simplexFacetThreshold T₂) j,
          φ x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T₂) j ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x
            ∂μHE[Module.finrank ℝ Euc[d] - 1] = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [← simplexFace_eq_polyhedronFacet] at hx
        have hx_not : x ∉ Metric.ball x₀ δ := fun hxb ↦
          (hball_not_face₂ j hji x hxb).ne ((barycentricCoord_eq_zero_iff_inner_eq T₂ j x).mp hx.2)
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h ↦ hx_not (hφ_tsupp h)) _
      rw [hvan, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hcell_eq1 : ∫ x in simplexOpen T₁, F_fn x =
      ∫ x in simplexOpen T₁, (fderiv ℝ φ x ν *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) x +
        φ x * ⟪ν, TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) x⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (U := simplexOpen T₁)
        (simplexOpen_le_domain hmesh hT₁) u,
      TauCeti.W1p.gradient_restrictL_ae (U := simplexOpen T₁)
        (simplexOpen_le_domain hmesh hT₁) u] with x hv hg
    change fderiv ℝ φ x ν * TauCeti.W1p.value u x + φ x * ⟪ν, TauCeti.W1p.gradient u x⟫ =
      fderiv ℝ φ x ν * TauCeti.W1p.value (TauCeti.W1p.restrictL _ u) x +
      φ x * ⟪ν, TauCeti.W1p.gradient (TauCeti.W1p.restrictL _ u) x⟫
    rw [hv, hg]
  have hcell_eq2 : ∫ x in simplexOpen T₂, F_fn x =
      ∫ x in simplexOpen T₂, (fderiv ℝ φ x ν *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x +
        φ x * ⟪ν, TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (U := simplexOpen T₂)
        (simplexOpen_le_domain hmesh hT₂) u,
      TauCeti.W1p.gradient_restrictL_ae (U := simplexOpen T₂)
        (simplexOpen_le_domain hmesh hT₂) u] with x hv hg
    change fderiv ℝ φ x ν * TauCeti.W1p.value u x + φ x * ⟪ν, TauCeti.W1p.gradient u x⟫ =
      fderiv ℝ φ x ν * TauCeti.W1p.value (TauCeti.W1p.restrictL _ u) x +
      φ x * ⟪ν, TauCeti.W1p.gradient (TauCeti.W1p.restrictL _ u) x⟫
    rw [hv, hg]
  have hgg1' : ∫ x in simplexOpen T₁, (fderiv ℝ φ x ν *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) x +
        φ x * ⟪ν, TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell ⟨T₁, hT₁⟩) x⟫) =
      ∫ x in simplexFace T₁ i₁, φ x * tr₁ x ∂μHE[d - 1] := by
    change ∫ x in TauCeti.openPolyhedron (simplexOutwardNormal T₁) (simplexFacetThreshold T₁),
        _ = _
    rw [hgg1, hsum1]
  have hgg2' : ∫ x in simplexOpen T₂, (fderiv ℝ φ x ν *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x +
        φ x * ⟪ν, TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell ⟨T₂, hT₂⟩) x⟫) =
      -∫ x in simplexFace T₁ i₁, φ x * tr₂ x ∂μHE[d - 1] := by
    change ∫ x in TauCeti.openPolyhedron (simplexOutwardNormal T₂) (simplexFacetThreshold T₂),
        _ = _
    rw [hgg2, hsum2]
  have hi1 := integrableOn_face_mul_facetTrace hmesh u hT₁ i₁ hφ_cd.continuous
  have hi2 : IntegrableOn (fun x ↦ φ x * tr₂ x) (simplexFace T₁ i₁) μHE[d - 1] := by
    rw [hface]
    exact integrableOn_face_mul_facetTrace hmesh u hT₂ i₂ hφ_cd.continuous
  have hsub : (fun x ↦ φ x * (tr₁ x - tr₂ x)) = fun x ↦ φ x * tr₁ x - φ x * tr₂ x := by
    ext x; ring
  rw [hsub, integral_sub hi1 hi2]
  linarith [hzero_Ω, hΩ_split, hcell_eq1, hcell_eq2, hgg1', hgg2']

private lemma facetJump_w1pToBrokenH1_contDiff_integral_zero
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh)
    (hT₁ : F.1 ∈ mesh)
    (hT₂ : (hmesh.interiorPartner F).1 ∈ mesh)
    {y₀ : (ℝ ∙ simplexOutwardNormal F.1 F.2)ᗮ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hball_T12 : Metric.ball (facetHyperplaneMap F.1 F.2 y₀) δ ⊆
      F.1.closedInterior ∪ (hmesh.interiorPartner F).1.closedInterior)
    (hball_Ω : Metric.ball (facetHyperplaneMap F.1 F.2 y₀) δ ⊆ Ω)
    (hball_not_face₁ : ∀ j ≠ F.2, ∀ x ∈ Metric.ball (facetHyperplaneMap F.1 F.2 y₀) δ,
      ⟪x, simplexOutwardNormal F.1 j⟫ < simplexFacetThreshold F.1 j)
    (hball_not_face₂ : ∀ j ≠ (hmesh.interiorPartner F).2,
      ∀ x ∈ Metric.ball (facetHyperplaneMap F.1 F.2 y₀) δ,
        ⟪x, simplexOutwardNormal (hmesh.interiorPartner F).1 j⟫ <
          simplexFacetThreshold (hmesh.interiorPartner F).1 j)
    (hball_sub_pre : Metric.ball y₀ (δ / 2) ⊆
      (facetHyperplaneMap F.1 F.2) ⁻¹' simplexFace F.1 F.2)
    {g : (ℝ ∙ simplexOutwardNormal F.1 F.2)ᗮ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Metric.ball y₀ (δ / 2)) :
    ∫ y, g y • ((w1pToBrokenH1 hmesh u).facetTrace ⟨F.1, hT₁⟩ F.2
        (facetHyperplaneMap F.1 F.2 y) -
      (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
        (hmesh.interiorPartner F).2 (facetHyperplaneMap F.1 F.2 y)) = 0 := by
  let T₁ := F.1
  let i₁ := F.2
  let ν := simplexOutwardNormal T₁ i₁
  let c := simplexFacetThreshold T₁ i₁
  let H := (ℝ ∙ ν)ᗮ
  let x₀ := facetHyperplaneMap T₁ i₁ y₀
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let P_H : Euc[d] →L[ℝ] H := H.orthogonalProjectionOnto
  let φ : Euc[d] → ℝ := fun x ↦ g (P_H (x - c • ν)) * b (⟪x, ν⟫ - c)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have h_inner_eq : (fun x : Euc[d] ↦ ⟪x, ν⟫ - c) = fun x ↦ (innerSL ℝ ν) x - c := by
      ext x; rw [innerSL_apply_apply, real_inner_comm]
    have h1 : ContDiff ℝ ∞ (fun x : Euc[d] ↦ g (P_H (x - c • ν))) :=
      hg.comp (P_H.contDiff.comp (contDiff_id.sub contDiff_const))
    have h2 : ContDiff ℝ ∞ (fun x : Euc[d] ↦ b (⟪x, ν⟫ - c)) :=
      b.contDiff.comp (h_inner_eq ▸ ((innerSL ℝ ν).contDiff (n := ∞)).sub contDiff_const)
    exact h1.mul h2
  have hφ_supp_sub : Function.support φ ⊆ Metric.closedBall x₀ (δ * (3 / 4)) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hg0 : g (P_H (x - c • ν)) ≠ 0 := left_ne_zero_of_mul hx
    have hb0 : b (⟪x, ν⟫ - c) ≠ 0 := right_ne_zero_of_mul hx
    have hp_ball : P_H (x - c • ν) ∈ Metric.ball y₀ (δ / 2) :=
      hgs (subset_tsupport g (Function.mem_support.mpr hg0))
    have hb_ball : ⟪x, ν⟫ - c ∈ Metric.ball (0 : ℝ) b.rOut := by
      rw [← b.support_eq]; exact hb0
    let z : Euc[d] := x - c • ν - (⟪x, ν⟫ - c) • ν
    have hz_mem : z ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp only [z, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [norm_simplexOutwardNormal T₁ i₁]; ring
    have hperp : (⟪x, ν⟫ - c) • ν ∈ Hᗮ := by
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ν))
    have hP_eq : (P_H (x - c • ν) : Euc[d]) = z := by
      have hsum : x - c • ν = z + (⟪x, ν⟫ - c) • ν := by simp [z]
      rw [hsum, map_add]
      have h1 : P_H z = ⟨z, hz_mem⟩ := H.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hz_mem⟩
      have h2 : P_H ((⟪x, ν⟫ - c) • ν) = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hperp
      rw [h1, h2, add_zero]
    have hsplit : x - x₀ = ((P_H (x - c • ν) : Euc[d]) - (y₀ : Euc[d])) +
        (⟪x, ν⟫ - c) • ν := by
      have hx0_orth : x₀ - c • ν = (y₀ : Euc[d]) := by
        change c • ν + (y₀ : Euc[d]) - c • ν = (y₀ : Euc[d])
        abel
      rw [hP_eq, ← hx0_orth]; simp only [z]; abel
    have horth_diff : ⟪(P_H (x - c • ν) : Euc[d]) - (y₀ : Euc[d]), (⟪x, ν⟫ - c) • ν⟫ = 0 := by
      rw [real_inner_smul_right, inner_sub_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (P_H (x - c • ν)).2,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y₀.2, sub_zero, mul_zero]
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - x₀‖ ^ 2 ≤ (δ * (3 / 4)) ^ 2 := by
      rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_diff,
        ← sq, ← sq]
      have h1 : ‖(P_H (x - c • ν) : Euc[d]) - (y₀ : Euc[d])‖ < δ / 2 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hp_ball
      have h2 : |⟪x, ν⟫ - c| < δ / 2 := by
        simpa [Real.dist_eq, b] using Metric.mem_ball.mp hb_ball
      have h2' : ‖(⟪x, ν⟫ - c) • ν‖ < δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, norm_simplexOutwardNormal T₁ i₁, mul_one]; exact h2
      nlinarith [norm_nonneg ((P_H (x - c • ν) : Euc[d]) - (y₀ : Euc[d])),
        norm_nonneg ((⟪x, ν⟫ - c) • ν)]
    exact (Real.le_sqrt_of_sq_le (by simpa [Real.norm_eq_abs] using hsq)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hφ_comp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hφ_supp_sub
  have hφ_tsupp : tsupport φ ⊆ Metric.ball x₀ δ :=
    (closure_minimal hφ_supp_sub isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  have hface_zero := facetJump_w1pToBrokenH1_face_integral_zero hmesh u hF hT₁ hT₂
    hball_T12 hball_Ω hball_not_face₁ hball_not_face₂ hφ_cd hφ_comp hφ_tsupp
  rw [setIntegral_simplexFace_eq_hyperplane'] at hface_zero
  have hφ_map : ∀ y : H, φ (facetHyperplaneMap T₁ i₁ y) = g y := fun y ↦ by
    have hP : P_H (facetHyperplaneMap T₁ i₁ y - c • ν) = y := by
      have heq : facetHyperplaneMap T₁ i₁ y - c • ν = (y : Euc[d]) := by
        change c • ν + (y : Euc[d]) - c • ν = (y : Euc[d])
        abel
      rw [heq]; exact H.orthogonalProjectionOnto_mem_subspace_eq_self y
    have hin : ⟪facetHyperplaneMap T₁ i₁ y, ν⟫ - c = 0 := by
      change ⟪c • ν + (y : Euc[d]), ν⟫ - c = 0
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal T₁ i₁,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
      ring
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    dsimp only [φ]; rw [hP, hin, hb0, mul_one]
  have hg_zero : ∀ y ∉ Metric.ball y₀ (δ / 2), g y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hgs h))
  have h_eq_pre : ∫ y,
      g y • ((w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁ (facetHyperplaneMap T₁ i₁ y) -
        (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
          (hmesh.interiorPartner F).2 (facetHyperplaneMap T₁ i₁ y)) =
      ∫ y in (facetHyperplaneMap T₁ i₁) ⁻¹' simplexFace T₁ i₁,
        φ (facetHyperplaneMap T₁ i₁ y) *
          ((w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁ (facetHyperplaneMap T₁ i₁ y) -
            (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
              (hmesh.interiorPartner F).2 (facetHyperplaneMap T₁ i₁ y)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball y₀ (δ / 2))
      (f := fun y : H ↦
        g y • ((w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁ (facetHyperplaneMap T₁ i₁ y) -
          (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
            (hmesh.interiorPartner F).2 (facetHyperplaneMap T₁ i₁ y)))
      fun y hy ↦ by rw [hg_zero y hy, zero_smul]]
    rw [← Set.inter_eq_right.mpr hball_sub_pre,
      ← setIntegral_indicator Metric.isOpen_ball.measurableSet]
    refine setIntegral_congr_fun
      ((facetHyperplaneMap_isometry T₁ i₁).continuous.measurable
        (isClosed_simplexFace T₁ i₁).measurableSet) fun y _ ↦ ?_
    rw [hφ_map y]
    by_cases hy : y ∈ Metric.ball y₀ (δ / 2)
    · simp [Set.indicator_of_mem hy, smul_eq_mul]
    · simp [Set.indicator_of_notMem hy, hg_zero y hy]
  rw [h_eq_pre, hface_zero]

private lemma facetJump_w1pToBrokenH1_ball_subset_union
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh)
    {x₀ : Euc[d]} (hx₀_1 : x₀ ∈ openSimplexFace F.1 F.2)
    {δ₁ δ₂ : ℝ}
    (hopen₁ : TauCeti.openPolyhedron (simplexOutwardNormal F.1) (simplexFacetThreshold F.1) ∩
        Metric.ball x₀ δ₁ =
      {z | ⟪z, simplexOutwardNormal F.1 F.2⟫ < simplexFacetThreshold F.1 F.2} ∩
        Metric.ball x₀ δ₁)
    (hopen₂ : TauCeti.openPolyhedron (simplexOutwardNormal (hmesh.interiorPartner F).1)
          (simplexFacetThreshold (hmesh.interiorPartner F).1) ∩ Metric.ball x₀ δ₂ =
        {z | ⟪z, simplexOutwardNormal (hmesh.interiorPartner F).1
          (hmesh.interiorPartner F).2⟫ <
          simplexFacetThreshold (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2} ∩
          Metric.ball x₀ δ₂)
    {δ : ℝ} (hball_d : Metric.ball x₀ δ ⊆ Metric.ball x₀ (min δ₁ δ₂)) :
    Metric.ball x₀ δ ⊆ F.1.closedInterior ∪ (hmesh.interiorPartner F).1.closedInterior := by
  obtain ⟨_, _, hnorm⟩ := hmesh.interiorPartner_spec hF
  let T₁ := F.1
  let i₁ := F.2
  let T₂ := (hmesh.interiorPartner F).1
  let i₂ := (hmesh.interiorPartner F).2
  let ν := simplexOutwardNormal T₁ i₁
  let c := simplexFacetThreshold T₁ i₁
  have hx₀_2 : x₀ ∈ openSimplexFace T₂ i₂ := mem_openSimplexFace_partner hmesh hF hx₀_1
  have hx₀_p1 : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T₁)
      (simplexFacetThreshold T₁) i₁ := openSimplexFace_eq_openPolyhedronFacet T₁ i₁ ▸ hx₀_1
  have hx₀_p2 : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T₂)
      (simplexFacetThreshold T₂) i₂ := openSimplexFace_eq_openPolyhedronFacet T₂ i₂ ▸ hx₀_2
  intro z hz
  have hz_d : z ∈ Metric.ball x₀ (min δ₁ δ₂) := hball_d hz
  rcases le_total ⟪z, ν⟫ c with hle | hge
  · refine Or.inl ?_
    rw [← closure_interior_closedInterior T₁, interior_closedInterior_eq_openPolyhedron]
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure (((Set.ext_iff.mp hopen₁ z).mpr
        ⟨hlt, Metric.ball_subset_ball (min_le_left _ _) hz_d⟩).1)
    · have hlim : Tendsto (fun t : ℝ ↦ z - t • ν) (𝓝[>] 0) (𝓝 z) := by
        have h1 : Tendsto (fun t : ℝ ↦ z - t • ν) (𝓝[>] (0 : ℝ)) (𝓝 (z - (0 : ℝ) • ν)) :=
          (tendsto_const_nhds.sub
            ((continuous_id.smul continuous_const :
              Continuous (fun t : ℝ ↦ t • ν)).tendsto 0)).mono_left nhdsWithin_le_nhds
        rwa [zero_smul, sub_zero] at h1
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < δ₁ - dist z x₀ by
        have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hz_d)
        linarith)] with t ⟨ht0, htd⟩
      have hzt_ball : z - t • ν ∈ Metric.ball x₀ δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖(z - t • ν) - x₀‖ = ‖(z - x₀) - t • ν‖ := by abel_nf
          _ ≤ ‖z - x₀‖ + ‖t • ν‖ := norm_sub_le _ _
          _ = dist z x₀ + t := by
              rw [← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht0.le,
                norm_simplexOutwardNormal T₁ i₁, mul_one]
          _ < δ₁ := by linarith
      have hzt_lt : ⟪z - t • ν, ν⟫ < c := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_simplexOutwardNormal T₁ i₁, heq]; linarith
      exact ((Set.ext_iff.mp hopen₁ (z - t • ν)).mpr ⟨hzt_lt, hzt_ball⟩).1
  · refine Or.inr ?_
    rw [← closure_interior_closedInterior T₂, interior_closedInterior_eq_openPolyhedron]
    have hc₂ : ⟪x₀, simplexOutwardNormal T₂ i₂⟫ = simplexFacetThreshold T₂ i₂ := hx₀_p2.2.1
    have hzc₂ : ⟪z, simplexOutwardNormal T₂ i₂⟫ ≤ simplexFacetThreshold T₂ i₂ := by
      rw [← hc₂, hnorm, inner_neg_right, inner_neg_right, hx₀_p1.2.1]; linarith
    rcases hzc₂.lt_or_eq with hlt | heq
    · exact subset_closure (((Set.ext_iff.mp hopen₂ z).mpr
        ⟨hlt, Metric.ball_subset_ball (min_le_right _ _) hz_d⟩).1)
    · have hlim : Tendsto (fun t : ℝ ↦ z - t • simplexOutwardNormal T₂ i₂)
          (𝓝[>] 0) (𝓝 z) := by
        have h1 : Tendsto (fun t : ℝ ↦ z - t • simplexOutwardNormal T₂ i₂)
            (𝓝[>] (0 : ℝ)) (𝓝 (z - (0 : ℝ) • simplexOutwardNormal T₂ i₂)) :=
          (tendsto_const_nhds.sub
            ((continuous_id.smul continuous_const :
              Continuous (fun t : ℝ ↦ t • simplexOutwardNormal T₂ i₂)).tendsto 0)).mono_left
              nhdsWithin_le_nhds
        rwa [zero_smul, sub_zero] at h1
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < δ₂ - dist z x₀ by
        have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hz_d)
        linarith)] with t ⟨ht0, htd⟩
      have hzt_ball : z - t • simplexOutwardNormal T₂ i₂ ∈ Metric.ball x₀ δ₂ := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖(z - t • simplexOutwardNormal T₂ i₂) - x₀‖
              = ‖(z - x₀) - t • simplexOutwardNormal T₂ i₂‖ := by abel_nf
          _ ≤ ‖z - x₀‖ + ‖t • simplexOutwardNormal T₂ i₂‖ := norm_sub_le _ _
          _ = dist z x₀ + t := by
              rw [← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht0.le,
                norm_simplexOutwardNormal T₂ i₂, mul_one]
          _ < δ₂ := by linarith
      have hzt_lt : ⟪z - t • simplexOutwardNormal T₂ i₂, simplexOutwardNormal T₂ i₂⟫ <
          simplexFacetThreshold T₂ i₂ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_simplexOutwardNormal T₂ i₂, heq]; linarith
      exact ((Set.ext_iff.mp hopen₂ _).mpr ⟨hzt_lt, hzt_ball⟩).1

private lemma facetJump_w1pToBrokenH1_local_ae_zero
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh)
    (hT₁ : F.1 ∈ mesh)
    (hT₂ : (hmesh.interiorPartner F).1 ∈ mesh)
    (hmem_diff : MemLp (fun y : (ℝ ∙ simplexOutwardNormal F.1 F.2)ᗮ ↦
      (w1pToBrokenH1 hmesh u).facetTrace ⟨F.1, hT₁⟩ F.2 (facetHyperplaneMap F.1 F.2 y) -
      (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
        (hmesh.interiorPartner F).2 (facetHyperplaneMap F.1 F.2 y)) 2
      (volume.restrict ((facetHyperplaneMap F.1 F.2) ⁻¹' simplexFace F.1 F.2)))
    (y₀ : (ℝ ∙ simplexOutwardNormal F.1 F.2)ᗮ)
    (hy₀ : y₀ ∈ (facetHyperplaneMap F.1 F.2) ⁻¹' openSimplexFace F.1 F.2) :
    ∃ δ > (0 : ℝ),
      Metric.ball y₀ δ ⊆ (facetHyperplaneMap F.1 F.2) ⁻¹' openSimplexFace F.1 F.2 ∧
      (∀ᵐ y ∂volume.restrict (Metric.ball y₀ δ),
        ((w1pToBrokenH1 hmesh u).facetTrace ⟨F.1, hT₁⟩ F.2 (facetHyperplaneMap F.1 F.2 y) -
          (w1pToBrokenH1 hmesh u).facetTrace ⟨(hmesh.interiorPartner F).1, hT₂⟩
            (hmesh.interiorPartner F).2 (facetHyperplaneMap F.1 F.2 y)) = 0) := by
  classical
  let T₁ := F.1
  let i₁ := F.2
  let T₂ := (hmesh.interiorPartner F).1
  let i₂ := (hmesh.interiorPartner F).2
  let ν := simplexOutwardNormal T₁ i₁
  let c := simplexFacetThreshold T₁ i₁
  let H := (ℝ ∙ ν)ᗮ
  let x₀ := facetHyperplaneMap T₁ i₁ y₀
  have hx₀_1 : x₀ ∈ openSimplexFace T₁ i₁ := hy₀
  have hx₀_2 : x₀ ∈ openSimplexFace T₂ i₂ := mem_openSimplexFace_partner hmesh hF hx₀_1
  have hx₀_p1 : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T₁)
      (simplexFacetThreshold T₁) i₁ := openSimplexFace_eq_openPolyhedronFacet T₁ i₁ ▸ hx₀_1
  have hx₀_p2 : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T₂)
      (simplexFacetThreshold T₂) i₂ := openSimplexFace_eq_openPolyhedronFacet T₂ i₂ ▸ hx₀_2
  obtain ⟨δ₁, hδ₁, hopen₁, _⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T₁) (simplexFacetThreshold T₁) hx₀_p1
  obtain ⟨δ₂, hδ₂, hopen₂, _⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T₂) (simplexFacetThreshold T₂) hx₀_p2
  let W : Set Euc[d] := Metric.ball x₀ (min δ₁ δ₂) ∩
    (⋂ j : {j : Fin (d + 1) // j ≠ i₁},
      {z | ⟪z, simplexOutwardNormal T₁ j.1⟫ < simplexFacetThreshold T₁ j.1}) ∩
    (⋂ j : {j : Fin (d + 1) // j ≠ i₂},
      {z | ⟪z, simplexOutwardNormal T₂ j.1⟫ < simplexFacetThreshold T₂ j.1})
  have hW_open : IsOpen W := (Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_id.inner continuous_const) continuous_const)).inter
    (isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have hx₀_W : x₀ ∈ W := ⟨⟨Metric.mem_ball_self (lt_min hδ₁ hδ₂),
    mem_iInter.mpr fun j ↦ hx₀_p1.2.2 j.1 j.2⟩,
    mem_iInter.mpr fun j ↦ hx₀_p2.2.2 j.1 j.2⟩
  obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀_W
  have hball_T12 : Metric.ball x₀ δ ⊆ T₁.closedInterior ∪ T₂.closedInterior :=
    facetJump_w1pToBrokenH1_ball_subset_union hmesh hF hx₀_1 hopen₁ hopen₂
      fun _ hz ↦ (hball_W hz).1.1
  have hball_Ω : Metric.ball x₀ δ ⊆ Ω := hmesh.interior_closure ▸
    interior_maximal (hball_T12.trans (Set.union_subset
      (hmesh.closedInterior_subset_closure hT₁) (hmesh.closedInterior_subset_closure hT₂)))
      Metric.isOpen_ball
  have hball_pre_O : Metric.ball y₀ δ ⊆ (facetHyperplaneMap T₁ i₁) ⁻¹' openSimplexFace T₁ i₁ :=
    fun y hy ↦ by
      have hmap_ball : facetHyperplaneMap T₁ i₁ y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖(c • ν + (y : Euc[d])) - (c • ν + (y₀ : Euc[d]))‖ < δ
        rw [show (c • ν + (y : Euc[d])) - (c • ν + (y₀ : Euc[d])) = (y : Euc[d]) - (y₀ : Euc[d])
          from by abel]
        exact Metric.mem_ball.mp hy
      have hz := hball_W hmap_ball
      change facetHyperplaneMap T₁ i₁ y ∈ openSimplexFace T₁ i₁
      rw [openSimplexFace_eq_openPolyhedronFacet, TauCeti.mem_openPolyhedronFacet_iff]
      have hy_in : ⟪facetHyperplaneMap T₁ i₁ y, ν⟫ = c := by
        change ⟪c • ν + (y : Euc[d]), ν⟫ = c
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_simplexOutwardNormal T₁ i₁,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]; ring
      have hne1 : (TauCeti.openPolyhedron (simplexOutwardNormal T₁)
          (simplexFacetThreshold T₁)).Nonempty :=
        interior_closedInterior_eq_openPolyhedron T₁ ▸ nonempty_interior_closedInterior T₁
      have hpf : facetHyperplaneMap T₁ i₁ y ∈
          TauCeti.polyhedronFacet (simplexOutwardNormal T₁) (simplexFacetThreshold T₁) i₁ := by
        rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne1 i₁]
        refine ⟨TauCeti.mem_closedPolyhedron_iff.mpr fun j ↦ ?_, hy_in⟩
        by_cases hji : j = i₁
        · rw [hji]; exact hy_in.le
        · exact (mem_iInter.mp hz.1.2 ⟨j, hji⟩).le
      exact ⟨(TauCeti.mem_polyhedronFacet_iff.mp hpf).1, hy_in,
        fun j hj ↦ (mem_iInter.mp hz.1.2 ⟨j, hj⟩)⟩
  have hball_sub_pre : Metric.ball y₀ (δ / 2) ⊆ (facetHyperplaneMap T₁ i₁) ⁻¹' simplexFace T₁ i₁ :=
    fun y hy ↦ by
      have hyO := hball_pre_O (Metric.ball_subset_ball (half_le_self hδ_pos.le) hy)
      exact ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T₁ _).mpr fun j ↦
        if hj : j = i₁ then (by rw [hj]; exact hyO.1.ge) else (hyO.2 j hj).le, hyO.1⟩
  have hfin_ball : IsFiniteMeasure (volume.restrict (Metric.ball y₀ (δ / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact ((isCompact_closedBall y₀ (δ / 2)).measure_lt_top.trans_le'
          (measure_mono Metric.ball_subset_closedBall))⟩
  have hint_ball_diff : IntegrableOn
      (fun y : H ↦
        (w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁ (facetHyperplaneMap T₁ i₁ y) -
        (w1pToBrokenH1 hmesh u).facetTrace ⟨T₂, hT₂⟩ i₂ (facetHyperplaneMap T₁ i₁ y))
      (Metric.ball y₀ (δ / 2)) volume :=
    (hmem_diff.mono_measure (Measure.restrict_mono hball_sub_pre le_rfl)).integrable one_le_two
  have hloc : LocallyIntegrableOn
      (fun y : H ↦
        (w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁ (facetHyperplaneMap T₁ i₁ y) -
        (w1pToBrokenH1 hmesh u).facetTrace ⟨T₂, hT₂⟩ i₂ (facetHyperplaneMap T₁ i₁ y))
      (Metric.ball y₀ (δ / 2)) volume := IntegrableOn.locallyIntegrableOn hint_ball_diff
  refine ⟨δ / 2, half_pos hδ_pos, (Metric.ball_subset_ball (half_le_self hδ_pos.le)).trans
    hball_pre_O, ?_⟩
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  exact Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg _ hgs ↦
    facetJump_w1pToBrokenH1_contDiff_integral_zero hmesh u hF hT₁ hT₂ hδ_pos hball_T12 hball_Ω
      (fun j hji x hx ↦ mem_iInter.mp (hball_W hx).1.2 ⟨j, hji⟩)
      (fun j hji x hx ↦ mem_iInter.mp (hball_W hx).2 ⟨j, hji⟩)
      hball_sub_pre hg hgs

/-- **Interior-facet trace continuity for `W^{1,2}(Ω)` functions**: across every interior mesh
facet `F ∈ interiorMeshFacets Ω mesh`, the left and right cell traces of `u ∈ W^{1,2}(Ω)` agree
`μHE[d - 1]`-almost everywhere, so `(w1pToBrokenH1 hmesh u).facetJump F =ᵐ 0`. -/
theorem facetJump_w1pToBrokenH1_interior_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh) :
    (w1pToBrokenH1 hmesh u).facetJump F =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1 F.2)] 0 := by
  classical
  have hT₁ : F.1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hF).1
  obtain ⟨hFp, hface, _⟩ := hmesh.interiorPartner_spec hF
  have hT₂ : (hmesh.interiorPartner F).1 ∈ mesh := (mem_interiorMeshFacets_iff.mp hFp).1
  set T₁ := F.1; set i₁ := F.2
  set T₂ := (hmesh.interiorPartner F).1; set i₂ := (hmesh.interiorPartner F).2
  set ν := simplexOutwardNormal T₁ i₁
  set c := simplexFacetThreshold T₁ i₁
  set H := (ℝ ∙ ν)ᗮ
  set tr₁ := (w1pToBrokenH1 hmesh u).facetTrace ⟨T₁, hT₁⟩ i₁
  set tr₂ := (w1pToBrokenH1 hmesh u).facetTrace ⟨T₂, hT₂⟩ i₂
  have hjmp_eq : ∀ x, (w1pToBrokenH1 hmesh u).facetJump F x = tr₁ x - tr₂ x := fun _ ↦
    dite_eq_left hF
  have hdiff_null : μHE[d - 1] (simplexFace T₁ i₁ \ openSimplexFace T₁ i₁) = 0 := by
    rw [simplexFace_eq_polyhedronFacet, openSimplexFace_eq_openPolyhedronFacet]
    convert TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero
      (norm_simplexOutwardNormal T₁) (pairwise_ne_simplexOutwardNormal T₁)
      (simplexFacetThreshold T₁) i₁
    exact (finrank_euclideanSpace_fin (n := d)).symm
  have hopen_sub_face : openSimplexFace T₁ i₁ ⊆ simplexFace T₁ i₁ := fun x hx ↦
    ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T₁ x).mpr fun j ↦
      if hj : j = i₁ then (by rw [hj]; exact hx.1.ge) else (hx.2 j hj).le, hx.1⟩
  have hres_eq : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁) =
      (μHE[d - 1] : Measure Euc[d]).restrict (openSimplexFace T₁ i₁) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff_null, ?_⟩)
    rw [Set.sdiff_eq_empty.mpr hopen_sub_face, measure_empty]
  let O : Set H := (facetHyperplaneMap T₁ i₁) ⁻¹' openSimplexFace T₁ i₁
  have hO_open : IsOpen O := by
    have heq : O = ⋂ j : {j : Fin (d + 1) // j ≠ i₁},
        {y : H | ⟪facetHyperplaneMap T₁ i₁ y, simplexOutwardNormal T₁ j.1⟫ <
          simplexFacetThreshold T₁ j.1} := by
      ext y
      simp only [O, mem_preimage, openSimplexFace_eq_openPolyhedronFacet,
        TauCeti.mem_openPolyhedronFacet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
      have hy_inner : ⟪facetHyperplaneMap T₁ i₁ y, ν⟫ = c := by
        change ⟪c • ν + (y : Euc[d]), ν⟫ = c
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_simplexOutwardNormal T₁ i₁,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
        ring
      have hne1 : (TauCeti.openPolyhedron (simplexOutwardNormal T₁)
          (simplexFacetThreshold T₁)).Nonempty :=
        interior_closedInterior_eq_openPolyhedron T₁ ▸ nonempty_interior_closedInterior T₁
      constructor
      · intro h j hj; exact h.2.2 j hj
      · intro h
        have hcl : facetHyperplaneMap T₁ i₁ y ∈
            TauCeti.closedPolyhedron (simplexOutwardNormal T₁) (simplexFacetThreshold T₁) :=
          TauCeti.mem_closedPolyhedron_iff.mpr fun j ↦
            if hj : j = i₁ then (by rw [hj]; exact hy_inner.le) else (h j hj).le
        have hpf : facetHyperplaneMap T₁ i₁ y ∈
            TauCeti.polyhedronFacet (simplexOutwardNormal T₁) (simplexFacetThreshold T₁) i₁ := by
          rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne1 i₁]
          exact ⟨hcl, hy_inner⟩
        exact ⟨(TauCeti.mem_polyhedronFacet_iff.mp hpf).1, hy_inner, h⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt
      ((facetHyperplaneMap_isometry T₁ i₁).continuous.inner continuous_const) continuous_const
  have hmp_face : MeasurePreserving (facetHyperplaneMap T₁ i₁)
      (volume.restrict ((facetHyperplaneMap T₁ i₁) ⁻¹' simplexFace T₁ i₁))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) := by
    have hemb := (facetHyperplaneMap_isometry T₁ i₁).isClosedEmbedding.measurableEmbedding
    have hmap_meas := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (F := Euc[d])
      (norm_simplexOutwardNormal T₁ i₁) c
    rw [finrank_euclideanSpace_fin] at hmap_meas
    have hsub : simplexFace T₁ i₁ ⊆ {x | ⟪x, ν⟫ = c} := fun x hx ↦
      (TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T₁ i₁ ▸ hx)).2
    have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁) =
        ((μHE[d - 1] : Measure Euc[d]).restrict {x | ⟪x, ν⟫ = c}).restrict (simplexFace T₁ i₁) := by
      rw [Measure.restrict_restrict (isClosed_simplexFace T₁ i₁).measurableSet,
        Set.inter_eq_left.mpr hsub]
    have hmap_eq : (fun y : H ↦ c • ν + (y : Euc[d])) = ⇑(facetHyperplaneMap T₁ i₁) := rfl
    rw [hrestr, hmap_meas, hmap_eq]
    exact MeasurePreserving.restrict_preimage_emb
      ⟨hemb.measurable, rfl⟩ hemb (simplexFace T₁ i₁)
  have hmem_diff : MemLp (fun y : H ↦ tr₁ (facetHyperplaneMap T₁ i₁ y) -
      tr₂ (facetHyperplaneMap T₁ i₁ y)) 2
      (volume.restrict ((facetHyperplaneMap T₁ i₁) ⁻¹' simplexFace T₁ i₁)) := by
    have h1 := ((w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T₁, hT₁⟩ i₁).comp_measurePreserving
      hmp_face
    have h2' := (w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T₂, hT₂⟩ i₂
    rw [← hface] at h2'
    exact h1.sub (h2'.comp_measurePreserving hmp_face)
  have hloc_ball : ∀ y₀ ∈ O, ∃ δ > (0 : ℝ), Metric.ball y₀ δ ⊆ O ∧
      (∀ᵐ y ∂volume.restrict (Metric.ball y₀ δ),
        (tr₁ (facetHyperplaneMap T₁ i₁ y) - tr₂ (facetHyperplaneMap T₁ i₁ y)) = 0) :=
    fun y₀ hy₀ ↦ facetJump_w1pToBrokenH1_local_ae_zero hmesh u hF hT₁ hT₂ hmem_diff y₀ hy₀
  choose r hr_pos hr_sub hr_ae using hloc_ball
  obtain ⟨s, hs_cnt, hs_eq⟩ := isOpen_iUnion_countable (fun y : O ↦ Metric.ball y.1 (r y.1 y.2))
    (fun _ ↦ Metric.isOpen_ball)
  have hO_eq : O = ⋃ y ∈ s, Metric.ball y.1 (r y.1 y.2) := by
    rw [hs_eq]
    refine Subset.antisymm (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self
      (hr_pos y hy)⟩) (iUnion_subset fun y ↦ hr_sub y.1 y.2)
  have hae_O : ∀ᵐ y ∂volume.restrict O,
      (tr₁ (facetHyperplaneMap T₁ i₁ y) - tr₂ (facetHyperplaneMap T₁ i₁ y)) = 0 := by
    rw [hO_eq, ae_restrict_iff' (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet]
    have hall := (ae_ball_iff hs_cnt).mpr fun y _ ↦
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (hr_ae y.1 y.2)
    filter_upwards [hall] with x hx hmem
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hmem
    exact hx y hy hxy
  have hae_open_face : ∀ᵐ x ∂(μHE[d - 1] : Measure Euc[d]).restrict (openSimplexFace T₁ i₁),
      tr₁ x - tr₂ x = 0 := by
    have hmp_open : MeasurePreserving (facetHyperplaneMap T₁ i₁) (volume.restrict O)
        ((μHE[d - 1] : Measure Euc[d]).restrict (openSimplexFace T₁ i₁)) := by
      have hemb := (facetHyperplaneMap_isometry T₁ i₁).isClosedEmbedding.measurableEmbedding
      have hmap_meas := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (F := Euc[d])
        (norm_simplexOutwardNormal T₁ i₁) c
      rw [finrank_euclideanSpace_fin] at hmap_meas
      have hsub : openSimplexFace T₁ i₁ ⊆ {x | ⟪x, ν⟫ = c} := fun x hx ↦
        (TauCeti.mem_openPolyhedronFacet_iff.mp
          (openSimplexFace_eq_openPolyhedronFacet T₁ i₁ ▸ hx)).2.1
      have hmeas_open : MeasurableSet (openSimplexFace T₁ i₁) := by
        have h1 : openSimplexFace T₁ i₁ = simplexFace T₁ i₁ ∩
            ⋂ j : {j : Fin (d + 1) // j ≠ i₁},
              {x | ⟪x, simplexOutwardNormal T₁ j.1⟫ < simplexFacetThreshold T₁ j.1} := by
          ext x
          simp only [openSimplexFace_eq_openPolyhedronFacet, simplexFace_eq_polyhedronFacet,
            TauCeti.mem_openPolyhedronFacet_iff, TauCeti.mem_polyhedronFacet_iff, mem_inter_iff,
            mem_iInter, mem_ofPred_eq, Subtype.forall]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
        rw [h1]
        exact (isClosed_simplexFace T₁ i₁).measurableSet.inter
          (MeasurableSet.iInter fun _ ↦ (isOpen_lt (continuous_id.inner continuous_const)
            continuous_const).measurableSet)
      have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (openSimplexFace T₁ i₁) =
          ((μHE[d - 1] : Measure Euc[d]).restrict {x | ⟪x, ν⟫ = c}).restrict
            (openSimplexFace T₁ i₁) := by
        rw [Measure.restrict_restrict hmeas_open, Set.inter_eq_left.mpr hsub]
      have hmap_eq : (fun y : H ↦ c • ν + (y : Euc[d])) = ⇑(facetHyperplaneMap T₁ i₁) := rfl
      rw [hrestr, hmap_meas, hmap_eq]
      exact MeasurePreserving.restrict_preimage_emb
        ⟨hemb.measurable, rfl⟩ hemb (openSimplexFace T₁ i₁)
    have h_abs_zero : ∫ x in openSimplexFace T₁ i₁, |tr₁ x - tr₂ x| ∂μHE[d - 1] = 0 := by
      have hemb := (facetHyperplaneMap_isometry T₁ i₁).isClosedEmbedding.measurableEmbedding
      have h1_res : AEStronglyMeasurable (fun x ↦ |tr₁ x - tr₂ x|)
          ((μHE[d - 1] : Measure Euc[d]).restrict (openSimplexFace T₁ i₁)) := by
        rw [← hres_eq]
        have ha : AEStronglyMeasurable tr₁
            ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) :=
          ((w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T₁, hT₁⟩ i₁).aestronglyMeasurable
        have hb : AEStronglyMeasurable tr₂
            ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) := by
          rw [hface]
          exact ((w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T₂, hT₂⟩ i₂).aestronglyMeasurable
        exact continuous_abs.comp_aestronglyMeasurable (ha.sub hb)
      have h_eq : ∫ x in openSimplexFace T₁ i₁, |tr₁ x - tr₂ x| ∂μHE[d - 1] =
          ∫ y in O, |tr₁ (facetHyperplaneMap T₁ i₁ y) - tr₂ (facetHyperplaneMap T₁ i₁ y)| := by
        rw [← hmp_open.map_eq, integral_map hemb.measurable.aemeasurable
          (hmp_open.map_eq.symm ▸ h1_res)]
      rw [h_eq]
      exact integral_eq_zero_of_ae (hae_O.mono fun y hy ↦ by
        change |tr₁ (facetHyperplaneMap T₁ i₁ y) - tr₂ (facetHyperplaneMap T₁ i₁ y)| = 0
        rw [hy, abs_zero])
    have hint_abs : Integrable (fun x ↦ |tr₁ x - tr₂ x|)
        ((μHE[d - 1] : Measure Euc[d]).restrict (openSimplexFace T₁ i₁)) := by
      rw [← hres_eq]
      have ha : MemLp tr₁ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) :=
        (w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T₁, hT₁⟩ i₁
      have hb : MemLp tr₂ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) := by
        rw [hface]
        exact (w1pToBrokenH1 hmesh u).memLp_facetTrace ⟨T₂, hT₂⟩ i₂
      have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁ i₁)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact euclideanHausdorffMeasure_simplexFace_lt_top T₁ i₁⟩
      exact ((ha.sub hb).integrable one_le_two).abs
    have hae_abs := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ abs_nonneg _) hint_abs).mp h_abs_zero
    exact hae_abs.mono fun x hx ↦ abs_eq_zero.mp hx
  rw [hres_eq]
  filter_upwards [hae_open_face] with x hx
  change (w1pToBrokenH1 hmesh u).facetJump F x = 0
  rw [hjmp_eq, hx]

end InteriorTraceJump

/-! ### 2. Cell Face Patches and Oswald Dirichlet Boundary Matching -/

section OswaldDirichlet

variable {d p : ℕ} [NeZero d]

/-- Set of mesh cells sharing at least one facet with `T` (including `T` itself): `\calT_T`. -/
def cellFacePatch {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (_hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh}) : Finset {S // S ∈ mesh} := by
  classical
  exact mesh.attach.filter fun T' ↦
    T' = T ∨ ∃ i j : Fin (d + 1), simplexFace T.1 i = simplexFace T'.1 j

omit [NeZero d] in
@[simp, grind =]
theorem mem_cellFacePatch_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (T T' : {S // S ∈ mesh}) :
    T' ∈ cellFacePatch hmesh T ↔
      T' = T ∨ ∃ i j : Fin (d + 1), simplexFace T.1 i = simplexFace T'.1 j := by
  classical
  simp [cellFacePatch]

omit [NeZero d] in
theorem self_mem_cellFacePatch {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh}) :
    T ∈ cellFacePatch hmesh T :=
  (mem_cellFacePatch_iff hmesh T T).mpr (Or.inl rfl)

omit [NeZero d] in
theorem cellFacePatch_symm {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T T' : {S // S ∈ mesh}} :
    T' ∈ cellFacePatch hmesh T ↔ T ∈ cellFacePatch hmesh T' := by
  simp only [mem_cellFacePatch_iff]
  constructor
  · rintro (rfl | ⟨i, j, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, i, h.symm⟩
  · rintro (rfl | ⟨i, j, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, i, h.symm⟩

private lemma crFaceBarycenter_mem_openSimplexFace (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    crFaceBarycenter T i ∈ openSimplexFace T i := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [barycentricCoord_apply_crFaceBarycenter, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · rw [barycentricCoord_apply_crFaceBarycenter, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))

private lemma not_boundaryMeshFacets_of_simplexFace_eq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ T₂ : MeshSimplex[d]} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    {i₁ i₂ : Fin (d + 1)} (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂) :
    (T₁, i₁) ∈ interiorMeshFacets Ω mesh := by
  rw [mem_interiorMeshFacets_iff]
  refine ⟨hT₁, fun hfr ↦ ?_⟩
  have hnorm : simplexOutwardNormal T₂ i₂ = -simplexOutwardNormal T₁ i₁ :=
    simplexOutwardNormal_eq_neg_of_simplexFace_eq
      (hmesh.disjoint_interior hT₂ hT₁ hne.symm) hface.symm
  let x₀ : Euc[d] := crFaceBarycenter T₁ i₁
  have hx₀_open₁ : x₀ ∈ openSimplexFace T₁ i₁ := crFaceBarycenter_mem_openSimplexFace T₁ i₁
  have hx₀_closed₁ : x₀ ∈ T₁.closedInterior :=
    (mem_closedInterior_iff_barycentricCoord_nonneg T₁ x₀).mpr fun j ↦
      if hj : j = i₁ then (by rw [hj, hx₀_open₁.1]) else (hx₀_open₁.2 j hj).le
  have hx₀_face : x₀ ∈ simplexFace T₁ i₁ := ⟨hx₀_closed₁, hx₀_open₁.1⟩
  have hx₀_open₂ : x₀ ∈ openSimplexFace T₂ i₂ := by
    have hx₂ : x₀ ∈ simplexFace T₂ i₂ := hface ▸ hx₀_face
    have hb_pos : 0 < simplexFaceBubble T₂ i₂ x₀ := by
      rw [← simplexFaceBubble_eq_of_simplexFace_eq hface hx₀_face]
      exact simplexFaceBubble_pos_of_mem_openSimplexFace hx₀_open₁
    refine ⟨hx₂.2, fun j hj ↦ ?_⟩
    by_contra hle; push Not at hle
    have h0 : barycentricCoord T₂ j x₀ = 0 :=
      le_antisymm hle ((mem_closedInterior_iff_barycentricCoord_nonneg T₂ x₀).mp hx₂.1 j)
    rw [simplexFaceBubble_apply,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h0] at hb_pos
    exact lt_irrefl 0 hb_pos
  have hx₀_p1 : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T₁)
      (simplexFacetThreshold T₁) i₁ := openSimplexFace_eq_openPolyhedronFacet T₁ i₁ ▸ hx₀_open₁
  have hx₀_p2 : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T₂)
      (simplexFacetThreshold T₂) i₂ := openSimplexFace_eq_openPolyhedronFacet T₂ i₂ ▸ hx₀_open₂
  obtain ⟨δ₁, hδ₁, hopen₁, _⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T₁) (simplexFacetThreshold T₁) hx₀_p1
  obtain ⟨δ₂, hδ₂, hopen₂, _⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T₂) (simplexFacetThreshold T₂) hx₀_p2
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  let ν := simplexOutwardNormal T₁ i₁
  let c := simplexFacetThreshold T₁ i₁
  have hball_sub : Metric.ball x₀ δ ⊆ T₁.closedInterior ∪ T₂.closedInterior := by
    intro z hz
    rcases le_total ⟪z, ν⟫ c with hle | hge
    · refine Or.inl ?_
      rw [← closure_interior_closedInterior T₁, interior_closedInterior_eq_openPolyhedron]
      rcases hle.lt_or_eq with hlt | heq
      · exact subset_closure (((Set.ext_iff.mp hopen₁ z).mpr
          ⟨hlt, Metric.ball_subset_ball (min_le_left _ _) hz⟩).1)
      · have hlim : Tendsto (fun t : ℝ ↦ z - t • ν) (𝓝[>] 0) (𝓝 z) := by
          have h1 : Tendsto (fun t : ℝ ↦ z - t • ν) (𝓝[>] (0 : ℝ)) (𝓝 (z - (0 : ℝ) • ν)) :=
            (tendsto_const_nhds.sub
              ((continuous_id.smul continuous_const :
                Continuous (fun t : ℝ ↦ t • ν)).tendsto 0)).mono_left nhdsWithin_le_nhds
          rwa [zero_smul, sub_zero] at h1
        refine mem_closure_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT (show 0 < δ₁ - dist z x₀ by
          have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hz)
          linarith)] with t ⟨ht0, htd⟩
        have hzt_ball : z - t • ν ∈ Metric.ball x₀ δ₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖(z - t • ν) - x₀‖ = ‖(z - x₀) - t • ν‖ := by abel_nf
            _ ≤ ‖z - x₀‖ + ‖t • ν‖ := norm_sub_le _ _
            _ = dist z x₀ + t := by
                rw [← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht0.le,
                  norm_simplexOutwardNormal T₁ i₁, mul_one]
            _ < δ₁ := by linarith
        have hzt_lt : ⟪z - t • ν, ν⟫ < c := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_simplexOutwardNormal T₁ i₁, heq]; linarith
        exact ((Set.ext_iff.mp hopen₁ (z - t • ν)).mpr ⟨hzt_lt, hzt_ball⟩).1
    · refine Or.inr ?_
      rw [← closure_interior_closedInterior T₂, interior_closedInterior_eq_openPolyhedron]
      have hc₂ : ⟪x₀, simplexOutwardNormal T₂ i₂⟫ = simplexFacetThreshold T₂ i₂ := hx₀_p2.2.1
      have hzc₂ : ⟪z, simplexOutwardNormal T₂ i₂⟫ ≤ simplexFacetThreshold T₂ i₂ := by
        rw [← hc₂, hnorm, inner_neg_right, inner_neg_right, hx₀_p1.2.1]; linarith
      rcases hzc₂.lt_or_eq with hlt | heq
      · exact subset_closure (((Set.ext_iff.mp hopen₂ z).mpr
          ⟨hlt, Metric.ball_subset_ball (min_le_right _ _) hz⟩).1)
      · have hlim : Tendsto (fun t : ℝ ↦ z - t • simplexOutwardNormal T₂ i₂)
            (𝓝[>] 0) (𝓝 z) := by
          have h1 : Tendsto (fun t : ℝ ↦ z - t • simplexOutwardNormal T₂ i₂)
              (𝓝[>] (0 : ℝ)) (𝓝 (z - (0 : ℝ) • simplexOutwardNormal T₂ i₂)) :=
            (tendsto_const_nhds.sub
              ((continuous_id.smul continuous_const :
                Continuous (fun t : ℝ ↦ t • simplexOutwardNormal T₂ i₂)).tendsto 0)).mono_left
                nhdsWithin_le_nhds
          rwa [zero_smul, sub_zero] at h1
        refine mem_closure_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT (show 0 < δ₂ - dist z x₀ by
          have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hz)
          linarith)] with t ⟨ht0, htd⟩
        have hzt_ball : z - t • simplexOutwardNormal T₂ i₂ ∈ Metric.ball x₀ δ₂ := by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖(z - t • simplexOutwardNormal T₂ i₂) - x₀‖
                = ‖(z - x₀) - t • simplexOutwardNormal T₂ i₂‖ := by abel_nf
            _ ≤ ‖z - x₀‖ + ‖t • simplexOutwardNormal T₂ i₂‖ := norm_sub_le _ _
            _ = dist z x₀ + t := by
                rw [← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht0.le,
                  norm_simplexOutwardNormal T₂ i₂, mul_one]
            _ < δ₂ := by linarith
        have hzt_lt : ⟪z - t • simplexOutwardNormal T₂ i₂, simplexOutwardNormal T₂ i₂⟫ <
            simplexFacetThreshold T₂ i₂ := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_simplexOutwardNormal T₂ i₂, heq]; linarith
        exact ((Set.ext_iff.mp hopen₂ _).mpr ⟨hzt_lt, hzt_ball⟩).1
  have hx₀_Ω : x₀ ∈ Ω := hmesh.interior_closure ▸ interior_maximal
    (hball_sub.trans (Set.union_subset (hmesh.closedInterior_subset_closure hT₁)
      (hmesh.closedInterior_subset_closure hT₂)))
    Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)
  exact (hmesh.isOpen.frontier_eq ▸ hfr hx₀_face).2 hx₀_Ω

theorem card_cellFacePatch_le {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh}) :
    (cellFacePatch hmesh T).card ≤ d + 2 := by
  classical
  let nbr : Fin (d + 1) → {S // S ∈ mesh} := fun i ↦
    if hi : (T.1, i) ∈ interiorMeshFacets Ω mesh then
      ⟨(hmesh.interiorPartner (T.1, i)).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hi).1).1⟩
    else T
  have hsub : cellFacePatch hmesh T ⊆ insert T (Finset.univ.image nbr) := by
    intro T' hT'
    rw [mem_cellFacePatch_iff] at hT'
    rcases hT' with rfl | ⟨i, j, hface⟩
    · exact Finset.mem_insert_self _ _
    · by_cases hne : T' = T
      · rw [hne]; exact Finset.mem_insert_self _ _
      · have hTne : T.1 ≠ T'.1 := fun h ↦ hne (Subtype.ext h.symm)
        have hTi : (T.1, i) ∈ interiorMeshFacets Ω mesh :=
          not_boundaryMeshFacets_of_simplexFace_eq hmesh T.2 T'.2 hTne hface
        have hnorm : simplexOutwardNormal T'.1 j = -simplexOutwardNormal T.1 i :=
          simplexOutwardNormal_eq_neg_of_simplexFace_eq
            (hmesh.disjoint_interior T'.2 T.2 hTne.symm) hface.symm
        have huniq : hmesh.interiorPartner (T.1, i) = (T'.1, j) :=
          (hmesh.existsUnique_interiorPartner hTi).unique (hmesh.interiorPartner_spec hTi)
            ⟨mem_interiorMeshFacets_iff.mpr ⟨T'.2, fun hfr ↦
              (mem_interiorMeshFacets_iff.mp hTi).2 (hface ▸ hfr)⟩, hface, hnorm⟩
        have hT'_eq : nbr i = T' := by
          dsimp only [nbr]; rw [dite_eq_left hTi]
          exact Subtype.ext (congrArg Prod.fst huniq)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hT'_eq⟩)
  calc (cellFacePatch hmesh T).card
      ≤ (insert T (Finset.univ.image nbr)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image nbr).card + 1 := Finset.card_insert_le _ _
    _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = d + 2 := by simp [Fintype.card_fin]

theorem sum_cellFacePatch_le {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (φ : {S // S ∈ mesh} → ℝ)
    (hφ : ∀ T', 0 ≤ φ T') :
    ∑ T ∈ mesh.attach, ∑ T' ∈ cellFacePatch hmesh T, φ T' ≤
      ((d + 2 : ℕ) : ℝ) * ∑ T' ∈ mesh.attach, φ T' := by
  classical
  have hswap : ∑ T ∈ mesh.attach, ∑ T' ∈ cellFacePatch hmesh T, φ T' =
      ∑ T' ∈ mesh.attach, ((cellFacePatch hmesh T').card : ℝ) * φ T' := by
    have h1 : ∀ T ∈ mesh.attach, ∑ T' ∈ cellFacePatch hmesh T, φ T' =
        ∑ T' ∈ mesh.attach, if T' ∈ cellFacePatch hmesh T then φ T' else 0 := fun T _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext T'; simp [Finset.mem_attach]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T' _ ↦ ?_
    have h2 : ∑ T ∈ mesh.attach, (if T' ∈ cellFacePatch hmesh T then φ T' else 0) =
        ∑ _ ∈ mesh.attach.filter (fun T ↦ T ∈ cellFacePatch hmesh T'), φ T' := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun T _ ↦ by simp only [cellFacePatch_symm]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hf : mesh.attach.filter (fun T ↦ T ∈ cellFacePatch hmesh T') = cellFacePatch hmesh T' := by
      ext T; simp [Finset.mem_attach]
    rw [hf]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun T' _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_cellFacePatch_le hmesh T')) (hφ T')

/-- Cellwise polynomial family extracted from `v : BrokenDGSpace hmesh p` for Oswald averaging. -/
def brokenDGCellPoly {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenDGSpace hmesh p) :
    MeshSimplex[d] → Module.polyFunSubmodule Euc[d] p := by
  classical
  exact fun T ↦ if hT : T ∈ mesh then v.cellPoly ⟨T, hT⟩ else 0

omit [NeZero d] in
@[simp]
theorem brokenDGCellPoly_of_mem {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenDGSpace hmesh p)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    brokenDGCellPoly hmesh v T = v.cellPoly ⟨T, hT⟩ := by
  classical
  exact dite_eq_left hT

theorem oswaldDirichletAvg_eqOn_dirichlet {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hp : 1 ≤ p) {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh)
    (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] p) {gD : Euc[d] → ℝ}
    (hgD : ∀ b ∈ Γ_D, ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn gD r (simplexFace b.1 b.2)) :
    ∀ b ∈ Γ_D, EqOn (oswaldDirichletAvg hmesh hface hp Γ_D P gD : Euc[d] → ℝ) gD
      (simplexFace b.1 b.2) := by
  classical
  intro b hb x hx
  have hbm : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ hb)).1
  obtain ⟨r, hr, hrg⟩ := hgD b hb
  let val : Euc[d] → ℝ := fun s ↦
    @ite _ (∃ q ∈ Γ_D, s ∈ simplexFace q.1 q.2) (Classical.dec _) (gD s)
      (((nodePatch mesh s).card : ℝ)⁻¹ * ∑ T ∈ nodePatch mesh s, (P T).1 s)
  have hcell : EqOn (oswaldDirichletAvg hmesh hface hp Γ_D P gD : Euc[d] → ℝ)
      (localLagrangeInterp b.1 p val) b.1.closedInterior :=
    assembleConformingLagrangeFE_eqOn_cell hmesh hface hp val hbm
  let val' : Euc[d] → ℝ := fun y ↦
    if y ∈ simplexFace b.1 b.2 then 0 else localLagrangeInterp b.1 p val y - r y
  have hdiff_mem : (fun y ↦ localLagrangeInterp b.1 p val y - r y) ∈
      Module.polyFunSubmodule Euc[d] p :=
    Submodule.sub_mem _ (localLagrangeInterp_mem b.1 p val) hr
  have hinterp_eq : localLagrangeInterp b.1 p val' =
      fun y ↦ localLagrangeInterp b.1 p val y - r y := by
    rw [← localLagrangeInterp_of_mem b.1 hdiff_mem]
    refine (b.1.isUnisolvent_polyFunSubmodule_euclidean_principalNode p).eq_of_forall_apply_eq
      (localLagrangeInterp_mem b.1 p val') (localLagrangeInterp_mem b.1 p _) fun α ↦ ?_
    dsimp only [LinearMap.proj_apply]
    rw [localLagrangeInterp_apply_principalNode, localLagrangeInterp_apply_principalNode]
    dsimp only [val']
    split_ifs with hα
    · rw [localLagrangeInterp_apply_principalNode]
      have hval_gD : val (b.1.principalNode α) = gD (b.1.principalNode α) :=
        (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ absurd ⟨b, hb, hα⟩ h
      rw [hval_gD, hrg hα, sub_self]
    · rfl
  let w_sing := assembleConformingLagrangeFE (isConformingMesh_singleton b.1)
    (isFaceToFaceMesh_singleton b.1) hp val'
  have hw_zero : w_sing ∈ zeroOnFacetsScalarSubmodule (isConformingMesh_singleton b.1) p
      {(b.1, b.2)} := by
    refine assembleConformingLagrangeFE_mem_zeroOnFacets (isConformingMesh_singleton b.1)
      (isFaceToFaceMesh_singleton b.1) hp (Γ := {(b.1, b.2)}) ?_ val' ?_
    · intro q hq
      rw [Finset.mem_singleton.mp hq, mem_boundaryMeshFacets_iff]
      refine ⟨Finset.mem_singleton_self b.1, ?_⟩
      intro y hy
      have hfr_eq : frontier (interior b.1.closedInterior) = frontier b.1.closedInterior := by
        rw [isOpen_interior.frontier_eq, (isClosed_closedInterior b.1).frontier_eq,
          closure_interior_closedInterior]
      rw [hfr_eq, frontier_closedInterior_eq_iUnion_simplexFace]
      exact mem_iUnion.mpr ⟨b.2, hy⟩
    · intro q hq y hy
      rw [Finset.mem_singleton.mp hq] at hy
      exact ite_eq_left_iff.mpr fun h ↦ (h hy).elim
  have hw_eval : w_sing x = 0 :=
    (mem_zeroOnFacetsScalarSubmodule_iff.mp hw_zero) (b.1, b.2) (Finset.mem_singleton_self _) x hx
  have hw_cell : w_sing x = localLagrangeInterp b.1 p val x - r x := by
    have h1 := assembleConformingLagrangeFE_eqOn_cell (isConformingMesh_singleton b.1)
      (isFaceToFaceMesh_singleton b.1) hp val' (Finset.mem_singleton_self b.1) hx.1
    rw [hinterp_eq] at h1
    exact h1
  have hdiff_x : localLagrangeInterp b.1 p val x = r x :=
    sub_eq_zero.mp (hw_cell.symm.trans hw_eval)
  rw [hcell hx.1, hdiff_x, hrg hx]

theorem scalarFEToW1p_mem_dirichletZero {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) {k : ℕ} {q : ConformingScalarFE hmesh k}
    (hq : ∀ b ∈ Γ_D, EqOn (q : Euc[d] → ℝ) 0 (simplexFace b.1 b.2)) :
    scalarFEToW1p hmesh q ∈ dirichletZeroSubmodule hmesh hpart := by
  intro b
  have hbm : b.1.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1
  have htr : (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh q)).facetTrace ⟨b.1.1, hbm⟩ b.1.2 =ᵐ[
      (μHE[d - 1]).restrict (simplexFace b.1.1 b.1.2)] (q : Euc[d] → ℝ) := by
    rw [← BrokenH1Fun.measure_facet_eq b.1.1 b.1.2]
    refine TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
      (isBounded_simplexOpen b.1.1) b.1.2
      ((ConformingFE.toSubmoduleLM q).2.1.mono (by
        rw [← interior_closedInterior_eq_openPolyhedron, closure_interior_closedInterior]
        exact hmesh.closedInterior_subset_closure hbm)) ?_
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh hbm)
      (scalarFEToW1p hmesh q)
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset hbm) le_rfl)
      (value_scalarFEToW1p_ae hmesh q)
    rw [interior_closedInterior_eq_openPolyhedron] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    change TauCeti.W1p.value (TauCeti.W1p.restrictL _ (scalarFEToW1p hmesh q)) x = q x
    rw [hx1]
    exact hx2
  refine htr.trans ?_
  rw [EventuallyEq, ae_restrict_iff' (isClosed_simplexFace b.1.1 b.1.2).measurableSet]
  exact .of_forall fun x hx ↦ hq b.1 b.2 hx

private lemma brokenH1_facetTrace_sub_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (u v : BrokenH1Fun hmesh) (T : {S // S ∈ mesh})
    (i : Fin (d + 1)) :
    (u - v).facetTrace T i =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)]
      fun x ↦ u.facetTrace T i x - v.facetTrace T i x := by
  have hsub : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  filter_upwards [BrokenH1Fun.facetTrace_add_ae u ((-1 : ℝ) • v) T i,
    BrokenH1Fun.facetTrace_smul_ae (-1 : ℝ) v T i] with x hx1 hx2
  rw [hx1, hx2]; ring

theorem sub_oswaldDirichletAvg_mem_dirichletZero {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) (hp : 1 ≤ p)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {data : ReactionDiffusionData Ω mesh Γ_D Γ_N}
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu : IsWeakSolution data hmesh hpart u)
    (hgD : ∀ b ∈ Γ_D,
      ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gD r (simplexFace b.1 b.2))
    (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] p) :
    u - scalarFEToW1p hmesh (oswaldDirichletAvg hmesh hface hp Γ_D P data.gD) ∈
      dirichletZeroSubmodule hmesh hpart := by
  intro b
  have hbm : b.1.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1
  let w_os := oswaldDirichletAvg hmesh hface hp Γ_D P data.gD
  have hsub := brokenH1_facetTrace_sub_ae (w1pToBrokenH1 hmesh u)
    (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w_os)) ⟨b.1.1, hbm⟩ b.1.2
  have hu_b := hu.1 b
  have hw_b : (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w_os)).facetTrace ⟨b.1.1, hbm⟩ b.1.2 =ᵐ[
      (μHE[d - 1]).restrict (simplexFace b.1.1 b.1.2)] data.gD := by
    have htr : (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w_os)).facetTrace ⟨b.1.1, hbm⟩ b.1.2 =ᵐ[
        (μHE[d - 1]).restrict (simplexFace b.1.1 b.1.2)] (w_os : Euc[d] → ℝ) := by
      rw [← BrokenH1Fun.measure_facet_eq b.1.1 b.1.2]
      refine TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
        (isBounded_simplexOpen b.1.1) b.1.2
        ((ConformingFE.toSubmoduleLM w_os).2.1.mono (by
          rw [← interior_closedInterior_eq_openPolyhedron, closure_interior_closedInterior]
          exact hmesh.closedInterior_subset_closure hbm)) ?_
      have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh hbm)
        (scalarFEToW1p hmesh w_os)
      have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset hbm) le_rfl)
        (value_scalarFEToW1p_ae hmesh w_os)
      rw [interior_closedInterior_eq_openPolyhedron] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      change TauCeti.W1p.value (TauCeti.W1p.restrictL _ (scalarFEToW1p hmesh w_os)) x = w_os x
      rw [hx1]; exact hx2
    have hgd := oswaldDirichletAvg_eqOn_dirichlet hmesh hface hp hpart.subset_dirichlet P hgD
      b.1 b.2
    filter_upwards [htr, ae_restrict_mem (isClosed_simplexFace b.1.1 b.1.2).measurableSet]
      with x htx hx
    exact htx.trans (hgd hx)
  filter_upwards [hsub, hu_b, hw_b] with x hsx hux hwx
  change (w1pToBrokenH1 hmesh (u - scalarFEToW1p hmesh w_os)).facetTrace ⟨b.1.1, hbm⟩ b.1.2 x = 0
  rw [map_sub, hsx, hux, hwx, sub_self]

theorem oswaldDirichletAvg_zero_mem_dirichletZero {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) (hp : 1 ≤ p)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (P : MeshSimplex[d] → Module.polyFunSubmodule Euc[d] p) :
    scalarFEToW1p hmesh (oswaldDirichletAvg hmesh hface hp Γ_D P 0) ∈
      dirichletZeroSubmodule hmesh hpart := by
  refine scalarFEToW1p_mem_dirichletZero hmesh hpart ?_
  refine oswaldDirichletAvg_eqOn_dirichlet hmesh hface hp hpart.subset_dirichlet P ?_
  intro b _; exact ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩

end OswaldDirichlet

end Papers.arxiv_2611_13588

end
