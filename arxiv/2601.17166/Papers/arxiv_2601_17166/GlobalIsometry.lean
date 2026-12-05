module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17166.ConnectionAndMeasure
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Global Isometric Rigidity and Information-Equivalence of Diffusion Systems

Formalizes Sections 4.5–4.6 of Amandip Sangha, *Recovering Riemannian Geometry from Diffusion*
(`arXiv:2601.17166v1`, `main.tex`) under standard Lean axioms:
* **Section 4.5 (`chartLocalFrame_overlap`, `withMetricIsometryOfEq`, ...):** chart-overlap
  transformations and global metric rigidity.
* **Corollary 4.9 (`recoveredWeightedManifold_isometry_of_same_calculus`, `..._calculus_eq`):**
  determination of `(g, μ)` up to global isometry and componentwise scaling.
* **Section 4.6 & Corollary 4.11 (`AreDiffusionEquivalent`, `riemannianIsometryOfDiffusionEquiv`,
  `riemannianIsometry_of_areDiffusionEquivalent`, `areDiffusionEquivalent_of_riemannianIsometry_*`,
  `areDiffusionEquivalent_iff_riemannianIsometry_of_compactSpace`).**
-/

public section

open Bundle FiberBundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2601_17166

open TauCeti
open TauCeti.Manifold (bakryEmeryRicci bakryEmeryRicci_apply
  continuousLinearMapAt_symmL_coordChange laplaceBeltrami laplaceBeltrami_eq_sum_hessian mgradient)
open Riemannian.Tensor (chartGramMatrix chartGramMatrix_apply chartGramMatrix_eq_toMatrix
  chartLocalFrame chartLocalFrame_apply_of_mem_chart_source chartLocalFrame_def)
open CovariantDerivative (ContMDiffCovariantDerivative leviCivitaConnection)

/-! ### 0. General Riemannian-isometry transport helpers across distinct model spaces -/

section IsometryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I' y)]

private lemma riemannianIsometry_mpullback_mgradient_comp [IsManifold I 1 M] [IsManifold I' 1 M']
    (Φ : RiemannianIsometry I I' M M') {f : M' → ℝ} {x : M}
    (hf : MDifferentiableAt I' 𝓘(ℝ) f (Φ x)) :
    mfderiv I I' Φ x (mgradient I (f ∘ Φ) x) = mgradient I' f (Φ x) :=
  Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp hf

private lemma riemannianIsometry_laplaceBeltrami_comp [IsManifold I 2 M] [IsManifold I' 2 M']
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I' 1 E' (fun y : M' ↦ TangentSpace I' y)]
    (Φ : RiemannianIsometry I I' M M') {f : M' → ℝ} {x : M}
    (hf : ContMDiffAt I' 𝓘(ℝ) 2 f (Φ x)) :
    laplaceBeltrami I (f ∘ Φ) x = laplaceBeltrami I' f (Φ x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I (f ∘ Φ) x b,
    laplaceBeltrami_eq_sum_hessian I' f (Φ x) (b.map (Φ.mfderivToLinearIsometryEquiv x))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Φ.isLocalRiemannianIsometry.hessian_comp hf (b i) (b i), OrthonormalBasis.map_apply,
      Φ.mfderivToLinearIsometryEquiv_apply]

private lemma riemannianIsometry_measurePreserving_riemannianVolume
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsManifold I' 1 M'] [MeasurableSpace M'] [BorelSpace M'] [LindelofSpace M']
    [IsContinuousRiemannianBundle E' (fun y : M' ↦ TangentSpace I' y)]
    (Φ : RiemannianIsometry I I' M M') :
    MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume I' M') := by
  have hΦm : Measurable (Φ : M → M') :=
    Φ.coe_toDiffeomorph ▸ Φ.toDiffeomorph.continuous.measurable
  have hΦsm : Measurable (Φ.symm : M' → M) :=
    Φ.coe_symm ▸ Φ.symm.toDiffeomorph.continuous.measurable
  by_cases hM : IsEmpty M
  · have : IsEmpty M' := ⟨fun y ↦ hM.false (Φ.symm y)⟩
    exact ⟨hΦm, by ext s _; simp [Measure.eq_zero_of_isEmpty]⟩
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hM
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE
  let _ : MeasurableSpace E' := extChartAtMeasurableSpaceE
  let _ : BorelSpace E' := extChartAtBorelSpaceE
  let bE := Module.finBasis ℝ E; let bE' := Module.finBasis ℝ E'
  let σ : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ E') :=
    finCongr (Φ.mfderivToLinearIsometryEquiv x₀).toLinearEquiv.finrank_eq
  let b'' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E' := bE'.reindex σ.symm
  let T : E ≃L[ℝ] E' := (bE.equiv b'' (Equiv.refl _)).toContinuousLinearEquiv
  have hT_map : bE.map T.toLinearEquiv = b'' := by ext i; simp [T]
  have hpar : b''.parallelepiped = bE'.parallelepiped := by
    ext z; simp only [Module.Basis.parallelepiped, b'', Module.Basis.coe_reindex, Equiv.symm_symm]
    exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c ∘ σ.symm, ⟨fun _ ↦ hc.1 _, fun _ ↦ hc.2 _⟩, by
        simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp σ _).symm.trans h⟩,
      fun ⟨c, hc, h⟩ ↦ ⟨c ∘ σ, ⟨fun _ ↦ hc.1 _, fun _ ↦ hc.2 _⟩,
        (Equiv.sum_comp σ fun i ↦ c i • bE' i).trans h⟩⟩
  have hHaar_map : Measure.map T bE.addHaar = bE'.addHaar := by
    rw [Module.Basis.map_addHaar bE T, hT_map, Module.Basis.addHaar_eq_iff, hpar,
      Module.Basis.coe_parallelepiped, Module.Basis.addHaar_self]
  have hdensity (α x : M) (β : M') (hxα : x ∈ (chartAt H α).source)
      (hxβ : Φ x ∈ (chartAt H' β).source) :
      let L : E →L[ℝ] E := T.symm.toContinuousLinearMap ∘L
        mfderiv I' 𝓘(ℝ, E') (extChartAt I' β) (Φ x) ∘L mfderiv I I' Φ x ∘L
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)
      chartVolumeDensity (I := I) α x = |L.det| * chartVolumeDensity (I := I') β (Φ x) := by
    intro L
    have hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hxα
    have hβ : Φ x ∈ (trivializationAt E' (TangentSpace I') β).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hxβ
    let bα := (trivializationAt E (TangentSpace I) α).basisAt bE hα
    let bβ := (trivializationAt E' (TangentSpace I') β).basisAt b'' hβ
    have hT_repr (y : E') (k) : b''.repr y k = bE.repr (T.symm y) k := by
      rw [← hT_map, Module.Basis.map_repr, LinearEquiv.trans_apply]; rfl
    have hmat : LinearMap.toMatrix bα bβ (mfderiv I I' Φ x).toLinearMap =
        LinearMap.toMatrix bE bE L.toLinearMap := by
      ext k i; simp only [LinearMap.toMatrix_apply, bα, bβ, Trivialization.basisAt,
        Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, Trivialization.linearEquivAt_symm_apply,
        Trivialization.linearEquivAt_apply, hT_repr]
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
        ← Trivialization.symmL_apply (R := ℝ) _ hα, TangentBundle.symmL_trivializationAt hxα,
        TangentBundle.continuousLinearMapAt_trivializationAt hxβ]; rfl
    have hform : innerₗ (TangentSpace I x) = LinearMap.BilinForm.comp
        (innerₗ (TangentSpace I' (Φ x))) (mfderiv I I' Φ x).toLinearMap
        (mfderiv I I' Φ x).toLinearMap := by ext v w; simp [Φ.inner_mfderiv]
    have hgram_β : (LinearMap.BilinForm.toMatrix bβ (innerₗ (TangentSpace I' (Φ x)))).det =
        (chartGramMatrix (I := I') β (Φ x)).det := by
      rw [show LinearMap.BilinForm.toMatrix bβ (innerₗ (TangentSpace I' (Φ x))) =
          (chartGramMatrix (I := I') β (Φ x)).submatrix σ σ from by
        ext i j; simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply,
          Matrix.submatrix_apply, chartGramMatrix_apply,
          chartLocalFrame_apply_of_mem_chart_source β hxβ, bβ, Trivialization.basisAt,
          Module.Basis.map_apply, b'', Module.Basis.coe_reindex, comp_apply, Equiv.symm_symm]
        rfl, Matrix.det_submatrix_equiv_self]
    have hdet : (chartGramMatrix (I := I) α x).det =
        L.det ^ 2 * (chartGramMatrix (I := I') β (Φ x)).det := by
      rw [chartGramMatrix_eq_toMatrix α hα, hform, LinearMap.BilinForm.toMatrix_comp bβ bα, hmat,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
        ContinuousLinearMap.det, hgram_β]; ring
    rw [chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      chartVolumeDensity_def]
  have himage_vol (α : M) (β : M') (s : Set M) (hs : MeasurableSet s)
      (hΦs : MeasurableSet (Φ '' s)) (hsα : s ⊆ (chartAt H α).source)
      (hsβ : MapsTo Φ s (chartAt H' β).source) :
      chartRiemannianVolume (I := I') β (Φ '' s) = chartRiemannianVolume (I := I) α s := by
    have hsα' : s ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
    have hsβ' : Φ '' s ⊆ (extChartAt I' β).source := by
      rw [extChartAt_source]; exact hsβ.image_subset
    rw [chartRiemannianVolume_apply β hΦs, chartRiemannianVolume_apply α hs,
      inter_eq_left.2 hsα', inter_eq_left.2 hsβ']
    let A := extChartAt I α '' s; let B := extChartAt I' β '' (Φ '' s)
    let g : E → E := T.symm ∘ extChartAt I' β ∘ Φ ∘ (extChartAt I α).symm
    have hA : MeasurableSet A := hs.image_extChartAt α hsα'
    have hA_range : A ⊆ range I := (image_mono hsα').trans
      ((extChartAt I α).image_source_eq_target.subset.trans (extChartAt_target_subset_range α))
    have himg_g : g '' A = T.symm '' B := by
      simp only [A, B, g, image_image]; exact image_congr fun x hx ↦ by
        simp only [comp_apply, (extChartAt I α).left_inv (hsα' hx)]
    have hinjA : InjOn g A := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
      simp only [g, comp_apply, (extChartAt I α).left_inv (hsα' hx),
        (extChartAt I α).left_inv (hsα' hx')] at h
      rw [Φ.toDiffeomorph.injective ((extChartAt I' β).injOn (hsβ' (mem_image_of_mem Φ hx))
        (hsβ' (mem_image_of_mem Φ hx')) (T.symm.injective h))]
    have hderiv (x : M) (hx : x ∈ s) : HasFDerivWithinAt g
        (T.symm.toContinuousLinearMap ∘L mfderiv I' 𝓘(ℝ, E') (extChartAt I' β) (Φ x) ∘L
          mfderiv I I' Φ x ∘L mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I)
            (extChartAt I α x) : E →L[ℝ] E) (range I) (extChartAt I α x) :=
      T.symm.hasFDerivAt.comp_hasFDerivWithinAt _
        ((Φ.mdifferentiableAt x).hasMFDerivAt.hasFDerivWithinAt_of_mem_source (hsα hx) (hsβ hx))
    let ψ : E → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (chartVolumeDensity (I := I') β ((extChartAt I' β).symm (T z)))
    have hset : ∫⁻ y in B, ENNReal.ofReal (chartVolumeDensity (I := I') β
          ((extChartAt I' β).symm y)) ∂bE'.addHaar = ∫⁻ z in g '' A, ψ z ∂bE.addHaar := by
      let eT := T.symm.toHomeomorph.toMeasurableEquiv
      have heT : Measure.map eT bE'.addHaar = bE.addHaar := by
        rw [← hHaar_map, Measure.map_map eT.measurable T.continuous.measurable]; simp [eT]
      have hB : MeasurableSet B := hΦs.image_extChartAt β hsβ'
      rw [himg_g, show T.symm '' B = eT '' B from rfl, ← heT, ← lintegral_indicator hB,
        ← lintegral_indicator (eT.measurableEmbedding.measurableSet_image.2 hB),
        eT.measurableEmbedding.lintegral_map]
      refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ B
      · simp only [indicator_of_mem hy, indicator_of_mem (mem_image_of_mem eT hy), ψ,
          show T (eT y) = y from T.apply_symm_apply y]
      · simp only [indicator_of_notMem hy,
          indicator_of_notMem (mt eT.injective.mem_set_image.mp hy)]
    rw [hset, lintegral_image_eq_lintegral_abs_det_fderiv_mul bE.addHaar hA
      (f' := fun y ↦ fderivWithin ℝ g (range I) y)
      (fun _ ⟨x, hx, h⟩ ↦ h ▸ (hderiv x hx).differentiableWithinAt.hasFDerivWithinAt.mono
        hA_range) hinjA]
    refine setLIntegral_congr_fun hA fun _ ⟨x, hx, h⟩ ↦ ?_
    subst h; rw [(hderiv x hx).fderivWithin (I.uniqueDiffOn _ (hA_range (mem_image_of_mem _ hx))),
      (extChartAt I α).left_inv (hsα' hx)]
    simp only [ψ, g, comp_apply, (extChartAt I α).left_inv (hsα' hx),
      ContinuousLinearEquiv.apply_symm_apply,
      (extChartAt I' β).left_inv (hsβ' (mem_image_of_mem Φ hx))]
    rw [hdensity α x β (hsα hx) (hsβ hx), ENNReal.ofReal_mul (abs_nonneg _)]
  refine ⟨hΦm, eq_riemannianVolume_iff.2 fun β ↦ ?_⟩
  set S := (chartAt H' β).source
  have hS : MeasurableSet S := (chartAt H' β).open_source.measurableSet
  rw [Measure.restrict_map hΦm hS]
  suffices h : (riemannianVolume I M).restrict (Φ ⁻¹' S) =
      (chartRiemannianVolume (I := I') β).map Φ.symm by
    rw [h, Measure.map_map hΦm hΦsm, show (Φ : M → M') ∘ Φ.symm = id from
      funext Φ.apply_symm_apply, Measure.map_id]
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  refine Measure.ext_of_biUnion_eq_univ ht hcover fun α _ ↦ Measure.ext fun s hs ↦ ?_
  have hsα : MeasurableSet (s ∩ (chartAt H α).source) :=
    hs.inter (chartAt H α).open_source.measurableSet
  have hA : MeasurableSet (s ∩ (chartAt H α).source ∩ Φ ⁻¹' S) := hsα.inter (hS.preimage hΦm)
  have hpre_eq : (⇑Φ.symm) ⁻¹' (s ∩ (chartAt H α).source) ∩ S =
      Φ '' (s ∩ (chartAt H α).source ∩ Φ ⁻¹' S) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Φ.symm y, ⟨h1, by simpa only [Φ.apply_symm_apply] using h2⟩,
      Φ.apply_symm_apply y⟩, fun ⟨_, ⟨h1, h2⟩, h⟩ ↦ h ▸
        ⟨by simpa only [Φ.symm_apply_apply] using h1, h2⟩⟩
  have hΦA : MeasurableSet (Φ '' (s ∩ (chartAt H α).source ∩ Φ ⁻¹' S)) :=
    hpre_eq ▸ (hsα.preimage hΦsm).inter hS
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.restrict_apply hsα,
    Measure.map_apply hΦsm hsα, ← chartRiemannianVolume_restrict_source β,
    Measure.restrict_apply' hS, hpre_eq,
    riemannianVolume_apply_of_subset (inter_subset_left.trans inter_subset_right),
    himage_vol α β _ hA hΦA (inter_subset_left.trans inter_subset_right) (fun _ hx ↦ hx.2)]

end IsometryHelpers

/-! ### 1. Chart-overlap compatibility & global rigging (`main.tex` §4.5, lines 1370–1406) -/

section ChartOverlapCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [I.Boundaryless] [T2Space M] in
/-- **Chart-frame overlap expansion (`main.tex` §4.5):** on chart overlaps,
`∂_i^{(α)}|_y = ∑ a, (∂y^a / ∂x^i)(y) • ∂_a^{(β)}|_y`. -/
theorem chartLocalFrame_overlap (α β : M) {y : M} (hyα : y ∈ (chartAt H α).source)
    (hyβ : y ∈ (chartAt H β).source) (i : Fin (Module.finrank ℝ E)) :
    chartLocalFrame (I := I) α i y =
      ∑ a, coordChangeMatrix (I := I) α β y a i • chartLocalFrame (I := I) β a y := by
  have hy_triv : y ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hyβ
  rw [(Module.finBasis ℝ E).eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_triv
    (chartLocalFrame (I := I) α i y)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← chartLocalFrame_def β]; congr 1
  rw [coordChangeMatrix_apply α β hyα hyβ a i, chartCoordCovector_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  exact congrArg (fun L : TangentSpace I y →L[ℝ] E ↦ (Module.finBasis ℝ E).repr (L _) a)
    (TangentBundle.continuousLinearMapAt_trivializationAt hyβ)

omit [I.Boundaryless] [T2Space M] in
/-- Inverse relation for coordinate-change matrices on chart overlaps:
`coordChangeMatrix β α y * coordChangeMatrix α β y = 1`. -/
theorem coordChangeMatrix_mul_swap (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source) :
    coordChangeMatrix (I := I) β α y * coordChangeMatrix (I := I) α β y = 1 := by
  have hyα' : y ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hyβ' : y ∈ (extChartAt I β).source := by rwa [extChartAt_source]
  have hcomp : (tangentCoordChange I β α y).comp (tangentCoordChange I α β y) =
      ContinuousLinearMap.id ℝ E := by
    ext v; change tangentCoordChange I β α y (tangentCoordChange I α β y v) = v
    rw [tangentCoordChange_comp (I := I) ⟨⟨hyα', hyβ'⟩, hyα'⟩, tangentCoordChange_self hyα']
  have hlm : (tangentCoordChange I β α y : E →ₗ[ℝ] E).comp
      (tangentCoordChange I α β y : E →ₗ[ℝ] E) = LinearMap.id :=
    LinearMap.ext fun v ↦ DFunLike.congr_fun hcomp v
  rw [coordChangeMatrix_def, coordChangeMatrix_def, ← LinearMap.toMatrix_comp, hlm,
    LinearMap.toMatrix_id]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma symmL_tangentCoordChange (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source) (u : E) :
    (trivializationAt E (TangentSpace I) β).symmL ℝ y (tangentCoordChange I α β y u) =
      (trivializationAt E (TangentSpace I) α).symmL ℝ y u := by
  have hβ : y ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hyβ
  rw [← continuousLinearMapAt_symmL_coordChange hyα hyβ u]
  exact (trivializationAt E (TangentSpace I) β).symmL_continuousLinearMapAt hβ _

variable [MeasurableSpace M] {μ : Measure M} {P : DiffusionSemigroup I M μ}
  (C : FirstOrderDiffusionCalculus P)

/-- **Coordinate pullback invariance (`main.tex` §4.5, line 1380):** `recoveredInner C hpos`
evaluated in chart `α` equals its pullback along `tangentCoordChange I α β y` in chart `β`. -/
theorem recoveredInner_chartCoord_overlap (hpos : HasPosDefCometric C) (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source) (u v : E) :
    recoveredInner C hpos y ((trivializationAt E (TangentSpace I) α).symmL ℝ y u)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ y v) =
      recoveredInner C hpos y
        ((trivializationAt E (TangentSpace I) β).symmL ℝ y (tangentCoordChange I α β y u))
        ((trivializationAt E (TangentSpace I) β).symmL ℝ y (tangentCoordChange I α β y v)) := by
  rw [symmL_tangentCoordChange α β hyα hyβ u, symmL_tangentCoordChange α β hyα hyβ v]

/-- Matrix form of the co-metric overlap law (`\eqref{eq:cometric-transform}`):
`G^{(β)}(y) = T(y) G^{(α)}(y) T(y)ᵀ` where `T(y) = coordChangeMatrix α β y`. -/
theorem localCometricMatrix_overlap_matrix (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source) :
    localCometricMatrix C β y = coordChangeMatrix (I := I) α β y *
      localCometricMatrix C α y * (coordChangeMatrix (I := I) α β y)ᵀ := by
  ext a b; rw [localCometricMatrix_overlap C α β hyα hyβ a b, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Chart-overlap transformation of the recovered Gram matrix (`main.tex` §4.5, entrywise):**
`g^{(α)}_{ij}(y) = ∑ a b, (∂y^a / ∂x^i) (∂y^b / ∂x^j) g^{(β)}_{ab}(y)`. -/
theorem chartGramMatrix_recoveredMetric_overlap (hpos : HasPosDefCometric C) (α β : M) {y : M}
    (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source)
    (i j : Fin (Module.finrank ℝ E)) :
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    chartGramMatrix (I := I) α y i j = ∑ a, ∑ b, coordChangeMatrix (I := I) α β y a i *
      coordChangeMatrix (I := I) α β y b j * chartGramMatrix (I := I) β y a b := by
  intro _; rw [chartGramMatrix_apply, chartLocalFrame_overlap α β hyα hyβ i,
    chartLocalFrame_overlap α β hyα hyβ j, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [inner_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, ← chartGramMatrix_apply]; ring

/-- **Matrix form of the chart-overlap Gram transformation (`main.tex` §4.5, line 1380):**
`g^{(α)}(y) = T(y)ᵀ g^{(β)}(y) T(y)` where `T(y) = coordChangeMatrix α β y`. -/
theorem chartGramMatrix_recoveredMetric_overlap_matrix (hpos : HasPosDefCometric C)
    (α β : M) {y : M} (hyα : y ∈ (chartAt H α).source) (hyβ : y ∈ (chartAt H β).source) :
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
    chartGramMatrix (I := I) α y = (coordChangeMatrix (I := I) α β y)ᵀ *
      chartGramMatrix (I := I) β y * coordChangeMatrix (I := I) α β y := by
  intro _; ext i j
  rw [chartGramMatrix_recoveredMetric_overlap C hpos α β hyα hyβ i j, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The chart Gram matrix of `WithMetric (recoveredMetric C hpos)` equals `(localCometricMatrix C
α.ofWithMetric x.ofWithMetric)⁻¹`. -/
theorem chartGramMatrix_withMetric_recoveredMetric (hpos : HasPosDefCometric C)
    (α : WithMetric (recoveredMetric C hpos)) {x : WithMetric (recoveredMetric C hpos)}
    (hx : x ∈ (chartAt H α).source) :
    chartGramMatrix (I := I) α x = (localCometricMatrix C α.ofWithMetric x.ofWithMetric)⁻¹ := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  ext i j; rw [chartGramMatrix_apply, WithMetric.inner_def,
    WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
    WithMetric.mfderiv_ofWithMetric_chartLocalFrame, ← chartGramMatrix_recoveredMetric C hpos
    α.ofWithMetric ((WithMetric.mem_chartAt_source_iff α x).1 hx), chartGramMatrix_apply]; rfl

/-- Canonical identity Riemannian isometry on `WithMetric (recoveredMetric C hpos)`. -/
def withMetricReflIsometry (hpos : HasPosDefCometric C) :
    RiemannianIsometry I I (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C hpos)) := RiemannianIsometry.refl I _

/-- Global `RiemannianIsometry` between `WithMetric g₁` and `WithMetric g₂` from `g₁ = g₂`. -/
def withMetricIsometryOfEq
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} (h : g₁ = g₂) :
    RiemannianIsometry I I (WithMetric g₁) (WithMetric g₂) where
  toDiffeomorph := WithMetric.diffeomorphWithMetric g₁ g₂ ∞
  inner_mfderiv' x v w := by
    subst h; let y := WithMetric.diffeomorphWithMetric g₁ g₁ ∞ x
    have hy : y = WithMetric.toWithMetric g₁ x.ofWithMetric :=
      WithMetric.diffeomorphWithMetric_apply g₁ ∞ x
    have hdm (u : TangentSpace I x) :
        mfderiv I I (WithMetric.diffeomorphWithMetric g₁ g₁ ∞) x u = u :=
      DFunLike.congr_fun (WithMetric.mfderiv_diffeomorphWithMetric g₁ ∞ x) u
    rw [WithMetric.inner_def, WithMetric.inner_def]
    change g₁.inner y.ofWithMetric (mfderiv I I WithMetric.ofWithMetric y
          (mfderiv I I (WithMetric.diffeomorphWithMetric g₁ g₁ ∞) x v))
        (mfderiv I I WithMetric.ofWithMetric y
          (mfderiv I I (WithMetric.diffeomorphWithMetric g₁ g₁ ∞) x w)) = _
    simp_rw [WithMetric.mfderiv_ofWithMetric_apply]
    rw [hdm v, hdm w, hy, WithMetric.ofWithMetric_toWithMetric]

omit [I.Boundaryless] [T2Space M] [MeasurableSpace M] in
@[simp]
theorem withMetricIsometryOfEq_apply
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} (h : g₁ = g₂)
    (x : WithMetric g₁) :
    withMetricIsometryOfEq h x = WithMetric.toWithMetric g₂ x.ofWithMetric :=
  WithMetric.diffeomorphWithMetric_apply g₂ ∞ x

/-- Any smooth metric `g'` realizing `C.gamma` yields a global `RiemannianIsometry` preserving
inner products, Levi-Civita connection, and Riemann curvature tensor. -/
theorem withMetricIsometry_of_realizesGamma (hpos : HasPosDefCometric C)
    (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg' : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      C.gamma f h x = inner ℝ (mgradient I f x) (mgradient I h x)) :
    let _ : T2Space (WithMetric g') := (WithMetric.homeomorph g').symm.t2Space
    let _ : T2Space (WithMetric (recoveredMetric C hpos)) :=
      (WithMetric.homeomorph (recoveredMetric C hpos)).symm.t2Space
    let Φ : RiemannianIsometry I I (WithMetric g') (WithMetric (recoveredMetric C hpos)) :=
      withMetricIsometryOfEq (recoveredMetric_unique C hpos g' hg')
    (∀ x, Φ x = WithMetric.toWithMetric (recoveredMetric C hpos) x.ofWithMetric) ∧
    (∀ x {Y : Π y : WithMetric (recoveredMetric C hpos), TangentSpace I y},
      MDifferentiableAt I I.tangent (T% Y) (Φ x) → ∀ v : TangentSpace I x,
        mfderiv I I Φ x (leviCivitaConnection I (WithMetric g')
            (VectorField.mpullback I I Φ Y) x v) =
          leviCivitaConnection I (WithMetric (recoveredMetric C hpos)) Y (Φ x)
            (mfderiv I I Φ x v)) ∧
    (∀ x (u v w : TangentSpace I x), mfderiv I I Φ x
          ((leviCivitaConnection I (WithMetric g')).curvatureTensor x u v w) =
        (leviCivitaConnection I (WithMetric (recoveredMetric C hpos))).curvatureTensor (Φ x)
          (mfderiv I I Φ x u) (mfderiv I I Φ x v) (mfderiv I I Φ x w)) := by
  intro _ _ Φ; exact ⟨withMetricIsometryOfEq_apply _,
    fun _ _ hY v ↦ Φ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback hY v,
    fun x u v w ↦ Φ.isLocalRiemannianIsometry.mfderiv_curvatureTensor x u v w⟩

end ChartOverlapCompatibility

/-! ### 2. Corollary 4.9 (`cor:4.9`, lines 1407–1484): Determination up to isometry -/

section Corollary49

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)

/-- **Corollary 4.9 (`\label{cor:4.9}`, single-calculus realization):** any `(g', μ')` realizing
`C.gamma` and `L`-symmetry on `C_c^∞(M)` gives `g' = recoveredMetric C hpos`, a global isometry
`WithMetric g' → WithMetric (recoveredMetric C hpos)`, and `μ' = c • μ` on each component. -/
theorem recoveredWeightedManifold_isometry_of_same_calculus (hpos : HasPosDefCometric C)
    (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg' : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      C.gamma f h x = inner ℝ (mgradient I f x) (mgradient I h x))
    {μ' : Measure M} (hμ' : IsSmoothPositiveMeasure I μ')
    (hμ'_ibp : ∀ {v u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → ContMDiff I 𝓘(ℝ) ∞ u →
      HasCompactSupport v → HasCompactSupport u →
      ∫ x, C.gamma v u x ∂μ' = -∫ x, v x * P.generator u x ∂μ') :
    g' = recoveredMetric C hpos ∧
    (∃ Φ : RiemannianIsometry I I (WithMetric g') (WithMetric (recoveredMetric C hpos)),
      ∀ x, Φ x = WithMetric.toWithMetric (recoveredMetric C hpos) x.ofWithMetric) ∧
    (∀ x : M, ∃ c : ℝ, 0 < c ∧ μ'.restrict (connectedComponent x) =
      ENNReal.ofReal c • μ.restrict (connectedComponent x)) :=
  have hg := recoveredMetric_unique C hpos g' hg'
  ⟨hg, ⟨withMetricIsometryOfEq hg, withMetricIsometryOfEq_apply hg⟩,
    measure_unique_on_connectedComponent_of_symmetric C hpos hμ' hμ'_ibp⟩

/-- **Corollary 4.9 (`\label{cor:4.9}`, preconnected case):** when `[PreconnectedSpace M]`, `μ'`
is globally a positive constant multiple of `μ`. -/
theorem recoveredWeightedManifold_isometry_of_same_calculus_of_preconnected
    [PreconnectedSpace M] (hpos : HasPosDefCometric C)
    (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg' : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h → ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      C.gamma f h x = inner ℝ (mgradient I f x) (mgradient I h x))
    {μ' : Measure M} (hμ' : IsSmoothPositiveMeasure I μ')
    (hμ'_ibp : ∀ {v u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → ContMDiff I 𝓘(ℝ) ∞ u →
      HasCompactSupport v → HasCompactSupport u →
      ∫ x, C.gamma v u x ∂μ' = -∫ x, v x * P.generator u x ∂μ') :
    g' = recoveredMetric C hpos ∧
    (∃ Φ : RiemannianIsometry I I (WithMetric g') (WithMetric (recoveredMetric C hpos)),
      ∀ x, Φ x = WithMetric.toWithMetric (recoveredMetric C hpos) x.ofWithMetric) ∧
    (∃ c : ℝ, 0 < c ∧ μ' = ENNReal.ofReal c • μ) :=
  have hg := recoveredMetric_unique C hpos g' hg'
  ⟨hg, ⟨withMetricIsometryOfEq hg, withMetricIsometryOfEq_apply hg⟩,
    measure_unique_of_symmetric_of_preconnected C hpos hμ' hμ'_ibp⟩

omit [SigmaCompactSpace M] [BorelSpace M] in
private lemma recoveredMetric_eq_of_calculus_eq
    {μ₁ μ₂ : Measure M} {P₁ : DiffusionSemigroup I M μ₁} (C₁ : FirstOrderDiffusionCalculus P₁)
    (hpos₁ : HasPosDefCometric C₁) {P₂ : DiffusionSemigroup I M μ₂}
    (C₂ : FirstOrderDiffusionCalculus P₂) (hpos₂ : HasPosDefCometric C₂)
    (hγ : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h →
      C₁.gamma f h = C₂.gamma f h) :
    recoveredMetric C₁ hpos₁ = recoveredMetric C₂ hpos₂ := by
  refine recoveredMetric_unique C₂ hpos₂ (recoveredMetric C₁ hpos₁) fun hf hh x ↦ ?_
  intro _; rw [← congrFun (hγ hf hh) x]
  exact gamma_eq_inner_mgradient_recoveredMetric C₁ hpos₁ hf hh x

/-- **Corollary 4.9 (`\label{cor:4.9}`, two diffusion systems with equal `(Γ, L)`):** sharing `Γ`
and `L` on `C^∞(M)` gives equal metrics, a global isometry, and `μ₂ = c • μ₁` on components. -/
theorem recoveredWeightedManifold_isometry_of_calculus_eq
    {μ₁ μ₂ : Measure M} {P₁ : DiffusionSemigroup I M μ₁} (C₁ : FirstOrderDiffusionCalculus P₁)
    (hpos₁ : HasPosDefCometric C₁) {P₂ : DiffusionSemigroup I M μ₂}
    (C₂ : FirstOrderDiffusionCalculus P₂) (hpos₂ : HasPosDefCometric C₂)
    (hγ : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h →
      C₁.gamma f h = C₂.gamma f h)
    (hL : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → P₁.generator f = P₂.generator f) :
    recoveredMetric C₁ hpos₁ = recoveredMetric C₂ hpos₂ ∧
    (∃ Φ : RiemannianIsometry I I (WithMetric (recoveredMetric C₁ hpos₁))
        (WithMetric (recoveredMetric C₂ hpos₂)),
      ∀ x, Φ x = WithMetric.toWithMetric (recoveredMetric C₂ hpos₂) x.ofWithMetric) ∧
    (∀ x : M, ∃ c : ℝ, 0 < c ∧ μ₂.restrict (connectedComponent x) =
      ENNReal.ofReal c • μ₁.restrict (connectedComponent x)) :=
  have hg := recoveredMetric_eq_of_calculus_eq C₁ hpos₁ C₂ hpos₂ hγ
  ⟨hg, ⟨withMetricIsometryOfEq hg, withMetricIsometryOfEq_apply hg⟩,
    measure_unique_on_connectedComponent_of_symmetric C₁ hpos₁ P₂.smoothMeasure
      fun {v u} hv hu hvc huc ↦ by
        simp_rw [congrFun (hγ hv hu), congrFun (hL hu)]
        exact C₂.integral_gamma_eq_neg_integral_mul_generator hv hu hvc huc⟩

/-- **Corollary 4.9 (`\label{cor:4.9}`, two diffusion systems, preconnected case):** under
`[PreconnectedSpace M]`, `μ₂ = ENNReal.ofReal c • μ₁` globally for some `c > 0`. -/
theorem recoveredWeightedManifold_isometry_of_calculus_eq_of_preconnected
    [PreconnectedSpace M] {μ₁ μ₂ : Measure M}
    {P₁ : DiffusionSemigroup I M μ₁} (C₁ : FirstOrderDiffusionCalculus P₁)
    (hpos₁ : HasPosDefCometric C₁) {P₂ : DiffusionSemigroup I M μ₂}
    (C₂ : FirstOrderDiffusionCalculus P₂) (hpos₂ : HasPosDefCometric C₂)
    (hγ : ∀ {f h : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) ∞ h →
      C₁.gamma f h = C₂.gamma f h)
    (hL : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → P₁.generator f = P₂.generator f) :
    recoveredMetric C₁ hpos₁ = recoveredMetric C₂ hpos₂ ∧
    (∃ Φ : RiemannianIsometry I I (WithMetric (recoveredMetric C₁ hpos₁))
        (WithMetric (recoveredMetric C₂ hpos₂)),
      ∀ x, Φ x = WithMetric.toWithMetric (recoveredMetric C₂ hpos₂) x.ofWithMetric) ∧
    (∃ c : ℝ, 0 < c ∧ μ₂ = ENNReal.ofReal c • μ₁) :=
  have hg := recoveredMetric_eq_of_calculus_eq C₁ hpos₁ C₂ hpos₂ hγ
  ⟨hg, ⟨withMetricIsometryOfEq hg, withMetricIsometryOfEq_apply hg⟩,
    measure_unique_of_symmetric_of_preconnected C₁ hpos₁ P₂.smoothMeasure
      fun {v u} hv hu hvc huc ↦ by
        simp_rw [congrFun (hγ hv hu), congrFun (hL hu)]
        exact C₂.integral_gamma_eq_neg_integral_mul_generator hv hu hvc huc⟩

end Corollary49

/-! ### 3. Information-equivalence and Corollary 4.11 (`cor:4.11`, §§4.6, lines 1495–1657) -/

section Corollary411

section DiffusionEquivalenceDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [MeasurableSpace M'] {μ' : Measure M'}

/-- **Diffusion-equivalence (`main.tex` §4.6, `\eqref{eq:semigroup-conjugacy}`):** `Φ` is
measure-preserving (`Φ_* μ = μ'`) and conjugates `P_t` on bounded measurable functions. -/
def AreDiffusionEquivalent (P : DiffusionSemigroup I M μ) (P' : DiffusionSemigroup I' M' μ')
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') : Prop :=
  MeasurePreserving Φ μ μ' ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : M' → ℝ}, Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
      (fun x ↦ P'.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ)

/-- Unfolding lemma for `AreDiffusionEquivalent`. -/
theorem areDiffusionEquivalent_def (P : DiffusionSemigroup I M μ)
    (P' : DiffusionSemigroup I' M' μ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    AreDiffusionEquivalent P P' Φ ↔ MeasurePreserving Φ μ μ' ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : M' → ℝ}, Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
        (fun x ↦ P'.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ) := by rfl

/-- Pointwise-simplifying characterization of `AreDiffusionEquivalent`. -/
@[simp]
theorem areDiffusionEquivalent_iff (P : DiffusionSemigroup I M μ)
    (P' : DiffusionSemigroup I' M' μ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    AreDiffusionEquivalent P P' Φ ↔ MeasurePreserving Φ μ μ' ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {f : M' → ℝ}, Measurable f → (∃ B : ℝ, ∀ y, |f y| ≤ B) →
        (fun x ↦ P'.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ) := by rfl

/-- Measure-preservation projection for `AreDiffusionEquivalent`. -/
theorem AreDiffusionEquivalent.measurePreserving {P : DiffusionSemigroup I M μ}
    {P' : DiffusionSemigroup I' M' μ'} {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (h : AreDiffusionEquivalent P P' Φ) : MeasurePreserving Φ μ μ' :=
  ((areDiffusionEquivalent_def P P' Φ).1 h).1

/-- Semigroup-conjugacy projection for `AreDiffusionEquivalent`. -/
theorem AreDiffusionEquivalent.semigroup_conj {P : DiffusionSemigroup I M μ}
    {P' : DiffusionSemigroup I' M' μ'} {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (h : AreDiffusionEquivalent P P' Φ) ⦃t : ℝ⦄ (ht : 0 ≤ t) {f : M' → ℝ} (hf : Measurable f)
    (hb : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    (fun x ↦ P'.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ) :=
  ((areDiffusionEquivalent_def P P' Φ).1 h).2 ht hf hb

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private lemma measurePreserving_diffeomorph_symm [BorelSpace M] [BorelSpace M']
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hmp : MeasurePreserving Φ μ μ') : MeasurePreserving Φ.symm μ' μ :=
  MeasurePreserving.symm Φ.toHomeomorph.toMeasurableEquiv hmp

/-- Reflexivity of `AreDiffusionEquivalent` along `Diffeomorph.refl`. -/
theorem areDiffusionEquivalent_refl (P : DiffusionSemigroup I M μ) :
    AreDiffusionEquivalent P P (Diffeomorph.refl I M ∞) :=
  ⟨MeasurePreserving.id μ, fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl⟩

/-- Symmetry of `AreDiffusionEquivalent`: `Φ.symm` is a diffusion-equivalence from `P'` to `P`. -/
theorem areDiffusionEquivalent_symm [BorelSpace M] [BorelSpace M']
    {P : DiffusionSemigroup I M μ} {P' : DiffusionSemigroup I' M' μ'}
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (h : AreDiffusionEquivalent P P' Φ) :
    AreDiffusionEquivalent P' P Φ.symm := by
  have hmp_symm := measurePreserving_diffeomorph_symm Φ h.measurePreserving
  refine ⟨hmp_symm, fun t ht g hg ⟨B, hB⟩ ↦ ?_⟩
  have h1 := h.semigroup_conj ht (hg.comp Φ.symm.continuous.measurable) ⟨B, fun y ↦ hB (Φ.symm y)⟩
  rw [show (g ∘ Φ.symm) ∘ Φ = g from funext fun x ↦ congrArg g (Φ.symm_apply_apply x)] at h1
  refine (hmp_symm.quasiMeasurePreserving.ae_eq_comp h1).symm.trans (Eventually.of_forall
    fun y ↦ by dsimp only [comp_apply]; rw [Φ.apply_symm_apply])

/-- Transitivity of `AreDiffusionEquivalent` under composition of diffeomorphisms. -/
theorem areDiffusionEquivalent_trans [BorelSpace M']
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [MeasurableSpace M'']
    [BorelSpace M''] {μ'' : Measure M''}
    {P : DiffusionSemigroup I M μ} {P' : DiffusionSemigroup I' M' μ'}
    {P'' : DiffusionSemigroup I'' M'' μ''} {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} {Ψ : M' ≃ₘ^∞⟮I', I''⟯ M''}
    (h₁ : AreDiffusionEquivalent P P' Φ) (h₂ : AreDiffusionEquivalent P' P'' Ψ) :
    AreDiffusionEquivalent P P'' (Φ.trans Ψ) :=
  ⟨h₂.measurePreserving.comp h₁.measurePreserving, fun _ ht _ hf ⟨B, hB⟩ ↦
    (h₁.measurePreserving.quasiMeasurePreserving.ae_eq_comp (h₂.semigroup_conj ht hf ⟨B, hB⟩)).trans
      (h₁.semigroup_conj ht (hf.comp Ψ.continuous.measurable) ⟨B, fun y ↦ hB (Ψ y)⟩)⟩

end DiffusionEquivalenceDef

section TransportAndSemigroupHelpers

private lemma bounded_of_continuous_hasCompactSupport {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hc : Continuous f) (hcp : HasCompactSupport f) : ∃ B : ℝ, ∀ x : X, |f x| ≤ B :=
  let ⟨B, hB⟩ := hcp.isCompact.exists_bound_of_continuousOn hc.continuousOn
  ⟨max B 0, fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · exact (hB x hx).trans (le_max_left B 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right B 0⟩

section ManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

private lemma hasCompactSupport_comp_diffeomorph (Φ : M ≃ₘ^∞⟮I, I'⟯ M') {f : M' → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (f ∘ Φ) :=
  hf.comp_isClosedEmbedding Φ.toHomeomorph.isClosedEmbedding

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E'] [IsManifold I' ∞ M']

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M'] in
private def toWithMetricIsometry
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    RiemannianIsometry I I M (WithMetric g) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  { toDiffeomorph := (WithMetric.diffeomorph g ∞).symm
    inner_mfderiv' := fun x v w ↦ by
      let y := (WithMetric.diffeomorph g ∞).symm x
      have hy : y = WithMetric.toWithMetric g x := WithMetric.coe_diffeomorph_symm (g := g) ∞ ▸ rfl
      have hdm (u : TangentSpace I x) : mfderiv I I (WithMetric.diffeomorph g ∞).symm x u = u := by
        rw [show ⇑(WithMetric.diffeomorph g ∞).symm = WithMetric.toWithMetric g
          from WithMetric.coe_diffeomorph_symm ∞]; exact WithMetric.mfderiv_toWithMetric_apply x u
      rw [WithMetric.inner_def]
      change g.inner y.ofWithMetric (mfderiv I I WithMetric.ofWithMetric y
            (mfderiv I I (WithMetric.diffeomorph g ∞).symm x v))
          (mfderiv I I WithMetric.ofWithMetric y
            (mfderiv I I (WithMetric.diffeomorph g ∞).symm x w)) = g.inner x v w
      simp_rw [WithMetric.mfderiv_ofWithMetric_apply]
      rw [hdm v, hdm w, hy, WithMetric.ofWithMetric_toWithMetric] }

private def riemannianIsometry_of_withMetricIsometry
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (fun y : M' ↦ TangentSpace I' y)}
    (ΦW : RiemannianIsometry I I' (WithMetric g) (WithMetric g')) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) := ⟨g'.toRiemannianMetric⟩
    RiemannianIsometry I I' M M' :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) := ⟨g'.toRiemannianMetric⟩
  (toWithMetricIsometry g).trans (ΦW.trans (toWithMetricIsometry g').symm)

private lemma riemannianIsometry_of_withMetricIsometry_apply
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (fun y : M' ↦ TangentSpace I' y)}
    (ΦW : RiemannianIsometry I I' (WithMetric g) (WithMetric g')) (x : M) :
    riemannianIsometry_of_withMetricIsometry ΦW x =
      (ΦW (WithMetric.toWithMetric g x)).ofWithMetric := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) := ⟨g'.toRiemannianMetric⟩
  have h1 : (toWithMetricIsometry g) x = WithMetric.toWithMetric g x := by
    rw [← RiemannianIsometry.coe_toDiffeomorph]; simp [toWithMetricIsometry]
  have h2 (y : WithMetric g') : (toWithMetricIsometry g').symm y = y.ofWithMetric := by
    have hss : (WithMetric.diffeomorph g' ∞).symm.symm =
        WithMetric.diffeomorph g' ∞ := Diffeomorph.ext fun _ ↦ rfl
    rw [RiemannianIsometry.coe_symm]; simp [toWithMetricIsometry, hss]
  simp [riemannianIsometry_of_withMetricIsometry, RiemannianIsometry.trans_apply, h1, h2]
end ManifoldHelpers

private lemma l2Semigroup_eq_of_generator_eq_on_dense
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (T S : ℝ → H →L[ℝ] H) (hT0 : T 0 = ContinuousLinearMap.id ℝ H)
    (hTadd : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → T (a + b) = (T a).comp (T b))
    (hTcont : ∀ u : H, Tendsto (fun t : ℝ ↦ T t u) (𝓝[≥] 0) (𝓝 u))
    (hS0 : S 0 = ContinuousLinearMap.id ℝ H)
    (hSadd : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → S (a + b) = (S a).comp (S b))
    (hScont : ∀ u : H, Tendsto (fun t : ℝ ↦ S t u) (𝓝[≥] 0) (𝓝 u))
    {D : Set H} (hD_dense : Dense D) (hD_inv_S : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ {u : H}, u ∈ D → S t u ∈ D)
    (A : H → H)
    (hT_gen : ∀ {u : H}, u ∈ D → Tendsto (fun t : ℝ ↦ t⁻¹ • (T t u - u)) (𝓝[>] 0) (𝓝 (A u)))
    (hS_gen : ∀ {u : H}, u ∈ D → Tendsto (fun t : ℝ ↦ t⁻¹ • (S t u - u)) (𝓝[>] 0) (𝓝 (A u))) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → T t = S t := by
  have hsemigroup_bound : ∀ (R : ℝ → H →L[ℝ] H), R 0 = ContinuousLinearMap.id ℝ H →
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → R (a + b) = (R a).comp (R b)) →
      (∀ u : H, Tendsto (fun t : ℝ ↦ R t u) (𝓝[≥] 0) (𝓝 u)) →
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc 0 t₀, ‖R t‖ ≤ C := by
    intro R hR0 hRadd hRcont t₀ ht₀
    have hlocal : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 δ, ‖R t‖ ≤ M := by
      by_contra hno; push Not at hno
      have hex : ∀ n : ℕ, ∃ t ∈ Icc 0 ((n : ℝ) + 1)⁻¹, (n : ℝ) < ‖R t‖ := fun n ↦ by
        obtain ⟨t, ht, hgt⟩ := hno ((n : ℝ) + 1)⁻¹ (by positivity) (max n 1) (le_max_right _ 1)
        exact ⟨t, ht, (le_max_left _ _).trans_lt hgt⟩
      choose t ht_mem ht_norm using hex
      have ht_tend : Tendsto t atTop (𝓝[≥] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
        ⟨squeeze_zero (fun n ↦ (ht_mem n).1) (fun n ↦ (ht_mem n).2)
          (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Eventually.of_forall fun n ↦ (ht_mem n).1⟩
      obtain ⟨C, hC⟩ := banach_steinhaus fun u ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (((hRcont u).comp ht_tend).norm.eventually (Metric.ball_mem_nhds ‖u‖ zero_lt_one))
        refine ⟨max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
          fun k ↦ ‖R (t k) u‖) (‖u‖ + 1), fun n ↦ ?_⟩
        rcases le_or_gt N n with hn | hn
        · exact (by linarith [(abs_lt.1 (by simpa [Real.dist_eq] using hN n hn)).2] :
            ‖R (t n) u‖ ≤ ‖u‖ + 1).trans (le_max_right _ _)
        · exact (Finset.le_sup' (fun k ↦ ‖R (t k) u‖)
            (Finset.mem_range.2 (by omega))).trans (le_max_left _ _)
      obtain ⟨N, hN⟩ := exists_nat_gt C; exact (lt_of_lt_of_le hN (ht_norm N).le).not_ge (hC N)
    obtain ⟨δ, hδ, M, hM1, hM⟩ := hlocal
    let N : ℕ := Nat.ceil (t₀ / δ) + 1; have hN_pos : (0 : ℝ) < N := by positivity
    refine ⟨M ^ N, one_le_pow₀ hM1, fun t ht ↦ ?_⟩
    have hstep_mem : t / (N : ℝ) ∈ Icc 0 δ := ⟨div_nonneg ht.1 hN_pos.le, by
      rcases eq_or_lt_of_le ht₀ with rfl | hpos
      · have : t = 0 := le_antisymm ht.2 ht.1; subst this; simpa using hδ.le
      · exact (div_le_div_of_nonneg_right ht.2 hN_pos.le).trans ((div_le_div_of_nonneg_left
          hpos.le (div_pos hpos hδ) ((Nat.le_ceil _).trans (by norm_cast; omega))).trans_eq
          (by field_simp [hpos.ne', hδ.ne']))⟩
    have hpow : ∀ k : ℕ, ‖R ((k : ℝ) * (t / (N : ℝ)))‖ ≤ M ^ k := fun k ↦ by
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul, hR0, pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hRadd (mul_nonneg (Nat.cast_nonneg k) hstep_mem.1)
          hstep_mem.1, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih (hM _ hstep_mem) (norm_nonneg _) (pow_nonneg (by positivity) k))
    simpa only [mul_div_cancel₀ t hN_pos.ne'] using hpow N
  have hsemigroup_cont : ∀ (R : ℝ → H →L[ℝ] H), R 0 = ContinuousLinearMap.id ℝ H →
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → R (a + b) = (R a).comp (R b)) →
      (∀ u : H, Tendsto (fun t : ℝ ↦ R t u) (𝓝[≥] 0) (𝓝 u)) →
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ v : H, ContinuousOn (fun t : ℝ ↦ R t v) (Icc 0 t₀) := by
    intro R hR0 hRadd hRcont t₀ ht₀ v s hs
    obtain ⟨C, _, hC⟩ := hsemigroup_bound R hR0 hRadd hRcont t₀ ht₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hCpos : 0 < C := by positivity
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hRcont v).eventually (Metric.ball_mem_nhds v (div_pos hε hCpos)))
    have hstep {a b : ℝ} (ha : a ∈ Icc 0 t₀) (hab : a ≤ b) (hba : dist b a < δ) :
        dist (R b v) (R a v) < ε := by
      have heq : R b v = R a (R (b - a) v) := by
        rw [← ContinuousLinearMap.comp_apply, ← hRadd ha.1 (sub_nonneg.2 hab), add_sub_cancel]
      have hlt : dist (R (b - a) v) v < ε / C := hδ_ball ⟨mem_ball_zero_iff.2
        (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] using hba), sub_nonneg.2 hab⟩
      rw [dist_eq_norm] at hlt; rw [dist_eq_norm, heq, ← ContinuousLinearMap.map_sub]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC a ha)
        (norm_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left hlt hCpos).trans_eq
          (mul_div_cancel₀ ε hCpos.ne'))
    exact ⟨δ, hδ, fun t ht hts ↦ (le_total s t).elim (hstep hs · hts) fun hst ↦
      (dist_comm (R t v) (R s v)).trans_lt (hstep ht hst ((dist_comm s t).trans_lt hts))⟩
  intro t₀ ht₀; ext1 u
  refine congrFun (Continuous.ext_on hD_dense (T t₀).continuous (S t₀).continuous
    fun v hv ↦ ?_) u
  obtain ⟨C, _, hC⟩ := hsemigroup_bound T hT0 hTadd hTcont t₀ ht₀
  let φ : ℝ → H := fun s ↦ T (t₀ - s) (S s v)
  have hφ_cont : ContinuousOn φ (Icc 0 t₀) := fun s hs ↦ by
    have hS_c := hsemigroup_cont S hS0 hSadd hScont t₀ ht₀ v s hs
    have hT_c := hsemigroup_cont T hT0 hTadd hTcont t₀ ht₀ (S s v) (t₀ - s)
      ⟨sub_nonneg.2 hs.2, sub_le_self t₀ hs.1⟩
    have hT_comp : Tendsto (fun r ↦ T (t₀ - r) (S s v)) (𝓝[Icc 0 t₀] s)
        (𝓝 (T (t₀ - s) (S s v))) := hT_c.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_sub_left t₀).continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r (hr : r ∈ Icc 0 t₀) ↦
          ⟨sub_nonneg.2 hr.2, sub_le_self t₀ hr.1⟩⟩)
    have h1 : Tendsto (fun r ↦ T (t₀ - r) (S r v - S s v)) (𝓝[Icc 0 t₀] s) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
          norm_nonneg _) (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun r (hr : r ∈
          Icc 0 t₀) ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hC _ ⟨sub_nonneg.2 hr.2, sub_le_self t₀ hr.1⟩) (norm_nonneg _))))
        (by simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.1 hS_c.tendsto).const_mul C))
    have h2 : Tendsto (fun r ↦ T (t₀ - r) (S s v) - T (t₀ - s) (S s v))
        (𝓝[Icc 0 t₀] s) (𝓝 0) := sub_self (T (t₀ - s) (S s v)) ▸ (hT_comp.sub tendsto_const_nhds)
    exact tendsto_sub_nhds_zero_iff.1 (by
      simpa only [φ, map_sub, sub_add_sub_cancel, add_zero] using h1.add h2)
  have hφ_deriv : ∀ s ∈ Ico 0 t₀, HasDerivWithinAt φ 0 (Ici s) s := fun s hs ↦ by
    have hIci : Ici s \ {s} = Ioi s := by ext x; simp [lt_iff_le_and_ne]
    rw [hasDerivWithinAt_iff_tendsto_slope, hIci]
    let d : ℝ → H := fun r ↦
      (r - s)⁻¹ • (S (r - s) (S s v) - S s v) - (r - s)⁻¹ • (T (r - s) (S s v) - S s v)
    have hsub_tend : Tendsto (fun r : ℝ ↦ r - s) (𝓝[Ioi s] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa only [sub_self] using
          ((continuous_sub_right s).continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hr ↦ sub_pos.2 hr⟩
    have hd_tend : Tendsto d (𝓝[Ioi s] s) (𝓝 0) := by
      simpa only [d, sub_self, comp_def] using
        ((hS_gen (hD_inv_S hs.1 hv)).comp hsub_tend).sub
          ((hT_gen (hD_inv_S hs.1 hv)).comp hsub_tend)
    have hslope_bound : ∀ᶠ r in 𝓝[Ioi s] s, ‖slope φ s r‖ ≤ C * ‖d r‖ := by
      filter_upwards [inter_mem_nhdsWithin (Ioi s) (Iio_mem_nhds hs.2)] with r hr
      have hr_pos : 0 < r - s := sub_pos.2 hr.1; have htr_nn : 0 ≤ t₀ - r := sub_nonneg.2 hr.2.le
      have hT_split : T (t₀ - s) (S s v) = T (t₀ - r) (T (r - s) (S s v)) := DFunLike.congr_fun
        (show T (t₀ - s) = (T (t₀ - r)).comp (T (r - s)) by
          rw [← hTadd htr_nn hr_pos.le, sub_add_sub_cancel]) (S s v)
      have hS_split : S r v = S (r - s) (S s v) := DFunLike.congr_fun
        (show S r = (S (r - s)).comp (S s) by rw [← hSadd hr_pos.le hs.1, sub_add_cancel]) v
      rw [slope_def_module]; dsimp only [φ]
      rw [show (r - s)⁻¹ • (T (t₀ - r) (S r v) - T (t₀ - s) (S s v)) = T (t₀ - r) (d r) by
        dsimp only [d]; simp only [hT_split, hS_split, map_sub, map_smul, smul_sub,
          sub_sub_sub_cancel_right]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hC (t₀ - r) ⟨htr_nn, sub_le_self t₀ (hs.1.trans hr.1.le)⟩) (norm_nonneg _))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hslope_bound
      (by simpa only [norm_zero, mul_zero] using hd_tend.norm.const_mul C)
  have hconst := constant_of_has_deriv_right_zero hφ_cont hφ_deriv t₀ (right_mem_Icc.2 ht₀)
  simpa only [φ, sub_self, sub_zero, hT0, hS0, ContinuousLinearMap.id_apply] using hconst.symm

end TransportAndSemigroupHelpers

section ForwardAndConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} {P : DiffusionSemigroup I M μ} (C : FirstOrderDiffusionCalculus P)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']
  [SigmaCompactSpace M'] [MeasurableSpace M'] [BorelSpace M']
  {μ' : Measure M'} {P' : DiffusionSemigroup I' M' μ'} (C' : FirstOrderDiffusionCalculus P')

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [I'.Boundaryless] in
/-- **Forward Corollary 4.11 (conjugacy of `Γ`):** if `Φ` is a diffusion-equivalence from `P` to
`P'`, then `C.gamma (f ∘ Φ) (g ∘ Φ) = C'.gamma f g ∘ Φ` everywhere for all `f, g ∈ C^∞(M')`. -/
theorem gamma_comp_diffeomorph_of_areDiffusionEquivalent {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (hEq : AreDiffusionEquivalent P P' Φ) {f g : M' → ℝ}
    (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (hg : ContMDiff I' 𝓘(ℝ) ∞ g) (x : M) :
    C.gamma (f ∘ Φ) (g ∘ Φ) x = C'.gamma f g (Φ x) := by
  have hcpct {u v : M' → ℝ} (hu : ContMDiff I' 𝓘(ℝ) ∞ u) (hv : ContMDiff I' 𝓘(ℝ) ∞ v)
      (huc : HasCompactSupport u) (hvc : HasCompactSupport v) (y : M) :
      C.gamma (u ∘ Φ) (v ∘ Φ) y = C'.gamma u v (Φ y) := by
    let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
    have huΦ : ContMDiff I 𝓘(ℝ) ∞ (u ∘ Φ) := hu.comp (Φ.contMDiff (n := ∞))
    have hvΦ : ContMDiff I 𝓘(ℝ) ∞ (v ∘ Φ) := hv.comp (Φ.contMDiff (n := ∞))
    let seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hseq_pos (k : ℕ) : 0 < seq k := by positivity
    have hseq_tend : Tendsto seq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall hseq_pos⟩
    have hconj {w : M' → ℝ} (hw : ContMDiff I' 𝓘(ℝ) ∞ w) (hwc : HasCompactSupport w) :
        ∀ᵐ z ∂μ, ∀ k, P'.semigroup (seq k) w (Φ z) = P.semigroup (seq k) (w ∘ Φ) z :=
      ae_all_iff.2 fun k ↦ hEq.semigroup_conj (hseq_pos k).le hw.continuous.measurable
        (bounded_of_continuous_hasCompactSupport hw.continuous hwc)
    have hae : C.gamma (u ∘ Φ) (v ∘ Φ) =ᵐ[μ] fun z ↦ C'.gamma u v (Φ z) := by
      filter_upwards [hconj hu huc, hconj hv hvc, hconj (hu.mul hv) huc.mul_right] with
        z hzu hzv hzuv
      have h1 := ((semigroupCarreDuChampTendsto_def _ _ _ _).1 (C.tendsto_core
        (P.cc_mem_core huΦ (hasCompactSupport_comp_diffeomorph Φ huc))
        (P.cc_mem_core hvΦ (hasCompactSupport_comp_diffeomorph Φ hvc))) z).comp hseq_tend
      have h2 := ((semigroupCarreDuChampTendsto_def _ _ _ _).1
        (C'.tendsto_core (P'.cc_mem_core hu huc) (P'.cc_mem_core hv hvc)) (Φ z)).comp hseq_tend
      exact tendsto_nhds_unique (h1.congr fun k ↦ by
        dsimp only [comp_apply]
        rw [show u ∘ Φ * v ∘ Φ = (u * v) ∘ Φ from rfl, hzuv k, hzu k, hzv k]) h2
    exact congrFun (((C.gamma_smooth huΦ hvΦ).continuous.ae_eq_iff_eq μ
      ((C'.gamma_smooth hu hv).continuous.comp Φ.continuous)).1 hae) y
  obtain ⟨χ, hχ_sm, hχ_cpct, _, V, hV_open, hVx, hχ_one⟩ :=
    exists_contMDiff_hasCompactSupport_eq_one_nhds I' (isCompact_singleton (x := Φ x))
  have hcut (w : M' → ℝ) : χ * w =ᶠ[𝓝 (Φ x)] w := by
    filter_upwards [hV_open.mem_nhds (hVx (mem_singleton (Φ x)))] with z hz
    simp only [Pi.mul_apply, hχ_one z hz, one_mul]
  rw [C.gamma_jet_mvfderiv (hf.comp (Φ.contMDiff (n := ∞)))
      ((hχ_sm.mul hf).comp (Φ.contMDiff (n := ∞))) (hg.comp (Φ.contMDiff (n := ∞)))
      ((hχ_sm.mul hg).comp (Φ.contMDiff (n := ∞)))
      ((hcut f).comp_tendsto Φ.continuous.continuousAt).symm.mvfderiv_eq
      ((hcut g).comp_tendsto Φ.continuous.continuousAt).symm.mvfderiv_eq,
    hcpct (hχ_sm.mul hf) (hχ_sm.mul hg) hχ_cpct.mul_right hχ_cpct.mul_right x,
    C'.gamma_jet_mvfderiv (hχ_sm.mul hf) hf (hχ_sm.mul hg) hg
      (hcut f).mvfderiv_eq (hcut g).mvfderiv_eq]

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [BorelSpace M]
  [I'.Boundaryless] [T2Space M'] [IsManifold I' ∞ M'] [SigmaCompactSpace M'] [BorelSpace M'] in
/-- **Forward Corollary 4.11 (`L^2` semigroup conjugacy):** for every `t ≥ 0`,
`P.l2Semigroup t (U u) = U (P'.l2Semigroup t u)` where `U = Lp.compMeasurePreservingₗᵢ`. -/
theorem l2Semigroup_conj_of_areDiffusionEquivalent {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (hEq : AreDiffusionEquivalent P P' Φ) {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 μ') :
    P.l2Semigroup t (Lp.compMeasurePreservingₗᵢ ℝ Φ hEq.measurePreserving u) =
      Lp.compMeasurePreservingₗᵢ ℝ Φ hEq.measurePreserving (P'.l2Semigroup t u) := by
  let U : Lp ℝ 2 μ' →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ Φ hEq.measurePreserving
  let φ : M' → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hφ_ae : (u : M' → ℝ) =ᵐ[μ'] φ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hφ_meas : Measurable φ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hφ_mem : MemLp φ 2 μ' := (Lp.memLp u).ae_eq hφ_ae
  let φn : ℕ → M' → ℝ := fun n y ↦ if |φ y| ≤ (n : ℝ) then φ y else 0
  have hφn_meas (n : ℕ) : Measurable (φn n) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hφ_meas) measurable_const)
      hφ_meas measurable_const
  have hφn_mem (n : ℕ) : MemLp (φn n) 2 μ' := hφ_mem.mono (hφn_meas n).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      dsimp only [φn]; rw [Real.norm_eq_abs, Real.norm_eq_abs]; split_ifs <;> simp)
  let un : ℕ → Lp ℝ 2 μ' := fun n ↦ (hφn_mem n).toLp (φn n)
  have hun_conj (n : ℕ) : P.l2Semigroup t (U (un n)) = U (P'.l2Semigroup t (un n)) := by
    apply Lp.ext
    have hUun : U (un n) =
        ((hφn_mem n).comp_measurePreserving hEq.measurePreserving).toLp (φn n ∘ Φ) := by
      simpa only [U, Lp.compMeasurePreservingₗᵢ_apply] using
        Lp.toLp_compMeasurePreserving (hφn_mem n) hEq.measurePreserving
    have hL := P.l2Semigroup_ae_eq ht ((hφn_mem n).comp_measurePreserving hEq.measurePreserving)
    rw [← hUun] at hL
    have hR : (U (P'.l2Semigroup t (un n)) : M → ℝ) =ᵐ[μ] fun x ↦ P'.semigroup t (φn n) (Φ x) :=
      (Lp.coeFn_compMeasurePreserving _ hEq.measurePreserving).trans
        (hEq.measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (P'.l2Semigroup_ae_eq ht (hφn_mem n)))
    exact hL.trans ((hEq.semigroup_conj ht (hφn_meas n) ⟨n, fun y ↦ by
      dsimp only [φn]; split_ifs with h
      · exact h
      · simp⟩).symm.trans hR.symm)
  have hun_tend : Tendsto un atTop (𝓝 u) := by
    have hint : Tendsto (fun n : ℕ ↦ ∫ y, (φn n y - φ y) ^ 2 ∂μ') atTop (𝓝 0) := by
      have h0 : (∫ _ : M', (0 : ℝ) ∂μ') = 0 := by simp
      rw [← h0]; refine tendsto_integral_of_dominated_convergence (fun y ↦ 4 * φ y ^ 2)
        (fun n ↦ (((hφn_meas n).sub hφ_meas).pow_const 2).aestronglyMeasurable)
        (hφ_mem.integrable_sq.const_mul 4) (fun n ↦ Eventually.of_forall fun y ↦ by
          dsimp only [φn]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; split_ifs
          · rw [sub_self, zero_pow (by norm_num)]; positivity
          · rw [zero_sub, neg_sq]; linarith [sq_nonneg (φ y)])
        (Eventually.of_forall fun y ↦ let ⟨N, hN⟩ := exists_nat_ge |φ y|; tendsto_const_nhds.congr'
          (eventually_atTop.2 ⟨N, fun n hn ↦ by simp [φn, hN.trans (Nat.cast_le.2 hn)]⟩))
    have hnorm_sq (n : ℕ) : ‖un n - u‖ ^ 2 = ∫ y, (φn n y - φ y) ^ 2 ∂μ' := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (un n) u, (hφn_mem n).coeFn_toLp, hφ_ae] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, ← sq]
    simp_rw [← hnorm_sq] at hint
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by
      simpa only [comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hint)
  exact tendsto_nhds_unique
    ((((P.l2Semigroup t).continuous.comp U.continuous).continuousAt.tendsto.comp hun_tend).congr
      hun_conj)
    ((U.continuous.comp (P'.l2Semigroup t).continuous).continuousAt.tendsto.comp hun_tend)

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [I'.Boundaryless] [BorelSpace M'] in
/-- **Forward Corollary 4.11 (generator conjugacy):** if `Φ` is a diffusion-equivalence from `P`
to `P'`, then `P.generator (f ∘ Φ) = P'.generator f ∘ Φ` everywhere for all `f ∈ C^∞(M')`. -/
theorem generator_comp_diffeomorph_of_areDiffusionEquivalent {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (hEq : AreDiffusionEquivalent P P' Φ) {f : M' → ℝ} (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (x : M) :
    P.generator (f ∘ Φ) x = P'.generator f (Φ x) := by
  have hcpct {u : M' → ℝ} (hu : ContMDiff I' 𝓘(ℝ) ∞ u) (huc : HasCompactSupport u) (y : M) :
      P.generator (u ∘ Φ) y = P'.generator u (Φ y) := by
    let _ : Measure.IsOpenPosMeasure μ := P.smoothMeasure.isOpenPosMeasure
    let U : Lp ℝ 2 μ' →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ Φ hEq.measurePreserving
    have huΦ : ContMDiff I 𝓘(ℝ) ∞ (u ∘ Φ) := hu.comp (Φ.contMDiff (n := ∞))
    have hu_core := P'.cc_mem_core hu huc
    have huΦ_core := P.cc_mem_core huΦ (hasCompactSupport_comp_diffeomorph Φ huc)
    let v' : Lp ℝ 2 μ' := (P'.core_memLp hu_core).toLp u
    have hUv' : U v' = (P.core_memLp huΦ_core).toLp (u ∘ Φ) := by
      simpa only [U, Lp.compMeasurePreservingₗᵢ_apply] using
        Lp.toLp_compMeasurePreserving (P'.core_memLp hu_core) hEq.measurePreserving
    have hL : Tendsto (fun t : ℝ ↦ t⁻¹ • (P.l2Semigroup t (U v') - U v')) (𝓝[>] 0)
        (𝓝 (l2Generator P.l2Semigroup (U v'))) :=
      hUv' ▸ tendsto_l2Generator (P.core_inDomain huΦ_core)
    have hev : (fun t : ℝ ↦ t⁻¹ • (P.l2Semigroup t (U v') - U v')) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ U (t⁻¹ • (P'.l2Semigroup t v' - v')) :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        dsimp only; rw [map_smul, map_sub, l2Semigroup_conj_of_areDiffusionEquivalent hEq ht.le v']
    have hgen_eq := tendsto_nhds_unique (hL.congr' hev)
      (U.continuous.continuousAt.tendsto.comp (tendsto_l2Generator (P'.core_inDomain hu_core)))
    have hae1 : P.generator (u ∘ Φ) =ᵐ[μ] (l2Generator P.l2Semigroup (U v') : M → ℝ) :=
      hUv' ▸ (P.core_l2Generator_ae huΦ_core).symm
    have hae2 : (U (l2Generator P'.l2Semigroup v') : M → ℝ) =ᵐ[μ]
        fun z ↦ P'.generator u (Φ z) :=
      (Lp.coeFn_compMeasurePreserving _ hEq.measurePreserving).trans
        (hEq.measurePreserving.quasiMeasurePreserving.ae_eq_comp (P'.core_l2Generator_ae hu_core))
    exact congrFun (((P.generator_smooth huΦ).continuous.ae_eq_iff_eq μ
      ((P'.generator_smooth hu).continuous.comp Φ.continuous)).1 (hae1.trans (hgen_eq ▸ hae2))) y
  obtain ⟨χ, hχ_sm, hχ_cpct, _, V, hV_open, hVx, hχ_one⟩ :=
    exists_contMDiff_hasCompactSupport_eq_one_nhds I' (isCompact_singleton (x := Φ x))
  have hf_eq : χ * f =ᶠ[𝓝 (Φ x)] f := by
    filter_upwards [hV_open.mem_nhds (hVx (mem_singleton (Φ x)))] with z hz
    simp only [Pi.mul_apply, hχ_one z hz, one_mul]
  rw [← P.generator_local ((hχ_sm.mul hf).comp (Φ.contMDiff (n := ∞)))
      (hf.comp (Φ.contMDiff (n := ∞))) (hf_eq.comp_tendsto Φ.continuous.continuousAt),
    hcpct (hχ_sm.mul hf) hχ_cpct.mul_right x, P'.generator_local (hχ_sm.mul hf) hf hf_eq]

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [I'.Boundaryless] in
/-- **Forward Corollary 4.11 (conjugacy of `Γ_2`):** `iteratedCarreDuChamp C (f ∘ Φ) x =
iteratedCarreDuChamp C' f (Φ x)` for all `f ∈ C^∞(M')`. -/
theorem iteratedCarreDuChamp_comp_diffeomorph_of_areDiffusionEquivalent {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (hEq : AreDiffusionEquivalent P P' Φ) {f : M' → ℝ} (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (x : M) :
    iteratedCarreDuChamp C (f ∘ Φ) x = iteratedCarreDuChamp C' f (Φ x) := by
  rw [iteratedCarreDuChamp_apply, iteratedCarreDuChamp_apply,
    show C.gamma (f ∘ Φ) (f ∘ Φ) = C'.gamma f f ∘ Φ from
      funext fun y ↦ gamma_comp_diffeomorph_of_areDiffusionEquivalent C C' hEq hf hf y,
    show P.generator (f ∘ Φ) = P'.generator f ∘ Φ from
      funext fun y ↦ generator_comp_diffeomorph_of_areDiffusionEquivalent hEq hf y,
    generator_comp_diffeomorph_of_areDiffusionEquivalent hEq (C'.gamma_smooth hf hf) x,
    gamma_comp_diffeomorph_of_areDiffusionEquivalent C C' hEq hf (P'.generator_smooth hf) x]

omit [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [I'.Boundaryless] in
/-- **Forward Corollary 4.11 (conjugacy of polarized `Γ_2`):** `polarizedIteratedCarreDuChamp C
(f ∘ Φ) (g ∘ Φ) x = polarizedIteratedCarreDuChamp C' f g (Φ x)` for all `f, g ∈ C^∞(M')`. -/
theorem polarizedIteratedCarreDuChamp_comp_diffeomorph_of_areDiffusionEquivalent
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hEq : AreDiffusionEquivalent P P' Φ)
    {f g : M' → ℝ} (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (hg : ContMDiff I' 𝓘(ℝ) ∞ g) (x : M) :
    polarizedIteratedCarreDuChamp C (f ∘ Φ) (g ∘ Φ) x =
      polarizedIteratedCarreDuChamp C' f g (Φ x) := by
  have hadd : ContMDiff I' 𝓘(ℝ) ∞ (f + g) := hf.add hg
  have hsub : ContMDiff I' 𝓘(ℝ) ∞ (f - g) := hf.sub hg
  rw [polarizedIteratedCarreDuChamp_apply, polarizedIteratedCarreDuChamp_apply,
    show f ∘ Φ + g ∘ Φ = (f + g) ∘ Φ from rfl, show f ∘ Φ - g ∘ Φ = (f - g) ∘ Φ from rfl,
    iteratedCarreDuChamp_comp_diffeomorph_of_areDiffusionEquivalent C C' hEq hadd x,
    iteratedCarreDuChamp_comp_diffeomorph_of_areDiffusionEquivalent C C' hEq hsub x]

omit [SigmaCompactSpace M] in
/-- **Forward Corollary 4.11 (co-metric pullback):** `cometricAt C x` pulls back `cometricAt C'
(Φ x)` along `mfderiv I I' Φ x`. -/
theorem cometricAt_comp_diffeomorph_of_areDiffusionEquivalent {Φ : M ≃ₘ^∞⟮I, I'⟯ M'}
    (hEq : AreDiffusionEquivalent P P' Φ) (x : M) (α β : TangentSpace I' (Φ x) →L[ℝ] ℝ) :
    cometricAt C x (α.comp (mfderiv I I' Φ x)) (β.comp (mfderiv I I' Φ x)) =
      cometricAt C' (Φ x) α β := by
  obtain ⟨f, hf, _, _, hdf⟩ := exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I') (Φ x) α
  obtain ⟨g, hg, _, _, hdg⟩ := exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I') (Φ x) β
  have hcomp_d {u : M' → ℝ} {γ : TangentSpace I' (Φ x) →L[ℝ] ℝ}
      (hu : ContMDiff I' 𝓘(ℝ) ∞ u) (hdu : mvfderiv I' u (Φ x) = γ) :
      mvfderiv I (u ∘ Φ) x = γ.comp (mfderiv I I' Φ x) := ContinuousLinearMap.ext fun v ↦ by
    change mvfderiv I (u ∘ Φ) x v = γ (mfderiv I I' Φ x v)
    rw [mvfderiv, mfderiv_comp x (hu.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))]
    exact congrArg (fun L ↦ L (mfderiv I I' Φ x v)) hdu
  rw [cometricAt_apply_of_mvfderiv C (hf.comp (Φ.contMDiff (n := ∞)))
      (hg.comp (Φ.contMDiff (n := ∞))) (hcomp_d hf hdf) (hcomp_d hg hdg),
    gamma_comp_diffeomorph_of_areDiffusionEquivalent C C' hEq hf hg x,
    cometricAt_apply_of_mvfderiv C' hf hg hdf hdg]

omit [SigmaCompactSpace M] in
/-- **Forward Corollary 4.11 (`g = Φ^* g'`):** `mfderiv I I' Φ x` preserves `recoveredInner`. -/
theorem recoveredInner_mfderiv_of_areDiffusionEquivalent
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hEq : AreDiffusionEquivalent P P' Φ)
    (x : M) (v w : TangentSpace I x) :
    recoveredInner C' hpos' (Φ x) (mfderiv I I' Φ x v) (mfderiv I I' Φ x w) =
      recoveredInner C hpos x v w := by
  let L := Φ.mfderivToContinuousLinearEquiv (by simp) x
  have hL : (L : TangentSpace I x →L[ℝ] TangentSpace I' (Φ x)) = mfderiv I I' Φ x :=
    Φ.mfderivToContinuousLinearEquiv_coe (by simp)
  let β := (cometricDualEquiv C' hpos' (Φ x)).symm (L v)
  let α : TangentSpace I x →L[ℝ] ℝ := β.comp L.toContinuousLinearMap
  have hα : (cometricDualEquiv C hpos x).symm v = α := by
    refine sub_eq_zero.1 ((cometricAt_nondegenerate C hpos x).1 _ fun γ ↦ ?_)
    let γ' : TangentSpace I' (Φ x) →L[ℝ] ℝ := γ.comp L.symm.toContinuousLinearMap
    have hγ : γ = γ'.comp L.toContinuousLinearMap := ContinuousLinearMap.ext fun u ↦ by simp [γ']
    rw [map_sub, LinearMap.sub_apply, cometricAt_symm_cometricDualEquiv, hγ]; simp only [α, γ']
    rw [hL, cometricAt_comp_diffeomorph_of_areDiffusionEquivalent C C' hEq x β
      (γ.comp L.symm.toContinuousLinearMap), cometricAt_symm_cometricDualEquiv, ← hL]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, sub_self]
  rw [recoveredInner_eq_symm_apply C hpos x v w, hα, recoveredInner_eq_symm_apply C' hpos' (Φ x),
    ← hL]; simp only [α, β, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- The `RiemannianIsometry` between `WithMetric (recoveredMetric C hpos)` and
`WithMetric (recoveredMetric C' hpos')` induced by a diffusion-equivalence `Φ`. -/
def riemannianIsometryOfDiffusionEquiv (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hEq : AreDiffusionEquivalent P P' Φ) :
    RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')) where
  toDiffeomorph := (WithMetric.diffeomorph (recoveredMetric C hpos) ∞).trans
    (Φ.trans (WithMetric.diffeomorph (recoveredMetric C' hpos') ∞).symm)
  inner_mfderiv' x v w := by
    let ΦW := (WithMetric.diffeomorph (recoveredMetric C hpos) ∞).trans
      (Φ.trans (WithMetric.diffeomorph (recoveredMetric C' hpos') ∞).symm)
    have hcomp : (WithMetric.ofWithMetric : WithMetric (recoveredMetric C' hpos') → M') ∘ ΦW =
        Φ ∘ WithMetric.ofWithMetric := funext fun z ↦ by simp [ΦW]
    have hmf (u : TangentSpace I x) :
        mfderiv I' I' WithMetric.ofWithMetric (ΦW x) (mfderiv I I' ΦW x u) =
          mfderiv I I' Φ x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x u) := by
      have hL := DFunLike.congr_fun (mfderiv_comp x
        (WithMetric.hasMFDerivAt_ofWithMetric (ΦW x)).mdifferentiableAt
        (ΦW.mdifferentiable (by simp) x)) u
      change mfderiv I I' (WithMetric.ofWithMetric ∘ ΦW) x u = _ at hL
      rw [hcomp] at hL; exact hL.symm.trans (DFunLike.congr_fun (mfderiv_comp x
        (Φ.mdifferentiable (by simp) x.ofWithMetric)
        (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt) u)
    rw [WithMetric.inner_def, WithMetric.inner_def]
    change (recoveredMetric C' hpos').inner (ΦW x).ofWithMetric
        (mfderiv I' I' WithMetric.ofWithMetric (ΦW x) (mfderiv I I' ΦW x v))
        (mfderiv I' I' WithMetric.ofWithMetric (ΦW x) (mfderiv I I' ΦW x w)) = _
    rw [hmf v, hmf w, show (ΦW x).ofWithMetric = Φ x.ofWithMetric by simp [ΦW],
      recoveredMetric_inner, recoveredMetric_inner]
    exact recoveredInner_mfderiv_of_areDiffusionEquivalent C C' hpos hpos' hEq x.ofWithMetric _ _

omit [SigmaCompactSpace M] in
@[simp]
theorem riemannianIsometryOfDiffusionEquiv_apply
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hEq : AreDiffusionEquivalent P P' Φ)
    (x : WithMetric (recoveredMetric C hpos)) :
    riemannianIsometryOfDiffusionEquiv C C' hpos hpos' hEq x =
      WithMetric.toWithMetric (recoveredMetric C' hpos') (Φ x.ofWithMetric) := by
  rw [← RiemannianIsometry.coe_toDiffeomorph]; simp [riemannianIsometryOfDiffusionEquiv]

/-- Underlying smooth diffeomorphism `M ≃ₘ^∞⟮I, I'⟯ M'` extracted from a
`RiemannianIsometry` between recovered `WithMetric` manifolds. -/
def toManifoldDiffeomorph (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos'))) : M ≃ₘ^∞⟮I, I'⟯ M' :=
  (WithMetric.diffeomorph (recoveredMetric C hpos) ∞).symm.trans
    (ΦW.toDiffeomorph.trans (WithMetric.diffeomorph (recoveredMetric C' hpos') ∞))

omit [SigmaCompactSpace M] [BorelSpace M] [SigmaCompactSpace M'] [BorelSpace M'] in
@[simp]
theorem toManifoldDiffeomorph_apply (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos'))) (x : M) :
    toManifoldDiffeomorph C C' hpos hpos' ΦW x =
      (ΦW (WithMetric.toWithMetric (recoveredMetric C hpos) x)).ofWithMetric := by
  simp [toManifoldDiffeomorph]

omit [SigmaCompactSpace M] [BorelSpace M] [SigmaCompactSpace M'] [BorelSpace M'] in
@[simp]
theorem toManifoldDiffeomorph_symm_apply
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos'))) (y : M') :
    (toManifoldDiffeomorph C C' hpos hpos' ΦW).symm y =
      (ΦW.symm (WithMetric.toWithMetric (recoveredMetric C' hpos') y)).ofWithMetric := by
  let z := (ΦW.symm (WithMetric.toWithMetric (recoveredMetric C' hpos') y)).ofWithMetric
  have hz : toManifoldDiffeomorph C C' hpos hpos' ΦW z = y := by simp [z]
  exact (congrArg (toManifoldDiffeomorph C C' hpos hpos' ΦW).symm hz).symm.trans
    ((toManifoldDiffeomorph C C' hpos hpos' ΦW).symm_apply_apply z)

/-- **Converse Corollary 4.11 (density invariance):** a weighted Riemannian isometry preserves
`recoveredMeasureDensity`. -/
theorem recoveredMeasureDensity_comp_of_riemannianIsometry
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')))
    (hmp : MeasurePreserving (toManifoldDiffeomorph C C' hpos hpos' ΦW) μ μ') (x : M) :
    recoveredMeasureDensity C' hpos' (toManifoldDiffeomorph C C' hpos hpos' ΦW x) =
      recoveredMeasureDensity C hpos x := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) :=
    ⟨(recoveredMetric C' hpos').toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E' (fun y : M' ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  let Φ := toManifoldDiffeomorph C C' hpos hpos' ΦW
  let Φ_raw := riemannianIsometry_of_withMetricIsometry ΦW
  have hcoe : (Φ_raw : M → M') = Φ := funext fun z ↦ by
    simp [Φ_raw, Φ, riemannianIsometry_of_withMetricIsometry_apply]
  have hmp_vol : MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume I' M') := by
    simpa only [hcoe] using riemannianIsometry_measurePreserving_riemannianVolume Φ_raw
  let ρ' : M' → ℝ := fun y ↦ recoveredMeasureDensity C hpos (Φ.symm y)
  have hρ'_cont : Continuous ρ' :=
    (contMDiff_recoveredMeasureDensity C hpos).continuous.comp Φ.symm.continuous
  have hμ'_eq : μ' = (riemannianVolume I' M').withDensity (fun y ↦ ENNReal.ofReal (ρ' y)) := by
    ext s hs; have hpre : μ (Φ ⁻¹' s) = μ' s := hmp.measure_preimage hs.nullMeasurableSet
    rw [← hpre, measure_eq_withDensity_recoveredMeasureDensity C hpos,
      withDensity_apply _ (hs.preimage Φ.continuous.measurable), withDensity_apply _ hs,
      ← hmp_vol.map_eq, setLIntegral_map (f := fun y ↦ ENNReal.ofReal (ρ' y)) hs
        (ENNReal.continuous_ofReal.comp hρ'_cont).measurable Φ.continuous.measurable]
    exact setLIntegral_congr_fun (hs.preimage Φ.continuous.measurable) fun z _ ↦ by
      simp only [ρ', Φ.symm_apply_apply]
  have hpt := eq_recoveredMeasureDensity_of_withDensity_eq C' hpos' hρ'_cont
    (fun y ↦ (recoveredMeasureDensity_pos C hpos (Φ.symm y)).le) hμ'_eq (Φ x)
  dsimp only [ρ'] at hpt; rw [Φ.symm_apply_apply] at hpt; exact hpt.symm

/-- **Corollary 4.11 (`\label{cor:4.11}`, forward):** a diffusion-equivalence `Φ` yields a global
isometry `ΦW` preserving `μ`, volume, density `ρ`, connection, curvature, Ricci, and Bakry–Émery. -/
theorem riemannianIsometry_of_areDiffusionEquivalent
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hEq : AreDiffusionEquivalent P P' Φ) :
    let _ : T2Space (WithMetric (recoveredMetric C hpos)) :=
      (WithMetric.homeomorph _).symm.t2Space
    let _ : T2Space (WithMetric (recoveredMetric C' hpos')) :=
      (WithMetric.homeomorph _).symm.t2Space
    let _ : ContMDiffCovariantDerivative (recoveredConnection C hpos) ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C hpos
    let _ : ContMDiffCovariantDerivative (recoveredConnection C' hpos') ∞ :=
      contMDiffCovariantDerivative_recoveredConnection C' hpos'
    let ΦW := riemannianIsometryOfDiffusionEquiv C C' hpos hpos' hEq
    (∀ x, ΦW x = WithMetric.toWithMetric (recoveredMetric C' hpos') (Φ x.ofWithMetric)) ∧
    MeasurePreserving Φ μ μ' ∧ MeasurePreserving ΦW
      (riemannianVolume I (WithMetric (recoveredMetric C hpos)))
      (riemannianVolume I' (WithMetric (recoveredMetric C' hpos'))) ∧
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) :=
        ⟨(recoveredMetric C' hpos').toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E' (fun y : M' ↦ TangentSpace I' y) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
      MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume I' M')) ∧
    (∀ x : M, recoveredMeasureDensity C' hpos' (Φ x) = recoveredMeasureDensity C hpos x) ∧
    (∀ x {Y : Π y : M', TangentSpace I' y},
      MDifferentiableAt I' I'.tangent (T% Y) (Φ x) → ∀ v : TangentSpace I x,
        mfderiv I I' Φ x (recoveredConnection C hpos (VectorField.mpullback I I' Φ Y) x v) =
          recoveredConnection C' hpos' Y (Φ x) (mfderiv I I' Φ x v)) ∧
    (∀ x (u v w : TangentSpace I x),
      mfderiv I I' Φ x ((recoveredConnection C hpos).curvatureTensor x u v w) =
        (recoveredConnection C' hpos').curvatureTensor (Φ x)
          (mfderiv I I' Φ x u) (mfderiv I I' Φ x v) (mfderiv I I' Φ x w)) ∧
    (∀ x (u v : TangentSpace I x),
      (recoveredConnection C' hpos').ricciTensor (Φ x)
          (mfderiv I I' Φ x u) (mfderiv I I' Φ x v) =
        (recoveredConnection C hpos).ricciTensor x u v) ∧
    (∀ (x : WithMetric (recoveredMetric C hpos)) (u v : TangentSpace I x),
      bakryEmeryRicci I' (fun y ↦ -Real.log (recoveredMeasureDensity C' hpos' y.ofWithMetric))
          (ΦW x) (mfderiv I I' ΦW x u) (mfderiv I I' ΦW x v) =
        bakryEmeryRicci I (fun z ↦ -Real.log (recoveredMeasureDensity C hpos z.ofWithMetric))
          x u v) := by
  intro _ _ _ _ ΦW
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle (recoveredMetric C hpos)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) :=
    ⟨(recoveredMetric C' hpos').toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I' ∞ E' (fun y : M' ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle (recoveredMetric C' hpos')
  let _ : IsContinuousRiemannianBundle E' (fun y : M' ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  let Φ_raw := riemannianIsometry_of_withMetricIsometry ΦW
  have hΦ_raw_eq : (Φ_raw : M → M') = Φ := funext fun x ↦ by
    simp [Φ_raw, ΦW, riemannianIsometry_of_withMetricIsometry_apply]
  have hΦ_eq : toManifoldDiffeomorph C C' hpos hpos' ΦW = Φ := Diffeomorph.ext fun x ↦ by simp [ΦW]
  have hdens (x : M) : recoveredMeasureDensity C' hpos' (Φ x) = recoveredMeasureDensity C hpos x :=
    hΦ_eq ▸ recoveredMeasureDensity_comp_of_riemannianIsometry C C' hpos hpos'
      ΦW (hΦ_eq.symm ▸ hEq.measurePreserving) x
  refine ⟨riemannianIsometryOfDiffusionEquiv_apply C C' hpos hpos' hEq, hEq.measurePreserving,
    riemannianIsometry_measurePreserving_riemannianVolume ΦW,
    by simpa only [hΦ_raw_eq] using riemannianIsometry_measurePreserving_riemannianVolume Φ_raw,
    hdens, fun x Y hY v ↦ ?_, fun x u v w ↦ ?_, fun x u v ↦ ?_, fun x u v ↦ ?_⟩
  · have hpull : VectorField.mpullback I I' Φ_raw Y = VectorField.mpullback I I' Φ Y := by
      ext z; dsimp [VectorField.mpullback]; rw [hΦ_raw_eq]
    have hres := Φ_raw.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
      (by rwa [hΦ_raw_eq]) v
    simp_rw [recoveredConnection_def]; rwa [hpull, hΦ_raw_eq] at hres
  · have hres := Φ_raw.isLocalRiemannianIsometry.mfderiv_curvatureTensor x u v w
    simp_rw [recoveredConnection_def]; rwa [hΦ_raw_eq] at hres
  · have hres := Φ_raw.isLocalRiemannianIsometry.ricciTensor_mfderiv x u v
    simp_rw [recoveredConnection_def]; rwa [hΦ_raw_eq] at hres
  · have hlog_sm : ContMDiff I' 𝓘(ℝ) ∞
        (fun z : M' ↦ -Real.log (recoveredMeasureDensity C' hpos' z)) := fun z ↦
      ((Real.contDiffAt_log.2 (recoveredMeasureDensity_pos C' hpos' z).ne').comp_contMDiffAt
        (contMDiff_recoveredMeasureDensity C' hpos' z)).neg
    have hpot_sm : ContMDiff I' 𝓘(ℝ) 2 (fun y : WithMetric (recoveredMetric C' hpos') ↦
          -Real.log (recoveredMeasureDensity C' hpos' y.ofWithMetric)) :=
      (hlog_sm.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)
    have hpot_comp : (fun y : WithMetric (recoveredMetric C' hpos') ↦
          -Real.log (recoveredMeasureDensity C' hpos' y.ofWithMetric)) ∘ ΦW =
        fun z ↦ -Real.log (recoveredMeasureDensity C hpos z.ofWithMetric) :=
      funext fun z ↦ by simp only [comp_apply, ΦW, riemannianIsometryOfDiffusionEquiv_apply,
        WithMetric.ofWithMetric_toWithMetric, hdens]
    rw [bakryEmeryRicci_apply, bakryEmeryRicci_apply,
      ΦW.isLocalRiemannianIsometry.ricciTensor_mfderiv x u v,
      ← ΦW.isLocalRiemannianIsometry.hessian_comp (hpot_sm (ΦW x)) u v, hpot_comp]

/-- **Converse Corollary 4.11 (generator conjugacy):** a weighted Riemannian isometry conjugates
the smooth generators `P.generator (f ∘ Φ) x = P'.generator f (Φ x)` for `f ∈ C^∞(M')`. -/
theorem generator_comp_of_riemannianIsometry
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')))
    (hmp : MeasurePreserving (toManifoldDiffeomorph C C' hpos hpos' ΦW) μ μ')
    {f : M' → ℝ} (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (x : M) :
    P.generator (f ∘ toManifoldDiffeomorph C C' hpos hpos' ΦW) x =
      P'.generator f (toManifoldDiffeomorph C C' hpos hpos' ΦW x) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(recoveredMetric C hpos).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContMDiffRiemannianBundle (recoveredMetric C hpos)
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I' y) :=
    ⟨(recoveredMetric C' hpos').toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I' ∞ E' (fun y : M' ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle (recoveredMetric C' hpos')
  let Φ := toManifoldDiffeomorph C C' hpos hpos' ΦW
  let Φ_raw := riemannianIsometry_of_withMetricIsometry ΦW
  have hΦ_eq : ∀ z, Φ_raw z = Φ z := fun z ↦ by
    simp [Φ_raw, Φ, riemannianIsometry_of_withMetricIsometry_apply]
  have hΦ_fun : (Φ_raw : M → M') = Φ := funext hΦ_eq
  have hlog_sm : ContMDiff I' 𝓘(ℝ) ∞
      (fun y : M' ↦ Real.log (recoveredMeasureDensity C' hpos' y)) := fun y ↦
    (Real.contDiffAt_log.2 (recoveredMeasureDensity_pos C' hpos' y).ne').comp_contMDiffAt
      (contMDiff_recoveredMeasureDensity C' hpos' y)
  have hlog_comp : (fun y : M' ↦ Real.log (recoveredMeasureDensity C' hpos' y)) ∘ Φ_raw =
      fun z : M ↦ Real.log (recoveredMeasureDensity C hpos z) := funext fun z ↦ by
    simp only [comp_apply, hΦ_eq z, Φ,
      recoveredMeasureDensity_comp_of_riemannianIsometry C C' hpos hpos' ΦW hmp z]
  have hgrad_log : mfderiv I I' Φ_raw x (mgradient I
        (fun z ↦ Real.log (recoveredMeasureDensity C hpos z)) x) =
      mgradient I' (fun y ↦ Real.log (recoveredMeasureDensity C' hpos' y)) (Φ_raw x) := by
    rw [← hlog_comp]; exact riemannianIsometry_mpullback_mgradient_comp Φ_raw
      ((hlog_sm (Φ_raw x)).mdifferentiableAt (by simp))
  rw [generator_eq_laplaceBeltrami_add_inner_log_density C hpos (hf.comp (Φ.contMDiff (n := ∞))) x,
    generator_eq_laplaceBeltrami_add_inner_log_density C' hpos' hf (Φ x), ← hΦ_fun,
    riemannianIsometry_laplaceBeltrami_comp Φ_raw ((hf (Φ_raw x)).of_le (by simp)),
    ← Φ_raw.inner_mfderiv x, hgrad_log,
    riemannianIsometry_mpullback_mgradient_comp Φ_raw ((hf (Φ_raw x)).mdifferentiableAt (by simp))]

/-- **Converse Corollary 4.11 (`L^2` semigroup conjugacy):** under core pullback invariance
`∀ f ∈ P'.core, f ∘ Φ ∈ P.core`, a weighted Riemannian isometry conjugates `l2Semigroup`. -/
theorem l2Semigroup_conj_of_riemannianIsometry
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')))
    (hmp : MeasurePreserving (toManifoldDiffeomorph C C' hpos hpos' ΦW) μ μ')
    (hcore : ∀ {f : M' → ℝ}, f ∈ P'.core → f ∘ toManifoldDiffeomorph C C' hpos hpos' ΦW ∈ P.core)
    {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 μ') :
    P.l2Semigroup t
        (Lp.compMeasurePreservingₗᵢ ℝ (toManifoldDiffeomorph C C' hpos hpos' ΦW) hmp u) =
      Lp.compMeasurePreservingₗᵢ ℝ (toManifoldDiffeomorph C C' hpos hpos' ΦW) hmp
        (P'.l2Semigroup t u) := by
  let Φ := toManifoldDiffeomorph C C' hpos hpos' ΦW; have hmp' : MeasurePreserving Φ μ μ' := hmp
  have hmp_symm := measurePreserving_diffeomorph_symm Φ hmp'
  have hΦ_inv : (Φ : M → M') ∘ Φ.symm =ᵐ[μ'] id := EventuallyEq.of_eq (funext Φ.apply_symm_apply)
  let U : Lp ℝ 2 μ' ≃ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢEquiv ℝ hmp' hmp_symm hΦ_inv
  let T : ℝ → Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ' := fun s ↦
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((P.l2Semigroup s).comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  let D : Set (Lp ℝ 2 μ') := range fun f : P'.core ↦ (P'.core_memLp f.2).toLp f.1
  have hT_gen : ∀ {v : Lp ℝ 2 μ'}, v ∈ D →
      Tendsto (fun s : ℝ ↦ s⁻¹ • (T s v - v)) (𝓝[>] 0) (𝓝 (l2Generator P'.l2Semigroup v)) := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩; let v' : Lp ℝ 2 μ' := (P'.core_memLp hf).toLp f
    have hUv' : U v' = (P.core_memLp (hcore hf)).toLp (f ∘ Φ) := by
      dsimp only [U, v']; rw [Lp.compMeasurePreservingₗᵢEquiv_apply]
      exact Lp.toLp_compMeasurePreserving (P'.core_memLp hf) hmp'
    have hlim_P : Tendsto (fun s : ℝ ↦ s⁻¹ • (P.l2Semigroup s (U v') - U v')) (𝓝[>] 0)
        (𝓝 (l2Generator P.l2Semigroup (U v'))) :=
      hUv' ▸ tendsto_l2Generator (P.core_inDomain (hcore hf))
    have hgen_match : l2Generator P.l2Semigroup (U v') = U (l2Generator P'.l2Semigroup v') := by
      apply Lp.ext
      have hae1 : (l2Generator P.l2Semigroup (U v') : M → ℝ) =ᵐ[μ] P.generator (f ∘ Φ) :=
        hUv' ▸ P.core_l2Generator_ae (hcore hf)
      have hae2 : (U (l2Generator P'.l2Semigroup v') : M → ℝ) =ᵐ[μ]
          fun x ↦ P'.generator f (Φ x) :=
        (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp' hmp_symm hΦ_inv _).trans
          (hmp'.quasiMeasurePreserving.ae_eq_comp (P'.core_l2Generator_ae hf))
      exact hae1.trans ((funext fun x ↦ generator_comp_of_riemannianIsometry C C' hpos hpos'
        ΦW hmp (P'.core_smooth hf) x).symm ▸ hae2.symm)
    have hlim_U := U.symm.continuous.continuousAt.tendsto.comp hlim_P
    rw [comp_def, hgen_match, LinearIsometryEquiv.symm_apply_apply] at hlim_U
    exact hlim_U.congr fun s ↦ by
      change U.symm (s⁻¹ • (P.l2Semigroup s (U v') - U v')) = s⁻¹ • (T s v' - v')
      rw [map_smul, map_sub, LinearIsometryEquiv.symm_apply_apply]; rfl
  have hTS := l2Semigroup_eq_of_generator_eq_on_dense T P'.l2Semigroup
    (by ext1 v; simp [T, P.l2Semigroup_zero])
    (fun a b ha hb ↦ by ext1 v; simp [T, P.l2Semigroup_add ha hb])
    (fun v ↦ by
      simpa only [T, comp_def, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.symm_apply_apply] using
        U.symm.continuous.continuousAt.tendsto.comp (P.l2Semigroup_tendsto_zero (U v)))
    P'.l2Semigroup_zero P'.l2Semigroup_add P'.l2Semigroup_tendsto_zero P'.core_dense_l2
    (fun s hs {v} ⟨⟨f, hf⟩, hfv⟩ ↦ hfv ▸ ⟨⟨P'.semigroup s f, P'.core_semigroup hs hf⟩, Lp.ext
      ((P'.core_memLp (P'.core_semigroup hs hf)).coeFn_toLp.trans
        (P'.l2Semigroup_ae_eq hs (P'.core_memLp hf)).symm)⟩)
    (l2Generator P'.l2Semigroup) hT_gen
    (fun {v} ⟨⟨f, hf⟩, hfv⟩ ↦ hfv ▸ tendsto_l2Generator (P'.core_inDomain hf)) ht
  have hres := congrArg U (DFunLike.congr_fun hTS u)
  simp only [T, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply] at hres
  simpa only [U, Lp.compMeasurePreservingₗᵢEquiv_apply, Lp.compMeasurePreservingₗᵢ_apply] using hres

/-- **Converse Corollary 4.11 (`MemLp` pointwise conjugacy):** under core pullback invariance,
`(fun x ↦ P'.semigroup t f (Φ x)) =ᵐ[μ] P.semigroup t (f ∘ Φ)` for every `f ∈ L^2(μ')`. -/
theorem semigroup_conj_of_memLp_of_riemannianIsometry
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')))
    (hmp : MeasurePreserving (toManifoldDiffeomorph C C' hpos hpos' ΦW) μ μ')
    (hcore : ∀ {f : M' → ℝ}, f ∈ P'.core → f ∘ toManifoldDiffeomorph C C' hpos hpos' ΦW ∈ P.core)
    {t : ℝ} (ht : 0 ≤ t) {f : M' → ℝ} (hf : MemLp f 2 μ') :
    (fun x ↦ P'.semigroup t f (toManifoldDiffeomorph C C' hpos hpos' ΦW x)) =ᵐ[μ]
      P.semigroup t (f ∘ toManifoldDiffeomorph C C' hpos hpos' ΦW) := by
  let Φ := toManifoldDiffeomorph C C' hpos hpos' ΦW; have hmp' : MeasurePreserving Φ μ μ' := hmp
  have hU : Lp.compMeasurePreservingₗᵢ ℝ Φ hmp' (hf.toLp f) =
      (hf.comp_measurePreserving hmp').toLp (f ∘ Φ) := by
    simpa only [Lp.compMeasurePreservingₗᵢ_apply] using Lp.toLp_compMeasurePreserving hf hmp'
  have hconj := l2Semigroup_conj_of_riemannianIsometry C C' hpos hpos' ΦW hmp hcore ht (hf.toLp f)
  have h1 : (P.l2Semigroup t (Lp.compMeasurePreservingₗᵢ ℝ Φ hmp' (hf.toLp f)) : M → ℝ) =ᵐ[μ]
      P.semigroup t (f ∘ Φ) := hU ▸ P.l2Semigroup_ae_eq ht (hf.comp_measurePreserving hmp')
  have h2 : (Lp.compMeasurePreservingₗᵢ ℝ Φ hmp' (P'.l2Semigroup t (hf.toLp f)) : M → ℝ) =ᵐ[μ]
      fun x ↦ P'.semigroup t f (Φ x) :=
    (Lp.coeFn_compMeasurePreserving _ hmp').trans
      (hmp'.quasiMeasurePreserving.ae_eq_comp (P'.l2Semigroup_ae_eq ht hf))
  exact h2.symm.trans (hconj ▸ h1)

/-- **Corollary 4.11 (`\label{cor:4.11}`, converse under `[IsFiniteMeasure μ]`):** if `Φ` is a
weighted Riemannian isometry preserving `μ` and `P'.core`, then `AreDiffusionEquivalent P P' Φ`. -/
theorem areDiffusionEquivalent_of_riemannianIsometry_of_isFiniteMeasure [IsFiniteMeasure μ]
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')))
    (hmp : MeasurePreserving (toManifoldDiffeomorph C C' hpos hpos' ΦW) μ μ')
    (hcore : ∀ {f : M' → ℝ}, f ∈ P'.core → f ∘ toManifoldDiffeomorph C C' hpos hpos' ΦW ∈ P.core) :
    AreDiffusionEquivalent P P' (toManifoldDiffeomorph C C' hpos hpos' ΦW) := by
  have _ : IsFiniteMeasure μ' := hmp.map_eq ▸ Measure.isFiniteMeasure_map μ _
  exact ⟨hmp, fun t ht f hf ⟨B, hB⟩ ↦
    semigroup_conj_of_memLp_of_riemannianIsometry C C' hpos hpos' ΦW hmp hcore ht
      (MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB))⟩

/-- **Corollary 4.11 (`\label{cor:4.11}`, compact unconditional converse):** on `[CompactSpace M]`,
`[IsFiniteMeasure μ]` and core invariance hold automatically, yielding diffusion-equivalence. -/
theorem areDiffusionEquivalent_of_riemannianIsometry_of_compactSpace [CompactSpace M]
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C')
    (ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
      (WithMetric (recoveredMetric C' hpos')))
    (hmp : MeasurePreserving (toManifoldDiffeomorph C C' hpos hpos' ΦW) μ μ') :
    AreDiffusionEquivalent P P' (toManifoldDiffeomorph C C' hpos hpos' ΦW) := by
  let _ : IsLocallyFiniteMeasure μ := P.smoothMeasure.isLocallyFiniteMeasure
  have _ : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  exact areDiffusionEquivalent_of_riemannianIsometry_of_isFiniteMeasure C C' hpos hpos' ΦW hmp
    fun {f} hf ↦ P.cc_mem_core
      ((P'.core_smooth hf).comp ((toManifoldDiffeomorph C C' hpos hpos' ΦW).contMDiff (n := ∞)))
      (HasCompactSupport.of_support_subset_isCompact isCompact_univ (subset_univ _))

/-- **Full equivalence form of Corollary 4.11 on compact manifolds:** `Φ` is a
diffusion-equivalence iff `Φ` preserves `μ` and lifts to a recovered `RiemannianIsometry`. -/
theorem areDiffusionEquivalent_iff_riemannianIsometry_of_compactSpace [CompactSpace M]
    (hpos : HasPosDefCometric C) (hpos' : HasPosDefCometric C') (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    AreDiffusionEquivalent P P' Φ ↔ MeasurePreserving Φ μ μ' ∧
      ∃ ΦW : RiemannianIsometry I I' (WithMetric (recoveredMetric C hpos))
          (WithMetric (recoveredMetric C' hpos')),
        ∀ x : M, (ΦW (WithMetric.toWithMetric (recoveredMetric C hpos) x)).ofWithMetric = Φ x := by
  constructor
  · exact fun hEq ↦ ⟨hEq.measurePreserving, riemannianIsometryOfDiffusionEquiv C C' hpos hpos' hEq,
      fun x ↦ by simp⟩
  · rintro ⟨hmp, ΦW, hΦW⟩
    have hΦ_eq : toManifoldDiffeomorph C C' hpos hpos' ΦW = Φ :=
      Diffeomorph.ext fun x ↦ (toManifoldDiffeomorph_apply C C' hpos hpos' ΦW x).trans (hΦW x)
    simpa only [hΦ_eq] using
      areDiffusionEquivalent_of_riemannianIsometry_of_compactSpace C C' hpos hpos' ΦW
        (hΦ_eq.symm ▸ hmp)

end ForwardAndConverse

end Corollary411

end Papers.arxiv_2601_17166

end
