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

public import Papers.arxiv_2611_13588.AposterioriOswaldBounds

import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# DG Norm Components and Conforming Finite Element Bridge

Helper lemmas connecting conforming scalar finite element functions, broken dG functions,
broken-`H¹` energy norms, and patch facet multiplicities for `arXiv:2611.13588` Section 4,
proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalTestDefAPI

variable {d : ℕ}

/-- Unfolding lemma for `cellDiam`. -/
lemma cellDiam_def (T : MeshSimplex[d]) :
    cellDiam T = Metric.diam T.closedInterior := rfl

private lemma faceDiam_def' (F : MeshSimplex[d] × Fin (d + 1)) :
    faceDiam F = Metric.diam (simplexFace F.1 F.2) := rfl

/-- Unfolding lemma for `alpha1Cell`. -/
lemma alpha1Cell_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha1Cell data T =
      min (cellDiam T / Real.sqrt (data.kMinCell T)) (1 / Real.sqrt data.μ) := rfl

/-- Unfolding lemma for `alpha3Cell`. -/
lemma alpha3Cell_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha3Cell data T =
      min (Real.sqrt (cellDiam T / data.kMinCell T))
        (1 / Real.sqrt (Real.sqrt (data.μ * data.kMinCell T))) := rfl

/-- Unfolding lemma for `brokenContBilinear`. -/
lemma brokenContBilinear_def' {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (u v : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh u v = ∑ T ∈ mesh.attach,
      ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (u.cell T) x * TauCeti.W1p.value (v.cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x),
          TauCeti.W1p.gradient (v.cell T) x⟫ := rfl

/-- Unfolding lemma for `brokenEnergyNormSq`. -/
lemma brokenEnergyNormSq_def' {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) :
    brokenEnergyNormSq data hmesh v = brokenContBilinear data hmesh v v := rfl

/-- Unfolding lemma for `dgEnergyNormSq`. -/
lemma dgEnergyNormSq_def' [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (Γ_D' : Finset (MeshSimplex[d] × Fin (d + 1))) (v : BrokenH1Fun hmesh) :
    dgEnergyNormSq data hmesh Γ_D' v = brokenEnergyNormSq data hmesh v +
      (∑ F ∈ orientedInteriorFacets hmesh,
        (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
          (v.facetJump F x) ^ 2 ∂μHE[d - 1]) +
      ∑ F ∈ Γ_D', (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := rfl

/-- Evaluation of `BrokenH1Fun.facetJump` on an interior facet. -/
lemma facetJump_interior [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} (u : BrokenH1Fun hmesh)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh) (x : Euc[d]) :
    u.facetJump F x = u.facetTrace ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ F.2 x -
      u.facetTrace ⟨(hmesh.interiorPartner F).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (hmesh.interiorPartner F).2 x := by
  classical
  change (if h : F ∈ interiorMeshFacets Ω mesh then _ else _) = _
  rw [dite_eq_left hF]

/-- Evaluation of `BrokenH1Fun.facetJump` on a boundary facet. -/
lemma facetJump_boundary [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} (u : BrokenH1Fun hmesh)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∉ interiorMeshFacets Ω mesh)
    (hFb : F ∈ boundaryMeshFacets Ω mesh) (x : Euc[d]) :
    u.facetJump F x = u.facetTrace ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.2 x := by
  classical
  change (if h : F ∈ interiorMeshFacets Ω mesh then _ else _) = _
  rw [dite_eq_right hF, dite_eq_left hFb]

end LocalTestDefAPI

section OswaldDGScaledComponents

/-- The cell polynomial of `conformingToBrokenDG` coincides with `localPolyRep`. -/
lemma scalarFE_cellPoly_eq {d k : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (w : ConformingScalarFE hmesh k) (T : {S // S ∈ mesh}) :
    ((BrokenDGSpace.conformingToBrokenDG hmesh k w).cellPoly T : Euc[d] → ℝ) =
      (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) := rfl

/-- A conforming scalar FE function agrees with its `localPolyRep` on `T.closedInterior`. -/
lemma scalarFE_eqOn_closedInterior {d k : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (w : ConformingScalarFE hmesh k) (T : {S // S ∈ mesh}) :
    EqOn (w : Euc[d] → ℝ) (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ)
      T.1.closedInterior :=
  fun _ hx ↦ eqOn_localPolyRep T.2 w.toSubmoduleLM hx

private lemma scalarFE_grad_ae_eq {d k : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (w : ConformingScalarFE hmesh k) (T : {S // S ∈ mesh}) :
    (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (interior T.1.closedInterior)]
      gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) := by
  have h1 : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (interior T.1.closedInterior)]
      TauCeti.W1p.gradient (scalarFEToW1p hmesh w) := by
    rw [w1pToBrokenH1_cell, ← coe_simplexOpen T.1]
    exact TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh T.2) _
  have h2 : (TauCeti.W1p.gradient (scalarFEToW1p hmesh w) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      piecewiseGrad w.toSubmoduleLM := by
    have hgrad := gradient_scalarFEToW1p_ae hmesh w
    have hsub : interior T.1.closedInterior ⊆ Ω := hmesh.interior_subset T.2
    exact hgrad.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [h1, h2, ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx2 hxm
  rw [hx1, hx2]
  exact hmesh.piecewiseGrad_eq_of_mem_interior T.2 _ hxm

private lemma scalarFE_val_ae_eq {d k : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (w : ConformingScalarFE hmesh k) (T : {S // S ∈ mesh}) :
    (TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) :
      Euc[d] → ℝ) =ᵐ[volume.restrict (interior T.1.closedInterior)]
      (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) := by
  have h1 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) :
      Euc[d] → ℝ) =ᵐ[volume.restrict (interior T.1.closedInterior)]
      TauCeti.W1p.value (scalarFEToW1p hmesh w) := by
    rw [w1pToBrokenH1_cell, ← coe_simplexOpen T.1]
    exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) _
  have h2 : (TauCeti.W1p.value (scalarFEToW1p hmesh w) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)] (w : Euc[d] → ℝ) :=
    (value_scalarFEToW1p_ae hmesh w).filter_mono
      (ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl))
  filter_upwards [h1, h2, ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx2 hxm
  rw [hx1, hx2]
  exact scalarFE_eqOn_closedInterior w T (interior_subset hxm)

/-- Embedding a conforming scalar FE function via `conformingToBrokenDG` then
`brokenDGToBrokenH1` matches `w1pToBrokenH1 ∘ scalarFEToW1p`. -/
lemma brokenDGToBrokenH1_conformingToBrokenDG {d k : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (w : ConformingScalarFE hmesh k) :
    brokenDGToBrokenH1 hmesh k (BrokenDGSpace.conformingToBrokenDG hmesh k w) =
      w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w) := by
  refine BrokenH1Fun.ext (funext fun T ↦ TauCeti.W1p.ext (Lp.ext ?_) (Lp.ext ?_))
  · have hdg := value_brokenDGToBrokenH1_ae (BrokenDGSpace.conformingToBrokenDG hmesh k w) T
    have hw := scalarFE_val_ae_eq w T
    rw [← coe_simplexOpen T.1] at hw
    filter_upwards [hdg, hw] with x h1 h2
    rw [h1, h2, scalarFE_cellPoly_eq]
  · have hdg := gradient_brokenDGToBrokenH1_ae (BrokenDGSpace.conformingToBrokenDG hmesh k w) T
    have hw := scalarFE_grad_ae_eq w T
    rw [← coe_simplexOpen T.1] at hw
    filter_upwards [hdg, hw] with x h1 h2
    rw [h1, h2, BrokenDGSpace.cellGrad_def, scalarFE_cellPoly_eq]

/-- Upper bound on the broken energy norm squared of a conforming scalar FE function in terms of
`μ` and `kMax`. -/
lemma brokenEnergyNormSq_scalarFE_le {d k : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w : ConformingScalarFE hmesh k) :
    brokenEnergyNormSq data hmesh (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)) ≤
      data.μ * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w : Euc[d] → ℝ) x ^ 2) +
        data.kMax hmesh * ∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior,
            ‖gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2 := by
  rw [brokenEnergyNormSq_def', brokenContBilinear_def']
  calc ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient
              ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x⟫
      ≤ ∑ T ∈ mesh.attach,
          (data.μ * (∫ x in T.1.closedInterior, (w : Euc[d] → ℝ) x ^ 2) +
            data.kMax hmesh * ∫ x in T.1.closedInterior,
              ‖gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        have hv := scalarFE_val_ae_eq w T
        have hg := scalarFE_grad_ae_eq w T
        have heq : ∫ x in interior T.1.closedInterior,
              data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x *
                TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x) +
              ⟪data.cellK T.1 (TauCeti.W1p.gradient
                  ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x),
                TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x⟫ =
            ∫ x in T.1.closedInterior,
              data.μ * (w : Euc[d] → ℝ) x ^ 2 +
                ⟪data.cellK T.1 (gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x),
                  gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x⟫ := by
          calc ∫ x in interior T.1.closedInterior,
                data.μ * (TauCeti.W1p.value
                    ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x *
                  TauCeti.W1p.value ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x) +
                ⟪data.cellK T.1 (TauCeti.W1p.gradient
                    ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x),
                  TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w)).cell T) x⟫
              = ∫ x in interior T.1.closedInterior,
                  data.μ * (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x ^ 2 +
                    ⟪data.cellK T.1 (gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x),
                      gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x⟫ := by
                refine integral_congr_ae ?_
                filter_upwards [hv, hg] with x hxv hxg
                rw [hxv, hxg]; ring
            _ = ∫ x in T.1.closedInterior,
                  data.μ * (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x ^ 2 +
                    ⟪data.cellK T.1 (gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x),
                      gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x⟫ :=
                setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
            _ = ∫ x in T.1.closedInterior,
                  data.μ * (w : Euc[d] → ℝ) x ^ 2 +
                    ⟪data.cellK T.1 (gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x),
                      gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x⟫ := by
                refine setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet
                  fun x hx ↦ ?_
                rw [scalarFE_eqOn_closedInterior w T hx]
        have hcont_g : Continuous
            (fun x ↦ gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x) :=
          (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (localPolyRep T.2 w.toSubmoduleLM).2).2
        have hmu_on : IntegrableOn (fun x ↦ data.μ * (w : Euc[d] → ℝ) x ^ 2)
            T.1.closedInterior :=
          ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
            (continuousOn_const.mul ((w.continuousOn_closure.mono
              (hmesh.closedInterior_subset_closure T.2)).pow 2))
        have hkmax_on : IntegrableOn
            (fun x ↦ data.kMax hmesh *
              ‖gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2)
            T.1.closedInterior :=
          ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
            (continuous_const.mul (hcont_g.norm.pow 2)).continuousOn
        have hk_on : IntegrableOn
            (fun x ↦ ⟪data.cellK T.1 (gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x),
              gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x⟫)
            T.1.closedInterior :=
          ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
            (((data.cellK T.1).continuous.comp hcont_g).inner hcont_g).continuousOn
        rw [heq, integral_add hmu_on hk_on, integral_const_mul]
        refine add_le_add le_rfl ?_
        rw [← integral_const_mul]
        exact setIntegral_mono_on hk_on hkmax_on (isClosed_closedInterior T.1).measurableSet
          fun x _ ↦ (data.hk_bounds T.1 T.2 _).2.trans
            (mul_le_mul_of_nonneg_right (data.cell_le_kMax hmesh T.2) (sq_nonneg _))
    _ = data.μ * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w : Euc[d] → ℝ) x ^ 2) +
          data.kMax hmesh * ∑ T ∈ mesh.attach,
            ∫ x in T.1.closedInterior,
              ‖gradient (localPolyRep T.2 w.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Lower bounds on `dgEnergyNormSq` by its `L²`, broken-`H¹`, and jump-seminorm components. -/
lemma dgEnergyNormSq_ge_components {d p : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w_h : BrokenDGSpace hmesh p) :
    (data.μ * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) ∧
    (data.kMin hmesh * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2 ≤
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) ∧
    ((data.kMin hmesh / 4) *
        ((∑ F ∈ interiorMeshFacets Ω mesh, (faceDiam F)⁻¹ *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x -
                (brokenDGCellPoly hmesh w_h (hmesh.interiorPartner F).1 : Euc[d] → ℝ) x) ^ 2
                ∂μHE[d - 1]) +
          ∑ F ∈ Γ_D, (faceDiam F)⁻¹ *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x - 0) ^ 2 ∂μHE[d - 1]) ≤
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) := by
  classical
  have hvol_eq : brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p w_h) =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
          ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫ := by
    rw [brokenEnergyNormSq_def', brokenContBilinear_def']
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hv := value_brokenDGToBrokenH1_ae w_h T
    have hg := gradient_brokenDGToBrokenH1_ae w_h T
    calc ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w_h).cell T) x *
            TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w_h).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w_h).cell T) x),
            TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w_h).cell T) x⟫
        = ∫ x in (simplexOpen T.1 : Set Euc[d]),
            data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w_h).cell T) x *
              TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w_h).cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w_h).cell T) x),
              TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w_h).cell T) x⟫ := by
          conv_lhs => rw [← coe_simplexOpen T.1]
      _ = ∫ x in (simplexOpen T.1 : Set Euc[d]),
            data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
              ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫ := by
          refine integral_congr_ae ?_
          filter_upwards [hv, hg] with x hxv hxg
          rw [hxv, hxg]; ring
      _ = ∫ x in T.1.closedInterior,
            data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
              ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫ := by
          rw [coe_simplexOpen T.1,
            setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
  have hjmp_nn : 0 ≤ (∑ F ∈ orientedInteriorFacets hmesh,
      (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
        ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) +
      ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by
    refine add_nonneg (Finset.sum_nonneg fun F hF ↦ ?_) (Finset.sum_nonneg fun F hF ↦ ?_)
    · have hT1 := (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hT1).le (faceDiam_nonneg F))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    · have hT1 := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hT1).le (faceDiam_nonneg F))
        (integral_nonneg fun _ ↦ sq_nonneg _)
  have hd_eq : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
            ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫) +
      ((∑ F ∈ orientedInteriorFacets hmesh,
          (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
            ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) +
        ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) := by
    rw [dgEnergyNormSq_def', hvol_eq, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · calc data.μ * ∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2
        = ∑ T ∈ mesh.attach,
            ∫ x in T.1.closedInterior, data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ ↦ (integral_const_mul _ _).symm
      _ ≤ ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
            data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
              ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫ := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          have hc1 : ContinuousOn (fun x ↦ data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2)
              T.1.closedInterior :=
            (continuous_const.mul ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (w_h.cellPoly T).2).1.continuous.pow 2)).continuousOn
          have hc2 : ContinuousOn
              (fun x ↦ data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
                ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫) T.1.closedInterior :=
            hc1.add (((data.cellK T.1).continuous.comp (dg_grad_cont w_h T)).inner
              (dg_grad_cont w_h T)).continuousOn
          refine setIntegral_mono_on (hc1.integrableOn_compact (isCompact_closedInterior T.1))
            (hc2.integrableOn_compact (isCompact_closedInterior T.1))
            (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_
          exact le_add_of_nonneg_right ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
            (data.hk_bounds T.1 T.2 _).1)
      _ ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          rw [hd_eq]; linarith
  · calc data.kMin hmesh * ∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2
        = ∑ T ∈ mesh.attach,
            ∫ x in T.1.closedInterior, data.kMin hmesh * ‖w_h.cellGrad T x‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ ↦ (integral_const_mul _ _).symm
      _ ≤ ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
            data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
              ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫ := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          have hc1 : ContinuousOn (fun x ↦ data.kMin hmesh * ‖w_h.cellGrad T x‖ ^ 2)
              T.1.closedInterior :=
            (continuous_const.mul ((dg_grad_cont w_h T).norm.pow 2)).continuousOn
          have hc2 : ContinuousOn
              (fun x ↦ data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
                ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫) T.1.closedInterior :=
            (continuous_const.mul ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (w_h.cellPoly T).2).1.continuous.pow 2)).continuousOn.add
              (((data.cellK T.1).continuous.comp (dg_grad_cont w_h T)).inner
                (dg_grad_cont w_h T)).continuousOn
          refine setIntegral_mono_on (hc1.integrableOn_compact (isCompact_closedInterior T.1))
            (hc2.integrableOn_compact (isCompact_closedInterior T.1))
            (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_
          have hk := mul_le_mul_of_nonneg_right (data.kMin_le_cell hmesh T.2)
            (sq_nonneg ‖w_h.cellGrad T x‖)
          exact (hk.trans (data.hk_bounds T.1 T.2 _).1).trans
            (le_add_of_nonneg_left (mul_nonneg data.hμ.le (sq_nonneg _)))
      _ ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          rw [hd_eq]; linarith
  · have hint_jmp : ∀ F ∈ interiorMeshFacets Ω mesh,
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x -
            (brokenDGCellPoly hmesh w_h (hmesh.interiorPartner F).1 : Euc[d] → ℝ) x) ^ 2
            ∂μHE[d - 1] =
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := fun F hF ↦ by
      have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
      have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
      have htr1 := facetTrace_brokenDGToBrokenH1_ae w_h ⟨F.1, hT1⟩ F.2
      have htr2 := facetTrace_brokenDGToBrokenH1_ae w_h
        ⟨(hmesh.interiorPartner F).1, hT2⟩ (hmesh.interiorPartner F).2
      rw [← (hmesh.interiorPartner_spec hF).2.1] at htr2
      refine integral_congr_ae ?_
      filter_upwards [htr1, htr2] with x hx1 hx2
      rw [facetJump_interior _ hF x, hx1, hx2,
        brokenDGCellPoly_of_mem hmesh w_h hT1, brokenDGCellPoly_of_mem hmesh w_h hT2]
    have hdir_jmp : ∀ F ∈ Γ_D,
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x - 0) ^ 2 ∂μHE[d - 1] =
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := fun F hF ↦ by
      have hFb := hpart.subset_dirichlet hF
      have hnot : F ∉ interiorMeshFacets Ω mesh := fun h ↦
        (mem_interiorMeshFacets_iff.mp h).2 (mem_boundaryMeshFacets_iff.mp hFb).2
      have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
      have htr1 := facetTrace_brokenDGToBrokenH1_ae w_h ⟨F.1, hT1⟩ F.2
      refine integral_congr_ae ?_
      filter_upwards [htr1] with x hx1
      rw [facetJump_boundary _ hnot hFb x, hx1, sub_zero, brokenDGCellPoly_of_mem hmesh w_h hT1]
    have hsum_i_le : (data.kMin hmesh / 2) * ∑ F ∈ interiorMeshFacets Ω mesh, (faceDiam F)⁻¹ *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x -
              (brokenDGCellPoly hmesh w_h (hmesh.interiorPartner F).1 : Euc[d] → ℝ) x) ^ 2
              ∂μHE[d - 1] ≤
        2 * ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by
      let term : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
        (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]
      have hpartner : ∀ F ∈ interiorMeshFacets Ω mesh, term (hmesh.interiorPartner F) = term F :=
        fun F hF ↦ by
        have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
        have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
        have hsig : data.sigmaF hmesh (hmesh.interiorPartner F) = data.sigmaF hmesh F := by
          rw [data.sigmaF_partner hmesh hF]
        have hfd : faceDiam (hmesh.interiorPartner F) = faceDiam F := by
          rw [faceDiam_def', faceDiam_def', (hmesh.interiorPartner_spec hF).2.1]
        have hj1 : ∫ x in simplexFace (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2,
              ((brokenDGToBrokenH1 hmesh p w_h).facetJump (hmesh.interiorPartner F) x) ^ 2
                ∂μHE[d - 1] =
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by
          rw [← (hmesh.interiorPartner_spec hF).2.1]
          have hp_in := (hmesh.interiorPartner_spec hF).1
          have hinv := hmesh.interiorPartner_interiorPartner hF
          have hT2p := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp_in).1).1
          have htr_a := facetTrace_brokenDGToBrokenH1_ae w_h ⟨F.1, hT1⟩ F.2
          have htr_b := facetTrace_brokenDGToBrokenH1_ae w_h
            ⟨(hmesh.interiorPartner F).1, hT2⟩ (hmesh.interiorPartner F).2
          have htr_c := facetTrace_brokenDGToBrokenH1_ae w_h
            ⟨(hmesh.interiorPartner (hmesh.interiorPartner F)).1, hT2p⟩
            (hmesh.interiorPartner (hmesh.interiorPartner F)).2
          rw [← (hmesh.interiorPartner_spec hF).2.1] at htr_b
          rw [← (hmesh.interiorPartner_spec hp_in).2.1,
            ← (hmesh.interiorPartner_spec hF).2.1] at htr_c
          refine integral_congr_ae ?_
          filter_upwards [htr_a, htr_b, htr_c] with x hxa hxb hxc
          rw [facetJump_interior _ hp_in x, facetJump_interior _ hF x, hxa, hxb, hxc]
          have hsub_eq : (w_h.cellPoly ⟨(hmesh.interiorPartner (hmesh.interiorPartner F)).1,
              hT2p⟩ : Euc[d] → ℝ) x = (brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x := by
            rw [← brokenDGCellPoly_of_mem hmesh w_h hT2p]
            exact congrArg (fun S : MeshSimplex[d] ↦
              (brokenDGCellPoly hmesh w_h S : Euc[d] → ℝ) x) (congrArg Prod.fst hinv)
          rw [hsub_eq, brokenDGCellPoly_of_mem hmesh w_h hT1]; ring
        dsimp only [term]; rw [hsig, hfd, hj1]
      have hsum_eq_2 :
          ∑ F ∈ orientedInteriorFacets hmesh, (term F + term (hmesh.interiorPartner F)) =
            2 * ∑ F ∈ orientedInteriorFacets hmesh, term F := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F hF ↦ ?_
        rw [hpartner F (orientedInteriorFacets_subset hmesh hF)]; ring
      rw [sum_orientedInteriorFacets_add_partner hmesh term] at hsum_eq_2
      rw [Finset.mul_sum]
      calc ∑ F ∈ interiorMeshFacets Ω mesh, (data.kMin hmesh / 2) * ((faceDiam F)⁻¹ *
              ∫ x in simplexFace F.1 F.2,
                ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x -
                  (brokenDGCellPoly hmesh w_h (hmesh.interiorPartner F).1 : Euc[d] → ℝ) x) ^ 2
                  ∂μHE[d - 1])
          ≤ ∑ F ∈ interiorMeshFacets Ω mesh, term F := by
            refine Finset.sum_le_sum fun F hF ↦ ?_
            rw [hint_jmp F hF]; dsimp only [term]
            have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
            have hsig := data.half_kMin_le_sigmaF hmesh hT1
            have hfd_pos := faceDiam_pos hd F
            calc (data.kMin hmesh / 2) * ((faceDiam F)⁻¹ *
                    ∫ x in simplexFace F.1 F.2,
                      ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1])
                = (faceDiam F)⁻¹ * ((data.kMin hmesh / 2) *
                    ∫ x in simplexFace F.1 F.2,
                      ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) := by ring
              _ ≤ (faceDiam F)⁻¹ * (data.sigmaF hmesh F *
                    ∫ x in simplexFace F.1 F.2,
                      ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsig
                    (integral_nonneg fun _ ↦ sq_nonneg _)) (inv_nonneg.mpr hfd_pos.le)
              _ = (data.sigmaF hmesh F / faceDiam F) *
                    ∫ x in simplexFace F.1 F.2,
                      ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by ring
        _ = 2 * ∑ F ∈ orientedInteriorFacets hmesh, term F := hsum_eq_2
    have hsum_d_le : (data.kMin hmesh / 2) * ∑ F ∈ Γ_D, (faceDiam F)⁻¹ *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x - 0) ^ 2 ∂μHE[d - 1] ≤
        ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F hF ↦ ?_
      rw [hdir_jmp F hF]
      have hT1 := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1
      have hsig := data.half_kMin_le_sigmaF hmesh hT1
      have hfd_pos := faceDiam_pos hd F
      calc (data.kMin hmesh / 2) * ((faceDiam F)⁻¹ *
              ∫ x in simplexFace F.1 F.2,
                ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1])
          = (faceDiam F)⁻¹ * ((data.kMin hmesh / 2) *
              ∫ x in simplexFace F.1 F.2,
                ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) := by ring
        _ ≤ (faceDiam F)⁻¹ * (data.sigmaF hmesh F *
              ∫ x in simplexFace F.1 F.2,
                ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsig
              (integral_nonneg fun _ ↦ sq_nonneg _)) (inv_nonneg.mpr hfd_pos.le)
        _ = (data.sigmaF hmesh F / faceDiam F) *
              ∫ x in simplexFace F.1 F.2,
                ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by ring
    have hvol_nn : 0 ≤ ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        data.μ * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
          ⟪data.cellK T.1 (w_h.cellGrad T x), w_h.cellGrad T x⟫ :=
      Finset.sum_nonneg fun T _ ↦ integral_nonneg fun x ↦
        add_nonneg (mul_nonneg data.hμ.le (sq_nonneg _))
          ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
            (data.hk_bounds T.1 T.2 _).1)
    have hdir_nn' : 0 ≤ (data.kMin hmesh / 2) * ∑ F ∈ Γ_D, (faceDiam F)⁻¹ *
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x - 0) ^ 2 ∂μHE[d - 1] :=
      mul_nonneg (div_nonneg (data.kMin_pos hmesh).le zero_le_two)
        (Finset.sum_nonneg fun F _ ↦ mul_nonneg (inv_nonneg.mpr (faceDiam_nonneg F))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [hd_eq, mul_add]
    linarith

/-- Length bound on a nodup chain inside a nodal patch. -/
lemma chain_length_le_card_nodePatch' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {s : Euc[d]} {l : List MeshSimplex[d]} (hl_nd : l.Nodup)
    (hl_sub : ∀ T ∈ l, T ∈ nodePatch mesh s) :
    l.length ≤ Nat.floor ((2 * σ) ^ d) := by
  classical
  have h1 : l.length ≤ (nodePatch mesh s).card := by
    have hs : l.toFinset ⊆ nodePatch mesh s := fun T hT ↦
      hl_sub T (List.mem_toFinset.mp hT)
    simpa [List.toFinset_card_of_nodup hl_nd] using Finset.card_le_card hs
  exact h1.trans (card_nodePatch_le hmesh s)

/-- Almost-everywhere facet-jump subtraction formula for `BrokenH1Fun`. -/
lemma brokenH1_facetJump_sub_ae {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (u v : BrokenH1Fun hmesh) (F : MeshSimplex[d] × Fin (d + 1)) :
    (u - v).facetJump F =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1 F.2)]
      fun x ↦ u.facetJump F x - v.facetJump F x := by
  classical
  have htr : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)),
      (u - v).facetTrace T i =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)]
        fun x ↦ u.facetTrace T i x - v.facetTrace T i x := fun T i ↦ by
    have hmap : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i ((u - v).cell T) =
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (u.cell T) -
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (v.cell T) :=
      map_sub _ (u.cell T) (v.cell T)
    rw [← BrokenH1Fun.measure_facet_eq T.1 i]
    have hcoe := MeasureTheory.Lp.coeFn_sub
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i (u.cell T))
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i (v.cell T))
    filter_upwards [hcoe] with x hx
    change (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) i ((u - v).cell T) : Euc[d] → ℝ) x = _
    rw [hmap, hx, Pi.sub_apply]; rfl
  by_cases hF : F ∈ interiorMeshFacets Ω mesh
  · have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    have h2 := htr ⟨(hmesh.interiorPartner F).1, hT2⟩ (hmesh.interiorPartner F).2
    rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
    filter_upwards [htr ⟨F.1, hT1⟩ F.2, h2] with x hx1 hx2
    rw [facetJump_interior _ hF x, facetJump_interior _ hF x, facetJump_interior _ hF x,
      hx1, hx2]
    ring
  · by_cases hFb : F ∈ boundaryMeshFacets Ω mesh
    · have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
      filter_upwards [htr ⟨F.1, hT1⟩ F.2] with x hx1
      rw [facetJump_boundary _ hF hFb x, facetJump_boundary _ hF hFb x,
        facetJump_boundary _ hF hFb x, hx1]
    · exact .of_forall fun x ↦ by
        have hz : ∀ w : BrokenH1Fun hmesh, w.facetJump F x = 0 := fun w ↦ by
          change (if h : F ∈ interiorMeshFacets Ω mesh then _ else _) = 0
          rw [dite_eq_right hF, dite_eq_right hFb]
        change (u - v).facetJump F x = u.facetJump F x - v.facetJump F x
        rw [hz (u - v), hz u, hz v, sub_zero]

/-- Finite-overlap sum bound over `patchNodeFacets` filtered to a mesh facet subset `S`. -/
lemma sum_patchNodeFacets_filter_le {d p : ℕ} [NeZero d] (hp : 1 ≤ p) {σ Q : ℝ}
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (S : Finset (MeshSimplex[d] × Fin (d + 1))) (hS : ∀ q ∈ S, q.1 ∈ mesh)
    (φ : (MeshSimplex[d] × Fin (d + 1)) → ℝ) (hφ : ∀ q ∈ S, 0 ≤ φ q) :
    ∑ T ∈ mesh, ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ S) (Classical.decPred _)
        (patchNodeFacets mesh p T), φ q ≤
      ((max 1 (Fintype.card (MvPolynomial.PrincipalLattice d p) *
        Nat.floor ((2 * σ) ^ d)) : ℕ) : ℝ) * ∑ q ∈ S, φ q := by
  classical
  have hfilter_eq : ∀ T ∈ mesh,
      ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ S) (Classical.decPred _)
          (patchNodeFacets mesh p T), φ q =
        ∑ q ∈ S, if q ∈ patchNodeFacets mesh p T then φ q else 0 := fun T _ ↦ by
    have h_eq : @Finset.filter _ (fun q ↦ q ∈ S) (Classical.decPred _)
        (patchNodeFacets mesh p T) = (patchNodeFacets mesh p T).filter (fun q ↦ q ∈ S) := by
      ext q; simp
    rw [h_eq, Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.sum_ite_mem]
  have hswap : ∑ T ∈ mesh, ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ S) (Classical.decPred _)
        (patchNodeFacets mesh p T), φ q =
      ∑ q ∈ S, ((mesh.filter fun T ↦ q ∈ patchNodeFacets mesh p T).card : ℝ) * φ q := by
    rw [Finset.sum_congr rfl hfilter_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have heq : ∑ T ∈ mesh, (if q ∈ patchNodeFacets mesh p T then φ q else 0) =
        ∑ _ ∈ mesh.filter (fun T ↦ q ∈ patchNodeFacets mesh p T), φ q := by
      rw [Finset.sum_filter]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hφ q hq)
  have hsub : mesh.filter (fun T ↦ q ∈ patchNodeFacets mesh p T) ⊆
      Finset.univ.biUnion fun β : MvPolynomial.PrincipalLattice d p ↦
        nodePatch mesh (q.1.principalNode β) := by
    intro T hT
    simp only [Finset.mem_filter, mem_patchNodeFacets_iff] at hT
    obtain ⟨hT_m, _, α, hs_f⟩ := hT
    obtain ⟨β, hβ⟩ := exists_principalNode_eq_of_mem_inter hface hp hT_m (hS q hq)
      ⟨T.principalNode_mem_closedInterior α, hs_f.1⟩
    exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _,
      mem_nodePatch_iff.mpr ⟨hT_m, hβ ▸ T.principalNode_mem_closedInterior α⟩⟩
  have hcard : (mesh.filter fun T ↦ q ∈ patchNodeFacets mesh p T).card ≤
      max 1 (Fintype.card (MvPolynomial.PrincipalLattice d p) * Nat.floor ((2 * σ) ^ d)) :=
    calc (mesh.filter fun T ↦ q ∈ patchNodeFacets mesh p T).card
        ≤ (Finset.univ.biUnion fun β : MvPolynomial.PrincipalLattice d p ↦
            nodePatch mesh (q.1.principalNode β)).card := Finset.card_le_card hsub
      _ ≤ ∑ β : MvPolynomial.PrincipalLattice d p,
            (nodePatch mesh (q.1.principalNode β)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : MvPolynomial.PrincipalLattice d p, Nat.floor ((2 * σ) ^ d) :=
            Finset.sum_le_sum fun β _ ↦ card_nodePatch_le hmesh _
      _ = Fintype.card (MvPolynomial.PrincipalLattice d p) * Nat.floor ((2 * σ) ^ d) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ max 1 (Fintype.card (MvPolynomial.PrincipalLattice d p) * Nat.floor ((2 * σ) ^ d)) :=
            le_max_right _ _
  exact_mod_cast hcard

end OswaldDGScaledComponents

end Papers.arxiv_2611_13588

end
