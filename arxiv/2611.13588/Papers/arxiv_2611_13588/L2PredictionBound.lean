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

public import Papers.arxiv_2611_13588.L2DualInterpolant

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
import Papers.arxiv_2611_13588.WeakSolutionIBP
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Aubin–Nitsche $L^2$ Error Estimate for the Prediction Step

Supporting Section 5.1 lemma for the source paper under standard Lean axioms:
1. Mesh diameter and diffusion weight helpers (`minCellDiam`, `betaCell`, `betaMax`).
2. Primal-dual integration-by-parts identity (`l2_sq_eq_dual_ibp`) and Cauchy–Schwarz bounds.
3. `l2_error_prediction_le`: optimal $L^2(\Omega)$ error bound `\eqref{eq_error_L2_pre}` for the
   Step-1 prediction solution `\bar{u}_h` under broken $H^2$ regularity of the dual problem.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Mesh Diameter and Diffusion Parameter Bounds -/

section MeshHelpers

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- Minimum simplex diameter `h_{\min}` of a mesh (defaults to `1` on an empty mesh). -/
def minCellDiam (mesh : Finset MeshSimplex[d]) : ℝ :=
  if h : mesh.Nonempty then (mesh.image cellDiam).min' (h.image _) else 1

theorem minCellDiam_pos (mesh : Finset MeshSimplex[d]) : 0 < minCellDiam mesh := by
  classical
  dsimp only [minCellDiam]
  split_ifs with h
  · obtain ⟨T, _, hT⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image cellDiam))
    rw [← hT]; exact diam_closedInterior_pos T
  · exact zero_lt_one

omit [NeZero d] in
theorem minCellDiam_le {mesh : Finset MeshSimplex[d]} {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    minCellDiam mesh ≤ cellDiam T := by
  classical
  have hne : mesh.Nonempty := ⟨T, hT⟩
  dsimp only [minCellDiam]; rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem cellDiam hT)

/-- Cellwise diffusion-reaction weight `β_T := K_{\max,T} + μ h_T^2`. -/
def betaCell (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) : ℝ :=
  data.kMaxCell T + data.μ * cellDiam T ^ 2

omit [NeZero d] in
theorem betaCell_def (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    betaCell data T = data.kMaxCell T + data.μ * cellDiam T ^ 2 := rfl

theorem betaCell_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) : 0 < betaCell data T := by
  have hk := (data.hkMin_pos T hT).trans_le (data.kMinCell_le_kMaxCell hT)
  have hμ : 0 ≤ data.μ * cellDiam T ^ 2 := mul_nonneg data.hμ.le (sq_nonneg _)
  exact add_pos_of_pos_of_nonneg hk hμ

/-- Global diffusion-reaction weight `β := \max_{T ∈ \mathcal{T}_h} β_T`. -/
def betaMax (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (mesh : Finset MeshSimplex[d]) : ℝ :=
  if h : mesh.Nonempty then (mesh.image (betaCell data)).max' (h.image _) else 0

omit [NeZero d] in
theorem betaCell_le_betaMax (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    betaCell data T ≤ betaMax data mesh := by
  classical
  have hne : mesh.Nonempty := ⟨T, hT⟩
  dsimp only [betaMax]; rw [dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (betaCell data) hT)

theorem betaMax_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) :
    0 ≤ betaMax data mesh := by
  classical
  dsimp only [betaMax]
  split_ifs with h
  · obtain ⟨T, hTm, hT⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image (betaCell data)))
    rw [← hT]; exact (betaCell_pos data hTm).le
  · exact le_rfl

theorem betaMax_le_kMax_add (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    betaMax data mesh ≤ data.kMax hmesh + data.μ * simplexMeshDiam mesh ^ 2 := by
  classical
  dsimp only [betaMax]
  split_ifs with h
  · obtain ⟨T, hTm, hT⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image (betaCell data)))
    rw [← hT]; dsimp only [betaCell]
    have hk := data.cell_le_kMax hmesh hTm
    have hd : cellDiam T ≤ simplexMeshDiam mesh := le_simplexMeshDiam hTm
    have hd_nn : 0 ≤ cellDiam T := (diam_closedInterior_pos T).le
    have hμ : 0 ≤ data.μ := data.hμ.le
    gcongr
  · have hk := (data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh)
    exact add_nonneg hk (mul_nonneg data.hμ.le (sq_nonneg _))

end MeshHelpers

/-! ### 2. Aubin–Nitsche Dual Identity and Prediction $L^2$ Error Estimate -/

section AubinNitsche

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

private lemma wkpAvgFlux_eq' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) (x : Euc[d]) :
    wkpAvgFlux data hmesh zCells F x =
      data.omegaPlus hmesh F.1 *
          cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh F.2)).1⟩) x +
        data.omegaMinus hmesh F.1 *
          (- cellNormalFluxTrace (data.cellK (hmesh.interiorPartner F.1).1)
            (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2
            (zCells ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                (orientedInteriorFacets_subset hmesh F.2)).1).1⟩) x) := rfl

private lemma dgAvgK'_eq_wkpAvgFlux_ae (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ} (w : BrokenDGSpace hmesh p)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) :
    wkpAvgFlux data hmesh (dgCellW2p w) F =ᵐ[
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)]
      dgAvgK' data hmesh F w := by
  have hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  have hf1 := cellNormalFluxTrace_dgCellW2p_ae data w T1 F.1.2
  have hf2 := cellNormalFluxTrace_dgCellW2p_ae data w T2 (hmesh.interiorPartner F.1).2
  rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2
  filter_upwards [hf1, hf2] with x hfx1 hfx2
  have hn2 : simplexOutwardNormal T2.1 (hmesh.interiorPartner F.1).2 =
      - simplexOutwardNormal F.1.1 F.1.2 := (hmesh.interiorPartner_spec hF).2.2
  rw [wkpAvgFlux_eq', hfx1, hfx2, hn2, inner_neg_right, neg_neg]; rfl

private lemma dgFluxD'_eq_cellNormalFluxTrace_ae (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (w : BrokenDGSpace hmesh p) (F : {q // q ∈ Γ_D}) :
    cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
        (dgCellW2p w ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_dirichlet F.2)).1⟩) =ᵐ[
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)]
      dgFluxD' data hmesh hpart F w :=
  cellNormalFluxTrace_dgCellW2p_ae data w
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2

private lemma wkpAvgFlux_sub_ae (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (uCells vCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) :
    wkpAvgFlux data hmesh (fun T ↦ uCells T - vCells T) F =ᵐ[
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)]
      fun x ↦ wkpAvgFlux data hmesh uCells F x - wkpAvgFlux data hmesh vCells F x := by
  have hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  have h1 := cellNormalFluxTrace_sub_ae (data.cellK T1.1) T1.1 F.1.2 (uCells T1) (vCells T1)
  have h2 := cellNormalFluxTrace_sub_ae (data.cellK T2.1) T2.1
    (hmesh.interiorPartner F.1).2 (uCells T2) (vCells T2)
  rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [wkpAvgFlux_eq']; rw [hx1, hx2]; ring

private lemma brokenContBilinear_sub_left (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v w : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh (u - v) w =
      brokenContBilinear data hmesh u w - brokenContBilinear data hmesh v w := by
  rw [brokenContBilinear_def'', brokenContBilinear_def'', brokenContBilinear_def'',
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hi1 := integrable_brokenCellInner data hmesh u w T
  have hi2 := integrable_brokenCellInner data hmesh v w T
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae ?_
  have hv : (TauCeti.W1p.value ((u - v).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      fun x ↦ TauCeti.W1p.value (u.cell T) x - TauCeti.W1p.value (v.cell T) x := by
    rw [← coe_simplexOpen T.1]
    exact TauCeti.W1p.value_sub_ae (u.cell T) (v.cell T)
  have hg : (TauCeti.W1p.gradient ((u - v).cell T) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      fun x ↦ TauCeti.W1p.gradient (u.cell T) x - TauCeti.W1p.gradient (v.cell T) x := by
    rw [← coe_simplexOpen T.1]
    change (TauCeti.W1p.gradient (u.cell T - v.cell T) : Euc[d] → Euc[d]) =ᵐ[_] _
    rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [hv, hg] with x hxv hxg
  rw [hxv, hxg, map_sub, inner_sub_left]; ring

omit [NeZero d] in
private lemma brokenContBilinear_comm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh u v = brokenContBilinear data hmesh v u := by
  rw [brokenContBilinear_def'', brokenContBilinear_def'']
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [data.kSymm T.1 T.2 (TauCeti.W1p.gradient (u.cell T) x)
      (TauCeti.W1p.gradient (v.cell T) x),
    real_inner_comm]
  ring

private lemma l2_sq_eq_dual_ibp_z (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) {p : ℕ}
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    {ubar : BrokenDGSpace hmesh p}
    {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hz : IsWeakSolution (dualReactionDiffusionData data hmesh u ubar) hmesh hpart z)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (hzCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value z : Euc[d] → ℝ)) :
    let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
    ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 =
      brokenContBilinear data hmesh (w1pToBrokenH1 hmesh z) e -
        (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
          wkpAvgFlux data hmesh zCells F x * e.facetJump F.1 x ∂μHE[d - 1]) -
        (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
          cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
              (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) := by
  classical
  let dualData := dualReactionDiffusionData data hmesh u ubar
  let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
  have he_ae : ∀ T : {S // S ∈ mesh},
      (TauCeti.W1p.value (e.cell T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        fun x ↦ TauCeti.W1p.value u x - ubar x := fun T ↦ by
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
    have h2 := value_brokenDGToBrokenH1_ae ubar T
    have h3 := ae_mono (Measure.restrict_mono interior_subset le_rfl)
      (ubar.ae_eq_cellPoly T |>.mono fun x hx ↦ hx.symm)
    rw [← coe_simplexOpen T.1] at h3
    have hcell : e.cell T = (w1pToBrokenH1 hmesh u).cell T -
        (brokenDGToBrokenH1 hmesh p ubar).cell T :=
      BrokenH1Fun.sub_cell (w1pToBrokenH1 hmesh u) (brokenDGToBrokenH1 hmesh p ubar) T
    have hvs := TauCeti.W1p.value_sub_ae ((w1pToBrokenH1 hmesh u).cell T)
      ((brokenDGToBrokenH1 hmesh p ubar).cell T)
    filter_upwards [hvs, h1, h2, h3] with x hxs hx1 hx2 hx3
    rw [hcell, hxs]; dsimp only [Pi.sub_apply]; rw [w1pToBrokenH1_cell, hx1, hx2, ← hx3]
  let fInt : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then ∫ x in simplexFace F.1 F.2,
      e.facetTrace ⟨F.1, hT⟩ F.2 x *
        cellNormalFluxTrace (data.cellK F.1) F.1 F.2 (zCells ⟨F.1, hT⟩) x ∂μHE[d - 1]
    else 0
  have hcell_ibp : ∀ T : {S // S ∈ mesh},
      ∫ x in interior T.1.closedInterior,
          (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh z).cell T) x *
              TauCeti.W1p.value (e.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh z).cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫) =
        (∫ x in T.1.closedInterior, (TauCeti.W1p.value u x - ubar x) ^ 2) +
          ∑ i : Fin (d + 1), fInt (T.1, i) := fun T ↦ by
    have hibp := setIntegral_cell_inner_K_grad_eq (data.cellK T.1) (data.kSymm T.1 T.2)
      T.1 (zCells T) (e.cell T)
    have hlo := lowerOrder_uCells_eq_cell hmesh z (zCells T) (hzCells T)
    have hpde := ae_eq_cellWeakDivKGrad_of_isWeakSolution dualData hmesh hpart hz zCells hzCells T
    have hμz_T : MemLp (fun x ↦ data.μ * TauCeti.W1p.value ((w1pToBrokenH1 hmesh z).cell T) x) 2
        (volume.restrict (simplexOpen T.1)) := (Lp.memLp _).const_mul data.μ
    have hdiv_T := cellWeakDivKGrad_memLp (data.cellK T.1) T.1 (zCells T)
    have he_L2 := Lp.memLp (TauCeti.W1p.value (e.cell T))
    have hint_pde : ∫ x in (simplexOpen T.1 : Set Euc[d]),
          (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh z).cell T) x *
              TauCeti.W1p.value (e.cell T) x) -
            TauCeti.W1p.value (e.cell T) x *
              cellWeakDivKGrad (data.cellK T.1) T.1 (zCells T) x) =
        ∫ x in T.1.closedInterior, (TauCeti.W1p.value u x - ubar x) ^ 2 := by
      rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1]
      refine integral_congr_ae ?_
      have hv_ae : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh z).cell T) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (simplexOpen T.1)] TauCeti.W1p.value z := by
        rw [w1pToBrokenH1_cell]
        exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) z
      filter_upwards [hpde, (hzCells T).trans hv_ae.symm, he_ae T] with x hpx hzx hex
      rw [dualReactionDiffusionData_μ, dualReactionDiffusionData_f] at hpx
      dsimp only [Pi.sub_apply] at hpx
      rw [← hzx, hex, ← hpx, dualReactionDiffusionData_cellK]; ring
    have h1 : Integrable (fun x ↦
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh z).cell T) x *
          TauCeti.W1p.value (e.cell T) x)) (volume.restrict (simplexOpen T.1)) :=
      (hμz_T.integrable_mul he_L2).congr (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient
          ((w1pToBrokenH1 hmesh z).cell T) x), TauCeti.W1p.gradient (e.cell T) x⟫)
        (volume.restrict (simplexOpen T.1)) :=
      (L2.integrable_inner (lpCompCLM (data.cellK T.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh z).cell T)))
        (TauCeti.W1p.gradient (e.cell T))).congr (by
          filter_upwards [lpCompCLM_coeFn (data.cellK T.1)
            (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh z).cell T))] with x hx; rw [hx])
    have h3 : Integrable (fun x ↦ TauCeti.W1p.value (e.cell T) x *
          cellWeakDivKGrad (data.cellK T.1) T.1 (zCells T) x)
        (volume.restrict (simplexOpen T.1)) := he_L2.integrable_mul hdiv_T
    have hibp' : ∫ x in (simplexOpen T.1 : Set Euc[d]),
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh z).cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫ = (∑ i : Fin (d + 1), fInt (T.1, i)) -
        ∫ x in (simplexOpen T.1 : Set Euc[d]), TauCeti.W1p.value (e.cell T) x *
          cellWeakDivKGrad (data.cellK T.1) T.1 (zCells T) x := by
      rw [hlo] at hibp
      have hft : ∀ i : Fin (d + 1),
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i (e.cell T) : Euc[d] → ℝ) =
            e.facetTrace T i := fun _ ↦ rfl
      simp_rw [hft] at hibp
      rw [integral_add h2 h3] at hibp
      have hface_eq : (∑ i : Fin (d + 1), fInt (T.1, i)) = ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i,
            e.facetTrace T i x * cellNormalFluxTrace (data.cellK T.1) T.1 i (zCells T) x
              ∂μHE[d - 1] :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [fInt]; rw [dite_eq_left T.2]
      rw [hface_eq]; linarith
    rw [← coe_simplexOpen T.1, integral_add h1 h2, hibp', ← hint_pde, integral_sub h1 h3]; ring
  have hint_z : brokenContBilinear data hmesh (w1pToBrokenH1 hmesh z) e =
      (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
        ((∑ F ∈ orientedInteriorFacets hmesh, (fInt F + fInt (hmesh.interiorPartner F))) +
          (∑ F ∈ Γ_D, fInt F) + ∑ F ∈ Γ_N, fInt F) := by
    rw [brokenContBilinear_def'']; simp_rw [hcell_ibp, Finset.sum_add_distrib]
    have hdom : (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          (TauCeti.W1p.value u x - ubar x) ^ 2) =
        ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 := by
      have hint_dom : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x - ubar x) ^ 2) Ω volume :=
        ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp ubar)).integrable_sq
      rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom,
        Finset.sum_attach mesh fun T ↦ ∫ x in T.closedInterior,
          (TauCeti.W1p.value u x - ubar x) ^ 2]
    congr 1; rw [Finset.sum_attach mesh fun T ↦ ∑ i : Fin (d + 1), fInt (T, i)]
    have hsp : (∑ T ∈ mesh, ∑ i : Fin (d + 1), fInt (T, i)) =
        (∑ F ∈ orientedInteriorFacets hmesh, (fInt F + fInt (hmesh.interiorPartner F))) +
          (∑ F ∈ Γ_D, fInt F) + ∑ F ∈ Γ_N, fInt F := by
      have hprod : (∑ T ∈ mesh, ∑ i : Fin (d + 1), fInt (T, i)) =
          ∑ p ∈ mesh ×ˢ (Finset.univ : Finset (Fin (d + 1))), fInt p := by
        rw [Finset.sum_product]
      have hunion_b : Γ_D ∪ Γ_N = boundaryMeshFacets Ω mesh := by
        ext p; simp only [Finset.mem_union]
        exact ⟨fun h ↦ h.elim (fun hp ↦ hpart.subset_dirichlet hp)
          (fun hp ↦ hpart.subset_neumann hp),
          hpart.mem_or_mem⟩
      have hunion_all : interiorMeshFacets Ω mesh ∪ (Γ_D ∪ Γ_N) =
          mesh ×ˢ (Finset.univ : Finset (Fin (d + 1))) := by
        rw [hunion_b]; ext ⟨T, i⟩
        simp only [Finset.mem_union, mem_interiorMeshFacets_iff, mem_boundaryMeshFacets_iff,
          Finset.mem_product, Finset.mem_univ, and_true]; tauto
      have hdisj_ib : Disjoint (interiorMeshFacets Ω mesh) (Γ_D ∪ Γ_N) := by
        rw [hunion_b]; exact (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh).symm
      rw [hprod, ← hunion_all, Finset.sum_union hdisj_ib, Finset.sum_union hpart.disjoint,
        sum_orientedInteriorFacets_add_partner hmesh fInt]; ring
    simp only [Finset.sum_add_distrib] at hsp; exact hsp
  have hneu_zero : ∑ F ∈ Γ_N, fInt F = 0 := by
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    have hTm := (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann hF)).1
    let T1 : {S // S ∈ mesh} := ⟨F.1, hTm⟩
    dsimp only [fInt]; rw [dite_eq_left hTm]
    have hnf := neumann_flux_ae_eq_of_isWeakSolution dualData hmesh hface hpart hz zCells hzCells hF
    rw [dualReactionDiffusionData_cellK, dualReactionDiffusionData_gN] at hnf
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hnf] with x hx
    change e.facetTrace T1 F.2 x * _ = 0; rw [hx]; simp
  have hint_cancel :
      (∑ F ∈ orientedInteriorFacets hmesh, (fInt F + fInt (hmesh.interiorPartner F))) =
      ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh zCells F x * e.facetJump F.1 x ∂μHE[d - 1] := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      fInt F + fInt (hmesh.interiorPartner F)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hfi1 : fInt F.1 = ∫ x in simplexFace F.1.1 F.1.2, e.facetTrace T1 F.1.2 x *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x ∂μHE[d - 1] := by
      dsimp only [fInt]; exact dite_eq_left T1.2
    have hfi2 : fInt (hmesh.interiorPartner F.1) = ∫ x in simplexFace F.1.1 F.1.2,
        e.facetTrace T2 (hmesh.interiorPartner F.1).2 x * cellNormalFluxTrace (data.cellK T2.1)
          (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (zCells T2) x
          ∂μHE[d - 1] := by
      dsimp only [fInt]; rw [dite_eq_left T2.2, ← (hmesh.interiorPartner_spec hF).2.1]
    rw [hfi1, hfi2]
    have hi1 : Integrable (fun x ↦ e.facetTrace T1 F.1.2 x *
          cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (e.memLp_facetTrace T1 F.1.2).integrable_mul (cellNormalFluxTrace_memLp _ _ _ _)
    have hi2 : Integrable (fun x ↦ e.facetTrace T2 (hmesh.interiorPartner F.1).2 x *
          cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
            (hmesh.interiorPartner F.1).2 (zCells T2) x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := by
      have hm := (e.memLp_facetTrace T2 (hmesh.interiorPartner F.1).2).integrable_mul
        (cellNormalFluxTrace_memLp (data.cellK T2.1) (hmesh.interiorPartner F.1).1
          (hmesh.interiorPartner F.1).2 (zCells T2))
      rwa [← (hmesh.interiorPartner_spec hF).2.1] at hm
    rw [← integral_add hi1 hi2]; refine integral_congr_ae ?_
    have hfl := interior_flux_jump_ae_eq_zero_of_isWeakSolution dualData hmesh hpart
      hz zCells hzCells hF
    rw [dualReactionDiffusionData_cellK] at hfl
    filter_upwards [hfl] with x hfx
    have hfx' : cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
        (hmesh.interiorPartner F.1).2 (zCells T2) x =
        - cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x := by
      dsimp only [Pi.zero_apply] at hfx; linarith
    have hjx : e.facetJump F.1 x =
        e.facetTrace T1 F.1.2 x - e.facetTrace T2 (hmesh.interiorPartner F.1).2 x := by
      rw [facetJump_def', dite_eq_left hF]
    have hwsum : data.omegaPlus hmesh F.1 + data.omegaMinus hmesh F.1 = 1 :=
      data.omegaPlus_add_omegaMinus hmesh hF
    rw [wkpAvgFlux_eq', hfx', neg_neg, hjx]
    calc e.facetTrace T1 F.1.2 x * cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x +
          e.facetTrace T2 (hmesh.interiorPartner F.1).2 x *
            (- cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x)
        = (data.omegaPlus hmesh F.1 + data.omegaMinus hmesh F.1) *
            cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x *
            (e.facetTrace T1 F.1.2 x - e.facetTrace T2 (hmesh.interiorPartner F.1).2 x) := by
          rw [hwsum, one_mul]; ring
      _ = _ := by ring
  have hdir_eq : ∑ F ∈ Γ_D, fInt F =
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1] := by
    rw [← Finset.sum_attach Γ_D fInt]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hTm := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1
    dsimp only [fInt]; rw [dite_eq_left hTm]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  dsimp only; rw [hint_z, hneu_zero, add_zero, hint_cancel, hdir_eq]; ring

private lemma l2_sq_eq_dual_ibp_gal (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (γ₀ : ℝ) {p : ℕ}
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {ubar : BrokenDGSpace hmesh p} (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (z_h : ConformingScalarFE hmesh p)
    (hz_h_dir : z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D) :
    let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
    let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
    brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p z_h_dg) e -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh (dgCellW2p z_h_dg) F x * e.facetJump F.1 x ∂μHE[d - 1]) -
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (dgCellW2p z_h_dg ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) = 0 := by
  classical
  let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
  let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  have hgal :=
    galerkin_orthogonality_wkp data hmesh hface hpart γ₀ hu uCells huCells hubar z_h_dg
  have hjmp_zh : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
      EqOn (dgJmp' hmesh F z_h_dg) 0 (simplexFace F.1.1 F.1.2) := fun F x hx ↦ by
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    have hfeq := (hmesh.interiorPartner_spec hF).2.1
    change (z_h_dg.cellPoly ⟨F.1.1, hT1⟩ : Euc[d] → ℝ) x -
        (z_h_dg.cellPoly ⟨(hmesh.interiorPartner F.1).1, hT2⟩ : Euc[d] → ℝ) x = 0
    rw [BrokenDGSpace.conformingToBrokenDG_cellPoly,
      BrokenDGSpace.conformingToBrokenDG_cellPoly,
      ← eqOn_localPolyRep hT1 (ConformingFE.toSubmoduleLM z_h) hx.1,
      ← eqOn_localPolyRep hT2 (ConformingFE.toSubmoduleLM z_h) (hfeq ▸ hx).1, sub_self]
  have hvalD_zh : ∀ F : {q // q ∈ Γ_D},
      EqOn (dgValD' hmesh hpart F z_h_dg) 0 (simplexFace F.1.1 F.1.2) := fun F x hx ↦ by
    have hTm := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1
    change (z_h_dg.cellPoly ⟨F.1.1, hTm⟩ : Euc[d] → ℝ) x = 0
    rw [BrokenDGSpace.conformingToBrokenDG_cellPoly,
      ← eqOn_localPolyRep hTm (ConformingFE.toSubmoduleLM z_h) hx.1]
    exact (mem_zeroOnFacetsScalarSubmodule_iff.mp hz_h_dir) F.1 F.2 x hx
  have hgal_vol : brokenContBilinear data hmesh e (brokenDGToBrokenH1 hmesh p z_h_dg) =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (e.cell T) x * (z_h_dg.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), z_h_dg.cellGrad T x⟫)) := by
    rw [brokenContBilinear_def'']
    refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
    have hv := value_brokenDGToBrokenH1_ae z_h_dg T
    have hg := gradient_brokenDGToBrokenH1_ae z_h_dg T
    rw [← coe_simplexOpen T.1]
    filter_upwards [hv, hg] with x hxv hxg
    rw [hxv, hxg]
  have hgal_int :
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh (fun T ↦ uCells T - dgCellW2p ubar T) F x *
            dgJmp' hmesh F z_h_dg x -
          dgAvgK' data hmesh F z_h_dg x * e.facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * e.facetJump F.1 x *
            dgJmp' hmesh F z_h_dg x) ∂μHE[d - 1]) =
      - ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
          wkpAvgFlux data hmesh (dgCellW2p z_h_dg) F x * e.facetJump F.1 x ∂μHE[d - 1] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_neg]; refine integral_congr_ae ?_
    have hs := ae_restrict_mem (μ := (μHE[d - 1] : Measure Euc[d]))
      (isClosed_simplexFace F.1.1 F.1.2).measurableSet
    filter_upwards [hs, dgAvgK'_eq_wkpAvgFlux_ae data hmesh z_h_dg F] with x hx havg
    have hj0 := hjmp_zh F hx
    dsimp only [Pi.zero_apply] at hj0
    rw [hj0, havg]; ring
  have hgal_dir : (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
              ((fun T ↦ uCells T - dgCellW2p ubar T) ⟨F.1.1,
                (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            dgValD' hmesh hpart F z_h_dg x -
          dgFluxD' data hmesh hpart F z_h_dg x * e.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * e.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F z_h_dg x) ∂μHE[d - 1]) =
      - ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
          cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (dgCellW2p z_h_dg ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
              (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_neg]; refine integral_congr_ae ?_
    have hs := ae_restrict_mem (μ := (μHE[d - 1] : Measure Euc[d]))
      (isClosed_simplexFace F.1.1 F.1.2).measurableSet
    filter_upwards [hs, dgFluxD'_eq_cellNormalFluxTrace_ae data hmesh hpart z_h_dg F]
      with x hx hflx
    have hv0 := hvalD_zh F hx
    dsimp only [Pi.zero_apply] at hv0
    rw [hv0, hflx]; ring
  have hgal' : (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (e.cell T) x * (z_h_dg.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), z_h_dg.cellGrad T x⟫)) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh (fun T ↦ uCells T - dgCellW2p ubar T) F x *
            dgJmp' hmesh F z_h_dg x -
          dgAvgK' data hmesh F z_h_dg x * e.facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * e.facetJump F.1 x *
            dgJmp' hmesh F z_h_dg x) ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
              ((fun T ↦ uCells T - dgCellW2p ubar T) ⟨F.1.1,
                (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            dgValD' hmesh hpart F z_h_dg x -
          dgFluxD' data hmesh hpart F z_h_dg x * e.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * e.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F z_h_dg x) ∂μHE[d - 1]) = 0 := hgal
  clear hgal; rename' hgal' => hgal
  rw [← hgal_vol, hgal_int, hgal_dir, brokenContBilinear_comm] at hgal
  linarith

private lemma l2_sq_eq_dual_ibp (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (γ₀ : ℝ) {p : ℕ}
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {ubar : BrokenDGSpace hmesh p} (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hz : IsWeakSolution (dualReactionDiffusionData data hmesh u ubar) hmesh hpart z)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (hzCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value z : Euc[d] → ℝ))
    (z_h : ConformingScalarFE hmesh p)
    (hz_h_dir : z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D) :
    let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
    let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
    let e_z := w1pToBrokenH1 hmesh z - brokenDGToBrokenH1 hmesh p z_h_dg
    let e_zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
      fun T ↦ zCells T - dgCellW2p z_h_dg T
    ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 =
      brokenContBilinear data hmesh e_z e -
        (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
          wkpAvgFlux data hmesh e_zCells F x * e.facetJump F.1 x ∂μHE[d - 1]) -
        (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
          cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (e_zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
              (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) := by
  classical
  let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
  let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  let e_z := w1pToBrokenH1 hmesh z - brokenDGToBrokenH1 hmesh p z_h_dg
  let e_zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
    fun T ↦ zCells T - dgCellW2p z_h_dg T
  have hz_id := l2_sq_eq_dual_ibp_z data hmesh hface hpart hz zCells hzCells
  have hgal_eq := l2_sq_eq_dual_ibp_gal data hmesh hface hpart γ₀ hu uCells huCells hubar
    z_h hz_h_dir
  have hsub_vol : brokenContBilinear data hmesh e_z e =
      brokenContBilinear data hmesh (w1pToBrokenH1 hmesh z) e -
        brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p z_h_dg) e :=
    brokenContBilinear_sub_left data hmesh (w1pToBrokenH1 hmesh z)
      (brokenDGToBrokenH1 hmesh p z_h_dg) e
  have hsub_int :
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh e_zCells F x * e.facetJump F.1 x ∂μHE[d - 1]) =
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh zCells F x * e.facetJump F.1 x ∂μHE[d - 1]) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh (dgCellW2p z_h_dg) F x * e.facetJump F.1 x ∂μHE[d - 1]) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hm_avg : ∀ c : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2,
        Integrable (fun x ↦ wkpAvgFlux data hmesh c F x * e.facetJump F.1 x)
          ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := fun c ↦ by
      have hf1 := cellNormalFluxTrace_memLp (data.cellK T1.1) F.1.1 F.1.2 (c T1)
      have hf2 := cellNormalFluxTrace_memLp (data.cellK T2.1) (hmesh.interiorPartner F.1).1
        (hmesh.interiorPartner F.1).2 (c T2)
      rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2
      exact (((hf1.const_mul (data.omegaPlus hmesh F.1)).sub
          (hf2.const_mul (data.omegaMinus hmesh F.1))).integrable_mul
        (e.memLp_facetJump F.1)).congr (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]; rw [wkpAvgFlux_eq']; ring)
    rw [← integral_sub (hm_avg zCells) (hm_avg (dgCellW2p z_h_dg))]
    refine integral_congr_ae ?_
    filter_upwards [wkpAvgFlux_sub_ae data hmesh zCells (dgCellW2p z_h_dg) F] with x hx
    change wkpAvgFlux data hmesh (fun T ↦ zCells T - dgCellW2p z_h_dg T) F x *
        e.facetJump F.1 x = _
    rw [hx]; ring
  have hsub_dir : (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (e_zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) =
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) -
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (dgCellW2p z_h_dg ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    have hm1 := (cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2
      (zCells T1)).integrable_mul
      (e.memLp_facetTrace T1 F.1.2)
    have hm2 := (cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2
      (dgCellW2p z_h_dg T1)).integrable_mul (e.memLp_facetTrace T1 F.1.2)
    have hint_eq : (∫ x in simplexFace F.1.1 F.1.2,
          cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1) x *
            e.facetTrace T1 F.1.2 x ∂μHE[d - 1]) -
          (∫ x in simplexFace F.1.1 F.1.2,
            cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (dgCellW2p z_h_dg T1) x *
              e.facetTrace T1 F.1.2 x ∂μHE[d - 1]) =
        ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1) x *
              e.facetTrace T1 F.1.2 x -
            cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (dgCellW2p z_h_dg T1) x *
              e.facetTrace T1 F.1.2 x) ∂μHE[d - 1] := (integral_sub hm1 hm2).symm
    change _ = (∫ x in simplexFace F.1.1 F.1.2, _ ∂μHE[d - 1]) -
      ∫ x in simplexFace F.1.1 F.1.2, _ ∂μHE[d - 1]
    rw [hint_eq]; refine integral_congr_ae ?_
    filter_upwards [cellNormalFluxTrace_sub_ae (data.cellK F.1.1) F.1.1 F.1.2
      (zCells T1) (dgCellW2p z_h_dg T1)] with x hx
    change cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1 - dgCellW2p z_h_dg T1) x *
        e.facetTrace T1 F.1.2 x = _
    rw [hx]; ring
  dsimp only at hz_id hgal_eq hsub_vol hsub_int hsub_dir ⊢
  rw [hz_id, hsub_vol, hsub_int, hsub_dir]
  linear_combination hgal_eq

private lemma brokenEnergyNormSq_le_dgEnergyNormSq' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (u : BrokenH1Fun hmesh) :
    brokenEnergyNormSq data hmesh u ≤ dgEnergyNormSq data hmesh Γ_D u := by
  rw [dgEnergyNormSq_def'', add_assoc]
  exact le_add_of_nonneg_right (add_nonneg
    (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1).le
      (faceDiam_pos hd F).le) (integral_nonneg fun _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le
      (faceDiam_pos hd F).le) (integral_nonneg fun _ ↦ sq_nonneg _)))

private lemma abs_brokenContBilinear_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (z e : BrokenH1Fun hmesh) :
    |brokenContBilinear data hmesh z e| ≤
      dgEnergyNorm data hmesh Γ_D z * dgEnergyNorm data hmesh Γ_D e := by
  have hz_nn := brokenEnergyNormSq_nonneg data hmesh z
  have he_nn := brokenEnergyNormSq_nonneg data hmesh e
  have hq : ∀ t : ℝ, 0 ≤ brokenEnergyNormSq data hmesh z +
      2 * t * brokenContBilinear data hmesh z e +
      t ^ 2 * brokenEnergyNormSq data hmesh e := fun t ↦ by
    have heq : brokenEnergyNormSq data hmesh (z + t • e) =
        brokenEnergyNormSq data hmesh z + 2 * t * brokenContBilinear data hmesh z e +
          t ^ 2 * brokenEnergyNormSq data hmesh e := by
      simp_rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hi1 := integrable_brokenCellInner data hmesh z z T
      have hi12 := integrable_brokenCellInner data hmesh z e T
      have hi2 := integrable_brokenCellInner data hmesh e e T
      have hsum1 : Integrable (fun x ↦ (data.μ * (TauCeti.W1p.value (z.cell T) x *
            TauCeti.W1p.value (z.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
              TauCeti.W1p.gradient (z.cell T) x⟫) +
            2 * t * (data.μ * (TauCeti.W1p.value (z.cell T) x *
              TauCeti.W1p.value (e.cell T) x) +
              ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
                TauCeti.W1p.gradient (e.cell T) x⟫))
          (volume.restrict (interior T.1.closedInterior)) :=
        hi1.add (hi12.const_mul (2 * t))
      rw [← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2),
        ← integral_add hi1 (hi12.const_mul (2 * t)),
        ← integral_add hsum1 (hi2.const_mul (t ^ 2))]
      refine integral_congr_ae ?_
      have hv : (TauCeti.W1p.value ((z + t • e).cell T) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (interior T.1.closedInterior)]
          fun x ↦ TauCeti.W1p.value (z.cell T) x + t * TauCeti.W1p.value (e.cell T) x := by
        rw [← coe_simplexOpen T.1]
        change (TauCeti.W1p.value (z.cell T + t • e.cell T) : Euc[d] → ℝ) =ᵐ[_] _
        filter_upwards [TauCeti.W1p.value_add_ae (z.cell T) (t • e.cell T),
          TauCeti.W1p.value_smul_ae t (e.cell T)] with x ha hs
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs; rw [ha, hs]
      have hg : (TauCeti.W1p.gradient ((z + t • e).cell T) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (interior T.1.closedInterior)]
          fun x ↦ TauCeti.W1p.gradient (z.cell T) x +
            t • TauCeti.W1p.gradient (e.cell T) x := by
        rw [← coe_simplexOpen T.1]
        change (TauCeti.W1p.gradient (z.cell T + t • e.cell T) : Euc[d] → Euc[d]) =ᵐ[_] _
        have hg_sm : TauCeti.W1p.gradient (t • e.cell T) =
            t • TauCeti.W1p.gradient (e.cell T) := by
          simpa only [← TauCeti.W1p.gradientL_apply] using
            map_smul TauCeti.W1p.gradientL t (e.cell T)
        rw [TauCeti.W1p.gradient_add, hg_sm]
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (z.cell T))
          (t • TauCeti.W1p.gradient (e.cell T)),
          Lp.coeFn_smul t (TauCeti.W1p.gradient (e.cell T))] with x ha hs
        dsimp only [Pi.add_apply, Pi.smul_apply] at ha hs; rw [ha, hs]
      filter_upwards [hv, hg] with x hxv hxg
      rw [hxv, hxg, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        data.kSymm T.1 T.2 (TauCeti.W1p.gradient (e.cell T) x)
          (TauCeti.W1p.gradient (z.cell T) x), real_inner_comm (TauCeti.W1p.gradient (e.cell T) x)]
      ring
    rw [← heq]; exact brokenEnergyNormSq_nonneg data hmesh (z + t • e)
  have hcs : |brokenContBilinear data hmesh z e| ≤
      Real.sqrt (brokenEnergyNormSq data hmesh z) *
        Real.sqrt (brokenEnergyNormSq data hmesh e) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hz_nn]
    exact Real.sqrt_le_sqrt (quad_discriminant_le' he_nn hq)
  rw [dgEnergyNorm_def'', dgEnergyNorm_def'']
  exact hcs.trans (mul_le_mul
    (Real.sqrt_le_sqrt (brokenEnergyNormSq_le_dgEnergyNormSq' data hd hmesh hpart z))
    (Real.sqrt_le_sqrt (brokenEnergyNormSq_le_dgEnergyNormSq' data hd hmesh hpart e))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma abs_wkpAvgFlux_brokenH1_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (e : BrokenH1Fun hmesh) :
    |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh zCells F x * e.facetJump F.1 x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]| ≤
      Real.sqrt 2 *
        Real.sqrt (∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) *
        dgEnergyNorm data hmesh Γ_D e := by
  classical
  have hcon_int := abs_sum_weighted_face_integral_le' (orientedInteriorFacets hmesh).attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ wkpAvgFlux data hmesh zCells F) (fun F ↦ e.facetJump F.1)
    (fun F _ ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      have hf1 := cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1)
      have hf2 := cellNormalFluxTrace_memLp (data.cellK T2.1)
        (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (zCells T2)
      rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2
      exact (((hf1.const_mul (data.omegaPlus hmesh F.1)).sub
        (hf2.const_mul (data.omegaMinus hmesh F.1))).integrable_sq).congr
        (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; rw [wkpAvgFlux_eq']; ring))
    (fun F _ ↦ (e.memLp_facetJump F.1).integrable_sq)
    (fun F _ ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      have hf1 := cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1)
      have hf2 := cellNormalFluxTrace_memLp (data.cellK T2.1)
        (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (zCells T2)
      rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2
      exact (((hf1.const_mul (data.omegaPlus hmesh F.1)).sub
        (hf2.const_mul (data.omegaMinus hmesh F.1))).integrable_mul
        (e.memLp_facetJump F.1)).congr (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]; rw [wkpAvgFlux_eq']; ring))
  have hcon_dir := abs_sum_weighted_face_integral_le' Γ_D.attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩))
    (fun F ↦ e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1⟩ F.1.2)
    (fun F _ ↦ (cellNormalFluxTrace_memLp _ _ _ _).integrable_sq)
    (fun F _ ↦ (e.memLp_facetTrace _ _).integrable_sq)
    (fun F _ ↦ (cellNormalFluxTrace_memLp _ _ _ _).integrable_mul (e.memLp_facetTrace _ _))
  simp only [inv_div] at hcon_int hcon_dir
  have hface_flux : ∀ (T : {S // S ∈ mesh}) (j : Fin (d + 1)),
      ∫ x in simplexFace T.1 j,
        (cellNormalFluxTrace (data.cellK T.1) T.1 j (zCells T) x) ^ 2 ∂μHE[d - 1] ≤
      data.deltaPlus (T.1, j) * ∫ x in simplexFace T.1 j,
        ⟪data.cellK T.1 (cellGradFacetTrace T.1 j (zCells T) x),
          cellGradFacetTrace T.1 j (zCells T) x⟫ ∂μHE[d - 1] := fun T j ↦ by
    have hfl := cellNormalFluxTrace_eq_inner_cellGradFacetTrace_ae data T j (zCells T)
    rw [integral_congr_ae (hfl.mono fun x hx ↦ congrArg (· ^ 2) hx), ← integral_const_mul]
    refine setIntegral_mono_on (((cellNormalFluxTrace_memLp (data.cellK T.1) T.1 j
      (zCells T)).integrable_sq).congr (hfl.mono fun x hx ↦ by dsimp only; rw [hx]))
      ((integrableOn_cellGradFacetTrace_K data T j (zCells T)).const_mul _)
      (isClosed_simplexFace T.1 j).measurableSet fun x _ ↦ ?_
    rw [mul_comm]; exact sq_inner_cellK_le' data T.2 _ (simplexOutwardNormal T.1 j)
  let φ : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then cellDiam F.1 * ∫ x in simplexFace F.1 F.2,
      ⟪data.cellK F.1 (cellGradFacetTrace F.1 F.2 (zCells ⟨F.1, hT⟩) x),
        cellGradFacetTrace F.1 F.2 (zCells ⟨F.1, hT⟩) x⟫ ∂μHE[d - 1]
    else 0
  have hφ_nn : ∀ F, 0 ≤ φ F := fun F ↦ by
    by_cases hT : F.1 ∈ mesh
    · simp only [φ, dite_eq_left hT]
      exact mul_nonneg (diam_closedInterior_pos F.1).le <| integral_nonneg fun x ↦
        (mul_nonneg (data.hkMin_pos F.1 hT).le (sq_nonneg _)).trans (data.hk_bounds F.1 hT _).1
    · simp only [φ, dite_eq_right hT, le_rfl]
  have hint_le : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1]) ≤
      2 * ∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F)) := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      φ F + φ (hmesh.interiorPartner F), Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, hT1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1, hT2⟩
    have hf1_m := cellNormalFluxTrace_memLp (data.cellK T1.1) F.1.1 F.1.2 (zCells T1)
    have hf2_m := cellNormalFluxTrace_memLp (data.cellK T2.1) (hmesh.interiorPartner F.1).1
      (hmesh.interiorPartner F.1).2 (zCells T2)
    rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2_m
    have havg_sq : ∫ x in simplexFace F.1.1 F.1.2,
          (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1] ≤
        2 * (data.omegaPlus hmesh F.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x) ^ 2 ∂μHE[d - 1] +
          data.omegaMinus hmesh F.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
              (hmesh.interiorPartner F.1).2 (zCells T2) x) ^ 2 ∂μHE[d - 1]) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (hf1_m.integrable_sq.const_mul _) (hf2_m.integrable_sq.const_mul _), ← integral_const_mul]
      refine setIntegral_mono_on (((hf1_m.const_mul (data.omegaPlus hmesh F.1)).sub
          (hf2_m.const_mul (data.omegaMinus hmesh F.1))).integrable_sq.congr
        (.of_forall fun x ↦ by
            dsimp only [Pi.sub_apply]; rw [wkpAvgFlux_eq']; ring))
        (((hf1_m.integrable_sq.const_mul _).add (hf2_m.integrable_sq.const_mul _)).const_mul _)
        (isClosed_simplexFace F.1.1 F.1.2).measurableSet fun x _ ↦ ?_
      rw [wkpAvgFlux_eq']
      nlinarith [sq_nonneg (data.omegaPlus hmesh F.1 *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x +
        data.omegaMinus hmesh F.1 *
          cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
            (hmesh.interiorPartner F.1).2 (zCells T2) x)]
    have htr1 := hface_flux T1 F.1.2
    have htr2 : ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
            (hmesh.interiorPartner F.1).2 (zCells T2) x) ^ 2 ∂μHE[d - 1] ≤
        data.deltaPlus (hmesh.interiorPartner F.1) *
          ∫ x in simplexFace (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2,
            ⟪data.cellK T2.1 (cellGradFacetTrace (hmesh.interiorPartner F.1).1
                (hmesh.interiorPartner F.1).2 (zCells T2) x),
              cellGradFacetTrace (hmesh.interiorPartner F.1).1
                (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1] := by
      have h := hface_flux T2 (hmesh.interiorPartner F.1).2
      conv_lhs at h => rw [← (hmesh.interiorPartner_spec hF).2.1]
      exact h
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1
    have hw_sum := data.sigmaF_interior_weighted_sq hmesh hF
    have hmn1 : 0 ≤ data.omegaMinus hmesh F.1 ^ 2 * data.deltaMinus hmesh F.1 :=
      mul_nonneg (sq_nonneg _) (data.deltaMinus_pos hmesh hF).le
    have hmn2 : 0 ≤ data.omegaPlus hmesh F.1 ^ 2 * data.deltaPlus F.1 :=
      mul_nonneg (sq_nonneg _) (data.deltaPlus_pos hT1).le
    have hw1_le : data.omegaPlus hmesh F.1 ^ 2 * data.deltaPlus F.1 /
        data.sigmaF hmesh F.1 ≤ 1 := (div_le_one hsig).mpr (by linarith)
    have hw2_le : data.omegaMinus hmesh F.1 ^ 2 * data.deltaMinus hmesh F.1 /
        data.sigmaF hmesh F.1 ≤ 1 := (div_le_one hsig).mpr (by linarith)
    have hG1_nn : 0 ≤ ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
          cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1] :=
      integral_nonneg fun x ↦
        (mul_nonneg (data.hkMin_pos T1.1 hT1).le (sq_nonneg _)).trans (data.hk_bounds T1.1 hT1 _).1
    have hG2_nn : 0 ≤ ∫ x in simplexFace (hmesh.interiorPartner F.1).1
          (hmesh.interiorPartner F.1).2,
        ⟪data.cellK T2.1 (cellGradFacetTrace (hmesh.interiorPartner F.1).1
            (hmesh.interiorPartner F.1).2 (zCells T2) x),
          cellGradFacetTrace (hmesh.interiorPartner F.1).1
            (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1] :=
      integral_nonneg fun x ↦
        (mul_nonneg (data.hkMin_pos T2.1 hT2).le (sq_nonneg _)).trans (data.hk_bounds T2.1 hT2 _).1
    have hfd1 := faceDiam_le_cellDiam F.1.1 F.1.2
    have hfd2 : faceDiam F.1 ≤ cellDiam (hmesh.interiorPartner F.1).1 := by
      rw [← faceDiam_partner hmesh hF]; exact faceDiam_le_cellDiam _ _
    have hdm_eq : data.deltaMinus hmesh F.1 = data.deltaPlus (hmesh.interiorPartner F.1) :=
      (data.deltaPlus_partner hmesh hF).symm
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1]
        ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) * (2 * (data.omegaPlus hmesh F.1 ^ 2 *
            (data.deltaPlus F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
                cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1]) +
            data.omegaMinus hmesh F.1 ^ 2 * (data.deltaMinus hmesh F.1 *
              ∫ x in simplexFace (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2,
                ⟪data.cellK T2.1 (cellGradFacetTrace (hmesh.interiorPartner F.1).1
                    (hmesh.interiorPartner F.1).2 (zCells T2) x),
                  cellGradFacetTrace (hmesh.interiorPartner F.1).1
                    (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1]))) :=
          mul_le_mul_of_nonneg_left (havg_sq.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left htr1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (by rw [hdm_eq]; exact htr2) (sq_nonneg _)))
            (by norm_num))) (div_nonneg hdiam.le hsig.le)
      _ = 2 * ((data.omegaPlus hmesh F.1 ^ 2 * data.deltaPlus F.1 / data.sigmaF hmesh F.1) *
            (faceDiam F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
                cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1]) +
            (data.omegaMinus hmesh F.1 ^ 2 * data.deltaMinus hmesh F.1 / data.sigmaF hmesh F.1) *
            (faceDiam F.1 * ∫ x in simplexFace (hmesh.interiorPartner F.1).1
                (hmesh.interiorPartner F.1).2,
              ⟪data.cellK T2.1 (cellGradFacetTrace (hmesh.interiorPartner F.1).1
                  (hmesh.interiorPartner F.1).2 (zCells T2) x),
                cellGradFacetTrace (hmesh.interiorPartner F.1).1
                  (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1])) := by
          field_simp [hsig.ne']
      _ ≤ 2 * (1 * (cellDiam F.1.1 * ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
              cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1]) +
            1 * (cellDiam (hmesh.interiorPartner F.1).1 *
              ∫ x in simplexFace (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2,
                ⟪data.cellK T2.1 (cellGradFacetTrace (hmesh.interiorPartner F.1).1
                    (hmesh.interiorPartner F.1).2 (zCells T2) x),
                  cellGradFacetTrace (hmesh.interiorPartner F.1).1
                    (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1])) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul hw1_le (mul_le_mul_of_nonneg_right hfd1 hG1_nn)
              (mul_nonneg hdiam.le hG1_nn) zero_le_one)
            (mul_le_mul hw2_le (mul_le_mul_of_nonneg_right hfd2 hG2_nn)
              (mul_nonneg hdiam.le hG2_nn) zero_le_one)) (by norm_num)
      _ = 2 * (φ F.1 + φ (hmesh.interiorPartner F.1)) := by
          dsimp only [φ, T1, T2]; simp only [dite_eq_left hT1, dite_eq_left hT2, one_mul]
  have hdir_le : (∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x) ^ 2
          ∂μHE[d - 1]) ≤ 2 * ∑ F ∈ Γ_D, φ F := by
    rw [← Finset.sum_attach Γ_D φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hT := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, hT⟩
    have hFb := hpart.subset_dirichlet F.2
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    have hsig_eq : data.sigmaF hmesh F.1 = data.deltaPlus F.1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hdiam := faceDiam_pos hd F.1; have hfd := faceDiam_le_cellDiam F.1.1 F.1.2
    have hdp := data.deltaPlus_pos hT
    have hG_nn : 0 ≤ ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
          cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1] :=
      integral_nonneg fun x ↦
        (mul_nonneg (data.hkMin_pos T1.1 hT).le (sq_nonneg _)).trans (data.hk_bounds T1.1 hT _).1
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1) x) ^ 2 ∂μHE[d - 1]
        ≤ (faceDiam F.1 / data.deltaPlus F.1) * (data.deltaPlus F.1 *
            ∫ x in simplexFace F.1.1 F.1.2,
              ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
                cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1]) := by
          rw [hsig_eq]
          exact mul_le_mul_of_nonneg_left (hface_flux T1 F.1.2) (div_nonneg hdiam.le hdp.le)
      _ = faceDiam F.1 * ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK T1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x),
              cellGradFacetTrace F.1.1 F.1.2 (zCells T1) x⟫ ∂μHE[d - 1] := by
          field_simp [hdp.ne']
      _ ≤ 2 * φ F.1 := by
          simp only [φ, dite_eq_left hT]
          nlinarith [mul_le_mul_of_nonneg_right hfd hG_nn,
            mul_nonneg (diam_closedInterior_pos F.1.1).le hG_nn]
  have hflux_sum : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x) ^ 2
          ∂μHE[d - 1]) ≤
      2 * ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T) := by
    have hsp := sum_interior_partner_add_dirichlet_face_le hmesh hpart φ hφ_nn
    have hmesh_eq : ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), φ (T.1, i) =
        ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T) := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hcg : cellGradBoundaryNormSq data T (zCells T) = ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i,
            ⟪data.cellK T.1 (cellGradFacetTrace T.1 i (zCells T) x),
              cellGradFacetTrace T.1 i (zCells T) x⟫ ∂μHE[d - 1] := rfl
      rw [hcg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [φ, dite_eq_left T.2]
    calc (∑ F ∈ (orientedInteriorFacets hmesh).attach,
            (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
              (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1]) +
          (∑ F ∈ Γ_D.attach,
            (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
              (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
                (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x) ^ 2
              ∂μHE[d - 1])
        ≤ 2 * ∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F)) +
            2 * ∑ F ∈ Γ_D, φ F := add_le_add hint_le hdir_le
      _ = 2 * ((∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F))) +
            ∑ F ∈ Γ_D, φ F) := by ring
      _ ≤ 2 * ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), φ (T.1, i) :=
            mul_le_mul_of_nonneg_left hsp (by norm_num)
      _ = 2 * ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T) :=
            congrArg (2 * ·) hmesh_eq
  have hjump_sum : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (e.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (e.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
            ∂μHE[d - 1]) ≤ dgEnergyNormSq data hmesh Γ_D e := by
    rw [dgEnergyNormSq_def'']
    have hi : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (e.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) =
        ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e.facetJump F x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
        (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e.facetJump F x) ^ 2 ∂μHE[d - 1]
    have hd' : (∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (e.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
            ∂μHE[d - 1]) =
        ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e.facetJump F x) ^ 2 ∂μHE[d - 1] := by
      rw [← Finset.sum_attach Γ_D fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (e.facetJump F x) ^ 2 ∂μHE[d - 1]]
      refine Finset.sum_congr rfl fun F _ ↦
        congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_))
      have hFb := hpart.subset_dirichlet F.2
      have hni : F.1 ∉ interiorMeshFacets Ω mesh := fun hI ↦
        (mem_interiorMeshFacets_iff.mp hI).2 (mem_boundaryMeshFacets_iff.mp hFb).2
      dsimp only; rw [facetJump_def', dite_eq_right hni, dite_eq_left hFb]
    rw [hi, hd', add_assoc]
    exact le_add_of_nonneg_left (brokenEnergyNormSq_nonneg data hmesh e)
  have h1_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
        (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (faceDiam_pos hd F.1).le
      (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh F.2)).1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ ∑ F ∈ Γ_D.attach,
      (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
        (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x) ^ 2
        ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (faceDiam_pos hd F.1).le
      (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet F.2)).1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h3_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (e.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h4_nn : 0 ≤ ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
      ∫ x in simplexFace F.1.1 F.1.2, (e.facetTrace ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
        ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc _ ≤ Real.sqrt _ * Real.sqrt _ + Real.sqrt _ * Real.sqrt _ :=
        (abs_add_le _ _).trans (add_le_add hcon_int hcon_dir)
    _ ≤ Real.sqrt (_ + _) * Real.sqrt (_ + _) := sqrt_pair_cs h1_nn h2_nn h3_nn h4_nn
    _ ≤ Real.sqrt (2 * ∑ T ∈ mesh.attach,
            cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) *
          Real.sqrt (dgEnergyNormSq data hmesh Γ_D e) :=
        mul_le_mul (Real.sqrt_le_sqrt hflux_sum) (Real.sqrt_le_sqrt hjump_sum)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by norm_num), ← dgEnergyNorm_def'']

end AubinNitsche

section MainL2Prediction

/-- **Aubin–Nitsche $L^2$ error bound for the Step-1 prediction solution `\bar{u}_h`**
(`\eqref{eq_error_L2_pre}`): under broken $H^2$-regularity `\eqref{eq_H2_z}` of the dual
problem `\eqref{eq_model_z}`,
`‖u - \bar{u}_h‖_{L^2(Ω)}^2 ≤ C C_{reg}^2 (h^2 β / K_{\min}^2) *`
`∑_T h_T^{2p} β_T |u|_{H^{p+1}(T)}^2`. -/
theorem l2_error_prediction_le (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hd3 : d ≤ 3) (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        ∀ {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
          (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
          (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
          (_hconn : ∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
            IsFacetConnectedAt Ω mesh (T.principalNode α))
          {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution data hmesh hpart u →
          ∀ (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpens T.1) 2 (p + 1)),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpens T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {ubar : BrokenDGSpace hmesh p}, IsPredictionSol data hmesh hpart γ₀ p ubar →
          ∀ {C_reg : ℝ}, 0 ≤ C_reg →
          ∀ {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution (dualReactionDiffusionData data hmesh u ubar) hmesh hpart z →
          ∀ (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpen T.1)]
              (TauCeti.W1p.value z : Euc[d] → ℝ)) →
          (∑ T ∈ mesh.attach, sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 ≤
            C_reg ^ 2 * (data.kMin hmesh)⁻¹ ^ 2 *
              ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) →
          ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 ≤
            C * C_reg ^ 2 * (simplexMeshDiam mesh ^ 2 * betaMax data mesh /
                data.kMin hmesh ^ 2) *
              ∑ T ∈ mesh.attach,
                cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
                  sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
  obtain ⟨γ_min, hγ_pos, hpre⟩ := lemma_dG_convergence d p hd hp σ
  obtain ⟨C_int, hCint_pos, hint⟩ := dual_lagrange_interpolant_approx (d := d) hd3 hp σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_pre, hCpre_pos, hpre_bd⟩ := hpre γ₀ hγ₀
  let C := 3 * C_int * C_pre ^ 2
  refine ⟨C, by positivity, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data hconn {u} hu
      uCells huCells {ubar} hubar {C_reg} hCreg {z} hz zCells hzCells hreg ↦ ?_⟩
  let L2 := ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2
  have hL2_nn : 0 ≤ L2 := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hL2_zero : L2 = 0
  · change L2 ≤ _
    rw [hL2_zero]
    have hβ_nn := betaMax_nonneg data
    have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach,
        cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
      Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg
        (pow_nonneg (diam_closedInterior_pos T.1).le _) (betaCell_pos data T.2).le) (sq_nonneg _)
    positivity
  have hL2_pos : 0 < L2 := lt_of_le_of_ne hL2_nn (Ne.symm hL2_zero)
  obtain ⟨z_h, hz_h_dir, hzh_approx⟩ :=
    hint hmesh hface hpart data hconn hz.1 zCells hzCells
  let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
  let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  let e_z := w1pToBrokenH1 hmesh z - brokenDGToBrokenH1 hmesh p z_h_dg
  let e_zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
    fun T ↦ zCells T - dgCellW2p z_h_dg T
  let uCells2 : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
    fun T ↦ wkpOpensToOpen T.1 2 (lowerOrderN (simplexOpens T.1) (by omega : 2 ≤ p + 1)
      (uCells T))
  have huCells2 : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells2 T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ) := fun T ↦ by
    dsimp only [uCells2]
    rw [value_wkpOpensToOpen, value_lowerOrderN, coe_simplexOpen T.1, ← coe_simplexOpens T.1]
    exact huCells T
  have hibp := l2_sq_eq_dual_ibp data hmesh hface hpart γ₀ hu uCells2 huCells2 hubar hz
    zCells hzCells z_h hz_h_dir
  dsimp only at hibp
  have hvol_le := abs_brokenContBilinear_le data hd hmesh hpart e_z e
  have hcon_le := abs_wkpAvgFlux_brokenH1_le data hd hmesh hpart e_zCells e
  have hL2_le_norms : L2 ≤ dgEnergyNorm data hmesh Γ_D e *
      (dgEnergyNorm data hmesh Γ_D e_z + Real.sqrt 2 * Real.sqrt (∑ T ∈ mesh.attach,
        cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T))) := by
    have hab : L2 = |brokenContBilinear data hmesh e_z e -
        (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
          wkpAvgFlux data hmesh e_zCells F x * e.facetJump F.1 x ∂μHE[d - 1] +
          ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
            cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (e_zCells ⟨F.1.1,
              (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
              e.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
                (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1])| := by
      rw [← abs_of_nonneg hL2_nn]; dsimp only [L2]; rw [hibp]; congr 1
      dsimp only [e, z_h_dg, e_z, e_zCells]; ring
    rw [hab]
    calc |brokenContBilinear data hmesh e_z e - _|
        ≤ |brokenContBilinear data hmesh e_z e| + |_| := abs_sub _ _
      _ ≤ dgEnergyNorm data hmesh Γ_D e_z * dgEnergyNorm data hmesh Γ_D e +
            Real.sqrt 2 * Real.sqrt (∑ T ∈ mesh.attach,
              cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T)) *
              dgEnergyNorm data hmesh Γ_D e := add_le_add hvol_le hcon_le
      _ = _ := by ring
  have hsum_bd_nn : 0 ≤ ∑ T ∈ mesh.attach,
      cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T) :=
    Finset.sum_nonneg fun T _ ↦ mul_nonneg (diam_closedInterior_pos T.1).le
      (cellGradBoundaryNormSq_nonneg data T _)
  have hpair_sq :
      (dgEnergyNorm data hmesh Γ_D e_z + Real.sqrt 2 * Real.sqrt (∑ T ∈ mesh.attach,
        cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T))) ^ 2 ≤
      3 * (dgEnergyNormSq data hmesh Γ_D e_z +
        ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T)) := by
    have h2 := Real.sq_sqrt hsum_bd_nn
    have h1 := Real.sq_sqrt (dgEnergyNormSq_nonneg data hmesh hpart e_z)
    rw [dgEnergyNorm_def'']
    nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt (dgEnergyNormSq data hmesh Γ_D e_z) -
      Real.sqrt (∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T))),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hzh_cell_le : dgEnergyNormSq data hmesh Γ_D e_z +
        ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T) ≤
      C_int * (simplexMeshDiam mesh ^ 2 * betaMax data mesh) *
        (C_reg ^ 2 * (data.kMin hmesh)⁻¹ ^ 2 * L2) := by
    have hterm : ∑ T ∈ mesh.attach,
          (data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
            sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 ≤
        (simplexMeshDiam mesh ^ 2 * betaMax data mesh) *
          ∑ T ∈ mesh.attach, sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
            (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun T _ ↦ ?_
      have hdiam := le_simplexMeshDiam T.2
      have hdiam_nn := (diam_closedInterior_pos T.1).le
      have hβ := betaCell_le_betaMax data T.2
      have hcoef : data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2 ≤
          simplexMeshDiam mesh ^ 2 * betaMax data mesh := by
        calc data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2
            = cellDiam T.1 ^ 2 * betaCell data T.1 := by dsimp only [betaCell]; ring
          _ ≤ simplexMeshDiam mesh ^ 2 * betaMax data mesh :=
              mul_le_mul (pow_le_pow_left₀ hdiam_nn hdiam 2) hβ
                (betaCell_pos data T.2).le (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    calc dgEnergyNormSq data hmesh Γ_D e_z +
          ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (e_zCells T)
        ≤ C_int * ∑ T ∈ mesh.attach,
            (data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
              sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
                (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := hzh_approx
      _ ≤ C_int * ((simplexMeshDiam mesh ^ 2 * betaMax data mesh) *
            ∑ T ∈ mesh.attach, sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) :=
          mul_le_mul_of_nonneg_left hterm hCint_pos.le
      _ ≤ C_int * ((simplexMeshDiam mesh ^ 2 * betaMax data mesh) *
            (C_reg ^ 2 * (data.kMin hmesh)⁻¹ ^ 2 * L2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreg
            (mul_nonneg (sq_nonneg _) (betaMax_nonneg data))) hCint_pos.le
      _ = _ := by ring
  have hpre_e := hpre_bd hmesh hface hpart data hu uCells huCells hubar
  have hpre_sq : dgEnergyNormSq data hmesh Γ_D e ≤
      C_pre ^ 2 * ∑ T ∈ mesh.attach,
        cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
      Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (add_nonneg
        (mul_nonneg data.hμ.le (sq_nonneg _))
        ((data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)))
        (pow_nonneg (diam_closedInterior_pos T.1).le _)) (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (dgEnergyNorm_nonneg data hmesh e) hpre_e 2
    rw [dgEnergyNorm_def'', Real.sq_sqrt (dgEnergyNormSq_nonneg data hmesh hpart e), mul_pow,
      Real.sq_sqrt hsum_nn] at hsq
    refine hsq.trans_eq (congrArg (C_pre ^ 2 * ·) (Finset.sum_congr rfl fun T _ ↦ ?_))
    dsimp only [betaCell]; ring
  have hL2_sq : L2 ^ 2 ≤ dgEnergyNormSq data hmesh Γ_D e *
      (3 * (C_int * (simplexMeshDiam mesh ^ 2 * betaMax data mesh) *
        (C_reg ^ 2 * (data.kMin hmesh)⁻¹ ^ 2 * L2))) := by
    have h1 := pow_le_pow_left₀ hL2_nn hL2_le_norms 2
    rw [mul_pow, dgEnergyNorm_def'', Real.sq_sqrt (dgEnergyNormSq_nonneg data hmesh hpart e)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hpair_sq.trans (mul_le_mul_of_nonneg_left hzh_cell_le (by norm_num)))
      (dgEnergyNormSq_nonneg data hmesh hpart e))
  have hL2_mul : L2 * L2 ≤
      dgEnergyNormSq data hmesh Γ_D e *
        (3 * C_int * C_reg ^ 2 *
          (simplexMeshDiam mesh ^ 2 * betaMax data mesh / data.kMin hmesh ^ 2)) * L2 := by
    rw [← sq]
    refine hL2_sq.trans_eq ?_
    rw [inv_pow, div_eq_mul_inv]; ring
  have hL2_div := le_of_mul_le_mul_right hL2_mul hL2_pos
  calc L2 ≤ dgEnergyNormSq data hmesh Γ_D e *
        (3 * C_int * C_reg ^ 2 * (simplexMeshDiam mesh ^ 2 * betaMax data mesh /
          data.kMin hmesh ^ 2)) := hL2_div
    _ ≤ (C_pre ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) *
        (3 * C_int * C_reg ^ 2 * (simplexMeshDiam mesh ^ 2 * betaMax data mesh /
          data.kMin hmesh ^ 2)) :=
        mul_le_mul_of_nonneg_right hpre_sq (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (div_nonneg (mul_nonneg (sq_nonneg _) (betaMax_nonneg data)) (sq_nonneg _)))
    _ = _ := by dsimp only [C]; ring

end MainL2Prediction

end Papers.arxiv_2611_13588

end
