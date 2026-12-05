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

public import Papers.arxiv_2611_13588.AposterioriEfficiency
public import Papers.arxiv_2611_13588.AposterioriFaceEfficiency
public import Papers.arxiv_2611_13588.AposterioriReliability

/-!
# Neumann Efficiency, Penalty Bounds, and Lemma `lemma_reliability_sta`

Completes Lemma `lemma_reliability_sta` (Eqs. (4.17), (4.20), and (4.2)–(4.3)):
1. Neumann boundary flux residual efficiency (`etaNCellSq_efficiency_arbitrary`).
2. Interior and Dirichlet penalty jump residual bounds (`etaiCellSq_efficiency_arbitrary`,
   `etaDCellSq_efficiency_arbitrary`).
3. Combined local and global efficiency (`eta0CellSq_efficiency_arbitrary`,
   `lemma_reliability_sta_efficiency`) and the full two-sided reliability–efficiency theorem
   `lemma_reliability_sta`, under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalDefs

private lemma alpha2CellSq_def'' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha2CellSq data T = (data.kMaxCell T + data.μ * cellDiam T ^ 2) / data.kMinCell T := rfl

private lemma alpha4CellSq_def'' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha4CellSq data T = (data.kMaxCell T / cellDiam T) * alpha3Cell data T ^ 2 := rfl

private lemma etaNCellSq_def'' {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaNCellSq data hmesh hpart p v T =
      alpha3Cell data T.1 ^ 2 * ∑ F ∈ (cellNeumannFacets Γ_N T.1).attach,
        let hF := hpart.subset_neumann (Iff.mp mem_cellNeumannFacets_iff F.2).1
        ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp hF).1⟩ x), simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2
            ∂μHE[d - 1] := rfl

private lemma etaiCellSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaiCellSq data hmesh p v T =
      ((alpha2CellSq data T.1 + alpha4CellSq data T.1) / 2) *
        ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
          let hF := orientedInteriorFacets_subset hmesh
            (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((v.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
              (v.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ :
                Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := rfl

private lemma etaDCellSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaDCellSq data hmesh hpart p v T =
      (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
        ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach,
          let hF := hpart.subset_dirichlet (Iff.mp mem_cellDirichletFacets_iff F.2).1
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((v.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
              data.gD x) ^ 2 ∂μHE[d - 1] := rfl

private lemma eta0CellSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (ubar : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    eta0CellSq data hmesh hpart p ubar T =
      etaRCellSq data hmesh p ubar T + etaJCellSq data hmesh p ubar T +
        etaNCellSq data hmesh hpart p ubar T +
        data.chiK hmesh * (etaiCellSq data hmesh p ubar T + etaDCellSq data hmesh hpart p ubar T) :=
  rfl

private lemma eta0Sq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (ubar : BrokenDGSpace hmesh p) :
    eta0Sq data hmesh hpart p ubar =
      ∑ T ∈ mesh.attach, eta0CellSq data hmesh hpart p ubar T := rfl

private lemma dataOscSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) :
    dataOscSq data hmesh p = ∑ T ∈ mesh.attach, dataOscCellSq data hmesh p T := rfl

private lemma dgCellEnergyNormSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_D' : Finset (MeshSimplex[d] × Fin (d + 1))) (T : {S // S ∈ mesh})
    (v : BrokenH1Fun hmesh) :
    dgCellEnergyNormSq data hmesh Γ_D' T v =
      cellEnergyNormSq data hmesh T v +
        (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] +
        ∑ F ∈ cellDirichletFacets Γ_D' T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := rfl

private lemma contRhs_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) :
    contRhs data hmesh hpart v =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value (v.cell T) x) +
        ∑ F ∈ Γ_N.attach, ∫ x in simplexFace F.1.1 F.1.2,
          data.gN x * v.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ F.1.2 x
            ∂μHE[d - 1] :=
  rfl

private lemma brokenContBilinear_def''' {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v w : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh v w =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (v.cell T) x * TauCeti.W1p.value (w.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
            TauCeti.W1p.gradient (w.cell T) x⟫ := rfl

private lemma integrable_cell_inner {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (w : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) {g : Euc[d] → ℝ}
    (hg : MemLp g 2 (volume.restrict T.1.closedInterior))
    (hgg : MemLp (gradient g) 2 (volume.restrict T.1.closedInterior)) :
    Integrable (fun x ↦
      data.μ * (TauCeti.W1p.value (w.cell T) x * g x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (w.cell T) x), gradient g x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
  have hv1 : MemLp (TauCeti.W1p.value (w.cell T) : Euc[d] → ℝ) 2
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact Lp.memLp _
  have hg1 : MemLp (TauCeti.W1p.gradient (w.cell T) : Euc[d] → Euc[d]) 2
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact Lp.memLp _
  have hsub := Measure.restrict_mono (interior_subset (s := T.1.closedInterior)) (le_refl volume)
  exact ((hv1.integrable_mul (hg.mono_measure hsub)).const_mul _).add
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1
      ((data.cellK T.1).comp_memLp' hg1) (hgg.mono_measure hsub)))

end LocalDefs

/-! ### 1. Neumann Boundary Flux Residual Efficiency (`etaNCellSq`) -/

section NeumannFaceEfficiency

private lemma cell_err_diff_integral {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) {k : ℕ} {g : Euc[d] → ℝ}
    (hg_mem : g ∈ Module.polyFunSubmodule Euc[d] k) :
    (∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x * g x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            gradient g x⟫) -
      (∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * g x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
            gradient g x⟫) =
      ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (((w1pToBrokenH1 hmesh u -
            brokenDGToBrokenH1 hmesh p v).cell T)) x * g x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (((w1pToBrokenH1 hmesh u -
              brokenDGToBrokenH1 hmesh p v).cell T)) x), gradient g x⟫ := by
  obtain ⟨hg_cont, hgg_cont⟩ := polyFun_cont_and_grad_cont hg_mem
  have hiu := integrable_cell_inner data hmesh (w1pToBrokenH1 hmesh u) T
    (memLp_closedInterior_continuous hg_cont) (memLp_closedInterior_continuous hgg_cont)
  have hiv := integrable_cell_inner data hmesh (brokenDGToBrokenH1 hmesh p v) T
    (memLp_closedInterior_continuous hg_cont) (memLp_closedInterior_continuous hgg_cont)
  rw [← integral_sub hiu hiv]
  refine integral_congr_ae ?_
  have hce : (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v).cell T =
      (w1pToBrokenH1 hmesh u).cell T - (brokenDGToBrokenH1 hmesh p v).cell T := rfl
  have hv : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u -
        brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      fun x ↦ TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x -
        TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x := by
    rw [← coe_simplexOpen T.1, hce]; exact TauCeti.W1p.value_sub_ae _ _
  have hg : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u -
        brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (interior T.1.closedInterior)]
      fun x ↦ TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x -
        TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x := by
    rw [← coe_simplexOpen T.1, hce, TauCeti.W1p.gradient_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hv, hg] with x hxv hxg
  rw [hxv, hxg, map_sub, inner_sub_left]; ring

private lemma etaN_face_id_alg {S A V B R E C gN_int K_int : ℝ}
    (hS : S = gN_int - K_int) (hW : A = R + gN_int)
    (hI : V = B + K_int) (hD : A - V = E) (hC : C = R - B) :
    S = E - C := by linarith

private lemma etaN_r_mem {d p : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (b : MeshSimplex[d] × Fin (d + 1)) {rN : Euc[d] → ℝ}
    (hrN_mem : rN ∈ Module.polyFunSubmodule Euc[d] p) :
    (fun x ↦ rN x - ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal b.1 b.2⟫) ∈
      Module.polyFunSubmodule Euc[d] p := by
  have hgrad_coord : ∀ m : Fin d,
      (fun y ↦ (v.cellGrad T y).ofLp m) ∈ Module.polyFunSubmodule Euc[d] p := fun m ↦ by
    have heq : (fun y ↦ (v.cellGrad T y).ofLp m) =
        fun y ↦ ⟪gradient (v.cellPoly T : Euc[d] → ℝ) y, EuclideanSpace.single m 1⟫ := by
      ext y; rw [BrokenDGSpace.cellGrad_def, EuclideanSpace.inner_single_right]; simp
    rw [heq]; exact poly_inner_grad_mem (v.cellPoly T) (EuclideanSpace.single m 1)
  have hK_poly : (fun y ↦ ⟪data.cellK T.1 (v.cellGrad T y),
      simplexOutwardNormal b.1 b.2⟫) ∈ Module.polyFunSubmodule Euc[d] p := by
    have hexp : (fun y ↦ ⟪data.cellK T.1 (v.cellGrad T y), simplexOutwardNormal b.1 b.2⟫) =
        ∑ m : Fin d, ⟪data.cellK T.1 (EuclideanSpace.single m 1),
          simplexOutwardNormal b.1 b.2⟫ • (fun y ↦ (v.cellGrad T y).ofLp m) := by
      ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hvec : v.cellGrad T y = ∑ m : Fin d, (v.cellGrad T y).ofLp m •
          (EuclideanSpace.single m (1 : ℝ) : Euc[d]) := by
        ext k; simp [WithLp.ofLp_sum, Pi.single_apply]
      conv_lhs => rw [hvec, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, inner_smul_left, real_inner_comm]; simp [mul_comm]
    rw [hexp]; exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hgrad_coord m)
  exact Submodule.sub_mem _ hrN_mem hK_poly

private lemma etaN_face_identity {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    {b : MeshSimplex[d] × Fin (d + 1)} (hb : b ∈ Γ_N) (hbT : b.1 = T.1)
    {rN : Euc[d] → ℝ} (hrN_mem : rN ∈ Module.polyFunSubmodule Euc[d] p)
    (hrN_eq : EqOn data.gN rN (simplexFace b.1 b.2)) :
    let r : Euc[d] → ℝ := fun x ↦
      rN x - ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal b.1 b.2⟫
    let g : Euc[d] → ℝ := fun x ↦ simplexFaceBubble b.1 b.2 x * faceNormalExtend b.1 b.2 r x
    let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
    ∫ x in simplexFace b.1 b.2, simplexFaceBubble b.1 b.2 x * r x ^ 2 ∂μHE[d - 1] =
      (∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value (err.cell T) x * g x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x), gradient g x⟫) -
        ∫ x in T.1.closedInterior, cellResidual data v T x * g x := by
  classical
  have hbb := hpart.subset_neumann hb
  let r : Euc[d] → ℝ := fun x ↦
    rN x - ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal b.1 b.2⟫
  have hr_mem : r ∈ Module.polyFunSubmodule Euc[d] p := etaN_r_mem data hmesh v T b hrN_mem
  let g : Euc[d] → ℝ := fun x ↦ simplexFaceBubble b.1 b.2 x * faceNormalExtend b.1 b.2 r x
  have hg_mem : g ∈ Module.polyFunSubmodule Euc[d] (d + p) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule b.1 b.2)
      (faceNormalExtend_mem_polyFunSubmodule b.1 b.2 hr_mem)
  let ψ_fun : Euc[d] → ℝ := Set.indicator b.1.closedInterior g
  have hψ_mem : ψ_fun ∈ lagrangeSimplexSubmodule Ω mesh (d + p) :=
    neumannFaceBubble_mem_lagrange hmesh hface hbb hr_mem
  let ψ_fe : ConformingScalarFE hmesh (d + p) := toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩
  let ψ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := scalarFEToW1p hmesh ψ_fe
  let r_cell : {S // S ∈ mesh} → Euc[d] → ℝ := fun S ↦ if S = T then g else 0
  have hr_cell_mem : ∀ S, r_cell S ∈ Module.polyFunSubmodule Euc[d] (d + p) := fun S ↦ by
    dsimp only [r_cell]; split_ifs
    · exact hg_mem
    · exact Submodule.zero_mem _
  have hr_cell_eq : ∀ S, EqOn (ψ_fe : Euc[d] → ℝ) (r_cell S) S.1.closedInterior :=
      fun S x hx ↦ by
    change toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩ x = _
    rw [toConformingScalarFE_apply_of_mem_closure hmesh ⟨ψ_fun, hψ_mem⟩
      (hmesh.closedInterior_subset_closure S.2 hx)]
    dsimp only [r_cell, ψ_fun]
    by_cases hST : S = T
    · subst hST; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact Set.indicator_of_mem (hbT.symm ▸ hx) g
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST]
      have hne : S.1 ≠ b.1 := fun h ↦ hST (Subtype.ext (h.trans hbT))
      by_cases hxb : x ∈ b.1.closedInterior
      · rw [Set.indicator_of_mem hxb g]; dsimp only [g]
        rw [simplexFaceBubble_eq_zero_of_not_all_face_vertices hface
          (mem_boundaryMeshFacets_iff.mp hbb).1 S.2 b.2
          (boundaryFacet_not_all_face_vertices hmesh hface hbb S.2 hne) hxb hx, zero_mul]; rfl
      · exact Set.indicator_of_notMem hxb g
  obtain ⟨hψ_val, hψ_grad, hψ_tr⟩ :=
    scalarFEToW1p_cell_test_eq hmesh ψ_fe r_cell hr_cell_mem hr_cell_eq
  have hψ_bnd_face : ∀ S : {S // S ∈ mesh}, ∀ j : Fin (d + 1),
      (S = T → j ≠ b.2 → EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace S.1 j)) ∧
      (S ≠ T → EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace S.1 j)) := fun S j ↦
    ⟨fun hS hj x hx ↦ (hr_cell_eq S hx.1).trans (by
      subst hS; dsimp only [r_cell, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hbT,
        simplexFaceBubble_eq_zero_of_mem_simplexFace_of_ne hj hx, zero_mul]; rfl),
     fun hS x hx ↦ (hr_cell_eq S hx.1).trans (by
      dsimp only [r_cell]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS])⟩
  have hψ_dir_zero : ∀ f ∈ Γ_D, EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace f.1 f.2) :=
    fun f hf x hx ↦ by
      have hfb := hpart.subset_dirichlet hf
      let Sf : {S // S ∈ mesh} := ⟨f.1, (mem_boundaryMeshFacets_iff.mp hfb).1⟩
      by_cases hST : Sf = T
      · have hj : f.2 ≠ b.2 := fun hfe ↦ by
          have hfeq : f = b := Prod.ext ((congrArg Subtype.val hST).trans hbT.symm) hfe
          exact Finset.disjoint_left.mp hpart.disjoint hf (hfeq ▸ hb)
        exact (hψ_bnd_face Sf f.2).1 hST hj hx
      · exact (hψ_bnd_face Sf f.2).2 hST hx
  have hψ_dir : ψ ∈ dirichletZeroSubmodule hmesh hpart :=
    scalarFEToW1p_mem_dirichletZero hmesh hpart hψ_dir_zero
  have hweak := hu.2 ψ hψ_dir
  have hrhs_split : contRhs data hmesh hpart (w1pToBrokenH1 hmesh ψ) =
      (∫ x in T.1.closedInterior, data.f x * g x) +
        ∫ x in simplexFace b.1 b.2, data.gN x * g x ∂μHE[d - 1] := by
    rw [contRhs_def'', ← Finset.add_sum_erase _ _ (Finset.mem_attach _ T),
      ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨b, hb⟩)]
    have hrest_v : ∑ S ∈ mesh.attach.erase T,
        ∫ x in interior S.1.closedInterior,
          data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ integral_eq_zero_of_ae ?_
      have hSne := (Finset.mem_erase.mp hS).1
      filter_upwards [hψ_val S] with x hx
      have hx0 : TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := by
        rw [hx]; dsimp only [r_cell]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSne]; rfl
      rw [hx0, mul_zero]; rfl
    have hrest_n : ∑ F ∈ Γ_N.attach.erase ⟨b, hb⟩,
        ∫ x in simplexFace F.1.1 F.1.2, data.gN x * (w1pToBrokenH1 hmesh ψ).facetTrace
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
          F.1.2 x ∂μHE[d - 1] = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ integral_eq_zero_of_ae ?_
      have hFne : F.1 ≠ b := fun h ↦ (Finset.mem_erase.mp hF).1 (Subtype.ext h)
      let SF : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
      filter_upwards [hψ_tr SF F.1.2,
        ae_restrict_mem (isClosed_simplexFace F.1.1 F.1.2).measurableSet] with x htx hfx
      have h0 : (ψ_fe : Euc[d] → ℝ) x = 0 := by
        by_cases hST : SF = T
        · have hj : F.1.2 ≠ b.2 := fun hj ↦
            hFne (Prod.ext ((congrArg Subtype.val hST).trans hbT.symm) hj)
          exact (hψ_bnd_face SF F.1.2).1 hST hj hfx
        · exact (hψ_bnd_face SF F.1.2).2 hST hfx
      rw [htx, h0, mul_zero]; rfl
    rw [hrest_v, hrest_n, add_zero, add_zero]
    congr 1
    · rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      refine integral_congr_ae ?_
      filter_upwards [hψ_val T] with x hx
      have hx1 : TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) x = g x := by
        rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hx1]
    · refine integral_congr_ae ?_
      let Sb : {S // S ∈ mesh} := ⟨b.1, (mem_boundaryMeshFacets_iff.mp hbb).1⟩
      have hSbT : Sb = T := Subtype.ext hbT
      have htr_b := hψ_tr Sb b.2
      filter_upwards [htr_b, ae_restrict_mem (isClosed_simplexFace b.1 b.2).measurableSet] with
          x hx hfx
      have heq : (ψ_fe : Euc[d] → ℝ) x = g x :=
        (hr_cell_eq Sb hfx.1).trans (by
          dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hSbT h])
      rw [hx, heq]
  have hlhs_split : contBilinear data hmesh u ψ =
      ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x * g x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            gradient g x⟫ := by
    change brokenContBilinear data hmesh (w1pToBrokenH1 hmesh u) (w1pToBrokenH1 hmesh ψ) = _
    rw [brokenContBilinear_def''', ← Finset.add_sum_erase _ _ (Finset.mem_attach _ T)]
    have hrest : ∑ S ∈ mesh.attach.erase T,
        ∫ x in interior S.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell S) x *
              TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x) +
            ⟪data.cellK S.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell S) x),
              TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) x⟫ = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ integral_eq_zero_of_ae ?_
      have hSne := (Finset.mem_erase.mp hS).1
      filter_upwards [hψ_val S, hψ_grad S] with x hxv hxg
      have hx0 : TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := by
        rw [hxv]; dsimp only [r_cell]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSne]; rfl
      have hg0 : TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := by
        rw [hxg]; dsimp only [r_cell]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSne]; simp
      rw [hx0, hg0, mul_zero, mul_zero, inner_zero_right, add_zero]; rfl
    rw [hrest, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [hψ_val T, hψ_grad T] with x hxv hxg
    have hx1 : TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) x = g x := by
      rw [hxv]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hg1 : TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) x = gradient g x := by
      rw [hxg]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact congrArg₂ (· + ·) (congrArg (data.μ * ·) (congrArg (_ * ·) hx1)) (congrArg _ hg1)
  let gT : Euc[d] → ℝ := fun x ↦ simplexFaceBubble T.1 b.2 x * faceNormalExtend T.1 b.2 r x
  have hgT_eq : gT = g := by dsimp only [gT, g]; rw [hbT]
  have hv_ibp := cell_brokenDG_ibp_single_face data v T b.2 (hgT_eq ▸ hg_mem)
    ((w1pToBrokenH1 hmesh ψ).cell T)
    (by filter_upwards [hψ_val T] with x hx
        rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hgT_eq])
    (by filter_upwards [hψ_grad T] with x hx
        rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hgT_eq])
    (by change (w1pToBrokenH1 hmesh ψ).facetTrace T b.2 =ᵐ[
            μHE[d - 1].restrict (simplexFace T.1 b.2)] gT
        filter_upwards [hψ_tr T b.2,
          ae_restrict_mem (isClosed_simplexFace T.1 b.2).measurableSet] with x hx hfx
        exact hx.trans ((hr_cell_eq T hfx.1).trans (by
          dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hgT_eq])))
    (fun j hj ↦ by
      change (w1pToBrokenH1 hmesh ψ).facetTrace T j =ᵐ[
          μHE[d - 1].restrict (simplexFace T.1 j)] 0
      filter_upwards [hψ_tr T j,
        ae_restrict_mem (isClosed_simplexFace T.1 j).measurableSet] with x hx hfx
      exact hx.trans ((hψ_bnd_face T j).1 rfl hj hfx))
  have herr_diff := cell_err_diff_integral data hmesh u v T hg_mem
  have hsurf_eq :
      ∫ x in simplexFace b.1 b.2, simplexFaceBubble b.1 b.2 x * r x ^ 2 ∂μHE[d - 1] =
      (∫ x in simplexFace b.1 b.2, data.gN x * g x ∂μHE[d - 1]) -
        ∫ x in simplexFace T.1 b.2,
          ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 b.2⟫ * gT x
            ∂μHE[d - 1] := by
    rw [hbT, hgT_eq]
    have : Fact (d - 1 ≤ d) := ⟨Nat.sub_le d 1⟩
    obtain ⟨hg_cont, _⟩ := polyFun_cont_and_grad_cont hg_mem
    have hgN_int :
        IntegrableOn (fun x ↦ data.gN x * g x) (simplexFace T.1 b.2) μHE[d - 1] := by
      have hcomp : IntegrableOn (fun x ↦ rN x * g x) (simplexFace T.1 b.2) μHE[d - 1] :=
        integrableOn_face_continuous ((polyFun_cont_and_grad_cont hrN_mem).1.mul hg_cont)
      refine hcomp.congr_fun (fun x hx ↦ ?_) (isClosed_simplexFace T.1 b.2).measurableSet
      rw [hrN_eq (hbT.symm ▸ hx)]
    have hK_int : IntegrableOn (fun x ↦
        ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 b.2⟫ * g x)
        (simplexFace T.1 b.2) μHE[d - 1] :=
      integrableOn_face_continuous
        ((((data.cellK T.1).continuous.comp (dg_grad_cont v T)).inner continuous_const).mul
          hg_cont)
    rw [← integral_sub hgN_int hK_int]
    refine setIntegral_congr_fun (isClosed_simplexFace T.1 b.2).measurableSet fun x hx ↦ ?_
    have hxb : x ∈ simplexFace b.1 b.2 := hbT.symm ▸ hx
    have hfn := faceNormalExtend_eqOn_simplexFace b.1 b.2 r hxb
    dsimp only [g] at hfn ⊢
    rw [hfn]
    dsimp only [r]
    rw [hrN_eq hxb, hbT]
    ring
  have hres_split : ∫ x in T.1.closedInterior, cellResidual data v T x * g x =
      (∫ x in T.1.closedInterior, data.f x * g x) -
        ∫ x in T.1.closedInterior,
          (data.μ * (v.cellPoly T : Euc[d] → ℝ) x -
            BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) * g x := by
    obtain ⟨hg_cont, _⟩ := polyFun_cont_and_grad_cont hg_mem
    have hf_T : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
    have hfg : IntegrableOn (fun x ↦ data.f x * g x) T.1.closedInterior :=
      hf_T.integrable_mul (memLp_closedInterior_continuous hg_cont)
    have hvg : IntegrableOn (fun x ↦ (data.μ * (v.cellPoly T : Euc[d] → ℝ) x -
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) * g x) T.1.closedInterior :=
      integrableOn_closedInterior_continuous
        ((((continuous_const.mul (dg_poly_cont v T)).sub
          (polyFun_cont_and_grad_cont
            (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T)).1)).mul hg_cont)
    rw [← integral_sub hfg hvg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (data.f x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
      data.μ * (v.cellPoly T : Euc[d] → ℝ) x) * g x = _
    ring
  have hweak' := hweak
  rw [hlhs_split, hrhs_split] at hweak'
  rw [hgT_eq] at hv_ibp hsurf_eq
  exact etaN_face_id_alg hsurf_eq hweak' hv_ibp herr_diff hres_split

private lemma etaN_single_facet_bound (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      (v : BrokenDGSpace hmesh p) → (T : {S // S ∈ mesh}) →
      {b : MeshSimplex[d] × Fin (d + 1)} → (hb : b ∈ Γ_N) → (hbT : b.1 = T.1) →
      {rN : Euc[d] → ℝ} → (hrN_mem : rN ∈ Module.polyFunSubmodule Euc[d] p) →
      EqOn data.gN rN (simplexFace b.1 b.2) →
      alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace b.1 b.2,
          (data.gN x - ⟪data.cellK b.1 (v.cellGrad T x),
            simplexOutwardNormal b.1 b.2⟫) ^ 2 ∂μHE[d - 1] ≤
        C * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (cellEnergyNormSq data hmesh T (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
            dataOscCellSq data hmesh p T) := by
  obtain ⟨c_f, hcf_pos, hcf⟩ := exists_faceBubble_l2_coercive d p
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_faceBubble_bulk_bound d p σ
  obtain ⟨C_r, hCr_pos, hCr⟩ := alpha1_cellResidual_sq_le d p σ
  let C_geom : ℝ := (C_f / c_f) ^ 2 * (2 * Real.sqrt (σ / 2) + 1) ^ 2 * 8 * max 1 C_r
  refine ⟨C_geom, by positivity, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data {u} hu v T
      {b} hb hbT {rN} hrN_mem hrN_eq ↦ ?_⟩
  rcases b with ⟨b₁, bi⟩
  dsimp only at hbT
  subst hbT
  let r : Euc[d] → ℝ := fun x ↦
    rN x - ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 bi⟫
  have hr_mem : r ∈ Module.polyFunSubmodule Euc[d] p :=
    etaN_r_mem data hmesh v T (T.1, bi) hrN_mem
  let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  have hface_id := etaN_face_identity hmesh hface hpart data hu v T hb rfl hrN_mem hrN_eq
  dsimp only at hface_id
  have hTF : cellDiam T.1 ≤ (σ / 2) * faceDiam (T.1, bi) :=
    cellDiam_le_shapeReg_faceDiam hd (hmesh.isShapeRegularSimplex T.2) bi
  have hFT : faceDiam (T.1, bi) ≤ cellDiam T.1 := by
    change Metric.diam (simplexFace T.1 bi) ≤ Metric.diam T.1.closedInterior
    exact Metric.diam_mono (fun _ h ↦ h.1) (isCompact_closedInterior T.1).isBounded
  have hpair := cell_faceBubble_pairing_le data hmesh v err T T (T.1, bi) hTF hFT
    hCf_pos hCr_pos (fun hS i r' hr' ↦ hCf (hmesh.isShapeRegularSimplex hS) i r' hr')
    (hCr hmesh hpart data hu v T) bi hr_mem
  dsimp only at hpair
  have hr_eq_int : ∫ x in simplexFace T.1 bi,
        (data.gN x - ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 bi⟫) ^ 2
          ∂μHE[d - 1] =
      ∫ x in simplexFace T.1 bi, (r x) ^ 2 ∂μHE[d - 1] := by
    refine setIntegral_congr_fun (isClosed_simplexFace T.1 bi).measurableSet fun x hx ↦ ?_
    dsimp only [r]; rw [hrN_eq hx]
  have hcoerc := hcf T.1 bi r hr_mem
  rw [hr_eq_int]
  let R_norm := Real.sqrt (∫ x in simplexFace T.1 bi, (r x) ^ 2 ∂μHE[d - 1])
  let E := cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T
  have hE_nn : 0 ≤ E := add_nonneg (cellEnergyNormSq_nonneg data hmesh T err)
    (dataOscCellSq_nonneg data hmesh p T)
  have ha3_nn : 0 ≤ alpha3Cell data T.1 := by
    change 0 ≤ min _ _
    exact le_min (Real.sqrt_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hsqrt_le : c_f * (alpha3Cell data T.1 * R_norm) ^ 2 ≤
      C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
        ((2 * Real.sqrt (σ / 2) + 1) *
          (Real.sqrt (data.chiK hmesh) +
            Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
        Real.sqrt E * (alpha3Cell data T.1 * R_norm) := by
    have hc_eq : c_f * (alpha3Cell data T.1 * R_norm) ^ 2 =
        alpha3Cell data T.1 ^ 2 *
          (c_f * ∫ x in simplexFace T.1 bi, (r x) ^ 2 ∂μHE[d - 1]) := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
    rw [hc_eq]
    calc alpha3Cell data T.1 ^ 2 * (c_f * ∫ x in simplexFace T.1 bi, (r x) ^ 2 ∂μHE[d - 1])
        ≤ alpha3Cell data T.1 ^ 2 *
            ∫ x in simplexFace T.1 bi, simplexFaceBubble T.1 bi x * r x ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_left hcoerc (sq_nonneg _)
      _ = alpha3Cell data T.1 * (alpha3Cell data T.1 *
            |∫ x in simplexFace T.1 bi,
              simplexFaceBubble T.1 bi x * r x ^ 2 ∂μHE[d - 1]|) := by
          rw [abs_of_nonneg ((mul_nonneg hcf_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)).trans
            hcoerc)]; ring
      _ ≤ alpha3Cell data T.1 *
            (C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
              ((2 * Real.sqrt (σ / 2) + 1) *
                (Real.sqrt (data.chiK hmesh) +
                  Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
              Real.sqrt E * R_norm) := by
          rw [hface_id]
          exact mul_le_mul_of_nonneg_left hpair ha3_nn
      _ = _ := by ring
  have hlin : c_f * (alpha3Cell data T.1 * R_norm) ≤
      C_f * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
        ((2 * Real.sqrt (σ / 2) + 1) *
          (Real.sqrt (data.chiK hmesh) +
            Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
        Real.sqrt E := by
    by_cases hR0 : alpha3Cell data T.1 * R_norm = 0
    · rw [hR0, mul_zero]; positivity
    · have hR_pos : 0 < alpha3Cell data T.1 * R_norm :=
        lt_of_le_of_ne (mul_nonneg ha3_nn (Real.sqrt_nonneg _)) (Ne.symm hR0)
      rw [sq, ← mul_assoc] at hsqrt_le
      exact le_of_mul_le_mul_right hsqrt_le hR_pos
  have hsq1 : (alpha3Cell data T.1 * R_norm) ^ 2 ≤
      ((C_f / c_f) * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
        ((2 * Real.sqrt (σ / 2) + 1) *
          (Real.sqrt (data.chiK hmesh) +
            Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
        Real.sqrt E) ^ 2 := by
    have hdiv : alpha3Cell data T.1 * R_norm ≤
        (C_f / c_f) * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
          ((2 * Real.sqrt (σ / 2) + 1) *
            (Real.sqrt (data.chiK hmesh) +
              Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
          Real.sqrt E := by
      have h1 : alpha3Cell data T.1 * R_norm ≤ _ / c_f := (le_div_iff₀' hcf_pos).mpr hlin
      refine h1.trans_eq ?_; ring
    exact pow_le_pow_left₀ (mul_nonneg ha3_nn (Real.sqrt_nonneg _)) hdiv 2
  have hM_sq : (Real.sqrt (data.chiK hmesh) +
        Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω) ^ 2 ≤
      2 * (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) := by
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
    have hmu_nn : 0 ≤ data.μ / data.kMin hmesh := div_nonneg data.hμ.le (data.kMin_pos hmesh).le
    nlinarith [sq_nonneg (Real.sqrt (data.chiK hmesh) -
        Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω),
      Real.sq_sqrt hchi_nn, Real.sq_sqrt hmu_nn]
  have hLHS : alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace T.1 bi, (r x) ^ 2 ∂μHE[d - 1] =
      (alpha3Cell data T.1 * R_norm) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hLHS]
  refine hsq1.trans ?_
  have hC1 : (1 + Real.sqrt C_r) ^ 2 ≤ 4 * max 1 C_r := by
    have hle : Real.sqrt C_r ≤ Real.sqrt (max 1 C_r) := Real.sqrt_le_sqrt (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ Real.sqrt (max 1 C_r) := Real.one_le_sqrt.mpr (le_max_left _ _)
    calc (1 + Real.sqrt C_r) ^ 2
        ≤ (2 * Real.sqrt (max 1 C_r)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hle, h1]) 2
      _ = 4 * max 1 C_r := by
          rw [mul_pow, Real.sq_sqrt (zero_le_one.trans (le_max_left (1 : ℝ) C_r))]; ring
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
  have hE_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_nn
  have hsq2 : ((C_f / c_f) * (1 + Real.sqrt C_r) * Real.sqrt (data.chiK hmesh) *
          ((2 * Real.sqrt (σ / 2) + 1) *
            (Real.sqrt (data.chiK hmesh) +
              Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω)) *
          Real.sqrt E) ^ 2 =
      ((C_f / c_f) ^ 2 * (2 * Real.sqrt (σ / 2) + 1) ^ 2) *
        ((1 + Real.sqrt C_r) ^ 2 * (Real.sqrt (data.chiK hmesh)) ^ 2 *
          ((Real.sqrt (data.chiK hmesh) +
              Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω) ^ 2 *
            (Real.sqrt E) ^ 2)) := by ring
  have hinner :
      (1 + Real.sqrt C_r) ^ 2 * (Real.sqrt (data.chiK hmesh)) ^ 2 *
          ((Real.sqrt (data.chiK hmesh) +
              Real.sqrt (data.μ / data.kMin hmesh) * Metric.diam Ω) ^ 2 *
            (Real.sqrt E) ^ 2) ≤
      (4 * max 1 C_r) * data.chiK hmesh *
          (2 * (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E) := by
    rw [Real.sq_sqrt hchi_nn, hE_sq]
    exact mul_le_mul (mul_le_mul hC1 le_rfl hchi_nn (by positivity))
      (mul_le_mul_of_nonneg_right hM_sq hE_nn) (by positivity) (by positivity)
  have hfin : ((C_f / c_f) ^ 2 * (2 * Real.sqrt (σ / 2) + 1) ^ 2) *
        ((4 * max 1 C_r) * data.chiK hmesh *
          (2 * (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E)) =
      C_geom * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E := by
    dsimp only [C_geom]; ring
  exact hsq2.symm ▸ (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq hfin

/-- Local Neumann boundary flux residual efficiency bound (Eq. (4.17)):
for `d ≥ 2`, piecewise polynomial Neumann data `g_N` on `Γ_N`, `v ∈ BrokenDGSpace hmesh p`,
and `T : {S // S ∈ mesh}`,
`etaNCellSq data hmesh hpart p v T ≤ C * χ_K * (χ_K + (μ / k_min) diam(Ω)^2) *
(‖u - v‖_{E,T}^2 + osc_T(f)^2)`. -/
theorem etaNCellSq_efficiency_arbitrary (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      (∀ b ∈ Γ_N,
        ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gN r (simplexFace b.1 b.2)) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      (v : BrokenDGSpace hmesh p) → (T : {S // S ∈ mesh}) →
      etaNCellSq data hmesh hpart p v T ≤
        C * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (cellEnergyNormSq data hmesh T
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
            dataOscCellSq data hmesh p T) := by
  obtain ⟨C_N, hCN_pos, hCN⟩ := etaN_single_facet_bound d p hd σ
  refine ⟨(d + 1 : ℝ) * C_N, by positivity, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart
      data hgN {u} hu v T ↦ ?_⟩
  let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  let E := cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T
  have hE_nn : 0 ≤ E := add_nonneg (cellEnergyNormSq_nonneg data hmesh T err)
    (dataOscCellSq_nonneg data hmesh p T)
  have hcard : (cellNeumannFacets Γ_N T.1).card ≤ d + 1 := by
    refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq
      (Finset.card_fin _)
    intro F1 hF1 F2 hF2 hEq
    exact Prod.ext (((mem_cellNeumannFacets_iff.mp hF1).2).trans
      (mem_cellNeumannFacets_iff.mp hF2).2.symm) hEq
  rw [etaNCellSq_def'', Finset.mul_sum]
  have hterm : ∀ F ∈ (cellNeumannFacets Γ_N T.1).attach,
      alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_neumann (mem_cellNeumannFacets_iff.mp F.2).1)).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1] ≤
        C_N * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E := fun F _ ↦ by
    have hFc := mem_cellNeumannFacets_iff.mp F.2
    obtain ⟨rN, hrN_mem, hrN_eq⟩ := hgN F.1 hFc.1
    have hbd := hCN hmesh hface hpart data hu v T hFc.1 hFc.2 hrN_mem hrN_eq
    have hT_eq : (⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_neumann hFc.1)).1⟩ : {S // S ∈ mesh}) = T := Subtype.ext hFc.2
    simpa only [hT_eq] using hbd
  calc ∑ F ∈ (cellNeumannFacets Γ_N T.1).attach,
        alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_neumann (mem_cellNeumannFacets_iff.mp F.2).1)).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]
      ≤ ∑ _ ∈ (cellNeumannFacets Γ_N T.1).attach,
          (C_N * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E) :=
        Finset.sum_le_sum fun F hF ↦ hterm F hF
    _ = ((cellNeumannFacets Γ_N T.1).card : ℝ) *
          (C_N * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    _ ≤ (d + 1 : ℝ) *
          (C_N * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) * E) := by
        have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
        have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
          add_nonneg hchi_nn (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le)
            (sq_nonneg _))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

end NeumannFaceEfficiency

/-! ### 2. Penalty Jump Bounds, Combined Local Efficiency, and `lemma_reliability_sta` -/

section CombinedPredictionEfficiency

private lemma alpha2_add_alpha4_le {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) :
    alpha2CellSq data T.1 + alpha4CellSq data T.1 ≤
      2 * (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) := by
  have hkminT := data.hkMin_pos T.1 T.2
  have hkminG := data.kMin_pos hmesh
  have hdiamT := diam_closedInterior_pos T.1
  have hdiam_le : cellDiam T.1 ≤ Metric.diam Ω := cellDiam_le_diam_domain hmesh T.2
  have ha2 : alpha2CellSq data T.1 ≤
      data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 := by
    rw [alpha2CellSq_def'', add_div, ReactionDiffusionData.chiK_def]
    refine add_le_add ?_ ?_
    · exact div_le_div₀ ((data.cell_le_kMax hmesh T.2).trans' (hkminT.le.trans
        (data.kMinCell_le_kMaxCell T.2))) (data.cell_le_kMax hmesh T.2) hkminG
        (data.kMin_le_cell hmesh T.2)
    · rw [mul_div_right_comm]
      exact mul_le_mul
        (div_le_div_of_nonneg_left data.hμ.le hkminG (data.kMin_le_cell hmesh T.2))
        (pow_le_pow_left₀ hdiamT.le hdiam_le 2) (sq_nonneg _)
        (div_nonneg data.hμ.le hkminG.le)
  have ha4 : alpha4CellSq data T.1 ≤ data.chiK hmesh := by
    rw [alpha4CellSq_def'', ReactionDiffusionData.chiK_def]
    have ha3_sq : alpha3Cell data T.1 ^ 2 ≤ cellDiam T.1 / data.kMinCell T.1 := by
      have hmin : alpha3Cell data T.1 ≤ Real.sqrt (cellDiam T.1 / data.kMinCell T.1) := by
        change min _ _ ≤ _; exact min_le_left _ _
      have ha3_nn : 0 ≤ alpha3Cell data T.1 := by
        change 0 ≤ min _ _
        exact le_min (Real.sqrt_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      calc alpha3Cell data T.1 ^ 2
          ≤ Real.sqrt (cellDiam T.1 / data.kMinCell T.1) ^ 2 := pow_le_pow_left₀ ha3_nn hmin 2
        _ = cellDiam T.1 / data.kMinCell T.1 :=
            Real.sq_sqrt (div_nonneg hdiamT.le hkminT.le)
    calc (data.kMaxCell T.1 / cellDiam T.1) * alpha3Cell data T.1 ^ 2
        ≤ (data.kMaxCell T.1 / cellDiam T.1) * (cellDiam T.1 / data.kMinCell T.1) :=
          mul_le_mul_of_nonneg_left ha3_sq (div_nonneg
            (hkminT.le.trans (data.kMinCell_le_kMaxCell T.2)) hdiamT.le)
      _ = data.kMaxCell T.1 / data.kMinCell T.1 := by
          have hcd_ne : cellDiam T.1 ≠ 0 := hdiamT.ne'
          field_simp [hcd_ne]
      _ ≤ data.kMax hmesh / data.kMin hmesh :=
          div_le_div₀ ((data.cell_le_kMax hmesh T.2).trans' (hkminT.le.trans
            (data.kMinCell_le_kMaxCell T.2))) (data.cell_le_kMax hmesh T.2) hkminG
            (data.kMin_le_cell hmesh T.2)
  linarith [mul_nonneg (div_nonneg data.hμ.le hkminG.le) (sq_nonneg (Metric.diam Ω))]

/-- Local interior and Dirichlet penalty jump bounds (Eq. (4.20)):
`etaiCellSq data hmesh p v T + etaDCellSq data hmesh hpart p v T ≤
2 * (χ_K + (μ / k_min) diam(Ω)^2) * dgCellEnergyNormSq data hmesh Γ_D T (u - v)`. -/
theorem etai_add_etaD_cellSq_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaiCellSq data hmesh p v T + etaDCellSq data hmesh hpart p v T ≤
      2 * (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        dgCellEnergyNormSq data hmesh Γ_D T
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) := by
  let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  have ha24 := alpha2_add_alpha4_le data hmesh T
  have ha24_nn : 0 ≤ alpha2CellSq data T.1 + alpha4CellSq data T.1 := by
    have hkminT := data.hkMin_pos T.1 T.2
    rw [alpha2CellSq_def'', alpha4CellSq_def'']
    exact add_nonneg (div_nonneg (add_nonneg (hkminT.le.trans (data.kMinCell_le_kMaxCell T.2))
      (mul_nonneg data.hμ.le (sq_nonneg _))) hkminT.le)
      (mul_nonneg (div_nonneg (hkminT.le.trans (data.kMinCell_le_kMaxCell T.2))
        (diam_closedInterior_pos T.1).le) (sq_nonneg _))
  have hi_eq : etaiCellSq data hmesh p v T =
      (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
        ((1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) := by
    rw [etaiCellSq_def'', ← Finset.sum_attach (cellOrientedInteriorFacets hmesh T.1)
      (fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1])]
    have hcongr : ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        (let hF := orientedInteriorFacets_subset hmesh
          (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
        (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          ((v.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
            (v.cellPoly ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ :
              Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]) =
        ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      dsimp only
      have hFor := ((mem_cellOrientedInteriorFacets_iff hmesh).mp F.2).1
      have hF := orientedInteriorFacets_subset hmesh hFor
      refine congrArg (_ * ·) (integral_congr_ae ?_)
      have hj1 := facetJump_w1pToBrokenH1_interior_ae hmesh u hF
      have hj2 := facetJump_brokenDGToBrokenH1_ae v ⟨F.1, hFor⟩
      have hjs :=
        brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u) (brokenDGToBrokenH1 hmesh p v) F.1
      filter_upwards [hj1, hj2, hjs] with x hx1 hx2 hxs
      dsimp only [err]; rw [hxs, hx1, hx2]; simp only [Pi.zero_apply, zero_sub, neg_sq]; rfl
    rw [hcongr]; ring
  have hD_eq : etaDCellSq data hmesh hpart p v T =
      (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
        ∑ F ∈ cellDirichletFacets Γ_D T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    rw [etaDCellSq_def'', ← Finset.sum_attach (cellDirichletFacets Γ_D T.1)
      (fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1])]
    congr 1; refine Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only
    have hFD := (mem_cellDirichletFacets_iff.mp F.2).1
    have hFb := hpart.subset_dirichlet hFD
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh :=
      Finset.disjoint_left.mp (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh) hFb
    have hj_u : (w1pToBrokenH1 hmesh u).facetJump F.1 =ᵐ[
        (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)] data.gD := by
      filter_upwards [hu.1 ⟨F.1, hFD⟩] with x hx
      rw [facetJump_boundary _ hnot hFb]; exact hx
    have hj_v : (brokenDGToBrokenH1 hmesh p v).facetJump F.1 =ᵐ[
        (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)]
        (v.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ : Euc[d] → ℝ) := by
      filter_upwards [facetTrace_brokenDGToBrokenH1_ae v
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.1.2] with x hx
      rw [facetJump_boundary _ hnot hFb]; exact hx
    have hjs := brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u) (brokenDGToBrokenH1 hmesh p v) F.1
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [hj_u, hj_v, hjs] with x hx1 hx2 hxs
    dsimp only [err]; rw [hxs, hx1, hx2]; ring
  have hsum_pen :
      ((1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] +
        ∑ F ∈ cellDirichletFacets Γ_D T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) ≤
      dgCellEnergyNormSq data hmesh Γ_D T err := by
    rw [dgCellEnergyNormSq_def'', add_assoc]
    exact le_add_of_nonneg_left (cellEnergyNormSq_nonneg data hmesh T err)
  have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
        (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] +
      ∑ F ∈ cellDirichletFacets Γ_D T.1,
        (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun F hF ↦ ?_))
      (Finset.sum_nonneg fun F hF ↦ ?_)
    · exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh ((mem_cellOrientedInteriorFacets_iff hmesh).mp
          hF).1)).1).le
        (faceDiam_pos hd F).le) (integral_nonneg fun _ ↦ sq_nonneg _)
    · exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hF).1)).1).le
        (faceDiam_pos hd F).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hi_eq, hD_eq, ← mul_add]
  exact mul_le_mul ha24 hsum_pen hpen_nn (ha24_nn.trans ha24)

/-- Local efficiency of the full Step-1 indicator `eta0CellSq` for any `v ∈ BrokenDGSpace hmesh p`
(Eq. (4.3) local version):
`eta0CellSq data hmesh hpart p v T ≤ C * χ_K * (χ_K + (μ / k_min) diam(Ω)^2) *
∑_{T' ∈ \calT_T} (‖u - v‖_{dG,T'}^2 + osc_{T'}(f)^2)`. -/
theorem eta0CellSq_efficiency_arbitrary (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      (∀ b ∈ Γ_N,
        ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gN r (simplexFace b.1 b.2)) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      (v : BrokenDGSpace hmesh p) → (T : {S // S ∈ mesh}) →
      eta0CellSq data hmesh hpart p v T ≤
        C * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T' ∈ cellFacePatch hmesh T,
            (dgCellEnergyNormSq data hmesh Γ_D T'
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
              dataOscCellSq data hmesh p T') := by
  obtain ⟨C_R, hCR_pos, hCR⟩ := etaRCellSq_efficiency_arbitrary d p σ
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := etaJCellSq_efficiency_arbitrary d p hd σ
  obtain ⟨C_N, hCN_pos, hCN⟩ := etaNCellSq_efficiency_arbitrary d p hd σ
  refine ⟨C_R + C_J + C_N + 2, by positivity, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data
      hgN {u} hu v T ↦ ?_⟩
  let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  let φ : {S // S ∈ mesh} → ℝ := fun T' ↦
    dgCellEnergyNormSq data hmesh Γ_D T' err + dataOscCellSq data hmesh p T'
  have hcell_le_dg : ∀ T', cellEnergyNormSq data hmesh T' err ≤
      dgCellEnergyNormSq data hmesh Γ_D T' err :=
    fun T' ↦ cellEnergyNormSq_le_dgCellEnergyNormSq data hmesh hpart T' err
  have hφ_nn : ∀ T', 0 ≤ φ T' := fun T' ↦
    add_nonneg (dgCellEnergyNormSq_nonneg data hmesh hpart T' err)
      (dataOscCellSq_nonneg data hmesh p T')
  have hT_le_patch : φ T ≤ ∑ T' ∈ cellFacePatch hmesh T, φ T' :=
    Finset.single_le_sum (fun T' _ ↦ hφ_nn T') (self_mem_cellFacePatch hmesh T)
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hM_ge1 : 1 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    hchi_ge1.trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _)))
  have hratio_le : data.kMaxCell T.1 / data.kMinCell T.1 ≤ data.chiK hmesh := by
    rw [ReactionDiffusionData.chiK_def]
    exact div_le_div₀ ((data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2) |>.trans
      (data.cell_le_kMax hmesh T.2)) (data.cell_le_kMax hmesh T.2)
      (data.kMin_pos hmesh) (data.kMin_le_cell hmesh T.2)
  have hR_le : etaRCellSq data hmesh p v T ≤
      C_R * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
    refine (hCR hmesh hpart data hu v T).trans ?_
    have he_nn := cellEnergyNormSq_nonneg data hmesh T err
    have ho_nn := dataOscCellSq_nonneg data hmesh p T
    have hR1 : C_R * (data.kMaxCell T.1 / data.kMinCell T.1) *
          cellEnergyNormSq data hmesh T err ≤
        C_R * data.chiK hmesh * dgCellEnergyNormSq data hmesh Γ_D T err :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio_le hCR_pos.le) (hcell_le_dg T) he_nn
        (mul_nonneg hCR_pos.le (zero_le_one.trans hchi_ge1))
    have hR2 : C_R * dataOscCellSq data hmesh p T ≤
        C_R * data.chiK hmesh * dataOscCellSq data hmesh p T :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCR_pos.le hchi_ge1) ho_nn
    calc C_R * (data.kMaxCell T.1 / data.kMinCell T.1) * cellEnergyNormSq data hmesh T err +
          C_R * dataOscCellSq data hmesh p T
        ≤ C_R * data.chiK hmesh * dgCellEnergyNormSq data hmesh Γ_D T err +
            C_R * data.chiK hmesh * dataOscCellSq data hmesh p T := add_le_add hR1 hR2
      _ = C_R * data.chiK hmesh * φ T := by dsimp only [φ]; ring
      _ ≤ C_R * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
          rw [mul_assoc (C_R * data.chiK hmesh)]
          exact mul_le_mul_of_nonneg_left
            (hT_le_patch.trans (le_mul_of_one_le_left
              (Finset.sum_nonneg fun T' _ ↦ hφ_nn T') hM_ge1))
            (mul_nonneg hCR_pos.le (zero_le_one.trans hchi_ge1))
  have hJ_le : etaJCellSq data hmesh p v T ≤
      C_J * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
    refine (hCJ hmesh hface hpart data hu v T).trans ?_
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi_ge1
    have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
      zero_le_one.trans hM_ge1
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun T' _ ↦ add_le_add (hcell_le_dg T') le_rfl) (by positivity)
  have hN_le : etaNCellSq data hmesh hpart p v T ≤
      C_N * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
    refine (hCN hmesh hface hpart data hgN hu v T).trans ?_
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi_ge1
    have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
      zero_le_one.trans hM_ge1
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (hcell_le_dg T) le_rfl).trans hT_le_patch) (by positivity)
  have hiD_le : data.chiK hmesh *
        (etaiCellSq data hmesh p v T + etaDCellSq data hmesh hpart p v T) ≤
      2 * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
    have h1 := mul_le_mul_of_nonneg_left (etai_add_etaD_cellSq_le hd data hmesh hpart hu p v T)
      (zero_le_one.trans hchi_ge1)
    have h2 :
        dgCellEnergyNormSq data hmesh Γ_D T err ≤ ∑ T' ∈ cellFacePatch hmesh T, φ T' :=
      (le_add_of_nonneg_right (dataOscCellSq_nonneg data hmesh p T)).trans hT_le_patch
    have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
      zero_le_one.trans hM_ge1
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi_ge1
    refine h1.trans ?_
    calc data.chiK hmesh * (2 * (data.chiK hmesh +
            (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          dgCellEnergyNormSq data hmesh Γ_D T err)
        = 2 * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            dgCellEnergyNormSq data hmesh Γ_D T err := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [eta0CellSq_def'']
  linarith

/-- Global efficiency of the Step-1 estimator `eta0Sq` for any `v ∈ BrokenDGSpace hmesh p`
(Eq. (4.2) arbitrary `v_h` form):
`eta0Sq data hmesh hpart p v ≤ C * χ_K * (χ_K + (μ / k_min) diam(Ω)^2) *
(‖u - v‖_{dG}^2 + osc(f)^2)`. -/
theorem lemma_reliability_sta_efficiency (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      (∀ b ∈ Γ_N,
        ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gN r (simplexFace b.1 b.2)) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      (v : BrokenDGSpace hmesh p) →
      eta0Sq data hmesh hpart p v ≤
        C * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
            dataOscSq data hmesh p) := by
  obtain ⟨C_loc, hCloc_pos, hCloc⟩ := eta0CellSq_efficiency_arbitrary d p hd σ
  refine ⟨((d + 2 : ℕ) : ℝ) * C_loc, by positivity, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N}
      hpart data hgN {u} hu v ↦ ?_⟩
  let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  let φ : {S // S ∈ mesh} → ℝ := fun T' ↦
    dgCellEnergyNormSq data hmesh Γ_D T' err + dataOscCellSq data hmesh p T'
  have hφ_nn : ∀ T', 0 ≤ φ T' := fun T' ↦
    add_nonneg (dgCellEnergyNormSq_nonneg data hmesh hpart T' err)
      (dataOscCellSq_nonneg data hmesh p T')
  have hsum_patch := sum_cellFacePatch_le hmesh φ hφ_nn
  have hsum_φ : ∑ T' ∈ mesh.attach, φ T' =
      dgEnergyNormSq data hmesh Γ_D err + dataOscSq data hmesh p := by
    dsimp only [φ]
    rw [Finset.sum_add_distrib, sum_dgCellEnergyNormSq data hmesh hpart err, dataOscSq_def'']
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
  have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    add_nonneg hchi_nn (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _))
  rw [eta0Sq_def'']
  calc ∑ T ∈ mesh.attach, eta0CellSq data hmesh hpart p v T
      ≤ ∑ T ∈ mesh.attach, C_loc * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T' ∈ cellFacePatch hmesh T, φ T' :=
        Finset.sum_le_sum fun T _ ↦ hCloc hmesh hface hpart data hgN hu v T
    _ = C_loc * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T ∈ mesh.attach, ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
        rw [← Finset.mul_sum]
    _ ≤ C_loc * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (((d + 2 : ℕ) : ℝ) * ∑ T' ∈ mesh.attach, φ T') :=
        mul_le_mul_of_nonneg_left hsum_patch (by positivity)
    _ = ((d + 2 : ℕ) : ℝ) * C_loc * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNormSq data hmesh Γ_D err + dataOscSq data hmesh p) := by
        rw [hsum_φ]; ring

/-- **Lemma `lemma_reliability_sta` (Eqs. (4.1)–(4.3))**:
Full two-sided reliability and global/local efficiency of the Step-1 a posteriori error
estimator `η_0` for the prediction solution `ubar` under `2 ≤ d`, `1 ≤ p`, and piecewise
polynomial boundary data `g_D`, `g_N`. -/
theorem lemma_reliability_sta (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p)
    (σ γ₀ : ℝ) :
    ∃ C_rel > (0 : ℝ), ∃ C_eff > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
        (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
        (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
          IsFacetConnectedAt Ω mesh (T.principalNode α)) →
        (∀ b ∈ Γ_D,
          ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gD r (simplexFace b.1 b.2)) →
        (∀ b ∈ Γ_N,
          ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gN r (simplexFace b.1 b.2)) →
        {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
        {ubar : BrokenDGSpace hmesh p} → IsPredictionSol data hmesh hpart γ₀ p ubar →
        dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
          C_rel * eta0Sq data hmesh hpart p ubar ∧
        eta0Sq data hmesh hpart p ubar ≤
          C_eff * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            (dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
              dataOscSq data hmesh p) ∧
        ∀ T : {S // S ∈ mesh},
          eta0CellSq data hmesh hpart p ubar T ≤
            C_eff * data.chiK hmesh *
              (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
              ∑ T' ∈ cellFacePatch hmesh T,
                (dgCellEnergyNormSq data hmesh Γ_D T'
                    (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
                  dataOscCellSq data hmesh p T') := by
  obtain ⟨C_rel, hCrel_pos, hrel⟩ := lemma_reliability_sta_reliability d p hd hp σ γ₀
  obtain ⟨C_loc, hCloc_pos, hloc⟩ := eta0CellSq_efficiency_arbitrary d p hd σ
  obtain ⟨C_glob, hCglob_pos, hglob⟩ := lemma_reliability_sta_efficiency d p hd σ
  let C_eff := max C_loc C_glob
  refine ⟨C_rel, hCrel_pos, C_eff, lt_of_lt_of_le hCloc_pos (le_max_left _ _), ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn hgD hgN u hu ubar hubar
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
  have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    add_nonneg hchi_nn (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _))
  refine ⟨hrel hmesh hface hpart data hconn hgD hu hubar, ?_, fun T ↦ ?_⟩
  · refine (hglob hmesh hface hpart data hgN hu ubar).trans ?_
    have hnn : 0 ≤ dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) + dataOscSq data hmesh p := by
      refine add_nonneg ?_ ?_
      · rw [← sum_dgCellEnergyNormSq data hmesh hpart]
        exact Finset.sum_nonneg fun T _ ↦ dgCellEnergyNormSq_nonneg data hmesh hpart T _
      · rw [dataOscSq_def'']
        exact Finset.sum_nonneg fun T _ ↦ dataOscCellSq_nonneg data hmesh p T
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hchi_nn) hM_nn)
      hnn
  · refine (hloc hmesh hface hpart data hgN hu ubar T).trans ?_
    have hnn : 0 ≤ ∑ T' ∈ cellFacePatch hmesh T,
        (dgCellEnergyNormSq data hmesh Γ_D T'
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          dataOscCellSq data hmesh p T') :=
      Finset.sum_nonneg fun T' _ ↦
        add_nonneg (dgCellEnergyNormSq_nonneg data hmesh hpart T' _)
          (dataOscCellSq_nonneg data hmesh p T')
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hchi_nn) hM_nn)
      hnn

end CombinedPredictionEfficiency

end Papers.arxiv_2611_13588
