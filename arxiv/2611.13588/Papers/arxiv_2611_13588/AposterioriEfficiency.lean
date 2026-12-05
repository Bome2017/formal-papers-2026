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

public import Papers.arxiv_2611_13588.AposterioriReliability
public import Papers.arxiv_2611_13588.WeakSolutionCellIBP

/-!
# A Posteriori Efficiency of the Prediction Step

Establishes the local and global efficiency bounds of Lemma `lemma_reliability_sta`
(Eqs. (4.14)–(4.20) and (4.2)–(4.3)) via element bubbles (`simplexElementBubble`) and face
bubbles (`simplexFaceBubble`, `faceNormalExtend`) for arbitrary discrete functions
`v_h ∈ BrokenDGSpace hmesh p` as well as the prediction solution `ubar`, under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalEfficiencyAPI

private lemma cellDiam_def' {d : ℕ} (T : MeshSimplex[d]) :
    cellDiam T = Metric.diam T.closedInterior := rfl

private lemma alpha1Cell_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha1Cell data T =
      min (cellDiam T / Real.sqrt (data.kMinCell T)) (1 / Real.sqrt data.μ) := rfl

private lemma alpha2CellSq_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha2CellSq data T =
      (data.kMaxCell T + data.μ * cellDiam T ^ 2) / data.kMinCell T := rfl

private lemma alpha3Cell_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha3Cell data T =
      min (Real.sqrt (cellDiam T / data.kMinCell T))
        (1 / Real.sqrt (Real.sqrt (data.μ * data.kMinCell T))) := rfl

private lemma alpha4CellSq_def' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha4CellSq data T = (data.kMaxCell T / cellDiam T) * alpha3Cell data T ^ 2 := rfl

private lemma cellDivKGrad_apply' {d : ℕ} (K : Euc[d] →L[ℝ] Euc[d])
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (x : Euc[d]) :
    BrokenDGSpace.cellDivKGrad K v T x =
      ∑ l : Fin d, (gradient (fun y ↦ (K (v.cellGrad T y)).ofLp l) x).ofLp l := rfl

private lemma cellResidual_apply' {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {hmesh : IsConformingMesh Ω mesh σ Q}
    {p : ℕ} (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) (x : Euc[d]) :
    cellResidual data v T x =
      data.f x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
        data.μ * (v.cellPoly T : Euc[d] → ℝ) x := rfl

private lemma etaRCellSq_def' {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaRCellSq data hmesh p v T =
      alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior,
        (cellResidual data v T x - cellMeanValue T.1 (cellResidual data v T)) ^ 2 := rfl

private lemma etaJCellSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaJCellSq data hmesh p v T =
      (alpha3Cell data T.1 ^ 2 / 2) * ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        let hF := orientedInteriorFacets_subset hmesh
          (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := rfl

private lemma etaNCellSq_def' {d : ℕ} {Ω : Set Euc[d]}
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

private lemma etaiCellSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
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

private lemma etaDCellSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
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

private lemma eta0CellSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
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

private lemma eta0Sq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (ubar : BrokenDGSpace hmesh p) :
    eta0Sq data hmesh hpart p ubar =
      ∑ T ∈ mesh.attach, eta0CellSq data hmesh hpart p ubar T := rfl

private lemma dataOscCellSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (T : {S // S ∈ mesh}) :
    dataOscCellSq data hmesh p T = alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior,
      (data.f x - ((cellL2Proj hmesh p data.hf).cellPoly T : Euc[d] → ℝ) x) ^ 2 := rfl

private lemma dataOscSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) : dataOscSq data hmesh p = ∑ T ∈ mesh.attach, dataOscCellSq data hmesh p T := rfl

private lemma cellEnergyNormSq_def' {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) :
    cellEnergyNormSq data hmesh T v =
      ∫ x in interior T.1.closedInterior, data.μ * (TauCeti.W1p.value (v.cell T) x) ^ 2 +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
          TauCeti.W1p.gradient (v.cell T) x⟫ :=
  rfl

private lemma dgCellEnergyNormSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) (T : {S // S ∈ mesh})
    (v : BrokenH1Fun hmesh) :
    dgCellEnergyNormSq data hmesh Γ_D T v =
      cellEnergyNormSq data hmesh T v +
        (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] +
        ∑ F ∈ cellDirichletFacets Γ_D T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := rfl

private lemma cellOrientedInteriorFacets_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (T : MeshSimplex[d]) :
    cellOrientedInteriorFacets hmesh T = by
      classical
      exact (orientedInteriorFacets hmesh).filter
        (fun p ↦ p.1 = T ∨ (hmesh.interiorPartner p).1 = T) := rfl

private lemma contRhs_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) :
    contRhs data hmesh hpart v =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value (v.cell T) x) +
        ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2, data.gN x * v.facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
          ∂μHE[d - 1] := rfl

end LocalEfficiencyAPI

/-! ### 1. Polynomial Degree, Projection Contraction, and Geometric Bounds -/

section BasicEfficiencyLemmas

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
/-- Cellwise divergence `div(K_T ∇v)` of a discrete polynomial lies in
`Module.polyFunSubmodule Euc[d] p`. -/
theorem cellDivKGrad_mem_polyFunSubmodule (K : Euc[d] →L[ℝ] Euc[d])
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    BrokenDGSpace.cellDivKGrad K v T ∈ Module.polyFunSubmodule Euc[d] p := by
  have hgrad_coord : ∀ m : Fin d,
      (fun y ↦ (v.cellGrad T y).ofLp m) ∈ Module.polyFunSubmodule Euc[d] p := fun m ↦ by
    have heq : (fun y ↦ (v.cellGrad T y).ofLp m) =
        fun y ↦ ⟪gradient (v.cellPoly T : Euc[d] → ℝ) y, EuclideanSpace.single m 1⟫ := by
      ext y
      rw [BrokenDGSpace.cellGrad_def, EuclideanSpace.inner_single_right]; simp
    rw [heq]
    exact poly_inner_grad_mem (v.cellPoly T) (EuclideanSpace.single m 1)
  have hK_coord : ∀ l : Fin d,
      (fun y ↦ (K (v.cellGrad T y)).ofLp l) ∈ Module.polyFunSubmodule Euc[d] p := fun l ↦ by
    have hexp : (fun y ↦ (K (v.cellGrad T y)).ofLp l) =
        ∑ m : Fin d, (K (EuclideanSpace.single m 1)).ofLp l •
          (fun y ↦ (v.cellGrad T y).ofLp m) := by
      ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hvec : v.cellGrad T y = ∑ m : Fin d, (v.cellGrad T y).ofLp m •
          (EuclideanSpace.single m (1 : ℝ) : Euc[d]) := by
        ext k
        simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
      conv_lhs => rw [hvec, map_sum]
      simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hexp]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hgrad_coord m)
  have hdiv_eq : BrokenDGSpace.cellDivKGrad K v T =
      ∑ l : Fin d, (fun x ↦ ⟪gradient (fun y ↦ (K (v.cellGrad T y)).ofLp l) x,
        EuclideanSpace.single l (1 : ℝ)⟫) := by
    ext x; rw [cellDivKGrad_apply']
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hdiv_eq]
  exact Submodule.sum_mem _ fun l _ ↦ poly_inner_grad_mem ⟨_, hK_coord l⟩ _

/-- The cellwise mean-free projection `I - Π_0` is an `L^2(T)` contraction. -/
theorem setIntegral_sub_cellMeanValue_sq_le (T : MeshSimplex[d]) {g : Euc[d] → ℝ}
    (hg : IntegrableOn g T.closedInterior volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) T.closedInterior volume) :
    ∫ x in T.closedInterior, (g x - cellMeanValue T g) ^ 2 ≤
      ∫ x in T.closedInterior, g x ^ 2 := by
  let c := cellMeanValue T g
  have hvol_pos : 0 < volume.real T.closedInterior := volume_closedInterior_pos T
  have hc_eq : ∫ x in T.closedInterior, g x = c * volume.real T.closedInterior := by
    change ∫ x in T.closedInterior, g x = cellMeanValue T g * volume.real T.closedInterior
    rw [cellMeanValue_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
  have hpt : (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x ^ 2 - 2 * c * g x) + c ^ 2 := by
    ext x; ring
  have hfin : volume T.closedInterior ≠ ⊤ := (isCompact_closedInterior T).measure_lt_top.ne
  have hi_sub : IntegrableOn (fun x ↦ g x ^ 2 - 2 * c * g x) T.closedInterior volume :=
    hg2.sub ((hg.const_mul (2 * c)).congr (.of_forall fun _ ↦ by ring))
  have hi_c : IntegrableOn (fun _ : Euc[d] ↦ c ^ 2) T.closedInterior volume :=
    integrableOn_const hfin
  have h_add : ∫ x in T.closedInterior, (g x ^ 2 - 2 * c * g x) + c ^ 2 =
      (∫ x in T.closedInterior, g x ^ 2 - 2 * c * g x) +
        ∫ _ in T.closedInterior, (c ^ 2 : ℝ) :=
    integral_add hi_sub hi_c
  have h_sub : ∫ x in T.closedInterior, g x ^ 2 - 2 * c * g x =
      (∫ x in T.closedInterior, g x ^ 2) - 2 * c * ∫ x in T.closedInterior, g x := by
    have hmul : IntegrableOn (fun x ↦ 2 * c * g x) T.closedInterior volume :=
      (hg.const_mul (2 * c)).congr (.of_forall fun _ ↦ by ring)
    rw [integral_sub hg2 hmul, ← integral_const_mul]
  rw [hpt, h_add, h_sub, setIntegral_const, smul_eq_mul, hc_eq]
  nlinarith [sq_nonneg c, hvol_pos]

omit [NeZero d] in
/-- Each cell diameter is bounded by `Metric.diam Ω`. -/
theorem cellDiam_le_diam_domain (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) : cellDiam T ≤ Metric.diam Ω := by
  rw [cellDiam_def', ← Metric.diam_closure (s := Ω)]
  exact Metric.diam_mono (hmesh.closedInterior_subset_closure hT) hmesh.isBounded.closure

omit [NeZero d] in
/-- `cellEnergyNormSq data hmesh T v` is nonnegative for any `v : BrokenH1Fun hmesh`. -/
theorem cellEnergyNormSq_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) :
    0 ≤ cellEnergyNormSq data hmesh T v := by
  rw [cellEnergyNormSq_def']
  refine integral_nonneg fun x ↦ add_nonneg (mul_nonneg data.hμ.le (sq_nonneg _)) ?_
  exact (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
    (data.hk_bounds T.1 T.2 _).1

/-- `dgCellEnergyNormSq data hmesh Γ_D T v` is nonnegative for any `v : BrokenH1Fun hmesh`. -/
theorem dgCellEnergyNormSq_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) :
    0 ≤ dgCellEnergyNormSq data hmesh Γ_D T v := by
  rw [dgCellEnergyNormSq_def']
  refine add_nonneg (add_nonneg (cellEnergyNormSq_nonneg data hmesh T v) ?_) ?_
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun F hF ↦ ?_)
    have hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp hF |>.1
    have hFm := (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hFor)).1
    exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hFm).le Metric.diam_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  · refine Finset.sum_nonneg fun F hF ↦ ?_
    have hFm := (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hF).1)).1
    exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hFm).le Metric.diam_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `dataOscCellSq data hmesh p T` is nonnegative. -/
theorem dataOscCellSq_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (T : {S // S ∈ mesh}) :
    0 ≤ dataOscCellSq data hmesh p T := by
  rw [dataOscCellSq_def']
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `cellEnergyNormSq data hmesh T v` is bounded above by
`dgCellEnergyNormSq data hmesh Γ_D T v`. -/
theorem cellEnergyNormSq_le_dgCellEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) :
    cellEnergyNormSq data hmesh T v ≤ dgCellEnergyNormSq data hmesh Γ_D T v := by
  rw [dgCellEnergyNormSq_def']
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
      (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun F hF ↦ ?_)
    have hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp hF |>.1
    have hFm := (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hFor)).1
    exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hFm).le Metric.diam_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∑ F ∈ cellDirichletFacets Γ_D T.1,
      (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    refine Finset.sum_nonneg fun F hF ↦ ?_
    have hFm := (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hF).1)).1
    exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hFm).le Metric.diam_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Energy-norm Cauchy-Schwarz on a single cell `T`:
`|∫_T (μ v w + ⟪K_T ∇v, ∇w⟫)| ≤ √(cellEnergyNormSq data hmesh T v) *
(√μ ‖w‖_{L^2(T)} + √(kMaxCell T) ‖∇w‖_{L^2(T)})`. -/
lemma abs_cellEnergyInner_le {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (e : BrokenH1Fun hmesh) {w : Euc[d] → ℝ} {gw : Euc[d] → Euc[d]}
    (hw_mem : MemLp w 2 (volume.restrict T.1.closedInterior))
    (hgw_mem : MemLp gw 2 (volume.restrict T.1.closedInterior)) :
    |∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e.cell T) x * w x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫| ≤
      Real.sqrt (cellEnergyNormSq data hmesh T e) *
        (Real.sqrt data.μ * Real.sqrt (∫ x in T.1.closedInterior, w x ^ 2) +
          Real.sqrt (data.kMaxCell T.1) *
            Real.sqrt (∫ x in T.1.closedInterior, ‖gw x‖ ^ 2)) := by
  have hev_mem : MemLp (TauCeti.W1p.value (e.cell T) : Euc[d] → ℝ) 2
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact Lp.memLp _
  have heg_mem : MemLp (TauCeti.W1p.gradient (e.cell T) : Euc[d] → Euc[d]) 2
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact Lp.memLp _
  have hw_int : MemLp w 2 (volume.restrict (interior T.1.closedInterior)) :=
    hw_mem.mono_measure (Measure.restrict_mono interior_subset le_rfl)
  have hgw_int : MemLp gw 2 (volume.restrict (interior T.1.closedInterior)) :=
    hgw_mem.mono_measure (Measure.restrict_mono interior_subset le_rfl)
  have hi_mu : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (e.cell T) x * w x))
      (volume.restrict (interior T.1.closedInterior)) :=
    (hev_mem.integrable_mul hw_int).const_mul _
  have hi_K : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
    have hK_mem : MemLp (fun x ↦ data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x)) 2
        (volume.restrict (interior T.1.closedInterior)) :=
      (data.cellK T.1).comp_memLp' heg_mem
    exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hK_mem hgw_int)
  have hcs_mu : |∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e.cell T) x * w x)| ≤
      Real.sqrt (∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value (e.cell T) x) ^ 2) *
        (Real.sqrt data.μ * Real.sqrt (∫ x in T.1.closedInterior, w x ^ 2)) := by
    rw [integral_const_mul, abs_mul, abs_of_pos data.hμ]
    have hcs := abs_setIntegral_mul_le_sqrt' hev_mem.integrable_sq hw_int.integrable_sq
      (hev_mem.integrable_mul hw_int)
    have heq_w : ∫ x in interior T.1.closedInterior, w x ^ 2 =
        ∫ x in T.1.closedInterior, w x ^ 2 :=
      MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
    have heq_mu : ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value (e.cell T) x) ^ 2 =
        data.μ * ∫ x in interior T.1.closedInterior, (TauCeti.W1p.value (e.cell T) x) ^ 2 := by
      rw [integral_const_mul]
    rw [heq_mu, Real.sqrt_mul data.hμ.le, ← heq_w]
    calc data.μ * |∫ x in interior T.1.closedInterior, TauCeti.W1p.value (e.cell T) x * w x|
        ≤ data.μ * (Real.sqrt (∫ x in interior T.1.closedInterior,
              (TauCeti.W1p.value (e.cell T) x) ^ 2) *
            Real.sqrt (∫ x in interior T.1.closedInterior, w x ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs data.hμ.le
      _ = _ := by
          conv_lhs => rw [← Real.mul_self_sqrt data.hμ.le]
          ring
  have hi_cell2 : Integrable (fun x ↦
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
          TauCeti.W1p.gradient (e.cell T) x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
    have hK_mem : MemLp (fun x ↦ data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x)) 2
        (volume.restrict (interior T.1.closedInterior)) :=
      (data.cellK T.1).comp_memLp' heg_mem
    have hbil := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hK_mem heg_mem)
    exact hbil
  have hcs_K : |∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫| ≤
      Real.sqrt (∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫) *
        (Real.sqrt (data.kMaxCell T.1) *
          Real.sqrt (∫ x in T.1.closedInterior, ‖gw x‖ ^ 2)) := by
    have hkmax_pos : 0 < data.kMaxCell T.1 :=
      (data.hkMin_pos T.1 T.2).trans_le (data.kMinCell_le_kMaxCell T.2)
    have hpt : ∀ x, |⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫| ≤
        Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
          TauCeti.W1p.gradient (e.cell T) x⟫ *
          (Real.sqrt (data.kMaxCell T.1) * ‖gw x‖) := fun x ↦ by
      have hsq := sq_inner_cellK_le' data T.2 (TauCeti.W1p.gradient (e.cell T) x) (gw x)
      have hnn1 : 0 ≤ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
          TauCeti.W1p.gradient (e.cell T) x⟫ :=
        (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1
      have hbd2 : ⟪data.cellK T.1 (gw x), gw x⟫ ≤ data.kMaxCell T.1 * ‖gw x‖ ^ 2 :=
        (data.hk_bounds T.1 T.2 (gw x)).2
      calc |⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫|
          ≤ Real.sqrt (⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫ * ⟪data.cellK T.1 (gw x), gw x⟫) :=
            Real.abs_le_sqrt hsq
        _ = Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫ * Real.sqrt ⟪data.cellK T.1 (gw x), gw x⟫ :=
            Real.sqrt_mul hnn1 _
        _ ≤ Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫ *
              Real.sqrt (data.kMaxCell T.1 * ‖gw x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbd2) (Real.sqrt_nonneg _)
        _ = _ := by
            rw [Real.sqrt_mul hkmax_pos.le, Real.sqrt_sq (norm_nonneg _)]
    have hint_s : Integrable (fun x ↦ Real.sqrt ⟪data.cellK T.1
          (TauCeti.W1p.gradient (e.cell T) x), TauCeti.W1p.gradient (e.cell T) x⟫ * ‖gw x‖)
        (volume.restrict (interior T.1.closedInterior)) := by
      refine MemLp.integrable_mul (p := 2) (q := 2) ?_ hgw_int.norm
      rw [memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hi_cell2.aestronglyMeasurable)]
      refine hi_cell2.congr (.of_forall fun x ↦ (Real.sq_sqrt ?_).symm)
      exact (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
        (data.hk_bounds T.1 T.2 _).1
    have hint_sq_k : Integrable (fun x ↦ (Real.sqrt ⟪data.cellK T.1
          (TauCeti.W1p.gradient (e.cell T) x), TauCeti.W1p.gradient (e.cell T) x⟫) ^ 2)
        (volume.restrict (interior T.1.closedInterior)) := by
      refine hi_cell2.congr (.of_forall fun x ↦ (Real.sq_sqrt ?_).symm)
      exact (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
        (data.hk_bounds T.1 T.2 _).1
    have hint_sq_gw : Integrable (fun x ↦ ‖gw x‖ ^ 2)
        (volume.restrict (interior T.1.closedInterior)) := by
      simpa only [norm_norm] using hgw_int.norm.integrable_sq
    have hcs_fun := abs_setIntegral_mul_le_sqrt' hint_sq_k hint_sq_gw hint_s
    have hcs_fun' : ∫ x in interior T.1.closedInterior,
          Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫ * ‖gw x‖ ≤
        Real.sqrt (∫ x in interior T.1.closedInterior,
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫) *
          Real.sqrt (∫ x in T.1.closedInterior, ‖gw x‖ ^ 2) := by
      have h_nonneg : 0 ≤ ∫ x in interior T.1.closedInterior,
          Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫ * ‖gw x‖ :=
        integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have h1 : (∫ x in interior T.1.closedInterior,
          (Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫) ^ 2) =
          ∫ x in interior T.1.closedInterior,
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫ := by
        refine integral_congr_ae (.of_forall fun x ↦ Real.sq_sqrt ?_)
        exact (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1
      have h2 : (∫ x in interior T.1.closedInterior, ‖gw x‖ ^ 2) =
          ∫ x in T.1.closedInterior, ‖gw x‖ ^ 2 :=
        MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
      rw [← abs_of_nonneg h_nonneg]
      simpa only [h1, h2] using hcs_fun
    have hint_abs : |∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫| ≤
        Real.sqrt (data.kMaxCell T.1) * ∫ x in interior T.1.closedInterior,
          Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫ * ‖gw x‖ := by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ abs_nonneg _) (hint_s.const_mul _)
        (.of_forall fun x ↦ (hpt x).trans_eq (by ring)))
    calc |∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫|
        ≤ Real.sqrt (data.kMaxCell T.1) * ∫ x in interior T.1.closedInterior,
            Real.sqrt ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
              TauCeti.W1p.gradient (e.cell T) x⟫ * ‖gw x‖ := hint_abs
      _ ≤ Real.sqrt (data.kMaxCell T.1) *
            (Real.sqrt (∫ x in interior T.1.closedInterior,
                ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
                  TauCeti.W1p.gradient (e.cell T) x⟫) *
              Real.sqrt (∫ x in T.1.closedInterior, ‖gw x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_fun' (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hint_mu_nn : 0 ≤ ∫ x in interior T.1.closedInterior,
      data.μ * (TauCeti.W1p.value (e.cell T) x) ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg data.hμ.le (sq_nonneg _)
  have hint_K_nn : 0 ≤ ∫ x in interior T.1.closedInterior,
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
        TauCeti.W1p.gradient (e.cell T) x⟫ :=
    integral_nonneg fun _ ↦ (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
      (data.hk_bounds T.1 T.2 _).1
  have hcell_add : cellEnergyNormSq data hmesh T e =
      (∫ x in interior T.1.closedInterior, data.μ * (TauCeti.W1p.value (e.cell T) x) ^ 2) +
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
            TauCeti.W1p.gradient (e.cell T) x⟫ := by
    rw [cellEnergyNormSq_def', integral_add (hev_mem.integrable_sq.const_mul _) hi_cell2]
  have hle_e : ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e.cell T) x) ^ 2 ≤
      cellEnergyNormSq data hmesh T e := by
    rw [hcell_add]; exact le_add_of_nonneg_right hint_K_nn
  have hle_k : ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
          TauCeti.W1p.gradient (e.cell T) x⟫ ≤
      cellEnergyNormSq data hmesh T e := by
    rw [hcell_add]; exact le_add_of_nonneg_left hint_mu_nn
  calc |∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value (e.cell T) x * w x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫|
      = |(∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (e.cell T) x * w x)) +
          ∫ x in interior T.1.closedInterior,
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫| := by
        rw [integral_add hi_mu hi_K]
    _ ≤ |∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (e.cell T) x * w x)| +
          |∫ x in interior T.1.closedInterior,
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x), gw x⟫| := abs_add_le _ _
    _ ≤ Real.sqrt (cellEnergyNormSq data hmesh T e) *
          (Real.sqrt data.μ * Real.sqrt (∫ x in T.1.closedInterior, w x ^ 2)) +
        Real.sqrt (cellEnergyNormSq data hmesh T e) *
          (Real.sqrt (data.kMaxCell T.1) *
            Real.sqrt (∫ x in T.1.closedInterior, ‖gw x‖ ^ 2)) :=
        add_le_add
          (hcs_mu.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_e) (by positivity)))
          (hcs_K.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_k) (by positivity)))
    _ = _ := by ring

end BasicEfficiencyLemmas

/-! ### 2. Element Residual Efficiency via Element Bubble -/

section ElementResidualEfficiency

private lemma elementBubble_mem_lagrange {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (T₀ : {S // S ∈ mesh}) {k : ℕ} {q : Euc[d] → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Euc[d] k) :
    Set.indicator T₀.1.closedInterior (fun x ↦ simplexElementBubble T₀.1 x * q x) ∈
      lagrangeSimplexSubmodule Ω mesh (d + 1 + k) := by
  classical
  let g : Euc[d] → ℝ := fun x ↦ simplexElementBubble T₀.1 x * q x
  have hg_mem : g ∈ Module.polyFunSubmodule Euc[d] (d + 1 + k) :=
    mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T₀.1) hq
  have hg_cont : Continuous g :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg_mem).1.continuous
  have hg_fr : ∀ x ∈ frontier T₀.1.closedInterior, g x = 0 := fun x hx ↦ by
    dsimp only [g]
    rw [simplexElementBubble_eq_zero_of_mem_frontier hx, zero_mul]
  have hcont : Continuous (Set.indicator T₀.1.closedInterior g) := by
    have hif : Set.indicator T₀.1.closedInterior g =
        fun x ↦ if x ∈ T₀.1.closedInterior then g x else 0 := by
      ext x; simp [Set.indicator]
    rw [hif]
    refine Continuous.if (fun x hx ↦ ?_) hg_cont continuous_const
    exact hg_fr x hx
  rw [mem_lagrangeSimplexSubmodule_iff]
  refine ⟨hcont.continuousOn, fun T hT ↦ ?_⟩
  by_cases hEq : T = T₀.1
  · subst hEq
    exact ⟨g, hg_mem, fun _ hx ↦ Set.indicator_of_mem hx g⟩
  · refine ⟨0, Submodule.zero_mem _, fun x hxT ↦ ?_⟩
    by_cases hx0 : x ∈ T₀.1.closedInterior
    · rw [Set.indicator_of_mem hx0]
      have hx_not_int : x ∉ interior T₀.1.closedInterior := fun hxi ↦ by
        have hx_cl : x ∈ closure (interior T.closedInterior) :=
          (closure_interior_closedInterior T).symm ▸ hxT
        obtain ⟨y, hyT, hy0⟩ := mem_closure_iff.mp hx_cl _ isOpen_interior hxi
        exact Set.disjoint_left.mp (hmesh.disjoint_interior hT T₀.2 hEq) hy0 hyT
      exact hg_fr x ⟨(isClosed_closedInterior T₀.1).closure_eq.symm ▸ hx0, hx_not_int⟩
    · exact Set.indicator_of_notMem hx0 g

private lemma memLp_closedInterior_data_f {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) :
    MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
  rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
  exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)

private lemma elementBubble_q_norm_le {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (err : BrokenH1Fun hmesh)
    {c_b C_b : ℝ} (hcb_pos : 0 < c_b) (hCb_pos : 0 < C_b)
    (q fproj bq : Euc[d] → ℝ)
    (hfproj_cont : Continuous fproj) (hbq_cont : Continuous bq)
    (hgbq_cont : Continuous (gradient bq))
    (hcoerc : c_b * ∫ x in T.1.closedInterior, q x ^ 2 ≤
      ∫ x in T.1.closedInterior, simplexElementBubble T.1 x * q x ^ 2)
    (hb_l2 : Real.sqrt (∫ x in T.1.closedInterior, bq x ^ 2) ≤
      C_b * Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2))
    (hb_grad : Real.sqrt (∫ x in T.1.closedInterior, ‖gradient bq x‖ ^ 2) ≤
      C_b * (cellDiam T.1)⁻¹ * Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2))
    (hdiff_id : ∫ x in T.1.closedInterior, simplexElementBubble T.1 x * q x ^ 2 =
      (∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (err.cell T) x * bq x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x), gradient bq x⟫) +
        ∫ x in T.1.closedInterior, (fproj x - data.f x) * bq x) :
    Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2) ≤
      (2 * C_b / c_b + 1) *
        ((Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) *
            Real.sqrt (cellEnergyNormSq data hmesh T err) +
          Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)) := by
  let Qn := Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2)
  let E := Real.sqrt (cellEnergyNormSq data hmesh T err)
  let F := Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)
  have hQn_nn : 0 ≤ Qn := Real.sqrt_nonneg _
  by_cases hQn0 : Qn = 0
  · change Qn ≤ _; rw [hQn0]
    exact mul_nonneg (add_nonneg (div_nonneg (mul_nonneg zero_le_two hCb_pos.le) hcb_pos.le)
      zero_le_one) (add_nonneg (mul_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (diam_closedInterior_pos T.1).le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have hQn_pos : 0 < Qn := lt_of_le_of_ne hQn_nn (Ne.symm hQn0)
  have hf_T := memLp_closedInterior_data_f data hmesh T
  have hfdiff_mem : MemLp (fun x ↦ fproj x - data.f x) 2 (volume.restrict T.1.closedInterior) :=
    (memLp_closedInterior_continuous hfproj_cont).sub hf_T
  have hbq_memlp : MemLp bq 2 (volume.restrict T.1.closedInterior) :=
    memLp_closedInterior_continuous hbq_cont
  have hcs_e := abs_cellEnergyInner_le data hmesh T err hbq_memlp
    (memLp_closedInterior_continuous hgbq_cont)
  have hcs_osc := abs_setIntegral_mul_le_sqrt' hfdiff_mem.integrable_sq
    hbq_memlp.integrable_sq (hfdiff_mem.integrable_mul hbq_memlp)
  have heq_f : ∫ x in T.1.closedInterior, (fproj x - data.f x) ^ 2 =
      ∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2 :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  have hdiam_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
  have hstep : E * (Real.sqrt data.μ * (C_b * Qn) +
        Real.sqrt (data.kMaxCell T.1) * (C_b * (cellDiam T.1)⁻¹ * Qn)) + F * (C_b * Qn) =
      C_b * ((Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) * E + F) * Qn := by
    rw [div_eq_mul_inv]; ring
  have hc_mul : (c_b * Qn) * Qn ≤
      (C_b * ((Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) * E + F)) *
        Qn := by
    calc (c_b * Qn) * Qn
        = c_b * Qn ^ 2 := by ring
      _ = c_b * ∫ x in T.1.closedInterior, q x ^ 2 := by
            rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      _ ≤ ∫ x in T.1.closedInterior, simplexElementBubble T.1 x * q x ^ 2 := hcoerc
      _ ≤ |∫ x in interior T.1.closedInterior,
            (data.μ * (TauCeti.W1p.value (err.cell T) x * bq x) +
              ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x), gradient bq x⟫)| +
          |∫ x in T.1.closedInterior, (fproj x - data.f x) * bq x| := by
            rw [hdiff_id]; exact le_trans (le_abs_self _) (abs_add_le _ _)
      _ ≤ E * (Real.sqrt data.μ * Real.sqrt (∫ x in T.1.closedInterior, bq x ^ 2) +
              Real.sqrt (data.kMaxCell T.1) *
                Real.sqrt (∫ x in T.1.closedInterior, ‖gradient bq x‖ ^ 2)) +
          F * Real.sqrt (∫ x in T.1.closedInterior, bq x ^ 2) := by
            dsimp only [E, F]; rw [← heq_f]; exact add_le_add hcs_e hcs_osc
      _ ≤ E * (Real.sqrt data.μ * (C_b * Qn) +
              Real.sqrt (data.kMaxCell T.1) * (C_b * (cellDiam T.1)⁻¹ * Qn)) +
          F * (C_b * Qn) := by
            gcongr
      _ = _ := hstep
  have h1 : c_b * Qn ≤
      C_b * ((Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) * E + F) :=
    le_of_mul_le_mul_right hc_mul hQn_pos
  have hdiv_cb : Qn ≤ (C_b / c_b) *
      ((Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) * E + F) :=
    ((le_div_iff₀' hcb_pos).mpr h1).trans_eq (by ring)
  exact hdiv_cb.trans (mul_le_mul_of_nonneg_right
    (by linarith [div_pos hCb_pos hcb_pos, show 2 * C_b / c_b = 2 * (C_b / c_b) by ring])
    (by positivity))

private lemma alpha1_mul_bound {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (_hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) :
    alpha1Cell data T.1 * (Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) ≤
      2 * Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) := by
  have hkmin_pos := data.hkMin_pos T.1 T.2
  have h1 : alpha1Cell data T.1 * (Real.sqrt (data.kMaxCell T.1) / cellDiam T.1) ≤
      Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) := by
    have ha_le : alpha1Cell data T.1 ≤ cellDiam T.1 / Real.sqrt (data.kMinCell T.1) := by
      rw [alpha1Cell_def']; exact min_le_left _ _
    have hcd_ne : cellDiam T.1 ≠ 0 := (diam_closedInterior_pos T.1).ne'
    calc alpha1Cell data T.1 * (Real.sqrt (data.kMaxCell T.1) / cellDiam T.1)
        ≤ (cellDiam T.1 / Real.sqrt (data.kMinCell T.1)) *
            (Real.sqrt (data.kMaxCell T.1) / cellDiam T.1) :=
          mul_le_mul_of_nonneg_right ha_le
            (div_nonneg (Real.sqrt_nonneg _) (diam_closedInterior_pos T.1).le)
      _ = Real.sqrt (data.kMaxCell T.1) / Real.sqrt (data.kMinCell T.1) := by
          rw [div_mul_div_comm, mul_comm (cellDiam T.1), mul_div_mul_right _ _ hcd_ne]
      _ = Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) :=
          (Real.sqrt_div ((hkmin_pos.le.trans (data.kMinCell_le_kMaxCell T.2))) _).symm
  have h2 : alpha1Cell data T.1 * Real.sqrt data.μ ≤
      Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) := by
    have ha_le : alpha1Cell data T.1 ≤ 1 / Real.sqrt data.μ := by
      rw [alpha1Cell_def']; exact min_le_right _ _
    have hge1 : 1 ≤ Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) :=
      Real.one_le_sqrt.mpr ((one_le_div hkmin_pos).mpr (data.kMinCell_le_kMaxCell T.2))
    calc alpha1Cell data T.1 * Real.sqrt data.μ
        ≤ (1 / Real.sqrt data.μ) * Real.sqrt data.μ :=
          mul_le_mul_of_nonneg_right ha_le (Real.sqrt_nonneg _)
      _ = 1 := one_div_mul_cancel (Real.sqrt_pos.mpr data.hμ).ne'
      _ ≤ Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) := hge1
  rw [mul_add, two_mul]; exact add_le_add h1 h2

private lemma alpha1_cellResidual_tri_sqrt {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (q fproj : Euc[d] → ℝ) (hq_cont : Continuous q) (hfproj_cont : Continuous fproj)
    (hsq_eq : (fun x ↦ cellResidual data v T x ^ 2) =
      fun x ↦ (q x + (data.f x - fproj x)) ^ 2) :
    Real.sqrt (∫ x in T.1.closedInterior, cellResidual data v T x ^ 2) ≤
      Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2) +
        Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2) := by
  rw [hsq_eq]
  have hf_T : MemLp data.f 2 (volume.restrict T.1.closedInterior) :=
    memLp_closedInterior_data_f data hmesh T
  have hq_memlp : MemLp q 2 (volume.restrict T.1.closedInterior) :=
    memLp_closedInterior_continuous hq_cont
  have hf_sub_memlp : MemLp (fun x ↦ data.f x - fproj x) 2 (volume.restrict T.1.closedInterior) :=
    hf_T.sub (memLp_closedInterior_continuous hfproj_cont)
  have hcs := abs_setIntegral_mul_le_sqrt' hq_memlp.integrable_sq hf_sub_memlp.integrable_sq
    (hq_memlp.integrable_mul hf_sub_memlp)
  have hpt_sq : (fun x ↦ (q x + (data.f x - fproj x)) ^ 2) =
      fun x ↦ (q x ^ 2 + 2 * (q x * (data.f x - fproj x))) + (data.f x - fproj x) ^ 2 := by
    ext x; ring
  have hi12 : IntegrableOn (fun x ↦ 2 * (q x * (data.f x - fproj x)))
      T.1.closedInterior volume :=
    (hq_memlp.integrable_mul hf_sub_memlp).const_mul 2
  have hsq_le : ∫ x in T.1.closedInterior, (q x + (data.f x - fproj x)) ^ 2 ≤
      (Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2) +
        Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)) ^ 2 := by
    have hadd1 : ∫ x in T.1.closedInterior, (q x + (data.f x - fproj x)) ^ 2 =
        (∫ x in T.1.closedInterior, q x ^ 2 + 2 * (q x * (data.f x - fproj x))) +
          ∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2 := by
      rw [hpt_sq]
      exact integral_add (hq_memlp.integrable_sq.add hi12) hf_sub_memlp.integrable_sq
    have hadd2 : ∫ x in T.1.closedInterior, q x ^ 2 + 2 * (q x * (data.f x - fproj x)) =
        (∫ x in T.1.closedInterior, q x ^ 2) +
          2 * ∫ x in T.1.closedInterior, q x * (data.f x - fproj x) := by
      rw [← integral_const_mul]
      exact integral_add hq_memlp.integrable_sq hi12
    rw [hadd1, hadd2]
    have h_alg : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → |c| ≤ Real.sqrt a * Real.sqrt b →
        a + 2 * c + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := fun a b c ha hb hc ↦ by
      nlinarith [le_abs_self c, Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact h_alg _ _ _ (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _) hcs
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_le⟩

private lemma integrable_cell_test_inner {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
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

private lemma elementBubble_test_props {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (q : Euc[d] → ℝ) (hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p) :
    let bq : Euc[d] → ℝ := fun x ↦ simplexElementBubble T.1 x * q x
    ∃ ψ ∈ dirichletZeroSubmodule hmesh hpart,
      (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] bq ∧
      (∀ S : {S // S ∈ mesh}, S ≠ T →
        (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (interior S.1.closedInterior)] 0) ∧
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] gradient bq ∧
      (∀ S : {S // S ∈ mesh}, S ≠ T →
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (interior S.1.closedInterior)] 0) ∧
      (∀ S : {S // S ∈ mesh}, ∀ i : Fin (d + 1),
        (w1pToBrokenH1 hmesh ψ).facetTrace S i =ᵐ[
          (μHE[d - 1]).restrict (simplexFace S.1 i)] 0) := by
  classical
  intro bq
  let ψ_fun : Euc[d] → ℝ :=
    Set.indicator T.1.closedInterior (fun x ↦ simplexElementBubble T.1 x * q x)
  have hψ_mem : ψ_fun ∈ lagrangeSimplexSubmodule Ω mesh (d + 1 + p) :=
    elementBubble_mem_lagrange hmesh T hq_mem
  let ψ_fe : ConformingScalarFE hmesh (d + 1 + p) :=
    toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩
  let ψ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := scalarFEToW1p hmesh ψ_fe
  have hψ_bnd : ∀ S : {S // S ∈ mesh}, ∀ i : Fin (d + 1),
      EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace S.1 i) := fun S i x hx ↦ by
    have hx_cl : x ∈ closure Ω := hmesh.closedInterior_subset_closure S.2 hx.1
    change toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩ x = 0
    rw [toConformingScalarFE_apply_of_mem_closure hmesh ⟨ψ_fun, hψ_mem⟩ hx_cl]
    dsimp only [ψ_fun]
    by_cases hST : S = T
    · subst hST
      rw [Set.indicator_of_mem hx.1, simplexElementBubble_eq_zero_of_mem_simplexFace hx, zero_mul]
    · by_cases hxT : x ∈ T.1.closedInterior
      · rw [Set.indicator_of_mem hxT]
        have hx_not_int : x ∉ interior T.1.closedInterior := fun hxi ↦ by
          have hx_clS : x ∈ closure (interior S.1.closedInterior) :=
            (closure_interior_closedInterior S.1).symm ▸ hx.1
          obtain ⟨y, hyT, hyS⟩ := mem_closure_iff.mp hx_clS _ isOpen_interior hxi
          exact Set.disjoint_left.mp
            (hmesh.disjoint_interior S.2 T.2 (Subtype.coe_ne_coe.mpr hST)) hyS hyT
        rw [simplexElementBubble_eq_zero_of_mem_frontier
          ⟨(isClosed_closedInterior T.1).closure_eq.symm ▸ hxT, hx_not_int⟩, zero_mul]
      · exact Set.indicator_of_notMem hxT _
  have hψ_dir : ψ ∈ dirichletZeroSubmodule hmesh hpart := by
    refine scalarFEToW1p_mem_dirichletZero hmesh hpart fun b hb ↦ ?_
    exact hψ_bnd ⟨b.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).1⟩ b.2
  have hbq_mem : bq ∈ Module.polyFunSubmodule Euc[d] (d + 1 + p) :=
    mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T.1) hq_mem
  have hbq_cont : Continuous bq :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hbq_mem).1.continuous
  have hgbq_cont : Continuous (gradient bq) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hbq_mem).2
  have hψ_cell_val : ∀ S : {S // S ∈ mesh},
      (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior S.1.closedInterior)]
        (if S = T then bq else 0) := fun S ↦ by
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh S.2) ψ
    have h1' : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior S.1.closedInterior)] TauCeti.W1p.value ψ :=
      ae_mono (Measure.restrict_mono (coe_simplexOpen S.1).symm.subset le_rfl) h1
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
      (value_scalarFEToW1p_ae hmesh ψ_fe)
    filter_upwards [h1', h2, ae_restrict_mem isOpen_interior.measurableSet] with x hx1 hx2 hxS
    rw [hx1, hx2]
    change toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩ x = _
    rw [toConformingScalarFE_apply_of_mem_closure hmesh ⟨ψ_fun, hψ_mem⟩
      (hmesh.closedInterior_subset_closure S.2 (interior_subset hxS))]
    by_cases hST : S = T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hST h]; subst hST
      exact Set.indicator_of_mem (interior_subset hxS) bq
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST, Pi.zero_apply]
      by_cases hxT : x ∈ T.1.closedInterior
      · have hx_not_int : x ∉ interior T.1.closedInterior :=
          Set.disjoint_left.mp
            (hmesh.disjoint_interior S.2 T.2 (Subtype.coe_ne_coe.mpr hST)) hxS
        dsimp only [ψ_fun]
        rw [Set.indicator_of_mem hxT, simplexElementBubble_eq_zero_of_mem_frontier
          ⟨(isClosed_closedInterior T.1).closure_eq.symm ▸ hxT, hx_not_int⟩, zero_mul]
      · exact Set.indicator_of_notMem hxT bq
  have hψ_cell_grad : ∀ S : {S // S ∈ mesh},
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior S.1.closedInterior)]
        (if S = T then gradient bq else 0) := fun S ↦ by
    have h1 := TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh S.2) ψ
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
      (gradient_scalarFEToW1p_ae hmesh ψ_fe)
    have h3 : (ψ_fe.grad : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior S.1.closedInterior)] (if S = T then gradient bq else 0) := by
      have hpg : piecewiseGrad (ConformingFE.toSubmoduleLM ψ_fe) =ᵐ[
          volume.restrict S.1.closedInterior]
          gradient (localPolyRep S.2 (ConformingFE.toSubmoduleLM ψ_fe) : Euc[d] → ℝ) :=
        hmesh.piecewiseGrad_ae_eq_on_closedInterior S.2 _
      have hpg' := ae_mono (Measure.restrict_mono interior_subset le_rfl) hpg
      have hloc : (localPolyRep S.2 (ConformingFE.toSubmoduleLM ψ_fe) : Euc[d] → ℝ) =
          if S = T then bq else 0 := by
        have hEq_on : EqOn (ConformingFE.toSubmoduleLM ψ_fe : Euc[d] → ℝ)
            (if S = T then bq else 0) S.1.closedInterior := fun x hxS ↦ by
          change toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩ x = _
          rw [toConformingScalarFE_apply_of_mem_closure hmesh ⟨ψ_fun, hψ_mem⟩
            (hmesh.closedInterior_subset_closure S.2 hxS)]
          by_cases hST : S = T
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hST h]; subst hST
            exact Set.indicator_of_mem hxS bq
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST, Pi.zero_apply]
            by_cases hxT : x ∈ T.1.closedInterior
            · have hx_not_int : x ∉ interior T.1.closedInterior := fun hxi ↦ by
                have hx_clS : x ∈ closure (interior S.1.closedInterior) :=
                  (closure_interior_closedInterior S.1).symm ▸ hxS
                obtain ⟨y, hyT, hyS⟩ := mem_closure_iff.mp hx_clS _ isOpen_interior hxi
                exact Set.disjoint_left.mp
                  (hmesh.disjoint_interior S.2 T.2 (Subtype.coe_ne_coe.mpr hST)) hyS hyT
              dsimp only [ψ_fun]
              rw [Set.indicator_of_mem hxT, simplexElementBubble_eq_zero_of_mem_frontier
                ⟨(isClosed_closedInterior T.1).closure_eq.symm ▸ hxT, hx_not_int⟩, zero_mul]
            · exact Set.indicator_of_notMem hxT bq
        by_cases hST : S = T
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hST h]
          exact sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero
            (f := (localPolyRep S.2 (ConformingFE.toSubmoduleLM ψ_fe) : Euc[d] → ℝ) - bq)
            (nonempty_interior_closedInterior S.1)
            (Submodule.sub_mem _ (Submodule.coe_mem _) hbq_mem)
            fun x hx ↦ sub_eq_zero.mpr (by
              rw [← eqOn_localPolyRep S.2 (ConformingFE.toSubmoduleLM ψ_fe) hx]
              have h2 := hEq_on hx
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hST h] at h2
              exact h2))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST]
          exact sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero
            (f := (localPolyRep S.2 (ConformingFE.toSubmoduleLM ψ_fe) : Euc[d] → ℝ) - 0)
            (nonempty_interior_closedInterior S.1)
            (Submodule.sub_mem _ (Submodule.coe_mem _) (Submodule.zero_mem _))
            fun x hx ↦ sub_eq_zero.mpr (by
              rw [← eqOn_localPolyRep S.2 (ConformingFE.toSubmoduleLM ψ_fe) hx]
              have h2 := hEq_on hx
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hST] at h2
              exact h2))
      filter_upwards [hpg'] with x hx
      change piecewiseGrad (ConformingFE.toSubmoduleLM ψ_fe) x = _
      rw [hx, hloc]; split_ifs <;> simp
    have h1' : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior S.1.closedInterior)] TauCeti.W1p.gradient ψ :=
      ae_mono (Measure.restrict_mono (coe_simplexOpen S.1).symm.subset le_rfl) h1
    filter_upwards [h1', h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hψ_val_T : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)] bq := by
    have hif : (if T = T then bq else 0) = bq := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have h := hψ_cell_val T
    rwa [hif] at h
  have hψ_val_ne : ∀ S : {S // S ∈ mesh}, S ≠ T →
      (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior S.1.closedInterior)] 0 := fun S hne ↦ by
    have hif : (if S = T then bq else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have h := hψ_cell_val S
    rwa [hif] at h
  have hψ_grad_T :
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] gradient bq := by
    have hif : (if T = T then gradient bq else 0) = gradient bq :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have h := hψ_cell_grad T
    rwa [hif] at h
  have hψ_grad_ne : ∀ S : {S // S ∈ mesh}, S ≠ T →
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior S.1.closedInterior)] 0 := fun S hne ↦ by
    have hif : (if S = T then gradient bq else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have h := hψ_cell_grad S
    rwa [hif] at h
  have hψ_tr_zero : ∀ S : {S // S ∈ mesh}, ∀ i : Fin (d + 1),
      (w1pToBrokenH1 hmesh ψ).facetTrace S i =ᵐ[
        (μHE[d - 1]).restrict (simplexFace S.1 i)] 0 := by
    intro S i
    have htr : (w1pToBrokenH1 hmesh ψ).facetTrace S i =ᵐ[
        (μHE[d - 1]).restrict (simplexFace S.1 i)] (ψ_fe : Euc[d] → ℝ) := by
      rw [← BrokenH1Fun.measure_facet_eq S.1 i]
      refine TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
        (isBounded_simplexOpen S.1) i ((ConformingFE.toSubmoduleLM ψ_fe).2.1.mono (by
          rw [← interior_closedInterior_eq_openPolyhedron, closure_interior_closedInterior]
          exact hmesh.closedInterior_subset_closure S.2)) ?_
      have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh S.2) ψ
      have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
        (value_scalarFEToW1p_ae hmesh ψ_fe)
      rw [interior_closedInterior_eq_openPolyhedron] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      change TauCeti.W1p.value (TauCeti.W1p.restrictL _ ψ) x = ψ_fe x
      rw [hx1, hx2]
    filter_upwards [htr, ae_restrict_mem (isClosed_simplexFace S.1 i).measurableSet] with x hx hfx
    exact hx.trans (hψ_bnd S i hfx)
  exact ⟨ψ, hψ_dir, hψ_val_T, hψ_val_ne, hψ_grad_T, hψ_grad_ne, hψ_tr_zero⟩

private lemma elementBubble_cont_lhs {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (u ψ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (bq : Euc[d] → ℝ)
    (hψ_val_T : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (interior T.1.closedInterior)] bq)
    (hψ_val_ne : ∀ S : {S // S ∈ mesh}, S ≠ T →
      (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → ℝ)
        =ᵐ[volume.restrict (interior S.1.closedInterior)] 0)
    (hψ_grad_T : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → Euc[d])
      =ᵐ[volume.restrict (interior T.1.closedInterior)] gradient bq)
    (hψ_grad_ne : ∀ S : {S // S ∈ mesh}, S ≠ T →
      (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → Euc[d])
        =ᵐ[volume.restrict (interior S.1.closedInterior)] 0) :
    contBilinear data hmesh u ψ =
      ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x * bq x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            gradient bq x⟫ := by
  change brokenContBilinear data hmesh (w1pToBrokenH1 hmesh u) (w1pToBrokenH1 hmesh ψ) = _
  rw [brokenContBilinear_def', Finset.sum_eq_single T]
  · refine integral_congr_ae ?_
    filter_upwards [hψ_val_T, hψ_grad_T] with x hxv hxg
    rw [hxv, hxg]
  · intro S _ hne
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hψ_val_ne S hne, hψ_grad_ne S hne] with x hxv hxg
    rw [hxv, hxg, Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero, inner_zero_right, add_zero]
  · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim

private lemma elementBubble_v_lhs {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (ψ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (bq : Euc[d] → ℝ)
    (hbq_cont : Continuous bq) (hgbq_cont : Continuous (gradient bq))
    (hψ_val_T : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (interior T.1.closedInterior)] bq)
    (hψ_grad_T : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) : Euc[d] → Euc[d])
      =ᵐ[volume.restrict (interior T.1.closedInterior)] gradient bq)
    (hψ_tr_zero : ∀ S : {S // S ∈ mesh}, ∀ i : Fin (d + 1),
      ((w1pToBrokenH1 hmesh ψ).facetTrace S i : Euc[d] → ℝ)
        =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace S.1 i)] 0) :
    ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * bq x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
            gradient bq x⟫ =
      ∫ x in T.1.closedInterior,
        (data.μ * (v.cellPoly T : Euc[d] → ℝ) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) * bq x := by
  have hibp_v := setIntegral_cell_inner_K_grad_brokenDG data v T ((w1pToBrokenH1 hmesh ψ).cell T)
  have hv_grad_eq : ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (v.cellGrad T x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) x⟫ =
      -(∫ x in T.1.closedInterior,
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * bq x) := by
    rw [hibp_v]
    have hsurf0 : ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i ((w1pToBrokenH1 hmesh ψ).cell T) x
            ∂μHE[d - 1] = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae ?_
      have htr : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i ((w1pToBrokenH1 hmesh ψ).cell T) =ᵐ[
          (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)] 0 := hψ_tr_zero T i
      filter_upwards [htr] with x hx; rw [hx, Pi.zero_apply, mul_zero]
    have hvol_l := MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
      (f := fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x *
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) x)
    have hvol_r := MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
      (f := fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * bq x)
    have hvol_eq : ∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T) x =
        ∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * bq x := by
      rw [← hvol_l, ← hvol_r]
      refine integral_congr_ae ?_
      filter_upwards [hψ_val_T] with x hx
      rw [hx]
    rw [hsurf0, add_zero, neg_inj]
    exact hvol_eq
  have hv_val : (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior T.1.closedInterior)] (v.cellPoly T : Euc[d] → ℝ) :=
    ae_mono (Measure.restrict_mono (coe_simplexOpen T.1).symm.subset le_rfl)
      (value_brokenDGToBrokenH1_ae v T)
  have hv_grad : (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (interior T.1.closedInterior)] v.cellGrad T :=
    ae_mono (Measure.restrict_mono (coe_simplexOpen T.1).symm.subset le_rfl)
      (gradient_brokenDGToBrokenH1_ae v T)
  have hi1_cl : IntegrableOn (fun x ↦ data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * bq x))
      T.1.closedInterior :=
    integrableOn_closedInterior_continuous
      (continuous_const.mul ((dg_poly_cont v T).mul hbq_cont))
  have hi2_int : IntegrableOn (fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), gradient bq x⟫)
      (interior T.1.closedInterior) :=
    (integrableOn_closedInterior_continuous
      (((data.cellK T.1).continuous.comp (dg_grad_cont v T)).inner hgbq_cont)).mono_set
      interior_subset
  have hcongr1 : ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * bq x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
            gradient bq x⟫ =
      (∫ x in interior T.1.closedInterior,
          data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * bq x)) +
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (v.cellGrad T x), gradient bq x⟫ := by
    have hsub : ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * bq x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
              gradient bq x⟫ =
        ∫ x in interior T.1.closedInterior,
          data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * bq x) +
            ⟪data.cellK T.1 (v.cellGrad T x), gradient bq x⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val, hv_grad] with x hxv hxg; rw [hxv, hxg]
    rw [hsub, integral_add (hi1_cl.mono_set interior_subset) hi2_int]
  have hcongr2 : ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (v.cellGrad T x), gradient bq x⟫ =
      ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (v.cellGrad T x),
          TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hψ_grad_T] with x hx
    rw [hx]
  have hmu_eq : ∫ x in interior T.1.closedInterior,
        data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * bq x) =
      ∫ x in T.1.closedInterior,
        data.μ * (v.cellPoly T : Euc[d] → ℝ) x * bq x := by
    rw [MeasureTheory.setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hi_div_cl : IntegrableOn
      (fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * bq x)
      T.1.closedInterior :=
    integrableOn_closedInterior_continuous
      (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T)).1.continuous).mul hbq_cont)
  have hi_mu_cl : IntegrableOn
      (fun x ↦ data.μ * (v.cellPoly T : Euc[d] → ℝ) x * bq x) T.1.closedInterior :=
    integrableOn_closedInterior_continuous
      ((continuous_const.mul (dg_poly_cont v T)).mul hbq_cont)
  rw [hcongr1, hcongr2, hv_grad_eq, hmu_eq, ← sub_eq_add_neg,
    ← integral_sub hi_mu_cl hi_div_cl]
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

private lemma elementBubble_residual_id {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh})
    (fproj q bq : Euc[d] → ℝ) (err : BrokenH1Fun hmesh)
    (hfproj : fproj = ((cellL2Proj hmesh p data.hf).cellPoly T : Euc[d] → ℝ))
    (hq : q = fun x ↦ fproj x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
      data.μ * (v.cellPoly T : Euc[d] → ℝ) x)
    (hbq : bq = fun x ↦ simplexElementBubble T.1 x * q x)
    (herr : err = w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) :
    ∫ x in T.1.closedInterior, simplexElementBubble T.1 x * q x ^ 2 =
      (∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (err.cell T) x * bq x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x), gradient bq x⟫) +
      ∫ x in T.1.closedInterior, (fproj x - data.f x) * bq x := by
  classical
  have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p := by
    rw [hq, hfproj]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ ((cellL2Proj hmesh p data.hf).cellPoly T).2
        (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T))
      (Submodule.smul_mem _ data.μ (v.cellPoly T).2)
  have hbq_mem : bq ∈ Module.polyFunSubmodule Euc[d] (d + 1 + p) := by
    rw [hbq]
    exact mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T.1) hq_mem
  have hbq_cont : Continuous bq :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hbq_mem).1.continuous
  have hgbq_cont : Continuous (gradient bq) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hbq_mem).2
  obtain ⟨ψ, hψ_dir, hψ_val_T, hψ_val_ne, hψ_grad_T, hψ_grad_ne, hψ_tr_zero⟩ :=
    elementBubble_test_props hmesh hpart T q hq_mem
  rw [← hbq] at hψ_val_T hψ_grad_T
  have hweak := hu.2 ψ hψ_dir
  have hcont_rhs : contRhs data hmesh hpart (w1pToBrokenH1 hmesh ψ) =
      ∫ x in interior T.1.closedInterior, data.f x * bq x := by
    rw [contRhs_def']
    have hN0 : ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
        data.gN x * (w1pToBrokenH1 hmesh ψ).facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
          ∂μHE[d - 1] = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ integral_eq_zero_of_ae ?_
      filter_upwards [hψ_tr_zero
        ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [hN0, add_zero, Finset.sum_eq_single T]
    · refine integral_congr_ae ?_
      filter_upwards [hψ_val_T] with x hx; rw [hx]
    · intro S _ hne
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hψ_val_ne S hne] with x hx; rw [hx, Pi.zero_apply, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  have hcont_lhs :=
    elementBubble_cont_lhs data hmesh T u ψ bq hψ_val_T hψ_val_ne hψ_grad_T hψ_grad_ne
  have hv_lhs := elementBubble_v_lhs data hmesh v T ψ bq hbq_cont hgbq_cont
    hψ_val_T hψ_grad_T hψ_tr_zero
  have hf_T : MemLp data.f 2 (volume.restrict T.1.closedInterior) :=
    memLp_closedInterior_data_f data hmesh T
  have hfproj_cont : Continuous fproj := by
    rw [hfproj]
    exact (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      ((cellL2Proj hmesh p data.hf).cellPoly T).2).1.continuous
  have hi_f : Integrable (fun x ↦ data.f x * bq x) (volume.restrict T.1.closedInterior) :=
    hf_T.integrable_mul (memLp_closedInterior_continuous hbq_cont)
  have hi_fp : Integrable (fun x ↦ fproj x * bq x) (volume.restrict T.1.closedInterior) :=
    integrableOn_closedInterior_continuous (hfproj_cont.mul hbq_cont)
  have hi_div : Integrable (fun x ↦
        (data.μ * (v.cellPoly T : Euc[d] → ℝ) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) * bq x)
      (volume.restrict T.1.closedInterior) :=
    integrableOn_closedInterior_continuous
      (((continuous_const.mul (dg_poly_cont v T)).sub
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T)).1.continuous).mul hbq_cont)
  have herr_int : ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (err.cell T) x * bq x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x), gradient bq x⟫) =
      contBilinear data hmesh u ψ -
        ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x * bq x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
              gradient bq x⟫ := by
    rw [hcont_lhs]
    have hiu := memLp_closedInterior_continuous (T := T.1) hbq_cont
    have hig := memLp_closedInterior_continuous (T := T.1) hgbq_cont
    have hi_u1 := integrable_cell_test_inner data hmesh (w1pToBrokenH1 hmesh u) T hiu hig
    have hi_v1 := integrable_cell_test_inner data hmesh (brokenDGToBrokenH1 hmesh p v) T hiu hig
    rw [← integral_sub hi_u1 hi_v1]
    refine integral_congr_ae ?_
    have hce : err.cell T = (w1pToBrokenH1 hmesh u).cell T -
        (brokenDGToBrokenH1 hmesh p v).cell T := by rw [herr]; rfl
    have hv_ae : (TauCeti.W1p.value (err.cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x -
          TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x := by
      rw [← coe_simplexOpen T.1, hce]; exact TauCeti.W1p.value_sub_ae _ _
    have hg_ae : (TauCeti.W1p.gradient (err.cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x -
          TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x := by
      rw [← coe_simplexOpen T.1, hce, TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hv_ae, hg_ae] with x hxv hxg
    rw [hxv, hxg]; simp only [map_sub, inner_sub_left]; ring
  have hi_res : Integrable (fun x ↦ (fproj x - data.f x) * bq x)
      (volume.restrict T.1.closedInterior) :=
    (hi_fp.sub hi_f).congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hi_sub : Integrable (fun x ↦ data.f x * bq x -
        (data.μ * (v.cellPoly T : Euc[d] → ℝ) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) * bq x)
      (volume.restrict T.1.closedInterior) := hi_f.sub hi_div
  rw [herr_int, hweak, hcont_rhs,
    setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
    hv_lhs, ← integral_sub hi_f hi_div, ← integral_add hi_sub hi_res]
  refine integral_congr_ae (.of_forall fun x ↦ by rw [hbq, hq]; ring)

/-- Local element residual efficiency bound (Eq. (4.14)):
for any `v ∈ BrokenDGSpace hmesh p` and `T : {S // S ∈ mesh}`,
`etaRCellSq data hmesh p v T ≤ C * (kMaxCell T / kMinCell T) * ‖u - v‖_{E, T}^2 +
C * osc_T(f)^2` with `C > 0` depending only on `(d, p, σ)`. -/
theorem alpha1_cellResidual_sq_le (d p : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}, IsWeakSolution data hmesh hpart u →
      ∀ (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}),
      alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior, cellResidual data v T x ^ 2 ≤
        C * (data.kMaxCell T.1 / data.kMinCell T.1) *
            cellEnergyNormSq data hmesh T (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
          C * dataOscCellSq data hmesh p T := by
  classical
  obtain ⟨c_b, hcb_pos, hcb⟩ := exists_elementBubble_l2_coercive d p
  obtain ⟨C_b, hCb_pos, hCb⟩ := exists_elementBubble_grad_bound d p σ
  let C1 : ℝ := (2 * C_b / c_b + 1) ^ 2 * 4
  let C : ℝ := max (2 * C1) 2
  refine ⟨C, by positivity, fun {Ω mesh Q} hmesh {Γ_D Γ_N} hpart data {u} hu v T ↦ ?_⟩
  let fproj : Euc[d] → ℝ := ((cellL2Proj hmesh p data.hf).cellPoly T : Euc[d] → ℝ)
  let q : Euc[d] → ℝ := fun x ↦
    fproj x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
      data.μ * (v.cellPoly T : Euc[d] → ℝ) x
  have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p :=
    Submodule.sub_mem _
      (Submodule.add_mem _ ((cellL2Proj hmesh p data.hf).cellPoly T).2
        (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T))
      (Submodule.smul_mem _ data.μ (v.cellPoly T).2)
  let bq : Euc[d] → ℝ := fun x ↦ simplexElementBubble T.1 x * q x
  have hbq_mem : bq ∈ Module.polyFunSubmodule Euc[d] (d + 1 + p) :=
    mul_mem_polyFunSubmodule (simplexElementBubble_mem_polyFunSubmodule T.1) hq_mem
  have hbq_diff := differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hbq_mem
  have hbq_cont : Continuous bq := hbq_diff.1.continuous
  have hgbq_cont : Continuous (gradient bq) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp hbq_diff.2
  let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  have hdiff_id :=
    elementBubble_residual_id data hmesh hpart hu v T fproj q bq err rfl rfl rfl rfl
  have hq_norm_le : Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2) ≤
      (2 * C_b / c_b + 1) *
        ((Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) *
            Real.sqrt (cellEnergyNormSq data hmesh T err) +
          Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)) :=
    elementBubble_q_norm_le data hmesh T err hcb_pos hCb_pos q fproj bq
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        ((cellL2Proj hmesh p data.hf).cellPoly T).2).1.continuous
      hbq_cont hgbq_cont (hcb T.1 q hq_mem) (hCb (hmesh.isShapeRegularSimplex T.2) q hq_mem).1
      (hCb (hmesh.isShapeRegularSimplex T.2) q hq_mem).2 hdiff_id
  have htri : Real.sqrt (∫ x in T.1.closedInterior, cellResidual data v T x ^ 2) ≤
      Real.sqrt (∫ x in T.1.closedInterior, q x ^ 2) +
        Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2) :=
    alpha1_cellResidual_tri_sqrt data hmesh v T q fproj
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq_mem).1.continuous
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        ((cellL2Proj hmesh p data.hf).cellPoly T).2).1.continuous
      (by ext x; rw [cellResidual_apply']; dsimp only [q]; ring)
  have ha1_nn : 0 ≤ alpha1Cell data T.1 := by
    rw [alpha1Cell_def']
    exact le_min (div_nonneg (diam_closedInterior_pos T.1).le (Real.sqrt_nonneg _))
      (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have ha1_mul : alpha1Cell data T.1 *
      (Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ) ≤
      2 * Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) :=
    alpha1_mul_bound data hmesh T
  have htot_sqrt : alpha1Cell data T.1 *
      Real.sqrt (∫ x in T.1.closedInterior, cellResidual data v T x ^ 2) ≤
      (2 * C_b / c_b + 1) * 2 *
        (Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) *
            Real.sqrt (cellEnergyNormSq data hmesh T err) +
          alpha1Cell data T.1 *
            Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)) := by
    let K := 2 * C_b / c_b + 1
    let E := Real.sqrt (cellEnergyNormSq data hmesh T err)
    let F := Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)
    let R := Real.sqrt (∫ x in T.1.closedInterior, cellResidual data v T x ^ 2)
    let a := alpha1Cell data T.1
    let w := Real.sqrt (data.kMaxCell T.1) / cellDiam T.1 + Real.sqrt data.μ
    let r := Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1)
    have ha_tri : a * R ≤ a * (K * (w * E + F) + F) :=
      mul_le_mul_of_nonneg_left (htri.trans (add_le_add hq_norm_le le_rfl)) ha1_nn
    have hcoef_ge1 : 1 ≤ K :=
      le_add_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two hCb_pos.le) hcb_pos.le)
    have haF_nn : 0 ≤ a * F := mul_nonneg ha1_nn (Real.sqrt_nonneg _)
    have hK_nn : 0 ≤ K := zero_le_one.trans hcoef_ge1
    have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
    calc a * R
        ≤ a * (K * (w * E + F) + F) := ha_tri
      _ = K * ((a * w) * E + a * F) + a * F := by ring
      _ ≤ K * ((2 * r) * E + a * F) + K * (a * F) := by
            refine add_le_add ?_ (le_mul_of_one_le_left haF_nn hcoef_ge1)
            exact mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right ha1_mul hE_nn) le_rfl) hK_nn
      _ = K * 2 * (r * E + a * F) := by ring
  have hkmin_pos := data.hkMin_pos T.1 T.2
  have hratio_nn : 0 ≤ data.kMaxCell T.1 / data.kMinCell T.1 :=
    div_nonneg (hkmin_pos.le.trans (data.kMinCell_le_kMaxCell T.2)) hkmin_pos.le
  have h_lhs : (alpha1Cell data T.1 *
        Real.sqrt (∫ x in T.1.closedInterior, cellResidual data v T x ^ 2)) ^ 2 =
      alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior, cellResidual data v T x ^ 2 := by
    rw [mul_pow]; congr 1; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  let A := Real.sqrt (data.kMaxCell T.1 / data.kMinCell T.1) *
    Real.sqrt (cellEnergyNormSq data hmesh T err)
  let B := alpha1Cell data T.1 * Real.sqrt (∫ x in T.1.closedInterior, (data.f x - fproj x) ^ 2)
  have hsq1 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have hA2 : A ^ 2 = (data.kMaxCell T.1 / data.kMinCell T.1) *
      cellEnergyNormSq data hmesh T err := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hratio_nn, Real.sq_sqrt (cellEnergyNormSq_nonneg data hmesh T err)]
  have hB2 : B ^ 2 = dataOscCellSq data hmesh p T := by
    rw [dataOscCellSq_def']
    dsimp only [B, fproj]
    rw [mul_pow]; congr 1; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have h_rhs : ((2 * C_b / c_b + 1) * 2 * (A + B)) ^ 2 ≤
      (2 * C1) * ((data.kMaxCell T.1 / data.kMinCell T.1) * cellEnergyNormSq data hmesh T err +
        dataOscCellSq data hmesh p T) := by
    have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
    calc ((2 * C_b / c_b + 1) * 2 * (A + B)) ^ 2
        = C1 * (A + B) ^ 2 := by dsimp only [C1]; ring
      _ ≤ C1 * (2 * A ^ 2 + 2 * B ^ 2) := mul_le_mul_of_nonneg_left hsq1 hC1_nn
      _ = (2 * C1) * (A ^ 2 + B ^ 2) := by ring
      _ = _ := by rw [hA2, hB2]
  have hpow := pow_le_pow_left₀ (mul_nonneg ha1_nn (Real.sqrt_nonneg _)) htot_sqrt 2
  rw [h_lhs] at hpow
  refine hpow.trans (h_rhs.trans ?_)
  have hC1 : 2 * C1 ≤ C := le_max_left _ _
  rw [mul_add, ← mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hratio_nn)
      (cellEnergyNormSq_nonneg data hmesh T err))
    (mul_le_mul_of_nonneg_right hC1 (dataOscCellSq_nonneg data hmesh p T))

/-- Local element residual efficiency bound (Eq. (4.14)):
for any `v ∈ BrokenDGSpace hmesh p` and `T : {S // S ∈ mesh}`,
`etaRCellSq data hmesh p v T ≤ C * (kMaxCell T / kMinCell T) * ‖u - v‖_{E, T}^2 +
C * osc_T(f)^2` with `C > 0` depending only on `(d, p, σ)`. -/
theorem etaRCellSq_efficiency_arbitrary (d p : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}, IsWeakSolution data hmesh hpart u →
      ∀ (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}),
      etaRCellSq data hmesh p v T ≤
        C * (data.kMaxCell T.1 / data.kMinCell T.1) *
            cellEnergyNormSq data hmesh T (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
          C * dataOscCellSq data hmesh p T := by
  obtain ⟨C, hC_pos, hbd⟩ := alpha1_cellResidual_sq_le d p σ
  refine ⟨C, hC_pos, fun {Ω mesh Q} hmesh {Γ_D Γ_N} hpart data {u} hu v T ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict T.1.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T.1).measure_lt_top⟩
  have hf_T : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
    exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
  have hres_mem : MemLp (cellResidual data v T) 2 (volume.restrict T.1.closedInterior) :=
    (hf_T.add (memLp_closedInterior_continuous
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (cellDivKGrad_mem_polyFunSubmodule (data.cellK T.1) v T)).1.continuous)).sub
      ((memLp_closedInterior_continuous (dg_poly_cont v T)).const_mul _)
  have hres_int : IntegrableOn (cellResidual data v T) T.1.closedInterior volume :=
    hres_mem.integrable one_le_two
  rw [etaRCellSq_def']
  exact (mul_le_mul_of_nonneg_left
    (setIntegral_sub_cellMeanValue_sq_le T.1 hres_int
      hres_mem.integrable_sq) (sq_nonneg _)).trans (hbd hmesh hpart data hu v T)

end ElementResidualEfficiency

end Papers.arxiv_2611_13588

