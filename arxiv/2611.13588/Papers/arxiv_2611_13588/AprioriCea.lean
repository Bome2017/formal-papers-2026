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

public import Papers.arxiv_2611_13588.OptimalCandidate
public import Papers.arxiv_2611_13588.AprioriNorm
public import Papers.arxiv_2611_13588.PredictionWellPosedness
public import Papers.arxiv_2611_13588.WellPosedness

import Papers.arxiv_2611_13588.AposterioriHelpers

/-!
# Céa-Type Prediction Error Estimate for the Weighted SIPG Scheme

Establishes the $K$- and $h$-robust continuity bound `abs_dgBilinearWkp_le` for the
extended $H^2(\mathcal{T}_h)$ SIPG bilinear form and proves Lemma 3 Part 1
(`lemma_dG_convergence_cea`), built under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section AprioriCeaSection

variable {d p : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
private lemma deltaPlus_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (F : MeshSimplex[d] × Fin (d + 1)) :
    data.deltaPlus F =
      ⟪data.cellK F.1 (simplexOutwardNormal F.1 F.2), simplexOutwardNormal F.1 F.2⟫ := rfl

private lemma omegaPlus_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : MeshSimplex[d] × Fin (d + 1)) :
    data.omegaPlus hmesh F =
      harmonicWeightLeft (data.deltaPlus F) (data.deltaMinus hmesh F) := rfl

private lemma omegaMinus_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : MeshSimplex[d] × Fin (d + 1)) :
    data.omegaMinus hmesh F =
      harmonicWeightRight (data.deltaPlus F) (data.deltaMinus hmesh F) := rfl

private lemma cellGradBoundaryNormSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (uT : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    cellGradBoundaryNormSq data T uT =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        ⟪data.cellK T.1 (cellGradFacetTrace T.1 i uT x),
          cellGradFacetTrace T.1 i uT x⟫ ∂μHE[d - 1] := rfl

private lemma dgJmp'_eq (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) (z : BrokenDGSpace hmesh p) (x : Euc[d]) :
    dgJmp' hmesh F z x =
      (z.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
          (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x -
        (z.cellPoly ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
            (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ : Euc[d] → ℝ) x := rfl

private lemma wkpAvgFlux_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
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

private lemma dgBilinearWkp_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (z : BrokenH1Fun hmesh)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) :
    dgBilinearWkp data hmesh hpart γ₀ p z zCells w =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x -
          dgAvgK' data hmesh F w x * z.facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x *
            dgJmp' hmesh F w x) ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * z.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F w x) ∂μHE[d - 1]) := rfl

theorem sum_interior_partner_add_dirichlet_face_le
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (φ : MeshSimplex[d] × Fin (d + 1) → ℝ) (hφ : ∀ F, 0 ≤ φ F) :
    (∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F))) +
        ∑ F ∈ Γ_D, φ F ≤
      ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), φ (T.1, i) := by
  classical
  rw [sum_orientedInteriorFacets_add_partner hmesh φ, ← sum_cellInteriorFacets Ω mesh φ,
    ← sum_cellSubset_eq hpart.subset_dirichlet φ, ← Finset.sum_add_distrib,
    ← Finset.sum_attach mesh]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  have hdisj : Disjoint (cellInteriorFacets Ω mesh T.1) (cellDirichletFacets Γ_D T.1) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (mem_interiorMeshFacets_iff.mp (mem_cellInteriorFacets_iff.mp hp1).1).2
        (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hp2).1)).2
  rw [← Finset.sum_union hdisj]
  have hsub : cellInteriorFacets Ω mesh T.1 ∪ cellDirichletFacets Γ_D T.1 ⊆
      Finset.univ.image (fun i : Fin (d + 1) ↦ (T.1, i)) := fun p hp ↦
    Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext (by
      rcases Finset.mem_union.mp hp with h | h
      · exact (mem_cellInteriorFacets_iff.mp h).2.symm
      · exact (mem_cellDirichletFacets_iff.mp h).2.symm) rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hφ _).trans_eq ?_
  exact Finset.sum_image fun i _ j _ hij ↦ (Prod.ext_iff.mp hij).2

private lemma sum_wkpAvgFlux_sq_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (wkpAvgFlux data hmesh zCells F x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x) ^ 2
          ∂μHE[d - 1]) ≤
      2 * ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T) := by
  classical
  have hface_flux : ∀ (T : {S // S ∈ mesh}) (j : Fin (d + 1)),
      ∫ x in simplexFace T.1 j,
        (cellNormalFluxTrace (data.cellK T.1) T.1 j (zCells T) x) ^ 2 ∂μHE[d - 1] ≤
      data.deltaPlus (T.1, j) * ∫ x in simplexFace T.1 j,
        ⟪data.cellK T.1 (cellGradFacetTrace T.1 j (zCells T) x),
          cellGradFacetTrace T.1 j (zCells T) x⟫ ∂μHE[d - 1] := fun T j ↦ by
    have hfl := cellNormalFluxTrace_eq_inner_cellGradFacetTrace_ae data T j (zCells T)
    have hsq := integral_congr_ae (hfl.mono fun x hx ↦ congrArg (· ^ 2) hx)
    rw [hsq, ← integral_const_mul]
    refine setIntegral_mono_on (((cellNormalFluxTrace_memLp (data.cellK T.1) T.1 j
      (zCells T)).integrable_sq).congr (hfl.mono fun x hx ↦ by dsimp only; rw [hx]))
      ((integrableOn_cellGradFacetTrace_K data T j (zCells T)).const_mul _)
      (isClosed_simplexFace T.1 j).measurableSet fun x _ ↦ ?_
    rw [mul_comm]; exact sq_inner_cellK_le' data T.2 _ (simplexOutwardNormal T.1 j)
  let φ : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then
      cellDiam F.1 * ∫ x in simplexFace F.1 F.2,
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
        (hf1_m.integrable_sq.const_mul _) (hf2_m.integrable_sq.const_mul _),
        ← integral_const_mul]
      refine setIntegral_mono_on (((hf1_m.const_mul (data.omegaPlus hmesh F.1)).sub
          (hf2_m.const_mul (data.omegaMinus hmesh F.1))).integrable_sq.congr
        (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply]
          rw [wkpAvgFlux_eq]
          ring))
        (((hf1_m.integrable_sq.const_mul _).add
          (hf2_m.integrable_sq.const_mul _)).const_mul _)
        (isClosed_simplexFace F.1.1 F.1.2).measurableSet fun x _ ↦ ?_
      rw [wkpAvgFlux_eq, omegaPlus_eq, omegaMinus_eq]
      nlinarith [sq_nonneg (harmonicWeightLeft (data.deltaPlus F.1) (data.deltaMinus hmesh F.1) *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x +
        harmonicWeightRight (data.deltaPlus F.1) (data.deltaMinus hmesh F.1) *
          cellNormalFluxTrace (data.cellK T2.1)
            (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (zCells T2) x)]
    have htr1 := hface_flux T1 F.1.2
    have htr2 : ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
            (hmesh.interiorPartner F.1).2 (zCells T2) x) ^ 2 ∂μHE[d - 1] ≤
        data.deltaPlus (hmesh.interiorPartner F.1) *
          ∫ x in simplexFace (hmesh.interiorPartner F.1).1
              (hmesh.interiorPartner F.1).2,
            ⟪data.cellK T2.1 (cellGradFacetTrace (hmesh.interiorPartner F.1).1
                (hmesh.interiorPartner F.1).2 (zCells T2) x),
              cellGradFacetTrace (hmesh.interiorPartner F.1).1
                (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1] := by
      have h := hface_flux T2 (hmesh.interiorPartner F.1).2
      conv_lhs at h => rw [← (hmesh.interiorPartner_spec hF).2.1]
      exact h
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1
    have hw_sum := data.sigmaF_interior_weighted_sq hmesh hF
    have hw1_nn := mul_nonneg (sq_nonneg (data.omegaPlus hmesh F.1)) (data.deltaPlus_pos hT1).le
    have hw2_nn := mul_nonneg (sq_nonneg (data.omegaMinus hmesh F.1))
      (data.deltaMinus_pos hmesh hF).le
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
    have hdm_eq : data.deltaMinus hmesh F.1 =
        data.deltaPlus (hmesh.interiorPartner F.1) :=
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
                    (hmesh.interiorPartner F.1).2 (zCells T2) x⟫ ∂μHE[d - 1]))) := by
          refine mul_le_mul_of_nonneg_left (havg_sq.trans (mul_le_mul_of_nonneg_left (add_le_add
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
      _ ≤ 2 * (1 * φ F.1 + 1 * φ (hmesh.interiorPartner F.1)) := by
          simp only [φ, dite_eq_left hT1, dite_eq_left hT2]
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul hw1_le (mul_le_mul_of_nonneg_right hfd1 hG1_nn)
              (mul_nonneg hdiam.le hG1_nn) zero_le_one)
            (mul_le_mul hw2_le (mul_le_mul_of_nonneg_right hfd2 hG2_nn)
              (mul_nonneg hdiam.le hG2_nn) zero_le_one)) (by norm_num)
      _ = 2 * (φ F.1 + φ (hmesh.interiorPartner F.1)) := by ring
  have hdir_le : (∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x) ^ 2
          ∂μHE[d - 1]) ≤
      2 * ∑ F ∈ Γ_D, φ F := by
    rw [← Finset.sum_attach Γ_D φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hFb := hpart.subset_dirichlet F.2; have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    have hsig_eq : data.sigmaF hmesh F.1 = data.deltaPlus F.1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsig := data.sigmaF_pos hmesh hT1; have htr := hface_flux ⟨F.1.1, hT1⟩ F.1.2
    have hG_nn : 0 ≤ ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK F.1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x),
          cellGradFacetTrace F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x⟫ ∂μHE[d - 1] :=
      integral_nonneg fun x ↦
        (mul_nonneg (data.hkMin_pos F.1.1 hT1).le (sq_nonneg _)).trans
          (data.hk_bounds F.1.1 hT1 _).1
    have h1 : (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x) ^ 2
          ∂μHE[d - 1] ≤ φ F.1 := by
      calc (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            (cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x) ^ 2
            ∂μHE[d - 1]
          ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) * (data.deltaPlus F.1 *
              ∫ x in simplexFace F.1.1 F.1.2,
                ⟪data.cellK F.1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x),
                  cellGradFacetTrace F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x⟫ ∂μHE[d - 1]) :=
            mul_le_mul_of_nonneg_left htr (div_nonneg (faceDiam_pos hd F.1).le hsig.le)
        _ = faceDiam F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              ⟪data.cellK F.1.1 (cellGradFacetTrace F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x),
                cellGradFacetTrace F.1.1 F.1.2 (zCells ⟨F.1.1, hT1⟩) x⟫ ∂μHE[d - 1] := by
            rw [hsig_eq]; field_simp [(data.deltaPlus_pos hT1).ne']
        _ ≤ φ F.1 := by
            simp only [φ, dite_eq_left hT1]
            exact mul_le_mul_of_nonneg_right (faceDiam_le_cellDiam F.1.1 F.1.2) hG_nn
    linarith [hφ_nn F.1]
  calc _ ≤ 2 * (∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F)) +
          ∑ F ∈ Γ_D, φ F) := by linarith [hint_le, hdir_le]
    _ ≤ 2 * ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), φ (T.1, i) :=
        mul_le_mul_of_nonneg_left (sum_interior_partner_add_dirichlet_face_le hmesh hpart φ hφ_nn)
          (by norm_num)
    _ = 2 * ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T) := by
        congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [cellGradBoundaryNormSq_eq]
        simp only [φ, dite_eq_left T.2, Finset.mul_sum]

private lemma sum_dgAvgK'_and_dgFluxD'_sq_le {C_tr : ℝ} (hd : 2 ≤ d) (hCtr_pos : 0 < C_tr)
    (hCtr : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ (i : Fin (d + 1)) {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
      ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam (T, i))⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (w : BrokenDGSpace hmesh p) :
    (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (dgAvgK' data hmesh F w x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (dgFluxD' data hmesh hpart F w x) ^ 2 ∂μHE[d - 1]) ≤
      2 * C_tr * ((d : ℝ) + 1) *
        brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p w) := by
  classical
  let E_K : MeshSimplex[d] → ℝ := fun T ↦ if hT : T ∈ mesh then
    ∫ x in T.closedInterior,
      ⟪data.cellK T (w.cellGrad ⟨T, hT⟩ x), w.cellGrad ⟨T, hT⟩ x⟫ else 0
  have hEK_nn : ∀ T ∈ mesh, 0 ≤ E_K T := fun T hT ↦ by
    simp only [E_K, dite_eq_left hT]; exact integral_nonneg fun x ↦
      (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans (data.hk_bounds T hT _).1
  have hEK_sum : ∑ T ∈ mesh, E_K T ≤
      brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p w) := by
    rw [← Finset.sum_attach mesh E_K, brokenEnergyNormSq_def'', brokenContBilinear_def'']
    refine Finset.sum_le_sum fun T _ ↦ ?_; simp only [E_K, dite_eq_left T.2]
    have hv_ae : (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] (w.cellPoly T : Euc[d] → ℝ) := by
      rw [show (volume.restrict (interior T.1.closedInterior) : Measure Euc[d]) =
        volume.restrict (simplexOpen T.1 : Set Euc[d]) from
          congrArg volume.restrict (coe_simplexOpen T.1).symm]
      exact value_brokenDGToBrokenH1_ae w T
    have hg_ae : (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w).cell T) :
        Euc[d] → Euc[d]) =ᵐ[volume.restrict (interior T.1.closedInterior)] w.cellGrad T := by
      rw [show (volume.restrict (interior T.1.closedInterior) : Measure Euc[d]) =
        volume.restrict (simplexOpen T.1 : Set Euc[d]) from
          congrArg volume.restrict (coe_simplexOpen T.1).symm]
      exact gradient_brokenDGToBrokenH1_ae w T
    have hc1 : Continuous (fun x ↦ ⟪data.cellK T.1 (w.cellGrad T x), w.cellGrad T x⟫) :=
      ((data.cellK T.1).continuous.comp (dg_grad_cont w T)).inner (dg_grad_cont w T)
    refine (setIntegral_mono_on (integrableOn_closedInterior_continuous hc1)
      (integrableOn_closedInterior_continuous
        ((continuous_const.mul ((dg_poly_cont w T).mul (dg_poly_cont w T))).add hc1))
      (isClosed_closedInterior T.1).measurableSet
      fun x _ ↦ le_add_of_nonneg_left (mul_nonneg data.hμ.le (mul_self_nonneg _))).trans_eq ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae, hg_ae] with x hxv hxg
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [hxv, hxg]
  have hflux : ∀ {T : {S // S ∈ mesh}} (j : Fin (d + 1)),
      ∫ x in simplexFace T.1 j,
        ⟪data.cellK T.1 (w.cellGrad T x), simplexOutwardNormal T.1 j⟫ ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam (T.1, j))⁻¹ * data.deltaPlus (T.1, j) * E_K T.1 := fun {T} j ↦ by
    let n := simplexOutwardNormal T.1 j
    let q : Euc[d] → ℝ := fun x ↦ ⟪data.cellK T.1 (w.cellGrad T x), n⟫
    have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p := by
      rw [show q = fun x ↦ ⟪gradient (w.cellPoly T : Euc[d] → ℝ) x, data.cellK T.1 n⟫ from
        funext fun x ↦ data.kSymm T.1 T.2 (w.cellGrad T x) n]
      exact poly_inner_grad_mem (w.cellPoly T) (data.cellK T.1 n)
    have hint_le : ∫ x in T.1.closedInterior, (q x) ^ 2 ≤
        ⟪data.cellK T.1 n, n⟫ * E_K T.1 := by
      have hc2 : Continuous (fun x ↦ ⟪data.cellK T.1 n, n⟫ *
          ⟪data.cellK T.1 (w.cellGrad T x), w.cellGrad T x⟫) := continuous_const.mul
        (((data.cellK T.1).continuous.comp (dg_grad_cont w T)).inner (dg_grad_cont w T))
      refine (setIntegral_mono_on (integrableOn_closedInterior_continuous
        ((((data.cellK T.1).continuous.comp (dg_grad_cont w T)).inner continuous_const).pow 2))
        (integrableOn_closedInterior_continuous hc2)
        (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_).trans_eq ?_
      · rw [mul_comm]; exact sq_inner_cellK_le' data T.2 (w.cellGrad T x) n
      · rw [integral_const_mul]; simp only [E_K, dite_eq_left T.2]
    calc ∫ x in simplexFace T.1 j, (q x) ^ 2 ∂μHE[d - 1]
        ≤ C_tr * (faceDiam (T.1, j))⁻¹ * ∫ x in T.1.closedInterior, (q x) ^ 2 :=
          hCtr (hmesh.isShapeRegularSimplex T.2) j hq_mem
      _ ≤ C_tr * (faceDiam (T.1, j))⁻¹ * (⟪data.cellK T.1 n, n⟫ * E_K T.1) :=
          mul_le_mul_of_nonneg_left hint_le
            (mul_nonneg hCtr_pos.le (inv_nonneg.mpr (faceDiam_pos hd (T.1, j)).le))
      _ = _ := by rw [deltaPlus_eq]; dsimp only [n]; ring
  let φ : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦ E_K F.1
  have hφ_nn : ∀ F, 0 ≤ φ F := fun F ↦ by
    by_cases hT : F.1 ∈ mesh
    · exact hEK_nn F.1 hT
    · simp only [φ, E_K, dite_eq_right hT, le_rfl]
  have hAint_le : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (dgAvgK' data hmesh F w x) ^ 2 ∂μHE[d - 1]) ≤
      2 * C_tr * ∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F)) := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      φ F + φ (hmesh.interiorPartner F), Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, hT1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1, hT2⟩
    let nF := simplexOutwardNormal F.1.1 F.1.2
    let A1 := fun x ↦ ⟪data.cellK T1.1 (w.cellGrad T1 x), nF⟫
    let A2 := fun x ↦ ⟪data.cellK T2.1 (w.cellGrad T2 x), nF⟫
    have hA1_c : Continuous A1 :=
      ((data.cellK T1.1).continuous.comp (dg_grad_cont w T1)).inner continuous_const
    have hA2_c : Continuous A2 :=
      ((data.cellK T2.1).continuous.comp (dg_grad_cont w T2)).inner continuous_const
    have havg_sq :
        ∫ x in simplexFace F.1.1 F.1.2, (dgAvgK' data hmesh F w x) ^ 2 ∂μHE[d - 1] ≤
        2 * (data.omegaPlus hmesh F.1 ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (A1 x) ^ 2 ∂μHE[d - 1] +
          data.omegaMinus hmesh F.1 ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (A2 x) ^ 2 ∂μHE[d - 1]) := by
      have hi1 : IntegrableOn (fun x ↦ (A1 x) ^ 2) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
        integrableOn_face_continuous (hA1_c.pow 2)
      have hi2 : IntegrableOn (fun x ↦ (A2 x) ^ 2) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
        integrableOn_face_continuous (hA2_c.pow 2)
      rw [← integral_const_mul (data.omegaPlus hmesh F.1 ^ 2),
        ← integral_const_mul (data.omegaMinus hmesh F.1 ^ 2)]
      have hadd := integral_add (hi1.const_mul (data.omegaPlus hmesh F.1 ^ 2))
        (hi2.const_mul (data.omegaMinus hmesh F.1 ^ 2))
      change _ ≤ 2 * (_ + _)
      rw [← hadd, ← integral_const_mul]
      refine setIntegral_mono_on
        (integrableOn_face_continuous
          (((continuous_const.mul hA1_c).add (continuous_const.mul hA2_c)).pow 2))
        (((hi1.const_mul _).add (hi2.const_mul _)).const_mul 2)
        (isClosed_simplexFace F.1.1 F.1.2).measurableSet fun x _ ↦ ?_
      change (data.omegaPlus hmesh F.1 * A1 x + data.omegaMinus hmesh F.1 * A2 x) ^ 2 ≤
        2 * (data.omegaPlus hmesh F.1 ^ 2 * (A1 x) ^ 2 + data.omegaMinus hmesh F.1 ^ 2 * (A2 x) ^ 2)
      nlinarith [sq_nonneg (data.omegaPlus hmesh F.1 * A1 x - data.omegaMinus hmesh F.1 * A2 x)]
    have htr1 : ∫ x in simplexFace F.1.1 F.1.2, (A1 x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K T1.1 := hflux (T := T1) F.1.2
    have htr2 : ∫ x in simplexFace F.1.1 F.1.2, (A2 x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam F.1)⁻¹ * data.deltaMinus hmesh F.1 * E_K T2.1 := by
      have h := hflux (T := T2) (hmesh.interiorPartner F.1).2
      conv_lhs at h => rw [← (hmesh.interiorPartner_spec hF).2.1]
      rw [faceDiam_partner hmesh hF, data.deltaPlus_partner hmesh hF] at h
      refine h.trans_eq' (integral_congr_ae (.of_forall fun x ↦ ?_))
      dsimp only [A2, nF]
      rw [(hmesh.interiorPartner_spec hF).2.2, inner_neg_right, neg_sq]
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1
    have hw_sum := data.sigmaF_interior_weighted_sq hmesh hF
    have hw1_nn := mul_nonneg (sq_nonneg (data.omegaPlus hmesh F.1)) (data.deltaPlus_pos hT1).le
    have hw2_nn := mul_nonneg (sq_nonneg (data.omegaMinus hmesh F.1))
      (data.deltaMinus_pos hmesh hF).le
    have hw1_le : data.omegaPlus hmesh F.1 ^ 2 * data.deltaPlus F.1 /
        data.sigmaF hmesh F.1 ≤ 1 := (div_le_one hsig).mpr (by linarith)
    have hw2_le : data.omegaMinus hmesh F.1 ^ 2 * data.deltaMinus hmesh F.1 /
        data.sigmaF hmesh F.1 ≤ 1 := (div_le_one hsig).mpr (by linarith)
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgAvgK' data hmesh F w x) ^ 2 ∂μHE[d - 1]
        ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) * (2 * (data.omegaPlus hmesh F.1 ^ 2 *
            (C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K T1.1) +
            data.omegaMinus hmesh F.1 ^ 2 *
              (C_tr * (faceDiam F.1)⁻¹ * data.deltaMinus hmesh F.1 * E_K T2.1))) :=
          mul_le_mul_of_nonneg_left (havg_sq.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left htr1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left htr2 (sq_nonneg _))) (by norm_num)))
            (div_nonneg hdiam.le hsig.le)
      _ = 2 * C_tr * ((data.omegaPlus hmesh F.1 ^ 2 * data.deltaPlus F.1 /
              data.sigmaF hmesh F.1) * E_K T1.1 + (data.omegaMinus hmesh F.1 ^ 2 *
              data.deltaMinus hmesh F.1 / data.sigmaF hmesh F.1) * E_K T2.1) := by
          field_simp [hsig.ne', hdiam.ne']
      _ ≤ 2 * C_tr * (1 * E_K T1.1 + 1 * E_K T2.1) := by
          gcongr <;> [exact hEK_nn _ hT1; exact hEK_nn _ hT2]
      _ = 2 * C_tr * (φ F.1 + φ (hmesh.interiorPartner F.1)) := by ring
  have hAdir_le : (∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (dgFluxD' data hmesh hpart F w x) ^ 2 ∂μHE[d - 1]) ≤
      2 * C_tr * ∑ F ∈ Γ_D, φ F := by
    rw [← Finset.sum_attach Γ_D φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hFb := hpart.subset_dirichlet F.2; have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
    have htr :
        ∫ x in simplexFace F.1.1 F.1.2, (dgFluxD' data hmesh hpart F w x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K F.1.1 :=
      hflux (T := ⟨F.1.1, hT1⟩) F.1.2
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    have hsig_eq : data.sigmaF hmesh F.1 = data.deltaPlus F.1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgFluxD' data hmesh hpart F w x) ^ 2 ∂μHE[d - 1]
        ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) *
            (C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K F.1.1) :=
          mul_le_mul_of_nonneg_left htr (div_nonneg hdiam.le hsig.le)
      _ = C_tr * E_K F.1.1 := by
          rw [hsig_eq]; have hd_pos := data.deltaPlus_pos hT1; field_simp [hd_pos.ne', hdiam.ne']
      _ ≤ 2 * C_tr * φ F.1 := by nlinarith [hCtr_pos, hEK_nn _ hT1]
  have hsum_phi : (∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F))) +
      ∑ F ∈ Γ_D, φ F ≤ ((d : ℝ) + 1) * ∑ T ∈ mesh, E_K T := by
    calc _ ≤ ∑ T ∈ mesh.attach, ∑ _i : Fin (d + 1), φ (T.1, _i) :=
          sum_interior_partner_add_dirichlet_face_le hmesh hpart φ hφ_nn
      _ = ((d : ℝ) + 1) * ∑ T ∈ mesh.attach, E_K T.1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
          simp only [φ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      _ = ((d : ℝ) + 1) * ∑ T ∈ mesh, E_K T := by rw [Finset.sum_attach]
  calc _ ≤ 2 * C_tr *
          ((∑ F ∈ orientedInteriorFacets hmesh, (φ F + φ (hmesh.interiorPartner F))) +
            ∑ F ∈ Γ_D, φ F) := by linarith [hAint_le, hAdir_le]
    _ ≤ 2 * C_tr * (((d : ℝ) + 1) * ∑ T ∈ mesh, E_K T) :=
        mul_le_mul_of_nonneg_left hsum_phi (by positivity)
    _ ≤ 2 * C_tr * (((d : ℝ) + 1) *
          brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEK_sum (by positivity))
          (by positivity)
    _ = _ := by ring

private lemma brokenEnergyNormSq_le_dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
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

private lemma jump_sum_le_dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (z : BrokenH1Fun hmesh) :
    (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (z.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
          ∂μHE[d - 1]) ≤
      dgEnergyNormSq data hmesh Γ_D z := by
  rw [dgEnergyNormSq_def'']
  have hint_eq : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (z.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) =
      ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (z.facetJump F x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (z.facetJump F x) ^ 2 ∂μHE[d - 1]
  have hdir_eq : (∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
          ∂μHE[d - 1]) =
      ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (z.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    rw [← Finset.sum_attach Γ_D fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, (z.facetJump F x) ^ 2 ∂μHE[d - 1]]
    refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_))
    have hFb := hpart.subset_dirichlet F.2
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    dsimp only; rw [facetJump_def', dite_eq_right hnot, dite_eq_left hFb]
  rw [hint_eq, hdir_eq]
  linarith [brokenEnergyNormSq_nonneg data hmesh z]

private lemma dgJump_sum_le_dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (w : BrokenDGSpace hmesh p) :
    (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F w x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F w x) ^ 2 ∂μHE[d - 1]) ≤
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
  let wb := brokenDGToBrokenH1 hmesh p w
  rw [dgEnergyNormSq_def'']
  have hint_eq : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F w x) ^ 2 ∂μHE[d - 1]) =
      ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]]
    refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae ?_)
    filter_upwards [facetJump_brokenDGToBrokenH1_ae w F] with x hx; rw [hx]
  have hdir_eq : (∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F w x) ^ 2 ∂μHE[d - 1]) =
      ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    rw [← Finset.sum_attach Γ_D fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]]
    refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae ?_)
    have hFb := hpart.subset_dirichlet F.2
    have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    filter_upwards [facetTrace_brokenDGToBrokenH1_ae w ⟨F.1.1, hT1⟩ F.1.2] with x hx
    rw [facetJump_def', dite_eq_right hnot, dite_eq_left hFb, hx]; rfl
  rw [hint_eq, hdir_eq]
  linarith [brokenEnergyNormSq_nonneg data hmesh wb]

private lemma abs_dgBilinearWkp_vol_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (z : BrokenH1Fun hmesh)
    (w : BrokenDGSpace hmesh p) :
    |∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)| ≤
      dgEnergyNorm data hmesh Γ_D z *
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
  let wb := brokenDGToBrokenH1 hmesh p w
  have hz_nn : 0 ≤ brokenEnergyNormSq data hmesh z := brokenEnergyNormSq_nonneg data hmesh z
  have hw_nn : 0 ≤ brokenEnergyNormSq data hmesh wb := brokenEnergyNormSq_nonneg data hmesh wb
  have hq : ∀ t : ℝ, 0 ≤ brokenEnergyNormSq data hmesh z +
      2 * t * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)) +
      t ^ 2 * brokenEnergyNormSq data hmesh wb := fun t ↦ by
    have heq_t : brokenEnergyNormSq data hmesh z +
        2 * t * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)) +
        t ^ 2 * brokenEnergyNormSq data hmesh wb =
        brokenEnergyNormSq data hmesh (z + t • wb) := by
      rw [brokenEnergyNormSq_def'', brokenEnergyNormSq_def'', brokenEnergyNormSq_def'',
        brokenContBilinear_def'', brokenContBilinear_def'', brokenContBilinear_def'']
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hi1 := integrable_brokenCellInner data hmesh z z T
      have hi12 := integrable_brokenCellInner data hmesh z wb T
      have hi2 := integrable_brokenCellInner data hmesh wb wb T
      have hv_w : (TauCeti.W1p.value (wb.cell T) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (interior T.1.closedInterior)] (w.cellPoly T : Euc[d] → ℝ) := by
        rw [show (volume.restrict (interior T.1.closedInterior) : Measure Euc[d]) =
          volume.restrict (simplexOpen T.1 : Set Euc[d]) from
            congrArg volume.restrict (coe_simplexOpen T.1).symm]
        exact value_brokenDGToBrokenH1_ae w T
      have hg_w : (TauCeti.W1p.gradient (wb.cell T) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (interior T.1.closedInterior)] w.cellGrad T := by
        rw [show (volume.restrict (interior T.1.closedInterior) : Measure Euc[d]) =
          volume.restrict (simplexOpen T.1 : Set Euc[d]) from
            congrArg volume.restrict (coe_simplexOpen T.1).symm]
        exact gradient_brokenDGToBrokenH1_ae w T
      have hi12' : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (z.cell T) x *
            (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)
          (volume.restrict (interior T.1.closedInterior)) := by
        refine hi12.congr ?_
        filter_upwards [hv_w, hg_w] with x hxv hxg; rw [hxv, hxg]
      have hsum1 : Integrable (fun x ↦
          (data.μ * (TauCeti.W1p.value (z.cell T) x * TauCeti.W1p.value (z.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
              TauCeti.W1p.gradient (z.cell T) x⟫) +
          2 * t * (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫))
          (volume.restrict (interior T.1.closedInterior)) :=
        hi1.add (hi12'.const_mul (2 * t))
      rw [← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2),
        ← integral_add hi1 (hi12'.const_mul (2 * t)),
        ← integral_add hsum1 (hi2.const_mul (t ^ 2))]
      refine integral_congr_ae ?_
      have hv_z : (TauCeti.W1p.value ((z + t • wb).cell T) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (interior T.1.closedInterior)]
          fun x ↦ TauCeti.W1p.value (z.cell T) x + t * TauCeti.W1p.value (wb.cell T) x := by
        rw [show (volume.restrict (interior T.1.closedInterior) : Measure Euc[d]) =
          volume.restrict (simplexOpen T.1 : Set Euc[d]) from
            congrArg volume.restrict (coe_simplexOpen T.1).symm]
        change (TauCeti.W1p.value (z.cell T + t • wb.cell T) : Euc[d] → ℝ) =ᵐ[_] _
        filter_upwards [TauCeti.W1p.value_add_ae (z.cell T) (t • wb.cell T),
          TauCeti.W1p.value_smul_ae t (wb.cell T)] with x ha hs
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs; rw [ha, hs]
      have hg_z : (TauCeti.W1p.gradient ((z + t • wb).cell T) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (interior T.1.closedInterior)] fun x ↦
          TauCeti.W1p.gradient (z.cell T) x + t • TauCeti.W1p.gradient (wb.cell T) x := by
        rw [show (volume.restrict (interior T.1.closedInterior) : Measure Euc[d]) =
          volume.restrict (simplexOpen T.1 : Set Euc[d]) from
            congrArg volume.restrict (coe_simplexOpen T.1).symm]
        change (TauCeti.W1p.gradient (z.cell T + t • wb.cell T) : Euc[d] → Euc[d]) =ᵐ[_] _
        have hg_sm : TauCeti.W1p.gradient (t • wb.cell T) =
            t • TauCeti.W1p.gradient (wb.cell T) := by
          simpa only [← TauCeti.W1p.gradientL_apply] using
            map_smul TauCeti.W1p.gradientL t (wb.cell T)
        rw [TauCeti.W1p.gradient_add, hg_sm]
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (z.cell T))
          (t • TauCeti.W1p.gradient (wb.cell T)),
          Lp.coeFn_smul t (TauCeti.W1p.gradient (wb.cell T))] with x ha hs
        dsimp only [Pi.add_apply, Pi.smul_apply] at ha hs; rw [ha, hs]
      filter_upwards [hv_z, hg_z, hv_w, hg_w] with x hxz hgz hxw hgw
      rw [hxz, hgz, hxw, hgw, map_add, map_smul, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right,
        data.kSymm T.1 T.2 (w.cellGrad T x) (TauCeti.W1p.gradient (z.cell T) x),
        real_inner_comm (w.cellGrad T x)]
      ring
    rw [heq_t]; exact brokenEnergyNormSq_nonneg data hmesh (z + t • wb)
  have hcs : |∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)| ≤
      Real.sqrt (brokenEnergyNormSq data hmesh z) *
        Real.sqrt (brokenEnergyNormSq data hmesh wb) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hz_nn]
    exact Real.sqrt_le_sqrt (quad_discriminant_le' hw_nn hq)
  rw [dgEnergyNorm_def'', dgEnergyNorm_def'']
  exact hcs.trans (mul_le_mul
    (Real.sqrt_le_sqrt (brokenEnergyNormSq_le_dgEnergyNormSq data hd hmesh hpart z))
    (Real.sqrt_le_sqrt (brokenEnergyNormSq_le_dgEnergyNormSq data hd hmesh hpart wb))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

omit [NeZero d] in
private lemma abs_sum_weighted_face_mul_le' {α : Type*} (S : Finset α) (sf : α → Set Euc[d])
    (wt : α → ℝ) (hwt : ∀ a ∈ S, 0 < wt a) (f g : α → Euc[d] → ℝ)
    (hf2 : ∀ a ∈ S, IntegrableOn (fun x ↦ (f a x) ^ 2) (sf a) μHE[d - 1])
    (hg2 : ∀ a ∈ S, IntegrableOn (fun x ↦ (g a x) ^ 2) (sf a) μHE[d - 1])
    (hfg : ∀ a ∈ S, IntegrableOn (fun x ↦ f a x * g a x) (sf a) μHE[d - 1]) :
    |∑ a ∈ S, ∫ x in sf a, wt a * f a x * g a x ∂μHE[d - 1]| ≤
      Real.sqrt (∑ a ∈ S, wt a * ∫ x in sf a, (f a x) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (∑ a ∈ S, wt a * ∫ x in sf a, (g a x) ^ 2 ∂μHE[d - 1]) := by
  have hcs := abs_sum_weighted_face_integral_le' S sf wt hwt (fun a x ↦ wt a * f a x) g
    (fun a ha ↦ ((hf2 a ha).const_mul (wt a ^ 2)).congr (.of_forall fun x ↦ by
      dsimp only; ring))
    hg2 (fun a ha ↦ ((hfg a ha).const_mul (wt a)).congr (.of_forall fun x ↦ by
      dsimp only; ring))
  have h1 : (∑ a ∈ S, (wt a)⁻¹ * ∫ x in sf a, (wt a * f a x) ^ 2 ∂μHE[d - 1]) =
      ∑ a ∈ S, wt a * ∫ x in sf a, (f a x) ^ 2 ∂μHE[d - 1] := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [show (fun x ↦ (wt a * f a x) ^ 2) = fun x ↦ wt a ^ 2 * (f a x) ^ 2 by ext x; ring,
      integral_const_mul, inv_mul_eq_div]
    have hne := (hwt a ha).ne'
    field_simp [hne]
  rw [h1] at hcs
  have h2 : (∑ a ∈ S, ∫ x in sf a, wt a * f a x * g a x ∂μHE[d - 1]) =
      ∑ a ∈ S, ∫ x in sf a, (wt a * f a x) * g a x ∂μHE[d - 1] :=
    Finset.sum_congr rfl fun a _ ↦ integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [h2]; exact hcs

private lemma abs_dgBilinearWkp_pen_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (γ₀ : ℝ)
    (z : BrokenH1Fun hmesh) (w : BrokenDGSpace hmesh p) :
    |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x *
          dgJmp' hmesh F w x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
          dgValD' hmesh hpart F w x ∂μHE[d - 1]| ≤
      |γ₀| * dgEnergyNorm data hmesh Γ_D z *
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
  have hpen_int := abs_sum_weighted_face_mul_le' (orientedInteriorFacets hmesh).attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ z.facetJump F.1) (fun F ↦ dgJmp' hmesh F w)
    (fun F _ ↦ (z.memLp_facetJump F.1).integrable_sq)
    (fun F _ ↦ integrableOn_face_continuous (((dg_poly_cont w _).sub (dg_poly_cont w _)).pow 2))
    (fun F _ ↦ (z.memLp_facetJump F.1).integrable_mul
      (memLp_face_continuous ((dg_poly_cont w _).sub (dg_poly_cont w _))))
  have hpen_dir := abs_sum_weighted_face_mul_le' Γ_D.attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ z.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1⟩ F.1.2)
    (fun F ↦ dgValD' hmesh hpart F w)
    (fun F _ ↦ (z.memLp_facetTrace _ _).integrable_sq)
    (fun F _ ↦ integrableOn_face_continuous ((dg_poly_cont w _).pow 2))
    (fun F _ ↦ (z.memLp_facetTrace _ _).integrable_mul (memLp_face_continuous (dg_poly_cont w _)))
  have hfac1 : (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x *
          dgJmp' hmesh F w x ∂μHE[d - 1]) =
      γ₀ * ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x *
          dgJmp' hmesh F w x ∂μHE[d - 1] := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  have hfac2 : (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
          dgValD' hmesh hpart F w x ∂μHE[d - 1]) =
      γ₀ * ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
          dgValD' hmesh hpart F w x ∂μHE[d - 1] := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  have h1_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (z.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
      ∫ x in simplexFace F.1.1 F.1.2, (z.facetTrace ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
        ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h3_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F w x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h4_nn : 0 ≤ ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
      ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F w x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hfac1, hfac2, ← mul_add, abs_mul]
  calc |γ₀| * _ ≤ |γ₀| * (Real.sqrt _ * Real.sqrt _ + Real.sqrt _ * Real.sqrt _) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hpen_int hpen_dir))
          (abs_nonneg _)
    _ ≤ |γ₀| * (Real.sqrt (_ + _) * Real.sqrt (_ + _)) :=
        mul_le_mul_of_nonneg_left (sqrt_pair_cs h1_nn h2_nn h3_nn h4_nn) (abs_nonneg _)
    _ ≤ |γ₀| * (dgEnergyNorm data hmesh Γ_D z *
          dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w)) := by
        rw [dgEnergyNorm_def'', dgEnergyNorm_def'']
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.sqrt_le_sqrt (jump_sum_le_dgEnergyNormSq data hmesh hpart z))
          (Real.sqrt_le_sqrt (dgJump_sum_le_dgEnergyNormSq data hmesh hpart w))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

private lemma abs_dgBilinearWkp_sym_le {C_tr : ℝ} (hd : 2 ≤ d) (hCtr_pos : 0 < C_tr)
    (hCtr : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ (i : Fin (d + 1)) {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
      ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam (T, i))⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (z : BrokenH1Fun hmesh) (w : BrokenDGSpace hmesh p) :
    |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        dgAvgK' data hmesh F w x * z.facetJump F.1 x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w x *
        z.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]| ≤
      Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) * dgEnergyNorm data hmesh Γ_D z *
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
  have hsym_int := abs_sum_weighted_face_integral_le' (orientedInteriorFacets hmesh).attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ dgAvgK' data hmesh F w) (fun F ↦ z.facetJump F.1)
    (fun F _ ↦ integrableOn_face_continuous ((((data.cellK _).continuous.comp
      (dg_grad_cont w _)).inner continuous_const).const_mul _ |>.add
      ((((data.cellK _).continuous.comp (dg_grad_cont w _)).inner
        continuous_const).const_mul _) |>.pow 2))
    (fun F _ ↦ (z.memLp_facetJump F.1).integrable_sq)
    (fun F _ ↦ (memLp_face_continuous ((((data.cellK _).continuous.comp
      (dg_grad_cont w _)).inner continuous_const).const_mul _ |>.add
      ((((data.cellK _).continuous.comp (dg_grad_cont w _)).inner
        continuous_const).const_mul _))).integrable_mul (z.memLp_facetJump F.1))
  have hsym_dir := abs_sum_weighted_face_integral_le' Γ_D.attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ dgFluxD' data hmesh hpart F w)
    (fun F ↦ z.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1⟩ F.1.2)
    (fun F _ ↦ integrableOn_face_continuous
      ((((data.cellK _).continuous.comp (dg_grad_cont w _)).inner continuous_const).pow 2))
    (fun F _ ↦ (z.memLp_facetTrace _ _).integrable_sq)
    (fun F _ ↦ (memLp_face_continuous
      (((data.cellK _).continuous.comp (dg_grad_cont w _)).inner
        continuous_const)).integrable_mul (z.memLp_facetTrace _ _))
  simp only [inv_div] at hsym_int hsym_dir
  have h1_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
        (dgAvgK' data hmesh F w x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (faceDiam_pos hd F.1).le
      (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh F.2)).1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ ∑ F ∈ Γ_D.attach,
      (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
        (dgFluxD' data hmesh hpart F w x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (faceDiam_pos hd F.1).le
      (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet F.2)).1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h3_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (z.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h4_nn : 0 ≤ ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
      ∫ x in simplexFace F.1.1 F.1.2, (z.facetTrace ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x) ^ 2
        ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hAw := (sum_dgAvgK'_and_dgFluxD'_sq_le hd hCtr_pos hCtr
    data hmesh hpart w).trans (mul_le_mul_of_nonneg_left
      (brokenEnergyNormSq_le_dgEnergyNormSq data hd hmesh hpart (brokenDGToBrokenH1 hmesh p w))
      (by positivity))
  calc _ ≤ Real.sqrt _ * Real.sqrt _ + Real.sqrt _ * Real.sqrt _ :=
        (abs_add_le _ _).trans (add_le_add hsym_int hsym_dir)
    _ ≤ Real.sqrt (_ + _) * Real.sqrt (_ + _) := sqrt_pair_cs h1_nn h2_nn h3_nn h4_nn
    _ ≤ Real.sqrt (2 * C_tr * ((d : ℝ) + 1) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w)) *
          Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) :=
        mul_le_mul (Real.sqrt_le_sqrt hAw)
          (Real.sqrt_le_sqrt (jump_sum_le_dgEnergyNormSq data hmesh hpart z))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), ← dgEnergyNorm_def'', ← dgEnergyNorm_def'']; ring

private lemma abs_dgBilinearWkp_con_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) :
    |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          dgValD' hmesh hpart F w x ∂μHE[d - 1]| ≤
      Real.sqrt 2 *
        Real.sqrt (∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) *
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
  have hcon_int := abs_sum_weighted_face_integral_le' (orientedInteriorFacets hmesh).attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ wkpAvgFlux data hmesh zCells F) (fun F ↦ dgJmp' hmesh F w)
    (fun F _ ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      have hf1 := cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1)
      have hf2 := cellNormalFluxTrace_memLp (data.cellK T2.1)
        (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (zCells T2)
      have heq : (μHE[d - 1] : Measure Euc[d]).restrict
          (simplexFace (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2) =
          (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2) :=
        congrArg _ (hmesh.interiorPartner_spec hF).2.1.symm
      rw [heq] at hf2
      exact (((hf1.const_mul (data.omegaPlus hmesh F.1)).sub
        (hf2.const_mul (data.omegaMinus hmesh F.1))).integrable_sq).congr
        (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply]
          rw [wkpAvgFlux_eq]
          ring))
    (fun F _ ↦ integrableOn_face_continuous (((dg_poly_cont w _).sub (dg_poly_cont w _)).pow 2))
    (fun F _ ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      have hf1 := cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2 (zCells T1)
      have hf2 := cellNormalFluxTrace_memLp (data.cellK T2.1)
        (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (zCells T2)
      have heq : (μHE[d - 1] : Measure Euc[d]).restrict
          (simplexFace (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2) =
          (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2) :=
        congrArg _ (hmesh.interiorPartner_spec hF).2.1.symm
      rw [heq] at hf2
      exact (((hf1.const_mul (data.omegaPlus hmesh F.1)).sub
        (hf2.const_mul (data.omegaMinus hmesh F.1))).integrable_mul
        (memLp_face_continuous ((dg_poly_cont w T1).sub (dg_poly_cont w T2)))).congr
        (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          rw [wkpAvgFlux_eq, dgJmp'_eq]
          ring))
  have hcon_dir := abs_sum_weighted_face_integral_le' Γ_D.attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩))
    (fun F ↦ dgValD' hmesh hpart F w)
    (fun F _ ↦ (cellNormalFluxTrace_memLp _ _ _ _).integrable_sq)
    (fun F _ ↦ integrableOn_face_continuous ((dg_poly_cont w _).pow 2))
    (fun F _ ↦ (cellNormalFluxTrace_memLp _ _ _ _).integrable_mul
      (memLp_face_continuous (dg_poly_cont w _)))
  simp only [inv_div] at hcon_int hcon_dir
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
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F w x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h4_nn : 0 ≤ ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
      ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F w x) ^ 2 ∂μHE[d - 1] :=
    Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
      (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc _ ≤ Real.sqrt _ * Real.sqrt _ + Real.sqrt _ * Real.sqrt _ :=
        (abs_add_le _ _).trans (add_le_add hcon_int hcon_dir)
    _ ≤ Real.sqrt (_ + _) * Real.sqrt (_ + _) := sqrt_pair_cs h1_nn h2_nn h3_nn h4_nn
    _ ≤ Real.sqrt (2 * ∑ T ∈ mesh.attach,
            cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) *
          Real.sqrt (dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w)) :=
        mul_le_mul (Real.sqrt_le_sqrt (sum_wkpAvgFlux_sq_le data hd hmesh hpart zCells))
          (Real.sqrt_le_sqrt (dgJump_sum_le_dgEnergyNormSq data hmesh hpart w))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by norm_num), ← dgEnergyNorm_def'']

private lemma dgBilinearWkp_split (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (z : BrokenH1Fun hmesh)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) :
    dgBilinearWkp data hmesh hpart γ₀ p z zCells w =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          dgValD' hmesh hpart F w x ∂μHE[d - 1]) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        dgAvgK' data hmesh F w x * z.facetJump F.1 x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w x *
        z.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x ∂μHE[d - 1]) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x *
          dgJmp' hmesh F w x ∂μHE[d - 1] +
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
          dgValD' hmesh hpart F w x ∂μHE[d - 1]) := by
  rw [dgBilinearWkp_eq]
  have hi_sp : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
      (∫ x in simplexFace F.1.1 F.1.2, (- wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x -
        dgAvgK' data hmesh F w x * z.facetJump F.1 x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          z.facetJump F.1 x * dgJmp' hmesh F w x) ∂μHE[d - 1]) =
      - (∫ x in simplexFace F.1.1 F.1.2,
          wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x ∂μHE[d - 1]) -
      (∫ x in simplexFace F.1.1 F.1.2,
          dgAvgK' data hmesh F w x * z.facetJump F.1 x ∂μHE[d - 1]) +
      (∫ x in simplexFace F.1.1 F.1.2, γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          z.facetJump F.1 x * dgJmp' hmesh F w x ∂μHE[d - 1]) := fun F ↦ by
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hf1 := cellNormalFluxTrace_memLp (data.cellK F.1.1) F.1.1 F.1.2
      (zCells ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩)
    have hf2 := cellNormalFluxTrace_memLp (data.cellK (hmesh.interiorPartner F.1).1)
      (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2
      (zCells ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩)
    have heq : (μHE[d - 1] : Measure Euc[d]).restrict
        (simplexFace (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2) =
        (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2) :=
      congrArg _ (hmesh.interiorPartner_spec hF).2.1.symm
    rw [heq] at hf2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have h1 : Integrable (fun x ↦ wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (((hf1.const_mul (data.omegaPlus hmesh F.1)).sub
        (hf2.const_mul (data.omegaMinus hmesh F.1))).integrable_mul
        (memLp_face_continuous ((dg_poly_cont w T1).sub (dg_poly_cont w T2)))).congr
        (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          rw [wkpAvgFlux_eq, dgJmp'_eq]
          ring)
    have h2 : Integrable (fun x ↦ dgAvgK' data hmesh F w x * z.facetJump F.1 x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (memLp_face_continuous ((((data.cellK _).continuous.comp
        (dg_grad_cont w _)).inner continuous_const).const_mul _ |>.add
        ((((data.cellK _).continuous.comp (dg_grad_cont w _)).inner
          continuous_const).const_mul _))).integrable_mul (z.memLp_facetJump F.1)
    have h3 : Integrable (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          z.facetJump F.1 x * dgJmp' hmesh F w x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (((z.memLp_facetJump F.1).const_mul _).integrable_mul
        (memLp_face_continuous ((dg_poly_cont w T1).sub (dg_poly_cont w T2)))).congr
        (.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          rw [dgJmp'_eq])
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      ((integral_add (h1.neg.sub h2) h3).trans (congrArg (· + _)
        ((integral_sub h1.neg h2).trans (congrArg (· - _) (integral_neg _)))))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have hd_sp : ∀ F : {q // q ∈ Γ_D},
      (∫ x in simplexFace F.1.1 F.1.2, (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
          (zCells ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩) x * dgValD' hmesh hpart F w x -
        dgFluxD' data hmesh hpart F w x * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
          dgValD' hmesh hpart F w x) ∂μHE[d - 1]) =
      - (∫ x in simplexFace F.1.1 F.1.2, cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
          (zCells ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩) x * dgValD' hmesh hpart F w x ∂μHE[d - 1]) -
      (∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w x * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x
          ∂μHE[d - 1]) +
      (∫ x in simplexFace F.1.1 F.1.2, γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          z.facetTrace ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x * dgValD' hmesh hpart F w x
          ∂μHE[d - 1]) := fun F ↦ by
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    have h1 : Integrable (fun x ↦ cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
          (zCells T1) x * dgValD' hmesh hpart F w x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (cellNormalFluxTrace_memLp _ _ _ _).integrable_mul (memLp_face_continuous (dg_poly_cont w T1))
    have h2 : Integrable (fun x ↦ dgFluxD' data hmesh hpart F w x * z.facetTrace T1 F.1.2 x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (memLp_face_continuous (((data.cellK _).continuous.comp
        (dg_grad_cont w T1)).inner continuous_const)).integrable_mul (z.memLp_facetTrace T1 F.1.2)
    have h3 : Integrable (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          z.facetTrace T1 F.1.2 x * dgValD' hmesh hpart F w x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (((z.memLp_facetTrace T1 F.1.2).const_mul
          (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1))).integrable_mul
        (memLp_face_continuous (dg_poly_cont w T1)))
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      ((integral_add (h1.neg.sub h2) h3).trans (congrArg (· + _)
        ((integral_sub h1.neg h2).trans (congrArg (· - _) (integral_neg _)))))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  simp_rw [Finset.sum_congr rfl fun F _ ↦ hi_sp F, Finset.sum_congr rfl fun F _ ↦ hd_sp F,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

private lemma abs_dgBilinearWkp_le {C_tr : ℝ} (hd : 2 ≤ d) (hCtr_pos : 0 < C_tr)
    (hCtr : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ (i : Fin (d + 1)) {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
      ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam (T, i))⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (z : BrokenH1Fun hmesh)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) :
    |dgBilinearWkp data hmesh hpart γ₀ p z zCells w| ≤
      (1 + |γ₀| + Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) + Real.sqrt 2) *
        (dgEnergyNorm data hmesh Γ_D z +
          Real.sqrt (∑ T ∈ mesh.attach,
            cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) *
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
  rw [dgBilinearWkp_split]
  have habs : ∀ A B C D : ℝ, |A - B - C + D| ≤ |A| + |B| + |C| + |D| := fun A B C D ↦ by
    calc |A - B - C + D| ≤ |A - B - C| + |D| := abs_add_le _ _
      _ ≤ |A - B| + |C| + |D| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ |A| + |B| + |C| + |D| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
  calc _ ≤ _ := habs _ _ _ _
    _ ≤ dgEnergyNorm data hmesh Γ_D z *
            dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) +
          Real.sqrt 2 * Real.sqrt (∑ T ∈ mesh.attach,
            cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) *
            dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) +
          Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) * dgEnergyNorm data hmesh Γ_D z *
            dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) +
          |γ₀| * dgEnergyNorm data hmesh Γ_D z *
            dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) :=
        add_le_add (add_le_add (add_le_add
          (abs_dgBilinearWkp_vol_le data hd hmesh hpart z w)
          (abs_dgBilinearWkp_con_le data hd hmesh hpart zCells w))
          (abs_dgBilinearWkp_sym_le hd hCtr_pos hCtr data hmesh hpart z w))
          (abs_dgBilinearWkp_pen_le data hd hmesh hpart γ₀ z w)
    _ ≤ _ := by
        rw [dgEnergyNorm_def'', dgEnergyNorm_def'']
        have h_coeff : Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) +
              Real.sqrt 2 * Real.sqrt (∑ T ∈ mesh.attach,
                cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) +
              Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) *
                Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) +
              |γ₀| * Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) ≤
            (1 + |γ₀| + Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) + Real.sqrt 2) *
              (Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) +
                Real.sqrt (∑ T ∈ mesh.attach,
                  cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) := by
          nlinarith [Real.sqrt_nonneg (dgEnergyNormSq data hmesh Γ_D z),
            Real.sqrt_nonneg (∑ T ∈ mesh.attach,
              cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)),
            Real.sqrt_nonneg (2 * C_tr * ((d : ℝ) + 1)), Real.sqrt_nonneg 2, abs_nonneg γ₀]
        calc _ = (Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) +
              Real.sqrt 2 * Real.sqrt (∑ T ∈ mesh.attach,
                cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T)) +
              Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) *
                Real.sqrt (dgEnergyNormSq data hmesh Γ_D z) +
              |γ₀| * Real.sqrt (dgEnergyNormSq data hmesh Γ_D z)) *
              Real.sqrt (dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h_coeff (Real.sqrt_nonneg _)

private lemma dgCellW2p_sub (hmesh : IsConformingMesh Ω mesh σ Q) (u v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    dgCellW2p (u - v) T = dgCellW2p u T - dgCellW2p v T := by
  apply TauCeti.Wkp.ext 2; apply Lp.ext
  have h1 := value_dgCellW2p_ae (u - v) T
  have h2 := value_dgCellW2p_ae u T
  have h3 := value_dgCellW2p_ae v T
  have hval : TauCeti.Wkp.value 2 (dgCellW2p u T - dgCellW2p v T) =
      TauCeti.Wkp.value 2 (dgCellW2p u T) - TauCeti.Wkp.value 2 (dgCellW2p v T) := by
    simp only [← TauCeti.Wkp.valueL_apply, map_sub]
  have hsub : (TauCeti.Wkp.value 2 (dgCellW2p u T - dgCellW2p v T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)]
      fun x ↦ TauCeti.Wkp.value 2 (dgCellW2p u T) x -
        TauCeti.Wkp.value 2 (dgCellW2p v T) x := by
    rw [hval]
    exact Lp.coeFn_sub _ _
  filter_upwards [h1, h2, h3, hsub] with x hx1 hx2 hx3 hxs
  have hpoly : ((u - v).cellPoly T : Euc[d] → ℝ) x =
      (u.cellPoly T : Euc[d] → ℝ) x - (v.cellPoly T : Euc[d] → ℝ) x := rfl
  rw [hx1, hxs, hx2, hx3, hpoly]

end AprioriCeaSection

/-- **Lemma 3 (Part 1, Céa-type prediction bound `\eqref{eq_pre_H1_Cea}`)**:
For sufficiently large penalty `γ₀ ≥ γ_min` (depending only on `(d, p, σ)`), the weighted SIPG
prediction solution `ubar` satisfies
`‖u - \bar{u}_h‖_{dG} ≤ C (‖u - v_h‖_{dG} +`
`(∑_T h_T ‖K_T^{1/2} ∇_h (u - v_h)‖_{∂T}^2)^{1/2})`
for every `v_h ∈ V_h^p`, with `C` depending only on `(d, p, σ, γ₀)` (strictly independent of
`h`, `Q`, and `K`). -/
theorem lemma_dG_convergence_cea (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        ∀ (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
          (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
          {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution data hmesh hpart u →
          ∀ (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpen T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {ubar : BrokenDGSpace hmesh p}, IsPredictionSol data hmesh hpart γ₀ p ubar →
          ∀ (v : BrokenDGSpace hmesh p),
            dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
              C * (dgEnergyNorm data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
                Real.sqrt (∑ T ∈ mesh.attach,
                  cellDiam T.1 * cellGradBoundaryNormSq data T (uCells T - dgCellW2p v T))) := by
  obtain ⟨γ_min, hγ_pos, c_coer, hc_pos, hcb⟩ := exists_dgBilinear_coercive_bounded d p hd σ
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_simplicial_poly_face_sq_le d p hd σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨_, _, hcb_bnd⟩ := hcb γ₀ hγ₀
  let K_bnd := 1 + |γ₀| + Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) + Real.sqrt 2
  refine ⟨1 + K_bnd / c_coer, by positivity, fun {Ω mesh Q Γ_D Γ_N} hmesh hface hpart data
      {u} hu uCells huCells {ubar} hubar v ↦ ?_⟩
  have hcoer := (hcb_bnd hmesh hpart data).1
  let w : BrokenDGSpace hmesh p := ubar - v
  let z : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  let zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
    fun T ↦ uCells T - dgCellW2p v T
  have hgal := galerkin_orthogonality_wkp data hmesh hface hpart γ₀ hu uCells huCells hubar w
  have hw_eq : dgBilinear data hmesh hpart γ₀ p w w =
      dgBilinearWkp data hmesh hpart γ₀ p z zCells w := by
    have h1 : w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v -
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) =
        brokenDGToBrokenH1 hmesh p w := by
      have hlin : brokenDGToBrokenH1 hmesh p (ubar - v) =
          brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v :=
        map_sub (brokenDGToBrokenH1 hmesh p) ubar v
      rw [show w = ubar - v from rfl, hlin]; abel
    have h2 : (fun T ↦ zCells T - (uCells T - dgCellW2p ubar T)) = dgCellW2p w := by
      funext T; dsimp only [zCells, w]; rw [dgCellW2p_sub]; abel
    have hsub := dgBilinearWkp_sub data hmesh hpart γ₀ z
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) zCells
      (fun T ↦ uCells T - dgCellW2p ubar T) w
    rw [h1, h2, dgBilinearWkp_brokenDG, hgal, sub_zero] at hsub
    exact hsub
  have hnorm_w_le : dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) ≤
      (K_bnd / c_coer) * (dgEnergyNorm data hmesh Γ_D z +
        Real.sqrt (∑ T ∈ mesh.attach,
          cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) := by
    by_cases hw0 : dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) = 0
    · rw [hw0]; refine mul_nonneg (div_nonneg (by positivity) hc_pos.le)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hw_pos : 0 < dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
      have hle1 : c_coer * dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) ^ 2 ≤
          K_bnd * (dgEnergyNorm data hmesh Γ_D z +
            Real.sqrt (∑ T ∈ mesh.attach,
              cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) *
            dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
        rw [dgEnergyNorm_sq data hmesh hpart (brokenDGToBrokenH1 hmesh p w)]
        exact (hcoer w).trans (hw_eq ▸ (le_abs_self _).trans
          (abs_dgBilinearWkp_le hd hCtr_pos hCtr data hmesh hpart γ₀ z zCells w))
      have hle2 : c_coer * dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) ≤
          K_bnd * (dgEnergyNorm data hmesh Γ_D z +
            Real.sqrt (∑ T ∈ mesh.attach,
              cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) :=
        le_of_mul_le_mul_right (by linarith [hle1]) hw_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  have htri : dgEnergyNorm data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
      dgEnergyNorm data hmesh Γ_D z +
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
    calc _ ≤ dgEnergyNorm data hmesh Γ_D z +
          dgEnergyNorm data hmesh Γ_D
            (brokenDGToBrokenH1 hmesh p v - brokenDGToBrokenH1 hmesh p ubar) :=
          dgEnergyNorm_sub_le data hmesh hpart _ _ _
      _ = dgEnergyNorm data hmesh Γ_D z +
          dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w) := by
          congr 1; rw [dgEnergyNorm_sub_comm, ← map_sub (brokenDGToBrokenH1 hmesh p) ubar v]
  calc _ ≤ dgEnergyNorm data hmesh Γ_D z + (K_bnd / c_coer) * (dgEnergyNorm data hmesh Γ_D z +
        Real.sqrt (∑ T ∈ mesh.attach,
          cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) :=
        htri.trans (add_le_add le_rfl hnorm_w_le)
    _ ≤ (1 + K_bnd / c_coer) * (dgEnergyNorm data hmesh Γ_D z +
        Real.sqrt (∑ T ∈ mesh.attach,
          cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))) := by
        nlinarith [Real.sqrt_nonneg (∑ T ∈ mesh.attach,
          cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T))]

end Papers.arxiv_2611_13588
