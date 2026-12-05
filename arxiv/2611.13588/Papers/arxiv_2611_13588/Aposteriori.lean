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

public import Papers.arxiv_2611_13588.AposterioriEquivalence
public import Papers.arxiv_2611_13588.PredictionBestApprox

/-!
# Main A Posteriori Error Estimates (`thm_aposteriori` and `cor_arbitrary_correction`)

Combines `lemma_reliability_sta` (`AposterioriEquivalence.lean`) and
`lemma_prediction_best_approximation` (`PredictionBestApprox.lean`) to establish:
1. `cor_arbitrary_correction` (Eq. (4.29) and cellwise local efficiency): global reliability
   (with constant depending only on `(d, p, σ, γ₀)`), global efficiency, and patchwise local
   efficiency for any `v_h : BrokenDGSpace hmesh p` via
   `η_{dG}(v_h)^2 = η_0^2 + ‖v_h - \bar{u}_h‖_{dG}^2`.
2. `thm_aposteriori` (Eqs. (4.12)–(4.14)): specialization to any energy-projection correction
   solution `u_h` (`IsDGEnergyCorrectionSol`), under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalCellNormHelpers

private lemma cellEnergyNormSq_def'' {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (v : BrokenH1Fun hmesh) :
    cellEnergyNormSq data hmesh T v =
      ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (v.cell T) x) ^ 2 +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
            TauCeti.W1p.gradient (v.cell T) x⟫ := rfl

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

private lemma etaDGCellSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ)
    (ubar u_h : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaDGCellSq data hmesh hpart p ubar u_h T =
      eta0CellSq data hmesh hpart p ubar T +
        dgCellEnergyNormSq data hmesh Γ_D T (brokenDGToBrokenH1 hmesh p (u_h - ubar)) := rfl

private lemma dataOscSq_def'' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) :
    dataOscSq data hmesh p = ∑ T ∈ mesh.attach, dataOscCellSq data hmesh p T := rfl

private lemma dataOscSq_nonneg' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) : 0 ≤ dataOscSq data hmesh p := by
  rw [dataOscSq_def'']; exact Finset.sum_nonneg fun T _ ↦ dataOscCellSq_nonneg data hmesh p T

private lemma brokenH1_facetJump_neg_ae {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (z : BrokenH1Fun hmesh) (F : MeshSimplex[d] × Fin (d + 1)) :
    (-z).facetJump F =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1 F.2)]
      fun x ↦ -(z.facetJump F x) := by
  have h0 : (0 : BrokenH1Fun hmesh).facetJump F =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1 F.2)]
      0 := by
    have hs := brokenH1_facetJump_sub_ae (0 : BrokenH1Fun hmesh) 0 F
    rw [sub_self] at hs
    filter_upwards [hs] with x hx
    rw [hx, sub_self]; rfl
  rw [← zero_sub z]
  filter_upwards [brokenH1_facetJump_sub_ae 0 z F, h0] with x hx h0x
  rw [hx, h0x]; simp only [Pi.zero_apply, zero_sub]

private lemma dgCellEnergyNormSq_neg {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (z : BrokenH1Fun hmesh) :
    dgCellEnergyNormSq data hmesh Γ_D T (-z) = dgCellEnergyNormSq data hmesh Γ_D T z := by
  have hcell : cellEnergyNormSq data hmesh T (-z) = cellEnergyNormSq data hmesh T z := by
    rw [cellEnergyNormSq_def'', cellEnergyNormSq_def'']
    refine integral_congr_ae ?_
    have hcz : (-z).cell T = -(z.cell T) := rfl
    have hv : (TauCeti.W1p.value ((-z).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ -TauCeti.W1p.value (z.cell T) x := by
      rw [← coe_simplexOpen T.1, hcz, ← zero_sub (z.cell T)]
      have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume (simplexOpen T.1) 2) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (simplexOpen T.1)] 0 := by
        have hs := TauCeti.W1p.value_sub_ae
          (0 : TauCeti.W1p volume (simplexOpen T.1) 2) 0
        rw [sub_self] at hs
        filter_upwards [hs] with x hx
        rw [hx, sub_self]
      filter_upwards [TauCeti.W1p.value_sub_ae 0 (z.cell T), h0] with x hx h0x
      rw [hx]; dsimp only [Pi.sub_apply]; rw [h0x]; simp only [Pi.zero_apply, zero_sub]
    have hg : (TauCeti.W1p.gradient ((-z).cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ -TauCeti.W1p.gradient (z.cell T) x := by
      rw [← coe_simplexOpen T.1, hcz, TauCeti.W1p.gradient_neg]
      filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient (z.cell T))] with x hx
      rw [hx]; rfl
    filter_upwards [hv, hg] with x hxv hxg
    rw [hxv, hxg, map_neg, inner_neg_left, inner_neg_right, neg_neg]; ring
  have hface : ∀ F : MeshSimplex[d] × Fin (d + 1),
      ∫ x in simplexFace F.1 F.2, ((-z).facetJump F x) ^ 2 ∂μHE[d - 1] =
        ∫ x in simplexFace F.1 F.2, (z.facetJump F x) ^ 2 ∂μHE[d - 1] := fun F ↦ by
    refine integral_congr_ae ?_
    filter_upwards [brokenH1_facetJump_neg_ae z F] with x hx
    rw [hx, neg_sq]
  rw [dgCellEnergyNormSq_def'', dgCellEnergyNormSq_def'', hcell]
  simp_rw [hface]

private lemma dgCellEnergyNormSq_sub_le_two {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (T : {S // S ∈ mesh})
    (z₁ z₂ : BrokenH1Fun hmesh) :
    dgCellEnergyNormSq data hmesh Γ_D T (z₁ - z₂) ≤
      2 * dgCellEnergyNormSq data hmesh Γ_D T z₁ +
        2 * dgCellEnergyNormSq data hmesh Γ_D T z₂ := by
  have hcell : cellEnergyNormSq data hmesh T (z₁ - z₂) ≤
      2 * cellEnergyNormSq data hmesh T z₁ + 2 * cellEnergyNormSq data hmesh T z₂ := by
    rw [cellEnergyNormSq_def'', cellEnergyNormSq_def'', cellEnergyNormSq_def'']
    have hint : ∀ w : BrokenH1Fun hmesh, Integrable (fun x ↦
        data.μ * (TauCeti.W1p.value (w.cell T) x) ^ 2 +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (w.cell T) x),
            TauCeti.W1p.gradient (w.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := fun w ↦ by
      simp_rw [sq]; exact integrable_brokenCellInner data hmesh w w T
    have hi12 := hint (z₁ - z₂)
    have hi1 := (hint z₁).const_mul 2
    have hi2 := (hint z₂).const_mul 2
    rw [← integral_const_mul 2, ← integral_const_mul 2, ← integral_add hi1 hi2]
    refine integral_mono_ae hi12 (hi1.add hi2) ?_
    have hce : (z₁ - z₂).cell T = z₁.cell T - z₂.cell T := rfl
    have hv : (TauCeti.W1p.value ((z₁ - z₂).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.value (z₁.cell T) x - TauCeti.W1p.value (z₂.cell T) x := by
      rw [← coe_simplexOpen T.1, hce]; exact TauCeti.W1p.value_sub_ae _ _
    have hg : (TauCeti.W1p.gradient ((z₁ - z₂).cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.gradient (z₁.cell T) x - TauCeti.W1p.gradient (z₂.cell T) x := by
      rw [← coe_simplexOpen T.1, hce, TauCeti.W1p.gradient_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hv, hg] with x hxv hxg
    rw [hxv, hxg, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have hK_nn : 0 ≤ ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x +
        TauCeti.W1p.gradient (z₂.cell T) x),
        TauCeti.W1p.gradient (z₁.cell T) x + TauCeti.W1p.gradient (z₂.cell T) x⟫ :=
      (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
        (data.hk_bounds T.1 T.2 _).1
    have hK_exp : ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x +
          TauCeti.W1p.gradient (z₂.cell T) x),
          TauCeti.W1p.gradient (z₁.cell T) x + TauCeti.W1p.gradient (z₂.cell T) x⟫ =
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x),
          TauCeti.W1p.gradient (z₁.cell T) x⟫ +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x),
          TauCeti.W1p.gradient (z₂.cell T) x⟫ +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₂.cell T) x),
          TauCeti.W1p.gradient (z₁.cell T) x⟫ +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₂.cell T) x),
          TauCeti.W1p.gradient (z₂.cell T) x⟫ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have hμ_nn : 0 ≤ data.μ * (TauCeti.W1p.value (z₁.cell T) x +
        TauCeti.W1p.value (z₂.cell T) x) ^ 2 := mul_nonneg data.hμ.le (sq_nonneg _)
    linarith
  have hface : ∀ F : MeshSimplex[d] × Fin (d + 1),
      ∫ x in simplexFace F.1 F.2, ((z₁ - z₂).facetJump F x) ^ 2 ∂μHE[d - 1] ≤
        2 * ∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1] +
          2 * ∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1] := fun F ↦ by
    have hi12 := ((z₁ - z₂).memLp_facetJump F).integrable_sq
    have hi1 := (z₁.memLp_facetJump F).integrable_sq.const_mul 2
    have hi2 := (z₂.memLp_facetJump F).integrable_sq.const_mul 2
    rw [← integral_const_mul 2, ← integral_const_mul 2, ← integral_add hi1 hi2]
    refine integral_mono_ae hi12 (hi1.add hi2) ?_
    filter_upwards [brokenH1_facetJump_sub_ae z₁ z₂ F] with x hx
    rw [hx]
    have hsq : 0 ≤ (z₁.facetJump F x + z₂.facetJump F x) ^ 2 := sq_nonneg _
    linarith
  rw [dgCellEnergyNormSq_def'', dgCellEnergyNormSq_def'', dgCellEnergyNormSq_def'']
  have h_int : ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
        (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, ((z₁ - z₂).facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      2 * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1] +
        2 * ∑ F ∈ cellOrientedInteriorFacets hmesh T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun F hF ↦ ?_
    have hsig : 0 ≤ data.sigmaF hmesh F / faceDiam F :=
      div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh
          ((mem_cellOrientedInteriorFacets_iff hmesh).mp hF).1)).1).le
        (faceDiam_nonneg F)
    calc (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, ((z₁ - z₂).facetJump F x) ^ 2 ∂μHE[d - 1]
        ≤ (data.sigmaF hmesh F / faceDiam F) *
            (2 * ∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1] +
              2 * ∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left (hface F) hsig
      _ = _ := by ring
  have h_dir : ∑ F ∈ cellDirichletFacets Γ_D T.1,
        (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, ((z₁ - z₂).facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      2 * ∑ F ∈ cellDirichletFacets Γ_D T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1] +
        2 * ∑ F ∈ cellDirichletFacets Γ_D T.1,
          (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1] := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun F hF ↦ ?_
    have hsig : 0 ≤ data.sigmaF hmesh F / faceDiam F :=
      div_nonneg (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hF).1)).1).le
        (faceDiam_nonneg F)
    calc (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, ((z₁ - z₂).facetJump F x) ^ 2 ∂μHE[d - 1]
        ≤ (data.sigmaF hmesh F / faceDiam F) *
            (2 * ∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1] +
              2 * ∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left (hface F) hsig
      _ = _ := by ring
  linarith

private lemma dgCellEnergyNormSq_tri_two {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (T : {S // S ∈ mesh})
    (a b c : BrokenH1Fun hmesh) :
    dgCellEnergyNormSq data hmesh Γ_D T (a - c) ≤
      2 * dgCellEnergyNormSq data hmesh Γ_D T (a - b) +
        2 * dgCellEnergyNormSq data hmesh Γ_D T (b - c) := by
  have h := dgCellEnergyNormSq_sub_le_two data hmesh hpart T (a - b) (c - b)
  rwa [sub_sub_sub_cancel_right, ← neg_sub b c, dgCellEnergyNormSq_neg] at h

end LocalCellNormHelpers

section ArbitraryHelpers

private lemma cor_arbitrary_rel {d p : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar v_h : BrokenDGSpace hmesh p)
    {C_rel0 : ℝ}
    (hsta_rel : dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
      C_rel0 * eta0Sq data hmesh hpart p ubar) :
    dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) ≤
      max (2 * C_rel0) 2 * etaDGSq data hmesh hpart p ubar v_h := by
  have htri := dgEnergyNorm_sub_le data hmesh hpart (w1pToBrokenH1 hmesh u)
    (brokenDGToBrokenH1 hmesh p ubar) (brokenDGToBrokenH1 hmesh p v_h)
  rw [dgEnergyNorm_sub_comm data hmesh (brokenDGToBrokenH1 hmesh p ubar), ← map_sub] at htri
  have hsq := sq_le_sq' (by
    have h0 := dgEnergyNorm_nonneg data hmesh
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)
    have h1' := dgEnergyNorm_nonneg data hmesh
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)
    have h2' := dgEnergyNorm_nonneg data hmesh (brokenDGToBrokenH1 hmesh p (v_h - ubar))
    linarith) htri
  have h_ab : (dgEnergyNorm data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
      dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar))) ^ 2 ≤
      2 * dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
        2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) := by
    have h0 : 0 ≤ (dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) -
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar))) ^ 2 := sq_nonneg _
    rw [← dgEnergyNorm_sq data hmesh hpart
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar),
      ← dgEnergyNorm_sq data hmesh hpart (brokenDGToBrokenH1 hmesh p (v_h - ubar))]
    linarith
  have heta0_nn : 0 ≤ eta0Sq data hmesh hpart p ubar :=
    (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.2.2
  have hvu_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) :=
    dgEnergyNormSq_nonneg data hmesh hpart _
  rw [dgEnergyNorm_sq data hmesh hpart] at hsq
  rw [etaDGSq_eq_eta0Sq_add]
  calc dgEnergyNormSq data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)
      ≤ 2 * dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) :=
        hsq.trans h_ab
    _ ≤ 2 * C_rel0 * eta0Sq data hmesh hpart p ubar +
          2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) :=
        add_le_add ((mul_assoc 2 C_rel0 _).symm ▸ mul_le_mul_of_nonneg_left hsta_rel zero_le_two)
          le_rfl
    _ ≤ max (2 * C_rel0) 2 * eta0Sq data hmesh hpart p ubar +
          max (2 * C_rel0) 2 * dgEnergyNormSq data hmesh Γ_D
            (brokenDGToBrokenH1 hmesh p (v_h - ubar)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left (2 * C_rel0) 2) heta0_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hvu_nn)
    _ = _ := by ring

private lemma cor_arbitrary_eff {d p : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar v_h : BrokenDGSpace hmesh p)
    {C_ba C_eff0 : ℝ} (hCba_pos : 0 < C_ba) (hCeff0_pos : 0 < C_eff0)
    (hsta_eff : eta0Sq data hmesh hpart p ubar ≤
      C_eff0 * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          dataOscSq data hmesh p))
    (hba_v : dgEnergyNorm data hmesh Γ_D
        (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) ≤
      C_ba * data.chiK hmesh *
        Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        (dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          Real.sqrt (dataOscSq data hmesh p))) :
    etaDGSq data hmesh hpart p ubar v_h ≤
      (C_eff0 * (4 + 4 * C_ba ^ 2) + 2 * C_ba ^ 2) * data.chiK hmesh ^ 3 *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
        (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p) := by
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi_ge1
  have hM_ge1 : 1 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    hchi_ge1.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg data.hμ.le
      (data.kMin_pos hmesh).le) (sq_nonneg _)))
  have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    zero_le_one.trans hM_ge1
  have hosc_nn : 0 ≤ dataOscSq data hmesh p := dataOscSq_nonneg' data hmesh p
  have huv_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) :=
    dgEnergyNormSq_nonneg data hmesh hpart _
  have h_vh_ubar_sq : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ≤
      2 * C_ba ^ 2 * data.chiK hmesh ^ 2 *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        (dgEnergyNormSq data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p) := by
    have hnorm_eq : dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) =
        dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) := by
      rw [map_sub, dgEnergyNorm_sub_comm]
    have hle : dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ≤
        C_ba * data.chiK hmesh *
          Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            Real.sqrt (dataOscSq data hmesh p)) := hnorm_eq ▸ hba_v
    have hsq := sq_le_sq' (by
      have h1 := dgEnergyNorm_nonneg data hmesh (brokenDGToBrokenH1 hmesh p (v_h - ubar))
      have h2 : 0 ≤ C_ba * data.chiK hmesh *
          Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            Real.sqrt (dataOscSq data hmesh p)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCba_pos.le hchi_nn) (Real.sqrt_nonneg _))
          (add_nonneg (dgEnergyNorm_nonneg _ _ _) (Real.sqrt_nonneg _))
      linarith) hle
    have hsq_err := dgEnergyNorm_sq data hmesh hpart
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)
    have hsq_vu := dgEnergyNorm_sq data hmesh hpart (brokenDGToBrokenH1 hmesh p (v_h - ubar))
    have h_ab : (dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
        Real.sqrt (dataOscSq data hmesh p)) ^ 2 ≤
        2 * dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          2 * dataOscSq data hmesh p := by
      have h0 : 0 ≤ (dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) -
          Real.sqrt (dataOscSq data hmesh p)) ^ 2 := sq_nonneg _
      have hsq_o : Real.sqrt (dataOscSq data hmesh p) ^ 2 = dataOscSq data hmesh p :=
        Real.sq_sqrt hosc_nn
      linarith
    rw [hsq_vu, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM_nn] at hsq
    calc dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar))
        ≤ C_ba ^ 2 * data.chiK hmesh ^ 2 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            (dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              Real.sqrt (dataOscSq data hmesh p)) ^ 2 := hsq
      _ ≤ C_ba ^ 2 * data.chiK hmesh ^ 2 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            (2 * dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              2 * dataOscSq data hmesh p) :=
          mul_le_mul_of_nonneg_left h_ab (by positivity)
      _ = _ := by ring
  have h_u_ubar_sq : dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
      2 * dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
        2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) := by
    have htri := dgEnergyNorm_sub_le data hmesh hpart (w1pToBrokenH1 hmesh u)
      (brokenDGToBrokenH1 hmesh p v_h) (brokenDGToBrokenH1 hmesh p ubar)
    rw [← map_sub] at htri
    have hsq := sq_le_sq' (by
      have h0 := dgEnergyNorm_nonneg data hmesh
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)
      have h1' := dgEnergyNorm_nonneg data hmesh
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)
      have h2' := dgEnergyNorm_nonneg data hmesh (brokenDGToBrokenH1 hmesh p (v_h - ubar))
      linarith) htri
    have h0 : 0 ≤ (dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) -
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar))) ^ 2 := sq_nonneg _
    rw [dgEnergyNorm_sq data hmesh hpart] at hsq
    rw [← dgEnergyNorm_sq data hmesh hpart
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h),
      ← dgEnergyNorm_sq data hmesh hpart (brokenDGToBrokenH1 hmesh p (v_h - ubar))]
    linarith
  have hchi2 : data.chiK hmesh ^ 2 ≤ data.chiK hmesh ^ 3 :=
    (by ring : data.chiK hmesh ^ 2 = data.chiK hmesh ^ 2 * 1).symm ▸
      mul_le_mul_of_nonneg_left hchi_ge1 (sq_nonneg _)
  have hM2 : data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 ≤
      (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hM_ge1 hM_nn
    rwa [mul_one, ← sq] at h
  have hE_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) + dataOscSq data hmesh p :=
    add_nonneg huv_nn hosc_nn
  have h_u_ubar_le : dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) + dataOscSq data hmesh p ≤
      (4 + 4 * C_ba ^ 2) * data.chiK hmesh ^ 2 *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p) := by
    have h1_le : 1 ≤ data.chiK hmesh ^ 2 *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hchi_ge1) hM_ge1
    have h24 : 2 * (dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
        dataOscSq data hmesh p) ≤
        4 * (data.chiK hmesh ^ 2 *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dataOscSq data hmesh p)) := by
      have h41 : 2 * (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p) ≤
          4 * (1 * (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p)) := by linarith
      exact h41.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1_le hE_nn) (by norm_num))
    calc dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) + dataOscSq data hmesh p
        ≤ (2 * dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar))) +
          dataOscSq data hmesh p := add_le_add h_u_ubar_sq le_rfl
      _ ≤ 2 * (dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dataOscSq data hmesh p) +
          2 * (2 * C_ba ^ 2 * data.chiK hmesh ^ 2 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            (dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscSq data hmesh p)) := by
          have hd := mul_le_mul_of_nonneg_left h_vh_ubar_sq zero_le_two
          linarith
      _ ≤ 4 * (data.chiK hmesh ^ 2 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            (dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscSq data hmesh p)) +
          2 * (2 * C_ba ^ 2 * data.chiK hmesh ^ 2 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            (dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscSq data hmesh p)) := add_le_add h24 le_rfl
      _ = _ := by ring
  have heta0_le : eta0Sq data hmesh hpart p ubar ≤
      C_eff0 * (4 + 4 * C_ba ^ 2) * data.chiK hmesh ^ 3 *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
        (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p) := by
    refine hsta_eff.trans ?_
    calc C_eff0 * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
            dataOscSq data hmesh p)
        ≤ C_eff0 * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            ((4 + 4 * C_ba ^ 2) * data.chiK hmesh ^ 2 *
              (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
              (dgEnergyNormSq data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
                dataOscSq data hmesh p)) :=
          mul_le_mul_of_nonneg_left h_u_ubar_le (by positivity)
      _ = _ := by ring
  have hvu_le : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ≤
      2 * C_ba ^ 2 * data.chiK hmesh ^ 3 *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
        (dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dataOscSq data hmesh p) := by
    refine h_vh_ubar_sq.trans ?_
    have h12 : data.chiK hmesh ^ 2 *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ≤
        data.chiK hmesh ^ 3 *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 :=
      mul_le_mul hchi2 hM2 hM_nn (pow_nonneg hchi_nn 3)
    calc 2 * C_ba ^ 2 * data.chiK hmesh ^ 2 *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dataOscSq data hmesh p)
        = 2 * C_ba ^ 2 * (data.chiK hmesh ^ 2 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2)) *
            (dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscSq data hmesh p) := by ring
      _ ≤ 2 * C_ba ^ 2 * (data.chiK hmesh ^ 3 *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2) *
            (dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscSq data hmesh p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) hE_nn
      _ = _ := by ring
  rw [etaDGSq_eq_eta0Sq_add]
  exact (add_le_add heta0_le hvu_le).trans_eq (by ring)

private lemma cor_arbitrary_loc {d p : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar v_h : BrokenDGSpace hmesh p)
    {C_eff0 : ℝ} (hCeff0_pos : 0 < C_eff0)
    (hsta_loc : ∀ T : {S // S ∈ mesh},
      eta0CellSq data hmesh hpart p ubar T ≤
        C_eff0 * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T' ∈ cellFacePatch hmesh T,
            (dgCellEnergyNormSq data hmesh Γ_D T'
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
              dataOscCellSq data hmesh p T'))
    (T : {S // S ∈ mesh}) :
    etaDGCellSq data hmesh hpart p ubar v_h T ≤
      (2 * C_eff0 + 1) * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        ∑ T' ∈ cellFacePatch hmesh T,
          (dgCellEnergyNormSq data hmesh Γ_D T'
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dgCellEnergyNormSq data hmesh Γ_D T' (brokenDGToBrokenH1 hmesh p (v_h - ubar)) +
            dataOscCellSq data hmesh p T') := by
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi_ge1
  have hM_ge1 : 1 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    hchi_ge1.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg data.hμ.le
      (data.kMin_pos hmesh).le) (sq_nonneg _)))
  have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    zero_le_one.trans hM_ge1
  let ψ : {S // S ∈ mesh} → ℝ := fun T' ↦
    dgCellEnergyNormSq data hmesh Γ_D T' (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
      dgCellEnergyNormSq data hmesh Γ_D T' (brokenDGToBrokenH1 hmesh p (v_h - ubar)) +
      dataOscCellSq data hmesh p T'
  have hψ_nn : ∀ T', 0 ≤ ψ T' := fun T' ↦ add_nonneg (add_nonneg
    (dgCellEnergyNormSq_nonneg data hmesh hpart T' _)
    (dgCellEnergyNormSq_nonneg data hmesh hpart T' _)) (dataOscCellSq_nonneg data hmesh p T')
  have hpatch_le : ∑ T' ∈ cellFacePatch hmesh T,
        (dgCellEnergyNormSq data hmesh Γ_D T'
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          dataOscCellSq data hmesh p T') ≤
      2 * ∑ T' ∈ cellFacePatch hmesh T, ψ T' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T' _ ↦ ?_
    have htri := dgCellEnergyNormSq_tri_two data hmesh hpart T' (w1pToBrokenH1 hmesh u)
      (brokenDGToBrokenH1 hmesh p v_h) (brokenDGToBrokenH1 hmesh p ubar)
    rw [← map_sub] at htri
    have hosc_nn := dataOscCellSq_nonneg data hmesh p T'
    dsimp only [ψ]; linarith
  have hself_le : dgCellEnergyNormSq data hmesh Γ_D T (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ≤
      ∑ T' ∈ cellFacePatch hmesh T, ψ T' := by
    have hT_le : dgCellEnergyNormSq data hmesh Γ_D T (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ≤
        ψ T := by
      have h1' := dgCellEnergyNormSq_nonneg data hmesh hpart T
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)
      have h2' := dataOscCellSq_nonneg data hmesh p T
      dsimp only [ψ]; linarith
    exact hT_le.trans (Finset.single_le_sum (fun T' _ ↦ hψ_nn T') (self_mem_cellFacePatch hmesh T))
  have hsum_ψ_nn : 0 ≤ ∑ T' ∈ cellFacePatch hmesh T, ψ T' :=
    Finset.sum_nonneg fun T' _ ↦ hψ_nn T'
  have h1_le : 1 ≤ data.chiK hmesh *
      (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) :=
    one_le_mul_of_one_le_of_one_le hchi_ge1 hM_ge1
  have ha := (hsta_loc T).trans (mul_le_mul_of_nonneg_left hpatch_le (by positivity))
  have hb := hself_le.trans
    ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_le hsum_ψ_nn))
  rw [etaDGCellSq_def'']
  exact (add_le_add ha hb).trans_eq (by dsimp only [ψ]; ring)

end ArbitraryHelpers

/-- **Corollary `cor_arbitrary_correction` (Eq. (4.29) + local efficiency)**:
for any `v_h ∈ BrokenDGSpace hmesh p`, the combined estimator
`η_{dG}(v_h)^2 = η_0^2 + ‖v_h - \bar{u}_h‖_{dG}^2` satisfies global reliability with constant
depending only on `(d, p, σ, γ₀)`, global efficiency, and patchwise local efficiency,
with constants strictly independent of mesh size `h` and polynomial-degree/quadrature `Q`. -/
theorem cor_arbitrary_correction (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min,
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
          ∀ v_h : BrokenDGSpace hmesh p,
            dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) ≤
              C_rel * etaDGSq data hmesh hpart p ubar v_h ∧
            etaDGSq data hmesh hpart p ubar v_h ≤
              C_eff * data.chiK hmesh ^ 3 *
                (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
                (dgEnergyNormSq data hmesh Γ_D
                    (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
                  dataOscSq data hmesh p) ∧
            ∀ T : {S // S ∈ mesh},
              etaDGCellSq data hmesh hpart p ubar v_h T ≤
                C_eff * data.chiK hmesh *
                  (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
                  ∑ T' ∈ cellFacePatch hmesh T,
                    (dgCellEnergyNormSq data hmesh Γ_D T'
                        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
                      dgCellEnergyNormSq data hmesh Γ_D T'
                        (brokenDGToBrokenH1 hmesh p (v_h - ubar)) +
                      dataOscCellSq data hmesh p T') := by
  obtain ⟨γ_min, hγ_pos, hba⟩ := lemma_prediction_best_approximation d p hd hp σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_ba, hCba_pos, hba_bnd⟩ := hba γ₀ hγ₀
  obtain ⟨C_rel0, hCrel0_pos, C_eff0, hCeff0_pos, hsta⟩ :=
    lemma_reliability_sta d p hd hp σ γ₀
  let C_rel := max (2 * C_rel0) 2
  let C_eff := max (C_eff0 * (4 + 4 * C_ba ^ 2) + 2 * C_ba ^ 2) (2 * C_eff0 + 1)
  refine ⟨C_rel, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    C_eff, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn hgD hgN u hu ubar hubar v_h
  obtain ⟨hsta_rel, hsta_eff, hsta_loc⟩ :=
    hsta hmesh hface hpart data hconn hgD hgN hu hubar
  have hba_v := (hba_bnd hmesh hface hpart data hconn hgD hgN hu hubar).1 v_h
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
  have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    add_nonneg hchi_nn (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _))
  refine ⟨cor_arbitrary_rel hd hmesh hpart data u ubar v_h hsta_rel, ?_, fun T ↦ ?_⟩
  · refine (cor_arbitrary_eff hmesh hpart data u ubar v_h hCba_pos hCeff0_pos hsta_eff hba_v).trans
      ?_
    have hE_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) + dataOscSq data hmesh p :=
      add_nonneg (dgEnergyNormSq_nonneg data hmesh hpart _) (dataOscSq_nonneg' data hmesh p)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg hchi_nn 3)) (sq_nonneg _)) hE_nn
  · refine (cor_arbitrary_loc hmesh hpart data u ubar v_h hCeff0_pos hsta_loc T).trans ?_
    have hsum_nn : 0 ≤ ∑ T' ∈ cellFacePatch hmesh T,
        (dgCellEnergyNormSq data hmesh Γ_D T'
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          dgCellEnergyNormSq data hmesh Γ_D T' (brokenDGToBrokenH1 hmesh p (v_h - ubar)) +
          dataOscCellSq data hmesh p T') :=
      Finset.sum_nonneg fun T' _ ↦ add_nonneg (add_nonneg
        (dgCellEnergyNormSq_nonneg data hmesh hpart T' _)
        (dgCellEnergyNormSq_nonneg data hmesh hpart T' _)) (dataOscCellSq_nonneg data hmesh p T')
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hchi_nn) hM_nn) hsum_nn

/-- **Theorem `thm_aposteriori` (Eqs. (4.12)–(4.14))**:
For `2 ≤ d`, `1 ≤ p`, `γ₀ ≥ γ_min`, piecewise polynomial `g_D`, `g_N`, prediction solution
`ubar` (`IsPredictionSol`), and any dG-energy correction solution `u_h`
(`IsDGEnergyCorrectionSol`), the estimator `η_{dG}^2 = η_0^2 + ‖u_h - \bar{u}_h‖_{dG}^2`
satisfies global reliability (Eq. (4.12), with constant depending only on `(d, p, σ, γ₀)`),
global efficiency (Eq. (4.13)), and patchwise local efficiency (Eq. (4.14)). -/
theorem thm_aposteriori (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min,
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
          {X_h : Set (BrokenDGSpace hmesh p)} → {u_h : BrokenDGSpace hmesh p} →
          IsDGEnergyCorrectionSol data hmesh hpart γ₀ p X_h ubar u_h →
            dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h) ≤
              C_rel * etaDGSq data hmesh hpart p ubar u_h ∧
            etaDGSq data hmesh hpart p ubar u_h ≤
              C_eff * data.chiK hmesh ^ 3 *
                (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
                (dgEnergyNormSq data hmesh Γ_D
                    (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h) +
                  dataOscSq data hmesh p) ∧
            ∀ T : {S // S ∈ mesh},
              etaDGCellSq data hmesh hpart p ubar u_h T ≤
                C_eff * data.chiK hmesh *
                  (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
                  ∑ T' ∈ cellFacePatch hmesh T,
                    (dgCellEnergyNormSq data hmesh Γ_D T'
                        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h) +
                      dgCellEnergyNormSq data hmesh Γ_D T'
                        (brokenDGToBrokenH1 hmesh p (u_h - ubar)) +
                      dataOscCellSq data hmesh p T') := by
  obtain ⟨γ_min, hγ_pos, hcor⟩ := cor_arbitrary_correction d p hd hp σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_rel, hCrel_pos, C_eff, hCeff_pos, hcor_bnd⟩ := hcor γ₀ hγ₀
  refine ⟨C_rel, hCrel_pos, C_eff, hCeff_pos, ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn hgD hgN u hu ubar hubar X_h u_h _hcor
  exact hcor_bnd hmesh hface hpart data hconn hgD hgN hu hubar u_h

end Papers.arxiv_2611_13588
