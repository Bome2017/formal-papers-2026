module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/licenses/by/4.0/, provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
   Full attribution:
   Adapted from: Jie Shen, Zuodong Wang, "Two nodally bound-preserving and mass-conservative
   discontinuous Galerkin methods for reaction-diffusion problems", arXiv:2611.13588 (v1),
   https://arxiv.org/abs/2611.13588v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0.
-/

public import Papers.arxiv_2611_13588.PredictionBestApproxHelpers

/-!
# Broken-Remainder Dual Bound for Prediction Best Approximation

Proves `abs_dgLinearForm_sub_dgBilinear_broken_le`, bounding
`|l_h(z_h) - a_h(v_h, z_h)|` on the broken Oswald remainder `z_h = w_h - w₀` in terms of
`χ_K`, `√(χ_K + (μ / K_min) diam(Ω)^2)`, `√(‖u - v_h‖_{dG}^2 + osc(f)^2)`, and `‖w_h‖_{dG}`,
under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section BestApproxMain

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- Total data oscillation squared equals the sum of cell data oscillations. -/
theorem dataOscSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    dataOscSq data hmesh p = ∑ T ∈ mesh.attach, dataOscCellSq data hmesh p T := rfl

private lemma etaJCellSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaJCellSq data hmesh p v T =
      (alpha3Cell data T.1 ^ 2 / 2) * ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        let hF := orientedInteriorFacets_subset hmesh
          (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := rfl

omit [NeZero d] in
private lemma etaNCellSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaNCellSq data hmesh hpart p v T =
      alpha3Cell data T.1 ^ 2 * ∑ F ∈ (cellNeumannFacets Γ_N T.1).attach,
        let hF := hpart.subset_neumann (Iff.mp mem_cellNeumannFacets_iff F.2).1
        ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp hF).1⟩ x), simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2
            ∂μHE[d - 1] := rfl

private lemma brokenEnergyNormSq_le_dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenH1Fun hmesh) :
    brokenEnergyNormSq data hmesh v ≤ dgEnergyNormSq data hmesh Γ_D v := by
  rw [dgEnergyNormSq_def'']
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun F hF ↦
    mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh hF)).1).le (faceDiam_nonneg F))
      (integral_nonneg fun _ ↦ sq_nonneg _)))
    (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le (faceDiam_nonneg F))
      (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Residual dual bound on the broken Oswald remainder `z_h` (`|l_h(z_h) - a_h(v_h, z_h)|`). -/
theorem abs_dgLinearForm_sub_dgBilinear_broken_le
    (hd : 2 ≤ d) (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ}
    {C_r C_J C_N C_wt C_sc : ℝ}
    (hCr_pos : 0 < C_r) (hCJ_pos : 0 < C_J) (hCN_pos : 0 < C_N)
    (hCwt_pos : 0 < C_wt) (hCsc_pos : 0 < C_sc)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (v_h z_h : BrokenDGSpace hmesh p)
    (hres : ∀ T : {S // S ∈ mesh},
      alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior, cellResidual data v_h T x ^ 2 ≤
        C_r * (data.kMaxCell T.1 / data.kMinCell T.1) *
            cellEnergyNormSq data hmesh T (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          C_r * dataOscCellSq data hmesh p T)
    (hJ : ∀ T : {S // S ∈ mesh},
      etaJCellSq data hmesh p v_h T ≤
        C_J * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T' ∈ cellFacePatch hmesh T,
            (cellEnergyNormSq data hmesh T'
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscCellSq data hmesh p T'))
    (hN : ∀ T : {S // S ∈ mesh},
      etaNCellSq data hmesh hpart p v_h T ≤
        C_N * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (cellEnergyNormSq data hmesh T (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dataOscCellSq data hmesh p T))
    (hwt :
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1]) +
        (∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1]) ≤
      C_wt * ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫)
    (w_h : BrokenDGSpace hmesh p)
    (hz_dg : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) ≤
      C_sc * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h))
    (hz_sc : ∑ T ∈ mesh.attach,
        ((alpha1Cell data T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      C_sc * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :
    let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h
    |dgLinearForm data hmesh hpart γ₀ p z_h - dgBilinear data hmesh hpart γ₀ p v_h z_h| ≤
      (Real.sqrt (C_r * C_sc) +
          2 * Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) +
          Real.sqrt (C_N * C_sc) +
          2 * (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc) *
        data.chiK hmesh *
        Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        Real.sqrt (dgEnergyNormSq data hmesh Γ_D err + dataOscSq data hmesh p) *
        dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
  intro err
  let χ := data.chiK hmesh
  let M := data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2
  let E_tot := dgEnergyNormSq data hmesh Γ_D err + dataOscSq data hmesh p
  let W_norm := dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)
  have hchi_ge1 : 1 ≤ χ := data.one_le_chiK hmesh
  have hchi_nn : 0 ≤ χ := zero_le_one.trans hchi_ge1
  have hM_ge1 : 1 ≤ M := hchi_ge1.trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _)))
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge1
  have hEtot_nn : 0 ≤ E_tot := by
    refine add_nonneg ?_ ?_
    · rw [← sum_dgCellEnergyNormSq data hmesh hpart]
      exact Finset.sum_nonneg fun T _ ↦ dgCellEnergyNormSq_nonneg data hmesh hpart T err
    · rw [dataOscSq_eq]
      exact Finset.sum_nonneg fun T _ ↦ dataOscCellSq_nonneg data hmesh p T
  have hW_sq : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) = W_norm ^ 2 :=
    (dgEnergyNorm_sq data hmesh hpart _).symm
  have hE_sum : ∑ T ∈ mesh.attach,
        (cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T) ≤
      E_tot := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (by rw [dataOscSq_eq])
    rw [← sum_dgCellEnergyNormSq data hmesh hpart err]
    exact Finset.sum_le_sum fun T _ ↦ cellEnergyNormSq_le_dgCellEnergyNormSq data hmesh hpart T err
  have h_vol : |∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        cellResidual data v_h T x * (z_h.cellPoly T : Euc[d] → ℝ) x| ≤
      Real.sqrt (C_r * C_sc) * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
    have hterm : ∀ T : {S // S ∈ mesh},
        |∫ x in T.1.closedInterior,
            cellResidual data v_h T x * (z_h.cellPoly T : Euc[d] → ℝ) x| ≤
          Real.sqrt (alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior,
            cellResidual data v_h T x ^ 2) *
          Real.sqrt ((alpha1Cell data T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior,
            (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) := fun T ↦ by
      have ha_pos := alpha1Cell_pos data T.2
      have hfT : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
        rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
        exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
      have hr_lp : MemLp (cellResidual data v_h T) 2 (volume.restrict T.1.closedInterior) :=
        (hfT.add (memLp_closedInterior_continuous
          (cellDivKGrad_cont (data.cellK T.1) v_h T))).sub
          ((memLp_closedInterior_continuous (dg_poly_cont v_h T)).const_mul _)
      have hz_lp : MemLp (z_h.cellPoly T : Euc[d] → ℝ) 2 (volume.restrict T.1.closedInterior) :=
        memLp_closedInterior_continuous (dg_poly_cont z_h T)
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hr_lp hz_lp
      rwa [sqrt_mul_pair ha_pos] at hcs
    have ha_nn : ∀ T : {S // S ∈ mesh}, 0 ≤ alpha1Cell data T.1 ^ 2 *
        ∫ x in T.1.closedInterior, cellResidual data v_h T x ^ 2 := fun T ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb_nn : ∀ T : {S // S ∈ mesh}, 0 ≤ (alpha1Cell data T.1)⁻¹ ^ 2 *
        ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 := fun T ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum := Real.sum_mul_le_sqrt_mul_sqrt mesh.attach
      (fun T ↦ Real.sqrt (alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior,
        cellResidual data v_h T x ^ 2))
      (fun T ↦ Real.sqrt ((alpha1Cell data T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior,
        (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2))
    simp_rw [fun T ↦ Real.sq_sqrt (ha_nn T), fun T ↦ Real.sq_sqrt (hb_nn T)] at hsum
    have hres_sum : ∑ T ∈ mesh.attach, alpha1Cell data T.1 ^ 2 *
          ∫ x in T.1.closedInterior, cellResidual data v_h T x ^ 2 ≤
        C_r * χ * M * E_tot := by
      have h1 : ∑ T ∈ mesh.attach, alpha1Cell data T.1 ^ 2 *
            ∫ x in T.1.closedInterior, cellResidual data v_h T x ^ 2 ≤
          ∑ T ∈ mesh.attach, C_r * χ *
            (cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T) := by
        refine Finset.sum_le_sum fun T _ ↦ (hres T).trans ?_
        have hrat : data.kMaxCell T.1 / data.kMinCell T.1 ≤ χ := by
          dsimp only [χ]; rw [ReactionDiffusionData.chiK_def]
          exact div_le_div₀ ((data.hkMin_pos T.1 T.2).le.trans
            (data.kMinCell_le_kMaxCell T.2) |>.trans (data.cell_le_kMax hmesh T.2))
            (data.cell_le_kMax hmesh T.2) (data.kMin_pos hmesh) (data.kMin_le_cell hmesh T.2)
        have hce := cellEnergyNormSq_nonneg data hmesh T err
        have hdo := dataOscCellSq_nonneg data hmesh p T
        have h1' : C_r * (data.kMaxCell T.1 / data.kMinCell T.1) *
            cellEnergyNormSq data hmesh T err ≤ C_r * χ * cellEnergyNormSq data hmesh T err := by
          gcongr
        have h2' : C_r * dataOscCellSq data hmesh p T ≤
            C_r * χ * dataOscCellSq data hmesh p T :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCr_pos.le hchi_ge1) hdo
        linarith
      rw [← Finset.mul_sum] at h1
      refine h1.trans ?_
      rw [mul_assoc (C_r * χ)]
      exact mul_le_mul_of_nonneg_left
        (hE_sum.trans (le_mul_of_one_le_left hEtot_nn hM_ge1)) (mul_nonneg hCr_pos.le hchi_nn)
    have hz1_sum : ∑ T ∈ mesh.attach, (alpha1Cell data T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
        C_sc * χ * W_norm ^ 2 := by
      refine le_trans ?_ (hz_sc.trans_eq (by rw [hW_sq]))
      exact Finset.sum_le_sum fun T _ ↦ le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun T _ ↦ hterm T).trans
      hsum)).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt hres_sum) (Real.sqrt_le_sqrt hz1_sum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (dgEnergyNorm_nonneg _ _ _)]
    have hc : Real.sqrt C_r * Real.sqrt C_sc = Real.sqrt (C_r * C_sc) :=
      (Real.sqrt_mul hCr_pos.le _).symm
    have hchi_sq : Real.sqrt χ * Real.sqrt χ = χ := Real.mul_self_sqrt hchi_nn
    calc _ = (Real.sqrt C_r * Real.sqrt C_sc) * (Real.sqrt χ * Real.sqrt χ) *
          Real.sqrt M * Real.sqrt E_tot * W_norm := by ring
      _ = _ := by rw [hc, hchi_sq]
  have hz3_sum : ∑ T ∈ mesh.attach, (alpha3Cell data T.1)⁻¹ ^ 2 *
        ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
      C_sc * χ * W_norm ^ 2 := by
    refine le_trans ?_ (hz_sc.trans_eq (by rw [hW_sq]))
    exact Finset.sum_le_sum fun T _ ↦ le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hz3_faces : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (z_h.cellPoly T1 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] +
        (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (z_h.cellPoly T2 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      C_sc * χ * W_norm ^ 2 := by
    let g : {S // S ∈ mesh} → MeshSimplex[d] × Fin (d + 1) → ℝ := fun T F ↦
      (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1 F.2,
        (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]
    have heq : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          let hF := orientedInteriorFacets_subset hmesh F.2
          let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
          let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
          (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (z_h.cellPoly T1 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] +
          (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (z_h.cellPoly T2 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) =
        (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          let hF := orientedInteriorFacets_subset hmesh F.2
          let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
          let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
          g T1 F.1 + g T2 F.1) := rfl
    rw [heq, sum_orientedInteriorFacets_cell_split hmesh g]
    refine le_trans (Finset.sum_le_sum fun T _ ↦ ?_) hz3_sum
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hsub := cellOrientedInteriorFacets_sum_le
      (α_fn := fun i ↦ ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])
      (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) hmesh T
      (fun F ↦ ∫ x in simplexFace F.1 F.2, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])
      (fun F hF ↦ by
        have hF' := orientedInteriorFacets_subset hmesh
          ((mem_cellOrientedInteriorFacets_iff hmesh).mp hF).1
        split_ifs with h1
        · rw [h1]
        · rw [← ((mem_cellOrientedInteriorFacets_iff hmesh).mp hF).2.resolve_left h1,
            (hmesh.interiorPartner_spec hF').2.1])
    exact hsub
  have h_flux : |∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
              data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1])| ≤
      2 * Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) * χ * Real.sqrt M * Real.sqrt E_tot *
        W_norm := by
    have hsplit : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        |∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
              data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1]|) ≤
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let J_F := ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
        Real.sqrt (alpha3Cell data T1.1 ^ 2 / 2 * J_F) *
          Real.sqrt (2 * (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (z_h.cellPoly T1 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) +
        Real.sqrt (alpha3Cell data T2.1 ^ 2 / 2 * J_F) *
          Real.sqrt (2 * (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (z_h.cellPoly T2 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])) := fun F ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      let r_F := fun x ↦ ⟪data.cellK T1.1 (v_h.cellGrad T1 x) -
        data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫
      have hr_cont : Continuous r_F :=
        (((data.cellK T1.1).continuous.comp (dg_grad_cont v_h T1)).sub
          ((data.cellK T2.1).continuous.comp (dg_grad_cont v_h T2))).inner continuous_const
      have hr_lp : MemLp r_F 2 ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous hr_cont
      have hz1_lp : MemLp (z_h.cellPoly T1 : Euc[d] → ℝ) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous (dg_poly_cont z_h T1)
      have hz2_lp : MemLp (z_h.cellPoly T2 : Euc[d] → ℝ) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous (dg_poly_cont z_h T2)
      have hi1 : Integrable (fun x ↦ data.omegaMinus hmesh F.1 *
            (r_F x * (z_h.cellPoly T1 : Euc[d] → ℝ) x))
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        (hr_lp.integrable_mul hz1_lp).const_mul _
      have hi2 : Integrable (fun x ↦ data.omegaPlus hmesh F.1 *
            (r_F x * (z_h.cellPoly T2 : Euc[d] → ℝ) x))
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        (hr_lp.integrable_mul hz2_lp).const_mul _
      have hadd_eq : ∫ x in simplexFace F.1.1 F.1.2, r_F x * (data.omegaMinus hmesh F.1 *
            (z_h.cellPoly T1 : Euc[d] → ℝ) x + data.omegaPlus hmesh F.1 *
            (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1] =
          data.omegaMinus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
            r_F x * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1] +
          data.omegaPlus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
            r_F x * (z_h.cellPoly T2 : Euc[d] → ℝ) x ∂μHE[d - 1] := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
      change |∫ x in simplexFace F.1.1 F.1.2, r_F x * (data.omegaMinus hmesh F.1 *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x + data.omegaPlus hmesh F.1 *
          (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1]| ≤ _
      rw [hadd_eq]
      have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt hr_lp hz1_lp
      have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt hr_lp hz2_lp
      rw [sqrt_mul_half_pair (alpha3Cell_pos data T1.2)] at hcs1
      rw [sqrt_mul_half_pair (alpha3Cell_pos data T2.2)] at hcs2
      have hωp : 0 ≤ data.omegaPlus hmesh F.1 :=
        div_nonneg (data.deltaMinus_pos hmesh hF).le
          (add_pos (data.deltaPlus_pos T1.2) (data.deltaMinus_pos hmesh hF)).le
      have hωm : 0 ≤ data.omegaMinus hmesh F.1 :=
        div_nonneg (data.deltaPlus_pos T1.2).le
          (add_pos (data.deltaPlus_pos T1.2) (data.deltaMinus_pos hmesh hF)).le
      have hωp_le : data.omegaPlus hmesh F.1 ≤ 1 := by
        linarith [data.omegaPlus_add_omegaMinus hmesh hF]
      have hωm_le : data.omegaMinus hmesh F.1 ≤ 1 := by
        linarith [data.omegaPlus_add_omegaMinus hmesh hF]
      calc |data.omegaMinus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1] +
            data.omegaPlus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (z_h.cellPoly T2 : Euc[d] → ℝ) x ∂μHE[d - 1]|
          ≤ |data.omegaMinus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1]| +
            |data.omegaPlus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (z_h.cellPoly T2 : Euc[d] → ℝ) x ∂μHE[d - 1]| := abs_add_le _ _
        _ = data.omegaMinus hmesh F.1 * |∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1]| +
            data.omegaPlus hmesh F.1 * |∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (z_h.cellPoly T2 : Euc[d] → ℝ) x ∂μHE[d - 1]| := by
            rw [abs_mul, abs_of_nonneg hωm, abs_mul, abs_of_nonneg hωp]
        _ ≤ 1 * _ + 1 * _ := add_le_add (mul_le_mul hωm_le hcs1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hωp_le hcs2 (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have hsum_J : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (let hF := orientedInteriorFacets_subset hmesh F.2
          let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
          let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
          let J_F := ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
              simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
          alpha3Cell data T1.1 ^ 2 / 2 * J_F + alpha3Cell data T2.1 ^ 2 / 2 * J_F) ≤
        ((d : ℝ) + 2) * C_J * χ * M * E_tot := by
      classical
      let gJ : {S // S ∈ mesh} → MeshSimplex[d] × Fin (d + 1) → ℝ := fun T F ↦
        if hFor : F ∈ orientedInteriorFacets hmesh then
          let hF := orientedInteriorFacets_subset hmesh hFor
          let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
          let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
          alpha3Cell data T.1 ^ 2 / 2 * ∫ x in simplexFace F.1 F.2,
            ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
              simplexOutwardNormal F.1 F.2⟫ ^ 2 ∂μHE[d - 1]
        else 0
      have hsplit_gJ : (∑ F ∈ (orientedInteriorFacets hmesh).attach,
            let hF := orientedInteriorFacets_subset hmesh F.2
            let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
            let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
            let J_F := ∫ x in simplexFace F.1.1 F.1.2,
              ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
                simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
            alpha3Cell data T1.1 ^ 2 / 2 * J_F + alpha3Cell data T2.1 ^ 2 / 2 * J_F) =
          ∑ T ∈ mesh.attach, ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, gJ T F := by
        rw [← sum_orientedInteriorFacets_cell_split hmesh gJ]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        dsimp only [gJ]; rw [dite_eq_left F.2, dite_eq_left F.2]
      have hcell_etaJ : ∀ T : {S // S ∈ mesh},
          ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, gJ T F = etaJCellSq data hmesh p v_h T :=
        fun T ↦ by
          rw [etaJCellSq_eq, ← Finset.sum_attach (cellOrientedInteriorFacets hmesh T.1) (gJ T),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          have hFor := ((mem_cellOrientedInteriorFacets_iff hmesh).mp F.2).1
          dsimp only [gJ]; rw [dite_eq_left hFor]
      rw [hsplit_gJ]
      simp_rw [hcell_etaJ]
      calc ∑ T ∈ mesh.attach, etaJCellSq data hmesh p v_h T
          ≤ ∑ T ∈ mesh.attach, C_J * χ * M * ∑ T' ∈ cellFacePatch hmesh T,
              (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') :=
            Finset.sum_le_sum fun T _ ↦ hJ T
        _ = C_J * χ * M * ∑ T ∈ mesh.attach, ∑ T' ∈ cellFacePatch hmesh T,
              (cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T') := by
            rw [Finset.mul_sum]
        _ ≤ C_J * χ * M * (((d : ℝ) + 2) * ∑ T ∈ mesh.attach,
              (cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T)) := by
            have hpatch := sum_cellFacePatch_le hmesh _ fun T ↦
              add_nonneg (cellEnergyNormSq_nonneg data hmesh T err)
                (dataOscCellSq_nonneg data hmesh p T)
            rw [Nat.cast_add] at hpatch
            exact mul_le_mul_of_nonneg_left hpatch (by positivity)
        _ ≤ C_J * χ * M * (((d : ℝ) + 2) * E_tot) := by gcongr
        _ = _ := by ring
    have ha1_nn : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        0 ≤ alpha3Cell data F.1.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh F.2)).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1
              (v_h.cellGrad ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := fun F ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb1_nn : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        0 ≤ 2 * (alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (z_h.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
            (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] :=
      fun F ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have ha2_nn : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        0 ≤ alpha3Cell data (hmesh.interiorPartner F.1).1 ^ 2 / 2 *
          ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
                (orientedInteriorFacets_subset hmesh F.2)).1⟩ x) -
              data.cellK (hmesh.interiorPartner F.1).1
                (v_h.cellGrad ⟨(hmesh.interiorPartner F.1).1,
                  (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                    (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := fun F ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb2_nn : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        0 ≤ 2 * (alpha3Cell data (hmesh.interiorPartner F.1).1)⁻¹ ^ 2 *
          ∫ x in simplexFace F.1.1 F.1.2,
            (z_h.cellPoly ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ : Euc[d] → ℝ) x ^ 2
            ∂μHE[d - 1] :=
      fun F ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt (alpha3Cell data F.1.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
            (orientedInteriorFacets_subset hmesh F.2)).1⟩ x) -
          data.cellK (hmesh.interiorPartner F.1).1
            (v_h.cellGrad ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
          simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt (2 * (alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (z_h.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
          (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]))
    have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt (alpha3Cell data (hmesh.interiorPartner F.1).1 ^ 2 / 2 *
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh F.2)).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1
              (v_h.cellGrad ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt (2 * (alpha3Cell data (hmesh.interiorPartner F.1).1)⁻¹ ^ 2 *
        ∫ x in simplexFace F.1.1 F.1.2,
          (z_h.cellPoly ⟨(hmesh.interiorPartner F.1).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
              (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]))
    simp_rw [fun F ↦ Real.sq_sqrt (ha1_nn F), fun F ↦ Real.sq_sqrt (hb1_nn F)] at hcs1
    simp_rw [fun F ↦ Real.sq_sqrt (ha2_nn F), fun F ↦ Real.sq_sqrt (hb2_nn F)] at hcs2
    have hJ1_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          alpha3Cell data F.1.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
                (orientedInteriorFacets_subset hmesh F.2)).1⟩ x) -
              data.cellK (hmesh.interiorPartner F.1).1
                (v_h.cellGrad ⟨(hmesh.interiorPartner F.1).1,
                  (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                    (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] ≤
        ((d : ℝ) + 2) * C_J * χ * M * E_tot :=
      le_trans (Finset.sum_le_sum fun F _ ↦ le_add_of_nonneg_right (ha2_nn F)) hsum_J
    have hJ2_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          alpha3Cell data (hmesh.interiorPartner F.1).1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
                (orientedInteriorFacets_subset hmesh F.2)).1⟩ x) -
              data.cellK (hmesh.interiorPartner F.1).1
                (v_h.cellGrad ⟨(hmesh.interiorPartner F.1).1,
                  (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                    (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] ≤
        ((d : ℝ) + 2) * C_J * χ * M * E_tot :=
      le_trans (Finset.sum_le_sum fun F _ ↦ le_add_of_nonneg_left (ha1_nn F)) hsum_J
    have hz1_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          2 * (alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (z_h.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
        2 * (C_sc * χ * W_norm ^ 2) := by
      have hm : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
            2 * (alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
              (z_h.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
                (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] =
          2 * ∑ F ∈ (orientedInteriorFacets hmesh).attach,
            (alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
              (z_h.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
                (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x ^ 2
              ∂μHE[d - 1] := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ by ring
      rw [hm]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun F _ ↦
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
        hz3_faces) (by norm_num)
    have hz2_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          2 * (alpha3Cell data (hmesh.interiorPartner F.1).1)⁻¹ ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2,
              (z_h.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ : Euc[d] → ℝ) x ^ 2
              ∂μHE[d - 1] ≤
        2 * (C_sc * χ * W_norm ^ 2) := by
      have hm : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
            2 * (alpha3Cell data (hmesh.interiorPartner F.1).1)⁻¹ ^ 2 *
              ∫ x in simplexFace F.1.1 F.1.2,
                (z_h.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                  (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                    (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ : Euc[d] → ℝ) x ^ 2
                ∂μHE[d - 1] =
          2 * ∑ F ∈ (orientedInteriorFacets hmesh).attach,
            (alpha3Cell data (hmesh.interiorPartner F.1).1)⁻¹ ^ 2 *
              ∫ x in simplexFace F.1.1 F.1.2,
                (z_h.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                  (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                    (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ : Euc[d] → ℝ) x ^ 2
                ∂μHE[d - 1] := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ by ring
      rw [hm]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun F _ ↦
        le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
        hz3_faces) (by norm_num)
    have hcomb1 : Real.sqrt (((d : ℝ) + 2) * C_J * χ * M * E_tot) *
          Real.sqrt (2 * (C_sc * χ * W_norm ^ 2)) =
        Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) * χ * Real.sqrt M * Real.sqrt E_tot *
          W_norm := by
      have h1 : Real.sqrt (((d : ℝ) + 2) * C_J * χ * M * E_tot) =
          Real.sqrt (((d : ℝ) + 2) * C_J) * Real.sqrt χ * Real.sqrt M * Real.sqrt E_tot := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
      have h2 : Real.sqrt (2 * (C_sc * χ * W_norm ^ 2)) =
          Real.sqrt 2 * Real.sqrt C_sc * Real.sqrt χ * W_norm := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (dgEnergyNorm_nonneg _ _ _)]
        ring
      have hc : Real.sqrt (((d : ℝ) + 2) * C_J) * (Real.sqrt 2 * Real.sqrt C_sc) =
          Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hchi_sq : Real.sqrt χ * Real.sqrt χ = χ := Real.mul_self_sqrt hchi_nn
      rw [h1, h2]
      calc _ = (Real.sqrt (((d : ℝ) + 2) * C_J) * (Real.sqrt 2 * Real.sqrt C_sc)) *
            (Real.sqrt χ * Real.sqrt χ) * Real.sqrt M * Real.sqrt E_tot * W_norm := by ring
        _ = _ := by rw [hc, hchi_sq]
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun F _ ↦ hsplit F
      _ = _ := Finset.sum_add_distrib
      _ ≤ Real.sqrt (((d : ℝ) + 2) * C_J * χ * M * E_tot) *
            Real.sqrt (2 * (C_sc * χ * W_norm ^ 2)) +
          Real.sqrt (((d : ℝ) + 2) * C_J * χ * M * E_tot) *
            Real.sqrt (2 * (C_sc * χ * W_norm ^ 2)) :=
          add_le_add (hcs1.trans (mul_le_mul (Real.sqrt_le_sqrt hJ1_le)
              (Real.sqrt_le_sqrt hz1_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
            (hcs2.trans (mul_le_mul (Real.sqrt_le_sqrt hJ2_le)
              (Real.sqrt_le_sqrt hz2_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = _ := by rw [hcomb1]; ring
  have h_neu : |∑ F ∈ Γ_N.attach,
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1])| ≤
      Real.sqrt (C_N * C_sc) * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
    have hterm : ∀ F : {q // q ∈ Γ_N},
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        |∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1]|) ≤
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        Real.sqrt (alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (z_h.cellPoly T1 : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])) := fun F ↦ by
      let T1 : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
      have hr_lp : MemLp (fun x ↦ data.gN x - ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        (data.hgN F.1 F.2).sub (memLp_face_continuous (((data.cellK T1.1).continuous.comp
          (dg_grad_cont v_h T1)).inner continuous_const))
      have hz_lp : MemLp (z_h.cellPoly T1 : Euc[d] → ℝ) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous (dg_poly_cont z_h T1)
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hr_lp hz_lp
      rwa [sqrt_mul_pair (alpha3Cell_pos data T1.2)] at hcs
    have ha_nn : ∀ F : {q // q ∈ Γ_N}, 0 ≤ alpha3Cell data F.1.1 ^ 2 *
        ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v_h.cellGrad
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ x),
          simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1] := fun F ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb_nn : ∀ F : {q // q ∈ Γ_N}, 0 ≤ (alpha3Cell data F.1.1)⁻¹ ^ 2 *
        ∫ x in simplexFace F.1.1 F.1.2, (z_h.cellPoly ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x ^ 2
          ∂μHE[d - 1] := fun F ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum := Real.sum_mul_le_sqrt_mul_sqrt Γ_N.attach
      (fun F ↦ Real.sqrt (alpha3Cell data F.1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (data.gN x - ⟪data.cellK F.1.1 (v_h.cellGrad ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_neumann F.2)).1⟩ x), simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (z_h.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]))
    simp_rw [fun F ↦ Real.sq_sqrt (ha_nn F), fun F ↦ Real.sq_sqrt (hb_nn F)] at hsum
    have hN_sum : ∑ F ∈ Γ_N.attach, alpha3Cell data F.1.1 ^ 2 *
          ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v_h.cellGrad
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1] ≤
        C_N * χ * M * E_tot := by
      classical
      let gN_fn : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
        if hF : F.1 ∈ mesh then alpha3Cell data F.1 ^ 2 * ∫ x in simplexFace F.1 F.2,
          (data.gN x - ⟪data.cellK F.1 (v_h.cellGrad ⟨F.1, hF⟩ x),
            simplexOutwardNormal F.1 F.2⟫) ^ 2 ∂μHE[d - 1] else 0
      have hN_eq : ∑ F ∈ Γ_N.attach, alpha3Cell data F.1.1 ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v_h.cellGrad
              ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1] =
          ∑ T ∈ mesh.attach, etaNCellSq data hmesh hpart p v_h T := by
        have hL : (∑ F ∈ Γ_N.attach, alpha3Cell data F.1.1 ^ 2 *
              ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v_h.cellGrad
                ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ x),
                simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) = ∑ F ∈ Γ_N, gN_fn F := by
          rw [← Finset.sum_attach Γ_N gN_fn]
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          dsimp only [gN_fn]
          split_ifs with hF
          · rfl
          · exact absurd (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1 hF
        rw [hL, ← sum_cellSubset_eq hpart.subset_neumann, ← Finset.sum_attach mesh]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [etaNCellSq_eq, Finset.mul_sum]
        change ∑ q ∈ cellNeumannFacets Γ_N T.1, gN_fn q = _
        rw [← Finset.sum_attach (cellNeumannFacets Γ_N T.1)]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        have hFT : F.1.1 = T.1 := (mem_cellNeumannFacets_iff.mp F.2).2
        have hFm := (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_neumann (mem_cellNeumannFacets_iff.mp F.2).1)).1
        dsimp only [gN_fn]; rw [dite_eq_left hFm]; simp [hFT]
      rw [hN_eq]
      calc ∑ T ∈ mesh.attach, etaNCellSq data hmesh hpart p v_h T
          ≤ ∑ T ∈ mesh.attach, C_N * χ * M *
              (cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T) :=
            Finset.sum_le_sum fun T _ ↦ hN T
        _ = C_N * χ * M * ∑ T ∈ mesh.attach,
              (cellEnergyNormSq data hmesh T err + dataOscCellSq data hmesh p T) := by
            rw [Finset.mul_sum]
        _ ≤ C_N * χ * M * E_tot := mul_le_mul_of_nonneg_left hE_sum (by positivity)
    have hz_N : ∑ F ∈ Γ_N.attach, (alpha3Cell data F.1.1)⁻¹ ^ 2 *
          ∫ x in simplexFace F.1.1 F.1.2, (z_h.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
        C_sc * χ * W_norm ^ 2 := by
      classical
      let gz : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
        if hF : F.1 ∈ mesh then (alpha3Cell data F.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1 F.2,
          (z_h.cellPoly ⟨F.1, hF⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] else 0
      have hfib : (∑ F ∈ Γ_N.attach, (alpha3Cell data F.1.1)⁻¹ ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (z_h.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
              (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) =
          ∑ T ∈ mesh.attach, ∑ F ∈ Γ_N.filter (fun q ↦ q.1 = T.1),
            (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace T.1 F.2,
              (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] := by
        have hL : (∑ F ∈ Γ_N.attach, (alpha3Cell data F.1.1)⁻¹ ^ 2 *
              ∫ x in simplexFace F.1.1 F.1.2, (z_h.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
                (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) =
            ∑ F ∈ Γ_N, gz F := by
          rw [← Finset.sum_attach Γ_N gz]
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          dsimp only [gz]
          split_ifs with hF
          · rfl
          · exact absurd (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1 hF
        rw [hL, ← sum_cellSubset_eq hpart.subset_neumann, ← Finset.sum_attach mesh]
        refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr (by ext q; simp) fun F hF ↦ ?_
        have hFT : F.1 = T.1 := (mem_cellNeumannFacets_iff.mp hF).2
        have hFm := (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_neumann (mem_cellNeumannFacets_iff.mp hF).1)).1
        dsimp only [gz]; rw [dite_eq_left hFm]; simp [hFT]
      rw [hfib]
      calc ∑ T ∈ mesh.attach, ∑ F ∈ Γ_N.filter (fun q ↦ q.1 = T.1),
            (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace T.1 F.2,
              (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]
          ≤ ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), (alpha3Cell data T.1)⁻¹ ^ 2 *
              ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] :=
            Finset.sum_le_sum fun T _ ↦ cellSubset_face_sum_le
              (fun i ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) Γ_N T _
              fun F _ ↦ le_rfl
        _ = ∑ T ∈ mesh.attach, (alpha3Cell data T.1)⁻¹ ^ 2 *
              ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
                (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] :=
            Finset.sum_congr rfl fun T _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ C_sc * χ * W_norm ^ 2 := hz3_sum
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun F _ ↦ hterm F).trans
      hsum)).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt hN_sum) (Real.sqrt_le_sqrt hz_N)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (dgEnergyNorm_nonneg _ _ _)]
    have hc : Real.sqrt C_N * Real.sqrt C_sc = Real.sqrt (C_N * C_sc) :=
      (Real.sqrt_mul hCN_pos.le _).symm
    have hchi_sq : Real.sqrt χ * Real.sqrt χ = χ := Real.mul_self_sqrt hchi_nn
    calc _ = (Real.sqrt C_N * Real.sqrt C_sc) * (Real.sqrt χ * Real.sqrt χ) *
          Real.sqrt M * Real.sqrt E_tot * W_norm := by ring
      _ = _ := by rw [hc, hchi_sq]
  have hbr_zh : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫ ≤
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) := by
    refine le_trans ?_ (brokenEnergyNormSq_le_dgEnergyNormSq data hmesh hpart _)
    rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hv := value_brokenDGToBrokenH1_ae z_h T
    have hg := gradient_brokenDGToBrokenH1_ae z_h T
    have heq_int : ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x *
            TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x),
            TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x⟫ =
        ∫ x in interior T.1.closedInterior,
          data.μ * ((z_h.cellPoly T : Euc[d] → ℝ) x * (z_h.cellPoly T : Euc[d] → ℝ) x) +
            ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫ := by
      rw [← coe_simplexOpen T.1]
      refine integral_congr_ae ?_
      filter_upwards [hv, hg] with x h1 h2; rw [h1, h2]
    rw [heq_int]
    refine integral_mono_of_nonneg (.of_forall fun x ↦
        (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1) ?_ (.of_forall fun x ↦
        le_add_of_nonneg_left (mul_nonneg data.hμ.le (mul_self_nonneg _)))
    refine (integrableOn_closedInterior_continuous ((continuous_const.mul
      ((dg_poly_cont z_h T).mul (dg_poly_cont z_h T))).add
      (((data.cellK T.1).continuous.comp (dg_grad_cont z_h T)).inner
        (dg_grad_cont z_h T)))).mono_set interior_subset
  have hwt_zh := (hwt).trans ((mul_le_mul_of_nonneg_left (hbr_zh.trans hz_dg) hCwt_pos.le))
  have hpen_int : |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        dgJmp' hmesh F v_h x * (dgAvgK' data hmesh F z_h x -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F z_h x) ∂μHE[d - 1]| ≤
      (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
    have hsplit_f : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        |∫ x in simplexFace F.1.1 F.1.2, dgJmp' hmesh F v_h x *
            (dgAvgK' data hmesh F z_h x - γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgJmp' hmesh F z_h x) ∂μHE[d - 1]| ≤
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1]) +
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2,
                (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1]) := fun F ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      have hsig_pos := data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp hF).1
      have hdiam_pos := faceDiam_pos hd F.1
      have hsd_pos : 0 < Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) :=
        Real.sqrt_pos.mpr (div_pos hsig_pos hdiam_pos)
      have hj_ae : dgJmp' hmesh F v_h =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)]
          fun x ↦ -err.facetJump F.1 x := by
        filter_upwards [facetJump_w1pToBrokenH1_interior_ae hmesh u hF,
          facetJump_brokenDGToBrokenH1_ae v_h F,
          brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u)
            (brokenDGToBrokenH1 hmesh p v_h) F.1] with x h1 h2 hs
        dsimp only [err]; rw [hs, h1, h2]; simp only [Pi.zero_apply, zero_sub, neg_neg]
      have havg_cont : Continuous (dgAvgK' data hmesh F z_h) :=
        (continuous_const.mul (((data.cellK _).continuous.comp
          (dg_grad_cont z_h _)).inner continuous_const)).add
          (continuous_const.mul (((data.cellK _).continuous.comp
            (dg_grad_cont z_h _)).inner continuous_const))
      have hjv_lp : MemLp (dgJmp' hmesh F v_h) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous ((dg_poly_cont v_h _).sub (dg_poly_cont v_h _))
      have hjz_lp : MemLp (dgJmp' hmesh F z_h) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous ((dg_poly_cont z_h _).sub (dg_poly_cont z_h _))
      have ha_lp : MemLp (dgAvgK' data hmesh F z_h) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) := memLp_face_continuous havg_cont
      have hi1 : Integrable (fun x ↦ dgJmp' hmesh F v_h x * dgAvgK' data hmesh F z_h x)
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) := hjv_lp.integrable_mul ha_lp
      have hi2 : Integrable (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (dgJmp' hmesh F v_h x * dgJmp' hmesh F z_h x))
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        (hjv_lp.integrable_mul hjz_lp).const_mul (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1))
      have heq_sub : ∫ x in simplexFace F.1.1 F.1.2, dgJmp' hmesh F v_h x *
            (dgAvgK' data hmesh F z_h x - γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgJmp' hmesh F z_h x) ∂μHE[d - 1] =
          (∫ x in simplexFace F.1.1 F.1.2,
            dgJmp' hmesh F v_h x * dgAvgK' data hmesh F z_h x ∂μHE[d - 1]) -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              dgJmp' hmesh F v_h x * dgJmp' hmesh F z_h x ∂μHE[d - 1] := by
        rw [← integral_const_mul, ← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
      have hsq_eq : ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F v_h x) ^ 2 ∂μHE[d - 1] =
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] := by
        refine integral_congr_ae ?_
        filter_upwards [hj_ae] with x hx; rw [hx, neg_sq]
      have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt hjv_lp ha_lp
      rw [sqrt_mul_pair hsd_pos, hsq_eq, Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le, inv_pow,
        Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le, inv_div] at hcs1
      have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt hjv_lp hjz_lp
      rw [hsq_eq] at hcs2
      have h2_bound : |γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              dgJmp' hmesh F v_h x * dgJmp' hmesh F z_h x ∂μHE[d - 1]| ≤
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1]) := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hsig_pos hdiam_pos)]
        calc |γ₀| * (data.sigmaF hmesh F.1 / faceDiam F.1) * _
            ≤ |γ₀| * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                (Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
                  Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2
                    ∂μHE[d - 1])) := by gcongr
          _ = |γ₀| * (Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) *
                Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1])) *
                (Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) *
                  Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2
                    ∂μHE[d - 1])) := by
              have hs := Real.mul_self_sqrt (div_pos hsig_pos hdiam_pos).le
              calc |γ₀| * (data.sigmaF hmesh F.1 / faceDiam F.1) * _
                  = |γ₀| * (Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) *
                      Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1)) * _ := by rw [hs]
                _ = _ := by ring
          _ = _ := by
              rw [← Real.sqrt_mul (div_pos hsig_pos hdiam_pos).le,
                ← Real.sqrt_mul (div_pos hsig_pos hdiam_pos).le]
      rw [heq_sub]
      exact (abs_sub _ _).trans (add_le_add hcs1 h2_bound)
    have hcsA := Real.sum_mul_le_sqrt_mul_sqrt (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1]))
    have hcsB := Real.sum_mul_le_sqrt_mul_sqrt (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1]))
    have hsqA1 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1])) ^ 2 =
        ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
        (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hsqA2 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1])) ^ 2 =
        ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (mul_nonneg (div_nonneg (faceDiam_nonneg F.1)
        (data.sigmaF_pos hmesh
          (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    have hsqB2 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1])) ^ 2 =
        ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
        (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [hsqA1, hsqA2] at hcsA
    rw [hsqA1, hsqB2] at hcsB
    have hpe : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] ≤ E_tot := by
      refine le_trans ?_ (le_add_of_nonneg_right (by
        rw [dataOscSq_eq]; exact Finset.sum_nonneg fun T _ ↦ dataOscCellSq_nonneg data hmesh p T))
      rw [dgEnergyNormSq_def'', Finset.sum_attach (orientedInteriorFacets hmesh)
        (fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1])]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by
        rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
        exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
          (mul_nonneg data.hμ.le (mul_self_nonneg _)) ((mul_nonneg (data.hkMin_pos T.1 T.2).le
            (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1)))
        (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le (faceDiam_nonneg F))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    have hwa : ∑ F ∈ (orientedInteriorFacets hmesh).attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1] ≤
        C_wt * (C_sc * χ * W_norm ^ 2) := by
      have h_bdy_nn : 0 ≤ ∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1] :=
        Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (faceDiam_nonneg F.1)
          (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet F.2)).1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
      refine le_trans (le_add_of_nonneg_right h_bdy_nn) ?_
      simpa only [hW_sq] using hwt_zh
    have hpz : ∑ F ∈ (orientedInteriorFacets hmesh).attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1] ≤
        C_sc * χ * W_norm ^ 2 := by
      have heq_f : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1] =
            ∫ x in simplexFace F.1.1 F.1.2,
              ((brokenDGToBrokenH1 hmesh p z_h).facetJump F.1 x) ^ 2 ∂μHE[d - 1] := fun F ↦ by
        refine integral_congr_ae ?_
        filter_upwards [facetJump_brokenDGToBrokenH1_ae z_h F] with x hx
        rw [hx]
      simp_rw [heq_f]
      refine le_trans ?_ (hz_dg.trans_eq (by rw [hW_sq]))
      rw [dgEnergyNormSq_def'', Finset.sum_attach (orientedInteriorFacets hmesh)
        (fun F ↦ (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1])]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by
        rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
        exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
          (mul_nonneg data.hμ.le (mul_self_nonneg _)) ((mul_nonneg (data.hkMin_pos T.1 T.2).le
            (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1)))
        (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le (faceDiam_nonneg F))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    have hchi_le : Real.sqrt χ ≤ χ :=
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hchi_nn hchi_ge1)).trans_eq
        (Real.sqrt_mul_self hchi_nn)
    have hM_ge : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1
    have hW_nn : 0 ≤ W_norm := dgEnergyNorm_nonneg data hmesh _
    have hEtot_sqrt_nn : 0 ≤ Real.sqrt E_tot := Real.sqrt_nonneg _
    have hstep1 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1]) ≤
        Real.sqrt C_wt * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
      refine hcsA.trans ((mul_le_mul (Real.sqrt_le_sqrt hpe) (Real.sqrt_le_sqrt hwa)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
      rw [Real.sqrt_mul hCwt_pos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hW_nn]
      calc Real.sqrt E_tot * (Real.sqrt C_wt * (Real.sqrt C_sc * Real.sqrt χ * W_norm))
          = Real.sqrt C_wt * Real.sqrt C_sc * Real.sqrt χ * 1 * Real.sqrt E_tot * W_norm := by
            ring
        _ ≤ Real.sqrt C_wt * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
            gcongr
    have hstep2 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1]) ≤
        |γ₀| * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
      rw [show (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1])) =
          |γ₀| * ∑ F ∈ (orientedInteriorFacets hmesh).attach,
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F z_h x) ^ 2 ∂μHE[d - 1]) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (mul_le_mul_of_nonneg_left (hcsB.trans (mul_le_mul (Real.sqrt_le_sqrt hpe)
        (Real.sqrt_le_sqrt hpz) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (abs_nonneg _)).trans ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hW_nn]
      calc |γ₀| * (Real.sqrt E_tot * (Real.sqrt C_sc * Real.sqrt χ * W_norm))
          = |γ₀| * Real.sqrt C_sc * Real.sqrt χ * 1 * Real.sqrt E_tot * W_norm := by ring
        _ ≤ |γ₀| * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by gcongr
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun F _ ↦ hsplit_f F
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hstep1 hstep2
      _ = _ := by ring
  have hpen_dir : |∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (dgValD' hmesh hpart F v_h x - data.gD x) * (dgFluxD' data hmesh hpart F z_h x -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgValD' hmesh hpart F z_h x) ∂μHE[d - 1]| ≤
      (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
    have hsplit_f : ∀ F : {q // q ∈ Γ_D},
        |∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F v_h x - data.gD x) *
            (dgFluxD' data hmesh hpart F z_h x - γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgValD' hmesh hpart F z_h x) ∂μHE[d - 1]| ≤
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1]) +
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2,
                (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1]) := fun F ↦ by
      have hFb := hpart.subset_dirichlet F.2
      have hnot : F.1 ∉ interiorMeshFacets Ω mesh := fun hi ↦
        (mem_interiorMeshFacets_iff.mp hi).2 (mem_boundaryMeshFacets_iff.mp hFb).2
      have hsig_pos := data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp hFb).1
      have hdiam_pos := faceDiam_pos hd F.1
      have hsd_pos : 0 < Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) :=
        Real.sqrt_pos.mpr (div_pos hsig_pos hdiam_pos)
      have hj_u : (w1pToBrokenH1 hmesh u).facetJump F.1 =ᵐ[
          (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)] data.gD := by
        filter_upwards [hu.1 F] with x hx
        rw [facetJump_boundary _ hnot hFb]; exact hx
      have hj_v : (brokenDGToBrokenH1 hmesh p v_h).facetJump F.1 =ᵐ[
          (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)] dgValD' hmesh hpart F v_h := by
        filter_upwards [facetTrace_brokenDGToBrokenH1_ae v_h
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.1.2] with x hx
        rw [facetJump_boundary _ hnot hFb]; exact hx
      have hjs := brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u)
        (brokenDGToBrokenH1 hmesh p v_h) F.1
      have hj_ae : (fun x ↦ dgValD' hmesh hpart F v_h x - data.gD x) =ᵐ[
          (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)] fun x ↦ -err.facetJump F.1 x := by
        filter_upwards [hj_u, hj_v, hjs] with x h1 h2 hs
        dsimp only [err]; rw [hs, h1, h2]; ring
      have hfl_cont : Continuous (dgFluxD' data hmesh hpart F z_h) :=
        ((data.cellK _).continuous.comp (dg_grad_cont z_h _)).inner continuous_const
      have hvd_lp : MemLp (fun x ↦ dgValD' hmesh hpart F v_h x - data.gD x) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        (memLp_face_continuous (dg_poly_cont v_h _)).sub (data.hgD F.1 F.2)
      have hvz_lp : MemLp (dgValD' hmesh hpart F z_h) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        memLp_face_continuous (dg_poly_cont z_h _)
      have ha_lp : MemLp (dgFluxD' data hmesh hpart F z_h) 2
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) := memLp_face_continuous hfl_cont
      have hi1 : Integrable (fun x ↦ (dgValD' hmesh hpart F v_h x - data.gD x) *
            dgFluxD' data hmesh hpart F z_h x)
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) := hvd_lp.integrable_mul ha_lp
      have hi2 : Integrable (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ((dgValD' hmesh hpart F v_h x - data.gD x) * dgValD' hmesh hpart F z_h x))
          ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        (hvd_lp.integrable_mul hvz_lp).const_mul (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1))
      have heq_sub : ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F v_h x - data.gD x) *
            (dgFluxD' data hmesh hpart F z_h x - γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgValD' hmesh hpart F z_h x) ∂μHE[d - 1] =
          (∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F v_h x - data.gD x) *
            dgFluxD' data hmesh hpart F z_h x ∂μHE[d - 1]) -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F v_h x - data.gD x) *
              dgValD' hmesh hpart F z_h x ∂μHE[d - 1] := by
        rw [← integral_const_mul, ← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
      have hsq_eq : ∫ x in simplexFace F.1.1 F.1.2,
            (dgValD' hmesh hpart F v_h x - data.gD x) ^ 2 ∂μHE[d - 1] =
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] := by
        refine integral_congr_ae ?_
        filter_upwards [hj_ae] with x hx; rw [hx, neg_sq]
      have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt hvd_lp ha_lp
      rw [sqrt_mul_pair hsd_pos, hsq_eq, Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le, inv_pow,
        Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le, inv_div] at hcs1
      have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt hvd_lp hvz_lp
      rw [hsq_eq] at hcs2
      have h2_bound : |γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F v_h x - data.gD x) *
              dgValD' hmesh hpart F z_h x ∂μHE[d - 1]| ≤
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1]) := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hsig_pos hdiam_pos)]
        calc |γ₀| * (data.sigmaF hmesh F.1 / faceDiam F.1) * _
            ≤ |γ₀| * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                (Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
                  Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2
                    ∂μHE[d - 1])) := by gcongr
          _ = |γ₀| * (Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) *
                Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1])) *
                (Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) *
                  Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2
                    ∂μHE[d - 1])) := by
              have hs := Real.mul_self_sqrt (div_pos hsig_pos hdiam_pos).le
              calc |γ₀| * (data.sigmaF hmesh F.1 / faceDiam F.1) * _
                  = |γ₀| * (Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) *
                      Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1)) * _ := by rw [hs]
                _ = _ := by ring
          _ = _ := by
              rw [← Real.sqrt_mul (div_pos hsig_pos hdiam_pos).le,
                ← Real.sqrt_mul (div_pos hsig_pos hdiam_pos).le]
      rw [heq_sub]
      exact (abs_sub _ _).trans (add_le_add hcs1 h2_bound)
    have hcsA := Real.sum_mul_le_sqrt_mul_sqrt Γ_D.attach
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1]))
    have hcsB := Real.sum_mul_le_sqrt_mul_sqrt Γ_D.attach
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1]))
    have hsqA1 : ∑ F ∈ Γ_D.attach, (Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1])) ^ 2 =
        ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
        (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hsqA2 : ∑ F ∈ Γ_D.attach, (Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1])) ^ 2 =
        ∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (mul_nonneg (div_nonneg (faceDiam_nonneg F.1)
        (data.sigmaF_pos hmesh
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    have hsqB2 : ∑ F ∈ Γ_D.attach, (Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1])) ^ 2 =
        ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
        (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [hsqA1, hsqA2] at hcsA
    rw [hsqA1, hsqB2] at hcsB
    have hpe : ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] ≤ E_tot := by
      refine le_trans ?_ (le_add_of_nonneg_right (by
        rw [dataOscSq_eq]; exact Finset.sum_nonneg fun T _ ↦ dataOscCellSq_nonneg data hmesh p T))
      rw [dgEnergyNormSq_def'', Finset.sum_attach Γ_D (fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1])]
      exact le_add_of_nonneg_left (add_nonneg (by
        rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
        exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
          (mul_nonneg data.hμ.le (mul_self_nonneg _)) ((mul_nonneg (data.hkMin_pos T.1 T.2).le
            (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1))
        (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
          (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1).le
          (faceDiam_nonneg F)) (integral_nonneg fun _ ↦ sq_nonneg _)))
    have hwa : ∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1] ≤
        C_wt * (C_sc * χ * W_norm ^ 2) := by
      have h_int_nn : 0 ≤ ∑ F ∈ (orientedInteriorFacets hmesh).attach,
            (faceDiam F.1 / data.sigmaF hmesh F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1] :=
        Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (faceDiam_nonneg F.1)
          (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
            (orientedInteriorFacets_subset hmesh F.2)).1).le)
          (integral_nonneg fun _ ↦ sq_nonneg _)
      refine le_trans (le_add_of_nonneg_left h_int_nn) ?_
      simpa only [hW_sq] using hwt_zh
    have hpz : ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1] ≤
        C_sc * χ * W_norm ^ 2 := by
      have heq_f : ∀ F : {q // q ∈ Γ_D},
          ∫ x in simplexFace F.1.1 F.1.2, (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1] =
            ∫ x in simplexFace F.1.1 F.1.2,
              ((brokenDGToBrokenH1 hmesh p z_h).facetJump F.1 x) ^ 2 ∂μHE[d - 1] := fun F ↦ by
        have hFb := hpart.subset_dirichlet F.2
        have hnot : F.1 ∉ interiorMeshFacets Ω mesh := fun hi ↦
          (mem_interiorMeshFacets_iff.mp hi).2 (mem_boundaryMeshFacets_iff.mp hFb).2
        refine integral_congr_ae ?_
        filter_upwards [facetTrace_brokenDGToBrokenH1_ae z_h
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.1.2] with x hx
        rw [facetJump_boundary _ hnot hFb, hx]; rfl
      simp_rw [heq_f]
      refine le_trans ?_ (hz_dg.trans_eq (by rw [hW_sq]))
      rw [dgEnergyNormSq_def'', Finset.sum_attach Γ_D (fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1])]
      exact le_add_of_nonneg_left (add_nonneg (by
        rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
        exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
          (mul_nonneg data.hμ.le (mul_self_nonneg _)) ((mul_nonneg (data.hkMin_pos T.1 T.2).le
            (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1))
        (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
          (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1).le
          (faceDiam_nonneg F)) (integral_nonneg fun _ ↦ sq_nonneg _)))
    have hchi_le : Real.sqrt χ ≤ χ :=
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hchi_nn hchi_ge1)).trans_eq
        (Real.sqrt_mul_self hchi_nn)
    have hM_ge : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1
    have hW_nn : 0 ≤ W_norm := dgEnergyNorm_nonneg data hmesh _
    have hEtot_sqrt_nn : 0 ≤ Real.sqrt E_tot := Real.sqrt_nonneg _
    have hstep1 : ∑ F ∈ Γ_D.attach,
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1]) ≤
        Real.sqrt C_wt * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
      refine hcsA.trans ((mul_le_mul (Real.sqrt_le_sqrt hpe) (Real.sqrt_le_sqrt hwa)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
      rw [Real.sqrt_mul hCwt_pos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hW_nn]
      calc Real.sqrt E_tot * (Real.sqrt C_wt * (Real.sqrt C_sc * Real.sqrt χ * W_norm))
          = Real.sqrt C_wt * Real.sqrt C_sc * Real.sqrt χ * 1 * Real.sqrt E_tot * W_norm := by
            ring
        _ ≤ Real.sqrt C_wt * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
            gcongr
    have hstep2 : ∑ F ∈ Γ_D.attach,
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2,
                (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1]) ≤
        |γ₀| * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by
      rw [show (∑ F ∈ Γ_D.attach,
          |γ₀| * Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2,
                (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1])) =
          |γ₀| * ∑ F ∈ Γ_D.attach,
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2,
                (dgValD' hmesh hpart F z_h x) ^ 2 ∂μHE[d - 1]) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (mul_le_mul_of_nonneg_left (hcsB.trans (mul_le_mul (Real.sqrt_le_sqrt hpe)
        (Real.sqrt_le_sqrt hpz) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (abs_nonneg _)).trans ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hW_nn]
      calc |γ₀| * (Real.sqrt E_tot * (Real.sqrt C_sc * Real.sqrt χ * W_norm))
          = |γ₀| * Real.sqrt C_sc * Real.sqrt χ * 1 * Real.sqrt E_tot * W_norm := by ring
        _ ≤ |γ₀| * Real.sqrt C_sc * χ * Real.sqrt M * Real.sqrt E_tot * W_norm := by gcongr
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun F _ ↦ hsplit_f F
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hstep1 hstep2
      _ = _ := by ring
  rw [dgLinearForm_sub_dgBilinear_broken data hmesh hpart γ₀ v_h z_h]
  have habs5 : ∀ A B C D E : ℝ, |A - B + C + D + E| ≤ |A| + |B| + |C| + |D| + |E| :=
    fun A B C D E ↦ by
      calc |A - B + C + D + E| ≤ |A - B + C + D| + |E| := abs_add_le _ _
        _ ≤ |A - B + C| + |D| + |E| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |A - B| + |C| + |D| + |E| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ |A| + |B| + |C| + |D| + |E| :=
            add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
  calc _ ≤ _ := habs5 _ _ _ _ _
    _ ≤ _ := by
        refine (add_le_add (add_le_add (add_le_add (add_le_add h_vol h_flux) h_neu)
          hpen_int) hpen_dir).trans_eq ?_
        dsimp only [χ, M, E_tot, W_norm]; ring

end BestApproxMain

end Papers.arxiv_2611_13588
