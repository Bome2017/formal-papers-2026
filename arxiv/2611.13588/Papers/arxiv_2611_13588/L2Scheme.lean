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

public import Papers.arxiv_2611_13588.Aposteriori
public import Papers.arxiv_2611_13588.Defs
public import Papers.arxiv_2611_13588.L2PredictionBound

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
import Papers.arxiv_2611_13588.AposterioriDualBounds
import Papers.arxiv_2611_13588.AprioriBilinear
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# A Priori and A Posteriori Analysis of the $L^2$-Correction Scheme

Formalizes Section 5 of the source paper under standard Lean axioms:
1. **Discrete $H^1$/trace inverse inequality** (`brokenDG_grad_jump_le_inv_l2`).
2. **Theorem 2 (`thm_apriori_l2`) and Corollary (`cor_apriori_l2`)**: optimal a priori $L^2$
   convergence `\eqref{eq_error_L2_cor_L2}` (and `O(h^{p+1})`), and dG-energy convergence
   `\eqref{eq_error_L2_cor_H1}` (and `O(h^p)` on quasi-uniform meshes) for the $L^2$-correction
   solution `\mathfrak{u}_h`.
3. **Theorem 3 (`thm_aposteriori_l2`)**: global reliability, global efficiency, correction-norm
   efficiency, and patchwise local efficiency of `\eta_{L^2}^2 = \eta_0^2 + ‖\mathfrak{u}_h -
   \bar{u}_h‖_{dG}^2` (plus the arbitrary-correction remark `cor_other_correction`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Discrete Gradient and Jump Inverse Inequality -/

private lemma brokenDG_grad_jump_le_inv_l2 (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C_inv > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q)
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))},
        IsBoundaryFacetPartition Ω mesh Γ_D Γ_N →
        ∀ (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w : BrokenDGSpace hmesh p),
        let wb := brokenDGToBrokenH1 hmesh p w
        (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) +
          (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) +
          (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) ≤
          C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 := by
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_simplicial_poly_fderiv_l2_inverse (d := d) p σ
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_dg_discrete_trace_inverse d p hd σ
  let C_inv : ℝ := C_f ^ 2 + 2 * ((d : ℝ) + 1) * (2 * σ) ^ 2 * C_tr + 1
  refine ⟨C_inv, by positivity, fun {Ω mesh Q} hmesh {Γ_D Γ_N} hpart data w ↦ ?_⟩
  classical
  let wb := brokenDGToBrokenH1 hmesh p w
  have hnorm_sq : ‖w‖ ^ 2 =
      ∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, BrokenDGSpace.inner_def]
    refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun x ↦ by ring)
  have hk_grad_part : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
          TauCeti.W1p.gradient (wb.cell T) x⟫ ≤
      C_f ^ 2 * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 := by
    rw [hnorm_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun T _ ↦ ?_
    have hinv_T := hCf T.1 (hmesh.isShapeRegularSimplex T.2) (w.cellPoly T).2
    have hinv_sq :
        ∫ x in T.1.closedInterior, ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ ^ 2 ≤
        C_f ^ 2 * (cellDiam T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hinv_T 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    have hdiam_inv : (cellDiam T.1)⁻¹ ^ 2 ≤ (minCellDiam mesh)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (diam_closedInterior_pos T.1).le)
        (inv_anti₀ (minCellDiam_pos mesh) (minCellDiam_le T.2)) 2
    have hl2_nn : 0 ≤ ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hk_le : ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
            TauCeti.W1p.gradient (wb.cell T) x⟫ ≤
        data.kMaxCell T.1 * ∫ x in T.1.closedInterior,
          ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ ^ 2 := by
      rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1,
        ← integral_const_mul]
      have hint_l : IntegrableOn (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
            TauCeti.W1p.gradient (wb.cell T) x⟫) (simplexOpen T.1 : Set Euc[d]) volume :=
        (L2.integrable_inner (lpCompCLM (data.cellK T.1)
          (TauCeti.W1p.gradient (wb.cell T))) (TauCeti.W1p.gradient (wb.cell T))).congr (by
            filter_upwards [lpCompCLM_coeFn (data.cellK T.1)
              (TauCeti.W1p.gradient (wb.cell T))] with x hx; rw [hx])
      have hint_r : IntegrableOn (fun x ↦ data.kMaxCell T.1 *
            ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ ^ 2)
          (simplexOpen T.1 : Set Euc[d]) volume := by
        have hcont : Continuous (fun x ↦ data.kMaxCell T.1 *
            ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ ^ 2) :=
          continuous_const.mul ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (w.cellPoly T).2).2.norm.pow 2)
        exact (integrableOn_closedInterior_continuous hcont).mono_set
          (by rw [coe_simplexOpen]; exact interior_subset)
      have hpt : (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
            TauCeti.W1p.gradient (wb.cell T) x⟫) ≤ᵐ[volume.restrict (simplexOpen T.1)]
          fun x ↦ data.kMaxCell T.1 * ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ ^ 2 := by
        filter_upwards [gradient_brokenDGToBrokenH1_ae w T] with x hxg
        rw [hxg]
        have h1 := (data.hk_bounds T.1 T.2 (w.cellGrad T x)).2
        have hn : ‖w.cellGrad T x‖ = ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ := by
          change ‖gradient (w.cellPoly T : Euc[d] → ℝ) x‖ = _
          exact TauCeti.norm_gradient_eq_norm_fderiv _ _
        rwa [hn] at h1
      exact integral_mono_ae hint_l hint_r hpt
    calc ∫ x in interior T.1.closedInterior, _
        ≤ data.kMaxCell T.1 * ∫ x in T.1.closedInterior,
            ‖fderiv ℝ (w.cellPoly T : Euc[d] → ℝ) x‖ ^ 2 := hk_le
      _ ≤ data.kMax hmesh * (C_f ^ 2 * (minCellDiam mesh)⁻¹ ^ 2 *
            ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2) :=
          mul_le_mul (data.cell_le_kMax hmesh T.2)
            (hinv_sq.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiam_inv (sq_nonneg _)) hl2_nn))
            (integral_nonneg fun _ ↦ sq_nonneg _)
            ((data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh))
      _ = C_f ^ 2 * (data.kMax hmesh / minCellDiam mesh ^ 2) *
            ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 := by
          rw [inv_pow, div_eq_mul_inv]; ring
  let ψ : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then
      (2 * σ) ^ 2 * C_tr * (data.kMax hmesh / minCellDiam mesh ^ 2) *
        ∫ x in F.1.closedInterior, ((w.cellPoly ⟨F.1, hT⟩ : Euc[d] → ℝ) x) ^ 2
    else 0
  have hψ_nn : ∀ F, 0 ≤ ψ F := fun F ↦ by
    by_cases hT : F.1 ∈ mesh
    · simp only [ψ, dite_eq_left hT]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCtr_pos.le)
        (div_nonneg ((data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh)) (sq_nonneg _)))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    · simp only [ψ, dite_eq_right hT, le_rfl]
  have hface_tr : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)),
      (data.sigmaF hmesh (T.1, i) / faceDiam (T.1, i)) *
        ∫ x in simplexFace T.1 i, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] ≤
      ψ (T.1, i) := fun T i ↦ by
    have htr := (hCtr hmesh w T).1 i
    have hsig : data.sigmaF hmesh (T.1, i) ≤ data.kMax hmesh :=
      (data.sigmaF_le_kMaxCell hmesh T.2).trans (data.cell_le_kMax hmesh T.2)
    have hfd_pos := faceDiam_pos hd (T.1, i)
    have hint_nn : 0 ≤ ∫ x in simplexFace T.1 i,
        ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdiam_f : (faceDiam (T.1, i))⁻¹ ≤ 2 * σ * (cellDiam T.1)⁻¹ := by
      have hcd := cellDiam_le_mul_faceDiam hd (hmesh.isShapeRegularSimplex T.2) i
      rw [inv_le_iff_one_le_mul₀ hfd_pos]
      calc 1 = cellDiam T.1 * (cellDiam T.1)⁻¹ :=
              (mul_inv_cancel₀ (diam_closedInterior_pos T.1).ne').symm
        _ ≤ (2 * σ * faceDiam (T.1, i)) * (cellDiam T.1)⁻¹ :=
              mul_le_mul_of_nonneg_right hcd (inv_nonneg.mpr (diam_closedInterior_pos T.1).le)
        _ = (2 * σ * (cellDiam T.1)⁻¹) * faceDiam (T.1, i) := by ring
    have hdiam_min : (cellDiam T.1)⁻¹ ≤ (minCellDiam mesh)⁻¹ :=
      inv_anti₀ (minCellDiam_pos mesh) (minCellDiam_le T.2)
    have hinv_f : (faceDiam (T.1, i))⁻¹ ^ 2 ≤ (2 * σ) ^ 2 * (minCellDiam mesh)⁻¹ ^ 2 := by
      have h2σ : 0 ≤ 2 * σ :=
        by linarith [two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex T.2)]
      have h1 : (faceDiam (T.1, i))⁻¹ ≤ 2 * σ * (minCellDiam mesh)⁻¹ :=
        hdiam_f.trans (mul_le_mul_of_nonneg_left hdiam_min h2σ)
      exact (pow_le_pow_left₀ (inv_nonneg.mpr hfd_pos.le) h1 2).trans_eq (by ring)
    have hk_nn : 0 ≤ data.kMax hmesh :=
      (data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh)
    calc (data.sigmaF hmesh (T.1, i) / faceDiam (T.1, i)) *
          ∫ x in simplexFace T.1 i, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]
        ≤ (data.kMax hmesh * (faceDiam (T.1, i))⁻¹) *
            (C_tr * (faceDiam (T.1, i))⁻¹ *
              ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsig (inv_nonneg.mpr hfd_pos.le))
            htr hint_nn (mul_nonneg hk_nn (inv_nonneg.mpr hfd_pos.le))
      _ = data.kMax hmesh * C_tr * (faceDiam (T.1, i))⁻¹ ^ 2 *
            ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 := by ring
      _ ≤ data.kMax hmesh * C_tr * ((2 * σ) ^ 2 * (minCellDiam mesh)⁻¹ ^ 2) *
            ∫ x in T.1.closedInterior, ((w.cellPoly T : Euc[d] → ℝ) x) ^ 2 := by gcongr
      _ = ψ (T.1, i) := by
          simp only [ψ, dite_eq_left T.2, inv_pow, div_eq_mul_inv]; ring
  have hint_le : (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) ≤
      2 * ∑ F ∈ orientedInteriorFacets hmesh, (ψ F + ψ (hmesh.interiorPartner F)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F hF_or ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh hF_or
    let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hjmp : wb.facetJump F =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
        fun x ↦ (w.cellPoly T1 : Euc[d] → ℝ) x - (w.cellPoly T2 : Euc[d] → ℝ) x := by
      have h1 := facetTrace_brokenDGToBrokenH1_ae w T1 F.2
      have h2 := facetTrace_brokenDGToBrokenH1_ae w T2 (hmesh.interiorPartner F).2
      rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      rw [facetJump_def', dite_eq_left hF, hx1, hx2]
    have hint_sq : ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
        2 * (∫ x in simplexFace F.1 F.2, ((w.cellPoly T1 : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] +
          ∫ x in simplexFace F.1 F.2,
            ((w.cellPoly T2 : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]) := by
      have hm1 : IntegrableOn (fun x ↦ ((w.cellPoly T1 : Euc[d] → ℝ) x) ^ 2)
          (simplexFace F.1 F.2) μHE[d - 1] :=
        integrableOn_face_continuous ((dg_poly_cont w T1).pow 2)
      have hm2 : IntegrableOn (fun x ↦ ((w.cellPoly T2 : Euc[d] → ℝ) x) ^ 2)
          (simplexFace F.1 F.2) μHE[d - 1] := by
        rw [(hmesh.interiorPartner_spec hF).2.1]
        exact integrableOn_face_continuous ((dg_poly_cont w T2).pow 2)
      rw [integral_congr_ae (hjmp.mono fun x hx ↦ congrArg (· ^ 2) hx), ← integral_add hm1 hm2,
        ← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_face_continuous
          (((dg_poly_cont w T1).sub (dg_poly_cont w T2)).pow 2) (T := F.1) (i := F.2))
        ((hm1.add hm2).const_mul 2) (isClosed_simplexFace F.1 F.2).measurableSet fun x _ ↦ ?_
      nlinarith
        [sq_nonneg ((w.cellPoly T1 : Euc[d] → ℝ) x + (w.cellPoly T2 : Euc[d] → ℝ) x)]
    have hsig_eq : data.sigmaF hmesh F = data.sigmaF hmesh (hmesh.interiorPartner F) :=
      (data.sigmaF_partner hmesh hF).symm
    have hfd_eq : faceDiam F = faceDiam (hmesh.interiorPartner F) :=
      (faceDiam_partner hmesh hF).symm
    have hw_nn : 0 ≤ data.sigmaF hmesh F / faceDiam F :=
      div_nonneg (data.sigmaF_pos hmesh T1.2).le (faceDiam_pos hd F).le
    calc (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]
        ≤ 2 * ((data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, ((w.cellPoly T1 : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] +
            (data.sigmaF hmesh (hmesh.interiorPartner F) /
              faceDiam (hmesh.interiorPartner F)) *
              ∫ x in simplexFace (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2,
                ((w.cellPoly T2 : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1]) := by
          rw [← hsig_eq, ← hfd_eq, ← (hmesh.interiorPartner_spec hF).2.1]
          exact (mul_le_mul_of_nonneg_left hint_sq hw_nn).trans_eq (by ring)
      _ ≤ 2 * (ψ F + ψ (hmesh.interiorPartner F)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hface_tr T1 F.2)
            (hface_tr T2 (hmesh.interiorPartner F).2)) (by norm_num)
  have hdir_le : (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) ≤
      2 * ∑ F ∈ Γ_D, ψ F := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F hF_D ↦ ?_
    have hFb := hpart.subset_dirichlet hF_D
    have hni : F ∉ interiorMeshFacets Ω mesh := fun hI ↦
      (mem_interiorMeshFacets_iff.mp hI).2 (mem_boundaryMeshFacets_iff.mp hFb).2
    let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩
    have htr_ae : wb.facetJump F =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
        fun x ↦ (w.cellPoly T1 : Euc[d] → ℝ) x := by
      filter_upwards [facetTrace_brokenDGToBrokenH1_ae w T1 F.2] with x hx
      rw [facetJump_def', dite_eq_right hni, dite_eq_left hFb, hx]
    rw [integral_congr_ae (htr_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)]
    have h1 := hface_tr T1 F.2
    have hψ_nonneg := hψ_nn F
    linarith
  have hsp := sum_interior_partner_add_dirichlet_face_le hmesh hpart ψ hψ_nn
  have hmesh_eq : ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), ψ (T.1, i) =
      ((d : ℝ) + 1) * (2 * σ) ^ 2 * C_tr *
        (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 := by
    rw [hnorm_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [ψ, dite_eq_left T.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hjump_part :
      (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) +
        (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) ≤
      2 * ((d : ℝ) + 1) * (2 * σ) ^ 2 * C_tr *
        (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 := by
    calc (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1]) +
          (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (wb.facetJump F x) ^ 2 ∂μHE[d - 1])
        ≤ 2 * ∑ F ∈ orientedInteriorFacets hmesh, (ψ F + ψ (hmesh.interiorPartner F)) +
            2 * ∑ F ∈ Γ_D, ψ F := add_le_add hint_le hdir_le
      _ = 2 * ((∑ F ∈ orientedInteriorFacets hmesh, (ψ F + ψ (hmesh.interiorPartner F))) +
            ∑ F ∈ Γ_D, ψ F) := by ring
      _ ≤ 2 * ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), ψ (T.1, i) :=
            mul_le_mul_of_nonneg_left hsp (by norm_num)
      _ = 2 * (((d : ℝ) + 1) * (2 * σ) ^ 2 * C_tr *
            (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2) :=
            congrArg (2 * ·) hmesh_eq
      _ = _ := by ring
  have hrem_nn : 0 ≤ 1 * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (div_nonneg
      ((data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh)) (sq_nonneg _))) (sq_nonneg _)
  calc _ ≤ C_f ^ 2 * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 +
          2 * ((d : ℝ) + 1) * (2 * σ) ^ 2 * C_tr *
            (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖w‖ ^ 2 := by
          linarith [hk_grad_part, hjump_part]
    _ ≤ _ := by dsimp only [C_inv]; linarith

/-! ### 2. Theorem 2 (`thm_apriori_l2`) and Corollary (`cor_apriori_l2`) -/

section MainAprioriL2

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

private lemma l2_brokenDG_sub_norm_sq {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (w v : BrokenDGSpace hmesh p) :
    ∫ x in Ω, (w x - v x) ^ 2 = ‖w - v‖ ^ 2 := by
  have hint : IntegrableOn (fun x ↦ (w x - v x) ^ 2) Ω volume :=
    ((brokenDG_memLp w).sub (brokenDG_memLp v)).integrable_sq
  rw [hmesh.setIntegral_eq_sum_closedInterior hint, ← Finset.sum_attach,
    ← real_inner_self_eq_norm_sq, BrokenDGSpace.inner_def]
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
  filter_upwards [w.ae_eq_cellPoly T, v.ae_eq_cellPoly T] with x hxw hxv
  rw [hxw, hxv, BrokenDGSpace.sub_cellPoly, Submodule.coe_sub, Pi.sub_apply]
  ring

private lemma l2_integral_sub_sq_le_broken {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (v w : BrokenDGSpace hmesh p) :
    ∫ x in Ω, (TauCeti.W1p.value u x - v x) ^ 2 ≤
      2 * (∫ x in Ω, (TauCeti.W1p.value u x - w x) ^ 2) +
        2 * ‖w - v‖ ^ 2 := by
  have hint1 : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x - v x) ^ 2) Ω volume :=
    ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp v)).integrable_sq
  have ha := ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp w)).integrable_sq.const_mul 2
  change Integrable (fun x ↦ 2 * (TauCeti.W1p.value u x - w x) ^ 2) (volume.restrict Ω) at ha
  have hb := ((brokenDG_memLp w).sub (brokenDG_memLp v)).integrable_sq.const_mul 2
  change Integrable (fun x ↦ 2 * (w x - v x) ^ 2) (volume.restrict Ω) at hb
  have hle : ∫ x in Ω, (TauCeti.W1p.value u x - v x) ^ 2 ≤
      ∫ x in Ω, (2 * (TauCeti.W1p.value u x - w x) ^ 2 + 2 * (w x - v x) ^ 2) :=
    setIntegral_mono_on hint1 (ha.add hb) hmesh.isOpen.measurableSet fun x _ ↦ by
      nlinarith [sq_nonneg ((TauCeti.W1p.value u x - w x) - (w x - v x))]
  rw [integral_add ha hb, integral_const_mul, integral_const_mul,
    l2_brokenDG_sub_norm_sq w v] at hle
  exact hle

private lemma l2_brokenDG_norm_sub_sq_le {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (w v : BrokenDGSpace hmesh p) :
    ‖w - v‖ ^ 2 ≤
      2 * (∫ x in Ω, (TauCeti.W1p.value u x - w x) ^ 2) +
        2 * ∫ x in Ω, (TauCeti.W1p.value u x - v x) ^ 2 := by
  rw [← l2_brokenDG_sub_norm_sq w v]
  have hint1 : IntegrableOn (fun x ↦ (w x - v x) ^ 2) Ω volume :=
    ((brokenDG_memLp w).sub (brokenDG_memLp v)).integrable_sq
  have ha := ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp w)).integrable_sq.const_mul 2
  have hb := ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp v)).integrable_sq.const_mul 2
  change Integrable (fun x ↦ 2 * (TauCeti.W1p.value u x - w x) ^ 2) (volume.restrict Ω) at ha
  change Integrable (fun x ↦ 2 * (TauCeti.W1p.value u x - v x) ^ 2) (volume.restrict Ω) at hb
  have hle : ∫ x in Ω, (w x - v x) ^ 2 ≤
      ∫ x in Ω, (2 * (TauCeti.W1p.value u x - w x) ^ 2 +
        2 * (TauCeti.W1p.value u x - v x) ^ 2) :=
    setIntegral_mono_on hint1 (ha.add hb) hmesh.isOpen.measurableSet fun x _ ↦ by
      nlinarith [sq_nonneg ((TauCeti.W1p.value u x - w x) + (TauCeti.W1p.value u x - v x))]
  rwa [integral_add ha hb, integral_const_mul, integral_const_mul] at hle

private lemma mu_l2_le_dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (w : BrokenDGSpace hmesh p) :
    data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - w x) ^ 2 ≤
      dgEnergyNormSq data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p w) := by
  let e := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p w
  have hint_dom : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x - w x) ^ 2) Ω volume :=
    ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp w)).integrable_sq
  have heq : data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - w x) ^ 2 =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e.cell T) x * TauCeti.W1p.value (e.cell T) x) := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom, ← Finset.sum_attach, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
      ← coe_simplexOpen T.1,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
    have h2 := value_brokenDGToBrokenH1_ae w T
    have h3 := ae_mono (Measure.restrict_mono interior_subset le_rfl) (w.ae_eq_cellPoly T)
    rw [← coe_simplexOpen T.1] at h3
    have hcell : e.cell T = (w1pToBrokenH1 hmesh u).cell T -
        (brokenDGToBrokenH1 hmesh p w).cell T :=
      BrokenH1Fun.sub_cell (w1pToBrokenH1 hmesh u) (brokenDGToBrokenH1 hmesh p w) T
    have hvs := TauCeti.W1p.value_sub_ae ((w1pToBrokenH1 hmesh u).cell T)
      ((brokenDGToBrokenH1 hmesh p w).cell T)
    filter_upwards [hvs, h1, h2, h3] with x hxs hx1 hx2 hx3
    rw [hcell, hxs, Pi.sub_apply, w1pToBrokenH1_cell, hx1, hx2, ← hx3]; ring
  have hle_b : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e.cell T) x * TauCeti.W1p.value (e.cell T) x) ≤
      brokenEnergyNormSq data hmesh e := by
    rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (e.cell T) x *
          TauCeti.W1p.value (e.cell T) x)) (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      have hm : MemLp (fun x ↦ data.μ * TauCeti.W1p.value (e.cell T) x) 2
          (volume.restrict (simplexOpen T.1)) := (Lp.memLp _).const_mul data.μ
      exact (hm.integrable_mul (Lp.memLp _)).congr
        (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e.cell T) x),
          TauCeti.W1p.gradient (e.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (e.cell T)))
        (TauCeti.W1p.gradient (e.cell T))).congr (by
          filter_upwards [lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (e.cell T))]
            with x hx; rw [hx])
    rw [integral_add h1 h2]
    exact le_add_of_nonneg_right (integral_nonneg fun x ↦
      (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1)
  have hle_dg : brokenEnergyNormSq data hmesh e ≤ dgEnergyNormSq data hmesh Γ_D e := by
    rw [dgEnergyNormSq_def'', add_assoc]
    exact le_add_of_nonneg_right (add_nonneg
      (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1).le
        (faceDiam_pos hd F).le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le
        (faceDiam_pos hd F).le) (integral_nonneg fun _ ↦ sq_nonneg _)))
  exact heq ▸ hle_b.trans hle_dg

private lemma l2_facetJump_add_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (u v : BrokenH1Fun hmesh)
    (F : MeshSimplex[d] × Fin (d + 1)) :
    (u + v).facetJump F =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
      fun x ↦ u.facetJump F x + v.facetJump F x := by
  classical
  by_cases hF : F ∈ interiorMeshFacets Ω mesh
  · have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    have h1 := BrokenH1Fun.facetTrace_add_ae u v ⟨F.1, hT1⟩ F.2
    have h2 := BrokenH1Fun.facetTrace_add_ae u v ⟨(hmesh.interiorPartner F).1, hT2⟩
      (hmesh.interiorPartner F).2
    rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    simp_rw [facetJump_def']; split_ifs; rw [hx1, hx2]; ring
  · by_cases hFb : F ∈ boundaryMeshFacets Ω mesh
    · have h1 :=
        BrokenH1Fun.facetTrace_add_ae u v ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.2
      filter_upwards [h1] with x hx1
      simp_rw [facetJump_def']; split_ifs; exact hx1
    · exact .of_forall fun x ↦ by
        simp_rw [facetJump_def']; split_ifs; ring

private lemma dgEnergyNormSq_sub_brokenDG_le_split (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hd : 2 ≤ d) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (u_l2 ubar : BrokenDGSpace hmesh p) :
    let e_l2 := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2
    let e_bar := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
    let w := brokenDGToBrokenH1 hmesh p (ubar - u_l2)
    dgEnergyNormSq data hmesh Γ_D e_l2 ≤
      data.μ * (∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2) +
        2 * dgEnergyNormSq data hmesh Γ_D e_bar +
        2 * ((∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (w.cell T) x),
              TauCeti.W1p.gradient (w.cell T) x⟫) +
          (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (w.facetJump F x) ^ 2 ∂μHE[d - 1]) +
          (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (w.facetJump F x) ^ 2 ∂μHE[d - 1])) := by
  let e_l2 := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2
  let e_bar := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
  let w := brokenDGToBrokenH1 hmesh p (ubar - u_l2)
  have heq : e_l2 = e_bar + w := by
    dsimp only [e_l2, e_bar, w]
    rw [map_sub]
    abel
  have hμ_eq : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e_l2.cell T) x * TauCeti.W1p.value (e_l2.cell T) x) =
      data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2 := by
    have hint_dom : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x - u_l2 x) ^ 2) Ω volume :=
      ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp u_l2)).integrable_sq
    conv_rhs =>
      rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom, Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
      ← coe_simplexOpen T.1,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
    have h2 := value_brokenDGToBrokenH1_ae u_l2 T
    have h3 := ae_mono (Measure.restrict_mono interior_subset le_rfl) (u_l2.ae_eq_cellPoly T)
    rw [← coe_simplexOpen T.1] at h3
    have hcell : e_l2.cell T = (w1pToBrokenH1 hmesh u).cell T -
        (brokenDGToBrokenH1 hmesh p u_l2).cell T :=
      BrokenH1Fun.sub_cell (w1pToBrokenH1 hmesh u) (brokenDGToBrokenH1 hmesh p u_l2) T
    have hvs := TauCeti.W1p.value_sub_ae ((w1pToBrokenH1 hmesh u).cell T)
      ((brokenDGToBrokenH1 hmesh p u_l2).cell T)
    filter_upwards [hvs, h1, h2, h3] with x hxs hx1 hx2 hx3
    rw [hcell, hxs, Pi.sub_apply, w1pToBrokenH1_cell, hx1, hx2, ← hx3]; ring
  have hgrad_le : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_l2.cell T) x),
          TauCeti.W1p.gradient (e_l2.cell T) x⟫ ≤
      2 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_bar.cell T) x),
            TauCeti.W1p.gradient (e_bar.cell T) x⟫) +
        2 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (w.cell T) x),
            TauCeti.W1p.gradient (w.cell T) x⟫) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hcell : e_l2.cell T = e_bar.cell T + w.cell T := by rw [heq, BrokenH1Fun.add_cell]
    have hi_e : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_l2.cell T) x),
          TauCeti.W1p.gradient (e_l2.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (e_l2.cell T)))
        (TauCeti.W1p.gradient (e_l2.cell T))).congr (by
          filter_upwards [lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (e_l2.cell T))]
            with x hx; rw [hx])
    have hi_b : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_bar.cell T) x),
          TauCeti.W1p.gradient (e_bar.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (e_bar.cell T)))
        (TauCeti.W1p.gradient (e_bar.cell T))).congr (by
          filter_upwards [lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (e_bar.cell T))]
            with x hx; rw [hx])
    have hi_w : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (w.cell T) x),
          TauCeti.W1p.gradient (w.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (w.cell T)))
        (TauCeti.W1p.gradient (w.cell T))).congr (by
          filter_upwards [lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (w.cell T))]
            with x hx; rw [hx])
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi_b.const_mul 2)
      (hi_w.const_mul 2)]
    have hg_ae : (TauCeti.W1p.gradient (e_l2.cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.gradient (e_bar.cell T) x + TauCeti.W1p.gradient (w.cell T) x := by
      rw [← coe_simplexOpen T.1, hcell, TauCeti.W1p.gradient_add]
      exact Lp.coeFn_add _ _
    refine integral_mono_ae hi_e ((hi_b.const_mul 2).add (hi_w.const_mul 2)) ?_
    filter_upwards [hg_ae] with x hxg
    rw [hxg, map_add, inner_add_left, inner_add_right, inner_add_right]
    have hnn := (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
      (data.hk_bounds T.1 T.2 (TauCeti.W1p.gradient (e_bar.cell T) x -
        TauCeti.W1p.gradient (w.cell T) x)).1
    have hsym := data.kSymm T.1 T.2 (TauCeti.W1p.gradient (e_bar.cell T) x)
      (TauCeti.W1p.gradient (w.cell T) x)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym] at hnn
    rw [hsym]; linarith
  have hjmp_le : ∀ (S : Finset (MeshSimplex[d] × Fin (d + 1)))
      (_hS : ∀ F ∈ S, 0 ≤ data.sigmaF hmesh F / faceDiam F),
      ∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (e_l2.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      2 * (∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e_bar.facetJump F x) ^ 2 ∂μHE[d - 1]) +
        2 * (∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (w.facetJump F x) ^ 2 ∂μHE[d - 1]) := fun S hS ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun F hF ↦ ?_
    have h1 := (e_l2.memLp_facetJump F).integrable_sq
    have h2 := (e_bar.memLp_facetJump F).integrable_sq
    have h3 := (w.memLp_facetJump F).integrable_sq
    have hint_le : ∫ x in simplexFace F.1 F.2, (e_l2.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
        2 * (∫ x in simplexFace F.1 F.2, (e_bar.facetJump F x) ^ 2 ∂μHE[d - 1]) +
          2 * ∫ x in simplexFace F.1 F.2, (w.facetJump F x) ^ 2 ∂μHE[d - 1] := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h2.const_mul 2) (h3.const_mul 2)]
      have hj : e_l2.facetJump F =ᵐ[
          (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
          fun x ↦ e_bar.facetJump F x + w.facetJump F x := by
        rw [heq]; exact l2_facetJump_add_ae e_bar w F
      refine integral_mono_ae h1 ((h2.const_mul 2).add (h3.const_mul 2)) ?_
      filter_upwards [hj] with x hx
      rw [hx]; nlinarith [sq_nonneg (e_bar.facetJump F x - w.facetJump F x)]
    calc (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e_l2.facetJump F x) ^ 2 ∂μHE[d - 1]
        ≤ (data.sigmaF hmesh F / faceDiam F) *
            (2 * (∫ x in simplexFace F.1 F.2, (e_bar.facetJump F x) ^ 2 ∂μHE[d - 1]) +
              2 * ∫ x in simplexFace F.1 F.2, (w.facetJump F x) ^ 2 ∂μHE[d - 1]) :=
            mul_le_mul_of_nonneg_left hint_le (hS F hF)
      _ = _ := by ring
  have hS_int : ∀ F ∈ orientedInteriorFacets hmesh, 0 ≤ data.sigmaF hmesh F / faceDiam F :=
    fun F hF ↦ div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh hF)).1).le (faceDiam_pos hd F).le
  have hS_dir : ∀ F ∈ Γ_D, 0 ≤ data.sigmaF hmesh F / faceDiam F := fun F hF ↦
    div_nonneg (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet hF)).1).le (faceDiam_pos hd F).le
  have hi_le := hjmp_le (orientedInteriorFacets hmesh) hS_int
  have hd_le := hjmp_le Γ_D hS_dir
  have hbar_nn :
      0 ≤ ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (e_bar.cell T) x * TauCeti.W1p.value (e_bar.cell T) x) :=
    Finset.sum_nonneg fun T _ ↦ integral_nonneg fun x ↦
      mul_nonneg data.hμ.le (mul_self_nonneg _)
  have hsplit_sum : ∀ z : BrokenH1Fun hmesh,
      brokenEnergyNormSq data hmesh z =
        (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value (z.cell T) x * TauCeti.W1p.value (z.cell T) x)) +
        (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
            TauCeti.W1p.gradient (z.cell T) x⟫) := fun z ↦ by
    rw [brokenEnergyNormSq_def'', brokenContBilinear_def'', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (z.cell T) x *
          TauCeti.W1p.value (z.cell T) x)) (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      have hm : MemLp (fun x ↦ data.μ * TauCeti.W1p.value (z.cell T) x) 2
          (volume.restrict (simplexOpen T.1)) := (Lp.memLp _).const_mul data.μ
      exact (hm.integrable_mul (Lp.memLp _)).congr
        (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
          TauCeti.W1p.gradient (z.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (z.cell T)))
        (TauCeti.W1p.gradient (z.cell T))).congr (by
          filter_upwards [lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (z.cell T))]
            with x hx; rw [hx])
    exact integral_add h1 h2
  dsimp only
  rw [dgEnergyNormSq_def'', dgEnergyNormSq_def'', hsplit_sum e_l2, hsplit_sum e_bar, hμ_eq]
  linarith [hgrad_le, hi_le, hd_le, hbar_nn]

end MainAprioriL2

section MainAprioriL2Theorems

/-- **Theorem 2 (A priori $L^2$ and dG-energy estimates for the $L^2$ correction)**
(`\eqref{eq_error_L2_cor_H1}`, `\eqref{eq_error_L2_cor_L2}`):
For `2 ≤ d ≤ 3`, `1 ≤ p`, `γ₀ ≥ γ_min`,
`u ∈ C(\bar Ω; [a, b]) ∩ H^{p+1}(\mathcal{T}_h)`,
`X_h ∈ {X_h^{a,b,m}, X_h^{a,b}}`, and under the broken $H^2$-regularity assumption
`\eqref{eq_H2_z}` for the dual problem `\eqref{eq_model_z}`, the $L^2$-correction solution
`u_{L^2}` satisfies both optimal $L^2(\Omega)$ and dG-energy bounds. -/
theorem thm_apriori_l2 (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hd3 : d ≤ 3) (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        ∀ {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
          (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
          (data : ReactionDiffusionData Ω mesh Γ_D Γ_N),
          (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
            IsFacetConnectedAt Ω mesh (T.principalNode α)) →
          ∀ {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution data hmesh hpart u →
          ∀ (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpens T.1) 2 (p + 1)),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpens T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {a b : ℝ} {v : Euc[d] → ℝ},
          ContinuousOn v (closure Ω) →
          (∀ x ∈ closure Ω, v x ∈ Set.Icc a b) →
          (v =ᵐ[volume.restrict Ω] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {X_h : Set (BrokenDGSpace hmesh p)},
          (X_h = admissibleBoundSet hmesh p a b ∨
            X_h = admissibleBoundMassSet hmesh p a b (∫ x in Ω, v x)) →
          ∀ {ubar u_l2 : BrokenDGSpace hmesh p},
          IsPredictionSol data hmesh hpart γ₀ p ubar →
          IsL2CorrectionSol hmesh p X_h ubar u_l2 →
          ∀ {C_reg : ℝ}, 0 ≤ C_reg →
          (∃ (z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
              (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2),
            IsWeakSolution (dualReactionDiffusionData data hmesh u ubar) hmesh hpart z ∧
            (∀ T : {S // S ∈ mesh},
              (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[
                volume.restrict (simplexOpen T.1)]
                (TauCeti.W1p.value z : Euc[d] → ℝ)) ∧
            ∑ T ∈ mesh.attach, sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
                (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 ≤
              C_reg ^ 2 * (data.kMin hmesh)⁻¹ ^ 2 *
                ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) →
          (∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2 ≤
              C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach,
                cellDiam T.1 ^ (2 * p + 2) *
                  (1 + (simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
                    (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
                  sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) ∧
          (dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) ≤
            C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach,
              cellDiam T.1 ^ (2 * p) *
                (betaCell data T.1 +
                  (cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh +
                  (simplexMeshDiam mesh ^ 2 / minCellDiam mesh ^ 2) *
                    (data.kMax hmesh * betaMax data mesh * betaCell data T.1 /
                      data.kMin hmesh ^ 2)) *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
  obtain ⟨γ₁, hγ₁_pos, hpre⟩ := lemma_dG_convergence d p hd hp σ
  obtain ⟨γ₂, hγ₂_pos, hl2_pre⟩ := l2_error_prediction_le d p hd hd3 hp σ
  obtain ⟨C_opt, hCopt_pos, hopt⟩ := exists_optimalCandidate_sobolev_approx (d := d) hd3 hp σ
  obtain ⟨C_inv, hCinv_pos, hinv⟩ := brokenDG_grad_jump_le_inv_l2 d p hd σ
  refine ⟨max γ₁ γ₂, lt_of_lt_of_le hγ₁_pos (le_max_left _ _), fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_pre, hCpre_pos, hpre_bd⟩ := hpre γ₀ ((le_max_left γ₁ γ₂).trans hγ₀)
  obtain ⟨C_pre_l2, hCprel2_pos, hl2_bd⟩ :=
    hl2_pre γ₀ ((le_max_right γ₁ γ₂).trans hγ₀)
  let C : ℝ := max (max (6 * C_pre_l2) (4 * C_opt ^ 2))
    (max (8 * C_pre ^ 2 + 4 * C_opt ^ 2) (max (4 * C_inv * C_opt ^ 2) (4 * C_inv * C_pre_l2)))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn u hu uCells huCells a b v hv_cont hv_bdd
    hv_ae X_h hX ubar u_l2 hubar hu_l2 C_reg hCreg ⟨z, zCells, hz, hzCells, hreg⟩
  have hpre_l2 := hl2_bd hmesh hface hpart data hconn hu uCells huCells hubar hCreg hz
    zCells hzCells hreg
  have hpre_dg := hpre_bd hmesh hface hpart data hu uCells huCells hubar
  have hpre_dg_sq : dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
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
    have hsq := pow_le_pow_left₀ (dgEnergyNorm_nonneg data hmesh _) hpre_dg 2
    rw [dgEnergyNorm_def'', Real.sq_sqrt (dgEnergyNormSq_nonneg data hmesh hpart _), mul_pow,
      Real.sq_sqrt hsum_nn] at hsq
    refine hsq.trans_eq (congrArg (C_pre ^ 2 * ·) (Finset.sum_congr rfl fun T _ ↦ ?_))
    rw [betaCell_def]; ring
  let v_opt := optimalCandidate hmesh p a b v
  have hv_int : IntegrableOn v Ω volume :=
    (hv_cont.integrableOn_compact hmesh.isBounded.isCompact_closure).mono_set subset_closure
  have hv_opt_mem : v_opt ∈ X_h := by
    rcases hX with rfl | rfl
    · exact optimalCandidate_mem_admissibleBoundSet hmesh p
        (fun T hT ↦ (hv_int.mono_set (hmesh.interior_subset hT)).congr_set_ae
          (ae_eq_volume_interior_closedInterior T).symm) hv_bdd
    · exact optimalCandidate_mem_admissibleBoundMassSet hmesh p hv_int hv_bdd
  have hv_opt_l2 : ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 ≤
      C_opt ^ 2 * ∑ T ∈ mesh.attach,
        cellDiam T.1 ^ (2 * p + 2) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
    have hint_dom : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x - v_opt x) ^ 2) Ω volume :=
      ((Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp v_opt)).integrable_sq
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom, ← Finset.sum_attach, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hv_T_cont : ContinuousOn v T.1.closedInterior :=
      hv_cont.mono (hmesh.closedInterior_subset_closure T.2)
    have hv_T_bdd : ∀ x ∈ T.1.closedInterior, v x ∈ Set.Icc a b :=
      fun x hx ↦ hv_bdd x (hmesh.closedInterior_subset_closure T.2 hx)
    have hu_ae_v : (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpens T.1)] v := by
      have hv_res :
          (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T.1)] v := by
        rw [coe_simplexOpens T.1]
        exact ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl) hv_ae.symm
      exact (huCells T).trans hv_res
    have hopt_T := (hopt T.1 (hmesh.isShapeRegularSimplex T.2) hv_T_cont hv_T_bdd (uCells T)
      hu_ae_v) 0 (Nat.zero_le _)
    have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
    rw [Nat.sub_zero, hcd_eq] at hopt_T
    let qWkp := polyToCellWkp T.1 (p + 1) p (optimalCandidateCellPoly T.1 p a b v)
    have heq_T : ∫ x in T.1.closedInterior, (TauCeti.W1p.value u x - v_opt x) ^ 2 =
        sobolevSeminorm (simplexOpens T.1) 0 (p + 1) (Nat.zero_le _) (uCells T - qWkp) ^ 2 := by
      rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpens T.1, sobolevSeminorm_zero_order,
        ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      have hs : TauCeti.Wkp.value (p + 1) (uCells T - qWkp) =
          TauCeti.Wkp.value (p + 1) (uCells T) - TauCeti.Wkp.value (p + 1) qWkp := by
        simpa only [← TauCeti.Wkp.valueL_apply] using
          map_sub (TauCeti.Wkp.valueL (p + 1)) (uCells T) qWkp
      have hsub : (TauCeti.Wkp.value (p + 1) (uCells T - qWkp) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (simplexOpens T.1)]
          fun x ↦ TauCeti.Wkp.value (p + 1) (uCells T) x - TauCeti.Wkp.value (p + 1) qWkp x := by
        rw [hs]; exact Lp.coeFn_sub _ _
      have hq := value_polyToCellWkp_ae T.1 (p + 1) p (optimalCandidateCellPoly T.1 p a b v)
      have hv_ae_T := ae_mono (Measure.restrict_mono interior_subset le_rfl)
        (v_opt.ae_eq_cellPoly T)
      rw [← coe_simplexOpens T.1] at hv_ae_T
      filter_upwards [hsub, huCells T, hq, hv_ae_T] with x hxs hxu hxq hxv
      rw [hxs, hxu, hxq, hxv, Real.norm_eq_abs, sq_abs]
      dsimp only [v_opt]
      rw [optimalCandidate_cellPoly]
    rw [heq_T]
    have hsq := pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hopt_T 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring]; ring
  have hmin_l2 : ‖u_l2 - ubar‖ ^ 2 ≤ ‖v_opt - ubar‖ ^ 2 :=
    hu_l2.2 v_opt hv_opt_mem
  have hdiff_l2 : ‖ubar - u_l2‖ ^ 2 ≤
      2 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
        2 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 := by
    rw [← norm_neg (ubar - u_l2), neg_sub]
    exact hmin_l2.trans (by
      rw [← norm_neg (v_opt - ubar), neg_sub]
      exact l2_brokenDG_norm_sub_sq_le u ubar v_opt)
  have hl2_bnd : ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2 ≤
      6 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
        4 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 := by
    calc ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2
        ≤ 2 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) + 2 * ‖ubar - u_l2‖ ^ 2 :=
          l2_integral_sub_sq_le_broken u u_l2 ubar
      _ ≤ 2 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
            2 * (2 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
              2 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2) := by gcongr
      _ = 6 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
            4 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 := by ring
  have hC_ge1 : 6 * C_pre_l2 ≤ C :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge2 : 4 * C_opt ^ 2 ≤ C :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge3 : 8 * C_pre ^ 2 + 4 * C_opt ^ 2 ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge4 : 4 * C_inv * C_opt ^ 2 ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC_ge5 : 4 * C_inv * C_pre_l2 ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hone_le_creg : 1 ≤ 1 + C_reg ^ 2 := le_add_of_nonneg_right (sq_nonneg C_reg)
  have hcreg_le : C_reg ^ 2 ≤ 1 + C_reg ^ 2 := le_add_of_nonneg_left zero_le_one
  refine ⟨?_, ?_⟩
  · -- L2 error estimate \eqref{eq_error_L2_cor_L2}
    have hterm1 : 6 * ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 ≤
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach,
          cellDiam T.1 ^ (2 * p + 2) *
            ((simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
              (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have h1 : 6 * ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 ≤
          (6 * C_pre_l2) * C_reg ^ 2 * (simplexMeshDiam mesh ^ 2 * betaMax data mesh /
            data.kMin hmesh ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
              betaCell data T.1 *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hpre_l2 (show (0 : ℝ) ≤ 6 by norm_num)]
      have heq_sum : (simplexMeshDiam mesh ^ 2 * betaMax data mesh / data.kMin hmesh ^ 2) *
            ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 =
          ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
            ((simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
              (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
        have hd_ne : cellDiam T.1 ≠ 0 := (diam_closedInterior_pos T.1).ne'
        rw [pow_add]
        field_simp [hd_ne]
      have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
            ((simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
              (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
        Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (pow_nonneg
          (diam_closedInterior_pos T.1).le _) (mul_nonneg (div_nonneg (sq_nonneg _)
          (sq_nonneg _)) (div_nonneg (mul_nonneg (betaMax_nonneg data)
          (betaCell_pos data T.2).le) (sq_nonneg _)))) (sq_nonneg _)
      calc 6 * ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2
          ≤ ((6 * C_pre_l2) * C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
              ((simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
                (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
            rw [← heq_sum]; exact h1.trans_eq (by ring)
        _ ≤ (C * (1 + C_reg ^ 2)) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC_ge1 hcreg_le (sq_nonneg _)
              (lt_of_lt_of_le (by positivity) hC_ge1).le) hsum_nn
    have hterm2 : 4 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 ≤
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) * 1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have h1 : 4 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 ≤
          (4 * C_opt ^ 2) * 1 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) * 1 *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hv_opt_l2 (show (0 : ℝ) ≤ 4 by norm_num)
        refine h2.trans_eq ?_
        simp only [mul_one, mul_assoc]
      have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) * 1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
        Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (pow_nonneg
          (diam_closedInterior_pos T.1).le _) zero_le_one) (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hC_ge2 hone_le_creg zero_le_one
        (lt_of_lt_of_le (by positivity) hC_ge2).le) hsum_nn)
    have hadd_sum :
        (C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
            ((simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
              (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) +
          (C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) * 1 *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) =
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
          (1 + (simplexMeshDiam mesh ^ 2 / cellDiam T.1 ^ 2) *
            (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (C * (1 + C_reg ^ 2) * ·) (Finset.sum_congr rfl fun T _ ↦ by ring)
    exact hl2_bnd.trans ((add_le_add hterm1 hterm2).trans_eq hadd_sum)
  · -- dG energy norm estimate \eqref{eq_error_L2_cor_H1}
    have hsplit := dgEnergyNormSq_sub_brokenDG_le_split data hd hmesh hpart u u_l2 ubar
    have hinv_w := hinv hmesh hpart data (ubar - u_l2)
    dsimp only at hsplit hinv_w
    have hμ_bar : data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 ≤
        dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) :=
      mu_l2_le_dgEnergyNormSq data hd hmesh hpart u ubar
    have hμ_vopt : data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 ≤
        C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      calc data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2
          ≤ data.μ * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
            mul_le_mul_of_nonneg_left hv_opt_l2 data.hμ.le
        _ = C_opt ^ 2 * ∑ T ∈ mesh.attach,
              cellDiam T.1 ^ (2 * p) * (data.μ * cellDiam T.1 ^ 2) *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [pow_add]; ring
        _ ≤ C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ ?_) (sq_nonneg _)
            have hk_nn := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
              (pow_nonneg (diam_closedInterior_pos T.1).le _)) (sq_nonneg _)
            rw [betaCell_def]; linarith
    have hμ_l2 : data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2 ≤
        6 * dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
      calc data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2
          ≤ data.μ * (6 * (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
              4 * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2) :=
            mul_le_mul_of_nonneg_left hl2_bnd data.hμ.le
        _ = 6 * (data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
              4 * (data.μ * ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2) := by ring
        _ ≤ 6 * dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
              4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
            gcongr
    have hkw_nn : 0 ≤ data.kMax hmesh / minCellDiam mesh ^ 2 :=
      div_nonneg ((data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh)) (sq_nonneg _)
    have hk_term1 :
        4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
          ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 ≤
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
          ((cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have h1 : 4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
            ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 ≤
          (4 * C_inv * C_opt ^ 2) * 1 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
            ((cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hv_opt_l2
          (by positivity : 0 ≤ 4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2))
        refine h2.trans_eq ?_
        rw [mul_one, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [pow_add]; ring
      have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
          ((cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
        Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (pow_nonneg
          (diam_closedInterior_pos T.1).le _) (mul_nonneg (div_nonneg (sq_nonneg _)
          (sq_nonneg _)) ((data.kMin_pos hmesh).le.trans (data.kMin_le_kMax hmesh))))
          (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hC_ge4 hone_le_creg zero_le_one
        (lt_of_lt_of_le (by positivity) hC_ge4).le) hsum_nn)
    have hk_term2 :
        4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
          ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 ≤
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
          ((simplexMeshDiam mesh ^ 2 / minCellDiam mesh ^ 2) *
            (data.kMax hmesh * betaMax data mesh * betaCell data T.1 /
              data.kMin hmesh ^ 2)) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have h1 : 4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
            ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 ≤
          (4 * C_inv * C_pre_l2) * C_reg ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
            ((simplexMeshDiam mesh ^ 2 / minCellDiam mesh ^ 2) *
              (data.kMax hmesh * betaMax data mesh * betaCell data T.1 /
                data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hpre_l2
          (by positivity : 0 ≤ 4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2))
        refine h2.trans_eq ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_; ring
      have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
          ((simplexMeshDiam mesh ^ 2 / minCellDiam mesh ^ 2) *
            (data.kMax hmesh * betaMax data mesh * betaCell data T.1 /
              data.kMin hmesh ^ 2)) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
        Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (pow_nonneg
          (diam_closedInterior_pos T.1).le _) (mul_nonneg (div_nonneg (sq_nonneg _)
          (sq_nonneg _)) (div_nonneg (mul_nonneg (mul_nonneg ((data.kMin_pos hmesh).le.trans
          (data.kMin_le_kMax hmesh)) (betaMax_nonneg data)) (betaCell_pos data T.2).le)
          (sq_nonneg _)))) (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hC_ge5 hcreg_le (sq_nonneg _)
        (lt_of_lt_of_le (by positivity) hC_ge5).le) hsum_nn)
    have hbeta_term :
        8 * dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) ≤
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
        Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (pow_nonneg
          (diam_closedInterior_pos T.1).le _) (betaCell_pos data T.2).le) (sq_nonneg _)
      calc 8 * dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
            4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)
          ≤ 8 * (C_pre ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) +
              4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
            gcongr
        _ = (8 * C_pre ^ 2 + 4 * C_opt ^ 2) * 1 * ∑ T ∈ mesh.attach,
              cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
            ring
        _ ≤ (C * (1 + C_reg ^ 2)) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC_ge3 hone_le_creg zero_le_one
              (lt_of_lt_of_le (by positivity) hC_ge3).le) hsum_nn
    have hw2 : 2 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖ubar - u_l2‖ ^ 2 ≤
        4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
          (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
        4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
          ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hdiff_l2
        (by positivity : 0 ≤ 2 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2))
      exact h.trans_eq (by ring)
    have hcombine :
        (C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) +
          (C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
            ((cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) +
          (C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
            ((simplexMeshDiam mesh ^ 2 / minCellDiam mesh ^ 2) *
              (data.kMax hmesh * betaMax data mesh * betaCell data T.1 /
                data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) =
        C * (1 + C_reg ^ 2) * ∑ T ∈ mesh.attach,
          cellDiam T.1 ^ (2 * p) *
            (betaCell data T.1 +
              (cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh +
              (simplexMeshDiam mesh ^ 2 / minCellDiam mesh ^ 2) *
                (data.kMax hmesh * betaMax data mesh * betaCell data T.1 /
                  data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine congrArg (C * (1 + C_reg ^ 2) * ·) (Finset.sum_congr rfl fun T _ ↦ by ring)
    have hdg_step1 : dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) ≤
        (8 * dgEnergyNormSq data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)) +
        4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
          (∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2) +
        4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
          ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2 := by
      have hinv2 := mul_le_mul_of_nonneg_left hinv_w (by norm_num : (0 : ℝ) ≤ 2)
      calc dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2)
          ≤ data.μ * (∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2) +
              2 * dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
              2 * (C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖ubar - u_l2‖ ^ 2) :=
            hsplit.trans (by gcongr)
        _ = data.μ * (∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2) +
              2 * dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
              2 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) * ‖ubar - u_l2‖ ^ 2 := by
            ring
        _ ≤ (6 * dgEnergyNormSq data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
              4 * (C_opt ^ 2 * ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) * betaCell data T.1 *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)) +
            2 * dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
            (4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
                (∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) +
              4 * C_inv * (data.kMax hmesh / minCellDiam mesh ^ 2) *
                ∫ x in Ω, (TauCeti.W1p.value u x - v_opt x) ^ 2) := by
            gcongr
        _ = _ := by ring
    exact hdg_step1.trans ((add_le_add (add_le_add hbeta_term hk_term1) hk_term2).trans_eq hcombine)

/-- **Corollary (Optimal $O(h^{p+1})$ $L^2$ and $O(h^p)$ dG-energy rates for the $L^2$
correction)**: under the hypotheses of `thm_apriori_l2` and quasi-uniformity
`simplexMeshDiam mesh ≤ C_qu * minCellDiam mesh`, the $L^2$ error is `O(h^{p+1})` and the
dG-energy error is `O(h^p)` where `h = simplexMeshDiam mesh`. -/
theorem cor_apriori_l2 (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hd3 : d ≤ 3) (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        ∀ {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
          (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
          (data : ReactionDiffusionData Ω mesh Γ_D Γ_N),
          (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
            IsFacetConnectedAt Ω mesh (T.principalNode α)) →
          ∀ {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution data hmesh hpart u →
          ∀ (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpens T.1) 2 (p + 1)),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpens T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {a b : ℝ} {v : Euc[d] → ℝ},
          ContinuousOn v (closure Ω) →
          (∀ x ∈ closure Ω, v x ∈ Set.Icc a b) →
          (v =ᵐ[volume.restrict Ω] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {X_h : Set (BrokenDGSpace hmesh p)},
          (X_h = admissibleBoundSet hmesh p a b ∨
            X_h = admissibleBoundMassSet hmesh p a b (∫ x in Ω, v x)) →
          ∀ {ubar u_l2 : BrokenDGSpace hmesh p},
          IsPredictionSol data hmesh hpart γ₀ p ubar →
          IsL2CorrectionSol hmesh p X_h ubar u_l2 →
          ∀ {C_reg C_qu : ℝ}, 0 ≤ C_reg → 0 < C_qu →
          (simplexMeshDiam mesh ≤ C_qu * minCellDiam mesh) →
          (∃ (z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
              (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2),
            IsWeakSolution (dualReactionDiffusionData data hmesh u ubar) hmesh hpart z ∧
            (∀ T : {S // S ∈ mesh},
              (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[
                volume.restrict (simplexOpen T.1)]
                (TauCeti.W1p.value z : Euc[d] → ℝ)) ∧
            ∑ T ∈ mesh.attach, sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
                (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 ≤
              C_reg ^ 2 * (data.kMin hmesh)⁻¹ ^ 2 *
                ∫ x in Ω, (TauCeti.W1p.value u x - ubar x) ^ 2) →
          (Real.sqrt (∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2) ≤
            C * (1 + C_reg) * (1 + betaMax data mesh / data.kMin hmesh) *
              simplexMeshDiam mesh ^ (p + 1) *
                Real.sqrt (∑ T ∈ mesh.attach,
                  sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)) ∧
          (dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) ≤
            C * (1 + C_reg) *
              (Real.sqrt (betaMax data mesh) + C_qu * Real.sqrt (data.kMax hmesh) +
                C_qu * (Real.sqrt (data.kMax hmesh) * betaMax data mesh / data.kMin hmesh)) *
              simplexMeshDiam mesh ^ p *
                Real.sqrt (∑ T ∈ mesh.attach,
                  sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)) := by
  obtain ⟨γ_min, hγ_pos, hthm⟩ := thm_apriori_l2 d p hd hd3 hp σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C₀, hC₀_pos, hthm_bd⟩ := hthm γ₀ hγ₀
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn u hu uCells huCells a b v hv_cont hv_bdd
    hv_ae X_h hX ubar u_l2 hubar hu_l2 C_reg C_qu hCreg hCqu hqu hdual
  obtain ⟨hl2_sq, hdg_sq⟩ := hthm_bd hmesh hface hpart data hconn hu uCells huCells hv_cont
    hv_bdd hv_ae hX hubar hu_l2 hCreg hdual
  let H := simplexMeshDiam mesh
  have hH_nn : 0 ≤ H := by
    obtain ⟨T, hTm⟩ := hmesh.nonempty
    exact (diam_closedInterior_pos T).le.trans (le_simplexMeshDiam hTm)
  have hS_nn : 0 ≤ ∑ T ∈ mesh.attach,
      sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hβ_nn := betaMax_nonneg data
  have hkmin_pos := data.kMin_pos hmesh
  have hkmax_nn : 0 ≤ data.kMax hmesh := hkmin_pos.le.trans (data.kMin_le_kMax hmesh)
  have hmin_pos := minCellDiam_pos mesh
  have hqu_sq : (H / minCellDiam mesh) ^ 2 ≤ C_qu ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hmin_pos)]
    exact (pow_le_pow_left₀ hH_nn hqu 2).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have hl2_uni : ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2 ≤
        (Real.sqrt C₀ * (1 + C_reg) * (1 + betaMax data mesh / data.kMin hmesh) *
            H ^ (p + 1)) ^ 2 *
          ∑ T ∈ mesh.attach,
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have hterm : ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p + 2) *
            (1 + (H ^ 2 / cellDiam T.1 ^ 2) *
              (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 ≤
          ((1 + betaMax data mesh / data.kMin hmesh) ^ 2 * H ^ (2 * (p + 1))) *
            ∑ T ∈ mesh.attach,
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun T _ ↦ ?_
        have hdiam := le_simplexMeshDiam T.2
        have hd_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
        have hβT := betaCell_le_betaMax data T.2
        have h1 : cellDiam T.1 ^ (2 * p + 2) * (1 + (H ^ 2 / cellDiam T.1 ^ 2) *
              (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) ≤
            (1 + betaMax data mesh / data.kMin hmesh) ^ 2 * H ^ (2 * (p + 1)) := by
          have hexp : cellDiam T.1 ^ (2 * p + 2) *
              (1 + (H ^ 2 / cellDiam T.1 ^ 2) *
                (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)) =
              cellDiam T.1 ^ (2 * p + 2) + cellDiam T.1 ^ (2 * p) * H ^ 2 *
                (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2) := by
            rw [pow_add, mul_add, mul_one]; congr 1; field_simp [hd_pos.ne']
          have hpow1 : cellDiam T.1 ^ (2 * p + 2) ≤ H ^ (2 * (p + 1)) := by
            rw [show 2 * (p + 1) = 2 * p + 2 by ring]
            exact pow_le_pow_left₀ hd_pos.le hdiam _
          have hpow2 : cellDiam T.1 ^ (2 * p) * H ^ 2 ≤ H ^ (2 * (p + 1)) := by
            rw [show 2 * (p + 1) = 2 * p + 2 by ring, pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_pos.le hdiam _) (sq_nonneg _)
          have hq_le : betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2 ≤
              (betaMax data mesh / data.kMin hmesh) ^ 2 := by
            rw [div_pow]
            exact div_le_div_of_nonneg_right
              (by rw [sq]; exact mul_le_mul_of_nonneg_left hβT hβ_nn)
              (sq_nonneg _)
          rw [hexp]
          calc cellDiam T.1 ^ (2 * p + 2) + cellDiam T.1 ^ (2 * p) * H ^ 2 *
                (betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2)
              ≤ H ^ (2 * (p + 1)) +
                  H ^ (2 * (p + 1)) * (betaMax data mesh / data.kMin hmesh) ^ 2 :=
                add_le_add hpow1 (mul_le_mul hpow2 hq_le (div_nonneg (mul_nonneg hβ_nn
                  (betaCell_pos data T.2).le) (sq_nonneg _)) (pow_nonneg hH_nn _))
            _ ≤ (1 + betaMax data mesh / data.kMin hmesh) ^ 2 * H ^ (2 * (p + 1)) := by
                nlinarith [div_nonneg hβ_nn hkmin_pos.le, pow_nonneg hH_nn (2 * (p + 1))]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hC_sq : C₀ * (1 + C_reg ^ 2) ≤ (Real.sqrt C₀ * (1 + C_reg)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₀_pos.le]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀_pos.le
      calc ∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2
          ≤ C₀ * (1 + C_reg ^ 2) * ((1 + betaMax data mesh / data.kMin hmesh) ^ 2 *
              H ^ (2 * (p + 1)) * ∑ T ∈ mesh.attach,
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
            hl2_sq.trans (mul_le_mul_of_nonneg_left hterm (mul_nonneg hC₀_pos.le
              (add_nonneg zero_le_one (sq_nonneg _))))
        _ ≤ (Real.sqrt C₀ * (1 + C_reg)) ^ 2 * ((1 + betaMax data mesh / data.kMin hmesh) ^ 2 *
              H ^ (2 * (p + 1)) * ∑ T ∈ mesh.attach,
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
            mul_le_mul_of_nonneg_right hC_sq (mul_nonneg (mul_nonneg (sq_nonneg _)
              (pow_nonneg hH_nn _)) hS_nn)
        _ = _ := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul,
              show (p + 1) * 2 = 2 * (p + 1) by ring]
            ring
    calc Real.sqrt (∫ x in Ω, (TauCeti.W1p.value u x - u_l2 x) ^ 2)
        ≤ Real.sqrt ((Real.sqrt C₀ * (1 + C_reg) * (1 + betaMax data mesh / data.kMin hmesh) *
            H ^ (p + 1)) ^ 2 * ∑ T ∈ mesh.attach,
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
          Real.sqrt_le_sqrt hl2_uni
      _ = _ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.sqrt_nonneg _) (by positivity)) (add_nonneg zero_le_one (div_nonneg hβ_nn
            hkmin_pos.le))) (pow_nonneg hH_nn _))]
  · have hdg_uni : dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) ≤
        (Real.sqrt C₀ * (1 + C_reg) * (Real.sqrt (betaMax data mesh) + C_qu *
            Real.sqrt (data.kMax hmesh) + C_qu * (Real.sqrt (data.kMax hmesh) *
              betaMax data mesh / data.kMin hmesh)) * H ^ p) ^ 2 *
          ∑ T ∈ mesh.attach,
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
      have hterm : ∑ T ∈ mesh.attach, cellDiam T.1 ^ (2 * p) *
            (betaCell data T.1 + (cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh +
              (H ^ 2 / minCellDiam mesh ^ 2) * (data.kMax hmesh * betaMax data mesh *
                betaCell data T.1 / data.kMin hmesh ^ 2)) *
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 ≤
          ((Real.sqrt (betaMax data mesh) + C_qu * Real.sqrt (data.kMax hmesh) +
              C_qu * (Real.sqrt (data.kMax hmesh) * betaMax data mesh / data.kMin hmesh)) ^ 2 *
            H ^ (2 * p)) * ∑ T ∈ mesh.attach,
              sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun T _ ↦ ?_
        have hdiam := le_simplexMeshDiam T.2
        have hd_pos := diam_closedInterior_pos T.1
        have hβT := betaCell_le_betaMax data T.2
        have ha : 0 ≤ Real.sqrt (betaMax data mesh) := Real.sqrt_nonneg _
        have hb : 0 ≤ C_qu * Real.sqrt (data.kMax hmesh) :=
          mul_nonneg hCqu.le (Real.sqrt_nonneg _)
        have hc :
            0 ≤ C_qu * (Real.sqrt (data.kMax hmesh) * betaMax data mesh / data.kMin hmesh) :=
          mul_nonneg hCqu.le (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hβ_nn) hkmin_pos.le)
        have hsum_sq : betaMax data mesh + C_qu ^ 2 * data.kMax hmesh +
              C_qu ^ 2 * (data.kMax hmesh * betaMax data mesh ^ 2 / data.kMin hmesh ^ 2) ≤
            (Real.sqrt (betaMax data mesh) + C_qu * Real.sqrt (data.kMax hmesh) +
              C_qu * (Real.sqrt (data.kMax hmesh) * betaMax data mesh / data.kMin hmesh)) ^ 2 := by
          have h1 : (Real.sqrt (betaMax data mesh)) ^ 2 = betaMax data mesh := Real.sq_sqrt hβ_nn
          have h2 : (C_qu * Real.sqrt (data.kMax hmesh)) ^ 2 = C_qu ^ 2 * data.kMax hmesh := by
            rw [mul_pow, Real.sq_sqrt hkmax_nn]
          have h3 :
              (C_qu * (Real.sqrt (data.kMax hmesh) * betaMax data mesh / data.kMin hmesh)) ^ 2 =
              C_qu ^ 2 * (data.kMax hmesh * betaMax data mesh ^ 2 / data.kMin hmesh ^ 2) := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hkmax_nn]
          nlinarith
        have hcoef : betaCell data T.1 +
              (cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2) * data.kMax hmesh +
              (H ^ 2 / minCellDiam mesh ^ 2) * (data.kMax hmesh * betaMax data mesh *
                betaCell data T.1 / data.kMin hmesh ^ 2) ≤
            betaMax data mesh + C_qu ^ 2 * data.kMax hmesh +
              C_qu ^ 2 * (data.kMax hmesh * betaMax data mesh ^ 2 / data.kMin hmesh ^ 2) := by
          have h2a : cellDiam T.1 ^ 2 / minCellDiam mesh ^ 2 ≤ C_qu ^ 2 :=
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd_pos.le hdiam 2)
              (sq_nonneg _)).trans (by rw [← div_pow]; exact hqu_sq)
          have h2b : H ^ 2 / minCellDiam mesh ^ 2 ≤ C_qu ^ 2 := by rw [← div_pow]; exact hqu_sq
          have h3 :
              data.kMax hmesh * betaMax data mesh * betaCell data T.1 / data.kMin hmesh ^ 2 ≤
              data.kMax hmesh * betaMax data mesh ^ 2 / data.kMin hmesh ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hβT (mul_nonneg hkmax_nn hβ_nn)
          exact add_le_add (add_le_add hβT (mul_le_mul_of_nonneg_right h2a hkmax_nn))
            (mul_le_mul h2b h3 (div_nonneg (mul_nonneg (mul_nonneg hkmax_nn hβ_nn)
              (betaCell_pos data T.2).le) (sq_nonneg _)) (sq_nonneg _))
        have hpow : cellDiam T.1 ^ (2 * p) ≤ H ^ (2 * p) :=
          pow_le_pow_left₀ hd_pos.le hdiam _
        exact mul_le_mul_of_nonneg_right (mul_le_mul hpow (hcoef.trans hsum_sq)
          (add_nonneg (add_nonneg (betaCell_pos data T.2).le (mul_nonneg (div_nonneg (sq_nonneg _)
            (sq_nonneg _)) hkmax_nn)) (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
            (div_nonneg (mul_nonneg (mul_nonneg hkmax_nn hβ_nn) (betaCell_pos data T.2).le)
              (sq_nonneg _)))) (pow_nonneg hH_nn _)) (sq_nonneg _) |>.trans_eq (by ring)
      have hC_sq : C₀ * (1 + C_reg ^ 2) ≤ (Real.sqrt C₀ * (1 + C_reg)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₀_pos.le]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀_pos.le
      calc dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2)
          ≤ C₀ * (1 + C_reg ^ 2) * ((Real.sqrt (betaMax data mesh) + C_qu *
                Real.sqrt (data.kMax hmesh) + C_qu * (Real.sqrt (data.kMax hmesh) *
                  betaMax data mesh / data.kMin hmesh)) ^ 2 * H ^ (2 * p) *
              ∑ T ∈ mesh.attach,
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
            hdg_sq.trans (mul_le_mul_of_nonneg_left hterm (mul_nonneg hC₀_pos.le
              (add_nonneg zero_le_one (sq_nonneg _))))
        _ ≤ (Real.sqrt C₀ * (1 + C_reg)) ^ 2 * ((Real.sqrt (betaMax data mesh) + C_qu *
                Real.sqrt (data.kMax hmesh) + C_qu * (Real.sqrt (data.kMax hmesh) *
                  betaMax data mesh / data.kMin hmesh)) ^ 2 * H ^ (2 * p) *
              ∑ T ∈ mesh.attach,
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
            mul_le_mul_of_nonneg_right hC_sq (mul_nonneg (mul_nonneg (sq_nonneg _)
              (pow_nonneg hH_nn _)) hS_nn)
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show p * 2 = 2 * p by ring]; ring
    rw [dgEnergyNorm_def'']
    calc Real.sqrt (dgEnergyNormSq data hmesh Γ_D _)
        ≤ Real.sqrt ((Real.sqrt C₀ * (1 + C_reg) * (Real.sqrt (betaMax data mesh) +
            C_qu * Real.sqrt (data.kMax hmesh) + C_qu * (Real.sqrt (data.kMax hmesh) *
              betaMax data mesh / data.kMin hmesh)) * H ^ p) ^ 2 * ∑ T ∈ mesh.attach,
            sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) :=
          Real.sqrt_le_sqrt hdg_uni
      _ = _ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.sqrt_nonneg _) (by positivity)) (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg hCqu.le (Real.sqrt_nonneg _))) (mul_nonneg hCqu.le (div_nonneg
            (mul_nonneg (Real.sqrt_nonneg _) hβ_nn) hkmin_pos.le)))) (pow_nonneg hH_nn _))]

end MainAprioriL2Theorems

/-! ### 3. Theorem 3 (`thm_aposteriori_l2`) and `cor_other_correction` -/

section AposterioriL2

/-- **Theorem 3 (A posteriori error estimate for the $L^2$-correction scheme)**
(`\eqref{eq_reliability_bound_L2}`, `\eqref{eq_efficiency_bound_L2}`,
`\eqref{eq_correction_efficiency_L2}`, `\eqref{eq_local_efficiency_correction_L2}`):
For `η_{L^2}^2 := η_0^2 + ‖u_{L^2} - \bar{u}_h‖_{dG}^2`, the estimator satisfies global
reliability, global efficiency, correction-norm efficiency, and patchwise local efficiency. -/
theorem thm_aposteriori_l2 (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p) (σ : ℝ) :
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
          {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} →
          IsWeakSolution data hmesh hpart u →
          {ubar u_l2 : BrokenDGSpace hmesh p} →
          IsPredictionSol data hmesh hpart γ₀ p ubar →
          dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) ≤
            C_rel * etaL2Sq data hmesh hpart p ubar u_l2 ∧
          etaL2Sq data hmesh hpart p ubar u_l2 ≤
            C_eff * data.chiK hmesh ^ 3 *
              (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
              (dgEnergyNormSq data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) +
                dataOscSq data hmesh p) ∧
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_l2 - ubar)) ≤
            C_eff * data.chiK hmesh ^ 3 *
              (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) ^ 2 *
              (dgEnergyNormSq data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) +
                dataOscSq data hmesh p) ∧
          ∀ T : {S // S ∈ mesh},
            etaL2CellSq data hmesh hpart p ubar u_l2 T ≤
              C_eff * data.chiK hmesh *
                (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
                ∑ T' ∈ cellFacePatch hmesh T,
                  (dgCellEnergyNormSq data hmesh Γ_D T'
                      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_l2) +
                    dgCellEnergyNormSq data hmesh Γ_D T'
                      (brokenDGToBrokenH1 hmesh p (u_l2 - ubar)) +
                    dataOscCellSq data hmesh p T') := by
  obtain ⟨γ_min, hγ_pos, hcor⟩ := cor_arbitrary_correction d p hd hp σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_rel, hCrel_pos, C_eff, hCeff_pos, hcor_bd⟩ := hcor γ₀ hγ₀
  refine ⟨C_rel, hCrel_pos, C_eff, hCeff_pos, ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn hgD hgN u hu ubar u_l2 hubar
  obtain ⟨hrel, heff, hloc⟩ := hcor_bd hmesh hface hpart data hconn hgD hgN hu hubar u_l2
  have h0_nn : 0 ≤ eta0Sq data hmesh hpart p ubar :=
    (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.2.2
  have heq : etaL2Sq data hmesh hpart p ubar u_l2 =
      eta0Sq data hmesh hpart p ubar +
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_l2 - ubar)) :=
    etaDGSq_eq_eta0Sq_add data hmesh hpart p ubar u_l2
  refine ⟨hrel, heff, ?_, hloc⟩
  calc dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_l2 - ubar))
      ≤ eta0Sq data hmesh hpart p ubar +
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_l2 - ubar)) :=
        le_add_of_nonneg_left h0_nn
    _ = etaL2Sq data hmesh hpart p ubar u_l2 := heq.symm
    _ ≤ _ := heff

/-- **Remark (Extension to any other correction step)**: the residual-plus-correction a posteriori
estimator `η_{dG}(v_h)^2 = η_0^2 + ‖v_h - \bar{u}_h‖_{dG}^2` applies to any discrete function
`v_h ∈ V_h^p` in place of `u_{L^2}` (without requiring `v_h` to solve any specific projection). -/
theorem cor_other_correction (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p) (σ : ℝ) :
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
          {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} →
          IsWeakSolution data hmesh hpart u →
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
                      dataOscCellSq data hmesh p T') :=
  cor_arbitrary_correction d p hd hp σ

end AposterioriL2

end Papers.arxiv_2611_13588

end
