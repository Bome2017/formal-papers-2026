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

public import Papers.arxiv_2611_13588.AposterioriDualBounds
public import Papers.arxiv_2611_13588.AprioriNorm

/-!
# A Posteriori Reliability of the Prediction Step

Establishes the continuous dual residual bound `abs_contRhs_sub_brokenContBilinear_le` (Eq. (4.11))
and the `K`-robust prediction reliability estimate `lemma_reliability_sta_reliability` (Eq. (4.1)),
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

section LocalDefAPI

private lemma alpha2CellSq_def {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha2CellSq data T =
      (data.kMaxCell T + data.μ * (cellDiam T) ^ 2) / data.kMinCell T := rfl

private lemma alpha4CellSq_def {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha4CellSq data T =
      (data.kMaxCell T / cellDiam T) * (alpha3Cell data T) ^ 2 := rfl

private lemma etaiCellSq_def {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaiCellSq data hmesh p v T =
      ((alpha2CellSq data T.1 + alpha4CellSq data T.1) / 2) *
        ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((v.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset
              hmesh (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1)).1⟩ :
              Euc[d] → ℝ) x -
              (v.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh (Iff.mp
                    (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1)).1).1⟩ :
                Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := rfl

private lemma etaDCellSq_def {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaDCellSq data hmesh hpart p v T =
      (alpha2CellSq data T.1 + alpha4CellSq data T.1) *
        ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((v.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet
              (Iff.mp mem_cellDirichletFacets_iff F.2).1)).1⟩ : Euc[d] → ℝ) x -
              data.gD x) ^ 2 ∂μHE[d - 1] := rfl

private lemma eta0CellSq_def {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (p : ℕ) (ubar : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    eta0CellSq data hmesh hpart p ubar T =
      etaRCellSq data hmesh p ubar T + etaJCellSq data hmesh p ubar T +
        etaNCellSq data hmesh hpart p ubar T +
        data.chiK hmesh * (etaiCellSq data hmesh p ubar T + etaDCellSq data hmesh hpart p ubar T) :=
  rfl

private lemma dgJmp'_apply {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : {q // q ∈ orientedInteriorFacets hmesh})
    {p : ℕ} (z : BrokenDGSpace hmesh p) (x : Euc[d]) :
    dgJmp' hmesh F z x =
      (z.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
          (orientedInteriorFacets_subset hmesh F.2)).1⟩ : Euc[d] → ℝ) x -
        (z.cellPoly ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
          (hmesh.interiorPartner_spec (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ :
          Euc[d] → ℝ) x := rfl

end LocalDefAPI

section PredictionReliability

private lemma sqrt_mul_scale_pair {s a x y : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s * (Real.sqrt x * Real.sqrt y) =
      Real.sqrt ((a ^ 2 * s) * (s * x)) * Real.sqrt (a⁻¹ ^ 2 * y) := by
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hs), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_mul hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le,
    Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  have _ := hx; have _ := hy
  have hsq := Real.mul_self_sqrt hs
  calc s * (Real.sqrt x * Real.sqrt y)
      = (a * a⁻¹) * (Real.sqrt s * Real.sqrt s) * (Real.sqrt x * Real.sqrt y) := by
          rw [mul_inv_cancel₀ ha.ne', one_mul, hsq]
    _ = _ := by ring

private lemma abs_residual_ip_jump_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) {C_pt : ℝ} (hCpt_pos : 0 < C_pt)
    (hw_face_sum :
      let uφ := w1pToBrokenH1 hmesh φ
      let c : {S // S ∈ mesh} → ℝ :=
        fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
      ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
        (alpha3Cell data T2.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])) ≤
        C_pt * brokenEnergyNormSq data hmesh uφ) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ :=
      fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    |∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x *
            ((uφ.facetTrace T1 F.1.2 x - c T1) -
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1])| ≤
      2 * |γ₀| * Real.sqrt (4 * max σ 2 * C_pt) * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
  intro uφ c
  have hsum_i_le := (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.1
  have hterm : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
      (let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
      |∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x *
          ((uφ.facetTrace T1 F.1.2 x - c T1) -
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1]|) ≤
      (let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
      |γ₀| * (Real.sqrt (2 * max σ 2 * alpha4CellSq data T1.1 * I_F) *
          Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
        Real.sqrt (2 * max σ 2 * alpha4CellSq data T2.1 * I_F) *
          Real.sqrt ((alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1]))) := by
    intro F
    dsimp only
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hFp := (hmesh.interiorPartner_spec hF).1
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp hFp).1⟩
    have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2]⟩
    have hj_lp : MemLp (dgJmp' hmesh F ubar) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      memLp_face_continuous ((dg_poly_cont ubar T1).sub (dg_poly_cont ubar T2))
    have htr1 : MemLp (fun x ↦ uφ.facetTrace T1 F.1.2 x - c T1) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (uφ.memLp_facetTrace T1 F.1.2).sub (memLp_const _)
    have htr2 : MemLp (fun x ↦ uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := by
      have h := uφ.memLp_facetTrace T2 (hmesh.interiorPartner F.1).2
      rw [← (hmesh.interiorPartner_spec hF).2.1] at h
      exact h.sub (memLp_const _)
    have hi1 : Integrable (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          (dgJmp' hmesh F ubar x * (uφ.facetTrace T1 F.1.2 x - c T1)))
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (hj_lp.integrable_mul htr1).const_mul _
    have hi2 : Integrable (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          (dgJmp' hmesh F ubar x *
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)))
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (hj_lp.integrable_mul htr2).const_mul _
    have heq_sub : ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x *
            ((uφ.facetTrace T1 F.1.2 x - c T1) -
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1] =
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ((∫ x in simplexFace F.1.1 F.1.2,
              dgJmp' hmesh F ubar x * (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]) -
            (∫ x in simplexFace F.1.1 F.1.2, dgJmp' hmesh F ubar x *
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ∂μHE[d - 1])) := by
      have hpt_eq : (fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            dgJmp' hmesh F ubar x * ((uφ.facetTrace T1 F.1.2 x - c T1) -
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2))) =
          fun x ↦ γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (dgJmp' hmesh F ubar x * (uφ.facetTrace T1 F.1.2 x - c T1)) -
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * (dgJmp' hmesh F ubar x *
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) := by
        ext x; ring
      rw [hpt_eq, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
      ring
    have hsf_pos := div_pos (data.sigmaF_pos hmesh T1.2) (faceDiam_pos hd F.1)
    have ha3_1 := alpha3Cell_pos data T1.2
    have ha3_2 := alpha3Cell_pos data T2.2
    have hdiam1 : cellDiam T1.1 ≤ 2 * σ * faceDiam F.1 :=
      cellDiam_le_mul_faceDiam hd (hmesh.isShapeRegularSimplex T1.2) F.1.2
    have hdiam2 : cellDiam T2.1 ≤ 2 * σ * faceDiam F.1 := by
      rw [← faceDiam_partner hmesh hF]
      exact cellDiam_le_mul_faceDiam hd (hmesh.isShapeRegularSimplex T2.2)
        (hmesh.interiorPartner F.1).2
    have ha1 := alpha3_sq_mul_sigmaF_div_faceDiam_le hd data hmesh T1.2
      (data.sigmaF_le_kMaxCell hmesh T1.2) hdiam1
    have ha2 := alpha3_sq_mul_sigmaF_div_faceDiam_le hd data hmesh T1.2
      (sigmaF_le_kMaxCell_partner data hmesh hF) hdiam2
    have ha4_1 : 0 ≤ alpha4CellSq data T1.1 := mul_nonneg (div_nonneg
      ((data.hkMin_pos T1.1 T1.2).le.trans (data.kMinCell_le_kMaxCell T1.2))
      (diam_closedInterior_pos T1.1).le) (sq_nonneg _)
    have ha4_2 : 0 ≤ alpha4CellSq data T2.1 := mul_nonneg (div_nonneg
      ((data.hkMin_pos T2.1 T2.2).le.trans (data.kMinCell_le_kMaxCell T2.2))
      (diam_closedInterior_pos T2.1).le) (sq_nonneg _)
    have ha1' : alpha3Cell data T1.1 ^ 2 * (data.sigmaF hmesh F.1 / faceDiam F.1) ≤
        2 * max σ 2 * alpha4CellSq data T1.1 :=
      ha1.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left σ 2]) ha4_1)
    have ha2' : alpha3Cell data T2.1 ^ 2 * (data.sigmaF hmesh F.1 / faceDiam F.1) ≤
        2 * max σ 2 * alpha4CellSq data T2.1 :=
      ha2.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left σ 2]) ha4_2)
    have hcs1 := abs_setIntegral_mul_le_sqrt' hj_lp.integrable_sq htr1.integrable_sq
      (hj_lp.integrable_mul htr1)
    have hcs2 := abs_setIntegral_mul_le_sqrt' hj_lp.integrable_sq htr2.integrable_sq
      (hj_lp.integrable_mul htr2)
    have hpair1 := sqrt_mul_scale_pair hsf_pos.le ha3_1
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      (x := ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1])
      (y := ∫ x in simplexFace F.1.1 F.1.2, (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])
    have hpair2 := sqrt_mul_scale_pair hsf_pos.le ha3_2
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      (x := ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1])
      (y := ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])
    rw [heq_sub, abs_mul, abs_mul, abs_of_pos hsf_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ₀)
    calc (data.sigmaF hmesh F.1 / faceDiam F.1) * |(∫ x in simplexFace F.1.1 F.1.2,
            dgJmp' hmesh F ubar x * (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]) -
          ∫ x in simplexFace F.1.1 F.1.2, dgJmp' hmesh F ubar x *
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ∂μHE[d - 1]|
        ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (|∫ x in simplexFace F.1.1 F.1.2,
                dgJmp' hmesh F ubar x * (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]| +
              |∫ x in simplexFace F.1.1 F.1.2, dgJmp' hmesh F ubar x *
                (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ∂μHE[d - 1]|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hsf_pos.le
      _ ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
                (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]) *
              Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
                (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
              Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
                (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]) *
                Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
                  (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2
                    ∂μHE[d - 1])) :=
          mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) hsf_pos.le
      _ = _ := by rw [mul_add, hpair1, hpair2]
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha1'
            (mul_nonneg hsf_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)))) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha2'
            (mul_nonneg hsf_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)))) (Real.sqrt_nonneg _))
  have hi_sum : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
        alpha4CellSq data T1.1 * I_F + alpha4CellSq data T2.1 * I_F) ≤
      2 * ∑ T ∈ mesh.attach, etaiCellSq data hmesh p ubar T := by
    classical
    let g : {S // S ∈ mesh} → MeshSimplex[d] × Fin (d + 1) → ℝ := fun T F ↦
      if hF : F ∈ orientedInteriorFacets hmesh then
        let hFi := orientedInteriorFacets_subset hmesh hF
        let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hFi).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hFi).1).1⟩
        alpha4CellSq data T.1 * ((data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2,
            ((ubar.cellPoly T1 : Euc[d] → ℝ) x - (ubar.cellPoly T2 : Euc[d] → ℝ) x) ^ 2
              ∂μHE[d - 1])
      else 0
    have heq1 : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
        alpha4CellSq data T1.1 * I_F + alpha4CellSq data T2.1 * I_F) =
        g ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
            (orientedInteriorFacets_subset hmesh F.2)).1⟩ F.1 +
          g ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
            (hmesh.interiorPartner_spec (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ F.1 :=
      fun F ↦ by dsimp only [g]; rw [dite_eq_left F.2, dite_eq_left F.2]; rfl
    have hle2 : ∀ T : {S // S ∈ mesh},
        ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g T F ≤
          2 * etaiCellSq data hmesh p ubar T := fun T ↦ by
      rw [etaiCellSq_def, ← mul_assoc, mul_div_cancel₀ _ (by norm_num), Finset.mul_sum,
        ← Finset.sum_attach (cellOrientedInteriorFacets hmesh T.1)]
      refine Finset.sum_le_sum fun F _ ↦ ?_
      have hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp F.2 |>.1
      dsimp only [g]; rw [dite_eq_left hFor]
      have h1 : alpha4CellSq data T.1 ≤ alpha2CellSq data T.1 + alpha4CellSq data T.1 := by
        have hk := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
        have ha2 : 0 ≤ alpha2CellSq data T.1 :=
          div_nonneg (add_nonneg hk (mul_nonneg data.hμ.le (sq_nonneg _)))
            (data.hkMin_pos T.1 T.2).le
        linarith
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (div_nonneg
        (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
          (orientedInteriorFacets_subset hmesh hFor)).1).le
        (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _))
    simp_rw [heq1, sum_orientedInteriorFacets_cell_split hmesh g]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ ↦ hle2 T
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun F _ ↦ hterm F).trans ?_)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hcs_half : ∀ (a b : {q // q ∈ orientedInteriorFacets hmesh} → ℝ),
      (∀ F, 0 ≤ a F) → (∀ F, 0 ≤ b F) →
      ∑ F ∈ (orientedInteriorFacets hmesh).attach, Real.sqrt (a F) * Real.sqrt (b F) ≤
        Real.sqrt (∑ F, a F) * Real.sqrt (∑ F, b F) := fun a b ha hb ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt (a F)) (fun F ↦ Real.sqrt (b F))
    simp_rw [fun F ↦ Real.sq_sqrt (ha F), fun F ↦ Real.sq_sqrt (hb F)] at h
    exact (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_mul (Finset.sum_nonneg fun F _ ↦ ha F) _)
  have hbd1 := hcs_half
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
      2 * max σ 2 * alpha4CellSq data T1.1 * I_F)
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])
    (fun F ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
      have ha4 : 0 ≤ alpha4CellSq data F.1.1 := mul_nonneg (div_nonneg
        ((data.hkMin_pos F.1.1 hT1).le.trans (data.kMinCell_le_kMaxCell hT1))
        (diam_closedInterior_pos F.1.1).le) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg (by positivity) ha4)
        (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hT1).le (faceDiam_pos hd F.1).le)
          (integral_nonneg fun _ ↦ sq_nonneg _)))
    (fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hbd2 := hcs_half
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
      2 * max σ 2 * alpha4CellSq data T2.1 * I_F)
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])
    (fun F ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
      have ha4 : 0 ≤ alpha4CellSq data (hmesh.interiorPartner F.1).1 := mul_nonneg (div_nonneg
        ((data.hkMin_pos _ hT2).le.trans (data.kMinCell_le_kMaxCell hT2))
        (diam_closedInterior_pos _).le) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg (by positivity) ha4)
        (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
          (mem_interiorMeshFacets_iff.mp hF).1).le (faceDiam_pos hd F.1).le)
          (integral_nonneg fun _ ↦ sq_nonneg _)))
    (fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hi_le_tot : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
        2 * max σ 2 * alpha4CellSq data T1.1 * I_F) ≤
      4 * max σ 2 * eta0Sq data hmesh hpart p ubar := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hi_sum.trans
      (mul_le_mul_of_nonneg_left hsum_i_le (zero_le_two : (0 : ℝ) ≤ 2)))
      (by positivity : 0 ≤ 2 * max σ 2)).trans_eq (by ring))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    have ha4 : 0 ≤ alpha4CellSq data (hmesh.interiorPartner F.1).1 := mul_nonneg (div_nonneg
      ((data.hkMin_pos _ hT2).le.trans (data.kMinCell_le_kMaxCell hT2))
      (diam_closedInterior_pos _).le) (sq_nonneg _)
    have hI : 0 ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1] :=
      mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp hF).1).le
        (faceDiam_pos hd F.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
    calc 2 * max σ 2 * alpha4CellSq data F.1.1 * _
        = 2 * max σ 2 * (alpha4CellSq data F.1.1 * _) := by ring
      _ ≤ 2 * max σ 2 * (alpha4CellSq data F.1.1 * _ +
            alpha4CellSq data (hmesh.interiorPartner F.1).1 * _) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg ha4 hI)) (by positivity)
  have hi_le_tot2 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
        2 * max σ 2 * alpha4CellSq data T2.1 * I_F) ≤
      4 * max σ 2 * eta0Sq data hmesh hpart p ubar := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hi_sum.trans
      (mul_le_mul_of_nonneg_left hsum_i_le (zero_le_two : (0 : ℝ) ≤ 2)))
      (by positivity : 0 ≤ 2 * max σ 2)).trans_eq (by ring))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have ha4 : 0 ≤ alpha4CellSq data F.1.1 := mul_nonneg (div_nonneg
      ((data.hkMin_pos _ hT1).le.trans (data.kMinCell_le_kMaxCell hT1))
      (diam_closedInterior_pos _).le) (sq_nonneg _)
    have hI : 0 ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1] :=
      mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hT1).le (faceDiam_pos hd F.1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    calc 2 * max σ 2 * alpha4CellSq data (hmesh.interiorPartner F.1).1 * _
        = 2 * max σ 2 * (alpha4CellSq data (hmesh.interiorPartner F.1).1 * _) := by ring
      _ ≤ 2 * max σ 2 * (alpha4CellSq data F.1.1 * _ +
            alpha4CellSq data (hmesh.interiorPartner F.1).1 * _) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg ha4 hI)) (by positivity)
  have hw1_tot : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) ≤
      C_pt * brokenEnergyNormSq data hmesh uφ := by
    refine (Finset.sum_le_sum fun F _ ↦ le_add_of_nonneg_right ?_).trans hw_face_sum
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hw2_tot : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1]) ≤
      C_pt * brokenEnergyNormSq data hmesh uφ := by
    refine (Finset.sum_le_sum fun F _ ↦ le_add_of_nonneg_left ?_).trans hw_face_sum
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
        Real.sqrt (2 * max σ 2 * alpha4CellSq data T1.1 * I_F) *
            Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
              (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
          Real.sqrt (2 * max σ 2 * alpha4CellSq data T2.1 * I_F) *
            Real.sqrt ((alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])) ≤
      2 * Real.sqrt (4 * max σ 2 * C_pt) * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
    have h4max : 0 ≤ 4 * max σ 2 := by positivity
    calc (∑ F ∈ (orientedInteriorFacets hmesh).attach,
            let hF := orientedInteriorFacets_subset hmesh F.2
            let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
            let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
            let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
              ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
            Real.sqrt (2 * max σ 2 * alpha4CellSq data T1.1 * I_F) *
                Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
                  (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
              Real.sqrt (2 * max σ 2 * alpha4CellSq data T2.1 * I_F) *
                Real.sqrt ((alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
                  (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1]))
        ≤ Real.sqrt (∑ F ∈ (orientedInteriorFacets hmesh).attach,
              let hF := orientedInteriorFacets_subset hmesh F.2
              let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
              let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
                ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
              2 * max σ 2 * alpha4CellSq data T1.1 * I_F) *
            Real.sqrt (∑ F ∈ (orientedInteriorFacets hmesh).attach,
              let hF := orientedInteriorFacets_subset hmesh F.2
              let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
              (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
                (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
          Real.sqrt (∑ F ∈ (orientedInteriorFacets hmesh).attach,
              let hF := orientedInteriorFacets_subset hmesh F.2
              let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
              let I_F := (data.sigmaF hmesh F.1 / faceDiam F.1) *
                ∫ x in simplexFace F.1.1 F.1.2, (dgJmp' hmesh F ubar x) ^ 2 ∂μHE[d - 1]
              2 * max σ 2 * alpha4CellSq data T2.1 * I_F) *
            Real.sqrt (∑ F ∈ (orientedInteriorFacets hmesh).attach,
              let hF := orientedInteriorFacets_subset hmesh F.2
              let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
              (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
                (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1]) := by
          dsimp only; rw [Finset.sum_add_distrib]; exact add_le_add hbd1 hbd2
      _ ≤ Real.sqrt (4 * max σ 2 * eta0Sq data hmesh hpart p ubar) *
            Real.sqrt (C_pt * brokenEnergyNormSq data hmesh uφ) +
          Real.sqrt (4 * max σ 2 * eta0Sq data hmesh hpart p ubar) *
            Real.sqrt (C_pt * brokenEnergyNormSq data hmesh uφ) :=
        add_le_add
          (mul_le_mul (Real.sqrt_le_sqrt hi_le_tot) (Real.sqrt_le_sqrt hw1_tot)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_le_mul (Real.sqrt_le_sqrt hi_le_tot2) (Real.sqrt_le_sqrt hw2_tot)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt (4 * max σ 2 * C_pt) * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
            Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
          rw [Real.sqrt_mul h4max, Real.sqrt_mul hCpt_pos.le, Real.sqrt_mul h4max C_pt]; ring
  rw [← Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg γ₀)).trans_eq (by ring)

private lemma abs_residual_dirichlet_penalty_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) {C_pt : ℝ} (hCpt_pos : 0 < C_pt)
    (hpt : ∀ T : {S // S ∈ mesh},
      let uφ := w1pToBrokenH1 hmesh φ
      let cT := cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
      (alpha3Cell data T.1)⁻¹ ^ 2 * (∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        (uφ.facetTrace T i x - cT) ^ 2 ∂μHE[d - 1]) ≤ C_pt * cellEnergyLocal data uφ T) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ :=
      fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    |∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (dgValD' hmesh hpart F ubar x - data.gD x) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]| ≤
      |γ₀| * Real.sqrt (2 * max σ 2 * C_pt) * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
  classical
  intro uφ c
  have hsum_D_le := (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.2.1
  have hterm : ∀ F ∈ Γ_D.attach,
      (let T1 : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
      |∫ x in simplexFace F.1.1 F.1.2,
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          (dgValD' hmesh hpart F ubar x - data.gD x) *
          (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]|) ≤
      (let T1 : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
      |γ₀| * (Real.sqrt (2 * max σ 2 * alpha4CellSq data T1.1 *
          ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])) *
        Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]))) := fun F _ ↦ by
    dsimp only
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2]⟩
    have hg1 : MemLp (fun x ↦ dgValD' hmesh hpart F ubar x - data.gD x) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (memLp_face_continuous (dg_poly_cont ubar T1)).sub (data.hgD F.1 F.2)
    have hg2 : MemLp (fun x ↦ uφ.facetTrace T1 F.1.2 x - c T1) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (uφ.memLp_facetTrace T1 F.1.2).sub (memLp_const _)
    have hsf_pos := div_pos (data.sigmaF_pos hmesh T1.2) (faceDiam_pos hd F.1)
    have ha3 := alpha3Cell_pos data T1.2
    have hdiam := cellDiam_le_mul_faceDiam hd (hmesh.isShapeRegularSimplex T1.2) F.1.2
    have ha := alpha3_sq_mul_sigmaF_div_faceDiam_le hd data hmesh T1.2
      (data.sigmaF_le_kMaxCell hmesh T1.2) hdiam
    have ha4 : 0 ≤ alpha4CellSq data T1.1 := mul_nonneg (div_nonneg
      ((data.hkMin_pos T1.1 T1.2).le.trans (data.kMinCell_le_kMaxCell T1.2))
      (diam_closedInterior_pos T1.1).le) (sq_nonneg _)
    have ha' : alpha3Cell data T1.1 ^ 2 * (data.sigmaF hmesh F.1 / faceDiam F.1) ≤
        2 * max σ 2 * alpha4CellSq data T1.1 :=
      ha.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left σ 2]) ha4)
    have heq_mul : ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (dgValD' hmesh hpart F ubar x - data.gD x) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] =
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (dgValD' hmesh hpart F ubar x - data.gD x) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq_mul, abs_mul, abs_mul, abs_of_pos hsf_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ₀)
    have hcs := abs_setIntegral_mul_le_sqrt' hg1.integrable_sq hg2.integrable_sq
      (hg1.integrable_mul hg2)
    have hpair := sqrt_mul_scale_pair hsf_pos.le ha3
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      (x := ∫ x in simplexFace F.1.1 F.1.2,
        (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])
      (y := ∫ x in simplexFace F.1.1 F.1.2, (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])
    calc (data.sigmaF hmesh F.1 / faceDiam F.1) *
          |∫ x in simplexFace F.1.1 F.1.2, _ ∂μHE[d - 1]|
        ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) * (Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
            (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1]) *
          Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
            (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])) :=
          mul_le_mul_of_nonneg_left hcs hsf_pos.le
      _ = _ := hpair
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha'
            (mul_nonneg hsf_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))))
            (Real.sqrt_nonneg _)
  have hD_sum : ∑ F ∈ Γ_D.attach,
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        2 * max σ 2 * alpha4CellSq data T1.1 *
          ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])) ≤
      2 * max σ 2 * ∑ T ∈ mesh.attach, etaDCellSq data hmesh hpart p ubar T := by
    rw [Finset.mul_sum]
    have hfib : (∑ F ∈ Γ_D.attach,
          let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
          2 * max σ 2 * alpha4CellSq data T1.1 *
            ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
              (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])) =
        ∑ T ∈ mesh.attach, 2 * max σ 2 * (alpha4CellSq data T.1 *
          ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach,
            (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
              ((ubar.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
                (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp F.2).1)).1⟩ :
                  Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1]) := by
      let gD_fn : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
        if hF : F.1 ∈ mesh then 2 * max σ 2 * alpha4CellSq data F.1 *
          ((data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
            ((ubar.cellPoly ⟨F.1, hF⟩ : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1])
        else 0
      have hL : (∑ F ∈ Γ_D.attach,
            let T1 : {S // S ∈ mesh} :=
              ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
            2 * max σ 2 * alpha4CellSq data T1.1 *
              ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
                (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])) =
          ∑ F ∈ Γ_D, gD_fn F := by
        rw [← Finset.sum_attach Γ_D gD_fn]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        dsimp only [gD_fn]
        split_ifs with hF
        · rfl
        · exact absurd (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1 hF
      rw [hL, ← sum_cellSubset_eq hpart.subset_dirichlet, ← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach (cellDirichletFacets Γ_D T.1)]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hFT : F.1.1 = T.1 := (mem_cellDirichletFacets_iff.mp F.2).2
      have hFm := (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp F.2).1)).1
      dsimp only [gD_fn]; rw [dite_eq_left hFm]; simp [hFT]; ring
    rw [hfib]
    refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [etaDCellSq_def]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun F _ ↦ by
      have hF := hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp F.2).1
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp hF).1).le (faceDiam_pos hd F.1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    have hk := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
    have ha2 : 0 ≤ alpha2CellSq data T.1 :=
      div_nonneg (add_nonneg hk (mul_nonneg data.hμ.le (sq_nonneg _)))
        (data.hkMin_pos T.1 T.2).le
    linarith
  have hw_D : ∑ F ∈ Γ_D.attach,
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) ≤
      C_pt * brokenEnergyNormSq data hmesh uφ := by
    have hfib : (∑ F ∈ Γ_D.attach,
          let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
          (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) =
        ∑ T ∈ mesh.attach, ∑ F ∈ Γ_D.filter (fun q ↦ q.1 = T.1),
          (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace T.1 F.2,
            (uφ.facetTrace T F.2 x - c T) ^ 2 ∂μHE[d - 1] := by
      let gW : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
        if hF : F.1 ∈ mesh then (alpha3Cell data F.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1 F.2,
          (uφ.facetTrace ⟨F.1, hF⟩ F.2 x - c ⟨F.1, hF⟩) ^ 2 ∂μHE[d - 1] else 0
      have hL : (∑ F ∈ Γ_D.attach,
            let T1 : {S // S ∈ mesh} :=
              ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
            (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
              (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) = ∑ F ∈ Γ_D, gW F := by
        rw [← Finset.sum_attach Γ_D gW]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        dsimp only [gW]
        split_ifs with hF
        · rfl
        · exact absurd (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1 hF
      rw [hL, ← sum_cellSubset_eq hpart.subset_dirichlet, ← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr (by ext q; simp) fun F hF ↦ ?_
      have hFT : F.1 = T.1 := (mem_cellDirichletFacets_iff.mp hF).2
      have hFm := (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hF).1)).1
      dsimp only [gW]; rw [dite_eq_left hFm]; simp [hFT]
    rw [hfib]
    calc ∑ T ∈ mesh.attach, ∑ F ∈ Γ_D.filter (fun q ↦ q.1 = T.1),
            (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace T.1 F.2,
              (uφ.facetTrace T F.2 x - c T) ^ 2 ∂μHE[d - 1]
        ≤ ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), (alpha3Cell data T.1)⁻¹ ^ 2 *
            ∫ x in simplexFace T.1 i, (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1] := by
          refine Finset.sum_le_sum fun T _ ↦ cellSubset_face_sum_le
            (fun i ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) Γ_D T _
            fun F _ ↦ le_rfl
      _ = ∑ T ∈ mesh.attach, (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1] := by
          refine Finset.sum_congr rfl fun T _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ T ∈ mesh.attach, C_pt * cellEnergyLocal data uφ T :=
          Finset.sum_le_sum fun T _ ↦ hpt T
      _ = C_pt * brokenEnergyNormSq data hmesh uφ := by
          rw [← Finset.mul_sum, cellEnergyLocal_sum_eq]
  have hcs_sum : ∑ F ∈ Γ_D.attach,
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        Real.sqrt (2 * max σ 2 * alpha4CellSq data T1.1 *
            ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
              (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])) *
          Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])) ≤
      Real.sqrt (2 * max σ 2 * eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (C_pt * brokenEnergyNormSq data hmesh uφ) := by
    have ha_nn : ∀ F : {q // q ∈ Γ_D}, 0 ≤
        2 * max σ 2 * alpha4CellSq data F.1.1 *
          ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1]) := fun F ↦ by
      have hT1 := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1
      have ha4 : 0 ≤ alpha4CellSq data F.1.1 := mul_nonneg (div_nonneg
        ((data.hkMin_pos _ hT1).le.trans (data.kMinCell_le_kMaxCell hT1))
        (diam_closedInterior_pos _).le) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg (by positivity) ha4)
        (mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hT1).le (faceDiam_pos hd F.1).le)
          (integral_nonneg fun _ ↦ sq_nonneg _))
    have hb_nn : ∀ F : {q // q ∈ Γ_D}, 0 ≤
        (alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x -
            c ⟨F.1.1,
              (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) ^ 2
            ∂μHE[d - 1] :=
      fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Γ_D.attach
      (fun F ↦ Real.sqrt (2 * max σ 2 * alpha4CellSq data F.1.1 *
        ((data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (dgValD' hmesh hpart F ubar x - data.gD x) ^ 2 ∂μHE[d - 1])))
      (fun F ↦ Real.sqrt ((alpha3Cell data F.1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x -
          c ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) ^ 2
          ∂μHE[d - 1]))
    simp_rw [fun F ↦ Real.sq_sqrt (ha_nn F), fun F ↦ Real.sq_sqrt (hb_nn F)] at h
    have h1 := (Real.le_sqrt_of_sq_le h).trans_eq
      (Real.sqrt_mul (Finset.sum_nonneg fun F _ ↦ ha_nn F) _)
    refine h1.trans (mul_le_mul
      (Real.sqrt_le_sqrt (hD_sum.trans (mul_le_mul_of_nonneg_left hsum_D_le (by positivity))))
      (Real.sqrt_le_sqrt hw_D) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hcs_sum (abs_nonneg γ₀)).trans_eq ?_
  have h2max : 0 ≤ 2 * max σ 2 := by positivity
  rw [Real.sqrt_mul h2max, Real.sqrt_mul hCpt_pos.le,
    show Real.sqrt (2 * max σ 2 * C_pt) =
      Real.sqrt (2 * max σ 2) * Real.sqrt C_pt from Real.sqrt_mul h2max C_pt]
  ring

/-- **Continuous dual residual bound** (Eq. (4.11)): for every `φ ∈ V_0` and `ubar` solving the
prediction scheme `IsPredictionSol data hmesh hpart γ₀ p ubar`,
`|l(φ) - a(ū_h, φ)| ≤ C * √(η_0^2) * √(a(φ, φ))`, where `C` depends only on
`(d, σ, γ₀)` (independent of `h`, `Q`, `μ`, and `K`). -/
theorem abs_contRhs_sub_brokenContBilinear_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (σ γ₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {p : ℕ}
      {ubar : BrokenDGSpace hmesh p}, IsPredictionSol data hmesh hpart γ₀ p ubar →
      {φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} →
      φ ∈ dirichletZeroSubmodule hmesh hpart →
      |contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ) -
          brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar)
            (w1pToBrokenH1 hmesh φ)| ≤
        C * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh (w1pToBrokenH1 hmesh φ)) := by
  obtain ⟨C_pt, hCpt_pos, hCpt⟩ := exists_prediction_test_bounds d σ
  let K_c : ℝ := Real.sqrt C_pt + 2 * Real.sqrt (2 * C_pt) + Real.sqrt C_pt +
    2 * |γ₀| * Real.sqrt (4 * max σ 2 * C_pt) + |γ₀| * Real.sqrt (2 * max σ 2 * C_pt)
  refine ⟨max 1 K_c, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {Ω mesh Q} hmesh {Γ_D Γ_N} hpart data {p ubar} hubar {φ} hφ ↦ ?_⟩
  have hrep := contRhs_sub_brokenContBilinear_eq data hmesh hpart γ₀ hubar hφ
  dsimp only at hrep
  set uφ := w1pToBrokenH1 hmesh φ
  let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
  have hpt : ∀ T : {S // S ∈ mesh},
      (alpha1Cell data T.1)⁻¹ ^ 2 *
          (∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2) ≤
        C_pt * cellEnergyLocal data uφ T ∧
      (alpha3Cell data T.1)⁻¹ ^ 2 *
          (∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
            (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1]) ≤
        C_pt * cellEnergyLocal data uφ T := fun T ↦ by
    obtain ⟨h1, h2⟩ := hCpt hmesh data φ T
    have ha1 := alpha1Cell_pos data T.2
    have ha3 := alpha3Cell_pos data T.2
    constructor
    · calc (alpha1Cell data T.1)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2
          ≤ (alpha1Cell data T.1)⁻¹ ^ 2 *
              (C_pt * alpha1Cell data T.1 ^ 2 * cellEnergyLocal data uφ T) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = C_pt * cellEnergyLocal data uφ T := by field_simp [ha1.ne']
    · calc (alpha3Cell data T.1)⁻¹ ^ 2 *
              ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
                (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1]
          ≤ (alpha3Cell data T.1)⁻¹ ^ 2 *
              (C_pt * alpha3Cell data T.1 ^ 2 * cellEnergyLocal data uφ T) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = C_pt * cellEnergyLocal data uφ T := by field_simp [ha3.ne']
  have hw_face_sum := sum_orientedInteriorFacets_trace_le data hmesh φ C_pt fun T ↦ (hpt T).2
  have hvol_bd := abs_residual_volume_le hd data hmesh hpart ubar φ hCpt_pos fun T ↦ (hpt T).1
  have hflux_bd := abs_residual_interior_flux_le hd data hmesh hpart ubar φ hCpt_pos hw_face_sum
  have hneu_bd := abs_residual_neumann_le hd data hmesh hpart ubar φ hCpt_pos fun T ↦ (hpt T).2
  have hipen_bd := abs_residual_ip_jump_le hd data hmesh hpart γ₀ ubar φ hCpt_pos hw_face_sum
  have hdpen_bd := abs_residual_dirichlet_penalty_le hd data hmesh hpart γ₀ ubar φ hCpt_pos
    fun T ↦ (hpt T).2
  rw [hrep]
  have habs : ∀ A B C D E : ℝ, |A - B + C - D - E| ≤ |A| + |B| + |C| + |D| + |E| :=
    fun A B C D E ↦ by
      calc |A - B + C - D - E| ≤ |A - B + C - D| + |E| := abs_sub _ _
        _ ≤ |A - B + C| + |D| + |E| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ |A - B| + |C| + |D| + |E| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ |A| + |B| + |C| + |D| + |E| :=
            add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
  calc _ ≤ _ := habs _ _ _ _ _
    _ ≤ K_c * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
        dsimp only [K_c]; linarith [hvol_bd, hflux_bd, hneu_bd, hipen_bd, hdpen_bd]
    _ ≤ max 1 K_c * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
        gcongr; exact le_max_right _ _

/-- **Prediction step reliability** (Eq. (4.1)): for `hd : 2 ≤ d`, `hp : 1 ≤ p`, under piecewise
polynomial Dirichlet data on `Γ_D`, the prediction solution `ubar` satisfies
`‖u - \bar{u}_h‖_{dG}^2 ≤ C * η_0^2`, with `C` depending only on `(d, p, σ, γ₀)`
(strictly independent of `h`, `Q`, `μ`, and `K`). -/
theorem lemma_reliability_sta_reliability (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p)
    (σ γ₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      (∀ b ∈ Γ_D,
        ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gD r (simplexFace b.1 b.2)) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      {ubar : BrokenDGSpace hmesh p} → IsPredictionSol data hmesh hpart γ₀ p ubar →
      dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
        C * eta0Sq data hmesh hpart p ubar := by
  obtain ⟨C_os, hCos_pos, hCos⟩ := exists_oswald_nonconforming_energy_bound d p hd hp σ
  obtain ⟨C_res, hCres_pos, hCres⟩ := abs_contRhs_sub_brokenContBilinear_le d hd σ γ₀
  let C : ℝ := C_os + C_res ^ 2 + 2
  refine ⟨C, by positivity, ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn hgD u hu ubar hubar
  let w_os := oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh ubar) data.gD
  let w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := u - scalarFEToW1p hmesh w_os
  have hw_mem : w ∈ dirichletZeroSubmodule hmesh hpart :=
    sub_oswaldDirichletAvg_mem_dirichletZero hmesh hface hp hpart hu hgD _
  have hu_weak := hu.2 w hw_mem
  let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar
  let ncf : BrokenH1Fun hmesh :=
    brokenDGToBrokenH1 hmesh p ubar - w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w_os)
  let wb : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh w
  have hncf_eq : ncf = wb - err := by
    dsimp only [ncf, err, wb, w]
    rw [map_sub (w1pToBrokenH1 hmesh)]; abel
  have hpyth : brokenEnergyNormSq data hmesh ncf =
      brokenEnergyNormSq data hmesh err -
        2 * (contRhs data hmesh hpart wb -
          brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) wb) +
        brokenEnergyNormSq data hmesh wb := by
    have hsplit : brokenEnergyNormSq data hmesh (wb - err) =
        brokenEnergyNormSq data hmesh err - 2 * brokenContBilinear data hmesh err wb +
          brokenEnergyNormSq data hmesh wb := by
      simp only [brokenEnergyNormSq_def', brokenContBilinear_def']
      have hsub_cell : ∀ T : {S // S ∈ mesh},
          (TauCeti.W1p.value ((wb - err).cell T) : Euc[d] → ℝ) =ᵐ[
            volume.restrict (interior T.1.closedInterior)]
            (fun x ↦ TauCeti.W1p.value (wb.cell T) x - TauCeti.W1p.value (err.cell T) x) ∧
          (TauCeti.W1p.gradient ((wb - err).cell T) : Euc[d] → Euc[d]) =ᵐ[
            volume.restrict (interior T.1.closedInterior)]
            (fun x ↦ TauCeti.W1p.gradient (wb.cell T) x -
              TauCeti.W1p.gradient (err.cell T) x) := fun T ↦ by
        rw [← coe_simplexOpen T.1]
        have hce : (wb - err).cell T = wb.cell T - err.cell T := rfl
        rw [hce]
        exact ⟨TauCeti.W1p.value_sub_ae _ _, by
          rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _⟩
      have hi_ee : ∀ T : {S // S ∈ mesh}, Integrable (fun x ↦
          data.μ * (TauCeti.W1p.value (err.cell T) x * TauCeti.W1p.value (err.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
            TauCeti.W1p.gradient (err.cell T) x⟫)
          (volume.restrict (interior T.1.closedInterior)) := fun T ↦
        integrable_brokenCellInner data hmesh err err T
      have hi_ew : ∀ T : {S // S ∈ mesh}, Integrable (fun x ↦
          data.μ * (TauCeti.W1p.value (err.cell T) x * TauCeti.W1p.value (wb.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
            TauCeti.W1p.gradient (wb.cell T) x⟫)
          (volume.restrict (interior T.1.closedInterior)) := fun T ↦
        integrable_brokenCellInner data hmesh err wb T
      have hi_ww : ∀ T : {S // S ∈ mesh}, Integrable (fun x ↦
          data.μ * (TauCeti.W1p.value (wb.cell T) x * TauCeti.W1p.value (wb.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
            TauCeti.W1p.gradient (wb.cell T) x⟫)
          (volume.restrict (interior T.1.closedInterior)) := fun T ↦
        integrable_brokenCellInner data hmesh wb wb T
      have hcell_eq : ∀ T : {S // S ∈ mesh},
          (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value ((wb - err).cell T) x *
              TauCeti.W1p.value ((wb - err).cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((wb - err).cell T) x),
              TauCeti.W1p.gradient ((wb - err).cell T) x⟫) =
          (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (err.cell T) x * TauCeti.W1p.value (err.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
              TauCeti.W1p.gradient (err.cell T) x⟫) -
          2 * (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (err.cell T) x * TauCeti.W1p.value (wb.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) +
          (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (wb.cell T) x * TauCeti.W1p.value (wb.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) := fun T ↦ by
        have h2ew := integral_const_mul (2 : ℝ) (fun x ↦
          data.μ * (TauCeti.W1p.value (err.cell T) x * TauCeti.W1p.value (wb.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
            TauCeti.W1p.gradient (wb.cell T) x⟫)
            (μ := volume.restrict (interior T.1.closedInterior))
        have hsub := integral_sub (hi_ee T) ((hi_ew T).const_mul (2 : ℝ))
        have hadd := integral_add ((hi_ee T).sub ((hi_ew T).const_mul (2 : ℝ))) (hi_ww T)
        dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
        rw [← h2ew, ← hsub, ← hadd]
        refine integral_congr_ae ?_
        filter_upwards [(hsub_cell T).1, (hsub_cell T).2] with x hxv hxg
        have hsym : ⟪data.cellK T.1 (TauCeti.W1p.gradient (wb.cell T) x),
              TauCeti.W1p.gradient (err.cell T) x⟫ =
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫ :=
          (data.kSymm T.1 T.2 _ _).trans (real_inner_comm _ _)
        rw [hxv, hxg, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
        ring
      simp_rw [hcell_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hbilin : brokenContBilinear data hmesh err wb =
        contRhs data hmesh hpart wb -
          brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) wb := by
      rw [brokenContBilinear_def', brokenContBilinear_def']
      have hi_uw := fun T ↦ integrable_brokenCellInner data hmesh (w1pToBrokenH1 hmesh u) wb T
      have hi_bw := fun T ↦ integrable_brokenCellInner data hmesh
        (brokenDGToBrokenH1 hmesh p ubar) wb T
      have hcell : ∀ T : {S // S ∈ mesh},
          (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (err.cell T) x * TauCeti.W1p.value (wb.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient (err.cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) =
          (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
              TauCeti.W1p.value (wb.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) -
          (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p ubar).cell T) x *
              TauCeti.W1p.value (wb.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p ubar).cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) := fun T ↦ by
        rw [← integral_sub (hi_uw T) (hi_bw T)]
        refine integral_congr_ae ?_
        have hce : err.cell T = (w1pToBrokenH1 hmesh u).cell T -
            (brokenDGToBrokenH1 hmesh p ubar).cell T := rfl
        have hv : (TauCeti.W1p.value (err.cell T) : Euc[d] → ℝ) =ᵐ[
            volume.restrict (interior T.1.closedInterior)]
            fun x ↦ TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x -
              TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p ubar).cell T) x := by
          rw [← coe_simplexOpen T.1, hce]; exact TauCeti.W1p.value_sub_ae _ _
        have hg : (TauCeti.W1p.gradient (err.cell T) : Euc[d] → Euc[d]) =ᵐ[
            volume.restrict (interior T.1.closedInterior)]
            fun x ↦ TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x -
              TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p ubar).cell T) x := by
          rw [← coe_simplexOpen T.1, hce, TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
        filter_upwards [hv, hg] with x hxv hxg
        rw [hxv, hxg, map_sub, inner_sub_left]; ring
      simp_rw [hcell, Finset.sum_sub_distrib]
      have ha_eq : (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
              TauCeti.W1p.value (wb.cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
              TauCeti.W1p.gradient (wb.cell T) x⟫) = contRhs data hmesh hpart wb := by
        change contBilinear data hmesh u w = contRhs data hmesh hpart (w1pToBrokenH1 hmesh w)
        exact hu_weak
      rw [ha_eq]
    rw [hncf_eq, hsplit, hbilin]
  have hres := hCres hmesh hpart data hubar hw_mem
  have hwb_nn : 0 ≤ brokenEnergyNormSq data hmesh wb :=
    brokenEnergyNormSq_nonneg data hmesh wb
  have heta_nn : 0 ≤ eta0Sq data hmesh hpart p ubar :=
    (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.2.2
  have hncf_bd : brokenEnergyNormSq data hmesh ncf ≤
      C_os * data.chiK hmesh * ∑ T ∈ mesh.attach,
        (etaiCellSq data hmesh p ubar T + etaDCellSq data hmesh hpart p ubar T) :=
    hCos hmesh hface hpart data ubar hconn hgD
  have hncf_eta0 : brokenEnergyNormSq data hmesh ncf ≤ C_os * eta0Sq data hmesh hpart p ubar := by
    refine hncf_bd.trans ?_
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ ?_) hCos_pos.le
    obtain ⟨h1, h2, h3, _, _, _⟩ := eta0CellSq_terms_nonneg hd data hmesh hpart p ubar T
    rw [eta0CellSq_def]; linarith
  have hquad : 2 * (contRhs data hmesh hpart wb -
        brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) wb) -
      brokenEnergyNormSq data hmesh wb ≤ C_res ^ 2 * eta0Sq data hmesh hpart p ubar := by
    have h1 : 2 * (contRhs data hmesh hpart wb -
          brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) wb) ≤
        2 * (C_res * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh wb)) :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hres) (by norm_num)
    have h2 : 2 * (C_res * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh wb)) -
        brokenEnergyNormSq data hmesh wb ≤ C_res ^ 2 * eta0Sq data hmesh hpart p ubar := by
      have hsq : Real.sqrt (brokenEnergyNormSq data hmesh wb) ^ 2 =
          brokenEnergyNormSq data hmesh wb := Real.sq_sqrt hwb_nn
      have hesq : Real.sqrt (eta0Sq data hmesh hpart p ubar) ^ 2 =
          eta0Sq data hmesh hpart p ubar := Real.sq_sqrt heta_nn
      nlinarith [sq_nonneg (C_res * Real.sqrt (eta0Sq data hmesh hpart p ubar) -
        Real.sqrt (brokenEnergyNormSq data hmesh wb))]
    linarith
  have herr_br : brokenEnergyNormSq data hmesh err ≤
      (C_os + C_res ^ 2) * eta0Sq data hmesh hpart p ubar := by
    linarith [hpyth, hncf_eta0, hquad]
  have ha24_ge1 : ∀ T : {S // S ∈ mesh},
      1 ≤ alpha2CellSq data T.1 + alpha4CellSq data T.1 := by
    intro T
    have hkmin_pos := data.hkMin_pos T.1 T.2
    have ha2 : 1 ≤ alpha2CellSq data T.1 := by
      rw [alpha2CellSq_def, one_le_div hkmin_pos]
      linarith [mul_nonneg data.hμ.le (sq_nonneg (cellDiam T.1)), data.kMinCell_le_kMaxCell T.2]
    have ha4 : 0 ≤ alpha4CellSq data T.1 := by
      rw [alpha4CellSq_def]
      exact mul_nonneg (div_nonneg (hkmin_pos.le.trans (data.kMinCell_le_kMaxCell T.2))
        (diam_closedInterior_pos T.1).le) (sq_nonneg _)
    linarith
  have hint_jmp : ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      eta0Sq data hmesh hpart p ubar := by
    classical
    have hterm : ∀ (F : MeshSimplex[d] × Fin (d + 1)) (hF : F ∈ orientedInteriorFacets hmesh),
        (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] =
          (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
            ((ubar.cellPoly ⟨F.1, (mem_interiorMeshFacets_iff.mp
                (orientedInteriorFacets_subset hmesh hF)).1⟩ : Euc[d] → ℝ) x -
              (ubar.cellPoly ⟨(hmesh.interiorPartner F).1, (mem_interiorMeshFacets_iff.mp
                (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh hF)).1).1⟩ : Euc[d] → ℝ) x) ^ 2
              ∂μHE[d - 1] := fun F hF ↦ by
      congr 1; refine integral_congr_ae ?_
      have hFi := orientedInteriorFacets_subset hmesh hF
      have hj1 := facetJump_w1pToBrokenH1_interior_ae hmesh u hFi
      have hj2 := facetJump_brokenDGToBrokenH1_ae ubar ⟨F, hF⟩
      have hj_sub := brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u)
        (brokenDGToBrokenH1 hmesh p ubar) F
      filter_upwards [hj_sub, hj1, hj2] with x hxs hx1 hx2
      rw [hxs, hx1, Pi.zero_apply, zero_sub, hx2, dgJmp'_apply]; ring
    let g : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
      if hF : F ∈ orientedInteriorFacets hmesh then
        (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
          ((ubar.cellPoly ⟨F.1, (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh hF)).1⟩ : Euc[d] → ℝ) x -
            (ubar.cellPoly ⟨(hmesh.interiorPartner F).1, (mem_interiorMeshFacets_iff.mp
              (hmesh.interiorPartner_spec
                (orientedInteriorFacets_subset hmesh hF)).1).1⟩ : Euc[d] → ℝ) x) ^ 2
            ∂μHE[d - 1]
      else 0
    have hsum_eq : (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) =
        ∑ T ∈ mesh.attach, (1 / 2 : ℝ) *
          ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach, g F.1 := by
      have hL : (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) =
          ∑ F ∈ orientedInteriorFacets hmesh, g F :=
        Finset.sum_congr rfl fun F hF ↦ by
          rw [hterm F hF]; dsimp only [g]; rw [dite_eq_left hF]
      rw [hL, ← sum_cellOrientedInteriorFacets hmesh g, ← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_attach (cellOrientedInteriorFacets hmesh T.1)]
    rw [hsum_eq]
    refine le_trans (Finset.sum_le_sum fun T _ ↦ ?_)
      (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.1
    rw [etaiCellSq_def]
    have hsum_nn : 0 ≤ ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach, g F.1 := by
      refine Finset.sum_nonneg fun F _ ↦ ?_
      have hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp F.2 |>.1
      dsimp only [g]; rw [dite_eq_left hFor]
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh hFor)).1).le (faceDiam_pos hd F.1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum_eq' : (∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach, g F.1) =
        ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
          let hF := orientedInteriorFacets_subset hmesh
            (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((ubar.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
              (ubar.cellPoly ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ :
                Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp F.2 |>.1
      dsimp only [g]; rw [dite_eq_left hFor]
    rw [← hsum_eq']
    exact mul_le_mul_of_nonneg_right (by linarith [ha24_ge1 T]) hsum_nn
  have hdir_jmp : ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      eta0Sq data hmesh hpart p ubar := by
    classical
    have hterm : ∀ (F : MeshSimplex[d] × Fin (d + 1)) (hF : F ∈ Γ_D),
        (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1] =
          (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
            ((ubar.cellPoly ⟨F.1, (mem_boundaryMeshFacets_iff.mp
                (hpart.subset_dirichlet hF)).1⟩ : Euc[d] → ℝ) x -
              data.gD x) ^ 2 ∂μHE[d - 1] := fun F hF ↦ by
      congr 1; refine integral_congr_ae ?_
      have hFb := hpart.subset_dirichlet hF
      have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
      have hnot : F ∉ interiorMeshFacets Ω mesh := fun h ↦
        (mem_interiorMeshFacets_iff.mp h).2 (mem_boundaryMeshFacets_iff.mp hFb).2
      have hj_sub := brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u)
        (brokenDGToBrokenH1 hmesh p ubar) F
      have hu_tr : (w1pToBrokenH1 hmesh u).facetJump F =ᵐ[
          (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)] data.gD := by
        filter_upwards [hu.1 ⟨F, hF⟩] with x hx
        rw [facetJump_boundary _ hnot hFb]; exact hx
      have hub_tr : (brokenDGToBrokenH1 hmesh p ubar).facetJump F =ᵐ[
          (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
          (ubar.cellPoly ⟨F.1, hT1⟩ : Euc[d] → ℝ) := by
        filter_upwards [facetTrace_brokenDGToBrokenH1_ae ubar ⟨F.1, hT1⟩ F.2] with x hx
        rw [facetJump_boundary _ hnot hFb]; exact hx
      filter_upwards [hj_sub, hu_tr, hub_tr] with x hxs hx1 hx2
      rw [hxs, hx1, hx2]; ring
    let gD : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
      if hF : F ∈ Γ_D then
        (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
          ((ubar.cellPoly ⟨F.1, (mem_boundaryMeshFacets_iff.mp
            (hpart.subset_dirichlet hF)).1⟩ : Euc[d] → ℝ) x - data.gD x) ^ 2 ∂μHE[d - 1]
      else 0
    have hL : (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) =
        ∑ T ∈ mesh.attach, ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach, gD F.1 := by
      have h1 : (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) =
          ∑ F ∈ Γ_D, gD F := Finset.sum_congr rfl fun F hF ↦ by
        rw [hterm F hF]; dsimp only [gD]; rw [dite_eq_left hF]
      rw [h1, ← sum_cellSubset_eq hpart.subset_dirichlet, ← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ (Finset.sum_attach _ _).symm
    rw [hL]
    refine le_trans (Finset.sum_le_sum fun T _ ↦ ?_)
      (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.2.2.1
    rw [etaDCellSq_def]
    have hsum_nn : 0 ≤ ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach, gD F.1 := by
      refine Finset.sum_nonneg fun F _ ↦ ?_
      have hFD := (mem_cellDirichletFacets_iff.mp F.2).1
      dsimp only [gD]; rw [dite_eq_left hFD]
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_dirichlet hFD)).1).le (faceDiam_pos hd F.1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum_eq' : (∑ F ∈ (cellDirichletFacets Γ_D T.1).attach, gD F.1) =
        ∑ F ∈ (cellDirichletFacets Γ_D T.1).attach,
          let hF := hpart.subset_dirichlet (Iff.mp mem_cellDirichletFacets_iff F.2).1
          (data.sigmaF hmesh F.1 / faceDiam F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ((ubar.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
              data.gD x) ^ 2 ∂μHE[d - 1] := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hFD := (mem_cellDirichletFacets_iff.mp F.2).1
      dsimp only [gD]; rw [dite_eq_left hFD]
    rw [← hsum_eq']
    exact le_mul_of_one_le_left hsum_nn (ha24_ge1 T)
  rw [dgEnergyNormSq_def'']
  change brokenEnergyNormSq data hmesh err +
      (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1]) ≤ _
  dsimp only [C]
  linarith [herr_br, hint_jmp, hdir_jmp]

end PredictionReliability

end Papers.arxiv_2611_13588
end
