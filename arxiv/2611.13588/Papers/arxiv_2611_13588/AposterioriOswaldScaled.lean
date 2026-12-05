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

public import Papers.arxiv_2611_13588.AposterioriOswaldComponents

/-!
# Oswald dG Stability and Scaled Residual Test Bounds

This module establishes the Oswald dG-stability and scaled residual test-function bounds required
for the Section 4 a posteriori best-approximation analysis (`exists_oswald_dg_scaled_bounds`,
Eqs. (4.32)–(4.34)), under standard Lean axioms:

1. `‖I_{Os}^0 w_h‖_{E,Ω}^2 + ‖w_h - I_{Os}^0 w_h‖_{dG}^2 ≤ C * χ_K * ‖w_h‖_{dG}^2`,
2. `∑_T (h_T^{-2} ‖z_h‖_T^2 + h_T^{-1} ‖z_h‖_{∂T}^2) ≤ (C / K_{min}) * ‖w_h‖_{dG}^2`,
3. `∑_T (α_{1,T}^{-2} ‖z_h‖_T^2 + α_{3,T}^{-2} ‖z_h‖_{∂T}^2) ≤ C * χ_K * ‖w_h‖_{dG}^2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Oswald dG Stability and Scaled Residual Test Bounds -/

section OswaldDGScaled

private lemma oswald_scaled_h2_bound {d p : ℕ} [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p)
    {σ C_loc C_d : ℝ} {Q : ℝ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w_h : BrokenDGSpace hmesh p)
    (hconn : ∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
      IsFacetConnectedAt Ω mesh (T.principalNode α))
    (hCloc_pos : 0 < C_loc)
    (hloc : ∀ {T : MeshSimplex[d]}, T ∈ mesh →
      ∫ x in T.closedInterior,
        ((brokenDGCellPoly hmesh w_h T).1 x -
          (oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0 :
            Euc[d] → ℝ) x) ^ 2 ≤
      C_loc * (Metric.diam T.closedInterior) ^ d *
        (∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
            (Classical.decPred _) (patchNodeFacets mesh p T),
          (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) *
            ∫ x in simplexFace q.1 q.2,
              ((brokenDGCellPoly hmesh w_h q.1).1 x -
                (brokenDGCellPoly hmesh w_h (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
          ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
            (Classical.decPred _) (patchNodeFacets mesh p T),
          (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) *
            ∫ x in simplexFace q.1 q.2,
              ((brokenDGCellPoly hmesh w_h q.1).1 x - 0) ^ 2 ∂μHE[d - 1]))
    (hCd_ge : 1 ≤ C_d) (hCd_pos : 0 < C_d)
    (hCd : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      Metric.diam T.closedInterior ≤ C_d * Metric.diam (simplexFace T i))
    (hdg_jmp : (data.kMin hmesh / 4) *
      ((∑ F ∈ interiorMeshFacets Ω mesh, (faceDiam F)⁻¹ *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x -
              (brokenDGCellPoly hmesh w_h (hmesh.interiorPartner F).1 : Euc[d] → ℝ) x) ^ 2
              ∂μHE[d - 1]) +
        ∑ F ∈ Γ_D, (faceDiam F)⁻¹ *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGCellPoly hmesh w_h F.1 : Euc[d] → ℝ) x - 0) ^ 2 ∂μHE[d - 1]) ≤
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :
    ∑ T ∈ mesh.attach,
        (cellDiam T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior,
            ((w_h - BrokenDGSpace.conformingToBrokenDG hmesh p
              (oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0)).cellPoly T :
              Euc[d] → ℝ) x ^ 2 ≤
      (4 * (C_loc * C_d ^ (Nat.floor ((2 * σ) ^ d) * d + 1) *
          ((max 1 (Fintype.card (MvPolynomial.PrincipalLattice d p) *
            Nat.floor ((2 * σ) ^ d)) : ℕ) : ℝ)) / data.kMin hmesh) *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
  classical
  set P := brokenDGCellPoly hmesh w_h
  set w₀ := oswaldDirichletAvg hmesh hface hp Γ_D P 0
  set z_h := w_h - BrokenDGSpace.conformingToBrokenDG hmesh p w₀
  set M : ℕ := Nat.floor ((2 * σ) ^ d)
  set C_mult : ℕ := max 1 (Fintype.card (MvPolynomial.PrincipalLattice d p) * M)
  set K_scale : ℝ := C_d ^ (M * d + 1)
  set C_h2 : ℝ := 4 * (C_loc * K_scale * (C_mult : ℝ))
  have hkmin_pos := data.kMin_pos hmesh
  let J_h1 : ℝ :=
    (∑ F ∈ interiorMeshFacets Ω mesh, (faceDiam F)⁻¹ * ∫ x in simplexFace F.1 F.2,
      ((P F.1).1 x - (P (hmesh.interiorPartner F).1).1 x) ^ 2 ∂μHE[d - 1]) +
    ∑ F ∈ Γ_D, (faceDiam F)⁻¹ * ∫ x in simplexFace F.1 F.2,
      ((P F.1).1 x - 0) ^ 2 ∂μHE[d - 1]
  have hJh1_le : J_h1 ≤ (4 / data.kMin hmesh) *
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    calc J_h1 = (4 / data.kMin hmesh) * ((data.kMin hmesh / 4) * J_h1) := by
            field_simp [hkmin_pos.ne']
      _ ≤ (4 / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
          mul_le_mul_of_nonneg_left hdg_jmp (div_nonneg (by norm_num) hkmin_pos.le)
  have hz_eqOn : ∀ T : {S // S ∈ mesh},
      EqOn (z_h.cellPoly T : Euc[d] → ℝ) (fun x ↦ (P T.1).1 x - (w₀ : Euc[d] → ℝ) x)
        T.1.closedInterior := fun T x hx ↦ by
    dsimp only [z_h, P]
    rw [BrokenDGSpace.sub_cellPoly]
    change (w_h.cellPoly T : Euc[d] → ℝ) x -
      ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T : Euc[d] → ℝ) x = _
    rw [scalarFE_cellPoly_eq, brokenDGCellPoly_of_mem hmesh w_h T.2,
      scalarFE_eqOn_closedInterior w₀ T hx]
  have hcomp_diam : ∀ {T : MeshSimplex[d]} (_hT : T ∈ mesh) (q : MeshSimplex[d] × Fin (d + 1)),
      q ∈ patchNodeFacets mesh p T → q.1 ∈ mesh →
      Metric.diam T.closedInterior ≤ C_d ^ M * Metric.diam q.1.closedInterior := by
    intro T hT q hq hqm
    obtain ⟨_, α, hs_f⟩ := mem_patchNodeFacets_iff.mp hq
    let s := T.principalNode α
    have hT_p : T ∈ nodePatch mesh s :=
      mem_nodePatch_iff.mpr ⟨hT, T.principalNode_mem_closedInterior α⟩
    have hq_p : q.1 ∈ nodePatch mesh s := mem_nodePatch_iff.mpr ⟨hqm, hs_f.1⟩
    obtain ⟨l, hl_nd, hl_ch, hl_hd, hl_lt⟩ :=
      exists_nodup_chain_of_reflTransGen (hconn T hT α hT_p hq_p)
    obtain ⟨h1, _⟩ := diam_ratio_of_chain hmesh hCd_ge hCd l hl_ch hl_hd hl_lt
    have hlen : l.length ≤ M :=
      chain_length_le_card_nodePatch' hmesh hl_nd (chain_mem_nodePatch hl_ch hl_hd hT_p)
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCd_ge hlen) Metric.diam_nonneg)
  have hcell_bound : ∀ T ∈ mesh,
      (cellDiam T)⁻¹ ^ 2 * ∫ x in T.closedInterior, ((P T).1 x - (w₀ : Euc[d] → ℝ) x) ^ 2 ≤
        C_loc * K_scale *
          (∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
            ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]) := by
    intro T hT
    have hlocT := hloc hT
    have hT_pos := diam_closedInterior_pos T
    have hweight : ∀ q ∈ patchNodeFacets mesh p T, q.1 ∈ mesh →
        (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
            (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) ≤
          K_scale * (faceDiam q)⁻¹ := fun q hq hqm ↦ by
      have hTp := hcomp_diam hT q hq hqm
      have hqp_pos := diam_closedInterior_pos q.1
      have hfd_pos : 0 < faceDiam q := faceDiam_pos hd q
      have hd2_eq : ((d : ℤ) - 2) = ((d - 2 : ℕ) : ℤ) := by omega
      have hpow_T : (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) ≤
          (C_d ^ M) ^ (d - 2) * (Metric.diam q.1.closedInterior) ^ ((d : ℤ) - 2) := by
        rw [hd2_eq, zpow_natCast, zpow_natCast]
        simpa [mul_pow] using pow_le_pow_left₀ Metric.diam_nonneg hTp (d - 2)
      have hpow_simp : (Metric.diam q.1.closedInterior) ^ ((d : ℤ) - 2) *
          (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) =
          (Metric.diam q.1.closedInterior)⁻¹ := by
        rw [← zpow_add₀ hqp_pos.ne', show ((d : ℤ) - 2) + (1 - (d : ℤ)) = -1 by ring, zpow_neg_one]
      have hinv_le : (Metric.diam q.1.closedInterior)⁻¹ ≤ (faceDiam q)⁻¹ :=
        (inv_le_inv₀ hqp_pos hfd_pos).mpr (diam_simplexFace_le_diam q.1 q.2)
      have hC_le : (C_d ^ M) ^ (d - 2) ≤ K_scale := by
        dsimp only [K_scale]; rw [← pow_mul]; exact pow_le_pow_right₀ hCd_ge (by nlinarith)
      calc (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
            (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ))
          ≤ ((C_d ^ M) ^ (d - 2) * (Metric.diam q.1.closedInterior) ^ ((d : ℤ) - 2)) *
              (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) :=
            mul_le_mul_of_nonneg_right hpow_T (zpow_nonneg hqp_pos.le _)
        _ = (C_d ^ M) ^ (d - 2) * (Metric.diam q.1.closedInterior)⁻¹ := by
            rw [mul_assoc, hpow_simp]
        _ ≤ K_scale * (faceDiam q)⁻¹ :=
            mul_le_mul hC_le hinv_le (inv_nonneg.mpr hqp_pos.le) (pow_nonneg hCd_pos.le _)
    have hpow_d2 : (cellDiam T)⁻¹ ^ 2 * (Metric.diam T.closedInterior) ^ d =
        (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) := by
      rw [cellDiam_def, zpow_sub₀ hT_pos.ne', zpow_natCast, zpow_two, div_eq_inv_mul, inv_pow]
      ring
    let S_i : ℝ := ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
        (Classical.decPred _) (patchNodeFacets mesh p T),
      (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) *
        ∫ x in simplexFace q.1 q.2,
          ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1]
    let S_D : ℝ := ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
        (Classical.decPred _) (patchNodeFacets mesh p T),
      (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ)) *
        ∫ x in simplexFace q.1 q.2, ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]
    calc (cellDiam T)⁻¹ ^ 2 * ∫ x in T.closedInterior, ((P T).1 x - (w₀ : Euc[d] → ℝ) x) ^ 2
        ≤ (cellDiam T)⁻¹ ^ 2 * (C_loc * (Metric.diam T.closedInterior) ^ d * (S_i + S_D)) :=
          mul_le_mul_of_nonneg_left hlocT (sq_nonneg _)
      _ = C_loc * ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) * (S_i + S_D)) := by
          rw [← hpow_d2]; ring
      _ = C_loc * (∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
              (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ))) *
              ∫ x in simplexFace q.1 q.2,
                ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
            ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
              (Metric.diam q.1.closedInterior) ^ (1 - (d : ℤ))) *
              ∫ x in simplexFace q.1 q.2, ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]) := by
          congr 1; dsimp only [S_i, S_D]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_ <;> rw [← mul_assoc]
      _ ≤ C_loc * (∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (K_scale * (faceDiam q)⁻¹) * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
            ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (K_scale * (faceDiam q)⁻¹) *
              ∫ x in simplexFace q.1 q.2, ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun q hq ↦ ?_)
            (Finset.sum_le_sum fun q hq ↦ ?_)) hCloc_pos.le
          · simp only [Finset.mem_filter] at hq
            exact mul_le_mul_of_nonneg_right
              (hweight q hq.1 (mem_patchNodeFacets_iff.mp hq.1).1)
              (integral_nonneg fun _ ↦ sq_nonneg _)
          · simp only [Finset.mem_filter] at hq
            exact mul_le_mul_of_nonneg_right
              (hweight q hq.1 (mem_patchNodeFacets_iff.mp hq.1).1)
              (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = C_loc * K_scale * (∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
            ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ *
              ∫ x in simplexFace q.1 q.2, ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]) := by
          rw [mul_assoc C_loc K_scale]; congr 1
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_ <;> rw [mul_assoc]
  have hS_int : ∀ q ∈ interiorMeshFacets Ω mesh, q.1 ∈ mesh :=
    fun q hq ↦ (mem_interiorMeshFacets_iff.mp hq).1
  have hS_D : ∀ q ∈ Γ_D, q.1 ∈ mesh :=
    fun q hq ↦ (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hq)).1
  have h1 : ∑ T ∈ mesh, ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
          (Classical.decPred _) (patchNodeFacets mesh p T),
        (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
          ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] ≤
      (C_mult : ℝ) * ∑ q ∈ interiorMeshFacets Ω mesh,
        (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
          ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] :=
    sum_patchNodeFacets_filter_le hp hmesh hface (interiorMeshFacets Ω mesh) hS_int _
      (fun q _ ↦ mul_nonneg (inv_nonneg.mpr (faceDiam_nonneg q))
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have h2 : ∑ T ∈ mesh, ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
          (Classical.decPred _) (patchNodeFacets mesh p T),
        (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
          ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1] ≤
      (C_mult : ℝ) * ∑ q ∈ Γ_D,
        (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
          ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1] :=
    sum_patchNodeFacets_filter_le hp hmesh hface Γ_D hS_D _
      (fun q _ ↦ mul_nonneg (inv_nonneg.mpr (faceDiam_nonneg q))
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum_cells : ∑ T ∈ mesh.attach,
        (cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 =
      ∑ T ∈ mesh,
        (cellDiam T)⁻¹ ^ 2 * ∫ x in T.closedInterior, ((P T).1 x - (w₀ : Euc[d] → ℝ) x) ^ 2 := by
    rw [← Finset.sum_attach mesh fun T ↦
      (cellDiam T)⁻¹ ^ 2 * ∫ x in T.closedInterior, ((P T).1 x - (w₀ : Euc[d] → ℝ) x) ^ 2]
    refine Finset.sum_congr rfl fun T _ ↦ congrArg _ ?_
    exact setIntegral_congr_fun (isClosed_closedInterior T.1).measurableSet
      fun x hx ↦ by rw [hz_eqOn T hx]
  calc ∑ T ∈ mesh.attach,
        (cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2
      = ∑ T ∈ mesh,
          (cellDiam T)⁻¹ ^ 2 * ∫ x in T.closedInterior, ((P T).1 x - (w₀ : Euc[d] → ℝ) x) ^ 2 :=
        hsum_cells
    _ ≤ ∑ T ∈ mesh, C_loc * K_scale *
          (∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1] +
            ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]) :=
        Finset.sum_le_sum fun T hT ↦ hcell_bound T hT
    _ = C_loc * K_scale *
          ((∑ T ∈ mesh, ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ interiorMeshFacets Ω mesh)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - (P (hmesh.interiorPartner q).1).1 x) ^ 2 ∂μHE[d - 1]) +
            ∑ T ∈ mesh, ∑ q ∈ @Finset.filter _ (fun q ↦ q ∈ Γ_D)
              (Classical.decPred _) (patchNodeFacets mesh p T),
            (faceDiam q)⁻¹ * ∫ x in simplexFace q.1 q.2,
              ((P q.1).1 x - 0) ^ 2 ∂μHE[d - 1]) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ C_loc * K_scale * ((C_mult : ℝ) * J_h1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [J_h1]; rw [mul_add]; exact add_le_add h1 h2
    _ = (C_loc * K_scale * (C_mult : ℝ)) * J_h1 := by ring
    _ ≤ (C_loc * K_scale * (C_mult : ℝ)) * ((4 / data.kMin hmesh) *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
        mul_le_mul_of_nonneg_left hJh1_le (by positivity)
    _ = (C_h2 / data.kMin hmesh) *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
        dsimp only [C_h2]; ring

private lemma oswald_scaled_alpha_bound {d p : ℕ} [NeZero d] {C_tr C_d C_h2 C_bnd C_l2 : ℝ}
    {σ Q : ℝ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w_h z_h : BrokenDGSpace hmesh p)
    (hCtr_pos : 0 < C_tr) (hCd_pos : 0 < C_d) (hCl2_pos : 0 < C_l2)
    (hh2_zh : ∑ T ∈ mesh.attach,
        (cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
      (C_h2 / data.kMin hmesh) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h))
    (htrace_zh_cell : ∀ T : {S // S ∈ mesh},
      (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
        ((d : ℝ) + 1) * C_tr * C_d *
          ((cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2))
    (hscaled_bnd : ∑ T ∈ mesh.attach,
        ((cellDiam T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      (C_bnd / data.kMin hmesh) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h))
    (hmu_zh : data.μ * ∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
      2 * (1 + C_l2) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :
    ∑ T ∈ mesh.attach,
        ((alpha1Cell data T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      (C_bnd + ((d : ℝ) + 1) * C_tr * C_d * C_h2 +
          (1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2))) *
        data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
  have hkmin_pos := data.kMin_pos hmesh
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hdg_wh_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    dgEnergyNormSq_nonneg data hmesh hpart _
  have inv_min_eq : ∀ {a b : ℝ}, 0 < a → 0 < b → (min a b)⁻¹ = max a⁻¹ b⁻¹ :=
    fun {a b} ha hb ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h)]
    · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h)]
  have ha1_le : ∀ T : {S // S ∈ mesh}, (alpha1Cell data T.1)⁻¹ ^ 2 ≤
      data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 + data.μ := fun T ↦ by
    have hkminc_pos := data.hkMin_pos T.1 T.2
    have hT_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
    have hinv : (alpha1Cell data T.1)⁻¹ =
        max (Real.sqrt (data.kMinCell T.1) / cellDiam T.1) (Real.sqrt data.μ) := by
      rw [alpha1Cell_def, inv_min_eq (div_pos hT_pos (Real.sqrt_pos.mpr hkminc_pos))
        (div_pos zero_lt_one (Real.sqrt_pos.mpr data.hμ)), inv_div, one_div, inv_inv]
    rw [hinv]
    rcases max_cases (Real.sqrt (data.kMinCell T.1) / cellDiam T.1) (Real.sqrt data.μ) with
      ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
    · rw [div_pow, Real.sq_sqrt hkminc_pos.le, div_eq_mul_inv, ← inv_pow]
      have hk := (data.kMinCell_le_kMaxCell T.2).trans (data.cell_le_kMax hmesh T.2)
      have h1 : data.kMinCell T.1 * (cellDiam T.1)⁻¹ ^ 2 ≤
          data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      linarith [data.hμ.le]
    · rw [Real.sq_sqrt data.hμ.le]
      have hkmax_nn : 0 ≤ data.kMax hmesh :=
        (hkmin_pos.trans_le (data.kMin_le_kMax hmesh)).le
      exact le_add_of_nonneg_left (mul_nonneg hkmax_nn (sq_nonneg _))
  have ha3_le : ∀ T : {S // S ∈ mesh}, (alpha3Cell data T.1)⁻¹ ^ 2 ≤
      data.kMax hmesh * (cellDiam T.1)⁻¹ + Real.sqrt (data.μ * data.kMinCell T.1) := fun T ↦ by
    have hkminc_pos := data.hkMin_pos T.1 T.2
    have hT_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
    have hinv : (alpha3Cell data T.1)⁻¹ =
        max (Real.sqrt (data.kMinCell T.1 / cellDiam T.1))
          (Real.sqrt (Real.sqrt (data.μ * data.kMinCell T.1))) := by
      rw [alpha3Cell_def,
        inv_min_eq (Real.sqrt_pos.mpr (div_pos hT_pos hkminc_pos))
          (div_pos zero_lt_one (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
            (mul_pos data.hμ hkminc_pos)))),
        ← Real.sqrt_inv, inv_div, one_div, inv_inv]
    rw [hinv]
    rcases max_cases (Real.sqrt (data.kMinCell T.1 / cellDiam T.1))
        (Real.sqrt (Real.sqrt (data.μ * data.kMinCell T.1))) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
      rw [heq]
    · rw [Real.sq_sqrt (div_nonneg hkminc_pos.le hT_pos.le), div_eq_mul_inv]
      have hk := (data.kMinCell_le_kMaxCell T.2).trans (data.cell_le_kMax hmesh T.2)
      have h1 : data.kMinCell T.1 * (cellDiam T.1)⁻¹ ≤ data.kMax hmesh * (cellDiam T.1)⁻¹ :=
        mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hT_pos.le)
      linarith [Real.sqrt_nonneg (data.μ * data.kMinCell T.1)]
    · rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hkmax_nn : 0 ≤ data.kMax hmesh :=
        (hkmin_pos.trans_le (data.kMin_le_kMax hmesh)).le
      exact le_add_of_nonneg_left (mul_nonneg hkmax_nn (inv_nonneg.mpr hT_pos.le))
  have hcell_a : ∀ T : {S // S ∈ mesh},
      (alpha1Cell data T.1)⁻¹ ^ 2 *
          (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
        (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
      data.kMax hmesh * ((cellDiam T.1)⁻¹ ^ 2 *
          (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
        (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) +
      ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
      (1 + ((d : ℝ) + 1) * C_tr * C_d) *
        (data.μ * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) := by
    intro T
    set L := ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2
    set B := ∑ i : Fin (d + 1),
      ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]
    have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ sq_nonneg _
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hT_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
    have hB_le : (cellDiam T.1)⁻¹ * B ≤
        ((d : ℝ) + 1) * C_tr * C_d * ((cellDiam T.1)⁻¹ ^ 2 * L) := htrace_zh_cell T
    have hB_le' : B ≤ ((d : ℝ) + 1) * C_tr * C_d * ((cellDiam T.1)⁻¹ * L) := by
      have := mul_le_mul_of_nonneg_left hB_le hT_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at this
      calc B ≤ cellDiam T.1 * (((d : ℝ) + 1) * C_tr * C_d * ((cellDiam T.1)⁻¹ ^ 2 * L)) := this
        _ = ((d : ℝ) + 1) * C_tr * C_d * ((cellDiam T.1)⁻¹ * L) := by
            field_simp [hT_pos.ne']
    have hamgm : Real.sqrt (data.μ * data.kMinCell T.1) * ((cellDiam T.1)⁻¹ * L) ≤
        data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 * L + data.μ * L := by
      have hkminc_pos := data.hkMin_pos T.1 T.2
      have hsqrt_eq : Real.sqrt (data.μ * data.kMinCell T.1) * (cellDiam T.1)⁻¹ =
          Real.sqrt data.μ * (Real.sqrt (data.kMinCell T.1) * (cellDiam T.1)⁻¹) := by
        rw [Real.sqrt_mul data.hμ.le]; ring
      have h2ab : 2 * (Real.sqrt data.μ * (Real.sqrt (data.kMinCell T.1) * (cellDiam T.1)⁻¹)) ≤
          data.μ + data.kMinCell T.1 * (cellDiam T.1)⁻¹ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt data.μ - Real.sqrt (data.kMinCell T.1) * (cellDiam T.1)⁻¹) ^ 2 :=
          sq_nonneg _
        have h1 : Real.sqrt data.μ ^ 2 = data.μ := Real.sq_sqrt data.hμ.le
        have h2 : (Real.sqrt (data.kMinCell T.1) * (cellDiam T.1)⁻¹) ^ 2 =
            data.kMinCell T.1 * (cellDiam T.1)⁻¹ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hkminc_pos.le]
        linarith
      have h2ab' : 2 * (Real.sqrt (data.μ * data.kMinCell T.1) * (cellDiam T.1)⁻¹) ≤
          data.μ + data.kMinCell T.1 * (cellDiam T.1)⁻¹ ^ 2 := by
        rw [hsqrt_eq]; exact h2ab
      have ha_nn : 0 ≤ Real.sqrt (data.μ * data.kMinCell T.1) * (cellDiam T.1)⁻¹ := by positivity
      have h1 : Real.sqrt (data.μ * data.kMinCell T.1) * (cellDiam T.1)⁻¹ ≤
          data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 + data.μ := by
        have hk := (data.kMinCell_le_kMaxCell T.2).trans (data.cell_le_kMax hmesh T.2)
        have h_km : data.kMinCell T.1 * (cellDiam T.1)⁻¹ ^ 2 ≤
            data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hk (sq_nonneg _)
        linarith [h2ab', ha_nn, h_km]
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h1 hL_nn).trans_eq (add_mul _ _ _)
    have ha1_L := mul_le_mul_of_nonneg_right (ha1_le T) hL_nn
    have ha3_B := mul_le_mul_of_nonneg_right (ha3_le T) hB_nn
    have hterm2 : Real.sqrt (data.μ * data.kMinCell T.1) * B ≤
        ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 * L + data.μ * L) :=
      (mul_le_mul_of_nonneg_left hB_le' (Real.sqrt_nonneg _)).trans (by
        calc Real.sqrt (data.μ * data.kMinCell T.1) *
              (((d : ℝ) + 1) * C_tr * C_d * ((cellDiam T.1)⁻¹ * L))
            = ((d : ℝ) + 1) * C_tr * C_d *
                (Real.sqrt (data.μ * data.kMinCell T.1) * ((cellDiam T.1)⁻¹ * L)) := by ring
          _ ≤ ((d : ℝ) + 1) * C_tr * C_d *
                (data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 * L + data.μ * L) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity))
    change (alpha1Cell data T.1)⁻¹ ^ 2 * L + (alpha3Cell data T.1)⁻¹ ^ 2 * B ≤ _
    have hkmax_nn : 0 ≤ data.kMax hmesh :=
      (hkmin_pos.trans_le (data.kMin_le_kMax hmesh)).le
    have hterm1 : data.kMax hmesh * (cellDiam T.1)⁻¹ * B ≤
        ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 * L) := by
      calc data.kMax hmesh * (cellDiam T.1)⁻¹ * B
          = data.kMax hmesh * ((cellDiam T.1)⁻¹ * B) := by ring
        _ ≤ data.kMax hmesh * (((d : ℝ) + 1) * C_tr * C_d * ((cellDiam T.1)⁻¹ ^ 2 * L)) :=
            mul_le_mul_of_nonneg_left hB_le hkmax_nn
        _ = ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 * L) := by ring
    linarith
  have hkmax_nn : 0 ≤ data.kMax hmesh :=
    (hkmin_pos.trans_le (data.kMin_le_kMax hmesh)).le
  have hsum1 : data.kMax hmesh * ∑ T ∈ mesh.attach,
        ((cellDiam T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      C_bnd * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    have hchi_eq : data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl
    calc data.kMax hmesh * _
        ≤ data.kMax hmesh * ((C_bnd / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left hscaled_bnd hkmax_nn
      _ = C_bnd * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          rw [hchi_eq]; ring
  have hsum2 : ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * ∑ T ∈ mesh.attach,
        (cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) ≤
      ((d : ℝ) + 1) * C_tr * C_d * C_h2 * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    have hchi_eq : data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl
    have h1 : data.kMax hmesh * ∑ T ∈ mesh.attach, (cellDiam T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
        C_h2 * data.chiK hmesh *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
      calc data.kMax hmesh * _
          ≤ data.kMax hmesh * ((C_h2 / data.kMin hmesh) *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
            mul_le_mul_of_nonneg_left hh2_zh hkmax_nn
        _ = C_h2 * data.chiK hmesh *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
            rw [hchi_eq]; ring
    calc ((d : ℝ) + 1) * C_tr * C_d * _
        ≤ ((d : ℝ) + 1) * C_tr * C_d * (C_h2 * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((d : ℝ) + 1) * C_tr * C_d * C_h2 * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by ring
  have hsum3 : (1 + ((d : ℝ) + 1) * C_tr * C_d) * (data.μ * ∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) ≤
      (1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2)) * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    have h1 := mul_le_mul_of_nonneg_left hmu_zh
      (show 0 ≤ 1 + ((d : ℝ) + 1) * C_tr * C_d by positivity)
    calc (1 + ((d : ℝ) + 1) * C_tr * C_d) * (data.μ * ∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2)
        ≤ (1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) := h1
      _ = ((1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2))) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by ring
      _ ≤ ((1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2))) *
            (data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hdg_wh_nn hchi_ge1) (by positivity)
      _ = (1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2)) * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by ring
  calc ∑ T ∈ mesh.attach,
        ((alpha1Cell data T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])
      ≤ ∑ T ∈ mesh.attach,
          (data.kMax hmesh * ((cellDiam T.1)⁻¹ ^ 2 *
              (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
              ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) +
          ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * (cellDiam T.1)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (1 + ((d : ℝ) + 1) * C_tr * C_d) *
            (data.μ * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2)) :=
        Finset.sum_le_sum fun T _ ↦ hcell_a T
    _ = data.kMax hmesh * (∑ T ∈ mesh.attach,
            ((cellDiam T.1)⁻¹ ^ 2 *
                (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
              (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
                ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])) +
          ((d : ℝ) + 1) * C_tr * C_d * (data.kMax hmesh * ∑ T ∈ mesh.attach,
            (cellDiam T.1)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (1 + ((d : ℝ) + 1) * C_tr * C_d) * (data.μ * ∑ T ∈ mesh.attach,
            ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [← Finset.mul_sum, Finset.sum_add_distrib]
          · rw [← Finset.mul_sum]
            congr 1
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum]
        · rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.mul_sum]
    _ ≤ _ := by linarith [hsum1, hsum2, hsum3]

private lemma oswald_scaled_zh_dg_bound {d p : ℕ} [NeZero d] {C_l2 C_os : ℝ}
    {σ Q : ℝ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh) (hp : 1 ≤ p)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w_h : BrokenDGSpace hmesh p)
    (hCl2_pos : 0 < C_l2)
    (hmu_zh : data.μ * ∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior,
          ((w_h - BrokenDGSpace.conformingToBrokenDG hmesh p
            (oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0)).cellPoly T :
            Euc[d] → ℝ) x ^ 2 ≤
      2 * (1 + C_l2) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h))
    (hkmax_zh : data.kMax hmesh * ∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior,
          ‖(w_h - BrokenDGSpace.conformingToBrokenDG hmesh p
            (oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0)).cellGrad
              T x‖ ^ 2 ≤
      4 * C_os * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :
    dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p
        (w_h - BrokenDGSpace.conformingToBrokenDG hmesh p
          (oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0))) ≤
      (2 * C_l2 + 2 + 4 * C_os + 1) * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
  set P := brokenDGCellPoly hmesh w_h
  set w₀ := oswaldDirichletAvg hmesh hface hp Γ_D P 0
  set z_h := w_h - BrokenDGSpace.conformingToBrokenDG hmesh p w₀
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hdg_wh_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    dgEnergyNormSq_nonneg data hmesh hpart _
  have hw0_w1p_zero := oswaldDirichletAvg_zero_mem_dirichletZero hmesh hface hp hpart P
  have hw0_int_zero : ∀ F ∈ orientedInteriorFacets hmesh,
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)).facetJump F =ᵐ[
        (μHE[d - 1]).restrict (simplexFace F.1 F.2)] 0 := fun F hF ↦
    facetJump_w1pToBrokenH1_interior_ae hmesh (scalarFEToW1p hmesh w₀)
      (orientedInteriorFacets_subset hmesh hF)
  have hw0_dir_zero : ∀ F ∈ Γ_D,
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)).facetJump F =ᵐ[
        (μHE[d - 1]).restrict (simplexFace F.1 F.2)] 0 := fun F hF ↦ by
    have hFb := hpart.subset_dirichlet hF
    have hnot : F ∉ interiorMeshFacets Ω mesh := fun h ↦
      (mem_interiorMeshFacets_iff.mp h).2 (mem_boundaryMeshFacets_iff.mp hFb).2
    have htr := hw0_w1p_zero ⟨F, hF⟩
    filter_upwards [htr] with x htx
    rw [facetJump_boundary _ hnot hFb x]
    exact htx
  have hzh_broken_eq : brokenDGToBrokenH1 hmesh p z_h =
      brokenDGToBrokenH1 hmesh p w_h - w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀) := by
    dsimp only [z_h]; rw [map_sub, brokenDGToBrokenH1_conformingToBrokenDG]
  have hjmp_i : ∀ F ∈ orientedInteriorFacets hmesh,
      ∫ x in simplexFace F.1 F.2,
        ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1] =
      ∫ x in simplexFace F.1 F.2,
        ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := fun F hF ↦ by
    refine integral_congr_ae ?_
    have hsub := brokenH1_facetJump_sub_ae (brokenDGToBrokenH1 hmesh p w_h)
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)) F
    rw [hzh_broken_eq]
    filter_upwards [hsub, hw0_int_zero F hF] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply, sub_zero]
  have hjmp_d : ∀ F ∈ Γ_D,
      ∫ x in simplexFace F.1 F.2,
        ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1] =
      ∫ x in simplexFace F.1 F.2,
        ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := fun F hF ↦ by
    refine integral_congr_ae ?_
    have hsub := brokenH1_facetJump_sub_ae (brokenDGToBrokenH1 hmesh p w_h)
      (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)) F
    rw [hzh_broken_eq]
    filter_upwards [hsub, hw0_dir_zero F hF] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply, sub_zero]
  have hbr_zh : brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p z_h) ≤
      data.μ * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
        data.kMax hmesh * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          ‖z_h.cellGrad T x‖ ^ 2 := by
    rw [brokenEnergyNormSq_def', brokenContBilinear_def']
    calc ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x *
              TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x),
              TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x⟫
        ≤ ∑ T ∈ mesh.attach,
            (data.μ * (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
              data.kMax hmesh * ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2) := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          have hv := value_brokenDGToBrokenH1_ae z_h T
          have hg := gradient_brokenDGToBrokenH1_ae z_h T
          have heq : ∫ x in interior T.1.closedInterior,
                data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x *
                  TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x) +
                ⟪data.cellK T.1 (TauCeti.W1p.gradient
                    ((brokenDGToBrokenH1 hmesh p z_h).cell T) x),
                  TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x⟫ =
              ∫ x in T.1.closedInterior,
                data.μ * (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
                  ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫ := by
            calc ∫ x in interior T.1.closedInterior,
                  data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x *
                    TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x) +
                  ⟪data.cellK T.1 (TauCeti.W1p.gradient
                      ((brokenDGToBrokenH1 hmesh p z_h).cell T) x),
                    TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x⟫
                = ∫ x in (simplexOpen T.1 : Set Euc[d]),
                    data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x *
                      TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x) +
                    ⟪data.cellK T.1 (TauCeti.W1p.gradient
                        ((brokenDGToBrokenH1 hmesh p z_h).cell T) x),
                      TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x⟫ := by
                  conv_lhs => rw [← coe_simplexOpen T.1]
              _ = ∫ x in (simplexOpen T.1 : Set Euc[d]),
                    data.μ * (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
                      ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫ := by
                  refine integral_congr_ae ?_
                  filter_upwards [hv, hg] with x hxv hxg
                  rw [hxv, hxg]; ring
              _ = ∫ x in T.1.closedInterior,
                    data.μ * (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 +
                      ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫ := by
                  rw [coe_simplexOpen T.1,
                    setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
          have hc1_on : IntegrableOn
              (fun x ↦ data.μ * (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) T.1.closedInterior :=
            ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
              (continuous_const.mul ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
                (z_h.cellPoly T).2).1.continuous.pow 2)).continuousOn
          have hc2_on : IntegrableOn
              (fun x ↦ data.kMax hmesh * ‖z_h.cellGrad T x‖ ^ 2) T.1.closedInterior :=
            ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
              (continuous_const.mul ((dg_grad_cont z_h T).norm.pow 2)).continuousOn
          have hk_on : IntegrableOn
              (fun x ↦ ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫)
              T.1.closedInterior :=
            ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
              (((data.cellK T.1).continuous.comp (dg_grad_cont z_h T)).inner
                (dg_grad_cont z_h T)).continuousOn
          rw [heq, integral_add hc1_on hk_on, integral_const_mul]
          refine add_le_add le_rfl ?_
          rw [← integral_const_mul]
          exact setIntegral_mono_on hk_on hc2_on
            (isClosed_closedInterior T.1).measurableSet fun x _ ↦
            (data.hk_bounds T.1 T.2 _).2.trans
              (mul_le_mul_of_nonneg_right (data.cell_le_kMax hmesh T.2) (sq_nonneg _))
      _ = data.μ * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
              (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            data.kMax hmesh * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
              ‖z_h.cellGrad T x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hjmp_le : (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1]) +
        ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2,
            ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    rw [dgEnergyNormSq_def']
    have hbr_nn : 0 ≤ brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p w_h) := by
      rw [brokenEnergyNormSq_def', brokenContBilinear_def']
      refine Finset.sum_nonneg fun T _ ↦ ?_
      have hv := value_brokenDGToBrokenH1_ae w_h T
      have hg := gradient_brokenDGToBrokenH1_ae w_h T
      conv_rhs => rw [← coe_simplexOpen T.1]
      rw [integral_congr_ae (by filter_upwards [hv, hg] with x h1 h2; rw [h1, h2])]
      exact integral_nonneg fun x ↦ add_nonneg (mul_nonneg data.hμ.le (mul_self_nonneg _))
        ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1)
    have heq_sum : (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1]) +
          ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1] =
        (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1]) +
          ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p w_h).facetJump F x) ^ 2 ∂μHE[d - 1] := by
      congr 1
      · exact Finset.sum_congr rfl fun F hF ↦ congrArg _ (hjmp_i F hF)
      · exact Finset.sum_congr rfl fun F hF ↦ congrArg _ (hjmp_d F hF)
    linarith
  rw [dgEnergyNormSq_def', add_assoc]
  calc brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p z_h) +
        ((∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1]) +
          ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2,
              ((brokenDGToBrokenH1 hmesh p z_h).facetJump F x) ^ 2 ∂μHE[d - 1])
      ≤ (2 * (1 + C_l2) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) +
            4 * C_os * data.chiK hmesh *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) +
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
        add_le_add (hbr_zh.trans (add_le_add hmu_zh hkmax_zh)) hjmp_le
    _ ≤ (2 * (1 + C_l2) + 4 * C_os + 1) * data.chiK hmesh *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
        have hle1 : (2 * (1 + C_l2) + 1) *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) ≤
            (2 * (1 + C_l2) + 1) * (data.chiK hmesh *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hdg_wh_nn hchi_ge1) (by positivity)
        linarith
    _ = (2 * C_l2 + 2 + 4 * C_os + 1) * data.chiK hmesh *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by ring

/-- **Oswald dG stability and scaled residual test bounds** (Eqs. (4.32)–(4.34)): for any
`w_h ∈ BrokenDGSpace hmesh p`, with `w₀ = I_{Os}^0 w_h` and `z_h = w_h - w₀`,
1. `‖w₀‖_{E,Ω}^2 + ‖z_h‖_{dG}^2 ≤ C * χ_K * ‖w_h‖_{dG}^2`;
2. `∑_T (h_T^{-2} ‖z_h‖_T^2 + h_T^{-1} ‖z_h‖_{∂T}^2) ≤ (C / K_{min}) * ‖w_h‖_{dG}^2`;
3. `∑_T (α_{1,T}^{-2} ‖z_h‖_T^2 + α_{3,T}^{-2} ‖z_h‖_{∂T}^2) ≤ C * χ_K * ‖w_h‖_{dG}^2`. -/
theorem exists_oswald_dg_scaled_bounds (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))},
      IsBoundaryFacetPartition Ω mesh Γ_D Γ_N →
      ∀ (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (w_h : BrokenDGSpace hmesh p),
      (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
        IsFacetConnectedAt Ω mesh (T.principalNode α)) →
      let w₀ := oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0
      let z_h := w_h - BrokenDGSpace.conformingToBrokenDG hmesh p w₀
      (brokenEnergyNormSq data hmesh (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)) +
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) ≤
        C * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) ∧
      (∑ T ∈ mesh.attach,
          ((cellDiam T.1)⁻¹ ^ 2 *
              (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
              ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
        (C / data.kMin hmesh) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) ∧
      (∑ T ∈ mesh.attach,
          ((alpha1Cell data T.1)⁻¹ ^ 2 *
              (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
              ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
        C * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) := by
  classical
  obtain ⟨C_l2, hCl2_pos, hCl2⟩ := oswald_l2_stability d p hd hp σ
  obtain ⟨C_os, hCos_pos, hCos⟩ := exists_oswald_global_error_bound (d := d) (k := p) hd hp σ
  obtain ⟨C_loc, hCloc_pos, hCloc⟩ := exists_oswald_local_error_bound_diam d p hp σ
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_dg_discrete_trace_inverse d p hd σ
  obtain ⟨C_d0, _, hCd0⟩ := diam_le_mul_diam_simplexFace hd σ
  let C_d : ℝ := max 1 C_d0
  have hCd_ge : 1 ≤ C_d := le_max_left 1 C_d0
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one hCd_ge
  have hCd : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      Metric.diam T.closedInterior ≤ C_d * Metric.diam (simplexFace T i) := fun hσ i ↦
    (hCd0 hσ i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_d0) Metric.diam_nonneg)
  let M : ℕ := Nat.floor ((2 * σ) ^ d)
  let N_nodes : ℕ := Fintype.card (MvPolynomial.PrincipalLattice d p)
  let C_mult : ℕ := max 1 (N_nodes * M)
  let K_scale : ℝ := C_d ^ (M * d + 1)
  let C_h2 : ℝ := 4 * (C_loc * K_scale * (C_mult : ℝ))
  let C_bnd : ℝ := (1 + ((d : ℝ) + 1) * C_tr * C_d) * C_h2
  let C_dg : ℝ := (3 * C_l2 + 2) + (2 + 12 * C_os) + 1
  let C_a : ℝ := C_bnd + ((d : ℝ) + 1) * C_tr * C_d * C_h2 +
    (1 + ((d : ℝ) + 1) * C_tr * C_d) * (2 * (1 + C_l2))
  let C : ℝ := max C_dg (max C_bnd C_a)
  have hcm_pos : (0 : ℝ) < C_mult := Nat.cast_pos.mpr (by omega)
  have hCh2_pos : 0 < C_h2 := by positivity
  have hCbnd_pos : 0 < C_bnd := by positivity
  have hCdg_pos : 0 < C_dg := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hCdg_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data w_h hconn ↦ ?_⟩
  let P := brokenDGCellPoly hmesh w_h
  let w₀ := oswaldDirichletAvg hmesh hface hp Γ_D P 0
  let z_h := w_h - BrokenDGSpace.conformingToBrokenDG hmesh p w₀
  have hgD0 : ∀ b ∈ Γ_D,
      ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn (0 : Euc[d] → ℝ) r (simplexFace b.1 b.2) :=
    fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  obtain ⟨hl2_err, hh1_err⟩ := hCos hmesh hface hpart.subset_dirichlet P 0 hconn hgD0
  have hstab := hCl2 hmesh hface Γ_D P hconn
  obtain ⟨hdg_mu, hdg_kmin, hdg_jmp⟩ := dgEnergyNormSq_ge_components hd hmesh hpart data w_h
  have hkmin_pos := data.kMin_pos hmesh
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi_ge1
  have hdg_wh_nn : 0 ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    dgEnergyNormSq_nonneg data hmesh hpart _
  have hz_eqOn : ∀ T : {S // S ∈ mesh},
      EqOn (z_h.cellPoly T : Euc[d] → ℝ) (fun x ↦ (P T.1).1 x - (w₀ : Euc[d] → ℝ) x)
        T.1.closedInterior := fun T x hx ↦ by
    dsimp only [z_h, P]
    rw [BrokenDGSpace.sub_cellPoly]
    change (w_h.cellPoly T : Euc[d] → ℝ) x -
      ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T : Euc[d] → ℝ) x = _
    rw [scalarFE_cellPoly_eq, brokenDGCellPoly_of_mem hmesh w_h T.2,
      scalarFE_eqOn_closedInterior w₀ T hx]
  have hw_l2_sum : ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2 ≤
      C_l2 * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 := by
    refine hstab.trans_eq (congrArg (C_l2 * ·) ?_)
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    dsimp only [P]; rw [brokenDGCellPoly_of_mem hmesh w_h T.2]
  have hmu_w0 : data.μ * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2 ≤
      C_l2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    (mul_le_mul_of_nonneg_left hw_l2_sum data.hμ.le).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hdg_mu hCl2_pos.le)
  have hmu_zh : data.μ * ∑ T ∈ mesh.attach,
        ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
      2 * (1 + C_l2) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    have hsum_le : ∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
        2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2) := by
      calc ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2
          ≤ ∑ T ∈ mesh.attach,
              (2 * (∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
                2 * (∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2)) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            have hi1 : IntegrableOn
                (fun x ↦ 2 * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2) T.1.closedInterior :=
              ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
                (continuous_const.mul ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
                  (w_h.cellPoly T).2).1.continuous.pow 2)).continuousOn
            have hi2 : IntegrableOn
                (fun x ↦ 2 * (w₀ : Euc[d] → ℝ) x ^ 2) T.1.closedInterior :=
              ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
                (continuousOn_const.mul ((w₀.continuousOn_closure.mono
                  (hmesh.closedInterior_subset_closure T.2)).pow 2))
            have h1 : ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
                ∫ x in T.1.closedInterior,
                  2 * (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2 + 2 * (w₀ : Euc[d] → ℝ) x ^ 2 := by
              refine setIntegral_mono_on
                (ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
                  ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
                    (z_h.cellPoly T).2).1.continuous.pow 2).continuousOn)
                (hi1.add hi2) (isClosed_closedInterior T.1).measurableSet fun x hx ↦ ?_
              rw [hz_eqOn T hx]
              dsimp only [P]; rw [brokenDGCellPoly_of_mem hmesh w_h T.2]
              nlinarith [sq_nonneg ((w_h.cellPoly T : Euc[d] → ℝ) x + (w₀ : Euc[d] → ℝ) x)]
            refine h1.trans_eq ?_
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        _ = 2 * (∑ T ∈ mesh.attach,
              ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc data.μ * ∑ T ∈ mesh.attach,
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2
        ≤ data.μ * (2 * (∑ T ∈ mesh.attach,
              ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le data.hμ.le
      _ = 2 * (data.μ * ∑ T ∈ mesh.attach,
              ∫ x in T.1.closedInterior, (w_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
            2 * (data.μ * ∑ T ∈ mesh.attach,
              ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2) := by ring
      _ ≤ 2 * (1 + C_l2) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          linarith [hdg_mu, hmu_w0]
  let J_h1 : ℝ :=
    (∑ F ∈ interiorMeshFacets Ω mesh, (faceDiam F)⁻¹ * ∫ x in simplexFace F.1 F.2,
      ((P F.1).1 x - (P (hmesh.interiorPartner F).1).1 x) ^ 2 ∂μHE[d - 1]) +
    ∑ F ∈ Γ_D, (faceDiam F)⁻¹ * ∫ x in simplexFace F.1 F.2,
      ((P F.1).1 x - 0) ^ 2 ∂μHE[d - 1]
  have hJh1_le : J_h1 ≤ (4 / data.kMin hmesh) *
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    calc J_h1 = (4 / data.kMin hmesh) * ((data.kMin hmesh / 4) * J_h1) := by
            field_simp [hkmin_pos.ne']
      _ ≤ (4 / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
          mul_le_mul_of_nonneg_left hdg_jmp (div_nonneg (by norm_num) hkmin_pos.le)
  have hz_grad_eq : ∀ T : {S // S ∈ mesh},
      ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2 =
        ∫ x in T.1.closedInterior, ‖gradient ((P T.1).1 - (w₀ : Euc[d] → ℝ)) x‖ ^ 2 := by
    intro T
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
      ← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    have hev : (z_h.cellPoly T : Euc[d] → ℝ) =ᶠ[𝓝 x]
        fun y ↦ (P T.1).1 y - (w₀ : Euc[d] → ℝ) y :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦
        hz_eqOn T (interior_subset hy)
    have hgrad_pt : z_h.cellGrad T x = gradient ((P T.1).1 - (w₀ : Euc[d] → ℝ)) x :=
      congrArg (InnerProductSpace.toDual ℝ Euc[d]).symm hev.fderiv_eq
    rw [hgrad_pt]
  have hh1_zh : ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2 ≤
      (4 * C_os / data.kMin hmesh) *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    calc ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2
        = ∑ T ∈ mesh, ∫ x in T.closedInterior,
            ‖gradient ((P T).1 - (w₀ : Euc[d] → ℝ)) x‖ ^ 2 := by
          rw [← Finset.sum_attach mesh fun T ↦
            ∫ x in T.closedInterior, ‖gradient ((P T).1 - (w₀ : Euc[d] → ℝ)) x‖ ^ 2]
          exact Finset.sum_congr rfl fun T _ ↦ hz_grad_eq T
      _ ≤ C_os * J_h1 := hh1_err
      _ ≤ C_os * ((4 / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left hJh1_le hCos_pos.le
      _ = (4 * C_os / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by ring
  have hkmax_zh : data.kMax hmesh *
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2 ≤
      4 * C_os * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    have hchi_eq : data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl
    have hkmax_nn : 0 ≤ data.kMax hmesh :=
      (hkmin_pos.trans_le (data.kMin_le_kMax hmesh)).le
    calc data.kMax hmesh *
          ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2
        ≤ data.kMax hmesh * ((4 * C_os / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left hh1_zh hkmax_nn
      _ = 4 * C_os * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          rw [hchi_eq]; ring
  have hw0_grad : ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        ‖gradient (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2 ≤
      2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2) +
        2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2) := by
    calc ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          ‖gradient (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2
        ≤ ∑ T ∈ mesh.attach, (2 * (∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2) +
            2 * (∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2)) := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          have hsplit : ∀ x, gradient (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x =
              w_h.cellGrad T x - z_h.cellGrad T x := fun x ↦ by
            have hf := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (w_h.cellPoly T).2).1
            have hg := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (localPolyRep T.2 w₀.toSubmoduleLM).2).1
            have hfd : fderiv ℝ ((w_h.cellPoly T : Euc[d] → ℝ) -
                  (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ)) x =
                fderiv ℝ (w_h.cellPoly T : Euc[d] → ℝ) x -
                  fderiv ℝ (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x :=
              fderiv_sub (hf x) (hg x)
            have hz_eq : z_h.cellGrad T x = w_h.cellGrad T x -
                gradient (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x := by
              dsimp only [z_h]
              rw [BrokenDGSpace.cellGrad_def, BrokenDGSpace.sub_cellPoly]
              change gradient ((w_h.cellPoly T : Euc[d] → ℝ) -
                (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ)) x = _
              simp only [gradient, hfd, map_sub]
              rfl
            rw [hz_eq, sub_sub_cancel]
          have hc1 : Continuous fun x ↦ ‖w_h.cellGrad T x‖ ^ 2 := (dg_grad_cont w_h T).norm.pow 2
          have hc2 : Continuous fun x ↦ ‖z_h.cellGrad T x‖ ^ 2 := (dg_grad_cont z_h T).norm.pow 2
          have hpt : ∀ x, ‖gradient (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2 ≤
              2 * ‖w_h.cellGrad T x‖ ^ 2 + 2 * ‖z_h.cellGrad T x‖ ^ 2 := fun x ↦ by
            rw [hsplit x]
            have hn : ‖w_h.cellGrad T x - z_h.cellGrad T x‖ ^ 2 ≤
                (‖w_h.cellGrad T x‖ + ‖z_h.cellGrad T x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
            linarith [sq_nonneg (‖w_h.cellGrad T x‖ - ‖z_h.cellGrad T x‖)]
          have hi1 : IntegrableOn (fun x ↦ 2 * ‖w_h.cellGrad T x‖ ^ 2) T.1.closedInterior :=
            ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
              (continuous_const.mul hc1).continuousOn
          have hi2 : IntegrableOn (fun x ↦ 2 * ‖z_h.cellGrad T x‖ ^ 2) T.1.closedInterior :=
            ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
              (continuous_const.mul hc2).continuousOn
          refine (setIntegral_mono_on
            (ContinuousOn.integrableOn_compact (isCompact_closedInterior T.1)
              ((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
                (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
                  (localPolyRep T.2 w₀.toSubmoduleLM).2).2 |>.norm.pow 2).continuousOn)
            (hi1.add hi2) (isClosed_closedInterior T.1).measurableSet fun x _ ↦ hpt x).trans_eq ?_
          have hint_eq := integral_add hi1 hi2
          simp only [integral_const_mul] at hint_eq
          exact hint_eq
      _ = 2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2) +
            2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hw0_energy : brokenEnergyNormSq data hmesh (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)) ≤
      (C_l2 + 2 + 8 * C_os) * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    have hchi_eq : data.chiK hmesh = data.kMax hmesh / data.kMin hmesh := rfl
    have hkmax_nn : 0 ≤ data.kMax hmesh :=
      (hkmin_pos.trans_le (data.kMin_le_kMax hmesh)).le
    have hkmax_wh : data.kMax hmesh *
          ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2 ≤
        data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
      have h1 : data.kMax hmesh *
            ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2 =
          data.chiK hmesh * (data.kMin hmesh *
            ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2) := by
        rw [hchi_eq]; field_simp [hkmin_pos.ne']
      rw [h1]; exact mul_le_mul_of_nonneg_left hdg_kmin hchi_nn
    calc brokenEnergyNormSq data hmesh (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀))
        ≤ data.μ * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (w₀ : Euc[d] → ℝ) x ^ 2) +
            data.kMax hmesh * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
              ‖gradient (localPolyRep T.2 w₀.toSubmoduleLM : Euc[d] → ℝ) x‖ ^ 2 :=
          brokenEnergyNormSq_scalarFE_le hmesh data w₀
      _ ≤ C_l2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) +
            data.kMax hmesh * (2 * (∑ T ∈ mesh.attach,
                ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2) +
              2 * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2)) :=
          add_le_add hmu_w0 (mul_le_mul_of_nonneg_left hw0_grad hkmax_nn)
      _ = C_l2 * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) +
            2 * (data.kMax hmesh *
                ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖w_h.cellGrad T x‖ ^ 2) +
            2 * (data.kMax hmesh *
                ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, ‖z_h.cellGrad T x‖ ^ 2) := by ring
      _ ≤ C_l2 * (data.chiK hmesh *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) +
            2 * (data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) +
            2 * (4 * C_os * data.chiK hmesh *
              dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hdg_wh_nn hchi_ge1) hCl2_pos.le)
            (mul_le_mul_of_nonneg_left hkmax_wh zero_le_two))
            (mul_le_mul_of_nonneg_left hkmax_zh zero_le_two)
      _ = (C_l2 + 2 + 8 * C_os) * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by ring
  have hzh_dg : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) ≤
      (2 * C_l2 + 2 + 4 * C_os + 1) * data.chiK hmesh *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    oswald_scaled_zh_dg_bound hmesh hface hp hpart data w_h hCl2_pos hmu_zh hkmax_zh
  -- Part (2): `∑_T (h_T^{-2} ‖z_h‖_T^2 + h_T^{-1} ‖z_h‖_{∂T}^2) ≤ (C / K_{min}) * ‖w_h‖_{dG}^2`
  have hh2_zh : ∑ T ∈ mesh.attach,
        (cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ≤
      (C_h2 / data.kMin hmesh) * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    oswald_scaled_h2_bound hd hp hmesh hface hpart data w_h hconn hCloc_pos
      (fun hT ↦ (hCloc hmesh hface hpart.subset_dirichlet P 0 hT (hconn _ hT) hgD0).1)
      hCd_ge hCd_pos hCd hdg_jmp
  have htrace_zh_cell : ∀ T : {S // S ∈ mesh},
      (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
        ((d : ℝ) + 1) * C_tr * C_d *
          ((cellDiam T.1)⁻¹ ^ 2 * ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) :=
    fun T ↦ by
    have hT_pos := diam_closedInterior_pos T.1
    have hface_i : ∀ i : Fin (d + 1),
        (cellDiam T.1)⁻¹ * ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2
          ∂μHE[d - 1] ≤
        C_tr * C_d * ((cellDiam T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) := fun i ↦ by
      have hfd_pos := faceDiam_pos hd (T.1, i)
      have hcd_le := hCd (hmesh.isShapeRegularSimplex T.2) i
      have hinv_le : (faceDiam (T.1, i))⁻¹ ≤ C_d * (cellDiam T.1)⁻¹ :=
        calc (faceDiam (T.1, i))⁻¹
            = (Metric.diam (simplexFace T.1 i))⁻¹ := rfl
          _ ≤ (Metric.diam T.1.closedInterior / C_d)⁻¹ :=
              inv_anti₀ (div_pos hT_pos hCd_pos)
                ((div_le_iff₀ hCd_pos).mpr (by rw [mul_comm]; exact hcd_le))
          _ = C_d * (cellDiam T.1)⁻¹ := by rw [inv_div, div_eq_mul_inv, cellDiam_def]
      have htr := (hCtr hmesh z_h T).1 i
      calc (cellDiam T.1)⁻¹ * ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2
            ∂μHE[d - 1]
          ≤ (cellDiam T.1)⁻¹ * (C_tr * (faceDiam (T.1, i))⁻¹ *
              ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hT_pos.le)
        _ ≤ (cellDiam T.1)⁻¹ * (C_tr * (C_d * (cellDiam T.1)⁻¹) *
              ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_le hCtr_pos.le)
              (integral_nonneg fun _ ↦ sq_nonneg _)) (inv_nonneg.mpr hT_pos.le)
        _ = C_tr * C_d * ((cellDiam T.1)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) := by ring
    rw [Finset.mul_sum]
    calc ∑ i : Fin (d + 1), (cellDiam T.1)⁻¹ *
          ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]
        ≤ ∑ _i : Fin (d + 1), C_tr * C_d * ((cellDiam T.1)⁻¹ ^ 2 *
            ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hface_i i
      _ = ((d : ℝ) + 1) * C_tr * C_d *
            ((cellDiam T.1)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring
  have hscaled_bnd : ∑ T ∈ mesh.attach,
        ((cellDiam T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      (C_bnd / data.kMin hmesh) *
        dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
    rw [Finset.sum_add_distrib]
    have htr_sum : ∑ T ∈ mesh.attach, (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
        ((d : ℝ) + 1) * C_tr * C_d * ∑ T ∈ mesh.attach, (cellDiam T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun T _ ↦ htrace_zh_cell T
    calc (∑ T ∈ mesh.attach, (cellDiam T.1)⁻¹ ^ 2 *
            ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          ∑ T ∈ mesh.attach, (cellDiam T.1)⁻¹ * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]
        ≤ (1 + ((d : ℝ) + 1) * C_tr * C_d) * ∑ T ∈ mesh.attach, (cellDiam T.1)⁻¹ ^ 2 *
            ∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 := by linarith
      _ ≤ (1 + ((d : ℝ) + 1) * C_tr * C_d) * ((C_h2 / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)) :=
          mul_le_mul_of_nonneg_left hh2_zh (by positivity)
      _ = (C_bnd / data.kMin hmesh) *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          dsimp only [C_bnd]; ring
  have ha_bnd : ∑ T ∈ mesh.attach,
        ((alpha1Cell data T.1)⁻¹ ^ 2 *
            (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2) +
          (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1]) ≤
      C_a * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
    oswald_scaled_alpha_bound hmesh hpart data w_h z_h hCtr_pos hCd_pos hCl2_pos
      hh2_zh htrace_zh_cell hscaled_bnd hmu_zh
  refine ⟨?_, ?_, ?_⟩
  · calc brokenEnergyNormSq data hmesh (w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)) +
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h)
        ≤ C_dg * data.chiK hmesh *
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) := by
          dsimp only [C_dg]; linarith [hw0_energy, hzh_dg]
      _ ≤ C * data.chiK hmesh * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hchi_nn) hdg_wh_nn
  · refine hscaled_bnd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hkmin_pos.le)
      hdg_wh_nn)
  · refine ha_bnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hchi_nn)
      hdg_wh_nn)

end OswaldDGScaled

end Papers.arxiv_2611_13588

end
