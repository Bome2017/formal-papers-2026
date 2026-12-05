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

public import Papers.arxiv_2611_13588.AposterioriOswaldScaled

import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Flux Trace and `H^1` Prediction Test-Function Bounds

This module establishes the weighted harmonic-average flux trace inequality and the local
`H^1`-projection test-function bounds needed for the Section 4 a posteriori reliability and
best-approximation proofs, under standard Lean axioms:

1. **Weighted harmonic-average flux trace inequality** (`exists_weighted_flux_trace_discrete`,
   Eq. (4.35)): `∑_{F ∈ F_i ∪ F_D} (h_F / σ_F) ‖{K ∇_h ξ_h} · n_F‖_F^2 ≤ C ‖K^{1/2} ∇_h ξ_h‖_Ω^2`.
2. **Cell-mean orthogonality and `H^1` prediction test-function bounds** (`cellMeanValue_orthog`,
   `exists_prediction_test_bounds`, Eq. (4.10)): uniform `α_{1,T}` / `α_{3,T}` bounds for
   `φ - Π_0 φ` in terms of the local energy norm on `T`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalPredTestAPI

variable {d : ℕ}

private lemma cellDiam_def' (T : MeshSimplex[d]) :
    cellDiam T = Metric.diam T.closedInterior := rfl

private lemma alpha1Cell_def' {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha1Cell data T =
      min (cellDiam T / Real.sqrt (data.kMinCell T)) (1 / Real.sqrt data.μ) := rfl

private lemma alpha3Cell_def' {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha3Cell data T =
      min (Real.sqrt (cellDiam T / data.kMinCell T))
        (1 / Real.sqrt (Real.sqrt (data.μ * data.kMinCell T))) := rfl

private lemma cellMeanValue_def' (T : MeshSimplex[d]) (g : Euc[d] → ℝ) :
    cellMeanValue T g = (volume.real T.closedInterior)⁻¹ * ∫ x in T.closedInterior, g x := rfl

private lemma sigmaF_not_interior [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∉ interiorMeshFacets Ω mesh) : data.sigmaF hmesh F = data.deltaPlus F := by
  classical
  change (if F ∈ interiorMeshFacets Ω mesh then _ else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hF

end LocalPredTestAPI

/-! ### 1. Weighted Harmonic-Average Flux Trace Inequality -/

section WeightedFluxTrace

private lemma sq_inner_cellK_le' {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (x y : Euc[d]) :
    ⟪data.cellK T x, y⟫ ^ 2 ≤ ⟪data.cellK T x, x⟫ * ⟪data.cellK T y, y⟫ := by
  have hy_nn : 0 ≤ ⟪data.cellK T y, y⟫ :=
    (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans (data.hk_bounds T hT y).1
  by_cases hy0 : ⟪data.cellK T y, y⟫ = 0
  · have hq : ∀ t : ℝ, 0 ≤ ⟪data.cellK T x, x⟫ + 2 * t * ⟪data.cellK T x, y⟫ := fun t ↦ by
      have hnn := (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans
        (data.hk_bounds T hT (x + t • y)).1
      have hexp : ⟪data.cellK T (x + t • y), x + t • y⟫ =
          ⟪data.cellK T x, x⟫ + 2 * t * ⟪data.cellK T x, y⟫ + t ^ 2 * ⟪data.cellK T y, y⟫ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, data.kSymm T hT y x, real_inner_comm y]; ring
      rw [hy0, mul_zero, add_zero] at hexp
      linarith
    have hb0 : ⟪data.cellK T x, y⟫ = 0 := by
      by_contra hne
      have ht := hq (-(⟪data.cellK T x, x⟫ + 1) / (2 * ⟪data.cellK T x, y⟫))
      rw [show 2 * (-(⟪data.cellK T x, x⟫ + 1) / (2 * ⟪data.cellK T x, y⟫)) *
        ⟪data.cellK T x, y⟫ = -(⟪data.cellK T x, x⟫ + 1) by field_simp [hne]] at ht
      linarith
    rw [hb0, hy0]; simp
  · have hy_pos := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    have hnn := (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans
      (data.hk_bounds T hT (x + (-⟪data.cellK T x, y⟫ / ⟪data.cellK T y, y⟫) • y)).1
    have hexp : ⟪data.cellK T (x + (-⟪data.cellK T x, y⟫ / ⟪data.cellK T y, y⟫) • y),
          x + (-⟪data.cellK T x, y⟫ / ⟪data.cellK T y, y⟫) • y⟫ =
        ⟪data.cellK T x, x⟫ - ⟪data.cellK T x, y⟫ ^ 2 / ⟪data.cellK T y, y⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, data.kSymm T hT y x, real_inner_comm y]
      field_simp [hy_pos.ne']; ring
    rw [hexp] at hnn
    exact (div_le_iff₀ hy_pos).mp (sub_nonneg.mp hnn)

private lemma sum_interior_add_dirichlet_le' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (g : MeshSimplex[d] → ℝ) (hg : ∀ T ∈ mesh, 0 ≤ g T) :
    (∑ F ∈ orientedInteriorFacets hmesh, (g F.1 + g (hmesh.interiorPartner F).1)) +
        ∑ F ∈ Γ_D, g F.1 ≤ ((d : ℝ) + 1) * ∑ T ∈ mesh, g T := by
  classical
  rw [sum_orientedInteriorFacets_add_partner hmesh (fun F ↦ g F.1),
    ← sum_cellInteriorFacets Ω mesh (fun p ↦ g p.1),
    ← sum_cellSubset_eq hpart.subset_dirichlet (fun p ↦ g p.1),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hdisj : Disjoint (cellInteriorFacets Ω mesh T) (cellDirichletFacets Γ_D T) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      (mem_interiorMeshFacets_iff.mp (mem_cellInteriorFacets_iff.mp hp1).1).2
        (mem_boundaryMeshFacets_iff.mp
          (hpart.subset_dirichlet (mem_cellDirichletFacets_iff.mp hp2).1)).2
  have hcard : (cellInteriorFacets Ω mesh T ∪ cellDirichletFacets Γ_D T).card ≤ d + 1 :=
    (Finset.card_le_card (s := cellInteriorFacets Ω mesh T ∪ cellDirichletFacets Γ_D T)
      (t := Finset.univ.image (fun i : Fin (d + 1) ↦ (T, i))) fun p hp ↦
      Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext (by
        rcases Finset.mem_union.mp hp with h | h
        · exact (mem_cellInteriorFacets_iff.mp h).2.symm
        · exact (mem_cellDirichletFacets_iff.mp h).2.symm) rfl⟩).trans
      (Finset.card_image_le.trans (by simp))
  rw [show (∑ p ∈ cellInteriorFacets Ω mesh T, g p.1) +
      ∑ p ∈ cellDirichletFacets Γ_D T, g p.1 =
      ((cellInteriorFacets Ω mesh T ∪ cellDirichletFacets Γ_D T).card : ℝ) * g T by
    rw [← Finset.sum_union hdisj, Finset.sum_congr rfl (fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h | h
      · rw [(mem_cellInteriorFacets_iff.mp h).2]
      · rw [(mem_cellDirichletFacets_iff.mp h).2]), Finset.sum_const, nsmul_eq_mul]]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg T hT)

/-- **Weighted harmonic-average flux trace inequality** (Eq. (4.35)): for any
`ξ ∈ BrokenDGSpace hmesh p`,
`∑_{F ∈ F_i ∪ F_D} (h_F / σ_F) ‖{K ∇_h ξ} · n_F‖_F^2 ≤ C * ‖K^{1/2} ∇_h ξ‖_Ω^2`,
with `C` depending only on `(d, p, σ)`. -/
theorem exists_weighted_flux_trace_discrete (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (ξ : BrokenDGSpace hmesh p),
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              (weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
                ⟪data.cellK F.1.1 (ξ.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
                  (orientedInteriorFacets_subset hmesh F.2)).1⟩ x),
                  simplexOutwardNormal F.1.1 F.1.2⟫
                ⟪data.cellK (hmesh.interiorPartner F.1).1 (ξ.cellGrad
                  ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
                    (hmesh.interiorPartner_spec
                      (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
                  simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) +
        (∑ F ∈ Γ_D.attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              ⟪data.cellK F.1.1 (ξ.cellGrad ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
                (hpart.subset_dirichlet F.2)).1⟩ x),
                simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]) ≤
        C * ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (ξ.cellGrad T x), ξ.cellGrad T x⟫ := by
  classical
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_simplicial_poly_face_sq_le d p hd σ
  refine ⟨2 * C_tr * ((d : ℝ) + 1), by positivity,
    fun {Ω mesh Q} hmesh {Γ_D Γ_N} hpart data ξ ↦ ?_⟩
  let E_K : MeshSimplex[d] → ℝ := fun T ↦ if hT : T ∈ mesh then
    ∫ x in T.closedInterior, ⟪data.cellK T (ξ.cellGrad ⟨T, hT⟩ x), ξ.cellGrad ⟨T, hT⟩ x⟫ else 0
  have hEK_nn : ∀ T ∈ mesh, 0 ≤ E_K T := fun T hT ↦ by
    simp only [E_K, dite_eq_left hT]; exact integral_nonneg fun x ↦
      (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans (data.hk_bounds T hT _).1
  have hflux : ∀ {T : {S // S ∈ mesh}} (j : Fin (d + 1)) (n : Euc[d]),
      ∫ x in simplexFace T.1 j, ⟪data.cellK T.1 (ξ.cellGrad T x), n⟫ ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam (T.1, j))⁻¹ * ⟪data.cellK T.1 n, n⟫ * E_K T.1 := fun {T} j n ↦ by
    let q : Euc[d] → ℝ := fun x ↦ ⟪data.cellK T.1 (ξ.cellGrad T x), n⟫
    have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p := by
      rw [show q = fun x ↦ ⟪gradient (ξ.cellPoly T : Euc[d] → ℝ) x, data.cellK T.1 n⟫ from
        funext fun x ↦ data.kSymm T.1 T.2 (ξ.cellGrad T x) n]
      exact poly_inner_grad_mem (ξ.cellPoly T) (data.cellK T.1 n)
    have hint_le : ∫ x in T.1.closedInterior, (q x) ^ 2 ≤ ⟪data.cellK T.1 n, n⟫ * E_K T.1 := by
      have hc1 : Continuous fun x ↦ (q x) ^ 2 :=
        (((data.cellK T.1).continuous.comp (dg_grad_cont ξ T)).inner continuous_const).pow 2
      have hc2 : Continuous fun x ↦ ⟪data.cellK T.1 n, n⟫ *
          ⟪data.cellK T.1 (ξ.cellGrad T x), ξ.cellGrad T x⟫ := continuous_const.mul
        (((data.cellK T.1).continuous.comp (dg_grad_cont ξ T)).inner (dg_grad_cont ξ T))
      refine (setIntegral_mono_on (ContinuousOn.integrableOn_compact
        (isCompact_closedInterior T.1) hc1.continuousOn) (ContinuousOn.integrableOn_compact
        (isCompact_closedInterior T.1) hc2.continuousOn)
        (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_).trans_eq ?_
      · rw [mul_comm]; exact sq_inner_cellK_le' data T.2 (ξ.cellGrad T x) n
      · rw [integral_const_mul]; simp only [E_K, dite_eq_left T.2]
    calc ∫ x in simplexFace T.1 j, (q x) ^ 2 ∂μHE[d - 1]
        ≤ C_tr * (faceDiam (T.1, j))⁻¹ * ∫ x in T.1.closedInterior, (q x) ^ 2 :=
          hCtr (hmesh.isShapeRegularSimplex T.2) j hq_mem
      _ ≤ C_tr * (faceDiam (T.1, j))⁻¹ * (⟪data.cellK T.1 n, n⟫ * E_K T.1) :=
          mul_le_mul_of_nonneg_left hint_le
            (mul_nonneg hCtr_pos.le (inv_nonneg.mpr (faceDiam_pos hd (T.1, j)).le))
      _ = _ := by ring
  have hAint_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
          (weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
            ⟪data.cellK F.1.1 (ξ.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh F.2)).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫
            ⟪data.cellK (hmesh.interiorPartner F.1).1 (ξ.cellGrad
              ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
                (hmesh.interiorPartner_spec
                  (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1] ≤
      2 * C_tr * ∑ F ∈ orientedInteriorFacets hmesh,
        (E_K F.1 + E_K (hmesh.interiorPartner F).1) := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      E_K F.1 + E_K (hmesh.interiorPartner F).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, hT1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1, hT2⟩
    let nF := simplexOutwardNormal F.1.1 F.1.2
    let A1 := fun x ↦ ⟪data.cellK T1.1 (ξ.cellGrad T1 x), nF⟫
    let A2 := fun x ↦ ⟪data.cellK T2.1 (ξ.cellGrad T2 x), nF⟫
    have hA1_c : Continuous A1 :=
      ((data.cellK T1.1).continuous.comp (dg_grad_cont ξ T1)).inner continuous_const
    have hA2_c : Continuous A2 :=
      ((data.cellK T2.1).continuous.comp (dg_grad_cont ξ T2)).inner continuous_const
    have havg_c : Continuous fun x ↦ weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
        (A1 x) (A2 x) :=
      (continuous_const.mul hA1_c).add (continuous_const.mul hA2_c)
    have havg_sq : ∫ x in simplexFace F.1.1 F.1.2,
          (weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1) (A1 x) (A2 x)) ^ 2
            ∂μHE[d - 1] ≤
        2 * (data.omegaPlus hmesh F.1 ^ 2 *
            (∫ x in simplexFace F.1.1 F.1.2, (A1 x) ^ 2 ∂μHE[d - 1]) +
          data.omegaMinus hmesh F.1 ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (A2 x) ^ 2 ∂μHE[d - 1]) := by
      have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
        ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2]⟩
      have hi1 : IntegrableOn (fun x ↦ (A1 x) ^ 2) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
        (memLp_face_continuous hA1_c).integrable_sq
      have hi2 : IntegrableOn (fun x ↦ (A2 x) ^ 2) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
        (memLp_face_continuous hA2_c).integrable_sq
      have hi_avg : IntegrableOn (fun x ↦ (weightedAvg (data.deltaPlus F.1)
          (data.deltaMinus hmesh F.1) (A1 x) (A2 x)) ^ 2)
          (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
        (memLp_face_continuous havg_c).integrable_sq
      have hi_rhs : IntegrableOn (fun x ↦ 2 * (data.omegaPlus hmesh F.1 ^ 2 * (A1 x) ^ 2 +
          data.omegaMinus hmesh F.1 ^ 2 * (A2 x) ^ 2))
          (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
        ((hi1.const_mul _).add (hi2.const_mul _)).const_mul 2
      refine (setIntegral_mono_on hi_avg hi_rhs
        (measurableSet_simplexFace F.1.1 F.1.2) fun x _ ↦ ?_).trans_eq ?_
      · change (data.omegaPlus hmesh F.1 * A1 x + data.omegaMinus hmesh F.1 * A2 x) ^ 2 ≤
          2 * (data.omegaPlus hmesh F.1 ^ 2 * (A1 x) ^ 2 +
            data.omegaMinus hmesh F.1 ^ 2 * (A2 x) ^ 2)
        nlinarith [sq_nonneg (data.omegaPlus hmesh F.1 * A1 x -
          data.omegaMinus hmesh F.1 * A2 x)]
      · rw [integral_const_mul (μ := (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) (2 : ℝ),
          integral_add (hi1.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul]
    have htr1 := hflux (T := T1) F.1.2 nF
    have htr2 : ∫ x in simplexFace F.1.1 F.1.2, (A2 x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam F.1)⁻¹ * data.deltaMinus hmesh F.1 * E_K T2.1 := by
      have h := hflux (T := T2) (hmesh.interiorPartner F.1).2 nF
      rw [← (hmesh.interiorPartner_spec hF).2.1, faceDiam_partner hmesh hF] at h; exact h
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1
    have hw_sum := data.sigmaF_interior_weighted_sq hmesh hF
    have hw1_nn := mul_nonneg (sq_nonneg (data.omegaPlus hmesh F.1)) (data.deltaPlus_pos hT1).le
    have hw2_nn :=
      mul_nonneg (sq_nonneg (data.omegaMinus hmesh F.1)) (data.deltaMinus_pos hmesh hF).le
    have hw1_le : data.omegaPlus hmesh F.1 ^ 2 * data.deltaPlus F.1 / data.sigmaF hmesh F.1 ≤ 1 :=
      (div_le_one hsig).mpr (by linarith)
    have hw2_le : data.omegaMinus hmesh F.1 ^ 2 * data.deltaMinus hmesh F.1 /
        data.sigmaF hmesh F.1 ≤ 1 := (div_le_one hsig).mpr (by linarith)
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2,
            (weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1) (A1 x) (A2 x)) ^ 2
              ∂μHE[d - 1]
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
      _ = 2 * C_tr * (E_K F.1.1 + E_K (hmesh.interiorPartner F.1).1) := by ring
  have hAdir_le : ∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK F.1.1 (ξ.cellGrad ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
              (hpart.subset_dirichlet F.2)).1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] ≤
      2 * C_tr * ∑ F ∈ Γ_D, E_K F.1 := by
    rw [← Finset.sum_attach Γ_D fun F ↦ E_K F.1, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hFb := hpart.subset_dirichlet F.2; have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
    have htr := hflux (T := ⟨F.1.1, hT1⟩) F.1.2 (simplexOutwardNormal F.1.1 F.1.2)
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    have hsig_eq : data.sigmaF hmesh F.1 = data.deltaPlus F.1 := sigmaF_not_interior data hnot
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) * ∫ x in simplexFace F.1.1 F.1.2,
            ⟪data.cellK F.1.1 (ξ.cellGrad ⟨F.1.1, hT1⟩ x),
              simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
        ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) *
            (C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K F.1.1) :=
          mul_le_mul_of_nonneg_left htr (div_nonneg hdiam.le hsig.le)
      _ = C_tr * E_K F.1.1 := by
            rw [hsig_eq]; have hd_pos := data.deltaPlus_pos hT1; field_simp [hd_pos.ne', hdiam.ne']
      _ ≤ 2 * C_tr * E_K F.1.1 := by nlinarith [hCtr_pos, hEK_nn _ hT1]
  have hsum_EK : ∑ T ∈ mesh, E_K T =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (ξ.cellGrad T x), ξ.cellGrad T x⟫ := by
    rw [← Finset.sum_attach mesh E_K]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [E_K, dite_eq_left T.2]
    exact setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1).symm
  calc _ ≤ 2 * C_tr * ((∑ F ∈ orientedInteriorFacets hmesh,
            (E_K F.1 + E_K (hmesh.interiorPartner F).1)) + ∑ F ∈ Γ_D, E_K F.1) := by
          linarith [hAint_le, hAdir_le]
    _ ≤ 2 * C_tr * (((d : ℝ) + 1) * ∑ T ∈ mesh, E_K T) :=
          mul_le_mul_of_nonneg_left (sum_interior_add_dirichlet_le' hmesh hpart E_K hEK_nn)
            (by positivity)
    _ = 2 * C_tr * ((d : ℝ) + 1) * ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (ξ.cellGrad T x), ξ.cellGrad T x⟫ := by
          rw [hsum_EK]; ring

end WeightedFluxTrace

/-! ### 2. Cell-Mean Orthogonality and `H^1` Prediction Test-Function Bounds -/

section PredictionTestBounds

/-- **Cell-mean orthogonality** (Eq. (4.9)): for `g, φ ∈ L^2(T)`,
`∫_T g (φ - Π_0 φ) = ∫_T (g - Π_0 g) (φ - Π_0 φ)`. -/
theorem cellMeanValue_orthog {d : ℕ} [NeZero d] (T : MeshSimplex[d])
    {g φ : Euc[d] → ℝ} (hg : MemLp g 2 (volume.restrict T.closedInterior))
    (hφ : MemLp φ 2 (volume.restrict T.closedInterior)) :
    ∫ x in T.closedInterior, g x * (φ x - cellMeanValue T φ) =
      ∫ x in T.closedInterior,
        (g x - cellMeanValue T g) * (φ x - cellMeanValue T φ) := by
  have hvol_pos : 0 < volume.real T.closedInterior := by
    rw [← measureReal_congr (ae_eq_volume_interior_closedInterior T)]
    exact ENNReal.toReal_pos (by
      rw [← coe_simplexOpen T]; exact volume_simplexOpens_ne_zero T)
      (by rw [← coe_simplexOpen T]; exact (isBounded_simplexOpens T).measure_lt_top.ne)
  have hfin : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T).measure_lt_top⟩
  have hconst_φ : MemLp (fun _ : Euc[d] ↦ cellMeanValue T φ) 2 (volume.restrict T.closedInterior) :=
    memLp_const (cellMeanValue T φ)
  have hconst_g : MemLp (fun _ : Euc[d] ↦ cellMeanValue T g) 2 (volume.restrict T.closedInterior) :=
    memLp_const (cellMeanValue T g)
  have hφ_sub : MemLp (fun x ↦ φ x - cellMeanValue T φ) 2 (volume.restrict T.closedInterior) :=
    hφ.sub hconst_φ
  have hzero : ∫ x in T.closedInterior, (φ x - cellMeanValue T φ) = 0 := by
    rw [integral_sub (hφ.integrable one_le_two) (hconst_φ.integrable one_le_two),
      setIntegral_const, smul_eq_mul, cellMeanValue_def']
    field_simp [hvol_pos.ne']; ring
  have hint1 : IntegrableOn (fun x ↦ g x * (φ x - cellMeanValue T φ)) T.closedInterior volume :=
    hg.integrable_mul hφ_sub
  have hint2 : IntegrableOn (fun x ↦ cellMeanValue T g * (φ x - cellMeanValue T φ))
      T.closedInterior volume :=
    hconst_g.integrable_mul hφ_sub
  have heq_pt : (fun x ↦ (g x - cellMeanValue T g) * (φ x - cellMeanValue T φ)) =
      fun x ↦ g x * (φ x - cellMeanValue T φ) - cellMeanValue T g * (φ x - cellMeanValue T φ) := by
    ext x; ring
  rw [heq_pt, integral_sub hint1 hint2, integral_const_mul, hzero, mul_zero, sub_zero]

/-- **Local `H^1` prediction test-function bounds** (Eq. (4.10)): for any `φ ∈ W^{1,2}(Ω)` and
cell `T ∈ mesh`, with `φ_T = φ|_T` and `c = Π_0 φ_T`,
1. `‖φ_T - c‖_T^2 ≤ C * α_{1,T}^2 * (μ ‖φ_T‖_T^2 + ‖K_T^{1/2} ∇φ_T‖_T^2)`;
2. `‖φ_T - c‖_{∂T}^2 ≤ C * α_{3,T}^2 * (μ ‖φ_T‖_T^2 + ‖K_T^{1/2} ∇φ_T‖_T^2)`,
with `C` depending only on `(d, σ)`. -/
theorem exists_prediction_test_bounds (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q)
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
      (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}),
      let u_h := w1pToBrokenH1 hmesh φ
      let φ_T := u_h.cell T
      let c := cellMeanValue T.1 (TauCeti.W1p.value φ_T)
      let e_loc := data.μ * (∫ x in interior T.1.closedInterior, (TauCeti.W1p.value φ_T x) ^ 2) +
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient φ_T x), TauCeti.W1p.gradient φ_T x⟫
      (∫ x in T.1.closedInterior, (TauCeti.W1p.value φ_T x - c) ^ 2 ≤
        C * (alpha1Cell data T.1) ^ 2 * e_loc) ∧
      (∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          (u_h.facetTrace T i x - c) ^ 2 ∂μHE[d - 1] ≤
        C * (alpha3Cell data T.1) ^ 2 * e_loc) := by
  let σ₀ : ℝ := max σ 2
  let C_p : ℝ := max (σ₀ ^ d) 1
  let C_tr_bd : ℝ := ((d : ℝ) + 1) * σ₀ * max (d : ℝ) 2 * (1 + C_p) * C_p
  let C : ℝ := max (C_p ^ 2) C_tr_bd
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hCp_ge1 : 1 ≤ C_p := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {Ω mesh Q} hmesh {Γ_D Γ_N} data φ T ↦ ?_⟩
  let u_h := w1pToBrokenH1 hmesh φ
  let φ_T := u_h.cell T
  let c := cellMeanValue T.1 (TauCeti.W1p.value φ_T)
  let e_loc := data.μ * (∫ x in interior T.1.closedInterior, (TauCeti.W1p.value φ_T x) ^ 2) +
    ∫ x in interior T.1.closedInterior,
      ⟪data.cellK T.1 (TauCeti.W1p.gradient φ_T x), TauCeti.W1p.gradient φ_T x⟫
  have hσ := hmesh.isShapeRegularSimplex T.2
  have h2σ := two_le_of_isShapeRegularSimplex hσ
  have hσ_le : σ ≤ σ₀ := le_max_left σ 2
  have hσ_pos : 0 < σ := by linarith
  have hmu_pos := data.hμ
  have hkminc_pos := data.hkMin_pos T.1 T.2
  have hT_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
  have hfin : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have hfin_cl : IsFiniteMeasure (volume.restrict T.1.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T.1).measure_lt_top⟩
  have he_mu : data.μ * ∫ x in interior T.1.closedInterior, (TauCeti.W1p.value φ_T x) ^ 2 ≤
      e_loc := by
    refine le_add_of_nonneg_right (integral_nonneg fun x ↦ ?_)
    exact (mul_nonneg hkminc_pos.le (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1
  have he_grad : data.kMinCell T.1 *
        ∫ x in interior T.1.closedInterior, ‖TauCeti.W1p.gradient φ_T x‖ ^ 2 ≤ e_loc := by
    have h1 : data.kMinCell T.1 *
          ∫ x in interior T.1.closedInterior, ‖TauCeti.W1p.gradient φ_T x‖ ^ 2 ≤
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient φ_T x), TauCeti.W1p.gradient φ_T x⟫ := by
      rw [← integral_const_mul]
      have hg_lp : MemLp (TauCeti.W1p.gradient φ_T : Euc[d] → Euc[d]) 2
          (volume.restrict (interior T.1.closedInterior)) := by
        rw [← coe_simplexOpen T.1]; exact Lp.memLp _
      have hk_lp : IntegrableOn (fun x ↦
          ⟪data.cellK T.1 (TauCeti.W1p.gradient φ_T x), TauCeti.W1p.gradient φ_T x⟫)
          (interior T.1.closedInterior) volume := by
        have hcomp : MemLp (fun x ↦ data.cellK T.1 (TauCeti.W1p.gradient φ_T x)) 2
            (volume.restrict (interior T.1.closedInterior)) :=
          hg_lp.continuousLinearMap_comp (data.cellK T.1)
        exact (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
          (hcomp.toLp _) (hg_lp.toLp _)).congr (by
            filter_upwards [hcomp.coeFn_toLp, hg_lp.coeFn_toLp] with x h1 h2
            rw [h1, h2, real_inner_comm])
      exact setIntegral_mono_on ((hg_lp.norm.integrable_sq).const_mul _) hk_lp
        isOpen_interior.measurableSet fun x _ ↦ (data.hk_bounds T.1 T.2 _).1
    have hmu_nn : 0 ≤ data.μ * ∫ x in interior T.1.closedInterior,
        (TauCeti.W1p.value φ_T x) ^ 2 :=
      mul_nonneg hmu_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have he_nn : 0 ≤ e_loc := by
    have hmu_nn : 0 ≤ data.μ * ∫ x in interior T.1.closedInterior,
        (TauCeti.W1p.value φ_T x) ^ 2 :=
      mul_nonneg hmu_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hgrad_norm_sq : ‖TauCeti.W1p.gradient φ_T‖ ^ 2 =
      ∫ x in interior T.1.closedInterior, ‖TauCeti.W1p.gradient φ_T x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact setIntegral_congr_set (by rw [coe_simplexOpen T.1])
  have hgrad_le_e : ‖TauCeti.W1p.gradient φ_T‖ ^ 2 ≤ e_loc / data.kMinCell T.1 := by
    rw [hgrad_norm_sq, le_div_iff₀ hkminc_pos, mul_comm]; exact he_grad
  let L_diff : ℝ := ∫ x in T.1.closedInterior, (TauCeti.W1p.value φ_T x - c) ^ 2
  have hL_nn : 0 ≤ L_diff := integral_nonneg fun _ ↦ sq_nonneg _
  have hc_eq_avg : c = ⨍ y in T.1.closedInterior, TauCeti.W1p.value φ_T y := by
    simp only [c, cellMeanValue_def', setAverage_eq, smul_eq_mul]
  have hpw_sqrt : Real.sqrt L_diff ≤ σ ^ d * cellDiam T.1 * ‖TauCeti.W1p.gradient φ_T‖ := by
    have hpw := sqrt_setIntegral_sub_setAverage_sq_le_simplex hσ φ_T
    have hL_eq : L_diff = ∫ x in T.1.closedInterior,
        (TauCeti.W1p.value φ_T x - ⨍ y in T.1.closedInterior, TauCeti.W1p.value φ_T y) ^ 2 := by
      dsimp only [L_diff]; simp_rw [hc_eq_avg]
    rw [hL_eq, cellDiam_def']
    exact hpw
  have hpw_cp : Real.sqrt L_diff ≤ C_p * cellDiam T.1 * ‖TauCeti.W1p.gradient φ_T‖ := by
    have hpow : σ ^ d ≤ C_p := (pow_le_pow_left₀ hσ_pos.le hσ_le d).trans (le_max_left _ _)
    exact hpw_sqrt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow hT_pos.le) (norm_nonneg _))
  have hL_poinc : L_diff ≤
      C_p ^ 2 * ((cellDiam T.1) ^ 2 / data.kMinCell T.1) * e_loc := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg L_diff) hpw_cp 2
    rw [Real.sq_sqrt hL_nn] at hsq
    calc L_diff ≤ C_p ^ 2 * (cellDiam T.1) ^ 2 * ‖TauCeti.W1p.gradient φ_T‖ ^ 2 := by
            linarith [hsq, show (C_p * cellDiam T.1 * ‖TauCeti.W1p.gradient φ_T‖) ^ 2 =
              C_p ^ 2 * (cellDiam T.1) ^ 2 * ‖TauCeti.W1p.gradient φ_T‖ ^ 2 by ring]
      _ ≤ C_p ^ 2 * (cellDiam T.1) ^ 2 * (e_loc / data.kMinCell T.1) :=
            mul_le_mul_of_nonneg_left hgrad_le_e (by positivity)
      _ = C_p ^ 2 * ((cellDiam T.1) ^ 2 / data.kMinCell T.1) * e_loc := by ring
  have hL_mean : L_diff ≤ (1 / data.μ) * e_loc := by
    have hval_lp : MemLp (TauCeti.W1p.value φ_T : Euc[d] → ℝ) 2
        (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1]
      exact Lp.memLp _
    have hc_lp : MemLp (fun _ : Euc[d] ↦ c) 2 (volume.restrict T.1.closedInterior) :=
      memLp_const c
    have hsub_lp : MemLp (fun x ↦ TauCeti.W1p.value φ_T x - c) 2
        (volume.restrict T.1.closedInterior) := hval_lp.sub hc_lp
    have hvol_pos : 0 < volume.real T.1.closedInterior := by
      rw [← measureReal_congr (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
      exact ENNReal.toReal_pos (volume_simplexOpens_ne_zero T.1)
        (isBounded_simplexOpens T.1).measure_lt_top.ne
    have hzero : ∫ x in T.1.closedInterior, (TauCeti.W1p.value φ_T x - c) = 0 := by
      rw [integral_sub (hval_lp.integrable one_le_two) (hc_lp.integrable one_le_two),
        setIntegral_const, smul_eq_mul]
      dsimp only [c]; rw [cellMeanValue_def']; field_simp [hvol_pos.ne']; ring
    have hpyth : ∫ x in T.1.closedInterior, (TauCeti.W1p.value φ_T x) ^ 2 =
        L_diff + volume.real T.1.closedInterior * c ^ 2 := by
      let f1 : Euc[d] → ℝ := fun x ↦ (TauCeti.W1p.value φ_T x - c) ^ 2
      let f2 : Euc[d] → ℝ := fun x ↦ 2 * c * (TauCeti.W1p.value φ_T x - c) + c ^ 2
      have hexp : (fun x ↦ (TauCeti.W1p.value φ_T x) ^ 2) = fun x ↦ f1 x + f2 x := by
        ext x; dsimp only [f1, f2]; ring
      have hi_diff : IntegrableOn f1 T.1.closedInterior volume := hsub_lp.integrable_sq
      have hi_lin : IntegrableOn (fun x ↦ 2 * c * (TauCeti.W1p.value φ_T x - c))
          T.1.closedInterior volume := (hsub_lp.integrable one_le_two).const_mul (2 * c)
      have hi_c2 : IntegrableOn (fun _ ↦ c ^ 2) T.1.closedInterior volume :=
        integrableOn_const (hs := (isCompact_closedInterior T.1).measure_lt_top.ne)
      have hi_f2 : IntegrableOn f2 T.1.closedInterior volume :=
        (hi_lin.add hi_c2).congr (.of_forall fun _ ↦ rfl)
      have hi_add : ∫ x in T.1.closedInterior, f2 x =
          volume.real T.1.closedInterior * c ^ 2 := by
        change ∫ x in T.1.closedInterior,
            ((fun x ↦ 2 * c * (TauCeti.W1p.value φ_T x - c)) x + (fun _ ↦ c ^ 2) x) = _
        rw [integral_add hi_lin hi_c2, integral_const_mul, hzero, mul_zero, zero_add,
          setIntegral_const, smul_eq_mul]
      rw [hexp, integral_add hi_diff hi_f2, hi_add]
    have hL_le_val :
        L_diff ≤ ∫ x in interior T.1.closedInterior, (TauCeti.W1p.value φ_T x) ^ 2 := by
      rw [setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), hpyth]
      exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg c))
    calc L_diff ≤ ∫ x in interior T.1.closedInterior, (TauCeti.W1p.value φ_T x) ^ 2 := hL_le_val
      _ = (1 / data.μ) * (data.μ * ∫ x in interior T.1.closedInterior,
            (TauCeti.W1p.value φ_T x) ^ 2) := by field_simp [hmu_pos.ne']
      _ ≤ (1 / data.μ) * e_loc := mul_le_mul_of_nonneg_left he_mu (by positivity)
  have ha1_sq : (alpha1Cell data T.1) ^ 2 =
      min ((cellDiam T.1) ^ 2 / data.kMinCell T.1) (1 / data.μ) := by
    rw [alpha1Cell_def']
    rcases le_total (cellDiam T.1 / Real.sqrt (data.kMinCell T.1)) (1 / Real.sqrt data.μ) with
      h | h
    · rw [min_eq_left h]
      have hsq :
          (cellDiam T.1 / Real.sqrt (data.kMinCell T.1)) ^ 2 ≤ (1 / Real.sqrt data.μ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
      rw [div_pow, Real.sq_sqrt hkminc_pos.le, div_pow, one_pow, Real.sq_sqrt hmu_pos.le] at hsq
      rw [div_pow, Real.sq_sqrt hkminc_pos.le]
      exact (min_eq_left hsq).symm
    · rw [min_eq_right h]
      have hsq :
          (1 / Real.sqrt data.μ) ^ 2 ≤ (cellDiam T.1 / Real.sqrt (data.kMinCell T.1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
      simp only [div_pow, one_pow, Real.sq_sqrt hkminc_pos.le, Real.sq_sqrt hmu_pos.le] at hsq ⊢
      exact (min_eq_right hsq).symm
  have hL_alpha1 : L_diff ≤ C_p ^ 2 * (alpha1Cell data T.1) ^ 2 * e_loc := by
    rw [ha1_sq]
    rcases min_cases ((cellDiam T.1) ^ 2 / data.kMinCell T.1) (1 / data.μ) with
      ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
    · exact hL_poinc
    · refine hL_mean.trans ?_
      have h1 : 1 ≤ C_p ^ 2 := by nlinarith [hCp_ge1]
      calc (1 / data.μ) * e_loc ≤ (C_p ^ 2 * (1 / data.μ)) * e_loc :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1) he_nn
        _ = C_p ^ 2 * (1 / data.μ) * e_loc := by ring
  have hpart1 : L_diff ≤ C * (alpha1Cell data T.1) ^ 2 * e_loc := by
    have hc : C_p ^ 2 ≤ C := le_max_left _ _
    exact hL_alpha1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) he_nn)
  -- Part (2): boundary trace bound using `norm_polyhedronFacetTrace_sq_le_simplex`
  let w_T : TauCeti.W1p volume (simplexOpen T.1) 2 := φ_T - TauCeti.W1p.const c
  have hw_grad : TauCeti.W1p.gradient w_T = TauCeti.W1p.gradient φ_T := by
    dsimp only [w_T]; rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  have hw_val_norm : ‖TauCeti.W1p.value w_T‖ = Real.sqrt L_diff := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    have hsub := MeasureTheory.Lp.coeFn_sub (TauCeti.W1p.value φ_T)
      (TauCeti.W1p.value (TauCeti.W1p.const c : TauCeti.W1p volume (simplexOpen T.1) 2))
    have hval_sub : TauCeti.W1p.value w_T =
        TauCeti.W1p.value φ_T - TauCeti.W1p.value (TauCeti.W1p.const c) := by
      dsimp only [w_T]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    have hc_val := TauCeti.W1p.value_const (mu := volume) (Omega := simplexOpen T.1) (p := 2) c
    have hcc :=
      MeasureTheory.Lp.coeFn_const 2 (volume.restrict (simplexOpen T.1 : Set Euc[d])) c
    have hint_eq : ∫ x in (simplexOpen T.1 : Set Euc[d]), ‖TauCeti.W1p.value w_T x‖ ^ 2 =
        L_diff := by
      calc ∫ x in (simplexOpen T.1 : Set Euc[d]), ‖TauCeti.W1p.value w_T x‖ ^ 2
          = ∫ x in (simplexOpen T.1 : Set Euc[d]), (TauCeti.W1p.value φ_T x - c) ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [hsub, hcc] with x hx1 hx2
            rw [hval_sub, hx1, Pi.sub_apply, hc_val, hx2, Function.const_apply, Real.norm_eq_abs,
              sq_abs]
        _ = ∫ x in interior T.1.closedInterior, (TauCeti.W1p.value φ_T x - c) ^ 2 :=
            setIntegral_congr_set (by rw [coe_simplexOpen T.1])
        _ = L_diff := setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
    exact congrArg Real.sqrt hint_eq
  have htr_i : ∀ i : Fin (d + 1),
      ∫ x in simplexFace T.1 i, (u_h.facetTrace T i x - c) ^ 2 ∂μHE[d - 1] ≤
        σ * max (d : ℝ) 2 * (‖TauCeti.W1p.gradient φ_T‖ +
          (cellDiam T.1)⁻¹ * Real.sqrt L_diff) * Real.sqrt L_diff := fun i ↦ by
    have hdim : Module.finrank ℝ Euc[d] = d := finrank_euclideanSpace_fin
    have htr_const : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (TauCeti.W1p.const c) =ᵐ[
            (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
              (TauCeti.polyhedronFacet (simplexOutwardNormal T.1) (simplexFacetThreshold T.1) i)]
          fun _ ↦ c :=
      TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i continuous_const.continuousOn (by
          rw [TauCeti.W1p.value_const]
          exact MeasureTheory.Lp.coeFn_const 2 _ c)
    have htr_sub : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i w_T =ᵐ[
            (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
              (TauCeti.polyhedronFacet (simplexOutwardNormal T.1) (simplexFacetThreshold T.1) i)]
          fun x ↦ u_h.facetTrace T i x - c := by
      have hmap : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i w_T =
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i φ_T -
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i (TauCeti.W1p.const c) :=
        map_sub (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i) φ_T (TauCeti.W1p.const c)
      rw [hmap]
      have hcoe := MeasureTheory.Lp.coeFn_sub
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i φ_T)
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (TauCeti.W1p.const c))
      filter_upwards [hcoe, htr_const] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]; rfl
    have hnorm_sq : ∫ x in simplexFace T.1 i, (u_h.facetTrace T i x - c) ^ 2 ∂μHE[d - 1] =
        ‖TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i w_T‖ ^ 2 := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      have hmf : (μHE[d - 1]).restrict (simplexFace T.1 i) =
          (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
            (TauCeti.polyhedronFacet (simplexOutwardNormal T.1) (simplexFacetThreshold T.1) i) :=
        by rw [← BrokenH1Fun.measure_facet_eq T.1 i, hdim]
      rw [hmf]
      refine integral_congr_ae ?_
      filter_upwards [htr_sub] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    have hbd := norm_polyhedronFacetTrace_sq_le_simplex hσ i w_T
    refine hbd.trans_eq ?_
    rw [← cellDiam_def']
    exact congrArg₂ (· * ·) (congrArg (σ * max (d : ℝ) 2 * ·)
      (congrArg₂ (· + ·) (congrArg norm hw_grad)
        (congrArg ((cellDiam T.1)⁻¹ * ·) hw_val_norm)))
      hw_val_norm
  have hsum_bd : ∑ i : Fin (d + 1),
        ∫ x in simplexFace T.1 i, (u_h.facetTrace T i x - c) ^ 2 ∂μHE[d - 1] ≤
      ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (‖TauCeti.W1p.gradient φ_T‖ +
        (cellDiam T.1)⁻¹ * Real.sqrt L_diff) * Real.sqrt L_diff := by
    calc ∑ i : Fin (d + 1), _ ≤ ∑ _i : Fin (d + 1),
          σ * max (d : ℝ) 2 * (‖TauCeti.W1p.gradient φ_T‖ +
            (cellDiam T.1)⁻¹ * Real.sqrt L_diff) * Real.sqrt L_diff :=
          Finset.sum_le_sum fun i _ ↦ htr_i i
      _ = _ := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring
  have hgrad_sum : ‖TauCeti.W1p.gradient φ_T‖ + (cellDiam T.1)⁻¹ * Real.sqrt L_diff ≤
      (1 + C_p) * Real.sqrt (e_loc / data.kMinCell T.1) := by
    have h1 : (cellDiam T.1)⁻¹ * Real.sqrt L_diff ≤ C_p * ‖TauCeti.W1p.gradient φ_T‖ := by
      have h := mul_le_mul_of_nonneg_left hpw_cp (inv_nonneg.mpr hT_pos.le)
      calc (cellDiam T.1)⁻¹ * Real.sqrt L_diff
          ≤ (cellDiam T.1)⁻¹ * (C_p * cellDiam T.1 * ‖TauCeti.W1p.gradient φ_T‖) := h
        _ = C_p * ‖TauCeti.W1p.gradient φ_T‖ := by field_simp [hT_pos.ne']
    have h2 : ‖TauCeti.W1p.gradient φ_T‖ ≤ Real.sqrt (e_loc / data.kMinCell T.1) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hgrad_le_e
    calc ‖TauCeti.W1p.gradient φ_T‖ + (cellDiam T.1)⁻¹ * Real.sqrt L_diff
        ≤ Real.sqrt (e_loc / data.kMinCell T.1) +
            C_p * Real.sqrt (e_loc / data.kMinCell T.1) :=
          add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = (1 + C_p) * Real.sqrt (e_loc / data.kMinCell T.1) := by ring
  have hsqrt_L : Real.sqrt L_diff ≤ C_p * alpha1Cell data T.1 * Real.sqrt e_loc := by
    have h1 : L_diff ≤ (C_p * alpha1Cell data T.1 * Real.sqrt e_loc) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt he_nn]
      exact hL_alpha1
    have ha1_nn : 0 ≤ alpha1Cell data T.1 := by
      rw [alpha1Cell_def']
      exact le_min (div_nonneg hT_pos.le (Real.sqrt_nonneg _)) (by positivity)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have ha3_sq : alpha1Cell data T.1 / Real.sqrt (data.kMinCell T.1) =
      (alpha3Cell data T.1) ^ 2 := by
    have hmin_div : ∀ a b c : ℝ, 0 ≤ c → min a b / c = min (a / c) (b / c) := fun a b c hc ↦ by
      simp only [div_eq_mul_inv]; exact min_mul_of_nonneg a b (inv_nonneg.mpr hc)
    rw [alpha1Cell_def', alpha3Cell_def', hmin_div _ _ _ (Real.sqrt_nonneg _)]
    have h1 : (cellDiam T.1 / Real.sqrt (data.kMinCell T.1)) / Real.sqrt (data.kMinCell T.1) =
        cellDiam T.1 / data.kMinCell T.1 := by
      rw [div_div, Real.mul_self_sqrt hkminc_pos.le]
    have h2 : (1 / Real.sqrt data.μ) / Real.sqrt (data.kMinCell T.1) =
        1 / Real.sqrt (data.μ * data.kMinCell T.1) := by
      rw [div_div, Real.sqrt_mul data.hμ.le]
    rw [h1, h2]
    rcases le_total (Real.sqrt (cellDiam T.1 / data.kMinCell T.1))
        (1 / Real.sqrt (Real.sqrt (data.μ * data.kMinCell T.1))) with h | h
    · rw [min_eq_left h]
      have hsq : cellDiam T.1 / data.kMinCell T.1 ≤
          1 / Real.sqrt (data.μ * data.kMinCell T.1) := by
        have h0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
        rw [Real.sq_sqrt (div_nonneg hT_pos.le hkminc_pos.le), one_div, inv_pow,
          Real.sq_sqrt (Real.sqrt_nonneg _), ← one_div] at h0
        exact h0
      rw [min_eq_left hsq, Real.sq_sqrt (div_nonneg hT_pos.le hkminc_pos.le)]
    · rw [min_eq_right h]
      have hsq : 1 / Real.sqrt (data.μ * data.kMinCell T.1) ≤
          cellDiam T.1 / data.kMinCell T.1 := by
        have h0 := pow_le_pow_left₀ (by positivity) h 2
        rw [Real.sq_sqrt (div_nonneg hT_pos.le hkminc_pos.le), one_div, inv_pow,
          Real.sq_sqrt (Real.sqrt_nonneg _), ← one_div] at h0
        exact h0
      rw [min_eq_right hsq, div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hprod : Real.sqrt (e_loc / data.kMinCell T.1) *
        (C_p * alpha1Cell data T.1 * Real.sqrt e_loc) =
      C_p * (alpha3Cell data T.1) ^ 2 * e_loc := by
    rw [Real.sqrt_div he_nn, ← ha3_sq]
    calc (Real.sqrt e_loc / Real.sqrt (data.kMinCell T.1)) *
          (C_p * alpha1Cell data T.1 * Real.sqrt e_loc)
        = C_p * (alpha1Cell data T.1 / Real.sqrt (data.kMinCell T.1)) *
            (Real.sqrt e_loc * Real.sqrt e_loc) := by ring
      _ = C_p * (alpha1Cell data T.1 / Real.sqrt (data.kMinCell T.1)) * e_loc := by
          rw [Real.mul_self_sqrt he_nn]
  have hpart2 : ∑ i : Fin (d + 1),
        ∫ x in simplexFace T.1 i, (u_h.facetTrace T i x - c) ^ 2 ∂μHE[d - 1] ≤
      C * (alpha3Cell data T.1) ^ 2 * e_loc := by
    have hcoeff : ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (1 + C_p) * C_p ≤ C := by
      have h1 : ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (1 + C_p) * C_p ≤ C_tr_bd := by
        dsimp only [C_tr_bd]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le (by positivity))
            (by positivity)) (by positivity)) (by positivity)
      exact h1.trans (le_max_right _ _)
    have hfac1 : ((d : ℝ) + 1) * σ * max (d : ℝ) 2 *
          (‖TauCeti.W1p.gradient φ_T‖ + (cellDiam T.1)⁻¹ * Real.sqrt L_diff) ≤
        ((d : ℝ) + 1) * σ * max (d : ℝ) 2 *
          ((1 + C_p) * Real.sqrt (e_loc / data.kMinCell T.1)) :=
      mul_le_mul_of_nonneg_left hgrad_sum (by positivity)
    calc ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (u_h.facetTrace T i x - c) ^ 2 ∂μHE[d - 1]
        ≤ ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (‖TauCeti.W1p.gradient φ_T‖ +
            (cellDiam T.1)⁻¹ * Real.sqrt L_diff) * Real.sqrt L_diff := hsum_bd
      _ ≤ ((d : ℝ) + 1) * σ * max (d : ℝ) 2 *
            ((1 + C_p) * Real.sqrt (e_loc / data.kMinCell T.1)) *
            (C_p * alpha1Cell data T.1 * Real.sqrt e_loc) :=
          mul_le_mul hfac1 hsqrt_L (Real.sqrt_nonneg _) (by positivity)
      _ = ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (1 + C_p) *
            (Real.sqrt (e_loc / data.kMinCell T.1) *
              (C_p * alpha1Cell data T.1 * Real.sqrt e_loc)) := by ring
      _ = ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (1 + C_p) * C_p *
            (alpha3Cell data T.1) ^ 2 * e_loc := by rw [hprod]; ring
      _ ≤ C * (alpha3Cell data T.1) ^ 2 * e_loc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) he_nn
  exact ⟨hpart1, hpart2⟩

end PredictionTestBounds

end Papers.arxiv_2611_13588

end
