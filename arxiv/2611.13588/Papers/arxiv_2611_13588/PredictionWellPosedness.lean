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

public import Papers.arxiv_2611_13588.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate.Basic

import PaperLib.NumericalAnalysis.FiniteElement.OswaldErrorEstimate
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Trace/Inverse Inequalities, Coercivity, and Prediction Well-Posedness

This module formalizes the first part of Section 2.4 on conforming simplicial meshes
(`IsConformingMesh Ω mesh σ Q`), establishing all results under standard Lean axioms:

1. **Discrete trace and inverse inequalities**: `exists_simplicial_poly_face_sq_le` and
   `exists_dg_discrete_trace_inverse` with constants depending only on `(d, p, σ)`.
2. **Continuous trace inequality**: `exists_dg_continuous_trace` and
   `exists_dg_continuous_trace_contDiff` with constants depending only on `(d, σ)`.
3. **Coercivity, boundedness, and prediction well-posedness**: `dgBilinear_symm`,
   `dgEnergyNormSq_pos_of_ne_zero`, `exists_dgBilinear_coercive_bounded` (`K`-robust `γ_min`,
   `c_coer`, and `C_bnd` independent of `h`, `Q`, and `K`), `metricLifting`, and
   `existsUnique_predictionSol`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Discrete Trace and Inverse Inequalities -/

section DiscreteTraceInverse

theorem poly_inner_grad_mem {d p : ℕ} (q : Module.polyFunSubmodule Euc[d] p) (w : Euc[d]) :
    (fun x : Euc[d] ↦ ⟪gradient (q : Euc[d] → ℝ) x, w⟫) ∈
      Module.polyFunSubmodule Euc[d] p := by
  rw [show (fun x : Euc[d] ↦ ⟪gradient (q : Euc[d] → ℝ) x, w⟫) =
    ∑ l : Fin d, w.ofLp l • (fun x : Euc[d] ↦ (gradient (q : Euc[d] → ℝ) x).ofLp l) by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]]
  exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (gradComp_mem_polyFunSubmodule q l)

/-- Single-face discrete polynomial trace inequality on a shape-regular `d`-simplex (`2 ≤ d`),
with constant depending only on `(d, p, σ)`. -/
theorem exists_simplicial_poly_face_sq_le (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ →
      ∀ i : Fin (d + 1), ∀ {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
        ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[d - 1] ≤
          C * (faceDiam (T, i))⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2 := by
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_simplicial_poly_fderiv_l2_inverse (d := d) p σ
  let σ₀ := max σ 2; let C := σ₀ * max (d : ℝ) 2 * (C_inv + 1)
  refine ⟨C, by positivity, fun {T} hσ i {q} hq ↦ ?_⟩
  have h2σ := two_le_of_isShapeRegularSimplex hσ; have hσ_le := le_max_left σ 2
  have htr := setIntegral_simplexFace_sq_le_simplex hσ i
    ((analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff.of_le le_top)
  have hinv := hCinv T hσ hq
  set S := Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2)
  set G := Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ q x‖ ^ 2)
  have hS_nn := Real.sqrt_nonneg (∫ x in T.closedInterior, (q x) ^ 2)
  have hS_sq : S * S = ∫ x in T.closedInterior, (q x) ^ 2 :=
    Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hdiam_pos := diam_closedInterior_pos T
  have hinv_le := inv_anti₀ (faceDiam_pos hd (T, i)) (diam_simplexFace_le_diam T i)
  calc ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[d - 1]
      ≤ σ * max (d : ℝ) 2 * (G + (Metric.diam T.closedInterior)⁻¹ * S) * S := htr
    _ ≤ σ₀ * max (d : ℝ) 2 * (C_inv * (Metric.diam T.closedInterior)⁻¹ * S +
          (Metric.diam T.closedInterior)⁻¹ * S) * S := by gcongr
    _ = C * (Metric.diam T.closedInterior)⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2 := by
        rw [← hS_sq]; dsimp only [C]; ring
    _ ≤ C * (faceDiam (T, i))⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2 := by gcongr

/-- Discrete trace and inverse inequalities on `BrokenDGSpace hmesh p`, with a uniform constant
independent of mesh size `h` and quasi-uniformity ratio `Q`. -/
theorem exists_dg_discrete_trace_inverse (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}),
      (∀ i : Fin (d + 1),
        ∫ x in simplexFace T.1 i, ((v.cellPoly T : Euc[d] → ℝ) x) ^ 2 ∂μHE[d - 1] ≤
          C * (faceDiam (T.1, i))⁻¹ *
            ∫ x in T.1.closedInterior, ((v.cellPoly T : Euc[d] → ℝ) x) ^ 2) ∧
      (∫ x in T.1.closedInterior, ‖v.cellGrad T x‖ ^ 2 ≤
        C * ((cellDiam T.1)⁻¹) ^ 2 *
          ∫ x in T.1.closedInterior, ((v.cellPoly T : Euc[d] → ℝ) x) ^ 2) := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_simplicial_poly_face_sq_le d p hd σ
  obtain ⟨C_inv, _, hCinv⟩ := exists_simplicial_poly_fderiv_l2_inverse (d := d) p σ
  refine ⟨max C_tr (C_inv ^ 2), lt_of_lt_of_le hCtr_pos (le_max_left _ _),
    fun {Ω mesh Q} hmesh v T ↦ ⟨fun i ↦ (hCtr (hmesh.isShapeRegularSimplex T.2) i
      (v.cellPoly T).2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (inv_nonneg.mpr (faceDiam_nonneg _)))
      (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩⟩
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hCinv T.1 (hmesh.isShapeRegularSimplex T.2) (v.cellPoly T).2) 2
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hpow
  rw [show ∫ x in T.1.closedInterior, ‖v.cellGrad T x‖ ^ 2 =
    ∫ x in T.1.closedInterior, ‖fderiv ℝ (v.cellPoly T : Euc[d] → ℝ) x‖ ^ 2 from
    integral_congr_ae (.of_forall fun x ↦ by
      simp only [BrokenDGSpace.cellGrad_def, TauCeti.norm_gradient_eq_norm_fderiv])]
  refine hpow.trans ?_; change (C_inv * (cellDiam T.1)⁻¹) ^ 2 * _ ≤ _; rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)

end DiscreteTraceInverse

/-! ### 2. Continuous Trace Inequality -/

section ContinuousTrace

/-- Continuous trace inequality for `ContDiff ℝ 1` functions on a shape-regular simplex cell. -/
theorem exists_dg_continuous_trace_contDiff (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (_ : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh})
      {v : Euc[d] → ℝ}, ContDiff ℝ 1 v →
      (∀ i : Fin (d + 1), ∫ x in simplexFace T.1 i, (v x) ^ 2 ∂μHE[d - 1] ≤
        C * (Real.sqrt (∫ x in T.1.closedInterior, ‖fderiv ℝ v x‖ ^ 2) +
          (cellDiam T.1)⁻¹ * Real.sqrt (∫ x in T.1.closedInterior, (v x) ^ 2)) *
          Real.sqrt (∫ x in T.1.closedInterior, (v x) ^ 2)) ∧
      (∫ x in frontier T.1.closedInterior, (v x) ^ 2 ∂μHE[d - 1] ≤
        C * (Real.sqrt (∫ x in T.1.closedInterior, ‖fderiv ℝ v x‖ ^ 2) +
          (cellDiam T.1)⁻¹ * Real.sqrt (∫ x in T.1.closedInterior, (v x) ^ 2)) *
          Real.sqrt (∫ x in T.1.closedInterior, (v x) ^ 2)) := by
  let σ₀ := max σ 2; let C := ((d : ℝ) + 1) * σ₀ * max (d : ℝ) 2
  refine ⟨C, by positivity, fun {Ω mesh Q} hmesh T {v} hv ↦ ?_⟩
  have hσ := hmesh.isShapeRegularSimplex T.2
  have h2σ : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have hσ_le := le_max_left σ 2
  have hd_le : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hc1 : σ * max (d : ℝ) 2 ≤ C :=
    (show σ * max (d : ℝ) 2 = 1 * σ * max (d : ℝ) 2 by ring).trans_le (by dsimp only [C]; gcongr)
  have hc2 : ((d : ℝ) + 1) * σ * max (d : ℝ) 2 ≤ C := by dsimp only [C]; gcongr
  exact ⟨fun i ↦ (setIntegral_simplexFace_sq_le_simplex hσ i hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity))
      (Real.sqrt_nonneg _)), (setIntegral_frontier_sq_le_simplex hσ hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (by positivity))
      (Real.sqrt_nonneg _))⟩

/-- Continuous trace inequality on `BrokenH1Fun hmesh`, with constant depending only on
`(d, σ)`. -/
theorem exists_dg_continuous_trace (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}),
      (∀ i : Fin (d + 1), ∫ x in simplexFace T.1 i, (v.facetTrace T i x) ^ 2 ∂μHE[d - 1] ≤
        C * (Real.sqrt (∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.gradient (v.cell T) x‖ ^ 2) +
          (cellDiam T.1)⁻¹ * Real.sqrt (∫ x in interior T.1.closedInterior,
            (TauCeti.W1p.value (v.cell T) x) ^ 2)) *
          Real.sqrt (∫ x in interior T.1.closedInterior,
            (TauCeti.W1p.value (v.cell T) x) ^ 2)) ∧
      (∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i, (v.facetTrace T i x) ^ 2 ∂μHE[d - 1] ≤
        C * (Real.sqrt (∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.gradient (v.cell T) x‖ ^ 2) +
          (cellDiam T.1)⁻¹ * Real.sqrt (∫ x in interior T.1.closedInterior,
            (TauCeti.W1p.value (v.cell T) x) ^ 2)) *
          Real.sqrt (∫ x in interior T.1.closedInterior,
            (TauCeti.W1p.value (v.cell T) x) ^ 2)) := by
  let σ₀ := max σ 2; let C := ((d : ℝ) + 1) * σ₀ * max (d : ℝ) 2
  refine ⟨C, by positivity, fun {Ω mesh Q} hmesh v T ↦ ?_⟩
  have hσ := hmesh.isShapeRegularSimplex T.2
  have h2σ : 0 ≤ σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have hσ_le := le_max_left σ 2
  set S := Real.sqrt (∫ x in interior T.1.closedInterior, (TauCeti.W1p.value (v.cell T) x) ^ 2)
  set G := Real.sqrt (∫ x in interior T.1.closedInterior, ‖TauCeti.W1p.gradient (v.cell T) x‖ ^ 2)
  have hval : ‖TauCeti.W1p.value (v.cell T)‖ = S := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact congrArg Real.sqrt (setIntegral_congr_set (.of_eq (coe_simplexOpen T.1)))
  have hgrad : ‖TauCeti.W1p.gradient (v.cell T)‖ = G := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact congrArg Real.sqrt (setIntegral_congr_set (.of_eq (coe_simplexOpen T.1)))
  have hface : ∀ i : Fin (d + 1),
      ∫ x in simplexFace T.1 i, (v.facetTrace T i x) ^ 2 ∂μHE[d - 1] ≤
        σ * max (d : ℝ) 2 * (G + (cellDiam T.1)⁻¹ * S) * S := fun i ↦ by
    have h1 : ‖TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_openPolyhedron_simplex T.1) i (v.cell T)‖ ^ 2 =
        ∫ x, ‖v.facetTrace T i x‖ ^ 2 ∂((μHE[Module.finrank ℝ Euc[d] - 1]).restrict
          (TauCeti.polyhedronFacet (simplexOutwardNormal T.1) (simplexFacetThreshold T.1) i)) :=
      (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq _).symm
    have hnorm : ∫ x in simplexFace T.1 i, (v.facetTrace T i x) ^ 2 ∂μHE[d - 1] =
        ‖TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_openPolyhedron_simplex T.1) i (v.cell T)‖ ^ 2 := by
      rw [h1, BrokenH1Fun.measure_facet_eq T.1 i]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    rw [hnorm, ← hval, ← hgrad]; exact norm_polyhedronFacetTrace_sq_le_simplex hσ i _
  have hd_le : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hsum_nn : 0 ≤ G + (cellDiam T.1)⁻¹ * S := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (diam_closedInterior_pos T.1).le) (Real.sqrt_nonneg _))
  have hc1 : σ * max (d : ℝ) 2 ≤ C :=
    (show σ * max (d : ℝ) 2 = 1 * σ * max (d : ℝ) 2 by ring).trans_le (by dsimp only [C]; gcongr)
  have hc2 : ((d : ℝ) + 1) * σ * max (d : ℝ) 2 ≤ C := by dsimp only [C]; gcongr
  refine ⟨fun i ↦ (hface i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hsum_nn) (Real.sqrt_nonneg _)), ?_⟩
  calc ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i, (v.facetTrace T i x) ^ 2 ∂μHE[d - 1]
      ≤ ∑ _i : Fin (d + 1), _ := Finset.sum_le_sum fun i _ ↦ hface i
    _ = ((d : ℝ) + 1) * σ * max (d : ℝ) 2 * (G + (cellDiam T.1)⁻¹ * S) * S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring
    _ ≤ C * (G + (cellDiam T.1)⁻¹ * S) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hsum_nn) (Real.sqrt_nonneg _)

end ContinuousTrace

/-! ### 3. Coercivity, Boundedness, and Well-Posedness of Prediction Step -/

section PredictionHelpers

variable {d p : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
private lemma dgVolBilinear_apply (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v w : BrokenDGSpace hmesh p) :
    dgVolBilinear data hmesh p v w = ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
      data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * (w.cellPoly T : Euc[d] → ℝ) x) +
        ⟪data.cellK T.1 (v.cellGrad T x), w.cellGrad T x⟫ := rfl

private lemma dgEnergyNormSq_apply (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenH1Fun hmesh) :
    dgEnergyNormSq data hmesh Γ_D v = brokenEnergyNormSq data hmesh v +
      (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1]) +
      ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := rfl

omit [NeZero d] in
private lemma brokenEnergyNormSq_apply (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenH1Fun hmesh) :
    brokenEnergyNormSq data hmesh v =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (v.cell T) x * TauCeti.W1p.value (v.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
            TauCeti.W1p.gradient (v.cell T) x⟫ := rfl

private lemma dgEnergyNorm_apply (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D v = Real.sqrt (dgEnergyNormSq data hmesh Γ_D v) := rfl

/-- Symmetry of the weighted interior-penalty dG bilinear form `dgBilinear`. -/
theorem dgBilinear_symm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgBilinear data hmesh hpart γ₀ p v w = dgBilinear data hmesh hpart γ₀ p w v := by
  rw [dgBilinear_def, dgBilinear_def,
    show dgVolBilinear data hmesh p v w = dgVolBilinear data hmesh p w v from by
      rw [dgVolBilinear_apply, dgVolBilinear_apply]
      refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [data.kSymm T.1 T.2 (v.cellGrad T x) (w.cellGrad T x), real_inner_comm]; ring,
    show dgIntBilinear data hmesh γ₀ p v w = dgIntBilinear data hmesh γ₀ p w v from
      Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring),
    show dgDirBilinear data hmesh hpart γ₀ p v w = dgDirBilinear data hmesh hpart γ₀ p w v from
      Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)]

private lemma dgVolBilinear_eq_brokenEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenDGSpace hmesh p) :
    dgVolBilinear data hmesh p v v =
      brokenEnergyNormSq data hmesh (brokenDGToBrokenH1 hmesh p v) := by
  rw [dgVolBilinear_apply, brokenEnergyNormSq_apply]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
  refine integral_congr_ae ?_
  filter_upwards [value_brokenDGToBrokenH1_ae v T, gradient_brokenDGToBrokenH1_ae v T] with x h1 h2
  rw [h1, h2]

omit [NeZero d] in
private lemma dgVolBilinear_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenDGSpace hmesh p) :
    0 ≤ dgVolBilinear data hmesh p v v := by
  rw [dgVolBilinear_apply]; exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
    (mul_nonneg data.hμ.le (mul_self_nonneg _))
    ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1)

/-- Nonnegativity of `dgEnergyNormSq` under a boundary facet partition. -/
theorem dgEnergyNormSq_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenH1Fun hmesh) : 0 ≤ dgEnergyNormSq data hmesh Γ_D v := by
  rw [dgEnergyNormSq_apply, brokenEnergyNormSq_apply]
  have h1 : 0 ≤ ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      data.μ * (TauCeti.W1p.value (v.cell T) x * TauCeti.W1p.value (v.cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x), TauCeti.W1p.gradient (v.cell T) x⟫ :=
    Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
      (mul_nonneg data.hμ.le (mul_self_nonneg _))
      ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1)
  have h2 : ∀ {F : MeshSimplex[d] × Fin (d + 1)}, F.1 ∈ mesh →
      0 ≤ (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (v.facetJump F x) ^ 2 ∂μHE[d - 1] := fun {F} hF ↦
    mul_nonneg (div_nonneg (data.sigmaF_pos hmesh hF).le (faceDiam_nonneg F))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  exact add_nonneg (add_nonneg h1 (Finset.sum_nonneg fun F hF ↦
    h2 (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1))
    (Finset.sum_nonneg fun F hF ↦ h2 (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1)

/-- Nonnegativity of `dgEnergyNorm`. -/
theorem dgEnergyNorm_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v : BrokenH1Fun hmesh) :
    0 ≤ dgEnergyNorm data hmesh Γ_D v := Real.sqrt_nonneg _

/-- Identity `‖v‖_{dG}^2 = dgEnergyNormSq ... v`. -/
theorem dgEnergyNorm_sq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D v ^ 2 = dgEnergyNormSq data hmesh Γ_D v :=
  Real.sq_sqrt (dgEnergyNormSq_nonneg data hmesh hpart v)

/-- Control of the `L^2(Ω)` norm by the dG energy norm: `μ ‖v‖^2 ≤ ‖v‖_{dG}^2`. -/
theorem mu_mul_norm_sq_le_dgEnergyNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenDGSpace hmesh p) :
    data.μ * ‖v‖ ^ 2 ≤ dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) := by
  have hpen : 0 ≤ (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p v).facetJump F x) ^ 2 ∂μHE[d - 1]) +
      ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
          ((brokenDGToBrokenH1 hmesh p v).facetJump F x) ^ 2 ∂μHE[d - 1] :=
    add_nonneg (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1).le
        (faceDiam_nonneg F)) (integral_nonneg fun _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le
        (faceDiam_nonneg F)) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hvol : data.μ * ‖v‖ ^ 2 ≤ dgVolBilinear data hmesh p v v := by
    rw [← real_inner_self_eq_norm_sq, BrokenDGSpace.inner_def, Finset.mul_sum, dgVolBilinear_apply]
    refine Finset.sum_le_sum fun T _ ↦ ?_; rw [← integral_const_mul]
    have hc1 : Continuous (fun x ↦ data.μ * ((v.cellPoly T : Euc[d] → ℝ) x *
        (v.cellPoly T : Euc[d] → ℝ) x)) :=
      continuous_const.mul ((dg_poly_cont v T).mul (dg_poly_cont v T))
    exact setIntegral_mono_on (integrableOn_closedInterior_continuous hc1)
      (integrableOn_closedInterior_continuous (hc1.add
        (((data.cellK T.1).continuous.comp (dg_grad_cont v T)).inner (dg_grad_cont v T))))
      (isClosed_closedInterior T.1).measurableSet fun x _ ↦ le_add_of_nonneg_right
        ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1)
  rw [dgEnergyNormSq_apply, ← dgVolBilinear_eq_brokenEnergyNormSq data hmesh v, add_assoc]
  exact hvol.trans (le_add_of_nonneg_right hpen)

/-- Strict positivity of `dgEnergyNormSq` for nonzero elements of `BrokenDGSpace hmesh p`. -/
theorem dgEnergyNormSq_pos_of_ne_zero (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {v : BrokenDGSpace hmesh p} (hv : v ≠ 0) :
    0 < dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) :=
  lt_of_lt_of_le (mul_pos data.hμ (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    (mu_mul_norm_sq_le_dgEnergyNormSq data hmesh hpart v)

omit [NeZero d] in
private lemma quad_discriminant_le {a b c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hne; have ht := hquad (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero, show 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) by
        field_simp [hne]] at ht; linarith
    rw [hb0, hc0]; simp
  · have hc_pos := lt_of_le_of_ne hc (Ne.symm hc0); have ht := hquad (-b / c)
    rw [show a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c by
      field_simp [hc_pos.ne']; ring] at ht
    exact (div_le_iff₀ hc_pos).mp (sub_nonneg.mp ht)

omit [NeZero d] in
private lemma abs_dgVolBilinear_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v w : BrokenDGSpace hmesh p) :
    |dgVolBilinear data hmesh p v w| ≤
      Real.sqrt (dgVolBilinear data hmesh p v v) * Real.sqrt (dgVolBilinear data hmesh p w w) := by
  have hsym : ∀ x y, dgVolBilinear data hmesh p x y = dgVolBilinear data hmesh p y x := fun x y ↦ by
    rw [dgVolBilinear_apply, dgVolBilinear_apply]
    refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only; rw [data.kSymm T.1 T.2 (x.cellGrad T z) (y.cellGrad T z), real_inner_comm]; ring
  have hcs : dgVolBilinear data hmesh p v w ^ 2 ≤
      dgVolBilinear data hmesh p v v * dgVolBilinear data hmesh p w w := by
    refine quad_discriminant_le (dgVolBilinear_nonneg data hmesh w) fun t ↦ ?_
    have hq := dgVolBilinear_nonneg data hmesh (v + t • w)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hsym w v] at hq; linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dgVolBilinear_nonneg data hmesh v)]
  exact Real.sqrt_le_sqrt hcs

omit [NeZero d] in
private lemma integral_quad_expand {s : Set Euc[d]} {μ : Measure Euc[d]} {f g : Euc[d] → ℝ}
    (hff : IntegrableOn (fun x ↦ f x * f x) s μ) (hfg : IntegrableOn (fun x ↦ f x * g x) s μ)
    (hgg : IntegrableOn (fun x ↦ g x * g x) s μ) (t : ℝ) :
    ∫ x in s, (f x + t * g x) * (f x + t * g x) ∂μ = (∫ x in s, f x * f x ∂μ) +
      2 * t * (∫ x in s, f x * g x ∂μ) + t ^ 2 * (∫ x in s, g x * g x ∂μ) := by
  have hpt : (fun x ↦ (f x + t * g x) * (f x + t * g x)) =
      fun x ↦ (f x * f x + (2 * t) * (f x * g x)) + t ^ 2 * (g x * g x) := by ext x; ring
  have h1 : IntegrableOn (fun x ↦ f x * f x + 2 * t * (f x * g x)) s μ :=
    hff.add (hfg.const_mul (2 * t))
  have h2 : IntegrableOn (fun x ↦ t ^ 2 * (g x * g x)) s μ := hgg.const_mul (t ^ 2)
  have h3 : IntegrableOn (fun x ↦ 2 * t * (f x * g x)) s μ := hfg.const_mul (2 * t)
  rw [hpt, integral_add h1 h2, integral_add hff h3, integral_const_mul, integral_const_mul]

omit [NeZero d] in
private lemma abs_setIntegral_mul_le_sqrt {s : Set Euc[d]} {μ : Measure Euc[d]}
    {f g : Euc[d] → ℝ} (hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) s μ)
    (hg2 : IntegrableOn (fun x ↦ (g x) ^ 2) s μ) (hfg : IntegrableOn (fun x ↦ f x * g x) s μ) :
    |∫ x in s, f x * g x ∂μ| ≤
      Real.sqrt (∫ x in s, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x in s, (g x) ^ 2 ∂μ) := by
  have hcs : (∫ x in s, f x * g x ∂μ) ^ 2 ≤
      (∫ x in s, (f x) ^ 2 ∂μ) * (∫ x in s, (g x) ^ 2 ∂μ) := by
    refine quad_discriminant_le (integral_nonneg fun _ ↦ sq_nonneg _) fun t ↦ ?_
    have h0 : 0 ≤ ∫ x in s, (f x + t * g x) * (f x + t * g x) ∂μ :=
      integral_nonneg fun _ ↦ mul_self_nonneg _
    rw [integral_quad_expand (by simpa only [sq] using hf2) hfg
      (by simpa only [sq] using hg2) t] at h0; simpa only [sq] using h0
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

omit [NeZero d] in
private lemma abs_sum_weighted_face_integral_le {α : Type*} (S : Finset α)
    (s : α → Set Euc[d]) (w : α → ℝ) (hw : ∀ a ∈ S, 0 < w a) (f g : α → Euc[d] → ℝ)
    (hf2 : ∀ a ∈ S, IntegrableOn (fun x ↦ (f a x) ^ 2) (s a) μHE[d - 1])
    (hg2 : ∀ a ∈ S, IntegrableOn (fun x ↦ (g a x) ^ 2) (s a) μHE[d - 1])
    (hfg : ∀ a ∈ S, IntegrableOn (fun x ↦ f a x * g a x) (s a) μHE[d - 1]) :
    |∑ a ∈ S, ∫ x in s a, f a x * g a x ∂μHE[d - 1]| ≤
      Real.sqrt (∑ a ∈ S, (w a)⁻¹ * ∫ x in s a, (f a x) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (∑ a ∈ S, w a * ∫ x in s a, (g a x) ^ 2 ∂μHE[d - 1]) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a ∈ S, |∫ x in s a, f a x * g a x ∂μHE[d - 1]| ≤
      Real.sqrt ((w a)⁻¹ * ∫ x in s a, (f a x) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (w a * ∫ x in s a, (g a x) ^ 2 ∂μHE[d - 1]) := fun a ha ↦ by
    have hwa := hw a ha
    have h1 : Real.sqrt (w a)⁻¹ * Real.sqrt (w a) = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hwa.le), inv_mul_cancel₀ hwa.ne', Real.sqrt_one]
    rw [Real.sqrt_mul (inv_nonneg.mpr hwa.le), Real.sqrt_mul hwa.le]
    calc |∫ x in s a, f a x * g a x ∂μHE[d - 1]|
        ≤ 1 * (Real.sqrt (∫ x in s a, (f a x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt (∫ x in s a, (g a x) ^ 2 ∂μHE[d - 1])) := by
          simpa using abs_setIntegral_mul_le_sqrt (hf2 a ha) (hg2 a ha) (hfg a ha)
      _ = _ := by rw [← h1]; ring
  refine (Finset.sum_le_sum hterm).trans ((Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans_eq ?_)
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun a ha ↦ Real.sq_sqrt ?_
  · exact mul_nonneg (inv_nonneg.mpr (hw a ha).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  · exact mul_nonneg (hw a ha).le (integral_nonneg fun _ ↦ sq_nonneg _)

omit [NeZero d] in
private lemma sq_inner_cellK_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (x y : Euc[d]) :
    ⟪data.cellK T x, y⟫ ^ 2 ≤ ⟪data.cellK T x, x⟫ * ⟪data.cellK T y, y⟫ := by
  refine quad_discriminant_le
    ((mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans (data.hk_bounds T hT y).1) fun t ↦ ?_
  have hnn := (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans
    (data.hk_bounds T hT (x + t • y)).1
  have hexp : ⟪data.cellK T (x + t • y), x + t • y⟫ =
      ⟪data.cellK T x, x⟫ + 2 * t * ⟪data.cellK T x, y⟫ + t ^ 2 * ⟪data.cellK T y, y⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, data.kSymm T hT y x, real_inner_comm y]; ring
  linarith

private lemma sum_interior_add_dirichlet_le
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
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

omit [NeZero d] in
private lemma sum_face_sipg_split {α : Type*} (S : Finset α) (sf : α → Set Euc[d])
    (c : α → ℝ) (γ₀ : ℝ) (a₁ a₂ b₁ b₂ : α → Euc[d] → ℝ)
    (ha1 : ∀ x ∈ S, IntegrableOn (fun z ↦ a₁ x z * b₂ x z) (sf x) μHE[d - 1])
    (ha2 : ∀ x ∈ S, IntegrableOn (fun z ↦ a₂ x z * b₁ x z) (sf x) μHE[d - 1])
    (hb : ∀ x ∈ S, IntegrableOn (fun z ↦ b₁ x z * b₂ x z) (sf x) μHE[d - 1]) :
    (∑ x ∈ S, ∫ z in sf x,
      (-a₁ x z * b₂ x z - a₂ x z * b₁ x z + γ₀ * c x * b₁ x z * b₂ x z) ∂μHE[d - 1]) =
      -(∑ x ∈ S, ∫ z in sf x, a₁ x z * b₂ x z ∂μHE[d - 1]) -
      (∑ x ∈ S, ∫ z in sf x, a₂ x z * b₁ x z ∂μHE[d - 1]) +
      γ₀ * ∑ x ∈ S, c x * ∫ z in sf x, b₁ x z * b₂ x z ∂μHE[d - 1] := by
  have hterm : ∀ x ∈ S, (∫ z in sf x,
      (-a₁ x z * b₂ x z - a₂ x z * b₁ x z + γ₀ * c x * b₁ x z * b₂ x z) ∂μHE[d - 1]) =
      -(∫ z in sf x, a₁ x z * b₂ x z ∂μHE[d - 1]) - (∫ z in sf x, a₂ x z * b₁ x z ∂μHE[d - 1]) +
      γ₀ * (c x * ∫ z in sf x, b₁ x z * b₂ x z ∂μHE[d - 1]) := fun x hx ↦ by
    have heq : (fun z ↦ -a₁ x z * b₂ x z - a₂ x z * b₁ x z + γ₀ * c x * b₁ x z * b₂ x z) =
        fun z ↦ (-(a₁ x z * b₂ x z) - a₂ x z * b₁ x z) + (γ₀ * c x) * (b₁ x z * b₂ x z) := by
      ext z; ring
    have hn1 : IntegrableOn (fun z ↦ -(a₁ x z * b₂ x z)) (sf x) μHE[d - 1] := (ha1 x hx).neg
    have hsub : IntegrableOn (fun z ↦ -(a₁ x z * b₂ x z) - a₂ x z * b₁ x z) (sf x) μHE[d - 1] :=
      hn1.sub (ha2 x hx)
    have hmul : IntegrableOn (fun z ↦ γ₀ * c x * (b₁ x z * b₂ x z)) (sf x) μHE[d - 1] :=
      (hb x hx).const_mul (γ₀ * c x)
    rw [heq, integral_add hsub hmul, integral_sub hn1 (ha2 x hx), integral_neg,
      integral_const_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]

omit [NeZero d] in
private lemma sum_mul_const_pull {α : Type*} (S : Finset α) (k : ℝ) (c b : α → ℝ) :
    ∑ x ∈ S, c x * (k * b x) = k * ∑ x ∈ S, c x * b x := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring

omit [NeZero d] in
private lemma integral_two_mul_sq_add {s : Set Euc[d]} {μ : Measure Euc[d]}
    (c₁ c₂ : ℝ) {f₁ f₂ : Euc[d] → ℝ}
    (hf1 : IntegrableOn (fun x ↦ (f₁ x) ^ 2) s μ) (hf2 : IntegrableOn (fun x ↦ (f₂ x) ^ 2) s μ) :
    ∫ x in s, 2 * (c₁ * (f₁ x) ^ 2 + c₂ * (f₂ x) ^ 2) ∂μ =
      2 * (c₁ * ∫ x in s, (f₁ x) ^ 2 ∂μ + c₂ * ∫ x in s, (f₂ x) ^ 2 ∂μ) := by
  rw [integral_const_mul (μ := μ.restrict s) (2 : ℝ),
    integral_add (hf1.const_mul c₁) (hf2.const_mul c₂),
    integral_const_mul (μ := μ.restrict s) c₁, integral_const_mul (μ := μ.restrict s) c₂]

private def dgAvgK (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : {q // q ∈ orientedInteriorFacets hmesh})
    (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  let hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
    ⟪data.cellK T1.1 (z.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
    ⟪data.cellK T2.1 (z.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫

private def dgJmp (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  let hF := orientedInteriorFacets_subset hmesh F.2
  (z.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
    (z.cellPoly ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ : Euc[d] → ℝ) x

omit [NeZero d] in
private def dgFluxD (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (F : {q // q ∈ Γ_D}) (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  let T1 : {S // S ∈ mesh} :=
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
  ⟪data.cellK T1.1 (z.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫

omit [NeZero d] in
private def dgValD (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (F : {q // q ∈ Γ_D}) (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  (z.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ :
    Euc[d] → ℝ) x

private def dgFluxBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v w : BrokenDGSpace hmesh p) : ℝ :=
  (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
    dgAvgK data hmesh F v x * dgJmp hmesh F w x ∂μHE[d - 1]) +
  ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
    dgFluxD data hmesh hpart F v x * dgValD hmesh hpart F w x ∂μHE[d - 1]

private def dgJumpBilinear (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v w : BrokenDGSpace hmesh p) : ℝ :=
  (∑ F ∈ (orientedInteriorFacets hmesh).attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
    ∫ x in simplexFace F.1.1 F.1.2, dgJmp hmesh F v x * dgJmp hmesh F w x ∂μHE[d - 1]) +
  ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
    ∫ x in simplexFace F.1.1 F.1.2, dgValD hmesh hpart F v x * dgValD hmesh hpart F w x ∂μHE[d - 1]

private lemma continuous_dgAvgK (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : {q // q ∈ orientedInteriorFacets hmesh})
    (z : BrokenDGSpace hmesh p) : Continuous (dgAvgK data hmesh F z) :=
  (continuous_const.mul (((data.cellK _).continuous.comp (dg_grad_cont z _)).inner
    continuous_const)).add (continuous_const.mul
    (((data.cellK _).continuous.comp (dg_grad_cont z _)).inner continuous_const))

private lemma continuous_dgJmp (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) (z : BrokenDGSpace hmesh p) :
    Continuous (dgJmp hmesh F z) := (dg_poly_cont z _).sub (dg_poly_cont z _)

omit [NeZero d] in
private lemma continuous_dgFluxD (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (F : {q // q ∈ Γ_D}) (z : BrokenDGSpace hmesh p) : Continuous (dgFluxD data hmesh hpart F z) :=
  ((data.cellK _).continuous.comp (dg_grad_cont z _)).inner continuous_const

omit [NeZero d] in
private lemma continuous_dgValD (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (F : {q // q ∈ Γ_D})
    (z : BrokenDGSpace hmesh p) : Continuous (dgValD hmesh hpart F z) := dg_poly_cont z _

private lemma dg_penalty_terms_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenDGSpace hmesh p) :
    dgVolBilinear data hmesh p v v + dgJumpBilinear data hmesh hpart v v =
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) := by
  rw [dgEnergyNormSq_apply, ← dgVolBilinear_eq_brokenEnergyNormSq data hmesh v, add_assoc]
  congr 1; dsimp only [dgJumpBilinear]; congr 1
  · rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      (data.sigmaF hmesh F / faceDiam F) * ∫ x in simplexFace F.1 F.2,
        ((brokenDGToBrokenH1 hmesh p v).facetJump F x) ^ 2 ∂μHE[d - 1]]
    refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae ?_)
    have hF := orientedInteriorFacets_subset hmesh F.2
    have htr2 := facetTrace_brokenDGToBrokenH1_ae v ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      (hmesh.interiorPartner F.1).2
    rw [show (μHE[d - 1]).restrict (simplexFace (hmesh.interiorPartner F.1).1
        (hmesh.interiorPartner F.1).2) = (μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2) by
      rw [← (hmesh.interiorPartner_spec hF).2.1]] at htr2
    filter_upwards [facetTrace_brokenDGToBrokenH1_ae v
      ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ F.1.2, htr2] with x hx1 hx2
    rw [show (brokenDGToBrokenH1 hmesh p v).facetJump F.1 x =
      (brokenDGToBrokenH1 hmesh p v).facetTrace ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        F.1.2 x - (brokenDGToBrokenH1 hmesh p v).facetTrace ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (hmesh.interiorPartner F.1).2 x from dite_eq_left hF, hx1, hx2]
    dsimp only [dgJmp]; ring
  · rw [← Finset.sum_attach Γ_D fun F ↦ (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, ((brokenDGToBrokenH1 hmesh p v).facetJump F x) ^ 2 ∂μHE[d - 1]]
    refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae ?_)
    have hFb := hpart.subset_dirichlet F.2
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    filter_upwards [facetTrace_brokenDGToBrokenH1_ae v
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.1.2] with x hx1
    rw [show (brokenDGToBrokenH1 hmesh p v).facetJump F.1 x =
      (brokenDGToBrokenH1 hmesh p v).facetTrace
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.1.2 x from
      (dite_eq_right hnot).trans (dite_eq_left hFb), hx1]
    dsimp only [dgValD]; ring

private lemma dgBilinear_eq_sipg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (v w : BrokenDGSpace hmesh p) :
    dgBilinear data hmesh hpart γ₀ p v w =
      sipgBilinear (fun x y ↦ dgVolBilinear data hmesh p x y)
        (dgFluxBilinear data hmesh hpart) (dgJumpBilinear data hmesh hpart) γ₀ v w := by
  rw [dgBilinear_def, sipgBilinear_def]
  have hInt := sum_face_sipg_split (orientedInteriorFacets hmesh).attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1) γ₀
    (fun F ↦ dgAvgK data hmesh F v) (fun F ↦ dgAvgK data hmesh F w)
    (fun F ↦ dgJmp hmesh F v) (fun F ↦ dgJmp hmesh F w)
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgAvgK data hmesh F v).mul
      (continuous_dgJmp hmesh F w)))
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgAvgK data hmesh F w).mul
      (continuous_dgJmp hmesh F v)))
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgJmp hmesh F v).mul
      (continuous_dgJmp hmesh F w)))
  have hDir := sum_face_sipg_split Γ_D.attach (fun F ↦ simplexFace F.1.1 F.1.2)
    (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1) γ₀
    (fun F ↦ dgFluxD data hmesh hpart F v) (fun F ↦ dgFluxD data hmesh hpart F w)
    (fun F ↦ dgValD hmesh hpart F v) (fun F ↦ dgValD hmesh hpart F w)
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgFluxD data hmesh hpart F v).mul
      (continuous_dgValD hmesh hpart F w)))
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgFluxD data hmesh hpart F w).mul
      (continuous_dgValD hmesh hpart F v)))
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgValD hmesh hpart F v).mul
      (continuous_dgValD hmesh hpart F w)))
  change dgVolBilinear data hmesh p v w + dgIntBilinear data hmesh γ₀ p v w +
    dgDirBilinear data hmesh hpart γ₀ p v w = _
  change dgIntBilinear data hmesh γ₀ p v w = _ at hInt
  change dgDirBilinear data hmesh hpart γ₀ p v w = _ at hDir
  rw [hInt, hDir]; dsimp only [dgFluxBilinear, dgJumpBilinear]; ring

private lemma dgJumpBilinear_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenDGSpace hmesh p) : 0 ≤ dgJumpBilinear data hmesh hpart v v :=
  add_nonneg (Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
      (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ mul_self_nonneg _))
    (Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
      (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
      (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ mul_self_nonneg _))

private lemma abs_dgJumpBilinear_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (u v : BrokenDGSpace hmesh p) :
    |dgJumpBilinear data hmesh hpart u v| ≤
      Real.sqrt (dgJumpBilinear data hmesh hpart u u) *
        Real.sqrt (dgJumpBilinear data hmesh hpart v v) := by
  have hcs : dgJumpBilinear data hmesh hpart u v ^ 2 ≤
      dgJumpBilinear data hmesh hpart u u * dgJumpBilinear data hmesh hpart v v := by
    refine quad_discriminant_le (dgJumpBilinear_nonneg data hmesh hpart v) fun t ↦ ?_
    have hquad := dgJumpBilinear_nonneg data hmesh hpart (u + t • v)
    have hint : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        ∫ x in simplexFace F.1.1 F.1.2,
          dgJmp hmesh F (u + t • v) x * dgJmp hmesh F (u + t • v) x ∂μHE[d - 1] =
        (∫ x in simplexFace F.1.1 F.1.2, dgJmp hmesh F u x * dgJmp hmesh F u x ∂μHE[d - 1]) +
        2 * t * (∫ x in simplexFace F.1.1 F.1.2,
          dgJmp hmesh F u x * dgJmp hmesh F v x ∂μHE[d - 1]) +
        t ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
          dgJmp hmesh F v x * dgJmp hmesh F v x ∂μHE[d - 1]) := fun F ↦ by
      simp_rw [show ∀ x, dgJmp hmesh F (u + t • v) x = dgJmp hmesh F u x + t * dgJmp hmesh F v x by
        intro x; simp [dgJmp, BrokenDGSpace.add_cellPoly, BrokenDGSpace.smul_cellPoly]; ring]
      exact integral_quad_expand (integrableOn_face_continuous
          ((continuous_dgJmp hmesh F u).mul (continuous_dgJmp hmesh F u)))
        (integrableOn_face_continuous
          ((continuous_dgJmp hmesh F u).mul (continuous_dgJmp hmesh F v)))
        (integrableOn_face_continuous
          ((continuous_dgJmp hmesh F v).mul (continuous_dgJmp hmesh F v))) t
    have hdir : ∀ F : {q // q ∈ Γ_D},
        ∫ x in simplexFace F.1.1 F.1.2,
          dgValD hmesh hpart F (u + t • v) x * dgValD hmesh hpart F (u + t • v) x ∂μHE[d - 1] =
        (∫ x in simplexFace F.1.1 F.1.2,
          dgValD hmesh hpart F u x * dgValD hmesh hpart F u x ∂μHE[d - 1]) +
        2 * t * (∫ x in simplexFace F.1.1 F.1.2,
          dgValD hmesh hpart F u x * dgValD hmesh hpart F v x ∂μHE[d - 1]) +
        t ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
          dgValD hmesh hpart F v x * dgValD hmesh hpart F v x ∂μHE[d - 1]) := fun F ↦ by
      simp_rw [show ∀ x, dgValD hmesh hpart F (u + t • v) x =
          dgValD hmesh hpart F u x + t * dgValD hmesh hpart F v x by
        intro x; simp [dgValD, BrokenDGSpace.add_cellPoly, BrokenDGSpace.smul_cellPoly]]
      exact integral_quad_expand (integrableOn_face_continuous
          ((continuous_dgValD hmesh hpart F u).mul (continuous_dgValD hmesh hpart F u)))
        (integrableOn_face_continuous
          ((continuous_dgValD hmesh hpart F u).mul (continuous_dgValD hmesh hpart F v)))
        (integrableOn_face_continuous
          ((continuous_dgValD hmesh hpart F v).mul (continuous_dgValD hmesh hpart F v))) t
    have hexp : dgJumpBilinear data hmesh hpart (u + t • v) (u + t • v) =
        dgJumpBilinear data hmesh hpart u u + 2 * t * dgJumpBilinear data hmesh hpart u v +
          t ^ 2 * dgJumpBilinear data hmesh hpart v v := by
      dsimp only [dgJumpBilinear]; simp_rw [hint, hdir, mul_add, Finset.sum_add_distrib,
        sum_mul_const_pull]; ring
    linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dgJumpBilinear_nonneg data hmesh hpart u)]
  exact Real.sqrt_le_sqrt hcs

private lemma abs_dgFluxBilinear_le {C_tr : ℝ} (hd : 2 ≤ d) (hCtr_pos : 0 < C_tr)
    (hCtr : ∀ {T : MeshSimplex[d]}, IsShapeRegularSimplex T σ → ∀ i : Fin (d + 1),
      ∀ {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
        ∫ x in simplexFace T i, (q x) ^ 2 ∂μHE[d - 1] ≤
          C_tr * (faceDiam (T, i))⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (u v : BrokenDGSpace hmesh p) :
    |dgFluxBilinear data hmesh hpart u v| ≤
      Real.sqrt (2 * C_tr * ((d : ℝ) + 1)) *
        Real.sqrt (dgVolBilinear data hmesh p u u) *
        Real.sqrt (dgJumpBilinear data hmesh hpart v v) := by
  classical
  let C_flux := Real.sqrt (2 * C_tr * ((d : ℝ) + 1))
  let A_int := ∑ F ∈ (orientedInteriorFacets hmesh).attach,
    (data.sigmaF hmesh F.1 / faceDiam F.1)⁻¹ *
      ∫ x in simplexFace F.1.1 F.1.2, (dgAvgK data hmesh F u x) ^ 2 ∂μHE[d - 1]
  let A_dir := ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1)⁻¹ *
    ∫ x in simplexFace F.1.1 F.1.2, (dgFluxD data hmesh hpart F u x) ^ 2 ∂μHE[d - 1]
  let J_int := ∑ F ∈ (orientedInteriorFacets hmesh).attach,
    (data.sigmaF hmesh F.1 / faceDiam F.1) *
      ∫ x in simplexFace F.1.1 F.1.2, (dgJmp hmesh F v x) ^ 2 ∂μHE[d - 1]
  let J_dir := ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
    ∫ x in simplexFace F.1.1 F.1.2, (dgValD hmesh hpart F v x) ^ 2 ∂μHE[d - 1]
  have hAint_nn : 0 ≤ A_int := Finset.sum_nonneg fun F _ ↦ mul_nonneg (inv_nonneg.mpr (div_nonneg
    (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh F.2)).1).le (faceDiam_nonneg F.1)))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hAdir_nn : 0 ≤ A_dir := Finset.sum_nonneg fun F _ ↦ mul_nonneg (inv_nonneg.mpr (div_nonneg
    (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1).le (faceDiam_nonneg F.1)))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJint_nn : 0 ≤ J_int := Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos
    hmesh (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le
    (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJdir_nn : 0 ≤ J_dir := Finset.sum_nonneg fun F _ ↦ mul_nonneg (div_nonneg (data.sigmaF_pos
    hmesh (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
    (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum1 := abs_sum_weighted_face_integral_le (orientedInteriorFacets hmesh).attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
      (orientedInteriorFacets_subset hmesh F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ dgAvgK data hmesh F u) (fun F ↦ dgJmp hmesh F v)
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgAvgK data hmesh F u).pow 2))
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgJmp hmesh F v).pow 2))
    (fun F _ ↦ integrableOn_face_continuous
      ((continuous_dgAvgK data hmesh F u).mul (continuous_dgJmp hmesh F v)))
  have hsum2 := abs_sum_weighted_face_integral_le Γ_D.attach
    (fun F ↦ simplexFace F.1.1 F.1.2) (fun F ↦ data.sigmaF hmesh F.1 / faceDiam F.1)
    (fun F _ ↦ div_pos (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_dirichlet F.2)).1) (faceDiam_pos hd F.1))
    (fun F ↦ dgFluxD data hmesh hpart F u) (fun F ↦ dgValD hmesh hpart F v)
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgFluxD data hmesh hpart F u).pow 2))
    (fun F _ ↦ integrableOn_face_continuous ((continuous_dgValD hmesh hpart F v).pow 2))
    (fun F _ ↦ integrableOn_face_continuous
      ((continuous_dgFluxD data hmesh hpart F u).mul (continuous_dgValD hmesh hpart F v)))
  let E_K : MeshSimplex[d] → ℝ := fun T ↦ if hT : T ∈ mesh then
    ∫ x in T.closedInterior, ⟪data.cellK T (u.cellGrad ⟨T, hT⟩ x), u.cellGrad ⟨T, hT⟩ x⟫ else 0
  have hEK_nn : ∀ T ∈ mesh, 0 ≤ E_K T := fun T hT ↦ by
    simp only [E_K, dite_eq_left hT]; exact integral_nonneg fun x ↦
      (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans (data.hk_bounds T hT _).1
  have hEK_sum : ∑ T ∈ mesh, E_K T ≤ dgVolBilinear data hmesh p u u := by
    rw [← Finset.sum_attach mesh E_K, dgVolBilinear_apply]
    refine Finset.sum_le_sum fun T _ ↦ ?_; simp only [E_K, dite_eq_left T.2]
    have hc1 : Continuous (fun x ↦ ⟪data.cellK T.1 (u.cellGrad T x), u.cellGrad T x⟫) :=
      ((data.cellK T.1).continuous.comp (dg_grad_cont u T)).inner (dg_grad_cont u T)
    exact setIntegral_mono_on (integrableOn_closedInterior_continuous hc1)
      (integrableOn_closedInterior_continuous
        ((continuous_const.mul ((dg_poly_cont u T).mul (dg_poly_cont u T))).add hc1))
      (isClosed_closedInterior T.1).measurableSet
      fun x _ ↦ le_add_of_nonneg_left (mul_nonneg data.hμ.le (mul_self_nonneg _))
  have hflux : ∀ {T : {S // S ∈ mesh}} (j : Fin (d + 1)) (n : Euc[d]),
      ∫ x in simplexFace T.1 j, ⟪data.cellK T.1 (u.cellGrad T x), n⟫ ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam (T.1, j))⁻¹ * ⟪data.cellK T.1 n, n⟫ * E_K T.1 := fun {T} j n ↦ by
    let q : Euc[d] → ℝ := fun x ↦ ⟪data.cellK T.1 (u.cellGrad T x), n⟫
    have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p := by
      rw [show q = fun x ↦ ⟪gradient (u.cellPoly T : Euc[d] → ℝ) x, data.cellK T.1 n⟫ from
        funext fun x ↦ data.kSymm T.1 T.2 (u.cellGrad T x) n]
      exact poly_inner_grad_mem (u.cellPoly T) (data.cellK T.1 n)
    have hint_le : ∫ x in T.1.closedInterior, (q x) ^ 2 ≤ ⟪data.cellK T.1 n, n⟫ * E_K T.1 := by
      have hc2 : Continuous (fun x ↦ ⟪data.cellK T.1 n, n⟫ *
          ⟪data.cellK T.1 (u.cellGrad T x), u.cellGrad T x⟫) := continuous_const.mul
        (((data.cellK T.1).continuous.comp (dg_grad_cont u T)).inner (dg_grad_cont u T))
      refine (setIntegral_mono_on (integrableOn_closedInterior_continuous
        ((((data.cellK T.1).continuous.comp (dg_grad_cont u T)).inner continuous_const).pow 2))
        (integrableOn_closedInterior_continuous hc2)
        (isClosed_closedInterior T.1).measurableSet fun x _ ↦ ?_).trans_eq ?_
      · rw [mul_comm]; exact sq_inner_cellK_le data T.2 (u.cellGrad T x) n
      · rw [integral_const_mul]; simp only [E_K, dite_eq_left T.2]
    calc ∫ x in simplexFace T.1 j, (q x) ^ 2 ∂μHE[d - 1]
        ≤ C_tr * (faceDiam (T.1, j))⁻¹ * ∫ x in T.1.closedInterior, (q x) ^ 2 :=
          hCtr (hmesh.isShapeRegularSimplex T.2) j hq_mem
      _ ≤ C_tr * (faceDiam (T.1, j))⁻¹ * (⟪data.cellK T.1 n, n⟫ * E_K T.1) :=
          mul_le_mul_of_nonneg_left hint_le
            (mul_nonneg hCtr_pos.le (inv_nonneg.mpr (faceDiam_pos hd (T.1, j)).le))
      _ = _ := by ring
  have hAint_le : A_int ≤ 2 * C_tr *
      ∑ F ∈ orientedInteriorFacets hmesh, (E_K F.1 + E_K (hmesh.interiorPartner F).1) := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      E_K F.1 + E_K (hmesh.interiorPartner F).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, hT1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1, hT2⟩
    let nF := simplexOutwardNormal F.1.1 F.1.2
    let A1 := fun x ↦ ⟪data.cellK T1.1 (u.cellGrad T1 x), nF⟫
    let A2 := fun x ↦ ⟪data.cellK T2.1 (u.cellGrad T2 x), nF⟫
    have hA1_c : Continuous A1 :=
      ((data.cellK T1.1).continuous.comp (dg_grad_cont u T1)).inner continuous_const
    have hA2_c : Continuous A2 :=
      ((data.cellK T2.1).continuous.comp (dg_grad_cont u T2)).inner continuous_const
    have havg_sq : ∫ x in simplexFace F.1.1 F.1.2, (dgAvgK data hmesh F u x) ^ 2 ∂μHE[d - 1] ≤
        2 * (data.omegaPlus hmesh F.1 ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (A1 x) ^ 2 ∂μHE[d - 1] +
          data.omegaMinus hmesh F.1 ^ 2 *
            ∫ x in simplexFace F.1.1 F.1.2, (A2 x) ^ 2 ∂μHE[d - 1]) := by
      have hg2 : Continuous (fun x ↦ 2 * (data.omegaPlus hmesh F.1 ^ 2 * (A1 x) ^ 2 +
          data.omegaMinus hmesh F.1 ^ 2 * (A2 x) ^ 2)) := continuous_const.mul
        ((continuous_const.mul (hA1_c.pow 2)).add (continuous_const.mul (hA2_c.pow 2)))
      refine (setIntegral_mono_on (integrableOn_face_continuous (T := F.1.1) (i := F.1.2)
          ((continuous_dgAvgK data hmesh F u).pow 2)) (integrableOn_face_continuous hg2)
        (measurableSet_simplexFace F.1.1 F.1.2) fun x _ ↦ ?_).trans_eq
        (integral_two_mul_sq_add (data.omegaPlus hmesh F.1 ^ 2) (data.omegaMinus hmesh F.1 ^ 2)
          (integrableOn_face_continuous (T := F.1.1) (i := F.1.2) (hA1_c.pow 2))
          (integrableOn_face_continuous (T := F.1.1) (i := F.1.2) (hA2_c.pow 2)))
      change (data.omegaPlus hmesh F.1 * A1 x + data.omegaMinus hmesh F.1 * A2 x) ^ 2 ≤
        2 * (data.omegaPlus hmesh F.1 ^ 2 * (A1 x) ^ 2 + data.omegaMinus hmesh F.1 ^ 2 * (A2 x) ^ 2)
      nlinarith [sq_nonneg (data.omegaPlus hmesh F.1 * A1 x - data.omegaMinus hmesh F.1 * A2 x)]
    have htr1 : ∫ x in simplexFace F.1.1 F.1.2, (A1 x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K T1.1 := hflux (T := T1) F.1.2 nF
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
    rw [inv_div]
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgAvgK data hmesh F u x) ^ 2 ∂μHE[d - 1]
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
  have hAdir_le : A_dir ≤ 2 * C_tr * ∑ F ∈ Γ_D, E_K F.1 := by
    rw [← Finset.sum_attach Γ_D fun F ↦ E_K F.1, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hFb := hpart.subset_dirichlet F.2; have hT1 := (mem_boundaryMeshFacets_iff.mp hFb).1
    have htr : ∫ x in simplexFace F.1.1 F.1.2, (dgFluxD data hmesh hpart F u x) ^ 2 ∂μHE[d - 1] ≤
        C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K F.1.1 :=
      hflux (T := ⟨F.1.1, hT1⟩) F.1.2 (simplexOutwardNormal F.1.1 F.1.2)
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    have hsig_eq : data.sigmaF hmesh F.1 = data.deltaPlus F.1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsig := data.sigmaF_pos hmesh hT1; have hdiam := faceDiam_pos hd F.1; rw [inv_div]
    calc (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (dgFluxD data hmesh hpart F u x) ^ 2 ∂μHE[d - 1]
        ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) *
            (C_tr * (faceDiam F.1)⁻¹ * data.deltaPlus F.1 * E_K F.1.1) :=
          mul_le_mul_of_nonneg_left htr (div_nonneg hdiam.le hsig.le)
      _ = C_tr * E_K F.1.1 := by
            rw [hsig_eq]; have hd_pos := data.deltaPlus_pos hT1; field_simp [hd_pos.ne', hdiam.ne']
      _ ≤ 2 * C_tr * E_K F.1.1 := by nlinarith [hCtr_pos, hEK_nn _ hT1]
  have hA_total : A_int + A_dir ≤ C_flux ^ 2 * dgVolBilinear data hmesh p u u := by
    have h2 : 2 * C_tr * ((∑ F ∈ orientedInteriorFacets hmesh,
          (E_K F.1 + E_K (hmesh.interiorPartner F).1)) + ∑ F ∈ Γ_D, E_K F.1) ≤
        2 * C_tr * (((d : ℝ) + 1) * dgVolBilinear data hmesh p u u) :=
      mul_le_mul_of_nonneg_left ((sum_interior_add_dirichlet_le hmesh hpart E_K hEK_nn).trans
        (mul_le_mul_of_nonneg_left hEK_sum (by positivity))) (by positivity)
    rw [show 2 * C_tr * (((d : ℝ) + 1) * dgVolBilinear data hmesh p u u) =
      C_flux ^ 2 * dgVolBilinear data hmesh p u u by rw [Real.sq_sqrt (by positivity)]; ring] at h2
    linarith [hAint_le, hAdir_le]
  have hpair_cs : Real.sqrt A_int * Real.sqrt J_int + Real.sqrt A_dir * Real.sqrt J_dir ≤
      Real.sqrt (A_int + A_dir) * Real.sqrt (J_int + J_dir) := by
    rw [← Real.sqrt_mul (add_nonneg hAint_nn hAdir_nn)]; apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (Real.sqrt A_int * Real.sqrt J_dir - Real.sqrt A_dir * Real.sqrt J_int),
      Real.sq_sqrt hAint_nn, Real.sq_sqrt hJint_nn, Real.sq_sqrt hAdir_nn, Real.sq_sqrt hJdir_nn,
      Real.sqrt_nonneg A_int, Real.sqrt_nonneg J_dir, Real.sqrt_nonneg A_dir,
      Real.sqrt_nonneg J_int]
  calc |dgFluxBilinear data hmesh hpart u v|
      ≤ |∑ F ∈ (orientedInteriorFacets hmesh).attach,
            ∫ x in simplexFace F.1.1 F.1.2,
              dgAvgK data hmesh F u x * dgJmp hmesh F v x ∂μHE[d - 1]| +
          |∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
            dgFluxD data hmesh hpart F u x * dgValD hmesh hpart F v x ∂μHE[d - 1]| :=
        abs_add_le _ _
    _ ≤ Real.sqrt A_int * Real.sqrt J_int + Real.sqrt A_dir * Real.sqrt J_dir :=
        add_le_add hsum1 hsum2
    _ ≤ Real.sqrt (A_int + A_dir) * Real.sqrt (J_int + J_dir) := hpair_cs
    _ ≤ Real.sqrt (C_flux ^ 2 * dgVolBilinear data hmesh p u u) *
          Real.sqrt (dgJumpBilinear data hmesh hpart v v) := by
        rw [show J_int + J_dir = dgJumpBilinear data hmesh hpart v v by
          simp only [J_int, J_dir, dgJumpBilinear, sq]]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA_total) (Real.sqrt_nonneg _)
    _ = C_flux * Real.sqrt (dgVolBilinear data hmesh p u u) *
          Real.sqrt (dgJumpBilinear data hmesh hpart v v) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]

end PredictionHelpers

section PredictionWellPosedness

/-- `K`-robust coercivity and boundedness (`\eqref{eq_coercivity}`) of `dgBilinear`, with
constants `γ_min`, `c_coer` depending only on `(d, p, σ)`, and `C_bnd` depending only on
`(d, p, σ, γ₀)`, strictly independent of `h`, `Q`, and `K`. -/
theorem exists_dgBilinear_coercive_bounded (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∃ c_coer > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C_bnd > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N),
        (∀ v : BrokenDGSpace hmesh p,
          c_coer * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) ≤
            dgBilinear data hmesh hpart γ₀ p v v) ∧
        (∀ v w : BrokenDGSpace hmesh p,
          |dgBilinear data hmesh hpart γ₀ p v w| ≤
            C_bnd * dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) *
              dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w)) := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_simplicial_poly_face_sq_le d p hd σ
  let C_flux := Real.sqrt (2 * C_tr * ((d : ℝ) + 1)); let γ_min := 2 * C_flux ^ 2 + 1 / 2
  refine ⟨γ_min, by positivity, 1 / 2, by norm_num, fun γ₀ hγ₀ ↦
    ⟨1 + 2 * C_flux + |γ₀|, by positivity, fun {Ω mesh Q Γ_D Γ_N} hmesh hpart data ↦ ?_⟩⟩
  let gradSq : BrokenDGSpace hmesh p → ℝ := fun v ↦ dgVolBilinear data hmesh p v v
  let jumpSq : BrokenDGSpace hmesh p → ℝ := fun v ↦ dgJumpBilinear data hmesh hpart v v
  have henergy_eq : ∀ v, sipgEnergySq gradSq jumpSq v =
      dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) := fun v ↦ by
    rw [sipgEnergySq_def, ← dg_penalty_terms_eq data hmesh hpart v]
  refine ⟨fun v ↦ ?_, fun v w ↦ ?_⟩
  · have hc := sipgBilinear_coercive (aHat := fun x y ↦ dgVolBilinear data hmesh p x y)
      (flux := dgFluxBilinear data hmesh hpart) (jump := dgJumpBilinear data hmesh hpart)
      (gradSq := gradSq) (jumpSq := jumpSq) (c₁ := 1) (C_tr := C_flux) (γ := γ₀)
      (by norm_num) (dgVolBilinear_nonneg data hmesh) (dgJumpBilinear_nonneg data hmesh hpart)
      (fun z ↦ by simp [gradSq]) (fun _ ↦ rfl)
      (abs_dgFluxBilinear_le hd hCtr_pos hCtr data hmesh hpart)
      (by dsimp only [γ_min] at hγ₀; linarith) v
    rw [dgBilinear_eq_sipg, ← henergy_eq]; exact hc
  · have hb := sipgBilinear_continuous (aHat := fun x y ↦ dgVolBilinear data hmesh p x y)
      (flux := dgFluxBilinear data hmesh hpart) (jump := dgJumpBilinear data hmesh hpart)
      (gradSq := gradSq) (jumpSq := jumpSq) (c₂ := 1) (C_tr := C_flux) (γ := γ₀)
      (by norm_num) (Real.sqrt_nonneg _) (dgVolBilinear_nonneg data hmesh)
      (dgJumpBilinear_nonneg data hmesh hpart)
      (fun u z ↦ by simpa [gradSq] using abs_dgVolBilinear_le data hmesh u z)
      (abs_dgFluxBilinear_le hd hCtr_pos hCtr data hmesh hpart)
      (abs_dgJumpBilinear_le data hmesh hpart) v w
    rw [dgBilinear_eq_sipg, dgEnergyNorm_apply, dgEnergyNorm_apply, ← henergy_eq v, ← henergy_eq w]
    exact hb

/-- Metric lifting operator `L_h : V_h^p →ₗ[ℝ] V_h^p` satisfying
`⟪L_h v, w⟫ = a_h(v, w)` for all `v, w ∈ V_h^p`. -/
def metricLifting {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) : BrokenDGSpace hmesh p →ₗ[ℝ] BrokenDGSpace hmesh p where
  toFun v := (InnerProductSpace.toDual ℝ (BrokenDGSpace hmesh p)).symm
    (dgBilinear data hmesh hpart γ₀ p v).toContinuousLinearMap
  map_add' u v := by
    apply ext_inner_right ℝ; intro w
    simp [inner_add_left, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  map_smul' r v := by
    apply ext_inner_right ℝ; intro w
    simp [real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
      LinearMap.coe_toContinuousLinearMap']

@[simp, grind =]
theorem inner_metricLifting {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    ⟪metricLifting data hmesh hpart γ₀ p v, w⟫ = dgBilinear data hmesh hpart γ₀ p v w := by
  change ⟪(InnerProductSpace.toDual ℝ (BrokenDGSpace hmesh p)).symm
    (dgBilinear data hmesh hpart γ₀ p v).toContinuousLinearMap, w⟫ = _
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']

/-- Well-posedness of the prediction step (`\eqref{eq_scheme_step1}`) from any positive
coercivity constant `c_coer > 0`. -/
theorem existsUnique_predictionSol_of_coercive {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {γ₀ c_coer : ℝ} (hc : 0 < c_coer) (p : ℕ)
    (hcoer : ∀ v : BrokenDGSpace hmesh p,
      c_coer * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) ≤
        dgBilinear data hmesh hpart γ₀ p v v) :
    ∃! ubar : BrokenDGSpace hmesh p, IsPredictionSol data hmesh hpart γ₀ p ubar := by
  let L := metricLifting data hmesh hpart γ₀ p
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
    have h0 : dgBilinear data hmesh hpart γ₀ p v v = 0 := by
      rw [← inner_metricLifting data hmesh hpart γ₀ p v v, hv, inner_zero_left]
    linarith [hcoer v, mul_pos hc (dgEnergyNormSq_pos_of_ne_zero data hmesh hpart hv0)]
  let l_rep : BrokenDGSpace hmesh p :=
    (InnerProductSpace.toDual ℝ (BrokenDGSpace hmesh p)).symm
      (dgLinearForm data hmesh hpart γ₀ p).toContinuousLinearMap
  have hl_rep : ∀ v, ⟪l_rep, v⟫ = dgLinearForm data hmesh hpart γ₀ p v := fun v ↦ by
    change ⟪(InnerProductSpace.toDual ℝ (BrokenDGSpace hmesh p)).symm
      (dgLinearForm data hmesh hpart γ₀ p).toContinuousLinearMap, v⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨ubar, hubar, huniq⟩ := hbij.existsUnique l_rep
  exact ⟨ubar, fun v ↦ by rw [← inner_metricLifting, hubar, hl_rep], fun u' hu' ↦ huniq u'
    (ext_inner_right ℝ fun v ↦ by rw [inner_metricLifting, hl_rep]; exact hu' v)⟩

/-- Well-posedness of the prediction step (`\eqref{eq_scheme_step1}`) for all `γ₀ ≥ γ_min`,
with `γ_min > 0` depending only on `(d, p, σ)`. -/
theorem existsUnique_predictionSol (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min,
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N),
        ∃! ubar : BrokenDGSpace hmesh p, IsPredictionSol data hmesh hpart γ₀ p ubar := by
  obtain ⟨γ_min, hγ_pos, c_coer, hc_pos, hcb⟩ := exists_dgBilinear_coercive_bounded d p hd σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ {Ω mesh Q Γ_D Γ_N} hmesh hpart data ↦ ?_⟩
  obtain ⟨_, _, hcoer⟩ := hcb γ₀ hγ₀
  exact existsUnique_predictionSol_of_coercive data hmesh hpart hc_pos p (hcoer hmesh hpart data).1

end PredictionWellPosedness

end Papers.arxiv_2611_13588

end
