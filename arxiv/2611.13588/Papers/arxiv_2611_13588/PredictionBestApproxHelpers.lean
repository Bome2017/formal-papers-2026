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

public import Papers.arxiv_2611_13588.AposterioriEquivalence
public import Papers.arxiv_2611_13588.AposterioriOswaldScaled
public import Papers.arxiv_2611_13588.PredictionWellPosedness

/-!
# Residual Identities for the Prediction-Step Best Approximation

Establishes the conforming and broken residual decompositions
(`abs_dgLinearForm_sub_dgBilinear_conforming_le` and `dgLinearForm_sub_dgBilinear_broken`)
for `v_h ∈ BrokenDGSpace hmesh p`, supporting `lemma_prediction_best_approximation`, under standard
Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section BestApproxHelpers

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

lemma abs_integral_mul_le_sqrt_mul_sqrt {d : ℕ} {μ : Measure Euc[d]} {s : Set Euc[d]}
    {f g : Euc[d] → ℝ} (hf : MemLp f 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s)) :
    |∫ x in s, f x * g x ∂μ| ≤
      Real.sqrt (∫ x in s, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x in s, (g x) ^ 2 ∂μ) :=
  abs_setIntegral_mul_le_sqrt' hf.integrable_sq hg.integrable_sq (hf.integrable_mul hg)

private lemma contRhs_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenH1Fun hmesh) :
    contRhs data hmesh hpart v =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value (v.cell T) x) +
        ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2, data.gN x * v.facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
          ∂μHE[d - 1] := rfl

private lemma contBilinear_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
    contBilinear data hmesh u v =
      brokenContBilinear data hmesh (w1pToBrokenH1 hmesh u) (w1pToBrokenH1 hmesh v) := rfl

omit [NeZero d] in
private lemma cellResidual_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (x : Euc[d]) :
    cellResidual data v T x =
      data.f x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
        data.μ * (v.cellPoly T : Euc[d] → ℝ) x := rfl

private lemma dgAvgK'_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : {q // q ∈ orientedInteriorFacets hmesh})
    {p : ℕ} (v : BrokenDGSpace hmesh p) (x : Euc[d]) :
    dgAvgK' data hmesh F v x =
      let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
        ⟪data.cellK T1.1 (v.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
        ⟪data.cellK T2.1 (v.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ := rfl

omit [NeZero d] in
private lemma dgValD'_eq (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (F : {q // q ∈ Γ_D}) {p : ℕ}
    (v : BrokenDGSpace hmesh p) (x : Euc[d]) :
    dgValD' hmesh hpart F v x =
      (v.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ :
        Euc[d] → ℝ) x := rfl

omit [NeZero d] in
private lemma dgFluxD'_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (F : {q // q ∈ Γ_D}) {p : ℕ} (v : BrokenDGSpace hmesh p) (x : Euc[d]) :
    dgFluxD' data hmesh hpart F v x =
      ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ x),
        simplexOutwardNormal F.1.1 F.1.2⟫ := rfl

omit [NeZero d] in
private lemma dgVolBilinear_def' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgVolBilinear data hmesh p v w = ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
      (data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * (w.cellPoly T : Euc[d] → ℝ) x) +
        ⟪data.cellK T.1 (v.cellGrad T x), w.cellGrad T x⟫) := rfl

private lemma dgIntBilinear_def' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgIntBilinear data hmesh γ₀ p v w =
      ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          (- dgAvgK' data hmesh F v x * dgJmp' hmesh F w x -
            dgAvgK' data hmesh F w x * dgJmp' hmesh F v x +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgJmp' hmesh F v x * dgJmp' hmesh F w x) ∂μHE[d - 1] := rfl

private lemma dgDirBilinear_def' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgDirBilinear data hmesh hpart γ₀ p v w =
      ∑ F ∈ Γ_D.attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          (- dgFluxD' data hmesh hpart F v x * dgValD' hmesh hpart F w x -
            dgFluxD' data hmesh hpart F w x * dgValD' hmesh hpart F v x +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgValD' hmesh hpart F v x * dgValD' hmesh hpart F w x) ∂μHE[d - 1] := rfl

private lemma brokenContBilinear_sub_left (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v w : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh (u - v) w =
      brokenContBilinear data hmesh u w - brokenContBilinear data hmesh v w := by
  simp only [brokenContBilinear_def'']
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have huw : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (u.cell T) x *
        TauCeti.W1p.value (w.cell T) x) +
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x), TauCeti.W1p.gradient (w.cell T) x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (u.cell T) x *
        TauCeti.W1p.value (w.cell T) x)) (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
    have hK := lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (u.cell T))
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x),
        TauCeti.W1p.gradient (w.cell T) x⟫)
        (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (u.cell T)))
        (TauCeti.W1p.gradient (w.cell T))).congr (by
        filter_upwards [hK] with x hx; rw [hx])
    exact h1.add h2
  have hvw : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (v.cell T) x *
        TauCeti.W1p.value (w.cell T) x) +
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x), TauCeti.W1p.gradient (w.cell T) x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (v.cell T) x *
        TauCeti.W1p.value (w.cell T) x)) (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
    have hK := lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (v.cell T))
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
        TauCeti.W1p.gradient (w.cell T) x⟫)
        (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (v.cell T)))
        (TauCeti.W1p.gradient (w.cell T))).congr (by
        filter_upwards [hK] with x hx; rw [hx])
    exact h1.add h2
  rw [← integral_sub huw hvw]
  refine integral_congr_ae ?_
  have hsub_c : (u - v).cell T = u.cell T - v.cell T := rfl
  rw [← coe_simplexOpen T.1, hsub_c]
  have hv_ae := TauCeti.W1p.value_sub_ae (u.cell T) (v.cell T)
  have hg_ae : (TauCeti.W1p.gradient (u.cell T - v.cell T) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (simplexOpen T.1 : Set Euc[d])]
      fun x ↦ TauCeti.W1p.gradient (u.cell T) x - TauCeti.W1p.gradient (v.cell T) x := by
    rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [hv_ae, hg_ae] with x hxv hxg
  rw [hxv, hxg]; simp only [Pi.sub_apply, map_sub, inner_sub_left]; ring

private lemma abs_brokenContBilinear_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v w : BrokenH1Fun hmesh) :
    |brokenContBilinear data hmesh v w| ≤
      Real.sqrt (brokenEnergyNormSq data hmesh v) *
        Real.sqrt (brokenEnergyNormSq data hmesh w) := by
  have hsym : ∀ x y : BrokenH1Fun hmesh,
      brokenContBilinear data hmesh x y = brokenContBilinear data hmesh y x := fun x y ↦ by
    simp only [brokenContBilinear_def'']
    refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [real_inner_comm, data.kSymm T.1 T.2, mul_comm (TauCeti.W1p.value (x.cell T) z)]
  have hnn : ∀ x : BrokenH1Fun hmesh, 0 ≤ brokenContBilinear data hmesh x x := fun x ↦ by
    simp only [brokenContBilinear_def'']
    refine Finset.sum_nonneg fun T _ ↦ integral_nonneg fun z ↦ ?_
    exact add_nonneg (mul_nonneg data.hμ.le (mul_self_nonneg _))
      ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
        (data.hk_bounds T.1 T.2 _).1)
  have hadd_left : ∀ x y z : BrokenH1Fun hmesh,
      brokenContBilinear data hmesh (x + y) z =
        brokenContBilinear data hmesh x z + brokenContBilinear data hmesh y z := fun x y z ↦ by
    have h : x + y = x - (-y) := by abel
    have hneg : brokenContBilinear data hmesh (-y) z = -brokenContBilinear data hmesh y z := by
      simp only [brokenContBilinear_def'', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← integral_neg]; refine integral_congr_ae ?_
      have hc : (-y).cell T = -y.cell T := rfl
      rw [← coe_simplexOpen T.1, hc]
      have hv := TauCeti.W1p.value_neg_ae (y.cell T)
      have hg : (TauCeti.W1p.gradient (-y.cell T) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (simplexOpen T.1 : Set Euc[d])]
          fun a ↦ -TauCeti.W1p.gradient (y.cell T) a := by
        rw [TauCeti.W1p.gradient_neg]; exact Lp.coeFn_neg _
      filter_upwards [hv, hg] with a hva hga
      rw [hva, hga, Pi.neg_apply, map_neg, inner_neg_left]; ring
    rw [h, brokenContBilinear_sub_left, hneg, sub_neg_eq_add]
  have hsmul_left : ∀ (t : ℝ) (x z : BrokenH1Fun hmesh),
      brokenContBilinear data hmesh (t • x) z = t * brokenContBilinear data hmesh x z :=
    fun t x z ↦ by
      simp only [brokenContBilinear_def'', Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      have hc : (t • x).cell T = t • x.cell T := rfl
      have hgrad : TauCeti.W1p.gradient (t • x.cell T) = t • TauCeti.W1p.gradient (x.cell T) := by
        rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
      rw [← coe_simplexOpen T.1, hc]
      filter_upwards [TauCeti.W1p.value_smul_ae t (x.cell T),
        hgrad ▸ Lp.coeFn_smul t (TauCeti.W1p.gradient (x.cell T))] with a hva hga
      rw [hva, hga]; simp only [Pi.smul_apply, smul_eq_mul, map_smul, real_inner_smul_left]; ring
  have hcs : brokenContBilinear data hmesh v w ^ 2 ≤
      brokenContBilinear data hmesh v v * brokenContBilinear data hmesh w w := by
    have hq : ∀ t : ℝ, 0 ≤ brokenContBilinear data hmesh v v +
        2 * brokenContBilinear data hmesh v w * t +
        brokenContBilinear data hmesh w w * t ^ 2 := fun t ↦ by
      have h0 := hnn (v + t • w)
      have h1 : brokenContBilinear data hmesh (v + t • w) (v + t • w) =
          brokenContBilinear data hmesh v v + 2 * brokenContBilinear data hmesh v w * t +
            brokenContBilinear data hmesh w w * t ^ 2 := by
        rw [hadd_left, hsym v, hsym (t • w), hadd_left, hadd_left,
          hsmul_left, hsmul_left, hsym v (t • w), hsmul_left, hsym w (t • w), hsmul_left, hsym w v]
        ring
      linarith
    rcases eq_or_lt_of_le (hnn w) with hw0 | hw_pos
    · have hw0' : brokenContBilinear data hmesh w w = 0 := hw0.symm
      rw [hw0', mul_zero]
      rw [hw0'] at hq; simp only [zero_mul, add_zero] at hq
      have hvw0 : brokenContBilinear data hmesh v w = 0 := by
        by_contra hne
        have hbad := hq (-(brokenContBilinear data hmesh v v + 1) /
          (2 * brokenContBilinear data hmesh v w))
        have heq : 2 * brokenContBilinear data hmesh v w *
            (-(brokenContBilinear data hmesh v v + 1) /
              (2 * brokenContBilinear data hmesh v w)) =
            -(brokenContBilinear data hmesh v v + 1) := by field_simp [hne]
        linarith
      rw [hvw0]; norm_num
    · have hbad := hq (-brokenContBilinear data hmesh v w / brokenContBilinear data hmesh w w)
      have hmul := mul_le_mul_of_nonneg_left hbad hw_pos.le
      have heq : brokenContBilinear data hmesh w w *
          (brokenContBilinear data hmesh v v + 2 * brokenContBilinear data hmesh v w *
            (-brokenContBilinear data hmesh v w / brokenContBilinear data hmesh w w) +
            brokenContBilinear data hmesh w w *
              (-brokenContBilinear data hmesh v w / brokenContBilinear data hmesh w w) ^ 2) =
          brokenContBilinear data hmesh v v * brokenContBilinear data hmesh w w -
            brokenContBilinear data hmesh v w ^ 2 := by
        field_simp [hw_pos.ne']; ring
      linarith
  rw [brokenEnergyNormSq_def'', brokenEnergyNormSq_def'', ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (hnn v)]
  exact Real.sqrt_le_sqrt hcs

private lemma dgJmp_conforming_eqOn {p : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (w₀ : ConformingScalarFE hmesh p) (F : {q // q ∈ orientedInteriorFacets hmesh}) :
    EqOn (dgJmp' hmesh F (BrokenDGSpace.conformingToBrokenDG hmesh p w₀)) 0
      (simplexFace F.1.1 F.1.2) := by
  intro x hx
  have hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  have h1 : ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T1 : Euc[d] → ℝ) x =
      (w₀ : Euc[d] → ℝ) x := by
    rw [scalarFE_cellPoly_eq]
    exact (scalarFE_eqOn_closedInterior w₀ T1 hx.1).symm
  have h2 : ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T2 : Euc[d] → ℝ) x =
      (w₀ : Euc[d] → ℝ) x := by
    rw [scalarFE_cellPoly_eq]
    have hx2 : x ∈ T2.1.closedInterior := ((hmesh.interiorPartner_spec hF).2.1 ▸ hx).1
    exact (scalarFE_eqOn_closedInterior w₀ T2 hx2).symm
  change ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T1 : Euc[d] → ℝ) x -
      ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T2 : Euc[d] → ℝ) x = 0
  rw [h1, h2, sub_self]

private lemma dgValD_conforming_zero {p : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (w₀ : ConformingScalarFE hmesh p)
    (hw₀_dir : ∀ b ∈ Γ_D, EqOn (w₀ : Euc[d] → ℝ) 0 (simplexFace b.1 b.2))
    (F : {q // q ∈ Γ_D}) :
    EqOn (dgValD' hmesh hpart F (BrokenDGSpace.conformingToBrokenDG hmesh p w₀)) 0
      (simplexFace F.1.1 F.1.2) := by
  intro x hx
  let T1 : {S // S ∈ mesh} :=
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
  change ((BrokenDGSpace.conformingToBrokenDG hmesh p w₀).cellPoly T1 : Euc[d] → ℝ) x = 0
  rw [scalarFE_cellPoly_eq, ← scalarFE_eqOn_closedInterior w₀ T1 hx.1]
  exact hw₀_dir F.1 F.2 hx

theorem dgLinearForm_sub_dgBilinear_conforming
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu : IsWeakSolution data hmesh hpart u) (v_h : BrokenDGSpace hmesh p)
    (w₀ : ConformingScalarFE hmesh p)
    (hw₀_dir : ∀ b ∈ Γ_D, EqOn (w₀ : Euc[d] → ℝ) 0 (simplexFace b.1 b.2)) :
    let w₀_dg := BrokenDGSpace.conformingToBrokenDG hmesh p w₀
    let w₀_b := w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)
    let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h
    dgLinearForm data hmesh hpart γ₀ p w₀_dg - dgBilinear data hmesh hpart γ₀ p v_h w₀_dg =
      brokenContBilinear data hmesh err w₀_b -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]) -
      (∑ F ∈ Γ_D.attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]) := by
  intro w₀_dg w₀_b err
  have hw₀_mem : scalarFEToW1p hmesh w₀ ∈ dirichletZeroSubmodule hmesh hpart :=
    scalarFEToW1p_mem_dirichletZero hmesh hpart hw₀_dir
  have hu_weak : contBilinear data hmesh u (scalarFEToW1p hmesh w₀) =
      contRhs data hmesh hpart w₀_b := hu.2 _ hw₀_mem
  have hbw_eq : w₀_b = brokenDGToBrokenH1 hmesh p w₀_dg :=
    (brokenDGToBrokenH1_conformingToBrokenDG hmesh w₀).symm
  have hvol_v : dgVolBilinear data hmesh p v_h w₀_dg =
      brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p v_h) w₀_b := by
    rw [dgVolBilinear_def', brokenContBilinear_def'', hbw_eq]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
    refine (integral_congr_ae ?_).symm
    filter_upwards [value_brokenDGToBrokenH1_ae v_h T, gradient_brokenDGToBrokenH1_ae v_h T,
      value_brokenDGToBrokenH1_ae w₀_dg T, gradient_brokenDGToBrokenH1_ae w₀_dg T]
      with x hv1 hg1 hv2 hg2
    rw [hv1, hg1, hv2, hg2]
  have hlin_eq : dgLinearForm data hmesh hpart γ₀ p w₀_dg = contRhs data hmesh hpart w₀_b -
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        data.gD x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1] := by
    rw [dgLinearForm_def, contRhs_eq]
    have h1 : ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          data.f x * (w₀_dg.cellPoly T : Euc[d] → ℝ) x =
        ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value (w₀_b.cell T) x := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
      refine (integral_congr_ae ?_).symm
      rw [hbw_eq]
      filter_upwards [value_brokenDGToBrokenH1_ae w₀_dg T] with x hx
      rw [hx]
    have h2 : (∑ F ∈ Γ_N.attach,
          (let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
          ∫ x in simplexFace F.1.1 F.1.2,
            data.gN x * (w₀_dg.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1])) =
        ∑ b ∈ Γ_N.attach,
          (let T1 : {S // S ∈ mesh} :=
            ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩
          ∫ x in simplexFace b.1.1 b.1.2, data.gN x * w₀_b.facetTrace T1 b.1.2 x ∂μHE[d - 1]) := by
      refine Finset.sum_congr rfl fun F _ ↦ integral_congr_ae ?_
      rw [hbw_eq]
      filter_upwards [facetTrace_brokenDGToBrokenH1_ae w₀_dg
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ F.1.2]
        with x hx
      rw [hx]
    have h3 : (∑ F ∈ Γ_D.attach,
          (let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
          ∫ x in simplexFace F.1.1 F.1.2, (- ⟪data.cellK T1.1 (w₀_dg.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ + γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (w₀_dg.cellPoly T1 : Euc[d] → ℝ) x) * data.gD x ∂μHE[d - 1])) =
        - ∑ F ∈ Γ_D.attach,
          ∫ x in simplexFace F.1.1 F.1.2,
            data.gD x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1] := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      dsimp only
      rw [← integral_neg]
      refine setIntegral_congr_fun (isClosed_simplexFace F.1.1 F.1.2).measurableSet fun x hx ↦ ?_
      have hz := dgValD_conforming_zero hmesh hpart w₀ hw₀_dir F hx
      change (-dgFluxD' data hmesh hpart F w₀_dg x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            dgValD' hmesh hpart F w₀_dg x) * data.gD x =
        -(data.gD x * dgFluxD' data hmesh hpart F w₀_dg x)
      rw [hz, Pi.zero_apply]; ring
    rw [h1, h2, h3]; ring
  have hdgInt_eq : dgIntBilinear data hmesh γ₀ p v_h w₀_dg =
      - ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
          dgAvgK' data hmesh F w₀_dg x * dgJmp' hmesh F v_h x ∂μHE[d - 1] := by
    rw [dgIntBilinear_def', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_neg]
    refine setIntegral_congr_fun (isClosed_simplexFace F.1.1 F.1.2).measurableSet fun x hx ↦ ?_
    have hj0 := dgJmp_conforming_eqOn hmesh w₀ F hx
    change -dgAvgK' data hmesh F v_h x * dgJmp' hmesh F w₀_dg x -
        dgAvgK' data hmesh F w₀_dg x * dgJmp' hmesh F v_h x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          dgJmp' hmesh F v_h x * dgJmp' hmesh F w₀_dg x =
      -(dgAvgK' data hmesh F w₀_dg x * dgJmp' hmesh F v_h x)
    rw [hj0, Pi.zero_apply]; ring
  have hdgDir_eq : dgDirBilinear data hmesh hpart γ₀ p v_h w₀_dg =
      - ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
          dgFluxD' data hmesh hpart F w₀_dg x * dgValD' hmesh hpart F v_h x ∂μHE[d - 1] := by
    rw [dgDirBilinear_def', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_neg]
    refine setIntegral_congr_fun (isClosed_simplexFace F.1.1 F.1.2).measurableSet fun x hx ↦ ?_
    have hv0 := dgValD_conforming_zero hmesh hpart w₀ hw₀_dir F hx
    change -dgFluxD' data hmesh hpart F v_h x * dgValD' hmesh hpart F w₀_dg x -
        dgFluxD' data hmesh hpart F w₀_dg x * dgValD' hmesh hpart F v_h x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          dgValD' hmesh hpart F v_h x * dgValD' hmesh hpart F w₀_dg x =
      -(dgFluxD' data hmesh hpart F w₀_dg x * dgValD' hmesh hpart F v_h x)
    rw [hv0, Pi.zero_apply]; ring
  have hjmp_i : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          dgAvgK' data hmesh F w₀_dg x * dgJmp' hmesh F v_h x ∂μHE[d - 1] =
      - ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
          err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_neg]
    refine integral_congr_ae ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    have hj1 := facetJump_w1pToBrokenH1_interior_ae hmesh u hF
    have hj2 := facetJump_brokenDGToBrokenH1_ae v_h F
    have hjs := brokenH1_facetJump_sub_ae (w1pToBrokenH1 hmesh u)
      (brokenDGToBrokenH1 hmesh p v_h) F.1
    filter_upwards [hj1, hj2, hjs] with x hx1 hx2 hxs
    dsimp only [err]
    rw [hxs, hx1, hx2, Pi.zero_apply, zero_sub]
    change _ = -((-dgJmp' hmesh F v_h x) * dgAvgK' data hmesh F w₀_dg x)
    ring
  have hjmp_d : (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
          data.gD x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]) -
        (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
          dgFluxD' data hmesh hpart F w₀_dg x * dgValD' hmesh hpart F v_h x ∂μHE[d - 1]) =
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1] := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hFb := hpart.subset_dirichlet F.2
    have hnot : F.1 ∉ interiorMeshFacets Ω mesh :=
      Finset.disjoint_left.mp (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh) hFb
    have hflux_cont : Continuous fun x ↦ dgFluxD' data hmesh hpart F w₀_dg x :=
      ((data.cellK _).continuous.comp (dg_grad_cont w₀_dg _)).inner continuous_const
    have hi1 : Integrable (fun x ↦ data.gD x * dgFluxD' data hmesh hpart F w₀_dg x)
        ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
      (data.hgD F.1 F.2).integrable_mul (memLp_face_continuous hflux_cont)
    have hi2 : Integrable (fun x ↦ dgFluxD' data hmesh hpart F w₀_dg x *
          dgValD' hmesh hpart F v_h x)
        ((μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)) :=
      integrableOn_face_continuous (hflux_cont.mul (dg_poly_cont v_h _))
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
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
    filter_upwards [hj_u, hj_v, hjs] with x hx1 hx2 hxs
    dsimp only [err]; rw [hxs, hx1, hx2]; ring
  rw [hlin_eq, ← hu_weak, contBilinear_eq, dgBilinear_def, hvol_v, hdgInt_eq, hdgDir_eq]
  have hsub_bil : brokenContBilinear data hmesh err w₀_b =
      brokenContBilinear data hmesh (w1pToBrokenH1 hmesh u) w₀_b -
        brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p v_h) w₀_b :=
    brokenContBilinear_sub_left data hmesh _ _ _
  linarith [hsub_bil, hjmp_i, hjmp_d]

theorem abs_dgLinearForm_sub_dgBilinear_conforming_le (hd : 2 ≤ d)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} {C_wt : ℝ} (hCwt_pos : 0 < C_wt)
    (hwt : ∀ ξ : BrokenDGSpace hmesh p,
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F ξ x ^ 2 ∂μHE[d - 1]) +
        (∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F ξ x ^ 2 ∂μHE[d - 1]) ≤
      C_wt * ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (ξ.cellGrad T x), ξ.cellGrad T x⟫)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu : IsWeakSolution data hmesh hpart u) (v_h : BrokenDGSpace hmesh p)
    (w₀ : ConformingScalarFE hmesh p)
    (hw₀_dir : ∀ b ∈ Γ_D, EqOn (w₀ : Euc[d] → ℝ) 0 (simplexFace b.1 b.2)) :
    let w₀_dg := BrokenDGSpace.conformingToBrokenDG hmesh p w₀
    let w₀_b := w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)
    let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h
    |dgLinearForm data hmesh hpart γ₀ p w₀_dg - dgBilinear data hmesh hpart γ₀ p v_h w₀_dg| ≤
      (1 + 2 * Real.sqrt C_wt) *
        dgEnergyNorm data hmesh Γ_D err *
        Real.sqrt (brokenEnergyNormSq data hmesh w₀_b) := by
  intro w₀_dg w₀_b err
  have hid := dgLinearForm_sub_dgBilinear_conforming data hmesh hpart γ₀ hu v_h w₀ hw₀_dir
  dsimp only at hid
  rw [hid]
  have h1 : |brokenContBilinear data hmesh err w₀_b| ≤
      dgEnergyNorm data hmesh Γ_D err * Real.sqrt (brokenEnergyNormSq data hmesh w₀_b) := by
    refine (abs_brokenContBilinear_le data hmesh err w₀_b).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [dgEnergyNormSq_def'']
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun F hF ↦
      mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh hF)).1).le (faceDiam_nonneg F))
        (integral_nonneg fun _ ↦ sq_nonneg _)))
      (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le (faceDiam_nonneg F))
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hbr_w₀ : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (w₀_dg.cellGrad T x), w₀_dg.cellGrad T x⟫ ≤
      brokenEnergyNormSq data hmesh w₀_b := by
    have hbw_eq : w₀_b = brokenDGToBrokenH1 hmesh p w₀_dg :=
      (brokenDGToBrokenH1_conformingToBrokenDG hmesh w₀).symm
    rw [brokenEnergyNormSq_def'', brokenContBilinear_def'', hbw_eq]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hv := value_brokenDGToBrokenH1_ae w₀_dg T
    have hg := gradient_brokenDGToBrokenH1_ae w₀_dg T
    have heq_int : ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w₀_dg).cell T) x *
            TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p w₀_dg).cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w₀_dg).cell T) x),
            TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p w₀_dg).cell T) x⟫ =
        ∫ x in interior T.1.closedInterior,
          data.μ * ((w₀_dg.cellPoly T : Euc[d] → ℝ) x * (w₀_dg.cellPoly T : Euc[d] → ℝ) x) +
            ⟪data.cellK T.1 (w₀_dg.cellGrad T x), w₀_dg.cellGrad T x⟫ := by
      rw [← coe_simplexOpen T.1]
      refine integral_congr_ae ?_
      filter_upwards [hv, hg] with x h1 h2; rw [h1, h2]
    rw [heq_int]
    refine integral_mono_of_nonneg (.of_forall fun x ↦
        (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1) ?_ (.of_forall fun x ↦
        le_add_of_nonneg_left (mul_nonneg data.hμ.le (mul_self_nonneg _)))
    refine (integrableOn_closedInterior_continuous ((continuous_const.mul
      ((dg_poly_cont w₀_dg T).mul (dg_poly_cont w₀_dg T))).add
      (((data.cellK T.1).continuous.comp (dg_grad_cont w₀_dg T)).inner
        (dg_grad_cont w₀_dg T)))).mono_set interior_subset
  have hwt_w₀ := (hwt w₀_dg).trans (mul_le_mul_of_nonneg_left hbr_w₀ hCwt_pos.le)
  have h2_int : |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]| ≤
      Real.sqrt (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1]) := by
    have hterm : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        |∫ x in simplexFace F.1.1 F.1.2,
            err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]| ≤
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
          Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1]) := fun F ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      have hsig_pos := data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp hF).1
      have hdiam_pos := faceDiam_pos hd F.1
      have ha_pos : 0 < Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) :=
        Real.sqrt_pos.mpr (div_pos hsig_pos hdiam_pos)
      have havg_cont : Continuous (dgAvgK' data hmesh F w₀_dg) :=
        (continuous_const.mul (((data.cellK _).continuous.comp
          (dg_grad_cont w₀_dg _)).inner continuous_const)).add
          (continuous_const.mul (((data.cellK _).continuous.comp
            (dg_grad_cont w₀_dg _)).inner continuous_const))
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt
        (err.memLp_facetJump F.1) (memLp_face_continuous havg_cont)
      rw [sqrt_mul_pair ha_pos] at hcs
      refine hcs.trans_eq ?_
      rw [Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le,
        inv_pow, Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le, inv_div]
    have ha_nn : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        0 ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] := fun F ↦
      mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp
        (orientedInteriorFacets_subset hmesh F.2)).1).le (faceDiam_nonneg F.1))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb_nn : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        0 ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1] :=
      fun F ↦ mul_nonneg (div_nonneg (faceDiam_nonneg F.1) (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum := Real.sum_mul_le_sqrt_mul_sqrt (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1]))
    have hsqA : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) ^ 2 =
        ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (ha_nn F)
    have hsqB : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1]) ^ 2 =
        ∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (hb_nn F)
    rw [hsqA, hsqB] at hsum
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun F _ ↦ hterm F).trans hsum)
  have h2_dir : |∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]| ≤
      Real.sqrt (∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1]) := by
    have hterm : ∀ F : {q // q ∈ Γ_D},
        |∫ x in simplexFace F.1.1 F.1.2,
            err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]| ≤
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) *
          Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1]) := fun F ↦ by
      have hsig_pos := data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1
      have hdiam_pos := faceDiam_pos hd F.1
      have ha_pos : 0 < Real.sqrt (data.sigmaF hmesh F.1 / faceDiam F.1) :=
        Real.sqrt_pos.mpr (div_pos hsig_pos hdiam_pos)
      have hfl_cont : Continuous (dgFluxD' data hmesh hpart F w₀_dg) :=
        ((data.cellK _).continuous.comp (dg_grad_cont w₀_dg _)).inner continuous_const
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt
        (err.memLp_facetJump F.1) (memLp_face_continuous hfl_cont)
      rw [sqrt_mul_pair ha_pos] at hcs
      refine hcs.trans_eq ?_
      rw [Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le,
        inv_pow, Real.sq_sqrt (div_pos hsig_pos hdiam_pos).le, inv_div]
    have ha_nn : ∀ F : {q // q ∈ Γ_D},
        0 ≤ (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] := fun F ↦
      mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le
        (faceDiam_nonneg F.1)) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hb_nn : ∀ F : {q // q ∈ Γ_D},
        0 ≤ (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2,
            dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1] := fun F ↦
      mul_nonneg (div_nonneg (faceDiam_nonneg F.1) (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum := Real.sum_mul_le_sqrt_mul_sqrt Γ_D.attach
      (fun F ↦ Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1]))
    have hsqA : ∑ F ∈ Γ_D.attach,
          Real.sqrt ((data.sigmaF hmesh F.1 / faceDiam F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1]) ^ 2 =
        ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (ha_nn F)
    have hsqB : ∑ F ∈ Γ_D.attach,
          Real.sqrt ((faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1]) ^
            2 =
        ∑ F ∈ Γ_D.attach, (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun F _ ↦ Real.sq_sqrt (hb_nn F)
    rw [hsqA, hsqB] at hsum
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun F _ ↦ hterm F).trans hsum)
  have hpi_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (data.sigmaF hmesh F.1 / faceDiam F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] ≤
      dgEnergyNormSq data hmesh Γ_D err := by
    rw [dgEnergyNormSq_def'', Finset.sum_attach (orientedInteriorFacets hmesh) (fun F ↦
      (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1])]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by
      rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
      exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
        (mul_nonneg data.hμ.le (mul_self_nonneg _))
        ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1)))
      (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1).le
        (faceDiam_nonneg F)) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hpd_le : ∑ F ∈ Γ_D.attach, (data.sigmaF hmesh F.1 / faceDiam F.1) *
        ∫ x in simplexFace F.1.1 F.1.2, (err.facetJump F.1 x) ^ 2 ∂μHE[d - 1] ≤
      dgEnergyNormSq data hmesh Γ_D err := by
    rw [dgEnergyNormSq_def'', Finset.sum_attach Γ_D (fun F ↦
      (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (err.facetJump F x) ^ 2 ∂μHE[d - 1])]
    exact le_add_of_nonneg_left (add_nonneg (by
      rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
      exact Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
        (mul_nonneg data.hμ.le (mul_self_nonneg _))
        ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
          (data.hk_bounds T.1 T.2 _).1))
      (Finset.sum_nonneg fun F hF ↦ mul_nonneg (div_nonneg (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1).le
        (faceDiam_nonneg F)) (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hwi_le : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F w₀_dg x ^ 2 ∂μHE[d - 1] ≤
      C_wt * brokenEnergyNormSq data hmesh w₀_b := by
    refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun F _ ↦ mul_nonneg
      (div_nonneg (faceDiam_nonneg F.1) (data.sigmaF_pos hmesh
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1).le)
      (integral_nonneg fun _ ↦ sq_nonneg _))) hwt_w₀
  have hwd_le : ∑ F ∈ Γ_D.attach,
        (faceDiam F.1 / data.sigmaF hmesh F.1) *
          ∫ x in simplexFace F.1.1 F.1.2, dgFluxD' data hmesh hpart F w₀_dg x ^ 2 ∂μHE[d - 1] ≤
      C_wt * brokenEnergyNormSq data hmesh w₀_b := by
    refine le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun F _ ↦ mul_nonneg
      (div_nonneg (faceDiam_nonneg F.1) (data.sigmaF_pos hmesh
        (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1).le)
      (integral_nonneg fun _ ↦ sq_nonneg _))) hwt_w₀
  have h2_i' := h2_int.trans (mul_le_mul (Real.sqrt_le_sqrt hpi_le) (Real.sqrt_le_sqrt hwi_le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h2_d' := h2_dir.trans (mul_le_mul (Real.sqrt_le_sqrt hpd_le) (Real.sqrt_le_sqrt hwd_le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h2_tot : |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]| +
      |∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]| ≤
      2 * Real.sqrt C_wt * dgEnergyNorm data hmesh Γ_D err *
        Real.sqrt (brokenEnergyNormSq data hmesh w₀_b) := by
    calc _ ≤ _ := add_le_add h2_i' h2_d'
      _ = 2 * Real.sqrt C_wt * dgEnergyNorm data hmesh Γ_D err *
            Real.sqrt (brokenEnergyNormSq data hmesh w₀_b) := by
          rw [Real.sqrt_mul hCwt_pos.le, dgEnergyNorm_def'']; ring
  calc |brokenContBilinear data hmesh err w₀_b -
          (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
            err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]) -
          (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
            err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1])|
      ≤ |brokenContBilinear data hmesh err w₀_b| +
          |∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
            err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]| +
          |∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
            err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]| := by
        calc _ ≤ |brokenContBilinear data hmesh err w₀_b -
              ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
                err.facetJump F.1 x * dgAvgK' data hmesh F w₀_dg x ∂μHE[d - 1]| +
              |∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
                err.facetJump F.1 x * dgFluxD' data hmesh hpart F w₀_dg x ∂μHE[d - 1]| :=
            abs_sub _ _
          _ ≤ _ := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (1 + 2 * Real.sqrt C_wt) * dgEnergyNorm data hmesh Γ_D err *
          Real.sqrt (brokenEnergyNormSq data hmesh w₀_b) := by
        linarith [h1, h2_tot]

private lemma harmonic_flux_jump_id (ωp ωm ap am wp wm : ℝ) (hω : ωp + ωm = 1) :
    ap * wp - am * wm = (ωp * ap + ωm * am) * (wp - wm) + (ap - am) * (ωm * wp + ωp * wm) := by
  calc ap * wp - am * wm
      = (ωp + ωm) * ap * wp - (ωp + ωm) * am * wm := by rw [hω]; ring
    _ = (ωp * ap + ωm * am) * (wp - wm) + (ap - am) * (ωm * wp + ωp * wm) := by ring

private lemma sum_cellFacets_split' (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (f : MeshSimplex[d] × Fin (d + 1) → ℝ) :
    (∑ T ∈ mesh, ∑ i : Fin (d + 1), f (T, i)) =
      (∑ F ∈ orientedInteriorFacets hmesh, (f F + f (hmesh.interiorPartner F))) +
        (∑ F ∈ Γ_D, f F) + (∑ F ∈ Γ_N, f F) := by
  classical
  rw [sum_mesh_facets_eq_boundary_add_interior Ω mesh f,
    sum_orientedInteriorFacets_add_partner hmesh f]
  have hcov : Γ_D ∪ Γ_N = boundaryMeshFacets Ω mesh := by
    ext b; simp only [Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun hD ↦ hpart.subset_dirichlet hD) (fun hN ↦ hpart.subset_neumann hN),
      hpart.mem_or_mem⟩
  rw [← hcov, Finset.sum_union hpart.disjoint]
  ring

theorem dgLinearForm_sub_dgBilinear_broken
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (v_h z_h : BrokenDGSpace hmesh p) :
    dgLinearForm data hmesh hpart γ₀ p z_h - dgBilinear data hmesh hpart γ₀ p v_h z_h =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        cellResidual data v_h T x * (z_h.cellPoly T : Euc[d] → ℝ) x) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
              data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1]) +
      (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) *
            (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1]) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          dgJmp' hmesh F v_h x *
            (dgAvgK' data hmesh F z_h x -
              γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                dgJmp' hmesh F z_h x) ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          (dgValD' hmesh hpart F v_h x - data.gD x) *
            (dgFluxD' data hmesh hpart F z_h x -
              γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                dgValD' hmesh hpart F z_h x) ∂μHE[d - 1]) := by
  classical
  let fSurf : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then ∫ x in simplexFace F.1 F.2,
      ⟪data.cellK F.1 (v_h.cellGrad ⟨F.1, hT⟩ x), simplexOutwardNormal F.1 F.2⟫ *
        (z_h.cellPoly ⟨F.1, hT⟩ : Euc[d] → ℝ) x ∂μHE[d - 1] else 0
  have hfSurf : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)), fSurf (T.1, i) =
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (v_h.cellGrad T x),
        simplexOutwardNormal T.1 i⟫ * (z_h.cellPoly T : Euc[d] → ℝ) x ∂μHE[d - 1] :=
    fun T i ↦ dite_eq_left T.2
  have hcell_ibp : ∀ T : {S // S ∈ mesh},
      ∫ x in T.1.closedInterior,
        (data.μ * ((v_h.cellPoly T : Euc[d] → ℝ) x * (z_h.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (v_h.cellGrad T x), z_h.cellGrad T x⟫) =
      (∫ x in T.1.closedInterior,
        (data.μ * (v_h.cellPoly T : Euc[d] → ℝ) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x) *
          (z_h.cellPoly T : Euc[d] → ℝ) x) +
        ∑ i : Fin (d + 1), fSurf (T.1, i) := fun T ↦ by
    have hibp := setIntegral_cell_inner_K_grad_brokenDG data v_h T
      ((brokenDGToBrokenH1 hmesh p z_h).cell T)
    have hK_eq : ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (v_h.cellGrad T x),
            TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p z_h).cell T) x⟫ =
        ∫ x in T.1.closedInterior,
          ⟪data.cellK T.1 (v_h.cellGrad T x), z_h.cellGrad T x⟫ := by
      rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
      exact integral_congr_ae (by
        filter_upwards [gradient_brokenDGToBrokenH1_ae z_h T] with x hx; rw [hx])
    have hdiv_eq : ∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x *
            TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p z_h).cell T) x =
        ∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x *
            (z_h.cellPoly T : Euc[d] → ℝ) x := by
      conv_lhs =>
        rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
          ← coe_simplexOpen T.1]
      conv_rhs =>
        rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
          ← coe_simplexOpen T.1]
      exact integral_congr_ae ((value_brokenDGToBrokenH1_ae z_h T).mono fun x hx ↦
        congrArg (BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x * ·) hx)
    have htr_eq : ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          ⟪data.cellK T.1 (v_h.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
            TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i ((brokenDGToBrokenH1 hmesh p z_h).cell T) x
              ∂μHE[d - 1] =
        ∑ i : Fin (d + 1), fSurf (T.1, i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hfSurf T i]
      refine integral_congr_ae ?_
      have htr := facetTrace_brokenDGToBrokenH1_ae z_h T i
      filter_upwards [htr] with x hx
      exact congrArg _ hx
    have hi1 : IntegrableOn (fun x ↦ data.μ * ((v_h.cellPoly T : Euc[d] → ℝ) x *
          (z_h.cellPoly T : Euc[d] → ℝ) x)) T.1.closedInterior volume :=
      integrableOn_closedInterior_continuous
        (continuous_const.mul ((dg_poly_cont v_h T).mul (dg_poly_cont z_h T)))
    have hi2 : IntegrableOn (fun x ↦ ⟪data.cellK T.1 (v_h.cellGrad T x), z_h.cellGrad T x⟫)
        T.1.closedInterior volume :=
      integrableOn_closedInterior_continuous
        (((data.cellK T.1).continuous.comp (dg_grad_cont v_h T)).inner (dg_grad_cont z_h T))
    have hi3 : IntegrableOn (fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x *
          (z_h.cellPoly T : Euc[d] → ℝ) x) T.1.closedInterior volume :=
      integrableOn_closedInterior_continuous
        ((cellDivKGrad_cont (data.cellK T.1) v_h T).mul (dg_poly_cont z_h T))
    rw [integral_add hi1 hi2, ← hK_eq, hibp, hdiv_eq, htr_eq]
    have hcomb : (∫ x in T.1.closedInterior,
          data.μ * ((v_h.cellPoly T : Euc[d] → ℝ) x * (z_h.cellPoly T : Euc[d] → ℝ) x)) -
        (∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x * (z_h.cellPoly T : Euc[d] → ℝ) x) =
        ∫ x in T.1.closedInterior,
          (data.μ * (v_h.cellPoly T : Euc[d] → ℝ) x -
            BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x) *
            (z_h.cellPoly T : Euc[d] → ℝ) x := by
      rw [← integral_sub hi1 hi3]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; ring
    linear_combination hcomb
  have hsurf_split : ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), fSurf (T.1, i) =
      (∑ F ∈ orientedInteriorFacets hmesh, (fSurf F + fSurf (hmesh.interiorPartner F))) +
        (∑ F ∈ Γ_D, fSurf F) + (∑ F ∈ Γ_N, fSurf F) := by
    rw [Finset.sum_attach mesh fun T ↦ ∑ i : Fin (d + 1), fSurf (T, i)]
    exact sum_cellFacets_split' hmesh hpart fSurf
  have hvol_diff : (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          data.f x * (z_h.cellPoly T : Euc[d] → ℝ) x) -
        ∑ T ∈ mesh.attach, (∫ x in T.1.closedInterior,
          (data.μ * (v_h.cellPoly T : Euc[d] → ℝ) x -
            BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x) *
            (z_h.cellPoly T : Euc[d] → ℝ) x) =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        cellResidual data v_h T x * (z_h.cellPoly T : Euc[d] → ℝ) x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hfT : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
    have h1 : IntegrableOn (fun x ↦ data.f x * (z_h.cellPoly T : Euc[d] → ℝ) x)
        T.1.closedInterior volume :=
      hfT.integrable_mul (memLp_closedInterior_continuous (dg_poly_cont z_h T))
    have h2 : IntegrableOn (fun x ↦ (data.μ * (v_h.cellPoly T : Euc[d] → ℝ) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v_h T x) *
          (z_h.cellPoly T : Euc[d] → ℝ) x) T.1.closedInterior volume :=
      integrableOn_closedInterior_continuous (((continuous_const.mul (dg_poly_cont v_h T)).sub
        (cellDivKGrad_cont (data.cellK T.1) v_h T)).mul (dg_poly_cont z_h T))
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [cellResidual_eq]; ring
  have hint_diff : -(∑ F ∈ orientedInteriorFacets hmesh,
          (fSurf F + fSurf (hmesh.interiorPartner F))) -
        dgIntBilinear data hmesh γ₀ p v_h z_h =
      -(∑ F ∈ (orientedInteriorFacets hmesh).attach,
        let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
              data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1]) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          dgJmp' hmesh F v_h x *
            (dgAvgK' data hmesh F z_h x -
              γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                dgJmp' hmesh F z_h x) ∂μHE[d - 1]) := by
    rw [dgIntBilinear_def', ← Finset.sum_attach (orientedInteriorFacets hmesh)
        fun F ↦ fSurf F + fSurf (hmesh.interiorPartner F),
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    symm
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hf1 : fSurf F.1 = ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1] := hfSurf T1 F.1.2
    have hf2 : fSurf (hmesh.interiorPartner F.1) = ∫ x in simplexFace F.1.1 F.1.2,
        -⟪data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T2 : Euc[d] → ℝ) x ∂μHE[d - 1] := by
      rw [show (hmesh.interiorPartner F.1) = (T2.1, (hmesh.interiorPartner F.1).2) from rfl,
        hfSurf T2 (hmesh.interiorPartner F.1).2, ← (hmesh.interiorPartner_spec hF).2.1,
        (hmesh.interiorPartner_spec hF).2.2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [inner_neg_right, neg_mul]
    have hc1 : Continuous fun x ↦
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x :=
      (((data.cellK T1.1).continuous.comp (dg_grad_cont v_h T1)).inner continuous_const).mul
        (dg_poly_cont z_h T1)
    have hc2 : Continuous fun x ↦
        -⟪data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T2 : Euc[d] → ℝ) x :=
      ((((data.cellK T2.1).continuous.comp (dg_grad_cont v_h T2)).inner
        continuous_const).neg).mul (dg_poly_cont z_h T2)
    have hc3 : Continuous fun x ↦
        -dgAvgK' data hmesh F v_h x * dgJmp' hmesh F z_h x -
          dgAvgK' data hmesh F z_h x * dgJmp' hmesh F v_h x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            dgJmp' hmesh F v_h x * dgJmp' hmesh F z_h x := by
      have ha : ∀ ξ : BrokenDGSpace hmesh p, Continuous (dgAvgK' data hmesh F ξ) := fun ξ ↦
        (continuous_const.mul (((data.cellK _).continuous.comp
          (dg_grad_cont ξ _)).inner continuous_const)).add
          (continuous_const.mul (((data.cellK _).continuous.comp
            (dg_grad_cont ξ _)).inner continuous_const))
      have hj : ∀ ξ : BrokenDGSpace hmesh p, Continuous (dgJmp' hmesh F ξ) := fun ξ ↦
        (dg_poly_cont ξ _).sub (dg_poly_cont ξ _)
      exact (((ha v_h).neg.mul (hj z_h)).sub ((ha z_h).mul (hj v_h))).add
        ((continuous_const.mul (hj v_h)).mul (hj z_h))
    have hc4 : Continuous fun x ↦
        -⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ *
          (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
            data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x) :=
      ((((data.cellK T1.1).continuous.comp (dg_grad_cont v_h T1)).sub
        ((data.cellK T2.1).continuous.comp (dg_grad_cont v_h T2))).inner
        continuous_const).neg.mul ((continuous_const.mul (dg_poly_cont z_h T1)).add
          (continuous_const.mul (dg_poly_cont z_h T2)))
    have hc5 : Continuous fun x ↦ dgJmp' hmesh F v_h x *
        (dgAvgK' data hmesh F z_h x -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F z_h x) := by
      have ha : Continuous (dgAvgK' data hmesh F z_h) :=
        (continuous_const.mul (((data.cellK _).continuous.comp
          (dg_grad_cont z_h _)).inner continuous_const)).add
          (continuous_const.mul (((data.cellK _).continuous.comp
            (dg_grad_cont z_h _)).inner continuous_const))
      exact ((dg_poly_cont v_h _).sub (dg_poly_cont v_h _)).mul
        (ha.sub (continuous_const.mul ((dg_poly_cont z_h _).sub (dg_poly_cont z_h _))))
    have hi12 : IntegrableOn (fun x ↦ -(
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x +
        -⟪data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T2 : Euc[d] → ℝ) x)) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
      integrableOn_face_continuous (hc1.add hc2).neg
    have hi3 : IntegrableOn (fun x ↦
        -dgAvgK' data hmesh F v_h x * dgJmp' hmesh F z_h x -
          dgAvgK' data hmesh F z_h x * dgJmp' hmesh F v_h x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            dgJmp' hmesh F v_h x * dgJmp' hmesh F z_h x)
        (simplexFace F.1.1 F.1.2) μHE[d - 1] := integrableOn_face_continuous hc3
    have hi4 : IntegrableOn (fun x ↦
        -⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ *
          (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
            data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x))
        (simplexFace F.1.1 F.1.2) μHE[d - 1] := integrableOn_face_continuous hc4
    have hi5 : IntegrableOn (fun x ↦ dgJmp' hmesh F v_h x *
        (dgAvgK' data hmesh F z_h x -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F z_h x))
        (simplexFace F.1.1 F.1.2) μHE[d - 1] := integrableOn_face_continuous hc5
    rw [hf1, hf2, ← integral_add (integrableOn_face_continuous hc1)
      (integrableOn_face_continuous hc2), ← integral_neg, ← integral_sub hi12 hi3]
    symm
    change -(∫ x in simplexFace F.1.1 F.1.2,
      ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ *
        (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
          data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x) ∂μHE[d - 1]) +
      ∫ x in simplexFace F.1.1 F.1.2, dgJmp' hmesh F v_h x *
        (dgAvgK' data hmesh F z_h x -
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F z_h x) ∂μHE[d - 1] = _
    have hi4' : IntegrableOn (fun x ↦ -(
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ *
          (data.omegaMinus hmesh F.1 * (z_h.cellPoly T1 : Euc[d] → ℝ) x +
            data.omegaPlus hmesh F.1 * (z_h.cellPoly T2 : Euc[d] → ℝ) x)))
        (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
      integrableOn_face_continuous ((((((data.cellK T1.1).continuous.comp
        (dg_grad_cont v_h T1)).sub ((data.cellK T2.1).continuous.comp
        (dg_grad_cont v_h T2))).inner continuous_const).mul
        ((continuous_const.mul (dg_poly_cont z_h T1)).add
          (continuous_const.mul (dg_poly_cont z_h T2)))).neg)
    conv_lhs =>
      arg 1
      rw [← integral_neg]
    rw [← integral_add hi4' hi5]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hid := harmonic_flux_jump_id (data.omegaPlus hmesh F.1) (data.omegaMinus hmesh F.1)
      ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
      ⟪data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫
      ((z_h.cellPoly T1 : Euc[d] → ℝ) x) ((z_h.cellPoly T2 : Euc[d] → ℝ) x)
      (data.omegaPlus_add_omegaMinus hmesh hF)
    have hfl_sub : ⟪data.cellK T1.1 (v_h.cellGrad T1 x) - data.cellK T2.1 (v_h.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ =
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ -
          ⟪data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ :=
      inner_sub_left _ _ _
    have havg_v : dgAvgK' data hmesh F v_h x =
        data.omegaPlus hmesh F.1 *
            ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ +
          data.omegaMinus hmesh F.1 *
            ⟪data.cellK T2.1 (v_h.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ := by
      rw [dgAvgK'_eq, weightedAvg_def]; rfl
    have hjmp_z : dgJmp' hmesh F z_h x =
        (z_h.cellPoly T1 : Euc[d] → ℝ) x - (z_h.cellPoly T2 : Euc[d] → ℝ) x := rfl
    dsimp only
    rw [hfl_sub, havg_v, hjmp_z]
    linear_combination hid
  have hneu_diff : (∑ F ∈ Γ_N.attach,
          let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
          ∫ x in simplexFace F.1.1 F.1.2,
            data.gN x * (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1]) -
        (∑ F ∈ Γ_N, fSurf F) =
      ∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) *
            (z_h.cellPoly T1 : Euc[d] → ℝ) x ∂μHE[d - 1] := by
    rw [← Finset.sum_attach Γ_N fSurf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
    rw [hfSurf T1 F.1.2]
    have hi1 : IntegrableOn (fun x ↦ data.gN x * (z_h.cellPoly T1 : Euc[d] → ℝ) x)
        (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
      (data.hgN F.1 F.2).integrable_mul (memLp_face_continuous (dg_poly_cont z_h T1))
    have hi2 : IntegrableOn (fun x ↦
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
      integrableOn_face_continuous
        ((((data.cellK T1.1).continuous.comp (dg_grad_cont v_h T1)).inner continuous_const).mul
          (dg_poly_cont z_h T1))
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  have hdir_diff : (∑ F ∈ Γ_D.attach,
          let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
          ∫ x in simplexFace F.1.1 F.1.2, (- ⟪data.cellK T1.1 (z_h.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ + γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (z_h.cellPoly T1 : Euc[d] → ℝ) x) * data.gD x ∂μHE[d - 1]) -
        (∑ F ∈ Γ_D, fSurf F) - dgDirBilinear data hmesh hpart γ₀ p v_h z_h =
      ∑ F ∈ Γ_D.attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          (dgValD' hmesh hpart F v_h x - data.gD x) *
            (dgFluxD' data hmesh hpart F z_h x -
              γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                dgValD' hmesh hpart F z_h x) ∂μHE[d - 1] := by
    rw [dgDirBilinear_def', ← Finset.sum_attach Γ_D fSurf, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    rw [hfSurf T1 F.1.2]
    have hc1 : Continuous fun x ↦ -⟪data.cellK T1.1 (z_h.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ + γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
        (z_h.cellPoly T1 : Euc[d] → ℝ) x :=
      ((((data.cellK T1.1).continuous.comp (dg_grad_cont z_h T1)).inner
        continuous_const).neg).add (continuous_const.mul (dg_poly_cont z_h T1))
    have hc2 : Continuous fun x ↦ ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ * (z_h.cellPoly T1 : Euc[d] → ℝ) x :=
      (((data.cellK T1.1).continuous.comp (dg_grad_cont v_h T1)).inner continuous_const).mul
        (dg_poly_cont z_h T1)
    have hc3 : Continuous fun x ↦ -dgFluxD' data hmesh hpart F v_h x * dgValD' hmesh hpart F z_h x -
        dgFluxD' data hmesh hpart F z_h x * dgValD' hmesh hpart F v_h x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          dgValD' hmesh hpart F v_h x * dgValD' hmesh hpart F z_h x := by
      have hf : ∀ ξ : BrokenDGSpace hmesh p, Continuous (dgFluxD' data hmesh hpart F ξ) :=
        fun ξ ↦ ((data.cellK _).continuous.comp (dg_grad_cont ξ _)).inner continuous_const
      exact (((hf v_h).neg.mul (dg_poly_cont z_h _)).sub ((hf z_h).mul (dg_poly_cont v_h _))).add
        ((continuous_const.mul (dg_poly_cont v_h _)).mul (dg_poly_cont z_h _))
    have hi1 : IntegrableOn (fun x ↦ (-⟪data.cellK T1.1 (z_h.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ + γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x) * data.gD x)
        (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
      (memLp_face_continuous hc1 : MemLp _ 2 _).integrable_mul (data.hgD F.1 F.2)
    have hi2 : IntegrableOn (fun x ↦ ⟪data.cellK T1.1 (v_h.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ * (z_h.cellPoly T1 : Euc[d] → ℝ) x)
        (simplexFace F.1.1 F.1.2) μHE[d - 1] := integrableOn_face_continuous hc2
    have hi3 : IntegrableOn (fun x ↦
        -dgFluxD' data hmesh hpart F v_h x * dgValD' hmesh hpart F z_h x -
        dgFluxD' data hmesh hpart F z_h x * dgValD' hmesh hpart F v_h x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          dgValD' hmesh hpart F v_h x * dgValD' hmesh hpart F z_h x)
        (simplexFace F.1.1 F.1.2) μHE[d - 1] := integrableOn_face_continuous hc3
    have hi12 : IntegrableOn (fun x ↦ (-⟪data.cellK T1.1 (z_h.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ + γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x) * data.gD x -
        ⟪data.cellK T1.1 (v_h.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
          (z_h.cellPoly T1 : Euc[d] → ℝ) x) (simplexFace F.1.1 F.1.2) μHE[d - 1] :=
      hi1.sub hi2
    dsimp only
    rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change _ - _ - _ = _
    simp_rw [dgFluxD'_eq, dgValD'_eq]
    ring
  rw [dgLinearForm_def, dgBilinear_def, dgVolBilinear_def']
  simp_rw [hcell_ibp, Finset.sum_add_distrib]
  rw [hsurf_split]
  dsimp only at hint_diff hneu_diff hdir_diff
  linarith [hvol_diff, hint_diff, hneu_diff, hdir_diff]

end BestApproxHelpers

end Papers.arxiv_2611_13588
