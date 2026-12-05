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
public import Papers.arxiv_2611_13588.AprioriBilinear
public import Papers.arxiv_2611_13588.PredictionWellPosedness
public import Papers.arxiv_2611_13588.WellPosedness

import Papers.arxiv_2611_13588.AposterioriHelpers

/-!
# dG Energy Norm Triangle Inequality and Gradient Boundary Trace

Proves the triangle inequality `dgEnergyNorm_add_le` / `dgEnergyNorm_sub_le` on
`BrokenH1Fun hmesh`, defines `cellGradFacetTrace` and `cellGradBoundaryNormSq`, and
relates `cellNormalFluxTrace` to `cellGradFacetTrace`, built under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 3. Energy Norm Triangle Inequality and Lemma 3 (`lemma_dG_convergence`) -/

section DGConvergence

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
theorem quad_discriminant_le' {a b c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · subst hc0; simp only [mul_zero, add_zero] at hq
    have hb : b = 0 := by
      by_contra hne; have h1 := hq (-(a + 1) / (2 * b))
      have h2 : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hne]; ring
      linarith
    simp [hb]
  · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := hq (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp [hpos.ne']; ring
    rw [h2, sub_nonneg, div_le_iff₀ hpos] at h1; exact h1

omit [NeZero d] in
theorem sq_inner_cellK_le' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (x y : Euc[d]) :
    ⟪data.cellK T x, y⟫ ^ 2 ≤ ⟪data.cellK T x, x⟫ * ⟪data.cellK T y, y⟫ := by
  refine quad_discriminant_le' ((mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans
    (data.hk_bounds T hT y).1) fun t ↦ ?_
  have hnn := (mul_nonneg (data.hkMin_pos T hT).le (sq_nonneg _)).trans
    (data.hk_bounds T hT (x + t • y)).1
  have hexp : ⟪data.cellK T (x + t • y), x + t • y⟫ =
      ⟪data.cellK T x, x⟫ + 2 * t * ⟪data.cellK T x, y⟫ + t ^ 2 * ⟪data.cellK T y, y⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, data.kSymm T hT y x, real_inner_comm y]; ring
  linarith

omit [NeZero d] in
theorem abs_setIntegral_mul_le_sqrt' {s : Set Euc[d]} {μ : Measure Euc[d]}
    {f g : Euc[d] → ℝ} (hf : IntegrableOn (fun x ↦ (f x) ^ 2) s μ)
    (hg : IntegrableOn (fun x ↦ (g x) ^ 2) s μ)
    (hfg : IntegrableOn (fun x ↦ f x * g x) s μ) :
    |∫ x in s, f x * g x ∂μ| ≤
      Real.sqrt (∫ x in s, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x in s, (g x) ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  refine Real.sqrt_le_sqrt (quad_discriminant_le' (integral_nonneg fun _ ↦ sq_nonneg _) fun t ↦ ?_)
  have h1 : 0 ≤ ∫ x in s, (f x + t * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : ∫ x in s, (f x + t * g x) ^ 2 ∂μ =
      (∫ x in s, (f x) ^ 2 ∂μ) + 2 * t * (∫ x in s, f x * g x ∂μ) +
        t ^ 2 * (∫ x in s, (g x) ^ 2 ∂μ) := by
    have hsum1 : IntegrableOn (fun x ↦ (f x) ^ 2 + 2 * t * (f x * g x)) s μ :=
      hf.add (hfg.const_mul (2 * t))
    rw [← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2),
      ← integral_add hf (hfg.const_mul (2 * t)), ← integral_add hsum1 (hg.const_mul (t ^ 2))]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  linarith

omit [NeZero d] in
theorem abs_sum_weighted_face_integral_le' {α : Type*} (S : Finset α)
    (sf : α → Set Euc[d]) (w : α → ℝ) (hw : ∀ a ∈ S, 0 < w a) (f g : α → Euc[d] → ℝ)
    (hf2 : ∀ a ∈ S, IntegrableOn (fun z ↦ (f a z) ^ 2) (sf a) μHE[d - 1])
    (hg2 : ∀ a ∈ S, IntegrableOn (fun z ↦ (g a z) ^ 2) (sf a) μHE[d - 1])
    (hfg : ∀ a ∈ S, IntegrableOn (fun z ↦ f a z * g a z) (sf a) μHE[d - 1]) :
    |∑ a ∈ S, ∫ z in sf a, f a z * g a z ∂μHE[d - 1]| ≤
      Real.sqrt (∑ a ∈ S, (w a)⁻¹ * ∫ z in sf a, (f a z) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (∑ a ∈ S, w a * ∫ z in sf a, (g a z) ^ 2 ∂μHE[d - 1]) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a ∈ S, |∫ z in sf a, f a z * g a z ∂μHE[d - 1]| ≤
      Real.sqrt ((w a)⁻¹ * ∫ z in sf a, (f a z) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (w a * ∫ z in sf a, (g a z) ^ 2 ∂μHE[d - 1]) := fun a ha ↦ by
    have hw_pos := hw a ha
    have h1 : Real.sqrt (w a)⁻¹ * Real.sqrt (w a) = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne', Real.sqrt_one]
    calc |∫ z in sf a, f a z * g a z ∂μHE[d - 1]|
        ≤ Real.sqrt (∫ z in sf a, (f a z) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt (∫ z in sf a, (g a z) ^ 2 ∂μHE[d - 1]) :=
          abs_setIntegral_mul_le_sqrt' (hf2 a ha) (hg2 a ha) (hfg a ha)
      _ = _ := by
          rw [Real.sqrt_mul (inv_nonneg.mpr hw_pos.le), Real.sqrt_mul hw_pos.le]
          calc _ = (Real.sqrt (w a)⁻¹ * Real.sqrt (w a)) * _ := by rw [h1, one_mul]
            _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ((Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans_eq ?_)
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun a ha ↦ Real.sq_sqrt ?_
  · exact mul_nonneg (inv_nonneg.mpr (hw a ha).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  · exact mul_nonneg (hw a ha).le (integral_nonneg fun _ ↦ sq_nonneg _)

omit [NeZero d] in
theorem sqrt_pair_cs {a1 a2 j1 j2 : ℝ} (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hj1 : 0 ≤ j1) (hj2 : 0 ≤ j2) :
    Real.sqrt a1 * Real.sqrt j1 + Real.sqrt a2 * Real.sqrt j2 ≤
      Real.sqrt (a1 + a2) * Real.sqrt (j1 + j2) := by
  rw [← Real.sqrt_mul (add_nonneg ha1 ha2)]; apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (Real.sqrt a1 * Real.sqrt j2 - Real.sqrt a2 * Real.sqrt j1),
    Real.sq_sqrt ha1, Real.sq_sqrt hj1, Real.sq_sqrt ha2, Real.sq_sqrt hj2,
    Real.sqrt_nonneg a1, Real.sqrt_nonneg j2, Real.sqrt_nonneg a2, Real.sqrt_nonneg j1]

omit [NeZero d] in
theorem brokenContBilinear_def'' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh u v = ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      (data.μ * (TauCeti.W1p.value (u.cell T) x * TauCeti.W1p.value (v.cell T) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x),
          TauCeti.W1p.gradient (v.cell T) x⟫) := rfl

omit [NeZero d] in
theorem brokenEnergyNormSq_def'' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u : BrokenH1Fun hmesh) :
    brokenEnergyNormSq data hmesh u = brokenContBilinear data hmesh u u := rfl

omit [NeZero d] in
theorem brokenEnergyNormSq_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u : BrokenH1Fun hmesh) :
    0 ≤ brokenEnergyNormSq data hmesh u := by
  rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
  refine Finset.sum_nonneg fun T _ ↦ integral_nonneg fun x ↦ add_nonneg
    (mul_nonneg data.hμ.le (mul_self_nonneg _))
    ((mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
      (data.hk_bounds T.1 T.2 _).1)

theorem dgEnergyNormSq_def'' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u : BrokenH1Fun hmesh) :
    dgEnergyNormSq data hmesh Γ_D u = brokenEnergyNormSq data hmesh u +
      (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (u.facetJump F x) ^ 2 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (u.facetJump F x) ^ 2 ∂μHE[d - 1]) := rfl

theorem dgEnergyNorm_def'' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1)))
    (u : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D u = Real.sqrt (dgEnergyNormSq data hmesh Γ_D u) := rfl

private lemma facetJump_add_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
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
    · have h1 := BrokenH1Fun.facetTrace_add_ae u v ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.2
      filter_upwards [h1] with x hx1
      simp_rw [facetJump_def']; split_ifs; exact hx1
    · exact .of_forall fun x ↦ by
        simp_rw [facetJump_def']; split_ifs; ring

private lemma facetJump_smul_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} (r : ℝ) (u : BrokenH1Fun hmesh)
    (F : MeshSimplex[d] × Fin (d + 1)) :
    (r • u).facetJump F =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
      fun x ↦ r * u.facetJump F x := by
  classical
  by_cases hF : F ∈ interiorMeshFacets Ω mesh
  · have hT1 := (mem_interiorMeshFacets_iff.mp hF).1
    have hT2 := (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1
    have h1 := BrokenH1Fun.facetTrace_smul_ae r u ⟨F.1, hT1⟩ F.2
    have h2 := BrokenH1Fun.facetTrace_smul_ae r u ⟨(hmesh.interiorPartner F).1, hT2⟩
      (hmesh.interiorPartner F).2
    rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    simp_rw [facetJump_def']; split_ifs; rw [hx1, hx2]; ring
  · by_cases hFb : F ∈ boundaryMeshFacets Ω mesh
    · have h1 := BrokenH1Fun.facetTrace_smul_ae r u ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.2
      filter_upwards [h1] with x hx1
      simp_rw [facetJump_def']; split_ifs; exact hx1
    · exact .of_forall fun x ↦ by
        simp_rw [facetJump_def']; split_ifs; ring

theorem integrable_brokenCellInner (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (u v : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) :
    Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (u.cell T) x *
        TauCeti.W1p.value (v.cell T) x) +
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x), TauCeti.W1p.gradient (v.cell T) x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
  rw [← coe_simplexOpen T.1]
  have hmu : MemLp (fun x ↦ data.μ * TauCeti.W1p.value (u.cell T) x) 2
      (volume.restrict (simplexOpen T.1)) := (Lp.memLp _).const_mul data.μ
  have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (u.cell T) x *
      TauCeti.W1p.value (v.cell T) x)) (volume.restrict (simplexOpen T.1)) :=
    (hmu.integrable_mul (Lp.memLp (TauCeti.W1p.value (v.cell T)))).congr
      (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (u.cell T) x),
      TauCeti.W1p.gradient (v.cell T) x⟫) (volume.restrict (simplexOpen T.1)) :=
    (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (u.cell T)))
      (TauCeti.W1p.gradient (v.cell T))).congr (by
        filter_upwards [lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (u.cell T))]
          with x hx; rw [hx])
  exact h1.add h2

theorem dgEnergyNormSq_neg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (z : BrokenH1Fun hmesh) :
    dgEnergyNormSq data hmesh Γ_D (-z) = dgEnergyNormSq data hmesh Γ_D z := by
  rw [dgEnergyNormSq_def'', dgEnergyNormSq_def'', brokenEnergyNormSq_def'',
    brokenEnergyNormSq_def'', brokenContBilinear_def'', brokenContBilinear_def'']
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae ?_
      have hv : (TauCeti.W1p.value ((-z).cell T) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (interior T.1.closedInterior)]
          fun x ↦ -TauCeti.W1p.value (z.cell T) x := by
        rw [← coe_simplexOpen T.1]; exact TauCeti.W1p.value_neg_ae (z.cell T)
      have hg : (TauCeti.W1p.gradient ((-z).cell T) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (interior T.1.closedInterior)]
          fun x ↦ -TauCeti.W1p.gradient (z.cell T) x := by
        rw [← coe_simplexOpen T.1]
        change (TauCeti.W1p.gradient (-z.cell T) : Euc[d] → Euc[d]) =ᵐ[_] _
        rw [TauCeti.W1p.gradient_neg]; exact Lp.coeFn_neg (TauCeti.W1p.gradient (z.cell T))
      filter_upwards [hv, hg] with x hxv hxg
      rw [hxv, hxg, map_neg, inner_neg_left, inner_neg_right, neg_neg]; ring
    · refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae ?_)
      filter_upwards [facetJump_smul_ae (-1 : ℝ) z F] with x hx
      rw [neg_one_smul] at hx; rw [hx]; ring
  · refine Finset.sum_congr rfl fun F _ ↦ congrArg _ (integral_congr_ae ?_)
    filter_upwards [facetJump_smul_ae (-1 : ℝ) z F] with x hx
    rw [neg_one_smul] at hx; rw [hx]; ring

theorem dgEnergyNorm_neg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (z : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D (-z) = dgEnergyNorm data hmesh Γ_D z := by
  rw [dgEnergyNorm_def'', dgEnergyNorm_def'', dgEnergyNormSq_neg]

theorem dgEnergyNorm_sub_comm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (z₁ z₂ : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D (z₁ - z₂) = dgEnergyNorm data hmesh Γ_D (z₂ - z₁) := by
  rw [← neg_sub z₂ z₁, dgEnergyNorm_neg]

private lemma dgEnergyNormSq_add_smul (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (z₁ z₂ : BrokenH1Fun hmesh) (t : ℝ) :
    dgEnergyNormSq data hmesh Γ_D (z₁ + t • z₂) =
      dgEnergyNormSq data hmesh Γ_D z₁ +
        2 * t * (brokenContBilinear data hmesh z₁ z₂ +
          (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, z₁.facetJump F x * z₂.facetJump F x ∂μHE[d - 1]) +
          (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, z₁.facetJump F x * z₂.facetJump F x ∂μHE[d - 1])) +
        t ^ 2 * dgEnergyNormSq data hmesh Γ_D z₂ := by
  have hvol : brokenEnergyNormSq data hmesh (z₁ + t • z₂) =
      brokenEnergyNormSq data hmesh z₁ + 2 * t * brokenContBilinear data hmesh z₁ z₂ +
        t ^ 2 * brokenEnergyNormSq data hmesh z₂ := by
    rw [brokenEnergyNormSq_def'', brokenEnergyNormSq_def'', brokenEnergyNormSq_def'',
      brokenContBilinear_def'', brokenContBilinear_def'', brokenContBilinear_def'',
      brokenContBilinear_def'']
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hi1 := integrable_brokenCellInner data hmesh z₁ z₁ T
    have hi12 := integrable_brokenCellInner data hmesh z₁ z₂ T
    have hi2 := integrable_brokenCellInner data hmesh z₂ z₂ T
    have hv : (TauCeti.W1p.value ((z₁ + t • z₂).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.value (z₁.cell T) x + t * TauCeti.W1p.value (z₂.cell T) x := by
      rw [← coe_simplexOpen T.1]
      change (TauCeti.W1p.value (z₁.cell T + t • z₂.cell T) : Euc[d] → ℝ) =ᵐ[_] _
      filter_upwards [TauCeti.W1p.value_add_ae (z₁.cell T) (t • z₂.cell T),
        TauCeti.W1p.value_smul_ae t (z₂.cell T)] with x ha hs
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs; rw [ha, hs]
    have hg : (TauCeti.W1p.gradient ((z₁ + t • z₂).cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)]
        fun x ↦ TauCeti.W1p.gradient (z₁.cell T) x + t • TauCeti.W1p.gradient (z₂.cell T) x := by
      rw [← coe_simplexOpen T.1]
      change (TauCeti.W1p.gradient (z₁.cell T + t • z₂.cell T) : Euc[d] → Euc[d]) =ᵐ[_] _
      have hg_sm : TauCeti.W1p.gradient (t • z₂.cell T) = t • TauCeti.W1p.gradient (z₂.cell T) := by
        simpa only [← TauCeti.W1p.gradientL_apply] using
          map_smul TauCeti.W1p.gradientL t (z₂.cell T)
      rw [TauCeti.W1p.gradient_add, hg_sm]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (z₁.cell T))
        (t • TauCeti.W1p.gradient (z₂.cell T)), Lp.coeFn_smul t (TauCeti.W1p.gradient (z₂.cell T))]
        with x ha hs
      dsimp only [Pi.add_apply, Pi.smul_apply] at ha hs; rw [ha, hs]
    have hsum1 : Integrable (fun x ↦
        (data.μ * (TauCeti.W1p.value (z₁.cell T) x * TauCeti.W1p.value (z₁.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x),
            TauCeti.W1p.gradient (z₁.cell T) x⟫) +
        2 * t * (data.μ * (TauCeti.W1p.value (z₁.cell T) x * TauCeti.W1p.value (z₂.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x),
            TauCeti.W1p.gradient (z₂.cell T) x⟫)) (volume.restrict (interior T.1.closedInterior)) :=
      hi1.add (hi12.const_mul (2 * t))
    rw [← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2),
      ← integral_add hi1 (hi12.const_mul (2 * t)), ← integral_add hsum1 (hi2.const_mul (t ^ 2))]
    refine integral_congr_ae ?_
    filter_upwards [hv, hg] with x hxv hxg
    rw [hxv, hxg, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      data.kSymm T.1 T.2 (TauCeti.W1p.gradient (z₂.cell T) x) (TauCeti.W1p.gradient (z₁.cell T) x),
      real_inner_comm (TauCeti.W1p.gradient (z₂.cell T) x)]
    ring
  have hface : ∀ S : Finset (MeshSimplex[d] × Fin (d + 1)),
      (∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, ((z₁ + t • z₂).facetJump F x) ^ 2 ∂μHE[d - 1]) =
        (∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1]) +
          2 * t * (∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, z₁.facetJump F x * z₂.facetJump F x ∂μHE[d - 1]) +
          t ^ 2 * (∑ F ∈ S, (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1]) := fun S ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hi1 := (z₁.memLp_facetJump F).integrable_sq
    have hi12 : Integrable (fun x ↦ z₁.facetJump F x * z₂.facetJump F x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)) :=
      (z₁.memLp_facetJump F).integrable_mul (z₂.memLp_facetJump F)
    have hi2 := (z₂.memLp_facetJump F).integrable_sq
    have hsum1 : Integrable (fun x ↦ (z₁.facetJump F x) ^ 2 +
        2 * t * (z₁.facetJump F x * z₂.facetJump F x))
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)) :=
      hi1.add (hi12.const_mul (2 * t))
    have hint_eq : ∫ x in simplexFace F.1 F.2, ((z₁ + t • z₂).facetJump F x) ^ 2 ∂μHE[d - 1] =
        (∫ x in simplexFace F.1 F.2, (z₁.facetJump F x) ^ 2 ∂μHE[d - 1]) +
          2 * t * (∫ x in simplexFace F.1 F.2, z₁.facetJump F x * z₂.facetJump F x ∂μHE[d - 1]) +
          t ^ 2 * (∫ x in simplexFace F.1 F.2, (z₂.facetJump F x) ^ 2 ∂μHE[d - 1]) := by
      rw [← integral_const_mul (2 * t), ← integral_const_mul (t ^ 2),
        ← integral_add hi1 (hi12.const_mul (2 * t)), ← integral_add hsum1 (hi2.const_mul (t ^ 2))]
      refine integral_congr_ae ?_
      filter_upwards [facetJump_add_ae z₁ (t • z₂) F, facetJump_smul_ae t z₂ F] with x ha hs
      rw [ha, hs]; ring
    rw [hint_eq]; ring
  rw [dgEnergyNormSq_def'', dgEnergyNormSq_def'', dgEnergyNormSq_def'', hvol,
    hface (orientedInteriorFacets hmesh), hface Γ_D]
  ring

theorem dgEnergyNorm_add_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (z₁ z₂ : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D (z₁ + z₂) ≤
      dgEnergyNorm data hmesh Γ_D z₁ + dgEnergyNorm data hmesh Γ_D z₂ := by
  let B := brokenContBilinear data hmesh z₁ z₂ +
    (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, z₁.facetJump F x * z₂.facetJump F x ∂μHE[d - 1]) +
    (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, z₁.facetJump F x * z₂.facetJump F x ∂μHE[d - 1])
  have hcs : B ^ 2 ≤ dgEnergyNormSq data hmesh Γ_D z₁ * dgEnergyNormSq data hmesh Γ_D z₂ :=
    quad_discriminant_le' (dgEnergyNormSq_nonneg data hmesh hpart z₂) fun t ↦ by
      rw [← dgEnergyNormSq_add_smul data hmesh z₁ z₂ t]
      exact dgEnergyNormSq_nonneg data hmesh hpart (z₁ + t • z₂)
  have hB_le : B ≤ dgEnergyNorm data hmesh Γ_D z₁ * dgEnergyNorm data hmesh Γ_D z₂ := by
    refine (le_abs_self B).trans ?_
    rw [← Real.sqrt_sq_eq_abs, dgEnergyNorm_def'', dgEnergyNorm_def'',
      ← Real.sqrt_mul (dgEnergyNormSq_nonneg data hmesh hpart z₁)]
    exact Real.sqrt_le_sqrt hcs
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp := dgEnergyNormSq_add_smul data hmesh z₁ z₂ 1
  rw [one_smul, one_pow, one_mul, mul_one] at hexp
  change dgEnergyNormSq data hmesh Γ_D (z₁ + z₂) =
    dgEnergyNormSq data hmesh Γ_D z₁ + 2 * B + dgEnergyNormSq data hmesh Γ_D z₂ at hexp
  rw [← dgEnergyNorm_sq data hmesh hpart z₁, ← dgEnergyNorm_sq data hmesh hpart z₂] at hexp
  nlinarith

theorem dgEnergyNorm_sub_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (z₁ z₂ z₃ : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D (z₁ - z₃) ≤
      dgEnergyNorm data hmesh Γ_D (z₁ - z₂) + dgEnergyNorm data hmesh Γ_D (z₂ - z₃) := by
  rw [show z₁ - z₃ = (z₁ - z₂) + (z₂ - z₃) by abel]
  exact dgEnergyNorm_add_le data hmesh hpart _ _

omit [NeZero d] in
private lemma cellGradInnerW1p_add (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (w₁ w₂ : Euc[d]) :
    cellGradInnerW1p T u (w₁ + w₂) = cellGradInnerW1p T u w₁ + cellGradInnerW1p T u w₂ := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_cellGradInnerW1p_ae T u (w₁ + w₂), value_cellGradInnerW1p_ae T u w₁,
    value_cellGradInnerW1p_ae T u w₂,
    TauCeti.W1p.value_add_ae (cellGradInnerW1p T u w₁) (cellGradInnerW1p T u w₂)]
    with x hax hx1 hx2 hxa
  rw [hax, hxa, Pi.add_apply, hx1, hx2, inner_add_right]

omit [NeZero d] in
private lemma cellGradInnerW1p_smul (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (c : ℝ) (w : Euc[d]) :
    cellGradInnerW1p T u (c • w) = c • cellGradInnerW1p T u w := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_cellGradInnerW1p_ae T u (c • w), value_cellGradInnerW1p_ae T u w,
    TauCeti.W1p.value_smul_ae c (cellGradInnerW1p T u w)] with x hax hx1 hxs
  rw [hax, hxs, Pi.smul_apply, smul_eq_mul, hx1, real_inner_smul_right]

omit [NeZero d] in
private lemma eucl_eq_sum_single' (v : Euc[d]) :
    v = ∑ l : Fin d, ⟪v, EuclideanSpace.single l (1 : ℝ)⟫ • EuclideanSpace.single l (1 : ℝ) := by
  ext j; simp [EuclideanSpace.inner_single_right, WithLp.ofLp_sum, Pi.single_apply]

/-- Facet trace of the cellwise gradient `∇ u|_T` on the `i`-th face of `T`. -/
def cellGradFacetTrace (T : MeshSimplex[d]) (i : Fin (d + 1))
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (x : Euc[d]) : Euc[d] :=
  ∑ l : Fin d, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T) i (cellGradInnerW1p T z (EuclideanSpace.single l 1)) :
    Euc[d] → ℝ) x • EuclideanSpace.single l 1

/-- Cellwise boundary norm squared `‖K_T^{1/2} ∇_h z‖_{∂T}^2` of the gradient trace. -/
def cellGradBoundaryNormSq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (z : TauCeti.Wkp volume (simplexOpen T.1) 2 2) : ℝ :=
  ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
    ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x), cellGradFacetTrace T.1 i z x⟫ ∂μHE[d - 1]

theorem cellGradBoundaryNormSq_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (z : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    0 ≤ cellGradBoundaryNormSq data T z :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1

theorem integrableOn_cellGradFacetTrace_K (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (i : Fin (d + 1))
    (z : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    IntegrableOn (fun x ↦ ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x),
      cellGradFacetTrace T.1 i z x⟫) (simplexFace T.1 i) μHE[d - 1] := by
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  have htr : ∀ l : Fin d, MemLp (fun x ↦ (TauCeti.W1p.polyhedronFacetTrace (p := 2)
      ENNReal.ofNat_ne_top (isBounded_simplexOpen T.1) i
      (cellGradInnerW1p T.1 z (e l)) : Euc[d] → ℝ) x) 2
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)) := fun l ↦ by
    rw [← BrokenH1Fun.measure_facet_eq T.1 i]; exact Lp.memLp _
  have hsum_inner : ∀ (l : Fin d) (s₂ : Finset (Fin d)), IntegrableOn (fun x ↦ ∑ m ∈ s₂,
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top (isBounded_simplexOpen T.1) i
          (cellGradInnerW1p T.1 z (e l)) : Euc[d] → ℝ) x *
        ((TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e m)) : Euc[d] → ℝ) x *
          ⟪data.cellK T.1 (e l), e m⟫)) (simplexFace T.1 i) μHE[d - 1] := fun l s₂ ↦ by
    induction s₂ using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
    | @insert m s₂ hm ih2 =>
      simp_rw [Finset.sum_insert hm]
      refine Integrable.add ?_ ih2
      exact (((htr l).integrable_mul (htr m)).mul_const ⟪data.cellK T.1 (e l), e m⟫).congr
        (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hsum_outer : ∀ s₁ : Finset (Fin d), IntegrableOn (fun x ↦ ∑ l ∈ s₁, ∑ m : Fin d,
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top (isBounded_simplexOpen T.1) i
          (cellGradInnerW1p T.1 z (e l)) : Euc[d] → ℝ) x *
        ((TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e m)) : Euc[d] → ℝ) x *
          ⟪data.cellK T.1 (e l), e m⟫)) (simplexFace T.1 i) μHE[d - 1] := fun s₁ ↦ by
    induction s₁ using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
    | @insert l s₁ hl ih1 =>
      simp_rw [Finset.sum_insert hl]
      exact (hsum_inner l Finset.univ).add ih1
  refine (hsum_outer Finset.univ).congr (.of_forall fun x ↦ ?_)
  dsimp only [cellGradFacetTrace]
  simp_rw [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rfl

omit [NeZero d] in
private lemma cellGradInnerW1p_sum (T : MeshSimplex[d])
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (s : Finset (Fin d))
    (c : Fin d → ℝ) (v : Fin d → Euc[d]) :
    cellGradInnerW1p T z (∑ l ∈ s, c l • v l) =
      ∑ l ∈ s, c l • cellGradInnerW1p T z (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume (simplexOpen T) 2) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpen T : Set Euc[d])] 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (simplexOpen T : Set Euc[d]))
    filter_upwards [value_cellGradInnerW1p_ae T z 0, h0] with x hx1 hx2
    rw [hx1, inner_zero_right, hx2]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, cellGradInnerW1p_add, cellGradInnerW1p_smul, ih,
      Finset.sum_insert ha]

theorem cellNormalFluxTrace_eq_inner_cellGradFacetTrace_ae
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : {S // S ∈ mesh}) (i : Fin (d + 1))
    (z : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    cellNormalFluxTrace (data.cellK T.1) T.1 i z =ᵐ[
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)]
      fun x ↦ ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x), simplexOutwardNormal T.1 i⟫ := by
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  let n := simplexOutwardNormal T.1 i; let Kn := data.cellK T.1 n
  have hcg : cellGradInnerW1p T.1 z Kn =
      ∑ l : Fin d, ⟪Kn, e l⟫ • cellGradInnerW1p T.1 z (e l) := by
    conv_lhs => rw [eucl_eq_sum_single' Kn]
    exact cellGradInnerW1p_sum T.1 z Finset.univ (fun l ↦ ⟪Kn, e l⟫) e
  rw [← BrokenH1Fun.measure_facet_eq T.1 i]
  let τ := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i
  let g : Fin d → Lp ℝ 2 ((μHE[Module.finrank ℝ Euc[d] - 1] : Measure Euc[d]).restrict
      (TauCeti.polyhedronFacet (simplexOutwardNormal T.1) (simplexFacetThreshold T.1) i)) :=
    fun l ↦ τ (cellGradInnerW1p T.1 z (e l))
  have hτ_eq : τ (cellGradInnerW1p T.1 z Kn) = ∑ l : Fin d, ⟪Kn, e l⟫ • g l := by
    rw [hcg, map_sum]; exact Finset.sum_congr rfl fun l _ ↦ map_smul τ _ _
  have hsum_ae : ∀ s : Finset (Fin d),
      ((∑ l ∈ s, ⟪Kn, e l⟫ • g l : Lp ℝ 2 _) : Euc[d] → ℝ) =ᵐ[_]
        fun x ↦ ∑ l ∈ s, ⟪Kn, e l⟫ * (g l : Euc[d] → ℝ) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 _).trans (.of_forall fun _ ↦ rfl)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (⟪Kn, e a⟫ • g a) (∑ l ∈ s, ⟪Kn, e l⟫ • g l),
        Lp.coeFn_smul ⟪Kn, e a⟫ (g a), ih] with x hadd hsm hih
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]
  filter_upwards [hsum_ae Finset.univ] with x hx
  change (τ (cellGradInnerW1p T.1 z Kn) : Euc[d] → ℝ) x = _
  rw [hτ_eq, hx, cellGradFacetTrace, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, real_inner_smul_left, data.kSymm T.1 T.2 (e l) n, mul_comm,
    real_inner_comm (e l) Kn]


end DGConvergence

end Papers.arxiv_2611_13588
