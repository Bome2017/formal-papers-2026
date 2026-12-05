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

public import Papers.arxiv_2611_13588.AprioriEnergy
public import Papers.arxiv_2611_13588.Aposteriori

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
import Papers.arxiv_2611_13588.AposterioriHelpers
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dual Problem Data and Cellwise Trace/Sobolev Helpers for $L^2$ Analysis

Supporting definitions and lemmas for Section 5 of the source paper:
- `dualReactionDiffusionData`: dual PDE data `\mu z - \mathrm{div}(K\nabla z) = u - \bar{u}_h`
- `eqOn_simplexFace_zero_of_ae_eq_zero_of_continuousOn`: pointwise facet vanishing from `μHE[d-1]`
  a.e. vanishing for continuous functions
- `cellGradBoundaryNormSq_le_sobolev'`: gradient trace bound on each simplex
- `simplexOpen_sobolevSeminorm_{zero,one,two}`: `TauCeti.Wkp` norm bridges
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section DualHelpers

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

theorem brokenDG_memLp {p : ℕ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (u : BrokenDGSpace hmesh p) : MemLp (u : Euc[d] → ℝ) 2 (volume.restrict Ω) := by
  rw [Measure.restrict_congr_set hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior]
  have hcell : ∀ T ∈ mesh, MemLp (u : Euc[d] → ℝ) 2 (volume.restrict T.closedInterior) := by
    intro T hT
    have hc : Continuous (u.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (u.cellPoly ⟨T, hT⟩).2).1.continuous
    exact (hc.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedInterior T)
      (isClosed_closedInterior T).measurableSet subset_rfl 2).ae_eq
      (u.ae_eq_cellPoly ⟨T, hT⟩).symm
  classical
  have hrec : ∀ s : Finset MeshSimplex[d],
      (∀ T ∈ s, MemLp (u : Euc[d] → ℝ) 2 (volume.restrict T.closedInterior)) →
      MemLp (u : Euc[d] → ℝ) 2 (volume.restrict (⋃ T ∈ s, T.closedInterior)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact ((hs a (Finset.mem_insert_self a s)).add_measure
        (ih fun T hT ↦ hs T (Finset.mem_insert_of_mem hT))).mono_measure
        (Measure.restrict_union_le _ _)
  exact hrec mesh hcell

/-- Dual reaction-diffusion problem data `\mu z - \mathrm{div}(K\nabla z) = u - \bar{u}_h`
in `\Omega`, `z = 0` on `\Gamma_D`, `K\nabla z \cdot n_\Omega = 0` on `\Gamma_N`
(`\eqref{eq_model_z}`). -/
def dualReactionDiffusionData (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar : BrokenDGSpace hmesh p) :
    ReactionDiffusionData Ω mesh Γ_D Γ_N where
  μ := data.μ
  hμ := data.hμ
  cellK := data.cellK
  kSymm := data.kSymm
  kMinCell := data.kMinCell
  kMaxCell := data.kMaxCell
  hkMin_pos := data.hkMin_pos
  hk_bounds := data.hk_bounds
  f := fun x ↦ TauCeti.W1p.value u x - ubar x
  hf := (Lp.memLp (TauCeti.W1p.value u)).sub (brokenDG_memLp ubar)
  gD := 0
  hgD := fun _ _ ↦ MemLp.zero
  gN := 0
  hgN := fun _ _ ↦ MemLp.zero

@[simp]
theorem dualReactionDiffusionData_μ (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar : BrokenDGSpace hmesh p) :
    (dualReactionDiffusionData data hmesh u ubar).μ = data.μ := rfl

@[simp]
theorem dualReactionDiffusionData_cellK (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar : BrokenDGSpace hmesh p) :
    (dualReactionDiffusionData data hmesh u ubar).cellK = data.cellK := rfl

@[simp]
theorem dualReactionDiffusionData_f (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar : BrokenDGSpace hmesh p) :
    (dualReactionDiffusionData data hmesh u ubar).f =
      fun x ↦ TauCeti.W1p.value u x - ubar x := rfl

@[simp]
theorem dualReactionDiffusionData_gD (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar : BrokenDGSpace hmesh p) :
    (dualReactionDiffusionData data hmesh u ubar).gD = 0 := rfl

@[simp]
theorem dualReactionDiffusionData_gN (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (ubar : BrokenDGSpace hmesh p) :
    (dualReactionDiffusionData data hmesh u ubar).gN = 0 := rfl

theorem eqOn_simplexFace_zero_of_ae_eq_zero_of_continuousOn
    (T : MeshSimplex[d]) (i : Fin (d + 1)) {g : Euc[d] → ℝ}
    (hg_cont : ContinuousOn g (simplexFace T i))
    (hg_ae : g =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)] 0) :
    EqOn g 0 (simplexFace T i) := by
  let ν := simplexOutwardNormal T i
  let c := simplexFacetThreshold T i
  let H := (ℝ ∙ ν)ᗮ
  let φ_H : H →ᵃ[ℝ] Euc[d] :=
    { toFun := fun y ↦ c • ν + (y : Euc[d])
      linear := Submodule.subtype _
      map_vadd' := fun _ _ ↦ by
        simp only [vadd_eq_add, Submodule.coe_add, Submodule.coe_subtype]; abel }
  have hφ_iso : Isometry φ_H := TauCeti.isometry_smul_add_coe c
  have hme := hφ_iso.isClosedEmbedding.measurableEmbedding
  have hν : ‖ν‖ = 1 := norm_simplexOutwardNormal T i
  have hmap_face : Measure.map φ_H (volume.restrict (φ_H ⁻¹' simplexFace T i)) =
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) := by
    have h1 := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (F := Euc[d]) hν c
    rw [finrank_euclideanSpace_fin] at h1
    have h1' : (μHE[d - 1] : Measure Euc[d]).restrict {x | ⟪x, ν⟫ = c} =
        Measure.map φ_H volume := by
      simpa [φ_H] using h1
    have hsub : simplexFace T i ⊆ {x | ⟪x, ν⟫ = c} := fun x hx ↦
      (TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T i ▸ hx)).2
    have hrestr : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) =
        ((μHE[d - 1] : Measure Euc[d]).restrict {x | ⟪x, ν⟫ = c}).restrict
          (simplexFace T i) := by
      rw [Measure.restrict_restrict (isClosed_simplexFace T i).measurableSet,
        Set.inter_eq_left.mpr hsub]
    rw [hrestr, h1', hme.restrict_map volume (simplexFace T i)]
  have hmeas_ne : MeasurableSet (simplexFace T i ∩ {x | g x ≠ 0}) := by
    have hcl : IsClosed (simplexFace T i ∩ {x | g x = 0}) :=
      hg_cont.preimage_isClosed_of_isClosed (isClosed_simplexFace T i) isClosed_singleton
    convert (isClosed_simplexFace T i).measurableSet.inter hcl.measurableSet.compl using 1
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq, not_and]
    tauto
  have hpre_null : volume.restrict (φ_H ⁻¹' simplexFace T i)
      (φ_H ⁻¹' (simplexFace T i ∩ {x | g x ≠ 0})) = 0 := by
    rw [← Measure.map_apply hme.measurable hmeas_ne, hmap_face]
    have hnull : (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i) {x | g x ≠ 0} = 0 :=
      ae_iff.mp hg_ae
    exact le_antisymm ((measure_mono Set.inter_subset_right).trans hnull.le) bot_le
  let V : Set H := φ_H ⁻¹' openSimplexFace T i
  have hV_open : IsOpen V := by
    have hpre : V = ⋂ j : {j : Fin (d + 1) // j ≠ i},
        {y : H | 0 < barycentricCoord T j.1 (φ_H y)} := by
      ext y; simp only [V, Set.mem_preimage, openSimplexFace_def, Set.mem_ofPred_eq,
        Set.mem_iInter, Subtype.forall]
      have hy_orth : ⟪(y : Euc[d]), ν⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      have hyeq : ⟪φ_H y, ν⟫ = c := by
        change ⟪c • ν + (y : Euc[d]), ν⟫ = c
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hy_orth]; ring
      have hbc : barycentricCoord T i (φ_H y) = 0 :=
        (barycentricCoord_eq_zero_iff_inner_eq T i (φ_H y)).mpr hyeq
      exact ⟨fun h j hj ↦ h.2 j hj, fun h ↦ ⟨hbc, h⟩⟩
    rw [hpre]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((barycentricCoord T j.1).continuous_of_finiteDimensional.comp hφ_iso.continuous)
  have hV_sub : V ⊆ φ_H ⁻¹' simplexFace T i := fun _ hy ↦
    ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦
      if hj : j = i then hj ▸ hy.1.ge else (hy.2 j hj).le, hy.1⟩
  have hzero_ae_V : (g ∘ φ_H) =ᵐ[volume.restrict V] 0 := by
    rw [EventuallyEq, ae_restrict_iff' hV_open.measurableSet]
    have hcompl := compl_mem_ae_iff.mpr hpre_null
    filter_upwards [(ae_restrict_iff' ((isClosed_simplexFace T i).measurableSet.preimage
      hme.measurable)).mp hcompl] with y hy hyV
    by_contra hne
    exact hy (hV_sub hyV) ⟨hV_sub hyV, hne⟩
  have heq_V : EqOn (g ∘ φ_H) 0 V :=
    Measure.eqOn_open_of_ae_eq hzero_ae_V hV_open
      ((hg_cont.comp hφ_iso.continuous.continuousOn (fun _ hy ↦ hV_sub hy)))
      continuousOn_const
  have heq_open : EqOn g 0 (openSimplexFace T i) := fun x hx ↦ by
    have hx_orth : x - c • ν ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν]
      have hip : ⟪x, ν⟫ = c :=
        (TauCeti.mem_openPolyhedronFacet_iff.mp
          (openSimplexFace_eq_openPolyhedronFacet T i ▸ hx)).2.1
      linarith
    have hφ_x : φ_H ⟨x - c • ν, hx_orth⟩ = x := by simp [φ_H]
    rw [← hφ_x]
    exact heq_V (by simpa [V, hφ_x] using hx)
  intro x hx
  let cF := crFaceBarycenter T i
  have hcF_mem : cF ∈ simplexFace T i :=
    ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T cF).mpr fun j ↦ by
        rw [barycentricCoord_apply_crFaceBarycenter]
        split_ifs
        · exact le_rfl
        · exact inv_nonneg.mpr (Nat.cast_nonneg d),
      by change barycentricCoord T i cF = 0
         rw [barycentricCoord_apply_crFaceBarycenter, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]⟩
  have hseg_open : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (1 - t) • x + t • cF ∈ openSimplexFace T i := by
    intro t ht0 ht1
    have hb_aff : ∀ j : Fin (d + 1), barycentricCoord T j ((1 - t) • x + t • cF) =
        (1 - t) * barycentricCoord T j x + t * barycentricCoord T j cF := fun j ↦ by
      have hlin : (1 - t) • x + t • cF = AffineMap.lineMap x cF t := by
        rw [AffineMap.lineMap_apply_module]
      rw [hlin]
      change barycentricCoord T j (AffineMap.lineMap x cF t) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp [smul_eq_mul]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hb_aff i, hx.2, hcF_mem.2, mul_zero, mul_zero, add_zero]
    · rw [hb_aff j, barycentricCoord_apply_crFaceBarycenter,
        ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      have hx_nn : 0 ≤ barycentricCoord T j x :=
        (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1 j
      have h1_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hd_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
      positivity
  have hseg_mem : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) • x + t • cF ∈ simplexFace T i :=
    fun t ht0 ht1 ↦
      have ho := hseg_open t ht0 ht1
      ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦
        if hj : j = i then (by rw [hj]; exact ho.1.ge) else (ho.2 j hj).le, ho.1⟩
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • cF) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • cF) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  have hlim_within : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • cF)
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[simplexFace T i] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hlim.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Ioi_self), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hseg_mem t ht.1 ht.2.le
  have hmem_Ioo : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_lt_one.ne]; simp)
  have hg_tend : Tendsto (fun t : ℝ ↦ g ((1 - t) • x + t • cF))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (g x)) :=
    (hg_cont x hx).tendsto.comp hlim_within
  have hzero_ev :
      (fun t : ℝ ↦ g ((1 - t) • x + t • cF)) =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact heq_open (hseg_open t ht.1 ht.2.le)
  exact tendsto_nhds_unique (hg_tend.congr' hzero_ev) tendsto_const_nhds

omit [NeZero d] in
theorem wkp_lowerOrder_one_sub {U : Opens Euc[d]} (u₁ u₂ : TauCeti.Wkp volume U 2 2) :
    (TauCeti.Wkp.lowerOrder 1 (u₁ - u₂) : TauCeti.W1p volume U 2) =
      (TauCeti.Wkp.lowerOrder 1 u₁ : TauCeti.W1p volume U 2) -
        (TauCeti.Wkp.lowerOrder 1 u₂ : TauCeti.W1p volume U 2) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  let w₁ : TauCeti.W1p volume U 2 := TauCeti.Wkp.lowerOrder 1 u₁
  let w₂ : TauCeti.W1p volume U 2 := TauCeti.Wkp.lowerOrder 1 u₂
  have ha := congrArg (fun f : Lp ℝ 2 (volume.restrict U) ↦ (f : Euc[d] → ℝ))
    (TauCeti.Wkp.value_lowerOrder_one (u₁ - u₂))
  have h1 := congrArg (fun f : Lp ℝ 2 (volume.restrict U) ↦ (f : Euc[d] → ℝ))
    (TauCeti.Wkp.value_lowerOrder_one u₁)
  have h2 := congrArg (fun f : Lp ℝ 2 (volume.restrict U) ↦ (f : Euc[d] → ℝ))
    (TauCeti.Wkp.value_lowerOrder_one u₂)
  have hval_sub : TauCeti.Wkp.value 2 (u₁ - u₂) =
      TauCeti.Wkp.value 2 u₁ - TauCeti.Wkp.value 2 u₂ := by
    simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL 2) u₁ u₂
  rw [hval_sub] at ha
  filter_upwards [Filter.EventuallyEq.of_eq ha, Filter.EventuallyEq.of_eq h1,
    Filter.EventuallyEq.of_eq h2, TauCeti.W1p.value_sub_ae w₁ w₂,
    Lp.coeFn_sub (TauCeti.Wkp.value 2 u₁) (TauCeti.Wkp.value 2 u₂)] with x hax hx1 hx2 hxs hxs2
  change (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (u₁ - u₂)) : Euc[d] → ℝ) x =
    (TauCeti.W1p.value (w₁ - w₂) : Euc[d] → ℝ) x
  rw [hax, hxs2, Pi.sub_apply, hxs, Pi.sub_apply]
  change (TauCeti.Wkp.value 2 u₁ : Euc[d] → ℝ) x -
      (TauCeti.Wkp.value 2 u₂ : Euc[d] → ℝ) x =
    (TauCeti.W1p.value w₁ : Euc[d] → ℝ) x - (TauCeti.W1p.value w₂ : Euc[d] → ℝ) x
  rw [← hx1, ← hx2]

omit [NeZero d] in
theorem wkp_value_sub_ae' (T : MeshSimplex[d]) (m : ℕ)
    {u₁ u₂ : TauCeti.Wkp volume (simplexOpens T) 2 m} {f₁ f₂ : Euc[d] → ℝ}
    (h1 : (TauCeti.Wkp.value m u₁ : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] f₁)
    (h2 : (TauCeti.Wkp.value m u₂ : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] f₂) :
    (TauCeti.Wkp.value m (u₁ - u₂) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)]
      fun x ↦ f₁ x - f₂ x := by
  have hs :
      TauCeti.Wkp.value m (u₁ - u₂) = TauCeti.Wkp.value m u₁ - TauCeti.Wkp.value m u₂ := by
    simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) u₁ u₂
  rw [hs]
  filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m u₁) (TauCeti.Wkp.value m u₂), h1, h2]
    with x hx ha hb
  rw [hx, Pi.sub_apply, ha, hb]

omit [NeZero d] in
private lemma integrable_finset_sum_local' {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NeZero d] in
private lemma integral_finset_sum_local' {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cellGradFacetTrace_eq'' (T : MeshSimplex[d]) (i : Fin (d + 1))
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (x : Euc[d]) :
    cellGradFacetTrace T i z x =
      ∑ l : Fin d, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T z (EuclideanSpace.single l 1)) :
        Euc[d] → ℝ) x • EuclideanSpace.single l 1 := rfl

omit [NeZero d] in
private lemma norm_cellGradInnerW1p_value_le' (T : MeshSimplex[d])
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    ‖TauCeti.W1p.value (cellGradInnerW1p T z w)‖ ≤
      ‖w‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
        TauCeti.W1p volume (simplexOpen T) 2)‖ := by
  let g := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
    TauCeti.W1p volume (simplexOpen T) 2)
  have hsq : ‖TauCeti.W1p.value (cellGradInnerW1p T z w)‖ ^ 2 ≤ (‖w‖ * ‖g‖) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        (TauCeti.W1p.value (cellGradInnerW1p T z w)),
      mul_pow, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g, ← integral_const_mul]
    refine integral_mono_ae
      ((Lp.memLp (TauCeti.W1p.value (cellGradInnerW1p T z w))).norm.integrable_sq)
      ((Lp.memLp g).norm.integrable_sq.const_mul _) ?_
    filter_upwards [value_cellGradInnerW1p_ae T z w] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
    have hcs := abs_real_inner_le_norm (g x) w
    have hsq1 : |⟪g x, w⟫| ^ 2 ≤ (‖g x‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs] at hsq1
    exact hsq1.trans_eq (by ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

omit [NeZero d] in
private lemma norm_cellGradInnerW1p_gradient_le' (T : MeshSimplex[d])
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    ‖TauCeti.W1p.gradient (cellGradInnerW1p T z w)‖ ≤
      Real.sqrt d * ‖w‖ * ‖TauCeti.Wkp.iteratedGradient 1 z‖ := by
  let g := TauCeti.W1p.gradient (cellGradInnerW1p T z w)
  let A := TauCeti.Wkp.iteratedGradient 1 z
  let e : Fin d → Euc[d] := fun m ↦ EuclideanSpace.single m 1
  have hall := ae_all_iff.mpr fun m : Fin d ↦ gradient_cellGradInnerW1p_ae T z w (e m)
  have hsq : ‖g‖ ^ 2 ≤ (Real.sqrt d * ‖w‖ * ‖A‖) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq A, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp g).norm.integrable_sq)
      ((Lp.memLp A).norm.integrable_sq.const_mul _) ?_
    filter_upwards [hall] with x hx
    have hnorm_sq : ‖g x‖ ^ 2 = ∑ m : Fin d, ⟪e m, g x⟫ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [e, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left]
    rw [hnorm_sq]
    have hterm : ∀ m : Fin d, ⟪e m, g x⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖A x‖ ^ 2 := fun m ↦ by
      rw [hx m]
      have h1 : |⟪A x (e m), w⟫| ≤ ‖A x (e m)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      have h2 : ‖A x (e m)‖ ≤ ‖A x‖ * ‖e m‖ := ContinuousLinearMap.le_opNorm _ _
      have he1 : ‖e m‖ = 1 := by simp [e, PiLp.norm_single]
      rw [he1, mul_one] at h2
      have h3 : |⟪A x (e m), w⟫| ≤ ‖w‖ * ‖A x‖ :=
        h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (mul_comm _ _))
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rwa [sq_abs, mul_pow] at h4
    calc ∑ m : Fin d, ⟪e m, g x⟫ ^ 2 ≤ ∑ _m : Fin d, ‖w‖ ^ 2 * ‖A x‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (d : ℝ) * ‖w‖ ^ 2 * ‖A x‖ ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (norm_nonneg _))

theorem cellGradBoundaryNormSq_le_sobolev' {T : {S // S ∈ mesh}}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (uT : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    cellGradBoundaryNormSq data T uT ≤
      ((d : ℝ) + 1) * (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 *
        data.kMaxCell T.1 *
        (‖TauCeti.Wkp.iteratedGradient 1 uT‖ +
          (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 uT)‖) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 uT)‖ := by
  have hσ := hmesh.isShapeRegularSimplex T.2
  have hσ₀ : IsShapeRegularSimplex T.1 (max σ 2) :=
    le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T.1).le)
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  have he_norm : ∀ l : Fin d, ‖e l‖ = 1 := fun l ↦ by simp [e, PiLp.norm_single]
  have hdim : Module.finrank ℝ Euc[d] = d := finrank_euclideanSpace_fin
  let G1 := ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 uT :
    TauCeti.W1p volume (simplexOpen T.1) 2)‖
  let G2 := ‖TauCeti.Wkp.iteratedGradient 1 uT‖
  have hG1_nn : 0 ≤ G1 := norm_nonneg _
  have hG2_nn : 0 ≤ G2 := norm_nonneg _
  have hface_le : ∀ i : Fin (d + 1),
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i uT x),
          cellGradFacetTrace T.1 i uT x⟫ ∂μHE[d - 1] ≤
        (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
          (G2 + (cellDiam T.1)⁻¹ * G1) * G1 := fun i ↦ by
    have hK_le : ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i uT x),
          cellGradFacetTrace T.1 i uT x⟫ ∂μHE[d - 1] ≤
        data.kMaxCell T.1 * ∑ l : Fin d,
          ∫ x in simplexFace T.1 i,
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l)) :
              Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] := by
      have hint_l : ∀ l : Fin d, IntegrableOn (fun x ↦
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l)) :
              Euc[d] → ℝ) x ^ 2) (simplexFace T.1 i) μHE[d - 1] := fun l ↦ by
        rw [IntegrableOn, ← BrokenH1Fun.measure_facet_eq T.1 i]
        exact (Lp.memLp _).integrable_sq
      have hsum_int : IntegrableOn (fun x ↦ data.kMaxCell T.1 * ∑ l : Fin d,
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l)) :
              Euc[d] → ℝ) x ^ 2) (simplexFace T.1 i) μHE[d - 1] := by
        refine Integrable.const_mul ?_ _
        exact integrable_finset_sum_local' Finset.univ fun l _ ↦ hint_l l
      calc ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i uT x),
            cellGradFacetTrace T.1 i uT x⟫ ∂μHE[d - 1]
          ≤ ∫ x in simplexFace T.1 i, data.kMaxCell T.1 * ∑ l : Fin d,
              (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
                (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l)) :
                Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] := by
            refine setIntegral_mono_on (integrableOn_cellGradFacetTrace_K data T i uT) hsum_int
              (isClosed_simplexFace T.1 i).measurableSet fun x _ ↦ ?_
            have hk := (data.hk_bounds T.1 T.2 (cellGradFacetTrace T.1 i uT x)).2
            have hnsq : ‖cellGradFacetTrace T.1 i uT x‖ ^ 2 = ∑ l : Fin d,
                (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
                  (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l)) :
                  Euc[d] → ℝ) x ^ 2 := by
              rw [cellGradFacetTrace_eq'', EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp [e, EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply,
                Real.norm_eq_abs, sq_abs]
            rwa [hnsq] at hk
        _ = _ := by
            rw [integral_const_mul]
            exact congrArg (data.kMaxCell T.1 * ·)
              (integral_finset_sum_local' Finset.univ fun l _ ↦ hint_l l)
    have hl_le : ∀ l : Fin d,
        ∫ x in simplexFace T.1 i,
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l)) :
            Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
          (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 * (G2 + (cellDiam T.1)⁻¹ * G1) * G1 :=
      fun l ↦ by
      let tr := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 uT (e l))
      have hnorm_eq : ∫ x in simplexFace T.1 i, (tr : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] =
          ‖tr‖ ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq tr]
        have hmf : (μHE[d - 1]).restrict (simplexFace T.1 i) =
            (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
              (TauCeti.polyhedronFacet (simplexOutwardNormal T.1)
                (simplexFacetThreshold T.1) i) := by
          rw [← BrokenH1Fun.measure_facet_eq T.1 i, hdim]
        rw [hmf]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq]
      have htr := norm_polyhedronFacetTrace_sq_le_simplex hσ₀ i (cellGradInnerW1p T.1 uT (e l))
      have hv_le : ‖TauCeti.W1p.value (cellGradInnerW1p T.1 uT (e l))‖ ≤ G1 := by
        simpa [he_norm l] using norm_cellGradInnerW1p_value_le' T.1 uT (e l)
      have hg_le : ‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 uT (e l))‖ ≤
          (Real.sqrt d + 1) * G2 := by
        have h1 :
            ‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 uT (e l))‖ ≤ Real.sqrt d * G2 := by
          simpa [he_norm l] using norm_cellGradInnerW1p_gradient_le' T.1 uT (e l)
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hG2_nn)
      have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
      have hsum_le : ‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 uT (e l))‖ +
            (Metric.diam T.1.closedInterior)⁻¹ *
              ‖TauCeti.W1p.value (cellGradInnerW1p T.1 uT (e l))‖ ≤
          (Real.sqrt d + 1) * (G2 + (cellDiam T.1)⁻¹ * G1) := by
        rw [hcd_eq]
        have h1 : (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (cellGradInnerW1p T.1 uT (e l))‖ ≤
            (Real.sqrt d + 1) * ((cellDiam T.1)⁻¹ * G1) := by
          have h2 :
              (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (cellGradInnerW1p T.1 uT (e l))‖ ≤
              (cellDiam T.1)⁻¹ * G1 :=
            mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr (diam_closedInterior_pos T.1).le)
          exact h2.trans (le_mul_of_one_le_left
            (mul_nonneg (inv_nonneg.mpr (diam_closedInterior_pos T.1).le) hG1_nn)
            (by linarith [Real.sqrt_nonneg d]))
        linarith
      have hprod := mul_le_mul hsum_le hv_le (norm_nonneg _)
        (mul_nonneg (by positivity)
          (add_nonneg hG2_nn (mul_nonneg (inv_nonneg.mpr (diam_closedInterior_pos T.1).le) hG1_nn)))
      calc ‖tr‖ ^ 2
          ≤ max σ 2 * max (d : ℝ) 2 *
              (‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 uT (e l))‖ +
                (Metric.diam T.1.closedInterior)⁻¹ *
                  ‖TauCeti.W1p.value (cellGradInnerW1p T.1 uT (e l))‖) *
              ‖TauCeti.W1p.value (cellGradInnerW1p T.1 uT (e l))‖ := htr
        _ ≤ max σ 2 * max (d : ℝ) 2 *
              ((Real.sqrt d + 1) * (G2 + (cellDiam T.1)⁻¹ * G1) * G1) := by
            rw [mul_assoc (max σ 2 * max (d : ℝ) 2)]
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    have hk_nn := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
    calc ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i uT x),
          cellGradFacetTrace T.1 i uT x⟫ ∂μHE[d - 1]
        ≤ data.kMaxCell T.1 * ∑ _l : Fin d, ((Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 *
            (G2 + (cellDiam T.1)⁻¹ * G1) * G1) :=
          hK_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hl_le l) hk_nn)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc cellGradBoundaryNormSq data T uT
      ≤ ∑ _i : Fin (d + 1), ((d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 *
          data.kMaxCell T.1 * (G2 + (cellDiam T.1)⁻¹ * G1) * G1) :=
        Finset.sum_le_sum fun i _ ↦ hface_le i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        dsimp only [G1, G2]; ring

omit [NeZero d] in
theorem simplexOpen_sobolevSeminorm_zero (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpens T) 2 2) :
    sobolevSeminorm (simplexOpens T) 0 2 (Nat.zero_le 2) u = ‖TauCeti.Wkp.value 2 u‖ := by
  rw [sobolevSeminorm_zero_order]

omit [NeZero d] in
theorem simplexOpen_sobolevSeminorm_one (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpens T) 2 2) :
    sobolevSeminorm (simplexOpens T) 1 2 (by norm_num) u =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ := by
  rw [sobolevSeminorm_succ_order (U := simplexOpens T) (j := 0) (m := 2) (by norm_num) u]
  have hlo : lowerOrderN (simplexOpens T) (by norm_num : 1 ≤ 2) u = TauCeti.Wkp.lowerOrder 1 u :=
    TauCeti.Wkp.ext 1 ((value_lowerOrderN (simplexOpens T) (by norm_num : 1 ≤ 2) u).trans
      ((TauCeti.Wkp.value_lowerOrder_one u).symm.trans (TauCeti.Wkp.value_one _).symm))
  rw [hlo, TauCeti.Wkp.iteratedGradient_zero]

omit [NeZero d] in
theorem simplexOpen_sobolevSeminorm_two (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpens T) 2 2) :
    sobolevSeminorm (simplexOpens T) 2 2 le_rfl u = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rw [sobolevSeminorm_succ_order (U := simplexOpens T) (j := 1) (m := 2) le_rfl u]
  have hlo : lowerOrderN (simplexOpens T) le_rfl u = u :=
    TauCeti.Wkp.ext 2 (value_lowerOrderN (simplexOpens T) le_rfl u)
  rw [hlo]

omit [NeZero d] in
theorem wkpOpenToOpens_sub (T : MeshSimplex[d]) (u v : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    wkpOpenToOpens T 2 (u - v) = wkpOpenToOpens T 2 u - wkpOpenToOpens T 2 v := by
  have h1 : ∀ {U V : Opens Euc[d]} (heq : U = V) (x y : TauCeti.Wkp volume U 2 2),
      (heq ▸ (x - y)) = (heq ▸ x) - (heq ▸ y) := by rintro U _ rfl x y; rfl
  exact h1 (simplexOpen_eq_simplexOpens T) u v

theorem wkpOpenToOpens_dgCellW2p {p : ℕ} {hmesh : IsConformingMesh Ω mesh σ Q}
    (T : {S // S ∈ mesh}) (u : BrokenDGSpace hmesh p) :
    wkpOpenToOpens T.1 2 (dgCellW2p u T) = polyToCellWkp T.1 2 p (u.cellPoly T) := by
  cases simplexOpen_eq_simplexOpens T.1; rfl

omit [NeZero d] in
theorem wkpOpenToOpens_sobolevSeminorm_zero (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    sobolevSeminorm (simplexOpens T) 0 2 (Nat.zero_le 2) (wkpOpenToOpens T 2 u) =
      ‖TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 u)‖ := by
  rw [simplexOpen_sobolevSeminorm_zero]
  have aux : ∀ {U V : Opens Euc[d]} (h : U = V) (w : TauCeti.Wkp volume U 2 2),
      ‖TauCeti.Wkp.value 2 (h ▸ w)‖ =
        ‖TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 w)‖ := by
    rintro U _ rfl w; exact congrArg norm (TauCeti.Wkp.value_lowerOrder_one w).symm
  exact aux (simplexOpen_eq_simplexOpens T) u

omit [NeZero d] in
theorem wkpOpenToOpens_sobolevSeminorm_one (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    sobolevSeminorm (simplexOpens T) 1 2 (by norm_num) (wkpOpenToOpens T 2 u) =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ := by
  rw [simplexOpen_sobolevSeminorm_one]
  have h1 : ∀ {U V : Opens Euc[d]} (heq : U = V) (w : TauCeti.Wkp volume U 2 2),
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (heq ▸ w)) =
        heq ▸ TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) := by
    rintro U _ rfl w; rfl
  exact (congrArg norm (h1 (simplexOpen_eq_simplexOpens T) u)).trans
    (by cases simplexOpen_eq_simplexOpens T; rfl)

omit [NeZero d] in
theorem wkpOpenToOpens_sobolevSeminorm_two (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    sobolevSeminorm (simplexOpens T) 2 2 le_rfl (wkpOpenToOpens T 2 u) =
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rw [simplexOpen_sobolevSeminorm_two]
  have h1 : ∀ {U V : Opens Euc[d]} (heq : U = V) (w : TauCeti.Wkp volume U 2 2),
      ‖TauCeti.Wkp.iteratedGradient 1 (heq ▸ w)‖ =
        ‖TauCeti.Wkp.iteratedGradient 1 w‖ := by
    rintro U _ rfl w; rfl
  exact h1 (simplexOpen_eq_simplexOpens T) u

theorem brokenEnergy_cell_le_kMax (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (v : TauCeti.W1p volume (simplexOpen T.1) 2) :
    ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value v x * TauCeti.W1p.value v x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient v x), TauCeti.W1p.gradient v x⟫) ≤
      data.μ * ‖TauCeti.W1p.value v‖ ^ 2 +
        data.kMaxCell T.1 * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
  let val := TauCeti.W1p.value v
  let grad := TauCeti.W1p.gradient v
  have hμ_int : Integrable (fun x ↦ data.μ * (val x * val x))
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    exact ((Lp.memLp val).integrable_mul (Lp.memLp val)).const_mul data.μ
  have hk_int : Integrable (fun x ↦ ⟪data.cellK T.1 (grad x), grad x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    have hK := lpCompCLM_coeFn (data.cellK T.1) grad
    refine (L2.integrable_inner (lpCompCLM (data.cellK T.1) grad) grad).congr ?_
    filter_upwards [hK] with x hx; rw [hx]
  have hk_bound_int :
      ∫ x in interior T.1.closedInterior, ⟪data.cellK T.1 (grad x), grad x⟫ ≤
      data.kMaxCell T.1 * ‖grad‖ ^ 2 := by
    rw [← coe_simplexOpen T.1] at hk_int ⊢
    have hk_norm : ∫ x in simplexOpen T.1, ‖grad x‖ ^ 2 = ‖grad‖ ^ 2 :=
      MeasureTheory.Lp.integral_norm_sq_eq_norm_sq grad
    rw [← hk_norm, ← integral_const_mul]
    exact integral_mono_ae hk_int ((Lp.memLp grad).norm.integrable_sq.const_mul _)
      (.of_forall fun x ↦ (data.hk_bounds T.1 T.2 _).2)
  have hμ_eq : ∫ x in interior T.1.closedInterior, data.μ * (val x * val x) =
      data.μ * ‖val‖ ^ 2 := by
    rw [← coe_simplexOpen T.1, integral_const_mul]
    congr 1
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq val]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs, sq]
  rw [integral_add hμ_int hk_int, hμ_eq]
  exact add_le_add le_rfl hk_bound_int

omit [NeZero d] in
theorem wkp_ae_eq_w_simplexOpen {T : MeshSimplex[d]}
    {zT : TauCeti.Wkp volume (simplexOpen T) 2 2} {f w : Euc[d] → ℝ}
    (hf : (TauCeti.Wkp.value 2 zT : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T)] f)
    (hw : (TauCeti.Wkp.value 2 (wkpOpenToOpens T 2 zT) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpens T)] w) :
    f =ᵐ[volume.restrict (simplexOpen T)] w := by
  have aux : ∀ {U V : Opens Euc[d]} (h : U = V) (u : TauCeti.Wkp volume U 2 2),
      (TauCeti.Wkp.value 2 (h ▸ u) : Euc[d] → ℝ) =ᵐ[volume.restrict (V : Set Euc[d])] w →
      (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict (U : Set Euc[d])] w := by
    rintro U _ rfl u hu; exact hu
  exact hf.symm.trans (aux (simplexOpen_eq_simplexOpens T) zT hw)

end DualHelpers

end Papers.arxiv_2611_13588

end
