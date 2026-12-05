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
public import Papers.arxiv_2611_13588.WeakSolutionIBP

import Papers.arxiv_2611_13588.AposterioriHelpers

/-!
# Extended SIPG Bilinear Form and Galerkin Orthogonality

Develops simplicial Sobolev domain casts, the extended $H^2(\mathcal{T}_h)$ SIPG bilinear
form `dgBilinearWkp`, its agreement with `dgBilinear` on `BrokenDGSpace`, consistency on
weak solutions (`dgBilinearWkp_weakSolution_eq_dgLinearForm`), and Galerkin orthogonality
(`galerkin_orthogonality_wkp`), built under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Simplicial Geometry and Sobolev Domain Casts -/

section Helpers

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

omit [NeZero d] in
/-- `simplexOpen T` and `simplexOpens T` represent the identical open simplex domain. -/
theorem simplexOpen_eq_simplexOpens (T : MeshSimplex[d]) :
    simplexOpen T = simplexOpens T := by
  rw [simplexOpens_def]

omit [NeZero d] in
/-- Cast a Sobolev element from `simplexOpen T` to `simplexOpens T`. -/
def wkpOpenToOpens (T : MeshSimplex[d]) (m : ℕ)
    (u : TauCeti.Wkp volume (simplexOpen T) 2 m) :
    TauCeti.Wkp volume (simplexOpens T) 2 m :=
  (simplexOpen_eq_simplexOpens T) ▸ u

omit [NeZero d] in
/-- Cast a Sobolev element from `simplexOpens T` to `simplexOpen T`. -/
def wkpOpensToOpen (T : MeshSimplex[d]) (m : ℕ)
    (u : TauCeti.Wkp volume (simplexOpens T) 2 m) :
    TauCeti.Wkp volume (simplexOpen T) 2 m :=
  (simplexOpen_eq_simplexOpens T).symm ▸ u

omit [NeZero d] in
theorem value_wkpOpenToOpens (T : MeshSimplex[d]) (m : ℕ)
    (u : TauCeti.Wkp volume (simplexOpen T) 2 m) :
    (TauCeti.Wkp.value m (wkpOpenToOpens T m u) : Euc[d] → ℝ) =
      (TauCeti.Wkp.value m u : Euc[d] → ℝ) := by
  dsimp only [wkpOpenToOpens]; cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
theorem value_wkpOpensToOpen (T : MeshSimplex[d]) (m : ℕ)
    (u : TauCeti.Wkp volume (simplexOpens T) 2 m) :
    (TauCeti.Wkp.value m (wkpOpensToOpen T m u) : Euc[d] → ℝ) =
      (TauCeti.Wkp.value m u : Euc[d] → ℝ) := by
  dsimp only [wkpOpensToOpen]; cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
theorem wkpOpensToOpen_sub (T : MeshSimplex[d]) (m : ℕ)
    (u v : TauCeti.Wkp volume (simplexOpens T) 2 m) :
    wkpOpensToOpen T m (u - v) = wkpOpensToOpen T m u - wkpOpensToOpen T m v := by
  dsimp only [wkpOpensToOpen]; cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
theorem faceDiam_le_cellDiam (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    faceDiam (T, i) ≤ cellDiam T :=
  Metric.diam_mono (fun _ hx ↦ hx.1) (isBounded_closedInterior T)

theorem cellDiam_le_mul_faceDiam (hd : 2 ≤ d) {T : MeshSimplex[d]} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1)) :
    cellDiam T ≤ 2 * σ * faceDiam (T, i) := by
  have hdiam_pos : 0 < cellDiam T := diam_closedInterior_pos T
  let a : Fin (d + 1) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let b : Fin (d + 1) := if i.val = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hai : a ≠ i := Fin.ne_of_val_ne (by by_cases h : i.val = 0 <;> simp [a, h, Ne.symm])
  have hbi : b ≠ i := Fin.ne_of_val_ne (by by_cases h : i.val = 2 <;> simp [b, h, Ne.symm])
  have hab : a ≠ b := Fin.ne_of_val_ne (by
    by_cases h0 : i.val = 0 <;> by_cases h2 : i.val = 2 <;> simp [a, b, h0, h2])
  have hmem : ∀ {j : Fin (d + 1)}, j ≠ i → T.points j ∈ simplexFace T i := fun {j} hj ↦
    ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun k ↦ by
        rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num,
      by change barycentricCoord T i (T.points j) = 0
         rw [barycentricCoord_apply_vertex, ite_eq_right hj.symm]⟩
  have hface_dist : ‖T.points a - T.points b‖ ≤ faceDiam (T, i) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (isCompact_simplexFace T i).isBounded (hmem hai) (hmem hbi)
  have hmap_a : (simplexChart T).symm (T.points a) = (refSimplex d).points a := by
    rw [← simplexChart_apply_vertex T a, AffineEquiv.symm_apply_apply]
  have hmap_b : (simplexChart T).symm (T.points b) = (refSimplex d).points b := by
    rw [← simplexChart_apply_vertex T b, AffineEquiv.symm_apply_apply]
  have href_dist : 1 ≤ ‖(refSimplex d).points a - (refSimplex d).points b‖ := by
    have hgen : ∀ x y : Fin (d + 1), x ≠ y →
        1 ≤ ‖(refSimplex d).points x - (refSimplex d).points y‖ := fun x y hxy ↦ by
      cases x using Fin.cases with
      | zero => cases y using Fin.cases with
        | zero => exact (hxy rfl).elim
        | succ y' => simp [refSimplex_points_zero, refSimplex_points_succ, PiLp.norm_single]
      | succ x' => cases y using Fin.cases with
        | zero => simp [refSimplex_points_zero, refSimplex_points_succ, PiLp.norm_single]
        | succ y' =>
          have hxyn : x' ≠ y' := fun h ↦ hxy (congrArg Fin.succ h)
          have hval : ‖((refSimplex d).points x'.succ - (refSimplex d).points y'.succ) x'‖ = 1 := by
            simp [refSimplex_points_succ, hxyn]
          exact hval ▸ PiLp.norm_apply_le _ x'
    exact hgen a b hab
  have hdiff_symm : (refSimplex d).points a - (refSimplex d).points b =
      (simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap (T.points a - T.points b) := by
    rw [← hmap_a, ← hmap_b]
    have hv := (simplexChart T).symm.map_vadd (T.points b) (T.points a - T.points b)
    simp only [vadd_eq_add, sub_add_cancel] at hv
    exact (eq_sub_iff_add_eq.mpr hv.symm).symm
  have hlin_le := norm_simplexChart_symm_linear_le hσ
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have h1 : 1 ≤ 2 * σ * (cellDiam T)⁻¹ * faceDiam (T, i) := by
    calc (1 : ℝ) ≤ ‖(refSimplex d).points a - (refSimplex d).points b‖ := href_dist
      _ = ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap
            (T.points a - T.points b)‖ := by rw [hdiff_symm]
      _ ≤ ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap‖ *
            ‖T.points a - T.points b‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * σ * (cellDiam T)⁻¹) * faceDiam (T, i) :=
          mul_le_mul hlin_le hface_dist (norm_nonneg _) (by positivity)
  rw [show 2 * σ * (cellDiam T)⁻¹ * faceDiam (T, i) =
    (2 * σ * faceDiam (T, i)) / cellDiam T by ring] at h1
  exact (one_le_div hdiam_pos).mp h1

end Helpers

/-! ### 2. Extended Bilinear Form `dgBilinearWkp` and Galerkin Orthogonality -/

section ExtendedBilinearAndGalerkin

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- Cellwise `W^{2,2}` embedding of a polynomial in `BrokenDGSpace hmesh p`. -/
def dgCellW2p {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
  wkpOpensToOpen T.1 2 (polyToCellWkp T.1 2 p (v.cellPoly T))

theorem value_dgCellW2p_ae {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    (TauCeti.Wkp.value 2 (dgCellW2p v T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
      (v.cellPoly T : Euc[d] → ℝ) := by
  dsimp only [dgCellW2p]
  rw [value_wkpOpensToOpen, simplexOpen_eq_simplexOpens T.1]
  exact value_polyToCellWkp_ae T.1 2 p (v.cellPoly T)

theorem lowerOrder_dgCellW2p {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    (TauCeti.Wkp.lowerOrder 1 (dgCellW2p v T) : TauCeti.W1p volume (simplexOpen T.1) 2) =
      (brokenDGToBrokenH1 hmesh p v).cell T := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have h1 : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (dgCellW2p v T) :
        TauCeti.W1p volume (simplexOpen T.1) 2) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)] (TauCeti.Wkp.value 2 (dgCellW2p v T) : Euc[d] → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (simplexOpen T.1)) ↦
      (f : Euc[d] → ℝ)) (TauCeti.Wkp.value_lowerOrder_one (dgCellW2p v T)))
  exact h1.trans ((value_dgCellW2p_ae v T).trans (value_brokenDGToBrokenH1_ae v T).symm)

theorem cellNormalFluxTrace_dgCellW2p_ae (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) (i : Fin (d + 1)) :
    cellNormalFluxTrace (data.cellK T.1) T.1 i (dgCellW2p v T) =ᵐ[
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)]
      fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫ := by
  have hval : (TauCeti.W1p.value (cellGradInnerW1p T.1 (dgCellW2p v T)
        (data.cellK T.1 (simplexOutwardNormal T.1 i))) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)]
      fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫ := by
    have h1 := value_cellGradInnerW1p_ae T.1 (dgCellW2p v T)
      (data.cellK T.1 (simplexOutwardNormal T.1 i))
    have h2 := gradient_brokenDGToBrokenH1_ae v T
    rw [lowerOrder_dgCellW2p v T] at h1
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, data.kSymm T.1 T.2 (v.cellGrad T x) (simplexOutwardNormal T.1 i)]
  have hcont : ContinuousOn
      (fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫)
      (closure (simplexOpen T.1)) :=
    (((data.cellK T.1).continuous.comp (dg_grad_cont v T)).inner continuous_const).continuousOn
  rw [← BrokenH1Fun.measure_facet_eq T.1 i]
  exact TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i hcont hval

omit [NeZero d] in
theorem cellGradInnerW1p_sub (T : MeshSimplex[d])
    (u₁ u₂ : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    cellGradInnerW1p T (u₁ - u₂) w = cellGradInnerW1p T u₁ w - cellGradInnerW1p T u₂ w := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  let u1 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 u₁
  let u2 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 u₂
  let u12 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 (u₁ - u₂)
  have hlo : u12 = u1 - u2 := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have ha : (TauCeti.W1p.value u12 : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T)]
        TauCeti.Wkp.value 2 (u₁ - u₂) :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (simplexOpen T)) ↦
        (f : Euc[d] → ℝ)) (TauCeti.Wkp.value_lowerOrder_one (u₁ - u₂)))
    have h1 : (TauCeti.W1p.value u1 : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T)]
        TauCeti.Wkp.value 2 u₁ :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (simplexOpen T)) ↦
        (f : Euc[d] → ℝ)) (TauCeti.Wkp.value_lowerOrder_one u₁))
    have h2 : (TauCeti.W1p.value u2 : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T)]
        TauCeti.Wkp.value 2 u₂ :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (simplexOpen T)) ↦
        (f : Euc[d] → ℝ)) (TauCeti.Wkp.value_lowerOrder_one u₂))
    have hval_sub : TauCeti.Wkp.value 2 (u₁ - u₂) =
        TauCeti.Wkp.value 2 u₁ - TauCeti.Wkp.value 2 u₂ := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL 2) u₁ u₂
    rw [hval_sub] at ha
    filter_upwards [ha, h1, h2, TauCeti.W1p.value_sub_ae u1 u2,
      Lp.coeFn_sub (TauCeti.Wkp.value 2 u₁) (TauCeti.Wkp.value 2 u₂)] with x hax hx1 hx2 hxs hxs2
    rw [hax, hxs2, Pi.sub_apply, hxs, Pi.sub_apply, ← hx1, ← hx2]
  have hgp : (TauCeti.W1p.gradient u12 : Euc[d] → Euc[d]) =ᵐ[volume.restrict (simplexOpen T)]
      fun x ↦ TauCeti.W1p.gradient u1 x - TauCeti.W1p.gradient u2 x := by
    rw [hlo, TauCeti.W1p.gradient_sub]
    exact Lp.coeFn_sub (TauCeti.W1p.gradient u1) (TauCeti.W1p.gradient u2)
  filter_upwards [value_cellGradInnerW1p_ae T (u₁ - u₂) w,
    value_cellGradInnerW1p_ae T u₁ w, value_cellGradInnerW1p_ae T u₂ w,
    TauCeti.W1p.value_sub_ae (cellGradInnerW1p T u₁ w) (cellGradInnerW1p T u₂ w),
    hgp] with x h12 h1 h2 hsub hgpx
  change (TauCeti.W1p.value (cellGradInnerW1p T (u₁ - u₂) w) : Euc[d] → ℝ) x =
    ⟪TauCeti.W1p.gradient u12 x, w⟫ at h12
  change (TauCeti.W1p.value (cellGradInnerW1p T u₁ w) : Euc[d] → ℝ) x =
    ⟪TauCeti.W1p.gradient u1 x, w⟫ at h1
  change (TauCeti.W1p.value (cellGradInnerW1p T u₂ w) : Euc[d] → ℝ) x =
    ⟪TauCeti.W1p.gradient u2 x, w⟫ at h2
  rw [h12, hsub, Pi.sub_apply, h1, h2, hgpx, inner_sub_left]

theorem cellNormalFluxTrace_sub_ae (K : Euc[d] →L[ℝ] Euc[d]) (T : MeshSimplex[d])
    (i : Fin (d + 1)) (u₁ u₂ : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    cellNormalFluxTrace K T i (u₁ - u₂) =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)]
      fun x ↦ cellNormalFluxTrace K T i u₁ x - cellNormalFluxTrace K T i u₂ x := by
  rw [← BrokenH1Fun.measure_facet_eq T i]
  have htr_sub : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T (u₁ - u₂) (K (simplexOutwardNormal T i))) =
      TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T u₁ (K (simplexOutwardNormal T i))) -
      TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T u₂ (K (simplexOutwardNormal T i))) := by
    rw [cellGradInnerW1p_sub]; exact map_sub _ _ _
  have hcoe := Lp.coeFn_sub
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T) i (cellGradInnerW1p T u₁ (K (simplexOutwardNormal T i))))
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T) i (cellGradInnerW1p T u₂ (K (simplexOutwardNormal T i))))
  rw [← htr_sub] at hcoe
  filter_upwards [hcoe] with x hx; exact hx

/-- Weighted average of normal diffusive fluxes `{{K ∇z · n_F}}` for `z ∈ BrokenDGSpace`. -/
def dgAvgK' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (F : {q // q ∈ orientedInteriorFacets hmesh})
    {p : ℕ} (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  let hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
    ⟪data.cellK T1.1 (z.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
    ⟪data.cellK T2.1 (z.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫

/-- Interior facet jump `[z]_F` for `z ∈ BrokenDGSpace`. -/
def dgJmp' (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) {p : ℕ} (z : BrokenDGSpace hmesh p)
    (x : Euc[d]) : ℝ :=
  let hF := orientedInteriorFacets_subset hmesh F.2
  (z.cellPoly ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ : Euc[d] → ℝ) x -
    (z.cellPoly ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ : Euc[d] → ℝ) x

omit [NeZero d] in
/-- Normal diffusive flux `K ∇z · n_F` on a Dirichlet boundary facet for `z ∈ BrokenDGSpace`. -/
def dgFluxD' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (F : {q // q ∈ Γ_D}) {p : ℕ} (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  let T1 : {S // S ∈ mesh} :=
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
  ⟪data.cellK T1.1 (z.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫

omit [NeZero d] in
/-- Dirichlet boundary facet trace `z|_F` for `z ∈ BrokenDGSpace`. -/
def dgValD' (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (F : {q // q ∈ Γ_D}) {p : ℕ} (z : BrokenDGSpace hmesh p) (x : Euc[d]) : ℝ :=
  (z.cellPoly ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ :
    Euc[d] → ℝ) x

/-- Weighted average of normal diffusive fluxes `{{K ∇z · n_F}}` for cellwise `W^{2,2}`
functions. -/
def wkpAvgFlux (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) (x : Euc[d]) : ℝ :=
  let hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
    (cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (zCells T1) x)
    (- cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
      (hmesh.interiorPartner F.1).2 (zCells T2) x)

/-- Extended weighted SIPG bilinear form `a_h(z, w)` defined for `z ∈ BrokenH1Fun hmesh`
equipped with cellwise `W^{2,2}` lifts `zCells` and `w ∈ BrokenDGSpace hmesh p`. -/
def dgBilinearWkp (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (z : BrokenH1Fun hmesh)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) : ℝ :=
  let vol := ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
    (data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)
  let intTerm := ∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
    (- wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x -
      dgAvgK' data hmesh F w x * z.facetJump F.1 x +
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x * dgJmp' hmesh F w x)
    ∂μHE[d - 1]
  let dirTerm := ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
    (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
        dgValD' hmesh hpart F w x -
      dgFluxD' data hmesh hpart F w x * z.facetTrace ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
        dgValD' hmesh hpart F w x) ∂μHE[d - 1]
  vol + intTerm + dirTerm

theorem facetJump_def' {hmesh : IsConformingMesh Ω mesh σ Q}
    (u : BrokenH1Fun hmesh) (F : MeshSimplex[d] × Fin (d + 1)) (x : Euc[d]) :
    u.facetJump F x = by
      classical
      exact if hF : F ∈ interiorMeshFacets Ω mesh then
        u.facetTrace ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ F.2 x -
          u.facetTrace ⟨(hmesh.interiorPartner F).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
            (hmesh.interiorPartner F).2 x
      else if hFb : F ∈ boundaryMeshFacets Ω mesh then
        u.facetTrace ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩ F.2 x
      else 0 := rfl

theorem facetJump_brokenDGToBrokenH1_ae {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ}
    (v : BrokenDGSpace hmesh p) (F : {q // q ∈ orientedInteriorFacets hmesh}) :
    (brokenDGToBrokenH1 hmesh p v).facetJump F.1 =ᵐ[
      (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)]
      dgJmp' hmesh F v := by
  classical
  have hF := orientedInteriorFacets_subset hmesh F.2
  have hF' := (hmesh.interiorPartner_spec hF).1
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp hF').1⟩
  have h1 := facetTrace_brokenDGToBrokenH1_ae v T1 F.1.2
  have h2 := facetTrace_brokenDGToBrokenH1_ae v T2 (hmesh.interiorPartner F.1).2
  rw [← (hmesh.interiorPartner_spec hF).2.1] at h2
  filter_upwards [h1, h2] with x hx1 hx2
  rw [facetJump_def', dite_eq_left hF]; dsimp only [dgJmp']; rw [hx1, hx2]

theorem dgBilinearWkp_brokenDG (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (v w : BrokenDGSpace hmesh p) :
    dgBilinearWkp data hmesh hpart γ₀ p (brokenDGToBrokenH1 hmesh p v) (dgCellW2p v) w =
      dgBilinear data hmesh hpart γ₀ p v w := by
  rw [dgBilinear_def]; dsimp only [dgBilinearWkp]
  have hvol : (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) x *
            (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell T) x),
            w.cellGrad T x⟫)) = dgVolBilinear data hmesh p v w := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
    refine integral_congr_ae ?_
    filter_upwards [value_brokenDGToBrokenH1_ae v T, gradient_brokenDGToBrokenH1_ae v T]
      with x hxv hxg; rw [hxv, hxg]
  have hint : (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh (dgCellW2p v) F x * dgJmp' hmesh F w x -
          dgAvgK' data hmesh F w x * (brokenDGToBrokenH1 hmesh p v).facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (brokenDGToBrokenH1 hmesh p v).facetJump F.1 x * dgJmp' hmesh F w x) ∂μHE[d - 1]) =
      dgIntBilinear data hmesh γ₀ p v w := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hf1 := cellNormalFluxTrace_dgCellW2p_ae data v T1 F.1.2
    have hf2 := cellNormalFluxTrace_dgCellW2p_ae data v T2 (hmesh.interiorPartner F.1).2
    rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2
    refine integral_congr_ae ?_
    filter_upwards [hf1, hf2, facetJump_brokenDGToBrokenH1_ae v F] with x hfx1 hfx2 hjx
    have hn2 : simplexOutwardNormal T2.1 (hmesh.interiorPartner F.1).2 =
        - simplexOutwardNormal F.1.1 F.1.2 := (hmesh.interiorPartner_spec hF).2.2
    dsimp only [wkpAvgFlux]; rw [hfx1, hfx2, hn2, inner_neg_right, neg_neg, hjx]; rfl
  have hdir : (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
              (dgCellW2p v ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp
                (hpart.subset_dirichlet F.2)).1⟩) x * dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * (brokenDGToBrokenH1 hmesh p v).facetTrace
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (brokenDGToBrokenH1 hmesh p v).facetTrace ⟨F.1.1,
              (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F w x) ∂μHE[d - 1]) =
      dgDirBilinear data hmesh hpart γ₀ p v w := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    refine integral_congr_ae ?_
    filter_upwards [cellNormalFluxTrace_dgCellW2p_ae data v T1 F.1.2,
      facetTrace_brokenDGToBrokenH1_ae v T1 F.1.2] with x hfx htx; rw [hfx, htx]; rfl
  change _ + _ + _ = dgVolBilinear data hmesh p v w + dgIntBilinear data hmesh γ₀ p v w +
    dgDirBilinear data hmesh hpart γ₀ p v w
  rw [hvol, hint, hdir]

private lemma integrable_dgBilinearWkp_vol (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ} (z : BrokenH1Fun hmesh)
    (w : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (z.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x), w.cellGrad T x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
  have hcoe : (simplexOpen T.1 : Set Euc[d]) = interior T.1.closedInterior := coe_simplexOpen T.1
  have : IsFiniteMeasure (volume.restrict (interior T.1.closedInterior)) :=
    ⟨by rw [Measure.restrict_apply_univ, ← hcoe]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (z.cell T) x *
        (w.cellPoly T : Euc[d] → ℝ) x)) (volume.restrict (interior T.1.closedInterior)) := by
    rw [← hcoe]
    exact ((Lp.memLp _).integrable_mul (memLp_poly_simplexOpen T.1 (w.cellPoly T))).const_mul data.μ
  have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (z.cell T) x),
        w.cellGrad T x⟫) (volume.restrict (interior T.1.closedInterior)) := by
    rw [← hcoe]
    have hKgrad_coe := lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (z.cell T))
    have hwg : MemLp (w.cellGrad T) 2 (volume.restrict (simplexOpen T.1)) :=
      memLp_polyGrad_simplexOpen T.1 (w.cellPoly T)
    refine (L2.integrable_inner (lpCompCLM (data.cellK T.1) (TauCeti.W1p.gradient (z.cell T)))
      (hwg.toLp (w.cellGrad T))).congr ?_
    filter_upwards [hKgrad_coe, hwg.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2]
  exact h1.add h2

private lemma integrable_dgBilinearWkp_int (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (γ₀ : ℝ) {p : ℕ} (z : BrokenH1Fun hmesh)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) (F : {q // q ∈ orientedInteriorFacets hmesh}) :
    Integrable (fun x ↦ - wkpAvgFlux data hmesh zCells F x * dgJmp' hmesh F w x -
        dgAvgK' data hmesh F w x * z.facetJump F.1 x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetJump F.1 x * dgJmp' hmesh F w x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := by
  have hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  have hf1 := cellNormalFluxTrace_memLp (data.cellK T1.1) F.1.1 F.1.2 (zCells T1)
  have hf2 := cellNormalFluxTrace_memLp (data.cellK T2.1) (hmesh.interiorPartner F.1).1
    (hmesh.interiorPartner F.1).2 (zCells T2)
  rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2
  have havg : MemLp (wkpAvgFlux data hmesh zCells F) 2
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (hf1.const_mul _).add (hf2.neg.const_mul _)
  have hcw : Continuous (dgAvgK' data hmesh F w) :=
    (continuous_const.mul (((data.cellK _).continuous.comp (dg_grad_cont w _)).inner
      continuous_const)).add (continuous_const.mul (((data.cellK _).continuous.comp
      (dg_grad_cont w _)).inner continuous_const))
  have hjw : Continuous (dgJmp' hmesh F w) := (dg_poly_cont w _).sub (dg_poly_cont w _)
  have h1 := havg.neg.integrable_mul (memLp_face_continuous hjw)
  have h2 := (memLp_face_continuous hcw).integrable_mul (z.memLp_facetJump F.1)
  have h3 := ((z.memLp_facetJump F.1).const_mul
    (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1))).integrable_mul (memLp_face_continuous hjw)
  exact ((h1.sub h2).add h3).congr (.of_forall fun x ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply])

private lemma integrable_dgBilinearWkp_dir (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (z : BrokenH1Fun hmesh)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) (F : {q // q ∈ Γ_D}) :
    Integrable (fun x ↦
      - cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (zCells ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
          dgValD' hmesh hpart F w x -
        dgFluxD' data hmesh hpart F w x * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z.facetTrace ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
          dgValD' hmesh hpart F w x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := by
  let T1 : {S // S ∈ mesh} :=
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
  have hf := cellNormalFluxTrace_memLp (data.cellK T1.1) F.1.1 F.1.2 (zCells T1)
  have hcw : Continuous (dgFluxD' data hmesh hpart F w) :=
    ((data.cellK _).continuous.comp (dg_grad_cont w _)).inner continuous_const
  have hvw : Continuous (dgValD' hmesh hpart F w) := dg_poly_cont w _
  have h1 := hf.neg.integrable_mul (memLp_face_continuous hvw)
  have h2 := (memLp_face_continuous hcw).integrable_mul (z.memLp_facetTrace T1 F.1.2)
  have h3 := ((z.memLp_facetTrace T1 F.1.2).const_mul
    (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1))).integrable_mul (memLp_face_continuous hvw)
  exact ((h1.sub h2).add h3).congr (.of_forall fun x ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply])

theorem dgBilinearWkp_sub (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (z₁ z₂ : BrokenH1Fun hmesh)
    (z₁Cells z₂Cells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (w : BrokenDGSpace hmesh p) :
    dgBilinearWkp data hmesh hpart γ₀ p (z₁ - z₂) (fun T ↦ z₁Cells T - z₂Cells T) w =
      dgBilinearWkp data hmesh hpart γ₀ p z₁ z₁Cells w -
        dgBilinearWkp data hmesh hpart γ₀ p z₂ z₂Cells w := by
  classical
  dsimp only [dgBilinearWkp]
  have hvol : (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((z₁ - z₂).cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((z₁ - z₂).cell T) x), w.cellGrad T x⟫)) =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z₁.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₁.cell T) x), w.cellGrad T x⟫)) -
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value (z₂.cell T) x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (z₂.cell T) x), w.cellGrad T x⟫)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← integral_sub (integrable_dgBilinearWkp_vol data hmesh z₁ w T)
      (integrable_dgBilinearWkp_vol data hmesh z₂ w T)]
    refine integral_congr_ae ?_
    have hcell_sub : (z₁ - z₂).cell T = z₁.cell T - z₂.cell T := rfl
    have hg_ae : (TauCeti.W1p.gradient (z₁.cell T - z₂.cell T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] fun x ↦
          TauCeti.W1p.gradient (z₁.cell T) x - TauCeti.W1p.gradient (z₂.cell T) x := by
      rw [← coe_simplexOpen T.1, TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    have hv_ae : (TauCeti.W1p.value (z₁.cell T - z₂.cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T.1.closedInterior)] fun x ↦
          TauCeti.W1p.value (z₁.cell T) x - TauCeti.W1p.value (z₂.cell T) x := by
      rw [← coe_simplexOpen T.1]; exact TauCeti.W1p.value_sub_ae _ _
    rw [hcell_sub]; filter_upwards [hv_ae, hg_ae] with x hxv hxg
    rw [hxv, hxg, map_sub, inner_sub_left]; ring
  have htrace_sub : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)),
      (z₁ - z₂).facetTrace T i =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)]
        fun x ↦ z₁.facetTrace T i x - z₂.facetTrace T i x := fun T i ↦ by
    have hneg : (-z₂).facetTrace T i =ᵐ[
        (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)]
        fun x ↦ -z₂.facetTrace T i x := by
      have hsm := BrokenH1Fun.facetTrace_smul_ae (-1 : ℝ) z₂ T i
      rw [neg_one_smul] at hsm; filter_upwards [hsm] with x hx; rw [hx]; ring
    have hadd := BrokenH1Fun.facetTrace_add_ae z₁ (-z₂) T i
    rw [← sub_eq_add_neg z₁ z₂] at hadd
    filter_upwards [hadd, hneg] with x ha hn; rw [ha, hn]; ring
  have hint : (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh (fun T ↦ z₁Cells T - z₂Cells T) F x * dgJmp' hmesh F w x -
          dgAvgK' data hmesh F w x * (z₁ - z₂).facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (z₁ - z₂).facetJump F.1 x * dgJmp' hmesh F w x) ∂μHE[d - 1]) =
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh z₁Cells F x * dgJmp' hmesh F w x -
          dgAvgK' data hmesh F w x * z₁.facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            z₁.facetJump F.1 x * dgJmp' hmesh F w x) ∂μHE[d - 1]) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh z₂Cells F x * dgJmp' hmesh F w x -
          dgAvgK' data hmesh F w x * z₂.facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            z₂.facetJump F.1 x * dgJmp' hmesh F w x) ∂μHE[d - 1]) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_sub (integrable_dgBilinearWkp_int data hmesh γ₀ z₁ z₁Cells w F)
      (integrable_dgBilinearWkp_int data hmesh γ₀ z₂ z₂Cells w F)]
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hf1 := cellNormalFluxTrace_sub_ae (data.cellK T1.1) F.1.1 F.1.2 (z₁Cells T1) (z₂Cells T1)
    have hf2 := cellNormalFluxTrace_sub_ae (data.cellK T2.1) (hmesh.interiorPartner F.1).1
      (hmesh.interiorPartner F.1).2 (z₁Cells T2) (z₂Cells T2)
    have ht1 := htrace_sub T1 F.1.2; have ht2 := htrace_sub T2 (hmesh.interiorPartner F.1).2
    rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2 ht2
    refine integral_congr_ae ?_
    filter_upwards [hf1, hf2, ht1, ht2] with x hfx1 hfx2 htx1 htx2
    dsimp only [Pi.sub_apply, wkpAvgFlux]
    simp_rw [facetJump_def', dite_eq_left hF, weightedAvg_def]; rw [hfx1, hfx2, htx1, htx2]; ring
  have hdir : (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
              (z₁Cells ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ -
                z₂Cells ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩)
              x * dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * (z₁ - z₂).facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * (z₁ - z₂).facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F w x) ∂μHE[d - 1]) =
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
              (z₁Cells ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩)
              x * dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * z₁.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z₁.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F w x) ∂μHE[d - 1]) -
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2
              (z₂Cells ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩)
              x * dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * z₂.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * z₂.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F w x) ∂μHE[d - 1]) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← integral_sub (integrable_dgBilinearWkp_dir data hmesh hpart γ₀ z₁ z₁Cells w F)
      (integrable_dgBilinearWkp_dir data hmesh hpart γ₀ z₂ z₂Cells w F)]
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    refine integral_congr_ae ?_
    filter_upwards [cellNormalFluxTrace_sub_ae (data.cellK T1.1) F.1.1 F.1.2 (z₁Cells T1)
      (z₂Cells T1), htrace_sub T1 F.1.2] with x hfx htx
    rw [hfx, htx]; ring
  rw [hvol, hint, hdir]; ring

private lemma sum_cellFacets_split (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (g : MeshSimplex[d] × Fin (d + 1) → ℝ) :
    (∑ T ∈ mesh, ∑ i : Fin (d + 1), g (T, i)) =
      (∑ F ∈ orientedInteriorFacets hmesh, (g F + g (hmesh.interiorPartner F))) +
        (∑ F ∈ Γ_D, g F) + ∑ F ∈ Γ_N, g F := by
  classical
  have hprod : (∑ T ∈ mesh, ∑ i : Fin (d + 1), g (T, i)) =
      ∑ p ∈ mesh ×ˢ (Finset.univ : Finset (Fin (d + 1))), g p := by rw [Finset.sum_product]
  have hunion_b : Γ_D ∪ Γ_N = boundaryMeshFacets Ω mesh := by
    ext p; simp only [Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun hp ↦ hpart.subset_dirichlet hp) (fun hp ↦ hpart.subset_neumann hp),
      hpart.mem_or_mem⟩
  have hunion_all : interiorMeshFacets Ω mesh ∪ (Γ_D ∪ Γ_N) =
      mesh ×ˢ (Finset.univ : Finset (Fin (d + 1))) := by
    rw [hunion_b]; ext ⟨T, i⟩
    simp only [Finset.mem_union, mem_interiorMeshFacets_iff, mem_boundaryMeshFacets_iff,
      Finset.mem_product, Finset.mem_univ, and_true]; tauto
  have hdisj_ib : Disjoint (interiorMeshFacets Ω mesh) (Γ_D ∪ Γ_N) := by
    rw [hunion_b]; exact (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh).symm
  rw [hprod, ← hunion_all, Finset.sum_union hdisj_ib, Finset.sum_union hpart.disjoint,
    sum_orientedInteriorFacets_add_partner hmesh g]
  ring

/-- Consistency of `dgBilinearWkp`: any `H^2(\mathcal{T}_h)` weak solution `u` satisfies
`dgBilinearWkp data hmesh hpart γ₀ p (w1pToBrokenH1 hmesh u) uCells w =
  dgLinearForm data hmesh hpart γ₀ p w`
for every `w ∈ BrokenDGSpace hmesh p`. -/
theorem dgBilinearWkp_weakSolution_eq_dgLinearForm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    (w : BrokenDGSpace hmesh p) :
    dgBilinearWkp data hmesh hpart γ₀ p (w1pToBrokenH1 hmesh u) uCells w =
      dgLinearForm data hmesh hpart γ₀ p w := by
  classical
  let fInt : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then ∫ x in simplexFace F.1 F.2, (w.cellPoly ⟨F.1, hT⟩ : Euc[d] → ℝ) x *
      cellNormalFluxTrace (data.cellK F.1) F.1 F.2 (uCells ⟨F.1, hT⟩) x ∂μHE[d - 1] else 0
  have hcell_ibp : ∀ T : {S // S ∈ mesh},
      ∫ x in interior T.1.closedInterior,
          (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
              (w.cellPoly T : Euc[d] → ℝ) x) +
            ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
              w.cellGrad T x⟫) =
        (∫ x in T.1.closedInterior, data.f x * (w.cellPoly T : Euc[d] → ℝ) x) +
          ∑ i : Fin (d + 1), fInt (T.1, i) := fun T ↦ by
    have hχ_cd : ContDiff ℝ 1 (w.cellPoly T : Euc[d] → ℝ) :=
      ((analyticOnNhd_of_mem_polyFunSubmodule (w.cellPoly T).2).contDiff.of_le le_top)
    have hibp := setIntegral_cell_inner_K_grad_contDiff (data.cellK T.1) (data.kSymm T.1 T.2)
      T.1 (uCells T) hχ_cd
    have hlo := lowerOrder_uCells_eq_cell hmesh u (uCells T) (huCells T)
    have hpde := ae_eq_cellWeakDivKGrad_of_isWeakSolution data hmesh hpart hu uCells huCells T
    have hμu_T : MemLp (fun x ↦ data.μ * TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x) 2
        (volume.restrict (simplexOpen T.1)) := (Lp.memLp _).const_mul data.μ
    have hdiv_T := cellWeakDivKGrad_memLp (data.cellK T.1) T.1 (uCells T)
    have hw_T := memLp_poly_simplexOpen T.1 (w.cellPoly T)
    have hint_pde : ∫ x in (simplexOpen T.1 : Set Euc[d]),
          (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
              (w.cellPoly T : Euc[d] → ℝ) x) -
            (w.cellPoly T : Euc[d] → ℝ) x * cellWeakDivKGrad (data.cellK T.1) T.1 (uCells T) x) =
        ∫ x in T.1.closedInterior, data.f x * (w.cellPoly T : Euc[d] → ℝ) x := by
      rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1), ← coe_simplexOpen T.1]
      refine integral_congr_ae ?_
      have hv_ae : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (simplexOpen T.1)] TauCeti.W1p.value u := by
        rw [w1pToBrokenH1_cell]
        exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
      filter_upwards [hpde, (huCells T).trans hv_ae.symm] with x hpx hux; rw [← hux, ← hpx]; ring
    have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
          (w.cellPoly T : Euc[d] → ℝ) x)) (volume.restrict (simplexOpen T.1)) :=
      (hμu_T.integrable_mul hw_T).congr (.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; ring)
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient
          ((w1pToBrokenH1 hmesh u).cell T) x), w.cellGrad T x⟫)
        (volume.restrict (simplexOpen T.1)) := by
      have hwg : MemLp (w.cellGrad T) 2 (volume.restrict (simplexOpen T.1)) :=
        memLp_polyGrad_simplexOpen T.1 (w.cellPoly T)
      refine (L2.integrable_inner (lpCompCLM (data.cellK T.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T)))
        (hwg.toLp (w.cellGrad T))).congr ?_
      filter_upwards [lpCompCLM_coeFn (data.cellK T.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T)), hwg.coeFn_toLp]
        with x hx1 hx2; rw [hx1, hx2]
    have h3 : Integrable (fun x ↦ (w.cellPoly T : Euc[d] → ℝ) x *
          cellWeakDivKGrad (data.cellK T.1) T.1 (uCells T) x)
        (volume.restrict (simplexOpen T.1)) := hw_T.integrable_mul hdiv_T
    have hibp' : ∫ x in (simplexOpen T.1 : Set Euc[d]),
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            w.cellGrad T x⟫ = (∑ i : Fin (d + 1), fInt (T.1, i)) -
        ∫ x in (simplexOpen T.1 : Set Euc[d]), (w.cellPoly T : Euc[d] → ℝ) x *
          cellWeakDivKGrad (data.cellK T.1) T.1 (uCells T) x := by
      rw [hlo] at hibp
      have hsub := integral_add h2 h3
      have hgrad_eq : ∀ x, ⟪data.cellK T.1 (TauCeti.W1p.gradient
            ((w1pToBrokenH1 hmesh u).cell T) x), gradient (w.cellPoly T : Euc[d] → ℝ) x⟫ =
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            w.cellGrad T x⟫ := fun _ ↦ rfl
      have hface_eq : (∑ i : Fin (d + 1), fInt (T.1, i)) = ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (w.cellPoly T : Euc[d] → ℝ) x *
            cellNormalFluxTrace (data.cellK T.1) T.1 i (uCells T) x ∂μHE[d - 1] :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [fInt]; rw [dite_eq_left T.2]
      simp_rw [hgrad_eq] at hibp; change _ = _ at hsub; rw [hface_eq]; linarith
    rw [← coe_simplexOpen T.1, integral_add h1 h2, hibp', ← hint_pde, integral_sub h1 h3]; ring
  have hvol_sum : (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
            (w.cellPoly T : Euc[d] → ℝ) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
            w.cellGrad T x⟫)) =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, data.f x * (w.cellPoly T : Euc[d] → ℝ) x) +
        ((∑ F ∈ orientedInteriorFacets hmesh, (fInt F + fInt (hmesh.interiorPartner F))) +
          (∑ F ∈ Γ_D, fInt F) + ∑ F ∈ Γ_N, fInt F) := by
    simp_rw [hcell_ibp, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_attach mesh fun T ↦ ∑ i : Fin (d + 1), fInt (T, i)]
    have hsp := sum_cellFacets_split hmesh hpart fInt
    simp only [Finset.sum_add_distrib] at hsp; exact hsp
  dsimp only [dgBilinearWkp]; rw [dgLinearForm_def, hvol_sum]
  have hint_cancel :
      (∑ F ∈ orientedInteriorFacets hmesh, (fInt F + fInt (hmesh.interiorPartner F))) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- wkpAvgFlux data hmesh uCells F x * dgJmp' hmesh F w x -
          dgAvgK' data hmesh F w x * (w1pToBrokenH1 hmesh u).facetJump F.1 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (w1pToBrokenH1 hmesh u).facetJump F.1 x * dgJmp' hmesh F w x) ∂μHE[d - 1]) = 0 := by
    rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
      fInt F + fInt (hmesh.interiorPartner F), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hfi1 : fInt F.1 = ∫ x in simplexFace F.1.1 F.1.2, (w.cellPoly T1 : Euc[d] → ℝ) x *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (uCells T1) x ∂μHE[d - 1] := by
      dsimp only [fInt]; exact dite_eq_left T1.2
    have hfi2 : fInt (hmesh.interiorPartner F.1) = ∫ x in simplexFace F.1.1 F.1.2,
        (w.cellPoly T2 : Euc[d] → ℝ) x * cellNormalFluxTrace (data.cellK T2.1)
          (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (uCells T2) x
          ∂μHE[d - 1] := by
      dsimp only [fInt]; rw [dite_eq_left T2.2, ← (hmesh.interiorPartner_spec hF).2.1]
    rw [hfi1, hfi2]
    have hfl_eq := interior_flux_jump_ae_eq_zero_of_isWeakSolution data hmesh hpart hu uCells
      huCells hF
    have hjmp_eq := facetJump_w1pToBrokenH1_interior_ae hmesh u hF
    have hf1_m := cellNormalFluxTrace_memLp (data.cellK T1.1) F.1.1 F.1.2 (uCells T1)
    have hf2_m := cellNormalFluxTrace_memLp (data.cellK T2.1) (hmesh.interiorPartner F.1).1
      (hmesh.interiorPartner F.1).2 (uCells T2)
    rw [← (hmesh.interiorPartner_spec hF).2.1] at hf2_m
    have hi1 : Integrable (fun x ↦ (w.cellPoly T1 : Euc[d] → ℝ) x *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (uCells T1) x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ((memLp_face_continuous (dg_poly_cont w T1)).integrable_mul hf1_m).congr
        (.of_forall fun _ ↦ rfl)
    have hi2 : Integrable (fun x ↦ (w.cellPoly T2 : Euc[d] → ℝ) x *
        cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
          (hmesh.interiorPartner F.1).2 (uCells T2) x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ((memLp_face_continuous (dg_poly_cont w T2)).integrable_mul hf2_m).congr
        (.of_forall fun _ ↦ rfl)
    have hi12 : Integrable (fun x ↦ (w.cellPoly T1 : Euc[d] → ℝ) x *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (uCells T1) x +
        (w.cellPoly T2 : Euc[d] → ℝ) x * cellNormalFluxTrace (data.cellK T2.1)
          (hmesh.interiorPartner F.1).1 (hmesh.interiorPartner F.1).2 (uCells T2) x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := hi1.add hi2
    have hi3 := integrable_dgBilinearWkp_int data hmesh γ₀ (w1pToBrokenH1 hmesh u) uCells w F
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hfl_eq, hjmp_eq] with x hxfl hxj
    dsimp only [Pi.add_apply, Pi.zero_apply] at hxfl hxj ⊢
    have hfl' : cellNormalFluxTrace (data.cellK T2.1) (hmesh.interiorPartner F.1).1
        (hmesh.interiorPartner F.1).2 (uCells T2) x =
        - cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (uCells T1) x := by linarith
    have havg : wkpAvgFlux data hmesh uCells F x =
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (uCells T1) x := by
      dsimp only [wkpAvgFlux]
      rw [hfl', neg_neg, weightedAvg_const
        (add_pos (data.deltaPlus_pos T1.2) (data.deltaMinus_pos hmesh hF)).ne']
    rw [havg, hfl', hxj]; simp only [dgJmp']; ring
  have hneu_eq : (∑ F ∈ Γ_N, fInt F) = ∑ F ∈ Γ_N.attach, ∫ x in simplexFace F.1.1 F.1.2,
        data.gN x * (w.cellPoly ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ : Euc[d] → ℝ) x
          ∂μHE[d - 1] := by
    rw [← Finset.sum_attach Γ_N fInt]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    dsimp only [fInt]
    rw [dite_eq_left (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1]
    refine integral_congr_ae ?_
    filter_upwards [neumann_flux_ae_eq_of_isWeakSolution data hmesh hface hpart hu
      uCells huCells F.2] with x hx
    rw [hx]; ring
  have hdir_eq : (∑ F ∈ Γ_D, fInt F) +
      (∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- cellNormalFluxTrace (data.cellK F.1.1) F.1.1 F.1.2 (uCells ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩) x *
            dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * (w1pToBrokenH1 hmesh u).facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (w1pToBrokenH1 hmesh u).facetTrace ⟨F.1.1,
              (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩ F.1.2 x *
            dgValD' hmesh hpart F w x) ∂μHE[d - 1]) =
      ∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (- ⟪data.cellK T1.1 (w.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * (w.cellPoly T1 : Euc[d] → ℝ) x) *
          data.gD x ∂μHE[d - 1] := by
    rw [← Finset.sum_attach Γ_D fInt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
    dsimp only [fInt]; rw [dite_eq_left T1.2]
    have hi1 : Integrable (fun x ↦ (w.cellPoly T1 : Euc[d] → ℝ) x *
        cellNormalFluxTrace (data.cellK T1.1) F.1.1 F.1.2 (uCells T1) x)
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ((memLp_face_continuous (dg_poly_cont w T1)).integrable_mul
        (cellNormalFluxTrace_memLp (data.cellK T1.1) F.1.1 F.1.2 (uCells T1))).congr
        (.of_forall fun _ ↦ rfl)
    have hi2 := integrable_dgBilinearWkp_dir data hmesh hpart γ₀ (w1pToBrokenH1 hmesh u) uCells w F
    rw [← integral_add hi1 hi2]; refine integral_congr_ae ?_
    filter_upwards [hu.1 F] with x hgx
    have hgx' : (w1pToBrokenH1 hmesh u).facetTrace T1 F.1.2 x = data.gD x := hgx
    dsimp only [Pi.add_apply, dgValD', dgFluxD']; rw [hgx']; ring
  have hring : ∀ (A B C D E G H I : ℝ), B + E = 0 → D = H → C + G = I →
      (A + (B + C + D)) + E + G = A + H + I := fun _ _ _ _ _ _ _ _ h1 h2 h3 ↦ by linarith
  exact hring _ _ _ _ _ _ _ _ hint_cancel hneu_eq hdir_eq

/-- **Galerkin orthogonality** for the unconstrained weighted SIPG prediction step:
`dgBilinearWkp data hmesh hpart γ₀ p (u - ubar) (uCells - dgCellW2p ubar) w = 0`
for every `w ∈ BrokenDGSpace hmesh p`. -/
theorem galerkin_orthogonality_wkp (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    {ubar : BrokenDGSpace hmesh p} (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (w : BrokenDGSpace hmesh p) :
    dgBilinearWkp data hmesh hpart γ₀ p (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)
      (fun T ↦ uCells T - dgCellW2p ubar T) w = 0 := by
  rw [dgBilinearWkp_sub, dgBilinearWkp_weakSolution_eq_dgLinearForm data hmesh hface hpart γ₀ hu
      uCells huCells w,
    dgBilinearWkp_brokenDG, hubar w, sub_self]

end ExtendedBilinearAndGalerkin

end Papers.arxiv_2611_13588
