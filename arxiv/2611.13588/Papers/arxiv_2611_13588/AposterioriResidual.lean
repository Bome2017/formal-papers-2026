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

public import Papers.arxiv_2611_13588.AposterioriTestBounds
public import Papers.arxiv_2611_13588.AprioriNorm
public import Papers.arxiv_2611_13588.WeakSolutionCellIBP

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# A Posteriori Reliability of the Prediction Step

Establishes the cellwise integration-by-parts formula for `BrokenDGSpace`, the residual
representation `contRhs_sub_brokenContBilinear_eq` (Eq. (4.8)), the continuous dual residual
bound `abs_contRhs_sub_brokenContBilinear_le` (Eq. (4.11)), and the `K`-robust prediction
reliability estimate `lemma_reliability_sta_reliability` (Eq. (4.1)), under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Cellwise Integration by Parts for `BrokenDGSpace` -/

private lemma integral_finset_sum_local {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
          Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert b t' hb iht =>
          intro ht; simp only [Finset.sum_insert hb]
          exact (ht b (Finset.mem_insert_self _ _)).add
            (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      exact this s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self _ _)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section CellwiseBrokenDGIBP

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
theorem cellDivKGrad_cont (K : Euc[d] →L[ℝ] Euc[d])
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) : Continuous (BrokenDGSpace.cellDivKGrad K v T) := by
  change Continuous fun x ↦ ∑ l : Fin d, (gradient (fun y ↦ (K (v.cellGrad T y)).ofLp l) x).ofLp l
  suffices hterm : ∀ l : Fin d, Continuous fun x ↦
      (gradient (fun y ↦ (K (v.cellGrad T y)).ofLp l) x).ofLp l by
    have hrec : ∀ s : Finset (Fin d), Continuous fun x ↦
        ∑ l ∈ s, (gradient (fun y ↦ (K (v.cellGrad T y)).ofLp l) x).ofLp l := by
      intro s
      refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
      convert (hterm a).add ih using 1
      ext x; exact Finset.sum_insert ha
    exact hrec Finset.univ
  intro l
  have hcomp : (fun y ↦ (K (v.cellGrad T y)).ofLp l) ∈ Module.polyFunSubmodule Euc[d] p := by
    have hsum : (fun y ↦ (K (v.cellGrad T y)).ofLp l) =
        ∑ m : Fin d, (K (EuclideanSpace.single m 1)).ofLp l •
          (fun y ↦ (v.cellGrad T y).ofLp m) := by
      ext y
      have hv : v.cellGrad T y = ∑ m : Fin d, (v.cellGrad T y).ofLp m •
          EuclideanSpace.single m (1 : ℝ) := by
        refine PiLp.ext fun i ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
          PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      conv_lhs => rw [hv, map_sum]
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
        Pi.smul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hsum]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
    exact gradComp_mem_polyFunSubmodule (v.cellPoly T) m
  have hcont := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hcomp).2
  exact (EuclideanSpace.proj l).continuous.comp
    ((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp hcont)

/-- On every simplex `T`, `cellWeakDivKGrad` of `dgCellW2p v T` coincides `volume`-a.e. with the
polynomial divergence `BrokenDGSpace.cellDivKGrad`. -/
theorem cellWeakDivKGrad_dgCellW2p_ae (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) =ᵐ[
      volume.restrict (simplexOpen T.1 : Set Euc[d])]
      BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T := by
  have : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have hmem_weak := cellWeakDivKGrad_memLp (data.cellK T.1) T.1 (dgCellW2p v T)
  have hmem_poly : MemLp (BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T) 2
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    (memLp_closedInterior_continuous (cellDivKGrad_cont (data.cellK T.1) v T)).mono_measure
      (Measure.restrict_mono ((coe_simplexOpen T.1).symm ▸ interior_subset) le_rfl)
  have hdiff_loc : LocallyIntegrableOn
      (fun x ↦ cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x -
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x)
      (simplexOpen T.1 : Set Euc[d]) volume :=
    IntegrableOn.locallyIntegrableOn ((hmem_weak.sub hmem_poly).integrable one_le_two)
  suffices hzero : (fun x ↦ cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x -
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) =ᵐ[
      volume.restrict (simplexOpen T.1 : Set Euc[d])] 0 by
    filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
  refine (ae_restrict_iff' (simplexOpen T.1).isOpen.measurableSet).mpr
    ((simplexOpen T.1).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc
      fun ψ hψ_cd hψ_comp hψ_sub ↦ ?_)
  have hψ_mem : MemLp ψ 2 (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
    obtain ⟨M, hM⟩ := hψ_comp.exists_bound_of_continuous hψ_cd.continuous
    exact MemLp.of_bound hψ_cd.continuous.aestronglyMeasurable M (.of_forall hM)
  have h1 : Integrable (fun x ↦ ψ x * cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) := hψ_mem.integrable_mul hmem_weak
  have h2 : Integrable (fun x ↦ ψ x * BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) := hψ_mem.integrable_mul hmem_poly
  have hsub_eq : ∫ x in (simplexOpen T.1 : Set Euc[d]),
        ψ x • (cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) =
      (∫ x in (simplexOpen T.1 : Set Euc[d]),
          ψ x * cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x) -
        ∫ x in (simplexOpen T.1 : Set Euc[d]),
          ψ x * BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x := by
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [smul_eq_mul]; ring
  have hset_eq : ∫ x, ψ x • (cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x -
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) =
      ∫ x in (simplexOpen T.1 : Set Euc[d]),
        ψ x • (cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x -
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψ_sub h)), zero_smul]).symm
  rw [hset_eq, hsub_eq]
  have hibp_weak := setIntegral_cell_inner_K_grad_contDiff (data.cellK T.1)
    (data.kSymm T.1 T.2) T.1 (dgCellW2p v T) (hψ_cd.of_le (by simp))
  have hψ_bnd : ∀ i : Fin (d + 1), ∀ x ∈ simplexFace T.1 i, ψ x = 0 := fun i x hx ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hts
    have hx_open := hψ_sub hts
    rw [coe_simplexOpen T.1] at hx_open
    exact (TauCeti.mem_openPolyhedron_iff.mp
      ((interior_closedInterior_eq_openPolyhedron T.1).symm ▸ hx_open) i).ne
      ((TauCeti.mem_polyhedronFacet_iff.mp (simplexFace_eq_polyhedronFacet T.1 i ▸ hx)).2)
  have hibp_weak0 : ∫ x in (simplexOpen T.1 : Set Euc[d]),
        (⟪data.cellK T.1 (v.cellGrad T x), gradient ψ x⟫ +
          ψ x * cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x) = 0 := by
    have hgrad_lo : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (dgCellW2p v T) :
          TauCeti.W1p volume (simplexOpen T.1) 2) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (simplexOpen T.1 : Set Euc[d])] v.cellGrad T := by
      rw [lowerOrder_dgCellW2p v T]; exact gradient_brokenDGToBrokenH1_ae v T
    have hlhs : ∫ x in (simplexOpen T.1 : Set Euc[d]),
          (⟪data.cellK T.1 (v.cellGrad T x), gradient ψ x⟫ +
            ψ x * cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x) =
        ∫ x in (simplexOpen T.1 : Set Euc[d]),
          (⟪data.cellK T.1 (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (dgCellW2p v T) :
              TauCeti.W1p volume (simplexOpen T.1) 2) x), gradient ψ x⟫ +
            ψ x * cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x) :=
      integral_congr_ae (by filter_upwards [hgrad_lo] with x hx; rw [hx])
    rw [hlhs, hibp_weak]
    refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hψ_bnd i x hx, zero_mul]
  have hpoly_c1 : ∀ l : Fin d, ContDiff ℝ 1 (fun y ↦ (data.cellK T.1 (v.cellGrad T y)).ofLp l) :=
    fun l ↦ by
      have hcd : ContDiff ℝ ∞ (v.cellPoly T : Euc[d] → ℝ) :=
        (analyticOnNhd_of_mem_polyFunSubmodule (v.cellPoly T).2).contDiff
      have hf : ContDiff ℝ 1 (v.cellGrad T) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.contDiff.comp
          (hcd.fderiv_right (m := 1) (by simp))
      exact ((EuclideanSpace.proj l).contDiff.comp ((data.cellK T.1).contDiff.comp hf))
  have hibp_poly0 : ∫ x in (simplexOpen T.1 : Set Euc[d]),
        (⟪data.cellK T.1 (v.cellGrad T x), gradient ψ x⟫ +
          ψ x * BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x) = 0 := by
    rw [coe_simplexOpen T.1, setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)]
    let F : Fin d → Euc[d] → ℝ := fun l x ↦
      ψ x * (data.cellK T.1 (v.cellGrad T x)).ofLp l
    have hdiv_sum : ∀ x, ⟪data.cellK T.1 (v.cellGrad T x), gradient ψ x⟫ +
          ψ x * BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x =
        ∑ l : Fin d, fderiv ℝ (F l) x (EuclideanSpace.single l 1) := fun x ↦ by
      have hgrad_coord : ∀ (g : Euc[d] → ℝ) (l : Fin d),
          fderiv ℝ g x (EuclideanSpace.single l 1) = (gradient g x).ofLp l := fun g l ↦ by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
      have hinner : ⟪data.cellK T.1 (v.cellGrad T x), gradient ψ x⟫ =
          ∑ l : Fin d, (data.cellK T.1 (v.cellGrad T x)).ofLp l *
            fderiv ℝ ψ x (EuclideanSpace.single l 1) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hgrad_coord ψ l, mul_comm]
      have hdiv : BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x =
          ∑ l : Fin d, fderiv ℝ (fun y ↦ (data.cellK T.1 (v.cellGrad T y)).ofLp l) x
            (EuclideanSpace.single l 1) := by
        change ∑ l : Fin d,
            (gradient (fun y ↦ (data.cellK T.1 (v.cellGrad T y)).ofLp l) x).ofLp l = _
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact (hgrad_coord (fun y ↦ (data.cellK T.1 (v.cellGrad T y)).ofLp l) l).symm
      rw [hinner, hdiv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hdψ := ((hψ_cd.of_le (by simp) : ContDiff ℝ 1 ψ).differentiable
        one_ne_zero x).hasFDerivAt
      have hdg := ((hpoly_c1 l).differentiable one_ne_zero x).hasFDerivAt
      have hfd := (hdψ.fun_mul hdg).fderiv
      dsimp only [F]; rw [hfd]; simp [smul_eq_mul]; ring
    simp_rw [hdiv_sum]
    rw [integral_finset_sum_local Finset.univ fun l _ ↦ ?_]
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [setIntegral_simplex_closedInterior_fderiv_apply T.1
        ((hψ_cd.of_le (by simp) : ContDiff ℝ 1 ψ).mul (hpoly_c1 l))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by simp [hψ_bnd i x hx]), mul_zero]
    · have hc : Continuous (fun x ↦ fderiv ℝ (F l) x (EuclideanSpace.single l 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).continuous.comp
          (((hψ_cd.of_le (by simp) : ContDiff ℝ 1 ψ).mul (hpoly_c1 l)).continuous_fderiv
            one_ne_zero)
      exact integrableOn_closedInterior_continuous hc
  have h1' : Integrable (fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), gradient ψ x⟫)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
    have hgrad_c : Continuous (gradient ψ) :=
      (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
        ((hψ_cd.of_le (by simp) : ContDiff ℝ 1 ψ).continuous_fderiv one_ne_zero)
    exact (integrableOn_closedInterior_continuous (((data.cellK T.1).continuous.comp
      (dg_grad_cont v T)).inner hgrad_c)).mono_set
      ((coe_simplexOpen T.1).symm ▸ interior_subset)
  rw [integral_add h1' h1] at hibp_weak0
  rw [integral_add h1' h2] at hibp_poly0
  linarith

/-- Cellwise integration by parts for any `v ∈ BrokenDGSpace hmesh p` against any
`φ ∈ W^{1,2}(simplexOpen T.1)`. -/
theorem setIntegral_cell_inner_K_grad_brokenDG (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (φ : TauCeti.W1p volume (simplexOpen T.1) 2) :
    ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (v.cellGrad T x), TauCeti.W1p.gradient φ x⟫ =
      -(∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * TauCeti.W1p.value φ x) +
        ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
            TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i φ x ∂μHE[d - 1] := by
  have hibp := setIntegral_cell_inner_K_grad_eq (data.cellK T.1) (data.kSymm T.1 T.2)
    T.1 (dgCellW2p v T) φ
  have hgrad_lo : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (dgCellW2p v T) :
        TauCeti.W1p volume (simplexOpen T.1) 2) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (simplexOpen T.1 : Set Euc[d])] v.cellGrad T := by
    rw [lowerOrder_dgCellW2p v T]; exact gradient_brokenDGToBrokenH1_ae v T
  have hdiv_ae := cellWeakDivKGrad_dgCellW2p_ae data v T
  have hlhs_eq : ∫ x in (simplexOpen T.1 : Set Euc[d]),
        (⟪data.cellK T.1 (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (dgCellW2p v T) :
            TauCeti.W1p volume (simplexOpen T.1) 2) x), TauCeti.W1p.gradient φ x⟫ +
          TauCeti.W1p.value φ x * cellWeakDivKGrad (data.cellK T.1) T.1 (dgCellW2p v T) x) =
      ∫ x in (simplexOpen T.1 : Set Euc[d]),
        (⟪data.cellK T.1 (v.cellGrad T x), TauCeti.W1p.gradient φ x⟫ +
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * TauCeti.W1p.value φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_lo, hdiv_ae] with x hxg hxd
    rw [hxg, hxd, mul_comm]
  have hrhs_eq : ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i φ x *
          cellNormalFluxTrace (data.cellK T.1) T.1 i (dgCellW2p v T) x ∂μHE[d - 1] =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        ⟪data.cellK T.1 (v.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i φ x ∂μHE[d - 1] := by
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [cellNormalFluxTrace_dgCellW2p_ae data v T i] with x hx
    rw [hx, mul_comm]
  have : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have hint1 : Integrable (fun x ↦ ⟪data.cellK T.1 (v.cellGrad T x), TauCeti.W1p.gradient φ x⟫)
      (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
    have hK_mem : MemLp (fun x ↦ data.cellK T.1 (v.cellGrad T x)) 2
        (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      ((memLp_closedInterior_continuous ((data.cellK T.1).continuous.comp
        (dg_grad_cont v T))).mono_measure
        (Measure.restrict_mono ((coe_simplexOpen T.1).symm ▸ interior_subset) le_rfl))
    exact (L2.integrable_inner (hK_mem.toLp _) (TauCeti.W1p.gradient φ)).congr (by
      filter_upwards [hK_mem.coeFn_toLp] with x hx; rw [hx])
  have hint2 : Integrable (fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x *
        TauCeti.W1p.value φ x) (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
    have hdiv_mem : MemLp (BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T) 2
        (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      (memLp_closedInterior_continuous (cellDivKGrad_cont (data.cellK T.1) v T)).mono_measure
        (Measure.restrict_mono ((coe_simplexOpen T.1).symm ▸ interior_subset) le_rfl)
    exact hdiv_mem.integrable_mul (Lp.memLp _)
  rw [hlhs_eq, hrhs_eq, integral_add hint1 hint2] at hibp
  have hcl_eq : ∫ x in T.1.closedInterior,
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * TauCeti.W1p.value φ x =
      ∫ x in (simplexOpen T.1 : Set Euc[d]),
        BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x * TauCeti.W1p.value φ x := by
    conv_lhs => rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
      ← coe_simplexOpen T.1]
  rw [← coe_simplexOpen T.1, hcl_eq]; linarith

end CellwiseBrokenDGIBP

/-! ### 2. Cellwise `L^2` Projection `Π_0` and Prediction Reliability -/

section PredictionReliability

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- Cellwise constant `L^2` projection `Π_0 φ ∈ BrokenDGSpace hmesh p` for `φ ∈ W^{1,2}(Ω)`. -/
def cellMeanProjDG (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : BrokenDGSpace hmesh p where
  cellPoly T := ⟨fun _ ↦ cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T)),
    const_mem_polyFunSubmodule p _⟩

@[simp]
theorem cellMeanProjDG_cellPoly (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}) (x : Euc[d]) :
    ((cellMeanProjDG hmesh p φ).cellPoly T : Euc[d] → ℝ) x =
      cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T)) := rfl

@[simp]
theorem cellMeanProjDG_cellGrad (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}) (x : Euc[d]) :
    (cellMeanProjDG hmesh p φ).cellGrad T x = 0 := by
  rw [BrokenDGSpace.cellGrad_def]
  change gradient (fun _ : Euc[d] ↦
    cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))) x = 0
  rw [gradient, fderiv_const_apply]; simp

private abbrev intT1 (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) : {S // S ∈ mesh} :=
  ⟨F.1.1, (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1⟩

private abbrev intT2 (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) : {S // S ∈ mesh} :=
  ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
    (hmesh.interiorPartner_spec (orientedInteriorFacets_subset hmesh F.2)).1).1⟩

private lemma dgJmp'_eq (hmesh : IsConformingMesh Ω mesh σ Q)
    (F : {q // q ∈ orientedInteriorFacets hmesh}) {p : ℕ} (v : BrokenDGSpace hmesh p)
    (x : Euc[d]) :
    dgJmp' hmesh F v x =
      (v.cellPoly (intT1 hmesh F) : Euc[d] → ℝ) x -
        (v.cellPoly (intT2 hmesh F) : Euc[d] → ℝ) x := rfl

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
private lemma cellResidual_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} {p : ℕ} (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (x : Euc[d]) :
    cellResidual data v T x =
      data.f x + BrokenDGSpace.cellDivKGrad (data.cellK T.1) v T x -
        data.μ * (v.cellPoly T : Euc[d] → ℝ) x := rfl

private lemma contRhs_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (v : BrokenH1Fun hmesh) :
    contRhs data hmesh hpart v =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value (v.cell T) x) +
        ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2, data.gN x * v.facetTrace
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
          ∂μHE[d - 1] := rfl

omit [NeZero d] in
private lemma brokenContBilinear_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (v w : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh v w =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (v.cell T) x * TauCeti.W1p.value (w.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
            TauCeti.W1p.gradient (w.cell T) x⟫ := rfl

private lemma dgDirBilinear_apply (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (v w : BrokenDGSpace hmesh p) :
    dgDirBilinear data hmesh hpart γ₀ p v w =
      ∑ F ∈ Γ_D.attach, ∫ x in simplexFace F.1.1 F.1.2,
        (- dgFluxD' data hmesh hpart F v x * dgValD' hmesh hpart F w x -
          dgFluxD' data hmesh hpart F w x * dgValD' hmesh hpart F v x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            dgValD' hmesh hpart F v x * dgValD' hmesh hpart F w x) ∂μHE[d - 1] := rfl

private lemma dgBilinear_cellMeanProjDG (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
    let πφ := cellMeanProjDG hmesh p φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦
      cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))
    dgBilinear data hmesh hpart γ₀ p ubar πφ =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T)) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          (- dgAvgK' data hmesh F ubar x * (c (intT1 hmesh F) - c (intT2 hmesh F)) +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgJmp' hmesh F ubar x * (c (intT1 hmesh F) - c (intT2 hmesh F))) ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (- dgFluxD' data hmesh hpart F ubar x * c T1 +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgValD' hmesh hpart F ubar x * c T1) ∂μHE[d - 1]) := by
  dsimp only; rw [dgBilinear_def]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [cellMeanProjDG_cellPoly, cellMeanProjDG_cellGrad, inner_zero_right, add_zero]
    · refine Finset.sum_congr rfl fun F _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hF := orientedInteriorFacets_subset hmesh F.2
      have havg0 : weightedAvg (data.deltaPlus F.1) (data.deltaMinus hmesh F.1)
          ⟪data.cellK F.1.1 ((cellMeanProjDG hmesh p φ).cellGrad
            ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫
          ⟪data.cellK (hmesh.interiorPartner F.1).1
            ((cellMeanProjDG hmesh p φ).cellGrad
              ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ = 0 := by
        rw [weightedAvg_def, cellMeanProjDG_cellGrad, cellMeanProjDG_cellGrad,
          map_zero, map_zero, inner_zero_left, mul_zero, zero_add, mul_zero]
      change - dgAvgK' data hmesh F ubar x * _ - _ * _ + _ = _
      rw [havg0, zero_mul, sub_zero, dgJmp'_eq, cellMeanProjDG_cellPoly, cellMeanProjDG_cellPoly]
  · rw [dgDirBilinear_apply]
    refine Finset.sum_congr rfl fun F _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    have hfl0 : dgFluxD' data hmesh hpart F (cellMeanProjDG hmesh p φ) x = 0 := by
      rw [dgFluxD'_eq, cellMeanProjDG_cellGrad, map_zero, inner_zero_left]
    have hv0 : dgValD' hmesh hpart F (cellMeanProjDG hmesh p φ) x =
        cellMeanValue F.1.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩)) := by
      rw [dgValD'_eq, cellMeanProjDG_cellPoly]
    dsimp only
    calc -dgFluxD' data hmesh hpart F ubar x *
            dgValD' hmesh hpart F (cellMeanProjDG hmesh p φ) x -
          dgFluxD' data hmesh hpart F (cellMeanProjDG hmesh p φ) x *
            dgValD' hmesh hpart F ubar x +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgValD' hmesh hpart F ubar x *
            dgValD' hmesh hpart F (cellMeanProjDG hmesh p φ) x
        = -dgFluxD' data hmesh hpart F ubar x *
            cellMeanValue F.1.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell
              ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩)) +
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgValD' hmesh hpart F ubar x *
            cellMeanValue F.1.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell
              ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩)) := by
          linear_combination -dgValD' hmesh hpart F ubar x * hfl0 +
            (-dgFluxD' data hmesh hpart F ubar x +
              γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
                dgValD' hmesh hpart F ubar x) * hv0

private lemma dgLinearForm_cellMeanProjDG (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
    let πφ := cellMeanProjDG hmesh p φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦
      cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))
    dgLinearForm data hmesh hpart γ₀ p πφ =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, data.f x * c T) +
      (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2, data.gN x * c T1 ∂μHE[d - 1]) +
      (∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * c T1) * data.gD x ∂μHE[d - 1]) := by
  dsimp only; rw [dgLinearForm_def]
  simp only [cellMeanProjDG_cellPoly, cellMeanProjDG_cellGrad, map_zero, inner_zero_left,
    neg_zero, zero_add]

private lemma harmonic_flux_jump_identity (ωp ωm ap am wp wm : ℝ) (hω : ωp + ωm = 1) :
    ap * wp - am * wm = (ωp * ap + ωm * am) * (wp - wm) + (ap - am) * (ωm * wp + ωp * wm) := by
  calc ap * wp - am * wm
      = (ωp + ωm) * ap * wp - (ωp + ωm) * am * wm := by rw [hω]; ring
    _ = (ωp * ap + ωm * am) * (wp - wm) + (ap - am) * (ωm * wp + ωp * wm) := by ring

private lemma sum_cellFacets_split (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (f : MeshSimplex[d] × Fin (d + 1) → ℝ) :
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

private lemma residual_interior_facet_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (γ₀ : ℝ) {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (fSurf : MeshSimplex[d] × Fin (d + 1) → ℝ)
    (hfSurf : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)), fSurf (T.1, i) =
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (ubar.cellGrad T x),
        simplexOutwardNormal T.1 i⟫ * ((w1pToBrokenH1 hmesh φ).facetTrace T i x -
          cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))) ∂μHE[d - 1]) :
    let uφ := w1pToBrokenH1 hmesh φ;
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T));
    -(∑ F ∈ orientedInteriorFacets hmesh,
        (fSurf F + fSurf (hmesh.interiorPartner F))) +
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          (- dgAvgK' data hmesh F ubar x * (c (intT1 hmesh F) - c (intT2 hmesh F)) +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgJmp' hmesh F ubar x * (c (intT1 hmesh F) - c (intT2 hmesh F))) ∂μHE[d - 1]) =
      -(∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK (intT1 hmesh F).1 (ubar.cellGrad (intT1 hmesh F) x) -
            data.cellK (intT2 hmesh F).1 (ubar.cellGrad (intT2 hmesh F) x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (uφ.facetTrace (intT1 hmesh F) F.1.2 x -
                c (intT1 hmesh F)) +
              data.omegaPlus hmesh F.1 *
                (uφ.facetTrace (intT2 hmesh F) (hmesh.interiorPartner F.1).2 x -
                  c (intT2 hmesh F))) ∂μHE[d - 1]) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x *
            ((uφ.facetTrace (intT1 hmesh F) F.1.2 x - c (intT1 hmesh F)) -
              (uφ.facetTrace (intT2 hmesh F) (hmesh.interiorPartner F.1).2 x -
                c (intT2 hmesh F))) ∂μHE[d - 1]) := by
  classical
  intro uφ c
  rw [← Finset.sum_attach (orientedInteriorFacets hmesh)
    fun F ↦ fSurf F + fSurf (hmesh.interiorPartner F), ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  symm
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  have hf1 : fSurf F.1 = ∫ x in simplexFace F.1.1 F.1.2,
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] := hfSurf T1 F.1.2
  have hf2 : fSurf (hmesh.interiorPartner F.1) = ∫ x in simplexFace F.1.1 F.1.2,
      -⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ∂μHE[d - 1] := by
    rw [show (hmesh.interiorPartner F.1) = (T2.1, (hmesh.interiorPartner F.1).2) from rfl,
      hfSurf T2 (hmesh.interiorPartner F.1).2, ← (hmesh.interiorPartner_spec hF).2.1,
      (hmesh.interiorPartner_spec hF).2.2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [inner_neg_right, neg_mul]
  have htr_eq : uφ.facetTrace T1 F.1.2 =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)]
      uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 := by
    have hj := facetJump_w1pToBrokenH1_interior_ae hmesh φ hF
    filter_upwards [hj] with x hx
    change (uφ.facetJump F.1) x = 0 at hx
    rw [facetJump_def', dite_eq_left hF] at hx
    exact sub_eq_zero.mp hx
  have htr1 := uφ.memLp_facetTrace T1 F.1.2
  have htr2 := uφ.memLp_facetTrace T2 (hmesh.interiorPartner F.1).2
  rw [← (hmesh.interiorPartner_spec hF).2.1] at htr2
  have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2⟩
  have hc_tr1 : MemLp (fun x ↦ uφ.facetTrace T1 F.1.2 x - c T1) 2
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    htr1.sub (memLp_const (c T1) : MemLp _ 2 _)
  have hc_tr2 : MemLp (fun x ↦ uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) 2
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    htr2.sub (memLp_const (c T2) : MemLp _ 2 _)
  have ha1_cont : Continuous fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ :=
    ((data.cellK T1.1).continuous.comp (dg_grad_cont ubar T1)).inner continuous_const
  have ha2_cont : Continuous fun x ↦
      ⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ :=
    ((data.cellK T2.1).continuous.comp (dg_grad_cont ubar T2)).inner continuous_const
  have hadiff_cont : Continuous fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ :=
    (((data.cellK T1.1).continuous.comp (dg_grad_cont ubar T1)).sub
      ((data.cellK T2.1).continuous.comp (dg_grad_cont ubar T2))).inner continuous_const
  have hi1 : Integrable (fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (memLp_face_continuous ha1_cont : MemLp _ 2 _).integrable_mul hc_tr1
  have hi2 : Integrable (fun x ↦
      -⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (memLp_face_continuous ha2_cont.neg : MemLp _ 2 _).integrable_mul hc_tr2
  have havg_c : Continuous fun x ↦ -dgAvgK' data hmesh F ubar x * (c T1 - c T2) +
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x * (c T1 - c T2) :=
    (((continuous_const.mul ha1_cont).add
      (continuous_const.mul ha2_cont)).neg.mul continuous_const).add
      ((continuous_const.mul ((dg_poly_cont ubar T1).sub (dg_poly_cont ubar T2))).mul
        continuous_const)
  have hi3 := (memLp_face_continuous havg_c : MemLp _ 2
    ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2))).integrable one_le_two
  have hi_jmp : Integrable (fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ *
        (data.omegaMinus hmesh F.1 * (uφ.facetTrace T1 F.1.2 x - c T1) +
          data.omegaPlus hmesh F.1 *
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (memLp_face_continuous hadiff_cont : MemLp _ 2 _).integrable_mul
      ((hc_tr1.const_mul _).add (hc_tr2.const_mul _))
  have hi_pen : Integrable (fun x ↦
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x *
        ((uφ.facetTrace T1 F.1.2 x - c T1) -
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    ((memLp_face_continuous ((dg_poly_cont ubar T1).sub
      (dg_poly_cont ubar T2)) : MemLp _ 2 _).const_mul _).integrable_mul (hc_tr1.sub hc_tr2)
  have hi12n : Integrable (fun x ↦ -(
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1) +
      -⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := (hi1.add hi2).neg
  have hi_jmpn : Integrable (fun x ↦ -(
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ *
        (data.omegaMinus hmesh F.1 * (uφ.facetTrace T1 F.1.2 x - c T1) +
          data.omegaPlus hmesh F.1 *
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2))))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := hi_jmp.neg
  rw [hf1, hf2, ← integral_add hi1 hi2, ← integral_neg, ← integral_add hi12n hi3,
    ← integral_neg, ← integral_sub hi_jmpn hi_pen]
  refine integral_congr_ae ?_
  filter_upwards [htr_eq] with x hx
  have hid := harmonic_flux_jump_identity (data.omegaPlus hmesh F.1) (data.omegaMinus hmesh F.1)
    ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫
    ⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫
    (uφ.facetTrace T1 F.1.2 x - c T1)
    (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)
    (data.omegaPlus_add_omegaMinus hmesh hF)
  have hfl_sub : ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ =
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ -
        ⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ := by
    rw [inner_sub_left]
  have havg_eq : dgAvgK' data hmesh F ubar x =
      data.omegaPlus hmesh F.1 *
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ +
        data.omegaMinus hmesh F.1 *
          ⟪data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫ := rfl
  rw [← havg_eq] at hid
  rw [hfl_sub]
  have hx' : (uφ.facetTrace T1 F.1.2 x - c T1) -
      (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) = -(c T1 - c T2) := by
    rw [hx]; ring
  rw [hx'] at hid ⊢
  linarith

private lemma residual_neumann_facet_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (fSurf : MeshSimplex[d] × Fin (d + 1) → ℝ)
    (hfSurf : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)), fSurf (T.1, i) =
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (ubar.cellGrad T x),
        simplexOutwardNormal T.1 i⟫ * ((w1pToBrokenH1 hmesh φ).facetTrace T i x -
          cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))) ∂μHE[d - 1]) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2, data.gN x *
          uφ.facetTrace T1 F.1.2 x ∂μHE[d - 1]) -
      (∑ F ∈ Γ_N, fSurf F) -
      (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2, data.gN x * c T1 ∂μHE[d - 1]) =
      ∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] := by
  classical
  intro uφ c
  rw [← Finset.sum_attach Γ_N fSurf, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  let T1 : {S // S ∈ mesh} :=
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
  have hf : fSurf F.1 = ∫ x in simplexFace F.1.1 F.1.2,
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] := hfSurf T1 F.1.2
  have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2⟩
  have hi1 : Integrable (fun x ↦ data.gN x * uφ.facetTrace T1 F.1.2 x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (data.hgN F.1 F.2).integrable_mul (uφ.memLp_facetTrace T1 F.1.2)
  have hi2 : Integrable (fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (memLp_face_continuous (((data.cellK T1.1).continuous.comp
      (dg_grad_cont ubar T1)).inner continuous_const) : MemLp _ 2 _).integrable_mul
      ((uφ.memLp_facetTrace T1 F.1.2).sub (memLp_const (c T1) : MemLp _ 2 _))
  have hi3 : Integrable (fun x ↦ data.gN x * c T1)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (data.hgN F.1 F.2).integrable_mul (memLp_const (c T1) : MemLp _ 2 _)
  have hi12 : Integrable (fun x ↦ data.gN x * uφ.facetTrace T1 F.1.2 x -
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := hi1.sub hi2
  dsimp only; rw [hf, ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]; ring

private lemma residual_dirichlet_facet_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    {φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hφ : φ ∈ dirichletZeroSubmodule hmesh hpart)
    (fSurf : MeshSimplex[d] × Fin (d + 1) → ℝ)
    (hfSurf : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)), fSurf (T.1, i) =
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (ubar.cellGrad T x),
        simplexOutwardNormal T.1 i⟫ * ((w1pToBrokenH1 hmesh φ).facetTrace T i x -
          cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))) ∂μHE[d - 1]) :
    let uφ := w1pToBrokenH1 hmesh φ;
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T));
    -(∑ F ∈ Γ_D, fSurf F) +
      (∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (- dgFluxD' data hmesh hpart F ubar x * c T1 +
            γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
              dgValD' hmesh hpart F ubar x * c T1) ∂μHE[d - 1]) -
      (∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * c T1) * data.gD x ∂μHE[d - 1]) =
      -(∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (dgValD' hmesh hpart F ubar x - data.gD x) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]) := by
  classical
  intro uφ c
  rw [← Finset.sum_attach Γ_D fSurf, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  symm; rw [← Finset.sum_neg_distrib]; symm
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  let T1 : {S // S ∈ mesh} :=
    ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
  have hf : fSurf F.1 = ∫ x in simplexFace F.1.1 F.1.2,
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] := hfSurf T1 F.1.2
  have htr0 : uφ.facetTrace T1 F.1.2 =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1.1 F.1.2)] 0 :=
    hφ F
  have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2⟩
  have ha_cont : Continuous fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ :=
    ((data.cellK T1.1).continuous.comp (dg_grad_cont ubar T1)).inner continuous_const
  have hi1 : Integrable (fun x ↦
      ⟪data.cellK T1.1 (ubar.cellGrad T1 x), simplexOutwardNormal F.1.1 F.1.2⟫ *
        (uφ.facetTrace T1 F.1.2 x - c T1))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (memLp_face_continuous ha_cont : MemLp _ 2 _).integrable_mul
      ((uφ.memLp_facetTrace T1 F.1.2).sub (memLp_const (c T1) : MemLp _ 2 _))
  have hi2 : Integrable (fun x ↦ -dgFluxD' data hmesh hpart F ubar x * c T1 +
      γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgValD' hmesh hpart F ubar x * c T1)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (memLp_face_continuous ((ha_cont.neg.mul continuous_const).add
      ((continuous_const.mul (dg_poly_cont ubar T1)).mul continuous_const)) :
      MemLp _ 2 _).integrable one_le_two
  have hi3 : Integrable (fun x ↦
      (γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * c T1) * data.gD x)
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
    (data.hgD F.1 F.2).const_mul _ |>.integrable one_le_two
  have hi1' : Integrable (fun x ↦ -(⟪data.cellK T1.1 (ubar.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ * (uφ.facetTrace T1 F.1.2 x - c T1)))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := hi1.neg
  have hi12 : Integrable (fun x ↦ -(⟪data.cellK T1.1 (ubar.cellGrad T1 x),
        simplexOutwardNormal F.1.1 F.1.2⟫ * (uφ.facetTrace T1 F.1.2 x - c T1)) +
      (-dgFluxD' data hmesh hpart F ubar x * c T1 +
        γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgValD' hmesh hpart F ubar x * c T1))
      ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := hi1'.add hi2
  dsimp only
  rw [hf, ← integral_neg, ← integral_add hi1' hi2, ← integral_sub hi12 hi3, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [htr0] with x hx
  change uφ.facetTrace T1 F.1.2 x = 0 at hx
  rw [dgFluxD'_eq, hx, zero_sub]; ring

private lemma residual_cell_ibp (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (T : {S // S ∈ mesh}) :
    let uφ := w1pToBrokenH1 hmesh φ;
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T));
    ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (ubar.cellGrad T x), TauCeti.W1p.gradient (uφ.cell T) x⟫ =
      -(∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
            (TauCeti.W1p.value (uφ.cell T) x - c T)) +
        ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          ⟪data.cellK T.1 (ubar.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
            (uφ.facetTrace T i x - c T) ∂μHE[d - 1] := by
  classical
  intro uφ c
  have : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  let wT : TauCeti.W1p volume (simplexOpen T.1) 2 := uφ.cell T - TauCeti.W1p.const (c T)
  have hibp := setIntegral_cell_inner_K_grad_brokenDG data ubar T wT
  have hw_grad : TauCeti.W1p.gradient wT = TauCeti.W1p.gradient (uφ.cell T) := by
    dsimp only [wT]; rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  have hw_val : (TauCeti.W1p.value wT : Euc[d] → ℝ) =ᵐ[volume.restrict T.1.closedInterior]
      fun x ↦ TauCeti.W1p.value (uφ.cell T) x - c T := by
    rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1),
      ← coe_simplexOpen T.1]
    have hsub := Lp.coeFn_sub (TauCeti.W1p.value (uφ.cell T))
      (TauCeti.W1p.value (TauCeti.W1p.const (c T) : TauCeti.W1p volume (simplexOpen T.1) 2))
    have hvs : TauCeti.W1p.value wT =
        TauCeti.W1p.value (uφ.cell T) - TauCeti.W1p.value (TauCeti.W1p.const (c T)) := by
      dsimp only [wT]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    have hc_val := TauCeti.W1p.value_const (mu := volume) (Omega := simplexOpen T.1) (p := 2)
      (c T)
    have hcc := MeasureTheory.Lp.coeFn_const 2 (volume.restrict (simplexOpen T.1 : Set Euc[d]))
      (c T)
    filter_upwards [hsub, hcc] with x hx1 hx2
    rw [hvs, hx1, Pi.sub_apply, hc_val, hx2, Function.const_apply]
  have hw_tr : ∀ i : Fin (d + 1),
      TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i wT =ᵐ[(μHE[d - 1]).restrict (simplexFace T.1 i)]
        fun x ↦ uφ.facetTrace T i x - c T := fun i ↦ by
    rw [← BrokenH1Fun.measure_facet_eq T.1 i]
    have htr_const : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (TauCeti.W1p.const (c T)) =ᵐ[
            (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
              (TauCeti.polyhedronFacet (simplexOutwardNormal T.1)
                (simplexFacetThreshold T.1) i)]
          fun _ ↦ c T :=
      TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i continuous_const.continuousOn (by
          rw [TauCeti.W1p.value_const]; exact MeasureTheory.Lp.coeFn_const 2 _ (c T))
    have hmap : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i wT =
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (uφ.cell T) -
        TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i (TauCeti.W1p.const (c T)) :=
      map_sub _ _ _
    have hcoe := Lp.coeFn_sub
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i (uφ.cell T))
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i (TauCeti.W1p.const (c T)))
    rw [hmap]
    filter_upwards [hcoe, htr_const] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]; rfl
  rw [hw_grad] at hibp
  rw [hibp]; congr 1
  · congr 1; refine integral_congr_ae ?_; filter_upwards [hw_val] with x hx; rw [hx]
  · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [hw_tr i] with x hx; rw [hx]

private lemma residual_volume_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (ubar : BrokenDGSpace hmesh p)
    (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (fSurf : MeshSimplex[d] × Fin (d + 1) → ℝ)
    (hfSurf : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)), fSurf (T.1, i) =
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (ubar.cellGrad T x),
        simplexOutwardNormal T.1 i⟫ * ((w1pToBrokenH1 hmesh φ).facetTrace T i x -
          cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))) ∂μHE[d - 1]) :
    let uφ := w1pToBrokenH1 hmesh φ;
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T));
    (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.f x * TauCeti.W1p.value (uφ.cell T) x) -
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p ubar).cell T) x *
            TauCeti.W1p.value (uφ.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p ubar).cell T) x),
            TauCeti.W1p.gradient (uφ.cell T) x⟫)) +
      ((∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
          data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T)) -
        ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, data.f x * c T) =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) *
          (TauCeti.W1p.value (uφ.cell T) x - c T)) -
      ((∑ F ∈ orientedInteriorFacets hmesh, (fSurf F + fSurf (hmesh.interiorPartner F))) +
        (∑ F ∈ Γ_D, fSurf F) + (∑ F ∈ Γ_N, fSurf F)) := by
  classical
  intro uφ c
  have hcell_ibp : ∀ T : {S // S ∈ mesh},
      ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (ubar.cellGrad T x), TauCeti.W1p.gradient (uφ.cell T) x⟫ =
      -(∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
            (TauCeti.W1p.value (uφ.cell T) x - c T)) +
        ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          ⟪data.cellK T.1 (ubar.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
            (uφ.facetTrace T i x - c T) ∂μHE[d - 1] := fun T ↦
    residual_cell_ibp data hmesh ubar φ T
  have hsurf_split : (∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        ⟪data.cellK T.1 (ubar.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
          (uφ.facetTrace T i x - c T) ∂μHE[d - 1]) =
      (∑ F ∈ orientedInteriorFacets hmesh, (fSurf F + fSurf (hmesh.interiorPartner F))) +
        (∑ F ∈ Γ_D, fSurf F) + (∑ F ∈ Γ_N, fSurf F) := by
    have h1 : (∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
          ⟪data.cellK T.1 (ubar.cellGrad T x), simplexOutwardNormal T.1 i⟫ *
            (uφ.facetTrace T i x - c T) ∂μHE[d - 1]) =
        ∑ T ∈ mesh, ∑ i : Fin (d + 1), fSurf (T, i) := by
      rw [← Finset.sum_attach mesh fun T ↦ ∑ i : Fin (d + 1), fSurf (T, i)]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ (hfSurf T i).symm
    rw [h1]; exact sum_cellFacets_split hmesh hpart fSurf
  have hsplit_a : ∀ T : {S // S ∈ mesh},
      ∫ x in interior T.1.closedInterior,
        (data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p ubar).cell T) x *
            TauCeti.W1p.value (uφ.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p ubar).cell T) x),
            TauCeti.W1p.gradient (uφ.cell T) x⟫) =
      (∫ x in T.1.closedInterior,
          data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * TauCeti.W1p.value (uφ.cell T) x)) +
        ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (ubar.cellGrad T x), TauCeti.W1p.gradient (uφ.cell T) x⟫ := fun T ↦ by
    have : IsFiniteMeasure (volume.restrict (simplexOpen T.1 : Set Euc[d])) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T.1).measure_lt_top⟩
    have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value
          ((brokenDGToBrokenH1 hmesh p ubar).cell T) x * TauCeti.W1p.value (uφ.cell T) x))
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul data.μ
    have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient
          ((brokenDGToBrokenH1 hmesh p ubar).cell T) x), TauCeti.W1p.gradient (uφ.cell T) x⟫)
        (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      have hK := lpCompCLM_coeFn (data.cellK T.1)
        (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p ubar).cell T))
      refine (L2.integrable_inner (lpCompCLM (data.cellK T.1)
        (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p ubar).cell T)))
        (TauCeti.W1p.gradient (uφ.cell T))).congr ?_
      filter_upwards [hK] with x hx; rw [hx]
    rw [integral_add h1 h2]; congr 1
    · rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1]
      refine integral_congr_ae ?_
      filter_upwards [value_brokenDGToBrokenH1_ae ubar T] with x hx; rw [hx]
    · rw [← coe_simplexOpen T.1]; refine integral_congr_ae ?_
      filter_upwards [gradient_brokenDGToBrokenH1_ae ubar T] with x hx; rw [hx]
  have horth_sum : (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) *
          (TauCeti.W1p.value (uφ.cell T) x - c T)) =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        cellResidual data ubar T x * (TauCeti.W1p.value (uφ.cell T) x - c T) := by
    refine Finset.sum_congr rfl fun T _ ↦ (cellMeanValue_orthog T.1 ?_ ?_).symm
    · have : IsFiniteMeasure (volume.restrict T.1.closedInterior) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T.1).measure_lt_top⟩
      have hfT : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
        rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
        exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
      exact (hfT.add (memLp_closedInterior_continuous
        (cellDivKGrad_cont (data.cellK T.1) ubar T))).sub
        ((memLp_closedInterior_continuous (dg_poly_cont ubar T)).const_mul data.μ)
    · rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1]
      exact Lp.memLp _
  have hf_cl : ∀ T : {S // S ∈ mesh},
      ∫ x in interior T.1.closedInterior, data.f x * TauCeti.W1p.value (uφ.cell T) x =
        ∫ x in T.1.closedInterior, data.f x * TauCeti.W1p.value (uφ.cell T) x := fun T ↦
    setIntegral_congr_set (ae_eq_volume_interior_closedInterior T.1)
  simp_rw [hf_cl, hsplit_a, hcell_ibp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib] at hsurf_split
  rw [hsurf_split, horth_sum]
  have hcell_combine : ∀ T : {S // S ∈ mesh},
      (∫ x in T.1.closedInterior, data.f x * TauCeti.W1p.value (uφ.cell T) x) -
        (∫ x in T.1.closedInterior,
          data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * TauCeti.W1p.value (uφ.cell T) x)) +
        (∫ x in T.1.closedInterior,
          BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
            (TauCeti.W1p.value (uφ.cell T) x - c T)) +
        (∫ x in T.1.closedInterior, data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T)) -
        (∫ x in T.1.closedInterior, data.f x * c T) =
      ∫ x in T.1.closedInterior,
        cellResidual data ubar T x * (TauCeti.W1p.value (uφ.cell T) x - c T) := fun T ↦ by
    have : IsFiniteMeasure (volume.restrict T.1.closedInterior) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T.1).measure_lt_top⟩
    have hφT : MemLp (TauCeti.W1p.value (uφ.cell T) : Euc[d] → ℝ) 2
        (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1]
      exact Lp.memLp _
    have hfT : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
    have h1 : IntegrableOn (fun x ↦ data.f x * TauCeti.W1p.value (uφ.cell T) x)
        T.1.closedInterior volume := hfT.integrable_mul hφT
    have h2 : IntegrableOn (fun x ↦ data.f x * c T) T.1.closedInterior volume :=
      hfT.integrable_mul (memLp_const (c T) : MemLp _ 2 _)
    have h3 : IntegrableOn (fun x ↦ data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x *
          TauCeti.W1p.value (uφ.cell T) x)) T.1.closedInterior volume :=
      ((memLp_closedInterior_continuous (dg_poly_cont ubar T) : MemLp _ 2 _).const_mul
        data.μ).integrable_mul hφT |>.congr (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h4 : IntegrableOn (fun x ↦ data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T))
        T.1.closedInterior volume :=
      ((memLp_closedInterior_continuous (dg_poly_cont ubar T) : MemLp _ 2 _).const_mul
        data.μ).integrable_mul (memLp_const (c T) : MemLp _ 2 _) |>.congr
        (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have h5 : IntegrableOn (fun x ↦ BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
          (TauCeti.W1p.value (uφ.cell T) x - c T)) T.1.closedInterior volume :=
      (memLp_closedInterior_continuous (cellDivKGrad_cont (data.cellK T.1) ubar T) :
        MemLp _ 2 _).integrable_mul (hφT.sub (memLp_const (c T) : MemLp _ 2 _))
    have h12 : IntegrableOn (fun x ↦ data.f x * TauCeti.W1p.value (uφ.cell T) x - data.f x * c T)
        T.1.closedInterior volume := h1.sub h2
    have h34 : IntegrableOn (fun x ↦
        data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * TauCeti.W1p.value (uφ.cell T) x) -
          data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T)) T.1.closedInterior volume :=
      h3.sub h4
    have h1234 : IntegrableOn (fun x ↦
        (data.f x * TauCeti.W1p.value (uφ.cell T) x - data.f x * c T) -
          (data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * TauCeti.W1p.value (uφ.cell T) x) -
            data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T))) T.1.closedInterior volume :=
      h12.sub h34
    have hi_eq : (∫ x in T.1.closedInterior,
          cellResidual data ubar T x * (TauCeti.W1p.value (uφ.cell T) x - c T)) =
        ((∫ x in T.1.closedInterior, data.f x * TauCeti.W1p.value (uφ.cell T) x) -
            ∫ x in T.1.closedInterior, data.f x * c T) -
          ((∫ x in T.1.closedInterior, data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x *
              TauCeti.W1p.value (uφ.cell T) x)) -
            ∫ x in T.1.closedInterior, data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T)) +
          (∫ x in T.1.closedInterior, BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
            (TauCeti.W1p.value (uφ.cell T) x - c T)) := by
      have hpt : (fun x ↦ cellResidual data ubar T x * (TauCeti.W1p.value (uφ.cell T) x - c T)) =
          (fun x ↦ ((data.f x * TauCeti.W1p.value (uφ.cell T) x - data.f x * c T) -
            (data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * TauCeti.W1p.value (uφ.cell T) x) -
              data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T))) +
            BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
              (TauCeti.W1p.value (uφ.cell T) x - c T)) := by
        ext x; rw [cellResidual_eq]; ring
      rw [hpt, integral_add h1234 h5, integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4]
    linarith
  let I₁ : {S // S ∈ mesh} → ℝ := fun T ↦
    ∫ x in T.1.closedInterior, data.f x * TauCeti.W1p.value (uφ.cell T) x
  let I₂ : {S // S ∈ mesh} → ℝ := fun T ↦
    ∫ x in T.1.closedInterior,
      data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * TauCeti.W1p.value (uφ.cell T) x)
  let I₃ : {S // S ∈ mesh} → ℝ := fun T ↦
    ∫ x in T.1.closedInterior, BrokenDGSpace.cellDivKGrad (data.cellK T.1) ubar T x *
      (TauCeti.W1p.value (uφ.cell T) x - c T)
  let I₄ : {S // S ∈ mesh} → ℝ := fun T ↦
    ∫ x in T.1.closedInterior, data.μ * ((ubar.cellPoly T : Euc[d] → ℝ) x * c T)
  let I₅ : {S // S ∈ mesh} → ℝ := fun T ↦
    ∫ x in T.1.closedInterior, data.f x * c T
  let Ires : {S // S ∈ mesh} → ℝ := fun T ↦
    ∫ x in T.1.closedInterior, cellResidual data ubar T x * (TauCeti.W1p.value (uφ.cell T) x - c T)
  have hsum_combine : (∑ T ∈ mesh.attach, I₁ T) - (∑ T ∈ mesh.attach, I₂ T) +
      (∑ T ∈ mesh.attach, I₃ T) + (∑ T ∈ mesh.attach, I₄ T) - (∑ T ∈ mesh.attach, I₅ T) =
      ∑ T ∈ mesh.attach, Ires T := by
    have hgen : ∀ (a b c' d' e r : {S // S ∈ mesh} → ℝ),
        (∀ T ∈ mesh.attach, a T - b T + c' T + d' T - e T = r T) →
        (∑ T ∈ mesh.attach, a T) - (∑ T ∈ mesh.attach, b T) + (∑ T ∈ mesh.attach, c' T) +
          (∑ T ∈ mesh.attach, d' T) - (∑ T ∈ mesh.attach, e T) = ∑ T ∈ mesh.attach, r T := by
      intro a b c' d' e r hr
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hr
    exact hgen I₁ I₂ I₃ I₄ I₅ Ires fun T _ ↦ hcell_combine T
  change ((∑ T ∈ mesh.attach, I₁ T) - ((∑ T ∈ mesh.attach, I₂ T) +
      (-(∑ T ∈ mesh.attach, I₃ T) +
        (∑ F ∈ orientedInteriorFacets hmesh, fSurf F +
          ∑ F ∈ orientedInteriorFacets hmesh, fSurf (hmesh.interiorPartner F) +
          ∑ F ∈ Γ_D, fSurf F + ∑ F ∈ Γ_N, fSurf F))) +
      ((∑ T ∈ mesh.attach, I₄ T) - ∑ T ∈ mesh.attach, I₅ T)) =
    (∑ T ∈ mesh.attach, Ires T) -
      (∑ F ∈ orientedInteriorFacets hmesh, fSurf F +
        ∑ F ∈ orientedInteriorFacets hmesh, fSurf (hmesh.interiorPartner F) +
        ∑ F ∈ Γ_D, fSurf F + ∑ F ∈ Γ_N, fSurf F)
  rw [← hsum_combine]; ring

/-- **Prediction residual representation** (Eq. (4.8)): for `φ ∈ V_0` and `ubar` solving the
prediction scheme `IsPredictionSol data hmesh hpart γ₀ p ubar`, letting `c_T = Π_0 (φ|_T)` and
`w_T = φ|_T - c_T`, `l(φ) - a(ū_h, φ)` decomposes into element residual, interior normal-flux
jump, Neumann residual, interior jump penalty, and Dirichlet jump penalty terms. -/
theorem contRhs_sub_brokenContBilinear_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) {p : ℕ} {ubar : BrokenDGSpace hmesh p}
    (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    {φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hφ : φ ∈ dirichletZeroSubmodule hmesh hpart) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    contRhs data hmesh hpart uφ -
        brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) uφ =
      (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) *
          (TauCeti.W1p.value (uφ.cell T) x - c T)) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (uφ.facetTrace T1 F.1.2 x - c T1) +
              data.omegaPlus hmesh F.1 *
                (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1]) +
      (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]) -
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
        let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) * dgJmp' hmesh F ubar x *
            ((uφ.facetTrace T1 F.1.2 x - c T1) -
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1]) -
      (∑ F ∈ Γ_D.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          γ₀ * (data.sigmaF hmesh F.1 / faceDiam F.1) *
            (dgValD' hmesh hpart F ubar x - data.gD x) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]) := by
  classical
  intro uφ c
  let fSurf : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then ∫ x in simplexFace F.1 F.2,
      ⟪data.cellK F.1 (ubar.cellGrad ⟨F.1, hT⟩ x), simplexOutwardNormal F.1 F.2⟫ *
        (uφ.facetTrace ⟨F.1, hT⟩ F.2 x - c ⟨F.1, hT⟩) ∂μHE[d - 1] else 0
  have hfSurf : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)), fSurf (T.1, i) =
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (ubar.cellGrad T x),
        simplexOutwardNormal T.1 i⟫ * ((w1pToBrokenH1 hmesh φ).facetTrace T i x -
          cellMeanValue T.1 (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T))) ∂μHE[d - 1] :=
    fun T i ↦ dite_eq_left T.2
  have hpred : dgBilinear data hmesh hpart γ₀ p ubar (cellMeanProjDG hmesh p φ) -
      dgLinearForm data hmesh hpart γ₀ p (cellMeanProjDG hmesh p φ) = 0 :=
    sub_eq_zero.mpr (hubar (cellMeanProjDG hmesh p φ))
  have hvol_eq := residual_volume_eq data hmesh hpart ubar φ fSurf hfSurf
  have hint_eq := residual_interior_facet_eq data hmesh γ₀ ubar φ fSurf hfSurf
  have hneu_eq := residual_neumann_facet_eq data hmesh hpart ubar φ fSurf hfSurf
  have hdir_eq := residual_dirichlet_facet_eq data hmesh hpart γ₀ ubar hφ fSurf hfSurf
  have hdg_b := dgBilinear_cellMeanProjDG data hmesh hpart γ₀ p ubar φ
  have hdg_l := dgLinearForm_cellMeanProjDG data hmesh hpart γ₀ p φ
  dsimp only at hvol_eq hint_eq hneu_eq hdir_eq hdg_b hdg_l
  have hstep : contRhs data hmesh hpart uφ -
        brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) uφ =
      (contRhs data hmesh hpart uφ -
        brokenContBilinear data hmesh (brokenDGToBrokenH1 hmesh p ubar) uφ) +
      (dgBilinear data hmesh hpart γ₀ p ubar (cellMeanProjDG hmesh p φ) -
        dgLinearForm data hmesh hpart γ₀ p (cellMeanProjDG hmesh p φ)) := by
    rw [hpred, add_zero]
  rw [hstep, hdg_b, hdg_l, contRhs_eq, brokenContBilinear_eq]
  dsimp only [intT1, intT2] at hint_eq hdg_b
  dsimp only [uφ, c]
  have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) hvol_eq hint_eq)
    (congrArg₂ (· + ·) hneu_eq hdir_eq)
  linear_combination hcomb

end PredictionReliability

end Papers.arxiv_2611_13588
