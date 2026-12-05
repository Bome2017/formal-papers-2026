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

public import PaperLib.NumericalAnalysis.FiniteElement.OswaldNodalAveraging
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate
public import Papers.arxiv_2611_13588.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cellwise $W^{2,2}$ Integration by Parts, Weak-Solution Flux Consistency, and SIPG Coercivity

Develops the cellwise Sobolev integration-by-parts infrastructure, PDE residual and normal-flux
consistency identities for $H^2(\mathcal{T}_h)$ weak solutions, and discrete coercivity and
boundedness of the harmonic-weighted symmetric interior penalty bilinear form `dgBilinear`, under
standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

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

/-! ### 1. Cellwise $W^{2,2}$ Normal Flux, Weak Divergence, and Integration by Parts -/

section CellwiseW22IBP

variable {d : ℕ} [NeZero d]

/-- Post-compose an `L^2` function with a continuous linear map. -/
def lpCompCLM {E F G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E} (L : F →L[ℝ] G) (u : Lp F 2 μ) : Lp G 2 μ :=
  L.compLp u

/-- Pointwise a.e. evaluation formula for `lpCompCLM`. -/
theorem lpCompCLM_coeFn {E F G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E} (L : F →L[ℝ] G) (u : Lp F 2 μ) :
    (lpCompCLM L u : E → G) =ᵐ[μ] fun x ↦ L (u x) :=
  L.coeFn_compLp' u

private lemma eucl_single_norm {d : ℕ} (l : Fin d) :
    ‖(EuclideanSpace.single l (1 : ℝ) : Euc[d])‖ = 1 := by
  simp [PiLp.norm_single]

private lemma eucl_eq_sum_single {d : ℕ} (v : Euc[d]) :
    v = ∑ l : Fin d, ⟪v, EuclideanSpace.single l (1 : ℝ)⟫ • EuclideanSpace.single l (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.inner_single_right, WithLp.ofLp_sum, Pi.single_apply]

/-- Evaluation of a first-order iterated gradient in direction `v`. -/
def iterGrad1Eval {d : ℕ} (v : Euc[d]) : TauCeti.IteratedGradient Euc[d] 1 →L[ℝ] Euc[d] :=
  ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient Euc[d] 0) v

/-- Coordinate projection of the directional Hessian term `A(e_l)` onto `w` along `e_l`. -/
def iterGrad1ProjTerm {d : ℕ} (w : Euc[d]) (l : Fin d) :
    TauCeti.IteratedGradient Euc[d] 1 →L[ℝ] Euc[d] :=
  ((innerSL ℝ w).comp (iterGrad1Eval (EuclideanSpace.single l 1))).smulRight
    (EuclideanSpace.single l 1)

/-- Explicit formula for `iterGrad1ProjTerm`. -/
theorem iterGrad1ProjTerm_apply {d : ℕ} (w : Euc[d]) (l : Fin d)
    (A : TauCeti.IteratedGradient Euc[d] 1) :
    iterGrad1ProjTerm w l A =
      ⟪w, (A (EuclideanSpace.single l 1) : Euc[d])⟫ • (EuclideanSpace.single l (1 : ℝ) : Euc[d]) :=
  rfl

/-- Diagonal contraction `⟪K e_l, A(e_l)⟫` of a first-order iterated gradient against `K`. -/
def iterGrad1Diag {d : ℕ} (K : Euc[d] →L[ℝ] Euc[d]) (l : Fin d) :
    TauCeti.IteratedGradient Euc[d] 1 →L[ℝ] ℝ :=
  (innerSL ℝ (K (EuclideanSpace.single l 1))).comp (iterGrad1Eval (EuclideanSpace.single l 1))

/-- Explicit formula for `iterGrad1Diag`. -/
theorem iterGrad1Diag_apply {d : ℕ} (K : Euc[d] →L[ℝ] Euc[d]) (l : Fin d)
    (A : TauCeti.IteratedGradient Euc[d] 1) :
    iterGrad1Diag K l A =
      ⟪K (EuclideanSpace.single l 1), (A (EuclideanSpace.single l 1) : Euc[d])⟫ :=
  rfl

/-- Directional component `x ↦ ⟪∇u(x), w⟫` of the gradient of `u ∈ W^{2,2}(T)` as an element of
`W^{1,2}(simplexOpen T)`. -/
def cellGradInnerW1p (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    TauCeti.W1p volume (simplexOpen T) 2 :=
  let u1 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 u
  let L : Euc[d] →L[ℝ] ℝ := innerSL ℝ w
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  let val : Lp ℝ 2 (volume.restrict (simplexOpen T : Set Euc[d])) :=
    L.compLp (TauCeti.W1p.gradient u1)
  let gradTerms : Fin d → Lp Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d])) := fun l ↦
    (iterGrad1ProjTerm w l).compLp (TauCeti.Wkp.iteratedGradient 1 u)
  let grad : Lp Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d])) := ∑ l : Fin d, gradTerms l
  TauCeti.W1p.mk val grad (by
    have hweak_grad : TauCeti.HasWeakFDerivOn volume (simplexOpen T)
        (TauCeti.W1p.gradient u1) (TauCeti.Wkp.iteratedGradient 1 u) := by
      have h := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
      simpa only [u1, TauCeti.Wkp.iteratedGradient_zero] using h
    have hcomp := hweak_grad.clm_comp L
    have hval_ae : (val : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T)]
        fun x ↦ L (TauCeti.W1p.gradient u1 x) := L.coeFn_compLp' _
    have hsum_ae : (grad : Euc[d] → Euc[d]) =ᵐ[volume.restrict (simplexOpen T)]
        fun x ↦ ∑ l : Fin d, (gradTerms l : Euc[d] → Euc[d]) x := by
      dsimp only [grad]
      clear grad hcomp hval_ae hweak_grad val
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d]))]
          with x hx
        simpa [Pi.zero_def] using hx
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (gradTerms a) (∑ l ∈ s, gradTerms l), ih] with x hx1 hx2
        rw [hx1, Pi.add_apply, hx2]
    have hterms_ae : ∀ l : Fin d,
        (gradTerms l : Euc[d] → Euc[d]) =ᵐ[volume.restrict (simplexOpen T)]
        fun x ↦ iterGrad1ProjTerm w l (TauCeti.Wkp.iteratedGradient 1 u x) := fun l ↦
      (iterGrad1ProjTerm w l).coeFn_compLp' (TauCeti.Wkp.iteratedGradient 1 u)
    have hgrad_ae : (fun x ↦ innerSL ℝ (grad x)) =ᵐ[volume.restrict (simplexOpen T)]
        fun x ↦ L.comp (TauCeti.Wkp.iteratedGradient 1 u x) := by
      have hall := ae_all_iff.mpr hterms_ae
      filter_upwards [hsum_ae, hall] with x hxs hxt
      rw [hxs]
      ext v
      have hv : v = ∑ l : Fin d, ⟪v, e l⟫ • e l := eucl_eq_sum_single v
      have hlhs : innerSL ℝ (∑ l : Fin d, (gradTerms l : Euc[d] → Euc[d]) x) v =
          ∑ l : Fin d, ⟪w, (TauCeti.Wkp.iteratedGradient 1 u x (e l) : Euc[d])⟫ * ⟪e l, v⟫ := by
        simp only [innerSL_apply_apply, sum_inner]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hxt l, iterGrad1ProjTerm_apply, real_inner_smul_left]
      have hrhs : (L.comp (TauCeti.Wkp.iteratedGradient 1 u x)) v =
          ∑ l : Fin d, ⟪w, (TauCeti.Wkp.iteratedGradient 1 u x (e l) : Euc[d])⟫ * ⟪e l, v⟫ := by
        conv_lhs => rw [hv]
        simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, L, innerSL_apply_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_comm v (e l), mul_comm]
      exact hlhs.trans hrhs.symm
    exact (hcomp.congr_ae hval_ae.symm).congr_ae_deriv hgrad_ae.symm)

omit [NeZero d] in
theorem value_cellGradInnerW1p_ae (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    (TauCeti.W1p.value (cellGradInnerW1p T u w) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T)]
      fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u :
        TauCeti.W1p volume (simplexOpen T) 2) x, w⟫ := by
  dsimp only [cellGradInnerW1p]; rw [TauCeti.W1p.value_mk]
  let u1 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 u
  filter_upwards [(innerSL ℝ w).coeFn_compLp' (TauCeti.W1p.gradient u1)] with x hx
  rw [hx, innerSL_apply_apply, real_inner_comm]

omit [NeZero d] in
theorem gradient_cellGradInnerW1p_ae (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) (v : Euc[d]) :
    (fun x ↦ ⟪v, TauCeti.W1p.gradient (cellGradInnerW1p T u w) x⟫) =ᵐ[
      volume.restrict (simplexOpen T)]
      fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 u x v, w⟫ := by
  dsimp only [cellGradInnerW1p]; rw [TauCeti.W1p.gradient_mk]
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  let gradTerms : Fin d → Lp Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d])) := fun l ↦
    (iterGrad1ProjTerm w l).compLp (TauCeti.Wkp.iteratedGradient 1 u)
  have hsum_ae : ((∑ l : Fin d, gradTerms l :
      Lp Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d]))) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (simplexOpen T)]
      fun x ↦ ∑ l : Fin d, (gradTerms l : Euc[d] → Euc[d]) x := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d]))]
        with x hx
      simpa [Pi.zero_def] using hx
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (gradTerms a) (∑ l ∈ s, gradTerms l), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]
  have hterms_ae : ∀ l : Fin d, (gradTerms l : Euc[d] → Euc[d]) =ᵐ[volume.restrict (simplexOpen T)]
      fun x ↦ iterGrad1ProjTerm w l (TauCeti.Wkp.iteratedGradient 1 u x) := fun l ↦
    (iterGrad1ProjTerm w l).coeFn_compLp' (TauCeti.Wkp.iteratedGradient 1 u)
  filter_upwards [hsum_ae, ae_all_iff.mpr hterms_ae] with x hxs hxt
  rw [hxs, real_inner_comm, sum_inner]
  have hv : v = ∑ l : Fin d, ⟪v, e l⟫ • e l := eucl_eq_sum_single v
  have hlhs : ∑ l : Fin d, ⟪(gradTerms l : Euc[d] → Euc[d]) x, v⟫ =
      ∑ l : Fin d, ⟪w, (TauCeti.Wkp.iteratedGradient 1 u x (e l) : Euc[d])⟫ * ⟪v, e l⟫ := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hxt l, iterGrad1ProjTerm_apply, real_inner_smul_left, real_inner_comm (e l) v]
  have hrhs : ⟪TauCeti.Wkp.iteratedGradient 1 u x v, w⟫ =
      ∑ l : Fin d, ⟪w, (TauCeti.Wkp.iteratedGradient 1 u x (e l) : Euc[d])⟫ * ⟪v, e l⟫ := by
    conv_lhs => rw [hv]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_left,
      real_inner_comm ((TauCeti.Wkp.iteratedGradient 1 u x (e l) : Euc[d])) w]
    ring
  exact hlhs.trans hrhs.symm

/-- Cellwise weak divergence `div(K ∇u) = ∑_l ⟪K e_l, D(∇u) e_l⟫` of `u ∈ W^{2,2}(T)`. -/
def cellWeakDivKGrad (K : Euc[d] →L[ℝ] Euc[d]) (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (x : Euc[d]) : ℝ :=
  ∑ l : Fin d, ⟪K (EuclideanSpace.single l 1),
    TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single l 1)⟫

omit [NeZero d] in
theorem cellWeakDivKGrad_memLp (K : Euc[d] →L[ℝ] Euc[d]) (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    MemLp (cellWeakDivKGrad K T u) 2 (volume.restrict (simplexOpen T)) := by
  refine memLp_finsetSum Finset.univ fun l _ ↦ ?_
  exact (iterGrad1Diag K l).comp_memLp (TauCeti.Wkp.iteratedGradient 1 u)

/-- Cellwise normal flux facet trace `T_i(⟪∇u, K ν_i⟫)` on `simplexFace T i`. -/
def cellNormalFluxTrace (K : Euc[d] →L[ℝ] Euc[d]) (T : MeshSimplex[d]) (i : Fin (d + 1))
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) : Euc[d] → ℝ :=
  (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T) i (cellGradInnerW1p T u (K (simplexOutwardNormal T i))) :
      Euc[d] → ℝ)

theorem cellNormalFluxTrace_memLp (K : Euc[d] →L[ℝ] Euc[d]) (T : MeshSimplex[d])
    (i : Fin (d + 1)) (u : TauCeti.Wkp volume (simplexOpen T) 2 2) :
    MemLp (cellNormalFluxTrace K T i u) 2 ((μHE[d - 1]).restrict (simplexFace T i)) := by
  rw [← BrokenH1Fun.measure_facet_eq T i]; exact Lp.memLp _

omit [NeZero d] in
private lemma inner_symm_eq_sum_single (K : Euc[d] →L[ℝ] Euc[d])
    (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (a b : Euc[d]) :
    ⟪K a, b⟫ = ∑ l : Fin d, ⟪a, K (EuclideanSpace.single l 1)⟫ *
      ⟪b, EuclideanSpace.single l 1⟫ := by
  have hb : b = ∑ l : Fin d, ⟪b, EuclideanSpace.single l (1 : ℝ)⟫ •
      EuclideanSpace.single l (1 : ℝ) := by
    ext j; simp [EuclideanSpace.inner_single_right, WithLp.ofLp_sum, Pi.single_apply]
  conv_lhs => rhs; rw [hb]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_right, hK a (EuclideanSpace.single l 1)]; ring

/-- Cellwise `W^{2,2}` integration by parts against any test function `χ ∈ ContDiff ℝ 1`. -/
theorem setIntegral_cell_inner_K_grad_contDiff (K : Euc[d] →L[ℝ] Euc[d])
    (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) {χ : Euc[d] → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ∫ x in simplexOpen T,
        (⟪K (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u :
            TauCeti.W1p volume (simplexOpen T) 2) x), gradient χ x⟫ +
          χ x * cellWeakDivKGrad K T u x) =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
        χ x * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := by
  let u1 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 u
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  let wl : Fin d → TauCeti.W1p volume (simplexOpen T) 2 := fun l ↦ cellGradInnerW1p T u (K (e l))
  have hterm : ∀ l : Fin d,
      ∫ x in simplexOpen T,
          (fderiv ℝ χ x (e l) * TauCeti.W1p.value (wl l) x +
            χ x * ⟪e l, TauCeti.W1p.gradient (wl l) x⟫) =
        ∑ i : Fin (d + 1), ⟪e l, simplexOutwardNormal T i⟫ * ∫ x in simplexFace T i,
          χ x * (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i (wl l) x) ∂μHE[d - 1] := fun l ↦ by
    have hgg := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
      (p := 2) (F := Euc[d]) ENNReal.ofNat_ne_top (norm_simplexOutwardNormal T)
      (pairwise_ne_simplexOutwardNormal T) (isBounded_openPolyhedron_simplex T) (wl l) hχ (e l)
    change ∫ x in TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T), _ = _
    refine hgg.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine congrArg (⟪e l, simplexOutwardNormal T i⟫ * ·) ?_
    simp only [simplexFace_eq_polyhedronFacet, finrank_euclideanSpace_fin]
  have hlin_comb_i : ∀ i : Fin (d + 1),
      ∑ l : Fin d, ⟪e l, simplexOutwardNormal T i⟫ • wl l =
        cellGradInnerW1p T u (K (simplexOutwardNormal T i)) := fun i ↦ by
    apply TauCeti.W1p.ext_value
    rw [← TauCeti.W1p.valueL_apply, map_sum, ← TauCeti.W1p.valueL_apply]
    simp only [map_smul, TauCeti.W1p.valueL_apply]
    apply Lp.ext
    have hnu : simplexOutwardNormal T i = ∑ l : Fin d, ⟪e l, simplexOutwardNormal T i⟫ • e l := by
      ext j; simp [e, EuclideanSpace.inner_single_left, WithLp.ofLp_sum, Pi.single_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
        (fun l ↦ ⟪e l, simplexOutwardNormal T i⟫ • TauCeti.W1p.value (wl l)),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin d))).mpr
        (fun l _ ↦ Lp.coeFn_smul ⟪e l, simplexOutwardNormal T i⟫ (TauCeti.W1p.value (wl l))),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin d))).mpr
        (fun l _ ↦ value_cellGradInnerW1p_ae T u (K (e l))),
      value_cellGradInnerW1p_ae T u (K (simplexOutwardNormal T i))] with x hsum hsmul hwl h0
    rw [hsum, h0]
    conv_rhs => rhs; rw [hnu, map_sum]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_right, hsmul l (Finset.mem_univ l), Pi.smul_apply, smul_eq_mul]
    dsimp only [wl]
    rw [hwl l (Finset.mem_univ l)]
  have : IsFiniteMeasure (volume.restrict (simplexOpen T : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T).measure_lt_top⟩
  have hK_cont : IsCompact T.closedInterior := isCompact_closedInterior T
  obtain ⟨M_c, hMc⟩ := hK_cont.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨M_d, hMd⟩ := hK_cont.exists_bound_of_continuousOn
    ((hχ.continuous_fderiv one_ne_zero).continuousOn)
  have hint_l : ∀ l : Fin d, Integrable (fun x ↦ fderiv ℝ χ x (e l) * TauCeti.W1p.value (wl l) x +
      χ x * ⟪e l, TauCeti.W1p.gradient (wl l) x⟫) (volume.restrict (simplexOpen T)) := fun l ↦ by
    have hfd_mem : MemLp (fun x ↦ fderiv ℝ χ x (e l)) 2 (volume.restrict (simplexOpen T)) :=
      MemLp.of_bound
        (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
        (M_d * ‖e l‖)
        ((ae_restrict_iff' (simplexOpen T).isOpen.measurableSet).mpr (.of_forall fun x hx ↦
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hMd x (interior_subset ((coe_simplexOpen T).symm ▸ hx))) (norm_nonneg _))))
    have hχ_mem : MemLp χ 2 (volume.restrict (simplexOpen T)) :=
      MemLp.of_bound hχ.continuous.aestronglyMeasurable M_c
        ((ae_restrict_iff' (simplexOpen T).isOpen.measurableSet).mpr (.of_forall fun x hx ↦
          hMc x (interior_subset ((coe_simplexOpen T).symm ▸ hx))))
    have h1 := hfd_mem.integrable_mul (Lp.memLp (TauCeti.W1p.value (wl l)))
    have h2 := hχ_mem.integrable_mul ((Lp.memLp (TauCeti.W1p.gradient (wl l))).const_inner (e l))
    exact h1.add h2
  have hlhs_sum : ∑ l : Fin d, ∫ x in simplexOpen T,
        (fderiv ℝ χ x (e l) * TauCeti.W1p.value (wl l) x +
          χ x * ⟪e l, TauCeti.W1p.gradient (wl l) x⟫) =
      ∫ x in simplexOpen T,
        (⟪K (TauCeti.W1p.gradient u1 x), gradient χ x⟫ + χ x * cellWeakDivKGrad K T u x) := by
    rw [← integral_finset_sum_local Finset.univ fun l _ ↦ hint_l l]
    refine integral_congr_ae ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin d))).mpr
        (fun l _ ↦ value_cellGradInnerW1p_ae T u (K (e l))),
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin d))).mpr
        (fun l _ ↦ gradient_cellGradInnerW1p_ae T u (K (e l)) (e l))] with x hval hgrad
    have hfd_grad : ∀ l, fderiv ℝ χ x (e l) = ⟪gradient χ x, e l⟫ := fun l ↦ by
      have hg := (hχ.differentiable one_ne_zero x).hasGradientAt
      rw [hg.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    calc ∑ l : Fin d, (fderiv ℝ χ x (e l) * TauCeti.W1p.value (wl l) x +
          χ x * ⟪e l, TauCeti.W1p.gradient (wl l) x⟫)
        = ∑ l : Fin d, (⟪TauCeti.W1p.gradient u1 x, K (e l)⟫ * ⟪gradient χ x, e l⟫ +
            χ x * ⟪K (e l), TauCeti.Wkp.iteratedGradient 1 u x (e l)⟫) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hfd_grad l, hval l (Finset.mem_univ l), hgrad l (Finset.mem_univ l),
            real_inner_comm (TauCeti.Wkp.iteratedGradient 1 u x (e l)) (K (e l)), mul_comm]
      _ = (∑ l : Fin d, ⟪TauCeti.W1p.gradient u1 x, K (e l)⟫ * ⟪gradient χ x, e l⟫) +
            χ x * ∑ l : Fin d, ⟪K (e l), TauCeti.Wkp.iteratedGradient 1 u x (e l)⟫ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ⟪K (TauCeti.W1p.gradient u1 x), gradient χ x⟫ + χ x * cellWeakDivKGrad K T u x := by
          rw [← inner_symm_eq_sum_single K hK]; rfl
  have hrhs_sum : ∑ l : Fin d, ∑ i : Fin (d + 1), ⟪e l, simplexOutwardNormal T i⟫ *
        ∫ x in simplexFace T i, χ x * (TauCeti.W1p.polyhedronFacetTrace (p := 2)
          ENNReal.ofNat_ne_top (isBounded_simplexOpen T) i (wl l) x) ∂μHE[d - 1] =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
        χ x * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact euclideanHausdorffMeasure_simplexFace_lt_top T i⟩
    have hχ_face : MemLp χ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) :=
      MemLp.of_bound hχ.continuous.aestronglyMeasurable M_c
        ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall fun x hx ↦
          hMc x hx.1))
    have hint_f : ∀ l : Fin d, Integrable (fun x ↦ ⟪e l, simplexOutwardNormal T i⟫ *
        (χ x * (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T) i (wl l) x)))
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) := fun l ↦ by
      have hwl_mem : MemLp (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T) i (wl l) : Euc[d] → ℝ) 2
          ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) := by
        rw [← BrokenH1Fun.measure_facet_eq T i]; exact Lp.memLp _
      exact ((hχ_face.integrable_mul hwl_mem).const_mul _).congr (.of_forall fun _ ↦ rfl)
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum_local Finset.univ fun l _ ↦ hint_f l]
    have htr_eq : TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T u (K (simplexOutwardNormal T i))) =
        ∑ l : Fin d, ⟪e l, simplexOutwardNormal T i⟫ •
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i (wl l) := by
      rw [← hlin_comb_i i, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ map_smul _ _ _
    have htr_ae : (cellNormalFluxTrace K T i u : Euc[d] → ℝ) =ᵐ[
        (μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)]
        fun x ↦ ∑ l : Fin d, ⟪e l, simplexOutwardNormal T i⟫ *
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i (wl l) x) := by
      rw [← BrokenH1Fun.measure_facet_eq T i]
      have hcoe := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
        (fun l ↦ ⟪e l, simplexOutwardNormal T i⟫ •
          TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i (wl l))
      filter_upwards [hcoe, (Filter.eventually_all_finset (Finset.univ : Finset (Fin d))).mpr
        (fun l _ ↦ Lp.coeFn_smul ⟪e l, simplexOutwardNormal T i⟫
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i (wl l)))] with x hx hsmul
      change (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T u (K (simplexOutwardNormal T i))) :
        Euc[d] → ℝ) x = _
      rw [htr_eq, hx]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hsmul l (Finset.mem_univ l), Pi.smul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [htr_ae] with x hx
    rw [hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← hlhs_sum, ← hrhs_sum]
  exact Finset.sum_congr rfl fun l _ ↦ hterm l

/-- Cellwise `W^{2,2}` integration by parts against any `φ ∈ W^{1,2}(simplexOpen T)`. -/
theorem setIntegral_cell_inner_K_grad_eq (K : Euc[d] →L[ℝ] Euc[d])
    (hK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (T : MeshSimplex[d])
    (u : TauCeti.Wkp volume (simplexOpen T) 2 2) (φ : TauCeti.W1p volume (simplexOpen T) 2) :
    ∫ x in simplexOpen T,
        (⟪K (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u :
            TauCeti.W1p volume (simplexOpen T) 2) x), TauCeti.W1p.gradient φ x⟫ +
          TauCeti.W1p.value φ x * cellWeakDivKGrad K T u x) =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T) i φ x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := by
  have : IsFiniteMeasure (volume.restrict (simplexOpen T : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T).measure_lt_top⟩
  let u1 : TauCeti.W1p volume (simplexOpen T) 2 := TauCeti.Wkp.lowerOrder 1 u
  let Ku1 : Lp Euc[d] 2 (volume.restrict (simplexOpen T : Set Euc[d])) :=
    lpCompCLM K (TauCeti.W1p.gradient u1)
  let divLp : Lp ℝ 2 (volume.restrict (simplexOpen T : Set Euc[d])) :=
    (cellWeakDivKGrad_memLp K T u).toLp _
  let L_grad := (innerSL ℝ).lpPairing _ 2 2 Ku1
  let L_div := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ 2 2 divLp
  have hlhs_eq : ∀ w : TauCeti.W1p volume (simplexOpen T) 2,
      ∫ x in simplexOpen T, (⟪K (TauCeti.W1p.gradient u1 x), TauCeti.W1p.gradient w x⟫ +
          TauCeti.W1p.value w x * cellWeakDivKGrad K T u x) =
        L_grad (TauCeti.W1p.gradientL w) + L_div (TauCeti.W1p.valueL w) := fun w ↦ by
    simp only [TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
    rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral]
    rw [← integral_add
      (memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1
        (Lp.memLp Ku1) (Lp.memLp (TauCeti.W1p.gradient w)))
      (memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
        (Lp.memLp divLp) (Lp.memLp (TauCeti.W1p.value w)))]
    refine integral_congr_ae ?_
    filter_upwards [lpCompCLM_coeFn K (TauCeti.W1p.gradient u1),
      (cellWeakDivKGrad_memLp K T u).coeFn_toLp] with x hxK hxdiv
    rw [hxK, hxdiv, innerSL_apply_apply, ContinuousLinearMap.mul_apply']
    ring
  have hlhs_cont : Continuous fun w : TauCeti.W1p volume (simplexOpen T) 2 ↦
      ∫ x in simplexOpen T, (⟪K (TauCeti.W1p.gradient u1 x), TauCeti.W1p.gradient w x⟫ +
        TauCeti.W1p.value w x * cellWeakDivKGrad K T u x) := by
    simp_rw [hlhs_eq]
    exact (L_grad.continuous.comp (TauCeti.W1p.gradientL (mu := volume)
      (Omega := simplexOpen T) (p := 2)).continuous).add
      (L_div.continuous.comp (TauCeti.W1p.valueL (mu := volume)
        (Omega := simplexOpen T) (p := 2)).continuous)
  have hfacet_cont : ∀ i : Fin (d + 1),
      Continuous fun w : TauCeti.W1p volume (simplexOpen T) 2 ↦
        ∫ x in simplexFace T i, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T) i w x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := by
    intro i
    let tr := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T) i
    let flx : Lp ℝ 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T i)) :=
      (cellNormalFluxTrace_memLp K T i u).toLp _
    let flx' : Lp ℝ 2 ((μHE[Module.finrank ℝ Euc[d] - 1] : Measure Euc[d]).restrict
        (TauCeti.polyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i)) :=
      (show MemLp (cellNormalFluxTrace K T i u) 2 _ by
        rw [BrokenH1Fun.measure_facet_eq T i]; exact cellNormalFluxTrace_memLp K T i u).toLp _
    let L_i := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ 2 2 flx'
    have hL_eq : ∀ w : TauCeti.W1p volume (simplexOpen T) 2,
        ∫ x in simplexFace T i, tr w x * cellNormalFluxTrace K T i u x ∂μHE[d - 1] =
          L_i (tr w) := fun w ↦ by
      rw [← BrokenH1Fun.measure_facet_eq T i]
      change _ = ((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ 2 2 flx') (tr w)
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      have hflx_ae : (flx' : Euc[d] → ℝ) =ᵐ[
          (μHE[Module.finrank ℝ Euc[d] - 1] : Measure Euc[d]).restrict
            (TauCeti.polyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i)]
          cellNormalFluxTrace K T i u :=
        MemLp.coeFn_toLp _
      filter_upwards [hflx_ae] with x hx
      rw [ContinuousLinearMap.mul_apply', hx, mul_comm]
    have hfun : (fun w : TauCeti.W1p volume (simplexOpen T) 2 ↦
        ∫ x in simplexFace T i, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T) i w x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1]) =
        fun w ↦ L_i (tr w) := funext hL_eq
    rw [hfun]
    exact L_i.continuous.comp tr.continuous
  have hrhs_cont : Continuous fun w : TauCeti.W1p volume (simplexOpen T) 2 ↦
      ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T) i w x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := by
    have : ∀ s : Finset (Fin (d + 1)), Continuous fun w : TauCeti.W1p volume (simplexOpen T) 2 ↦
        ∑ i ∈ s, ∫ x in simplexFace T i,
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i w x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hfacet_cont a).add ih
    exact this Finset.univ
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
    (F := Euc[d]) (p := 2) ENNReal.ofNat_ne_top
    (ν := simplexOutwardNormal T) (c := simplexFacetThreshold T) (isBounded_simplexOpen T)
  refine DenseRange.induction_on hd φ (isClosed_eq hlhs_cont hrhs_cont) fun ψ ↦ ?_
  let wψ := TauCeti.W1p.restrictL (le_top : simplexOpen T ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  have hval_ψ : (TauCeti.W1p.value wψ : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T : Set Euc[d])] (ψ : Euc[d] → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
      (U := simplexOpen T) (p := 2) le_top ψ
  have hgrad_ψ : (TauCeti.W1p.gradient wψ : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (simplexOpen T : Set Euc[d])] ∇ (ψ : Euc[d] → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae le_top _).trans <| by
      refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ
  have hlhs_ψ : ∫ x in simplexOpen T, (⟪K (TauCeti.W1p.gradient u1 x),
        TauCeti.W1p.gradient wψ x⟫ + TauCeti.W1p.value wψ x * cellWeakDivKGrad K T u x) =
      ∫ x in simplexOpen T, (⟪K (TauCeti.W1p.gradient u1 x),
        gradient (ψ : Euc[d] → ℝ) x⟫ + ψ x * cellWeakDivKGrad K T u x) :=
    integral_congr_ae (by filter_upwards [hval_ψ, hgrad_ψ] with x hv hg; rw [hv, hg])
  have hrhs_ψ : ∀ i : Fin (d + 1),
      ∫ x in simplexFace T i, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i wψ x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1] =
      ∫ x in simplexFace T i, ψ x * cellNormalFluxTrace K T i u x ∂μHE[d - 1] := fun i ↦ by
    have htr_ψ := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2)
      ENNReal.ofNat_ne_top (isBounded_simplexOpen T) i ψ.continuous.continuousOn hval_ψ
    rw [← BrokenH1Fun.measure_facet_eq T i]
    exact integral_congr_ae (by filter_upwards [htr_ψ] with x hx; rw [hx])
  calc ∫ x in simplexOpen T, (⟪K (TauCeti.W1p.gradient u1 x), TauCeti.W1p.gradient wψ x⟫ +
          TauCeti.W1p.value wψ x * cellWeakDivKGrad K T u x)
      = ∫ x in simplexOpen T, (⟪K (TauCeti.W1p.gradient u1 x), gradient (ψ : Euc[d] → ℝ) x⟫ +
          ψ x * cellWeakDivKGrad K T u x) := hlhs_ψ
    _ = ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
          ψ x * cellNormalFluxTrace K T i u x ∂μHE[d - 1] :=
        setIntegral_cell_inner_K_grad_contDiff K hK T u (ψ.contDiff.of_le (by simp))
    _ = ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T) i wψ x) * cellNormalFluxTrace K T i u x ∂μHE[d - 1] :=
        Finset.sum_congr rfl fun i _ ↦ (hrhs_ψ i).symm

end CellwiseW22IBP

/-! ### 2. Weak-Solution PDE Residual, Interior Flux Continuity, and Neumann Flux -/

section WeakSolutionConsistency

variable {d : ℕ} [NeZero d]

/-- Half-space ball neighborhood of an interior point of a simplex facet. -/
theorem exists_ball_halfSpace_openSimplexFace (T : MeshSimplex[d]) (i : Fin (d + 1))
    {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace T i) :
    ∃ δ > 0, (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ < ⟪x₀, simplexOutwardNormal T i⟫ →
          z ∈ interior T.closedInterior) ∧
      (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ ≤ ⟪x₀, simplexOutwardNormal T i⟫ → z ∈ T.closedInterior) := by
  have hx₀_p : x₀ ∈ TauCeti.openPolyhedronFacet (simplexOutwardNormal T)
      (simplexFacetThreshold T) i := openSimplexFace_eq_openPolyhedronFacet T i ▸ hx₀
  obtain ⟨δ, hδ, hopen, hfront⟩ := TauCeti.exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T) (simplexFacetThreshold T) hx₀_p
  have hxc : ⟪x₀, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i := hx₀_p.2.1
  refine ⟨δ, hδ, fun z hz hlt ↦ ?_, fun z hz hle ↦ ?_⟩
  · rw [interior_closedInterior_eq_openPolyhedron]
    exact ((Set.ext_iff.mp hopen z).mpr ⟨hxc ▸ hlt, hz⟩).1
  · rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset ((interior_closedInterior_eq_openPolyhedron T).symm ▸
        ((Set.ext_iff.mp hopen z).mpr ⟨hxc ▸ hlt, hz⟩).1)
    · rw [← closure_interior_closedInterior T, interior_closedInterior_eq_openPolyhedron]
      exact frontier_subset_closure (((Set.ext_iff.mp hfront z).mpr
        ⟨TauCeti.mem_polyhedronHyperplane_iff.mpr (heq.trans hxc), hz⟩).1)

private lemma exists_simplexFace_eq_of_mem_openSimplexFace
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {T T' : MeshSimplex[d]} (hT : T ∈ mesh) (hT' : T' ∈ mesh) (hne : T' ≠ T)
    {i : Fin (d + 1)} {x₀ : Euc[d]} (hx₀ : x₀ ∈ openSimplexFace T i)
    (hx₀' : x₀ ∈ T'.closedInterior) :
    ∃ i' : Fin (d + 1), simplexFace T i = simplexFace T' i' := by
  have hx₀_T : x₀ ∈ T.closedInterior := (mem_closedInterior_iff_barycentricCoord_nonneg T x₀).mpr
    fun j ↦ if hj : j = i then hj ▸ hx₀.1.ge else (hx₀.2 j hj).le
  have hx₀_hull : x₀ ∈ convexHull ℝ (Set.range T.points ∩ Set.range T'.points) :=
    (hface hT hT') ▸ ⟨hx₀_T, hx₀'⟩
  have hvert : ∀ j : Fin (d + 1), j ≠ i → T.points j ∈ Set.range T'.points := fun j hj ↦ by
    by_contra hnot
    have hsub : Set.range T.points ∩ Set.range T'.points ⊆
        {y : Euc[d] | barycentricCoord T j y = 0} := by
      rintro y ⟨⟨k, rfl⟩, hy'⟩
      have hkj : k ≠ j := fun h ↦ hnot (h ▸ hy')
      simp [barycentricCoord_apply_vertex, hkj.symm]
    have hconv : Convex ℝ {y : Euc[d] | barycentricCoord T j y = 0} := by
      intro y₁ hy₁ y₂ hy₂ a b _ _ hab
      change barycentricCoord T j (a • y₁ + b • y₂) = 0
      have haff := Finset.univ.map_affineCombination ![y₁, y₂] ![a, b] (by simp [hab])
        (barycentricCoord T j)
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab]),
        Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab])] at haff
      change barycentricCoord T j y₁ = 0 at hy₁
      change barycentricCoord T j y₂ = 0 at hy₂
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Function.comp_apply, hy₁, hy₂, smul_zero, add_zero] at haff
      exact haff
    exact (hx₀.2 j hj).ne' (convexHull_min hsub hconv hx₀_hull)
  have hi_not : T.points i ∉ Set.range T'.points := by
    intro hi_mem
    have hsub_range : Set.range T.points ⊆ Set.range T'.points := by
      rintro y ⟨j, rfl⟩
      by_cases hj : j = i
      · exact hj ▸ hi_mem
      · exact hvert j hj
    have hsub_closed : T.closedInterior ⊆ T'.closedInterior := by
      rw [← T.convexHull_eq_closedInterior, ← T'.convexHull_eq_closedInterior]
      exact convexHull_mono hsub_range
    obtain ⟨z, hz⟩ := nonempty_interior_closedInterior T
    exact Set.disjoint_left.mp (hmesh.disjoint_interior hT hT' hne.symm) hz
      (interior_mono hsub_closed hz)
  choose f hf using fun j : {k : Fin (d + 1) // k ≠ i} ↦ hvert j.1 j.2
  have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext <|
    T.independent.injective ((hf a).symm.trans (by rw [hab, hf b]))
  let S : Finset (Fin (d + 1)) := Finset.univ.image f
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ hf_inj]
    change Fintype.card { k : Fin (d + 1) // k ≠ i } = d
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hc1 : Fintype.card { x : Fin (d + 1) // x = i } = 1 := Fintype.card_unique
    omega
  have hS_ne : S ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h; rw [hS_card, Finset.card_fin] at this; omega
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (d + 1), i' ∉ S := by
    by_contra hall; push Not at hall; exact hS_ne (Finset.eq_univ_iff_forall.mpr hall)
  have hi'_not : T'.points i' ∉ Set.range T.points := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · exact hi_not ⟨i', hji ▸ hj.symm⟩
    · exact hi' (Finset.mem_image.mpr ⟨⟨j, hji⟩, Finset.mem_univ _,
        T'.independent.injective ((hf ⟨j, hji⟩).trans hj)⟩)
  have hrange_eq : Set.range T.points ∩ Set.range T'.points =
      T.points '' {j : Fin (d + 1) | j ≠ i} := by
    ext y; constructor
    · rintro ⟨⟨j, rfl⟩, hy'⟩
      exact ⟨j, fun h ↦ hi_not (h ▸ hy'), rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hvert j hj⟩
  have hrange_eq' : Set.range T.points ∩ Set.range T'.points =
      T'.points '' {k : Fin (d + 1) | k ≠ i'} := by
    ext y; constructor
    · rintro ⟨hy, ⟨k, rfl⟩⟩
      exact ⟨k, fun h ↦ hi'_not (h ▸ hy), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hkS : k ∈ S := by
        have hSc : (Finset.univ.erase i').card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_fin]; omega
        have hsub : S ⊆ Finset.univ.erase i' := fun m hm ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hi' (h ▸ hm), Finset.mem_univ m⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hSc])).symm ▸
          Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hkS
      exact ⟨⟨a.1, by rw [← ha, hf a]⟩, ⟨k, rfl⟩⟩
  have hsub_hull : ∀ (S₀ : MeshSimplex[d]) (m : Fin (d + 1)),
      simplexFace S₀ m = convexHull ℝ (S₀.points '' {j : Fin (d + 1) | j ≠ m}) := fun S₀ m ↦ by
    apply le_antisymm
    · intro y hy
      have hy_repr := barycentricCoord_repr S₀ y
      have hy_nn := (mem_closedInterior_iff_barycentricCoord_nonneg S₀ y).mp hy.1
      have hy_sum := sum_barycentricCoord S₀ y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hy.2, zero_add] at hy_sum
      rw [← hy_repr, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), hy.2, zero_smul, zero_add]
      have hcm := (Finset.univ.erase m).centerMass_mem_convexHull
        (s := S₀.points '' {j : Fin (d + 1) | j ≠ m})
        (fun j _ ↦ hy_nn j) (by linarith) (z := S₀.points)
        (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩)
      rw [Finset.centerMass_eq_of_sum_1 _ _ hy_sum] at hcm
      exact hcm
    · refine convexHull_min ?_ ((S₀.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _).inter ?_)
      · rintro y ⟨j, hj, rfl⟩; exact mem_simplexFace_vertex_of_ne S₀ hj
      · intro y₁ hy₁ y₂ hy₂ a b _ _ hab
        change barycentricCoord S₀ m (a • y₁ + b • y₂) = 0
        have haff := Finset.univ.map_affineCombination ![y₁, y₂] ![a, b] (by simp [hab])
          (barycentricCoord S₀ m)
        rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab]),
          Finset.affineCombination_eq_linear_combination _ _ _ (by simp [hab])] at haff
        change barycentricCoord S₀ m y₁ = 0 at hy₁
        change barycentricCoord S₀ m y₂ = 0 at hy₂
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Function.comp_apply, hy₁, hy₂, smul_zero, add_zero] at haff
        exact haff
  refine ⟨i', ?_⟩
  rw [hsub_hull T i, ← hrange_eq, hrange_eq', ← hsub_hull T' i']

/-- For a conforming face-to-face mesh, no other mesh cell `T' ≠ T` intersects
`openSimplexFace T i` when `(T, i)` is a boundary facet. -/
theorem disjoint_closedInterior_openSimplexFace_of_mem_boundary
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {T T' : MeshSimplex[d]} (hT : T ∈ mesh) (hT' : T' ∈ mesh) (hne : T' ≠ T)
    {i : Fin (d + 1)} (hb : (T, i) ∈ boundaryMeshFacets Ω mesh) :
    Disjoint T'.closedInterior (openSimplexFace T i) := by
  rw [Set.disjoint_left]
  intro x hxT' hxopen
  obtain ⟨i', hfeq⟩ := exists_simplexFace_eq_of_mem_openSimplexFace
    hmesh hface hT hT' hne hxopen hxT'
  have hneg := simplexOutwardNormal_eq_neg_of_simplexFace_eq
    (hmesh.disjoint_interior hT hT' hne.symm) hfeq
  have hx_face' : x ∈ simplexFace T' i' := by
    rw [← hfeq]
    exact ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun j ↦
      if hj : j = i then hj ▸ hxopen.1.ge else (hxopen.2 j hj).le, hxopen.1⟩
  have hfb_pos : 0 < simplexFaceBubble T i x := simplexFaceBubble_pos_of_mem_openSimplexFace hxopen
  rw [simplexFaceBubble_eq_of_simplexFace_eq hfeq (hfeq ▸ hx_face'),
    simplexFaceBubble_apply] at hfb_pos
  have hxopen' : x ∈ openSimplexFace T' i' := by
    refine ⟨hx_face'.2, fun j hj ↦ ?_⟩
    have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T' x).mp hx_face'.1 j
    exact lt_of_le_of_ne hnn fun h0 ↦ hfb_pos.ne'
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0.symm)
  obtain ⟨δ₁, hδ₁, -, hc₁⟩ := exists_ball_halfSpace_openSimplexFace T i hxopen
  obtain ⟨δ₂, hδ₂, -, hc₂⟩ := exists_ball_halfSpace_openSimplexFace T' i' hxopen'
  have hball_sub : Metric.ball x (min δ₁ δ₂) ⊆ closure Ω := fun z hz ↦ by
    rcases le_or_gt ⟪z, simplexOutwardNormal T i⟫ ⟪x, simplexOutwardNormal T i⟫ with hle | hgt
    · exact hmesh.closedInterior_subset_closure hT
        (hc₁ z (Metric.ball_subset_ball (min_le_left _ _) hz) hle)
    · exact hmesh.closedInterior_subset_closure hT'
        (hc₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)
          (by rw [show simplexOutwardNormal T' i' = -simplexOutwardNormal T i by
            rw [← neg_neg (simplexOutwardNormal T' i'), ← hneg],
            inner_neg_right, inner_neg_right]; linarith))
  have hx_int : x ∈ Ω := hmesh.interior_closure ▸ mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds x (lt_min hδ₁ hδ₂)) hball_sub)
  exact (hmesh.isOpen.frontier_eq ▸ (mem_boundaryMeshFacets_iff.mp hb).2 (hfeq ▸ hx_face')).2 hx_int

/-- If `uCells T ∈ W^{2,2}(T)` agrees with `u ∈ W^{1,2}(Ω)` in `L^2(T)`, then its order-1
restriction coincides with `(w1pToBrokenH1 hmesh u).cell T` in `W^{1,2}(T)`. -/
theorem lowerOrder_uCells_eq_cell {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {T : {S // S ∈ mesh}} (uT : TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huT : (TauCeti.Wkp.value 2 uT : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
      (TauCeti.W1p.value u : Euc[d] → ℝ)) :
    (TauCeti.Wkp.lowerOrder 1 uT : TauCeti.W1p volume (simplexOpen T.1) 2) =
      (w1pToBrokenH1 hmesh u).cell T := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have h1 : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 uT :
      TauCeti.W1p volume (simplexOpen T.1) 2) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)] (TauCeti.Wkp.value 2 uT : Euc[d] → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (simplexOpen T.1)) ↦
      (f : Euc[d] → ℝ)) (TauCeti.Wkp.value_lowerOrder_one uT))
  have h2 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ) := by
    rw [w1pToBrokenH1_cell]
    exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
  exact h1.trans (huT.trans h2.symm)

/-- Embed a smooth compactly supported function `ψ` into `W^{1,2}(Ω)`. -/
def testFunToW1p {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (ψ : Euc[d] → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  TauCeti.W1p.restrictL (le_top : (⟨Ω, hmesh.isOpen⟩ : Opens Euc[d]) ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩)

omit [NeZero d] in
/-- `testFunToW1p` agrees a.e. with `ψ` on `Ω`. -/
theorem testFunToW1p_value_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (ψ : Euc[d] → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    (TauCeti.W1p.value (testFunToW1p hmesh ψ hψ_diff hψ_supp) : Euc[d] → ℝ) =ᵐ[
      volume.restrict Ω] ψ :=
  TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (U := ⟨Ω, hmesh.isOpen⟩) (p := 2)
    le_top ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩

/-- Cellwise `W^{1,2}` restriction of `testFunToW1p` agrees a.e. with `ψ`. -/
theorem testFunToW1p_cell_value_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (ψ : Euc[d] → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (T : {S // S ∈ mesh}) :
    (TauCeti.W1p.value ((w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) :
      Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)] ψ := by
  have h1 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh
      (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)]
      (TauCeti.W1p.value (testFunToW1p hmesh ψ hψ_diff hψ_supp) : Euc[d] → ℝ) := by
    rw [w1pToBrokenH1_cell]
    exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) _
  have hsub : (simplexOpen T.1 : Set Euc[d]) ⊆ Ω := by
    rw [coe_simplexOpen]; exact hmesh.interior_subset T.2
  have h2 := (testFunToW1p_value_ae hmesh ψ hψ_diff hψ_supp).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  exact h1.trans h2

/-- Cellwise gradient of `testFunToW1p` agrees a.e. with `∇ ψ`. -/
theorem testFunToW1p_cell_grad_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (ψ : Euc[d] → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (T : {S // S ∈ mesh}) :
    (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict (simplexOpen T.1)] ∇ ψ := by
  have hcell : (w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T =
      TauCeti.W1p.restrictL (le_top : simplexOpen T.1 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩) := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have h1 := testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T
    have h2 := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (U := simplexOpen T.1)
      (p := 2) le_top ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩
    exact h1.trans h2.symm
  rw [hcell]
  refine (TauCeti.W1p.gradient_restrictL_ae le_top _).trans ?_
  refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
  exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2
    ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩

/-- Facet trace of `testFunToW1p` agrees `H^{d-1}`-a.e. with `ψ`. -/
theorem testFunToW1p_facetTrace_ae {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (ψ : Euc[d] → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (T : {S // S ∈ mesh}) (i : Fin (d + 1)) :
    (w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).facetTrace T i =ᵐ[
      (μHE[d - 1]).restrict (simplexFace T.1 i)] ψ := by
  have hcell : (w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T =
      TauCeti.W1p.restrictL (le_top : simplexOpen T.1 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩) := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have h1 := testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T
    have h2 := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (U := simplexOpen T.1)
      (p := 2) le_top ⟨ψ, hψ_diff, hψ_supp, subset_univ _⟩
    exact h1.trans h2.symm
  change (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i
    ((w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).cell T) : Euc[d] → ℝ) =ᵐ[_] ψ
  rw [← BrokenH1Fun.measure_facet_eq T.1 i]
  exact TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (isBounded_simplexOpen T.1) i hψ_diff.continuous.continuousOn
    (testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T)

/-- If `ψ` vanishes on every Dirichlet facet, `testFunToW1p ψ` belongs to
`dirichletZeroSubmodule`. -/
theorem testFunToW1p_mem_dirichletZero {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (ψ : Euc[d] → ℝ) (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_dir : ∀ b ∈ Γ_D, ∀ x ∈ simplexFace b.1 b.2, ψ x = 0) :
    testFunToW1p hmesh ψ hψ_diff hψ_supp ∈ dirichletZeroSubmodule hmesh hpart := by
  intro b
  have htr := testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp
    ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩ b.1.2
  filter_upwards [htr, ae_restrict_mem (measurableSet_simplexFace b.1.1 b.1.2)] with x hx hxmem
  rw [hx, hψ_dir b.1 b.2 x hxmem]; rfl

private lemma memLp_const_mul_coeFn {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (c : ℝ) (u : Lp ℝ 2 μ) : MemLp (fun x ↦ c * (u : E → ℝ) x) 2 μ := by
  simpa [smul_eq_mul] using (Lp.memLp u).const_mul c

/-- **Elementwise strong PDE residual**: if `u` is a weak solution and `uCells T ∈ W^{2,2}(T)`
matches `u` on `T`, then `μ * u - div(K_T ∇u) = f` a.e. on `simplexOpen T`. -/
theorem ae_eq_cellWeakDivKGrad_of_isWeakSolution {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (huCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ))
    (T₀ : {S // S ∈ mesh}) :
    (fun x ↦ data.μ * (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x -
        cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x) =ᵐ[
      volume.restrict (simplexOpen T₀.1)] data.f := by
  have : IsFiniteMeasure (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpen T₀.1).measure_lt_top⟩
  let res : Euc[d] → ℝ := fun x ↦
    data.μ * (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x -
      cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x - data.f x
  have hres_mem : MemLp res 2 (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
    ((memLp_const_mul_coeFn data.μ (TauCeti.Wkp.value 2 (uCells T₀))).sub
      (cellWeakDivKGrad_memLp (data.cellK T₀.1) T₀.1 (uCells T₀))).sub
      (data.hf.mono_measure (Measure.restrict_mono (by
        rw [coe_simplexOpen]; exact hmesh.interior_subset T₀.2) le_rfl))
  have hres_loc : LocallyIntegrableOn res (simplexOpen T₀.1 : Set Euc[d]) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hres_mem.integrable (by norm_num)).locallyIntegrable
  have hint0 : ∀ ψ : Euc[d] → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (simplexOpen T₀.1 : Set Euc[d]) →
      ∫ x, ψ x • res x = 0 := by
    intro ψ hψ_diff hψ_supp hψ_sub
    have hψ_dir : ∀ b ∈ Γ_D, ∀ x ∈ simplexFace b.1 b.2, ψ x = 0 := fun b hb x hx ↦ by
      by_contra hne
      have hx_sub := hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne))
      rw [coe_simplexOpen] at hx_sub
      exact (hmesh.isOpen.frontier_eq ▸
        (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).2 hx).2
        (hmesh.interior_subset T₀.2 hx_sub)
    let φ := testFunToW1p hmesh ψ hψ_diff hψ_supp
    have hweak := hu.2 φ (testFunToW1p_mem_dirichletZero hmesh hpart ψ hψ_diff hψ_supp hψ_dir)
    have hcell_0 : ∀ T : {S // S ∈ mesh}, T ≠ T₀ →
        EqOn ψ 0 (interior T.1.closedInterior) := fun T hne x hx ↦ by
      by_contra hne0
      have hx_sub := hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))
      rw [coe_simplexOpen] at hx_sub
      exact Set.disjoint_left.mp (hmesh.disjoint_interior T.2 T₀.2 (Subtype.coe_ne_coe.mpr hne))
        hx hx_sub
    have hface_0 : ∀ i : Fin (d + 1), EqOn ψ 0 (simplexFace T₀.1 i) := fun i x hx ↦ by
      by_contra hne0
      have hx_sub := hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))
      rw [coe_simplexOpen, interior_closedInterior_eq_openPolyhedron,
        TauCeti.mem_openPolyhedron_iff] at hx_sub
      exact (hx_sub i).ne ((TauCeti.mem_polyhedronFacet_iff.mp
        (simplexFace_eq_polyhedronFacet T₀.1 i ▸ hx)).2)
    have hint_lhs : contBilinear data hmesh u φ =
        ∫ x in simplexOpen T₀.1,
          (data.μ * (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x * ψ x +
            ⟪data.cellK T₀.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) x),
              ∇ ψ x⟫) := by
      have hcb_eq : contBilinear data hmesh u φ =
          ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            (data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) x *
                TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
              ⟪data.cellK T.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x),
                TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) x⟫) := rfl
      rw [hcb_eq]
      rw [Finset.sum_eq_single T₀]
      · have hu2 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₀) : Euc[d] → ℝ) =ᵐ[
            volume.restrict (simplexOpen T₀.1)] (TauCeti.W1p.value u : Euc[d] → ℝ) := by
          rw [w1pToBrokenH1_cell]
          exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T₀.2) u
        rw [← coe_simplexOpen]
        refine integral_congr_ae ?_
        filter_upwards [huCells T₀, hu2,
          testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T₀,
          testFunToW1p_cell_grad_ae hmesh ψ hψ_diff hψ_supp T₀] with x hu1 hux hv hg
        rw [hux, ← hu1, hv, hg, mul_assoc]
      · intro T _ hTne
        have hval0 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → ℝ) =ᵐ[
            volume.restrict (interior T.1.closedInterior)] 0 := by
          have hv := testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T
          have hmem_int : ∀ᵐ x ∂(volume.restrict (simplexOpen T.1 : Set Euc[d])),
              x ∈ interior T.1.closedInterior := by
            rw [coe_simplexOpen T.1]; exact ae_restrict_mem isOpen_interior.measurableSet
          rw [← coe_simplexOpen T.1]
          filter_upwards [hv, hmem_int] with x hx hxm
          rw [hx]; exact hcell_0 T hTne hxm
        have hgrad0 : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh φ).cell T) : Euc[d] → Euc[d]) =ᵐ[
            volume.restrict (interior T.1.closedInterior)] 0 := by
          have hg := testFunToW1p_cell_grad_ae hmesh ψ hψ_diff hψ_supp T
          have hmem_int : ∀ᵐ x ∂(volume.restrict (simplexOpen T.1 : Set Euc[d])),
              x ∈ interior T.1.closedInterior := by
            rw [coe_simplexOpen T.1]; exact ae_restrict_mem isOpen_interior.measurableSet
          rw [← coe_simplexOpen T.1]
          filter_upwards [hg, hmem_int] with x hx hxm
          rw [hx]
          have hzero : ψ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨interior T.1.closedInterior, isOpen_interior.mem_nhds hxm, hcell_0 T hTne⟩
          have hf0 : fderiv ℝ ψ x = 0 := by rw [hzero.fderiv_eq]; simp
          rw [gradient, hf0, LinearIsometryEquiv.map_zero]; rfl
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hval0, hgrad0] with x hv hg
        simp [hv, hg]
      · intro h; exact (h (Finset.mem_attach _ T₀)).elim
    have hint_rhs : contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ) =
        ∫ x in simplexOpen T₀.1, data.f x * ψ x := by
      have hcr_eq : contRhs data hmesh hpart (w1pToBrokenH1 hmesh φ) =
          (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x) +
            ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
              data.gN x * (w1pToBrokenH1 hmesh φ).facetTrace
                ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
                ∂μHE[d - 1] := rfl
      rw [hcr_eq]
      have h1 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh φ).cell T) x =
          ∫ x in simplexOpen T₀.1, data.f x * ψ x := by
        rw [Finset.sum_eq_single T₀]
        · rw [← coe_simplexOpen]
          refine integral_congr_ae ?_
          filter_upwards [testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T₀] with x hx
          rw [hx]
        · intro T _ hTne
          refine integral_eq_zero_of_ae ?_
          have hv := testFunToW1p_cell_value_ae hmesh ψ hψ_diff hψ_supp T
          have hmem_int : ∀ᵐ x ∂(volume.restrict (simplexOpen T.1 : Set Euc[d])),
              x ∈ interior T.1.closedInterior := by
            rw [coe_simplexOpen T.1]; exact ae_restrict_mem isOpen_interior.measurableSet
          rw [← coe_simplexOpen T.1]
          filter_upwards [hv, hmem_int] with x hx hxm
          rw [hx, hcell_0 T hTne hxm]; simp
        · intro h; exact (h (Finset.mem_attach _ T₀)).elim
      have h2 : ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
            data.gN x * (w1pToBrokenH1 hmesh φ).facetTrace
              ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
              ∂μHE[d - 1] = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ integral_eq_zero_of_ae ?_
        have htr := testFunToW1p_facetTrace_ae hmesh ψ hψ_diff hψ_supp
          ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2
        filter_upwards [htr, ae_restrict_mem (measurableSet_simplexFace b.1.1 b.1.2)]
          with x hx hxmem
        have hψ0 : ψ x = 0 := by
          by_contra hne0
          have hx_sub := hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0))
          rw [coe_simplexOpen] at hx_sub
          exact (hmesh.isOpen.frontier_eq ▸
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).2 hxmem).2
            (hmesh.interior_subset T₀.2 hx_sub)
        change data.gN x * (w1pToBrokenH1 hmesh (testFunToW1p hmesh ψ hψ_diff hψ_supp)).facetTrace
          ⟨b.1.1, _⟩ b.1.2 x = 0
        rw [hx, hψ0, mul_zero]
      rw [h1, h2, add_zero]
    have hibp := setIntegral_cell_inner_K_grad_contDiff (data.cellK T₀.1) (data.kSymm T₀.1 T₀.2)
      T₀.1 (uCells T₀) (hψ_diff.of_le (by simp))
    have hibp_rhs0 : ∑ i : Fin (d + 1), ∫ x in simplexFace T₀.1 i,
        ψ x * cellNormalFluxTrace (data.cellK T₀.1) T₀.1 i (uCells T₀) x ∂μHE[d - 1] = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_simplexFace T₀.1 i)] with x hx
      rw [hface_0 i hx]; simp
    rw [hibp_rhs0] at hibp
    have hgrad_eq : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) : Euc[d] → Euc[d]) =
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T₀) :
          TauCeti.W1p volume (simplexOpen T₀.1) 2) : Euc[d] → Euc[d]) := by
      rw [lowerOrder_uCells_eq_cell hmesh u (uCells T₀) (huCells T₀)]
    obtain ⟨M_ψ, hM_ψ⟩ := hψ_supp.exists_bound_of_continuous hψ_diff.continuous
    have hψ_mem : MemLp ψ 2 (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
      MemLp.of_bound hψ_diff.continuous.aestronglyMeasurable M_ψ (.of_forall hM_ψ)
    have hsub1 : Integrable (fun x ↦ data.μ *
        (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x * ψ x)
        (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
      ((memLp_const_mul_coeFn data.μ (TauCeti.Wkp.value 2 (uCells T₀))).integrable_mul hψ_mem).congr
        (.of_forall fun _ ↦ rfl)
    have hsub2 : Integrable (fun x ↦
        ⟪data.cellK T₀.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) x), ∇ ψ x⟫)
        (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) := by
      obtain ⟨M_g, hMg⟩ := (isCompact_closedInterior T₀.1).exists_bound_of_continuousOn
        ((hψ_diff.continuous_fderiv (by simp)).continuousOn)
      have hgradψ : MemLp (∇ ψ) 2 (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
        MemLp.of_bound
          (((InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
            (hψ_diff.continuous_fderiv (by simp))).aestronglyMeasurable) M_g
          ((ae_restrict_iff' (simplexOpen T₀.1).isOpen.measurableSet).mpr (.of_forall fun x hx ↦ by
            have hn : ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ := by
              rw [gradient, (InnerProductSpace.toDual ℝ Euc[d]).symm.norm_map]
            rw [hn]; exact hMg x (interior_subset ((coe_simplexOpen T₀.1).symm ▸ hx))))
      have hKgrad_coe := lpCompCLM_coeFn (data.cellK T₀.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀))
      let hgrad_lp := hgradψ.toLp (∇ ψ)
      have hgrad_ae := hgradψ.coeFn_toLp
      refine (L2.integrable_inner (lpCompCLM (data.cellK T₀.1)
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀))) hgrad_lp).congr ?_
      filter_upwards [hKgrad_coe, hgrad_ae] with x hx1 hx2
      rw [hx1, hx2]
    have hsub2' : Integrable (fun x ↦ ⟪data.cellK T₀.1
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells T₀) :
          TauCeti.W1p volume (simplexOpen T₀.1) 2) x), ∇ ψ x⟫)
        (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) := by
      simpa only [← hgrad_eq] using hsub2
    have hsub3 : Integrable (fun x ↦ ψ x * cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x)
        (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
      hψ_mem.integrable_mul (cellWeakDivKGrad_memLp _ _ _)
    have hlhs_simp : ∫ x in simplexOpen T₀.1,
          (data.μ * (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x * ψ x +
            ⟪data.cellK T₀.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) x),
              ∇ ψ x⟫) =
        ∫ x in simplexOpen T₀.1,
          (data.μ * (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x * ψ x -
            ψ x * cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x) := by
      rw [integral_add hsub1 hsub2, integral_sub hsub1 hsub3]
      have hibp' : ∫ x in simplexOpen T₀.1,
            ⟪data.cellK T₀.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₀) x), ∇ ψ x⟫ =
          - ∫ x in simplexOpen T₀.1,
            ψ x * cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x := by
        rw [hgrad_eq]; rw [integral_add hsub2' hsub3] at hibp; linarith
      rw [hibp']; ring
    rw [hint_lhs, hlhs_simp, hint_rhs] at hweak
    have hf_mem : MemLp data.f 2 (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) :=
      data.hf.mono_measure (Measure.restrict_mono (by
        rw [coe_simplexOpen]; exact hmesh.interior_subset T₀.2) le_rfl)
    have hif : Integrable (fun x ↦ ψ x * data.f x)
        (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) := hψ_mem.integrable_mul hf_mem
    have hzero : ∫ x in simplexOpen T₀.1, ψ x * res x = 0 := by
      have hsub13 : Integrable (fun x ↦ data.μ *
          (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x * ψ x -
          ψ x * cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x)
          (volume.restrict (simplexOpen T₀.1 : Set Euc[d])) := hsub1.sub hsub3
      have h0 : ∫ x in simplexOpen T₀.1,
          ((data.μ * (TauCeti.Wkp.value 2 (uCells T₀) : Euc[d] → ℝ) x * ψ x -
            ψ x * cellWeakDivKGrad (data.cellK T₀.1) T₀.1 (uCells T₀) x) -
            ψ x * data.f x) = 0 := by
        rw [integral_sub hsub13 hif, hweak]
        have : ∫ x in simplexOpen T₀.1, ψ x * data.f x =
            ∫ x in simplexOpen T₀.1, data.f x * ψ x :=
          integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
        linarith
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h0
      simp only [res]; ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simpa [smul_eq_mul] using hzero
    · intro x hx
      have h0 : ψ x = 0 := by
        by_contra hne0
        exact hx (hψ_sub (subset_tsupport ψ (Function.mem_support.mpr hne0)))
      simp [h0]
  have hae := (simplexOpen T₀.1).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hres_loc
    (fun g hg hgs hsub ↦ hint0 g hg hgs hsub)
  rw [Filter.EventuallyEq, ae_restrict_iff' (simplexOpen T₀.1).isOpen.measurableSet]
  filter_upwards [hae] with x hx hxm
  exact sub_eq_zero.mp (hx hxm)


end WeakSolutionConsistency

end Papers.arxiv_2611_13588
