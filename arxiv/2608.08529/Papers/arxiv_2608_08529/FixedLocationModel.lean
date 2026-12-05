module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.VarianceDecomposition

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fixed-Location Efron–Stein Model and Regular Vertex Configurations

This module defines the deterministic-vertex-location probability space (`BRGGFixedSample`,
`brggFixedMeasure`, `brggZMeasure`), establishes the Efron–Stein variance inequality over
`EdgeIdx n` (`variance_tauFixed_le_efronStein`), and formalizes deterministic grid regularity
(`IsRegularVertexConfig`), its non-vacuity witness (`exists_isRegularVertexConfig`), and
geometric neighborhood cardinality bounds (`geomNeighbors_card_bounds`) supporting the remark
following **Theorem 2** (`max_wt_mst15.tex:661`) of Ghurumuruhan Ganesan, *Maximum Spanning
Trees of Random Geometric Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`).

## Main declarations

* `Papers.arxiv_2608_08529.BRGGFixedSample`,
  `Papers.arxiv_2608_08529.brggFixedMeasure`,
  `Papers.arxiv_2608_08529.brggZMeasure`,
  `Papers.arxiv_2608_08529.integral_indicator_z_mul_weight_fixed`,
  `Papers.arxiv_2608_08529.tauFixed`,
  `Papers.arxiv_2608_08529.tauFixedRemEdge`,
  `Papers.arxiv_2608_08529.variance_tauFixed_le_efronStein`: fixed-location product probability
  space over `EdgeIdx n`, decoupling helpers, and Efron–Stein variance inequality.
* `Papers.arxiv_2608_08529.IsRegularVertexConfig`,
  `Papers.arxiv_2608_08529.exists_isRegularVertexConfig`,
  `Papers.arxiv_2608_08529.cellCount_bounds_of_regular`,
  `Papers.arxiv_2608_08529.geomNeighbors`,
  `Papers.arxiv_2608_08529.geomNeighbors_card_bounds`: deterministic grid cell regularity,
  non-vacuity witness on `[0, 1]^2`, and geometric neighbor bounds.

## Source correspondence

* Section 2 remark following Theorem 2 (`max_wt_mst15.tex:661`): fixed-location Efron–Stein
  model and deterministic grid regularity prerequisites for `FixedLocationConcentration.lean` and
  `FixedLocationVariance.lean`.

## Formalization Notes

* None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Fixed-Location Probability Space and Efron–Stein Decomposition -/

section FixedEfronStein

/-- Sample configuration `(Z, W)` of Bernoulli edge states and edge weights for fixed vertex
locations `X : Fin n → Point2`. -/
abbrev BRGGFixedSample (n : ℕ) : Type :=
  (EdgeIdx n → Bool) × (EdgeIdx n → ℝ)

/-- Marginal Bernoulli edge-state product measure on `EdgeIdx n → Bool`. -/
noncomputable def brggZMeasure (n : ℕ) (p : ℝ) : Measure (EdgeIdx n → Bool) :=
  Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p

/-- Unfolding lemma for `brggZMeasure`. -/
theorem brggZMeasure_def (n : ℕ) (p : ℝ) :
    brggZMeasure n p = Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p :=
  (rfl)

/-- `brggZMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureBrggZMeasure (n : ℕ) (p : ℝ) :
    IsProbabilityMeasure (brggZMeasure n p) := by
  dsimp [brggZMeasure]
  infer_instance

/-- Canonical product probability measure on `BRGGFixedSample n` with i.i.d. `Bernoulli(p)` edge
states and i.i.d. edge weights `μW`. -/
noncomputable def brggFixedMeasure (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    Measure (BRGGFixedSample n) :=
  (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p).prod
    (Measure.pi fun _ : EdgeIdx n ↦ μW)

/-- Unfolding lemma for `brggFixedMeasure`. -/
theorem brggFixedMeasure_def (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    brggFixedMeasure n p μW =
      (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p).prod
        (Measure.pi fun _ : EdgeIdx n ↦ μW) :=
  (rfl)

/-- `brggFixedMeasure n p μW` equals `(brggZMeasure n p).prod (brggWMeasure n μW)`. -/
theorem brggFixedMeasure_eq_prod (n : ℕ) (p : ℝ) (μW : Measure ℝ) :
    brggFixedMeasure n p μW = (brggZMeasure n p).prod (brggWMeasure n μW) := by
  rw [brggFixedMeasure_def, brggZMeasure_def, brggWMeasure_def]

/-- `brggFixedMeasure n p μW` is a probability measure whenever `μW` is. -/
instance instIsProbabilityMeasureBrggFixedMeasure (n : ℕ) (p : ℝ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] : IsProbabilityMeasure (brggFixedMeasure n p μW) := by
  dsimp [brggFixedMeasure]
  infer_instance

/-- Any set depending only on `Z` has the same `brggFixedMeasure` as `brggZMeasure`. -/
theorem brggFixedMeasure_real_preimage_z (n : ℕ) (p : ℝ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] {E_z : Set (EdgeIdx n → Bool)} :
    (brggFixedMeasure n p μW).real {zw : BRGGFixedSample n | zw.1 ∈ E_z} =
      (brggZMeasure n p).real E_z := by
  have heq : {zw : BRGGFixedSample n | zw.1 ∈ E_z} = E_z ×ˢ Set.univ := by ext zw; simp
  rw [measureReal_def, heq, brggFixedMeasure_eq_prod, Measure.prod_prod, measure_univ, mul_one,
    ← measureReal_def]

/-- Product-integral factorization decoupling `Z`-measurable indicators from edge-weight functionals
under `brggFixedMeasure`. -/
theorem integral_indicator_z_mul_weight_fixed (n : ℕ) (p : ℝ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] {E_z : Set (EdgeIdx n → Bool)} (hEm : MeasurableSet E_z)
    (g : (EdgeIdx n → ℝ) → ℝ) :
    ∫ zw : BRGGFixedSample n,
        Set.indicator {zw : BRGGFixedSample n | zw.1 ∈ E_z} (fun zw ↦ g zw.2) zw
        ∂(brggFixedMeasure n p μW) =
      (brggZMeasure n p).real E_z * ∫ W : EdgeIdx n → ℝ, g W ∂(brggWMeasure n μW) := by
  have heq : Set.indicator {zw : BRGGFixedSample n | zw.1 ∈ E_z} (fun zw ↦ g zw.2) =
      fun zw ↦ E_z.indicator (fun _ ↦ (1 : ℝ)) zw.1 * g zw.2 := by
    ext ⟨Z, W⟩
    by_cases hZ : Z ∈ E_z <;> simp [hZ]
  rw [brggFixedMeasure_eq_prod, heq, integral_prod_mul, integral_indicator_const (1 : ℝ) hEm]
  simp [smul_eq_mul]

/-- Maximum spanning tree weight `τ_n` for fixed vertex locations `X : Fin n → Point2`. -/
noncomputable def tauFixed {n : ℕ} (r : ℝ) (X : Fin n → Point2) (zw : BRGGFixedSample n) : ℝ :=
  maxTreeWeight r (X, zw.1, zw.2)

/-- Unfolding lemma for `tauFixed`. -/
theorem tauFixed_def {n : ℕ} (r : ℝ) (X : Fin n → Point2) (zw : BRGGFixedSample n) :
    tauFixed r X zw = maxTreeWeight r (X, zw.1, zw.2) :=
  (rfl)

/-- Edge-deleted spanning tree weight `τ_rem(e₀)` for fixed vertex locations `X`. -/
noncomputable def tauFixedRemEdge {n : ℕ} (r : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n)
    (zw : BRGGFixedSample n) : ℝ :=
  tauRemEdge r e₀ (X, zw.1, zw.2)

/-- Unfolding lemma for `tauFixedRemEdge`. -/
theorem tauFixedRemEdge_def {n : ℕ} (r : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n)
    (zw : BRGGFixedSample n) :
    tauFixedRemEdge r X e₀ zw = tauRemEdge r e₀ (X, zw.1, zw.2) :=
  (rfl)

/-- `tauFixed r X` is measurable on `BRGGFixedSample n`. -/
theorem measurable_tauFixed (n : ℕ) (r : ℝ) (X : Fin n → Point2) :
    Measurable (tauFixed (n := n) r X) :=
  (measurable_maxTreeWeight n r).comp (measurable_const.prodMk measurable_id)

/-- `tauFixedRemEdge r X e₀` is measurable on `BRGGFixedSample n`. -/
theorem measurable_tauFixedRemEdge (n : ℕ) (r : ℝ) (X : Fin n → Point2) (e₀ : EdgeIdx n) :
    Measurable (tauFixedRemEdge (n := n) r X e₀) :=
  (measurable_tauRemEdge n r e₀).comp (measurable_const.prodMk measurable_id)

/-- Almost every fixed-location sample has strictly positive edge weights on all `e : EdgeIdx n`.
-/
theorem ae_forall_pos_edgeWeight_fixed (n : ℕ) (p : ℝ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∀ᵐ zw ∂(brggFixedMeasure n p μW), ∀ e : EdgeIdx n, 0 < zw.2 e := by
  rw [ae_all_iff]; intro e
  rw [brggFixedMeasure_def]
  exact ((MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
    MeasureTheory.measurePreserving_snd).quasiMeasurePreserving.ae hpos

/-- Each squared edge weight `zw ↦ (zw.2 e) ^ 2` is integrable under `brggFixedMeasure n p μW`.
-/
theorem integrable_coord_sq_fixed (n : ℕ) (p : ℝ) (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW) (e : EdgeIdx n) :
    Integrable (fun zw : BRGGFixedSample n ↦ (zw.2 e) ^ 2) (brggFixedMeasure n p μW) := by
  rw [brggFixedMeasure_def]
  exact (((MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
    MeasureTheory.measurePreserving_snd).integrable_comp hsq.aestronglyMeasurable).mpr hsq

/-- Any measurable `f : BRGGFixedSample n → ℝ` dominated between `0` and `∑ e, zw.2 e` for
nonnegative weights belongs to `L²(brggFixedMeasure n p μW)`. -/
theorem memLp_two_of_le_sum_edgeWeight_fixed {n : ℕ} {p : ℝ} {μW : Measure ℝ}
    [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    {f : BRGGFixedSample n → ℝ} (hf : Measurable f)
    (hbound : ∀ zw : BRGGFixedSample n, (∀ e, 0 ≤ zw.2 e) →
      0 ≤ f zw ∧ f zw ≤ ∑ e : EdgeIdx n, zw.2 e) :
    MemLp f 2 (brggFixedMeasure n p μW) := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
  have hmaj : Integrable (fun zw : BRGGFixedSample n ↦
      (Fintype.card (EdgeIdx n) : ℝ) * ∑ e : EdgeIdx n, (zw.2 e) ^ 2)
      (brggFixedMeasure n p μW) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
      integrable_coord_sq_fixed n p μW hsq e).const_mul _
  refine hmaj.mono (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_forall_pos_edgeWeight_fixed n p μW hpos] with zw hW
  have hfb := hbound zw fun e ↦ (hW e).le
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (EdgeIdx n)))
    (f := fun e ↦ zw.2 e)
  rw [Finset.card_univ] at hcs
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact (sq_le_sq' (by linarith [hfb.1]) hfb.2).trans hcs

private noncomputable def fixedToCoord (n : ℕ) :
    BRGGFixedSample n ≃ᵐ (EdgeIdx n → Bool × ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)).symm

private noncomputable def coordToFixed (n : ℕ) :
    (EdgeIdx n → Bool × ℝ) ≃ᵐ BRGGFixedSample n :=
  (fixedToCoord n).symm

private lemma coordToFixed_apply (n : ℕ) (x : EdgeIdx n → Bool × ℝ) :
    coordToFixed n x = (fun e ↦ (x e).1, fun e ↦ (x e).2) := rfl

private lemma tauFixedRemEdge_coordToFixed_update {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (e₀ : EdgeIdx n) (x : EdgeIdx n → Bool × ℝ) (y : Bool × ℝ) :
    tauFixedRemEdge r X e₀ (coordToFixed n (Function.update x e₀ y)) =
      tauFixedRemEdge r X e₀ (coordToFixed n x) := by
  rw [tauFixedRemEdge_def, tauFixedRemEdge_def, tauRemEdge_def, tauRemEdge_def]
  let zw₁ := coordToFixed n (Function.update x e₀ y)
  let zw₂ := coordToFixed n x
  have hG : deleteEdge (brggGraph r X zw₁.1) e₀.1 = deleteEdge (brggGraph r X zw₂.1) e₀.1 := by
    ext a b
    simp only [deleteEdge_adj, brggGraph_adj, zw₁, zw₂, coordToFixed_apply]
    refine and_congr_left fun hne_e ↦ exists_congr fun hab ↦ and_congr_right fun _ ↦ ?_
    have hne : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ : EdgeIdx n) ≠ e₀ :=
      fun h ↦ hne_e (congrArg Subtype.val h)
    rw [Function.update_of_ne hne]
  rw [hG]
  let w₁ : Sym2 (Fin n) → ℝ := edgeWeight zw₁.2
  let w₂ : Sym2 (Fin n) → ℝ := edgeWeight zw₂.2
  have hw_eq : ∀ e ∈ (deleteEdge (brggGraph r X zw₂.1) e₀.1).edgeSet, w₁ e = w₂ e := by
    intro e he
    rw [edgeSet_deleteEdge, Set.mem_sdiff, Set.mem_singleton_iff] at he
    let e' : EdgeIdx n :=
      ⟨e, (deleteEdge (brggGraph r X zw₂.1) e₀.1).not_isDiag_of_mem_edgeSet
        (by rwa [edgeSet_deleteEdge])⟩
    have hne : e' ≠ e₀ := fun h ↦ he.2 (congrArg Subtype.val h)
    change edgeWeight zw₁.2 e'.1 = edgeWeight zw₂.2 e'.1
    rw [edgeWeight_coe, edgeWeight_coe]
    simp only [zw₁, zw₂, coordToFixed_apply, Function.update_of_ne hne]
  exact le_antisymm (maxSpanningTreeWeight_mono_weight fun e he ↦ (hw_eq e he).le)
    (maxSpanningTreeWeight_mono_weight fun e he ↦ (hw_eq e he).symm.le)

/-- Efron–Stein variance inequality over `EdgeIdx n` for fixed vertex locations `X`. -/
theorem variance_tauFixed_le_efronStein {n : ℕ} {r p C x₀ s : ℝ} (hs : 2 < s)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) (X : Fin n → Point2) :
    Var[tauFixed r X; brggFixedMeasure n p μW] ≤
      ∑ e₀ : EdgeIdx n,
        ∫ zw, (tauFixed r X zw - tauFixedRemEdge r X e₀ zw) ^ 2 ∂(brggFixedMeasure n p μW) := by
  classical
  let P := brggFixedMeasure n p μW
  have hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW := hreg.integrable_sq hpos hs
  let coordProjF : EdgeIdx n → BRGGFixedSample n → Bool × ℝ := fun e zw ↦ fixedToCoord n zw e
  have hmeas_coord : ∀ e, AEMeasurable (coordProjF e) P := fun e ↦
    ((measurable_pi_apply e).comp (fixedToCoord n).measurable).aemeasurable
  have mp : MeasurePreserving (fixedToCoord n) P
      (Measure.pi fun _ : EdgeIdx n ↦ (bernoulliBoolMeasure p).prod μW) := by
    rw [fixedToCoord]
    dsimp [P, brggFixedMeasure]
    exact (measurePreserving_arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)
      (fun _ ↦ bernoulliBoolMeasure p) (fun _ ↦ μW)).symm
  have hind : iIndepFun coordProjF P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map hmeas_coord).2 ?_
    rw [show (fun zw e ↦ coordProjF e zw) = fixedToCoord n from rfl, mp.map_eq]
    congr 1; funext e
    exact ((measurePreserving_eval
      (fun _ : EdgeIdx n ↦ (bernoulliBoolMeasure p).prod μW) e).comp mp).map_eq.symm
  let f : (EdgeIdx n → Bool × ℝ) → ℝ := fun x ↦ tauFixed r X (coordToFixed n x)
  let g : EdgeIdx n → (EdgeIdx n → Bool × ℝ) → ℝ := fun e₀ x ↦
    tauFixedRemEdge r X e₀ (coordToFixed n x)
  have hf_meas : Measurable f := (measurable_tauFixed n r X).comp (coordToFixed n).measurable
  have hg_meas : ∀ e₀, Measurable (g e₀) := fun e₀ ↦
    (measurable_tauFixedRemEdge n r X e₀).comp (coordToFixed n).measurable
  have hg_indep : ∀ e₀ x y, g e₀ (Function.update x e₀ y) = g e₀ x := fun e₀ x y ↦
    tauFixedRemEdge_coordToFixed_update r X e₀ x y
  have hf_comp : (fun zw ↦ f (fun e ↦ coordProjF e zw)) = tauFixed r X := funext fun zw ↦
    congrArg (tauFixed r X) ((fixedToCoord n).left_inv zw)
  have hg_comp : ∀ e₀ zw, g e₀ (fun e ↦ coordProjF e zw) = tauFixedRemEdge r X e₀ zw :=
    fun e₀ zw ↦ congrArg (tauFixedRemEdge r X e₀) ((fixedToCoord n).left_inv zw)
  have hLf : MemLp (fun zw ↦ f (fun e ↦ coordProjF e zw)) 2 P :=
    hf_comp ▸ memLp_two_of_le_sum_edgeWeight_fixed hpos hsq (measurable_tauFixed n r X)
      fun zw hW ↦ ⟨maxTreeWeight_nonneg hW, maxTreeWeight_le_sum_edgeWeight hW⟩
  have hLg : ∀ e₀, MemLp (fun zw ↦ g e₀ (fun e ↦ coordProjF e zw)) 2 P := fun e₀ ↦ by
    rw [show (fun zw ↦ g e₀ (fun e ↦ coordProjF e zw)) = tauFixedRemEdge r X e₀ from
      funext (hg_comp e₀)]
    exact memLp_two_of_le_sum_edgeWeight_fixed hpos hsq (measurable_tauFixedRemEdge n r X e₀)
      fun zw hW ↦ ⟨tauRemEdge_nonneg hW,
        (tauRemEdge_le_graphWeight hW).trans (graphWeight_le_sum_edgeWeight hW)⟩
  have hes := ProbabilityTheory.variance_le_sum_integral_sub_sq_efronStein
    hmeas_coord hind hf_meas hLf hg_meas hg_indep hLg
  simpa only [show ∀ zw, f (fun e ↦ coordProjF e zw) = tauFixed r X zw from
    fun zw ↦ congrFun hf_comp zw, hg_comp] using hes

end FixedEfronStein

/-! ### 2. Regular Deterministic Vertex Configurations and Geometric Neighbor Bounds -/

section RegularVertexConfigurations

/-- Grid regularity condition for deterministic vertex locations `X : Fin n → Point2`: every
vertex lies in `unitSquare` and every `gridSideCount r × gridSideCount r` cell contains between
`ε₁ * n * r² / 100` and `2 * ε₂ * n * r²` vertices. -/
def IsRegularVertexConfig {n : ℕ} (r ε₁ ε₂ : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (X : Fin n → Point2) : Prop :=
  (∀ v : Fin n, X v ∈ unitSquare) ∧
  ∀ idx : Fin (gridSideCount r * gridSideCount r),
    ε₁ * (n : ℝ) * r ^ 2 / 100 ≤
        (cellCount ∅ (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ∧
      (cellCount ∅ (gridSideCount r)
        (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ≤
        2 * ε₂ * (n : ℝ) * r ^ 2

/-- Unfolding lemma for `IsRegularVertexConfig`. -/
theorem isRegularVertexConfig_def {n : ℕ} (r ε₁ ε₂ : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (X : Fin n → Point2) :
    IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X ↔
      (∀ v : Fin n, X v ∈ unitSquare) ∧
      ∀ idx : Fin (gridSideCount r * gridSideCount r),
        ε₁ * (n : ℝ) * r ^ 2 / 100 ≤
            (cellCount ∅ (gridSideCount r)
              (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ∧
          (cellCount ∅ (gridSideCount r)
            (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ≤
            2 * ε₂ * (n : ℝ) * r ^ 2 :=
  Iff.rfl

/-- Non-vacuity of `IsRegularVertexConfig`: for any bounded-density law `HasBoundedSquareDensity`
and sufficiently large `n * r^2 ≥ M₀ * log n`, regular configurations `X : Fin n → Point2` exist. -/
theorem exists_isRegularVertexConfig {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂) :
    ∃ M₀ > (0 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1),
        M₀ * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 →
        ∃ X : Fin n → Point2, IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X := by
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  obtain ⟨C₁, hC₁, M₁, hM₁, N₁, hvert⟩ := exists_const_measureReal_compl_eventVert_le hε₁
  let M₀ : ℝ := max M₁ (1 / C₁)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le (by norm_num) (hM₁.trans (le_max_left _ _))
  refine ⟨M₀, hM₀, max N₁ 2, ?_⟩
  intro n hn r hr0 hr1 hnr2
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_M₁ : M₁ ≤ M₀ := le_max_left _ _
  have hM_C₁ : 1 / C₁ ≤ M₀ := le_max_right _ _
  let μW : Measure ℝ := Measure.dirac 1
  let P := brggMeasure n 1 μX μW
  have hprob_ev := hvert (μW := μW) hn_N₁ hX hr0 hr1 zero_lt_one le_rfl hM_M₁ (by simpa using hnr2)
    (Vdel := (∅ : Set (Fin n))) (by simp)
  have h1_le : 1 * Real.log (n : ℝ) ≤ C₁ * (n : ℝ) * r ^ 2 := by
    have h1 : 1 ≤ C₁ * M₀ := (div_le_iff₀ hC₁).mp hM_C₁ |>.trans_eq (mul_comm _ _)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2 : C₁ * (M₀ * Real.log (n : ℝ)) ≤ C₁ * ((n : ℝ) * r ^ 2) :=
      mul_le_mul_of_nonneg_left hnr2 hC₁.le
    nlinarith
  have hexp_lt : Real.exp (-C₁ * (n : ℝ) * r ^ 2) < 1 := by
    have hpos_nr2 : 0 < C₁ * (n : ℝ) * r ^ 2 := by
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hcompl_lt : P.real (eventVert r hr0 hr1 ε₁ ε₂ (∅ : Set (Fin n)))ᶜ < 1 :=
    hprob_ev.trans_lt hexp_lt
  have hne : (eventVert r hr0 hr1 ε₁ ε₂ (∅ : Set (Fin n))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc : (eventVert r hr0 hr1 ε₁ ε₂ (∅ : Set (Fin n)))ᶜ = Set.univ := by simp [hemp]
    rw [hc, probReal_univ] at hcompl_lt
    linarith
  obtain ⟨ω, hω⟩ := hne
  rw [mem_eventVert] at hω
  exact ⟨ω.1, hω⟩

private lemma cellCount_empty_le_add_two {n : ℕ} (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) (hVdel : Vdel.ncard ≤ 2) :
    cellCount ∅ k hk idx X ≤ cellCount Vdel k hk idx X + 2 := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v ∉ (∅ : Set (Fin n)) ∧
    cellOf k hk (X v) = idx
  let B : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v ∉ Vdel ∧ cellOf k hk (X v) = idx
  let C : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v ∈ Vdel
  have hsub : A ⊆ B ∪ C := by
    intro v hv
    simp only [A, B, C, Finset.mem_filter, Finset.mem_univ, Set.notMem_empty, not_false_eq_true,
      true_and, Finset.mem_union] at hv ⊢
    by_cases hvV : v ∈ Vdel
    · exact Or.inr hvV
    · exact Or.inl ⟨hvV, hv⟩
  have hC_le : C.card ≤ 2 := by
    have heq : (C : Set (Fin n)) = Vdel := by ext v; simp [C]
    rw [← Set.ncard_coe_finset, heq]
    exact hVdel
  have hA_eq : A.card = cellCount ∅ k hk idx X := by
    rw [cellCount_def]
    dsimp only [A]
    congr!
  have hB_eq : B.card = cellCount Vdel k hk idx X := by
    rw [cellCount_def]
    dsimp only [B]
    congr!
  rw [← hA_eq, ← hB_eq]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B C).trans (by omega))

private lemma cellCount_le_empty {n : ℕ} (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) :
    cellCount Vdel k hk idx X ≤ cellCount ∅ k hk idx X := by
  classical
  rw [cellCount_def, cellCount_def]
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.notMem_empty,
    not_false_eq_true] at hv ⊢
  exact hv.2

/-- Vertex-deleted grid cell count bounds derived from `IsRegularVertexConfig`. -/
theorem cellCount_bounds_of_regular {n : ℕ} {r ε₁ ε₂ : ℝ} {hr0 : 0 < r} {hr1 : r < 1}
    {X : Fin n → Point2} (hreg : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X)
    {Vdel : Set (Fin n)} (hVdel : Vdel.ncard ≤ 2)
    (hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100)
    (idx : Fin (gridSideCount r * gridSideCount r)) :
    ε₁ * (n : ℝ) * r ^ 2 / 200 ≤
        (cellCount Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ∧
      (cellCount Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx X : ℝ) ≤
        2 * ε₂ * (n : ℝ) * r ^ 2 := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hbot := hreg.2 idx
  have hadd2 : (cellCount ∅ k hk idx X : ℝ) ≤ (cellCount Vdel k hk idx X : ℝ) + 2 := by
    exact_mod_cast cellCount_empty_le_add_two Vdel k hk idx X hVdel
  have hle0 : (cellCount Vdel k hk idx X : ℝ) ≤ (cellCount ∅ k hk idx X : ℝ) := by
    exact_mod_cast cellCount_le_empty Vdel k hk idx X
  refine ⟨by linarith, hle0.trans hbot.2⟩

/-- Geometric `r`-neighbors of vertex `u` for deterministic locations `X`. -/
noncomputable def geomNeighbors {n : ℕ} (r : ℝ) (X : Fin n → Point2) (u : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ u ≠ v ∧ dist (X u) (X v) < r

private lemma row_col_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective fun idx : Fin (k * k) ↦ (rowOf k idx, colOf k idx) := by
  intro idx₁ idx₂ h
  have hr : rowOf k idx₁ = rowOf k idx₂ := congrArg Prod.fst h
  have hc : colOf k idx₁ = colOf k idx₂ := congrArg Prod.snd h
  rw [rowOf_def, rowOf_def] at hr
  rw [colOf_def, colOf_def] at hc
  have hm1 : idx₁.1 % k < k := Nat.mod_lt _ hk
  have hm2 : idx₂.1 % k < k := Nat.mod_lt _ hk
  rw [hr] at hc
  have hmod : idx₁.1 % k = idx₂.1 % k := by
    split_ifs at hc <;> omega
  have hdiv1 : k * (idx₁.1 / k) + idx₁.1 % k = idx₁.1 := Nat.div_add_mod idx₁.1 k
  have hdiv2 : k * (idx₂.1 / k) + idx₂.1 % k = idx₂.1 := Nat.div_add_mod idx₂.1 k
  ext
  rw [hr] at hdiv1
  omega

private lemma mem_halfOpenCell1D_coord_bounds {k m : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ halfOpenCell1D k m) :
    (m : ℝ) / (k : ℝ) ≤ t ∧ t ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [halfOpenCell1D_def] at ht
  split_ifs at ht with hlast
  · have hk_eq : ((m + 1 : ℕ) : ℝ) / (k : ℝ) = 1 := by
      have : m + 1 = k := hlast
      rw [this, div_self hk_pos.ne']
    rwa [hk_eq]
  · exact ⟨ht.1, ht.2.le⟩

/-- Membership characterization for `geomNeighbors`. -/
theorem mem_geomNeighbors {n : ℕ} {r : ℝ} {X : Fin n → Point2} {u v : Fin n} :
    v ∈ geomNeighbors r X u ↔ u ≠ v ∧ dist (X u) (X v) < r := by
  rw [geomNeighbors, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Geometric neighborhood size bounds under `IsRegularVertexConfig`. -/
theorem geomNeighbors_card_bounds {n : ℕ} {r ε₁ ε₂ : ℝ} {hr0 : 0 < r} {hr1 : r < 1}
    {X : Fin n → Point2} (hreg : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X)
    (hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100) (u : Fin n) :
    ε₁ * (n : ℝ) * r ^ 2 / 200 ≤ ((geomNeighbors r X u).card : ℝ) ∧
      ((geomNeighbors r X u).card : ℝ) ≤ 242 * ε₂ * (n : ℝ) * r ^ 2 := by
  classical
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let idx₀ : Fin (k * k) := cellOf k hk (X u)
  have hlo : ε₁ * (n : ℝ) * r ^ 2 / 200 ≤ ((geomNeighbors r X u).card : ℝ) := by
    let F : Finset (Fin n) := Finset.univ.filter fun v ↦ cellOf k hk (X v) = idx₀
    have hF_card : F.card = cellCount ∅ k hk idx₀ X := by
      rw [cellCount_def]
      congr 1; ext v; simp [F]
    have hsub : F \ {u} ⊆ geomNeighbors r X u := by
      intro v hv
      simp only [F, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, geomNeighbors] at hv ⊢
      refine ⟨Ne.symm hv.2, ?_⟩
      have hu_cell : X u ∈ cellSquare k idx₀ := mem_cellSquare_cellOf hk (hreg.1 u)
      have hv_cell : X v ∈ cellSquare k idx₀ := by
        have h := mem_cellSquare_cellOf hk (hreg.1 v)
        rwa [hv.1] at h
      exact dist_lt_of_mem_cellSquare hr0 hr1 hu_cell hv_cell
    have hcard_sdiff : F.card ≤ (geomNeighbors r X u).card + 1 :=
      (Finset.card_sdiff_add_card_inter F {u} ▸
        Nat.add_le_add (Finset.card_le_card hsub) (Finset.card_le_card Finset.inter_subset_right))
      |>.trans (by simp)
    have hcard_real : (cellCount ∅ k hk idx₀ X : ℝ) ≤ ((geomNeighbors r X u).card : ℝ) + 1 := by
      exact_mod_cast hF_card ▸ hcard_sdiff
    linarith [(hreg.2 idx₀).1]
  have hhi : ((geomNeighbors r X u).card : ℝ) ≤ 242 * ε₂ * (n : ℝ) * r ^ 2 := by
    have hinv := (inv_gridSideCount_bounds hr0 hr1).1
    have hrk : r < 5 / (k : ℝ) := by
      rw [lt_div_iff₀ hk_pos]
      linarith [(div_lt_div_iff₀ (by norm_num) hk_pos).mp hinv]
    let r₀ : ℤ := (rowOf k idx₀ : ℤ)
    let c₀ : ℤ := (colOf k idx₀ : ℤ)
    let box : Finset (ℤ × ℤ) := Finset.Icc (r₀ - 5) (r₀ + 5) ×ˢ Finset.Icc (c₀ - 5) (c₀ + 5)
    have hbox_card : box.card = 121 := by
      dsimp [box]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have h1 : r₀ + 5 + 1 - (r₀ - 5) = 11 := by ring
      have h2 : c₀ + 5 + 1 - (c₀ - 5) = 11 := by ring
      rw [h1, h2]
      norm_num
    let activeCells : Finset (Fin (k * k)) :=
      Finset.univ.filter fun idx ↦ ((rowOf k idx : ℤ), (colOf k idx : ℤ)) ∈ box
    have h_inj : Function.Injective fun idx : Fin (k * k) ↦
        ((rowOf k idx : ℤ), (colOf k idx : ℤ)) := by
      intro i₁ i₂ heq
      apply row_col_injective k hk
      have h1 : (rowOf k i₁ : ℤ) = (rowOf k i₂ : ℤ) := congrArg Prod.fst heq
      have h2 : (colOf k i₁ : ℤ) = (colOf k i₂ : ℤ) := congrArg Prod.snd heq
      exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)
    have h_active_le : activeCells.card ≤ 121 := by
      rw [← hbox_card]
      exact Finset.card_le_card_of_injOn
        (fun idx ↦ ((rowOf k idx : ℤ), (colOf k idx : ℤ)))
        (fun idx hidx ↦ (Finset.mem_filter.mp hidx).2)
        (fun i₁ _ i₂ _ h ↦ h_inj h)
    have hsub_nei : geomNeighbors r X u ⊆ activeCells.biUnion fun idx ↦
        Finset.univ.filter fun v : Fin n ↦ cellOf k hk (X v) = idx := by
      intro v hv
      simp only [geomNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_biUnion.mpr ⟨cellOf k hk (X v), ?_, by simp⟩
      simp only [activeCells, Finset.mem_filter, Finset.mem_univ, true_and, box,
        Finset.mem_product, Finset.mem_Icc]
      have hu_cell := mem_cellSquare_cellOf hk (hreg.1 u)
      have hv_cell := mem_cellSquare_cellOf hk (hreg.1 v)
      rw [mem_cellSquare] at hu_cell hv_cell
      have hdist_coord : ∀ i : Fin 2, |(X u).ofLp i - (X v).ofLp i| < r := fun i ↦ by
        have h1 : |(X u).ofLp i - (X v).ofLp i| ≤ ‖X u - X v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X u - X v) i
        have h2 : ‖X u - X v‖ < r := by rw [← dist_eq_norm]; exact hv.2
        exact h1.trans_lt h2
      have coord_box : ∀ {a b : ℕ} {x y : ℝ},
          (a : ℝ) / (k : ℝ) ≤ x → x ≤ ((a + 1 : ℕ) : ℝ) / (k : ℝ) →
          (b : ℝ) / (k : ℝ) ≤ y → y ≤ ((b + 1 : ℕ) : ℝ) / (k : ℝ) →
          |x - y| < r → (a : ℤ) - 5 ≤ (b : ℤ) ∧ (b : ℤ) ≤ (a : ℤ) + 5 := by
        intro a b x y ha1 ha2 hb1 hb2 hxy
        rw [abs_lt] at hxy
        have h_up : (b : ℝ) / (k : ℝ) < ((a + 6 : ℕ) : ℝ) / (k : ℝ) := by
          have ha_add : ((a + 1 : ℕ) : ℝ) / (k : ℝ) + 5 / (k : ℝ) =
              ((a + 6 : ℕ) : ℝ) / (k : ℝ) := by
            push_cast; rw [add_div]; ring
          linarith
        have h_lo : (a : ℝ) / (k : ℝ) < ((b + 6 : ℕ) : ℝ) / (k : ℝ) := by
          have hb_add : ((b + 1 : ℕ) : ℝ) / (k : ℝ) + 5 / (k : ℝ) =
              ((b + 6 : ℕ) : ℝ) / (k : ℝ) := by
            push_cast; rw [add_div]; ring
          linarith
        have h_up_nat : b < a + 6 := by
          exact_mod_cast (div_lt_div_iff_of_pos_right hk_pos).mp h_up
        have h_lo_nat : a < b + 6 := by
          exact_mod_cast (div_lt_div_iff_of_pos_right hk_pos).mp h_lo
        omega
      have hu0 := mem_halfOpenCell1D_coord_bounds hk hu_cell.1
      have hv0 := mem_halfOpenCell1D_coord_bounds hk hv_cell.1
      have hu1 := mem_halfOpenCell1D_coord_bounds hk hu_cell.2
      have hv1 := mem_halfOpenCell1D_coord_bounds hk hv_cell.2
      exact ⟨coord_box hu0.1 hu0.2 hv0.1 hv0.2 (hdist_coord 0),
        coord_box hu1.1 hu1.2 hv1.1 hv1.2 (hdist_coord 1)⟩
    have hcard_bi : (geomNeighbors r X u).card ≤
        ∑ idx ∈ activeCells, cellCount ∅ k hk idx X := by
      refine (Finset.card_le_card hsub_nei).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      rw [cellCount_def]
      refine Finset.card_le_card fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.notMem_empty,
        not_false_eq_true] at hv ⊢
      exact hv
    have hε₁_nn : 0 ≤ (n : ℝ) * r ^ 2 := by positivity
    calc
      ((geomNeighbors r X u).card : ℝ)
        ≤ ∑ idx ∈ activeCells, (cellCount ∅ k hk idx X : ℝ) := by exact_mod_cast hcard_bi
      _ ≤ ∑ _idx ∈ activeCells, 2 * ε₂ * (n : ℝ) * r ^ 2 :=
            Finset.sum_le_sum fun idx _ ↦ (hreg.2 idx).2
      _ = (activeCells.card : ℝ) * (2 * ε₂ * (n : ℝ) * r ^ 2) := by simp
      _ ≤ (121 : ℝ) * (2 * ε₂ * (n : ℝ) * r ^ 2) := by
            have hact : (activeCells.card : ℝ) ≤ 121 := by exact_mod_cast h_active_le
            have h2ε₂ : 0 ≤ 2 * ε₂ * (n : ℝ) * r ^ 2 := by
              have : 0 ≤ ε₂ := (by
                have hbot := (hreg.2 idx₀).1
                have hhi := (hreg.2 idx₀).2
                nlinarith [hbot, hhi, hcard4] : 0 ≤ ε₂)
              positivity
            exact mul_le_mul_of_nonneg_right hact h2ε₂
      _ = 242 * ε₂ * (n : ℝ) * r ^ 2 := by ring
  exact ⟨hlo, hhi⟩

end RegularVertexConfigurations

end Papers.arxiv_2608_08529

end
