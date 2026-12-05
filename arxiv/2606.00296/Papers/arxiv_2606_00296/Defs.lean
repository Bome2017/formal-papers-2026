module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Foundational Definitions for Zero-Shot Super-Resolution in Operator Learning

This module formalizes the foundational definitions and basic analytical properties from
Sections 3, 4, 5, and 7 of Unique Subedi and Ambuj Tewari, *"Is Zero-Shot Super-Resolution
Possible in Operator Learning?"* (`arXiv:2606.00296v1`), reusing canonical `Mathlib` and
`PaperLib` carriers (`HolderOnWith`, `Metric.directedHausdorffDist`, `Metric.fillDistance`,
`Metric.separationRadius`, `Metric.meshRatio`, `EuclideanSpace`, and `MeasureTheory.Lp`):

1. **Grid error metrics and discretization invariance** (Sections 3 and 7):
   pointwise mean squared error `Papers.arxiv_2606_00296.pointwiseGridMSE`, expected grid error
   `Papers.arxiv_2606_00296.gridError`, extended-nonnegative Lebesgue formulation
   `Papers.arxiv_2606_00296.gridErrorENNReal`, discrete-input grid error
   `Papers.arxiv_2606_00296.discreteInputGridError`, compact-set discretization invariance
   `Papers.arxiv_2606_00296.DiscretizationInvariant`, fixed-grid discrete discretization error
   `Papers.arxiv_2606_00296.HasDiscreteDiscretizationError`, and expected discrete discretization
   invariance `Papers.arxiv_2606_00296.DiscreteDiscretizationInvariant`.
2. **Directed Hausdorff coverage and load-balancing factor** (Section 5, Definition 1):
   finite-grid bridges for `Metric.directedHausdorffDist`, nearest-neighbor maps
   `Papers.arxiv_2606_00296.IsNearestNeighborMap`, nearest-neighbor load
   `Papers.arxiv_2606_00296.nnLoad`, and optimal load-balancing factor
   `Papers.arxiv_2606_00296.loadBalancingFactor`.
3. **Uniform grids on `[0, 1)^d` and fill/separation bridges** (Sections 4, 5.1, and 5.2):
   uniform grid points `Papers.arxiv_2606_00296.uniformGridPoint`, uniform grids
   `Papers.arxiv_2606_00296.uniformGrid` with cardinality and refinement inclusions, and
   finite-grid bridges to `Metric.fillDistance` and `Metric.separationRadius`.
4. **Evaluated `L²` bounded linear operators** (Section 4):
   `Papers.arxiv_2606_00296.EvaluatedCLM` bundling a continuous linear operator between `L²`
   spaces with a pointwise evaluation representative agreeing almost everywhere, together with
   `Papers.arxiv_2606_00296.EvaluatedCLM.opNorm`,
   `Papers.arxiv_2606_00296.EvaluatedCLM.rank`, and
   `Papers.arxiv_2606_00296.EvaluatedCLM.IsRankOne`.

## Main declarations

* `Papers.arxiv_2606_00296.pointwiseGridMSE`, `Papers.arxiv_2606_00296.gridError`,
  `Papers.arxiv_2606_00296.gridErrorENNReal`, `Papers.arxiv_2606_00296.discreteInputGridError`
* `Papers.arxiv_2606_00296.DiscretizationInvariant`,
  `Papers.arxiv_2606_00296.HasDiscreteDiscretizationError`,
  `Papers.arxiv_2606_00296.DiscreteDiscretizationInvariant`
* `Papers.arxiv_2606_00296.infDist_finset_eq_inf'`,
  `Papers.arxiv_2606_00296.directedHausdorffDist_finset_eq`,
  `Papers.arxiv_2606_00296.IsNearestNeighborMap`, `Papers.arxiv_2606_00296.nnLoad`,
  `Papers.arxiv_2606_00296.loadBalancingFactor`
* `Papers.arxiv_2606_00296.uniformGridPoint`, `Papers.arxiv_2606_00296.uniformGrid`,
  `Papers.arxiv_2606_00296.two_mul_separationRadius_le`
* `Papers.arxiv_2606_00296.EvaluatedCLM`, `Papers.arxiv_2606_00296.EvaluatedCLM.opNorm`,
  `Papers.arxiv_2606_00296.EvaluatedCLM.rank`, `Papers.arxiv_2606_00296.EvaluatedCLM.IsRankOne`

## Source correspondence

* Section 3, expected training/test grid errors `\mathcal{E}_\mu`:
  `pointwiseGridMSE`, `gridError`, `gridErrorENNReal`.
* Section 3.1 and Section 7 (Eq. (1)): `discreteInputGridError`, `DiscretizationInvariant`,
  `HasDiscreteDiscretizationError`, `DiscreteDiscretizationInvariant`.
* Section 4 (Theorem 1) and Appendix A:
  `uniformGridPoint`, `uniformGrid`, `EvaluatedCLM`, `EvaluatedCLM.opNorm`, `EvaluatedCLM.rank`,
  `EvaluatedCLM.IsRankOne`.
* Section 5, Definition 1 (`\beta` and `\nu`), Corollary 1, and Section 5.2
  (non-uniform grids `h_k` and `q_\ell`): `Metric.directedHausdorffDist`,
  `IsNearestNeighborMap`, `nnLoad`, `loadBalancingFactor`, `Metric.fillDistance`,
  `Metric.separationRadius`, `Metric.meshRatio`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Grid Error Metrics and Discretization Invariance -/

/-- Pointwise mean squared error between two real-valued functions `w₁` and `w₂` over a finite
evaluation grid `Ygrid` (returning `0` when `Ygrid` is empty). -/
noncomputable def pointwiseGridMSE {Y : Type*} (w₁ w₂ : Y → ℝ) (Ygrid : Finset Y) : ℝ :=
  ((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2

/-- Definitional equation for `pointwiseGridMSE`. -/
theorem pointwiseGridMSE_eq {Y : Type*} (w₁ w₂ : Y → ℝ) (Ygrid : Finset Y) :
    pointwiseGridMSE w₁ w₂ Ygrid =
      ((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2 := rfl

/-- The pointwise grid MSE over an empty grid is `0`. -/
@[simp]
theorem pointwiseGridMSE_empty {Y : Type*} (w₁ w₂ : Y → ℝ) :
    pointwiseGridMSE w₁ w₂ ∅ = 0 := by
  simp [pointwiseGridMSE_eq]

/-- The pointwise grid MSE is nonnegative. -/
theorem pointwiseGridMSE_nonneg {Y : Type*} (w₁ w₂ : Y → ℝ) (Ygrid : Finset Y) :
    0 ≤ pointwiseGridMSE w₁ w₂ Ygrid := by
  rw [pointwiseGridMSE_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The pointwise grid MSE is symmetric in its two function arguments. -/
theorem pointwiseGridMSE_symm {Y : Type*} (w₁ w₂ : Y → ℝ) (Ygrid : Finset Y) :
    pointwiseGridMSE w₁ w₂ Ygrid = pointwiseGridMSE w₂ w₁ Ygrid := by
  simp only [pointwiseGridMSE_eq, sub_sq_comm]

/-- The pointwise grid MSE of a function with itself is `0`. -/
@[simp]
theorem pointwiseGridMSE_self {Y : Type*} (w : Y → ℝ) (Ygrid : Finset Y) :
    pointwiseGridMSE w w Ygrid = 0 := by
  simp [pointwiseGridMSE_eq]

/-- If the squared pointwise difference `(w₁ y - w₂ y) ^ 2` is bounded by `C ≥ 0` on `Ygrid`,
then `pointwiseGridMSE w₁ w₂ Ygrid ≤ C`. -/
theorem pointwiseGridMSE_le_of_forall {Y : Type*} {w₁ w₂ : Y → ℝ} {Ygrid : Finset Y}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2 ≤ C) :
    pointwiseGridMSE w₁ w₂ Ygrid ≤ C := by
  rw [pointwiseGridMSE_eq]
  rcases Ygrid.eq_empty_or_nonempty with rfl | hY
  · simpa using hC
  · have hpos : (0 : ℝ) < Ygrid.card := Nat.cast_pos.mpr hY.card_pos
    have hsum : ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2 ≤ Ygrid.card • C :=
      Finset.sum_le_card_nsmul Ygrid _ C h
    rw [nsmul_eq_mul] at hsum
    calc
      ((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, (w₁ y - w₂ y) ^ 2
          ≤ ((Ygrid.card : ℝ)⁻¹) * ((Ygrid.card : ℝ) * C) := by gcongr
      _ = C := by simp [hpos.ne']

/-- Expected grid mean squared error of estimator `Fhat` relative to ground-truth operator `G`
under input distribution `μ` over evaluation grid `Ygrid`. -/
noncomputable def gridError {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y) : ℝ :=
  ∫ v, pointwiseGridMSE (Fhat v) (G v) Ygrid ∂μ

/-- Definitional equation for `gridError`. -/
theorem gridError_eq {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y) :
    gridError μ Fhat G Ygrid = ∫ v, pointwiseGridMSE (Fhat v) (G v) Ygrid ∂μ := rfl

/-- When each grid coordinate squared error is `μ`-integrable, `gridError` equals the average
of the coordinatewise expected squared errors over `Ygrid`. -/
theorem gridError_eq_sum {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y)
    (hint : ∀ y ∈ Ygrid, Integrable (fun v ↦ (Fhat v y - G v y) ^ 2) μ) :
    gridError μ Fhat G Ygrid =
      ((Ygrid.card : ℝ)⁻¹) * ∑ y ∈ Ygrid, ∫ v, (Fhat v y - G v y) ^ 2 ∂μ := by
  simp only [gridError_eq, pointwiseGridMSE_eq, integral_const_mul]
  rw [integral_finsetSum Ygrid hint]

/-- The expected grid error is nonnegative. -/
theorem gridError_nonneg {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y) :
    0 ≤ gridError μ Fhat G Ygrid := by
  rw [gridError_eq]
  exact integral_nonneg fun v ↦ pointwiseGridMSE_nonneg (Fhat v) (G v) Ygrid

/-- The expected grid error over an empty grid is `0`. -/
@[simp]
theorem gridError_empty {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) :
    gridError μ Fhat G ∅ = 0 := by
  simp [gridError_eq]

/-- The expected grid error is symmetric in `Fhat` and `G`. -/
theorem gridError_symm {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y) :
    gridError μ Fhat G Ygrid = gridError μ G Fhat Ygrid := by
  simp only [gridError_eq, pointwiseGridMSE_symm]

/-- Extended-nonnegative Lebesgue integral formulation of `gridError`. -/
noncomputable def gridErrorENNReal {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (pointwiseGridMSE (Fhat v) (G v) Ygrid) ∂μ

/-- Definitional equation for `gridErrorENNReal`. -/
theorem gridErrorENNReal_eq {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y) :
    gridErrorENNReal μ Fhat G Ygrid =
      ∫⁻ v, ENNReal.ofReal (pointwiseGridMSE (Fhat v) (G v) Ygrid) ∂μ := rfl

/-- When the pointwise grid MSE is `μ`-integrable, `ENNReal.ofReal` of `gridError` coincides
with `gridErrorENNReal`. -/
theorem ofReal_gridError_eq_gridErrorENNReal {V Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ) (Ygrid : Finset Y)
    (hint : Integrable (fun v ↦ pointwiseGridMSE (Fhat v) (G v) Ygrid) μ) :
    ENNReal.ofReal (gridError μ Fhat G Ygrid) = gridErrorENNReal μ Fhat G Ygrid := by
  rw [gridError_eq, gridErrorENNReal_eq]
  exact ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all μ fun v ↦ pointwiseGridMSE_nonneg (Fhat v) (G v) Ygrid)

/-- Expected grid error when the estimator `Fhat` receives inputs restricted to `Xgrid`. -/
noncomputable def discreteInputGridError {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ)
    (restrictInput : Finset X → V → V) (Xgrid : Finset X) (Ygrid : Finset Y) : ℝ :=
  gridError μ (fun v ↦ Fhat (restrictInput Xgrid v)) G Ygrid

/-- Definitional equation for `discreteInputGridError`. -/
theorem discreteInputGridError_eq {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ)
    (restrictInput : Finset X → V → V) (Xgrid : Finset X) (Ygrid : Finset Y) :
    discreteInputGridError μ Fhat G restrictInput Xgrid Ygrid =
      gridError μ (fun v ↦ Fhat (restrictInput Xgrid v)) G Ygrid := rfl

/-- The discrete-input expected grid error is nonnegative. -/
theorem discreteInputGridError_nonneg {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (Fhat G : V → Y → ℝ)
    (restrictInput : Finset X → V → V) (Xgrid : Finset X) (Ygrid : Finset Y) :
    0 ≤ discreteInputGridError μ Fhat G restrictInput Xgrid Ygrid := by
  rw [discreteInputGridError_eq]
  exact gridError_nonneg μ (fun v ↦ Fhat (restrictInput Xgrid v)) G Ygrid

/-- Uniform discretization invariance of an operator `F : V → W` on compact subsets of `V` along
an input-grid sequence `Xseq`. -/
def DiscretizationInvariant {V W X : Type*} [TopologicalSpace V] [PseudoMetricSpace W]
    (F : V → W) (restrictInput : Finset X → V → V) (Xseq : ℕ → Finset X) : Prop :=
  ∀ A : Set V, IsCompact A → ∀ ε > 0,
    ∃ K : ℕ, ∀ k ≥ K, ∀ v ∈ A, dist (F (restrictInput (Xseq k) v)) (F v) ≤ ε

/-- Unfolding characterization of `DiscretizationInvariant`. -/
theorem discretizationInvariant_iff {V W X : Type*} [TopologicalSpace V] [PseudoMetricSpace W]
    (F : V → W) (restrictInput : Finset X → V → V) (Xseq : ℕ → Finset X) :
    DiscretizationInvariant F restrictInput Xseq ↔
      ∀ A : Set V, IsCompact A → ∀ ε > 0,
        ∃ K : ℕ, ∀ k ≥ K, ∀ v ∈ A, dist (F (restrictInput (Xseq k) v)) (F v) ≤ ε :=
  Iff.rfl

/-- Quantitative bound `ε` on the expected input-discretization error of `F` on `(Xgrid, Ygrid)`
under `μ`, together with `μ`-integrability of the pointwise discretization MSE. -/
def HasDiscreteDiscretizationError {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (F : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (Xgrid : Finset X) (Ygrid : Finset Y) (ε : ℝ) : Prop :=
  Integrable (fun v ↦ pointwiseGridMSE (F v) (F (restrictInput Xgrid v)) Ygrid) μ ∧
    gridError μ F (fun v ↦ F (restrictInput Xgrid v)) Ygrid ≤ ε

/-- Unfolding characterization of `HasDiscreteDiscretizationError`. -/
theorem hasDiscreteDiscretizationError_iff {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (F : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (Xgrid : Finset X) (Ygrid : Finset Y) (ε : ℝ) :
    HasDiscreteDiscretizationError μ F restrictInput Xgrid Ygrid ε ↔
      Integrable (fun v ↦ pointwiseGridMSE (F v) (F (restrictInput Xgrid v)) Ygrid) μ ∧
        gridError μ F (fun v ↦ F (restrictInput Xgrid v)) Ygrid ≤ ε :=
  Iff.rfl

/-- Extract `μ`-integrability of the pointwise discretization MSE from
`HasDiscreteDiscretizationError`. -/
theorem HasDiscreteDiscretizationError.integrable {V X Y : Type*} [MeasurableSpace V]
    {μ : Measure V} {F : V → Y → ℝ} {restrictInput : Finset X → V → V}
    {Xgrid : Finset X} {Ygrid : Finset Y} {ε : ℝ}
    (h : HasDiscreteDiscretizationError μ F restrictInput Xgrid Ygrid ε) :
    Integrable (fun v ↦ pointwiseGridMSE (F v) (F (restrictInput Xgrid v)) Ygrid) μ :=
  h.1

/-- Extract the expected discretization-error bound from `HasDiscreteDiscretizationError`. -/
theorem HasDiscreteDiscretizationError.gridError_le {V X Y : Type*} [MeasurableSpace V]
    {μ : Measure V} {F : V → Y → ℝ} {restrictInput : Finset X → V → V}
    {Xgrid : Finset X} {Ygrid : Finset Y} {ε : ℝ}
    (h : HasDiscreteDiscretizationError μ F restrictInput Xgrid Ygrid ε) :
    gridError μ F (fun v ↦ F (restrictInput Xgrid v)) Ygrid ≤ ε :=
  h.2

/-- Expected discretization invariance of `F` with respect to input-grid sequence `Xseq` and
finite output grid `Ygrid` under `μ`. -/
def DiscreteDiscretizationInvariant {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (F : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (Xseq : ℕ → Finset X) (Ygrid : Finset Y) : Prop :=
  (∀ k, Integrable (fun v ↦ pointwiseGridMSE (F v) (F (restrictInput (Xseq k) v)) Ygrid) μ) ∧
    Tendsto (fun k ↦ gridError μ F (fun v ↦ F (restrictInput (Xseq k) v)) Ygrid)
      atTop (𝓝 0)

/-- Unfolding characterization of `DiscreteDiscretizationInvariant`. -/
theorem discreteDiscretizationInvariant_iff {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (F : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (Xseq : ℕ → Finset X) (Ygrid : Finset Y) :
    DiscreteDiscretizationInvariant μ F restrictInput Xseq Ygrid ↔
      (∀ k, Integrable
        (fun v ↦ pointwiseGridMSE (F v) (F (restrictInput (Xseq k) v)) Ygrid) μ) ∧
      Tendsto (fun k ↦ gridError μ F (fun v ↦ F (restrictInput (Xseq k) v)) Ygrid)
        atTop (𝓝 0) :=
  Iff.rfl

/-- Rate-controlled discrete discretization error bounds `ε k → 0` imply
`DiscreteDiscretizationInvariant`. -/
theorem discreteDiscretizationInvariant_of_bound {V X Y : Type*} [MeasurableSpace V]
    (μ : Measure V) (F : V → Y → ℝ) (restrictInput : Finset X → V → V)
    (Xseq : ℕ → Finset X) (Ygrid : Finset Y) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ k, HasDiscreteDiscretizationError μ F restrictInput (Xseq k) Ygrid (ε k)) :
    DiscreteDiscretizationInvariant μ F restrictInput Xseq Ygrid := by
  refine ⟨fun k ↦ (hbound k).integrable, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun k ↦ gridError_nonneg μ F (fun v ↦ F (restrictInput (Xseq k) v)) Ygrid)
    (fun k ↦ (hbound k).gridError_le)

/-! ### 2. Directed Hausdorff Coverage and Load-Balancing Factor -/

/-- On a nonempty finite set `Ytrain`, `Metric.infDist y (Ytrain : Set E)` agrees with the
finite infimum `Ytrain.inf' hTrain (fun z ↦ dist y z)`. -/
theorem infDist_finset_eq_inf' {E : Type*} [PseudoMetricSpace E]
    (Ytrain : Finset E) (hTrain : Ytrain.Nonempty) (y : E) :
    Metric.infDist y (Ytrain : Set E) = Ytrain.inf' hTrain (fun z ↦ dist y z) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hTrain _ fun z hz ↦ Metric.infDist_le_dist_of_mem hz
  · exact (Metric.le_infDist hTrain).mpr fun z hz ↦
      Finset.inf'_le (fun w ↦ dist y w) (Finset.mem_coe.mp hz)

/-- On nonempty finite grids `Ytrain, Ytest`, the canonical directed Hausdorff distance
`Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E)` coincides with the grid coverage
`Ytest.sup' hTest (fun y ↦ Ytrain.inf' hTrain (fun z ↦ dist y z))`. -/
theorem directedHausdorffDist_finset_eq {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty) (hTest : Ytest.Nonempty) :
    Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) =
      Ytest.sup' hTest (fun y ↦ Ytrain.inf' hTrain (fun z ↦ dist y z)) := by
  rw [Metric.directedHausdorffDist_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Finset.coe_nonempty.mpr hTest).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [infDist_finset_eq_inf' Ytrain hTrain y]
    exact Finset.le_sup' (fun w ↦ Ytrain.inf' hTrain (fun z ↦ dist w z)) hy
  · refine Finset.sup'_le hTest _ fun y hy ↦ ?_
    rw [← infDist_finset_eq_inf' Ytrain hTrain y]
    exact le_csSup (Ytest.finite_toSet.image _).bddAbove ⟨y, hy, rfl⟩

/-- Every test grid point `y ∈ Ytest` has a training grid point `y' ∈ Ytrain` within distance
`Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E)`. -/
theorem exists_mem_dist_le_directedHausdorffDist_finset {E : Type*} [PseudoMetricSpace E]
    {Ytrain Ytest : Finset E} (hTrain : Ytrain.Nonempty) (hTest : Ytest.Nonempty)
    {y : E} (hy : y ∈ Ytest) :
    ∃ y' ∈ Ytrain,
      dist y y' ≤ Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) := by
  obtain ⟨y', hy', hinf⟩ := Finset.exists_mem_eq_inf' hTrain (fun z ↦ dist y z)
  refine ⟨y', hy', ?_⟩
  rw [← hinf, directedHausdorffDist_finset_eq Ytrain Ytest hTrain hTest]
  exact Finset.le_sup' (fun w ↦ Ytrain.inf' hTrain (fun z ↦ dist w z)) hy

/-- Characterization of `Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ≤ r`
for nonempty finite grids. -/
theorem directedHausdorffDist_finset_le_iff {E : Type*} [PseudoMetricSpace E]
    {Ytrain Ytest : Finset E} (hTrain : Ytrain.Nonempty) (hTest : Ytest.Nonempty)
    {r : ℝ} :
    Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) ≤ r ↔
      ∀ y ∈ Ytest, ∃ y' ∈ Ytrain, dist y y' ≤ r := by
  constructor
  · intro hcov y hy
    obtain ⟨y', hy', hdist⟩ :=
      exists_mem_dist_le_directedHausdorffDist_finset hTrain hTest hy
    exact ⟨y', hy', le_trans hdist hcov⟩
  · intro h
    rw [directedHausdorffDist_finset_eq Ytrain Ytest hTrain hTest]
    refine Finset.sup'_le hTest _ fun y hy ↦ ?_
    obtain ⟨y', hy', hdist⟩ := h y hy
    exact le_trans (Finset.inf'_le (fun z ↦ dist y z) hy') hdist

/-- Predicate asserting that `nn : E → E` assigns to every test point `y ∈ Ytest` a nearest
neighbor `nn y ∈ Ytrain`. -/
def IsNearestNeighborMap {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (nn : E → E) : Prop :=
  ∀ y ∈ Ytest, nn y ∈ Ytrain ∧ ∀ z ∈ Ytrain, dist y (nn y) ≤ dist y z

/-- Unfolding characterization of `IsNearestNeighborMap`. -/
theorem isNearestNeighborMap_iff {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (nn : E → E) :
    IsNearestNeighborMap Ytrain Ytest nn ↔
      ∀ y ∈ Ytest, nn y ∈ Ytrain ∧ ∀ z ∈ Ytrain, dist y (nn y) ≤ dist y z :=
  Iff.rfl

/-- A nearest-neighbor map sends every test point into `Ytrain`. -/
theorem IsNearestNeighborMap.mem_train {E : Type*} [PseudoMetricSpace E]
    {Ytrain Ytest : Finset E} {nn : E → E}
    (h : IsNearestNeighborMap Ytrain Ytest nn) {y : E} (hy : y ∈ Ytest) :
    nn y ∈ Ytrain :=
  (h y hy).1

/-- A nearest-neighbor map minimizes distance to `Ytrain` on `Ytest`. -/
theorem IsNearestNeighborMap.dist_le {E : Type*} [PseudoMetricSpace E]
    {Ytrain Ytest : Finset E} {nn : E → E}
    (h : IsNearestNeighborMap Ytrain Ytest nn) {y z : E}
    (hy : y ∈ Ytest) (hz : z ∈ Ytrain) :
    dist y (nn y) ≤ dist y z :=
  (h y hy).2 z hz

/-- In a metric space, any point belonging to both `Ytrain` and `Ytest` is fixed by any
nearest-neighbor map. -/
theorem IsNearestNeighborMap.self_eq {E : Type*} [MetricSpace E]
    {Ytrain Ytest : Finset E} {nn : E → E}
    (h : IsNearestNeighborMap Ytrain Ytest nn) {y : E}
    (hyTrain : y ∈ Ytrain) (hyTest : y ∈ Ytest) :
    nn y = y := by
  have hle : dist y (nn y) ≤ dist y y := h.dist_le hyTest hyTrain
  rw [dist_self] at hle
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Distance from any test point to its nearest neighbor in `Ytrain` is bounded by the directed
Hausdorff distance `Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E)`. -/
theorem IsNearestNeighborMap.dist_le_directedHausdorffDist {E : Type*} [PseudoMetricSpace E]
    {Ytrain Ytest : Finset E} (hTrain : Ytrain.Nonempty) (hTest : Ytest.Nonempty)
    {nn : E → E} (h : IsNearestNeighborMap Ytrain Ytest nn) {y : E} (hy : y ∈ Ytest) :
    dist y (nn y) ≤ Metric.directedHausdorffDist (Ytest : Set E) (Ytrain : Set E) := by
  obtain ⟨y', hy', hdist⟩ :=
    exists_mem_dist_le_directedHausdorffDist_finset hTrain hTest hy
  exact le_trans (h.dist_le hy hy') hdist

/-- Every nonempty finite training grid admits at least one nearest-neighbor map from `Ytest`. -/
theorem exists_isNearestNeighborMap {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty) :
    ∃ nn : E → E, IsNearestNeighborMap Ytrain Ytest nn := by
  classical
  have hex : ∀ y : E, ∃ z ∈ Ytrain, ∀ w ∈ Ytrain, dist y z ≤ dist y w := by
    intro y
    obtain ⟨z, hz, hinf⟩ := Finset.exists_mem_eq_inf' hTrain (fun w ↦ dist y w)
    exact ⟨z, hz, fun w hw ↦ hinf ▸ Finset.inf'_le (fun w ↦ dist y w) hw⟩
  refine ⟨fun y ↦ Classical.choose (hex y), fun y _ ↦ ?_⟩
  exact Classical.choose_spec (hex y)

/-- Maximum number of test points in `Ytest` assigned by `nn` to any single training point in
`Ytrain`. -/
def nnLoad {E : Type*} (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty)
    (nn : E → E) [DecidableEq E] : ℕ :=
  Ytrain.sup' hTrain (fun z ↦ (Ytest.filter (fun y ↦ nn y = z)).card)

/-- Definitional equation for `nnLoad`. -/
theorem nnLoad_eq {E : Type*} (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty)
    (nn : E → E) [DecidableEq E] :
    nnLoad Ytrain Ytest hTrain nn =
      Ytrain.sup' hTrain (fun z ↦ (Ytest.filter (fun y ↦ nn y = z)).card) := rfl

/-- The fiber cardinality of `nn` over any `z ∈ Ytrain` is at most `nnLoad`. -/
theorem card_filter_le_nnLoad {E : Type*} (Ytrain Ytest : Finset E)
    (hTrain : Ytrain.Nonempty) (nn : E → E) [DecidableEq E]
    {z : E} (hz : z ∈ Ytrain) :
    (Ytest.filter (fun y ↦ nn y = z)).card ≤ nnLoad Ytrain Ytest hTrain nn := by
  rw [nnLoad_eq]
  exact Finset.le_sup' (fun z ↦ (Ytest.filter (fun y ↦ nn y = z)).card) hz

/-- Characterization of `nnLoad Ytrain Ytest hTrain nn ≤ k`. -/
theorem nnLoad_le_iff {E : Type*} {Ytrain Ytest : Finset E}
    (hTrain : Ytrain.Nonempty) (nn : E → E) [DecidableEq E] {k : ℕ} :
    nnLoad Ytrain Ytest hTrain nn ≤ k ↔
      ∀ z ∈ Ytrain, (Ytest.filter (fun y ↦ nn y = z)).card ≤ k := by
  rw [nnLoad_eq]
  exact Finset.sup'_le_iff hTrain (fun z ↦ (Ytest.filter (fun y ↦ nn y = z)).card)

/-- When `Ytrain ⊆ Ytest` in a metric space, any nearest-neighbor map has load at least `1`. -/
theorem one_le_nnLoad {E : Type*} [MetricSpace E]
    {Ytrain Ytest : Finset E} (hTrain : Ytrain.Nonempty) (hsub : Ytrain ⊆ Ytest)
    {nn : E → E} (hnn : IsNearestNeighborMap Ytrain Ytest nn) [DecidableEq E] :
    1 ≤ nnLoad Ytrain Ytest hTrain nn := by
  have ⟨z, hz⟩ := hTrain
  have hz_mem : z ∈ Ytest.filter (fun y ↦ nn y = z) :=
    Finset.mem_filter.mpr ⟨hsub hz, hnn.self_eq hz (hsub hz)⟩
  exact le_trans (Finset.card_pos.mpr ⟨z, hz_mem⟩)
    (card_filter_le_nnLoad Ytrain Ytest hTrain nn hz)

/-- In a metric space, any nearest-neighbor map from a nonempty grid `Y` to itself has load `1`. -/
theorem nnLoad_self {E : Type*} [MetricSpace E]
    (Y : Finset E) (hY : Y.Nonempty) {nn : E → E}
    (hnn : IsNearestNeighborMap Y Y nn) [DecidableEq E] :
    nnLoad Y Y hY nn = 1 := by
  refine le_antisymm ?_ (one_le_nnLoad hY Finset.Subset.rfl hnn)
  rw [nnLoad_le_iff]
  intro z hz
  have hfilt : Y.filter (fun y ↦ nn y = z) = {z} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hyz⟩
      rw [← hyz, hnn.self_eq hy hy]
    · rintro rfl
      exact ⟨hz, hnn.self_eq hz hz⟩
  rw [hfilt, Finset.card_singleton]

private lemma nnLoad_eq_of_decidableEq {E : Type*} (Ytrain Ytest : Finset E)
    (hTrain : Ytrain.Nonempty) (nn : E → E) (d₁ d₂ : DecidableEq E) :
    @nnLoad E Ytrain Ytest hTrain nn d₁ = @nnLoad E Ytrain Ytest hTrain nn d₂ := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

/-- Load-balancing factor `ν`, defined as the minimum nearest-neighbor load over all
nearest-neighbor maps from `Ytest` to `Ytrain`. -/
noncomputable def loadBalancingFactor {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty) : ℕ :=
  @Nat.find
    (fun k ↦ ∃ nn : E → E, IsNearestNeighborMap Ytrain Ytest nn ∧
      @nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E) = k)
    (Classical.decPred _)
    (by
      obtain ⟨nn, hnn⟩ := exists_isNearestNeighborMap Ytrain Ytest hTrain
      exact ⟨@nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E), nn, hnn, rfl⟩)

/-- Definitional equation for `loadBalancingFactor`. -/
theorem loadBalancingFactor_eq {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty) :
    loadBalancingFactor Ytrain Ytest hTrain =
      @Nat.find
        (fun k ↦ ∃ nn : E → E, IsNearestNeighborMap Ytrain Ytest nn ∧
          @nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E) = k)
        (Classical.decPred _)
        (by
          obtain ⟨nn, hnn⟩ := exists_isNearestNeighborMap Ytrain Ytest hTrain
          exact ⟨@nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E), nn, hnn, rfl⟩) :=
  rfl

/-- There exists a nearest-neighbor map from `Ytest` to `Ytrain` achieving `loadBalancingFactor`. -/
theorem exists_isNearestNeighborMap_nnLoad_eq {E : Type*} [PseudoMetricSpace E]
    (Ytrain Ytest : Finset E) (hTrain : Ytrain.Nonempty) [DecidableEq E] :
    ∃ nn : E → E, IsNearestNeighborMap Ytrain Ytest nn ∧
      nnLoad Ytrain Ytest hTrain nn = loadBalancingFactor Ytrain Ytest hTrain := by
  obtain ⟨nn, hnn, hload⟩ :=
    @Nat.find_spec
      (fun k ↦ ∃ nn : E → E, IsNearestNeighborMap Ytrain Ytest nn ∧
        @nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E) = k)
      (Classical.decPred _)
      (by
        obtain ⟨nn, hnn⟩ := exists_isNearestNeighborMap Ytrain Ytest hTrain
        exact ⟨@nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E), nn, hnn, rfl⟩)
  refine ⟨nn, hnn, ?_⟩
  rw [loadBalancingFactor_eq, ← hload]
  exact nnLoad_eq_of_decidableEq Ytrain Ytest hTrain nn _ _

/-- The load-balancing factor is bounded above by the load of any nearest-neighbor map. -/
theorem loadBalancingFactor_le_nnLoad {E : Type*} [PseudoMetricSpace E]
    {Ytrain Ytest : Finset E} (hTrain : Ytrain.Nonempty)
    {nn : E → E} (hnn : IsNearestNeighborMap Ytrain Ytest nn) [DecidableEq E] :
    loadBalancingFactor Ytrain Ytest hTrain ≤ nnLoad Ytrain Ytest hTrain nn := by
  rw [loadBalancingFactor_eq]
  refine @Nat.find_min'
    (fun k ↦ ∃ nn : E → E, IsNearestNeighborMap Ytrain Ytest nn ∧
      @nnLoad E Ytrain Ytest hTrain nn (Classical.decEq E) = k)
    (Classical.decPred _)
    (by
      obtain ⟨nn₀, hnn₀⟩ := exists_isNearestNeighborMap Ytrain Ytest hTrain
      exact ⟨@nnLoad E Ytrain Ytest hTrain nn₀ (Classical.decEq E), nn₀, hnn₀, rfl⟩)
    _ ⟨nn, hnn, ?_⟩
  exact nnLoad_eq_of_decidableEq Ytrain Ytest hTrain nn _ _

/-- When `Ytrain ⊆ Ytest` in a metric space, the load-balancing factor is at least `1`. -/
theorem one_le_loadBalancingFactor {E : Type*} [MetricSpace E]
    {Ytrain Ytest : Finset E} (hTrain : Ytrain.Nonempty) (hsub : Ytrain ⊆ Ytest) :
    1 ≤ loadBalancingFactor Ytrain Ytest hTrain := by
  classical
  obtain ⟨nn, hnn, hload⟩ := exists_isNearestNeighborMap_nnLoad_eq Ytrain Ytest hTrain
  rw [← hload]
  exact one_le_nnLoad hTrain hsub hnn

/-- In a metric space, the load-balancing factor of a nonempty grid with itself is `1`. -/
@[simp]
theorem loadBalancingFactor_self {E : Type*} [MetricSpace E]
    (Y : Finset E) (hY : Y.Nonempty) :
    loadBalancingFactor Y Y hY = 1 := by
  classical
  refine le_antisymm ?_ (one_le_loadBalancingFactor hY Finset.Subset.rfl)
  obtain ⟨nn, hnn⟩ := exists_isNearestNeighborMap Y Y hY
  calc
    loadBalancingFactor Y Y hY ≤ nnLoad Y Y hY nn :=
      loadBalancingFactor_le_nnLoad hY hnn
    _ = 1 := nnLoad_self Y hY hnn

/-! ### 3. Uniform Grids on `[0, 1)^d` and Fill/Separation Bridges -/

/-- Multi-indexed grid point `(t₀ / N, ..., t_{d-1} / N)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformGridPoint (d N : ℕ) (t : Fin d → Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ (t j : ℝ) / (N : ℝ))

/-- Coordinate evaluation of `uniformGridPoint`. -/
@[simp]
theorem uniformGridPoint_apply (d N : ℕ) (t : Fin d → Fin N) (j : Fin d) :
    uniformGridPoint d N t j = (t j : ℝ) / (N : ℝ) := rfl

/-- For `0 < N`, `uniformGridPoint d N` is injective on `Fin d → Fin N`. -/
theorem uniformGridPoint_injective (d N : ℕ) (hN : 0 < N) :
    Function.Injective (uniformGridPoint d N) := by
  intro t₁ t₂ h
  ext j
  have hj : (t₁ j : ℝ) / (N : ℝ) = (t₂ j : ℝ) / (N : ℝ) := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) h
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcast : (t₁ j : ℝ) = (t₂ j : ℝ) := (div_left_inj₀ hN_ne).mp hj
  exact Nat.cast_injective hcast

/-- Uniform `N`-point-per-axis grid on `[0, 1)^d` inside `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformGrid (d N : ℕ) (_hN : 0 < N) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  @Finset.image (Fin d → Fin N) (EuclideanSpace ℝ (Fin d))
    (Classical.decEq _) (uniformGridPoint d N) Finset.univ

/-- Definitional equation for `uniformGrid`. -/
theorem uniformGrid_eq (d N : ℕ) (hN : 0 < N)
    [inst : DecidableEq (EuclideanSpace ℝ (Fin d))] :
    uniformGrid d N hN = Finset.univ.image (uniformGridPoint d N) := by
  obtain rfl : inst = Classical.decEq (EuclideanSpace ℝ (Fin d)) := Subsingleton.elim _ _
  rfl

/-- Membership characterization for `uniformGrid`. -/
theorem mem_uniformGrid_iff (d N : ℕ) (hN : 0 < N) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ uniformGrid d N hN ↔ ∃ t : Fin d → Fin N, uniformGridPoint d N t = y := by
  classical
  rw [uniformGrid_eq]
  simp

/-- The cardinality of the uniform `N`-point-per-axis grid in dimension `d` is `N ^ d`. -/
@[simp]
theorem card_uniformGrid (d N : ℕ) (hN : 0 < N) :
    (uniformGrid d N hN).card = N ^ d := by
  classical
  rw [uniformGrid_eq, Finset.card_image_of_injective _ (uniformGridPoint_injective d N hN)]
  simp

/-- For `0 < N`, the uniform grid on `[0, 1)^d` is nonempty. -/
theorem uniformGrid_nonempty (d N : ℕ) (hN : 0 < N) :
    (uniformGrid d N hN).Nonempty := by
  rw [← Finset.card_pos, card_uniformGrid]
  exact pow_pos hN d

/-- If `N₂ = m * N₁` with `0 < N₁` and `0 < m`, the coarse uniform grid at resolution `N₁` is a
subset of the fine uniform grid at resolution `N₂`. -/
theorem uniformGrid_subset_of_dvd (d : ℕ) {N₁ N₂ m : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m) (hEq : N₂ = m * N₁) :
    uniformGrid d N₁ hN₁ ⊆ uniformGrid d N₂ hN₂ := by
  intro y hy
  rw [mem_uniformGrid_iff] at hy ⊢
  obtain ⟨t, rfl⟩ := hy
  refine ⟨fun j ↦ ⟨m * (t j).val, ?_⟩, ?_⟩
  · rw [hEq]
    exact Nat.mul_lt_mul_of_pos_left (t j).isLt hm
  · ext j
    simp only [uniformGridPoint_apply, Nat.cast_mul, hEq]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]

/-- Every point of `uniformGrid d N hN` lies in the half-open unit cube `[0, 1)^d`. -/
theorem uniformGrid_subset_unitCube (d N : ℕ) (hN : 0 < N) :
    (uniformGrid d N hN : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {y | ∀ j : Fin d, y j ∈ Set.Ico (0 : ℝ) 1} := by
  intro y hy j
  obtain ⟨t, rfl⟩ := (mem_uniformGrid_iff d N hN y).mp hy
  rw [uniformGridPoint_apply, Set.mem_Ico]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨by positivity, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr (t j).isLt)⟩

/-- Twice the canonical separation radius `Metric.separationRadius X` bounds the pairwise distance
between any two distinct points of `X` from below. -/
theorem two_mul_separationRadius_le {E : Type*} [PseudoMetricSpace E]
    {X : Set E} {z₁ z₂ : E} (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X) (hne : z₁ ≠ z₂) :
    2 * Metric.separationRadius X ≤ dist z₁ z₂ := by
  rw [Metric.separationRadius_def, ← mul_assoc]
  norm_num
  have hmem : dist z₁ z₂ ∈
      (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2} :=
    ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), fun h ↦ hne (congrArg Subtype.val h), rfl⟩
  have hbdd : BddBelow
      ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact dist_nonneg
  exact csInf_le hbdd hmem

/-! ### 4. Evaluated `L²` Bounded Linear Operators -/

/-- A bounded linear operator `toCLM` between `L²` spaces paired with a pointwise evaluation
representative `toFun` that agrees almost everywhere with `toCLM v` for every `v`. -/
@[ext]
structure EvaluatedCLM {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) where
  /-- Underlying bounded linear operator on `L²`. -/
  toCLM : MeasureTheory.Lp ℝ 2 μX →L[ℝ] MeasureTheory.Lp ℝ 2 μY
  /-- Pointwise evaluation representative on `Y`. -/
  toFun : MeasureTheory.Lp ℝ 2 μX → Y → ℝ
  /-- Almost-everywhere agreement between `toCLM v` and `toFun v`. -/
  ae_eq : ∀ v, (toCLM v : Y →ₘ[μY] ℝ) =ᵐ[μY] toFun v

/-- Operator norm of an `EvaluatedCLM`. -/
noncomputable def EvaluatedCLM.opNorm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} (G : EvaluatedCLM μX μY) : ℝ :=
  ‖G.toCLM‖

/-- Definitional equation for `EvaluatedCLM.opNorm`. -/
theorem EvaluatedCLM.opNorm_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} (G : EvaluatedCLM μX μY) :
    G.opNorm = ‖G.toCLM‖ := rfl

/-- Rank of an `EvaluatedCLM`, defined as the dimension of the range of `G.toCLM`. -/
noncomputable def EvaluatedCLM.rank {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} (G : EvaluatedCLM μX μY) : ℕ :=
  Module.finrank ℝ (LinearMap.range G.toCLM.toLinearMap)

/-- Definitional equation for `EvaluatedCLM.rank`. -/
theorem EvaluatedCLM.rank_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} (G : EvaluatedCLM μX μY) :
    G.rank = Module.finrank ℝ (LinearMap.range G.toCLM.toLinearMap) := rfl

/-- Predicate asserting that an `EvaluatedCLM` has rank `1`. -/
def EvaluatedCLM.IsRankOne {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} (G : EvaluatedCLM μX μY) : Prop :=
  G.rank = 1

/-- Characterization of `EvaluatedCLM.IsRankOne`. -/
theorem EvaluatedCLM.isRankOne_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} (G : EvaluatedCLM μX μY) :
    G.IsRankOne ↔ G.rank = 1 :=
  Iff.rfl

end Papers.arxiv_2606_00296

end
