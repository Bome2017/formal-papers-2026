module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Kimura, Youhei Akimoto, "Beyond
   IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces", arXiv:2606.17523,
   https://arxiv.org/abs/2606.17523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17523.GaussianQuadratic
public import Papers.arxiv_2606_17523.TruncatedGaussian

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# IGO Expectation-Parameter Dynamics, Monotone Improvement, and Covariance Convergence

This module formalizes the discrete-time Information-Geometric Optimization (IGO) update in
expectation parameterization with quantile-based truncation weights, its specialization to the
multivariate Gaussian family on strongly convex quadratic objectives, the one-step monotone
improvement bound on the expected objective value, the convergence of the covariance matrix to the
zero matrix, and the convergence of both the expected objective and the mean quadratic objective to
a common nonnegative limit under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_17523.surrogateObj`, `rankWeight`, `quantileSet`, `quantileThreshold`,
  `truncInd`, `truncWeight`: rank-based surrogate objective, quantile threshold, truncation
  indicator, and normalized quantile truncation weight, together with tie-vanishing, mass `q`, unit
  expectation, and agreement with the rank-based weight formulation.
* `Papers.arxiv_2606_17523.literalQuantileSet`, `not_bddAbove_literalQuantileSet`,
  `not_bddAbove_literalQuantileSet_fin_one`, `quantileSet_eq_singleton`,
  `quantileThreshold_eq_quantile`, `quantileThreshold_pos`: analysis of the literal upper-tail
  inequality direction and characterization of the repaired quantile set as the singleton
  pushforward quantile.
* `Papers.arxiv_2606_17523.igoEtaUpdate_eq`, `weightedMean`, `weightedCov`,
  `posSemidef_weightedCov`, `posDef_weightedCov`, `igoStep`, `igoStep_secondMoment_eq`, `igoIter`,
  `igoMean`, `igoCov`, `igoDist`, `posDef_igoCov`: expectation-parameter natural gradient step,
  Gaussian IGO mean and covariance updates, equivalence with the second-moment expectation-parameter
  update, and preservation of positive definiteness along all iterations.
* `Papers.arxiv_2606_17523.expectedObj_igoDist_succ`, `expectedObj_igoDist_succ_le`,
  `expectedObj_igoDist_succ_le_self`, `antitone_expectedObj_igoDist`, `expectedObj_igoDist_nonneg`:
  exact expected-objective evolution and one-step monotone progress bound.
* `Papers.arxiv_2606_17523.tendsto_centralObjMoment_two_of_moment_bound`,
  `exists_moment_bound_igoDist`, `summable_sqrt_centralObjMoment_two`,
  `tendsto_centralObjMoment_two_zero`, `tendsto_mul_igoCov_zero`, `tendsto_igoCov_zero`: summability
  of objective standard deviations, variance convergence to zero, and convergence of `A * C_t` and
  `C_t` to zero.
* `Papers.arxiv_2606_17523.limitObjValue`, `limitObjValue_nonneg`,
  `tendsto_expectedObj_limitObjValue`, `tendsto_quadObj_igoMean_limitObjValue`,
  `exists_tendsto_expectedObj_and_quadObj_igoMean`: common nonnegative limit of `V(P_t)` and
  `m_tᵀ A m_t`.

## Source correspondence

* `camera_ready/IGO.tex`:
  rank-based and quantile-based truncation weights, expectation-parameter IGO update, and Gaussian
  mean and covariance update equations.
* `camera_ready_main.tex`: tie-vanishing at the quantile threshold
  for continuous quadratic objectives under nondegenerate Gaussian laws.
* `camera_ready/convergence_C.tex`: expected-objective
  recurrence, one-step monotone improvement inequality, summability of `√μ_{t,(2)}`, and convergence
  of `A C_t` and `C_t` to the zero matrix.
* `camera_ready/convergence_m.tex`:
  existence of a nonnegative common limit `V'` for `V(P_t)` and `m_tᵀ A m_t`.

## Formalization Notes

* In `camera_ready/IGO.tex` (lines 40–48), the displayed quantile set
  writes the upper-tail condition as `\Pr_{x \sim P_t}(f(x) \ge u) \le 1 - q` instead of the
  standard quantile condition `\Pr_{x \sim P_t}(f(x) \ge u) \ge 1 - q`. Under any continuous
  distribution, `\Pr(f(x) \ge u) = 1 - \Pr(f(x) \le u)`, so `\Pr(f(x) \ge u) \le 1 - q` is
  redundant with `\Pr(f(x) \le u) \ge q` and makes the literal set unbounded above on `[κ_t^q, ∞)`
  (`not_bddAbove_literalQuantileSet`, `not_bddAbove_literalQuantileSet_fin_one`). Reversing the
  second inequality to `1 - q ≤ P.real {x | u ≤ f x}` (`quantileSet`) yields the intended singleton
  quantile (`quantileSet_eq_singleton`, `quantileThreshold_eq_quantile`), matching all downstream
  equations in the paper.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  Nat NNReal ENNReal Topology

namespace Papers.arxiv_2606_17523

/-! ### Rank weights, quantile thresholds, and truncation weights -/

/-- The IGO surrogate objective `J(P) = ∫ x, W x ∂P` associated with a weight function `W`. -/
def surrogateObj {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (W : X → ℝ) : ℝ :=
  ∫ x, W x ∂P

/-- Defining formula for `surrogateObj`. -/
theorem surrogateObj_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X)
    (W : X → ℝ) : surrogateObj P W = ∫ x, W x ∂P := by rfl

/-- The rank-based weight `w(P.real {x' | f x' ≤ f x})` assigned to `x` by a shaping function `w`
and objective `f` under `P`. -/
def rankWeight {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (w : ℝ → ℝ) (x : X) : ℝ :=
  w (P.real {x' | f x' ≤ f x})

/-- Defining formula for `rankWeight`. -/
theorem rankWeight_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (w : ℝ → ℝ) (x : X) :
    rankWeight P f w x = w (P.real {x' | f x' ≤ f x}) := by rfl

/-- The set of `q`-quantiles `{u : ℝ | q ≤ P.real {x | f x ≤ u} ∧ 1 - q ≤ P.real {x | u ≤ f x}}`
of `f` under `P`. -/
def quantileSet {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) : Set ℝ :=
  {u : ℝ | q ≤ P.real {x | f x ≤ u} ∧ 1 - q ≤ P.real {x | u ≤ f x}}

/-- Defining formula for `quantileSet`. -/
theorem quantileSet_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) :
    quantileSet P f q = {u : ℝ | q ≤ P.real {x | f x ≤ u} ∧ 1 - q ≤ P.real {x | u ≤ f x}} := by rfl

/-- Membership characterization for `quantileSet`. -/
@[simp, grind =]
theorem mem_quantileSet {X : Type*} [MeasurableSpace X] {P : MeasureTheory.Measure X} {f : X → ℝ}
    {q u : ℝ} :
    u ∈ quantileSet P f q ↔ q ≤ P.real {x | f x ≤ u} ∧ 1 - q ≤ P.real {x | u ≤ f x} := by rfl

/-- The `q`-quantile threshold `κ^q = sSup (quantileSet P f q)` of `f` under `P`. -/
def quantileThreshold {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) : ℝ :=
  sSup (quantileSet P f q)

/-- Defining formula for `quantileThreshold`. -/
theorem quantileThreshold_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X)
    (f : X → ℝ) (q : ℝ) :
    quantileThreshold P f q = sSup (quantileSet P f q) := by rfl

/-- The literal upper-tail set `{u : ℝ | q ≤ P.real {x | f x ≤ u} ∧ P.real {x | u ≤ f x} ≤ 1 - q}`
with the unreversed second inequality. -/
def literalQuantileSet {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) : Set ℝ :=
  {u : ℝ | q ≤ P.real {x | f x ≤ u} ∧ P.real {x | u ≤ f x} ≤ 1 - q}

/-- Defining formula for `literalQuantileSet`. -/
theorem literalQuantileSet_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X)
    (f : X → ℝ) (q : ℝ) :
    literalQuantileSet P f q =
      {u : ℝ | q ≤ P.real {x | f x ≤ u} ∧ P.real {x | u ≤ f x} ≤ 1 - q} := by rfl

private lemma isProbabilityMeasure_map_quadObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    IsProbabilityMeasure ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_quadObj A).aemeasurable).mpr inferInstance

private lemma measureReal_quadObj_le_eq_cdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (u : ℝ) :
    (ProbabilityTheory.multivariateGaussian m C).real {x | quadObj A x ≤ u} =
      cdf ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)) u := by
  rw [Measure.cdf_map _ (quadObj A) (measurable_quadObj A).aemeasurable]; rfl

private lemma cdf_quantile_map_quadObj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    cdf ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A))
      (((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)).quantile q) = q := by
  have : IsProbabilityMeasure ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)) :=
    isProbabilityMeasure_map_quadObj A m C
  have : NullSingletonClass ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)) :=
    noAtoms_map_quadObj hA hC m
  exact Measure.cdf_quantile_of_noAtoms _ hq.1 hq.2

private lemma measureReal_quadObj_ge_eq_one_sub_cdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (m : EuclideanSpace ℝ ι) (u : ℝ) :
    (ProbabilityTheory.multivariateGaussian m C).real {x | u ≤ quadObj A x} =
      1 - cdf ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)) u := by
  let P := ProbabilityTheory.multivariateGaussian m C
  have hset : MeasurableSet {x : EuclideanSpace ℝ ι | quadObj A x ≤ u} :=
    measurable_quadObj A measurableSet_Iic
  have h2 : P.real {x | u < quadObj A x} = 1 - P.real {x | quadObj A x ≤ u} := by
    have hcompl : {x : EuclideanSpace ℝ ι | u < quadObj A x} = {x | quadObj A x ≤ u}ᶜ := by
      ext x; simp
    rw [hcompl, probReal_compl_eq_one_sub hset]
  have hae : ({x : EuclideanSpace ℝ ι | u ≤ quadObj A x} : Set _) =ᵐ[P] {x | u < quadObj A x} := by
    have hdiff1 : {x : EuclideanSpace ℝ ι | u ≤ quadObj A x} \ {x | u < quadObj A x} =
        {x | quadObj A x = u} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.symm.le, h.le⟩⟩
    have hdiff2 : {x : EuclideanSpace ℝ ι | u < quadObj A x} \ {x | u ≤ quadObj A x} = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_not]
      exact le_of_lt
    exact ae_eq_set.mpr ⟨by rw [hdiff1]; exact measure_quadObj_eq_zero hA hC m u,
      by rw [hdiff2]; exact measure_empty⟩
  rw [measureReal_congr hae, h2, measureReal_quadObj_le_eq_cdf]

/-- For positive definite `A` and `C` on a nonempty space and any `q ∈ (0, 1)`, the literal set
`literalQuantileSet (multivariateGaussian m C) (quadObj A) q` is not bounded above because every
`u ≥ ((multivariateGaussian m C).map (quadObj A)).quantile q` belongs to it. -/
theorem not_bddAbove_literalQuantileSet {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ¬ BddAbove (literalQuantileSet (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q) := by
  let P := ProbabilityTheory.multivariateGaussian m C
  let ν := P.map (quadObj A)
  intro ⟨B, hB⟩
  let u := max B (ν.quantile q) + 1
  have hu_ge : ν.quantile q ≤ u := (le_max_right B _).trans (by linarith)
  have hcdf : q ≤ cdf ν u := (Measure.quantile_le_iff ν hq.1 hq.2).mp hu_ge
  have hge := measureReal_quadObj_ge_eq_one_sub_cdf hA hC m u
  have hu_mem : u ∈ literalQuantileSet P (quadObj A) q := by
    rw [literalQuantileSet_def, Set.mem_ofPred_eq, measureReal_quadObj_le_eq_cdf, hge]
    exact ⟨hcdf, by linarith⟩
  have hu_le : u ≤ B := hB hu_mem
  have hB_lt : B < u := (le_max_left B _).trans_lt (by linarith)
  exact hB_lt.not_ge hu_le

/-- Concrete one-dimensional counterexample (`ι = Fin 1`, `A = 1`, `m = 0`, `C = 1`, `q = 1 / 2`)
witnessing that `literalQuantileSet` is not bounded above. -/
theorem not_bddAbove_literalQuantileSet_fin_one :
    ¬ BddAbove (literalQuantileSet
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (quadObj (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2)) :=
  not_bddAbove_literalQuantileSet Matrix.PosDef.one Matrix.PosDef.one 0
    (by constructor <;> norm_num)

/-- For positive definite `A` and `C` on a nonempty space and `q ∈ (0, 1)`, the repaired quantile
set `quantileSet (multivariateGaussian m C) (quadObj A) q` equals the singleton pushforward
quantile. -/
theorem quantileSet_eq_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    quantileSet (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q =
      {((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)).quantile q} := by
  let P := ProbabilityTheory.multivariateGaussian m C
  let ν := P.map (quadObj A)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map_quadObj A m C
  have : NullSingletonClass ν := noAtoms_map_quadObj hA hC m
  have hae_nonneg : ∀ᵐ y ∂ν, y ∈ Ici (0 : ℝ) :=
    (ae_map_iff (μ := P) (p := (· ∈ Ici (0 : ℝ))) (measurable_quadObj A).aemeasurable
      measurableSet_Ici).mpr (ae_of_all P fun x ↦ quadObj_nonneg hA.posSemidef x)
  have hcont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have hmono : StrictMonoOn (cdf ν) (Ici 0) := strictMonoOn_cdf_map_quadObj hA hC m
  ext u
  rw [mem_quantileSet, mem_singleton_iff, measureReal_quadObj_le_eq_cdf,
    measureReal_quadObj_ge_eq_one_sub_cdf hA hC m u]
  have hiff : (q ≤ cdf ν u ∧ 1 - q ≤ 1 - cdf ν u) ↔ cdf ν u = q :=
    ⟨fun h ↦ le_antisymm (by linarith [h.2]) h.1, fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  rw [hiff]
  constructor
  · intro hcdf
    have hu0 : u ∈ Ici (0 : ℝ) := by
      change 0 ≤ u
      by_contra! hu_neg
      have h0 := cdf_map_quadObj_eq_zero_of_nonpos hA hC m hu_neg.le
      linarith [hq.1]
    exact ((Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn ν ordConnected_Ici hae_nonneg
      hcont hmono hq).mpr ⟨hu0, hcdf⟩).symm
  · rintro rfl
    exact Measure.cdf_quantile_of_noAtoms ν hq.1 hq.2

/-- For positive definite `A` and `C` on a nonempty space and `q ∈ (0, 1)`, `quantileThreshold`
agrees with `Measure.quantile` of the pushforward law `(multivariateGaussian m C).map (quadObj A)`.
-/
theorem quantileThreshold_eq_quantile {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q =
      ((ProbabilityTheory.multivariateGaussian m C).map (quadObj A)).quantile q := by
  rw [quantileThreshold_def, quantileSet_eq_singleton hA hC m hq, csSup_singleton]

/-- For positive definite `A` and `C` on a nonempty space and `q ∈ (0, 1)`, the quantile threshold
`quantileThreshold (multivariateGaussian m C) (quadObj A) q` is strictly positive. -/
theorem quantileThreshold_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    0 < quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q := by
  rw [quantileThreshold_eq_quantile hA hC m hq]
  by_contra! hle
  have h0 := cdf_map_quadObj_eq_zero_of_nonpos hA hC m hle
  have hq_eq := cdf_quantile_map_quadObj hA hC m hq
  linarith [hq.1]

/-- Sublevel truncation indicator `I^≤(x) = 1_{f(x) ≤ κ^q}` at the `q`-quantile threshold. -/
def truncInd {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) (x : X) : ℝ :=
  {y | f y ≤ quantileThreshold P f q}.indicator (1 : X → ℝ) x

/-- Defining formula for `truncInd`. -/
theorem truncInd_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) (x : X) :
    truncInd P f q x = {y | f y ≤ quantileThreshold P f q}.indicator (1 : X → ℝ) x := by rfl

/-- Normalized quantile-based truncation weight `W^f(x) = q⁻¹ * truncInd P f q x`. -/
def truncWeight {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) (x : X) : ℝ :=
  q⁻¹ * truncInd P f q x

/-- Defining formula for `truncWeight`. -/
theorem truncWeight_def {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure X) (f : X → ℝ)
    (q : ℝ) (x : X) :
    truncWeight P f q x = q⁻¹ * truncInd P f q x := by rfl

section TruncationGaussian
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Under `N(m, C)` with positive definite `A` and `C`, the boundary `{x | quadObj A x = κ^q}` has
measure zero. -/
theorem measure_quadObj_eq_quantileThreshold {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) (q : ℝ) :
    (ProbabilityTheory.multivariateGaussian m C)
      {x | quadObj A x =
        quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q} = 0 :=
  measure_quadObj_eq_zero hA hC m _

/-- Under `N(m, C)` with positive definite `A` and `C` and `q ∈ (0, 1)`, the selected sublevel
region `{x | quadObj A x ≤ κ^q}` has exact probability `q`. -/
theorem measureReal_quadObj_le_quantileThreshold {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.multivariateGaussian m C).real
      {x | quadObj A x ≤
        quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q} = q := by
  rw [measureReal_quadObj_le_eq_cdf, quantileThreshold_eq_quantile hA hC m hq]
  exact cdf_quantile_map_quadObj hA hC m hq

/-- The expected value of the sublevel indicator `truncInd` under `N(m, C)` equals `q`. -/
theorem integral_truncInd_eq {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∫ x, truncInd (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x
      ∂(ProbabilityTheory.multivariateGaussian m C) = q := by
  simp_rw [truncInd_def]
  have hs : MeasurableSet {y : EuclideanSpace ℝ ι | quadObj A y ≤
      quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q} :=
    measurable_quadObj A measurableSet_Iic
  rw [integral_indicator_one hs]
  exact measureReal_quadObj_le_quantileThreshold hA hC m hq

/-- Normalization of the quantile truncation weight: `E[truncWeight] = 1` under `N(m, C)`. -/
theorem integral_truncWeight_eq_one {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x
      ∂(ProbabilityTheory.multivariateGaussian m C) = 1 := by
  simp_rw [truncWeight_def]
  rw [integral_const_mul, integral_truncInd_eq hA hC m hq, inv_mul_cancel₀ hq.1.ne']

/-- For positive definite `A` and `C` and `q ∈ (0, 1)`, the quantile truncation weight `truncWeight`
coincides pointwise with the rank-based weight associated with `z ↦ q⁻¹ * 1_{z ≤ q}`. -/
theorem truncWeight_eq_rankWeight {A C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (m : EuclideanSpace ℝ ι) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∀ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x =
      rankWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A)
        (fun z ↦ q⁻¹ * (Set.Iic q).indicator (1 : ℝ → ℝ) z) x := by
  intro x
  let P := ProbabilityTheory.multivariateGaussian m C
  let ν := P.map (quadObj A)
  have hκ_eq : quantileThreshold P (quadObj A) q = ν.quantile q :=
    quantileThreshold_eq_quantile hA hC m hq
  have hκ_pos : 0 ≤ ν.quantile q := (hκ_eq ▸ quantileThreshold_pos hA hC m hq).le
  have hx_nonneg : 0 ≤ quadObj A x := quadObj_nonneg hA.posSemidef x
  have hcdf_κ : cdf ν (ν.quantile q) = q := cdf_quantile_map_quadObj hA hC m hq
  have hiff : quadObj A x ≤ quantileThreshold P (quadObj A) q ↔
      P.real {x' | quadObj A x' ≤ quadObj A x} ≤ q := by
    rw [hκ_eq, measureReal_quadObj_le_eq_cdf]
    refine ⟨fun h ↦ (monotone_cdf ν h).trans_eq hcdf_κ, fun h ↦ ?_⟩
    by_contra! hlt
    exact (strictMonoOn_cdf_map_quadObj hA hC m hκ_pos hx_nonneg hlt).not_ge
      (h.trans_eq hcdf_κ.symm)
  rw [truncWeight_def, truncInd_def, rankWeight_def]
  congr 1
  by_cases hx : quadObj A x ≤ quantileThreshold P (quadObj A) q
  · have hzx : P.real {x' | quadObj A x' ≤ quadObj A x} ≤ q := hiff.mp hx
    have h1 : {y | quadObj A y ≤ quantileThreshold P (quadObj A) q}.indicator
        (1 : EuclideanSpace ℝ ι → ℝ) x = 1 := indicator_of_mem hx _
    have h2 : (Set.Iic q).indicator (1 : ℝ → ℝ) (P.real {x' | quadObj A x' ≤ quadObj A x}) = 1 :=
      indicator_of_mem hzx _
    exact h1.trans h2.symm
  · have hzx : ¬ P.real {x' | quadObj A x' ≤ quadObj A x} ≤ q := fun h ↦ hx (hiff.mpr h)
    have h1 : {y | quadObj A y ≤ quantileThreshold P (quadObj A) q}.indicator
        (1 : EuclideanSpace ℝ ι → ℝ) x = 0 := indicator_of_notMem hx _
    have h2 : (Set.Iic q).indicator (1 : ℝ → ℝ) (P.real {x' | quadObj A x' ≤ quadObj A x}) = 0 :=
      indicator_of_notMem hzx _
    exact h1.trans h2.symm

end TruncationGaussian

/-! ### Expectation-parameter update and Gaussian IGO dynamics -/

/-- Under normalized weights (`∫ x, W x ∂P = 1`), the natural-gradient update in expectation
parameters `η + τ • ∫ x, W x • (T x - η) ∂P` equals the convex combination
`(1 - τ) • η + τ • ∫ x, W x • T x ∂P`. -/
theorem igoEtaUpdate_eq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : MeasureTheory.Measure X} {T : X → E} {W : X → ℝ}
    (hWT : MeasureTheory.Integrable (fun x ↦ W x • T x) P)
    (hW : MeasureTheory.Integrable W P) (hW1 : ∫ x, W x ∂P = 1) (η : E) (τ : ℝ) :
    η + τ • ∫ x, W x • (T x - η) ∂P = (1 - τ) • η + τ • ∫ x, W x • T x ∂P := by
  have hsub : (fun x ↦ W x • (T x - η)) = fun x ↦ W x • T x - W x • η := by
    ext x; exact smul_sub (W x) (T x) η
  rw [hsub, integral_sub hWT (hW.smul_const η), integral_smul_const, hW1, one_smul, smul_sub,
    sub_smul, one_smul]
  abel

section GaussianIGOUpdate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncation-weighted mean vector `m⋆ = E_{x ∼ N(m, C)}[W^f(x) x]`. -/
def weightedMean (A : Matrix ι ι ℝ) (q : ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι :=
  ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x • x
    ∂(ProbabilityTheory.multivariateGaussian m C)

/-- Defining formula for `weightedMean`. -/
theorem weightedMean_def (A : Matrix ι ι ℝ) (q : ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    weightedMean A q m C =
      ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x • x
        ∂(ProbabilityTheory.multivariateGaussian m C) := by rfl

/-- Truncation-weighted covariance matrix `C⋆ = E_{x ∼ N(m, C)}[W^f(x) (x - m⋆)(x - m⋆)ᵀ]`. -/
def weightedCov (A : Matrix ι ι ℝ) (q : ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x •
      Matrix.vecMulVec (x - weightedMean A q m C).ofLp (x - weightedMean A q m C).ofLp
    ∂(ProbabilityTheory.multivariateGaussian m C)

/-- Defining formula for `weightedCov`. -/
theorem weightedCov_def (A : Matrix ι ι ℝ) (q : ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    weightedCov A q m C =
      ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x •
          Matrix.vecMulVec (x - weightedMean A q m C).ofLp (x - weightedMean A q m C).ofLp
        ∂(ProbabilityTheory.multivariateGaussian m C) := by rfl

private def matrixEntryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma measurable_truncWeight_gaussian (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Measurable (truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q) := by
  have hs : MeasurableSet {y : EuclideanSpace ℝ ι | quadObj A y ≤
      quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q} :=
    measurable_quadObj A measurableSet_Iic
  have h : truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q =
      fun x ↦ q⁻¹ * {y | quadObj A y ≤
        quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q}.indicator
        (1 : EuclideanSpace ℝ ι → ℝ) x := by
    ext x; rw [truncWeight_def, truncInd_def]
  rw [h]
  exact measurable_const.mul ((measurable_const : Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator
    hs)

private lemma abs_truncWeight_le (A : Matrix ι ι ℝ) (q : ℝ) (m : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    |truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x| ≤ |q⁻¹| := by
  rw [truncWeight_def, truncInd_def, abs_mul]
  by_cases hx : quadObj A x ≤
      quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q
  · rw [indicator_of_mem hx, Pi.one_apply, abs_one, mul_one]
  · rw [indicator_of_notMem hx, abs_zero, mul_zero]; exact abs_nonneg _

private lemma truncWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (A : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x := by
  rw [truncWeight_def, truncInd_def]
  refine mul_nonneg (inv_nonneg.mpr hq) ?_
  by_cases hx : quadObj A x ≤
      quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q
  · rw [indicator_of_mem hx, Pi.one_apply]; exact zero_le_one
  · rw [indicator_of_notMem hx]

private lemma integrable_truncWeight_gaussian (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Integrable (truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q)
      (ProbabilityTheory.multivariateGaussian m C) :=
  (integrable_const |q⁻¹|).mono' (measurable_truncWeight_gaussian A q m C).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_truncWeight_le A q m C x)

private lemma integrable_norm_pow_multivariateGaussian (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ k)
      (ProbabilityTheory.multivariateGaussian m C) := by
  simpa using (IsGaussian.memLp_id (ProbabilityTheory.multivariateGaussian m C) k
    (by simp)).integrable_norm_pow' (p := k)

private lemma integrable_truncWeight_smul_id (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Integrable
      (fun x ↦ truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x • x)
      (ProbabilityTheory.multivariateGaussian m C) := by
  refine ((integrable_norm_pow_multivariateGaussian m C 1).const_mul |q⁻¹|).mono'
    ((measurable_truncWeight_gaussian A q m C).smul measurable_id).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, pow_one]
  exact mul_le_mul_of_nonneg_right (abs_truncWeight_le A q m C x) (norm_nonneg x)

private lemma opNorm_vecMulVec_le (z : EuclideanSpace ℝ ι) :
    ‖Matrix.vecMulVec z.ofLp z.ofLp‖ ≤ ‖z‖ ^ 2 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖z‖) fun w ↦ ?_
  have hact : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.vecMulVec z.ofLp z.ofLp) w =
      ⟪z, w⟫_ℝ • z := by
    ext r
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hact, norm_smul, Real.norm_eq_abs]
  calc |⟪z, w⟫_ℝ| * ‖z‖ ≤ (‖z‖ * ‖w‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z w) (norm_nonneg z)
    _ = ‖z‖ ^ 2 * ‖w‖ := by ring

private lemma integrable_truncWeight_smul_vecMulVec_sub (A : Matrix ι ι ℝ) (q : ℝ)
    (m c : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x •
        Matrix.vecMulVec (x - c).ofLp (x - c).ofLp)
      (ProbabilityTheory.multivariateGaussian m C) := by
  let P := ProbabilityTheory.multivariateGaussian m C
  have hnorm_sub : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - c‖ ^ 2) P := by
    have hm : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - c) 2 P :=
      (IsGaussian.memLp_id P 2 (by simp)).sub (memLp_const c)
    simpa using hm.integrable_norm_pow' (p := 2)
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      Matrix.vecMulVec (x - c).ofLp (x - c).ofLp) := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    simp only [Matrix.vecMulVec_apply, WithLp.ofLp_sub, Pi.sub_apply]
    fun_prop
  refine (hnorm_sub.const_mul |q⁻¹|).mono'
    (((measurable_truncWeight_gaussian A q m C).aestronglyMeasurable).smul
      hcont.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_truncWeight_le A q m C x) (opNorm_vecMulVec_le (x - c))
    (norm_nonneg _) (abs_nonneg _)

private lemma integrable_truncWeight_vecMulVec_sub_entry (A : Matrix ι ι ℝ) (q : ℝ)
    (m c : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x *
        ((x - c).ofLp i * (x - c).ofLp j))
      (ProbabilityTheory.multivariateGaussian m C) :=
  (matrixEntryCLM i j).integrable_comp (integrable_truncWeight_smul_vecMulVec_sub A q m c C)

private lemma weightedCov_apply_eq_integral (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (i j : ι) :
    weightedCov A q m C i j =
      ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x *
          ((x - weightedMean A q m C).ofLp i * (x - weightedMean A q m C).ofLp j)
        ∂(ProbabilityTheory.multivariateGaussian m C) := by
  rw [weightedCov_def]
  change matrixEntryCLM i j _ = _
  exact ((matrixEntryCLM i j).integral_comp_comm
    (integrable_truncWeight_smul_vecMulVec_sub A q m (weightedMean A q m C) C)).symm

private lemma dotProduct_weightedCov_mulVec (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (u : ι → ℝ) :
    star u ⬝ᵥ (weightedCov A q m C *ᵥ u) =
      ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x *
          ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), x - weightedMean A q m C⟫_ℝ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian m C) := by
  let P := ProbabilityTheory.multivariateGaussian m C
  let c := weightedMean A q m C
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hterm_int : ∀ i j : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦
      u i * u j * (truncWeight P (quadObj A) q x * ((x - c).ofLp i * (x - c).ofLp j))) P :=
    fun i j ↦ (integrable_truncWeight_vecMulVec_sub_entry A q m c C i j).const_mul (u i * u j)
  calc
    star u ⬝ᵥ (weightedCov A q m C *ᵥ u)
      = ∑ i : ι, ∑ j : ι, u i * u j * weightedCov A q m C i j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : ι, ∑ j : ι,
          ∫ x, u i * u j * (truncWeight P (quadObj A) q x * ((x - c).ofLp i * (x - c).ofLp j)) ∂P :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [weightedCov_apply_eq_integral, integral_const_mul]
    _ = ∫ x, (∑ i : ι, ∑ j : ι,
          u i * u j * (truncWeight P (quadObj A) q x * ((x - c).ofLp i * (x - c).ofLp j))) ∂P := by
        simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j]
        rw [← integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    _ = ∫ x, truncWeight P (quadObj A) q x * ⟪uE, x - c⟫_ℝ ^ 2 ∂P := by
        congr 1; ext x
        have hin : ⟪uE, x - c⟫_ℝ = ∑ i : ι, u i * (x - c).ofLp i := by
          rw [PiLp.inner_apply]
          simp only [uE, RCLike.inner_apply, conj_trivial]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hin, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any `0 ≤ q`, the truncation-weighted covariance matrix `weightedCov A q m C` is positive
semidefinite. -/
theorem posSemidef_weightedCov (A : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    (weightedCov A q m C).PosSemidef := by
  have hsymm : (weightedCov A q m C).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    rw [weightedCov_apply_eq_integral, weightedCov_apply_eq_integral]
    congr 1; ext x; ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun u ↦ ?_
  rw [dotProduct_weightedCov_mulVec]
  exact integral_nonneg fun x ↦ mul_nonneg (truncWeight_nonneg hq A m C x) (sq_nonneg _)

/-- For positive definite `A` and `C` on a nonempty space and `q ∈ (0, 1)`, the truncation-weighted
covariance matrix `weightedCov A q m C` is strictly positive definite. -/
theorem posDef_weightedCov [Nonempty ι] {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (m : EuclideanSpace ℝ ι) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    (weightedCov A q m C).PosDef := by
  let P := ProbabilityTheory.multivariateGaussian m C
  let κ := quantileThreshold P (quadObj A) q
  let mStar := weightedMean A q m C
  have hκ_pos : 0 < κ := quantileThreshold_pos hA hC m hq
  have hq_pos : 0 < q := hq.1
  have hsupp : P.support = Set.univ := by
    rw [TauCeti.Probability.support_multivariateGaussian hC.posSemidef m]; ext x
    simp only [Set.mem_univ, iff_true, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      LinearMap.mem_range]
    refine ⟨(C.toEuclideanCLE hC.det_pos.ne').symm (x - m), ?_⟩
    rw [← C.toEuclideanCLE_apply hC.det_pos.ne', ContinuousLinearEquiv.apply_symm_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_weightedCov A hq_pos.le m C).isHermitian fun u hu ↦ ?_
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have huE_ne : uE ≠ 0 := fun h0 ↦ hu (by simpa [uE] using congrArg WithLp.ofLp h0)
  have hex : ∃ x₀ : EuclideanSpace ℝ ι, quadObj A x₀ < κ ∧ ⟪uE, x₀ - mStar⟫_ℝ ≠ 0 := by
    by_cases h0 : ⟪uE, (0 : EuclideanSpace ℝ ι) - mStar⟫_ℝ ≠ 0
    · exact ⟨0, by rw [quadObj_zero]; exact hκ_pos, h0⟩
    · push Not at h0
      have hqu : 0 < quadObj A uE := quadObj_pos hA huE_ne
      let r : ℝ := (1 / 2) * Real.sqrt (κ / quadObj A uE)
      have hr_pos : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hκ_pos hqu))
      refine ⟨r • uE, ?_, ?_⟩
      · have hqr : quadObj A (r • uE) = r ^ 2 * quadObj A uE := by
          rw [quadObj_def, map_smul, real_inner_smul_left, real_inner_smul_right, ← quadObj_def]
          ring
        have hr2 : r ^ 2 * quadObj A uE = κ / 4 := by
          dsimp only [r]
          rw [mul_pow, Real.sq_sqrt (div_nonneg hκ_pos.le hqu.le)]
          field_simp [hqu.ne']; ring
        linarith
      · have hin : ⟪uE, r • uE - mStar⟫_ℝ = r * ‖uE‖ ^ 2 := by
          have hsub : r • uE - mStar = r • uE + (0 - mStar) := by abel
          rw [hsub, inner_add_right, h0, add_zero, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
        rw [hin]
        exact (mul_pos hr_pos (sq_pos_of_pos (norm_pos_iff.mpr huE_ne))).ne'
  obtain ⟨x₀, hx₀_κ, hx₀_in⟩ := hex
  let δ : ℝ := |⟪uE, x₀ - mStar⟫_ℝ| / 2
  have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hx₀_in)
  let V : Set (EuclideanSpace ℝ ι) :=
    {x | quadObj A x < κ} ∩ {x | δ < |⟪uE, x - mStar⟫_ℝ|}
  have hcont_in : Continuous (fun x : EuclideanSpace ℝ ι ↦ |⟪uE, x - mStar⟫_ℝ|) :=
    continuous_abs.comp (continuous_const.inner (continuous_id.sub continuous_const))
  have hV_open : IsOpen V :=
    (isOpen_lt (continuous_quadObj A) continuous_const).inter
      (isOpen_lt continuous_const hcont_in)
  have hx₀V : x₀ ∈ V := ⟨hx₀_κ, by dsimp [δ]; linarith [abs_pos.mpr hx₀_in]⟩
  have hPV_pos : 0 < P.real V := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top P V)
    exact ((Measure.mem_support_iff_forall x₀).mp (by simp [hsupp]) V (hV_open.mem_nhds hx₀V)).ne'
  let f : EuclideanSpace ℝ ι → ℝ := fun x ↦
    truncWeight P (quadObj A) q x * ⟪uE, x - mStar⟫_ℝ ^ 2
  have hf_int : Integrable f P := by
    have hpt : ∀ x, f x = ∑ i : ι, ∑ j : ι,
        u i * u j *
          (truncWeight P (quadObj A) q x * ((x - mStar).ofLp i * (x - mStar).ofLp j)) := by
      intro x
      have hin : ⟪uE, x - mStar⟫_ℝ = ∑ i : ι, u i * (x - mStar).ofLp i := by
        rw [PiLp.inner_apply]
        simp only [uE, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      dsimp only [f]
      rw [hin, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [funext hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_truncWeight_vecMulVec_sub_entry A q m mStar C i j).const_mul (u i * u j)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (truncWeight_nonneg hq_pos.le A m C x) (sq_nonneg _)
  have hf_V : ∀ x ∈ V, q⁻¹ * δ ^ 2 ≤ f x := fun x hx ↦ by
    have hxE : quadObj A x ≤ κ := hx.1.le
    have hw : truncWeight P (quadObj A) q x = q⁻¹ := by
      rw [truncWeight_def, truncInd_def, indicator_of_mem hxE, Pi.one_apply, mul_one]
    have hsq : δ ^ 2 ≤ ⟪uE, x - mStar⟫_ℝ ^ 2 := by
      rw [← sq_abs ⟪uE, x - mStar⟫_ℝ]
      exact pow_le_pow_left₀ hδ_pos.le hx.2.le 2
    dsimp only [f]
    rw [hw]
    exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hq_pos.le)
  rw [dotProduct_weightedCov_mulVec]
  calc
    0 < (q⁻¹ * δ ^ 2) * P.real V := mul_pos (mul_pos (inv_pos.mpr hq_pos) (sq_pos_of_pos hδ_pos))
        hPV_pos
    _ = ∫ _ in V, (q⁻¹ * δ ^ 2) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in V, f x ∂P :=
        setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn
          hV_open.measurableSet hf_V
    _ ≤ ∫ x, f x ∂P := setIntegral_le_integral hf_int (ae_of_all P hf_nonneg)

/-- One step `(m, C) ↦ (m', C')` of the multivariate Gaussian IGO update with objective Hessian `A`,
quantile level `q`, and learning rate `τ`. -/
def igoStep (A : Matrix ι ι ℝ) (q τ : ℝ) (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let mStar := weightedMean A q θ.1 θ.2
  let cStar := weightedCov A q θ.1 θ.2
  ((1 - τ) • θ.1 + τ • mStar,
    (1 - τ) • θ.2 + τ • cStar +
      (τ * (1 - τ)) • Matrix.vecMulVec (mStar - θ.1).ofLp (mStar - θ.1).ofLp)

/-- Defining formula for `igoStep`. -/
theorem igoStep_def (A : Matrix ι ι ℝ) (q τ : ℝ) (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    igoStep A q τ θ =
      let mStar := weightedMean A q θ.1 θ.2
      let cStar := weightedCov A q θ.1 θ.2
      ((1 - τ) • θ.1 + τ • mStar,
        (1 - τ) • θ.2 + τ • cStar +
          (τ * (1 - τ)) • Matrix.vecMulVec (mStar - θ.1).ofLp (mStar - θ.1).ofLp) := by rfl

/-- First (mean) component of `igoStep`. -/
@[simp, grind =]
theorem igoStep_fst (A : Matrix ι ι ℝ) (q τ : ℝ) (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (igoStep A q τ θ).1 = (1 - τ) • θ.1 + τ • weightedMean A q θ.1 θ.2 := by rfl

/-- Second (covariance) component of `igoStep`. -/
@[simp, grind =]
theorem igoStep_snd (A : Matrix ι ι ℝ) (q τ : ℝ) (θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    (igoStep A q τ θ).2 =
      (1 - τ) • θ.2 + τ • weightedCov A q θ.1 θ.2 +
        (τ * (1 - τ)) •
          Matrix.vecMulVec (weightedMean A q θ.1 θ.2 - θ.1).ofLp
            (weightedMean A q θ.1 θ.2 - θ.1).ofLp := by rfl

private lemma secondMoment_matrix_integral_eq (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (i j : ι) :
    (∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x •
        Matrix.vecMulVec x.ofLp x.ofLp ∂(ProbabilityTheory.multivariateGaussian m C)) i j =
      ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x *
          (x.ofLp i * x.ofLp j) ∂(ProbabilityTheory.multivariateGaussian m C) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦
      truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x •
        Matrix.vecMulVec x.ofLp x.ofLp)
      (ProbabilityTheory.multivariateGaussian m C) := by
    simpa using integrable_truncWeight_smul_vecMulVec_sub A q m 0 C
  change matrixEntryCLM i j _ = _
  exact ((matrixEntryCLM i j).integral_comp_comm hint).symm

/-- Equivalence between the Gaussian IGO update `(m_{t+1}, C_{t+1})` and the expectation-parameter
update on the second-moment sufficient statistic `T₂(x) = x xᵀ`:
`C_{t+1} + m_{t+1} m_{t+1}ᵀ = (1 - τ) (C + m mᵀ) + τ E[W^f(x) x xᵀ]`. -/
theorem igoStep_secondMoment_eq [Nonempty ι] {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (m : EuclideanSpace ℝ ι) (τ : ℝ) :
    (igoStep A q τ (m, C)).2 +
        Matrix.vecMulVec (igoStep A q τ (m, C)).1.ofLp (igoStep A q τ (m, C)).1.ofLp =
      (1 - τ) • (C + Matrix.vecMulVec m.ofLp m.ofLp) +
        τ • ∫ x, truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x •
            Matrix.vecMulVec x.ofLp x.ofLp ∂(ProbabilityTheory.multivariateGaussian m C) := by
  let P := ProbabilityTheory.multivariateGaussian m C
  let W := truncWeight P (quadObj A) q
  let mStar := weightedMean A q m C
  have hW_int : Integrable W P := integrable_truncWeight_gaussian A q m C
  have hW_one : ∫ x, W x ∂P = 1 := integral_truncWeight_eq_one hA hC m hq
  have hmStar_eval : ∀ k : ι, mStar.ofLp k = ∫ x, W x * x.ofLp k ∂P := fun k ↦ by
    have hint_wx := integrable_truncWeight_smul_id A q m C
    have hcoord : ∀ r : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ (W x • x) r) P :=
      integrable_piLp_iff.mp hint_wx
    dsimp only [mStar]
    rw [weightedMean_def]
    exact eval_integral_piLp hcoord k
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
    igoStep_snd, igoStep_fst, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, weightedCov_apply_eq_integral,
    secondMoment_matrix_integral_eq]
  simp only [Matrix.vecMulVec_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hxx_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ W x * (x.ofLp i * x.ofLp j)) P := by
    simpa using integrable_truncWeight_vecMulVec_sub_entry A q m 0 C i j
  have hxi_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ W x * x.ofLp i) P :=
    (integrable_piLp_iff.mp (integrable_truncWeight_smul_id A q m C)) i
  have hxj_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ W x * x.ofLp j) P :=
    (integrable_piLp_iff.mp (integrable_truncWeight_smul_id A q m C)) j
  have hcStar_ij : ∫ x, W x * ((x - mStar).ofLp i * (x - mStar).ofLp j) ∂P =
      (∫ x, W x * (x.ofLp i * x.ofLp j) ∂P) - mStar.ofLp i * mStar.ofLp j := by
    have hexp : (fun x : EuclideanSpace ℝ ι ↦ W x * ((x - mStar).ofLp i * (x - mStar).ofLp j)) =
        fun x ↦ (W x * (x.ofLp i * x.ofLp j) - mStar.ofLp j * (W x * x.ofLp i)) -
          (mStar.ofLp i * (W x * x.ofLp j) - (mStar.ofLp i * mStar.ofLp j) * W x) := by
      ext x; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
    have hsub1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        W x * (x.ofLp i * x.ofLp j) - mStar.ofLp j * (W x * x.ofLp i)) P :=
      hxx_int.sub (hxi_int.const_mul _)
    have hsub2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        mStar.ofLp i * (W x * x.ofLp j) - (mStar.ofLp i * mStar.ofLp j) * W x) P :=
      (hxj_int.const_mul _).sub (hW_int.const_mul _)
    rw [hexp, integral_sub hsub1 hsub2, integral_sub hxx_int (hxi_int.const_mul _),
      integral_sub (hxj_int.const_mul _) (hW_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, ← hmStar_eval i, ← hmStar_eval j, hW_one]
    ring
  change (1 - τ) * C i j + τ * ∫ x, W x * ((x - mStar).ofLp i * (x - mStar).ofLp j) ∂P +
      τ * (1 - τ) * ((mStar.ofLp i - m.ofLp i) * (mStar.ofLp j - m.ofLp j)) +
      ((1 - τ) * m.ofLp i + τ * mStar.ofLp i) * ((1 - τ) * m.ofLp j + τ * mStar.ofLp j) =
    (1 - τ) * (C i j + m.ofLp i * m.ofLp j) + τ * ∫ x, W x * (x.ofLp i * x.ofLp j) ∂P
  rw [hcStar_ij]
  ring

/-- `t`-fold iteration `(m_t, C_t) = (igoStep A q τ)^[t] (m₀, C₀)` of the Gaussian IGO update. -/
def igoIter (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (igoStep A q τ)^[t] (m₀, C₀)

/-- Defining formula for `igoIter`. -/
theorem igoIter_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoIter A q τ m₀ C₀ t = (igoStep A q τ)^[t] (m₀, C₀) := by rfl

/-- Mean vector `m_t` at iteration `t` of the Gaussian IGO update. -/
def igoMean (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  (igoIter A q τ m₀ C₀ t).1

/-- Defining formula for `igoMean`. -/
theorem igoMean_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoMean A q τ m₀ C₀ t = (igoIter A q τ m₀ C₀ t).1 := by rfl

/-- Initial mean `m_0 = m₀`. -/
@[simp, grind =]
theorem igoMean_zero (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) :
    igoMean A q τ m₀ C₀ 0 = m₀ := by rfl

/-- Covariance matrix `C_t` at iteration `t` of the Gaussian IGO update. -/
def igoCov (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    Matrix ι ι ℝ :=
  (igoIter A q τ m₀ C₀ t).2

/-- Defining formula for `igoCov`. -/
theorem igoCov_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoCov A q τ m₀ C₀ t = (igoIter A q τ m₀ C₀ t).2 := by rfl

/-- Initial covariance `C_0 = C₀`. -/
@[simp, grind =]
theorem igoCov_zero (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) :
    igoCov A q τ m₀ C₀ 0 = C₀ := by rfl

/-- One-step recurrence for `igoMean`. -/
theorem igoMean_succ (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoMean A q τ m₀ C₀ (t + 1) =
      (1 - τ) • igoMean A q τ m₀ C₀ t +
        τ • weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) := by
  rw [igoMean_def, igoIter_def, Function.iterate_succ_apply', ← igoIter_def, igoStep_fst,
    ← igoMean_def, ← igoCov_def]

/-- One-step recurrence for `igoCov`. -/
theorem igoCov_succ (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoCov A q τ m₀ C₀ (t + 1) =
      (1 - τ) • igoCov A q τ m₀ C₀ t +
        τ • weightedCov A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) +
        (τ * (1 - τ)) •
          Matrix.vecMulVec
            (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
              igoMean A q τ m₀ C₀ t).ofLp
            (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
              igoMean A q τ m₀ C₀ t).ofLp := by
  rw [igoCov_def, igoIter_def, Function.iterate_succ_apply', ← igoIter_def, igoStep_snd,
    ← igoMean_def, ← igoCov_def]

/-- Search distribution `P_t = N(m_t, C_t)` at iteration `t` of the Gaussian IGO update. -/
def igoDist (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t)

/-- Defining formula for `igoDist`. -/
theorem igoDist_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoDist A q τ m₀ C₀ t =
      ProbabilityTheory.multivariateGaussian (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) := by
  rfl

/-- Preservation of positive definiteness along the Gaussian IGO trajectory for `q ∈ (0, 1)` and
`τ ∈ (0, 1]`. -/
theorem posDef_igoCov [Nonempty ι] {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∀ t : ℕ, (igoCov A q τ m₀ C₀ t).PosDef := by
  intro t
  induction t with
  | zero => simpa using hC₀
  | succ t ih =>
    rw [igoCov_succ]
    have h1 : ((1 - τ) • igoCov A q τ m₀ C₀ t).PosSemidef :=
      ih.posSemidef.smul (sub_nonneg.mpr hτ.2)
    have h2 : (τ • weightedCov A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t)).PosDef :=
      (posDef_weightedCov hA ih (igoMean A q τ m₀ C₀ t) hq).smul hτ.1
    have hvec : (Matrix.vecMulVec
        (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
          igoMean A q τ m₀ C₀ t).ofLp
        (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
          igoMean A q τ m₀ C₀ t).ofLp).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star
        (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
          igoMean A q τ m₀ C₀ t).ofLp
    have h3 : ((τ * (1 - τ)) •
        Matrix.vecMulVec
          (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
            igoMean A q τ m₀ C₀ t).ofLp
          (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
            igoMean A q τ m₀ C₀ t).ofLp).PosSemidef :=
      hvec.smul (mul_nonneg hτ.1.le (sub_nonneg.mpr hτ.2))
    exact (Matrix.PosDef.posSemidef_add h1 h2).add_posSemidef h3

end GaussianIGOUpdate

/-! ### Monotone improvement of the expected objective -/

private lemma quadObj_eq_trace_mul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadObj A x = (A * Matrix.vecMulVec x.ofLp x.ofLp).trace := by
  rw [quadObj_def, PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section MonotoneImprovement
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exact one-step recurrence for the expected quadratic objective under the Gaussian IGO update:
`V(P_{t+1}) = (1 - τ) V(P_t) + τ E_{x ∼ P_t}[W_t^f(x) f(x)]`. -/
theorem expectedObj_igoDist_succ {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∀ t : ℕ, expectedObj A (igoDist A q τ m₀ C₀ (t + 1)) =
      (1 - τ) * expectedObj A (igoDist A q τ m₀ C₀ t) +
        τ * ∫ x, truncWeight (igoDist A q τ m₀ C₀ t) (quadObj A) q x * quadObj A x
            ∂(igoDist A q τ m₀ C₀ t) := by
  intro t
  let m_t := igoMean A q τ m₀ C₀ t
  let C_t := igoCov A q τ m₀ C₀ t
  let P_t := igoDist A q τ m₀ C₀ t
  have hC_t : C_t.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
  have hC_succ : (igoCov A q τ m₀ C₀ (t + 1)).PosDef :=
    posDef_igoCov hA hC₀ m₀ hq hτ (t + 1)
  have hexp_t : expectedObj A P_t = (A * (C_t + Matrix.vecMulVec m_t.ofLp m_t.ofLp)).trace := by
    dsimp only [P_t]
    rw [igoDist_def, expectedObj_multivariateGaussian hA.isHermitian hC_t.posSemidef m_t,
      quadObj_eq_trace_mul_vecMulVec, Matrix.mul_add, Matrix.trace_add, add_comm]
  have hexp_succ : expectedObj A (igoDist A q τ m₀ C₀ (t + 1)) =
      (A * (igoCov A q τ m₀ C₀ (t + 1) +
        Matrix.vecMulVec (igoMean A q τ m₀ C₀ (t + 1)).ofLp
          (igoMean A q τ m₀ C₀ (t + 1)).ofLp)).trace := by
    rw [igoDist_def, expectedObj_multivariateGaussian hA.isHermitian hC_succ.posSemidef,
      quadObj_eq_trace_mul_vecMulVec, Matrix.mul_add, Matrix.trace_add, add_comm]
  have hstep : igoCov A q τ m₀ C₀ (t + 1) +
      Matrix.vecMulVec (igoMean A q τ m₀ C₀ (t + 1)).ofLp
        (igoMean A q τ m₀ C₀ (t + 1)).ofLp =
      (1 - τ) • (C_t + Matrix.vecMulVec m_t.ofLp m_t.ofLp) +
        τ • ∫ x, truncWeight P_t (quadObj A) q x • Matrix.vecMulVec x.ofLp x.ofLp ∂P_t := by
    have h1 : igoMean A q τ m₀ C₀ (t + 1) = (igoStep A q τ (m_t, C_t)).1 := by
      rw [igoMean_succ, igoStep_fst]
    have h2 : igoCov A q τ m₀ C₀ (t + 1) = (igoStep A q τ (m_t, C_t)).2 := by
      rw [igoCov_succ, igoStep_snd]
    rw [h1, h2]
    exact igoStep_secondMoment_eq hA hC_t hq m_t τ
  let trCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (A * M).trace
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r M ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hint : Integrable
      (fun x : EuclideanSpace ℝ ι ↦
        truncWeight P_t (quadObj A) q x • Matrix.vecMulVec x.ofLp x.ofLp) P_t := by
    simpa [P_t, igoDist_def] using integrable_truncWeight_smul_vecMulVec_sub A q m_t 0 C_t
  have htr_int : (A * ∫ x, truncWeight P_t (quadObj A) q x • Matrix.vecMulVec x.ofLp x.ofLp
        ∂P_t).trace =
      ∫ x, truncWeight P_t (quadObj A) q x * quadObj A x ∂P_t := by
    change trCLM (∫ x, truncWeight P_t (quadObj A) q x • Matrix.vecMulVec x.ofLp x.ofLp ∂P_t) = _
    rw [← trCLM.integral_comp_comm hint]
    congr 1; ext x
    change (A * (truncWeight P_t (quadObj A) q x • Matrix.vecMulVec x.ofLp x.ofLp)).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, quadObj_eq_trace_mul_vecMulVec]
  rw [hexp_succ, hstep, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← hexp_t, htr_int]

/-- One-step monotone progress bound on the expected quadratic objective under Gaussian IGO updates
in terms of the second and fourth centered objective moments `μ_{t,(2)}` and `μ_{t,(4)}`. -/
theorem expectedObj_igoDist_succ_le {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∀ t : ℕ, expectedObj A (igoDist A q τ m₀ C₀ (t + 1)) ≤
      expectedObj A (igoDist A q τ m₀ C₀ t) -
        τ * (1 - q) *
          Real.sqrt (1 / (centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 /
            (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 + 3)) *
          Real.sqrt (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) := by
  intro t
  let m_t := igoMean A q τ m₀ C₀ t
  let C_t := igoCov A q τ m₀ C₀ t
  let P_t := igoDist A q τ m₀ C₀ t
  have hC_t : C_t.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
  have : IsProbabilityMeasure P_t := by
    dsimp only [P_t]
    rw [igoDist_def]
    infer_instance
  let κ := quantileThreshold P_t (quadObj A) q
  let μ₂ := centralObjMoment A P_t 2
  let μ₄ := centralObjMoment A P_t 4
  have hμ₂_pos : 0 < μ₂ := by
    dsimp only [μ₂, P_t]
    rw [igoDist_def]
    exact centralObjMoment_two_pos hA hC_t m_t
  have hμ₄_nonneg : 0 ≤ μ₄ := by
    dsimp only [μ₄]
    rw [centralObjMoment_def]
    exact integral_nonneg fun x ↦ by positivity
  have hf_int : Integrable (quadObj A) P_t := integrable_quadObj_multivariateGaussian A m_t C_t
  have hf_lp4 : MemLp (quadObj A) 4 P_t :=
    memLp_quadObj_multivariateGaussian A m_t C_t 4
  have hf_meas : Measurable (quadObj A) := measurable_quadObj A
  have hmass : P_t.real {x | quadObj A x ≤ κ} = q :=
    measureReal_quadObj_le_quantileThreshold hA hC_t m_t hq
  have hs_κ : MeasurableSet {y : EuclideanSpace ℝ ι | quadObj A y ≤ κ} :=
    hf_meas measurableSet_Iic
  have hEI : ∫ x, {y | quadObj A y ≤ κ}.indicator (1 : EuclideanSpace ℝ ι → ℝ) x ∂P_t = q := by
    rw [integral_indicator_one hs_κ, hmass]
  have hcheb := integral_indicator_mul_le_sub_quarter hf_int hf_meas κ
  rw [hEI, ← expectedObj_def, integral_abs_indicator_sub_eq hf_meas κ, hmass] at hcheb
  have hpair := two_mul_sqrt_le_integral_abs_sub hf_lp4
  simp only [← expectedObj_def, ← centralObjMoment_def] at hpair
  have hqq_nonneg : 0 ≤ (1 / 4 : ℝ) * (2 * q * (1 - q)) := by
    have hq0 : 0 ≤ q := hq.1.le
    have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
    positivity
  have hIf_le : ∫ x, {y | quadObj A y ≤ κ}.indicator (1 : EuclideanSpace ℝ ι → ℝ) x *
        quadObj A x ∂P_t ≤
      q * expectedObj A P_t -
        q * (1 - q) * Real.sqrt (μ₂ ^ 3 / (μ₄ + 3 * μ₂ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hpair hqq_nonneg
    linarith [hcheb, hmul]
  have hW_int : ∫ x, truncWeight P_t (quadObj A) q x * quadObj A x ∂P_t =
      q⁻¹ * ∫ x, {y | quadObj A y ≤ κ}.indicator (1 : EuclideanSpace ℝ ι → ℝ) x *
        quadObj A x ∂P_t := by
    have hpt : (fun x ↦ truncWeight P_t (quadObj A) q x * quadObj A x) =
        fun x ↦ q⁻¹ * ({y | quadObj A y ≤ κ}.indicator (1 : EuclideanSpace ℝ ι → ℝ) x *
          quadObj A x) := by
      ext x; rw [truncWeight_def, truncInd_def, mul_assoc]
    rw [hpt, integral_const_mul]
  have hsqrt_eq : Real.sqrt (μ₂ ^ 3 / (μ₄ + 3 * μ₂ ^ 2)) =
      Real.sqrt (1 / (μ₄ / μ₂ ^ 2 + 3)) * Real.sqrt μ₂ := by
    have h1 : 0 ≤ 1 / (μ₄ / μ₂ ^ 2 + 3) := by positivity
    rw [← Real.sqrt_mul h1]
    congr 1
    have hne2 : μ₂ ^ 2 ≠ 0 := (sq_pos_of_pos hμ₂_pos).ne'
    have hden1 : μ₄ + 3 * μ₂ ^ 2 ≠ 0 := by positivity
    have hden2 : μ₄ / μ₂ ^ 2 + 3 ≠ 0 := by positivity
    field_simp [hne2, hden1, hden2]
  rw [expectedObj_igoDist_succ hA hC₀ m₀ hq hτ t]
  change (1 - τ) * expectedObj A P_t +
      τ * ∫ x, truncWeight P_t (quadObj A) q x * quadObj A x ∂P_t ≤
    expectedObj A P_t - τ * (1 - q) * Real.sqrt (1 / (μ₄ / μ₂ ^ 2 + 3)) * Real.sqrt μ₂
  rw [hW_int, ← mul_assoc, sub_mul, one_mul]
  have hscaled := mul_le_mul_of_nonneg_left hIf_le (mul_nonneg hτ.1.le (inv_nonneg.mpr hq.1.le))
  have hq_ne : q ≠ 0 := hq.1.ne'
  have hsimp : τ * q⁻¹ * (q * expectedObj A P_t -
      q * (1 - q) * Real.sqrt (μ₂ ^ 3 / (μ₄ + 3 * μ₂ ^ 2))) =
      τ * expectedObj A P_t -
        τ * (1 - q) * Real.sqrt (1 / (μ₄ / μ₂ ^ 2 + 3)) * Real.sqrt μ₂ := by
    rw [hsqrt_eq]; field_simp [hq_ne]
  linarith [hscaled, hsimp]

/-- The expected quadratic objective does not increase across each Gaussian IGO step:
`V(P_{t+1}) ≤ V(P_t)`. -/
theorem expectedObj_igoDist_succ_le_self {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∀ t : ℕ, expectedObj A (igoDist A q τ m₀ C₀ (t + 1)) ≤
      expectedObj A (igoDist A q τ m₀ C₀ t) := by
  intro t
  have h := expectedObj_igoDist_succ_le hA hC₀ m₀ hq hτ t
  have hdrop_nonneg : 0 ≤ τ * (1 - q) *
      Real.sqrt (1 / (centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 /
        (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 + 3)) *
      Real.sqrt (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) := by
    have h1 : 0 ≤ τ := hτ.1.le
    have h2 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
    positivity
  linarith

/-- The sequence `t ↦ expectedObj A (igoDist A q τ m₀ C₀ t)` is monotone nonincreasing. -/
theorem antitone_expectedObj_igoDist {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    Antitone (fun t ↦ expectedObj A (igoDist A q τ m₀ C₀ t)) :=
  antitone_nat_of_succ_le (expectedObj_igoDist_succ_le_self hA hC₀ m₀ hq hτ)

end MonotoneImprovement

/-- Nonnegativity of the expected quadratic objective along the Gaussian IGO trajectory. -/
theorem expectedObj_igoDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) :
    ∀ t : ℕ, 0 ≤ expectedObj A (igoDist A q τ m₀ C₀ t) := by
  intro t
  rw [expectedObj_def]
  exact integral_nonneg fun x ↦ quadObj_nonneg hA x

/-! ### Covariance convergence and objective limit -/

section CovarianceAndObjectiveLimit
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Under any uniform fourth-to-second centered moment bound `μ_{t,(4)} ≤ L * μ_{t,(2)}^2` with
`1 ≤ L`, the objective standard deviations `√μ_{t,(2)}` are summable and the objective variances
`μ_{t,(2)}` converge to `0`. -/
theorem tendsto_centralObjMoment_two_of_moment_bound {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ t : ℕ, centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 ≤
      L * (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2) :
    Summable (fun t ↦ Real.sqrt (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2)) ∧
      Filter.Tendsto (fun t ↦ centralObjMoment A (igoDist A q τ m₀ C₀ t) 2)
        Filter.atTop (nhds 0) := by
  let V : ℕ → ℝ := fun t ↦ expectedObj A (igoDist A q τ m₀ C₀ t)
  let s : ℕ → ℝ := fun t ↦ Real.sqrt (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2)
  let δ : ℝ := τ * (1 - q) * Real.sqrt (1 / (L + 3))
  have hδ_pos : 0 < δ := by
    have hτ_pos : 0 < τ := hτ.1
    have hq_pos : 0 < 1 - q := sub_pos.mpr hq.2
    have hL_pos : 0 < 1 / (L + 3) := by positivity
    exact mul_pos (mul_pos hτ_pos hq_pos) (Real.sqrt_pos.mpr hL_pos)
  have hstep : ∀ t : ℕ, δ * s t ≤ V t - V (t + 1) := fun t ↦ by
    have hC_t : (igoCov A q τ m₀ C₀ t).PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
    have hμ₂_pos : 0 < centralObjMoment A (igoDist A q τ m₀ C₀ t) 2 :=
      centralObjMoment_two_pos hA hC_t (igoMean A q τ m₀ C₀ t)
    have hμ₄_nonneg : 0 ≤ centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 := by
      rw [centralObjMoment_def]
      exact integral_nonneg fun _ ↦ by positivity
    have hrat : centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 /
        (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 ≤ L :=
      (div_le_iff₀ (sq_pos_of_pos hμ₂_pos)).mpr (hbound t)
    have hdiv : 1 / (L + 3) ≤
        1 / (centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 /
          (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 + 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsqrt_le : Real.sqrt (1 / (L + 3)) ≤
        Real.sqrt (1 / (centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 /
          (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 + 3)) :=
      Real.sqrt_le_sqrt hdiv
    have hmul_le : δ * s t ≤
        τ * (1 - q) *
          Real.sqrt (1 / (centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 /
            (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 + 3)) * s t := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left hsqrt_le
        (mul_nonneg hτ.1.le (sub_nonneg.mpr hq.2.le))
    have hdesc := expectedObj_igoDist_succ_le hA hC₀ m₀ hq hτ t
    linarith
  have hsum_le : ∀ n : ℕ, ∑ t ∈ Finset.range n, s t ≤ V 0 / δ := fun n ↦ by
    have htel : ∑ t ∈ Finset.range n, (V t - V (t + 1)) = V 0 - V n :=
      Finset.sum_range_sub' V n
    have hVn_nonneg : 0 ≤ V n := expectedObj_igoDist_nonneg hA.posSemidef q τ m₀ C₀ n
    have h1 : δ * ∑ t ∈ Finset.range n, s t ≤ V 0 := by
      calc δ * ∑ t ∈ Finset.range n, s t
          = ∑ t ∈ Finset.range n, δ * s t := Finset.mul_sum _ _ _
        _ ≤ ∑ t ∈ Finset.range n, (V t - V (t + 1)) := Finset.sum_le_sum fun t _ ↦ hstep t
        _ = V 0 - V n := htel
        _ ≤ V 0 := by linarith
    exact (le_div_iff₀' hδ_pos).mpr h1
  have hsummable : Summable s :=
    summable_of_sum_range_le (fun t ↦ Real.sqrt_nonneg _) hsum_le
  have htendsto_sqrt : Tendsto s atTop (nhds 0) := hsummable.tendsto_atTop_zero
  have htendsto_mu2 : Tendsto (fun t ↦ centralObjMoment A (igoDist A q τ m₀ C₀ t) 2)
      atTop (nhds 0) := by
    have hsq_eq : (fun t ↦ centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) = fun t ↦ (s t) ^ 2 := by
      ext t
      have hμ₂_nonneg : 0 ≤ centralObjMoment A (igoDist A q τ m₀ C₀ t) 2 := by
        rw [centralObjMoment_def]; exact integral_nonneg fun x ↦ sq_nonneg _
      exact (Real.sq_sqrt hμ₂_nonneg).symm
    rw [hsq_eq]
    simpa using htendsto_sqrt.pow 2
  exact ⟨hsummable, htendsto_mu2⟩

/-- Existence of a uniform fourth-to-second centered moment bound `μ_{t,(4)} ≤ L * μ_{t,(2)}^2`
(`L = 15`) along the Gaussian IGO trajectory. -/
theorem exists_moment_bound_igoDist {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℕ, centralObjMoment A (igoDist A q τ m₀ C₀ t) 4 ≤
      L * (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2) ^ 2 := by
  refine ⟨15, by norm_num, fun t ↦ ?_⟩
  have hC_t := posDef_igoCov hA hC₀ m₀ hq hτ t
  exact centralObjMoment_four_le_fifteen_sq hA.posSemidef hC_t.posSemidef (igoMean A q τ m₀ C₀ t)

/-- Summability of the objective standard deviations `√μ_{t,(2)}` along the Gaussian IGO
trajectory. -/
theorem summable_sqrt_centralObjMoment_two {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    Summable (fun t ↦ Real.sqrt (centralObjMoment A (igoDist A q τ m₀ C₀ t) 2)) := by
  obtain ⟨L, hL, hbound⟩ := exists_moment_bound_igoDist hA hC₀ m₀ hq hτ
  exact (tendsto_centralObjMoment_two_of_moment_bound hA hC₀ m₀ hq hτ hL hbound).1

/-- Convergence of the objective variance `μ_{t,(2)}` to `0` along the Gaussian IGO trajectory. -/
theorem tendsto_centralObjMoment_two_zero {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun t ↦ centralObjMoment A (igoDist A q τ m₀ C₀ t) 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨L, hL, hbound⟩ := exists_moment_bound_igoDist hA hC₀ m₀ hq hτ
  exact (tendsto_centralObjMoment_two_of_moment_bound hA hC₀ m₀ hq hτ hL hbound).2

/-- Convergence of the Hessian-scaled covariance matrix `A * C_t` to `0` along the Gaussian IGO
trajectory. -/
theorem tendsto_mul_igoCov_zero {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun t ↦ A * igoCov A q τ m₀ C₀ t) Filter.atTop (nhds 0) := by
  have hC_psd : ∀ t : ℕ, (igoCov A q τ m₀ C₀ t).PosSemidef :=
    fun t ↦ (posDef_igoCov hA hC₀ m₀ hq hτ t).posSemidef
  refine tendsto_mul_zero_of_tendsto_trace_mul_sq hA hC_psd ?_
  refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_)
    (by simpa using (tendsto_centralObjMoment_two_zero hA hC₀ m₀ hq hτ).div_const 2)
  · rw [← trace_scaledCov_sq hA.posSemidef, ← sq]
    have hSig := posSemidef_scaledCov (A := A) (hC_psd t)
    rw [hSig.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · have hle := two_mul_trace_le_centralObjMoment_two hA.posSemidef (hC_psd t)
      (igoMean A q τ m₀ C₀ t)
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr hle

/-- Convergence of the covariance matrix `C_t` to `0` along the Gaussian IGO trajectory. -/
theorem tendsto_igoCov_zero {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun t ↦ igoCov A q τ m₀ C₀ t) Filter.atTop (nhds 0) :=
  tendsto_cov_zero_of_tendsto_mul_zero hA (tendsto_mul_igoCov_zero hA hC₀ m₀ hq hτ)

end CovarianceAndObjectiveLimit

/-! ### Asymptotic objective value and mean level set -/

section ObjectiveLimit
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infimum `V' = ⨅ t : ℕ, V(P_t)` of the expected quadratic objective along the Gaussian IGO
trajectory. -/
def limitObjValue (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) : ℝ :=
  ⨅ t : ℕ, expectedObj A (igoDist A q τ m₀ C₀ t)

/-- Defining formula for `limitObjValue`. -/
theorem limitObjValue_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) :
    limitObjValue A q τ m₀ C₀ = ⨅ t : ℕ, expectedObj A (igoDist A q τ m₀ C₀ t) := by rfl

/-- The limiting expected objective value `limitObjValue A q τ m₀ C₀` is nonnegative. -/
theorem limitObjValue_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (q τ : ℝ)
    (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) :
    0 ≤ limitObjValue A q τ m₀ C₀ := by
  rw [limitObjValue_def]
  exact Real.iInf_nonneg (expectedObj_igoDist_nonneg hA q τ m₀ C₀)

section NonemptyObjectiveLimit
variable [Nonempty ι]

/-- Convergence of the expected quadratic objective `V(P_t)` to `limitObjValue A q τ m₀ C₀`. -/
theorem tendsto_expectedObj_limitObjValue {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun t ↦ expectedObj A (igoDist A q τ m₀ C₀ t))
      Filter.atTop (nhds (limitObjValue A q τ m₀ C₀)) := by
  rw [limitObjValue_def]
  refine tendsto_atTop_ciInf (antitone_expectedObj_igoDist hA hC₀ m₀ hq hτ) ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact expectedObj_igoDist_nonneg hA.posSemidef q τ m₀ C₀ t

/-- Convergence of the mean quadratic objective `m_tᵀ A m_t` to `limitObjValue A q τ m₀ C₀`. -/
theorem tendsto_quadObj_igoMean_limitObjValue {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun t ↦ quadObj A (igoMean A q τ m₀ C₀ t))
      Filter.atTop (nhds (limitObjValue A q τ m₀ C₀)) := by
  have htr_cont : Continuous (fun M : Matrix ι ι ℝ ↦ M.trace) := by
    unfold Matrix.trace Matrix.diag
    fun_prop
  have htr_zero : Tendsto (fun t ↦ (A * igoCov A q τ m₀ C₀ t).trace) atTop (nhds 0) :=
    (htr_cont.tendsto' 0 0 (Matrix.trace_zero ι ℝ)).comp
      (tendsto_mul_igoCov_zero hA hC₀ m₀ hq hτ)
  have hdiff : (fun t ↦ quadObj A (igoMean A q τ m₀ C₀ t)) =
      fun t ↦ expectedObj A (igoDist A q τ m₀ C₀ t) - (A * igoCov A q τ m₀ C₀ t).trace := by
    ext t
    have hC_t := posDef_igoCov hA hC₀ m₀ hq hτ t
    rw [igoDist_def, expectedObj_multivariateGaussian hA.isHermitian hC_t.posSemidef,
      add_sub_cancel_right]
  rw [hdiff]
  simpa using (tendsto_expectedObj_limitObjValue hA hC₀ m₀ hq hτ).sub htr_zero

/-- Both the expected objective `V(P_t)` and the mean objective `m_tᵀ A m_t` converge to a common
nonnegative limit `V' ≥ 0`. -/
theorem exists_tendsto_expectedObj_and_quadObj_igoMean {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) :
    ∃ V' : ℝ, 0 ≤ V' ∧
      Filter.Tendsto (fun t ↦ expectedObj A (igoDist A q τ m₀ C₀ t)) Filter.atTop (nhds V') ∧
      Filter.Tendsto (fun t ↦ quadObj A (igoMean A q τ m₀ C₀ t)) Filter.atTop (nhds V') :=
  ⟨limitObjValue A q τ m₀ C₀, limitObjValue_nonneg hA.posSemidef q τ m₀ C₀,
    tendsto_expectedObj_limitObjValue hA hC₀ m₀ hq hτ,
    tendsto_quadObj_igoMean_limitObjValue hA hC₀ m₀ hq hτ⟩

end NonemptyObjectiveLimit

end ObjectiveLimit

end Papers.arxiv_2606_17523
