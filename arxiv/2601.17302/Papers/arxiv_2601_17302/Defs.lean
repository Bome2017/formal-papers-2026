module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John H. J. Einmahl, Yi He, "Tighter
   confidence intervals for quantiles of heterogeneous data", arXiv:2601.17302,
   https://arxiv.org/abs/2601.17302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Nonparametric.ConformalQuantile
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Chebyshev

/-!
# Definitions and Setup for Quantiles of Heterogeneous Data

Formalizes the statistical framework, assumptions, target quantile, empirical distribution and
quantile functions, heterogeneous estimation variance $V_n(\tau)$, Cauchy--Schwarz variance
reduction inequality, and Lindeberg variance divergence condition from Sections 1 and 2 of
Einmahl and He (`arXiv:2601.17302v1`).

## Main declarations

- `Papers.arxiv_2601_17302.marginalLaw`, `Papers.arxiv_2601_17302.marginalCdf`:
  marginal distribution $\mu_{n,i}$ and cumulative distribution function
  $F_{n,i}(x) = P(X_i^{(n)} \le x)$.
- `Papers.arxiv_2601_17302.averageMeasure`, `Papers.arxiv_2601_17302.averageCdf`,
  `Papers.arxiv_2601_17302.averageQuantile`:
  average probability distribution $\bar{\mu}_n$, average distribution function
  $\bar{F}_n = n^{-1}\sum_{i=1}^n F_{n,i}$, and target quantile function $\bar{Q}_n(\tau)$.
- `Papers.arxiv_2601_17302.sampleEmpiricalCdf`,
  `Papers.arxiv_2601_17302.sampleEmpiricalQuantile`:
  empirical distribution function $\widehat{F}(x) = n^{-1}\sum_{i=1}^n \mathbf{1}\{X_i \le x\}$
  and empirical quantile function $\widehat{Q}(\tau)$.
- `Papers.arxiv_2601_17302.IsPairedHeterogeneousPartition`:
  Assumption 1, partitioning $\{1, \dots, n\}$ into groups
  $\mathcal{I}_{n,j}$ of size $m_j \ge 2$ with common distribution within each group.
- `Papers.arxiv_2601_17302.heterogeneousQuantileVar`,
  `Papers.arxiv_2601_17302.variance_sqrt_mul_sampleEmpiricalCdf_averageQuantile`,
  `Papers.arxiv_2601_17302.heterogeneousQuantileVar_le_iid`:
  scaled estimation variance $V_n(\tau) = \mathrm{var}(\sqrt{n}\widehat{F}(\bar{Q}_n(\tau)))$
  and the Cauchy--Schwarz variance reduction bound $V_n(\tau) \le \tau(1 - \tau)$.
- `Papers.arxiv_2601_17302.SatisfiesLindebergVarianceDivergence`:
  Assumption 2, $n V_n(\tau) \to \infty$ as $n \to \infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_17302

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Marginal Distributions, Average Distribution $\bar{F}_n$, and Target Quantile -/

section MarginalAndAverage

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ)

/-- Marginal distribution law of the $i$-th observation $X_i$ under $P$. -/
def marginalLaw (i : Fin n) : Measure ℝ :=
  P.map (X i)

theorem marginalLaw_def (i : Fin n) :
    marginalLaw P X i = P.map (X i) := by rfl

theorem isProbabilityMeasure_marginalLaw [IsProbabilityMeasure P]
    {i : Fin n} (hXi : AEMeasurable (X i) P) :
    IsProbabilityMeasure (marginalLaw P X i) := by
  rw [marginalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hXi).mpr inferInstance

/-- Marginal cumulative distribution function $F_{n,i}(x) = P(X_i \le x)$. -/
def marginalCdf (i : Fin n) (x : ℝ) : ℝ :=
  cdf (marginalLaw P X i) x

theorem marginalCdf_def (i : Fin n) (x : ℝ) :
    marginalCdf P X i x = cdf (P.map (X i)) x := by rfl

/-- When $X_i$ is a.e. measurable on a probability space, $F_{n,i}(x) = P(X_i \le x)$. -/
theorem marginalCdf_eq_measureReal [IsProbabilityMeasure P] {i : Fin n}
    (hXi : AEMeasurable (X i) P) (x : ℝ) :
    marginalCdf P X i x = P.real {ω | X i ω ≤ x} := by
  rw [marginalCdf_def, Measure.cdf_map P (X i) hXi x]
  rfl

theorem marginalCdf_nonneg (i : Fin n) (x : ℝ) :
    0 ≤ marginalCdf P X i x := by
  exact cdf_nonneg _ x

theorem marginalCdf_le_one (i : Fin n) (x : ℝ) :
    marginalCdf P X i x ≤ 1 := by
  exact cdf_le_one _ x

theorem marginalCdf_mem_Icc (i : Fin n) (x : ℝ) :
    marginalCdf P X i x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨marginalCdf_nonneg P X i x, marginalCdf_le_one P X i x⟩

theorem monotone_marginalCdf (i : Fin n) :
    Monotone (marginalCdf P X i) := by
  exact monotone_cdf _

/-- Average probability measure $\bar{\mu}_n = n^{-1}\sum_{i=1}^n P_{X_i}$ on $\mathbb{R}$. -/
def averageMeasure : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, P.map (X i)

theorem averageMeasure_def :
    averageMeasure P X = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, P.map (X i) := by rfl

/-- For $n \ge 1$ a.e. measurable observations on a probability space, `averageMeasure P X` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_averageMeasure [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) :
    IsProbabilityMeasure (averageMeasure P X) := by
  refine ⟨?_⟩
  rw [averageMeasure_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), (P.map (X i)) Set.univ = 1 := fun i _ ↦ by
    have : IsProbabilityMeasure (P.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
    exact measure_univ
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ENNReal.inv_mul_cancel]
  · exact Nat.cast_ne_zero.mpr hn.ne'
  · exact ENNReal.natCast_ne_top n

/-- Average cumulative distribution function $\bar{F}_n(x) = n^{-1}\sum_{i=1}^n F_{n,i}(x)$. -/
def averageCdf (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i x

theorem averageCdf_def :
    averageCdf P X = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i x := by rfl

theorem averageCdf_apply (x : ℝ) :
    averageCdf P X x = (n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i x := by rfl

/-- On a probability space with $n \ge 1$ a.e. measurable observations, the cumulative distribution
function of `averageMeasure P X` coincides pointwise with `averageCdf P X`. -/
theorem cdf_averageMeasure [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (x : ℝ) :
    cdf (averageMeasure P X) x = averageCdf P X x := by
  have : IsProbabilityMeasure (averageMeasure P X) :=
    isProbabilityMeasure_averageMeasure P X hn hX
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  rw [cdf_eq_real, Measure.real, averageMeasure_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (P.map (X i)) _), averageCdf_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [marginalCdf_def, cdf_eq_real (P.map (X i)) x, Measure.real]

/-- For $n \ge 1$ a.e. measurable observations on a probability space, `averageCdf P X` is a valid
cumulative distribution function (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_averageCdf [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) :
    IsCdf (averageCdf P X) := by
  have hfun : averageCdf P X = cdf (averageMeasure P X) :=
    funext fun x ↦ (cdf_averageMeasure P X hn hX x).symm
  rw [hfun]
  exact isCdf_cdf (averageMeasure P X)

theorem monotone_averageCdf :
    Monotone (averageCdf P X) := by
  intro x y hxy
  rw [averageCdf_apply, averageCdf_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ monotone_marginalCdf P X i hxy)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Target pooled quantile function $\bar{Q}_n(\tau)$, defined as the left-continuous quantile
function of the average distribution $\bar{F}_n$. -/
def averageQuantile (τ : ℝ) : ℝ :=
  (averageMeasure P X).quantile τ

theorem averageQuantile_def (τ : ℝ) :
    averageQuantile P X τ = (averageMeasure P X).quantile τ := by rfl

/-- When $n \ge 1$ and the observations are a.e. measurable, `averageQuantile P X` equals the lower
generalized inverse `genInvCdf (averageCdf P X) τ = sInf {x : ℝ | τ ≤ averageCdf P X x}`. -/
theorem averageQuantile_eq_genInvCdf [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (τ : ℝ) :
    averageQuantile P X τ = genInvCdf (averageCdf P X) τ := by
  have hfun : averageCdf P X = cdf (averageMeasure P X) :=
    funext fun x ↦ (cdf_averageMeasure P X hn hX x).symm
  rw [averageQuantile_def, hfun, genInvCdf_cdf]

theorem averageQuantile_eq_sInf [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (τ : ℝ) :
    averageQuantile P X τ = sInf {x : ℝ | τ ≤ averageCdf P X x} := by
  rw [averageQuantile_eq_genInvCdf P X hn hX τ, genInvCdf_apply]

/-- Galois connection for the target quantile $\bar{Q}_n(\tau)$: for $\tau \in (0, 1)$,
$\bar{Q}_n(\tau) \le x \iff \tau \le \bar{F}_n(x)$. -/
theorem averageQuantile_le_iff [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (x : ℝ) :
    averageQuantile P X τ ≤ x ↔ τ ≤ averageCdf P X x := by
  rw [averageQuantile_def, ← cdf_averageMeasure P X hn hX x]
  exact Measure.quantile_le_iff (averageMeasure P X) hτ0 hτ1

/-- Strict Galois characterization for $\bar{Q}_n(\tau)$: for $\tau \in (0, 1)$,
$x < \bar{Q}_n(\tau) \iff \bar{F}_n(x) < \tau$. -/
theorem lt_averageQuantile_iff [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (x : ℝ) :
    x < averageQuantile P X τ ↔ averageCdf P X x < τ := by
  rw [averageQuantile_def, ← cdf_averageMeasure P X hn hX x]
  exact Measure.lt_quantile_iff (averageMeasure P X) hτ0 hτ1

/-- When $\bar{F}_n$ is continuous, $\bar{F}_n(\bar{Q}_n(\tau)) = \tau$ for all
$\tau \in (0, 1)$. -/
@[simp]
theorem averageCdf_averageQuantile [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    averageCdf P X (averageQuantile P X τ) = τ := by
  have hfun : (cdf (averageMeasure P X) : ℝ → ℝ) = averageCdf P X :=
    funext fun x ↦ cdf_averageMeasure P X hn hX x
  rw [averageQuantile_def, ← cdf_averageMeasure P X hn hX]
  exact Measure.cdf_quantile (averageMeasure P X) (hfun.symm ▸ hcont) hτ0 hτ1

/-- When $\bar{F}_n$ is continuous, $\sum_{i=1}^n F_{n,i}(\bar{Q}_n(\tau)) = n \tau$. -/
theorem sum_marginalCdf_averageQuantile [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ) = (n : ℝ) * τ := by
  have havg := averageCdf_averageQuantile P X hn hX hcont hτ0 hτ1
  rw [averageCdf_apply] at havg
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    ∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ)
        = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ)) := by
          rw [mul_inv_cancel_left₀ hn0]
    _ = (n : ℝ) * τ := by rw [havg]

/-- When $\bar{F}_n$ is continuous, its left-continuous quantile function $\bar{Q}_n$ is strictly
increasing on $(0, 1)$. -/
theorem strictMonoOn_averageQuantile [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X)) :
    StrictMonoOn (averageQuantile P X) (Set.Ioo 0 1) := by
  have hfun : (cdf (averageMeasure P X) : ℝ → ℝ) = averageCdf P X :=
    funext fun x ↦ cdf_averageMeasure P X hn hX x
  exact Measure.strictMonoOn_quantile (averageMeasure P X) (hfun.symm ▸ hcont)

theorem monotoneOn_averageQuantile :
    MonotoneOn (averageQuantile P X) (Set.Ioo 0 1) := by
  exact Measure.monotoneOn_quantile (averageMeasure P X)

/-- Continuity of $\bar{F}_n$ implies `averageMeasure P X` has no atoms. -/
theorem nullSingletonClass_averageMeasure_of_continuous [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X)) :
    NullSingletonClass (averageMeasure P X) := by
  have : IsProbabilityMeasure (averageMeasure P X) :=
    isProbabilityMeasure_averageMeasure P X hn hX
  have hfun : (cdf (averageMeasure P X) : ℝ → ℝ) = averageCdf P X :=
    funext fun x ↦ cdf_averageMeasure P X hn hX x
  refine ⟨fun x ↦ ?_⟩
  exact (Measure.continuousAt_cdf_iff (averageMeasure P X) x).mp (hfun.symm ▸ hcont.continuousAt)

/-- Every marginal law `P.map (X i)` is absolutely continuous with respect to
`averageMeasure P X`. -/
theorem absolutelyContinuous_marginalLaw_averageMeasure (i : Fin n) :
    P.map (X i) ≪ averageMeasure P X := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [averageMeasure_def] at hs
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    mul_eq_zero] at hs
  have hinv : ((n : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  rcases hs with h | hsum
  · exact (hinv h).elim
  · exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)

/-- Continuity of $\bar{F}_n$ implies that every observation $X_i$ has an atomless marginal law
(`P {ω | X i ω = x} = 0` for all $x \in \mathbb{R}$). -/
theorem measure_eq_const_eq_zero_of_continuous_averageCdf [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, Measurable (X i)) (hcont : Continuous (averageCdf P X)) (i : Fin n) (x : ℝ) :
    P {ω | X i ω = x} = 0 := by
  have hXae : ∀ j, AEMeasurable (X j) P := fun j ↦ (hX j).aemeasurable
  have : NullSingletonClass (averageMeasure P X) :=
    nullSingletonClass_averageMeasure_of_continuous P X hn hXae hcont
  have hnull : (averageMeasure P X) {x} = 0 := measure_singleton x
  have hmap : (P.map (X i)) {x} = 0 :=
    absolutelyContinuous_marginalLaw_averageMeasure P X i hnull
  have hpre : {ω | X i ω = x} = X i ⁻¹' {x} := rfl
  rw [hpre, ← Measure.map_apply (hX i) (measurableSet_singleton x)]
  exact hmap

/-- For each observation $X_i$, $\bar{Q}_n(\bar{F}_n(X_i)) = X_i$ holds $P$-almost surely. -/
theorem ae_averageQuantile_averageCdf_eq_self [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    ∀ᵐ ω ∂P, averageQuantile P X (averageCdf P X (X i ω)) = X i ω := by
  have hXae : ∀ j, AEMeasurable (X j) P := fun j ↦ (hX j).aemeasurable
  have : IsProbabilityMeasure (averageMeasure P X) :=
    isProbabilityMeasure_averageMeasure P X hn hXae
  have hae_avg : ∀ᵐ x ∂(averageMeasure P X),
      (averageMeasure P X).quantile (cdf (averageMeasure P X) x) = x :=
    Measure.quantile_cdf_ae (averageMeasure P X)
  have hae_i : ∀ᵐ x ∂(P.map (X i)),
      (averageMeasure P X).quantile (cdf (averageMeasure P X) x) = x :=
    absolutelyContinuous_marginalLaw_averageMeasure P X i hae_avg
  have hmeas_set : MeasurableSet
      {x : ℝ | (averageMeasure P X).quantile (cdf (averageMeasure P X) x) = x} :=
    measurableSet_eq_fun
      ((Measure.measurable_quantile (averageMeasure P X)).comp
        (cdf (averageMeasure P X)).mono.measurable)
      measurable_id
  have hae_pull : ∀ᵐ ω ∂P,
      (averageMeasure P X).quantile (cdf (averageMeasure P X) (X i ω)) = X i ω :=
    (ae_map_iff (hX i).aemeasurable hmeas_set).mp hae_i
  filter_upwards [hae_pull] with ω hω
  simpa only [averageQuantile_def, cdf_averageMeasure P X hn hXae] using hω

end MarginalAndAverage

/-! ### 2. Empirical Distribution Function $\widehat{F}$ and Empirical Quantile $\widehat{Q}$ -/

section EmpiricalCdfAndQuantile

variable {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)

/-- Empirical cumulative distribution function
$\widehat{F}(x) = n^{-1}\sum_{i=1}^n \mathbf{1}\{X_i \le x\}$. -/
def sampleEmpiricalCdf (ω : Ω) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)

theorem sampleEmpiricalCdf_def (ω : Ω) (x : ℝ) :
    sampleEmpiricalCdf X ω x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) := by rfl

theorem sampleEmpiricalCdf_apply (ω : Ω) (x : ℝ) :
    sampleEmpiricalCdf X ω x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) := by rfl

/-- When $n \ge 1$ (`Nonempty (Fin n)`), `sampleEmpiricalCdf X ω` coincides with
`ProbabilityTheory.empiricalCdfOfFintype (fun i ↦ X i ω)`. -/
theorem sampleEmpiricalCdf_eq_empiricalCdfOfFintype [Nonempty (Fin n)] (ω : Ω) (x : ℝ) :
    sampleEmpiricalCdf X ω x = empiricalCdfOfFintype (fun i ↦ X i ω) x := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, sampleEmpiricalCdf_def]

theorem sampleEmpiricalCdf_eq_cdf_empiricalFiniteMeasure (hn : 0 < n) (ω : Ω) (x : ℝ) :
    sampleEmpiricalCdf X ω x =
      cdf (TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X i ω) : Measure ℝ) x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sampleEmpiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_def,
    ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]
  rfl

theorem measurable_sampleEmpiricalCdf [MeasurableSpace Ω]
    (hX : ∀ i, Measurable (X i)) (x : ℝ) :
    Measurable (fun ω ↦ sampleEmpiricalCdf X ω x) := by
  unfold sampleEmpiricalCdf
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (hX i))

theorem sampleEmpiricalCdf_nonneg (ω : Ω) (x : ℝ) :
    0 ≤ sampleEmpiricalCdf X ω x := by
  rw [sampleEmpiricalCdf_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases h : X i ω ≤ x <;> simp [h]

theorem sampleEmpiricalCdf_le_one (ω : Ω) (x : ℝ) :
    sampleEmpiricalCdf X ω x ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [sampleEmpiricalCdf_def]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [sampleEmpiricalCdf_eq_empiricalCdfOfFintype]
    exact empiricalCdfOfFintype_le_one _ x

theorem monotone_sampleEmpiricalCdf (ω : Ω) :
    Monotone (sampleEmpiricalCdf X ω) := by
  intro x y hxy
  rw [sampleEmpiricalCdf_def, sampleEmpiricalCdf_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hxy) (fun _ ↦ zero_le_one) _

/-- The empirical distribution function $\widehat{F}(x)$ is an unbiased estimator of the average
distribution function $\bar{F}_n(x)$: $E[\widehat{F}(x)] = \bar{F}_n(x)$. -/
theorem integral_sampleEmpiricalCdf [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (x : ℝ) :
    ∫ ω, sampleEmpiricalCdf X ω x ∂P = averageCdf P X x := by
  simp_rw [sampleEmpiricalCdf_def, averageCdf_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [marginalCdf_eq_measureReal P X (hX i).aemeasurable x]
    have hpre : (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)) =
        {ω | X i ω ≤ x}.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : X i ω ≤ x <;> simp [h]
    rw [hpre, integral_indicator_one (measurableSet_le (hX i) measurable_const)]
  · exact ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).comp_measurable (hX _)

/-- Empirical quantile function $\widehat{Q}(\tau)$, defined as the left-continuous quantile of the
empirical distribution $\widehat{F}$. -/
def sampleEmpiricalQuantile (τ : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.empiricalQuantile τ (fun i ↦ X i ω)

theorem sampleEmpiricalQuantile_def (τ : ℝ) (ω : Ω) :
    sampleEmpiricalQuantile X τ ω = ProbabilityTheory.empiricalQuantile τ (fun i ↦ X i ω) := by rfl

theorem sampleEmpiricalQuantile_apply (τ : ℝ) (ω : Ω) :
    sampleEmpiricalQuantile X τ ω = ProbabilityTheory.empiricalQuantile τ (fun i ↦ X i ω) := by rfl

theorem measurable_sampleEmpiricalQuantile [MeasurableSpace Ω]
    (hX : ∀ i, Measurable (X i)) (τ : ℝ) :
    Measurable (sampleEmpiricalQuantile X τ) := by
  exact (ProbabilityTheory.measurable_empiricalQuantile τ).comp (measurable_pi_iff.mpr hX)

/-- Galois connection between the empirical quantile $\widehat{Q}(\tau)$ and empirical distribution
function $\widehat{F}(x)$: for $n \ge 1$ and $\tau \in (0, 1)$,
$\widehat{Q}(\tau) \le x \iff \tau \le \widehat{F}(x)$. -/
theorem sampleEmpiricalQuantile_le_iff (hn : 0 < n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ω : Ω) (x : ℝ) :
    sampleEmpiricalQuantile X τ ω ≤ x ↔ τ ≤ sampleEmpiricalCdf X ω x := by
  rw [sampleEmpiricalQuantile_def, ProbabilityTheory.empiricalQuantile_def,
    sampleEmpiricalCdf_eq_cdf_empiricalFiniteMeasure X hn ω x]
  exact Measure.quantile_le_iff
    (TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X i ω) : Measure ℝ) hτ0 hτ1

/-- Strict Galois connection between $\widehat{Q}(\tau)$ and $\widehat{F}(x)$: for $n \ge 1$ and
$\tau \in (0, 1)$, $x < \widehat{Q}(\tau) \iff \widehat{F}(x) < \tau$. -/
theorem lt_sampleEmpiricalQuantile_iff (hn : 0 < n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ω : Ω) (x : ℝ) :
    x < sampleEmpiricalQuantile X τ ω ↔ sampleEmpiricalCdf X ω x < τ := by
  simpa only [not_le] using (sampleEmpiricalQuantile_le_iff X hn hτ0 hτ1 ω x).not

/-- For $n \ge 1$ and $\tau < 1$, $\tau \le \widehat{F}(\widehat{Q}(\tau))$. -/
theorem le_sampleEmpiricalCdf_sampleEmpiricalQuantile (hn : 0 < n) {τ : ℝ} (hτ1 : τ < 1)
    (ω : Ω) :
    τ ≤ sampleEmpiricalCdf X ω (sampleEmpiricalQuantile X τ ω) := by
  rw [sampleEmpiricalQuantile_def, ProbabilityTheory.empiricalQuantile_def,
    sampleEmpiricalCdf_eq_cdf_empiricalFiniteMeasure X hn]
  exact Measure.le_cdf_quantile _ hτ1

/-- For $n \ge 1$ and $\tau \in (0, 1]$, the empirical quantile $\widehat{Q}(\tau)$ equals one of
the observed sample values $X_i(\omega)$ (specifically the order statistic
$X_{\lceil n\tau \rceil : n}$). -/
theorem sampleEmpiricalQuantile_mem_sample (hn : 0 < n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (ω : Ω) :
    ∃ i : Fin n, sampleEmpiricalQuantile X τ ω = X i ω := by
  rw [sampleEmpiricalQuantile_def, ProbabilityTheory.empiricalQuantile_eq_orderStatistic hn hτ0 hτ1,
    TauCeti.orderStatistic_def]
  exact ⟨_, rfl⟩

end EmpiricalCdfAndQuantile

/-! ### 3. Assumption 1: Group Partition with Paired Within-Group Laws -/

section GroupPartitionAssumption

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ)

/-- **Assumption 1**: a partition $\mathcal{I}_{n,1}, \dots, \mathcal{I}_{n,g}$
of $\{1, \dots, n\}$ such that $F_i = F_{i'}$ for all $i, i' \in \mathcal{I}_{n,j}$ and each group
$\mathcal{I}_{n,j}$ contains at least $2$ indices ($m_j = |\mathcal{I}_{n,j}| \ge 2$). -/
structure IsPairedHeterogeneousPartition
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) : Prop where
  two_le_card : ∀ I ∈ ℐ.parts, 2 ≤ I.card
  ident_cdf : ∀ I ∈ ℐ.parts, ∀ i ∈ I, ∀ i' ∈ I,
    marginalCdf P X i = marginalCdf P X i'

theorem isPairedHeterogeneousPartition_iff
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) :
    IsPairedHeterogeneousPartition P X ℐ ↔
      (∀ I ∈ ℐ.parts, 2 ≤ I.card) ∧
      (∀ I ∈ ℐ.parts, ∀ i ∈ I, ∀ i' ∈ I, marginalCdf P X i = marginalCdf P X i') := by
  exact ⟨fun h ↦ ⟨h.two_le_card, h.ident_cdf⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- In the i.i.d. special case ($g = 1$ group containing all $n \ge 2$ observations),
`Finpartition.indiscrete` satisfies Assumption 1. -/
theorem isPairedHeterogeneousPartition_indiscrete (hn : 2 ≤ n)
    (hiid : ∀ i j : Fin n, marginalCdf P X i = marginalCdf P X j) :
    IsPairedHeterogeneousPartition P X
      (Finpartition.indiscrete
        (Finset.nonempty_iff_ne_empty.mp
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩))) := by
  refine ⟨fun I hI ↦ ?_, fun I _ i _ i' _ ↦ hiid i i'⟩
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hI
  subst hI
  simpa only [Finset.card_univ, Fintype.card_fin] using hn

end GroupPartitionAssumption

/-! ### 4. Scaled Estimation Variance $V_n(\tau)$, Cauchy--Schwarz Bound, and Assumption 2 -/

section EstimationVariance

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ)

/-- Scaled estimation variance of $\widehat{F}$ at the target quantile $\bar{Q}_n(\tau)$:
$V_n(\tau) = n^{-1}\sum_{i=1}^n F_{n,i}(\bar{Q}_n(\tau))[1 - F_{n,i}(\bar{Q}_n(\tau))]$. -/
def heterogeneousQuantileVar (τ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    marginalCdf P X i (averageQuantile P X τ) *
      (1 - marginalCdf P X i (averageQuantile P X τ))

theorem heterogeneousQuantileVar_def (τ : ℝ) :
    heterogeneousQuantileVar P X τ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        marginalCdf P X i (averageQuantile P X τ) *
          (1 - marginalCdf P X i (averageQuantile P X τ)) := by rfl

theorem heterogeneousQuantileVar_nonneg (τ : ℝ) :
    0 ≤ heterogeneousQuantileVar P X τ := by
  rw [heterogeneousQuantileVar_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (marginalCdf_nonneg P X i _) (sub_nonneg.mpr (marginalCdf_le_one P X i _))

theorem mul_heterogeneousQuantileVar (hn : 0 < n) (τ : ℝ) :
    (n : ℝ) * heterogeneousQuantileVar P X τ =
      ∑ i : Fin n,
        marginalCdf P X i (averageQuantile P X τ) *
          (1 - marginalCdf P X i (averageQuantile P X τ)) := by
  rw [heterogeneousQuantileVar_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Variance of a single Bernoulli indicator $\mathbf{1}\{X_i \le x\}$ equals
$F_{n,i}(x)[1 - F_{n,i}(x)]$. -/
theorem variance_indicator_Iic [IsProbabilityMeasure P] {i : Fin n}
    (hXi : Measurable (X i)) (x : ℝ) :
    Var[fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω); P] =
      marginalCdf P X i x * (1 - marginalCdf P X i x) := by
  let Y : Ω → ℝ := fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω)
  have hY_meas : Measurable Y := (measurable_const.indicator measurableSet_Iic).comp hXi
  have hY_mem : MemLp Y 2 P := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp [Y]; by_cases h : X i ω ≤ x <;> simp [h]
  have hY_sq : Y ^ 2 = Y := by
    ext ω; dsimp [Y]; by_cases h : X i ω ≤ x <;> simp [h]
  have hY_int : ∫ ω, Y ω ∂P = marginalCdf P X i x := by
    rw [marginalCdf_eq_measureReal P X hXi.aemeasurable x]
    have hpre : Y = {ω | X i ω ≤ x}.indicator (1 : Ω → ℝ) := by
      ext ω; dsimp [Y]; by_cases h : X i ω ≤ x <;> simp [h]
    rw [hpre, integral_indicator_one (measurableSet_le hXi measurable_const)]
  rw [variance_eq_sub hY_mem, hY_sq, hY_int]
  ring

/-- **Variance formula for $\sqrt{n}\widehat{F}(\bar{Q}_n(\tau))$** (Section 2, lines 92--95):
for mutually independent observations $X_1, \dots, X_n$ with $n \ge 1$,
$\mathrm{var}(\sqrt{n}\widehat{F}(\bar{Q}_n(\tau))) = V_n(\tau)$. -/
theorem variance_sqrt_mul_sampleEmpiricalCdf_averageQuantile [IsProbabilityMeasure P]
    (hn : 0 < n) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (τ : ℝ) :
    Var[fun ω ↦ √(n : ℝ) * sampleEmpiricalCdf X ω (averageQuantile P X τ); P] =
      heterogeneousQuantileVar P X τ := by
  let q : ℝ := averageQuantile P X τ
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (Set.Iic q).indicator (1 : ℝ → ℝ) (X i ω)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_const.indicator measurableSet_Iic).comp (hX i)
  have hY_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (Y i) 2 P := fun i _ ↦ by
    refine MemLp.of_bound (hY_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp [Y]; by_cases h : X i ω ≤ q <;> simp [h]
  have hY_indep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦
    (hindep.indepFun hij).comp (measurable_const.indicator measurableSet_Iic)
      (measurable_const.indicator measurableSet_Iic)
  have hrew : (fun ω ↦ √(n : ℝ) * sampleEmpiricalCdf X ω q) =
      fun ω ↦ (∑ i : Fin n, Y i) ω * (√(n : ℝ) * (n : ℝ)⁻¹) := by
    ext ω; dsimp [sampleEmpiricalCdf, Y, q]; rw [Finset.sum_apply]; ring
  rw [hrew, variance_mul_const, IndepFun.variance_sum hY_mem (fun i _ j _ hij ↦ hY_indep hij)]
  have hscale : (√(n : ℝ) * (n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_pow, Real.sq_sqrt hn_pos.le, sq, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  rw [hscale, mul_comm, heterogeneousQuantileVar_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ variance_indicator_Iic P X (hX i) q

/-- In the i.i.d. case ($F_{n,i} = \bar{F}_n$ for all $i$) with continuous $\bar{F}_n$, the variance
$V_n(\tau)$ is constant and equal to $\tau(1 - \tau)$ for all $n \ge 1$ and $\tau \in (0, 1)$
(Section 2, line 98). -/
theorem heterogeneousQuantileVar_of_iid [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X))
    (hiid : ∀ i : Fin n, marginalCdf P X i = averageCdf P X)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    heterogeneousQuantileVar P X τ = τ * (1 - τ) := by
  rw [heterogeneousQuantileVar_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      marginalCdf P X i (averageQuantile P X τ) *
        (1 - marginalCdf P X i (averageQuantile P X τ)) = τ * (1 - τ) := fun i _ ↦ by
    rw [hiid i, averageCdf_averageQuantile P X hn hX hcont hτ0 hτ1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- First algebraic identity in the Cauchy--Schwarz variance comparison (Section 2, line 103):
$V_n(\tau) = \tau - n^{-1}\sum_{i=1}^n F_{n,i}^2(\bar{Q}_n(\tau))$. -/
theorem heterogeneousQuantileVar_eq_sub_mean_sq [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    heterogeneousQuantileVar P X τ =
      τ - (n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ) ^ 2 := by
  have hsum := sum_marginalCdf_averageQuantile P X hn hX hcont hτ0 hτ1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [heterogeneousQuantileVar_def]
  have hsplit : (∑ i : Fin n,
        marginalCdf P X i (averageQuantile P X τ) *
          (1 - marginalCdf P X i (averageQuantile P X τ))) =
      (∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ)) -
        ∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hsum, mul_sub, inv_mul_cancel_left₀ hn0]

/-- **Cauchy--Schwarz variance reduction inequality** (Section 2, lines 101--106):
under general heterogeneity with continuous $\bar{F}_n$ and $\tau \in (0, 1)$,
$V_n(\tau) \le \tau - (n^{-1}\sum_{i=1}^n F_{n,i}(\bar{Q}_n(\tau)))^2 = \tau(1 - \tau)$. -/
theorem heterogeneousQuantileVar_le_iid [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : ∀ i, AEMeasurable (X i) P) (hcont : Continuous (averageCdf P X))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    heterogeneousQuantileVar P X τ ≤ τ * (1 - τ) := by
  rw [heterogeneousQuantileVar_eq_sub_mean_sq P X hn hX hcont hτ0 hτ1]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n ↦ marginalCdf P X i (averageQuantile P X τ))
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum := sum_marginalCdf_averageQuantile P X hn hX hcont hτ0 hτ1
  rw [hsum] at hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : τ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i (averageQuantile P X τ) ^ 2 := by
    rw [le_inv_mul_iff₀ hn_pos]
    nlinarith [hcs, hn_pos]
  linarith [show τ * (1 - τ) = τ - τ ^ 2 by ring]

/-- **Assumption 2**:
$n V_n(\tau) = \sum_{i=1}^n F_{n,i}(\bar{Q}_n(\tau))[1 - F_{n,i}(\bar{Q}_n(\tau))] \to \infty$
as $n \to \infty$. -/
def SatisfiesLindebergVarianceDivergence {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ) (τ : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ) atTop atTop

theorem satisfiesLindebergVarianceDivergence_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ) (τ : ℝ) :
    SatisfiesLindebergVarianceDivergence P X τ ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ) atTop atTop := by
  rfl

/-- Assumption 2 holds whenever $V_n(\tau)$ is eventually bounded away from zero
(Section 2, line 115). -/
theorem satisfiesLindebergVarianceDivergence_of_eventually_ge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin n → Ω n → ℝ)
    {τ c : ℝ} (hc : 0 < c) (hge : ∀ᶠ n in atTop, c ≤ heterogeneousQuantileVar (P n) (X n) τ) :
    SatisfiesLindebergVarianceDivergence P X τ := by
  rw [satisfiesLindebergVarianceDivergence_iff]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  filter_upwards [hge] with n hn
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)

/-- Assumption 2 is automatic for i.i.d. data with continuous distribution and $\tau \in (0, 1)$,
for which $n V_n(\tau) = n\tau(1 - \tau) \to \infty$ (Section 2, lines 114--115). -/
theorem satisfiesLindebergVarianceDivergence_of_iid {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Fin n → Ω n → ℝ)
    (hX : ∀ n i, AEMeasurable (X n i) (P n))
    (hcont : ∀ᶠ n in atTop, Continuous (averageCdf (P n) (X n)))
    (hiid : ∀ᶠ n in atTop, ∀ i : Fin n, marginalCdf (P n) (X n) i = averageCdf (P n) (X n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    SatisfiesLindebergVarianceDivergence P X τ := by
  refine satisfiesLindebergVarianceDivergence_of_eventually_ge P X (mul_pos hτ0 (sub_pos.mpr hτ1))
    ?_
  filter_upwards [eventually_gt_atTop 0, hcont, hiid] with n hn hcn hin
  rw [heterogeneousQuantileVar_of_iid (P n) (X n) hn (hX n) hcn hin hτ0 hτ1]

end EstimationVariance

end Papers.arxiv_2601_17302
