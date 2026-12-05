module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.Inventory.Newsvendor
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.Basic

/-!
# Preliminaries: Moment Ambiguity, Quantiles, Newsvendor, and Posted Pricing

This module formalizes the foundational definitions, discrete-measure constructors, moment
ambiguity classes, and single-distribution stochastic optimization objectives of
`arXiv:2609.31090v3` under standard Lean axioms, built on canonical shared carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (`MeasureTheory.Measure ℝ`, `ProbabilityTheory.cdf`,
`MeasureTheory.Measure.quantile`, `ProbabilityTheory.moment`, and
`ProbabilityTheory.newsvendorCost`). Online sequential selection models (secretary and prophet
inequalities) are formalized in `Papers.arxiv_2609_31090.OnlineModels`.

## Main declarations

* `Papers.arxiv_2609_31090.IsNonnegDist`, `Papers.arxiv_2609_31090.leftCdf`: probability
  distributions supported on `[0, ∞)` and the open-at-`x` cumulative distribution function
  `F_ψ(x⁻) = ψ((-∞, x))`.
* `Papers.arxiv_2609_31090.discreteMeasure`: countable atomic measure `∑' j, p_j δ_{x_j}` on `ℝ`
  and its mass, probability, expectation, and moment API.
* `Papers.arxiv_2609_31090.HasAllMoments`, `Papers.arxiv_2609_31090.momentSeq`,
  `Papers.arxiv_2609_31090.MomentEquivalent`, `Papers.arxiv_2609_31090.momentAmbiguityClass`,
  `Papers.arxiv_2609_31090.IsStieltjesTypeClass`,
  `Papers.arxiv_2609_31090.IsMomentBasedSingleRule`,
  `Papers.arxiv_2609_31090.IsMomentBasedExAnteRule`: finite-all-moment predicate, moment
  sequence `m_k(ψ) = E_ψ[X^k]`, moment equivalence, moment ambiguity class `M(m)`, Stieltjes-type
  subfamilies, and moment-based decision rules.
* `Papers.arxiv_2609_31090.lowerTailCVaR`, `Papers.arxiv_2609_31090.IsChanceFeasible`,
  `Papers.arxiv_2609_31090.minFeasibleCapacity`: lower-tail average quantile and
  chance-constrained capacity feasibility.
* `Papers.arxiv_2609_31090.newsvendorProfit`, `Papers.arxiv_2609_31090.optNewsvendorProfit`,
  `Papers.arxiv_2609_31090.IsRandomizedOrderRule`,
  `Papers.arxiv_2609_31090.randomizedNewsvendorProfit`: deterministic and randomized newsvendor
  profit objectives and their exact relation to `ProbabilityTheory.newsvendorCost`.
* `Papers.arxiv_2609_31090.postedRevenue`, `Papers.arxiv_2609_31090.optPostedRevenue`,
  `Papers.arxiv_2609_31090.IsRandomizedPriceRule`,
  `Papers.arxiv_2609_31090.randomizedPostedRevenue`: deterministic and randomized posted-price
  revenue benchmarks.

## Source correspondence

* `sections/preliminaries.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped Topology ENNReal

/-! ### Distributions on `[0, ∞)`, Left CDF, and Quantile Bridges -/

/-- A probability measure `ψ` on `ℝ` supported on `[0, ∞)`, i.e., assigning zero mass to
`(-∞, 0)`. -/
def IsNonnegDist (ψ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ψ ∧ ψ (Iio 0) = 0

lemma isNonnegDist_def (ψ : Measure ℝ) :
    IsNonnegDist ψ = (IsProbabilityMeasure ψ ∧ ψ (Iio 0) = 0) := by rfl

@[simp, grind =]
theorem isNonnegDist_iff {ψ : Measure ℝ} :
    IsNonnegDist ψ ↔ IsProbabilityMeasure ψ ∧ ψ (Iio 0) = 0 := by rfl

/-- Extract the `IsProbabilityMeasure` instance from `IsNonnegDist`. -/
theorem IsNonnegDist.isProbabilityMeasure {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) :
    IsProbabilityMeasure ψ := hψ.1

/-- Extract `ψ (Iio 0) = 0` from `IsNonnegDist`. -/
theorem IsNonnegDist.measure_Iio_zero {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) :
    ψ (Iio 0) = 0 := hψ.2

/-- A distribution on `[0, ∞)` concentrates almost everywhere on `0 ≤ x`. -/
theorem IsNonnegDist.ae_nonneg {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) :
    ∀ᵐ x ∂ψ, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [hset]
  exact hψ.2

/-- For a distribution on `[0, ∞)`, `cdf ψ x = 0` whenever `x < 0`. -/
theorem IsNonnegDist.cdf_eq_zero_of_neg {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) {x : ℝ}
    (hx : x < 0) : cdf ψ x = 0 := by
  have _ : IsProbabilityMeasure ψ := hψ.1
  rw [cdf_eq_real, measureReal_def]
  have hsub : ψ (Iic x) = 0 := measure_mono_null (Iic_subset_Iio.mpr hx) hψ.2
  simp [hsub]

/-- For a distribution on `[0, ∞)` and `u ∈ (0, 1)`, `TauCeti`'s canonical quantile `ψ.quantile u`
coincides with `inf {x ≥ 0 : F_ψ(x) ≥ u}`. -/
theorem IsNonnegDist.quantile_eq_sInf_nonneg {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) {u : ℝ}
    (hu : 0 < u) : ψ.quantile u = sInf {x : ℝ | 0 ≤ x ∧ u ≤ cdf ψ x} := by
  rw [Measure.quantile_def]
  congr 1
  ext x
  constructor
  · intro hux
    refine ⟨?_, hux⟩
    by_contra hxneg
    push Not at hxneg
    have hux' : u ≤ cdf ψ x := hux
    have h0 : cdf ψ x = 0 := hψ.cdf_eq_zero_of_neg hxneg
    linarith
  · exact And.right

/-- Quantiles of a distribution on `[0, ∞)` at levels `u ∈ (0, 1)` are nonnegative. -/
theorem IsNonnegDist.quantile_nonneg {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : 0 ≤ ψ.quantile u := by
  have _ : IsProbabilityMeasure ψ := hψ.1
  exact OrdConnected.quantile_mem ordConnected_Ici hψ.ae_nonneg hu0 hu1

/-- The open-at-`x` cumulative distribution function `F_ψ(x⁻) := P_ψ(X < x)`. -/
noncomputable def leftCdf (ψ : Measure ℝ) (x : ℝ) : ℝ :=
  ψ.real (Iio x)

theorem leftCdf_def (ψ : Measure ℝ) : leftCdf ψ = fun x ↦ ψ.real (Iio x) := by rfl

@[simp, grind =]
theorem leftCdf_apply (ψ : Measure ℝ) (x : ℝ) : leftCdf ψ x = ψ.real (Iio x) := by rfl

/-- For a distribution on `[0, ∞)`, `F_ψ(x⁻) = 0` whenever `x ≤ 0`. -/
theorem IsNonnegDist.leftCdf_of_nonpos {ψ : Measure ℝ} (hψ : IsNonnegDist ψ) {x : ℝ}
    (hx : x ≤ 0) : leftCdf ψ x = 0 := by
  rw [leftCdf_apply, measureReal_def]
  have h0 : ψ (Iio x) = 0 := measure_mono_null (Iio_subset_Iio hx) hψ.2
  simp [h0]

/-- `F_ψ(x⁻) ≤ F_ψ(x)` for every probability measure `ψ` on `ℝ`. -/
theorem leftCdf_le_cdf (ψ : Measure ℝ) [IsProbabilityMeasure ψ] (x : ℝ) :
    leftCdf ψ x ≤ cdf ψ x := by
  rw [leftCdf_apply, cdf_eq_real]
  exact measureReal_mono Iio_subset_Iic_self

/-! ### Moment Sequences, Stieltjes-Type Classes, and Moment-Based Policies -/

/-- A measure `ψ` on `ℝ` has finite moments of every nonnegative integer order `k : ℕ`. -/
def HasAllMoments (ψ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ψ

lemma hasAllMoments_def (ψ : Measure ℝ) :
    HasAllMoments ψ = ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ψ := by rfl

@[simp, grind =]
theorem hasAllMoments_iff {ψ : Measure ℝ} :
    HasAllMoments ψ ↔ ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ψ := by rfl

/-- Extract integrability of `x ↦ x ^ k` from `HasAllMoments`. -/
theorem HasAllMoments.integrable_pow {ψ : Measure ℝ} (hψ : HasAllMoments ψ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) ψ := hψ k

/-- A measure with finite moments of every order has a finite first moment. -/
theorem HasAllMoments.integrable_id {ψ : Measure ℝ} (hψ : HasAllMoments ψ) :
    Integrable id ψ := by
  change Integrable (fun x : ℝ ↦ x) ψ
  simpa using hψ 1

/-- The moment sequence `m_k(ψ) := E_ψ[X^k]` of a measure `ψ` on `ℝ`. -/
noncomputable def momentSeq (ψ : Measure ℝ) (k : ℕ) : ℝ :=
  moment id k ψ

theorem momentSeq_def (ψ : Measure ℝ) : momentSeq ψ = fun k ↦ moment id k ψ := by rfl

@[simp, grind =]
theorem momentSeq_apply (ψ : Measure ℝ) (k : ℕ) : momentSeq ψ k = moment id k ψ := by rfl

/-- Explicit integral form `momentSeq ψ k = ∫ x, x ^ k ∂ψ`. -/
theorem momentSeq_eq_integral (ψ : Measure ℝ) (k : ℕ) :
    momentSeq ψ k = ∫ x, x ^ k ∂ψ := by
  simp [momentSeq_apply, moment_def]

/-- Two measures `μ` and `ν` agree on all moments if both have finite moments of every order and
`E_μ[X^k] = E_ν[X^k]` for all `k : ℕ`. -/
def MomentEquivalent (μ ν : Measure ℝ) : Prop :=
  HasAllMoments μ ∧ HasAllMoments ν ∧ ∀ k : ℕ, momentSeq μ k = momentSeq ν k

lemma momentEquivalent_def (μ ν : Measure ℝ) :
    MomentEquivalent μ ν =
      (HasAllMoments μ ∧ HasAllMoments ν ∧ ∀ k : ℕ, momentSeq μ k = momentSeq ν k) := by rfl

@[simp, grind =]
theorem momentEquivalent_iff {μ ν : Measure ℝ} :
    MomentEquivalent μ ν ↔
      HasAllMoments μ ∧ HasAllMoments ν ∧ ∀ k : ℕ, momentSeq μ k = momentSeq ν k := by rfl

/-- Symmetry of moment equivalence. -/
theorem MomentEquivalent.symm {μ ν : Measure ℝ} (h : MomentEquivalent μ ν) :
    MomentEquivalent ν μ :=
  ⟨h.2.1, h.1, fun k ↦ (h.2.2 k).symm⟩

/-- Moment-equivalent distributions have identical moment sequences. -/
theorem MomentEquivalent.momentSeq_eq {μ ν : Measure ℝ} (h : MomentEquivalent μ ν) :
    momentSeq μ = momentSeq ν :=
  funext h.2.2

/-- For a moment sequence `m : ℕ → ℝ`, the moment ambiguity class `M(m)` of nonnegative
probability distributions with finite moments of every order matching `m`. -/
def momentAmbiguityClass (m : ℕ → ℝ) : Set (Measure ℝ) :=
  {ψ : Measure ℝ | IsNonnegDist ψ ∧ HasAllMoments ψ ∧ momentSeq ψ = m}

theorem momentAmbiguityClass_def (m : ℕ → ℝ) :
    momentAmbiguityClass m =
      {ψ : Measure ℝ | IsNonnegDist ψ ∧ HasAllMoments ψ ∧ momentSeq ψ = m} := by rfl

@[simp, grind =]
theorem mem_momentAmbiguityClass_iff {m : ℕ → ℝ} {ψ : Measure ℝ} :
    ψ ∈ momentAmbiguityClass m ↔ IsNonnegDist ψ ∧ HasAllMoments ψ ∧ momentSeq ψ = m := by rfl

/-- Any two distributions in the same moment ambiguity class `M(m)` are moment-equivalent. -/
theorem momentEquivalent_of_mem_momentAmbiguityClass {m : ℕ → ℝ} {μ ν : Measure ℝ}
    (hμ : μ ∈ momentAmbiguityClass m) (hν : ν ∈ momentAmbiguityClass m) :
    MomentEquivalent μ ν :=
  ⟨hμ.2.1, hν.2.1, fun k ↦ by rw [hμ.2.2, hν.2.2]⟩

/-- A subfamily `S ⊆ M(m)` is a Stieltjes-type class if it contains more than one distribution. -/
def IsStieltjesTypeClass (m : ℕ → ℝ) (S : Set (Measure ℝ)) : Prop :=
  S ⊆ momentAmbiguityClass m ∧ S.Nontrivial

lemma isStieltjesTypeClass_def (m : ℕ → ℝ) (S : Set (Measure ℝ)) :
    IsStieltjesTypeClass m S = (S ⊆ momentAmbiguityClass m ∧ S.Nontrivial) := by rfl

@[simp, grind =]
theorem isStieltjesTypeClass_iff {m : ℕ → ℝ} {S : Set (Measure ℝ)} :
    IsStieltjesTypeClass m S ↔ S ⊆ momentAmbiguityClass m ∧ S.Nontrivial := by rfl

/-- An ex-ante decision rule on a single input distribution is moment-based if its chosen action
factors solely through the disclosed moment sequence `momentSeq ψ`. -/
def IsMomentBasedSingleRule {α : Type*} (π : Measure ℝ → α) : Prop :=
  ∃ g : (ℕ → ℝ) → α, ∀ ψ : Measure ℝ, π ψ = g (momentSeq ψ)

lemma isMomentBasedSingleRule_def {α : Type*} (π : Measure ℝ → α) :
    IsMomentBasedSingleRule π = ∃ g : (ℕ → ℝ) → α, ∀ ψ : Measure ℝ, π ψ = g (momentSeq ψ) := by
  rfl

@[simp, grind =]
theorem isMomentBasedSingleRule_iff {α : Type*} {π : Measure ℝ → α} :
    IsMomentBasedSingleRule π ↔ ∃ g : (ℕ → ℝ) → α, ∀ ψ : Measure ℝ, π ψ = g (momentSeq ψ) := by
  rfl

/-- A moment-based single-distribution rule selects the exact same action on moment-equivalent
distributions. -/
theorem IsMomentBasedSingleRule.eq_of_momentEquivalent {α : Type*} {π : Measure ℝ → α}
    (hπ : IsMomentBasedSingleRule π) {μ ν : Measure ℝ} (h : MomentEquivalent μ ν) :
    π μ = π ν := by
  rcases hπ with ⟨g, hg⟩
  rw [hg μ, hg ν, h.momentSeq_eq]

/-- An ex-ante decision rule on an indexed family of distributions `ψ : ι → Measure ℝ` is
moment-based if it factors through `i ↦ momentSeq (ψ i)`. -/
def IsMomentBasedExAnteRule {ι α : Type*} (π : (ι → Measure ℝ) → α) : Prop :=
  ∃ g : (ι → ℕ → ℝ) → α, ∀ ψ : ι → Measure ℝ, π ψ = g (fun i ↦ momentSeq (ψ i))

lemma isMomentBasedExAnteRule_def {ι α : Type*} (π : (ι → Measure ℝ) → α) :
    IsMomentBasedExAnteRule π =
      ∃ g : (ι → ℕ → ℝ) → α, ∀ ψ : ι → Measure ℝ, π ψ = g (fun i ↦ momentSeq (ψ i)) := by rfl

@[simp, grind =]
theorem isMomentBasedExAnteRule_iff {ι α : Type*} {π : (ι → Measure ℝ) → α} :
    IsMomentBasedExAnteRule π ↔
      ∃ g : (ι → ℕ → ℝ) → α, ∀ ψ : ι → Measure ℝ, π ψ = g (fun i ↦ momentSeq (ψ i)) := by rfl

/-! ### Countable Discrete Measures on `ℝ` -/

/-- The countable discrete measure `∑' j : ℕ, ENNReal.ofReal (p j) • Measure.dirac (x j)` on `ℝ`. -/
noncomputable def discreteMeasure (x p : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (p j) • Measure.dirac (x j))

theorem discreteMeasure_def (x p : ℕ → ℝ) :
    discreteMeasure x p = Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (p j) • Measure.dirac (x j)) := by
  rfl

/-- Evaluation of `discreteMeasure x p` on any measurable set `s ⊆ ℝ`. -/
theorem discreteMeasure_apply_set (x p : ℕ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    discreteMeasure x p s =
      ∑' j : ℕ, s.indicator (fun _ ↦ ENNReal.ofReal (p j)) (x j) := by
  rw [discreteMeasure_def, Measure.sum_apply_of_countable]
  congr 1
  ext j
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hmem : x j ∈ s <;> simp [hmem]

/-- Real-valued mass `(discreteMeasure x p).real s` for nonnegative summable weights `p`. -/
theorem discreteMeasure_real_apply {x p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpsum : Summable p)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (discreteMeasure x p).real s = ∑' j : ℕ, s.indicator (fun _ ↦ p j) (x j) := by
  rw [measureReal_def, discreteMeasure_apply_set x p hs]
  have hnn : ∀ j : ℕ, 0 ≤ s.indicator (fun _ ↦ p j) (x j) := fun j ↦ by
    by_cases hmem : x j ∈ s <;> simp [hmem, hp0 j]
  have hsub : Summable (fun j : ℕ ↦ s.indicator (fun _ ↦ p j) (x j)) :=
    Summable.of_nonneg_of_le hnn
      (fun j ↦ by by_cases hmem : x j ∈ s <;> simp [hmem, hp0 j]) hpsum
  have hterm : (fun j : ℕ ↦ s.indicator (fun _ ↦ ENNReal.ofReal (p j)) (x j)) =
      fun j : ℕ ↦ ENNReal.ofReal (s.indicator (fun _ ↦ p j) (x j)) := by
    ext j
    by_cases hmem : x j ∈ s <;> simp [hmem]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hsub]
  exact ENNReal.toReal_ofReal (tsum_nonneg hnn)

/-- Singleton mass `(discreteMeasure x p).real {x j} = p j` when `x` is injective. -/
theorem discreteMeasure_real_singleton {x p : ℕ → ℝ} (hx : Function.Injective x)
    (hp0 : ∀ j, 0 ≤ p j) (hpsum : Summable p) (j : ℕ) :
    (discreteMeasure x p).real {x j} = p j := by
  rw [discreteMeasure_real_apply hp0 hpsum (measurableSet_singleton (x j))]
  rw [tsum_eq_single j]
  · simp
  · intro i hij
    have hxij : x i ≠ x j := fun h ↦ hij (hx h)
    simp [hxij]

/-- `discreteMeasure x p` is a probability measure whenever `p ≥ 0` sums to `1`. -/
theorem isProbabilityMeasure_discreteMeasure {x p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : HasSum p 1) : IsProbabilityMeasure (discreteMeasure x p) := by
  refine ⟨?_⟩
  rw [discreteMeasure_apply_set x p MeasurableSet.univ]
  simp only [indicator_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hp1.summable, hp1.tsum_eq]
  simp

/-- `discreteMeasure x p` is a nonnegative distribution whenever `x j ≥ 0` and `p ≥ 0` sums to
`1`. -/
theorem isNonnegDist_discreteMeasure {x p : ℕ → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : HasSum p 1) : IsNonnegDist (discreteMeasure x p) := by
  refine ⟨isProbabilityMeasure_discreteMeasure hp0 hp1, ?_⟩
  rw [discreteMeasure_apply_set x p measurableSet_Iio]
  have hno : ∀ j : ℕ, (Iio (0 : ℝ)).indicator (fun _ ↦ ENNReal.ofReal (p j)) (x j) = 0 := by
    intro j
    exact indicator_of_notMem (fun hj ↦ not_lt_of_ge (hx0 j) hj) _
  simp [hno]

/-- Integrability of `f : ℝ → ℝ` with respect to `discreteMeasure x p`. -/
theorem integrable_discreteMeasure {x p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) {f : ℝ → ℝ}
    (hsum : Summable (fun j : ℕ ↦ p j * |f (x j)|)) :
    Integrable f (discreteMeasure x p) := by
  rw [discreteMeasure_def]
  refine integrable_sum_measure (fun j ↦ ?_) ?_
  · exact (integrable_dirac (a := x j) (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  · refine hsum.congr fun j ↦ ?_
    rw [integral_smul_measure, integral_dirac (fun y ↦ ‖f y‖) (x j)]
    simp [ENNReal.toReal_ofReal (hp0 j), Real.norm_eq_abs]

/-- Integral formula `∫ t, f t ∂discreteMeasure x p = ∑' j, p j * f (x j)`. -/
theorem integral_discreteMeasure {x p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) {f : ℝ → ℝ}
    (hsum : Summable (fun j : ℕ ↦ p j * |f (x j)|)) :
    ∫ t, f t ∂discreteMeasure x p = ∑' j : ℕ, p j * f (x j) := by
  have hint := integrable_discreteMeasure (x := x) hp0 hsum
  rw [discreteMeasure_def] at hint ⊢
  rw [integral_sum_measure hint]
  congr 1
  ext j
  rw [integral_smul_measure, integral_dirac f (x j)]
  simp [ENNReal.toReal_ofReal (hp0 j)]

/-- All-moments criterion and moment-sequence formula for `discreteMeasure x p` on `[0, ∞)`. -/
theorem hasAllMoments_discreteMeasure {x p : ℕ → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hp0 : ∀ j, 0 ≤ p j)
    (hmom : ∀ k : ℕ, Summable (fun j : ℕ ↦ p j * x j ^ k)) :
    HasAllMoments (discreteMeasure x p) := by
  intro k
  refine integrable_discreteMeasure hp0 ?_
  refine (hmom k).congr fun j ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (hx0 j) k)]

/-- Moment formula `momentSeq (discreteMeasure x p) k = ∑' j, p j * x j ^ k` on `[0, ∞)`. -/
theorem momentSeq_discreteMeasure {x p : ℕ → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hp0 : ∀ j, 0 ≤ p j)
    {k : ℕ} (hmom : Summable (fun j : ℕ ↦ p j * x j ^ k)) :
    momentSeq (discreteMeasure x p) k = ∑' j : ℕ, p j * x j ^ k := by
  rw [momentSeq_eq_integral]
  refine integral_discreteMeasure hp0 ?_
  refine hmom.congr fun j ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (hx0 j) k)]

/-! ### Value-at-Risk, Lower-Tail Average Quantile, and Chance-Constrained Capacity -/

/-- The lower-tail average quantile `LCVaR_u(ψ) := (1 / u) ∫_{t ∈ (0, u)} Q_ψ(t) dt`. -/
noncomputable def lowerTailCVaR (ψ : Measure ℝ) (u : ℝ) : ℝ :=
  u⁻¹ * ∫ t in Ioo 0 u, ψ.quantile t

theorem lowerTailCVaR_def (ψ : Measure ℝ) :
    lowerTailCVaR ψ = fun u ↦ u⁻¹ * ∫ t in Ioo 0 u, ψ.quantile t := by rfl

@[simp, grind =]
theorem lowerTailCVaR_apply (ψ : Measure ℝ) (u : ℝ) :
    lowerTailCVaR ψ u = u⁻¹ * ∫ t in Ioo 0 u, ψ.quantile t := by rfl

/-- A capacity `q : ℝ` is feasible for distribution `ψ` at service level `β` if `0 ≤ q` and
`F_ψ(q) ≥ β`. -/
def IsChanceFeasible (ψ : Measure ℝ) (β q : ℝ) : Prop :=
  0 ≤ q ∧ β ≤ cdf ψ q

lemma isChanceFeasible_def (ψ : Measure ℝ) (β q : ℝ) :
    IsChanceFeasible ψ β q = (0 ≤ q ∧ β ≤ cdf ψ q) := by rfl

@[simp, grind =]
theorem isChanceFeasible_iff {ψ : Measure ℝ} {β q : ℝ} :
    IsChanceFeasible ψ β q ↔ 0 ≤ q ∧ β ≤ cdf ψ q := by rfl

/-- The distribution-specific minimum feasible capacity `inf {q ≥ 0 : F_ψ(q) ≥ β}`. -/
noncomputable def minFeasibleCapacity (ψ : Measure ℝ) (β : ℝ) : ℝ :=
  sInf {q : ℝ | IsChanceFeasible ψ β q}

theorem minFeasibleCapacity_def (ψ : Measure ℝ) :
    minFeasibleCapacity ψ = fun β ↦ sInf {q : ℝ | IsChanceFeasible ψ β q} := by rfl

@[simp, grind =]
theorem minFeasibleCapacity_apply (ψ : Measure ℝ) (β : ℝ) :
    minFeasibleCapacity ψ β = sInf {q : ℝ | IsChanceFeasible ψ β q} := by rfl

/-- For a distribution on `[0, ∞)` and `β > 0`, the minimum feasible capacity equals
`ψ.quantile β`. -/
theorem IsNonnegDist.minFeasibleCapacity_eq_quantile {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    {β : ℝ} (hβ : 0 < β) : minFeasibleCapacity ψ β = ψ.quantile β := by
  rw [minFeasibleCapacity_apply, hψ.quantile_eq_sInf_nonneg hβ]
  simp [isChanceFeasible_iff]

/-! ### The Newsvendor Problem -/

/-- Normalized expected profit `Profit_{ψ, β}(q) := E_ψ[min(D, q)] - (1 - β) q` from ordering
`q` units under demand law `ψ` and parameter `β`. -/
noncomputable def newsvendorProfit (ψ : Measure ℝ) (β q : ℝ) : ℝ :=
  (∫ d, min d q ∂ψ) - (1 - β) * q

theorem newsvendorProfit_def (ψ : Measure ℝ) (β : ℝ) :
    newsvendorProfit ψ β = fun q ↦ (∫ d, min d q ∂ψ) - (1 - β) * q := by rfl

@[simp, grind =]
theorem newsvendorProfit_apply (ψ : Measure ℝ) (β q : ℝ) :
    newsvendorProfit ψ β q = (∫ d, min d q ∂ψ) - (1 - β) * q := by rfl

/-- Exact bridge between `newsvendorProfit` and `ProbabilityTheory.newsvendorCost`:
`Profit_{ψ, β}(q) = β E_ψ[D] - newsvendorCost ψ β (1 - β) q`. -/
theorem newsvendorProfit_eq_sub_newsvendorCost {ψ : Measure ℝ} [IsProbabilityMeasure ψ]
    (hint : Integrable id ψ) (β : ℝ) {q : ℝ} :
    newsvendorProfit ψ β q = β * (∫ d, d ∂ψ) - newsvendorCost ψ β (1 - β) q := by
  rw [newsvendorProfit_apply, newsvendorCost_apply]
  have hid : Integrable (fun d : ℝ ↦ d) ψ := hint
  have hmin : Integrable (fun d : ℝ ↦ min d q) ψ := by
    have h1 : Integrable (fun d : ℝ ↦ (d + q - |d - q|) / 2) ψ := by
      refine Integrable.div_const ?_ 2
      exact (hid.add (integrable_const q)).sub (hid.sub (integrable_const q)).norm
    refine h1.congr (Filter.Eventually.of_forall fun d ↦ ?_)
    dsimp only
    rcases le_total d q with hdq | hqd
    · rw [abs_of_nonpos (sub_nonpos.mpr hdq), min_eq_left hdq]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hqd), min_eq_right hqd]
      ring
  have hmax1 : Integrable (fun d : ℝ ↦ (1 - β) * max (q - d) 0) ψ :=
    Integrable.const_mul (((integrable_const q).sub hid).sup (integrable_const 0)) (1 - β)
  have hmax2 : Integrable (fun d : ℝ ↦ β * max (d - q) 0) ψ :=
    Integrable.const_mul ((hid.sub (integrable_const q)).sup (integrable_const 0)) β
  have hcost : Integrable (fun d : ℝ ↦ (1 - β) * max (q - d) 0 + β * max (d - q) 0) ψ :=
    hmax1.add hmax2
  have hlin : (1 - β) * q = ∫ _ : ℝ, (1 - β) * q ∂ψ := by simp
  rw [hlin, ← integral_sub hmin (integrable_const _), ← integral_const_mul]
  rw [← integral_sub (hid.const_mul β) hcost]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
  dsimp only
  rcases le_total d q with hdq | hqd
  · have h1 : min d q = d := min_eq_left hdq
    have h2 : max (q - d) 0 = q - d := max_eq_left (sub_nonneg.mpr hdq)
    have h3 : max (d - q) 0 = 0 := max_eq_right (sub_nonpos.mpr hdq)
    rw [h1, h2, h3]
    ring
  · have h1 : min d q = q := min_eq_right hqd
    have h2 : max (q - d) 0 = 0 := max_eq_right (sub_nonpos.mpr hqd)
    have h3 : max (d - q) 0 = d - q := max_eq_left (sub_nonneg.mpr hqd)
    rw [h1, h2, h3]
    ring

/-- The optimal deterministic newsvendor profit
`Profit^*_{ψ, β} := sup_{q ≥ 0} Profit_{ψ, β}(q)`. -/
noncomputable def optNewsvendorProfit (ψ : Measure ℝ) (β : ℝ) : ℝ :=
  sSup (newsvendorProfit ψ β '' Ici 0)

theorem optNewsvendorProfit_def (ψ : Measure ℝ) :
    optNewsvendorProfit ψ = fun β ↦ sSup (newsvendorProfit ψ β '' Ici 0) := by rfl

@[simp, grind =]
theorem optNewsvendorProfit_apply (ψ : Measure ℝ) (β : ℝ) :
    optNewsvendorProfit ψ β = sSup (newsvendorProfit ψ β '' Ici 0) := by rfl

/-- A randomized ordering rule is a probability measure `lam` on `[0, ∞)` with finite first
moment. -/
def IsRandomizedOrderRule (lam : Measure ℝ) : Prop :=
  IsNonnegDist lam ∧ Integrable id lam

lemma isRandomizedOrderRule_def (lam : Measure ℝ) :
    IsRandomizedOrderRule lam = (IsNonnegDist lam ∧ Integrable id lam) := by rfl

@[simp, grind =]
theorem isRandomizedOrderRule_iff {lam : Measure ℝ} :
    IsRandomizedOrderRule lam ↔ IsNonnegDist lam ∧ Integrable id lam := by rfl

/-- Expected profit `Profit_{ψ, β}(lam) := ∫_{[0, ∞)} Profit_{ψ, β}(q) d lam(q)` of a randomized
ordering rule `lam`. -/
noncomputable def randomizedNewsvendorProfit (ψ : Measure ℝ) (β : ℝ) (lam : Measure ℝ) : ℝ :=
  ∫ q in Ici 0, newsvendorProfit ψ β q ∂lam

theorem randomizedNewsvendorProfit_def (ψ : Measure ℝ) (β : ℝ) :
    randomizedNewsvendorProfit ψ β = fun lam ↦ ∫ q in Ici 0, newsvendorProfit ψ β q ∂lam := by rfl

@[simp, grind =]
theorem randomizedNewsvendorProfit_apply (ψ : Measure ℝ) (β : ℝ) (lam : Measure ℝ) :
    randomizedNewsvendorProfit ψ β lam = ∫ q in Ici 0, newsvendorProfit ψ β q ∂lam := by rfl

/-- For a randomized ordering rule supported on `[0, ∞)`, the restricted integral over `[0, ∞)`
equals the full integral over `ℝ`. -/
theorem IsRandomizedOrderRule.randomizedNewsvendorProfit_eq_integral {lam : Measure ℝ}
    (hlam : IsRandomizedOrderRule lam) (ψ : Measure ℝ) (β : ℝ) :
    randomizedNewsvendorProfit ψ β lam = ∫ q, newsvendorProfit ψ β q ∂lam := by
  rw [randomizedNewsvendorProfit_apply, Measure.restrict_eq_self_of_ae_mem hlam.1.ae_nonneg]

/-! ### Posted-Price Revenue Maximization -/

/-- Expected posted-price revenue `Rev_ψ(v) := v P_ψ(X ≥ v)` at price `v`. -/
noncomputable def postedRevenue (ψ : Measure ℝ) (v : ℝ) : ℝ :=
  v * ψ.real (Ici v)

theorem postedRevenue_def (ψ : Measure ℝ) :
    postedRevenue ψ = fun v ↦ v * ψ.real (Ici v) := by rfl

@[simp, grind =]
theorem postedRevenue_apply (ψ : Measure ℝ) (v : ℝ) :
    postedRevenue ψ v = v * ψ.real (Ici v) := by rfl

/-- Optimal posted-price revenue `Rev^*_ψ := sup_{v > 0} Rev_ψ(v)`. -/
noncomputable def optPostedRevenue (ψ : Measure ℝ) : ℝ :=
  sSup (postedRevenue ψ '' Ioi 0)

theorem optPostedRevenue_def :
    optPostedRevenue = fun ψ ↦ sSup (postedRevenue ψ '' Ioi 0) := by rfl

@[simp, grind =]
theorem optPostedRevenue_apply (ψ : Measure ℝ) :
    optPostedRevenue ψ = sSup (postedRevenue ψ '' Ioi 0) := by rfl

/-- Markov bound `Rev_ψ(v) ≤ E_ψ[X]` for any nonnegative distribution `ψ` with finite first
moment. -/
theorem IsNonnegDist.postedRevenue_le_integral {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) (v : ℝ) :
    postedRevenue ψ v ≤ ∫ x, x ∂ψ := by
  have _ : IsProbabilityMeasure ψ := hψ.1
  rcases le_or_gt v 0 with hv | hv
  · have h1 : postedRevenue ψ v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hv measureReal_nonneg
    have h2 : 0 ≤ ∫ x, x ∂ψ := integral_nonneg_of_ae hψ.ae_nonneg
    linarith
  · rw [postedRevenue_apply]
    have hconst : v * ψ.real (Ici v) = ∫ _ in Ici v, v ∂ψ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    have hle1 : ∫ _ in Ici v, v ∂ψ ≤ ∫ x in Ici v, x ∂ψ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ψ _))
        hint.integrableOn measurableSet_Ici fun x hx ↦ hx
    have hle2 : ∫ x in Ici v, x ∂ψ ≤ ∫ x, x ∂ψ :=
      setIntegral_le_integral hint hψ.ae_nonneg
    exact hle1.trans hle2

/-- `postedRevenue ψ '' Ioi 0` is bounded above whenever `ψ` is a nonnegative distribution with
finite first moment. -/
theorem IsNonnegDist.bddAbove_postedRevenue_image {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) : BddAbove (postedRevenue ψ '' Ioi 0) := by
  refine ⟨∫ x, x ∂ψ, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  exact hψ.postedRevenue_le_integral hint v

/-- Every positive posted price lower-bounds `optPostedRevenue ψ`. -/
theorem IsNonnegDist.postedRevenue_le_optPostedRevenue {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) {v : ℝ} (hv : 0 < v) :
    postedRevenue ψ v ≤ optPostedRevenue ψ := by
  rw [optPostedRevenue_apply]
  exact le_csSup (hψ.bddAbove_postedRevenue_image hint) ⟨v, hv, rfl⟩

/-- A randomized pricing rule is a probability measure `lam` supported on `(0, ∞)`. -/
def IsRandomizedPriceRule (lam : Measure ℝ) : Prop :=
  IsProbabilityMeasure lam ∧ lam (Iic 0) = 0

lemma isRandomizedPriceRule_def (lam : Measure ℝ) :
    IsRandomizedPriceRule lam = (IsProbabilityMeasure lam ∧ lam (Iic 0) = 0) := by rfl

@[simp, grind =]
theorem isRandomizedPriceRule_iff {lam : Measure ℝ} :
    IsRandomizedPriceRule lam ↔ IsProbabilityMeasure lam ∧ lam (Iic 0) = 0 := by rfl

/-- Expected revenue `Rev_ψ(lam) := ∫_{(0, ∞)} Rev_ψ(v) d lam(v)` of a randomized pricing rule. -/
noncomputable def randomizedPostedRevenue (ψ : Measure ℝ) (lam : Measure ℝ) : ℝ :=
  ∫ v in Ioi 0, postedRevenue ψ v ∂lam

theorem randomizedPostedRevenue_def (ψ : Measure ℝ) :
    randomizedPostedRevenue ψ = fun lam ↦ ∫ v in Ioi 0, postedRevenue ψ v ∂lam := by rfl

@[simp, grind =]
theorem randomizedPostedRevenue_apply (ψ : Measure ℝ) (lam : Measure ℝ) :
    randomizedPostedRevenue ψ lam = ∫ v in Ioi 0, postedRevenue ψ v ∂lam := by rfl

end Papers.arxiv_2609_31090
