module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Mert Ozates, "Exact Joint
   MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced Random Access",
   arXiv:2610.20389 (v1), https://arxiv.org/abs/2610.20389v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Posterior
public import PaperLib.Optimization.Combinatorial.SeparableAllocation
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Unsourced Random Access Model, Joint MAP Objective, and Convex Marginal Increments

This module formalizes Section II (*Model and Joint MAP Objective*) and the separable convex
marginal-cost structure of Section III (*One Greedy Chain Solves Every Load*, equations
`\ref{eq:objective}`, `\ref{eq:increment}`, and `\ref{eq:convex}`) of Mohammad Kazemi and Mert
Ozates, *Exact Joint MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced
Random Access*, `arXiv:2610.20389v1`, under standard Lean axioms.

## Mathematical overview

1. **Bayesian Hierarchical Channel Model (`eq:model`)**:
   - The active user load `K` takes values in `Fin (Kmax + 1)` with prior simplex
     `π : StdSimplex ℝ≥0 (Fin (Kmax + 1))` (`categoricalMeasure π`).
   - Conditioned on `K = q`, the message-count vector `N : Fin M → ℕ` follows
     `multinomialMeasure (q : ℕ) p` for message simplex `p : StdSimplex ℝ≥0 (Fin M)` (`p_m > 0`).
   - Conditioned on `N = n`, the received signal in `EuclideanSpace ℝ (Fin M)` follows
     `multivariateGaussian (a • multinomialToEuclidean n) ((σ ^ 2) • 1)`, i.e. `Y = a N + Z` with
     `Z ~ N(0, σ² I_M)`.
   - For `M = 2 ^ k`, the bit-energy-to-noise ratio under `N_0 = 2 σ²` is
     `ebN0 a σ k = a ^ 2 / (2 * k * σ ^ 2)` (`ebN0_pos` guarantees positivity for `a ≠ 0`,
     `σ ≠ 0`, `k > 0`), and for `K > 0` the normalized empirical type is
     `empiricalType n m = n m / ∑ i, n i`.

2. **Joint Posterior Mass and Negative Log-Posterior (`eq:objective`)**:
   - Using `multivariateGaussianPDFReal`, the unnormalized joint posterior density at `(q, n)` with
     `∑ m, n m = q` for observation `y : EuclideanSpace ℝ (Fin M)` equals
     `(π_q : ℝ) * multinomialWeightReal p.weights n *
        multivariateGaussianPDFReal (a • multinomialToEuclidean n) ((σ ^ 2) • 1) y`.
   - Whenever `π_q > 0`, `∀ m, p_m > 0`, and `σ ≠ 0`, this unnormalized posterior density equals
     `(2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * Real.exp (-negLogPosterior a σ π p y n)` (together
     with fixed-load likelihood factorization `fixedLoadLikelihood_le_iff_separableCost_le`), and
     for `σ > 0` the exact Bayes posterior `(uraObservationKernel Kmax M a σ)†(loadCountPrior π p)`
     satisfies `Pr[(K, N) = (q, n) | Y = y] * m(y) = jointUnnormPosterior a σ π p y q n` almost
     everywhere.

3. **Separable Decomposition, Incremental Cost (`eq:increment`), and Strict Convexity
   (`eq:convex`)**:
   - `negLogPosterior a σ π p y n` splits into `Optimization.separableCost (binCost a σ p y) n`
     plus the load-only score `loadPenalty π (∑ m, n m) = -log π_q - log (q!)`.
   - Its forward marginal increment `Optimization.marginalIncrement (binCost a σ p y) m r` equals
     `binIncrement a σ p y m r = (a^2 * (2r + 1) - 2 * a * y m) / (2 * σ^2) + log (r + 1) - log p_m`
     (`eq:increment`), and satisfies
     `binIncrement a σ p y m (r + 1) - binIncrement a σ p y m r =
        a^2 / σ^2 + log ((r + 2) / (r + 1)) > 0` (`eq:convex`).

## Main declarations

* `Papers.arxiv_2610_20389.totalLoad`, `Papers.arxiv_2610_20389.empiricalType`,
  `Papers.arxiv_2610_20389.ebN0`, `Papers.arxiv_2610_20389.ebN0_pos`: total count `‖n‖₁`,
  normalized empirical type `τ = n / K`, and `E_b / N_0`.
* `Papers.arxiv_2610_20389.loadCountPrior`, `Papers.arxiv_2610_20389.uraObservationKernel`,
  `Papers.arxiv_2610_20389.uraJointMeasure`: exact measure-theoretic hierarchical channel model on
  `(Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)`.
* `Papers.arxiv_2610_20389.jointUnnormPosterior`,
  `Papers.arxiv_2610_20389.negLogPosterior`,
  `Papers.arxiv_2610_20389.jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior`,
  `Papers.arxiv_2610_20389.jointUnnormPosterior_le_iff_negLogPosterior_le`,
  `Papers.arxiv_2610_20389.fixedLoadLikelihood_le_iff_separableCost_le`,
  `Papers.arxiv_2610_20389.jointUnnormPosterior_le_iff_negLogPosterior_le_of_ne_zero`,
  `Papers.arxiv_2610_20389.ae_posterior_singleton_eq_jointUnnormPosterior_div`: exact equivalence
  between Bayes joint MAP maximization and minimizing `eq:objective`.
* `Papers.arxiv_2610_20389.binCost`, `Papers.arxiv_2610_20389.loadPenalty`,
  `Papers.arxiv_2610_20389.negLogPosterior_eq_separableCost_add_loadPenalty`: separable + load
  decomposition of `eq:objective`.
* `Papers.arxiv_2610_20389.binIncrement`,
  `Papers.arxiv_2610_20389.marginalIncrement_binCost_eq_binIncrement`,
  `Papers.arxiv_2610_20389.binIncrement_succ_sub`,
  `Papers.arxiv_2610_20389.binIncrement_succ_sub_pos`,
  `Papers.arxiv_2610_20389.strictMono_binIncrement`: incremental cost `eq:increment` and strict
  convexity `eq:convex`.

## Source correspondence

* `main.tex` lines 47–77: Section II (*Model and Joint MAP
  Objective*) and Section III (*One Greedy Chain Solves
  Every Load*).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20389

open MeasureTheory ProbabilityTheory Convexity TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Basic load, empirical-type, and SNR quantities -/

/-- Total active load `q = ‖n‖₁ = ∑ m, n m` of a message-count vector `n : Fin M → ℕ`. -/
def totalLoad {M : ℕ} (n : Fin M → ℕ) : ℕ :=
  ∑ m, n m

theorem totalLoad_def {M : ℕ} :
    totalLoad (M := M) = fun n ↦ ∑ m, n m := by
  rfl

@[simp, grind =]
theorem totalLoad_apply {M : ℕ} (n : Fin M → ℕ) :
    totalLoad n = ∑ m, n m := by
  rfl

theorem totalLoad_zero (M : ℕ) :
    totalLoad (0 : Fin M → ℕ) = 0 := by
  simp

/-- Normalized empirical message type `τ_m = n_m / K` for positive load `K = totalLoad n > 0`. -/
noncomputable def empiricalType {M : ℕ} (n : Fin M → ℕ) (m : Fin M) : ℝ :=
  (n m : ℝ) / (totalLoad n : ℝ)

theorem empiricalType_def {M : ℕ} (n : Fin M → ℕ) :
    empiricalType n = fun m ↦ (n m : ℝ) / (totalLoad n : ℝ) := by
  rfl

@[simp, grind =]
theorem empiricalType_apply {M : ℕ} (n : Fin M → ℕ) (m : Fin M) :
    empiricalType n m = (n m : ℝ) / (totalLoad n : ℝ) := by
  rfl

/-- For positive load `totalLoad n > 0`, the empirical type `empiricalType n` sums to `1`. -/
theorem sum_empiricalType_eq_one {M : ℕ} {n : Fin M → ℕ} (hpos : 0 < totalLoad n) :
    ∑ m, empiricalType n m = 1 := by
  simp only [empiricalType_apply, ← Finset.sum_div]
  have hcast : (∑ m, (n m : ℝ)) = (totalLoad n : ℝ) := by
    simp [totalLoad_apply]
  rw [hcast, div_self]
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Scaling a positive-load count vector by any positive integer multiple `c > 0` leaves the
normalized empirical type invariant, formalizing the paper's remark that `τ = N / K` does not
retain the load `K`. -/
theorem empiricalType_nsmul {M : ℕ} (c : ℕ) (hc : 0 < c) {n : Fin M → ℕ}
    (hpos : 0 < totalLoad n) (m : Fin M) :
    empiricalType (fun i ↦ c * n i) m = empiricalType n m := by
  simp only [empiricalType_apply, totalLoad_apply, ← Finset.mul_sum, Nat.cast_mul]
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hload0 : ((∑ i, n i : ℕ) : ℝ) ≠ 0 := by
    rw [← totalLoad_apply]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [div_eq_div_iff (mul_ne_zero hc0 hload0) hload0]
  ring

/-- Bit-energy-to-noise ratio `E_b / N_0 = a^2 / (2 k σ^2)` under real-noise convention
`N_0 = 2 σ^2` for `M = 2^k` orthogonal resources. -/
noncomputable def ebN0 (a σ : ℝ) (k : ℕ) : ℝ :=
  a ^ 2 / (2 * (k : ℝ) * σ ^ 2)

theorem ebN0_def (a σ : ℝ) (k : ℕ) :
    ebN0 a σ k = a ^ 2 / (2 * (k : ℝ) * σ ^ 2) := by
  rfl

@[simp, grind =]
theorem ebN0_apply (a σ : ℝ) (k : ℕ) :
    ebN0 a σ k = a ^ 2 / (2 * (k : ℝ) * σ ^ 2) := by
  rfl

/-- For nonzero pulse amplitude `a ≠ 0`, nonzero noise scale `σ ≠ 0`, and positive blocklength
exponent `0 < k`, `ebN0 a σ k > 0`. -/
theorem ebN0_pos {a σ : ℝ} (ha : a ≠ 0) (hσ : σ ≠ 0) {k : ℕ} (hk : 0 < k) :
    0 < ebN0 a σ k := by
  rw [ebN0_apply]
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact div_pos ha2 (mul_pos (mul_pos two_pos hk_pos) hσ2)

/-! ### 2. Measure-theoretic Bayesian channel model (`eq:model`) -/

/-- Joint prior measure on `(K, N) : Fin (Kmax + 1) × (Fin M → ℕ)` where `K` has categorical prior
`π` and `N | K = q ~ multinomialMeasure q p`. -/
noncomputable def loadCountPrior {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    Measure (Fin (Kmax + 1) × (Fin M → ℕ)) :=
  ∑ q : Fin (Kmax + 1),
    (π.weights q : ℝ≥0∞) • (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n))

theorem loadCountPrior_def {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    loadCountPrior π p =
      ∑ q : Fin (Kmax + 1),
        (π.weights q : ℝ≥0∞) • (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)) := by
  rfl

/-- `loadCountPrior π p` equals
`(categoricalMeasure π).bind (fun q ↦ (multinomialMeasure q p).map (q, ·))`. -/
theorem loadCountPrior_eq_bind_categoricalMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    loadCountPrior π p =
      (categoricalMeasure π).bind fun q ↦
        (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)) := by
  ext A hA
  have hm : AEMeasurable
      (fun q : Fin (Kmax + 1) ↦ (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)))
      (categoricalMeasure π) := Measurable.aemeasurable (measurable_of_countable _)
  rw [loadCountPrior_def, Measure.bind_apply hA hm, lintegral_fintype, _root_.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_apply, smul_eq_mul, categoricalMeasure_singleton, mul_comm]

/-- `loadCountPrior π p` is a genuine probability measure on `Fin (Kmax + 1) × (Fin M → ℕ)`. -/
instance isProbabilityMeasure_loadCountPrior {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    IsProbabilityMeasure (loadCountPrior π p) := by
  refine ⟨?_⟩
  rw [loadCountPrior_def, _root_.sum_apply]
  have hmap : ∀ q : Fin (Kmax + 1),
      ((π.weights q : ℝ≥0∞) • (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n))) Set.univ =
        (π.weights q : ℝ≥0∞) := by
    intro q
    have hprob := isProbabilityMeasure_multinomialMeasure (q : ℕ) p
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
  simp_rw [hmap]
  exact_mod_cast π.total_of_fintype

/-- Exact singleton mass of `(q, n)` under `loadCountPrior π p`: `(π_q) * multinomialWeight p n`
when `totalLoad n = q`, and `0` otherwise. -/
theorem loadCountPrior_singleton {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    loadCountPrior π p {(q, n)} =
      if totalLoad n = (q : ℕ) then
        (π.weights q : ℝ≥0∞) * multinomialWeight p.weights n
      else 0 := by
  rw [loadCountPrior_def, _root_.sum_apply]
  rw [Finset.sum_eq_single q]
  · rw [smul_apply, smul_eq_mul]
    have hpre : (fun m : Fin M → ℕ ↦ (q, m)) ⁻¹' {(q, n)} = {n} := by
      ext m
      simp
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton _), hpre,
      multinomialMeasure_singleton, totalLoad_apply]
    split_ifs <;> simp
  · intro i _ hi
    rw [smul_apply, smul_eq_mul]
    have hpre : (fun m : Fin M → ℕ ↦ (i, m)) ⁻¹' {(q, n)} = ∅ := by
      ext m
      simp [hi]
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton _), hpre,
      measure_empty, mul_zero]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- Real singleton mass `(loadCountPrior π p).real {(q, n)}`. -/
theorem loadCountPrior_real_singleton {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    (loadCountPrior π p).real {(q, n)} =
      if totalLoad n = (q : ℕ) then
        (π.weights q : ℝ) * multinomialWeightReal p.weights n
      else 0 := by
  rw [Measure.real, loadCountPrior_singleton]
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.coe_toReal, multinomialWeight_toReal]
  · simp

/-- Gaussian observation Markov kernel `(q, n) ↦ N(a n, σ² I_M)` on `EuclideanSpace ℝ (Fin M)`
corresponding to `Y = a N + Z` (`eq:model`). -/
noncomputable def uraObservationKernel (Kmax M : ℕ) (a σ : ℝ) :
    Kernel (Fin (Kmax + 1) × (Fin M → ℕ)) (EuclideanSpace ℝ (Fin M)) :=
  Kernel.ofFunOfCountable fun qn ↦
    multivariateGaussian (a • multinomialToEuclidean qn.2)
      ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))

theorem uraObservationKernel_apply (Kmax M : ℕ) (a σ : ℝ)
    (qn : Fin (Kmax + 1) × (Fin M → ℕ)) :
    uraObservationKernel Kmax M a σ qn =
      multivariateGaussian (a • multinomialToEuclidean qn.2)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  rfl

instance isMarkovKernel_uraObservationKernel (Kmax M : ℕ) (a σ : ℝ) :
    IsMarkovKernel (uraObservationKernel Kmax M a σ) := by
  refine ⟨fun qn ↦ ?_⟩
  rw [uraObservationKernel_apply]
  infer_instance

/-- Complete joint Bayesian measure on `((K, N), Y)` constructed via composition-product
`loadCountPrior π p ⊗ₘ uraObservationKernel Kmax M a σ`. -/
noncomputable def uraJointMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    Measure ((Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)) :=
  loadCountPrior π p ⊗ₘ uraObservationKernel Kmax M a σ

theorem uraJointMeasure_def {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    uraJointMeasure π p a σ =
      loadCountPrior π p ⊗ₘ uraObservationKernel Kmax M a σ := by
  rfl

instance isProbabilityMeasure_uraJointMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ : ℝ) :
    IsProbabilityMeasure (uraJointMeasure π p a σ) := by
  rw [uraJointMeasure]
  infer_instance

/-! ### 3. Unnormalized posterior density and negative log-posterior (`eq:objective`) -/

/-- Unnormalized joint posterior density at `(q, n)` given observation
`y : EuclideanSpace ℝ (Fin M)`:
`π_q * multinomialWeightReal p n * multivariateGaussianPDFReal (a n) (σ² I_M) y` when
`totalLoad n = q`, and `0` otherwise. -/
noncomputable def jointUnnormPosterior {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (q : Fin (Kmax + 1)) (n : Fin M → ℕ) : ℝ :=
  (loadCountPrior π p).real {(q, n)} *
    multivariateGaussianPDFReal (a • multinomialToEuclidean n)
      ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y

theorem jointUnnormPosterior_def {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    jointUnnormPosterior a σ π p y q n =
      (loadCountPrior π p).real {(q, n)} *
        multivariateGaussianPDFReal (a • multinomialToEuclidean n)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
  rfl

/-- Per-bin cost term `(y_m - a n_m)^2 / (2 σ^2) + log(n_m!) - n_m log p_m` in `eq:objective`. -/
noncomputable def binCost {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) : ℝ :=
  (y m - a * (r : ℝ)) ^ 2 / (2 * σ ^ 2) +
    Real.log (r.factorial : ℝ) - (r : ℝ) * Real.log (p.weights m : ℝ)

theorem binCost_def {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    binCost a σ p y = fun m (r : ℕ) ↦
      (y m - a * (r : ℝ)) ^ 2 / (2 * σ ^ 2) +
        Real.log (r.factorial : ℝ) - (r : ℝ) * Real.log (p.weights m : ℝ) := by
  rfl

@[simp, grind =]
theorem binCost_apply {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    binCost a σ p y m r =
      (y m - a * (r : ℝ)) ^ 2 / (2 * σ ^ 2) +
        Real.log (r.factorial : ℝ) - (r : ℝ) * Real.log (p.weights m : ℝ) := by
  rfl

theorem binCost_zero {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    binCost a σ p y m 0 = y m ^ 2 / (2 * σ ^ 2) := by
  simp

/-- Prior weight lookup `priorWeight π q` on `q : ℕ`, returning `(π_q : ℝ)` for `q ≤ Kmax` and `0`
otherwise. -/
def priorWeight {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (q : ℕ) : ℝ :=
  if hq : q < Kmax + 1 then (π.weights ⟨q, hq⟩ : ℝ) else 0

theorem priorWeight_def {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    priorWeight π = fun q ↦ if hq : q < Kmax + 1 then (π.weights ⟨q, hq⟩ : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem priorWeight_coe {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (q : Fin (Kmax + 1)) :
    priorWeight π (q : ℕ) = (π.weights q : ℝ) := by
  rw [priorWeight_def]
  dsimp only
  split_ifs with hq
  · rfl
  · exact absurd q.isLt hq

/-- Load-only penalty `-log π_q - log(q!)` in `eq:objective`. -/
noncomputable def loadPenalty {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (q : ℕ) : ℝ :=
  -Real.log (priorWeight π q) - Real.log (q.factorial : ℝ)

theorem loadPenalty_def {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    loadPenalty π = fun q ↦ -Real.log (priorWeight π q) - Real.log (q.factorial : ℝ) := by
  rfl

@[simp, grind =]
theorem loadPenalty_apply {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (q : ℕ) :
    loadPenalty π q = -Real.log (priorWeight π q) - Real.log (q.factorial : ℝ) := by
  rfl

/-- Negative log-posterior objective `J(n)` (`eq:objective` of `arXiv:2610.20389v1`):
`∑ m, [(y_m - a n_m)^2 / (2 σ^2) + log(n_m!) - n_m log p_m] - log π_q - log(q!)`,
where `q = totalLoad n`. -/
noncomputable def negLogPosterior {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (n : Fin M → ℕ) : ℝ :=
  (∑ m, binCost a σ p y m (n m)) -
    Real.log (priorWeight π (totalLoad n)) - Real.log ((totalLoad n).factorial : ℝ)

theorem negLogPosterior_def {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    negLogPosterior a σ π p y = fun n ↦
      (∑ m, binCost a σ p y m (n m)) -
        Real.log (priorWeight π (totalLoad n)) - Real.log ((totalLoad n).factorial : ℝ) := by
  rfl

/-- Separable + cardinality-penalty decomposition of `negLogPosterior` into
`Optimization.separableCost (binCost a σ p y) n + loadPenalty π (∑ m, n m)`. -/
theorem negLogPosterior_eq_separableCost_add_loadPenalty {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (n : Fin M → ℕ) :
    negLogPosterior a σ π p y n =
      Optimization.separableCost (binCost a σ p y) n + loadPenalty π (∑ m, n m) := by
  rw [negLogPosterior_def]
  simp only [Optimization.separableCost_apply, loadPenalty_apply, totalLoad_apply]
  ring

private lemma posDef_sq_smul_one {M : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef :=
  Matrix.PosDef.smul Matrix.PosDef.one (sq_pos_of_pos hσ)

private lemma multivariateGaussianPDFReal_isotropic_eq {M : ℕ} {a σ : ℝ} (hσ : σ ≠ 0)
    (n : Fin M → ℕ) (y : EuclideanSpace ℝ (Fin M)) :
    multivariateGaussianPDFReal (a • multinomialToEuclidean n)
      ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y =
      (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
        Real.exp (-∑ m : Fin M, (y m - a * (n m : ℝ)) ^ 2 / (2 * σ ^ 2)) := by
  rw [multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdet : (((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).det) = (σ ^ 2) ^ M := by
    simp
  have hinv : (((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹) =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2.ne', one_mul, one_smul]
  have hquad :
      ⟪y - a • multinomialToEuclidean n,
        (((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹).toEuclideanLin
          (y - a • multinomialToEuclidean n)⟫ =
        ∑ m : Fin M, (y m - a * (n m : ℝ)) ^ 2 / σ ^ 2 := by
    have h1 : ∀ z : EuclideanSpace ℝ (Fin M),
        ⟪z, (Matrix.toEuclideanLin (1 : Matrix (Fin M) (Fin M) ℝ)) z⟫ = ‖z‖ ^ 2 := by
      intro z
      have hconj := Matrix.inner_toEuclideanLin_toEuclideanLin
        (1 : Matrix (Fin M) (Fin M) ℝ) (1 : Matrix (Fin M) (Fin M) ℝ) z
      have hid : ∀ w : EuclideanSpace ℝ (Fin M),
          (Matrix.toEuclideanLin (1 : Matrix (Fin M) (Fin M) ℝ)) w = w := by
        intro w
        ext m
        simp [Matrix.toEuclideanLin]
      rw [hid, real_inner_self_eq_norm_sq]
    rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right, h1, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, multinomialToEuclidean_apply,
      Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hσ2.ne']
  have hconst :
      (2 * Real.pi) ^ (-(M : ℝ) / 2) * ((σ ^ 2) ^ M) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) := by
    rw [← Real.rpow_natCast (σ ^ 2) M, ← Real.rpow_mul hσ2.le]
    have hexp : (M : ℝ) * (-(1 : ℝ) / 2) = -(M : ℝ) / 2 := by ring
    rw [hexp, ← Real.mul_rpow (by positivity) hσ2.le]
  rw [hdet, hquad, hconst]
  congr 1
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp [hσ2.ne']

/-- **Exact Joint Posterior Formula (`eq:objective` derivation)**: for any observation `y`,
candidate load `q : Fin (Kmax + 1)` with `π_q > 0`, and count vector `n : Fin M → ℕ` with
`totalLoad n = q` under `σ > 0` and `∀ m, 0 < p_m`, the unnormalized posterior density equals
`(2 π σ²)^(-M/2) * exp(-J(n))`, where `(2 π σ²)^(-M/2) > 0` is independent of `(q, n)`. -/
theorem jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) {q : Fin (Kmax + 1)} (hπq : 0 < π.weights q)
    {n : Fin M → ℕ} (hn : totalLoad n = (q : ℕ)) :
    jointUnnormPosterior a σ π p y q n =
      (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * Real.exp (-negLogPosterior a σ π p y n) := by
  have hite :
      (if totalLoad n = (q : ℕ) then
        (π.weights q : ℝ) * multinomialWeightReal p.weights n
      else 0) = (π.weights q : ℝ) * multinomialWeightReal p.weights n :=
    ite_eq_left_iff.mpr (fun h ↦ absurd hn h)
  rw [jointUnnormPosterior_def, loadCountPrior_real_singleton, hite,
    multivariateGaussianPDFReal_isotropic_eq hσ.ne', multinomialWeightReal_def]
  have hmult :
      (Nat.multinomial Finset.univ n : ℝ) =
        ((q : ℕ).factorial : ℝ) / ∏ m : Fin M, ((n m).factorial : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ n
    have hsum : ∑ m ∈ Finset.univ, n m = (q : ℕ) := hn
    rw [hsum] at hnat
    have hprod_pos : (0 : ℝ) < ∏ m : Fin M, ((n m).factorial : ℝ) :=
      Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [eq_div_iff hprod_pos.ne', mul_comm]
    exact_mod_cast hnat
  have hπ_pos : (0 : ℝ) < (π.weights q : ℝ) := NNReal.coe_pos.mpr hπq
  have hqfac_pos : (0 : ℝ) < ((q : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod_fac_pos : (0 : ℝ) < ∏ m : Fin M, ((n m).factorial : ℝ) :=
    Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod_p_pos : (0 : ℝ) < ∏ m : Fin M, (p.weights m : ℝ) ^ n m :=
    Finset.prod_pos fun m _ ↦ pow_pos (NNReal.coe_pos.mpr (hp m)) _
  have hprior_exp :
      (π.weights q : ℝ) *
          (((q : ℕ).factorial : ℝ) / (∏ m : Fin M, ((n m).factorial : ℝ)) *
            ∏ m : Fin M, (p.weights m : ℝ) ^ n m) =
        Real.exp (Real.log (π.weights q : ℝ) + Real.log ((q : ℕ).factorial : ℝ) -
          ∑ m : Fin M, (Real.log ((n m).factorial : ℝ) -
            (n m : ℝ) * Real.log (p.weights m : ℝ))) := by
    have hlog_fac :
        Real.log (∏ m : Fin M, ((n m).factorial : ℝ)) =
          ∑ m : Fin M, Real.log ((n m).factorial : ℝ) :=
      Real.log_prod fun m _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hlog_p :
        Real.log (∏ m : Fin M, (p.weights m : ℝ) ^ n m) =
          ∑ m : Fin M, (n m : ℝ) * Real.log (p.weights m : ℝ) := by
      rw [Real.log_prod fun m _ ↦ (pow_pos (NNReal.coe_pos.mpr (hp m)) _).ne']
      refine Finset.sum_congr rfl fun m _ ↦ Real.log_pow _ _
    have hpos_lhs :
        0 < (π.weights q : ℝ) *
          (((q : ℕ).factorial : ℝ) / (∏ m : Fin M, ((n m).factorial : ℝ)) *
            ∏ m : Fin M, (p.weights m : ℝ) ^ n m) := by positivity
    rw [← Real.exp_log hpos_lhs]
    congr 1
    rw [Real.log_mul hπ_pos.ne' (by positivity),
      Real.log_mul (div_pos hqfac_pos hprod_fac_pos).ne' hprod_p_pos.ne',
      Real.log_div hqfac_pos.ne' hprod_fac_pos.ne', hlog_fac, hlog_p, Finset.sum_sub_distrib]
    ring
  rw [hmult, hprior_exp]
  set C := (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2)
  calc
    Real.exp (Real.log (π.weights q : ℝ) + Real.log ((q : ℕ).factorial : ℝ) -
        ∑ m : Fin M, (Real.log ((n m).factorial : ℝ) -
          (n m : ℝ) * Real.log (p.weights m : ℝ))) *
      (C * Real.exp (-∑ m : Fin M, (y m - a * (n m : ℝ)) ^ 2 / (2 * σ ^ 2)))
      = C * (Real.exp (Real.log (π.weights q : ℝ) + Real.log ((q : ℕ).factorial : ℝ) -
          ∑ m : Fin M, (Real.log ((n m).factorial : ℝ) -
            (n m : ℝ) * Real.log (p.weights m : ℝ))) *
        Real.exp (-∑ m : Fin M, (y m - a * (n m : ℝ)) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = C * Real.exp (-negLogPosterior a σ π p y n) := by
      rw [← Real.exp_add]
      congr 2
      rw [negLogPosterior_def]
      dsimp only
      rw [hn, priorWeight_coe]
      simp only [binCost_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring

/-- Order-reversing equivalence between maximizing `jointUnnormPosterior` and minimizing
`negLogPosterior` (`eq:objective`) over supported loads `π_q > 0`. -/
theorem jointUnnormPosterior_le_iff_negLogPosterior_le {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M))
    {q₁ q₂ : Fin (Kmax + 1)} (hπ₁ : 0 < π.weights q₁) (hπ₂ : 0 < π.weights q₂)
    {n₁ n₂ : Fin M → ℕ} (hn₁ : totalLoad n₁ = (q₁ : ℕ)) (hn₂ : totalLoad n₂ = (q₂ : ℕ)) :
    jointUnnormPosterior a σ π p y q₁ n₁ ≤ jointUnnormPosterior a σ π p y q₂ n₂ ↔
      negLogPosterior a σ π p y n₂ ≤ negLogPosterior a σ π p y n₁ := by
  rw [jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior hσ hp y hπ₁ hn₁,
    jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior hσ hp y hπ₂ hn₂]
  have hC : (0 : ℝ) < (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) := by
    have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    exact Real.rpow_pos_of_pos hbase _
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Any candidate `(q, n)` with zero prior probability `π_q = 0` has zero joint posterior density,
justifying Step 3 of Algorithm 1 skipping unsupported loads `π_q = 0`. -/
theorem jointUnnormPosterior_eq_zero_of_prior_eq_zero {Kmax M : ℕ}
    (a σ : ℝ) (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) {q : Fin (Kmax + 1)} (hπq : π.weights q = 0)
    (n : Fin M → ℕ) :
    jointUnnormPosterior a σ π p y q n = 0 := by
  rw [jointUnnormPosterior_def, loadCountPrior_real_singleton, hπq]
  simp

/-- **Fixed-Load Likelihood Factorization**: for `σ ≠ 0`, `∀ m, 0 < p_m`, and `totalLoad n = q`,
the fixed-load multinomial-Gaussian likelihood equals
`(2 π σ²)^(-M/2) * (q!) * exp(-separableCost (binCost a σ p y) n)`. -/
theorem multinomialWeightReal_mul_gaussianPDFReal_eq_const_mul_exp_neg_separableCost
    {M : ℕ} {a σ : ℝ} (hσ : σ ≠ 0) {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) {q : ℕ} {n : Fin M → ℕ} (hn : totalLoad n = q) :
    multinomialWeightReal p.weights n *
        multivariateGaussianPDFReal (a • multinomialToEuclidean n)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y =
      (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * (q.factorial : ℝ) *
        Real.exp (-Optimization.separableCost (binCost a σ p y) n) := by
  rw [multivariateGaussianPDFReal_isotropic_eq hσ, multinomialWeightReal_def]
  have hmult :
      (Nat.multinomial Finset.univ n : ℝ) =
        (q.factorial : ℝ) / ∏ m : Fin M, ((n m).factorial : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ n
    have hsum : ∑ m ∈ Finset.univ, n m = q := hn
    rw [hsum] at hnat
    have hprod_pos : (0 : ℝ) < ∏ m : Fin M, ((n m).factorial : ℝ) :=
      Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [eq_div_iff hprod_pos.ne', mul_comm]
    exact_mod_cast hnat
  have hprod_fac_pos : (0 : ℝ) < ∏ m : Fin M, ((n m).factorial : ℝ) :=
    Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod_p_pos : (0 : ℝ) < ∏ m : Fin M, (p.weights m : ℝ) ^ n m :=
    Finset.prod_pos fun m _ ↦ pow_pos (NNReal.coe_pos.mpr (hp m)) _
  have hlog_fac :
      Real.log (∏ m : Fin M, ((n m).factorial : ℝ)) =
        ∑ m : Fin M, Real.log ((n m).factorial : ℝ) :=
    Real.log_prod fun m _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hlog_p :
      Real.log (∏ m : Fin M, (p.weights m : ℝ) ^ n m) =
        ∑ m : Fin M, (n m : ℝ) * Real.log (p.weights m : ℝ) := by
    rw [Real.log_prod fun m _ ↦ (pow_pos (NNReal.coe_pos.mpr (hp m)) _).ne']
    refine Finset.sum_congr rfl fun m _ ↦ Real.log_pow _ _
  have hpos_lhs :
      0 < (∏ m : Fin M, ((n m).factorial : ℝ))⁻¹ * ∏ m : Fin M, (p.weights m : ℝ) ^ n m :=
    mul_pos (inv_pos.mpr hprod_fac_pos) hprod_p_pos
  have hprior_exp :
      (q.factorial : ℝ) / (∏ m : Fin M, ((n m).factorial : ℝ)) *
          ∏ m : Fin M, (p.weights m : ℝ) ^ n m =
        (q.factorial : ℝ) *
          Real.exp (-∑ m : Fin M, (Real.log ((n m).factorial : ℝ) -
            (n m : ℝ) * Real.log (p.weights m : ℝ))) := by
    rw [div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.exp_log hpos_lhs]
    congr 1
    rw [Real.log_mul (inv_pos.mpr hprod_fac_pos).ne' hprod_p_pos.ne', Real.log_inv, hlog_fac,
      hlog_p, Finset.sum_sub_distrib]
    ring
  rw [hmult, hprior_exp]
  set C := (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2)
  calc
    (q.factorial : ℝ) *
        Real.exp (-∑ m : Fin M, (Real.log ((n m).factorial : ℝ) -
          (n m : ℝ) * Real.log (p.weights m : ℝ))) *
      (C * Real.exp (-∑ m : Fin M, (y m - a * (n m : ℝ)) ^ 2 / (2 * σ ^ 2)))
      = C * (q.factorial : ℝ) *
          (Real.exp (-∑ m : Fin M, (Real.log ((n m).factorial : ℝ) -
            (n m : ℝ) * Real.log (p.weights m : ℝ))) *
          Real.exp (-∑ m : Fin M, (y m - a * (n m : ℝ)) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = C * (q.factorial : ℝ) *
          Real.exp (-Optimization.separableCost (binCost a σ p y) n) := by
      rw [← Real.exp_add]
      congr 2
      simp only [Optimization.separableCost_apply, binCost_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      ring

/-- Order-reversing equivalence between maximizing fixed-load multinomial-Gaussian likelihood and
minimizing `Optimization.separableCost (binCost a σ p y)` under `σ ≠ 0` and `∀ m, 0 < p_m`. -/
theorem fixedLoadLikelihood_le_iff_separableCost_le {M : ℕ} {a σ : ℝ} (hσ : σ ≠ 0)
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) {q : ℕ}
    {n₁ n₂ : Fin M → ℕ} (hn₁ : totalLoad n₁ = q) (hn₂ : totalLoad n₂ = q) :
    multinomialWeightReal p.weights n₁ *
        multivariateGaussianPDFReal (a • multinomialToEuclidean n₁)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
      multinomialWeightReal p.weights n₂ *
        multivariateGaussianPDFReal (a • multinomialToEuclidean n₂)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ↔
      Optimization.separableCost (binCost a σ p y) n₂ ≤
        Optimization.separableCost (binCost a σ p y) n₁ := by
  rw [multinomialWeightReal_mul_gaussianPDFReal_eq_const_mul_exp_neg_separableCost hσ hp y hn₁,
    multinomialWeightReal_mul_gaussianPDFReal_eq_const_mul_exp_neg_separableCost hσ hp y hn₂]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hC : (0 : ℝ) < (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * (q.factorial : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.factorial_pos q))
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Extension of `jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior` to any `σ ≠ 0`. -/
theorem jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior_of_ne_zero {Kmax M : ℕ}
    {a σ : ℝ} (hσ : σ ≠ 0)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) {q : Fin (Kmax + 1)} (hπq : 0 < π.weights q)
    {n : Fin M → ℕ} (hn : totalLoad n = (q : ℕ)) :
    jointUnnormPosterior a σ π p y q n =
      (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * Real.exp (-negLogPosterior a σ π p y n) := by
  have hite :
      (if totalLoad n = (q : ℕ) then
        (π.weights q : ℝ) * multinomialWeightReal p.weights n
      else 0) = (π.weights q : ℝ) * multinomialWeightReal p.weights n :=
    ite_eq_left_iff.mpr (fun h ↦ absurd hn h)
  rw [jointUnnormPosterior_def, loadCountPrior_real_singleton, hite, mul_assoc,
    multinomialWeightReal_mul_gaussianPDFReal_eq_const_mul_exp_neg_separableCost hσ hp y hn]
  have hπ_pos : (0 : ℝ) < (π.weights q : ℝ) := NNReal.coe_pos.mpr hπq
  have hqfac_pos : (0 : ℝ) < ((q : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod :
      (π.weights q : ℝ) * ((q : ℕ).factorial : ℝ) = Real.exp (-loadPenalty π (q : ℕ)) := by
    rw [loadPenalty_apply, priorWeight_coe, ← Real.exp_log (mul_pos hπ_pos hqfac_pos)]
    congr 1
    rw [Real.log_mul hπ_pos.ne' hqfac_pos.ne']
    ring
  rw [negLogPosterior_eq_separableCost_add_loadPenalty, ← totalLoad_apply, hn]
  calc
    (π.weights q : ℝ) *
        ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * ((q : ℕ).factorial : ℝ) *
          Real.exp (-Optimization.separableCost (binCost a σ p y) n))
      = (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
          (((π.weights q : ℝ) * ((q : ℕ).factorial : ℝ)) *
            Real.exp (-Optimization.separableCost (binCost a σ p y) n)) := by ring
    _ = (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
          Real.exp (-(Optimization.separableCost (binCost a σ p y) n + loadPenalty π (q : ℕ))) := by
        rw [hprod, ← Real.exp_add]
        congr 2
        ring

/-- Order-reversing equivalence between maximizing `jointUnnormPosterior` and minimizing
`negLogPosterior` over supported loads `π_q > 0` for any `σ ≠ 0`. -/
theorem jointUnnormPosterior_le_iff_negLogPosterior_le_of_ne_zero {Kmax M : ℕ}
    {a σ : ℝ} (hσ : σ ≠ 0)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M))
    {q₁ q₂ : Fin (Kmax + 1)} (hπ₁ : 0 < π.weights q₁) (hπ₂ : 0 < π.weights q₂)
    {n₁ n₂ : Fin M → ℕ} (hn₁ : totalLoad n₁ = (q₁ : ℕ)) (hn₂ : totalLoad n₂ = (q₂ : ℕ)) :
    jointUnnormPosterior a σ π p y q₁ n₁ ≤ jointUnnormPosterior a σ π p y q₂ n₂ ↔
      negLogPosterior a σ π p y n₂ ≤ negLogPosterior a σ π p y n₁ := by
  rw [jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior_of_ne_zero hσ hp y hπ₁ hn₁,
    jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior_of_ne_zero hσ hp y hπ₂ hn₂]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hC : (0 : ℝ) < (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Marginal Lebesgue density of the received vector `Y` under
`uraObservationKernel ∘ₘ loadCountPrior`, summed over all `(q, n)` with `totalLoad n = q` via
`Finset.piAntidiag`. -/
noncomputable def marginalObservationPDF {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : ℝ≥0∞ :=
  ∑ q : Fin (Kmax + 1), ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
    loadCountPrior π p {(q, n)} *
      multivariateGaussianPDF (a • multinomialToEuclidean n)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y

theorem marginalObservationPDF_apply {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    marginalObservationPDF a σ π p y =
      ∑ q : Fin (Kmax + 1), ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
        loadCountPrior π p {(q, n)} *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
  rfl

private lemma piAntidiag_congr_decidable {M : ℕ} (d₁ d₂ : DecidableEq (Fin M)) (q : ℕ) :
    @Finset.piAntidiag (Fin M) ℕ d₁ _ _ _ Finset.univ q =
      @Finset.piAntidiag (Fin M) ℕ d₂ _ _ _ Finset.univ q := by
  ext k
  simp [Finset.mem_piAntidiag]

private lemma loadCountPrior_eq_sum_dirac {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    loadCountPrior π p =
      ∑ q : Fin (Kmax + 1), ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
        (loadCountPrior π p {(q, n)}) • Measure.dirac (q, n) := by
  ext A hA
  conv_lhs => rw [loadCountPrior_def]
  rw [_root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) hA, multinomialMeasure_def,
    _root_.sum_apply, _root_.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr (piAntidiag_congr_decidable _ _ (q : ℕ)) fun n hn ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (hA.preimage (measurable_of_countable _)),
    Measure.dirac_apply' _ hA]
  have hsum : totalLoad n = (q : ℕ) := by
    rw [totalLoad_apply]
    exact (Finset.mem_piAntidiag.mp hn).1
  rw [loadCountPrior_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), mul_assoc]
  rfl

private lemma lintegral_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MeasureTheory.lintegral_add_measure, ih]

private lemma lintegral_finset_sum_meas {α : Type*} [MeasurableSpace α] {ι : Type*}
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_meas : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hs_meas : Measurable (fun x ↦ ∑ j ∈ s, f j x) :=
      Finset.measurable_sum s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left hi_meas, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma comp_uraObservationKernel_eq_withDensity {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    uraObservationKernel Kmax M a σ ∘ₘ loadCountPrior π p =
      volume.withDensity (marginalObservationPDF a σ π p) := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef := posDef_sq_smul_one hσ
  have hmeas_pdf : ∀ (q : Fin (Kmax + 1)) (n : Fin M → ℕ),
      Measurable (fun y ↦ loadCountPrior π p {(q, n)} *
        multivariateGaussianPDF (a • multinomialToEuclidean n)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y) :=
    fun q n ↦ (measurable_multivariateGaussianPDF _ _).const_mul _
  ext A hA
  rw [Measure.bind_apply hA (uraObservationKernel Kmax M a σ).aemeasurable,
    loadCountPrior_eq_sum_dirac π p, lintegral_sum_measure]
  rw [withDensity_apply _ hA]
  have hm_eq :
      (fun y ↦ marginalObservationPDF a σ π p y) =
        fun y ↦ ∑ q : Fin (Kmax + 1), ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
          loadCountPrior π p {(q, n)} *
            multivariateGaussianPDF (a • multinomialToEuclidean n)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
    ext y
    exact marginalObservationPDF_apply a σ π p y
  rw [hm_eq, lintegral_finset_sum_meas _ _ _ (fun q _ ↦
    Finset.measurable_sum _ (fun n _ ↦ hmeas_pdf q n))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [lintegral_sum_measure,
    lintegral_finset_sum_meas _ _ _ (fun n _ ↦ hmeas_pdf q n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, uraObservationKernel_apply,
    multivariateGaussian_eq_withDensity hS, withDensity_apply _ hA,
    lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _), smul_eq_mul]

private lemma marginalObservationPDF_pos {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    0 < marginalObservationPDF a σ π p y := by
  have hsum1 : ∑ q : Fin (Kmax + 1), π.weights q = 1 := π.total_of_fintype
  obtain ⟨q₀, _, hπ₀⟩ : ∃ q₀ ∈ Finset.univ, 0 < π.weights q₀ := by
    by_contra h_all
    push Not at h_all
    have h0 : ∑ q : Fin (Kmax + 1), π.weights q = 0 :=
      Finset.sum_eq_zero fun q _ ↦ le_antisymm (h_all q (Finset.mem_univ q)) bot_le
    rw [hsum1] at h0
    exact one_ne_zero h0
  have hprob :
      ∑ k ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ), multinomialWeight p.weights k = 1 := by
    rw [← sum_multinomialWeight_eq_one (q₀ : ℕ) p]
    exact Finset.sum_congr (piAntidiag_congr_decidable _ _ (q₀ : ℕ)) fun _ _ ↦ rfl
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ :
      ∃ n₀ ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ), multinomialWeight p.weights n₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h0 : ∑ k ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ), multinomialWeight p.weights k = 0 :=
      Finset.sum_eq_zero h_all
    rw [h0] at hprob
    exact zero_ne_one hprob
  have hsum_n₀ : totalLoad n₀ = (q₀ : ℕ) := (Finset.mem_piAntidiag.mp hn₀_mem).1
  have hprior_pos : 0 < loadCountPrior π p {(q₀, n₀)} := by
    rw [loadCountPrior_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hsum_n₀ h)]
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hπ₀).ne' hn₀_ne
  have hdet : 0 < (((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).det) :=
    (posDef_sq_smul_one hσ).det_pos
  have hgauss_pos :
      0 < multivariateGaussianPDF (a • multinomialToEuclidean n₀)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y :=
    multivariateGaussianPDF_pos hdet _ y
  have hterm :
      0 < loadCountPrior π p {(q₀, n₀)} *
        multivariateGaussianPDF (a • multinomialToEuclidean n₀)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y :=
    ENNReal.mul_pos hprior_pos.ne' hgauss_pos.ne'
  rw [marginalObservationPDF_apply]
  refine lt_of_lt_of_le hterm ?_
  have hle1 :
      loadCountPrior π p {(q₀, n₀)} *
          multivariateGaussianPDF (a • multinomialToEuclidean n₀)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
        ∑ n ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ),
          loadCountPrior π p {(q₀, n)} *
            multivariateGaussianPDF (a • multinomialToEuclidean n)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y :=
    Finset.single_le_sum (f := fun n ↦ loadCountPrior π p {(q₀, n)} *
      multivariateGaussianPDF (a • multinomialToEuclidean n)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y) (fun _ _ ↦ bot_le) hn₀_mem
  have hle2 :
      (∑ n ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ),
        loadCountPrior π p {(q₀, n)} *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y) ≤
      ∑ q : Fin (Kmax + 1), ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
        loadCountPrior π p {(q, n)} *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y :=
    Finset.single_le_sum (f := fun q : Fin (Kmax + 1) ↦
      ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
        loadCountPrior π p {(q, n)} *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y)
      (fun _ _ ↦ bot_le) (Finset.mem_univ q₀)
  exact le_trans hle1 hle2

private lemma marginalObservationPDF_ne_top {Kmax M : ℕ}
    (a σ : ℝ) (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    marginalObservationPDF a σ π p y ≠ ⊤ := by
  rw [marginalObservationPDF_apply]
  refine (ENNReal.sum_lt_top.mpr fun q _ ↦ ENNReal.sum_lt_top.mpr fun n _ ↦ ?_).ne
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (multivariateGaussianPDF_lt_top _ _ _)

/-- Genuine measure-theoretic Bayes posterior mass bridge: under `uraObservationKernel` and
`loadCountPrior`, the exact Bayes posterior `(uraObservationKernel Kmax M a σ)†(loadCountPrior π p)`
satisfies the normalized Bayes identity
`Pr[(K, N) = (q, n) | Y = y] * (∑ q', ∑ n', jointUnnormPosterior a σ π p y q' n') =
  jointUnnormPosterior a σ π p y q n` almost everywhere under the marginal observation law,
so minimizing `negLogPosterior` maximizes the exact Bayes posterior probability. -/
theorem ae_posterior_singleton_eq_jointUnnormPosterior_div {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    ∀ᵐ y ∂(uraObservationKernel Kmax M a σ ∘ₘ loadCountPrior π p),
      ∀ (q : Fin (Kmax + 1)) (n : Fin M → ℕ),
        (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real {(q, n)} *
          (∑ q' : Fin (Kmax + 1), ∑ n' ∈ Finset.piAntidiag Finset.univ (q' : ℕ),
            jointUnnormPosterior a σ π p y q' n') =
          jointUnnormPosterior a σ π p y q n := by
  set P := uraObservationKernel Kmax M a σ
  set μ := loadCountPrior π p
  set mPDF := marginalObservationPDF a σ π p
  have hm_meas : Measurable mPDF := by
    have hfun : mPDF = fun y ↦
        ∑ q : Fin (Kmax + 1), ∑ n ∈ Finset.piAntidiag Finset.univ (q : ℕ),
          loadCountPrior π p {(q, n)} *
            multivariateGaussianPDF (a • multinomialToEuclidean n)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
      ext y
      exact marginalObservationPDF_apply a σ π p y
    rw [hfun]
    refine Finset.measurable_sum _ fun q _ ↦ Finset.measurable_sum _ fun n _ ↦ ?_
    exact (measurable_multivariateGaussianPDF _ _).const_mul _
  have hm_ne_zero : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin M))), mPDF y ≠ 0 :=
    Filter.Eventually.of_forall fun y ↦ (marginalObservationPDF_pos hσ π p y).ne'
  have hm_ne_top : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin M))), mPDF y ≠ ⊤ :=
    Filter.Eventually.of_forall fun y ↦ marginalObservationPDF_ne_top a σ π p y
  have hcomp : P ∘ₘ μ = volume.withDensity mPDF :=
    comp_uraObservationKernel_eq_withDensity hσ π p
  have hac_vol : P ∘ₘ μ ≪ volume := by
    rw [hcomp]
    exact withDensity_absolutelyContinuous volume mPDF
  have hrn_all :
      ∀ᵐ y ∂(P ∘ₘ μ), ∀ qn : Fin (Kmax + 1) × (Fin M → ℕ),
        (P qn).rnDeriv (P ∘ₘ μ) y =
          (mPDF y)⁻¹ *
            multivariateGaussianPDF (a • multinomialToEuclidean qn.2)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
    rw [ae_all_iff]
    intro qn
    have h1 := Measure.rnDeriv_withDensity_right (P qn) volume hm_meas.aemeasurable
      hm_ne_zero hm_ne_top
    have h2 := rnDeriv_multivariateGaussian (posDef_sq_smul_one hσ)
      (a • multinomialToEuclidean qn.2)
    have hvol : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin M))),
        (P qn).rnDeriv (P ∘ₘ μ) y =
          (mPDF y)⁻¹ *
            multivariateGaussianPDF (a • multinomialToEuclidean qn.2)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
      filter_upwards [h1, h2] with y hy1 hy2
      rw [hcomp, hy1, uraObservationKernel_apply, hy2]
    exact hac_vol.ae_le hvol
  filter_upwards [posterior_eq_withDensity_of_countable P μ, hrn_all] with y hy_post hy_rn q n
  have hpost_sing :
      ((P†μ) y) {(q, n)} =
        μ {(q, n)} * (mPDF y)⁻¹ *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
    rw [hy_post, withDensity_apply _ (MeasurableSet.singleton (q, n)),
      lintegral_singleton, hy_rn (q, n)]
    ring
  have hm_toReal :
      (mPDF y).toReal =
        ∑ q' : Fin (Kmax + 1), ∑ n' ∈ Finset.piAntidiag Finset.univ (q' : ℕ),
          jointUnnormPosterior a σ π p y q' n' := by
    dsimp only [mPDF]
    rw [marginalObservationPDF_apply]
    rw [ENNReal.toReal_sum (fun q' _ ↦
      (ENNReal.sum_lt_top.mpr fun n' _ ↦ ENNReal.mul_lt_top (measure_lt_top _ _)
        (multivariateGaussianPDF_lt_top _ _ _)).ne)]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [ENNReal.toReal_sum (fun n' _ ↦ (ENNReal.mul_lt_top (measure_lt_top _ _)
      (multivariateGaussianPDF_lt_top _ _ _)).ne)]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [ENNReal.toReal_mul, toReal_multivariateGaussianPDF, jointUnnormPosterior_def, Measure.real]
  rw [Measure.real, hpost_sing, ← hm_toReal]
  have hm_pos : 0 < mPDF y := marginalObservationPDF_pos hσ π p y
  have hm_fin : mPDF y ≠ ⊤ := marginalObservationPDF_ne_top a σ π p y
  have hmul_enn :
      (μ {(q, n)} * (mPDF y)⁻¹ *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y) * mPDF y =
        μ {(q, n)} *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
    calc
      (μ {(q, n)} * (mPDF y)⁻¹ *
          multivariateGaussianPDF (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y) * mPDF y
        = μ {(q, n)} *
            multivariateGaussianPDF (a • multinomialToEuclidean n)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y *
            ((mPDF y)⁻¹ * mPDF y) := by ring
      _ = μ {(q, n)} *
            multivariateGaussianPDF (a • multinomialToEuclidean n)
              ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
          rw [ENNReal.inv_mul_cancel hm_pos.ne' hm_fin, mul_one]
  rw [← ENNReal.toReal_mul, hmul_enn, ENNReal.toReal_mul, toReal_multivariateGaussianPDF,
    jointUnnormPosterior_def, Measure.real]

/-! ### 4. Incremental cost (`eq:increment`) and strict convexity (`eq:convex`) -/

/-- Incremental cost `Δ_m(r)` (`eq:increment` of `arXiv:2610.20389v1`) of changing coordinate `m`
from `r` to `r + 1`:
`Δ_m(r) = (a^2 (2r + 1) - 2 a y_m) / (2 σ^2) + log(r + 1) - log p_m`. -/
noncomputable def binIncrement {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) : ℝ :=
  (a ^ 2 * (2 * (r : ℝ) + 1) - 2 * a * y m) / (2 * σ ^ 2) +
    Real.log ((r : ℝ) + 1) - Real.log (p.weights m : ℝ)

theorem binIncrement_def {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    binIncrement a σ p y = fun m (r : ℕ) ↦
      (a ^ 2 * (2 * (r : ℝ) + 1) - 2 * a * y m) / (2 * σ ^ 2) +
        Real.log ((r : ℝ) + 1) - Real.log (p.weights m : ℝ) := by
  rfl

@[simp, grind =]
theorem binIncrement_apply {M : ℕ} (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    binIncrement a σ p y m r =
      (a ^ 2 * (2 * (r : ℝ) + 1) - 2 * a * y m) / (2 * σ ^ 2) +
        Real.log ((r : ℝ) + 1) - Real.log (p.weights m : ℝ) := by
  rfl

/-- Exact algebraic identity (`eq:increment`) matching
`Optimization.marginalIncrement (binCost a σ p y)` with `binIncrement`:
`binCost a σ p y m (r + 1) - binCost a σ p y m r = binIncrement a σ p y m r`. -/
theorem marginalIncrement_binCost_eq_binIncrement {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    Optimization.marginalIncrement (binCost a σ p y) m r = binIncrement a σ p y m r := by
  rw [Optimization.marginalIncrement_apply, binCost_apply, binCost_apply, binIncrement_apply]
  have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hrfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [hfac, Real.log_mul hr1.ne' hrfac.ne', Nat.cast_add, Nat.cast_one]
  have hsq :
      (y m - a * ((r : ℝ) + 1)) ^ 2 / (2 * σ ^ 2) - (y m - a * (r : ℝ)) ^ 2 / (2 * σ ^ 2) =
        (a ^ 2 * (2 * (r : ℝ) + 1) - 2 * a * y m) / (2 * σ ^ 2) := by
    rw [← sub_div]
    congr 1
    ring
  linarith

/-- Second-difference identity (`eq:convex`, equality part):
`Δ_m(r + 1) - Δ_m(r) = a^2 / σ^2 + log((r + 2) / (r + 1))`. -/
theorem binIncrement_succ_sub {M : ℕ} (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    binIncrement a σ p y m (r + 1) - binIncrement a σ p y m r =
      a ^ 2 / σ ^ 2 + Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) := by
  rw [binIncrement_apply, binIncrement_apply, Nat.cast_add, Nat.cast_one]
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hlog : Real.log ((r : ℝ) + 1 + 1) - Real.log ((r : ℝ) + 1) =
      Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) := by
    rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, Real.log_div hr2.ne' hr1.ne']
  have hquad :
      (a ^ 2 * (2 * ((r : ℝ) + 1) + 1) - 2 * a * y m) / (2 * σ ^ 2) -
        (a ^ 2 * (2 * (r : ℝ) + 1) - 2 * a * y m) / (2 * σ ^ 2) = a ^ 2 / σ ^ 2 := by
    field_simp [hσ]
    ring
  linarith

/-- Strict positivity of the second difference (`eq:convex`, inequality part):
`Δ_m(r + 1) - Δ_m(r) > 0` for all `a : ℝ`, `σ ≠ 0`, and `r : ℕ`. -/
theorem binIncrement_succ_sub_pos {M : ℕ} (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    0 < binIncrement a σ p y m (r + 1) - binIncrement a σ p y m r := by
  rw [binIncrement_succ_sub a hσ p y m r]
  have h1 : 0 ≤ a ^ 2 / σ ^ 2 := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hgt1 : 1 < ((r : ℝ) + 2) / ((r : ℝ) + 1) := by
    rw [one_lt_div hr1]
    linarith
  have h2 : 0 < Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) := Real.log_pos hgt1
  linarith

/-- Strict monotonicity of `r ↦ binIncrement a σ p y m r` (`eq:convex`). -/
theorem strictMono_binIncrement {M : ℕ} (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    StrictMono (binIncrement a σ p y m) :=
  strictMono_nat_of_lt_succ fun r ↦ sub_pos.mp (binIncrement_succ_sub_pos a hσ p y m r)

/-- Strict monotonicity of `r ↦ Optimization.marginalIncrement (binCost a σ p y) m r`. -/
theorem strictMono_marginalIncrement_binCost {M : ℕ} (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    StrictMono (Optimization.marginalIncrement (binCost a σ p y) m) := by
  have heq : Optimization.marginalIncrement (binCost a σ p y) m = binIncrement a σ p y m := by
    ext r
    exact marginalIncrement_binCost_eq_binIncrement a σ p y m r
  rw [heq]
  exact strictMono_binIncrement a hσ p y m

end Papers.arxiv_2610_20389
