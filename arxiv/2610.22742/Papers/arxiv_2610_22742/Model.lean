module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn,
   "Negative-binomial ensemble filtering for discrete-time Hawkes network reconstruction",
   arXiv:2610.22742 (v1), https://arxiv.org/abs/2610.22742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gamma.Poisson
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Discrete-Time Negative-Binomial Hawkes Model and Observation Likelihood

Formalizes the discrete-time multivariate negative-binomial Hawkes recursion, its admissible
parameter domain, its conditional negative-binomial and Gamma--Poisson mixture observation laws,
and its per-observation log-likelihood, score, and Fisher information under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.22742».MemHawkesDomain`: admissible parameter domain `\mu_i > 0`,
  `0 < \beta_i \Delta t \le 1`, `\alpha_{ij} \ge 0`.
* `Papers.«arxiv-2610.22742».hawkesRateStep`: discrete-time conditional rate recursion.
* `Papers.«arxiv-2610.22742».hawkesCountMeanStep`: discrete-time conditional count-mean recursion
  `M_{k+1} = \omega + B M_k + \mathcal{A} Y_k`.
* `Papers.«arxiv-2610.22742».hawkesDirectLagCoeff_eq`,
  `Papers.«arxiv-2610.22742».hawkesCountMeanIter_add_succ`: direct lag-`\ell` excitation formula
  `(1 - \beta_i \Delta t)^\ell \Delta t \alpha_{ij}`.
* `Papers.«arxiv-2610.22742».nbObsMeasure`: conditional negative-binomial count law
  `\mathrm{NB}(r, r / (r + M))` on `TauCeti.Probability.negativeBinomialMeasure`.
* `Papers.«arxiv-2610.22742».nbLogLikelihood`, `Papers.«arxiv-2610.22742».nbScore`,
  `Papers.«arxiv-2610.22742».nbFisherInfo`: negative-binomial log-likelihood, score, and Fisher
  information with respect to the conditional mean `M`, and their exact ratio `r / (r + M)` to
  the Poisson score and Fisher information.

## Source correspondence

* `arXiv:2610.22742v1`, Section `sec:model_spec`:
  equations `eq:model`, `eq:nb`, `eq:domain`, `eq:nb_loglik`, `eq:nb_score`.
* `arXiv:2610.22742v1`, Section `sec:stability`:
  equation `eq:count_mean` and direct lag-`\ell` excitation formula (`nbhawkes.tex:116-126`).
-/

public section

namespace Papers.arxiv_2610_22742

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

/-! ### Parameter domain and rate / count-mean recursions -/

/-- Admissible parameter domain for an `m`-node discrete-time Hawkes network with observation
interval `Δt`: positive baseline rates `μ i > 0`, persistence coefficients satisfying
`0 < β i * Δt ≤ 1`, and entrywise nonnegative excitation matrix `A i j ≥ 0`. -/
def MemHawkesDomain {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) : Prop :=
  (∀ i, 0 < μ i) ∧ (∀ i, 0 < β i * Δt ∧ β i * Δt ≤ 1) ∧ (∀ i j, 0 ≤ A i j)

@[simp]
theorem memHawkesDomain_iff {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    MemHawkesDomain μ β A Δt ↔
      (∀ i, 0 < μ i) ∧ (∀ i, 0 < β i * Δt ∧ β i * Δt ≤ 1) ∧ (∀ i j, 0 ≤ A i j) := by
  rfl

theorem MemHawkesDomain.mu_pos {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ}
    (h : MemHawkesDomain μ β A Δt) (i : Fin m) : 0 < μ i :=
  h.1 i

theorem MemHawkesDomain.beta_mul_pos {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (h : MemHawkesDomain μ β A Δt) (i : Fin m) : 0 < β i * Δt :=
  (h.2.1 i).1

theorem MemHawkesDomain.beta_mul_le_one {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (h : MemHawkesDomain μ β A Δt) (i : Fin m) : β i * Δt ≤ 1 :=
  (h.2.1 i).2

theorem MemHawkesDomain.one_sub_beta_mul_nonneg {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (h : MemHawkesDomain μ β A Δt) (i : Fin m) :
    0 ≤ 1 - β i * Δt :=
  sub_nonneg.mpr (h.beta_mul_le_one i)

theorem MemHawkesDomain.one_sub_beta_mul_lt_one {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (h : MemHawkesDomain μ β A Δt) (i : Fin m) :
    1 - β i * Δt < 1 :=
  sub_lt_self 1 (h.beta_mul_pos i)

theorem MemHawkesDomain.excitation_nonneg {m : ℕ} {μ β : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (h : MemHawkesDomain μ β A Δt) (i j : Fin m) :
    0 ≤ A i j :=
  h.2.2 i j

/-- One-step multivariate Hawkes conditional-rate update
`\lambda_{k+1,i} = \mu_i + (1 - \beta_i \Delta t)(\lambda_{k,i} - \mu_i) + \sum_j A_{ij} Y_{k,j}`.
-/
def hawkesRateStep {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (lam : Fin m → ℝ) (Y : Fin m → ℕ) : Fin m → ℝ :=
  fun i ↦ μ i + (1 - β i * Δt) * (lam i - μ i) + ∑ j : Fin m, A i j * (Y j : ℝ)

theorem hawkesRateStep_def {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (lam : Fin m → ℝ) (Y : Fin m → ℕ) :
    hawkesRateStep μ β A Δt lam Y =
      fun i ↦ μ i + (1 - β i * Δt) * (lam i - μ i) + ∑ j : Fin m, A i j * (Y j : ℝ) := by
  rfl

@[simp]
theorem hawkesRateStep_apply {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (lam : Fin m → ℝ) (Y : Fin m → ℕ) (i : Fin m) :
    hawkesRateStep μ β A Δt lam Y i =
      μ i + (1 - β i * Δt) * (lam i - μ i) + ∑ j : Fin m, A i j * (Y j : ℝ) := by
  rfl

/-- Strict positivity and baseline floor `\lambda_{k+1,i} \ge \beta_i \Delta t \mu_i > 0`
whenever `\lambda_{k,i} \ge 0` under the admissible parameter domain. -/
theorem hawkesRateStep_ge_beta_mul_mu {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (hdom : MemHawkesDomain μ β A Δt) {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Y : Fin m → ℕ) (i : Fin m) :
    β i * Δt * μ i ≤ hawkesRateStep μ β A Δt lam Y i ∧ 0 < β i * Δt * μ i := by
  refine ⟨?_, mul_pos (hdom.beta_mul_pos i) (hdom.mu_pos i)⟩
  rw [hawkesRateStep_apply]
  have hrew :
      μ i + (1 - β i * Δt) * (lam i - μ i) = β i * Δt * μ i + (1 - β i * Δt) * lam i := by ring
  rw [hrew]
  have h1 : 0 ≤ (1 - β i * Δt) * lam i := mul_nonneg (hdom.one_sub_beta_mul_nonneg i) (hlam i)
  have h2 : 0 ≤ ∑ j : Fin m, A i j * (Y j : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hdom.excitation_nonneg i j) (Nat.cast_nonneg _)
  linarith

/-- Drift vector `\omega_i = \mu_i \beta_i \Delta t^2` of the count-mean recursion. -/
def hawkesDrift {m : ℕ} (μ β : Fin m → ℝ) (Δt : ℝ) : Fin m → ℝ :=
  fun i ↦ μ i * β i * Δt ^ 2

theorem hawkesDrift_def {m : ℕ} (μ β : Fin m → ℝ) (Δt : ℝ) :
    hawkesDrift μ β Δt = fun i ↦ μ i * β i * Δt ^ 2 := by
  rfl

@[simp]
theorem hawkesDrift_apply {m : ℕ} (μ β : Fin m → ℝ) (Δt : ℝ) (i : Fin m) :
    hawkesDrift μ β Δt i = μ i * β i * Δt ^ 2 := by
  rfl

/-- Under `0 < Δt` and `MemHawkesDomain`, every coordinate of `hawkesDrift` is strictly positive. -/
theorem hawkesDrift_pos {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ}
    (hΔt : 0 < Δt) (hdom : MemHawkesDomain μ β A Δt) (i : Fin m) :
    0 < hawkesDrift μ β Δt i := by
  rw [hawkesDrift_apply]
  have hrew : μ i * β i * Δt ^ 2 = μ i * (β i * Δt) * Δt := by ring
  rw [hrew]
  exact mul_pos (mul_pos (hdom.mu_pos i) (hdom.beta_mul_pos i)) hΔt

/-- Diagonal persistence matrix `B = \mathrm{diag}(1 - \beta_i \Delta t)`. -/
def hawkesPersistence {m : ℕ} (β : Fin m → ℝ) (Δt : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ 1 - β i * Δt

theorem hawkesPersistence_def {m : ℕ} (β : Fin m → ℝ) (Δt : ℝ) :
    hawkesPersistence β Δt = Matrix.diagonal fun i ↦ 1 - β i * Δt := by
  rfl

@[simp]
theorem hawkesPersistence_apply_self {m : ℕ} (β : Fin m → ℝ) (Δt : ℝ) (i : Fin m) :
    hawkesPersistence β Δt i i = 1 - β i * Δt := by
  simp [hawkesPersistence]

@[simp]
theorem hawkesPersistence_apply_of_ne {m : ℕ} (β : Fin m → ℝ) (Δt : ℝ) {i j : Fin m}
    (hij : i ≠ j) : hawkesPersistence β Δt i j = 0 := by
  simp [hawkesPersistence, hij]

/-- Scaled excitation matrix `\mathcal{A} = \Delta t \, A`. -/
def hawkesScaledExcitation {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Δt • A

theorem hawkesScaledExcitation_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    hawkesScaledExcitation A Δt = Δt • A := by
  rfl

@[simp]
theorem hawkesScaledExcitation_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (i j : Fin m) : hawkesScaledExcitation A Δt i j = Δt * A i j := by
  rfl

/-- Mean-transition matrix `G = B + \mathcal{A}`. -/
def hawkesMeanMatrix {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  hawkesPersistence β Δt + hawkesScaledExcitation A Δt

theorem hawkesMeanMatrix_def {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) :
    hawkesMeanMatrix β A Δt = hawkesPersistence β Δt + hawkesScaledExcitation A Δt := by
  rfl

@[simp]
theorem hawkesMeanMatrix_apply {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (i j : Fin m) :
    hawkesMeanMatrix β A Δt i j =
      (if i = j then 1 - β i * Δt else 0) + Δt * A i j := by
  simp [hawkesMeanMatrix, hawkesPersistence, Matrix.diagonal_apply]

/-- Row sum `\sum_j G_{ij} = 1 - \beta_i \Delta t + \Delta t \sum_j A_{ij}`. -/
theorem hawkesMeanMatrix_rowSum {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (i : Fin m) :
    (∑ j : Fin m, hawkesMeanMatrix β A Δt i j) =
      1 - β i * Δt + Δt * ∑ j : Fin m, A i j := by
  simp [hawkesMeanMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Entrywise nonnegativity of `B`, `\mathcal{A}`, and `G = B + \mathcal{A}` under the admissible
parameter domain. -/
theorem hawkesPersistence_nonneg {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (hdom : MemHawkesDomain μ β A Δt) (i j : Fin m) :
    0 ≤ hawkesPersistence β Δt i j := by
  by_cases hij : i = j
  · subst hij; simpa using hdom.one_sub_beta_mul_nonneg i
  · simp [hij]

theorem hawkesScaledExcitation_nonneg {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (hdom : MemHawkesDomain μ β A Δt) (i j : Fin m) :
    0 ≤ hawkesScaledExcitation A Δt i j :=
  mul_nonneg hΔt (hdom.excitation_nonneg i j)

theorem hawkesMeanMatrix_nonneg {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (hdom : MemHawkesDomain μ β A Δt) (i j : Fin m) :
    0 ≤ hawkesMeanMatrix β A Δt i j :=
  add_nonneg (hawkesPersistence_nonneg hdom i j) (hawkesScaledExcitation_nonneg hΔt hdom i j)

/-- One-step count-mean recursion `M_{k+1} = \omega + B M_k + \mathcal{A} Y_k`. -/
def hawkesCountMeanStep {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (M : Fin m → ℝ) (Y : Fin m → ℕ) : Fin m → ℝ :=
  hawkesDrift μ β Δt + hawkesPersistence β Δt *ᵥ M +
    hawkesScaledExcitation A Δt *ᵥ fun j ↦ (Y j : ℝ)

theorem hawkesCountMeanStep_def {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (M : Fin m → ℝ) (Y : Fin m → ℕ) :
    hawkesCountMeanStep μ β A Δt M Y =
      hawkesDrift μ β Δt + hawkesPersistence β Δt *ᵥ M +
        hawkesScaledExcitation A Δt *ᵥ fun j ↦ (Y j : ℝ) := by
  rfl

@[simp]
theorem hawkesCountMeanStep_apply {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (M : Fin m → ℝ) (Y : Fin m → ℕ) (i : Fin m) :
    hawkesCountMeanStep μ β A Δt M Y i =
      μ i * β i * Δt ^ 2 + (1 - β i * Δt) * M i + Δt * ∑ j : Fin m, A i j * (Y j : ℝ) := by
  simp only [hawkesCountMeanStep, hawkesDrift_apply, hawkesPersistence_def,
    hawkesScaledExcitation_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Scaling equivalence `M_{k,i} = \lambda_{k,i} \Delta t` between the conditional-rate recursion
and the count-mean recursion. -/
theorem hawkesRateStep_mul_eq_hawkesCountMeanStep {m : ℕ} (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (lam : Fin m → ℝ) (Y : Fin m → ℕ) (i : Fin m) :
    hawkesRateStep μ β A Δt lam Y i * Δt =
      hawkesCountMeanStep μ β A Δt (fun j ↦ lam j * Δt) Y i := by
  rw [hawkesRateStep_apply, hawkesCountMeanStep_apply]
  have hsum :
      (∑ j : Fin m, A i j * (Y j : ℝ)) * Δt = Δt * ∑ j : Fin m, A i j * (Y j : ℝ) := mul_comm _ _
  linarith

/-- Nonnegativity and strict positivity invariance of `hawkesCountMeanStep`. -/
theorem hawkesCountMeanStep_pos {m : ℕ} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    {Δt : ℝ} (hΔt : 0 < Δt) (hdom : MemHawkesDomain μ β A Δt) {M : Fin m → ℝ}
    (hM : ∀ i, 0 ≤ M i) (Y : Fin m → ℕ) (i : Fin m) :
    hawkesDrift μ β Δt i ≤ hawkesCountMeanStep μ β A Δt M Y i ∧
      0 < hawkesCountMeanStep μ β A Δt M Y i := by
  have hω := hawkesDrift_pos hΔt hdom i
  have hle : hawkesDrift μ β Δt i ≤ hawkesCountMeanStep μ β A Δt M Y i := by
    rw [hawkesCountMeanStep_apply, hawkesDrift_apply]
    have h1 : 0 ≤ (1 - β i * Δt) * M i := mul_nonneg (hdom.one_sub_beta_mul_nonneg i) (hM i)
    have h2 : 0 ≤ Δt * ∑ j : Fin m, A i j * (Y j : ℝ) :=
      mul_nonneg hΔt.le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hdom.excitation_nonneg i j) (Nat.cast_nonneg _))
    linarith
  exact ⟨hle, lt_of_lt_of_le hω hle⟩

/-- Iterated count-mean trajectory driven by a count path `Y : ℕ → Fin m → ℕ`. -/
def hawkesCountMeanIter {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (M₀ : Fin m → ℝ) (Y : ℕ → Fin m → ℕ) : ℕ → Fin m → ℝ
  | 0 => M₀
  | k + 1 => hawkesCountMeanStep μ β A Δt (hawkesCountMeanIter μ β A Δt M₀ Y k) (Y k)

@[simp]
theorem hawkesCountMeanIter_zero {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (M₀ : Fin m → ℝ) (Y : ℕ → Fin m → ℕ) :
    hawkesCountMeanIter μ β A Δt M₀ Y 0 = M₀ := by
  rfl

@[simp]
theorem hawkesCountMeanIter_succ {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (M₀ : Fin m → ℝ) (Y : ℕ → Fin m → ℕ) (k : ℕ) :
    hawkesCountMeanIter μ β A Δt M₀ Y (k + 1) =
      hawkesCountMeanStep μ β A Δt (hawkesCountMeanIter μ β A Δt M₀ Y k) (Y k) := by
  rfl

/-- Direct contribution of `Y_{k,j}` to `M_{k+\ell+1,i}` carried by the intensity of node `i`:
the `(i, j)`-entry of `B^\ell \mathcal{A}` equals `(1 - \beta_i \Delta t)^\ell \Delta t A_{ij}`,
and unrolling `\ell + 1` steps expresses `M_{k+\ell+1}` explicitly with that coefficient. -/
theorem hawkesDirectLagCoeff_eq {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (ℓ : ℕ) (i j : Fin m) :
    ((hawkesPersistence β Δt ^ ℓ) * hawkesScaledExcitation A Δt) i j =
      (1 - β i * Δt) ^ ℓ * Δt * A i j := by
  rw [hawkesPersistence_def, Matrix.diagonal_pow, Matrix.diagonal_mul,
    hawkesScaledExcitation_apply, Pi.pow_apply]
  ring

theorem hawkesCountMeanIter_add_succ {m : ℕ} (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (M₀ : Fin m → ℝ) (Y : ℕ → Fin m → ℕ) (k ℓ : ℕ) (i : Fin m) :
    hawkesCountMeanIter μ β A Δt M₀ Y (k + ℓ + 1) i =
      (∑ q ∈ Finset.range (ℓ + 1), (1 - β i * Δt) ^ q * hawkesDrift μ β Δt i) +
        (1 - β i * Δt) ^ (ℓ + 1) * hawkesCountMeanIter μ β A Δt M₀ Y k i +
        ∑ q ∈ Finset.range (ℓ + 1), ∑ j : Fin m,
          ((1 - β i * Δt) ^ (ℓ - q) * Δt * A i j) * (Y (k + q) j : ℝ) := by
  induction ℓ with
  | zero =>
    simp [hawkesCountMeanStep_apply, hawkesDrift_apply, Finset.mul_sum, mul_assoc]
  | succ ℓ ih =>
    have hstep : k + (ℓ + 1) + 1 = (k + ℓ + 1) + 1 := by omega
    rw [hstep, hawkesCountMeanIter_succ, hawkesCountMeanStep_apply, ih]
    have hdr := Finset.sum_range_succ' (fun q ↦ (1 - β i * Δt) ^ q * hawkesDrift μ β Δt i) (ℓ + 1)
    have hex := Finset.sum_range_succ
      (fun q ↦ ∑ j : Fin m, ((1 - β i * Δt) ^ (ℓ + 1 - q) * Δt * A i j) * (Y (k + q) j : ℝ))
      (ℓ + 1)
    have hmul_sum :
        (1 - β i * Δt) *
            ∑ q ∈ Finset.range (ℓ + 1), ∑ j : Fin m,
              ((1 - β i * Δt) ^ (ℓ - q) * Δt * A i j) * (Y (k + q) j : ℝ) =
          ∑ q ∈ Finset.range (ℓ + 1), ∑ j : Fin m,
            ((1 - β i * Δt) ^ (ℓ + 1 - q) * Δt * A i j) * (Y (k + q) j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hqle : q ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hexp : ℓ + 1 - q = (ℓ - q) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hmul_drift :
        (1 - β i * Δt) *
            ∑ q ∈ Finset.range (ℓ + 1), (1 - β i * Δt) ^ q * hawkesDrift μ β Δt i =
          ∑ q ∈ Finset.range (ℓ + 1), (1 - β i * Δt) ^ (q + 1) * hawkesDrift μ β Δt i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pow_succ']
      ring
    have hlast :
        Δt * ∑ j : Fin m, A i j * (Y (k + (ℓ + 1)) j : ℝ) =
          ∑ j : Fin m, ((1 - β i * Δt) ^ (ℓ + 1 - (ℓ + 1)) * Δt * A i j) *
            (Y (k + (ℓ + 1)) j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_assoc]
    have hk_idx : k + ℓ + 1 = k + (ℓ + 1) := by omega
    rw [hk_idx]
    simp only [pow_zero, one_mul, hawkesDrift_apply] at hdr hmul_drift ⊢
    have hpow_iter :
        (1 - β i * Δt) * ((1 - β i * Δt) ^ (ℓ + 1) * hawkesCountMeanIter μ β A Δt M₀ Y k i) =
          (1 - β i * Δt) ^ (ℓ + 1 + 1) * hawkesCountMeanIter μ β A Δt M₀ Y k i := by
      rw [pow_succ']
      ring
    linarith

/-! ### Conditional negative-binomial law, log-likelihood, score, and Fisher information -/

/-- Canonical negative-binomial observation law `\mathrm{NB}(r, r / (r + M))` for conditional mean
`M ≥ 0` and dispersion `r > 0`, totalized to `Measure.dirac 0` outside `0 < r ∧ 0 ≤ M` so it
forms a Markov kernel everywhere. -/
noncomputable def nbObsMeasure (r M : ℝ) : Measure ℕ :=
  if 0 < r ∧ 0 ≤ M then
    TauCeti.Probability.negativeBinomialMeasure r (r / (r + M))
  else
    Measure.dirac 0

theorem nbObsMeasure_def (r M : ℝ) :
    nbObsMeasure r M =
      if 0 < r ∧ 0 ≤ M then
        TauCeti.Probability.negativeBinomialMeasure r (r / (r + M))
      else
        Measure.dirac 0 := by
  rfl

@[simp]
theorem nbObsMeasure_of_pos_of_nonneg {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    nbObsMeasure r M = TauCeti.Probability.negativeBinomialMeasure r (r / (r + M)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr, hM⟩ h

theorem nbObsMeasure_zero_mean {r : ℝ} (hr : 0 < r) :
    nbObsMeasure r 0 = Measure.dirac 0 := by
  rw [nbObsMeasure_of_pos_of_nonneg hr le_rfl, add_zero, div_self hr.ne',
    TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hr.le]

instance instIsProbabilityMeasureNbObsMeasure (r M : ℝ) :
    IsProbabilityMeasure (nbObsMeasure r M) := by
  rw [nbObsMeasure_def]
  split_ifs with h
  · rcases h with ⟨hr, hM⟩
    have hp : 0 < r / (r + M) := div_pos hr (by linarith)
    have hp1 : r / (r + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1
  · infer_instance

/-- Gamma--Poisson mixture representation: mixing `Poisson(M * ε)` against `ε ~ Gamma(r, r)`
(shape `r`, scale `1 / r`) produces `nbObsMeasure r M`. -/
theorem bind_gammaMeasure_poissonMeasure_eq_nbObsMeasure {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    (gammaMeasure r r).bind (fun ε ↦ poissonMeasure (Real.toNNReal M * Real.toNNReal ε)) =
      nbObsMeasure r M := by
  rw [nbObsMeasure_of_pos_of_nonneg hr hM,
    TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal hr hr (Real.toNNReal M),
    Real.coe_toNNReal M hM]

/-- Square-integrability of `y : ℕ ↦ (y : ℝ)` under `nbObsMeasure r M`. -/
theorem memLp_two_nbObsMeasure {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    MemLp (fun y : ℕ ↦ (y : ℝ)) 2 (nbObsMeasure r M) := by
  rw [nbObsMeasure_of_pos_of_nonneg hr hM]
  have hm : MemLp id 2
      (Measure.map Nat.cast (TauCeti.Probability.negativeBinomialMeasure r (r / (r + M)))) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mp hm

/-- Conditional mean `\mathbb{E}[Y \mid M, r] = M` of `nbObsMeasure r M`. -/
theorem integral_nbObsMeasure {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    ∫ y : ℕ, (y : ℝ) ∂nbObsMeasure r M = M := by
  rw [nbObsMeasure_of_pos_of_nonneg hr hM]
  have hp : 0 < r / (r + M) := div_pos hr (by linarith)
  have hp1 : r / (r + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hmap := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr.le hp hp1
  rw [integral_map (by fun_prop) (by fun_prop)] at hmap
  have hrm : r + M ≠ 0 := by linarith
  have halg : r * (1 - r / (r + M)) / (r / (r + M)) = M := by
    field_simp [hr.ne', hrm]
    ring
  exact hmap.trans halg

/-- Conditional variance `\mathrm{Var}(Y \mid M, r) = M + M^2 / r` of `nbObsMeasure r M`. -/
theorem variance_nbObsMeasure {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    variance (fun y : ℕ ↦ (y : ℝ)) (nbObsMeasure r M) = M + M ^ 2 / r := by
  rw [nbObsMeasure_of_pos_of_nonneg hr hM]
  have hp : 0 < r / (r + M) := div_pos hr (by linarith)
  have hp1 : r / (r + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hvar := TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr.le hp hp1
  rw [variance_map aemeasurable_id (by fun_prop), Function.id_comp] at hvar
  rw [hvar]
  have hrm : r + M ≠ 0 := by linarith
  field_simp [hr.ne', hrm]
  ring

/-- Conditional second moment `\mathbb{E}[Y^2 \mid M, r] = M + M^2 / r + M^2` of `nbObsMeasure`. -/
theorem integral_sq_nbObsMeasure {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    ∫ y : ℕ, (y : ℝ) ^ 2 ∂nbObsMeasure r M = M + M ^ 2 / r + M ^ 2 := by
  have hmem := memLp_two_nbObsMeasure hr hM
  have hv := variance_eq_sub hmem
  rw [variance_nbObsMeasure hr hM, integral_nbObsMeasure hr hM] at hv
  have hsq : ∫ y : ℕ, ((fun y : ℕ ↦ (y : ℝ)) ^ 2) y ∂nbObsMeasure r M =
      ∫ y : ℕ, (y : ℝ) ^ 2 ∂nbObsMeasure r M := rfl
  linarith

/-- Per-observation negative-binomial log-likelihood `\ell_{\mathrm{NB}}(M; y, r)`. -/
noncomputable def nbLogLikelihood (M : ℝ) (y : ℕ) (r : ℝ) : ℝ :=
  Real.log (Real.Gamma ((y : ℝ) + r)) - Real.log (Real.Gamma r) -
    Real.log (Real.Gamma ((y : ℝ) + 1)) + r * Real.log r +
    (y : ℝ) * Real.log M - ((y : ℝ) + r) * Real.log (r + M)

theorem nbLogLikelihood_def (M : ℝ) (y : ℕ) (r : ℝ) :
    nbLogLikelihood M y r =
      Real.log (Real.Gamma ((y : ℝ) + r)) - Real.log (Real.Gamma r) -
        Real.log (Real.Gamma ((y : ℝ) + 1)) + r * Real.log r +
        (y : ℝ) * Real.log M - ((y : ℝ) + r) * Real.log (r + M) := by
  rfl

/-- Exact agreement between `nbLogLikelihood` and the logarithm of the negative-binomial
probability mass `(nbObsMeasure r M).real {y}` for `0 < r` and `0 < M`. -/
theorem log_nbObsMeasure_real_singleton_eq_nbLogLikelihood {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (y : ℕ) :
    Real.log ((nbObsMeasure r M).real {y}) = nbLogLikelihood M y r := by
  have hrm : 0 < r + M := by linarith
  have hp : 0 < r / (r + M) := div_pos hr hrm
  have hp1 : r / (r + M) < 1 := (div_lt_one hrm).mpr (by linarith)
  have h1p : 1 - r / (r + M) = M / (r + M) := by
    field_simp [hrm.ne']
    ring
  rw [nbObsMeasure_of_pos_of_nonneg hr hM.le,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp hp1.le,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne', h1p]
  have hg1 : 0 < Real.Gamma ((y : ℝ) + r) := Real.Gamma_pos_of_pos (by positivity)
  have hgr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hfac : (0 : ℝ) < y.factorial := Nat.cast_pos.mpr (Nat.factorial_pos y)
  have hgfac : (y.factorial : ℝ) = Real.Gamma ((y : ℝ) + 1) := by
    exact_mod_cast (Real.Gamma_nat_eq_factorial y).symm
  have hpr : 0 < (r / (r + M)) ^ r := Real.rpow_pos_of_pos hp r
  have hmp : 0 < (M / (r + M)) ^ y := pow_pos (div_pos hM hrm) y
  change Real.log (Real.Gamma (↑y + r) / (↑y.factorial * Real.Gamma r) * (r / (r + M)) ^ r *
      (M / (r + M)) ^ y) = nbLogLikelihood M y r
  rw [Real.log_mul (mul_pos (div_pos hg1 (mul_pos hfac hgr)) hpr).ne' hmp.ne',
    Real.log_mul (div_pos hg1 (mul_pos hfac hgr)).ne' hpr.ne',
    Real.log_div hg1.ne' (mul_pos hfac hgr).ne',
    Real.log_mul hfac.ne' hgr.ne',
    Real.log_rpow hp, Real.log_pow,
    Real.log_div hr.ne' hrm.ne', Real.log_div hM.ne' hrm.ne', hgfac, nbLogLikelihood_def]
  ring

/-- Negative-binomial score `\partial \ell_{\mathrm{NB}} / \partial M = r(y - M) / (M(r + M))`. -/
noncomputable def nbScore (M : ℝ) (y : ℕ) (r : ℝ) : ℝ :=
  r * ((y : ℝ) - M) / (M * (r + M))

theorem nbScore_def (M : ℝ) (y : ℕ) (r : ℝ) :
    nbScore M y r = r * ((y : ℝ) - M) / (M * (r + M)) := by
  rfl

@[simp]
theorem nbScore_apply (M : ℝ) (y : ℕ) (r : ℝ) :
    nbScore M y r = r * ((y : ℝ) - M) / (M * (r + M)) := by
  rfl

/-- Poisson score `(y - M) / M` with respect to the conditional mean `M`. -/
noncomputable def poissonScore (M : ℝ) (y : ℕ) : ℝ :=
  ((y : ℝ) - M) / M

theorem poissonScore_def (M : ℝ) (y : ℕ) :
    poissonScore M y = ((y : ℝ) - M) / M := by
  rfl

/-- Poisson Fisher information `1 / M` with respect to the conditional mean `M`. -/
noncomputable def poissonFisherInfo (M : ℝ) : ℝ :=
  1 / M

theorem poissonFisherInfo_def (M : ℝ) :
    poissonFisherInfo M = 1 / M := by
  rfl

/-- Negative-binomial Fisher information `\mathcal{I}_{\mathrm{NB}}(M) = r / (M(r + M))`. -/
noncomputable def nbFisherInfo (M r : ℝ) : ℝ :=
  r / (M * (r + M))

theorem nbFisherInfo_def (M r : ℝ) : nbFisherInfo M r = r / (M * (r + M)) := by
  rfl

@[simp]
theorem nbFisherInfo_apply (M r : ℝ) : nbFisherInfo M r = r / (M * (r + M)) := by
  rfl

/-- Exact differentiation of `\ell_{\mathrm{NB}}(M; y, r)` with respect to `M > 0`, and
factorization as `(r / (r + M))` times the Poisson score. -/
theorem hasDerivAt_nbLogLikelihood {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (y : ℕ) :
    HasDerivAt (fun m ↦ nbLogLikelihood m y r) (nbScore M y r) M := by
  have hrm : 0 < r + M := by linarith
  have hd1 : HasDerivAt (fun m : ℝ ↦ (y : ℝ) * Real.log m) ((y : ℝ) * (1 / M)) M := by
    simpa [one_div] using (Real.hasDerivAt_log hM.ne').const_mul (y : ℝ)
  have hd2 : HasDerivAt (fun m : ℝ ↦ ((y : ℝ) + r) * Real.log (r + m))
      (((y : ℝ) + r) * (1 / (r + M))) M := by
    have hlin : HasDerivAt (fun m : ℝ ↦ r + m) 1 M := by
      simpa using (hasDerivAt_id M).const_add r
    simpa [one_div] using (hlin.log hrm.ne').const_mul ((y : ℝ) + r)
  have hconst : HasDerivAt
      (fun _ : ℝ ↦ Real.log (Real.Gamma ((y : ℝ) + r)) - Real.log (Real.Gamma r) -
        Real.log (Real.Gamma ((y : ℝ) + 1)) + r * Real.log r) 0 M :=
    hasDerivAt_const M _
  have htot := (hconst.add hd1).sub hd2
  refine htot.congr_deriv ?_
  rw [nbScore_apply]
  field_simp [hM.ne', hrm.ne']
  ring

theorem nbScore_eq_infoRatio_mul_poissonScore {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (y : ℕ) :
    nbScore M y r = (r / (r + M)) * poissonScore M y := by
  have hrm : 0 < r + M := by linarith
  rw [nbScore_apply, poissonScore]
  field_simp [hM.ne', hrm.ne']

/-- Exact Fisher information identity: under `Y ~ \mathrm{NB}(r, r / (r + M))`, both the expected
squared score and the negative expected second derivative of `\ell_{\mathrm{NB}}` equal
`nbFisherInfo M r = (r / (r + M)) * poissonFisherInfo M`. -/
theorem expected_sq_nbScore_eq_nbFisherInfo {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (∫ y : ℕ, (nbScore M y r) ^ 2 ∂nbObsMeasure r M) = nbFisherInfo M r ∧
      nbFisherInfo M r = (r / (r + M)) * poissonFisherInfo M := by
  have hrm : 0 < r + M := by linarith
  refine ⟨?_, ?_⟩
  · have hrew : (fun y : ℕ ↦ (nbScore M y r) ^ 2) =
        fun y : ℕ ↦ (r / (M * (r + M))) ^ 2 * ((y : ℝ) - M) ^ 2 := by
      funext y; rw [nbScore_apply]; ring
    rw [hrew, integral_const_mul]
    have hmean := integral_nbObsMeasure hr hM.le
    have hvar := variance_nbObsMeasure hr hM.le
    have hmem := memLp_two_nbObsMeasure hr hM.le
    have hvdef : variance (fun y : ℕ ↦ (y : ℝ)) (nbObsMeasure r M) =
        ∫ y : ℕ, ((y : ℝ) - M) ^ 2 ∂nbObsMeasure r M := by
      rw [variance_eq_integral hmem.aemeasurable, hmean]
    rw [← hvdef, hvar, nbFisherInfo_apply]
    field_simp [hM.ne', hr.ne', hrm.ne']
  · rw [nbFisherInfo_apply, poissonFisherInfo]
    field_simp [hM.ne', hrm.ne']

theorem expected_neg_deriv_nbScore_eq_nbFisherInfo {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (∫ y : ℕ, -deriv (fun m ↦ nbScore m y r) M ∂nbObsMeasure r M) = nbFisherInfo M r := by
  have hrm : 0 < r + M := by linarith
  have hder : ∀ y : ℕ,
      -deriv (fun m ↦ nbScore m y r) M =
        (y : ℝ) / M ^ 2 - ((y : ℝ) + r) / (r + M) ^ 2 := by
    intro y
    have hquot : ∀ᶠ m in nhds M,
        nbScore m y r = (y : ℝ) / m - ((y : ℝ) + r) / (r + m) := by
      have hopen : IsOpen {m : ℝ | 0 < m ∧ 0 < r + m} :=
        isOpen_lt continuous_const continuous_id |>.inter
          (isOpen_lt continuous_const (continuous_const.add continuous_id))
      filter_upwards [hopen.mem_nhds ⟨hM, hrm⟩] with m hm
      rw [nbScore_apply]
      field_simp [hm.1.ne', hm.2.ne']
      ring
    have hd1 : HasDerivAt (fun m : ℝ ↦ (y : ℝ) / m) (-(y : ℝ) / M ^ 2) M := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hM.ne').const_mul (y : ℝ)
    have hlin : HasDerivAt (fun m : ℝ ↦ r + m) 1 M := by
      simpa using (hasDerivAt_id M).const_add r
    have hinv : HasDerivAt (fun m : ℝ ↦ (r + m)⁻¹) (-1 / (r + M) ^ 2) M :=
      hlin.inv hrm.ne'
    have hd2 : HasDerivAt (fun m : ℝ ↦ ((y : ℝ) + r) / (r + m))
        (((y : ℝ) + r) * (-1 / (r + M) ^ 2)) M := by
      simpa [div_eq_mul_inv] using hinv.const_mul ((y : ℝ) + r)
    have hsub := hd1.sub hd2
    have hfn : (fun m : ℝ ↦ (y : ℝ) / m - ((y : ℝ) + r) / (r + m)) =
        (fun m : ℝ ↦ (y : ℝ) / m) - (fun m : ℝ ↦ ((y : ℝ) + r) / (r + m)) := rfl
    rw [Filter.EventuallyEq.deriv_eq hquot, hfn, hsub.deriv]
    ring
  simp_rw [hder]
  have hint : Integrable (fun y : ℕ ↦ (y : ℝ)) (nbObsMeasure r M) :=
    (memLp_two_nbObsMeasure hr hM.le).integrable one_le_two
  have hint1 : Integrable (fun y : ℕ ↦ (y : ℝ) / M ^ 2) (nbObsMeasure r M) :=
    hint.div_const (M ^ 2)
  have hint2 : Integrable (fun y : ℕ ↦ ((y : ℝ) + r) / (r + M) ^ 2) (nbObsMeasure r M) :=
    (hint.add (integrable_const r)).div_const ((r + M) ^ 2)
  rw [integral_sub hint1 hint2, integral_div, integral_div,
    integral_add hint (integrable_const r), integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_nbObsMeasure hr hM.le, nbFisherInfo_apply]
  field_simp [hM.ne', hrm.ne']
  ring

end Papers.arxiv_2610_22742
