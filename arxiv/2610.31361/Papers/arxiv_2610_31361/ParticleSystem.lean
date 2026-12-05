module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_31361.Conditioning

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Step Feynman–Kac Resampling Invariance and Scheduled SMC Particle Consistency

This module formalizes under standard Lean axioms the multi-step discrete Feynman–Kac flow,
resampling-schedule invariance, the $N$-step $K$-particle Sequential Monte Carlo (SMC) Markov
chain with arbitrary multinomial intermediate resampling schedules, quantitative $O(1/K)$
mean-squared error bounds, convergence in probability as $K \to \infty$ with or without
intermediate resampling, and a length-2 peptide unmasking non-vacuity synthesis for
`arXiv:2610.31361`.

## Main declarations

- `IsMarkovKernel`, `markovChainDist`, `isProbDist_markovChainDist`, `fkPropagate`, `fkTwistedOp`,
  `normalizeMass`, `fkScheduledFlow`, `fkScheduledFlow_false_eq`,
  `normalizeMass_fkScheduledFlow_eq_temperedMass`,
  `normalizeMass_fkScheduledFlow_last_eq_temperedMass`: multi-step discrete Markov proposals,
  twisted Feynman–Kac propagation, and exact invariance of the normalized flow
  $\eta_k = \mu_k^\beta$ across every intermediate resampling schedule `resample : Fin N → Bool`.
- `SMCConfig`, `smcConfigWeight`, `smcConfigWeight_mul_incremental`, `smcConfigWeight_reset_eq_one`,
  `smcConfigEstimator`, `smcConfigEstimator_eq_smcWeightedEstimator`, `smcPropagatePMF`,
  `smcResampleAncestorsPMF`, `smcStepPMF`, `smcRunPMF`: $N$-step $K$-particle SMC configuration
  space tracking current states and weight anchors, exact agreement with trajectory-level
  `smcWeightedEstimator` when unresampled, and the `PMF` law of product proposal propagation with
  scheduled multinomial resampling.
- `prod_sum_mean_eq`, `prod_sum_centered_sq_eq`, `prod_sum_centered_sq_le`,
  `exists_smcRunPMF_mse_le`, `tendsto_smcSchedule_mse_zero`, `tendstoInMeasure_smcSchedule`:
  product-measure conditional $L^2$ orthogonality, uniform $O(1/K)$ mean-squared error across every
  resampling schedule, Bochner-integral MSE convergence to $0$, and convergence in probability
  (`MeasureTheory.TendstoInMeasure`) to $\int f\,\mathrm{d}\mu_1^\beta$ as $K \to \infty$ with or
  without intermediate resampling.
- `uniformUnmaskKernel`, `isMarkovKernel_uniformUnmaskKernel`, `peptideSequentialKernels`,
  `peptide_smc_resampled_consistency`: concrete non-vacuity witness on `PeptideSeq AminoAcid 2`
  ($441$ states) with sequential unmasking proposals, `chargeWindowObjective 2`, and active
  intermediate resampling `![true, false]`.

## Source correspondence

Source file: `arxivmain.tex` (`arXiv:2610.31361v1`):

- Section `\label{sec:conditioning}`, Theorem `\label{thm:cond}`(c), equation
  `\label{eq:incr-weight}`, Remark `\label{rem:cond-scope}`, and Appendix `\label{app:cond}`:
  `IsMarkovKernel`, `markovChainDist`, `fkPropagate`, `normalizeMass`, `fkScheduledFlow`,
  `fkScheduledFlow_false_eq`, `normalizeMass_fkScheduledFlow_eq_temperedMass`, `SMCConfig`,
  `smcConfigWeight`, `smcConfigEstimator`, `smcConfigEstimator_eq_smcWeightedEstimator`,
  `smcPropagatePMF`, `smcResampleAncestorsPMF`, `smcStepPMF`, `smcRunPMF`,
  `exists_smcRunPMF_mse_le`, `tendsto_smcSchedule_mse_zero`, `tendstoInMeasure_smcSchedule`,
  `peptide_smc_resampled_consistency`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_31361

/-! ### 1. Multi-Step Discrete Feynman–Kac Flow and Resampling Schedule Invariance -/

/-- A transition matrix `Mstep : X → X → ℝ` on a finite state space `X` is a Markov kernel if all
entries are nonnegative and every row sums to `1`. -/
def IsMarkovKernel {X : Type*} [Fintype X] (Mstep : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ Mstep x y) ∧ (∀ x, ∑ y : X, Mstep x y = 1)

theorem isMarkovKernel_def {X : Type*} [Fintype X] (Mstep : X → X → ℝ) :
    IsMarkovKernel Mstep = ((∀ x y, 0 ≤ Mstep x y) ∧ (∀ x, ∑ y : X, Mstep x y = 1)) := by rfl

@[simp, grind =]
theorem isMarkovKernel_iff {X : Type*} [Fintype X] {Mstep : X → X → ℝ} :
    IsMarkovKernel Mstep ↔ (∀ x y, 0 ≤ Mstep x y) ∧ (∀ x, ∑ y : X, Mstep x y = 1) := Iff.rfl

theorem IsMarkovKernel.nonneg {X : Type*} [Fintype X] {Mstep : X → X → ℝ}
    (hM : IsMarkovKernel Mstep) (x y : X) : 0 ≤ Mstep x y := hM.1 x y

theorem IsMarkovKernel.sum_eq_one {X : Type*} [Fintype X] {Mstep : X → X → ℝ}
    (hM : IsMarkovKernel Mstep) (x : X) : ∑ y : X, Mstep x y = 1 := hM.2 x

theorem IsMarkovKernel.isProbDist_row {X : Type*} [Fintype X] {Mstep : X → X → ℝ}
    (hM : IsMarkovKernel Mstep) (x : X) : IsProbDist (Mstep x) := ⟨hM.1 x, hM.2 x⟩

/-- Marginal state distributions `μ_0, …, μ_N` of an `N`-step time-inhomogeneous Markov chain on
`X` started from `x₀` under step kernels `M : Fin N → X → X → ℝ`. -/
def markovChainDist {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {N : ℕ}
    (M : Fin N → X → X → ℝ) : Fin (N + 1) → X → ℝ :=
  Fin.induction (fun x ↦ if x = x₀ then 1 else 0) (fun k prev y ↦ ∑ x : X, prev x * M k x y)

theorem markovChainDist_def {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {N : ℕ}
    (M : Fin N → X → X → ℝ) :
    markovChainDist x₀ M =
      Fin.induction (fun x ↦ if x = x₀ then 1 else 0)
        (fun k prev y ↦ ∑ x : X, prev x * M k x y) := by rfl

@[simp, grind =]
theorem markovChainDist_zero {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {N : ℕ}
    (M : Fin N → X → X → ℝ) (x : X) :
    markovChainDist x₀ M 0 x = if x = x₀ then 1 else 0 := by simp [markovChainDist]

@[simp, grind =]
theorem markovChainDist_succ {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {N : ℕ}
    (M : Fin N → X → X → ℝ) (k : Fin N) (y : X) :
    markovChainDist x₀ M k.succ y = ∑ x : X, markovChainDist x₀ M k.castSucc x * M k x y := by
  simp [markovChainDist]

/-- Every marginal `markovChainDist x₀ M k` of a Markov chain with valid transition kernels is a
probability distribution on `X`. -/
theorem isProbDist_markovChainDist {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {N : ℕ}
    {M : Fin N → X → X → ℝ} (hM : ∀ k, IsMarkovKernel (M k)) (k : Fin (N + 1)) :
    IsProbDist (markovChainDist x₀ M k) := by
  induction k using Fin.induction with
  | zero => simpa [markovChainDist_zero] using isProbDist_ite_eq x₀
  | succ k ih =>
    refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih.1 x) ((hM k).1 x y), ?_⟩
    simp only [markovChainDist_succ]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hM k).2, mul_one]; exact ih.2

/-- Strict positivity of the incremental Feynman–Kac weight `smcIncrementalWeight`. -/
theorem smcIncrementalWeight_pos {X : Type*} (β : ℝ) (Φ : X → ℝ) (xPrev xCurr : X) :
    0 < smcIncrementalWeight β Φ xPrev xCurr := by
  rw [smcIncrementalWeight_def]; exact Real.exp_pos _

/-- Unnormalized one-step Feynman–Kac forward propagation operator
`(fkPropagate β Φ Mstep μ)(y) = ∑_x μ(x) Mstep(x, y) exp(β (Φ(y) - Φ(x)))`. -/
def fkPropagate {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ)
    (μ : X → ℝ) (y : X) : ℝ :=
  ∑ x : X, μ x * Mstep x y * smcIncrementalWeight β Φ x y

theorem fkPropagate_def {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ) :
    fkPropagate β Φ Mstep = fun μ y ↦ ∑ x : X, μ x * Mstep x y * smcIncrementalWeight β Φ x y := by
  rfl

@[grind =]
theorem fkPropagate_apply {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ)
    (μ : X → ℝ) (y : X) :
    fkPropagate β Φ Mstep μ y = ∑ x : X, μ x * Mstep x y * smcIncrementalWeight β Φ x y := by rfl

/-- Adjoint one-step twisted Markov operator
`(fkTwistedOp β Φ Mstep h)(x) = ∑_y Mstep(x, y) exp(β (Φ(y) - Φ(x))) h(y)`. -/
def fkTwistedOp {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ)
    (h : X → ℝ) (x : X) : ℝ :=
  ∑ y : X, Mstep x y * smcIncrementalWeight β Φ x y * h y

theorem fkTwistedOp_def {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ) :
    fkTwistedOp β Φ Mstep = fun h x ↦ ∑ y : X, Mstep x y * smcIncrementalWeight β Φ x y * h y := by
  rfl

@[grind =]
theorem fkTwistedOp_apply {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ)
    (h : X → ℝ) (x : X) :
    fkTwistedOp β Φ Mstep h x = ∑ y : X, Mstep x y * smcIncrementalWeight β Φ x y * h y := by rfl

/-- Duality pairing between `fkPropagate` on mass vectors and `fkTwistedOp` on test functions. -/
theorem sum_fkPropagate_mul_eq_sum_fkTwistedOp {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ)
    (Mstep : X → X → ℝ) (μ h : X → ℝ) :
    (∑ y : X, fkPropagate β Φ Mstep μ y * h y) = ∑ x : X, μ x * fkTwistedOp β Φ Mstep h x := by
  simp only [fkPropagate_apply, fkTwistedOp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mass normalization operator `normalizeMass μ y = μ(y) / ∑_z μ(z)` on a finite state space. -/
def normalizeMass {X : Type*} [Fintype X] (μ : X → ℝ) (y : X) : ℝ :=
  μ y / ∑ z : X, μ z

theorem normalizeMass_def {X : Type*} [Fintype X] :
    normalizeMass = fun (μ : X → ℝ) y ↦ μ y / ∑ z : X, μ z := by rfl

@[grind =]
theorem normalizeMass_apply {X : Type*} [Fintype X] (μ : X → ℝ) (y : X) :
    normalizeMass μ y = μ y / ∑ z : X, μ z := by rfl

theorem normalizeMass_smul_of_ne_zero {X : Type*} [Fintype X] {c : ℝ} (hc : c ≠ 0) (μ : X → ℝ) :
    normalizeMass (fun x ↦ c * μ x) = normalizeMass μ := by
  ext y; simp only [normalizeMass_apply, ← Finset.mul_sum]
  exact mul_div_mul_left (μ y) (∑ z : X, μ z) hc

/-- Scheduled `N`-step discrete Feynman–Kac flow started at `x₀`: at step `k`, the mass vector is
propagated by `fkPropagate β Φ (M k)` and normalized via `normalizeMass` whenever
`resample k = true`, or left unnormalized when `resample k = false`. -/
def fkScheduledFlow {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    (M : Fin N → X → X → ℝ) (resample : Fin N → Bool) : Fin (N + 1) → X → ℝ :=
  Fin.induction (fun x ↦ if x = x₀ then 1 else 0)
    (fun k prev ↦
      let next := fkPropagate β Φ (M k) prev
      if resample k then normalizeMass next else next)

theorem fkScheduledFlow_def {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (β : ℝ) (Φ : X → ℝ)
    {N : ℕ} (M : Fin N → X → X → ℝ) (resample : Fin N → Bool) :
    fkScheduledFlow x₀ β Φ M resample =
      Fin.induction (fun x ↦ if x = x₀ then 1 else 0)
        (fun k prev ↦
          let next := fkPropagate β Φ (M k) prev
          if resample k then normalizeMass next else next) := by rfl

@[simp, grind =]
theorem fkScheduledFlow_zero {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (β : ℝ) (Φ : X → ℝ)
    {N : ℕ} (M : Fin N → X → X → ℝ) (resample : Fin N → Bool) (x : X) :
    fkScheduledFlow x₀ β Φ M resample 0 x = if x = x₀ then 1 else 0 := by simp [fkScheduledFlow]

@[simp, grind =]
theorem fkScheduledFlow_succ {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (β : ℝ) (Φ : X → ℝ)
    {N : ℕ} (M : Fin N → X → X → ℝ) (resample : Fin N → Bool) (k : Fin N) :
    fkScheduledFlow x₀ β Φ M resample k.succ =
      let next := fkPropagate β Φ (M k) (fkScheduledFlow x₀ β Φ M resample k.castSucc)
      if resample k then normalizeMass next else next := by simp [fkScheduledFlow]

private theorem fkPropagate_boltzmann_smul {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ)
    (Mstep : X → X → ℝ) (c : ℝ) (p : X → ℝ) (y : X) :
    fkPropagate β Φ Mstep (fun x ↦ c * (p x * Real.exp (β * Φ x))) y =
      c * ((∑ x : X, p x * Mstep x y) * Real.exp (β * Φ y)) := by
  rw [fkPropagate_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smcIncrementalWeight_def]
  have hexp : Real.exp (β * Φ x) * Real.exp (β * (Φ y - Φ x)) = Real.exp (β * Φ y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    c * (p x * Real.exp (β * Φ x)) * Mstep x y * Real.exp (β * (Φ y - Φ x)) =
        c * (p x * Mstep x y * (Real.exp (β * Φ x) * Real.exp (β * (Φ y - Φ x)))) := by ring
    _ = c * (p x * Mstep x y * Real.exp (β * Φ y)) := by rw [hexp]

/-- Closed form of the unresampled Feynman–Kac flow (`resample = fun _ ↦ false`): incremental
potentials telescope across the `k` Markov transitions to `markovChainDist x₀ M k y *
exp(β (Φ(y) - Φ(x₀)))`. -/
theorem fkScheduledFlow_false_eq {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} (M : Fin N → X → X → ℝ) (k : Fin (N + 1)) (y : X) :
    fkScheduledFlow x₀ β Φ M (fun _ ↦ false) k y =
      markovChainDist x₀ M k y * Real.exp (β * (Φ y - Φ x₀)) := by
  induction k using Fin.induction generalizing y with
  | zero => by_cases hy : y = x₀ <;> simp [hy]
  | succ k ih =>
    simp only [fkScheduledFlow_succ, Bool.false_eq_true, ↓reduceIte, fkPropagate_apply,
      markovChainDist_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih x, smcIncrementalWeight_def]
    have hexp :
        Real.exp (β * (Φ x - Φ x₀)) * Real.exp (β * (Φ y - Φ x)) =
          Real.exp (β * (Φ y - Φ x₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      markovChainDist x₀ M k.castSucc x * Real.exp (β * (Φ x - Φ x₀)) * M k x y *
          Real.exp (β * (Φ y - Φ x)) =
        markovChainDist x₀ M k.castSucc x * M k x y *
          (Real.exp (β * (Φ x - Φ x₀)) * Real.exp (β * (Φ y - Φ x))) := by ring
      _ = markovChainDist x₀ M k.castSucc x * M k x y * Real.exp (β * (Φ y - Φ x₀)) := by rw [hexp]

private theorem exists_pos_smul_fkScheduledFlow {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} {M : Fin N → X → X → ℝ}
    (hM : ∀ k, IsMarkovKernel (M k)) (resample : Fin N → Bool) (k : Fin (N + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : X,
      fkScheduledFlow x₀ β Φ M resample k y =
        c * (markovChainDist x₀ M k y * Real.exp (β * Φ y)) := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨Real.exp (- (β * Φ x₀)), Real.exp_pos _, fun y ↦ ?_⟩
    simp only [fkScheduledFlow_zero, markovChainDist_zero]
    by_cases hy : y = x₀
    · subst hy; simp [← Real.exp_add]
    · simp [hy]
  | succ k ih =>
    obtain ⟨c, hc_pos, hc_eq⟩ := ih
    have hnext (y : X) :
        fkPropagate β Φ (M k) (fkScheduledFlow x₀ β Φ M resample k.castSucc) y =
          c * (markovChainDist x₀ M k.succ y * Real.exp (β * Φ y)) := by
      rw [funext hc_eq, fkPropagate_boltzmann_smul, markovChainDist_succ]
    have hZ_pos : 0 < temperedPartition (markovChainDist x₀ M k.succ) β Φ :=
      temperedPartition_pos (isProbDist_markovChainDist x₀ hM k.succ) β Φ
    simp only [fkScheduledFlow_succ]
    by_cases hr : resample k
    · refine ⟨(temperedPartition (markovChainDist x₀ M k.succ) β Φ)⁻¹, inv_pos.2 hZ_pos, fun y ↦ ?_⟩
      simp only [hr, ↓reduceIte, normalizeMass_apply, hnext, ← Finset.mul_sum,
        ← temperedPartition_def]
      rw [mul_div_mul_left _ _ hc_pos.ne', div_eq_inv_mul]
    · exact ⟨c, hc_pos, fun y ↦ by simp only [hr, Bool.false_eq_true, ↓reduceIte]; exact hnext y⟩

/-- Resampling-schedule invariance of the discrete Feynman–Kac flow: for every Markov kernel
sequence `M`, every resampling schedule `resample : Fin N → Bool`, and every step `k`, the
partition sum of `fkScheduledFlow` is strictly positive and its normalized distribution coincides
with `temperedMass (markovChainDist x₀ M k) β Φ`. -/
theorem normalizeMass_fkScheduledFlow_eq_temperedMass {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} {M : Fin N → X → X → ℝ}
    (hM : ∀ k, IsMarkovKernel (M k)) (resample : Fin N → Bool) (k : Fin (N + 1)) :
    0 < (∑ z : X, fkScheduledFlow x₀ β Φ M resample k z) ∧
      normalizeMass (fkScheduledFlow x₀ β Φ M resample k) =
        temperedMass (markovChainDist x₀ M k) β Φ := by
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_smul_fkScheduledFlow x₀ β Φ hM resample k
  have hZ_pos : 0 < temperedPartition (markovChainDist x₀ M k) β Φ :=
    temperedPartition_pos (isProbDist_markovChainDist x₀ hM k) β Φ
  refine ⟨?_, ?_⟩
  · simp only [hc_eq, ← Finset.mul_sum, ← temperedPartition_def]
    exact mul_pos hc_pos hZ_pos
  · rw [funext hc_eq, normalizeMass_smul_of_ne_zero hc_pos.ne']
    ext y; rw [normalizeMass_apply, temperedMass_def, temperedPartition_def]

/-- Terminal Feynman–Kac schedule invariance: at `k = Fin.last N`, the normalized Feynman–Kac
distribution equals `temperedMass (markovChainDist x₀ M (Fin.last N)) β Φ` regardless of which
intermediate steps were resampled. -/
theorem normalizeMass_fkScheduledFlow_last_eq_temperedMass {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} {M : Fin N → X → X → ℝ}
    (hM : ∀ k, IsMarkovKernel (M k)) (resample : Fin N → Bool) :
    normalizeMass (fkScheduledFlow x₀ β Φ M resample (Fin.last N)) =
      temperedMass (markovChainDist x₀ M (Fin.last N)) β Φ :=
  (normalizeMass_fkScheduledFlow_eq_temperedMass x₀ β Φ hM resample (Fin.last N)).2

/-- Immediately after an active resampling step (`resample k = true`), `fkScheduledFlow` is already
normalized and equals `temperedMass (markovChainDist x₀ M k.succ) β Φ` on the nose. -/
theorem fkScheduledFlow_succ_eq_temperedMass_of_resample {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} {M : Fin N → X → X → ℝ}
    (hM : ∀ k, IsMarkovKernel (M k)) {resample : Fin N → Bool} {k : Fin N}
    (hr : resample k = true) :
    fkScheduledFlow x₀ β Φ M resample k.succ =
      temperedMass (markovChainDist x₀ M k.succ) β Φ := by
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_smul_fkScheduledFlow x₀ β Φ hM resample k.castSucc
  have hprop : fkPropagate β Φ (M k) (fkScheduledFlow x₀ β Φ M resample k.castSucc) =
      fun y ↦ c * (markovChainDist x₀ M k.succ y * Real.exp (β * Φ y)) := by
    ext y; rw [funext hc_eq, fkPropagate_boltzmann_smul, markovChainDist_succ]
  rw [fkScheduledFlow_succ, hr]
  simp only [↓reduceIte, hprop, normalizeMass_smul_of_ne_zero hc_pos.ne']
  ext y; rw [normalizeMass_apply, temperedMass_def, temperedPartition_def]

/-- One-step Feynman–Kac update identity for the normalized tempered marginals: normalizing
`fkPropagate β Φ (M k) (temperedMass (markovChainDist x₀ M k.castSucc) β Φ)` recovers
`temperedMass (markovChainDist x₀ M k.succ) β Φ`, with strictly positive denominator. -/
theorem normalizeMass_fkPropagate_temperedMass_eq {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} {M : Fin N → X → X → ℝ}
    (hM : ∀ k, IsMarkovKernel (M k)) (k : Fin N) :
    let η := temperedMass (markovChainDist x₀ M k.castSucc) β Φ
    0 < (∑ y : X, fkPropagate β Φ (M k) η y) ∧
      normalizeMass (fkPropagate β Φ (M k) η) =
        temperedMass (markovChainDist x₀ M k.succ) β Φ := by
  intro η
  have hZ_k : 0 < temperedPartition (markovChainDist x₀ M k.castSucc) β Φ :=
    temperedPartition_pos (isProbDist_markovChainDist x₀ hM k.castSucc) β Φ
  have hZ_succ : 0 < temperedPartition (markovChainDist x₀ M k.succ) β Φ :=
    temperedPartition_pos (isProbDist_markovChainDist x₀ hM k.succ) β Φ
  have hη : η = fun x ↦ (temperedPartition (markovChainDist x₀ M k.castSucc) β Φ)⁻¹ *
      (markovChainDist x₀ M k.castSucc x * Real.exp (β * Φ x)) := by
    ext x; dsimp only [η]; rw [temperedMass_def, div_eq_inv_mul]
  have hprop : fkPropagate β Φ (M k) η =
      fun y ↦ (temperedPartition (markovChainDist x₀ M k.castSucc) β Φ)⁻¹ *
        (markovChainDist x₀ M k.succ y * Real.exp (β * Φ y)) := by
    ext y; rw [hη, fkPropagate_boltzmann_smul, markovChainDist_succ]
  refine ⟨?_, ?_⟩
  · rw [hprop, ← Finset.mul_sum, ← temperedPartition_def]
    exact mul_pos (inv_pos.2 hZ_k) hZ_succ
  · rw [hprop, normalizeMass_smul_of_ne_zero (inv_ne_zero hZ_k.ne')]
    ext y; rw [normalizeMass_apply, temperedMass_def, temperedPartition_def]

/-! ### 2. $N$-Step $K$-Particle SMC System with Arbitrary Multinomial Resampling Schedule -/

/-- Configuration space `(Fin K → X) × (Fin K → X)` of a `K`-particle Sequential Monte Carlo
system: `cfg.1` stores the current particle states and `cfg.2` stores each particle's reference
anchor state since the most recent resampling step (or `x₀` prior to any resampling). -/
abbrev SMCConfig (X : Type*) (K : ℕ) : Type _ := (Fin K → X) × (Fin K → X)

/-- Unnormalized weight `exp(β (Φ(x_j) - Φ(anchor_j)))` of particle `j` in an SMC configuration. -/
def smcConfigWeight {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (cfg : SMCConfig X K) (j : Fin K) : ℝ :=
  smcIncrementalWeight β Φ (cfg.2 j) (cfg.1 j)

theorem smcConfigWeight_def {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ} (cfg : SMCConfig X K) :
    smcConfigWeight β Φ cfg = fun j ↦ smcIncrementalWeight β Φ (cfg.2 j) (cfg.1 j) := by rfl

@[grind =]
theorem smcConfigWeight_apply {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (cfg : SMCConfig X K) (j : Fin K) :
    smcConfigWeight β Φ cfg j = smcIncrementalWeight β Φ (cfg.2 j) (cfg.1 j) := by rfl

theorem smcConfigWeight_pos {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (cfg : SMCConfig X K) (j : Fin K) : 0 < smcConfigWeight β Φ cfg j :=
  smcIncrementalWeight_pos β Φ (cfg.2 j) (cfg.1 j)

theorem sum_smcConfigWeight_pos {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ} [NeZero K]
    (cfg : SMCConfig X K) : 0 < ∑ m : Fin K, smcConfigWeight β Φ cfg m :=
  Finset.sum_pos (fun m _ ↦ smcConfigWeight_pos β Φ cfg m) ⟨0, Finset.mem_univ 0⟩

/-- Telescoping step identity for anchored SMC weights: multiplying the current anchored weight
`smcConfigWeight β Φ cfg j` by the one-step incremental weight `smcIncrementalWeight β Φ (cfg.1 j)
xNext` yields `smcIncrementalWeight β Φ (cfg.2 j) xNext`. -/
theorem smcConfigWeight_mul_incremental {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (cfg : SMCConfig X K) (j : Fin K) (xNext : X) :
    smcConfigWeight β Φ cfg j * smcIncrementalWeight β Φ (cfg.1 j) xNext =
      smcIncrementalWeight β Φ (cfg.2 j) xNext := by
  simp only [smcConfigWeight_apply, smcIncrementalWeight_def, ← Real.exp_add]
  congr 1; ring

/-- Post-resampling weight reset identity: setting anchors equal to the resampled states `(xRes,
xRes)` resets every particle's unnormalized weight to `1`. -/
@[simp, grind =]
theorem smcConfigWeight_reset_eq_one {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (xRes : Fin K → X) (j : Fin K) :
    smcConfigWeight β Φ (xRes, xRes) j = 1 := by
  simp [smcConfigWeight_apply, smcIncrementalWeight_def]

/-- Self-normalized `K`-particle SMC empirical estimator
`∑_j (w_j / ∑_m w_m) f(x_j)` evaluated on an `SMCConfig X K`. -/
def smcConfigEstimator {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (cfg : SMCConfig X K) (f : X → ℝ) : ℝ :=
  ∑ j : Fin K,
    (smcConfigWeight β Φ cfg j / ∑ m : Fin K, smcConfigWeight β Φ cfg m) * f (cfg.1 j)

theorem smcConfigEstimator_def {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (cfg : SMCConfig X K) (f : X → ℝ) :
    smcConfigEstimator β Φ cfg f =
      ∑ j : Fin K,
        (smcConfigWeight β Φ cfg j / ∑ m : Fin K, smcConfigWeight β Φ cfg m) * f (cfg.1 j) := by
  rfl

/-- On a freshly resampled (or initial) configuration `(xs, xs)`, `smcConfigEstimator` reduces to
the unweighted empirical mean `K⁻¹ ∑_j f(xs_j)`. -/
theorem smcConfigEstimator_reset {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    (xs : Fin K → X) (f : X → ℝ) :
    smcConfigEstimator β Φ (xs, xs) f = ((K : ℝ)⁻¹) * ∑ j : Fin K, f (xs j) := by
  rw [smcConfigEstimator_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [smcConfigWeight_reset_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_div]

/-- Exact agreement between `smcConfigEstimator` and trajectory-level `smcWeightedEstimator` when
no intermediate resampling occurs: for any `K` trajectories initialized at `x₀`, evaluating
`smcConfigEstimator` on `(fun j ↦ trajs j (Fin.last N), fun _ ↦ x₀)` equals
`smcWeightedEstimator β Φ trajs f`. -/
theorem smcConfigEstimator_eq_smcWeightedEstimator {X : Type*} {K N : ℕ} (β : ℝ) (Φ : X → ℝ)
    {x₀ : X} {trajs : Fin K → Fin (N + 1) → X} (hinit : ∀ j : Fin K, trajs j 0 = x₀)
    (f : X → ℝ) :
    smcConfigEstimator β Φ (fun j ↦ trajs j (Fin.last N), fun _ ↦ x₀) f =
      smcWeightedEstimator β Φ trajs f := by
  have hw (j : Fin K) :
      smcConfigWeight β Φ (fun m ↦ trajs m (Fin.last N), fun _ ↦ x₀) j =
        smcTrajectoryWeight β Φ (trajs j) := by
    rw [smcTrajectoryWeight_eq_exp_sub, hinit j, smcConfigWeight_apply, smcIncrementalWeight_def]
  simp only [smcConfigEstimator_def, smcWeightedEstimator_def, smcNormalizedWeight_def, hw]

private theorem sum_ofReal_prod_prob {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    (hp : ∀ j, IsProbDist (p j)) :
    (∑ ys : Fin K → α, ENNReal.ofReal (∏ j : Fin K, p j (ys j))) = 1 := by
  have hnn (ys : Fin K → α) : 0 ≤ ∏ j : Fin K, p j (ys j) :=
    Finset.prod_nonneg fun j _ ↦ (hp j).1 (ys j)
  rw [← ENNReal.ofReal_sum_of_nonneg fun ys _ ↦ hnn ys, ← Fintype.prod_sum]
  simp_rw [(hp _).2, Finset.prod_const_one, ENNReal.ofReal_one]

/-- Independent `K`-particle Markov proposal propagation `PMF`: given current states `xs : Fin K →
X`, draws `xs' : Fin K → X` with product probability `∏_j Mstep (xs j) (xs' j)`. -/
def smcPropagatePMF {X : Type*} [Fintype X] (Mstep : X → X → ℝ) (hMstep : IsMarkovKernel Mstep)
    {K : ℕ} (xs : Fin K → X) : PMF (Fin K → X) :=
  PMF.ofFintype (fun xs' ↦ ENNReal.ofReal (∏ j : Fin K, Mstep (xs j) (xs' j)))
    (by exact sum_ofReal_prod_prob fun j ↦ hMstep.isProbDist_row (xs j))

@[simp, grind =]
theorem smcPropagatePMF_apply {X : Type*} [Fintype X] (Mstep : X → X → ℝ)
    (hMstep : IsMarkovKernel Mstep) {K : ℕ} (xs xs' : Fin K → X) :
    smcPropagatePMF Mstep hMstep xs xs' =
      ENNReal.ofReal (∏ j : Fin K, Mstep (xs j) (xs' j)) := by rfl

@[grind =]
theorem toReal_smcPropagatePMF_apply {X : Type*} [Fintype X] (Mstep : X → X → ℝ)
    (hMstep : IsMarkovKernel Mstep) {K : ℕ} (xs xs' : Fin K → X) :
    (smcPropagatePMF Mstep hMstep xs xs').toReal = ∏ j : Fin K, Mstep (xs j) (xs' j) := by
  rw [smcPropagatePMF_apply, ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun j _ ↦ hMstep.1 (xs j) (xs' j))]

private theorem isProbDist_categorical {K : ℕ} [NeZero K] {w' : Fin K → ℝ}
    (hw' : ∀ j, 0 < w' j) : IsProbDist (fun m : Fin K ↦ w' m / ∑ r : Fin K, w' r) := by
  have hZ : 0 < ∑ r : Fin K, w' r := Finset.sum_pos (fun r _ ↦ hw' r) ⟨0, Finset.mem_univ 0⟩
  refine ⟨fun m ↦ div_nonneg (hw' m).le hZ.le, ?_⟩
  rw [← Finset.sum_div, div_self hZ.ne']

/-- Multinomial ancestor resampling `PMF`: given positive particle weights `w' : Fin K → ℝ`, draws
`K` independent ancestor indices `anc : Fin K → Fin K` with categorical probabilities
`w'(anc j) / ∑_m w'(m)`. -/
def smcResampleAncestorsPMF {K : ℕ} [NeZero K] (w' : Fin K → ℝ)
    (hw' : ∀ j, 0 < w' j) : PMF (Fin K → Fin K) :=
  PMF.ofFintype (fun anc ↦ ENNReal.ofReal (∏ j : Fin K, (w' (anc j) / ∑ m : Fin K, w' m)))
    (by exact sum_ofReal_prod_prob fun _ ↦ isProbDist_categorical hw')

@[simp, grind =]
theorem smcResampleAncestorsPMF_apply {K : ℕ} [NeZero K] (w' : Fin K → ℝ)
    (hw' : ∀ j, 0 < w' j) (anc : Fin K → Fin K) :
    smcResampleAncestorsPMF w' hw' anc =
      ENNReal.ofReal (∏ j : Fin K, (w' (anc j) / ∑ m : Fin K, w' m)) := by rfl

@[grind =]
theorem toReal_smcResampleAncestorsPMF_apply {K : ℕ} [NeZero K] (w' : Fin K → ℝ)
    (hw' : ∀ j, 0 < w' j) (anc : Fin K → Fin K) :
    (smcResampleAncestorsPMF w' hw' anc).toReal =
      ∏ j : Fin K, (w' (anc j) / ∑ m : Fin K, w' m) := by
  have hcat := isProbDist_categorical hw'
  rw [smcResampleAncestorsPMF_apply,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ hcat.1 (anc j))]

/-- One-step `K`-particle SMC transition `PMF`: propagates particles via `smcPropagatePMF` and, if
`doResample = true`, performs multinomial ancestor resampling according to the accumulated weights
`smcIncrementalWeight β Φ (cfg.2 j) (xs' j)` and resets weight anchors to the resampled states;
otherwise keeps `(xs', cfg.2)`. -/
def smcStepPMF {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ)
    (hMstep : IsMarkovKernel Mstep) (doResample : Bool) {K : ℕ} [NeZero K]
    (cfg : SMCConfig X K) : PMF (SMCConfig X K) :=
  (smcPropagatePMF Mstep hMstep cfg.1).bind fun xs' ↦
    if doResample then
      (smcResampleAncestorsPMF (fun j ↦ smcIncrementalWeight β Φ (cfg.2 j) (xs' j))
        (fun j ↦ smcIncrementalWeight_pos β Φ (cfg.2 j) (xs' j))).map
        (fun anc ↦ (fun j ↦ xs' (anc j), fun j ↦ xs' (anc j)))
    else
      PMF.pure (xs', cfg.2)

theorem smcStepPMF_def {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ) (Mstep : X → X → ℝ)
    (hMstep : IsMarkovKernel Mstep) (doResample : Bool) {K : ℕ} [NeZero K]
    (cfg : SMCConfig X K) :
    smcStepPMF β Φ Mstep hMstep doResample cfg =
      (smcPropagatePMF Mstep hMstep cfg.1).bind fun xs' ↦
        if doResample then
          (smcResampleAncestorsPMF (fun j ↦ smcIncrementalWeight β Φ (cfg.2 j) (xs' j))
            (fun j ↦ smcIncrementalWeight_pos β Φ (cfg.2 j) (xs' j))).map
            (fun anc ↦ (fun j ↦ xs' (anc j), fun j ↦ xs' (anc j)))
        else
          PMF.pure (xs', cfg.2) := by rfl

/-- Exact `PMF` law of the `N`-step `K`-particle SMC system started with all `K` particles and
anchors at `x₀` under Markov proposals `M` and resampling schedule `resample : Fin N → Bool`. -/
def smcRunPMF {X : Type*} [Fintype X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    (M : Fin N → X → X → ℝ) (hM : ∀ k, IsMarkovKernel (M k))
    (resample : Fin N → Bool) (K : ℕ) [NeZero K] : Fin (N + 1) → PMF (SMCConfig X K) :=
  Fin.induction (PMF.pure (fun _ ↦ x₀, fun _ ↦ x₀))
    (fun k prev ↦ prev.bind (smcStepPMF β Φ (M k) (hM k) (resample k)))

theorem smcRunPMF_def {X : Type*} [Fintype X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    (M : Fin N → X → X → ℝ) (hM : ∀ k, IsMarkovKernel (M k))
    (resample : Fin N → Bool) (K : ℕ) [NeZero K] :
    smcRunPMF x₀ β Φ M hM resample K =
      Fin.induction (PMF.pure (fun _ ↦ x₀, fun _ ↦ x₀))
        (fun k prev ↦ prev.bind (smcStepPMF β Φ (M k) (hM k) (resample k))) := by rfl

@[simp, grind =]
theorem smcRunPMF_zero {X : Type*} [Fintype X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    (M : Fin N → X → X → ℝ) (hM : ∀ k, IsMarkovKernel (M k))
    (resample : Fin N → Bool) (K : ℕ) [NeZero K] :
    smcRunPMF x₀ β Φ M hM resample K 0 = PMF.pure (fun _ ↦ x₀, fun _ ↦ x₀) := by simp [smcRunPMF]

@[simp, grind =]
theorem smcRunPMF_succ {X : Type*} [Fintype X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    (M : Fin N → X → X → ℝ) (hM : ∀ k, IsMarkovKernel (M k))
    (resample : Fin N → Bool) (K : ℕ) [NeZero K] (k : Fin N) :
    smcRunPMF x₀ β Φ M hM resample K k.succ =
      (smcRunPMF x₀ β Φ M hM resample K k.castSucc).bind
        (smcStepPMF β Φ (M k) (hM k) (resample k)) := by simp [smcRunPMF]

private theorem sum_toReal_pure {α : Type*} [Fintype α] (a₀ : α) (φ : α → ℝ) :
    (∑ a : α, ((PMF.pure a₀ : PMF α) a).toReal * φ a) = φ a₀ := by
  classical
  have hval (a : α) : ((PMF.pure a₀ : PMF α) a).toReal * φ a = if a = a₀ then φ a₀ else 0 := by
    rw [PMF.pure_apply]; split_ifs with h <;> simp [h]
  simp_rw [hval]; simp

private theorem sum_toReal_bind {α β_ty : Type*} [Fintype α] [Fintype β_ty]
    (p : PMF α) (q : α → PMF β_ty) (φ : β_ty → ℝ) :
    (∑ b : β_ty, ((p.bind q) b).toReal * φ b) =
      ∑ a : α, (p a).toReal * ∑ b : β_ty, (q a b).toReal * φ b := by
  have hval (b : β_ty) : ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hval, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]; simp_rw [mul_assoc]

private theorem sum_toReal_map {α β_ty : Type*} [Fintype α] [Fintype β_ty]
    (p : PMF α) (e : α → β_ty) (φ : β_ty → ℝ) :
    (∑ b : β_ty, ((p.map e) b).toReal * φ b) = ∑ a : α, (p a).toReal * φ (e a) := by
  rw [← PMF.bind_pure_comp, sum_toReal_bind]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Function.comp_apply, sum_toReal_pure]

/-! ### 3. Product-Measure $L^2$ Orthogonality, $O(1/K)$ MSE, and `TendstoInMeasure` -/

private theorem sum_prod_mul_single {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    (hp : ∀ j, IsProbDist (p j)) (i : Fin K) (h : α → ℝ) :
    (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * h (ys i)) = ∑ a : α, p i a * h a := by
  let q : Fin K → α → ℝ := fun j a ↦ if j = i then p i a * h a else p j a
  have hpt (ys : Fin K → α) : (∏ j : Fin K, p j (ys j)) * h (ys i) = ∏ j : Fin K, q j (ys j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ p j (ys j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ q j (ys j)) (Finset.mem_univ i)]
    have her : (∏ j ∈ Finset.univ.erase i, q j (ys j)) =
        ∏ j ∈ Finset.univ.erase i, p j (ys j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [q, (Finset.mem_erase.1 hj).1]
    simp only [q, ↓reduceIte, her]; ring
  simp_rw [hpt]; rw [← Fintype.prod_sum, Finset.prod_eq_single i]
  · simp [q]
  · intro j _ hji; simp [q, hji, (hp j).2]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem sum_prod_mul_pair_of_ne {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    {i i' : Fin K} (hne : i ≠ i') (h₁ h₂ : α → ℝ) (hz : ∑ a : α, p i a * h₁ a = 0) :
    (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * (h₁ (ys i) * h₂ (ys i'))) = 0 := by
  let q : Fin K → α → ℝ := fun j a ↦
    if j = i then p i a * h₁ a else if j = i' then p i' a * h₂ a else p j a
  have hpt (ys : Fin K → α) :
      (∏ j : Fin K, p j (ys j)) * (h₁ (ys i) * h₂ (ys i')) = ∏ j : Fin K, q j (ys j) := by
    have hi' : i' ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i'⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ p j (ys j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ p j (ys j)) hi',
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ q j (ys j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ q j (ys j)) hi']
    have her : (∏ j ∈ (Finset.univ.erase i).erase i', q j (ys j)) =
        ∏ j ∈ (Finset.univ.erase i).erase i', p j (ys j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [q, (Finset.mem_erase.1 hj).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1]
    simp only [q, ↓reduceIte, hne.symm, her]; ring
  simp_rw [hpt]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [q] using hz)

/-- Expectation of an additive functional `∑_i g_i(ys_i)` under an independent product probability
distribution `∏_j p_j(ys_j)` on `Fin K → α`. -/
theorem prod_sum_mean_eq {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    (hp : ∀ j, IsProbDist (p j)) (g : Fin K → α → ℝ) :
    (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, g i (ys i))) =
      ∑ i : Fin K, ∑ a : α, p i a * g i a := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_prod_mul_single hp i (g i)

/-- Exact $L^2$ orthogonality / variance identity for centered sums under a finite product
distribution: cross terms `i ≠ i'` vanish, so the variance of `∑_i g_i(ys_i)` equals the sum of
coordinate variances. -/
theorem prod_sum_centered_sq_eq {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    (hp : ∀ j, IsProbDist (p j)) (g : Fin K → α → ℝ) :
    let μ := fun i : Fin K ↦ ∑ a : α, p i a * g i a
    (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, (g i (ys i) - μ i)) ^ 2) =
      ∑ i : Fin K, ∑ a : α, p i a * (g i a - μ i) ^ 2 := by
  intro μ
  let Z : Fin K → α → ℝ := fun i a ↦ g i a - μ i
  have hZ0 (i : Fin K) : ∑ a : α, p i a * Z i a = 0 := by
    simp only [Z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp i).2, one_mul, μ,
      sub_self]
  have hsq (ys : Fin K → α) :
      (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, Z i (ys i)) ^ 2 =
        ∑ i : Fin K, ∑ i' : Fin K, (∏ j : Fin K, p j (ys j)) * (Z i (ys i) * Z i' (ys i')) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  change (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, Z i (ys i)) ^ 2) =
    ∑ i : Fin K, ∑ a : α, p i a * Z i a ^ 2
  simp_rw [hsq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp_rw [← sq]; exact sum_prod_mul_single hp i (fun a ↦ Z i a ^ 2)
  · intro i' _ hne; exact sum_prod_mul_pair_of_ne hne.symm (Z i) (Z i') (hZ0 i)
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Quantitative $L^2$ variance bound under a finite product distribution: if `|g i a| ≤ B i` for
every coordinate `i` and state `a`, then the centered second moment is at most `4 * ∑_i B_i^2`. -/
theorem prod_sum_centered_sq_le {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    (hp : ∀ j, IsProbDist (p j)) {g : Fin K → α → ℝ} {B : Fin K → ℝ}
    (hg : ∀ i a, |g i a| ≤ B i) :
    let μ := fun i : Fin K ↦ ∑ a : α, p i a * g i a
    (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, (g i (ys i) - μ i)) ^ 2) ≤
      4 * ∑ i : Fin K, B i ^ 2 := by
  intro μ
  rw [prod_sum_centered_sq_eq hp g, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hμ_le : |μ i| ≤ B i := by
    calc
      |μ i| ≤ ∑ a : α, |p i a * g i a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, p i a * |g i a| :=
        Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ((hp i).1 a)]
      _ ≤ ∑ a : α, p i a * B i :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hg i a) ((hp i).1 a)
      _ = B i := by rw [← Finset.sum_mul, (hp i).2, one_mul]
  have hterm (a : α) : (g i a - μ i) ^ 2 ≤ 4 * B i ^ 2 := by
    have habs : |g i a - μ i| ≤ 2 * B i := by linarith [abs_sub (g i a) (μ i), hg i a]
    calc
      (g i a - μ i) ^ 2 = |g i a - μ i| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * B i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 4 * B i ^ 2 := by ring
  calc
    (∑ a : α, p i a * (g i a - μ i) ^ 2) ≤ ∑ a : α, p i a * (4 * B i ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hterm a) ((hp i).1 a)
    _ = 4 * B i ^ 2 := by rw [← Finset.sum_mul, (hp i).2, one_mul]

private theorem prod_sum_mse_le {α : Type*} [Fintype α] {K : ℕ} {p : Fin K → α → ℝ}
    (hp : ∀ j, IsProbDist (p j)) {g : Fin K → α → ℝ} {B : Fin K → ℝ}
    (hg : ∀ i a, |g i a| ≤ B i) (target : ℝ) :
    (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * ((∑ i : Fin K, g i (ys i)) - target) ^ 2) ≤
      4 * (∑ i : Fin K, B i ^ 2) + ((∑ i : Fin K, ∑ a : α, p i a * g i a) - target) ^ 2 := by
  let μ : Fin K → ℝ := fun i ↦ ∑ a : α, p i a * g i a
  let bias : ℝ := (∑ i : Fin K, μ i) - target
  have hprob_sum : (∑ ys : Fin K → α, ∏ j : Fin K, p j (ys j)) = 1 := by
    rw [← Fintype.prod_sum]; simp_rw [(hp _).2, Finset.prod_const_one]
  have hcross : (∑ ys : Fin K → α,
      (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, (g i (ys i) - μ i))) = 0 := by
    rw [prod_sum_mean_eq hp (fun i a ↦ g i a - μ i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp i).2, one_mul, μ, sub_self]
  have hsplit (ys : Fin K → α) :
      ((∑ i : Fin K, g i (ys i)) - target) ^ 2 =
        (∑ i : Fin K, (g i (ys i) - μ i)) ^ 2 +
          2 * bias * (∑ i : Fin K, (g i (ys i) - μ i)) + bias ^ 2 := by
    have hlin : (∑ i : Fin K, g i (ys i)) - target =
        (∑ i : Fin K, (g i (ys i) - μ i)) + bias := by
      dsimp only [bias]; rw [Finset.sum_sub_distrib]; ring
    rw [hlin]; ring
  have hexpand :
      (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * ((∑ i : Fin K, g i (ys i)) - target) ^ 2) =
        (∑ ys : Fin K → α, (∏ j : Fin K, p j (ys j)) * (∑ i : Fin K, (g i (ys i) - μ i)) ^ 2) +
          bias ^ 2 := by
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    have hmid : (∑ ys : Fin K → α,
        (∏ j : Fin K, p j (ys j)) * (2 * bias * ∑ i : Fin K, (g i (ys i) - μ i))) = 0 := by
      have hfac (ys : Fin K → α) :
          (∏ j : Fin K, p j (ys j)) * (2 * bias * ∑ i : Fin K, (g i (ys i) - μ i)) =
            2 * bias * ((∏ j : Fin K, p j (ys j)) * ∑ i : Fin K, (g i (ys i) - μ i)) := by ring
      simp_rw [hfac, ← Finset.mul_sum, hcross, mul_zero]
    rw [hmid, add_zero, ← Finset.sum_mul, hprob_sum, one_mul]
  rw [hexpand]
  exact add_le_add_left (prod_sum_centered_sq_le hp hg) (bias ^ 2)

/-- Unbiasedness of the categorical ancestor resampling step in `PMF` expectation: conditioning on
pre-resampling particles `xs'` and positive weights `w'`, the expected value of the reset
unweighted estimator `(1 / K) ∑_j f(xs'(anc_j))` equals `∑_m (w'_m / ∑_r w'_r) f(xs'_m)`. -/
theorem sum_smcResampleAncestorsPMF_estimator_eq {X : Type*} (β : ℝ) (Φ : X → ℝ) {K : ℕ}
    [NeZero K] (xs' : Fin K → X) {w' : Fin K → ℝ} (hw' : ∀ j, 0 < w' j) (f : X → ℝ) :
    (∑ anc : Fin K → Fin K,
      (smcResampleAncestorsPMF w' hw' anc).toReal *
        smcConfigEstimator β Φ (fun j ↦ xs' (anc j), fun j ↦ xs' (anc j)) f) =
      ∑ m : Fin K, (w' m / ∑ r : Fin K, w' r) * f (xs' m) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  simp_rw [toReal_smcResampleAncestorsPMF_apply, smcConfigEstimator_reset]
  have hrew (anc : Fin K → Fin K) :
      (K : ℝ)⁻¹ * (∑ j : Fin K, f (xs' (anc j))) =
        ∑ j : Fin K, (K : ℝ)⁻¹ * f (xs' (anc j)) := Finset.mul_sum _ _ _
  simp_rw [hrew]
  rw [prod_sum_mean_eq (fun _ ↦ isProbDist_categorical hw') (fun _ m ↦ (K : ℝ)⁻¹ * f (xs' m)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    (K : ℝ) * ((w' m / ∑ r : Fin K, w' r) * ((K : ℝ)⁻¹ * f (xs' m))) =
        (K : ℝ) * (K : ℝ)⁻¹ * ((w' m / ∑ r : Fin K, w' r) * f (xs' m)) := by ring
    _ = (w' m / ∑ r : Fin K, w' r) * f (xs' m) := by rw [mul_inv_cancel₀ hKne, one_mul]

private theorem smcIncrementalWeight_bounds {X : Type*} [Fintype X] (β : ℝ) (Φ : X → ℝ)
    (x y : X) :
    let B := ∑ z : X, |Φ z|
    Real.exp (- (2 * |β| * B)) ≤ smcIncrementalWeight β Φ x y ∧
      smcIncrementalWeight β Φ x y ≤ Real.exp (2 * |β| * B) := by
  intro B
  have hx : |Φ x| ≤ B := Finset.single_le_sum (fun z _ ↦ abs_nonneg (Φ z)) (Finset.mem_univ x)
  have hy : |Φ y| ≤ B := Finset.single_le_sum (fun z _ ↦ abs_nonneg (Φ z)) (Finset.mem_univ y)
  have hdiff : |β * (Φ y - Φ x)| ≤ 2 * |β| * B := by
    rw [abs_mul]
    calc
      |β| * |Φ y - Φ x| ≤ |β| * (|Φ y| + |Φ x|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg β)
      _ ≤ |β| * (B + B) := mul_le_mul_of_nonneg_left (add_le_add hy hx) (abs_nonneg β)
      _ = 2 * |β| * B := by ring
  rw [smcIncrementalWeight_def]
  exact ⟨Real.exp_le_exp.2 (neg_le_of_abs_le hdiff), Real.exp_le_exp.2 (le_of_abs_le hdiff)⟩

private theorem sq_div_sub_le_of_lower_bound {N_hat D_hat A D μ_tar L F : ℝ}
    (hL_pos : 0 < L) (hD_hat : L ≤ D_hat) (hA_eq : A = D * μ_tar)
    (hμ_le : |μ_tar| ≤ F) (hF_nn : 0 ≤ F) :
    (N_hat / D_hat - μ_tar) ^ 2 ≤
      (2 / L ^ 2) * (N_hat - A) ^ 2 + (2 * F ^ 2 / L ^ 2) * (D_hat - D) ^ 2 := by
  have hD_pos : 0 < D_hat := hL_pos.trans_le hD_hat
  have hident : N_hat / D_hat - μ_tar = ((N_hat - A) - μ_tar * (D_hat - D)) / D_hat := by
    field_simp [hD_pos.ne']; linarith [hA_eq]
  have hnum : |(N_hat - A) - μ_tar * (D_hat - D)| ≤ |N_hat - A| + F * |D_hat - D| := by
    calc
      |(N_hat - A) - μ_tar * (D_hat - D)| ≤ |N_hat - A| + |μ_tar * (D_hat - D)| := abs_sub _ _
      _ = |N_hat - A| + |μ_tar| * |D_hat - D| := by rw [abs_mul]
      _ ≤ |N_hat - A| + F * |D_hat - D| :=
        add_le_add_right (mul_le_mul_of_nonneg_right hμ_le (abs_nonneg _)) _
  have habs : |N_hat / D_hat - μ_tar| ≤ (|N_hat - A| + F * |D_hat - D|) / L := by
    rw [hident, abs_div, abs_of_pos hD_pos]
    exact div_le_div₀ (by positivity) hnum hL_pos hD_hat
  have h2sq (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  calc
    (N_hat / D_hat - μ_tar) ^ 2 = |N_hat / D_hat - μ_tar| ^ 2 := (sq_abs _).symm
    _ ≤ ((|N_hat - A| + F * |D_hat - D|) / L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (|N_hat - A| + F * |D_hat - D|) ^ 2 / L ^ 2 := div_pow _ _ 2
    _ ≤ (2 * |N_hat - A| ^ 2 + 2 * (F * |D_hat - D|) ^ 2) / L ^ 2 :=
      div_le_div_of_nonneg_right (h2sq _ _) (sq_nonneg L)
    _ = (2 / L ^ 2) * (N_hat - A) ^ 2 + (2 * F ^ 2 / L ^ 2) * (D_hat - D) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]; ring

/-- Quantitative $O(1/K)$ mean-squared error bound for the scheduled $N$-step $K$-particle SMC
estimator: for every Markov kernel sequence `M`, every resampling schedule
`resample : Fin N → Bool`, every step `k : Fin (N + 1)`, and every test function `f : X → ℝ`,
there exists a constant `C ≥ 0` independent of `K` such that the $L^2$ error against
`temperedMass (markovChainDist x₀ M k) β Φ` is at most `C / K` for all `K ≥ 1`. -/
theorem exists_smcRunPMF_mse_le {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ} (M : Fin N → X → X → ℝ)
    (hM : ∀ k, IsMarkovKernel (M k)) (resample : Fin N → Bool)
    (k : Fin (N + 1)) (f : X → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) [NeZero K],
      (∑ cfg : SMCConfig X K,
        ((smcRunPMF x₀ β Φ M hM resample K k) cfg).toReal *
          (smcConfigEstimator β Φ cfg f -
            ∑ x : X, temperedMass (markovChainDist x₀ M k) β Φ x * f x) ^ 2) ≤
        C / (K : ℝ) := by
  induction k using Fin.induction generalizing f with
  | zero =>
    refine ⟨0, le_rfl, fun K _ ↦ ?_⟩
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
    rw [smcRunPMF_zero, sum_toReal_pure, zero_div]
    have hest : smcConfigEstimator β Φ (fun _ : Fin K ↦ x₀, fun _ : Fin K ↦ x₀) f = f x₀ := by
      rw [smcConfigEstimator_reset, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_mul_cancel_left₀ hKne]
    have hZ0 : temperedPartition (markovChainDist x₀ M 0) β Φ = Real.exp (β * Φ x₀) := by
      simp [temperedPartition_def, markovChainDist_zero]
    have htar : (∑ x : X, temperedMass (markovChainDist x₀ M 0) β Φ x * f x) = f x₀ := by
      rw [Finset.sum_eq_single x₀]
      · simp [temperedMass_def, markovChainDist_zero, hZ0]
      · intro x _ hx; simp [temperedMass_def, markovChainDist_zero, hx]
      · intro hx0; exact False.elim (hx0 (Finset.mem_univ x₀))
    rw [hest, htar, sub_self, sq, mul_zero]
  | succ k ih =>
    let B : ℝ := ∑ z : X, |Φ z|
    let F : ℝ := ∑ z : X, |f z|
    have hF_nn : 0 ≤ F := Finset.sum_nonneg fun z _ ↦ abs_nonneg (f z)
    have hf_le (z : X) : |f z| ≤ F :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ z)
    let L : ℝ := Real.exp (- (2 * |β| * B))
    let U : ℝ := Real.exp (2 * |β| * B)
    have hL_pos : 0 < L := Real.exp_pos _
    have hU_pos : 0 < U := Real.exp_pos _
    let h₁ : X → ℝ := fkTwistedOp β Φ (M k) f
    let h₂ : X → ℝ := fkTwistedOp β Φ (M k) (fun _ ↦ 1)
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih h₁
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := ih h₂
    let η_k : X → ℝ := temperedMass (markovChainDist x₀ M k.castSucc) β Φ
    let η_next : X → ℝ := temperedMass (markovChainDist x₀ M k.succ) β Φ
    have hη_next_prob : IsProbDist η_next :=
      isProbDist_temperedMass (isProbDist_markovChainDist x₀ hM k.succ) β Φ
    let μ_tar : ℝ := ∑ y : X, η_next y * f y
    let A : ℝ := ∑ x : X, η_k x * h₁ x
    let D : ℝ := ∑ x : X, η_k x * h₂ x
    obtain ⟨hD_prop_pos, hη_step⟩ := normalizeMass_fkPropagate_temperedMass_eq x₀ β Φ hM k
    have hA_prop : A = ∑ y : X, fkPropagate β Φ (M k) η_k y * f y :=
      (sum_fkPropagate_mul_eq_sum_fkTwistedOp β Φ (M k) η_k f).symm
    have hD_prop : D = ∑ y : X, fkPropagate β Φ (M k) η_k y := by
      simpa only [mul_one] using
        (sum_fkPropagate_mul_eq_sum_fkTwistedOp β Φ (M k) η_k (fun _ ↦ 1)).symm
    have hA_eq : A = D * μ_tar := by
      have hμ_div : μ_tar = A / D := by
        dsimp only [μ_tar, η_next]; rw [← hη_step]
        simp only [normalizeMass_apply, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [← hA_prop, ← hD_prop]
      rw [hμ_div, mul_div_cancel₀ _ (by linarith : D ≠ 0)]
    have hμ_le : |μ_tar| ≤ F := by
      calc
        |μ_tar| ≤ ∑ y : X, |η_next y * f y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : X, η_next y * |f y| :=
          Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hη_next_prob.1 y)]
        _ ≤ ∑ y : X, η_next y * F :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hf_le y) (hη_next_prob.1 y)
        _ = F := by rw [← Finset.sum_mul, hη_next_prob.2, one_mul]
    let V_w : ℝ := U ^ 2 / L
    let C_next : ℝ :=
      4 * F ^ 2 + (2 / L ^ 2) * (4 * V_w ^ 2 * F ^ 2 + C₁) +
        (2 * F ^ 2 / L ^ 2) * (4 * V_w ^ 2 + C₂)
    refine ⟨C_next, by positivity, fun K _ ↦ ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
    have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hstep_bound (cfg : SMCConfig X K) :
        (∑ cfg' : SMCConfig X K,
          ((smcStepPMF β Φ (M k) (hM k) (resample k) cfg) cfg').toReal *
            (smcConfigEstimator β Φ cfg' f - μ_tar) ^ 2) ≤
          (4 * F ^ 2) / (K : ℝ) +
            (2 / L ^ 2) * ((4 * V_w ^ 2 * F ^ 2) / (K : ℝ) +
              (smcConfigEstimator β Φ cfg h₁ - A) ^ 2) +
            (2 * F ^ 2 / L ^ 2) * ((4 * V_w ^ 2) / (K : ℝ) +
              (smcConfigEstimator β Φ cfg h₂ - D) ^ 2) := by
      let S : ℝ := ∑ m : Fin K, smcConfigWeight β Φ cfg m
      have hS_pos : 0 < S := sum_smcConfigWeight_pos β Φ cfg
      let W : Fin K → ℝ := fun j ↦ smcConfigWeight β Φ cfg j / S
      have hW_nn (j : Fin K) : 0 ≤ W j :=
        div_nonneg (smcConfigWeight_pos β Φ cfg j).le hS_pos.le
      have hW_sum : ∑ j : Fin K, W j = 1 := by
        dsimp only [W]; rw [← Finset.sum_div, div_self hS_pos.ne']
      have hS_ge : (K : ℝ) * L ≤ S := by
        calc
          (K : ℝ) * L = ∑ _m : Fin K, L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ m : Fin K, smcConfigWeight β Φ cfg m :=
            Finset.sum_le_sum fun m _ ↦ (smcIncrementalWeight_bounds β Φ (cfg.2 m) (cfg.1 m)).1
      have hW_le (j : Fin K) : W j ≤ (U / L) / (K : ℝ) := by
        calc
          W j ≤ U / ((K : ℝ) * L) := div_le_div₀ hU_pos.le
            (smcIncrementalWeight_bounds β Φ (cfg.2 j) (cfg.1 j)).2 (mul_pos hK_pos hL_pos) hS_ge
          _ = (U / L) / (K : ℝ) := by ring
      let g₁ : Fin K → X → ℝ := fun j y ↦ W j * smcIncrementalWeight β Φ (cfg.1 j) y * f y
      let g₂ : Fin K → X → ℝ := fun j y ↦ W j * smcIncrementalWeight β Φ (cfg.1 j) y
      have hprop_est (xs' : Fin K → X) :
          smcConfigEstimator β Φ (xs', cfg.2) f =
            (∑ j : Fin K, g₁ j (xs' j)) / (∑ j : Fin K, g₂ j (xs' j)) := by
        have hw_step (j : Fin K) :
            smcConfigWeight β Φ (xs', cfg.2) j = S * g₂ j (xs' j) := by
          dsimp only [g₂, W]
          rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne', smcConfigWeight_mul_incremental,
            smcConfigWeight_apply]
        simp only [smcConfigEstimator_def, hw_step, ← Finset.mul_sum,
          mul_div_mul_left _ _ hS_pos.ne', div_mul_eq_mul_div, ← Finset.sum_div]
        rfl
      have hD_hat_ge (xs' : Fin K → X) : L ≤ ∑ j : Fin K, g₂ j (xs' j) := by
        calc
          L = (∑ j : Fin K, W j) * L := by rw [hW_sum, one_mul]
          _ = ∑ j : Fin K, W j * L := Finset.sum_mul _ _ _
          _ ≤ ∑ j : Fin K, g₂ j (xs' j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (smcIncrementalWeight_bounds β Φ (cfg.1 j) (xs' j)).1 (hW_nn j)
      have hpt_ratio (xs' : Fin K → X) :
          (smcConfigEstimator β Φ (xs', cfg.2) f - μ_tar) ^ 2 ≤
            (2 / L ^ 2) * ((∑ j : Fin K, g₁ j (xs' j)) - A) ^ 2 +
              (2 * F ^ 2 / L ^ 2) * ((∑ j : Fin K, g₂ j (xs' j)) - D) ^ 2 := by
        rw [hprop_est xs']
        exact sq_div_sub_le_of_lower_bound hL_pos (hD_hat_ge xs') hA_eq hμ_le hF_nn
      have hres_inner (xs' : Fin K → X) :
          (∑ cfg' : SMCConfig X K,
            ((if resample k then
                (smcResampleAncestorsPMF (fun j ↦ smcIncrementalWeight β Φ (cfg.2 j) (xs' j))
                  (fun j ↦ smcIncrementalWeight_pos β Φ (cfg.2 j) (xs' j))).map
                  (fun anc ↦ (fun j ↦ xs' (anc j), fun j ↦ xs' (anc j)))
              else PMF.pure (xs', cfg.2)) cfg').toReal *
              (smcConfigEstimator β Φ cfg' f - μ_tar) ^ 2) ≤
            (4 * F ^ 2) / (K : ℝ) + (smcConfigEstimator β Φ (xs', cfg.2) f - μ_tar) ^ 2 := by
        by_cases hr : resample k
        · simp only [hr, ↓reduceIte]; rw [sum_toReal_map]
          simp_rw [toReal_smcResampleAncestorsPMF_apply, smcConfigEstimator_reset]
          let w' : Fin K → ℝ := fun j ↦ smcIncrementalWeight β Φ (cfg.2 j) (xs' j)
          have hw' : ∀ j, 0 < w' j := fun j ↦ smcIncrementalWeight_pos β Φ (cfg.2 j) (xs' j)
          have hcat : ∀ _j : Fin K, IsProbDist (fun m : Fin K ↦ w' m / ∑ r : Fin K, w' r) :=
            fun _ ↦ isProbDist_categorical hw'
          have hrew (anc : Fin K → Fin K) :
              (K : ℝ)⁻¹ * (∑ j : Fin K, f (xs' (anc j))) =
                ∑ j : Fin K, (K : ℝ)⁻¹ * f (xs' (anc j)) := Finset.mul_sum _ _ _
          simp_rw [hrew]
          have hmse_res := prod_sum_mse_le hcat
            (g := fun _ m ↦ (K : ℝ)⁻¹ * f (xs' m)) (B := fun _ ↦ F / (K : ℝ))
            (fun _ m ↦ by
              rw [abs_mul, abs_inv, abs_of_pos hK_pos, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left (hf_le (xs' m)) (inv_nonneg.2 hK_pos.le))
            μ_tar
          have hB_res : 4 * (∑ _i : Fin K, (F / (K : ℝ)) ^ 2) = (4 * F ^ 2) / (K : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
            field_simp [hKne]
          have hmean_res :
              (∑ _i : Fin K, ∑ a : Fin K,
                (w' a / ∑ r : Fin K, w' r) * ((K : ℝ)⁻¹ * f (xs' a))) =
                smcConfigEstimator β Φ (xs', cfg.2) f := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum, smcConfigEstimator_def]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp_rw [smcConfigWeight_apply]; dsimp only [w']; field_simp [hKne]
          rw [hB_res, hmean_res] at hmse_res; exact hmse_res
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, sum_toReal_pure]
          linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg F)) hK_pos.le]
      rw [smcStepPMF_def, sum_toReal_bind]
      have hprop_prob : ∀ j : Fin K, IsProbDist (M k (cfg.1 j)) :=
        fun j ↦ (hM k).isProbDist_row (cfg.1 j)
      have hsum_step :
          (∑ xs' : Fin K → X,
            (smcPropagatePMF (M k) (hM k) cfg.1 xs').toReal *
              ∑ cfg' : SMCConfig X K,
                ((if resample k then
                    (smcResampleAncestorsPMF (fun j ↦ smcIncrementalWeight β Φ (cfg.2 j) (xs' j))
                      (fun j ↦ smcIncrementalWeight_pos β Φ (cfg.2 j) (xs' j))).map
                      (fun anc ↦ (fun j ↦ xs' (anc j), fun j ↦ xs' (anc j)))
                  else PMF.pure (xs', cfg.2)) cfg').toReal *
                  (smcConfigEstimator β Φ cfg' f - μ_tar) ^ 2) ≤
            (4 * F ^ 2) / (K : ℝ) +
              (2 / L ^ 2) * (∑ xs' : Fin K → X,
                (∏ j : Fin K, M k (cfg.1 j) (xs' j)) * ((∑ j : Fin K, g₁ j (xs' j)) - A) ^ 2) +
              (2 * F ^ 2 / L ^ 2) * (∑ xs' : Fin K → X,
                (∏ j : Fin K, M k (cfg.1 j) (xs' j)) * ((∑ j : Fin K, g₂ j (xs' j)) - D) ^ 2) := by
        calc
          _ ≤ ∑ xs' : Fin K → X,
              (smcPropagatePMF (M k) (hM k) cfg.1 xs').toReal *
                ((4 * F ^ 2) / (K : ℝ) +
                  ((2 / L ^ 2) * ((∑ j : Fin K, g₁ j (xs' j)) - A) ^ 2 +
                    (2 * F ^ 2 / L ^ 2) * ((∑ j : Fin K, g₂ j (xs' j)) - D) ^ 2)) :=
            Finset.sum_le_sum fun xs' _ ↦ mul_le_mul_of_nonneg_left
              ((hres_inner xs').trans (add_le_add_right (hpt_ratio xs') _)) ENNReal.toReal_nonneg
          _ = (4 * F ^ 2) / (K : ℝ) +
              (2 / L ^ 2) * (∑ xs' : Fin K → X,
                (∏ j : Fin K, M k (cfg.1 j) (xs' j)) * ((∑ j : Fin K, g₁ j (xs' j)) - A) ^ 2) +
              (2 * F ^ 2 / L ^ 2) * (∑ xs' : Fin K → X,
                (∏ j : Fin K, M k (cfg.1 j) (xs' j)) * ((∑ j : Fin K, g₂ j (xs' j)) - D) ^ 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              PMF.sum_toReal_eq_one, one_mul, toReal_smcPropagatePMF_apply]
            simp_rw [← mul_assoc, mul_comm _ (2 / L ^ 2), mul_comm _ (2 * F ^ 2 / L ^ 2),
              mul_assoc, ← Finset.mul_sum, ← add_assoc]
      have hprop_mse {h : X → ℝ} {H : ℝ} (hh : ∀ y, |h y| ≤ H) :
          (∑ xs' : Fin K → X,
            (∏ j : Fin K, M k (cfg.1 j) (xs' j)) *
              ((∑ j : Fin K, W j * smcIncrementalWeight β Φ (cfg.1 j) (xs' j) * h (xs' j)) -
                ∑ x : X, η_k x * fkTwistedOp β Φ (M k) h x) ^ 2) ≤
            (4 * V_w ^ 2 * H ^ 2) / (K : ℝ) +
              (smcConfigEstimator β Φ cfg (fkTwistedOp β Φ (M k) h) -
                ∑ x : X, η_k x * fkTwistedOp β Φ (M k) h x) ^ 2 := by
        have hg_bdd (j : Fin K) (y : X) :
            |W j * smcIncrementalWeight β Φ (cfg.1 j) y * h y| ≤ (V_w * H) / (K : ℝ) := by
          have hw_pos := smcIncrementalWeight_pos β Φ (cfg.1 j) y
          have hw_u := (smcIncrementalWeight_bounds β Φ (cfg.1 j) y).2
          dsimp only [V_w]
          rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn j), abs_of_pos hw_pos]
          calc
            W j * smcIncrementalWeight β Φ (cfg.1 j) y * |h y| ≤ ((U / L) / (K : ℝ)) * U * H :=
              mul_le_mul (mul_le_mul (hW_le j) hw_u hw_pos.le (by positivity))
                (hh y) (abs_nonneg _) (by positivity)
            _ = (U ^ 2 / L * H) / (K : ℝ) := by ring
        have hg_mean :
            (∑ j : Fin K, ∑ y : X,
              M k (cfg.1 j) y * (W j * smcIncrementalWeight β Φ (cfg.1 j) y * h y)) =
              smcConfigEstimator β Φ cfg (fkTwistedOp β Φ (M k) h) := by
          rw [smcConfigEstimator_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [W, S]; rw [fkTwistedOp_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        have hmse := prod_sum_mse_le hprop_prob hg_bdd
          (∑ x : X, η_k x * fkTwistedOp β Φ (M k) h x)
        have hB_sum : 4 * (∑ _i : Fin K, ((V_w * H) / (K : ℝ)) ^ 2) =
            (4 * V_w ^ 2 * H ^ 2) / (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
          field_simp [hKne]
        rwa [hB_sum, hg_mean] at hmse
      have hmse₁ : (∑ xs' : Fin K → X,
          (∏ j : Fin K, M k (cfg.1 j) (xs' j)) * ((∑ j : Fin K, g₁ j (xs' j)) - A) ^ 2) ≤
          (4 * V_w ^ 2 * F ^ 2) / (K : ℝ) + (smcConfigEstimator β Φ cfg h₁ - A) ^ 2 :=
        hprop_mse hf_le
      have hmse₂ : (∑ xs' : Fin K → X,
          (∏ j : Fin K, M k (cfg.1 j) (xs' j)) * ((∑ j : Fin K, g₂ j (xs' j)) - D) ^ 2) ≤
          (4 * V_w ^ 2) / (K : ℝ) + (smcConfigEstimator β Φ cfg h₂ - D) ^ 2 := by
        simpa only [mul_one, one_pow] using hprop_mse (h := fun _ ↦ 1) (H := 1)
          (fun _ ↦ by norm_num)
      refine hsum_step.trans ?_
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmse₁ (by positivity)))
        (mul_le_mul_of_nonneg_left hmse₂ (by positivity))
    rw [smcRunPMF_succ, sum_toReal_bind]
    let P_k := smcRunPMF x₀ β Φ M hM resample K k.castSucc
    have hIH₁ :
        (∑ cfg : SMCConfig X K, (P_k cfg).toReal * (smcConfigEstimator β Φ cfg h₁ - A) ^ 2) ≤
          C₁ / (K : ℝ) := hC₁ K
    have hIH₂ :
        (∑ cfg : SMCConfig X K, (P_k cfg).toReal * (smcConfigEstimator β Φ cfg h₂ - D) ^ 2) ≤
          C₂ / (K : ℝ) := hC₂ K
    calc
      (∑ cfg : SMCConfig X K, (P_k cfg).toReal *
          ∑ cfg' : SMCConfig X K,
            ((smcStepPMF β Φ (M k) (hM k) (resample k) cfg) cfg').toReal *
              (smcConfigEstimator β Φ cfg' f - μ_tar) ^ 2) ≤
        ∑ cfg : SMCConfig X K, (P_k cfg).toReal *
          ((4 * F ^ 2) / (K : ℝ) +
            (2 / L ^ 2) * ((4 * V_w ^ 2 * F ^ 2) / (K : ℝ) +
              (smcConfigEstimator β Φ cfg h₁ - A) ^ 2) +
            (2 * F ^ 2 / L ^ 2) * ((4 * V_w ^ 2) / (K : ℝ) +
              (smcConfigEstimator β Φ cfg h₂ - D) ^ 2)) :=
        Finset.sum_le_sum fun cfg _ ↦
          mul_le_mul_of_nonneg_left (hstep_bound cfg) ENNReal.toReal_nonneg
      _ = (4 * F ^ 2) / (K : ℝ) +
          (2 / L ^ 2) * ((4 * V_w ^ 2 * F ^ 2) / (K : ℝ) +
            ∑ cfg : SMCConfig X K, (P_k cfg).toReal * (smcConfigEstimator β Φ cfg h₁ - A) ^ 2) +
          (2 * F ^ 2 / L ^ 2) * ((4 * V_w ^ 2) / (K : ℝ) +
            ∑ cfg : SMCConfig X K, (P_k cfg).toReal * (smcConfigEstimator β Φ cfg h₂ - D) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul]
        simp_rw [← mul_assoc, mul_comm _ (2 / L ^ 2), mul_comm _ (2 * F ^ 2 / L ^ 2),
          mul_assoc, ← Finset.mul_sum]
      _ ≤ (4 * F ^ 2) / (K : ℝ) +
          (2 / L ^ 2) * ((4 * V_w ^ 2 * F ^ 2) / (K : ℝ) + C₁ / (K : ℝ)) +
          (2 * F ^ 2 / L ^ 2) * ((4 * V_w ^ 2) / (K : ℝ) + C₂ / (K : ℝ)) :=
        add_le_add
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hIH₁) (by positivity)))
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hIH₂) (by positivity))
      _ = C_next / (K : ℝ) := by dsimp only [C_next]; ring

private theorem integrable_of_finite_discrete {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ) :
    Integrable g μ := by
  cases nonempty_fintype α
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ a : α, |g a|) (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun b _ ↦ abs_nonneg (g b)) (Finset.mem_univ a)

/-- Bochner expectation under `p.toMeasure` on a finite discrete measurable space coincides with the
finite sum `∑ a, (p a).toReal * g a`. -/
theorem integral_toMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (g : α → ℝ) :
    (∫ a, g a ∂p.toMeasure) = ∑ a : α, (p a).toReal * g a := by
  rw [integral_fintype (integrable_of_finite_discrete p.toMeasure g)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton p a (measurableSet_singleton a), smul_eq_mul]

/-- Bridge between the Bochner expectation of `f` under `temperedTarget μ₁ β Φ` (for terminal
Markov marginal `μ₁`) and the finite sum against `temperedMass (markovChainDist x₀ M (Fin.last N))
β Φ`. -/
theorem integral_temperedTarget_markovChainDist {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    {M : Fin N → X → X → ℝ} (hM : ∀ k, IsMarkovKernel (M k)) (f : X → ℝ) :
    let μ₁ := (isProbDist_markovChainDist x₀ hM (Fin.last N)).toPMF.toMeasure
    (∫ x, f x ∂temperedTarget μ₁ β Φ) =
      ∑ x : X, temperedMass (markovChainDist x₀ M (Fin.last N)) β Φ x * f x := by
  intro μ₁
  have hexp_int : Integrable (fun x : X ↦ Real.exp (β * Φ x)) μ₁ :=
    integrable_of_finite_discrete μ₁ _
  have _ : IsProbabilityMeasure (temperedTarget μ₁ β Φ) := by
    rw [temperedTarget_def]; exact isProbabilityMeasure_tilted hexp_int
  have hμ₁_sing : (fun y : X ↦ μ₁.real {y}) = markovChainDist x₀ M (Fin.last N) := by
    ext y; dsimp only [μ₁]
    rw [Measure.real, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
      IsProbDist.toReal_toPMF_apply]
  rw [integral_fintype (integrable_of_finite_discrete (temperedTarget μ₁ β Φ) f)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [temperedTarget_real_singleton μ₁ β Φ x, hμ₁_sing, smul_eq_mul]

/-- Mean-squared error consistency of the $N$-step $K$-particle SMC estimator as $K \to \infty$,
with or without intermediate resampling: for **every** schedule `resample : Fin N → Bool` and
**every** `f : X → ℝ`, the Bochner MSE against `∫ x, f x ∂temperedTarget μ₁ β Φ` tends to `0`. -/
theorem tendsto_smcSchedule_mse_zero {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    {M : Fin N → X → X → ℝ} (hM : ∀ k, IsMarkovKernel (M k))
    (resample : Fin N → Bool) (f : X → ℝ) :
    let μ₁ := (isProbDist_markovChainDist x₀ hM (Fin.last N)).toPMF.toMeasure
    Tendsto (fun K : ℕ ↦
      ∫ cfg, (smcConfigEstimator β Φ cfg f - ∫ x, f x ∂temperedTarget μ₁ β Φ) ^ 2
        ∂(smcRunPMF x₀ β Φ M hM resample (K + 1) (Fin.last N)).toMeasure)
      atTop (𝓝 0) := by
  intro μ₁
  obtain ⟨C, _, hC⟩ := exists_smcRunPMF_mse_le x₀ β Φ M hM resample (Fin.last N) f
  have hlim : Tendsto (fun K : ℕ ↦ C / ((K + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun K ↦ ?_)
  rw [integral_toMeasure_fintype, integral_temperedTarget_markovChainDist x₀ β Φ hM f]
  exact hC (K + 1)

/-- Convergence in probability (`MeasureTheory.TendstoInMeasure`) of the $N$-step $K$-particle SMC
estimator as $K \to \infty$ **with or without intermediate resampling**: on the infinite product
probability space `P = Measure.infinitePi (fun K ↦ (smcRunPMF ... (K + 1) (Fin.last N)).toMeasure)`,
`P` is a probability measure and `smcConfigEstimator β Φ (ω K) f` converges in `P`-measure to
`∫ x, f x ∂temperedTarget μ₁ β Φ` for every schedule `resample : Fin N → Bool` and every
`f : X → ℝ`. -/
theorem tendstoInMeasure_smcSchedule {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (x₀ : X) (β : ℝ) (Φ : X → ℝ) {N : ℕ}
    {M : Fin N → X → X → ℝ} (hM : ∀ k, IsMarkovKernel (M k))
    (resample : Fin N → Bool) (f : X → ℝ) :
    let μ₁ := (isProbDist_markovChainDist x₀ hM (Fin.last N)).toPMF.toMeasure
    let P := Measure.infinitePi (fun K : ℕ ↦
      (smcRunPMF x₀ β Φ M hM resample (K + 1) (Fin.last N)).toMeasure)
    IsProbabilityMeasure P ∧
      TendstoInMeasure P (fun K ω ↦ smcConfigEstimator β Φ (ω K) f) atTop
        (fun _ ↦ ∫ x, f x ∂temperedTarget μ₁ β Φ) := by
  intro μ₁ P
  refine ⟨inferInstance, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let μ_star : ℝ := ∫ x, f x ∂temperedTarget μ₁ β Φ
  let ν : ∀ K : ℕ, Measure (SMCConfig X (K + 1)) :=
    fun K ↦ (smcRunPMF x₀ β Φ M hM resample (K + 1) (Fin.last N)).toMeasure
  have hmse := tendsto_smcSchedule_mse_zero x₀ β Φ hM resample f
  have hlim : Tendsto (fun K : ℕ ↦
      (∫ cfg, (smcConfigEstimator β Φ cfg f - μ_star) ^ 2 ∂(ν K)) / ε ^ 2) atTop (𝓝 0) := by
    simpa [zero_div] using hmse.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ measureReal_nonneg) (fun K ↦ ?_)
  let S : Set (SMCConfig X (K + 1)) := {cfg | ε ≤ ‖smcConfigEstimator β Φ cfg f - μ_star‖}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hproj : P.real {ω | ε ≤ ‖smcConfigEstimator β Φ (ω K) f - μ_star‖} = (ν K).real S := by
    have hpre : {ω : ∀ n : ℕ, SMCConfig X (n + 1) |
        ε ≤ ‖smcConfigEstimator β Φ (ω K) f - μ_star‖} = (fun ω ↦ ω K) ⁻¹' S := rfl
    rw [Measure.real, Measure.real, hpre,
      ← Measure.map_apply (measurable_pi_apply K) hS_meas, Measure.infinitePi_map_eval ν K]
  rw [hproj]
  have hint_sq : Integrable (fun cfg ↦ (smcConfigEstimator β Φ cfg f - μ_star) ^ 2) (ν K) :=
    integrable_of_finite_discrete (ν K) _
  have hcheb : (ν K).real S * ε ^ 2 ≤
      ∫ cfg, (smcConfigEstimator β Φ cfg f - μ_star) ^ 2 ∂(ν K) := by
    calc
      (ν K).real S * ε ^ 2 = ∫ _cfg in S, ε ^ 2 ∂(ν K) := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ cfg in S, (smcConfigEstimator β Φ cfg f - μ_star) ^ 2 ∂(ν K) := by
        refine setIntegral_mono_on (integrable_const _) hint_sq.integrableOn hS_meas
          fun cfg hcfg ↦ ?_
        rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hcfg
        calc
          ε ^ 2 ≤ |smcConfigEstimator β Φ cfg f - μ_star| ^ 2 :=
            pow_le_pow_left₀ hε.le hcfg 2
          _ = (smcConfigEstimator β Φ cfg f - μ_star) ^ 2 := sq_abs _
      _ ≤ ∫ cfg, (smcConfigEstimator β Φ cfg f - μ_star) ^ 2 ∂(ν K) :=
        setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hε)).2 hcheb

/-! ### 4. Intended-Domain Peptide Non-Vacuity Synthesis with Active Resampling -/

/-- Uniform single-position unmasking Markov kernel on `PeptideSeq V L`: from state `x`, replaces
coordinate `i` with a uniformly chosen token `a ∈ V`. -/
def uniformUnmaskKernel {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (i : Fin L) (x y : PeptideSeq V L) : ℝ :=
  ((Fintype.card V : ℝ)⁻¹) * ∑ a : V, if y = seqUnmask x i a then 1 else 0

theorem uniformUnmaskKernel_def {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} (i : Fin L) :
    uniformUnmaskKernel (V := V) i =
      fun x y ↦ ((Fintype.card V : ℝ)⁻¹) * ∑ a : V, if y = seqUnmask x i a then 1 else 0 := by rfl

@[grind =]
theorem uniformUnmaskKernel_apply {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (i : Fin L) (x y : PeptideSeq V L) :
    uniformUnmaskKernel i x y =
      ((Fintype.card V : ℝ)⁻¹) * ∑ a : V, if y = seqUnmask x i a then 1 else 0 := by rfl

/-- Evaluating `uniformUnmaskKernel i x` at `seqUnmask x i a₀` gives `1 / |V|`. -/
theorem uniformUnmaskKernel_apply_seqUnmask {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (i : Fin L) (x : PeptideSeq V L) (a₀ : V) :
    uniformUnmaskKernel i x (seqUnmask x i a₀) = (Fintype.card V : ℝ)⁻¹ := by
  have hinj : Function.Injective (seqUnmask x i) := fun b₁ b₂ h ↦
    Option.some.inj (by simpa [seqUnmask_same] using congrFun h i)
  rw [uniformUnmaskKernel_apply, Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [hinj.eq_iff, ha.symm]
  · intro ha₀; exact False.elim (ha₀ (Finset.mem_univ a₀))

/-- For any nonempty finite alphabet `V`, `uniformUnmaskKernel i` is a valid Markov kernel on
`PeptideSeq V L`. -/
theorem isMarkovKernel_uniformUnmaskKernel {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : ℕ} (i : Fin L) :
    IsMarkovKernel (uniformUnmaskKernel (V := V) (L := L) i) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ _ ↦ mul_nonneg (inv_nonneg.2 hcard_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), fun x ↦ ?_⟩
  simp only [uniformUnmaskKernel_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard_pos.ne'

/-- Two-step sequential unmasking kernel schedule on `PeptideSeq AminoAcid 2`: step `0` unmasks
position `0` uniformly over `AminoAcid` and step `1` unmasks position `1` uniformly over
`AminoAcid`. -/
abbrev peptideSequentialKernels : Fin 2 → PeptideSeq AminoAcid 2 → PeptideSeq AminoAcid 2 → ℝ :=
  ![uniformUnmaskKernel 0, uniformUnmaskKernel 1]

theorem peptideSequentialKernels_def :
    peptideSequentialKernels = ![uniformUnmaskKernel 0, uniformUnmaskKernel 1] := by rfl

theorem isMarkovKernel_peptideSequentialKernels (k : Fin 2) :
    IsMarkovKernel (peptideSequentialKernels k) := by
  fin_cases k <;> simpa [peptideSequentialKernels] using isMarkovKernel_uniformUnmaskKernel _

private theorem markovChainDist_peptideSequentialKernels_decoded (a₀ a₁ : AminoAcid) :
    markovChainDist (allMaskedSeq AminoAcid 2) peptideSequentialKernels (Fin.last 2)
      (seqUnmask (seqUnmask (allMaskedSeq AminoAcid 2) 0 a₀) 1 a₁) = 1 / 400 := by
  let x₀ := allMaskedSeq AminoAcid 2
  have h1 (z : PeptideSeq AminoAcid 2) :
      markovChainDist x₀ peptideSequentialKernels 1 z = uniformUnmaskKernel 0 x₀ z := by
    change markovChainDist x₀ peptideSequentialKernels (0 : Fin 2).succ z = _
    rw [markovChainDist_succ, Finset.sum_eq_single x₀]
    · simp [peptideSequentialKernels]
    · intro x _ hx; simp [hx]
    · intro hx₀; exact False.elim (hx₀ (Finset.mem_univ x₀))
  change markovChainDist x₀ peptideSequentialKernels (1 : Fin 2).succ
    (seqUnmask (seqUnmask x₀ 0 a₀) 1 a₁) = 1 / 400
  rw [markovChainDist_succ]
  simp_rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, h1,
    show peptideSequentialKernels 1 = uniformUnmaskKernel 1 from rfl]
  rw [Finset.sum_eq_single (seqUnmask x₀ 0 a₀)]
  · rw [uniformUnmaskKernel_apply_seqUnmask, uniformUnmaskKernel_apply_seqUnmask]
    have hcard : Fintype.card AminoAcid = 20 := by decide
    simp [hcard]; norm_num
  · intro x _ hx
    by_cases hsupp : ∃ c : AminoAcid, x = seqUnmask x₀ 0 c
    · obtain ⟨c, rfl⟩ := hsupp
      have hca : c ≠ a₀ := fun h ↦ hx (by subst h; rfl)
      have hzero :
          uniformUnmaskKernel 1 (seqUnmask x₀ 0 c) (seqUnmask (seqUnmask x₀ 0 a₀) 1 a₁) = 0 := by
        rw [uniformUnmaskKernel_apply, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right_iff]; intro heq
        have hc0 := congrFun heq 0
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [seqUnmask_ne _ _ h01, seqUnmask_same, seqUnmask_ne _ _ h01, seqUnmask_same] at hc0
        exact False.elim (hca (Option.some.inj hc0).symm)
      rw [hzero, mul_zero]
    · push Not at hsupp
      have hz0 : uniformUnmaskKernel 0 x₀ x = 0 := by
        rw [uniformUnmaskKernel_apply, mul_eq_zero]; right
        exact Finset.sum_eq_zero fun c _ ↦ by simp [hsupp c]
      rw [hz0, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Intended-domain non-vacuity and active-resampling consistency on `PeptideSeq AminoAcid 2`
($441$ states) with sequential unmasking kernels `![uniformUnmaskKernel 0, uniformUnmaskKernel 1]`,
initial state `allMaskedSeq AminoAcid 2`, quadratic net-charge objective `chargeWindowObjective 2`,
inverse temperature `β = 1`, and active intermediate resampling `![true, false]`:
1. All step kernels satisfy `IsMarkovKernel`, and the target optimal dipeptide `(Lys, Lys)` carries
   strictly positive probability under `temperedTarget μ₁ 1 Φ`.
2. The terminal normalized Feynman–Kac distribution with intermediate resampling `![true, false]`
   equals `temperedMass (markovChainDist x₀ M (Fin.last 2)) 1 Φ`.
3. As `K → ∞`, the `K`-particle resampled SMC estimator converges in both $L^2$ and in probability
   (`TendstoInMeasure`) to `∫ x, f x ∂temperedTarget μ₁ 1 Φ` for every test function `f`. -/
theorem peptide_smc_resampled_consistency :
    let X := PeptideSeq AminoAcid 2
    let _ : MeasurableSpace X := ⊤
    let x₀ : X := allMaskedSeq AminoAcid 2
    let M : Fin 2 → X → X → ℝ := ![uniformUnmaskKernel 0, uniformUnmaskKernel 1]
    let Φ : X → ℝ := chargeWindowObjective 2
    let hM : ∀ k : Fin 2, IsMarkovKernel (M k) := isMarkovKernel_peptideSequentialKernels
    let μ₁ : Measure X := (isProbDist_markovChainDist x₀ hM (Fin.last 2)).toPMF.toMeasure
    let P := Measure.infinitePi (fun K : ℕ ↦
      (smcRunPMF x₀ 1 Φ M hM ![true, false] (K + 1) (Fin.last 2)).toMeasure)
    Fintype.card X = 441 ∧
      (∀ k : Fin 2, IsMarkovKernel (M k)) ∧
      0 < (temperedTarget μ₁ 1 Φ).real {seqUnmask (seqUnmask x₀ 0 aaLys) 1 aaLys} ∧
      normalizeMass (fkScheduledFlow x₀ 1 Φ M ![true, false] (Fin.last 2)) =
        temperedMass (markovChainDist x₀ M (Fin.last 2)) 1 Φ ∧
      IsProbabilityMeasure P ∧
      ∀ f : X → ℝ,
        Tendsto (fun K : ℕ ↦
          ∫ cfg, (smcConfigEstimator 1 Φ cfg f - ∫ x, f x ∂temperedTarget μ₁ 1 Φ) ^ 2
            ∂(smcRunPMF x₀ 1 Φ M hM ![true, false] (K + 1) (Fin.last 2)).toMeasure)
          atTop (𝓝 0) ∧
        TendstoInMeasure P (fun K ω ↦ smcConfigEstimator 1 Φ (ω K) f) atTop
          (fun _ ↦ ∫ x, f x ∂temperedTarget μ₁ 1 Φ) := by
  intro X _ x₀ M Φ hM μ₁ P
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card X = 441 := by rw [card_peptideSeq AminoAcid 2]; decide
  let xKK : X := seqUnmask (seqUnmask x₀ 0 aaLys) 1 aaLys
  have hKK_pos : 0 < (temperedTarget μ₁ 1 Φ).real {xKK} := by
    have hμ₁_sing : (fun y : X ↦ μ₁.real {y}) = markovChainDist x₀ M (Fin.last 2) := by
      ext y; dsimp only [μ₁]
      rw [Measure.real, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
        IsProbDist.toReal_toPMF_apply]
    rw [temperedTarget_real_singleton μ₁ 1 Φ xKK, hμ₁_sing, temperedMass_def]
    have hpKK : markovChainDist x₀ M (Fin.last 2) xKK = 1 / 400 :=
      markovChainDist_peptideSequentialKernels_decoded aaLys aaLys
    have hZ_pos : 0 < temperedPartition (markovChainDist x₀ M (Fin.last 2)) 1 Φ :=
      temperedPartition_pos (isProbDist_markovChainDist x₀ hM (Fin.last 2)) 1 Φ
    rw [hpKK]
    exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hZ_pos
  refine ⟨hcard, hM, hKK_pos,
    normalizeMass_fkScheduledFlow_last_eq_temperedMass x₀ 1 Φ hM ![true, false],
    inferInstance, fun f ↦ ⟨tendsto_smcSchedule_mse_zero x₀ 1 Φ hM ![true, false] f,
      (tendstoInMeasure_smcSchedule x₀ 1 Φ hM ![true, false] f).2⟩⟩

end Papers.arxiv_2610_31361
