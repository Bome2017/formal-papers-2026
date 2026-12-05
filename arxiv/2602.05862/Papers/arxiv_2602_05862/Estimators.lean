module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2602_05862.Statistics
public import TauCeti.Probability.Kernel.Randomization

import Mathlib.Probability.UniformOn

/-!
# Monotonized Blurred TV Envelopes and Confidence Bound Estimators

This module defines the monotonized blurred TV envelopes (`monotonizedUp`, `monotonizedLo`,
`monotonizedEmpSigma`), fixed-bandwidth, uniform, and bandwidth-adaptive `DF-UCB`/`DF-LCB`
estimators (`naiveUCB`, `naiveLCB`, `uniformUCB`, `uniformLCB`, `adaptiveUCB`, `adaptiveLCBRaw`,
`adaptiveLCB`), and Monte Carlo confidence bound estimators coded on `unitInterval` (`mcPairDist`,
`mcSeedProbMeasure`, `mcSeedDecode`, `mcEstEmp`, `mcSplitEmp`, `mcUCB`, `mcLCB`,
`mcMonotonizedUp`, `monotonizedAdaptiveUCB`).

## Main declarations

- `Papers.«arxiv-2602.05862».monotonizedUp`, `monotonizedLo`, `monotonizedEmpSigma`
- `Papers.«arxiv-2602.05862».naiveUCB`, `naiveLCB`, `uniformUCB`, `uniformLCB`,
  `adaptiveUCB`, `adaptiveLCBRaw`, `adaptiveLCB`
- `Papers.«arxiv-2602.05862».mcPairDist`, `mcSeedProbMeasure`, `mcSeedDecode`, `mcEstEmp`,
  `mcSplitEmp`, `mcUCB`, `mcLCB`, `mcMonotonizedUp`, `monotonizedAdaptiveUCB`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{thm:naive_confidence_bounds}`, `\label{thm:monte_carlo_ucb}`: `naiveUCB`, `naiveLCB`,
    `mcUCB`, `mcLCB`.
  - `\label{sec:uniform_confidence_bounds}`, `\label{eqn:monotonized_blurred_TV}`:
    `monotonizedUp`, `monotonizedLo`, `uniformUCB`, `uniformLCB`.
  - `\label{thm:ucb_bandwidth_adaptive}`: `adaptiveUCB`, `adaptiveLCBRaw`, `adaptiveLCB`.
  - `\label{app:confidence_bounds_all_properties}`: `monotonizedEmpSigma`, `mcMonotonizedUp`,
    `monotonizedAdaptiveUCB`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

/-! ### 1. Monotonized Envelopes -/

section Monotonized

/-- Monotonized upper envelope
`\dtv^{h, \mathrm{up}}(P, Q) := \sup_{h_1 \in [h, \infty)} \dtv^{h_1}(P, Q)`. -/
def monotonizedUp {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ h1 : ℝ, h ≤ h1 ∧ r = blurredTvDist P Q ψ h1 }

theorem monotonizedUp_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    monotonizedUp P Q ψ h =
      sSup { r : ℝ | ∃ h1 : ℝ, h ≤ h1 ∧ r = blurredTvDist P Q ψ h1 } := by
  rfl

theorem blurredTvDist_le_monotonizedUp {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h h1 : ℝ} (hh : h ≤ h1) :
    blurredTvDist P Q ψ h1 ≤ monotonizedUp P Q ψ h := by
  rw [monotonizedUp_def]
  refine le_csSup ⟨1, ?_⟩ ⟨h1, hh, rfl⟩
  rintro _ ⟨h2, _, rfl⟩
  exact blurredTvDist_le_one P Q hψ h2

theorem monotonizedUp_le_one {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    monotonizedUp P Q ψ h ≤ 1 := by
  rw [monotonizedUp_def]
  refine csSup_le ⟨blurredTvDist P Q ψ h, h, le_rfl, rfl⟩ ?_
  rintro _ ⟨h1, _, rfl⟩
  exact blurredTvDist_le_one P Q hψ h1

/-- Monotonized lower envelope
`\dtv^{h, \mathrm{lo}}(P, Q) := \inf_{h_1 \in [0, h]} \dtv^{h_1}(P, Q)`. -/
def monotonizedLo {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ h1 : ℝ, 0 ≤ h1 ∧ h1 ≤ h ∧ r = blurredTvDist P Q ψ h1 }

theorem monotonizedLo_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    monotonizedLo P Q ψ h =
      sInf { r : ℝ | ∃ h1 : ℝ, 0 ≤ h1 ∧ h1 ≤ h ∧ r = blurredTvDist P Q ψ h1 } := by
  rfl

theorem monotonizedLo_le_blurredTvDist {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {h h1 : ℝ} (hh0 : 0 ≤ h1) (hh1 : h1 ≤ h) :
    monotonizedLo P Q ψ h ≤ blurredTvDist P Q ψ h1 := by
  rw [monotonizedLo_def]
  refine csInf_le ⟨0, ?_⟩ ⟨h1, hh0, hh1, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact blurredTvDist_nonneg

theorem monotonizedLo_nonneg {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ monotonizedLo P Q ψ h := by
  rw [monotonizedLo_def]
  refine le_csInf ⟨blurredTvDist P Q ψ h, h, hh, le_rfl, rfl⟩ ?_
  rintro _ ⟨_, _, _, rfl⟩
  exact blurredTvDist_nonneg

/-- Monotonized empirical variance proxy
`\hat\Sigma_{n, m}^{h, \mathrm{up}} := \sup_{h_1 \ge h} \hat\Sigma_{n, m}^{h_1}`. -/
def monotonizedEmpSigma {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { r : ℝ | ∃ h1 : ℝ, h ≤ h1 ∧ r = empSigma ψ h1 x y }

theorem monotonizedEmpSigma_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    monotonizedEmpSigma ψ h x y =
      sSup { r : ℝ | ∃ h1 : ℝ, h ≤ h1 ∧ r = empSigma ψ h1 x y } := by
  rfl

theorem empSigma_le_monotonizedEmpSigma {d n m : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h h1 : ℝ} (hh : h ≤ h1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    empSigma ψ h1 x y ≤ monotonizedEmpSigma ψ h x y := by
  rw [monotonizedEmpSigma_def]
  refine le_csSup ⟨(n : ℝ)⁻¹ + (m : ℝ)⁻¹, ?_⟩ ⟨h1, hh, rfl⟩
  rintro _ ⟨h2, _, rfl⟩
  exact empSigma_le hψ h2 x y

end Monotonized

/-! ### 2. Deterministic and Monte Carlo Confidence Bound Estimators -/

section DeterministicEstimators

/-- Fixed-bandwidth non-adaptive `DF-UCB` from Theorem~\ref{thm:naive_confidence_bounds}. -/
def naiveUCB {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  blurredTvDist (empMeasure x) (empMeasure y) ψ h + epsTerm n m α

theorem naiveUCB_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    naiveUCB ψ h α x y = blurredTvDist (empMeasure x) (empMeasure y) ψ h + epsTerm n m α := by
  rfl

/-- Fixed-bandwidth non-adaptive `DF-LCB` from Theorem~\ref{thm:naive_confidence_bounds}. -/
def naiveLCB {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 2 ≤ n ∧ 2 ≤ m then
    max (blurredTvDist (empMeasure x) (empMeasure y) ψ h -
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
      blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h -
      3 * epsTerm (n - 1) (m - 1) α) 0
  else 0

theorem naiveLCB_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    naiveLCB ψ h α x y =
      if 2 ≤ n ∧ 2 ≤ m then
        max (blurredTvDist (empMeasure x) (empMeasure y) ψ h -
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h -
          3 * epsTerm (n - 1) (m - 1) α) 0
      else 0 := by
  rfl

/-- Uniform-in-bandwidth `DF-UCB` from Theorem~\ref{thm:ucb_uniform}. -/
def uniformUCB {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  monotonizedUp (empMeasure x) (empMeasure y) ψ h + epsTerm n m (α / (min n m : ℝ)) +
    (min n m : ℝ)⁻¹

theorem uniformUCB_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    uniformUCB ψ h α x y =
      monotonizedUp (empMeasure x) (empMeasure y) ψ h + epsTerm n m (α / (min n m : ℝ)) +
        (min n m : ℝ)⁻¹ := by
  rfl

/-- Uniform-in-bandwidth `DF-LCB` over `[h₀, ∞)` from Theorem~\ref{thm:ucb_uniform}. -/
def uniformLCB {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h₀ h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 2 ≤ n ∧ 2 ≤ m then
    max (sInf { r : ℝ | ∃ h1 : ℝ, h₀ ≤ h1 ∧ h1 ≤ h ∧
      r = blurredTvDist (empMeasure x) (empMeasure y) ψ h1 -
        blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h1 -
        blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h1 } -
      3 * epsTerm (n - 1) (m - 1) (α / (min n m : ℝ)) - (min n m : ℝ)⁻¹) 0
  else 0

theorem uniformLCB_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h₀ h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    uniformLCB ψ h₀ h α x y =
      if 2 ≤ n ∧ 2 ≤ m then
        max (sInf { r : ℝ | ∃ h1 : ℝ, h₀ ≤ h1 ∧ h1 ≤ h ∧
          r = blurredTvDist (empMeasure x) (empMeasure y) ψ h1 -
            blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h1 -
            blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h1 } -
          3 * epsTerm (n - 1) (m - 1) (α / (min n m : ℝ)) - (min n m : ℝ)⁻¹) 0
      else 0 := by
  rfl

/-- Bandwidth-adaptive `DF-UCB` from Theorem~\ref{thm:ucb_bandwidth_adaptive}. -/
def adaptiveUCB {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  blurredTvDist (empMeasure x) (empMeasure y) ψ h +
    √(empSigma ψ h x y) * r1Const α + (min n m : ℝ)⁻¹ * adaptiveConst α

theorem adaptiveUCB_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    adaptiveUCB ψ h α x y =
      blurredTvDist (empMeasure x) (empMeasure y) ψ h +
        √(empSigma ψ h x y) * r1Const α + (min n m : ℝ)⁻¹ * adaptiveConst α := by
  rfl

/-- Bandwidth-adaptive `DF-LCB` (raw expression without `max · 0`) from
Theorem~\ref{thm:ucb_bandwidth_adaptive}. -/
def adaptiveLCBRaw {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 2 ≤ n ∧ 2 ≤ m then
    blurredTvDist (empMeasure x) (empMeasure y) ψ h -
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
      blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h -
      6 * √(empSigma ψ h x y) * r1Const α -
      (min n m : ℝ)⁻¹ * (2 * r1Const α ^ 2 + 12 * √5 * r1Const α * r2Const α)
  else 0

theorem adaptiveLCBRaw_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    adaptiveLCBRaw ψ h α x y =
      if 2 ≤ n ∧ 2 ≤ m then
        blurredTvDist (empMeasure x) (empMeasure y) ψ h -
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h -
          6 * √(empSigma ψ h x y) * r1Const α -
          (min n m : ℝ)⁻¹ * (2 * r1Const α ^ 2 + 12 * √5 * r1Const α * r2Const α)
      else 0 := by
  rfl

/-- Bandwidth-adaptive nonnegative `DF-LCB`. -/
def adaptiveLCB {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (adaptiveLCBRaw ψ h α x y) 0

theorem adaptiveLCB_def {d n m : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    adaptiveLCB ψ h α x y = max (adaptiveLCBRaw ψ h α x y) 0 := by
  rfl

end DeterministicEstimators

/-! ### 3. Monte Carlo Estimators -/

section MonteCarloEstimators

/-- Monte Carlo pair estimator
`(2 B)⁻¹ ∑_{k=1}^B |p(w_k + h ξ_k) - q(w_k + h ξ_k)| / ((p + q)/2)`. -/
def mcPairDist {d B : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (w ξ : Fin B → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * (B : ℝ))⁻¹ * ∑ k : Fin B, ratioDensity P Q ψ h (w k + h • ξ k)

theorem mcPairDist_def {d B : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (w ξ : Fin B → EuclideanSpace ℝ (Fin d)) :
    mcPairDist P Q ψ h w ξ =
      (2 * (B : ℝ))⁻¹ * ∑ k : Fin B, ratioDensity P Q ψ h (w k + h • ξ k) := by
  rfl

/-- Constant seed space block for `W_k ~ (1/2)\Ph_n + (1/2)\Qh_m` and `ξ_k ~ ψ`. -/
abbrev McBlockU (n m B d : ℕ) :=
  Fin B → (Bool × Fin n × Fin m) × EuclideanSpace ℝ (Fin d)

/-- Constant seed space block for a split-sample (`\Ph_{n/2}` or `\Qh_{m/2}`) Monte Carlo
estimator. -/
abbrev McBlockS (n B d : ℕ) :=
  Fin B → (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)) × EuclideanSpace ℝ (Fin d)

/-- Combined constant Monte Carlo seed space coding three independent `B`-blocks on `[0, 1]`. -/
abbrev McSeedSpace (n m B d : ℕ) :=
  McBlockU n m B d × McBlockS n B d × McBlockS m B d

private lemma standardBorelSpace_mcSeedSpace (n m B d : ℕ) :
    StandardBorelSpace (McSeedSpace n m B d) := by
  have h1 : StandardBorelSpace (McBlockU n m B d) := inferInstance
  have h2 : StandardBorelSpace (McBlockS n B d) := inferInstance
  have h3 : StandardBorelSpace (McBlockS m B d) := inferInstance
  have h23 : StandardBorelSpace (McBlockS n B d × McBlockS m B d) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

private lemma nonempty_mcSeedSpace {n m B d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nonempty (McSeedSpace n m B d) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero (max (n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (n - n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m - m / 2) 1) := ⟨by omega⟩
  infer_instance

/-- Canonical probability law on `McSeedSpace n m B d` built from uniform discrete choices and
`kernelMeasure ψ`. -/
def mcSeedProbMeasure {d : ℕ} (n m B : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) :
    ProbabilityMeasure (McSeedSpace n m B d) :=
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero (max (n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (n - n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m - m / 2) 1) := ⟨by omega⟩
  have := hψ.isProbabilityMeasure_kernelMeasure
  let μU : Measure (McBlockU n m B d) :=
    Measure.pi fun _ ↦ (uniformOn (univ : Set (Bool × Fin n × Fin m))).prod (kernelMeasure ψ)
  let μSn : Measure (McBlockS n B d) :=
    Measure.pi fun _ ↦
      (uniformOn (univ : Set (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)))).prod
        (kernelMeasure ψ)
  let μSm : Measure (McBlockS m B d) :=
    Measure.pi fun _ ↦
      (uniformOn (univ : Set (Bool × Fin (max (m / 2) 1) × Fin (max (m - m / 2) 1)))).prod
        (kernelMeasure ψ)
  ⟨μU.prod (μSn.prod μSm), by infer_instance⟩

theorem coe_mcSeedProbMeasure {d : ℕ} (n m B : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) :
    (mcSeedProbMeasure n m B hn hm hψ : Measure (McSeedSpace n m B d)) =
      (Measure.pi fun _ : Fin B ↦
        (uniformOn (univ : Set (Bool × Fin n × Fin m))).prod (kernelMeasure ψ)).prod
      ((Measure.pi fun _ : Fin B ↦
        (uniformOn (univ : Set (Bool × Fin (max (n / 2) 1) ×
          Fin (max (n - n / 2) 1)))).prod (kernelMeasure ψ)).prod
       (Measure.pi fun _ : Fin B ↦
        (uniformOn (univ : Set (Bool × Fin (max (m / 2) 1) ×
          Fin (max (m - m / 2) 1)))).prod (kernelMeasure ψ))) := by
  rfl

/-- Decode a random seed `ζ : I` into the three Monte Carlo index/noise blocks. -/
def mcSeedDecode {d : ℕ} (n m B : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (ζ : I) :
    McSeedSpace n m B d :=
  @TauCeti.Probability.unitIntervalCoding (McSeedSpace n m B d) _
    (standardBorelSpace_mcSeedSpace n m B d) (nonempty_mcSeedSpace hn hm)
    (mcSeedProbMeasure n m B hn hm hψ) ζ

theorem measurable_mcSeedDecode {d : ℕ} (n m B : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) :
    Measurable (mcSeedDecode n m B hn hm hψ) :=
  @TauCeti.Probability.measurable_unitIntervalCoding (McSeedSpace n m B d) _
    (standardBorelSpace_mcSeedSpace n m B d) (nonempty_mcSeedSpace hn hm)
    (mcSeedProbMeasure n m B hn hm hψ)

theorem map_volume_mcSeedDecode {d : ℕ} (n m B : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) :
    (volume : Measure I).map (mcSeedDecode n m B hn hm hψ) =
      (mcSeedProbMeasure n m B hn hm hψ : Measure (McSeedSpace n m B d)) :=
  @TauCeti.Probability.map_volume_unitIntervalCoding (McSeedSpace n m B d) _
    (standardBorelSpace_mcSeedSpace n m B d) (nonempty_mcSeedSpace hn hm)
    (mcSeedProbMeasure n m B hn hm hψ)

/-- Monte Carlo approximation `\widehat{\dtv^h}(\Ph_n, \Qh_m; B)` evaluated on `u`. -/
def mcEstEmp {d n m B : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (u : McBlockU n m B d) : ℝ :=
  mcPairDist (empMeasure x) (empMeasure y) ψ h
    (fun k ↦ if (u k).1.1 then x (u k).1.2.1 else y (u k).1.2.2) (fun k ↦ (u k).2)

theorem mcEstEmp_def {d n m B : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (u : McBlockU n m B d) :
    mcEstEmp ψ h x y u = mcPairDist (empMeasure x) (empMeasure y) ψ h
      (fun k ↦ if (u k).1.1 then x (u k).1.2.1 else y (u k).1.2.2) (fun k ↦ (u k).2) := by
  rfl

/-- Monte Carlo approximation `\widehat{\dtv^h}(\Ph_{n/2}^{(1)}, \Ph_{n/2}^{(2)}; B)`. -/
def mcSplitEmp {d n B : ℕ} (hn : 1 ≤ n) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : McBlockS n B d) : ℝ :=
  mcPairDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h
    (fun k ↦ if (u k).1.1 then x ⟨min (u k).1.2.1.1 (n - 1), by omega⟩
      else x ⟨min (n / 2 + (u k).1.2.2.1) (n - 1), by omega⟩)
    (fun k ↦ (u k).2)

theorem mcSplitEmp_def {d n B : ℕ} (hn : 1 ≤ n) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : McBlockS n B d) :
    mcSplitEmp hn ψ h x u = mcPairDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h
      (fun k ↦ if (u k).1.1 then x ⟨min (u k).1.2.1.1 (n - 1), by omega⟩
        else x ⟨min (n / 2 + (u k).1.2.2.1) (n - 1), by omega⟩)
      (fun k ↦ (u k).2) := by
  rfl

/-- Monte Carlo `DF-UCB` from Theorem~\ref{thm:monte_carlo_ucb}. -/
def mcUCB {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (h α : ℝ)
    (z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I) : ℝ :=
  mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 +
    epsTerm n m (α / 2) + mcEpsTerm B (α / 2)

theorem mcUCB_def {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (h α : ℝ)
    (z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I) :
    mcUCB (B := B) hn hm hψ h α z =
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 +
        epsTerm n m (α / 2) + mcEpsTerm B (α / 2) := by
  rfl

/-- Monte Carlo `DF-LCB` from Theorem~\ref{thm:monte_carlo_ucb} (extended version). -/
def mcLCB {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (h α : ℝ)
    (z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I) : ℝ :=
  let s := mcSeedDecode n m B hn hm hψ z.2
  if 2 ≤ n ∧ 2 ≤ m then
    max (mcEstEmp ψ h z.1.1 z.1.2 s.1 - mcSplitEmp hn ψ h z.1.1 s.2.1 -
      mcSplitEmp hm ψ h z.1.2 s.2.2 - 3 * epsTerm (n - 1) (m - 1) (α / 2) -
      √3 * mcEpsTerm B (α / 2)) 0
  else 0

theorem mcLCB_def {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (h α : ℝ)
    (z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I) :
    mcLCB (B := B) hn hm hψ h α z =
      let s := mcSeedDecode n m B hn hm hψ z.2
      if 2 ≤ n ∧ 2 ≤ m then
        max (mcEstEmp ψ h z.1.1 z.1.2 s.1 - mcSplitEmp hn ψ h z.1.1 s.2.1 -
          mcSplitEmp hm ψ h z.1.2 s.2.2 - 3 * epsTerm (n - 1) (m - 1) (α / 2) -
          √3 * mcEpsTerm B (α / 2)) 0
      else 0 := by
  rfl

/-- Monotonized Monte Carlo estimate `\widehat{\dtv^{h, \mathrm{up}}}(\Ph_n, \Qh_m; B)`. -/
def mcMonotonizedUp {d n m B : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (u : McBlockU n m B d) : ℝ :=
  sSup { r : ℝ | ∃ h1 : ℝ, h ≤ h1 ∧ r = mcEstEmp ψ h1 x y u }

theorem mcMonotonizedUp_def {d n m B : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (u : McBlockU n m B d) :
    mcMonotonizedUp ψ h x y u =
      sSup { r : ℝ | ∃ h1 : ℝ, h ≤ h1 ∧ r = mcEstEmp ψ h1 x y u } := by
  rfl

/-- Combined Monte Carlo, bandwidth-adaptive, and uniform-in-bandwidth `DF-UCB` from
Theorem~\ref{thm:UCB_and_LCB_monotonized_TV}. -/
def monotonizedAdaptiveUCB {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h α : ℝ)
    (z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I) : ℝ :=
  let α' := α / (2 * (min n m : ℝ))
  mcMonotonizedUp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 +
    √(monotonizedEmpSigma ψ h z.1.1 z.1.2) * r1Const α' +
    (min n m : ℝ)⁻¹ * adaptiveConst α' + mcEpsTerm B α' + (min n m : ℝ)⁻¹

theorem monotonizedAdaptiveUCB_def {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h α : ℝ)
    (z : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I) :
    monotonizedAdaptiveUCB (B := B) hn hm hψ h α z =
      let α' := α / (2 * (min n m : ℝ))
      mcMonotonizedUp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 +
        √(monotonizedEmpSigma ψ h z.1.1 z.1.2) * r1Const α' +
        (min n m : ℝ)⁻¹ * adaptiveConst α' + mcEpsTerm B α' + (min n m : ℝ)⁻¹ := by
  rfl

end MonteCarloEstimators

end Papers.arxiv_2602_05862
