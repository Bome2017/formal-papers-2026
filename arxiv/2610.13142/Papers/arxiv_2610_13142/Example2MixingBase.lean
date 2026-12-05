module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.MG1BusyPeriod
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Queueing.LindleyRecursion
import PaperLib.Probability.Queueing.LindleyRegeneration
import PaperLib.Probability.Queueing.PollaczekKhinchin
import PaperLib.Probability.Queueing.StationaryLindley
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Coupled $M+M/GI/1$ Driving Space, PASTA Identity, and Regenerative Cycle Bridge

This module establishes the foundational probability space, coupled Lindley/sojourn trajectories,
PASTA stationary sojourn identity, regenerative stopping-time filtration, strong Markov shift, and
Kac zero-mean cycle identity used in the $M+M/GI/1$ mixing analysis under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13142.mg1EpochStepSpace`,
  `Papers.arxiv_2610_13142.mg1BaseLaw`:
  canonical unit-rate service/interarrival driving path space $\mathbb{N} \to \mathbb{R} \times
  \mathbb{R}$ and product probability law $\bigotimes_{m \in \mathbb{N}} (\mu_H \otimes
  \mathrm{Exp}(1))$.
* `Papers.arxiv_2610_13142.mg1WaitFromWait`,
  `Papers.arxiv_2610_13142.mg1SojournFromWait`,
  `Papers.arxiv_2610_13142.mg1WaitFromDelay`,
  `Papers.arxiv_2610_13142.mg1SojournFromDelay`:
  coupled $M/GI/1$ waiting-time and sojourn-time sequences at total arrival rate $\Lambda$
  started either from initial waiting time $w_1$ or from initial packet delay $D_0 = d_0$.
* `Papers.arxiv_2610_13142.integral_exp_neg_mg1SojournLaw_totalRate`:
  PASTA stationary sojourn identity
  $\mathbb{E}[e^{-(\lambda + \lambda_{\mathrm{bg}}) D}] = 1 - (\lambda + \lambda_{\mathrm{bg}})
  \mathbb{E}[H]$.
* `Papers.arxiv_2610_13142.mg1StationarySojournMean`,
  `Papers.arxiv_2610_13142.mg1CenteredEmpiricalFromWait`,
  `Papers.arxiv_2610_13142.mg1CenteredEmpiricalFromDelay`:
  stationary sojourn expectation and centered empirical averages over $n$ observations.
* `Papers.arxiv_2610_13142.prefixFiltration`,
  `Papers.arxiv_2610_13142.mg1RegenTop`,
  `Papers.arxiv_2610_13142.mg1RegenNat`,
  `Papers.arxiv_2610_13142.shiftAtRegen`,
  `Papers.arxiv_2610_13142.mg1CycleLen`,
  `Papers.arxiv_2610_13142.mg1CycleSum`,
  `Papers.arxiv_2610_13142.integral_mg1CycleSum_zero_eq_zero`:
  regenerative stopping-time filtration, shift invariance and independence across regeneration
  epochs, cycle sums/lengths, and Kac's zero-mean identity for ordinary centered cycles.

## Source correspondence

* `arXiv:2610.13142v1`, Section IV-B:
  PASTA stationary sojourn identity $1 - (\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H] =
  \mathbb{E}[e^{-(\lambda + \lambda_{\mathrm{bg}})D}]$.
* `arXiv:2610.13142v1`, Appendix C, Lemma 12:
  coupled driving sequence, regenerative epochs, strong Markov property, and Kac cycle centering.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_13142

/-! ### 1. Driving Epoch Space, Coupled Sojourn Sequences, and Stationary Identity -/

/-- Canonical driving step space $\mathbb{N} \to \mathbb{R} \times \mathbb{R}$ carrying
independent service-time and unit-rate exponential interarrival primitives. -/
abbrev mg1EpochStepSpace : Type := ℕ → ℝ × ℝ

/-- Product probability law $\bigotimes_{m \in \mathbb{N}} (\mu_H \otimes \mathrm{Exp}(1))$ on
`mg1EpochStepSpace`. -/
def mg1BaseLaw (μH : Measure ℝ) : Measure mg1EpochStepSpace :=
  Measure.infinitePi fun _ : ℕ ↦ μH.prod (expMeasure 1)

/-- Unapplied characterization of `mg1BaseLaw`. -/
theorem mg1BaseLaw_def (μH : Measure ℝ) :
    mg1BaseLaw μH = Measure.infinitePi fun _ : ℕ ↦ μH.prod (expMeasure 1) := by rfl

/-- `mg1BaseLaw μH` is a probability measure whenever `μH` is a probability measure. -/
theorem isProbabilityMeasure_mg1BaseLaw (μH : Measure ℝ) [IsProbabilityMeasure μH] :
    IsProbabilityMeasure (mg1BaseLaw μH) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [mg1BaseLaw_def]; infer_instance

private local instance instIsProbabilityMeasureMg1BaseLaw
    (μH : Measure ℝ) [IsProbabilityMeasure μH] : IsProbabilityMeasure (mg1BaseLaw μH) :=
  isProbabilityMeasure_mg1BaseLaw μH

/-- Coupled $M/GI/1$ waiting-time sequence at arrival rate $\Lambda$ started from initial
waiting time $w_1$. -/
def mg1WaitFromWait (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) : ℝ :=
  lindleyWait w₁ (fun j ↦ max 0 (u j).1) (fun j ↦ max 0 (u j).2 / Λ) m

/-- Unapplied characterization of `mg1WaitFromWait`. -/
theorem mg1WaitFromWait_def (w₁ Λ : ℝ) (u : mg1EpochStepSpace) :
    mg1WaitFromWait w₁ Λ u =
      lindleyWait w₁ (fun j ↦ max 0 (u j).1) (fun j ↦ max 0 (u j).2 / Λ) := by rfl

/-- Pointwise evaluation of `mg1WaitFromWait`. -/
@[simp] theorem mg1WaitFromWait_apply (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1WaitFromWait w₁ Λ u m =
      lindleyWait w₁ (fun j ↦ max 0 (u j).1) (fun j ↦ max 0 (u j).2 / Λ) m := by rfl

/-- Initial value `mg1WaitFromWait w₁ Λ u 0 = w₁`. -/
theorem mg1WaitFromWait_zero (w₁ Λ : ℝ) (u : mg1EpochStepSpace) :
    mg1WaitFromWait w₁ Λ u 0 = w₁ := by rfl

/-- One-step Lindley recursion for `mg1WaitFromWait`. -/
theorem mg1WaitFromWait_succ (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1WaitFromWait w₁ Λ u (m + 1) =
      max 0 (mg1WaitFromWait w₁ Λ u m + max 0 (u m).1 - max 0 (u m).2 / Λ) := by rfl

/-- Nonnegativity of `mg1WaitFromWait` when `0 ≤ w₁`. -/
theorem mg1WaitFromWait_nonneg {w₁ : ℝ} (hw₁ : 0 ≤ w₁) (Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    0 ≤ mg1WaitFromWait w₁ Λ u m :=
  lindleyWait_nonneg hw₁ _ _ m

/-- Joint measurability of `mg1WaitFromWait` in `(w₁, Λ, u)`. -/
theorem measurable_mg1WaitFromWait_tuple (m : ℕ) :
    Measurable (fun p : ℝ × ℝ × mg1EpochStepSpace ↦ mg1WaitFromWait p.1 p.2.1 p.2.2 m) :=
  measurable_lindleyWait measurable_fst
    (fun k _ ↦ measurable_const.max (((measurable_pi_apply k).comp measurable_snd.snd).fst))
    (fun k _ ↦ (measurable_const.max (((measurable_pi_apply k).comp measurable_snd.snd).snd)).div
      measurable_snd.fst)

/-- Measurability of `u ↦ mg1WaitFromWait w₁ Λ u m`. -/
theorem measurable_mg1WaitFromWait (w₁ Λ : ℝ) (m : ℕ) :
    Measurable (fun u : mg1EpochStepSpace ↦ mg1WaitFromWait w₁ Λ u m) :=
  (measurable_mg1WaitFromWait_tuple m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Coupled $M/GI/1$ sojourn-time sequence $D_m = W_m + H_m$ at arrival rate $\Lambda$ started
from initial waiting time $w_1$. -/
def mg1SojournFromWait (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) : ℝ :=
  mg1WaitFromWait w₁ Λ u m + max 0 (u m).1

/-- Unapplied characterization of `mg1SojournFromWait`. -/
theorem mg1SojournFromWait_def (w₁ Λ : ℝ) (u : mg1EpochStepSpace) :
    mg1SojournFromWait w₁ Λ u = fun m ↦ mg1WaitFromWait w₁ Λ u m + max 0 (u m).1 := by rfl

/-- Pointwise evaluation of `mg1SojournFromWait`. -/
theorem mg1SojournFromWait_apply (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1SojournFromWait w₁ Λ u m = mg1WaitFromWait w₁ Λ u m + max 0 (u m).1 := by rfl

/-- Nonnegativity of `mg1SojournFromWait` when `0 ≤ w₁`. -/
theorem mg1SojournFromWait_nonneg {w₁ : ℝ} (hw₁ : 0 ≤ w₁) (Λ : ℝ) (u : mg1EpochStepSpace)
    (m : ℕ) : 0 ≤ mg1SojournFromWait w₁ Λ u m :=
  add_nonneg (mg1WaitFromWait_nonneg hw₁ Λ u m) (le_max_left 0 _)

/-- Joint measurability of `mg1SojournFromWait` in `(w₁, Λ, u)`. -/
theorem measurable_mg1SojournFromWait_tuple (m : ℕ) :
    Measurable (fun p : ℝ × ℝ × mg1EpochStepSpace ↦ mg1SojournFromWait p.1 p.2.1 p.2.2 m) :=
  (measurable_mg1WaitFromWait_tuple m).add
    (measurable_const.max (((measurable_pi_apply m).comp measurable_snd.snd).fst))

/-- Measurability of `u ↦ mg1SojournFromWait w₁ Λ u m`. -/
theorem measurable_mg1SojournFromWait (w₁ Λ : ℝ) (m : ℕ) :
    Measurable (fun u : mg1EpochStepSpace ↦ mg1SojournFromWait w₁ Λ u m) :=
  (measurable_mg1SojournFromWait_tuple m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Coupled $M/GI/1$ waiting-time sequence at arrival rate $\Lambda$ started from initial packet
delay $D_0 = d_0$, where coordinate `u 0` drives the interarrival time before packet `1` and
`u (j + 1)` drives subsequent arrivals. -/
def mg1WaitFromDelay (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) : ℝ :=
  lindleyWait (max 0 (d₀ - (u 0).2 / Λ))
    (fun j ↦ max 0 (u (j + 1)).1) (fun j ↦ max 0 (u (j + 1)).2 / Λ) m

/-- Unapplied characterization of `mg1WaitFromDelay`. -/
theorem mg1WaitFromDelay_def (d₀ Λ : ℝ) (u : mg1EpochStepSpace) :
    mg1WaitFromDelay d₀ Λ u =
      lindleyWait (max 0 (d₀ - (u 0).2 / Λ))
        (fun j ↦ max 0 (u (j + 1)).1) (fun j ↦ max 0 (u (j + 1)).2 / Λ) := by rfl

/-- Pointwise evaluation of `mg1WaitFromDelay`. -/
@[simp] theorem mg1WaitFromDelay_apply (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1WaitFromDelay d₀ Λ u m =
      lindleyWait (max 0 (d₀ - (u 0).2 / Λ))
        (fun j ↦ max 0 (u (j + 1)).1) (fun j ↦ max 0 (u (j + 1)).2 / Λ) m := by rfl

/-- Relation between delay-started and wait-started waiting-time sequences. -/
theorem mg1WaitFromDelay_eq_mg1WaitFromWait (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1WaitFromDelay d₀ Λ u m =
      mg1WaitFromWait (max 0 (d₀ - (u 0).2 / Λ)) Λ (fun j ↦ u (j + 1)) m := by rfl

/-- Nonnegativity of `mg1WaitFromDelay`. -/
theorem mg1WaitFromDelay_nonneg (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    0 ≤ mg1WaitFromDelay d₀ Λ u m :=
  lindleyWait_nonneg (le_max_left 0 _) _ _ m

/-- Joint measurability of `mg1WaitFromDelay` in `(d₀, Λ, u)`. -/
theorem measurable_mg1WaitFromDelay_tuple (m : ℕ) :
    Measurable (fun p : ℝ × ℝ × mg1EpochStepSpace ↦ mg1WaitFromDelay p.1 p.2.1 p.2.2 m) :=
  (measurable_mg1WaitFromWait_tuple m).comp
    ((measurable_const.max (measurable_fst.sub
      ((((measurable_pi_apply 0).comp measurable_snd.snd).snd).div measurable_snd.fst))).prodMk
      (measurable_snd.fst.prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (j + 1)).comp measurable_snd.snd)))

/-- Measurability of `u ↦ mg1WaitFromDelay d₀ Λ u m`. -/
theorem measurable_mg1WaitFromDelay (d₀ Λ : ℝ) (m : ℕ) :
    Measurable (fun u : mg1EpochStepSpace ↦ mg1WaitFromDelay d₀ Λ u m) :=
  (measurable_mg1WaitFromDelay_tuple m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Coupled $M/GI/1$ sojourn-time sequence $D_{m+1} = W_{m+1} + H_{m+1}$ at arrival rate
$\Lambda$ started from initial packet delay $D_0 = d_0$. -/
def mg1SojournFromDelay (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) : ℝ :=
  mg1WaitFromDelay d₀ Λ u m + max 0 (u (m + 1)).1

/-- Unapplied characterization of `mg1SojournFromDelay`. -/
theorem mg1SojournFromDelay_def (d₀ Λ : ℝ) (u : mg1EpochStepSpace) :
    mg1SojournFromDelay d₀ Λ u =
      fun m ↦ mg1WaitFromDelay d₀ Λ u m + max 0 (u (m + 1)).1 := by rfl

/-- Pointwise evaluation of `mg1SojournFromDelay`. -/
theorem mg1SojournFromDelay_apply (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1SojournFromDelay d₀ Λ u m = mg1WaitFromDelay d₀ Λ u m + max 0 (u (m + 1)).1 := by rfl

/-- Relation between delay-started and wait-started sojourn-time sequences. -/
theorem mg1SojournFromDelay_eq_mg1SojournFromWait (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1SojournFromDelay d₀ Λ u m =
      mg1SojournFromWait (max 0 (d₀ - (u 0).2 / Λ)) Λ (fun j ↦ u (j + 1)) m := by rfl

/-- Nonnegativity of `mg1SojournFromDelay`. -/
theorem mg1SojournFromDelay_nonneg (d₀ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    0 ≤ mg1SojournFromDelay d₀ Λ u m :=
  add_nonneg (mg1WaitFromDelay_nonneg d₀ Λ u m) (le_max_left 0 _)

/-- Joint measurability of `mg1SojournFromDelay` in `(d₀, Λ, u)`. -/
theorem measurable_mg1SojournFromDelay_tuple (m : ℕ) :
    Measurable (fun p : ℝ × ℝ × mg1EpochStepSpace ↦ mg1SojournFromDelay p.1 p.2.1 p.2.2 m) :=
  (measurable_mg1WaitFromDelay_tuple m).add
    (measurable_const.max (((measurable_pi_apply (m + 1)).comp measurable_snd.snd).fst))

/-- Measurability of `u ↦ mg1SojournFromDelay d₀ Λ u m`. -/
theorem measurable_mg1SojournFromDelay (d₀ Λ : ℝ) (m : ℕ) :
    Measurable (fun u : mg1EpochStepSpace ↦ mg1SojournFromDelay d₀ Λ u m) :=
  (measurable_mg1SojournFromDelay_tuple m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- **PASTA stationary sojourn identity** for the $M+M/GI/1$ queue at total arrival rate
$\lambda + \lambda_{\mathrm{bg}} > 0$: under stability $\rho(\lambda + \lambda_{\mathrm{bg}},
\mu_H) < 1$,
$\mathbb{E}[e^{-(\lambda + \lambda_{\mathrm{bg}}) D}] =
1 - (\lambda + \lambda_{\mathrm{bg}}) \mathbb{E}[H]$. -/
theorem integral_exp_neg_mg1SojournLaw_totalRate {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) {lam lamBg : ℝ}
    (hpos : 0 < lam + lamBg) (hrho : mg1TrafficIntensity (lam + lamBg) μH < 1) :
    ∫ d, Real.exp (-((lam + lamBg) * d)) ∂(mg1SojournLaw (lam + lamBg) μH) =
      1 - (lam + lamBg) * ∫ s, s ∂μH := by
  have h1 := serviceLaplace_mg1SojournLaw_self hsupp hpos hH hrho
  rwa [serviceLaplace_apply, mg1TrafficIntensity_def] at h1

/-- Stationary expectation $\mathbb{E}_\Lambda[g(D)]$ under `mg1SojournLaw Λ μH`. -/
def mg1StationarySojournMean (μH : Measure ℝ) (Λ : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ d, g d ∂(mg1SojournLaw Λ μH)

/-- Unapplied characterization of `mg1StationarySojournMean`. -/
theorem mg1StationarySojournMean_def (μH : Measure ℝ) (Λ : ℝ) :
    mg1StationarySojournMean μH Λ = fun g ↦ ∫ d, g d ∂(mg1SojournLaw Λ μH) := by rfl

/-- Pointwise evaluation of `mg1StationarySojournMean`. -/
@[simp] theorem mg1StationarySojournMean_apply (μH : Measure ℝ) (Λ : ℝ) (g : ℝ → ℝ) :
    mg1StationarySojournMean μH Λ g = ∫ d, g d ∂(mg1SojournLaw Λ μH) := by rfl

/-- Centered empirical average $\frac{1}{n} \sum_{m=0}^{n-1} (g(D_m) - \mathbb{E}_\Lambda[g(D)])$
started from initial waiting time $w_1$. -/
def mg1CenteredEmpiricalFromWait (μH : Measure ℝ) (w₁ Λ : ℝ) (g : ℝ → ℝ) (n : ℕ)
    (u : mg1EpochStepSpace) : ℝ :=
  (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
    (g (mg1SojournFromWait w₁ Λ u m) - mg1StationarySojournMean μH Λ g)

/-- Unapplied characterization of `mg1CenteredEmpiricalFromWait`. -/
theorem mg1CenteredEmpiricalFromWait_def (μH : Measure ℝ) (w₁ Λ : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    mg1CenteredEmpiricalFromWait μH w₁ Λ g n = fun u ↦
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        (g (mg1SojournFromWait w₁ Λ u m) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Pointwise evaluation of `mg1CenteredEmpiricalFromWait`. -/
theorem mg1CenteredEmpiricalFromWait_apply (μH : Measure ℝ) (w₁ Λ : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (u : mg1EpochStepSpace) :
    mg1CenteredEmpiricalFromWait μH w₁ Λ g n u =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        (g (mg1SojournFromWait w₁ Λ u m) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Centered empirical average $\frac{1}{n} \sum_{m=0}^{n-1}
(g(D_{m+1}) - \mathbb{E}_\Lambda[g(D)])$ started from initial packet delay $D_0 = d_0$. -/
def mg1CenteredEmpiricalFromDelay (μH : Measure ℝ) (d₀ Λ : ℝ) (g : ℝ → ℝ) (n : ℕ)
    (u : mg1EpochStepSpace) : ℝ :=
  (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
    (g (mg1SojournFromDelay d₀ Λ u m) - mg1StationarySojournMean μH Λ g)

/-- Unapplied characterization of `mg1CenteredEmpiricalFromDelay`. -/
theorem mg1CenteredEmpiricalFromDelay_def (μH : Measure ℝ) (d₀ Λ : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    mg1CenteredEmpiricalFromDelay μH d₀ Λ g n = fun u ↦
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        (g (mg1SojournFromDelay d₀ Λ u m) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Pointwise evaluation of `mg1CenteredEmpiricalFromDelay`. -/
theorem mg1CenteredEmpiricalFromDelay_apply (μH : Measure ℝ) (d₀ Λ : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (u : mg1EpochStepSpace) :
    mg1CenteredEmpiricalFromDelay μH d₀ Λ g n u =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        (g (mg1SojournFromDelay d₀ Λ u m) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Reduction of delay-started centered empirical average to wait-started empirical average via the
one-step coordinate shift. -/
theorem mg1CenteredEmpiricalFromDelay_eq_fromWait (μH : Measure ℝ) (d₀ Λ : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (u : mg1EpochStepSpace) :
    mg1CenteredEmpiricalFromDelay μH d₀ Λ g n u =
      mg1CenteredEmpiricalFromWait μH (max 0 (d₀ - (u 0).2 / Λ)) Λ g n
        (fun j ↦ u (j + 1)) := by rfl

/-! ### 2. Regenerative Filtration, Stopping-Time Shift, and Cycle Structure -/

private lemma map_max_zero_eq_self {μH : Measure ℝ} (hsupp : μH (Set.Iio 0) = 0) :
    μH.map (fun s : ℝ ↦ max 0 s) = μH := by
  have hnn : ∀ᵐ s ∂μH, 0 ≤ s := by
    rw [ae_iff, show {s : ℝ | ¬ (0 : ℝ) ≤ s} = Set.Iio 0 by ext s; simp]; exact hsupp
  exact (Measure.map_congr (hnn.mono fun s hs ↦ max_eq_right hs)).trans Measure.map_id

private lemma map_coupledMG1Step {μH : Measure ℝ}
    (hsupp : μH (Set.Iio 0) = 0) {Λ : ℝ} (hΛ : 0 < Λ) :
    (μH.prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ max 0 p.1 - max 0 p.2 / Λ) =
      mg1IncrementLaw Λ μH := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmapE : (expMeasure 1).map (fun e : ℝ ↦ max 0 e / Λ) = expMeasure Λ := by
    have hae : (fun e : ℝ ↦ max 0 e / Λ) =ᵐ[expMeasure 1] (Λ⁻¹ * ·) :=
      (ae_pos_expMeasure 1).mono fun e he ↦ by
        dsimp only
        rw [max_eq_right he.le, div_eq_inv_mul]
    rw [Measure.map_congr hae, expMeasure_map_const_mul (inv_pos.mpr hΛ), div_inv_eq_mul, one_mul]
  have hprod : (μH.prod (expMeasure 1)).map
      (Prod.map (fun s : ℝ ↦ max 0 s) (fun e : ℝ ↦ max 0 e / Λ)) =
      μH.prod (expMeasure Λ) := by
    rw [← Measure.map_prod_map μH (expMeasure 1) (by fun_prop) (by fun_prop),
      map_max_zero_eq_self hsupp, hmapE]
  rw [mg1IncrementLaw_def, ← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma mg1WaitFromWait_eq_zero_interarrival (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (m : ℕ) :
    mg1WaitFromWait w₁ Λ u m =
      lindleyWait w₁ (fun j ↦ max 0 (u j).1 - max 0 (u j).2 / Λ) (fun _ ↦ 0) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [mg1WaitFromWait_succ, lindleyWait_succ, ih]; congr 1; ring

/-- Sample-path waiting-time trajectory $m \mapsto W_m(u)$ started from $w_1$ at rate $\Lambda$. -/
def mg1WaitPath (w₁ Λ : ℝ) (u : mg1EpochStepSpace) : ℕ → ℝ :=
  fun n ↦ mg1WaitFromWait w₁ Λ u n

/-- Unapplied characterization of `mg1WaitPath`. -/
theorem mg1WaitPath_def (w₁ Λ : ℝ) :
    mg1WaitPath w₁ Λ = fun u n ↦ mg1WaitFromWait w₁ Λ u n := by rfl

/-- Pointwise evaluation of `mg1WaitPath`. -/
theorem mg1WaitPath_apply (w₁ Λ : ℝ) (u : mg1EpochStepSpace) (n : ℕ) :
    mg1WaitPath w₁ Λ u n = mg1WaitFromWait w₁ Λ u n := by rfl

/-- Measurability of `mg1WaitPath w₁ Λ`. -/
theorem measurable_mg1WaitPath (w₁ Λ : ℝ) : Measurable (mg1WaitPath w₁ Λ) :=
  measurable_pi_iff.mpr (measurable_mg1WaitFromWait w₁ Λ)

/-- Law identification of `mg1WaitPath w₁ Λ` under `mg1BaseLaw μH` with the stationary-increment
Lindley Markov chain started from `Measure.dirac w₁`. -/
theorem hasLaw_mg1WaitFromWait_markovChainLaw {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    let _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) :=
      isProbabilityMeasure_mg1IncrementLaw hΛ
    HasLaw (mg1WaitPath w₁ Λ)
      (markovChainLaw (Measure.dirac w₁) (lindleyKernel (mg1IncrementLaw Λ μH)))
      (mg1BaseLaw μH) := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) := isProbabilityMeasure_mg1IncrementLaw hΛ
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let stepFn (p : ℝ × ℝ) : ℝ := max 0 p.1 - max 0 p.2 / Λ
  have hstep_meas : Measurable stepFn := by fun_prop
  have hind_coord : iIndepFun (fun n (u : mg1EpochStepSpace) ↦ u n) (mg1BaseLaw μH) := by
    rw [mg1BaseLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw0 : HasLaw (fun u : mg1EpochStepSpace ↦ fun m : ℕ ↦
        lindleyWait w₁ (fun j ↦ stepFn (u j)) (fun _ ↦ 0) m)
      (markovChainLaw (Measure.dirac w₁) (lindleyKernel (mg1IncrementLaw Λ μH)))
      (mg1BaseLaw μH) := by
    refine hasLaw_lindleyWait_markovChainLaw measurable_const ⟨aemeasurable_const, by simp⟩
      (fun n ↦ hstep_meas.comp (measurable_pi_apply n))
      (hind_coord.comp (fun _ ↦ stepFn) (fun _ ↦ hstep_meas)) (fun n ↦ ?_)
      (indepFun_const_left w₁ _)
    refine ⟨(hstep_meas.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
    change (mg1BaseLaw μH).map (stepFn ∘ fun u : mg1EpochStepSpace ↦ u n) = _
    rw [← Measure.map_map hstep_meas (measurable_pi_apply n), mg1BaseLaw_def,
      (measurePreserving_eval_infinitePi _ n).map_eq]
    exact map_coupledMG1Step hsupp hΛ
  rwa [show mg1WaitPath w₁ Λ = _ from funext fun u ↦ funext
    (mg1WaitFromWait_eq_zero_interarrival w₁ Λ u)]

/-- Natural coordinate filtration generated by the driving coordinates `(u j)` for `j < m`. -/
def prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace mg1EpochStepSpace)
    where
  seq m := blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Finset.range m : Set ℕ)
  mono' _ _ hle := blockSigma_mono (Finset.coe_subset.mpr (Finset.range_mono hle))
  le' _ := blockSigma_le _ fun j _ ↦ measurable_pi_apply j

/-- Explicit characterization of the `m`-th $\sigma$-algebra in `prefixFiltration`. -/
theorem prefixFiltration_apply (m : ℕ) :
    prefixFiltration m =
      blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Finset.range m : Set ℕ) := by rfl

private lemma measurable_finset_sum_at {α : Type*} (m : MeasurableSpace α) (s : Finset ℕ)
    {f : ℕ → α → ℝ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@measurable_const ℝ α _ m 0]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_coord_prefixFiltration {j m : ℕ} (hjm : j < m) :
    Measurable[prefixFiltration m] (fun u : mg1EpochStepSpace ↦ u j) :=
  measurable_blockSigma_of_mem (Z := fun i (u : mg1EpochStepSpace) ↦ u i)
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hjm))

private lemma measurable_mg1WaitFromWait_prefixFiltration (w₁ Λ : ℝ) (m : ℕ) :
    Measurable[prefixFiltration m] (fun u : mg1EpochStepSpace ↦ mg1WaitFromWait w₁ Λ u m) := by
  induction m with
  | zero => exact @measurable_const _ _ _ (prefixFiltration 0) w₁
  | succ m ih =>
    have hu := measurable_coord_prefixFiltration (Nat.lt_succ_self m)
    let c0 : mg1EpochStepSpace → ℝ := fun _ ↦ 0
    have hc0 : Measurable[prefixFiltration (m + 1)] c0 :=
      @measurable_const ℝ mg1EpochStepSpace _ (prefixFiltration (m + 1)) 0
    exact hc0.max (((ih.mono (prefixFiltration.mono (Nat.le_succ m)) le_rfl).add
      (hc0.max (measurable_fst.comp hu))).sub ((hc0.max (measurable_snd.comp hu)).div_const Λ))

private lemma measurable_mg1SojournFromWait_prefixFiltration (w₁ Λ : ℝ) {j m : ℕ} (hjm : j < m) :
    Measurable[prefixFiltration m]
      (fun u : mg1EpochStepSpace ↦ mg1SojournFromWait w₁ Λ u j) := by
  let c0 : mg1EpochStepSpace → ℝ := fun _ ↦ 0
  have hc0 : Measurable[prefixFiltration m] c0 :=
    @measurable_const ℝ mg1EpochStepSpace _ (prefixFiltration m) 0
  exact ((measurable_mg1WaitFromWait_prefixFiltration w₁ Λ j).mono
    (prefixFiltration.mono hjm.le) le_rfl).add
    (hc0.max (measurable_fst.comp (measurable_coord_prefixFiltration hjm)))

/-- `WithTop ℕ`-valued $k$-th positive zero-hitting regeneration time of `mg1WaitPath w₁ Λ`. -/
def mg1RegenTop (w₁ Λ : ℝ) (k : ℕ) (u : mg1EpochStepSpace) : WithTop ℕ :=
  lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) k (mg1WaitPath w₁ Λ u)

/-- Unapplied characterization of `mg1RegenTop`. -/
theorem mg1RegenTop_def (w₁ Λ : ℝ) (k : ℕ) :
    mg1RegenTop w₁ Λ k =
      fun u ↦ lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) k (mg1WaitPath w₁ Λ u) := by rfl

/-- Pointwise evaluation of `mg1RegenTop`. -/
theorem mg1RegenTop_apply (w₁ Λ : ℝ) (k : ℕ) (u : mg1EpochStepSpace) :
    mg1RegenTop w₁ Λ k u =
      lindleyRegenTimeWithTop (fun n (y : ℕ → ℝ) ↦ y n) k (mg1WaitPath w₁ Λ u) := by rfl

/-- `ℕ`-valued $k$-th positive zero-hitting regeneration time of `mg1WaitPath w₁ Λ`. -/
def mg1RegenNat (w₁ Λ : ℝ) (k : ℕ) (u : mg1EpochStepSpace) : ℕ :=
  lindleyRegenTime (fun n (y : ℕ → ℝ) ↦ y n) k (mg1WaitPath w₁ Λ u)

/-- Unapplied characterization of `mg1RegenNat`. -/
theorem mg1RegenNat_def (w₁ Λ : ℝ) (k : ℕ) :
    mg1RegenNat w₁ Λ k =
      fun u ↦ lindleyRegenTime (fun n (y : ℕ → ℝ) ↦ y n) k (mg1WaitPath w₁ Λ u) := by rfl

/-- Pointwise evaluation of `mg1RegenNat`. -/
theorem mg1RegenNat_apply (w₁ Λ : ℝ) (k : ℕ) (u : mg1EpochStepSpace) :
    mg1RegenNat w₁ Λ k u =
      lindleyRegenTime (fun n (y : ℕ → ℝ) ↦ y n) k (mg1WaitPath w₁ Λ u) := by rfl

private lemma measurable_mg1RegenTop (w₁ Λ : ℝ) (k : ℕ) : Measurable (mg1RegenTop w₁ Λ k) :=
  (measurable_lindleyRegenTimeWithTop measurable_pi_apply k).comp (measurable_mg1WaitPath w₁ Λ)

private lemma measurable_mg1RegenNat (w₁ Λ : ℝ) (k : ℕ) : Measurable (mg1RegenNat w₁ Λ k) :=
  (measurable_lindleyRegenTime measurable_pi_apply k).comp (measurable_mg1WaitPath w₁ Λ)

private lemma preimage_piLE_measurableSet_prefixFiltration (w₁ Λ : ℝ) (m : ℕ)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) m] E) :
    MeasurableSet[prefixFiltration m] (mg1WaitPath w₁ Λ ⁻¹' E) := by
  rw [Filtration.piLE_eq_comap_frestrictLe m] at hE
  obtain ⟨A, hA_meas, rfl⟩ := hE
  have hmap : Measurable[prefixFiltration m]
      (fun u : mg1EpochStepSpace ↦ Preorder.frestrictLe m (mg1WaitPath w₁ Λ u)) := by
    let _ : MeasurableSpace mg1EpochStepSpace := prefixFiltration m
    exact measurable_pi_iff.mpr fun i ↦
      (measurable_mg1WaitFromWait_prefixFiltration w₁ Λ i.1).mono
        (prefixFiltration.mono (Finset.mem_Iic.mp i.2)) le_rfl
  exact hmap hA_meas

/-- Stopping-time property of `mg1RegenTop w₁ Λ k` with respect to `prefixFiltration`. -/
theorem isStoppingTime_mg1RegenTop (w₁ Λ : ℝ) (k : ℕ) :
    IsStoppingTime prefixFiltration (mg1RegenTop w₁ Λ k) := fun m ↦
  preimage_piLE_measurableSet_prefixFiltration w₁ Λ m
    (isStoppingTime_lindleyRegenTimeWithTop k m)

/-- Monotonicity of `mg1RegenTop w₁ Λ k` in the regeneration index `k`. -/
theorem mg1RegenTop_mono (w₁ Λ : ℝ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (u : mg1EpochStepSpace) :
    mg1RegenTop w₁ Λ k₁ u ≤ mg1RegenTop w₁ Λ k₂ u := by
  rw [mg1RegenTop, mg1RegenTop, lindleyRegenTimeWithTop_def, lindleyRegenTimeWithTop_def]
  exact add_le_add_left (successiveVisit_monotone _ _ _ hle) 1

/-- Almost-sure finiteness of all regeneration epochs `mg1RegenTop w₁ Λ k` under subcritical
traffic intensity $\rho(\Lambda, \mu_H) < 1$. -/
theorem ae_mg1RegenTop_ne_top {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) :
    ∀ᵐ u ∂mg1BaseLaw μH, ∀ k : ℕ, mg1RegenTop w₁ Λ k u ≠ ⊤ := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) := isProbabilityMeasure_mg1IncrementLaw hΛ
  have hlaw := hasLaw_mg1WaitFromWait_markovChainLaw hsupp w₁ hΛ
  have hae_mc := ae_lindleyRegenTimeWithTop_ne_top (ν := Measure.dirac w₁)
    (integrable_id_mg1IncrementLaw hΛ hH) (integral_id_mg1IncrementLaw_neg hΛ hH hrho)
  let S : Set (ℕ → ℝ) := {y | ∀ k : ℕ, lindleyRegenTimeWithTop (fun n y ↦ y n) k y ≠ ⊤}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ k : ℕ, {y | lindleyRegenTimeWithTop (fun n y ↦ y n) k y ≠ ⊤} by
      ext y; simp [S]]
    exact MeasurableSet.iInter fun k ↦ (measurable_lindleyRegenTimeWithTop measurable_pi_apply k)
      (measurableSet_singleton (⊤ : WithTop ℕ)).compl
  have hcompl : (mg1BaseLaw μH) (mg1WaitPath w₁ Λ ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_mg1WaitPath w₁ Λ) hS_meas.compl, hlaw.map_eq]
    exact ae_iff.mp hae_mc
  rw [ae_iff]
  convert hcompl using 2
  ext u
  simp [S, mg1RegenTop]

/-- Pathwise coordinate shift to the $k$-th regeneration epoch `mg1RegenNat w₁ Λ k u`. -/
def shiftAtRegen (w₁ Λ : ℝ) (k : ℕ) (u : mg1EpochStepSpace) : mg1EpochStepSpace :=
  fun j ↦ u (mg1RegenNat w₁ Λ k u + j)

/-- Unapplied characterization of `shiftAtRegen`. -/
theorem shiftAtRegen_def (w₁ Λ : ℝ) (k : ℕ) :
    shiftAtRegen w₁ Λ k = fun u j ↦ u (mg1RegenNat w₁ Λ k u + j) := by rfl

/-- Pointwise evaluation of `shiftAtRegen`. -/
@[simp] theorem shiftAtRegen_apply (w₁ Λ : ℝ) (k : ℕ) (u : mg1EpochStepSpace) (j : ℕ) :
    shiftAtRegen w₁ Λ k u j = u (mg1RegenNat w₁ Λ k u + j) := by rfl

private lemma measurable_shiftAtRegen (w₁ Λ : ℝ) (k : ℕ) : Measurable (shiftAtRegen w₁ Λ k) := by
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hev : Measurable (fun p : ℕ × mg1EpochStepSpace ↦ p.2 (p.1 + j)) :=
    measurable_from_prod_countable_right fun m ↦ measurable_pi_apply (m + j)
  exact hev.comp ((measurable_mg1RegenNat w₁ Λ k).prodMk measurable_id)

private lemma measurableSet_mg1RegenTop_eq_prefixFiltration (w₁ Λ : ℝ) (k m : ℕ) :
    MeasurableSet[prefixFiltration m] {u | mg1RegenTop w₁ Λ k u = (m : WithTop ℕ)} := by
  have hst := isStoppingTime_mg1RegenTop w₁ Λ k
  cases m with
  | zero =>
    have hempty : {u | mg1RegenTop w₁ Λ k u = (0 : WithTop ℕ)} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, mg1RegenTop,
        lindleyRegenTimeWithTop_def]
      cases successiveVisit (fun n (y : ℕ → ℝ) ↦ y (n + 1)) 0 k (mg1WaitPath w₁ Λ u) <;> simp
    exact hempty ▸ @MeasurableSet.empty _ (prefixFiltration 0)
  | succ m =>
    have hdiff : {u | mg1RegenTop w₁ Λ k u = ((m + 1 : ℕ) : WithTop ℕ)} =
        {u | mg1RegenTop w₁ Λ k u ≤ ((m + 1 : ℕ) : WithTop ℕ)} \
          {u | mg1RegenTop w₁ Λ k u ≤ (m : WithTop ℕ)} := by
      ext u; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      cases mg1RegenTop w₁ Λ k u with
      | top => simp [top_le_iff, eq_comm, WithTop.add_eq_top]
      | coe r => simp only [ENat.some_eq_natCast, Nat.cast_inj, Nat.cast_le]; omega
    exact hdiff ▸ (hst (m + 1)).diff (prefixFiltration.mono (Nat.le_succ m) _ (hst m))

private lemma measure_inter_preimage_shiftAtRegen {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (k : ℕ) {A : Set mg1EpochStepSpace}
    (hA : MeasurableSet[(isStoppingTime_mg1RegenTop w₁ Λ k).measurableSpace] A)
    {B : Set mg1EpochStepSpace} (hB : MeasurableSet B) :
    mg1BaseLaw μH (A ∩ shiftAtRegen w₁ Λ k ⁻¹' B) =
      mg1BaseLaw μH A * mg1BaseLaw μH B := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P := mg1BaseLaw μH
  let σ := mg1RegenTop w₁ Λ k
  have hσ_st := isStoppingTime_mg1RegenTop w₁ Λ k
  have hfin : ∀ᵐ u ∂P, σ u ≠ ⊤ :=
    (ae_mg1RegenTop_ne_top hsupp hH w₁ hΛ hrho).mono fun u hu ↦ hu k
  let E (m : ℕ) : Set mg1EpochStepSpace := A ∩ {u | σ u = (m : WithTop ℕ)}
  have hE_pref (m : ℕ) : MeasurableSet[prefixFiltration m] (E m) := by
    have hle : MeasurableSet[prefixFiltration m] (A ∩ {u | σ u ≤ (m : WithTop ℕ)}) :=
      ((hσ_st.measurableSet (s := A)).mp hA).2 m
    have heq : E m = (A ∩ {u | σ u ≤ (m : WithTop ℕ)}) ∩ {u | σ u = (m : WithTop ℕ)} := by
      ext u; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨huA, hu0⟩ ↦ ⟨⟨huA, hu0.le⟩, hu0⟩, fun ⟨⟨huA, _⟩, hu0⟩ ↦ ⟨huA, hu0⟩⟩
    exact heq ▸ hle.inter (measurableSet_mg1RegenTop_eq_prefixFiltration w₁ Λ k m)
  have hE_meas (m : ℕ) : MeasurableSet (E m) := prefixFiltration.le m _ (hE_pref m)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun _ (hu1 : _ ∈ E m₁) (hu2 : _ ∈ E m₂) ↦
      hne (WithTop.coe_injective (hu1.2.symm.trans hu2.2))
  have hind_coord : iIndepFun (fun j (u : mg1EpochStepSpace) ↦ u j) P := by
    dsimp only [P]; rw [mg1BaseLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hterm (m : ℕ) : P (E m ∩ shiftAtRegen w₁ Λ k ⁻¹' B) = P (E m) * P B := by
    let θm (u : mg1EpochStepSpace) : mg1EpochStepSpace := (shift (ℝ × ℝ))^[m] u
    have hθm_mp : MeasurePreserving θm P P := by
      dsimp only [P, θm]; rw [mg1BaseLaw_def]
      exact (Measure.ergodic_shift_infinitePi_const
        (μH.prod (expMeasure 1))).toMeasurePreserving.iterate m
    have hset_eq : E m ∩ shiftAtRegen w₁ Λ k ⁻¹' B = E m ∩ θm ⁻¹' B := by
      ext u; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      refine and_congr_right fun ⟨_, hum⟩ ↦ ?_
      have htop_eq : mg1RegenTop w₁ Λ k u = (m : WithTop ℕ) := hum
      have hnat : mg1RegenNat w₁ Λ k u = m := by
        rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, htop_eq]; rfl
      have hpath : shiftAtRegen w₁ Λ k u = θm u :=
        funext fun j ↦ by simp [shiftAtRegen, θm, shift_iterate_apply, hnat, add_comm]
      rw [hpath]
    have hθm_suff :
        Measurable[blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Set.Ici m)] θm :=
      @measurable_pi_iff _ _ _
        (blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Set.Ici m)) _ _ |>.mpr fun j ↦ by
          simpa [θm, shift_iterate_apply] using
            measurable_blockSigma_of_mem (Z := fun i (u : mg1EpochStepSpace) ↦ u i)
              (S := Set.Ici m) (show j + m ∈ Set.Ici m by simp)
    have hdisj : Disjoint (Finset.range m : Set ℕ) (Set.Ici m) :=
      Set.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have := Finset.mem_range.mp (Finset.mem_coe.mp hj1)
        have := Set.mem_Ici.mp hj2
        omega
    have hind : Indep (prefixFiltration m)
        (blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Set.Ici m)) P :=
      indep_blockSigma_of_disjoint hind_coord measurable_pi_apply hdisj
    rw [hset_eq, (hind.indepSet_of_measurableSet (hE_pref m) (hθm_suff hB)).measure_inter_eq_mul,
      hθm_mp.measure_preimage hB.nullMeasurableSet]
  have hA_ae : (⋃ m : ℕ, E m : Set mg1EpochStepSpace) =ᵐ[P] A := by
    filter_upwards [hfin] with u hu
    simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, huA, _⟩ ↦ huA, fun huA ↦
      let ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hu; ⟨m, huA, hm.symm⟩⟩
  have hAB_ae : (⋃ m : ℕ, (E m ∩ shiftAtRegen w₁ Λ k ⁻¹' B)) =ᵐ[P]
      (A ∩ shiftAtRegen w₁ Λ k ⁻¹' B) := by
    filter_upwards [hA_ae] with u hu
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hu ⊢
    exact ⟨fun ⟨m, hm, hB'⟩ ↦ ⟨hu.mp ⟨m, hm⟩, hB'⟩,
      fun ⟨hA', hB'⟩ ↦ let ⟨m, hm⟩ := hu.mpr hA'; ⟨m, hm, hB'⟩⟩
  have hEB_disj : Pairwise (Function.onFun Disjoint
      (fun m ↦ E m ∩ shiftAtRegen w₁ Λ k ⁻¹' B)) := fun _ _ hne ↦
    (hE_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hEB_meas (m : ℕ) : MeasurableSet (E m ∩ shiftAtRegen w₁ Λ k ⁻¹' B) :=
    (hE_meas m).inter ((measurable_shiftAtRegen w₁ Λ k) hB)
  change P (A ∩ shiftAtRegen w₁ Λ k ⁻¹' B) = P A * P B
  rw [← measure_congr hAB_ae, measure_iUnion hEB_disj hEB_meas,
    ← measure_congr hA_ae, measure_iUnion hE_disj hE_meas]
  simp_rw [hterm, ENNReal.tsum_mul_right]

/-- Measure preservation of `shiftAtRegen w₁ Λ k` under `mg1BaseLaw μH`. -/
theorem measurePreserving_shiftAtRegen {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (k : ℕ) :
    MeasurePreserving (shiftAtRegen w₁ Λ k) (mg1BaseLaw μH) (mg1BaseLaw μH) := by
  refine ⟨measurable_shiftAtRegen w₁ Λ k, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply (measurable_shiftAtRegen w₁ Λ k) hB]
  have h := measure_inter_preimage_shiftAtRegen hsupp hH w₁ hΛ hrho k
    (@MeasurableSet.univ _ (isStoppingTime_mg1RegenTop w₁ Λ k).measurableSpace) hB
  simpa [Set.univ_inter, measure_univ, one_mul] using h

/-- Strong Markov independence between any stopped-$\sigma$-algebra measurable functional `Y` and
any measurable post-regeneration functional `ψ ∘ shiftAtRegen w₁ Λ k`. -/
theorem indepFun_stopped_comp_shiftAtRegen {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (k : ℕ)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Y : mg1EpochStepSpace → α}
    (hY : Measurable[(isStoppingTime_mg1RegenTop w₁ Λ k).measurableSpace] Y)
    {ψ : mg1EpochStepSpace → β} (hψ : Measurable ψ) :
    IndepFun Y (ψ ∘ shiftAtRegen w₁ Λ k) (mg1BaseLaw μH) := by
  rw [IndepFun_iff]
  intro t₁ t₂ ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
  subst h1 h2
  have hmp := measurePreserving_shiftAtRegen hsupp hH w₁ hΛ hrho k
  change mg1BaseLaw μH (Y ⁻¹' s₁ ∩ shiftAtRegen w₁ Λ k ⁻¹' (ψ ⁻¹' s₂)) =
    mg1BaseLaw μH (Y ⁻¹' s₁) * mg1BaseLaw μH (shiftAtRegen w₁ Λ k ⁻¹' (ψ ⁻¹' s₂))
  rw [measure_inter_preimage_shiftAtRegen hsupp hH w₁ hΛ hrho k (hY hs₁) (hψ hs₂),
    hmp.measure_preimage (hψ hs₂).nullMeasurableSet]

/-- Length $N_{r+1}$ of the $r$-th zero-hitting regeneration cycle of `mg1WaitPath w₁ Λ`. -/
def mg1CycleLen (w₁ Λ : ℝ) (r : ℕ) (u : mg1EpochStepSpace) : ℕ :=
  lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) r (mg1WaitPath w₁ Λ u)

/-- Unapplied characterization of `mg1CycleLen`. -/
theorem mg1CycleLen_def (w₁ Λ : ℝ) (r : ℕ) :
    mg1CycleLen w₁ Λ r =
      fun u ↦ lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) r (mg1WaitPath w₁ Λ u) := by rfl

/-- Pointwise evaluation of `mg1CycleLen`. -/
@[simp] theorem mg1CycleLen_apply (w₁ Λ : ℝ) (r : ℕ) (u : mg1EpochStepSpace) :
    mg1CycleLen w₁ Λ r u =
      lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) r (mg1WaitPath w₁ Λ u) := by rfl

/-- Centered sojourn functional sum $U_{r+1} = \sum_{i \in C_{r+1}} (g(D_i) - \mathbb{E}[g(D)])$
over the $r$-th regeneration cycle. -/
def mg1CycleSum (μH : Measure ℝ) (w₁ Λ : ℝ) (g : ℝ → ℝ) :
    ℕ → mg1EpochStepSpace → ℝ
  | 0, u =>
    ∑ i ∈ Finset.range (mg1RegenNat w₁ Λ 0 u),
      (g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g)
  | k + 1, u =>
    ∑ i ∈ Finset.Ico (mg1RegenNat w₁ Λ k u) (mg1RegenNat w₁ Λ (k + 1) u),
      (g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g)

/-- Evaluation of `mg1CycleSum` at cycle index `0`. -/
@[simp] theorem mg1CycleSum_zero (μH : Measure ℝ) (w₁ Λ : ℝ) (g : ℝ → ℝ)
    (u : mg1EpochStepSpace) :
    mg1CycleSum μH w₁ Λ g 0 u =
      ∑ i ∈ Finset.range (mg1RegenNat w₁ Λ 0 u),
        (g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Evaluation of `mg1CycleSum` at successor cycle index `k + 1`. -/
@[simp] theorem mg1CycleSum_succ (μH : Measure ℝ) (w₁ Λ : ℝ) (g : ℝ → ℝ) (k : ℕ)
    (u : mg1EpochStepSpace) :
    mg1CycleSum μH w₁ Λ g (k + 1) u =
      ∑ i ∈ Finset.Ico (mg1RegenNat w₁ Λ k u) (mg1RegenNat w₁ Λ (k + 1) u),
        (g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Measurability of `mg1CycleLen w₁ Λ r`. -/
theorem measurable_mg1CycleLen (w₁ Λ : ℝ) (r : ℕ) :
    Measurable (mg1CycleLen w₁ Λ r) :=
  (measurable_lindleyCycleLen measurable_pi_apply r).comp (measurable_mg1WaitPath w₁ Λ)

/-- Measurability of `mg1CycleSum μH w₁ Λ g r` for measurable `g`. -/
theorem measurable_mg1CycleSum (μH : Measure ℝ) (w₁ Λ : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (r : ℕ) :
    Measurable (mg1CycleSum μH w₁ Λ g r) := by
  let _ : DiscreteMeasurableSpace (ℕ × ℕ) := inferInstance
  have hst : Measurable (fun p : (ℕ × ℕ) × mg1EpochStepSpace ↦
      ∑ i ∈ Finset.Ico p.1.1 p.1.2,
        (g (mg1SojournFromWait w₁ Λ p.2 i) - mg1StationarySojournMean μH Λ g)) :=
    measurable_from_prod_countable_right fun ab ↦
      Finset.measurable_sum (Finset.Ico ab.1 ab.2) fun i _ ↦
        (hg.comp (measurable_mg1SojournFromWait w₁ Λ i)).sub measurable_const
  cases r with
  | zero =>
    have heq : mg1CycleSum μH w₁ Λ g 0 =
        (fun p : (ℕ × ℕ) × mg1EpochStepSpace ↦
          ∑ i ∈ Finset.Ico p.1.1 p.1.2,
            (g (mg1SojournFromWait w₁ Λ p.2 i) - mg1StationarySojournMean μH Λ g)) ∘
          fun u ↦ ((0, mg1RegenNat w₁ Λ 0 u), u) := by
      ext u; simp only [mg1CycleSum, Function.comp_apply, Nat.Ico_zero_eq_range]
    rw [heq]
    exact hst.comp ((measurable_const.prodMk (measurable_mg1RegenNat w₁ Λ 0)).prodMk
      measurable_id)
  | succ k =>
    exact hst.comp (((measurable_mg1RegenNat w₁ Λ k).prodMk
      (measurable_mg1RegenNat w₁ Λ (k + 1))).prodMk measurable_id)

/-- Unpacking a finite `mg1RegenTop` value into `successiveVisit` and `mg1RegenNat`. -/
theorem exists_succVisit_eq_of_regen_ne_top {w₁ Λ : ℝ} {k : ℕ} {u : mg1EpochStepSpace}
    (hfin : mg1RegenTop w₁ Λ k u ≠ ⊤) :
    ∃ r : ℕ,
      successiveVisit (fun n (y : ℕ → ℝ) ↦ y (n + 1)) 0 k (mg1WaitPath w₁ Λ u) =
        (r : WithTop ℕ) ∧
      mg1RegenTop w₁ Λ k u = ((r + 1 : ℕ) : WithTop ℕ) ∧
      mg1RegenNat w₁ Λ k u = r + 1 := by
  cases hs : successiveVisit (fun n (y : ℕ → ℝ) ↦ y (n + 1)) 0 k (mg1WaitPath w₁ Λ u) with
  | top =>
    exfalso; apply hfin
    rw [mg1RegenTop, lindleyRegenTimeWithTop_def, hs]; rfl
  | coe r =>
    have htop : mg1RegenTop w₁ Λ k u = ((r + 1 : ℕ) : WithTop ℕ) := by
      rw [mg1RegenTop, lindleyRegenTimeWithTop_def, hs]; norm_cast
    exact ⟨r, rfl, htop, by rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, htop]; rfl⟩

/-- At every finite regeneration epoch `mg1RegenNat w₁ Λ k u`, the coupled waiting time is `0`. -/
theorem mg1WaitFromWait_at_regen_eq_zero {w₁ Λ : ℝ} {k : ℕ} {u : mg1EpochStepSpace}
    (hfin : mg1RegenTop w₁ Λ k u ≠ ⊤) :
    mg1WaitFromWait w₁ Λ u (mg1RegenNat w₁ Λ k u) = 0 := by
  obtain ⟨r, hs, _, hnat⟩ := exists_succVisit_eq_of_regen_ne_top hfin
  rw [hnat]
  exact (successiveVisit_eq_coe_iff.mp hs).1

/-- Along any path with finite regeneration epochs, `k ↦ mg1RegenNat w₁ Λ k u` is strictly
positive at `0` and strictly increasing. -/
theorem mg1RegenNat_pos_and_strictMono {w₁ Λ : ℝ} {u : mg1EpochStepSpace}
    (hfin : ∀ k : ℕ, mg1RegenTop w₁ Λ k u ≠ ⊤) :
    0 < mg1RegenNat w₁ Λ 0 u ∧ StrictMono (fun k ↦ mg1RegenNat w₁ Λ k u) := by
  refine ⟨?_, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
  · obtain ⟨r, _, _, hnat⟩ := exists_succVisit_eq_of_regen_ne_top (hfin 0)
    omega
  · obtain ⟨r, hs, _, hnat⟩ := exists_succVisit_eq_of_regen_ne_top (hfin k)
    obtain ⟨r', hs', _, hnat'⟩ := exists_succVisit_eq_of_regen_ne_top (hfin (k + 1))
    have hlt := successiveVisit_lt_succ (by rw [hs]; exact WithTop.coe_ne_top)
    rw [hs, hs'] at hlt
    have : r < r' := WithTop.coe_lt_coe.mp hlt
    omega

private lemma mg1Sojourn_shiftAtRegen {w₁ Λ : ℝ} {k : ℕ} {u : mg1EpochStepSpace}
    (hfin : mg1RegenTop w₁ Λ k u ≠ ⊤) (i : ℕ) :
    mg1WaitFromWait w₁ Λ u (mg1RegenNat w₁ Λ k u + i) =
      mg1WaitFromWait 0 Λ (shiftAtRegen w₁ Λ k u) i ∧
    mg1SojournFromWait w₁ Λ u (mg1RegenNat w₁ Λ k u + i) =
      mg1SojournFromWait 0 Λ (shiftAtRegen w₁ Λ k u) i := by
  have hw0 := mg1WaitFromWait_at_regen_eq_zero hfin
  have hw : mg1WaitFromWait w₁ Λ u (mg1RegenNat w₁ Λ k u + i) =
      mg1WaitFromWait 0 Λ (shiftAtRegen w₁ Λ k u) i := by
    induction i with
    | zero => simpa using hw0
    | succ i ih => rw [Nat.add_succ, mg1WaitFromWait_succ, ih, mg1WaitFromWait_succ]; rfl
  exact ⟨hw, by simp only [mg1SojournFromWait_apply, hw, shiftAtRegen]⟩

/-- Shifted cycle-length and cycle-sum identities: cycle `k + 1` of path `u` coincides with
zero-started cycle `0` of `shiftAtRegen w₁ Λ k u`. -/
theorem mg1Cycle_succ_eq_shiftAtRegen (μH : Measure ℝ) {w₁ Λ : ℝ} (g : ℝ → ℝ) (k : ℕ)
    {u : mg1EpochStepSpace} (hfin : ∀ r : ℕ, mg1RegenTop w₁ Λ r u ≠ ⊤) :
    mg1CycleLen w₁ Λ (k + 1) u = mg1CycleLen 0 Λ 0 (shiftAtRegen w₁ Λ k u) ∧
    mg1CycleSum μH w₁ Λ g (k + 1) u = mg1CycleSum μH 0 Λ g 0 (shiftAtRegen w₁ Λ k u) := by
  obtain ⟨r, hs, _, hnat⟩ := exists_succVisit_eq_of_regen_ne_top (hfin k)
  obtain ⟨r', hs', _, hnat'⟩ := exists_succVisit_eq_of_regen_ne_top (hfin (k + 1))
  let m := mg1RegenNat w₁ Λ k u
  let m' := mg1RegenNat w₁ Λ (k + 1) u
  have hlt : m < m' := (mg1RegenNat_pos_and_strictMono hfin).2 (Nat.lt_succ_self k)
  have hhit_eq : hittingAfter (fun n (y : ℕ → ℝ) ↦ y (n + 1)) {0} m (mg1WaitPath w₁ Λ u) =
      ((m' - 1 : ℕ) : WithTop ℕ) := by
    have h1 := successiveVisit_succ_eq_hittingAfter hs
    rw [show r + 1 = m from hnat.symm, hs'] at h1
    rw [← h1]
    exact congrArg ((↑) : ℕ → WithTop ℕ) (by dsimp [m']; omega)
  have hshift_first : mg1RegenTop 0 Λ 0 (shiftAtRegen w₁ Λ k u) =
      ((m' - m : ℕ) : WithTop ℕ) := by
    rw [mg1RegenTop, lindleyRegenTimeWithTop_zero_eq_hittingAfter]
    refine le_antisymm ?_ ?_
    · have hm'0 : mg1WaitFromWait w₁ Λ u m' = 0 := mg1WaitFromWait_at_regen_eq_zero (hfin (k + 1))
      exact hittingAfter_le_of_mem (u := fun n (y : ℕ → ℝ) ↦ y n) (s := {0}) (n := 1)
        (i := m' - m) (by omega) (by
          change mg1WaitFromWait 0 Λ (shiftAtRegen w₁ Λ k u) (m' - m) = 0
          rw [← (mg1Sojourn_shiftAtRegen (hfin k) (m' - m)).1,
            show mg1RegenNat w₁ Λ k u + (m' - m) = m' by dsimp [m]; omega]
          exact hm'0)
    · cases hh : hittingAfter (fun n (y : ℕ → ℝ) ↦ y n) {0} 1
          (mg1WaitPath 0 Λ (shiftAtRegen w₁ Λ k u)) with
      | top => simp
      | coe d =>
        obtain ⟨j, ⟨hj1, hjd⟩, hj0⟩ := (hittingAfter_le_iff (i := d)).mp hh.le
        have hmem : mg1WaitFromWait w₁ Λ u (m + j) = 0 := by
          dsimp [m]
          rw [(mg1Sojourn_shiftAtRegen (hfin k) j).1]
          exact Set.mem_singleton_iff.mp hj0
        have hle := hittingAfter_le_of_mem
          (u := fun n (y : ℕ → ℝ) ↦ y (n + 1)) (s := {0}) (n := m) (ω := mg1WaitPath w₁ Λ u)
          (i := m + j - 1) (by omega)
          (by change mg1WaitFromWait w₁ Λ u (m + j - 1 + 1) = 0
              rwa [Nat.sub_add_cancel (by omega : 1 ≤ m + j)])
        rw [hhit_eq] at hle
        have : m' - 1 ≤ m + j - 1 := WithTop.coe_le_coe.mp hle
        exact WithTop.coe_le_coe.mpr (by omega : m' - m ≤ d)
  have hS0 : mg1RegenNat 0 Λ 0 (shiftAtRegen w₁ Λ k u) = m' - m := by
    rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, hshift_first]; rfl
  refine ⟨?_, ?_⟩
  · rw [mg1CycleLen, lindleyCycleLen_succ, mg1CycleLen, lindleyCycleLen_zero]
    exact hS0.symm
  · simp only [mg1CycleSum, hS0]
    change ∑ i ∈ Finset.Ico m m', _ = ∑ i ∈ Finset.range (m' - m), _
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(mg1Sojourn_shiftAtRegen (hfin k) i).2]

/-- Measurability of cycle sum `mg1CycleSum μH w₁ Λ g j` with respect to the stopped
$\sigma$-algebra of `mg1RegenTop w₁ Λ k` whenever `j ≤ k`. -/
theorem measurable_mg1CycleSum_stopped (μH : Measure ℝ) (w₁ Λ : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[(isStoppingTime_mg1RegenTop w₁ Λ k).measurableSpace]
      (mg1CycleSum μH w₁ Λ g j) := by
  intro E hE
  rw [(isStoppingTime_mg1RegenTop w₁ Λ k).measurableSet]
  have hiSup : ⨆ m : ℕ, prefixFiltration m =
      (inferInstance : MeasurableSpace mg1EpochStepSpace) :=
    le_antisymm (iSup_le fun m ↦ prefixFiltration.le m) (iSup_le fun j' ↦
      le_trans (fun s ⟨t, ht, hs⟩ ↦
        hs ▸ (measurable_coord_prefixFiltration (Nat.lt_succ_self j')) ht)
        (le_iSup prefixFiltration (j' + 1)))
  refine ⟨by rw [hiSup]; exact (measurable_mg1CycleSum μH w₁ Λ hg j) hE, fun m ↦ ?_⟩
  suffices heq : mg1CycleSum μH w₁ Λ g j ⁻¹' E ∩
      {u | mg1RegenTop w₁ Λ k u ≤ (m : WithTop ℕ)} =
      ⋃ a ≤ m, ⋃ b ≤ m,
        ({u | (if j = 0 then (0 : WithTop ℕ) else mg1RegenTop w₁ Λ (j - 1) u) =
              (a : WithTop ℕ) ∧
              mg1RegenTop w₁ Λ j u = (b : WithTop ℕ) ∧
              mg1RegenTop w₁ Λ k u ≤ (m : WithTop ℕ)} ∩
          {u | (∑ i ∈ Finset.Ico a b,
            (g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g)) ∈ E}) by
    change MeasurableSet[prefixFiltration m]
      (mg1CycleSum μH w₁ Λ g j ⁻¹' E ∩ {u | mg1RegenTop w₁ Λ k u ≤ (m : WithTop ℕ)})
    rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun a ha ↦
      MeasurableSet.biUnion (Set.to_countable _) fun b hb ↦ ?_
    have hm1 : MeasurableSet[prefixFiltration m]
        {u | (if j = 0 then (0 : WithTop ℕ) else mg1RegenTop w₁ Λ (j - 1) u) =
          (a : WithTop ℕ)} := by
      cases j with
      | zero => by_cases ha0 : a = 0 <;> simp [ha0]
      | succ j' =>
        simpa using prefixFiltration.mono ha _
          (measurableSet_mg1RegenTop_eq_prefixFiltration w₁ Λ j' a)
    have hm2 : MeasurableSet[prefixFiltration m]
        {u | mg1RegenTop w₁ Λ j u = (b : WithTop ℕ)} :=
      prefixFiltration.mono hb _ (measurableSet_mg1RegenTop_eq_prefixFiltration w₁ Λ j b)
    have hm3 := isStoppingTime_mg1RegenTop w₁ Λ k m
    have hm_sum : Measurable[prefixFiltration m] (fun u : mg1EpochStepSpace ↦
        ∑ i ∈ Finset.Ico a b,
          (g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g)) :=
      measurable_finset_sum_at (prefixFiltration m) (Finset.Ico a b) fun i hi ↦
        (hg.comp (measurable_mg1SojournFromWait_prefixFiltration w₁ Λ
          ((Finset.mem_Ico.mp hi).2.trans_le hb))).sub
          (@measurable_const _ _ _ (prefixFiltration m) _)
    exact (hm1.inter (hm2.inter hm3)).inter (hm_sum hE)
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨huE, hSk⟩
    have hSj := (mg1RegenTop_mono w₁ Λ hjk u).trans hSk
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hSj)
    have hbm : b ≤ m := WithTop.coe_le_coe.mp (hb ▸ hSj)
    have hSb : mg1RegenNat w₁ Λ j u = b := by
      rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, ← hb]; rfl
    cases j with
    | zero =>
      refine ⟨0, Nat.zero_le m, b, hbm, ⟨rfl, hb.symm, hSk⟩, ?_⟩
      simpa [mg1CycleSum, hSb, Nat.Ico_zero_eq_range] using huE
    | succ j' =>
      have hSj' := (mg1RegenTop_mono w₁ Λ (Nat.le_succ j') u).trans hSj
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hSj')
      have hSa : mg1RegenNat w₁ Λ j' u = a := by
        rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, ← ha]; rfl
      refine ⟨a, WithTop.coe_le_coe.mp (ha ▸ hSj'), b, hbm,
        ⟨by simpa using ha.symm, hb.symm, hSk⟩, ?_⟩
      simpa [mg1CycleSum, hSa, hSb] using huE
  · rintro ⟨a, _, b, _, ⟨ha, hb, hSk⟩, hsum⟩
    have hSb : mg1RegenNat w₁ Λ j u = b := by
      rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, hb]; rfl
    refine ⟨?_, hSk⟩
    cases j with
    | zero =>
      have ha0 : a = 0 := WithTop.coe_injective (by simpa using ha.symm)
      subst ha0
      simpa [mg1CycleSum, hSb, Nat.Ico_zero_eq_range] using hsum
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ha
      have hSa : mg1RegenNat w₁ Λ j' u = a := by
        rw [mg1RegenNat, lindleyRegenTime_def, ← mg1RegenTop, ha]; rfl
      simpa [mg1CycleSum, hSa, hSb] using hsum

/-! ### 3. Kac Occupation Identity and Zero-Started Centered Cycle Expectation -/

/-- Integrability of `g` under `mg1SojournLaw Λ μH` and membership of
`mg1StationarySojournMean μH Λ g` in `[0, 1]` when `g` maps `[0, ∞)` into `[0, 1]`. -/
theorem mg1StationarySojournMean_mem_Icc {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {Λ : ℝ} (hΛ : 0 < Λ) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1) :
    Integrable g (mg1SojournLaw Λ μH) ∧ mg1StationarySojournMean μH Λ g ∈ Set.Icc 0 1 := by
  have _ : IsProbabilityMeasure (mg1SojournLaw Λ μH) := isProbabilityMeasure_mg1SojournLaw hΛ
  have hae : ∀ᵐ d ∂mg1SojournLaw Λ μH, g d ∈ Set.Icc (0 : ℝ) 1 := by
    have hnn : ∀ᵐ d ∂mg1SojournLaw Λ μH, 0 ≤ d := by
      rw [ae_iff, show {d : ℝ | ¬ (0 : ℝ) ≤ d} = Set.Iio 0 by ext d; simp]
      exact mg1SojournLaw_Iio_zero hsupp hΛ
    filter_upwards [hnn] with d hd
    exact hg_mem d hd
  have hint : Integrable g (mg1SojournLaw Λ μH) := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hae] with d hd
    rw [Real.norm_of_nonneg hd.1]
    exact hd.2
  refine ⟨hint, ?_⟩
  rw [mg1StationarySojournMean_apply]
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ h ↦ h.1), ?_⟩
  calc ∫ d, g d ∂mg1SojournLaw Λ μH
      ≤ ∫ _, (1 : ℝ) ∂mg1SojournLaw Λ μH :=
        integral_mono_ae hint (integrable_const 1) (hae.mono fun _ h ↦ h.2)
    _ = 1 := by simp

/-- Cycle-sum envelope bound `|mg1CycleSum μH w₁ Λ g r u| ≤ mg1CycleLen w₁ Λ r u`. -/
theorem abs_mg1CycleSum_le_len {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {w₁ : ℝ} (hw₁ : 0 ≤ w₁) {Λ : ℝ} (hΛ : 0 < Λ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1)
    (r : ℕ) (u : mg1EpochStepSpace) :
    |mg1CycleSum μH w₁ Λ g r u| ≤ (mg1CycleLen w₁ Λ r u : ℝ) := by
  have hmean := (mg1StationarySojournMean_mem_Icc hsupp hΛ hg_meas hg_mem).2
  have hterm (i : ℕ) :
      |g (mg1SojournFromWait w₁ Λ u i) - mg1StationarySojournMean μH Λ g| ≤ 1 := by
    have hgi := hg_mem _ (mg1SojournFromWait_nonneg hw₁ Λ u i)
    exact abs_le.mpr ⟨by linarith [hgi.1, hmean.2], by linarith [hgi.2, hmean.1]⟩
  cases r with
  | zero =>
    calc |mg1CycleSum μH w₁ Λ g 0 u|
        ≤ ∑ _ ∈ Finset.range (mg1RegenNat w₁ Λ 0 u), (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = (mg1CycleLen w₁ Λ 0 u : ℝ) := by simp [mg1CycleLen, mg1RegenNat]
  | succ k =>
    calc |mg1CycleSum μH w₁ Λ g (k + 1) u|
        ≤ ∑ _ ∈ Finset.Ico (mg1RegenNat w₁ Λ k u) (mg1RegenNat w₁ Λ (k + 1) u), (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = (mg1CycleLen w₁ Λ (k + 1) u : ℝ) := by simp [mg1CycleLen, mg1RegenNat]

private lemma occupationMeasure_mg1ZeroCycle_eq {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) :
    Measure.sum (fun m : ℕ ↦
      ((mg1BaseLaw μH).restrict {u | (m : WithTop ℕ) < mg1RegenTop 0 Λ 0 u}).map
        (fun u ↦ mg1WaitFromWait 0 Λ u m)) =
      ((mg1StationaryWait Λ μH {0})⁻¹) • mg1StationaryWait Λ μH := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) :=
    isProbabilityMeasure_mg1IncrementLaw hΛ
  have hint : Integrable id (mg1IncrementLaw Λ μH) := integrable_id_mg1IncrementLaw hΛ hH
  have hneg : ∫ z, z ∂mg1IncrementLaw Λ μH < 0 := integral_id_mg1IncrementLaw_neg hΛ hH hrho
  have hlaw := hasLaw_mg1WaitFromWait_markovChainLaw hsupp 0 hΛ
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.sum_apply _ hB, smul_apply, smul_eq_mul, mg1StationaryWait_def,
    ← tsum_markovChainLaw_dirac_lt_hittingAfter_and_mem hint hneg hB]
  refine tsum_congr fun m ↦ ?_
  have hmeas_m := measurable_mg1WaitFromWait 0 Λ m
  rw [Measure.map_apply hmeas_m hB, Measure.restrict_apply (hmeas_m hB), ← hlaw.map_eq]
  have hset_meas : MeasurableSet
      {y : ℕ → ℝ | (m : WithTop ℕ) < hittingAfter (fun k y ↦ y k) {0} 1 y ∧ y m ∈ B} := by
    have hlt : MeasurableSet
        {y : ℕ → ℝ | (m : WithTop ℕ) < hittingAfter (fun k y ↦ y k) {0} 1 y} := by
      have heq : {y : ℕ → ℝ | (m : WithTop ℕ) < hittingAfter (fun k y ↦ y k) {0} 1 y} =
          {y | lindleyRegenTimeWithTop (fun k y ↦ y k) 0 y ≤ (m : WithTop ℕ)}ᶜ := by
        ext y; simp [lindleyRegenTimeWithTop_zero_eq_hittingAfter]
      rw [heq]
      exact (Filtration.piLE.le m _ (isStoppingTime_lindleyRegenTimeWithTop 0 m)).compl
    exact hlt.inter ((measurable_pi_apply m) hB)
  rw [Measure.map_apply (measurable_mg1WaitPath 0 Λ) hset_meas]
  congr 1
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, mg1RegenTop,
    lindleyRegenTimeWithTop_zero_eq_hittingAfter, mg1WaitPath, and_comm]

/-- Zero mean of an ordinary zero-started centered regeneration cycle `mg1CycleSum μH 0 Λ g 0`
under subcritical traffic intensity and finite service second moment. -/
theorem integral_mg1CycleSum_zero_eq_zero {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1) :
    ∫ u, mg1CycleSum μH 0 Λ g 0 u ∂mg1BaseLaw μH = 0 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) :=
    isProbabilityMeasure_mg1IncrementLaw hΛ
  have _ : IsProbabilityMeasure (mg1StationaryWait Λ μH) :=
    isProbabilityMeasure_mg1StationaryWait hΛ
  have hH : Integrable id μH := hH2.integrable one_le_two
  have hintZ : Integrable id (mg1IncrementLaw Λ μH) := integrable_id_mg1IncrementLaw hΛ hH
  have hnegZ : ∫ z, z ∂mg1IncrementLaw Λ μH < 0 := integral_id_mg1IncrementLaw_neg hΛ hH hrho
  have hlaw := hasLaw_mg1WaitFromWait_markovChainLaw hsupp 0 hΛ
  let P := mg1BaseLaw μH
  let π := mg1StationaryWait Λ μH
  have hcyc_meas : Measurable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ)) :=
    continuous_of_discreteTopology.measurable.comp
      (measurable_lindleyCycleLen measurable_pi_apply 0)
  have hN_int : Integrable (fun u ↦ (mg1CycleLen 0 Λ 0 u : ℝ)) P := by
    have h1 := integrable_lindleyCycleLen_dirac_zero hintZ hnegZ
    rw [← hlaw.map_eq, integrable_map_measure hcyc_meas.aestronglyMeasurable
      (measurable_mg1WaitPath 0 Λ).aemeasurable] at h1
    exact h1
  have hN_eq : ∫ u, (mg1CycleLen 0 Λ 0 u : ℝ) ∂P = (π.real {0})⁻¹ := by
    have h1 := integral_lindleyCycleLen_dirac_zero hintZ hnegZ
    rw [← hlaw.map_eq, integral_map (measurable_mg1WaitPath 0 Λ).aemeasurable
      hcyc_meas.aestronglyMeasurable] at h1
    simpa [P, π, mg1CycleLen, mg1StationaryWait_def] using h1
  let sumG (u : mg1EpochStepSpace) : ℝ :=
    ∑ i ∈ Finset.range (mg1RegenNat 0 Λ 0 u), g (mg1SojournFromWait 0 Λ u i)
  have hsumG_meas : Measurable sumG := by
    let _ : DiscreteMeasurableSpace ℕ := inferInstance
    have hst : Measurable (fun p : ℕ × mg1EpochStepSpace ↦
        ∑ i ∈ Finset.range p.1, g (mg1SojournFromWait 0 Λ p.2 i)) :=
      measurable_from_prod_countable_right fun b ↦
        Finset.measurable_sum (Finset.range b) fun i _ ↦
          hg_meas.comp (measurable_mg1SojournFromWait 0 Λ i)
    exact hst.comp ((measurable_mg1RegenNat 0 Λ 0).prodMk measurable_id)
  have hsumG_nn (u : mg1EpochStepSpace) : 0 ≤ sumG u :=
    Finset.sum_nonneg fun i _ ↦ (hg_mem _ (mg1SojournFromWait_nonneg le_rfl Λ u i)).1
  have hsumG_le (u : mg1EpochStepSpace) : sumG u ≤ (mg1CycleLen 0 Λ 0 u : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ (hg_mem _ (mg1SojournFromWait_nonneg le_rfl Λ u i)).2).trans_eq
      (by simp [mg1CycleLen, mg1RegenNat])
  have hsumG_int : Integrable sumG P :=
    hN_int.mono' hsumG_meas.aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (hsumG_nn u)]; exact hsumG_le u)
  have hsplit (u : mg1EpochStepSpace) :
      mg1CycleSum μH 0 Λ g 0 u =
        sumG u - (mg1CycleLen 0 Λ 0 u : ℝ) * mg1StationarySojournMean μH Λ g := by
    simp [mg1CycleSum, sumG, Finset.sum_sub_distrib, mg1CycleLen, mg1RegenNat]
  rw [show (fun u ↦ mg1CycleSum μH 0 Λ g 0 u) =
      fun u ↦ sumG u - (mg1CycleLen 0 Λ 0 u : ℝ) * mg1StationarySojournMean μH Λ g from
      funext hsplit,
    integral_sub hsumG_int (hN_int.mul_const _), integral_mul_const, hN_eq]
  suffices hsumG_eq : ∫ u, sumG u ∂P = (π.real {0})⁻¹ * mg1StationarySojournMean μH Λ g by
    rw [hsumG_eq, sub_self]
  let G_enn (w : ℝ) : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (g (w + s)) ∂μH
  have hG_meas : Measurable G_enn :=
    (ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_fst.add measurable_snd)))
      |>.lintegral_prod_right'
  let A (m : ℕ) : Set mg1EpochStepSpace := {u | (m : WithTop ℕ) < mg1RegenTop 0 Λ 0 u}
  have hA_pref (m : ℕ) : MeasurableSet[prefixFiltration m] (A m) := by
    rw [show A m = {u | mg1RegenTop 0 Λ 0 u ≤ (m : WithTop ℕ)}ᶜ by ext u; simp [A]]
    exact (isStoppingTime_mg1RegenTop 0 Λ 0 m).compl
  have hA_meas (m : ℕ) : MeasurableSet (A m) := prefixFiltration.le m _ (hA_pref m)
  have hind_coord : iIndepFun (fun j (u : mg1EpochStepSpace) ↦ u j) P := by
    dsimp only [P]; rw [mg1BaseLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hterm_enn (m : ℕ) :
      ∫⁻ u, (A m).indicator
          (fun u ↦ ENNReal.ofReal (g (mg1SojournFromWait 0 Λ u m))) u ∂P =
        ∫⁻ w, G_enn w ∂((P.restrict (A m)).map (fun u ↦ mg1WaitFromWait 0 Λ u m)) := by
    let Y (u : mg1EpochStepSpace) : ℝ × ℝ :=
      ((A m).indicator (fun _ ↦ (1 : ℝ)) u, mg1WaitFromWait 0 Λ u m)
    let H (u : mg1EpochStepSpace) : ℝ := max 0 (u m).1
    have hY_pref : Measurable[prefixFiltration m] Y :=
      ((@measurable_const _ _ _ (prefixFiltration m) (1 : ℝ)).indicator (hA_pref m)).prodMk
        (measurable_mg1WaitFromWait_prefixFiltration 0 Λ m)
    have hY_meas : Measurable Y := hY_pref.mono (prefixFiltration.le m) le_rfl
    have hH_sing :
        Measurable[blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) ({m} : Set ℕ)] H :=
      (@measurable_const _ _ _
        (blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) ({m} : Set ℕ)) (0 : ℝ)).max
        (measurable_fst.comp
          (measurable_blockSigma_of_mem (Z := fun j (u : mg1EpochStepSpace) ↦ u j)
            (S := ({m} : Set ℕ)) (Set.mem_singleton m)))
    have hH_meas : Measurable H := hH_sing.mono
      (blockSigma_le _ fun j _ ↦ measurable_pi_apply j) le_rfl
    have hH_map : P.map H = μH := by
      have heval : P.map (fun u : mg1EpochStepSpace ↦ u m) = μH.prod (expMeasure 1) := by
        dsimp only [P]; rw [mg1BaseLaw_def]; exact (measurePreserving_eval_infinitePi _ m).map_eq
      have hfst : (μH.prod (expMeasure 1)).map Prod.fst = μH := by simp
      change P.map ((fun s : ℝ ↦ max 0 s) ∘ Prod.fst ∘ fun u : mg1EpochStepSpace ↦ u m) = μH
      rw [← Measure.map_map (by fun_prop) (measurable_fst.comp (measurable_pi_apply m)),
        ← Measure.map_map measurable_fst (measurable_pi_apply m), heval, hfst]
      exact map_max_zero_eq_self hsupp
    have hind_YH : IndepFun Y H P :=
      indep_of_indep_of_le
        (indep_blockSigma_of_disjoint hind_coord measurable_pi_apply (by simp))
        hY_pref.comap_le hH_sing.comap_le
    have hprod_map : P.map (fun u ↦ (Y u, H u)) = (P.map Y).prod μH := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable
        hH_meas.aemeasurable).mp hind_YH, hH_map]
    let φ (q : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
      if q.1.1 = 1 then ENNReal.ofReal (g (q.1.2 + q.2)) else 0
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_singleton (1 : ℝ) |>.preimage measurable_fst.fst)
        (ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_fst.snd.add measurable_snd)))
        measurable_const
    calc ∫⁻ u, (A m).indicator
            (fun u ↦ ENNReal.ofReal (g (mg1SojournFromWait 0 Λ u m))) u ∂P
        = ∫⁻ u, φ (Y u, H u) ∂P := lintegral_congr fun u ↦ by
            by_cases hu : u ∈ A m <;> simp [φ, Y, H, hu, mg1SojournFromWait_apply]
      _ = ∫⁻ q, φ q ∂((P.map Y).prod μH) := by
          rw [← hprod_map, lintegral_map hφ_meas (hY_meas.prodMk hH_meas)]
      _ = ∫⁻ y, ∫⁻ s, φ (y, s) ∂μH ∂(P.map Y) := lintegral_prod φ hφ_meas.aemeasurable
      _ = ∫⁻ u, ∫⁻ s, φ (Y u, s) ∂μH ∂P :=
          lintegral_map hφ_meas.lintegral_prod_right' hY_meas
      _ = ∫⁻ u in A m, G_enn (mg1WaitFromWait 0 Λ u m) ∂P := by
          rw [← lintegral_indicator (hA_meas m)]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ A m <;> simp [φ, Y, hu, G_enn]
      _ = ∫⁻ w, G_enn w ∂((P.restrict (A m)).map (fun u ↦ mg1WaitFromWait 0 Λ u m)) := by
          rw [lintegral_map hG_meas (measurable_mg1WaitFromWait 0 Λ m)]
  have hae_tsum : (fun u ↦ ENNReal.ofReal (sumG u)) =ᵐ[P]
      fun u ↦ ∑' m : ℕ, (A m).indicator
        (fun u ↦ ENNReal.ofReal (g (mg1SojournFromWait 0 Λ u m))) u := by
    filter_upwards [ae_mg1RegenTop_ne_top hsupp hH 0 hΛ hrho] with u hfin
    obtain ⟨r, _, htop, hnat⟩ := exists_succVisit_eq_of_regen_ne_top (hfin 0)
    have hsupp_fin : ∀ m ∉ Finset.range (r + 1),
        (A m).indicator
          (fun u ↦ ENNReal.ofReal (g (mg1SojournFromWait 0 Λ u m))) u = 0 := by
      intro m hm
      refine Set.indicator_of_notMem ?_ _
      change ¬ ((m : WithTop ℕ) < mg1RegenTop 0 Λ 0 u)
      rw [htop]
      exact not_lt.mpr (WithTop.coe_le_coe.mpr (not_lt.mp (mt Finset.mem_range.mpr hm)))
    dsimp only [sumG]
    rw [tsum_eq_sum hsupp_fin, hnat,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        (hg_mem _ (mg1SojournFromWait_nonneg le_rfl Λ u i)).1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmem : u ∈ A m := by
      change (m : WithTop ℕ) < mg1RegenTop 0 Λ 0 u
      rw [htop]
      exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hm)
    exact (Set.indicator_of_mem (s := A m)
      (f := fun v ↦ ENNReal.ofReal (g (mg1SojournFromWait 0 Λ v m))) hmem).symm
  have hlint_eq : ∫⁻ u, ENNReal.ofReal (sumG u) ∂P =
      (π {0})⁻¹ * ∫⁻ d, ENNReal.ofReal (g d) ∂(mg1SojournLaw Λ μH) := by
    have hind_meas (m : ℕ) : Measurable (fun u ↦ (A m).indicator
        (fun u ↦ ENNReal.ofReal (g (mg1SojournFromWait 0 Λ u m))) u) :=
      (ENNReal.measurable_ofReal.comp
        (hg_meas.comp (measurable_mg1SojournFromWait 0 Λ m))).indicator (hA_meas m)
    rw [lintegral_congr_ae hae_tsum, lintegral_tsum fun m ↦ (hind_meas m).aemeasurable]
    simp_rw [hterm_enn]
    rw [← lintegral_sum_measure, occupationMeasure_mg1ZeroCycle_eq hsupp hH hΛ hrho,
      lintegral_smul_measure]
    congr 1
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    rw [mg1SojournLaw_def,
      lintegral_map (f := fun d ↦ ENNReal.ofReal (g d))
        (ENNReal.measurable_ofReal.comp hg_meas) hadd_meas,
      lintegral_prod (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (g (p.1 + p.2)))
        (ENNReal.measurable_ofReal.comp (hg_meas.comp hadd_meas)).aemeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hsumG_nn)
      hsumG_meas.aestronglyMeasurable,
    hlint_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    mg1StationarySojournMean_apply]
  have hg_nn : ∀ᵐ d ∂mg1SojournLaw Λ μH, 0 ≤ g d := by
    have hnn : ∀ᵐ d ∂mg1SojournLaw Λ μH, 0 ≤ d := by
      rw [ae_iff, show {d : ℝ | ¬ (0 : ℝ) ≤ d} = Set.Iio 0 by ext d; simp]
      exact mg1SojournLaw_Iio_zero hsupp hΛ
    filter_upwards [hnn] with d hd
    exact (hg_mem d hd).1
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable]

end Papers.arxiv_2610_13142
