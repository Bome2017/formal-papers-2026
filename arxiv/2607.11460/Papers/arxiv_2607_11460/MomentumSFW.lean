module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.ObjectiveProperties
public import Papers.arxiv_2607_11460.GradientEstimatorProduct

import all Papers.arxiv_2607_11460.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Momentum Stochastic Frank-Wolfe Algorithm and SFW Constants

Formalization of Algorithm 2 (`alg: Momentum stochastic FW`) and all constants, schedules,
canonical product-space trajectory semantics, and minimizer-existence prerequisites appearing in
`thm: convergence of SFW` from Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.sfwAlpha`, `Papers.arxiv_2607_11460.sfwBeta`: step-size schedule
  `2 / (t + 7)` and momentum schedule `4 / (t + 8)^(2/3)` with `sfwBeta 0 = 1`.
* `Papers.arxiv_2607_11460.sfwProcessMeasure`: canonical infinite product probability measure
  driving the independent mini-batch and Monte Carlo draws across iterations `t : ℕ`.
* `Papers.arxiv_2607_11460.sfwFeasibleSet`,
  `Papers.arxiv_2607_11460.sfwFeasibleSet_eq_of_convex`,
  `Papers.arxiv_2607_11460.sfwDiameter`, `Papers.arxiv_2607_11460.sfwVMax`,
  `Papers.arxiv_2607_11460.sfwQCorr`: feasible region `conv(X) × [0, λ_max]` in
  `WithLp 2 (E × ℝ)` (coinciding with `X × [0, λ_max]` when `X` is convex), its diameter `D`,
  variance constant `V_max`, and convergence constant `Q_corr`.
* `Papers.arxiv_2607_11460.IsMomentumSFWTrajectory`,
  `Papers.arxiv_2607_11460.IsMomentumSFWTrajectory.mem_feasible`,
  `Papers.arxiv_2607_11460.IsMomentumSFWTrajectory.mem_feasible_of_convex`: Algorithm 2 trajectory
  semantics using `Optimization.IsLinearMinOracle` and iterate feasibility.
* `Papers.arxiv_2607_11460.MomentumSFWHypotheses`: complete standing and local hypotheses of
  `thm: convergence of SFW`, including convexity `convex_X : Convex ℝ X` of the feasible set.
* `Papers.arxiv_2607_11460.exists_minimizer_smoothedWDROObj`,
  `Papers.arxiv_2607_11460.exists_minimizer_smoothedWDROObj_of_convex`: existence of a minimizer
  `(x*, λ*)` on `conv(X) × [0, λ_max]` and on `X × [0, λ_max]` when `X` is convex.

## Source correspondence

* `wdro.tex:272-274` (`X` convex): `MomentumSFWHypotheses.convex_X`, `sfwFeasibleSet_eq_of_convex`,
  `IsMomentumSFWTrajectory.mem_feasible_of_convex`, `exists_minimizer_smoothedWDROObj_of_convex`.
* `wdro.tex:603-619` (`alg: Momentum stochastic FW`): `sfwProcessMeasure`,
  `IsMomentumSFWTrajectory`.
* `wdro.tex:697-730` (`thm: convergence of SFW`), with `Q_corr` at `wdro.tex:705-716` and `V_max` at
  `wdro.tex:720-729`: `sfwAlpha`, `sfwBeta`, `sfwFeasibleSet`, `sfwDiameter`, `sfwVMax`,
  `sfwQCorr`, `MomentumSFWHypotheses`, `exists_minimizer_smoothedWDROObj`,
  `exists_minimizer_smoothedWDROObj_of_convex`.

## Formalization notes

* Irreparably false convergence claim: `thm: convergence of SFW` (`wdro.tex:697-730`) does not hold
  as stated because `mcMiniBatchGradLam` / `mcMiniBatchGradX` with constant sampling budget `S` can
  remain systematically biased (see `ConvergenceCounterexample.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Step-size and momentum schedules, product process measure, and constants -/

section Definitions

/-- Frank-Wolfe step-size schedule `α_t = 2 / (t + 7)` from `thm: convergence of SFW`. -/
def sfwAlpha (t : ℕ) : ℝ := 2 / ((t : ℝ) + 7)

/-- Definitional unfolding of `sfwAlpha`. -/
theorem sfwAlpha_def (t : ℕ) : sfwAlpha t = 2 / ((t : ℝ) + 7) := by rfl

/-- Step size `sfwAlpha t` lies in `[0, 1]` for all `t : ℕ`. -/
theorem sfwAlpha_mem_Icc (t : ℕ) : sfwAlpha t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sfwAlpha_def]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) t]

/-- Momentum schedule `β_t = 4 / (t + 8)^(2/3)` from `thm: convergence of SFW`. -/
def sfwBeta (t : ℕ) : ℝ := 4 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3)

/-- Definitional unfolding of `sfwBeta`. -/
theorem sfwBeta_def (t : ℕ) : sfwBeta t = 4 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by rfl

/-- Initial momentum coefficient satisfies `β_0 = 1`. -/
theorem sfwBeta_zero : sfwBeta 0 = 1 := by
  rw [sfwBeta_def]
  simp only [CharP.cast_eq_zero, zero_add]
  have hpow : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow, div_self (by norm_num)]

/-- Momentum term `sfwBeta t` lies in `[0, 1]` for all `t : ℕ`. -/
theorem sfwBeta_mem_Icc (t : ℕ) : sfwBeta t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sfwBeta_def]
  refine ⟨by positivity, ?_⟩
  have h4 : (4 : ℝ) = (8 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow : (4 : ℝ) ≤ ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by
    rw [h4]
    exact Real.rpow_le_rpow (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)
  exact (div_le_one (by positivity)).mpr hpow

/-- Canonical infinite product probability measure generating independent mini-batch and
Monte Carlo samples across iterations `t : ℕ`. -/
def sfwProcessMeasure {d N : ℕ} (b S : ℕ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) :=
  Measure.infinitePi (fun _ : ℕ ↦ mcBatchMeasure b S ξHat σ)

/-- Definitional unfolding of `sfwProcessMeasure`. -/
theorem sfwProcessMeasure_def {d N : ℕ} (b S : ℕ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) :
    sfwProcessMeasure b S ξHat σ = Measure.infinitePi (fun _ : ℕ ↦ mcBatchMeasure b S ξHat σ) := by
  rfl

/-- `sfwProcessMeasure b S ξHat σ` is a probability measure whenever `b ≤ N`. -/
theorem isProbabilityMeasure_sfwProcessMeasure {d N b S : ℕ} (hbN : b ≤ N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (sfwProcessMeasure b S ξHat σ) := by
  rw [sfwProcessMeasure_def]
  have : IsProbabilityMeasure (mcBatchMeasure b S ξHat σ) :=
    isProbabilityMeasure_mcBatchMeasure hbN ξHat σ
  infer_instance

/-- Relaxed primal-dual feasible domain `conv(X) × [0, λ_max]` embedded in `WithLp 2 (E × ℝ)`. -/
def sfwFeasibleSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (lamMax : ℝ) : Set (WithLp 2 (E × ℝ)) :=
  WithLp.toLp 2 '' (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax)

/-- Definitional unfolding of `sfwFeasibleSet`. -/
theorem sfwFeasibleSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (lamMax : ℝ) :
    sfwFeasibleSet X lamMax = WithLp.toLp 2 '' (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax) := by
  rfl

/-- Membership characterization for `sfwFeasibleSet`. -/
theorem mem_sfwFeasibleSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {lamMax : ℝ} {p : WithLp 2 (E × ℝ)} :
    p ∈ sfwFeasibleSet X lamMax ↔
      (WithLp.ofLp p).1 ∈ convexHull ℝ X ∧ (WithLp.ofLp p).2 ∈ Set.Icc (0 : ℝ) lamMax := by
  rw [sfwFeasibleSet_def]
  constructor
  · rintro ⟨⟨x, lam⟩, h, rfl⟩
    exact h
  · intro h
    exact ⟨WithLp.ofLp p, h, rfl⟩

/-- When `X` is convex (`wdro.tex:272`), `sfwFeasibleSet X lamMax` coincides with the embedding
of `X × [0, λ_max]` into `WithLp 2 (E × ℝ)`. -/
theorem sfwFeasibleSet_eq_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX : Convex ℝ X) (lamMax : ℝ) :
    sfwFeasibleSet X lamMax = WithLp.toLp 2 '' (X ×ˢ Set.Icc (0 : ℝ) lamMax) := by
  rw [sfwFeasibleSet_def, hX.convexHull_eq]

/-- Diameter `D = diam(conv(X) × [0, λ_max])` in the Hilbert norm `WithLp 2 (E × ℝ)`. -/
def sfwDiameter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (lamMax : ℝ) : ℝ :=
  Metric.diam (sfwFeasibleSet X lamMax)

/-- Definitional unfolding of `sfwDiameter`. -/
theorem sfwDiameter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (lamMax : ℝ) :
    sfwDiameter X lamMax = Metric.diam (sfwFeasibleSet X lamMax) := by
  rfl

/-- Total variance bound constant `V_max` from `thm: convergence of SFW` (`wdro.tex:720-729`). -/
def sfwVMax (M C Cc : ℝ) (N b S d : ℕ) (lamMax μ Lc σ ε : ℝ) : ℝ :=
  (4 * (C ^ 2 + Cc ^ 2) / ((b : ℝ) * S)) * Real.exp (4 * M / ε) *
      (1 + 4 * lamMax * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) *
      (1 + 2 * lamMax * Lc * σ ^ 2 / ε) ^ d +
    ((N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * (C ^ 2 + Cc ^ 2)

/-- Definitional unfolding of `sfwVMax`. -/
theorem sfwVMax_def (M C Cc : ℝ) (N b S d : ℕ) (lamMax μ Lc σ ε : ℝ) :
    sfwVMax M C Cc N b S d lamMax μ Lc σ ε =
      (4 * (C ^ 2 + Cc ^ 2) / ((b : ℝ) * S)) * Real.exp (4 * M / ε) *
          (1 + 4 * lamMax * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) *
          (1 + 2 * lamMax * Lc * σ ^ 2 / ε) ^ d +
        ((N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * (C ^ 2 + Cc ^ 2) := by
  rfl

/-- Convergence rate constant `Q_corr` from `thm: convergence of SFW` (`wdro.tex:705-716`). -/
def sfwQCorr (F0 FStar g0Norm LF D Vmax : ℝ) : ℝ :=
  max ((9 : ℝ) ^ ((1 : ℝ) / 3) * (F0 - FStar))
    (LF * D / 2 + 2 * D * max (3 * g0Norm) (Real.sqrt (16 * Vmax + 2 * LF ^ 2 * D ^ 2)))

/-- Definitional unfolding of `sfwQCorr`. -/
theorem sfwQCorr_def (F0 FStar g0Norm LF D Vmax : ℝ) :
    sfwQCorr F0 FStar g0Norm LF D Vmax =
      max ((9 : ℝ) ^ ((1 : ℝ) / 3) * (F0 - FStar))
        (LF * D / 2 + 2 * D * max (3 * g0Norm) (Real.sqrt (16 * Vmax + 2 * LF ^ 2 * D ^ 2))) := by
  rfl

end Definitions

/-! ### 2. Algorithm 2 trajectory semantics and hypothesis bundle -/

section TrajectoryAndHypotheses

/-- **Stochastic Frank-Wolfe trajectory (`alg: Momentum stochastic FW`, `wdro.tex:603-619`)**:
stochastic Frank-Wolfe trajectory with momentum and mini-batch self-normalized importance sampling
over `sfwFeasibleSet X lamMax`. -/
structure IsMomentumSFWTrajectory {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (X : Set E) (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε ϱ lamMax : ℝ)
    (x0 : E) (lam0 : ℝ) (α β : ℕ → ℝ) {S : ℕ}
    (x : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E)
    (lam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ)
    (mX : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E)
    (mLam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ)
    (v : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) →
      WithLp 2 (E × ℝ)) : Prop where
  init_x : ∀ ω, x 0 ω = x0
  init_lam : ∀ ω, lam 0 ω = lam0
  init_mX : ∀ ω, mX 0 ω = mcMiniBatchGradX f c ξHat ε x0 lam0 (ω 0).1 (ω 0).2
  init_mLam : ∀ ω, mLam 0 ω = mcMiniBatchGradLam f c ξHat ε ϱ x0 lam0 (ω 0).1 (ω 0).2
  lmo : ∀ t ω, Optimization.IsLinearMinOracle (sfwFeasibleSet X lamMax)
    (WithLp.toLp 2 (mX t ω, mLam t ω)) (v t ω)
  step_x : ∀ t ω, x (t + 1) ω = (1 - α t) • x t ω + α t • (WithLp.ofLp (v t ω)).1
  step_lam : ∀ t ω, lam (t + 1) ω = (1 - α t) * lam t ω + α t * (WithLp.ofLp (v t ω)).2
  step_mX : ∀ t ω, mX (t + 1) ω =
    β (t + 1) • mcMiniBatchGradX f c ξHat ε (x (t + 1) ω) (lam (t + 1) ω)
      (ω (t + 1)).1 (ω (t + 1)).2 + (1 - β (t + 1)) • mX t ω
  step_mLam : ∀ t ω, mLam (t + 1) ω =
    β (t + 1) * mcMiniBatchGradLam f c ξHat ε ϱ (x (t + 1) ω) (lam (t + 1) ω)
      (ω (t + 1)).1 (ω (t + 1)).2 + (1 - β (t + 1)) * mLam t ω
  measurable_x : ∀ t, Measurable (x t)
  measurable_lam : ∀ t, Measurable (lam t)
  measurable_v : ∀ t, Measurable (fun ω ↦ WithLp.ofLp (v t ω))

/-- Every iterate `(x_t(ω), λ_t(ω))` of `alg: Momentum stochastic FW` remains in
`conv(X) × [0, λ_max]`. -/
theorem IsMomentumSFWTrajectory.mem_feasible {d N S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε ϱ lamMax : ℝ}
    {x0 : E} {lam0 : ℝ} {α β : ℕ → ℝ}
    {x : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E}
    {lam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ}
    {mX : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E}
    {mLam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ}
    {v : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) →
      WithLp 2 (E × ℝ)}
    (htraj : IsMomentumSFWTrajectory X f c ξHat ε ϱ lamMax x0 lam0 α β x lam mX mLam v)
    (hx0 : x0 ∈ convexHull ℝ X) (hlam0 : lam0 ∈ Set.Icc 0 lamMax)
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (ω) :
    x t ω ∈ convexHull ℝ X ∧ lam t ω ∈ Set.Icc 0 lamMax := by
  induction t with
  | zero =>
    rw [htraj.init_x, htraj.init_lam]
    exact ⟨hx0, hlam0⟩
  | succ t ih =>
    have hv := mem_sfwFeasibleSet_iff.mp (htraj.lmo t ω).mem
    have hαt := hα t
    have h1 : 0 ≤ 1 - α t := sub_nonneg.mpr hαt.2
    have h2 : 0 ≤ α t := hαt.1
    have hsum : (1 - α t) + α t = 1 := sub_add_cancel 1 (α t)
    rw [htraj.step_x, htraj.step_lam]
    exact ⟨(convex_convexHull ℝ X) ih.1 hv.1 h1 h2 hsum,
      (convex_Icc (0 : ℝ) lamMax) ih.2 hv.2 h1 h2 hsum⟩

/-- When `X` is convex (`wdro.tex:272`) and `x0 ∈ X`, every iterate `(x_t(ω), λ_t(ω))` of
`alg: Momentum stochastic FW` remains in `X × [0, λ_max]` (`wdro.tex:698`). -/
theorem IsMomentumSFWTrajectory.mem_feasible_of_convex {d N S : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε ϱ lamMax : ℝ}
    {x0 : E} {lam0 : ℝ} {α β : ℕ → ℝ}
    {x : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E}
    {lam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ}
    {mX : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E}
    {mLam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ}
    {v : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) →
      WithLp 2 (E × ℝ)}
    (htraj : IsMomentumSFWTrajectory X f c ξHat ε ϱ lamMax x0 lam0 α β x lam mX mLam v)
    (hX : Convex ℝ X) (hx0 : x0 ∈ X) (hlam0 : lam0 ∈ Set.Icc 0 lamMax)
    (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (ω) :
    x t ω ∈ X ∧ lam t ω ∈ Set.Icc 0 lamMax := by
  have h := htraj.mem_feasible (subset_convexHull ℝ X hx0) hlam0 hα t ω
  rwa [hX.convexHull_eq] at h

/-- Complete standing and local hypotheses of `thm: convergence of SFW` (`wdro.tex:697-730`). -/
structure MomentumSFWHypotheses {d N b S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (X : Set E) (Xi : Set (EuclideanSpace ℝ (Fin d)))
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε σ ϱ M C μ Lc Cc lamMax : ℝ)
    (x0 : E) (lam0 LF : ℝ) (xStar : E) (lamStar : ℝ)
    (x : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E)
    (lam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ)
    (mX : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E)
    (mLam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ)
    (v : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) →
      WithLp 2 (E × ℝ)) : Prop where
  assump1 : IsSmoothConvexObjective X Xi f
  assump2 : IsCompactScenarioDecision X Xi
  convex_X : Convex ℝ X
  assump3 : HasQuadraticCostBounds Xi c μ Lc
  ambient : HasAmbientGaussianBounds X f c M C μ Lc
  centers_in_Xi : ∀ k : Fin N, ξHat k ∈ Xi
  N_ge_two : 2 ≤ N
  b_pos : 1 ≤ b
  b_le_N : b ≤ N
  S_pos : 1 ≤ S
  eps_pos : 0 < ε
  sigma_pos : 0 < σ
  rho_gt : Lc * σ ^ 2 * d < ϱ
  M_pos : 0 < M
  M_eq : M = unifLossNorm X Xi f
  C_pos : 0 < C
  grad_bound : ∀ x ∈ convexHull ℝ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C
  Cc_eq : Cc = maxCostOnXi Xi c
  Cc_pos : 0 < Cc
  lamMax_eq : lamMax = lambdaMaxExplicit M ϱ Lc σ d
  x0_mem : x0 ∈ convexHull ℝ X
  lam0_mem : lam0 ∈ Set.Ico 0 lamMax
  LF_pos : 0 < LF
  grad_lip : LipschitzOnWith LF.toNNReal
    (gradient fun p : WithLp 2 (E × ℝ) ↦
      smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2)
    (sfwFeasibleSet X lamMax)
  opt_mem : xStar ∈ convexHull ℝ X ∧ lamStar ∈ Set.Icc 0 lamMax
  opt_min : ∀ y ∈ convexHull ℝ X, ∀ l ∈ Set.Icc 0 lamMax,
    smoothedWDROObj f c ξHat ε σ ϱ xStar lamStar ≤ smoothedWDROObj f c ξHat ε σ ϱ y l
  trajectory : IsMomentumSFWTrajectory X f c ξHat ε ϱ lamMax x0 lam0 sfwAlpha sfwBeta x lam mX
    mLam v

/-- Existence of a global minimizer `(xStar, lamStar) ∈ conv(X) × [0, λ_max]` of `F`. -/
theorem exists_minimizer_smoothedWDROObj {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompactScenarioDecision X Xi)
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {M C μ Lc : ℝ} (hamb : HasAmbientGaussianBounds X f c M C μ Lc)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ lamMax : ℝ} (hε : 0 < ε)
    (hlamMax : 0 ≤ lamMax) :
    ∃ xStar ∈ convexHull ℝ X, ∃ lamStar ∈ Set.Icc (0 : ℝ) lamMax,
      ∀ y ∈ convexHull ℝ X, ∀ l ∈ Set.Icc (0 : ℝ) lamMax,
        smoothedWDROObj f c ξHat ε σ ϱ xStar lamStar ≤ smoothedWDROObj f c ξHat ε σ ϱ y l := by
  obtain ⟨U, hXU, hambU⟩ := hamb.exists_on
  obtain ⟨x₀, hx₀⟩ := hcomp.nonempty_X
  have hcont : ContinuousOn (fun p : E × ℝ ↦ smoothedWDROObj f c ξHat ε σ ϱ p.1 p.2)
      (convexHull ℝ X ×ˢ Set.Icc 0 lamMax) := by
    have hcd := contDiffOn_smoothedWDROObj_of_finiteDimensional hambU ξHat hε (σ := σ) (ϱ := ϱ)
    refine hcd.continuousOn.mono (Set.prod_mono hXU fun l hl ↦ ?_)
    rw [hasAmbientGaussianBoundsOn_def] at hambU
    have hLc : 0 < Lc := hambU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hσ : σ = 0
    · simp only [hσ, ↓reduceIte, Set.mem_Ioi]
      linarith [hl.1]
    · simp only [hσ, ↓reduceIte, Set.mem_Ioi]
      have hpos : 0 < ε / (4 * Lc * σ ^ 2) := div_pos hε (mul_pos (mul_pos (by norm_num) hLc)
        (sq_pos_of_ne_zero hσ))
      linarith [hl.1]
  have hK : IsCompact (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax) :=
    hcomp.isCompact_X.convexHull.prod isCompact_Icc
  have hne : (convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax).Nonempty :=
    ⟨(x₀, 0), subset_convexHull ℝ X hx₀, le_rfl, hlamMax⟩
  obtain ⟨⟨xStar, lamStar⟩, hmem, hmin⟩ := hK.exists_isMinOn hne hcont
  exact ⟨xStar, hmem.1, lamStar, hmem.2, fun y hy l hl ↦
    hmin (show (y, l) ∈ convexHull ℝ X ×ˢ Set.Icc (0 : ℝ) lamMax from ⟨hy, hl⟩)⟩

/-- When `X` is convex (`wdro.tex:272`), existence of a global minimizer
`(xStar, lamStar) ∈ X × [0, λ_max]` of `F` (`wdro.tex:704`). -/
theorem exists_minimizer_smoothedWDROObj_of_convex {d N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X)
    (hcomp : IsCompactScenarioDecision X Xi)
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {M C μ Lc : ℝ} (hamb : HasAmbientGaussianBounds X f c M C μ Lc)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε σ ϱ lamMax : ℝ} (hε : 0 < ε)
    (hlamMax : 0 ≤ lamMax) :
    ∃ xStar ∈ X, ∃ lamStar ∈ Set.Icc (0 : ℝ) lamMax,
      ∀ y ∈ X, ∀ l ∈ Set.Icc (0 : ℝ) lamMax,
        smoothedWDROObj f c ξHat ε σ ϱ xStar lamStar ≤ smoothedWDROObj f c ξHat ε σ ϱ y l := by
  simpa only [hX.convexHull_eq] using
    exists_minimizer_smoothedWDROObj hcomp hamb ξHat hε hlamMax

end TrajectoryAndHypotheses

end Papers.arxiv_2607_11460

end
