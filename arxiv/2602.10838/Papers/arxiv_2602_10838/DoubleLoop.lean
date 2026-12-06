module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.Defs
public import Papers.arxiv_2602_10838.OccupancyAndKL
public import Papers.arxiv_2602_10838.MirrorDescentTools
public import Papers.arxiv_2602_10838.BellmanAndDPP
public import Papers.arxiv_2602_10838.MirrorDescentAndTD

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Double-Loop Actor-Critic Stability and Convergence (`arXiv:2602.10838`)

Algorithm 2 (`algo:double_loop_ac`) with `M(n)` inner temporal-difference critic steps per policy
mirror-descent outer step, plus inner critic linear convergence (`thm:inner_convergence`),
one-step policy value monotonicity (`lemma:value_bound`), uniform parameter and KL stability
under logarithmic inner-step growth (`thm:bounded_under_log_growth`), sublinear `O(1 / n)`
convergence (`thm:linear_convergence_log_growth`), and exponential (linear) convergence under
concentrability and linear inner-step growth (`thm:exponential_conv`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10838.tdInnerStep`, `Papers.arxiv_2602_10838.doubleLoopOuterStep`,
  `Papers.arxiv_2602_10838.doubleLoopState`, `Papers.arxiv_2602_10838.doubleLoopTheta`,
  `Papers.arxiv_2602_10838.doubleLoopPolicy`, `Papers.arxiv_2602_10838.doubleLoopInnerTheta`:
  double-loop actor-critic iterates.
* `Papers.arxiv_2602_10838.tdInnerStep_contraction`,
  `Papers.arxiv_2602_10838.thm_inner_convergence`,
  `Papers.arxiv_2602_10838.thm_inner_convergence_norm`: inner TD loop contraction and linear
  convergence.
* `Papers.arxiv_2602_10838.lemma_value_bound`: repaired one-step policy value improvement bound
  with `τ * lam ≤ 1`.
* `Papers.arxiv_2602_10838.thm_bounded_under_log_growth`,
  `Papers.arxiv_2602_10838.doubleLoop_bounded_under_log_growth`: uniform stability of `‖θ^n‖`,
  `‖l_n‖`, `KL(π^n(·|s) | μ)`, and critic error `‖θ^n - θ_{π^n}‖` for all `cConst > 0` and all
  `0 < h < min (Γ / (2 * (1 + γ))) (1 / Γ)`.
* `Papers.arxiv_2602_10838.thm_linear_convergence_log_growth`: repaired sublinear `O(1 / n)`
  convergence under logarithmic inner-step growth.
* `Papers.arxiv_2602_10838.thm_exponential_conv`: repaired exponential convergence under
  concentrability and linear inner-step growth.

## Source correspondence

* `arxiv_11_02-3.tex`: Section 4 (Algorithm 2, lines `L383-493`) and Sections
  9–10 (`L1111-1463`).

## Formalization Notes and proof notes

* `lemma:value_bound` (`L436-442`, `L1190` of `arXiv:2602.10838`): the statement omits the
  step-size condition `0 < τ`, `0 < lam`, `τ * lam ≤ 1`, which is used at `L1190` (`τ ≤ 1 / λ`).
* `thm:linear_convergence_log_growth` (`L473-479`, `L1353`): omits `0 < τ`, `0 < lam`, and
  `τ * lam < 1` (fails for `τ * lam > 1`, counterexample in `Errata.lean`) as well as the
  non-empty minimum guard `0 < n`, and `L1353` writes `2 R^2 / c^2` instead of `2 R / c^2`.
* `thm:exponential_conv` (`L482-493`, `L1360-1461`): `L485` inverts the step-size bound and
  omits `(1 - γ)`, stating `0 ≤ τ λ ≤ (ξ - 1) / ξ` instead of `(1 - γ) / ξ ≤ τ λ < 1`
  (matching `1 / λ < τ ξ'` at `L1421` with `ξ' = ξ / (1 - γ)`), `L486` states `c ≥ 0` instead of
  `c > 0`, `L490` drops `(1 - γ)` from the rate `min ((1 - γ) / ξ) c`, and `L1443`/`L1459`
  divide by `|κ e^{2c} - 1|`, which can vanish.
* `thm:bounded_under_log_growth` (`L448-456`, `L1258-1305`): `0 < cConst` is the `log(0)` domain
  guard (matching `L475` and `L1302`), and tail-splitting at a threshold index `N₀` proves the
  stated uniform bounds for all `c > 0` and all `0 < h < min (Γ / (2(1+γ))) (1 / Γ)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_10838

section LocalHelpers

private theorem abs_integral_le_of_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν) {M : ℝ}
    (hM : ∀ x : α, |f x| ≤ M) : |∫ x : α, f x ∂ν| ≤ M :=
  abs_integral_le_integral_abs.trans ((integral_mono hf.abs (integrable_const M) hM).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))

private theorem integral_bb_le_norm {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : BoundedBorelMap α ℝ) : |∫ x : α, f x ∂ν| ≤ ‖f‖ :=
  abs_integral_le_of_le ν (f.integrable ν) f.norm_coe_le_norm

end LocalHelpers

section Algorithm2

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- One inner temporal-difference critic step `θ ↦ θ - h • g(θ, π)`. -/
noncomputable def tdInnerStep (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  θ - h • semiGradient P c μ β γ τ hφ θ pi.toKernel

theorem tdInnerStep_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θ : EuclideanSpace ℝ (Fin N)) :
    tdInnerStep P c μ β γ τ h hφ pi θ = θ - h • semiGradient P c μ β γ τ hφ θ pi.toKernel := by
  rfl

/-- One outer iteration of Algorithm 2: `M n` inner TD steps
starting from `state.1`, followed by one policy mirror-descent update from `state.2`. -/
noncomputable def doubleLoopOuterStep (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (n : ℕ) (state : EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ) :
    EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ :=
  let θNext := (tdInnerStep P c μ β γ τ h hφ state.2)^[M n] state.1
  (θNext, mdNextPolicy φ hφ τ lam θNext state.2)

theorem doubleLoopOuterStep_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (n : ℕ) (state : EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ) :
    doubleLoopOuterStep P c μ β γ τ h lam hφ M n state =
      let θNext := (tdInnerStep P c μ β γ τ h hφ state.2)^[M n] state.1
      (θNext, mdNextPolicy φ hφ τ lam θNext state.2) := by rfl

/-- Sequence of outer `(θ^n, π^n)` iterates of Algorithm 2. -/
noncomputable def doubleLoopState (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ℕ → EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ :=
  Nat.rec (θ₀, pi₀) fun n st ↦ doubleLoopOuterStep P c μ β γ τ h lam hφ M n st

theorem doubleLoopState_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ =
      Nat.rec (θ₀, pi₀) fun n st ↦ doubleLoopOuterStep P c μ β γ τ h lam hφ M n st := by rfl

@[simp] theorem doubleLoopState_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ 0 = (θ₀, pi₀) := by rfl

theorem doubleLoopState_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1) =
      doubleLoopOuterStep P c μ β γ τ h lam hφ M n
        (doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ n) := by rfl

/-- Outer critic parameters `θ^n` of Algorithm 2. -/
noncomputable def doubleLoopTheta (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  (doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ n).1

theorem doubleLoopTheta_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n =
      (doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ n).1 := by rfl

@[simp] theorem doubleLoopTheta_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ 0 = θ₀ := by rfl

theorem doubleLoopTheta_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1) =
      (tdInnerStep P c μ β γ τ h hφ ((doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ n).2))^[M n]
        (doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n) := by rfl

/-- Outer policy iterates `π^n` of Algorithm 2. -/
noncomputable def doubleLoopPolicy (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    AdmissiblePolicy S A μ :=
  (doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ n).2

theorem doubleLoopPolicy_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n =
      (doubleLoopState P c μ β γ τ h lam hφ M θ₀ pi₀ n).2 := by rfl

@[simp] theorem doubleLoopPolicy_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ 0 = pi₀ := by rfl

theorem doubleLoopPolicy_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1) =
      mdNextPolicy φ hφ τ lam (doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1))
        (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) := by rfl

/-- Inner temporal-difference critic iterate `θ^{n, k}` at outer step `n` and inner step `k`. -/
noncomputable def doubleLoopInnerTheta (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n k : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  (tdInnerStep P c μ β γ τ h hφ (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n))^[k]
    (doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n)

theorem doubleLoopInnerTheta_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n k : ℕ) :
    doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n k =
      (tdInnerStep P c μ β γ τ h hφ (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n))^[k]
        (doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n) := by rfl

@[simp] theorem doubleLoopInnerTheta_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n 0 =
      doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n := by simp [doubleLoopInnerTheta_def]

theorem doubleLoopInnerTheta_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n k : ℕ) :
    doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n (k + 1) =
      tdInnerStep P c μ β γ τ h hφ (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n)
        (doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n k) := by
  simp [doubleLoopInnerTheta_def, Function.iterate_succ_apply']

theorem doubleLoopInnerTheta_M (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ] (β : Measure (S × A))
    (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n (M n) =
      doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1) := by
  rw [doubleLoopInnerTheta_def, doubleLoopTheta_succ, doubleLoopPolicy_def]

end Algorithm2

section InnerConvergence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

private theorem lt_inv_gammaConst_of_lt_div {γ h : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    {β : Measure (S × A)} (hβ : HasPositiveFeatureCov φ β) [IsProbabilityMeasure β]
    (hh : h < gammaConst γ φ β / (2 * (1 + γ))) : h < 1 / gammaConst γ φ β := by
  have hG_pos := gammaConst_pos hγ₀ hγ₁ hβ
  have hG_le1 : gammaConst γ φ β ≤ 1 :=
    (gammaConst_le_one_sub_sqrt hγ₀ hγ₁ hφ hβ).trans (by linarith [Real.sqrt_nonneg γ])
  have h1 : gammaConst γ φ β / (2 * (1 + γ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2 : (1 / 2 : ℝ) < 1 / gammaConst γ φ β := by
    rw [div_lt_div_iff₀ (by norm_num) hG_pos]; linarith
  exact hh.trans (h1.trans_lt h2)

/-- One-step squared-norm contraction for the inner TD update (`L1142-1172`). -/
theorem tdInnerStep_contraction (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (pi : AdmissiblePolicy S A μ) (θ θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa) :
    ‖tdInnerStep P c μ β γ τ h hφ pi θ - θPi‖ ^ 2 ≤
      (1 - h * gammaConst γ φ β) * ‖θ - θPi‖ ^ 2 := by
  set Γ := gammaConst γ φ β
  set g := semiGradient P c μ β γ τ hφ θ pi.toKernel
  have hquad : 2 * (1 + γ) * h ^ 2 ≤ h * Γ := by
    have hmul : 2 * (1 + γ) * h ≤ Γ :=
      (le_div_iff₀' (by linarith)).mp ((hh₁.le).trans (min_le_left _ _))
    nlinarith [hh₀.le]
  have hmon : -inner ℝ g (θ - θPi) ≤ -Γ * ‖θ - θPi‖ ^ 2 :=
    neg_inner_semiGradient_sub_le P c μ β hγ₀ hγ₁ τ hφ pi θ θPi hθPi
  have hg2 : ‖g‖ ^ 2 ≤ 2 * (1 + γ) * ‖θ - θPi‖ ^ 2 :=
    lemma_bound_g_squared P c μ β hγ₀ hγ₁ τ hφ pi θ θPi hθPi
  have hexp : ‖tdInnerStep P c μ β γ τ h hφ pi θ - θPi‖ ^ 2 =
      ‖θ - θPi‖ ^ 2 - 2 * h * inner ℝ g (θ - θPi) + h ^ 2 * ‖g‖ ^ 2 := by
    rw [tdInnerStep_def, sub_right_comm, norm_sub_sq_real, inner_smul_right,
      real_inner_comm (θ - θPi) g, norm_smul, Real.norm_of_nonneg hh₀.le, mul_pow]
    ring
  rw [hexp]
  have h2mon : -2 * h * inner ℝ g (θ - θPi) ≤ -2 * h * Γ * ‖θ - θPi‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hmon (by linarith : 0 ≤ 2 * h)]
  have h2g : h ^ 2 * ‖g‖ ^ 2 ≤ 2 * (1 + γ) * h ^ 2 * ‖θ - θPi‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hg2 (sq_nonneg h)]
  nlinarith [sq_nonneg ‖θ - θPi‖]

/-- Linear convergence of the inner TD loop (Theorem 4.2, `L428-432`). -/
theorem thm_inner_convergence (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (n : ℕ) (θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A,
      policyQValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) sa =
        linearQApprox φ θPi sa) :
    ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1) - θPi‖ ^ 2 ≤
      Real.exp (-((M n : ℝ) * h * gammaConst γ φ β)) *
        ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ ^ 2 := by
  set Γ := gammaConst γ φ β
  have h1hG : 0 ≤ 1 - h * Γ := by
    have : h * Γ < 1 :=
      (lt_div_iff₀ (gammaConst_pos hγ₀ hγ₁ hβ)).mp (lt_of_lt_of_le hh₁ (min_le_right _ _))
    linarith
  have hiter : ∀ k : ℕ,
      ‖doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n k - θPi‖ ^ 2 ≤
        (1 - h * Γ) ^ k * ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [doubleLoopInnerTheta_succ]
      calc ‖tdInnerStep P c μ β γ τ h hφ
              (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n)
              (doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n k) - θPi‖ ^ 2
          ≤ (1 - h * Γ) *
              ‖doubleLoopInnerTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n k - θPi‖ ^ 2 :=
            tdInnerStep_contraction P c μ β hγ₀ hγ₁ hh₀ hφ hh₁ _ _ θPi hθPi
        _ ≤ (1 - h * Γ) * ((1 - h * Γ) ^ k *
              ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih h1hG
        _ = (1 - h * Γ) ^ (k + 1) *
              ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ ^ 2 := by
            rw [pow_succ']; ring
  have hM_bound := (doubleLoopInnerTheta_M P c μ β γ τ h lam hφ M θ₀ pi₀ n) ▸ hiter (M n)
  have hexp_one : 1 - h * Γ ≤ Real.exp (-(h * Γ)) :=
    (by ring : 1 - h * Γ = -(h * Γ) + 1).symm ▸ Real.add_one_le_exp (-(h * Γ))
  have hexp_pow : (1 - h * Γ) ^ M n ≤ Real.exp (-((M n : ℝ) * h * Γ)) := by
    refine (pow_le_pow_left₀ h1hG hexp_one (M n)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  exact hM_bound.trans (mul_le_mul_of_nonneg_right hexp_pow (sq_nonneg _))

/-- Norm form of `thm_inner_convergence`:
`‖θ^{n+1} - θ_{π^n}‖ ≤ exp(-M(n) h Γ / 2) * ‖θ^n - θ_{π^n}‖`. -/
theorem thm_inner_convergence_norm (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (n : ℕ) (θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A,
      policyQValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) sa =
        linearQApprox φ θPi sa) :
    ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1) - θPi‖ ≤
      Real.exp (-((M n : ℝ) * h * gammaConst γ φ β) / 2) *
        ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ := by
  have hsq := thm_inner_convergence P c μ β hγ₀ hγ₁ hh₀ hφ hβ hh₁ M θ₀ pi₀ n θPi hθPi
  have hexp_sq : Real.exp (-((M n : ℝ) * h * gammaConst γ φ β)) =
      (Real.exp (-((M n : ℝ) * h * gammaConst γ φ β) / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

end InnerConvergence

section ValueBound

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- Repaired one-step policy value bound (Lemma 4.3, `L436-442`, `L1184-1216`)
with explicit `0 < τ`, `0 < lam`, `τ * lam ≤ 1`. -/
theorem lemma_value_bound (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam ≤ 1)
    (hh₀ : 0 < h) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (n : ℕ) (θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A,
      policyQValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) sa =
        linearQApprox φ θPi sa)
    (s : S) :
    policyVValueBB P c μ γ τ hγ₀ hγ₁ (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ≤
        policyVValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1)) s ∧
      policyVValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1)) s ≤
        policyVValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) s +
          (2 * Real.exp (-((M n : ℝ) * h * gammaConst γ φ β) / 2) / (1 - γ)) *
            ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ := by
  refine ⟨policyVValueBB_optPolicy_le P c μ γ τ hγ₀ hγ₁ hτ _ s, ?_⟩
  have hstep := oneStep_value_sub_le P c μ hγ₀ hγ₁ hlam hτlam hφ
    (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n)
    (doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (n + 1)) θPi hθPi s
  rw [← doubleLoopPolicy_succ P c μ β γ τ h lam hφ M θ₀ pi₀ n] at hstep
  have herr := thm_inner_convergence_norm P c μ β hγ₀ hγ₁ hh₀ hφ hβ hh₁ M θ₀ pi₀ n θPi hθPi
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 / (1 - γ))
  linarith [show (2 / (1 - γ)) * (Real.exp (-((M n : ℝ) * h * gammaConst γ φ β) / 2) *
      ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖) =
      (2 * Real.exp (-((M n : ℝ) * h * gammaConst γ φ β) / 2) / (1 - γ)) *
        ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi‖ by ring]

end ValueBound

section BoundedUnderLogGrowth

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

private theorem inv_sq_succ_le_sub_inv {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [show (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by
    field_simp [hk_pos.ne']; ring]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

private theorem sum_Ico_inv_sq_le {N₀ : ℕ} (hN : 1 ≤ N₀) (n : ℕ) :
    ∑ k ∈ Finset.Ico N₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (N₀ : ℝ) := by
  by_cases hn : n ≤ N₀
  · rw [Finset.Ico_eq_empty (not_lt.mpr hn), Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    let g : ℕ → ℝ := fun j ↦ 1 / ((N₀ + j : ℕ) : ℝ)
    have hterm (j : ℕ) : (1 : ℝ) / (((N₀ + j : ℕ) : ℝ) + 1) ^ 2 ≤ g j - g (j + 1) := by
      have hk := le_trans hN (Nat.le_add_right N₀ j)
      simpa [g, Nat.cast_add, add_assoc] using inv_sq_succ_le_sub_inv hk
    have hsum := Finset.sum_le_sum (s := Finset.range (n - N₀)) fun j _ ↦ hterm j
    rw [Finset.sum_range_sub' g (n - N₀)] at hsum
    have hgn : 0 ≤ g (n - N₀) := by dsimp [g]; positivity
    have hg0 : g 0 = 1 / (N₀ : ℝ) := by simp [g]
    linarith

private theorem sum_range_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) ^ 2 =
        ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by simp) fun j _ ↦ ?_
      simp [add_comm 1 j, Nat.cast_add]
    have h1 := sum_Ico_inv_sq_le (le_rfl : 1 ≤ 1) (m + 1)
    rw [Nat.cast_one, div_one] at h1
    have h1' : ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := htail ▸ h1
    have h0 : (1 : ℝ) / ((0 : ℝ) + 1) ^ 2 = 1 := by norm_num
    linarith

private theorem exp_neg_innerStep_le_inv_sq {h Γ cConst : ℝ} (hh : 0 < h) (hΓ : 0 < Γ)
    (hc : 0 < cConst) {M : ℕ → ℕ}
    (hM : ∀ k : ℕ, (4 / (h * Γ)) * Real.log (cConst * ((k : ℝ) + 1)) ≤ (M k : ℝ))
    (k : ℕ) :
    Real.exp (-((M k : ℝ) * h * Γ) / 2) ≤ 1 / (cConst ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hx_pos : 0 < cConst * ((k : ℝ) + 1) := by positivity
  have hmul : 2 * Real.log (cConst * ((k : ℝ) + 1)) ≤ (M k : ℝ) * h * Γ / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (hM k) (by positivity : 0 ≤ h * Γ / 2)
    have hne : h * Γ ≠ 0 := (mul_pos hh hΓ).ne'
    have heq : (4 / (h * Γ)) * Real.log (cConst * ((k : ℝ) + 1)) * (h * Γ / 2) =
        2 * Real.log (cConst * ((k : ℝ) + 1)) := by field_simp [hne]; ring
    linarith
  have hexp_eq : Real.exp (-(2 * Real.log (cConst * ((k : ℝ) + 1)))) =
      1 / (cConst ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx_pos]
    field_simp [hx_pos.ne']
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq hexp_eq

private theorem norm_normalizedLogDensityBB_mdNextPolicy_le_of_bound {μ : Measure A}
    [IsProbabilityMeasure μ] (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    {τ lam B : ℝ} (hτlam : 0 ≤ 1 - τ * lam) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (θ : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ)
    (hθ : ∀ sa : S × A, |linearQApprox φ θ sa| ≤ B) :
    ‖(mdNextPolicy φ hφ τ lam θ pi).normalizedLogDensityBB‖ ≤
      (1 - τ * lam) * ‖pi.normalizedLogDensityBB‖ + 2 * lam * B := by
  refine (BoundedBorelMap.norm_le (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
  rw [AdmissiblePolicy.normalizedLogDensityBB_apply,
    mdNextPolicy_normalizedLogDensity_eq φ hφ τ lam θ pi s a, Real.norm_eq_abs]
  have h1 : |pi.normalizedLogDensity s a| ≤ ‖pi.normalizedLogDensityBB‖ := by
    simpa using pi.normalizedLogDensityBB.norm_coe_le_norm (s, a)
  have hint_abs : |∫ a' : A, linearQApprox φ θ (s, a') ∂μ| ≤ B :=
    abs_integral_le_of_le μ
      (((linearQApproxBB hφ θ).compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable
        μ |>.congr (ae_of_all _ fun _ ↦ by simp [BoundedBorelMap.compL_apply]))
      fun a' ↦ hθ (s, a')
  have hq : |linearQApprox φ θ (s, a) - ∫ a' : A, linearQApprox φ θ (s, a') ∂μ| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hθ (s, a)])
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hτlam, abs_of_nonneg hlam]
  nlinarith [mul_le_mul_of_nonneg_left h1 hτlam, mul_le_mul_of_nonneg_left hq hlam]

/-- Uniform bounds on `‖θ^n‖` and `‖l_n‖` under logarithmic inner-step growth for all `cConst >
0` and all
`0 < h < min (Γ / (2 * (1 + γ))) (1 / Γ)`. -/
theorem doubleLoop_uniform_bounds_of_log_growth (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam cConst : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (hh₀ : 0 < h) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (hcConst : 0 < cConst) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ R_θ ≥ 0, ∃ R_l ≥ 0, ∀ n : ℕ,
      ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n‖ ≤ R_θ ∧
        ‖(doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n).normalizedLogDensityBB‖ ≤ R_l := by
  set Γ := gammaConst γ φ β
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hβ
  have hlamβ_pos : 0 < lambdaBeta φ β := hasPositiveFeatureCov_iff.mp hβ
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  set θ := doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀
  set pi := doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀
  let θPi : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun k ↦ Classical.choose (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal) (pi k))
  have hθPi : ∀ (k : ℕ) (sa : S × A),
      policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa = linearQApprox φ (θPi k) sa :=
    fun k ↦ Classical.choose_spec (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal) (pi k))
  let lNorm : ℕ → ℝ := fun k ↦ ‖(pi k).normalizedLogDensityBB‖
  let L : ℕ → ℝ := prefixSup lNorm
  have hlNorm_nn (k : ℕ) : 0 ≤ lNorm k := norm_nonneg _
  have hL_nn (k : ℕ) : 0 ≤ L k := prefixSup_nonneg hlNorm_nn k
  let expFac : ℕ → ℝ := fun k ↦ Real.exp (-((M k : ℝ) * h * Γ) / 2)
  have hexp_pos (k : ℕ) : 0 < expFac k := Real.exp_pos _
  have hexp_le1 (k : ℕ) : expFac k ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ (M k : ℝ) * h * Γ))
      zero_le_two)
  have hexp_sq (k : ℕ) : expFac k ≤ 1 / (cConst ^ 2 * ((k : ℝ) + 1) ^ 2) :=
    exp_neg_innerStep_le_inv_sq hh₀ hΓ_pos hcConst hM k
  let C₀ : ℝ := ‖c‖ / ((1 - γ) * lambdaBeta φ β)
  let C₁ : ℝ := τ * γ / ((1 - γ) * lambdaBeta φ β)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hθPi_bound (k : ℕ) : ‖θPi k‖ ≤ C₀ + C₁ * lNorm k := by
    have hkl : ∀ s : S, (klDiv ((pi k).toKernel s) μ).toReal ≤ lNorm k :=
      fun s ↦ (pi k).toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB s
    exact (norm_thetaPi_le_of_kl_bound P c μ β hγ₀ hγ₁ hτ.le (hlNorm_nn k) hφ hβ (pi k)
      hkl (θPi k) (hθPi k)).trans_eq (by dsimp [C₀, C₁]; ring)
  let cGamma : ℝ := max 1 (2 * γ / (1 - γ))
  have hcGamma_nn : 0 ≤ cGamma := le_trans zero_le_one (le_max_left _ _)
  let D₁ : ℝ := 5 * C₁
  have hD₁_nn : 0 ≤ D₁ := by positivity
  obtain ⟨N₀, hN₀_ge⟩ :=
    exists_nat_ge (max 1 (max (2 / cConst ^ 2) (4 * cGamma * D₁ / (τ * cConst ^ 2))))
  have hN₀_one : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := (le_max_left _ _).trans hN₀_ge
    exact_mod_cast this
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀_one
  have hN₀_half : 1 / (cConst ^ 2 * (N₀ : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 / cConst ^ 2 ≤ (N₀ : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN₀_ge)
    have h2 : 2 ≤ cConst ^ 2 * (N₀ : ℝ) := (div_le_iff₀' (sq_pos_of_pos hcConst)).mp h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h2]
  have hN₀_tail : ∀ n : ℕ, ∑ k ∈ Finset.Ico N₀ n, expFac k ≤ 1 / (cConst ^ 2 * (N₀ : ℝ)) := by
    intro n
    calc ∑ k ∈ Finset.Ico N₀ n, expFac k
        ≤ ∑ k ∈ Finset.Ico N₀ n, 1 / (cConst ^ 2 * ((k : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hexp_sq k
      _ = (1 / cConst ^ 2) * ∑ k ∈ Finset.Ico N₀ n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (one_div_mul_one_div (cConst ^ 2) _).symm
      _ ≤ (1 / cConst ^ 2) * (1 / (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hN₀_one n) (by positivity)
      _ = 1 / (cConst ^ 2 * (N₀ : ℝ)) := one_div_mul_one_div _ _
  have hN₀_exp : ∀ k : ℕ, N₀ ≤ k → expFac k ≤ 1 / 2 := by
    intro k hk
    have hk_le : (N₀ : ℝ) ≤ ((k : ℝ) + 1) ^ 2 :=
      (Nat.cast_le.mpr hk).trans (by nlinarith only [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    have hinv : 1 / (cConst ^ 2 * ((k : ℝ) + 1) ^ 2) ≤ 1 / (cConst ^ 2 * (N₀ : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hk_le (sq_nonneg cConst))
    exact (hexp_sq k).trans (hinv.trans hN₀_half)
  let T₀ : ℝ := prefixSup (fun r ↦ ‖θ r‖) N₀
  have hT₀_nn : 0 ≤ T₀ := prefixSup_nonneg (fun r ↦ norm_nonneg _) N₀
  have hθ_step (k : ℕ) : ‖θ (k + 1)‖ ≤ 2 * (C₀ + C₁ * lNorm k) + expFac k * ‖θ k‖ := by
    have herr := thm_inner_convergence_norm P c μ β hγ₀ hγ₁ hh₀ hφ hβ hh₁ M θ₀ pi₀ k
      (θPi k) (hθPi k)
    have htri1 : ‖θ (k + 1)‖ ≤ ‖θPi k‖ + ‖θ (k + 1) - θPi k‖ :=
      (norm_le_norm_sub_add (θ (k + 1)) (θPi k)).trans_eq (add_comm _ _)
    have hexp_tri : expFac k * ‖θ k - θPi k‖ ≤ expFac k * ‖θ k‖ + expFac k * ‖θPi k‖ := by
      have hmul := mul_le_mul_of_nonneg_left (norm_sub_le (θ k) (θPi k)) (hexp_pos k).le
      linarith only [hmul]
    have h1p : (1 + expFac k) * ‖θPi k‖ ≤ 2 * (C₀ + C₁ * lNorm k) := mul_le_mul
      (by linarith only [hexp_le1 k]) (hθPi_bound k) (norm_nonneg _) (by positivity)
    linarith only [herr, htri1, hexp_tri, h1p]
  have hθ_le_in_window (n k : ℕ) (hk : k ≤ n) : ‖θ k‖ ≤ T₀ + 4 * (C₀ + C₁ * L n) := by
    have htail_nn : 0 ≤ 4 * (C₀ + C₁ * L n) :=
      mul_nonneg (by norm_num) (add_nonneg hC₀_nn (mul_nonneg hC₁_nn (hL_nn n)))
    induction k with
    | zero => linarith only [le_prefixSup (a := fun r ↦ ‖θ r‖) (Nat.zero_le N₀), htail_nn]
    | succ m ih =>
      by_cases hm : m + 1 ≤ N₀
      · linarith only [le_prefixSup (a := fun r ↦ ‖θ r‖) hm, htail_nn]
      · have hm_ge : N₀ ≤ m := by omega
        have hl_le : lNorm m ≤ L n := le_prefixSup (Nat.le_of_succ_le hk)
        have h1 : 2 * (C₀ + C₁ * lNorm m) ≤ 2 * (C₀ + C₁ * L n) := by gcongr
        have h2 : expFac m * ‖θ m‖ ≤ (1 / 2) * (T₀ + 4 * (C₀ + C₁ * L n)) :=
          mul_le_mul (hN₀_exp m hm_ge) (ih (Nat.le_of_succ_le hk)) (norm_nonneg _) (by norm_num)
        linarith only [hθ_step m, h1, h2, hT₀_nn]
  let D₀ : ℝ := T₀ + 5 * C₀
  have hD₀_nn : 0 ≤ D₀ := add_nonneg hT₀_nn (mul_nonneg (by norm_num) hC₀_nn)
  have herr_in_window (n k : ℕ) (hk : k ≤ n) : ‖θ k - θPi k‖ ≤ D₀ + D₁ * L n := by
    have h3 : ‖θPi k‖ ≤ C₀ + C₁ * L n := (hθPi_bound k).trans (by gcongr; exact le_prefixSup hk)
    dsimp [D₀, D₁]; linarith only [norm_sub_le (θ k) (θPi k), hθ_le_in_window n k hk, h3]
  let piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  let V0 := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi₀
  let Vstar := policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar
  have hV_bound (k : ℕ) (s : S) :
      Vstar s ≤ policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi k) s ∧
        policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi k) s ≤
          V0 s + (2 / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact ⟨policyVValueBB_optPolicy_le P c μ γ τ hγ₀ hγ₁ hτ pi₀ s, le_rfl⟩
    | succ m ih =>
      have hv := lemma_value_bound P c μ β hγ₀ hγ₁ hτ hlam hτlam.le hh₀ hφ hβ hh₁ M θ₀ pi₀ m
        (θPi m) (hθPi m) s
      refine ⟨hv.1, ?_⟩
      rw [Finset.sum_range_succ, mul_add]
      have hdiv_eq : (2 / (1 - γ)) * (expFac m * ‖θ m - θPi m‖) =
          (2 * expFac m / (1 - γ)) * ‖θ m - θPi m‖ := by ring
      linarith only [hv.2, ih.2, hdiv_eq]
  have hV_norm (k : ℕ) :
      ‖policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi k)‖ ≤
        ‖V0‖ + ‖Vstar‖ + (2 / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ := by
    have hs_nn : 0 ≤ (2 / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp_pos j).le (norm_nonneg _))
    refine (BoundedBorelMap.norm_le
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hs_nn)).mpr fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have ⟨hlo, hhi⟩ := hV_bound k s
    have hVstar_abs := abs_le.mp (Vstar.norm_coe_le_norm s)
    have hV0_abs := abs_le.mp (V0.norm_coe_le_norm s)
    exact ⟨by linarith only [hlo, hVstar_abs.1, norm_nonneg V0, hs_nn],
      by linarith only [hhi, hV0_abs.2, norm_nonneg Vstar]⟩
  let α₁ : ℝ := ‖c‖ + γ * (‖V0‖ + ‖Vstar‖)
  have hα_def : α₁ = ‖c‖ + γ * (‖V0‖ + ‖Vstar‖) := rfl
  have hα₁_nn : 0 ≤ α₁ :=
    add_nonneg (norm_nonneg _) (mul_nonneg hγ₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hQ_norm (k : ℕ) :
      ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k)‖ ≤
        α₁ + (2 * γ / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ := by
    have hs_nn : 0 ≤ (2 * γ / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp_pos j).le (norm_nonneg _))
    refine (BoundedBorelMap.norm_le (add_nonneg hα₁_nn hs_nn)).mpr fun sa ↦ ?_
    rw [Real.norm_eq_abs, policyQValueBB_eq_qFromVFun, qFromVFun_def]
    have hint := integral_bb_le_norm (P sa) (policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi k))
    calc |c sa + γ * ∫ s' : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi k) s' ∂(P sa)|
        ≤ |c sa| + γ * |∫ s' : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi k) s' ∂(P sa)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hγ₀])
      _ ≤ ‖c‖ + γ * (‖V0‖ + ‖Vstar‖ +
            (2 / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖) :=
          add_le_add (Real.norm_eq_abs _ ▸ c.norm_coe_le_norm sa)
            (mul_le_mul_of_nonneg_left (hint.trans (hV_norm k)) hγ₀)
      _ = α₁ + (2 * γ / (1 - γ)) * ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ := by
          have hcoeff : γ * (2 / (1 - γ)) = 2 * γ / (1 - γ) := by ring
          rw [hα_def, mul_add, ← add_assoc, ← mul_assoc, hcoeff]
  have hQθ_bound (k : ℕ) (sa : S × A) :
      |linearQApprox φ (θ (k + 1)) sa| ≤
        α₁ + cGamma * ∑ j ∈ Finset.range (k + 1), expFac j * ‖θ j - θPi j‖ := by
    have hdiff : |linearQApprox φ (θ (k + 1)) sa - policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa| ≤
        expFac k * ‖θ k - θPi k‖ := by
      rw [hθPi k sa, ← linearQApprox_sub]
      exact (abs_linearQApprox_le hφ _ sa).trans
        (thm_inner_convergence_norm P c μ β hγ₀ hγ₁ hh₀ hφ hβ hh₁ M θ₀ pi₀ k (θPi k) (hθPi k))
    have hq_pt : |policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa| ≤
        ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k)‖ :=
      Real.norm_eq_abs _ ▸ (policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k)).norm_coe_le_norm sa
    have htri : |linearQApprox φ (θ (k + 1)) sa| ≤
        |policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa| +
          |linearQApprox φ (θ (k + 1)) sa - policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa| := by
      calc |linearQApprox φ (θ (k + 1)) sa|
          = |policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa +
              (linearQApprox φ (θ (k + 1)) sa - policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi k) sa)| :=
            by rw [add_sub_cancel]
        _ ≤ _ := abs_add_le _ _
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, expFac j * ‖θ j - θPi j‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp_pos j).le (norm_nonneg _)
    have h2g_le := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * γ / (1 - γ))) hsum_nn
    have h1_le : expFac k * ‖θ k - θPi k‖ ≤ cGamma * (expFac k * ‖θ k - θPi k‖) :=
      le_mul_of_one_le_left (mul_nonneg (hexp_pos k).le (norm_nonneg _)) (le_max_left _ _)
    rw [Finset.sum_range_succ, mul_add]
    linarith only [hdiff, hq_pt.trans (hQ_norm k), htri, h2g_le, h1_le]
  let S_head : ℝ := ∑ j ∈ Finset.range N₀, expFac j * ‖θ j - θPi j‖
  have hS_head_nn : 0 ≤ S_head :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp_pos j).le (norm_nonneg _)
  let C_tail : ℝ := 2 * lam * (α₁ + cGamma * (S_head + D₀ / (cConst ^ 2 * (N₀ : ℝ))))
  have hC_tail_nn : 0 ≤ C_tail := mul_nonneg (by positivity) (add_nonneg hα₁_nn
    (mul_nonneg hcGamma_nn (add_nonneg hS_head_nn (div_nonneg hD₀_nn (by positivity)))))
  have hlNorm_rec (n : ℕ) (hn : N₀ ≤ n) :
      lNorm (n + 1) ≤ (1 - τ * lam / 2) * L n + C_tail := by
    have hsplit : Finset.range (n + 1) = Finset.range N₀ ∪ Finset.Ico N₀ (n + 1) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N₀) (Nat.le_succ_of_le hn)]
    have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ (n + 1)) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have herr_sum : ∑ j ∈ Finset.range (n + 1), expFac j * ‖θ j - θPi j‖ ≤
        S_head + (D₀ + D₁ * L n) / (cConst ^ 2 * (N₀ : ℝ)) := by
      rw [hsplit, Finset.sum_union hdisj]
      have htail_le : ∑ j ∈ Finset.Ico N₀ (n + 1), expFac j * ‖θ j - θPi j‖ ≤
          (D₀ + D₁ * L n) * ∑ j ∈ Finset.Ico N₀ (n + 1), expFac j := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [mul_comm (D₀ + D₁ * L n)]
        exact mul_le_mul_of_nonneg_left
          (herr_in_window n j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)) (hexp_pos j).le
      have htail2 : (D₀ + D₁ * L n) * ∑ j ∈ Finset.Ico N₀ (n + 1), expFac j ≤
          (D₀ + D₁ * L n) / (cConst ^ 2 * (N₀ : ℝ)) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (hN₀_tail (n + 1))
          (add_nonneg hD₀_nn (mul_nonneg hD₁_nn (hL_nn n)))
      linarith only [htail_le, htail2]
    have hB_nn : 0 ≤ α₁ + cGamma * (S_head + (D₀ + D₁ * L n) / (cConst ^ 2 * (N₀ : ℝ))) :=
      add_nonneg hα₁_nn (mul_nonneg hcGamma_nn (add_nonneg hS_head_nn
        (div_nonneg (add_nonneg hD₀_nn (mul_nonneg hD₁_nn (hL_nn n))) (by positivity))))
    have hQθ_n : ∀ sa : S × A, |linearQApprox φ (θ (n + 1)) sa| ≤
        α₁ + cGamma * (S_head + (D₀ + D₁ * L n) / (cConst ^ 2 * (N₀ : ℝ))) := fun sa ↦
      (hQθ_bound n sa).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_sum hcGamma_nn))
    have hl := norm_normalizedLogDensityBB_mdNextPolicy_le_of_bound φ hφ
      (sub_nonneg.mpr hτlam.le) hlam.le hB_nn (θ (n + 1)) (pi n) hQθ_n
    rw [← doubleLoopPolicy_succ P c μ β γ τ h lam hφ M θ₀ pi₀ n] at hl
    have hcoeff_tail : 2 * lam * cGamma * D₁ / (cConst ^ 2 * (N₀ : ℝ)) ≤ τ * lam / 2 := by
      have h1 : 4 * cGamma * D₁ / (τ * cConst ^ 2) ≤ (N₀ : ℝ) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hN₀_ge)
      have h2 : 4 * cGamma * D₁ ≤ τ * cConst ^ 2 * (N₀ : ℝ) :=
        (div_le_iff₀' (mul_pos hτ (sq_pos_of_pos hcConst))).mp h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h2, hlam.le]
    have halg :
        2 * lam * (α₁ + cGamma * (S_head + (D₀ + D₁ * L n) / (cConst ^ 2 * (N₀ : ℝ)))) =
          (2 * lam * cGamma * D₁ / (cConst ^ 2 * (N₀ : ℝ))) * L n + C_tail := by
      dsimp [C_tail]; ring
    have h1 := mul_le_mul_of_nonneg_left (le_prefixSup (a := lNorm) (le_refl n))
      (sub_nonneg.mpr hτlam.le)
    have h2 := mul_le_mul_of_nonneg_right hcoeff_tail (hL_nn n)
    change lNorm (n + 1) ≤ _ at hl
    linarith only [hl, halg, h1, h2]
  let a : ℕ → ℝ := fun m ↦ lNorm (m + N₀)
  let κ : ℝ := 1 - τ * lam / 2
  have hκ0 : 0 ≤ κ := by dsimp [κ]; linarith only [hτlam]
  have hκ1 : κ < 1 := by dsimp [κ]; linarith only [mul_pos hτ hlam]
  have hL_shift (m : ℕ) : L (m + N₀) ≤ L N₀ + prefixSup a m := by
    refine prefixSup_le_iff.mpr fun r hr ↦ ?_
    by_cases hrN : r ≤ N₀
    · linarith only [le_prefixSup (a := lNorm) hrN,
        prefixSup_nonneg (fun j ↦ hlNorm_nn (j + N₀)) m]
    · have hsub : r - N₀ ≤ m := by omega
      have ha_eq : lNorm r = a (r - N₀) := by dsimp [a]; congr 1; omega
      linarith only [hL_nn N₀, ha_eq ▸ le_prefixSup (a := a) hsub]
  have ha_rec (m : ℕ) : a (m + 1) ≤ κ * prefixSup a m + (κ * L N₀ + C_tail) := by
    have hr : lNorm (m + N₀ + 1) ≤ κ * L (m + N₀) + C_tail :=
      hlNorm_rec (m + N₀) (Nat.le_add_left N₀ m)
    have h1 : a (m + 1) = lNorm (m + N₀ + 1) := by dsimp [a]; congr 1; omega
    have h2 := mul_le_mul_of_nonneg_left (hL_shift m) hκ0
    rw [h1]; linarith only [hr, h2]
  have ha_bdd := seq_le_of_sup_sequence_bound (fun m ↦ hlNorm_nn (m + N₀))
    (add_nonneg (mul_nonneg hκ0 (hL_nn N₀)) hC_tail_nn) hκ0 hκ1 ha_rec
  let R_l : ℝ := max (L N₀) (a 0 + (κ * L N₀ + C_tail) / (1 - κ))
  have hR_l_nn : 0 ≤ R_l := le_trans (hL_nn N₀) (le_max_left _ _)
  have hlNorm_bdd (n : ℕ) : lNorm n ≤ R_l := by
    by_cases hn : n ≤ N₀
    · exact (le_prefixSup hn).trans (le_max_left _ _)
    · have heq : n = (n - N₀) + N₀ := by omega
      rw [heq]; exact (ha_bdd (n - N₀)).trans (le_max_right _ _)
  let R_θ : ℝ := T₀ + 4 * (C₀ + C₁ * R_l)
  have hR_θ_nn : 0 ≤ R_θ :=
    add_nonneg hT₀_nn (mul_nonneg (by norm_num) (add_nonneg hC₀_nn (mul_nonneg hC₁_nn hR_l_nn)))
  have hθ_bdd (n : ℕ) : ‖θ n‖ ≤ R_θ := by
    have htail_nn : 0 ≤ 4 * (C₀ + C₁ * R_l) :=
      mul_nonneg (by norm_num) (add_nonneg hC₀_nn (mul_nonneg hC₁_nn hR_l_nn))
    induction n with
    | zero => linarith only [le_prefixSup (a := fun r ↦ ‖θ r‖) (Nat.zero_le N₀), htail_nn]
    | succ m ih =>
      by_cases hm : m + 1 ≤ N₀
      · linarith only [le_prefixSup (a := fun r ↦ ‖θ r‖) hm, htail_nn]
      · have hm_ge : N₀ ≤ m := by omega
        have h1 : 2 * (C₀ + C₁ * lNorm m) ≤ 2 * (C₀ + C₁ * R_l) := by gcongr; exact hlNorm_bdd m
        have h2 : expFac m * ‖θ m‖ ≤ (1 / 2) * R_θ :=
          mul_le_mul (hN₀_exp m hm_ge) ih (norm_nonneg _) (by norm_num)
        dsimp [R_θ] at h2 ⊢; linarith only [hθ_step m, h1, h2, hT₀_nn]
  exact ⟨R_θ, hR_θ_nn, R_l, hR_l_nn, fun n ↦ ⟨hθ_bdd n, hlNorm_bdd n⟩⟩

/-- Uniform stability of Algorithm 2 under logarithmic inner-step growth
(Theorem 4.4, `L448-456`), with `0 < cConst` domain guard. -/
theorem thm_bounded_under_log_growth (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam cConst : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (hh₀ : 0 < h) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (hcConst : 0 < cConst) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ R ≥ 0, ∀ (n : ℕ) (s : S),
      ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n‖ +
        (klDiv ((doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n).toKernel s) μ).toReal ≤ R := by
  obtain ⟨R_θ, hR_θ, R_l, hR_l, hbdd⟩ :=
    doubleLoop_uniform_bounds_of_log_growth P c μ β hγ₀ hγ₁ hτ hlam hτlam hh₀ hφ hβ hh₁ hreal
      hcConst M hM θ₀ pi₀
  refine ⟨R_θ + R_l, add_nonneg hR_θ hR_l, fun n s ↦ ?_⟩
  have h2 := ((doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n
    |>.toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB) s).trans (hbdd n).2
  exact add_le_add (hbdd n).1 h2

/-- Uniform critic-error and normalized log-density bounds under logarithmic inner-step growth. -/
theorem doubleLoop_bounded_under_log_growth (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam cConst : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (hh₀ : 0 < h) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
    (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (hcConst : 0 < cConst) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ R_θ ≥ 0, ∃ R_l ≥ 0, ∃ R_err ≥ 0,
      ∃ θPi : ℕ → EuclideanSpace ℝ (Fin N),
        (∀ (n : ℕ) (sa : S × A),
          policyQValueBB P c μ γ τ hγ₀ hγ₁
              (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) sa =
            linearQApprox φ (θPi n) sa) ∧
        ∀ n : ℕ,
          ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n‖ ≤ R_θ ∧
          ‖(doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n).normalizedLogDensityBB‖ ≤ R_l ∧
          ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n - θPi n‖ ≤ R_err := by
  obtain ⟨R_θ, hR_θ, R_l, hR_l, hbdd⟩ :=
    doubleLoop_uniform_bounds_of_log_growth P c μ β hγ₀ hγ₁ hτ hlam hτlam hh₀ hφ hβ hh₁ hreal
      hcConst M hM θ₀ pi₀
  let θPi : ℕ → EuclideanSpace ℝ (Fin N) := fun n ↦
    Classical.choose (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal)
      (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n))
  have hθPi : ∀ (n : ℕ) (sa : S × A),
      policyQValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) sa =
        linearQApprox φ (θPi n) sa :=
    fun n ↦ Classical.choose_spec (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal)
      (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n))
  have hlamβ_pos : 0 < lambdaBeta φ β := hasPositiveFeatureCov_iff.mp hβ
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  let R_pi : ℝ := (1 / ((1 - γ) * lambdaBeta φ β)) * (‖c‖ + τ * γ * R_l)
  refine ⟨R_θ, hR_θ, R_l, hR_l, R_θ + R_pi,
    add_nonneg hR_θ (by positivity), θPi, hθPi, fun n ↦ ?_⟩
  have hkl : ∀ s : S,
      (klDiv ((doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n).toKernel s) μ).toReal ≤ R_l :=
    fun s ↦ ((doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n
      |>.toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB) s).trans (hbdd n).2
  have hpi_norm := norm_thetaPi_le_of_kl_bound P c μ β hγ₀ hγ₁ hτ.le hR_l hφ hβ _ hkl (θPi n)
    (hθPi n)
  exact ⟨(hbdd n).1, (hbdd n).2, (norm_sub_le _ _).trans (add_le_add (hbdd n).1 hpi_norm)⟩

end BoundedUnderLogGrowth

section LinearConvergenceLogGrowth

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

private theorem toReal_klDiv_admissible_le {μ : Measure A} [IsProbabilityMeasure μ]
    (pi₁ pi₂ : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal ≤
      2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖ := by
  rw [pi₁.toReal_klDiv_toKernel_toKernel_eq pi₂ s]
  have hint : Integrable (fun a ↦ pi₁.logDensity s a - pi₂.logDensity s a) (pi₁.toKernel s) :=
    (((pi₁.logDensityBB - pi₂.logDensityBB).compL
      (fun a ↦ (s, a)) measurable_prodMk_left).integrable _).congr
      (ae_of_all _ fun _ ↦ by simp [BoundedBorelMap.compL_apply, BoundedBorelMap.sub_apply])
  calc ∫ a, (pi₁.logDensity s a - pi₂.logDensity s a) ∂(pi₁.toKernel s)
      ≤ ∫ _ : A, (2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖) ∂(pi₁.toKernel s) :=
        integral_mono hint (integrable_const _) fun a ↦
          (le_abs_self _).trans ((abs_sub _ _).trans
            (add_le_add (pi₁.abs_logDensity_le s a) (pi₂.abs_logDensity_le s a)))
    _ = 2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖ := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Repaired sublinear `O(1 / n)` convergence under logarithmic inner-step growth
(Theorem 4.5, `L473-479`, `L1325-1356`) with `0 < τ`, `0 < lam`,
`τ * lam < 1`, and `0 < n`. -/
theorem thm_linear_convergence_log_growth (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam cConst : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    (hh₀ : 0 < h) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < gammaConst γ φ β / (2 * (1 + γ)))
    (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (hcConst : 0 < cConst) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ a ≥ 0, ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n),
      Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
          (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
              (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ r) s ∂ρ -
            ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
              (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤ a / n := by
  have hh_min : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β) :=
    lt_min hh₁ (lt_inv_gammaConst_of_lt_div hγ₀ hγ₁ hφ hβ hh₁)
  obtain ⟨_, _, _, _, R_err, hR_err, θPi, hθPi, hbdd⟩ :=
    doubleLoop_bounded_under_log_growth P c μ β hγ₀ hγ₁ hτ hlam hτlam hh₀ hφ hβ hh_min hreal
      hcConst M hM θ₀ pi₀
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hβ
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  set piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  set V0 := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi₀
  set Vstar := policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar
  let K_init : ℝ := 2 * ‖piStar.potential‖ + 2 * ‖pi₀.potential‖
  let V_init : ℝ := ‖V0‖ + ‖Vstar‖
  let E_sum : ℝ := 2 * R_err / cConst ^ 2
  let a : ℝ := (1 / (lam * (1 - γ))) *
    (K_init + lam * V_init + lam * (2 + 2 / (1 - γ)) * E_sum)
  have ha_nn : 0 ≤ a := mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity))
  refine ⟨a, ha_nn, fun ρ _ n hn ↦ ?_⟩
  have hmain := thm_main_up_to_errors P c μ hγ₀ hγ₁ hτ hlam hτlam.le hφ
    (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀)
    (doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀)
    (fun k ↦ doubleLoopPolicy_succ P c μ β γ τ h lam hφ M θ₀ pi₀ k)
    θPi hθPi ρ hn
  let dStar := stateOccupancyMeasure P piStar.toKernel γ ρ
  have hdStar := isProbabilityMeasure_stateOccupancyMeasure P piStar.toKernel hγ₀ hγ₁ ρ
  have hkl_int :
      ∫ s : S, (klDiv (piStar.toKernel s) (pi₀.toKernel s)).toReal ∂dStar ≤ K_init := by
    calc ∫ s : S, (klDiv (piStar.toKernel s) (pi₀.toKernel s)).toReal ∂dStar
        ≤ ∫ _ : S, K_init ∂dStar :=
          integral_mono (integrable_toReal_klDiv_admissiblePolicy piStar pi₀ dStar)
            (integrable_const K_init) fun s ↦ toReal_klDiv_admissible_le piStar pi₀ s
      _ = K_init := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hv_int : ∫ s : S, V0 s ∂dStar - ∫ s : S, Vstar s ∂dStar ≤ V_init := by
    linarith [(abs_le.mp (integral_bb_le_norm dStar V0)).2,
      (abs_le.mp (integral_bb_le_norm dStar Vstar)).1]
  have herr_sum :
      ∑ k ∈ Finset.range n,
          ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (k + 1) - θPi k‖ ≤ E_sum := by
    have hterm (k : ℕ) :
        ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (k + 1) - θPi k‖ ≤
          (R_err / cConst ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
      have hconv := thm_inner_convergence_norm P c μ β hγ₀ hγ₁ hh₀ hφ hβ hh_min M θ₀ pi₀ k
        (θPi k) (hθPi k)
      have hexp := exp_neg_innerStep_le_inv_sq hh₀ hΓ_pos hcConst hM k
      calc ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (k + 1) - θPi k‖
          ≤ Real.exp (-((M k : ℝ) * h * gammaConst γ φ β) / 2) * R_err :=
            hconv.trans (mul_le_mul_of_nonneg_left (hbdd k).2.2 (Real.exp_pos _).le)
        _ ≤ (1 / (cConst ^ 2 * ((k : ℝ) + 1) ^ 2)) * R_err :=
            mul_le_mul_of_nonneg_right hexp hR_err
        _ = (R_err / cConst ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
    calc ∑ k ∈ Finset.range n,
            ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (k + 1) - θPi k‖
        ≤ ∑ k ∈ Finset.range n, (R_err / cConst ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (R_err / cConst ^ 2) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (R_err / cConst ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_inv_sq_le_two n) (by positivity)
      _ = E_sum := by dsimp [E_sum]; ring
  have hmain_le :
      (1 / (lam * (1 - γ) * n)) *
        (∫ s : S, (klDiv (piStar.toKernel s) (pi₀.toKernel s)).toReal ∂dStar +
          lam * (∫ s : S, V0 s ∂dStar - ∫ s : S, Vstar s ∂dStar) +
          lam * (2 + 2 / (1 - γ)) * ∑ k ∈ Finset.range n,
            ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (k + 1) - θPi k‖) ≤ a / n := by
    have hcoeff_nn : 0 ≤ lam * (2 + 2 / (1 - γ)) := by positivity
    have hinner := add_le_add
      (add_le_add hkl_int (mul_le_mul_of_nonneg_left hv_int hlam.le))
      (mul_le_mul_of_nonneg_left herr_sum hcoeff_nn)
    have hmul := mul_le_mul_of_nonneg_left hinner
      (by positivity : 0 ≤ 1 / (lam * (1 - γ) * n))
    refine hmul.trans_eq ?_
    have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [a]; field_simp [hlam.ne', h1γ_pos.ne', hn_pos]
  exact hmain.trans hmain_le

end LinearConvergenceLogGrowth

section ExponentialConvergence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

private theorem measure_le_of_ac_of_toReal_rnDeriv_le {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hac : ν₁ ≪ ν₂) {ξ : ℝ} (hle : ∀ᵐ x ∂ν₂, (ν₁.rnDeriv ν₂ x).toReal ≤ ξ) :
    ν₁ ≤ ENNReal.ofReal ξ • ν₂ := by
  have hle_enn : ν₁.rnDeriv ν₂ ≤ᵐ[ν₂] fun _ ↦ ENNReal.ofReal ξ := by
    filter_upwards [Measure.rnDeriv_lt_top ν₁ ν₂, hle] with x hx1 hx2
    rw [← ENNReal.ofReal_toReal hx1.ne]
    exact ENNReal.ofReal_le_ofReal hx2
  calc ν₁ = ν₂.withDensity (ν₁.rnDeriv ν₂) := (Measure.withDensity_rnDeriv_eq ν₁ ν₂ hac).symm
    _ ≤ ν₂.withDensity (fun _ ↦ ENNReal.ofReal ξ) := withDensity_mono hle_enn
    _ = ENNReal.ofReal ξ • ν₂ := withDensity_const _

private theorem stateOccupancyMeasure_opt_le_smul (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {μ : Measure A} [IsProbabilityMeasure μ] {γ τ ξ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hξ : 0 < ξ) (ρ : Measure S)
    [IsProbabilityMeasure ρ]
    (hdStar_ac : stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ ≪ ρ)
    (hdStar_le : ∀ᵐ s ∂ρ,
      ((stateOccupancyMeasure P
        (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ).rnDeriv ρ s).toReal ≤ ξ)
    (pi : Kernel S A) :
    stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ ≤
      ENNReal.ofReal (ξ / (1 - γ)) • stateOccupancyMeasure P pi γ ρ := by
  let piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  let dStar := stateOccupancyMeasure P piStar.toKernel γ ρ
  have hdStar_prob := isProbabilityMeasure_stateOccupancyMeasure P piStar.toKernel hγ₀ hγ₁ ρ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1 : dStar ≤ ENNReal.ofReal ξ • ρ :=
    measure_le_of_ac_of_toReal_rnDeriv_le hdStar_ac hdStar_le
  have h2 : ENNReal.ofReal (1 - γ) • ρ ≤ stateOccupancyMeasure P pi γ ρ :=
    stateOccupancyMeasure_ge_one_sub_gamma P pi γ ρ
  have h3 : ENNReal.ofReal (ξ / (1 - γ)) • (ENNReal.ofReal (1 - γ) • ρ) ≤
      ENNReal.ofReal (ξ / (1 - γ)) • stateOccupancyMeasure P pi γ ρ := by
    gcongr
  have hsmul : ENNReal.ofReal (ξ / (1 - γ)) • (ENNReal.ofReal (1 - γ) • ρ) =
      ENNReal.ofReal ξ • ρ := by
    rw [smul_smul, ← ENNReal.ofReal_mul (div_nonneg hξ.le h1γ.le),
      div_mul_cancel₀ _ h1γ.ne']
  exact h1.trans (hsmul ▸ h3)

private theorem abs_integral_softAdvantage_sub_approxAdvantage_le'
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (pi : AdmissiblePolicy S A μ) (θNext θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi sa = linearQApprox φ θPi sa)
    (m : Measure A) [IsProbabilityMeasure m] (s : S) :
    |∫ a : A, softAdvantage (policyQValueBB P c μ γ τ hγ₀ hγ₁ pi)
          (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi) τ pi (s, a) ∂m -
        ∫ a : A, approxAdvantage φ τ θNext pi (s, a) ∂m| ≤ 2 * ‖θNext - θPi‖ := by
  let Q := policyQValueBB P c μ γ τ hγ₀ hγ₁ pi
  let V := policyVValueBB P c μ γ τ hγ₀ hγ₁ pi
  have hQ_int : Integrable (fun a' ↦ Q (s, a')) (pi.toKernel s) :=
    ((Q.compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable _).congr
      (ae_of_all _ fun _ ↦ BoundedBorelMap.compL_apply _ _ _ _)
  have hQθ_int : Integrable (fun a' ↦ linearQApprox φ θNext (s, a')) (pi.toKernel s) :=
    (((linearQApproxBB hφ θNext).compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable
      _).congr (ae_of_all _ fun _ ↦ by simp [BoundedBorelMap.compL_apply])
  have hl_int : Integrable (fun a' ↦ τ * pi.logDensity s a') (pi.toKernel s) :=
    (((τ • pi.logDensityBB).compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable
      _).congr (ae_of_all _ fun _ ↦ by simp [BoundedBorelMap.compL_apply, smul_eq_mul])
  have hint : ∫ a', Q (s, a') ∂(pi.toKernel s) -
      ∫ a', linearQApprox φ θNext (s, a') ∂(pi.toKernel s) =
      ∫ a', linearQApprox φ (θPi - θNext) (s, a') ∂(pi.toKernel s) := by
    rw [← integral_sub hQ_int hQθ_int]
    exact integral_congr_ae (ae_of_all _ fun a' ↦ by
      dsimp only; rw [hθPi (s, a'), linearQApprox_sub])
  have hpt (a : A) : softAdvantage Q V τ pi (s, a) - approxAdvantage φ τ θNext pi (s, a) =
      linearQApprox φ (θPi - θNext) (s, a) -
        ∫ a', linearQApprox φ (θPi - θNext) (s, a') ∂(pi.toKernel s) := by
    rw [softAdvantage_def, approxAdvantage_def,
      policyVValueBB_eq_integral_q_add_kl P c μ γ τ hγ₀ hγ₁ pi s,
      integral_add hQ_int hl_int, integral_add hQθ_int hl_int]
    dsimp only [Q, V] at hint ⊢
    linarith [hθPi (s, a), linearQApprox_sub φ θPi θNext (s, a), hint]
  have hS_int : Integrable (fun a ↦ softAdvantage Q V τ pi (s, a)) m :=
    Integrable.of_bound
      ((measurable_softAdvantage _ _ τ pi).comp measurable_prodMk_left).aestronglyMeasurable
      _ (ae_of_all _ fun a ↦ abs_softAdvantage_le _ _ τ pi (s, a))
  have hdiff_int (ν : Measure A) [IsFiniteMeasure ν] :
      Integrable (fun a ↦ linearQApprox φ (θPi - θNext) (s, a)) ν :=
    (((linearQApproxBB hφ (θPi - θNext)).compL
      (fun a ↦ (s, a)) measurable_prodMk_left).integrable ν).congr
      (ae_of_all _ fun _ ↦ by simp [BoundedBorelMap.compL_apply])
  have heq : ∫ a, softAdvantage Q V τ pi (s, a) ∂m - ∫ a, approxAdvantage φ τ θNext pi (s, a) ∂m =
      ∫ a, linearQApprox φ (θPi - θNext) (s, a) ∂m -
        ∫ a', linearQApprox φ (θPi - θNext) (s, a') ∂(pi.toKernel s) := by
    rw [← integral_sub hS_int (integrable_approxAdvantage hφ τ θNext pi s m)]; simp_rw [hpt]
    rw [integral_sub (hdiff_int m) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hbound (ν : Measure A) [IsProbabilityMeasure ν] :
      |∫ a, linearQApprox φ (θPi - θNext) (s, a) ∂ν| ≤ ‖θNext - θPi‖ :=
    abs_integral_le_of_le ν (hdiff_int ν) fun a ↦ by
      simpa [norm_sub_rev] using abs_linearQApprox_le hφ (θPi - θNext) (s, a)
  rw [heq]; exact (abs_sub _ _).trans (by linarith [hbound m, hbound (pi.toKernel s)])

private theorem integrable_softAdvantage_kernel' {μ : Measure A} [IsProbabilityMeasure μ]
    (qPi : BoundedBorelMap (S × A) ℝ) (vPi : BoundedBorelMap S ℝ) (τ : ℝ)
    (pi piEval : AdmissiblePolicy S A μ) (dρ : Measure S) [IsFiniteMeasure dρ] :
    Integrable (fun s : S ↦ ∫ a : A, softAdvantage qPi vPi τ pi (s, a) ∂(piEval.toKernel s))
      dρ :=
  Integrable.of_bound
    ((measurable_softAdvantage qPi vPi τ pi).stronglyMeasurable.integral_kernel_prod_right'
      (κ := piEval.toKernel)).aestronglyMeasurable
    (‖qPi‖ + 2 * |τ| * ‖pi.potential‖ + ‖vPi‖)
    (ae_of_all _ fun s ↦ abs_integral_le_of_le (piEval.toKernel s)
      (Integrable.of_bound
        ((measurable_softAdvantage qPi vPi τ pi).comp measurable_prodMk_left).aestronglyMeasurable
        _ (ae_of_all _ fun a ↦ abs_softAdvantage_le qPi vPi τ pi (s, a)))
      fun a ↦ abs_softAdvantage_le qPi vPi τ pi (s, a))

private theorem integrable_approxAdvantage_kernel {μ : Measure A} [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ) (τ : ℝ)
    (θNext : EuclideanSpace ℝ (Fin N)) (pi piEval : AdmissiblePolicy S A μ)
    (dρ : Measure S) [IsFiniteMeasure dρ] :
    Integrable (fun s : S ↦
      ∫ a : A, approxAdvantage φ τ θNext pi (s, a) ∂(piEval.toKernel s)) dρ :=
  Integrable.of_bound
    ((measurable_approxAdvantage hφ τ θNext pi).stronglyMeasurable.integral_kernel_prod_right'
      (κ := piEval.toKernel)).aestronglyMeasurable
    (2 * (‖θNext‖ + 2 * |τ| * ‖pi.potential‖))
    (ae_of_all _ fun s ↦ abs_integral_le_of_le (piEval.toKernel s)
      (integrable_approxAdvantage hφ τ θNext pi s _)
      fun a ↦ abs_approxAdvantage_le hφ τ θNext pi (s, a))

private theorem integrable_mdStep_comb {μ : Measure A} [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin N)) (hφ : HasBoundedFeatures φ)
    (τ lam w : ℝ) (θNext : EuclideanSpace ℝ (Fin N)) (pi : AdmissiblePolicy S A μ)
    (dρ : Measure S) [IsFiniteMeasure dρ] :
    Integrable (fun s : S ↦
      ∫ a : A, approxAdvantage φ τ θNext pi (s, a)
          ∂((mdNextPolicy φ hφ τ lam θNext pi).toKernel s) +
        w * (klDiv ((mdNextPolicy φ hφ τ lam θNext pi).toKernel s) (pi.toKernel s)).toReal)
      dρ :=
  (integrable_approxAdvantage_kernel φ hφ τ θNext pi
      (mdNextPolicy φ hφ τ lam θNext pi) dρ).add
    ((integrable_toReal_klDiv_admissiblePolicy (mdNextPolicy φ hφ τ lam θNext pi) pi dρ).const_mul
      w)

/-- Repaired exponential convergence under concentrability and linear inner-step growth
(Theorem 4.6, `L482-493`, `L1358-1463`):
assumes `dStar ≪ ρ`, `‖d(dStar)/dρ‖_{∞} ≤ ξ`, `(1 - γ) / ξ ≤ τ * lam < 1`, `cConst > 0`,
`0 < h < Γ / (2 * (1 + γ))`, and `M n ≥ (4 * cConst / (h * Γ)) * (n + 1)`. -/
theorem thm_exponential_conv (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam cConst ξ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam)
    (hξ : 0 < ξ) (hconc : (1 - γ) / ξ ≤ τ * lam) (hτlam : τ * lam < 1)
    (hh₀ : 0 < h) {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < gammaConst γ φ β / (2 * (1 + γ)))
    (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (hcConst : 0 < cConst) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, (4 * cConst / (h * gammaConst γ φ β)) * ((n : ℝ) + 1) ≤ (M n : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hdStar_ac : stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ ≪ ρ)
    (hdStar_le : ∀ᵐ s ∂ρ,
      ((stateOccupancyMeasure P
        (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ).rnDeriv ρ s).toReal ≤ ξ) :
    ∃ b ≥ 0, ∀ n : ℕ,
      ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
          (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) s ∂ρ -
        ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
          (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ ≤
        b * Real.exp (-min ((1 - γ) / ξ) cConst * (n : ℝ)) := by
  set Γ := gammaConst γ φ β
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hβ
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hh_min : h < min (Γ / (2 * (1 + γ))) (1 / Γ) :=
    lt_min hh₁ (lt_inv_gammaConst_of_lt_div hγ₀ hγ₁ hφ hβ hh₁)
  have hM_log : ∀ n : ℕ, (4 / (h * Γ)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ) := by
    intro n
    have hlog : Real.log (cConst * ((n : ℝ) + 1)) ≤ cConst * ((n : ℝ) + 1) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 / (h * Γ))
    have heq : (4 / (h * Γ)) * (cConst * ((n : ℝ) + 1)) =
        (4 * cConst / (h * Γ)) * ((n : ℝ) + 1) := by ring
    exact (hmul.trans_eq heq).trans (hM n)
  obtain ⟨_, _, _, _, R_err, hR_err, θPi, hθPi, hbdd⟩ :=
    doubleLoop_bounded_under_log_growth P c μ β hγ₀ hγ₁ hτ hlam hτlam hh₀ hφ hβ hh_min hreal
      hcConst M hM_log θ₀ pi₀
  set piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  set dStar := stateOccupancyMeasure P piStar.toKernel γ ρ
  have hdStar_prob := isProbabilityMeasure_stateOccupancyMeasure P piStar.toKernel hγ₀ hγ₁ ρ
  set θ := doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀
  set pi := doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀
  set V := fun n ↦ policyVValueBB P c μ γ τ hγ₀ hγ₁ (pi n)
  set Q := fun n ↦ policyQValueBB P c μ γ τ hγ₀ hγ₁ (pi n)
  set Vstar := policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar
  let δ : ℕ → ℝ := fun n ↦ ∫ s : S, V n s ∂ρ - ∫ s : S, Vstar s ∂ρ
  let y : ℕ → ℝ := fun n ↦ ∫ s : S, (klDiv (piStar.toKernel s) ((pi n).toKernel s)).toReal ∂dStar
  have hδ_nn (n : ℕ) : 0 ≤ δ n :=
    sub_nonneg.mpr (integral_policyVValueBB_optPolicy_le P c μ γ τ hγ₀ hγ₁ hτ (pi n) ρ)
  have hy_nn (n : ℕ) : 0 ≤ y n := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  let C : ℝ := ξ / (1 - γ)
  have hC_pos : 0 < C := div_pos hξ h1γ_pos
  have hC_gt1 : 1 < C := (one_lt_div h1γ_pos).mpr ((div_lt_one hξ).mp (hconc.trans_lt hτlam))
  let κ : ℝ := 1 - (1 - γ) / ξ
  have hκ0 : 0 < κ := by dsimp [κ]; linarith only [hconc.trans_lt hτlam]
  have hlyap (n : ℕ) :
      δ (n + 1) + y (n + 1) / (lam * ξ) ≤
        κ * (δ n + y n / (lam * ξ)) + (4 / (1 - γ)) * ‖θ (n + 1) - θPi n‖ := by
    have hstep_pi : pi (n + 1) = mdNextPolicy φ hφ τ lam (θ (n + 1)) (pi n) :=
      doubleLoopPolicy_succ P c μ β γ τ h lam hφ M θ₀ pi₀ n
    have hpt3 (s : S) :
        (1 / lam) * ((klDiv (piStar.toKernel s) ((pi (n + 1)).toKernel s)).toReal -
            (klDiv (piStar.toKernel s) ((pi n).toKernel s)).toReal) ≤
          ∫ a : A, approxAdvantage φ τ (θ (n + 1)) (pi n) (s, a) ∂(piStar.toKernel s) -
            (∫ a : A, approxAdvantage φ τ (θ (n + 1)) (pi n) (s, a)
                ∂((pi (n + 1)).toKernel s) +
              (1 / lam) * (klDiv ((pi (n + 1)).toKernel s) ((pi n).toKernel s)).toReal) := by
      have h3 := mdNextPolicy_three_point φ hφ τ lam (θ (n + 1)) (pi n) s
        (piStar.toKernel s) (piStar.klDiv_toKernel_toKernel_ne_top (pi n) s)
      rw [← hstep_pi] at h3
      have hc (x : ℝ) : (1 / lam) * (lam * x) = x := by
        rw [← mul_assoc, one_div_mul_cancel hlam.ne', one_mul]
      have hmul := congrArg ((1 / lam) * ·) h3
      rw [mul_add, mul_add, mul_add, hc, hc] at hmul
      linarith only [hmul]
    let F : S → ℝ := fun s ↦
      ∫ a : A, approxAdvantage φ τ (θ (n + 1)) (pi n) (s, a) ∂((pi (n + 1)).toKernel s) +
        (1 / lam) * (klDiv ((pi (n + 1)).toKernel s) ((pi n).toKernel s)).toReal
    have hF_nonpos (s : S) : F s ≤ 0 := by
      dsimp [F]; rw [hstep_pi]
      exact mdNextPolicy_nonpos_step φ hφ τ hlam (θ (n + 1)) (pi n) s
    have hF_int (ν : Measure S) [IsFiniteMeasure ν] : Integrable F ν := by
      simpa [F, hstep_pi] using integrable_mdStep_comb φ hφ τ lam (1 / lam) (θ (n + 1)) (pi n) ν
    have hadv_approx_int :=
      integrable_approxAdvantage_kernel φ hφ τ (θ (n + 1)) (pi n) piStar dStar
    have hkl_int_diff : Integrable (fun s : S ↦ (1 / lam) *
        ((klDiv (piStar.toKernel s) ((pi (n + 1)).toKernel s)).toReal -
          (klDiv (piStar.toKernel s) ((pi n).toKernel s)).toReal)) dStar :=
      ((integrable_toReal_klDiv_admissiblePolicy piStar (pi (n + 1)) dStar).sub
        (integrable_toReal_klDiv_admissiblePolicy piStar (pi n) dStar)).const_mul (1 / lam)
    have hint_mono := integral_mono hkl_int_diff (hadv_approx_int.sub (hF_int dStar)) hpt3
    dsimp only [Pi.sub_apply] at hint_mono
    rw [integral_const_mul,
      integral_sub (integrable_toReal_klDiv_admissiblePolicy piStar (pi (n + 1)) dStar)
        (integrable_toReal_klDiv_admissiblePolicy piStar (pi n) dStar),
      integral_sub hadv_approx_int (hF_int dStar)] at hint_mono
    have hterm1 :
        ∫ s : S, ∫ a : A, approxAdvantage φ τ (θ (n + 1)) (pi n) (s, a)
            ∂(piStar.toKernel s) ∂dStar ≤
          (1 - γ) * (-δ n) - τ * y n + 2 * ‖θ (n + 1) - θPi n‖ := by
      have hadv_pt (s : S) :
          ∫ a : A, approxAdvantage φ τ (θ (n + 1)) (pi n) (s, a) ∂(piStar.toKernel s) ≤
            ∫ a : A, softAdvantage (Q n) (V n) τ (pi n) (s, a) ∂(piStar.toKernel s) +
              2 * ‖θ (n + 1) - θPi n‖ := by
        have h := (abs_le.mp (abs_integral_softAdvantage_sub_approxAdvantage_le' P c μ hγ₀ hγ₁ τ
          hφ (pi n) (θ (n + 1)) (θPi n) (hθPi n) (piStar.toKernel s) s)).1
        linarith only [h]
      have hsoft_int := integrable_softAdvantage_kernel' (Q n) (V n) τ (pi n) piStar dStar
      have hint1 := integral_mono hadv_approx_int (hsoft_int.add (integrable_const _)) hadv_pt
      dsimp only [Pi.add_apply] at hint1
      rw [integral_add hsoft_int (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul] at hint1
      have hpd := congrArg ((1 - γ) * ·)
        (performance_difference_advantage_eq P c μ γ τ hγ₀ hγ₁ ρ piStar (pi n))
      rw [← mul_assoc, mul_one_div_cancel h1γ_pos.ne', one_mul,
        integral_add hsoft_int
          ((integrable_toReal_klDiv_admissiblePolicy piStar (pi n) dStar).const_mul τ),
        integral_const_mul] at hpd
      dsimp [δ, y, Vstar, V] at hpd ⊢
      linarith only [hint1, hpd]
    have hterm2 : -∫ s : S, F s ∂dStar ≤
        -C * (1 - γ) * (δ (n + 1) - δ n) + 2 * C * ‖θ (n + 1) - θPi n‖ := by
      let dn1 := stateOccupancyMeasure P (pi (n + 1)).toKernel γ ρ
      have hdn1_prob :=
        isProbabilityMeasure_stateOccupancyMeasure P (pi (n + 1)).toKernel hγ₀ hγ₁ ρ
      have hmeas_le : dStar ≤ ENNReal.ofReal C • dn1 :=
        stateOccupancyMeasure_opt_le_smul P c hγ₀ hγ₁ hτ hξ ρ hdStar_ac hdStar_le
          (pi (n + 1)).toKernel
      have hneg_F : Integrable (fun s : S ↦ -F s) (ENNReal.ofReal C • dn1) :=
        (hF_int dn1).neg.smul_measure ENNReal.ofReal_ne_top
      have hmono_meas := integral_mono_measure hmeas_le
        (ae_of_all _ fun s ↦ neg_nonneg.mpr (hF_nonpos s)) hneg_F
      rw [integral_neg, integral_smul_measure, ENNReal.toReal_ofReal hC_pos.le, smul_eq_mul,
        integral_neg] at hmono_meas
      have htau_le : τ ≤ 1 / lam := (le_div_iff₀ hlam).mpr hτlam.le
      let D : S → ℝ := fun s ↦
        ∫ a : A, approxAdvantage φ τ (θ (n + 1)) (pi n) (s, a) ∂((pi (n + 1)).toKernel s) +
          τ * (klDiv ((pi (n + 1)).toKernel s) ((pi n).toKernel s)).toReal
      have hD_int : Integrable D dn1 := by
        simpa [D, hstep_pi] using integrable_mdStep_comb φ hφ τ lam τ (θ (n + 1)) (pi n) dn1
      have hD_le_F : ∫ s : S, D s ∂dn1 ≤ ∫ s : S, F s ∂dn1 := by
        refine integral_mono hD_int (hF_int dn1) fun s ↦ ?_
        dsimp [D, F]
        linarith only [mul_le_mul_of_nonneg_right htau_le
          (ENNReal.toReal_nonneg (a := klDiv ((pi (n + 1)).toKernel s) ((pi n).toKernel s)))]
      have hD_ge : (1 - γ) * (δ (n + 1) - δ n) - 2 * ‖θ (n + 1) - θPi n‖ ≤ ∫ s : S, D s ∂dn1 := by
        have hsoft_int := integrable_softAdvantage_kernel' (Q n) (V n) τ (pi n) (pi (n + 1)) dn1
        have hkl_dn1 :=
          (integrable_toReal_klDiv_admissiblePolicy (pi (n + 1)) (pi n) dn1).const_mul τ
        have hadv_pt (s : S) :
            ∫ a : A, softAdvantage (Q n) (V n) τ (pi n) (s, a) ∂((pi (n + 1)).toKernel s) +
                τ * (klDiv ((pi (n + 1)).toKernel s) ((pi n).toKernel s)).toReal -
                2 * ‖θ (n + 1) - θPi n‖ ≤ D s := by
          have h := (abs_le.mp (abs_integral_softAdvantage_sub_approxAdvantage_le' P c μ hγ₀ hγ₁ τ
            hφ (pi n) (θ (n + 1)) (θPi n) (hθPi n) ((pi (n + 1)).toKernel s) s)).2
          dsimp [D]; linarith only [h]
        have hint2 :=
          integral_mono ((hsoft_int.add hkl_dn1).sub (integrable_const _)) hD_int hadv_pt
        dsimp only [Pi.sub_apply] at hint2
        rw [integral_sub (hsoft_int.add hkl_dn1) (integrable_const _)] at hint2
        dsimp only [Pi.add_apply] at hint2
        rw [integral_add hsoft_int hkl_dn1, integral_const_mul, integral_const, probReal_univ,
          smul_eq_mul, one_mul] at hint2
        have hpd := congrArg ((1 - γ) * ·)
          (performance_difference_advantage_eq P c μ γ τ hγ₀ hγ₁ ρ (pi (n + 1)) (pi n))
        rw [← mul_assoc, mul_one_div_cancel h1γ_pos.ne', one_mul,
          integral_add hsoft_int hkl_dn1, integral_const_mul] at hpd
        dsimp [δ, V] at hpd ⊢; linarith only [hint2, hpd]
      have hmulC := mul_le_mul_of_nonneg_left (hD_ge.trans hD_le_F) hC_pos.le
      have heq : C * ((1 - γ) * (δ (n + 1) - δ n) - 2 * ‖θ (n + 1) - θPi n‖) =
          C * (1 - γ) * (δ (n + 1) - δ n) - 2 * C * ‖θ (n + 1) - θPi n‖ := by ring
      linarith only [hmono_meas, hmulC, heq]
    have hcomb : (1 / lam) * (y (n + 1) - y n) ≤
        (1 - γ) * (-δ n) - τ * y n - ξ * (δ (n + 1) - δ n) +
          2 * (C + 1) * ‖θ (n + 1) - θPi n‖ := by
      have hC_eq : C * (1 - γ) = ξ := by dsimp [C]; field_simp [h1γ_pos.ne']
      rw [show -C * (1 - γ) * (δ (n + 1) - δ n) = -(ξ * (δ (n + 1) - δ n)) by
        rw [← hC_eq]; ring] at hterm2
      dsimp [y] at hint_mono hterm1 ⊢; linarith only [hint_mono, hterm1, hterm2]
    have h1 : ξ * (δ (n + 1) + y (n + 1) / (lam * ξ)) = ξ * δ (n + 1) + y (n + 1) / lam := by
      field_simp [hlam.ne', hξ.ne']
    have h2 : (1 / lam) * (y (n + 1) - y n) + τ * y n =
        y (n + 1) / lam - ((1 - τ * lam) / lam) * y n := by field_simp [hlam.ne']; ring
    have hy_term : ((1 - τ * lam) / lam) * y n ≤ ξ * (κ * (y n / (lam * ξ))) := by
      have hle : 1 - τ * lam ≤ κ := by dsimp [κ]; linarith only [hconc]
      have hdiv := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hlam.le) (hy_nn n)
      refine hdiv.trans_eq ?_; field_simp [hlam.ne', hξ.ne']
    have hκ_delta : (ξ - (1 - γ)) * δ n = ξ * (κ * δ n) := by dsimp [κ]; field_simp [hξ.ne']
    have herr_term : 2 * (C + 1) * ‖θ (n + 1) - θPi n‖ ≤
        ξ * ((4 / (1 - γ)) * ‖θ (n + 1) - θPi n‖) := by
      have hc4 : 2 * (C + 1) ≤ ξ * (4 / (1 - γ)) := by
        rw [show ξ * (4 / (1 - γ)) = 4 * C by dsimp [C]; ring]; linarith only [hC_gt1]
      exact (mul_le_mul_of_nonneg_right hc4 (norm_nonneg _)).trans_eq (by ring)
    have hmul_rhs : ξ * (δ (n + 1) + y (n + 1) / (lam * ξ)) ≤
        ξ * (κ * (δ n + y n / (lam * ξ)) + (4 / (1 - γ)) * ‖θ (n + 1) - θPi n‖) := by
      have hcomb2 : ξ * δ (n + 1) + y (n + 1) / lam ≤
          (ξ - (1 - γ)) * δ n + ((1 - τ * lam) / lam) * y n +
            2 * (C + 1) * ‖θ (n + 1) - θPi n‖ := by linarith only [hcomb, h2]
      have hdist : ξ * (κ * (δ n + y n / (lam * ξ)) + (4 / (1 - γ)) * ‖θ (n + 1) - θPi n‖) =
          ξ * (κ * δ n) + ξ * (κ * (y n / (lam * ξ))) +
            ξ * ((4 / (1 - γ)) * ‖θ (n + 1) - θPi n‖) := by ring
      linarith only [h1, hcomb2, hy_term, hκ_delta, herr_term, hdist]
    exact le_of_mul_le_mul_left hmul_rhs hξ
  let r : ℝ := min ((1 - γ) / ξ) cConst
  have hr_pos : 0 < r := lt_min (div_pos h1γ_pos hξ) hcConst
  have hr_le1 : r ≤ (1 - γ) / ξ := min_le_left _ _
  have hr_le2 : r ≤ cConst := min_le_right _ _
  have hκ_exp : κ ≤ Real.exp (-r) :=
    (by dsimp [κ]; linarith only [hr_le1] : κ ≤ -r + 1).trans (Real.add_one_le_exp (-r))
  let q : ℝ := Real.exp (-cConst)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcConst)
  let S_geom : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, q ^ (k + 1)
  have hS_geom_le (n : ℕ) : S_geom n ≤ 1 / (1 - q) := by
    have hsum_le : S_geom n ≤ ∑ k ∈ Finset.range n, q ^ k := Finset.sum_le_sum fun k _ ↦ by
      rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hq_pos.le k) hq_lt1.le
    rw [geom_sum_eq hq_lt1.ne, show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
      rw [show q - 1 = -(1 - q) by ring, div_neg, ← neg_div, neg_sub]] at hsum_le
    exact hsum_le.trans (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq_pos.le n))
      (sub_pos.mpr hq_lt1).le)
  have herr_exp (n : ℕ) :
      ‖θ (n + 1) - θPi n‖ ≤ R_err * Real.exp (-r * ((n : ℝ) + 1)) * q ^ (n + 1) := by
    have hconv := thm_inner_convergence_norm P c μ β hγ₀ hγ₁ hh₀ hφ hβ hh_min M θ₀ pi₀ n
      (θPi n) (hθPi n)
    have hMn : 2 * cConst * ((n : ℝ) + 1) ≤ (M n : ℝ) * h * Γ / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (hM n) (by positivity : 0 ≤ h * Γ / 2)
      have hΓ_ne : Γ ≠ 0 := hΓ_pos.ne'
      have heq : (4 * cConst / (h * Γ)) * ((n : ℝ) + 1) * (h * Γ / 2) =
          2 * cConst * ((n : ℝ) + 1) := by field_simp [hh₀.ne', hΓ_ne]; ring
      linarith only [h1, heq]
    have hexp_n : Real.exp (-((M n : ℝ) * h * Γ) / 2) ≤
        Real.exp (-r * ((n : ℝ) + 1)) * q ^ (n + 1) := by
      have hle : -((M n : ℝ) * h * Γ) / 2 ≤ -r * ((n : ℝ) + 1) + -cConst * ((n : ℝ) + 1) := by
        nlinarith only [hMn, hr_le2, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      rw [show q ^ (n + 1) = Real.exp (-cConst * ((n : ℝ) + 1)) by
        dsimp [q]; rw [← Real.exp_nat_mul]; push_cast; ring_nf, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hle
    calc ‖θ (n + 1) - θPi n‖
        ≤ Real.exp (-((M n : ℝ) * h * Γ) / 2) * R_err :=
          hconv.trans (mul_le_mul_of_nonneg_left (hbdd n).2.2 (Real.exp_pos _).le)
      _ ≤ (Real.exp (-r * ((n : ℝ) + 1)) * q ^ (n + 1)) * R_err :=
          mul_le_mul_of_nonneg_right hexp_n hR_err
      _ = R_err * Real.exp (-r * ((n : ℝ) + 1)) * q ^ (n + 1) := by ring
  let C₀_init : ℝ := δ 0 + y 0 / (lam * ξ)
  have hC₀_init_nn : 0 ≤ C₀_init := add_nonneg (hδ_nn 0) (div_nonneg (hy_nn 0) (by positivity))
  have hrec_exp (n : ℕ) :
      δ n + y n / (lam * ξ) ≤
        Real.exp (-r * (n : ℝ)) * (C₀_init + (4 / (1 - γ)) * R_err * S_geom n) := by
    induction n with
    | zero => simp [S_geom, C₀_init]
    | succ m ih =>
      have h1 := hlyap m
      have hκ_term : κ * (δ m + y m / (lam * ξ)) ≤
          Real.exp (-r * ((m : ℝ) + 1)) * (C₀_init + (4 / (1 - γ)) * R_err * S_geom m) := by
        have hmul := mul_le_mul hκ_exp ih
          (add_nonneg (hδ_nn m) (div_nonneg (hy_nn m) (by positivity))) (Real.exp_pos _).le
        have hexp_succ : Real.exp (-r) * Real.exp (-r * (m : ℝ)) =
            Real.exp (-r * ((m : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
        rwa [← mul_assoc, hexp_succ] at hmul
      have h2 := mul_le_mul_of_nonneg_left (herr_exp m) (by positivity : 0 ≤ 4 / (1 - γ))
      have hS_succ : S_geom (m + 1) = S_geom m + q ^ (m + 1) :=
        Finset.sum_range_succ (fun k ↦ q ^ (k + 1)) m
      have halg : (4 / (1 - γ)) * (R_err * Real.exp (-r * ((m : ℝ) + 1)) * q ^ (m + 1)) =
          Real.exp (-r * ((m : ℝ) + 1)) * ((4 / (1 - γ)) * R_err * q ^ (m + 1)) := by ring
      rw [Nat.cast_succ, hS_succ, mul_add, mul_add]
      linarith only [h1, hκ_term, h2, halg]
  let b : ℝ := C₀_init + (4 / (1 - γ)) * R_err * (1 / (1 - q))
  have hb_nn : 0 ≤ b := add_nonneg hC₀_init_nn
    (mul_nonneg (by positivity) (one_div_nonneg.mpr (sub_pos.mpr hq_lt1).le))
  refine ⟨b, hb_nn, fun n ↦ ?_⟩
  have h1 : δ n ≤ δ n + y n / (lam * ξ) :=
    le_add_of_nonneg_right (div_nonneg (hy_nn n) (by positivity))
  have h2 : C₀_init + (4 / (1 - γ)) * R_err * S_geom n ≤ b := by
    dsimp [b]; gcongr; exact hS_geom_le n
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-r * (n : ℝ))).le
  rw [mul_comm (Real.exp (-r * (n : ℝ))) b] at h3
  exact h1.trans ((hrec_exp n).trans h3)

end ExponentialConvergence

attribute [nolint defsWithUnderscore]
  tdInnerStep doubleLoopOuterStep doubleLoopState doubleLoopTheta
  doubleLoopPolicy doubleLoopInnerTheta

end Papers.arxiv_2602_10838
