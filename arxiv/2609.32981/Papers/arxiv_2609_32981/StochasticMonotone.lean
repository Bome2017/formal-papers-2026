module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.Prelims
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.Holder

/-!
# Stochastic OPCGM: Algorithm, Mini-Batch Martingale Variance, and Monotone Rates

This module formalizes Section 8 (`\label{sec:stochastic}`: Algorithm 4 `\label{alg:stochastic}`
and the monotone part of Theorem 8.1 `\label{thm:stochastic}`) of *Primal Methods for Constrained
Variational Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower Bounds*
(`arXiv:2609.32981`, compiled source `main_5.tex`).

## Main declarations

* `miniBatchEst`, `algStochAvg`, `IsAlgStochRun`:
  mini-batch stochastic estimator, uniformly averaged iterate, and filtered trajectory predicate
  over `EuclideanSpace ℝ (Fin d)` with projection safeguard `TauCeti.projClosedBall 0 R`.
* `IsAlgStochRun.x_mem_closedBall`, `IsAlgStochRun.x_norm_le`,
  `IsAlgStochRun.stronglyMeasurable_x`, `IsAlgStochRun.memLp_two_x`, `miniBatchEst_norm_le`:
  safeguard-ball boundedness, adaptedness, `L^2` propagation, and mini-batch norm bounds.
* `isMartingaleDifference_miniBatch`, `IsAlgStochRun.integral_norm_v_sq_le`:
  mini-batch martingale-difference identification, `O(sigma^2 / b)` variance reduction, and the
  second-moment velocity bound `2 * Vbar^2` for constant batch size `b ≥ 48 * sigma^2 / Vbar^2`.
* `thm_stochastic_monotone`:
  expected $\mathcal{O}(1/\sqrt{T})$ optimality gap and expected $\mathcal{O}(1/\sqrt{T})$
  feasibility violation rates under decaying QP precision and $0 \in \mathcal{C}$ with canonical
  parameter choices $\alpha = M/D$ and $R = 2D + 4M/\alpha$.
* `exists_isAlgStochRun_coinAdd`, `stochastic_unitDisk_witness`:
  canonical finite coin-flip trajectory existence and non-degenerate 2D witness with `sigma > 0`.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:stochastic}`:
* Algorithm 4 (`\label{alg:stochastic}`): `miniBatchEst`, `algStochAvg`, `IsAlgStochRun`.
* Theorem 8.1 (`\label{thm:stochastic}`, monotone case): `isMartingaleDifference_miniBatch`,
  `IsAlgStochRun.integral_norm_v_sq_le`, `thm_stochastic_monotone`, `stochastic_unitDisk_witness`.

## Formalization Notes

* Algorithm 4 (`\label{alg:stochastic}`) and Theorem 8.1 (`\label{thm:stochastic}`, `main_5.tex`
  lines 828, 837, 851, 871, 875, 879, 894) omit a decaying QP tolerance `epsQP t → 0` (leaving an
  additive `epsQP / 2` floor); line 875 treats `1 / (2 * eta_t)` as telescoping without Abel
  summation; line 871 uses `L_F` instead of `M` when citing Lemma 2.5 (`\label{lem:velocity}`) in
  line 894; and line 894 omits the safeguard-projection feasibility assumption (`0 ∈ C`). The
  strongly monotone half appears in `Papers.«arxiv-2609.32981».StochasticStrong` and all Section 8
  counterexamples appear in `Papers.«arxiv-2609.32981».StochasticErrata`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Mini-Batch Estimator, Trajectory Definition, and Measurability -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m b : ℕ}

/-- Mini-batch empirical stochastic operator
$\bar{F}_t(x,\omega) = \frac{1}{b}\sum_{j=1}^{b} \tilde{F}_{t,j}(x,\omega)$. -/
def miniBatchEst
    (Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (1 / (b : ℝ)) • ∑ j : Fin b, Ftilde t j x ω

/-- Definitional unfolding of `miniBatchEst`. -/
theorem miniBatchEst_def
    (Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    miniBatchEst Ftilde t x ω = (1 / (b : ℝ)) • ∑ j : Fin b, Ftilde t j x ω := rfl

@[simp, grind =] theorem miniBatchEst_apply
    (Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    miniBatchEst Ftilde t x ω = (1 / (b : ℝ)) • ∑ j : Fin b, Ftilde t j x ω := rfl

/-- Uniformly averaged iterate $\bar{x}_T(\omega) = \frac{1}{T}\sum_{t=0}^{T-1} x_t(\omega)$
of the mini-batch stochastic primal method. -/
def algStochAvg (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω

/-- Definitional unfolding of `algStochAvg`. -/
theorem algStochAvg_def (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    algStochAvg T x ω = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t ω := rfl

/-- Trajectory predicate for mini-batch Stochastic OPCGM on a filtered probability space `(Ω, ℱ)`:
feasible `ℱ 0`-measurable start `x 0`, `ℱ (t + 1)`-measurable velocities `v t`, mini-batch estimate
`Fbar t`, approximate QP solve with norm safeguard `4 * ‖Fbar t ω‖ + 2 * alpha * R` and tolerance
`epsQP t`, and Euclidean-ball projection `TauCeti.projClosedBall 0 R`. -/
def IsAlgStochRun
    (Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ mΩ) (alpha : ℝ) (eta epsQP : ℕ → ℝ) (R : ℝ) (T : ℕ)
    (x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  StronglyMeasurable[ℱ 0] (x 0) ∧
    (∀ ω, x 0 ω ∈ feasibleSet g) ∧
    (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (v t)) ∧
    (∀ t < T, ∀ ω,
      Fbar t ω = miniBatchEst Ftilde t (x t ω) ω ∧
      IsApproxQP (fun _ ↦ Fbar t ω) g gradG alpha (4 * ‖Fbar t ω‖ + 2 * alpha * R)
        (epsQP t) (x t ω) (v t ω) ∧
      y (t + 1) ω = x t ω + eta t • v t ω ∧
      x (t + 1) ω = TauCeti.projClosedBall 0 R (y (t + 1) ω))

/-- Definitional unfolding of `IsAlgStochRun`. -/
theorem isAlgStochRun_def
    (Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ mΩ) (alpha : ℝ) (eta epsQP : ℕ → ℝ) (R : ℝ) (T : ℕ)
    (x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar =
      (StronglyMeasurable[ℱ 0] (x 0) ∧
        (∀ ω, x 0 ω ∈ feasibleSet g) ∧
        (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (v t)) ∧
        (∀ t < T, ∀ ω,
          Fbar t ω = miniBatchEst Ftilde t (x t ω) ω ∧
          IsApproxQP (fun _ ↦ Fbar t ω) g gradG alpha (4 * ‖Fbar t ω‖ + 2 * alpha * R)
            (epsQP t) (x t ω) (v t ω) ∧
          y (t + 1) ω = x t ω + eta t • v t ω ∧
          x (t + 1) ω = TauCeti.projClosedBall 0 R (y (t + 1) ω))) := rfl

@[simp, grind =] theorem isAlgStochRun_iff
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {alpha : ℝ} {eta epsQP : ℕ → ℝ} {R : ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar ↔
      StronglyMeasurable[ℱ 0] (x 0) ∧
        (∀ ω, x 0 ω ∈ feasibleSet g) ∧
        (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (v t)) ∧
        (∀ t < T, ∀ ω,
          Fbar t ω = miniBatchEst Ftilde t (x t ω) ω ∧
          IsApproxQP (fun _ ↦ Fbar t ω) g gradG alpha (4 * ‖Fbar t ω‖ + 2 * alpha * R)
            (epsQP t) (x t ω) (v t ω) ∧
          y (t + 1) ω = x t ω + eta t • v t ω ∧
          x (t + 1) ω = TauCeti.projClosedBall 0 R (y (t + 1) ω)) := Iff.rfl

/-- Every iterate `x t ω` (`t ≤ T`) lies in `Metric.closedBall 0 R`. -/
theorem IsAlgStochRun.x_mem_closedBall
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {alpha D Lg lg R : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    {t : ℕ} (ht : t ≤ T) (ω : Ω) :
    x t ω ∈ Metric.closedBall 0 R := by
  cases t with
  | zero => exact Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall (hrun.2.1 ω))
  | succ k =>
      rw [(hrun.2.2.2 k ht ω).2.2.2]
      exact TauCeti.mem_closedBall_projClosedBall (hg.D_pos.le.trans hDR) _

/-- Every iterate `x t ω` (`t ≤ T`) satisfies `‖x t ω‖ ≤ R`. -/
theorem IsAlgStochRun.x_norm_le
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {alpha D Lg lg R : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    {t : ℕ} (ht : t ≤ T) (ω : Ω) : ‖x t ω‖ ≤ R := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using hrun.x_mem_closedBall hg hDR ht ω

/-- Every iterate `x t` (`t ≤ T`) of `IsAlgStochRun` is strongly `ℱ t`-measurable. -/
theorem IsAlgStochRun.stronglyMeasurable_x
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {alpha R : ℝ} (hR : 0 ≤ R) {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    {t : ℕ} (ht : t ≤ T) : StronglyMeasurable[ℱ t] (x t) := by
  induction t with
  | zero => exact hrun.1
  | succ k ih =>
      have hkT : k < T := ht
      have hxk : StronglyMeasurable[ℱ (k + 1)] (x k) :=
        (ih hkT.le).mono (ℱ.mono (Nat.le_succ k))
      have hyk : StronglyMeasurable[ℱ (k + 1)] (y (k + 1)) := by
        rw [show y (k + 1) = fun ω ↦ x k ω + eta k • v k ω from
          funext fun ω ↦ (hrun.2.2.2 k hkT ω).2.2.1]
        exact hxk.add ((hrun.2.2.1 k hkT).const_smul (eta k))
      rw [show x (k + 1) = fun ω ↦ TauCeti.projClosedBall 0 R (y (k + 1) ω) from
        funext fun ω ↦ (hrun.2.2.2 k hkT ω).2.2.2]
      exact (TauCeti.continuous_projClosedBall 0 hR).comp_stronglyMeasurable hyk

/-- Every iterate `x t` (`t ≤ T`) belongs to `L^2(μ)` on a finite measure space. -/
theorem IsAlgStochRun.memLp_two_x
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {alpha D Lg lg R : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    {t : ℕ} (ht : t ≤ T) : MemLp (x t) 2 μ :=
  MemLp.of_bound
    ((hrun.stronglyMeasurable_x (hg.D_pos.le.trans hDR) ht).mono (ℱ.le t)).aestronglyMeasurable
    R (ae_of_all _ fun ω ↦ hrun.x_norm_le hg hDR ht ω)

/-- Pointwise mini-batch norm bound `‖miniBatchEst Ftilde t x ω‖ ≤ M` when each oracle sample at
`(t, x, ω)` has `‖Ftilde t j x ω‖ ≤ M`. -/
theorem miniBatchEst_norm_le
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hb : 1 ≤ b) {M : ℝ} {t : ℕ} {x : EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (htilde : ∀ j : Fin b, ‖Ftilde t j x ω‖ ≤ M) :
    ‖miniBatchEst Ftilde t x ω‖ ≤ M := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [miniBatchEst_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (b : ℝ)) * ‖∑ j : Fin b, Ftilde t j x ω‖
      ≤ (1 / (b : ℝ)) * ∑ j : Fin b, ‖Ftilde t j x ω‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (b : ℝ)) * ∑ _j : Fin b, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ htilde j) (by positivity)
    _ = M := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hb_pos.ne', one_mul]

end Definitions

/-! ### Mini-Batch Martingale Difference and Velocity Second-Moment Bounds -/

section VarianceAndVelocity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m b : ℕ}

/-- Mini-batch variance reduction and martingale-difference reduction: when each sample noise
`xi t j ω = Ftilde t j (x t ω) ω - F (x t ω)` is `ℱ (t + 1)`-measurable, `L^2` with second moment
`≤ sigma^2`, conditionally zero-mean given `ℱ t`, and pairwise `L^2`-orthogonal across batch
indices `j ≠ k`, the truncated batch error `delta t ω = if t < T then Fbar t ω - F (x t ω) else 0`
is an `L^2` martingale-difference sequence satisfying `∫ ω, ‖delta t ω‖^2 ∂μ ≤ sigma^2 / b`. -/
theorem isMartingaleDifference_miniBatch
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {alpha R sigma : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hb : 1 ≤ b)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hmeas : ∀ t < T, ∀ j : Fin b,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)))
    (hL2 : ∀ t < T, ∀ j : Fin b, MemLp (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) 2 μ)
    (hmean : ∀ t < T, ∀ j : Fin b,
      μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ] 0)
    (hvar : ∀ t < T, ∀ j : Fin b,
      ∫ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2)
    (horth : ∀ t < T, ∀ j k : Fin b, j ≠ k →
      ∫ ω, ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ ∂μ = 0) :
    let delta : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ if t < T then Fbar t ω - F (x t ω) else 0
    IsMartingaleDifference delta ℱ μ ∧
      (∀ t, MemLp (delta t) 2 μ) ∧
      (∀ t < T, ∫ ω, ‖delta t ω‖ ^ 2 ∂μ ≤ sigma ^ 2 / (b : ℝ)) := by
  intro delta
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hsplit : ∀ t < T, ∀ ω, Fbar t ω - F (x t ω) =
      (1 / (b : ℝ)) • ∑ j : Fin b, (Ftilde t j (x t ω) ω - F (x t ω)) := fun t ht ω ↦ by
    rw [(hrun.2.2.2 t ht ω).1, miniBatchEst_def, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel hb_pos.ne', one_smul]
  have hdelta_L2 : ∀ t, MemLp (delta t) 2 μ := fun t ↦ by
    by_cases ht : t < T
    · simp only [delta, ht, ↓reduceIte]
      have heq : (fun ω ↦ Fbar t ω - F (x t ω)) =
          fun ω ↦ (1 / (b : ℝ)) • ∑ j : Fin b, (Ftilde t j (x t ω) ω - F (x t ω)) :=
        funext (hsplit t ht)
      rw [heq]
      exact (memLp_finsetSum Finset.univ fun j _ ↦ hL2 t ht j).const_smul (1 / (b : ℝ))
    · simp only [delta, ht, ↓reduceIte]; exact MemLp.zero'
  have hmd : IsMartingaleDifference delta ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ (hdelta_L2 t).integrable one_le_two, fun t ↦ ?_⟩
    · by_cases ht : t < T
      · simp only [delta, ht, ↓reduceIte]
        have heq : (fun ω ↦ Fbar t ω - F (x t ω)) =
            (1 / (b : ℝ)) • ∑ j : Fin b, fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) :=
          funext fun ω ↦ (hsplit t ht ω).trans (by rw [Pi.smul_apply, Finset.sum_apply])
        rw [heq]
        exact (Finset.stronglyMeasurable_sum _ fun j _ ↦ hmeas t ht j).const_smul (1 / (b : ℝ))
      · simp only [delta, ht, ↓reduceIte]; exact stronglyMeasurable_zero
    · by_cases ht : t < T
      · simp only [delta, ht, ↓reduceIte]
        have heq : (fun ω ↦ Fbar t ω - F (x t ω)) =
            (1 / (b : ℝ)) • ∑ j : Fin b, fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) :=
          funext fun ω ↦ (hsplit t ht ω).trans (by rw [Pi.smul_apply, Finset.sum_apply])
        rw [heq]
        have hce_sum : μ[∑ j : Fin b, fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ]
            ∑ j : Fin b, μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] :=
          condExp_finsetSum (fun j _ ↦ (hL2 t ht j).integrable one_le_two) (ℱ t)
        filter_upwards [condExp_smul (1 / (b : ℝ))
            (∑ j : Fin b, fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) (ℱ t),
          hce_sum, ae_all_iff.mpr fun j ↦ hmean t ht j] with ω hsm hsum hj0
        simp only [Pi.zero_apply]
        rw [hsm, Pi.smul_apply, hsum, Finset.sum_apply,
          Finset.sum_eq_zero fun j _ ↦ hj0 j, smul_zero]
      · simp only [delta, ht, ↓reduceIte]
        change μ[(0 : Ω → EuclideanSpace ℝ (Fin d)) | ℱ t] =ᵐ[μ] 0
        exact EventuallyEq.of_eq condExp_zero
  refine ⟨hmd, hdelta_L2, fun t ht ↦ ?_⟩
  simp only [delta, ht, ↓reduceIte]
  let xi : Fin b → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ Ftilde t j (x t ω) ω - F (x t ω)
  have hnorm_pt : ∀ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 =
      (1 / (b : ℝ) ^ 2) * ∑ j : Fin b, ∑ k : Fin b, ⟪xi j ω, xi k ω⟫_ℝ := fun ω ↦ by
    rw [hsplit t ht ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  have hint_jk : ∀ j k : Fin b, Integrable (fun ω ↦ ⟪xi j ω, xi k ω⟫_ℝ) μ := fun j k ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hL2 t ht j) (hL2 t ht k))
  have hsum_int : ∀ j : Fin b,
      Integrable (fun ω ↦ ∑ k : Fin b, ⟪xi j ω, xi k ω⟫_ℝ) μ := fun j ↦
    integrable_finsetSum _ fun k _ ↦ hint_jk j k
  simp_rw [hnorm_pt]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hsum_int j]
  have hterm : ∀ j : Fin b,
      ∫ ω, (∑ k : Fin b, ⟪xi j ω, xi k ω⟫_ℝ) ∂μ = ∫ ω, ‖xi j ω‖ ^ 2 ∂μ := fun j ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hint_jk j k, Finset.sum_eq_single j]
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq (xi j ω))
    · intro k _ hne; exact horth t ht j k hne.symm
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  calc (1 / (b : ℝ) ^ 2) * ∑ j : Fin b, ∫ ω, (∑ k : Fin b, ⟪xi j ω, xi k ω⟫_ℝ) ∂μ
      = (1 / (b : ℝ) ^ 2) * ∑ j : Fin b, ∫ ω, ‖xi j ω‖ ^ 2 ∂μ := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ ≤ (1 / (b : ℝ) ^ 2) * ∑ _j : Fin b, sigma ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hvar t ht j) (by positivity)
    _ = sigma ^ 2 / (b : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hb_pos.ne']

/-- Second-moment velocity bound for mini-batch Stochastic OPCGM: for constant batch size
`b ≥ 48 * sigma^2 / Vbar^2` with `Vbar^2 = 48 * LF^2 + 12 * alpha^2 * R^2 > 0`, every iterate
satisfies `∫ ω, ‖v t ω‖^2 ∂μ ≤ 2 * Vbar^2`. -/
theorem IsAlgStochRun.integral_norm_v_sq_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {alpha R LF D Lg lg sigma : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R) (halpha : 0 < alpha)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hdelta_L2 : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ)
    (hvar : ∀ t < T, ∫ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2 / (b : ℝ))
    (hb_pos : 0 < (b : ℝ))
    (hb_ge : 48 * sigma ^ 2 / (48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2) ≤ (b : ℝ)) :
    let Vbar_sq := 48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2
    ∀ t < T, Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ ∧ ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ 2 * Vbar_sq := by
  intro Vbar_sq t ht
  have hLF_nn : 0 ≤ LF := hF.nonneg
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hVbar_pos : 0 < Vbar_sq := by dsimp only [Vbar_sq]; positivity
  have hpt : ∀ ω, ‖v t ω‖ ^ 2 ≤ Vbar_sq + 48 * ‖Fbar t ω - F (x t ω)‖ ^ 2 := fun ω ↦ by
    have hv_bd : ‖v t ω‖ ≤ 4 * LF + 4 * ‖Fbar t ω - F (x t ω)‖ + 2 * alpha * R := by
      have htri : ‖Fbar t ω‖ ≤ ‖F (x t ω)‖ + ‖Fbar t ω - F (x t ω)‖ := by
        simpa [sub_add_cancel] using norm_add_le (F (x t ω)) (Fbar t ω - F (x t ω))
      have hFx : ‖F (x t ω)‖ ≤ LF := hF.norm_le (hrun.x_mem_closedBall hg hDR ht.le ω)
      linarith [(hrun.2.2.2 t ht ω).2.1.2.1.2]
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
      fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc ‖v t ω‖ ^ 2 ≤ (4 * LF + 2 * alpha * R + 4 * ‖Fbar t ω - F (x t ω)‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _); linarith
      _ ≤ 3 * (4 * LF) ^ 2 + 3 * (2 * alpha * R) ^ 2 + 3 * (4 * ‖Fbar t ω - F (x t ω)‖) ^ 2 :=
          hsq3 _ _ _
      _ = Vbar_sq + 48 * ‖Fbar t ω - F (x t ω)‖ ^ 2 := by dsimp only [Vbar_sq]; ring
  have hdelta_sq_int : Integrable (fun ω ↦ ‖Fbar t ω - F (x t ω)‖ ^ 2) μ :=
    (hdelta_L2 t ht).integrable_norm_pow (by norm_num)
  have hv_sq_int : Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ := by
    refine Integrable.mono' ((integrable_const Vbar_sq).add (hdelta_sq_int.const_mul 48))
      (((hrun.2.2.1 t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω
  refine ⟨hv_sq_int, ?_⟩
  have hint_le : ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ Vbar_sq + 48 * ∫ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 ∂μ := by
    calc ∫ ω, ‖v t ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (Vbar_sq + 48 * ‖Fbar t ω - F (x t ω)‖ ^ 2) ∂μ :=
          integral_mono hv_sq_int ((integrable_const Vbar_sq).add (hdelta_sq_int.const_mul 48)) hpt
      _ = Vbar_sq + 48 * ∫ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) (hdelta_sq_int.const_mul 48), integral_const,
            probReal_univ, one_smul, integral_const_mul]
  have hbatch_le : 48 * (sigma ^ 2 / (b : ℝ)) ≤ Vbar_sq := by
    rw [mul_div_assoc', div_le_iff₀ hb_pos]
    exact (div_le_iff₀ hVbar_pos).mp hb_ge |>.trans_eq (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left (hvar t ht) (by norm_num : (0 : ℝ) ≤ 48)]

end VarianceAndVelocity

/-! ### Monotone Stochastic Convergence Rates (`\label{thm:stochastic}`) -/

section MonotoneRates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m b : ℕ}

private lemma sum_range_inv_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt T := by
  have hstep : ∀ t : ℕ, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤
      2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) := fun t ↦ by
    have ht1 : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) := by positivity
    have hle : Real.sqrt t ≤ Real.sqrt ((t + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    rw [show ((t : ℝ) + 1) = ((t + 1 : ℕ) : ℝ) by push_cast; ring, div_le_iff₀ ht1]
    calc (1 : ℝ) = ((t + 1 : ℕ) : ℝ) - (t : ℝ) := by push_cast; ring
      _ = (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) *
            (Real.sqrt ((t + 1 : ℕ) : ℝ) + Real.sqrt t) := by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg (t + 1)), Real.sq_sqrt (Nat.cast_nonneg t)]
      _ ≤ (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) * (2 * Real.sqrt ((t + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle)
      _ = 2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) * Real.sqrt ((t + 1 : ℕ) : ℝ) := by ring
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1)
      ≤ ∑ t ∈ Finset.range T, 2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = 2 * (Real.sqrt T - Real.sqrt (0 : ℕ)) := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_range_sub (fun t : ℕ ↦ Real.sqrt t) T
    _ = 2 * Real.sqrt T := by simp

private theorem stoch_monotone_opt
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg alpha eta0 c_eps V_exp_sq : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R) (halpha : 0 < alpha)
    (heta0 : 0 < eta0) (heta : ∀ t < T, eta t = eta0 / Real.sqrt ((t : ℝ) + 1))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t < T, epsQP t ≤ c_eps / ((t : ℝ) + 1))
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hdelta_md : IsMartingaleDifference
      (fun t ω ↦ if t < T then Fbar t ω - F (x t ω) else 0) ℱ μ)
    (hdelta_L2 : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ)
    (hV_nn : 0 ≤ V_exp_sq) (hv_int : ∀ t < T, Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ)
    (hv_exp : ∀ t < T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ V_exp_sq) (hT : 1 ≤ T) :
    ∀ z ∈ feasibleSet g,
      ∫ ω, ⟪F z, algStochAvg T x ω - z⟫_ℝ ∂μ ≤
        (2 * R ^ 2 / eta0 + eta0 * V_exp_sq + 4 * R * Real.sqrt c_eps) / Real.sqrt T := by
  intro z hz
  obtain ⟨zStar, hzStar⟩ := hg.nonempty
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hzR : ‖z‖ ≤ R := (hg.norm_le_D hz).trans hDR
  have hz_ball : z ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzR
  have hdiff_L2 : ∀ t ≤ T, MemLp (fun ω ↦ x t ω - z) 2 μ := fun t ht ↦
    (hrun.memLp_two_x hg hDR ht).sub (memLp_const z)
  have hdist_sq_int : ∀ t ≤ T, Integrable (fun ω ↦ ‖z - x t ω‖ ^ 2) μ := fun t ht ↦
    ((memLp_const z).sub (hrun.memLp_two_x hg hDR ht)).integrable_norm_pow (by norm_num)
  have hstep_exp : ∀ t < T,
      ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ ≤
        (Real.sqrt ((t : ℝ) + 1) / (2 * eta0)) *
            (∫ ω, ‖z - x t ω‖ ^ 2 ∂μ - ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) +
          (eta0 * V_exp_sq / 2 + 2 * R * Real.sqrt c_eps) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
    intro t ht
    let eta_t := eta0 / Real.sqrt ((t : ℝ) + 1)
    have heta_eq : eta t = eta_t := heta t ht
    have heta_pos : 0 < eta_t := by positivity
    let delta_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Fbar t ω - F (x t ω)
    have hpt : ∀ ω, ⟪F z, x t ω - z⟫_ℝ ≤
        (1 / (2 * eta_t)) * (‖z - x t ω‖ ^ 2 - ‖z - x (t + 1) ω‖ ^ 2) +
          (eta_t / 2) * ‖v t ω‖ ^ 2 - ⟪x t ω - z, delta_t ω⟫_ℝ +
          2 * R * (Real.sqrt c_eps / Real.sqrt ((t : ℝ) + 1)) := fun ω ↦ by
      have hxtR : ‖x t ω‖ ≤ R := hrun.x_norm_le hg hDR ht.le ω
      have hvi := approxQP_vi_ineq hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (x t ω))
        halpha.le le_rfl (by linarith [norm_nonneg (Fbar t ω)]) hzStar
        ((hg.norm_le_D hzStar).trans hDR) hxtR (hrun.2.2.2 t ht ω).2.1 hz hzR
      have hmono : ⟪F z, x t ω - z⟫_ℝ ≤ ⟪F (x t ω), x t ω - z⟫_ℝ := by
        have hm := hF.monotone (x t ω) (mem_univ _) z (mem_univ _)
        rw [inner_sub_left] at hm; linarith
      have hF_split : ⟪F (x t ω), x t ω - z⟫_ℝ =
          ⟪Fbar t ω, x t ω - z⟫_ℝ - ⟪x t ω - z, delta_t ω⟫_ℝ := by
        have hc : ⟪x t ω - z, delta_t ω⟫_ℝ =
            ⟪Fbar t ω, x t ω - z⟫_ℝ - ⟪F (x t ω), x t ω - z⟫_ℝ := by
          dsimp only [delta_t]; rw [real_inner_comm, inner_sub_left]
        linarith
      have hpol : ⟪v t ω, z - x t ω⟫_ℝ =
          (1 / (2 * eta_t)) * (‖z - x t ω‖ ^ 2 - ‖z - y (t + 1) ω‖ ^ 2) +
            (eta_t / 2) * ‖v t ω‖ ^ 2 := by
        have hsq : ‖z - y (t + 1) ω‖ ^ 2 =
            ‖z - x t ω‖ ^ 2 - 2 * eta_t * ⟪v t ω, z - x t ω⟫_ℝ + eta_t ^ 2 * ‖v t ω‖ ^ 2 := by
          rw [show z - y (t + 1) ω = (z - x t ω) - eta_t • v t ω by
                rw [(hrun.2.2.2 t ht ω).2.2.1, heta_eq]; abel,
            norm_sub_sq_real, norm_smul, Real.norm_of_nonneg heta_pos.le, real_inner_smul_right,
            real_inner_comm (z - x t ω) (v t ω)]; ring
        field_simp [heta_pos.ne']; linarith
      have hnonexp : ‖z - x (t + 1) ω‖ ^ 2 ≤ ‖z - y (t + 1) ω‖ ^ 2 := by
        rw [norm_sub_rev z (x (t + 1) ω), norm_sub_rev z (y (t + 1) ω), (hrun.2.2.2 t ht ω).2.2.2]
        exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (t + 1) ω) hz_ball
      have h1 := mul_le_mul_of_nonneg_left (show ‖z - x t ω‖ ^ 2 - ‖z - y (t + 1) ω‖ ^ 2 ≤
        ‖z - x t ω‖ ^ 2 - ‖z - x (t + 1) ω‖ ^ 2 by linarith) (by positivity : 0 ≤ 1 / (2 * eta_t))
      have hsqrt_eps : Real.sqrt (epsQP t) ≤ Real.sqrt c_eps / Real.sqrt ((t : ℝ) + 1) := by
        rw [← Real.sqrt_div hc_eps]; exact Real.sqrt_le_sqrt (heps t ht)
      have h3 := mul_le_mul_of_nonneg_left hsqrt_eps (by linarith : 0 ≤ 2 * R)
      linarith
    have hint_lhs : Integrable (fun ω ↦ ⟪F z, x t ω - z⟫_ℝ) μ :=
      (innerSL ℝ (F z)).integrable_comp ((hdiff_L2 t ht.le).integrable one_le_two)
    have hint_noise : Integrable (fun ω ↦ ⟪x t ω - z, delta_t ω⟫_ℝ) μ := by
      have hsub : Integrable (fun ω ↦
          ⟪x t ω - z, if t < T then Fbar t ω - F (x t ω) else 0⟫_ℝ) μ :=
        hdelta_md.integrable_inner_left (hdiff_L2 t ht.le)
          (by simpa [ht] using hdelta_L2 t ht)
      simpa [delta_t, ht] using hsub
    have hnoise_zero : ∫ ω, ⟪x t ω - z, delta_t ω⟫_ℝ ∂μ = 0 := by
      have hz0 := hdelta_md.integral_inner_left_eq_zero
        ((hrun.stronglyMeasurable_x hR_pos.le ht.le).sub stronglyMeasurable_const)
        (hdiff_L2 t ht.le) (by simpa [ht] using hdelta_L2 t ht)
      simpa [delta_t, ht] using hz0
    have hint_diff : Integrable (fun ω ↦ ‖z - x t ω‖ ^ 2 - ‖z - x (t + 1) ω‖ ^ 2) μ :=
      (hdist_sq_int t ht.le).sub (hdist_sq_int (t + 1) ht)
    let f_diff : Ω → ℝ := fun ω ↦ (1 / (2 * eta_t)) * (‖z - x t ω‖ ^ 2 - ‖z - x (t + 1) ω‖ ^ 2)
    let f_vel : Ω → ℝ := fun ω ↦ (eta_t / 2) * ‖v t ω‖ ^ 2
    have hf_diff : Integrable f_diff μ := hint_diff.const_mul _
    have hf_vel : Integrable f_vel μ := (hv_int t ht).const_mul _
    have hf_dv : Integrable (fun ω ↦ f_diff ω + f_vel ω) μ := hf_diff.add hf_vel
    have hf_sub : Integrable (fun ω ↦ f_diff ω + f_vel ω - ⟪x t ω - z, delta_t ω⟫_ℝ) μ :=
      hf_dv.sub hint_noise
    let c_const : ℝ := 2 * R * (Real.sqrt c_eps / Real.sqrt ((t : ℝ) + 1))
    have hint_rhs : Integrable (fun ω ↦
        f_diff ω + f_vel ω - ⟪x t ω - z, delta_t ω⟫_ℝ + c_const) μ :=
      hf_sub.add (integrable_const _)
    have hmono_int := integral_mono hint_lhs hint_rhs hpt
    have hrhs_eq : ∫ ω, (f_diff ω + f_vel ω - ⟪x t ω - z, delta_t ω⟫_ℝ + c_const) ∂μ =
        (1 / (2 * eta_t)) * (∫ ω, ‖z - x t ω‖ ^ 2 ∂μ - ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) +
          (eta_t / 2) * ∫ ω, ‖v t ω‖ ^ 2 ∂μ + c_const := by
      rw [integral_add hf_sub (integrable_const _), integral_sub hf_dv hint_noise,
        integral_add hf_diff hf_vel]
      dsimp only [f_diff, f_vel]
      rw [integral_const_mul, integral_sub (hdist_sq_int t ht.le) (hdist_sq_int (t + 1) ht),
        integral_const_mul, hnoise_zero, sub_zero, integral_const, probReal_univ, one_smul]
    rw [hrhs_eq] at hmono_int
    have h1 : 1 / (2 * eta_t) = Real.sqrt ((t : ℝ) + 1) / (2 * eta0) := by
      dsimp only [eta_t]; field_simp [heta0.ne', (by positivity : Real.sqrt ((t : ℝ) + 1) ≠ 0)]
    have h2 : (eta_t / 2) * ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤
        (eta0 * V_exp_sq / 2) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
      calc (eta_t / 2) * ∫ ω, ‖v t ω‖ ^ 2 ∂μ
          ≤ (eta_t / 2) * V_exp_sq := mul_le_mul_of_nonneg_left (hv_exp t ht) (by positivity)
        _ = (eta0 * V_exp_sq / 2) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
            dsimp only [eta_t]; ring
    have h3 : c_const = (2 * R * Real.sqrt c_eps) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
      dsimp only [c_const]; ring
    rw [h1] at hmono_int
    linarith
  have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ ≤
      (2 * R ^ 2 / eta0 + eta0 * V_exp_sq + 4 * R * Real.sqrt c_eps) * Real.sqrt T := by
    have h1 := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
      hstep_exp t (Finset.mem_range.mp ht)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have habel : ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1) / (2 * eta0)) *
        (∫ ω, ‖z - x t ω‖ ^ 2 ∂μ - ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) ≤
        (Real.sqrt T / (2 * eta0)) * (4 * R ^ 2) := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0); subst hn
      have hbd := Optimization.sum_mul_sub_le_mul_of_bdd
        (A := fun t ↦ Real.sqrt ((t : ℝ) + 1) / (2 * eta0))
        (B := fun t ↦ ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ) (n := n) (M := 4 * R ^ 2) (by positivity)
        (fun k _ ↦ div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by push_cast; linarith))
          (by positivity))
        (integral_nonneg fun _ ↦ sq_nonneg _)
        fun t ht ↦ by
          calc ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ
              ≤ ∫ _, (4 * R ^ 2 : ℝ) ∂μ :=
                integral_mono (hdist_sq_int t (by omega : t ≤ n + 1)) (integrable_const _)
                  fun ω ↦ by
                  have hx_le : ‖x t ω‖ ≤ R := hrun.x_norm_le hg hDR (by omega : t ≤ n + 1) ω
                  have hsub : ‖z - x t ω‖ ≤ 2 * R := by
                    linarith [norm_sub_le z (x t ω), hzR, hx_le]
                  calc ‖z - x t ω‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
                    _ = 4 * R ^ 2 := by ring
            _ = 4 * R ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      simpa [Nat.cast_succ] using hbd
    have hsqrt_sum := mul_le_mul_of_nonneg_left (sum_range_inv_sqrt_le T)
      (by positivity : 0 ≤ eta0 * V_exp_sq / 2 + 2 * R * Real.sqrt c_eps)
    have hC_eq : (Real.sqrt T / (2 * eta0)) * (4 * R ^ 2) +
        (eta0 * V_exp_sq / 2 + 2 * R * Real.sqrt c_eps) * (2 * Real.sqrt T) =
        (2 * R ^ 2 / eta0 + eta0 * V_exp_sq + 4 * R * Real.sqrt c_eps) * Real.sqrt T := by
      field_simp [heta0.ne']; ring
    linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  have havg_eq : ∫ ω, ⟪F z, algStochAvg T x ω - z⟫_ℝ ∂μ =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ := by
    have hz_avg : ∀ ω, algStochAvg T x ω - z = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (x t ω - z) :=
      fun ω ↦ by
        have hz : z = (1 / (T : ℝ)) • ∑ _t ∈ Finset.range T, z := by
          rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            one_div_mul_cancel hT_pos.ne', one_smul]
        rw [algStochAvg_def]; conv_lhs => rhs; rw [hz]
        rw [← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hz_avg, real_inner_smul_right, inner_sum]
    rw [integral_const_mul, integral_finsetSum (Finset.range T)
      (f := fun t ω ↦ ⟪F z, x t ω - z⟫_ℝ) fun t ht ↦
        (innerSL ℝ (F z)).integrable_comp
          ((hdiff_L2 t (Finset.mem_range.mp ht).le).integrable one_le_two)]
  rw [havg_eq]
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ
      ≤ (1 / (T : ℝ)) *
          ((2 * R ^ 2 / eta0 + eta0 * V_exp_sq + 4 * R * Real.sqrt c_eps) * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * R ^ 2 / eta0 + eta0 * V_exp_sq + 4 * R * Real.sqrt c_eps) / Real.sqrt T := by
        rw [one_div_mul_eq_div, div_eq_div_iff hT_pos.ne' (Real.sqrt_pos.mpr hT_pos).ne',
          mul_assoc, Real.mul_self_sqrt hT_pos.le]

private lemma continuous_finset_sup'_real {ι X : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · have heq : (fun x ↦ (insert a s).sup' hs fun i ↦ f i x) =
            fun x ↦ max (f a x) (s.sup' hs' fun i ↦ f i x) := by
          ext x; exact Finset.sup'_insert hs' (fun i ↦ f i x)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a s)).max
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst hse
        have heq : (fun x ↦ ({a} : Finset ι).sup' hs fun i ↦ f i x) = f a := by
          ext x; exact Finset.sup'_singleton (fun i ↦ f i x)
        exact heq.symm ▸ hf a (Finset.mem_singleton_self a)

private lemma monotone_feas_pointwise_step
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ mΩ} {R D Lg lg alpha eta0 V_M C : ℝ} {eta epsQP : ℕ → ℝ} {T T₀ : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (halpha : 0 < alpha) (heta0 : 0 < eta0)
    (heta : ∀ t < T, eta t = eta0 / Real.sqrt ((t : ℝ) + 1))
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hVM : 0 ≤ V_M) (hv_bd : ∀ t < T, ∀ ω, ‖v t ω‖ ≤ V_M)
    (hT0 : max (Nat.ceil (1 / (alpha * eta0) ^ 2)) (Nat.ceil ((alpha * eta0) ^ 2)) ≤ T₀)
    (hC1 : 2 * Lg * R * Real.sqrt ((T₀ : ℝ) + 1) ≤ C)
    (hC2 : 2 * (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2) ≤ C)
    (hC3 : lg * V_M ^ 2 * eta0 / alpha ≤ C) :
    ∀ t ≤ T, ∀ ω i, max (g i (x t ω)) 0 ≤ C / Real.sqrt ((t : ℝ) + 1) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hLg_nn : 0 ≤ Lg := hg.Lg_nonneg
  have hlg_nn : 0 ≤ lg := hg.lg_nonneg
  have hC_nn : 0 ≤ C := le_trans (by positivity) hC1
  intro t ht ω i
  induction t with
  | zero =>
      simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
      exact max_le ((hrun.2.1 ω i).trans hC_nn) hC_nn
  | succ k ih =>
      have hkT : k < T := ht
      have hgk_max : max (g i (x k ω)) 0 ≤ C / Real.sqrt ((k : ℝ) + 1) := ih hkT.le
      by_cases hkT0 : k < T₀
      · have hg_lip : g i (x (k + 1) ω) ≤ 2 * Lg * R := by
          have h1 := (abs_le.mp (hg.lipschitz i (x (k + 1) ω) 0)).2
          have hn : ‖x (k + 1) ω - 0‖ ≤ R := by rw [sub_zero]; exact hrun.x_norm_le hg hDR ht ω
          linarith [hzero i, mul_le_mul_of_nonneg_left hn hLg_nn,
            mul_le_mul_of_nonneg_left hR_pos.le hLg_nn]
        have hsqrt_le : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((T₀ : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 + 1 ≤ T₀ + 1))
        have hk2_pos : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by positivity
        have hg_le : g i (x (k + 1) ω) ≤ C / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
          rw [le_div_iff₀ hk2_pos]
          calc g i (x (k + 1) ω) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
              ≤ (2 * Lg * R) * Real.sqrt ((T₀ : ℝ) + 1) :=
                mul_le_mul hg_lip hsqrt_le (by positivity) (by positivity)
            _ = 2 * Lg * R * Real.sqrt ((T₀ : ℝ) + 1) := by ring
            _ ≤ C := hC1
        exact max_le hg_le (by positivity)
      · have hk_ge : max (Nat.ceil (1 / (alpha * eta0) ^ 2)) (Nat.ceil ((alpha * eta0) ^ 2)) ≤ k :=
          hT0.trans (le_of_not_gt hkT0)
        let β : ℝ := alpha * eta0
        have hβ_pos : 0 < β := mul_pos halpha heta0
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        let s1 : ℝ := Real.sqrt ((k : ℝ) + 1)
        let s2 : ℝ := Real.sqrt ((k : ℝ) + 2)
        have hs1_pos : 0 < s1 := by positivity
        have hs2_pos : 0 < s2 := by positivity
        have hs1_sq : s1 ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_pos.le
        have hs2_sq : s2 ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt hk2_pos.le
        have hinv_le : 1 / β ^ 2 ≤ (k : ℝ) + 1 := by
          have hle : (Nat.ceil (1 / β ^ 2) : ℝ) ≤ k := by
            exact_mod_cast (le_max_left _ _).trans hk_ge
          linarith [Nat.le_ceil (1 / β ^ 2)]
        have hβ2_le : β ^ 2 ≤ (k : ℝ) + 1 := by
          have hle : (Nat.ceil (β ^ 2) : ℝ) ≤ k := by
            exact_mod_cast (le_max_right _ _).trans hk_ge
          linarith [Nat.le_ceil (β ^ 2)]
        have hβ_le_s1 : β ≤ s1 := by
          rw [← Real.sqrt_sq hβ_pos.le]; exact Real.sqrt_le_sqrt hβ2_le
        have hinv_s1_le_β : 1 / s1 ≤ β := by
          have h1 := (div_le_iff₀ (sq_pos_of_pos hβ_pos)).mp hinv_le
          have h2 : 1 ≤ (β * s1) ^ 2 := by rw [mul_pow, hs1_sq]; linarith
          exact (div_le_iff₀ hs1_pos).mpr (by nlinarith [mul_nonneg hβ_pos.le hs1_pos.le])
        have hs1_le_s2 : s1 ≤ s2 := Real.sqrt_le_sqrt (by linarith)
        have hdiff_inv : 1 / s1 - 1 / s2 ≤ β / (2 * ((k : ℝ) + 1)) := by
          have hsub_nn : 0 ≤ 1 / s1 - 1 / s2 :=
            sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hs1_pos hs1_le_s2)
          have hprod_le : 2 * ((k : ℝ) + 1) * s1 ≤ s1 * s2 * (s2 + s1) := by
            nlinarith [hs1_pos, hs2_pos, hs1_sq]
          have hid : (1 / s1 - 1 / s2) * (s1 * s2 * (s2 + s1)) = 1 := by
            calc (1 / s1 - 1 / s2) * (s1 * s2 * (s2 + s1))
                = (s2 - s1) * (s2 + s1) := by field_simp [hs1_pos.ne', hs2_pos.ne']
              _ = s2 ^ 2 - s1 ^ 2 := by ring
              _ = 1 := by linarith
          have hmul : (1 / s1 - 1 / s2) * (2 * ((k : ℝ) + 1) * s1) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hprod_le hsub_nn).trans_eq hid
          have hstep1 : 1 / s1 - 1 / s2 ≤ (1 / s1) / (2 * ((k : ℝ) + 1)) := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ hs1_pos]; linarith
          exact hstep1.trans (div_le_div_of_nonneg_right hinv_s1_le_β (by positivity))
        have hy_diff : y (k + 1) ω - x k ω = eta k • v k ω := by
          rw [(hrun.2.2.2 k hkT ω).2.2.1]; abel
        have heta_k : eta k = eta0 / s1 := heta k hkT
        have heta_pos : 0 < eta k := by rw [heta_k]; positivity
        have hdesc := (hg.smooth i).apply_le_add_inner_add_div_norm_sq (x k ω) (y (k + 1) ω)
        rw [hy_diff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg heta_pos.le,
          mul_pow] at hdesc
        have hquad : (lg / 2) * (eta k ^ 2 * ‖v k ω‖ ^ 2) ≤
            (lg * V_M ^ 2 * eta0 ^ 2 / 2) / ((k : ℝ) + 1) := by
          have hv2 : ‖v k ω‖ ^ 2 ≤ V_M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_bd k hkT ω) 2
          have h1 : (lg / 2) * (eta k ^ 2 * ‖v k ω‖ ^ 2) ≤ (lg / 2) * (eta k ^ 2 * V_M ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)) (by positivity)
          exact h1.trans_eq (by rw [heta_k, div_pow, hs1_sq]; ring)
        have hy_le : g i (y (k + 1) ω) ≤ C / s2 := by
          by_cases hact : 0 ≤ g i (x k ω)
          · have hvel := (hrun.2.2.2 k hkT ω).2.1.2.1.1 i hact
            have hinner : eta k * ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ -(β / s1) * g i (x k ω) := by
              have h1 := mul_le_mul_of_nonneg_left
                (show ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ -alpha * g i (x k ω) by linarith) heta_pos.le
              exact h1.trans_eq (by rw [heta_k]; dsimp only [β]; ring)
            have h1m_nn : 0 ≤ 1 - β / s1 := sub_nonneg.mpr ((div_le_one hs1_pos).mpr hβ_le_s1)
            have hgx_le : g i (x k ω) ≤ C / s1 := (le_max_left _ 0).trans hgk_max
            have h1m_le : (1 - β / s1) * g i (x k ω) ≤ C / s1 - β * C / ((k : ℝ) + 1) := by
              have h1 := mul_le_mul_of_nonneg_left hgx_le h1m_nn
              have hsq : s1 * s1 = (k : ℝ) + 1 := by rw [← sq, hs1_sq]
              exact h1.trans_eq (by field_simp [hs1_pos.ne', hk1_pos.ne', hsq]; rw [← hsq]; ring)
            have hC_diff : C / s1 - C / s2 ≤ β * C / (2 * ((k : ℝ) + 1)) := by
              have h1 := mul_le_mul_of_nonneg_left hdiff_inv hC_nn
              have heq1 : C * (1 / s1 - 1 / s2) = C / s1 - C / s2 := by ring
              have heq2 : C * (β / (2 * ((k : ℝ) + 1))) = β * C / (2 * ((k : ℝ) + 1)) := by ring
              linarith
            have hC3_mul : lg * V_M ^ 2 * eta0 ^ 2 / 2 ≤ β * C / 2 := by
              have h1 := mul_le_mul_of_nonneg_left hC3 hβ_pos.le
              have heq : β * (lg * V_M ^ 2 * eta0 / alpha) = lg * V_M ^ 2 * eta0 ^ 2 := by
                dsimp only [β]; field_simp [halpha.ne']
              linarith
            have hquad_le : (lg * V_M ^ 2 * eta0 ^ 2 / 2) / ((k : ℝ) + 1) ≤
                β * C / (2 * ((k : ℝ) + 1)) := by
              have heq_div : β * C / (2 * ((k : ℝ) + 1)) = (β * C / 2) / ((k : ℝ) + 1) := by
                field_simp [hk1_pos.ne']
              rw [heq_div]; exact div_le_div_of_nonneg_right hC3_mul hk1_pos.le
            have hlin_sum : g i (x k ω) + eta k * ⟪gradG i (x k ω), v k ω⟫_ℝ ≤
                (1 - β / s1) * g i (x k ω) := by
              have : (1 - β / s1) * g i (x k ω) = g i (x k ω) + -(β / s1) * g i (x k ω) := by ring
              linarith
            have hhalf : β * C / (2 * ((k : ℝ) + 1)) + β * C / (2 * ((k : ℝ) + 1)) =
                β * C / ((k : ℝ) + 1) := by field_simp [hk1_pos.ne']; ring
            linarith
          · have hneg : g i (x k ω) < 0 := not_le.mp hact
            have hinner : eta k * ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ (Lg * V_M * eta0) / s1 := by
              have hcs : ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ Lg * V_M :=
                (real_inner_le_norm _ _).trans
                  (mul_le_mul (hg.grad_norm_le i (x k ω)) (hv_bd k hkT ω) (norm_nonneg _) hLg_nn)
              exact (mul_le_mul_of_nonneg_left hcs heta_pos.le).trans_eq (by rw [heta_k]; ring)
            have hquad_s1 : (lg * V_M ^ 2 * eta0 ^ 2 / 2) / ((k : ℝ) + 1) ≤
                (lg * V_M ^ 2 * eta0 ^ 2 / 2) / s1 :=
              div_le_div_of_nonneg_left (by positivity) hs1_pos (by rw [← hs1_sq]; nlinarith)
            have hs2_le_2s1 : s2 ≤ 2 * s1 := by
              have h4 : (k : ℝ) + 2 ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
              calc s2 ≤ Real.sqrt (4 * ((k : ℝ) + 1)) := Real.sqrt_le_sqrt h4
                _ = Real.sqrt (2 ^ 2 * ((k : ℝ) + 1)) := by norm_num
                _ = 2 * s1 := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
            have hC2_div : (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2) / s1 ≤ C / s2 := by
              have hnum_nn : 0 ≤ Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2 := by positivity
              rw [div_le_div_iff₀ hs1_pos hs2_pos]
              calc (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2) * s2
                  ≤ (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2) * (2 * s1) :=
                    mul_le_mul_of_nonneg_left hs2_le_2s1 hnum_nn
                _ = (2 * (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2)) * s1 := by ring
                _ ≤ C * s1 := mul_le_mul_of_nonneg_right hC2 hs1_pos.le
            have hadd_div : (Lg * V_M * eta0) / s1 + (lg * V_M ^ 2 * eta0 ^ 2 / 2) / s1 =
                (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2) / s1 := (add_div _ _ _).symm
            linarith
        have hproj : g i (x (k + 1) ω) ≤ max (g i (y (k + 1) ω)) 0 := by
          rw [(hrun.2.2.2 k hkT ω).2.2.2]
          exact g_projClosedBall_le_max_zero (hg.convex i) (hzero i) hR_pos _
        have hle : g i (x (k + 1) ω) ≤ C / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by
          have hs2_eq : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) = s2 := by congr 1; push_cast; ring
          rw [hs2_eq]; exact hproj.trans (max_le hy_le (div_nonneg hC_nn hs2_pos.le))
        exact max_le hle (div_nonneg hC_nn (by positivity))

private theorem stoch_monotone_feas
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R D Lg lg alpha eta0 V_M : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (halpha : 0 < alpha) (heta0 : 0 < eta0)
    (heta : ∀ t < T, eta t = eta0 / Real.sqrt ((t : ℝ) + 1))
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hVM : 0 ≤ V_M) (hv_bd : ∀ t < T, ∀ ω, ‖v t ω‖ ≤ V_M) :
    let T₀ := max (Nat.ceil (1 / (alpha * eta0) ^ 2)) (Nat.ceil ((alpha * eta0) ^ 2))
    let C := max (2 * Lg * R * Real.sqrt ((T₀ : ℝ) + 1))
      (max (2 * (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2))
        (lg * V_M ^ 2 * eta0 / alpha))
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩
    (∀ t ≤ T, ∀ ω i, max (g i (x t ω)) 0 ≤ C / Real.sqrt ((t : ℝ) + 1)) ∧
    (1 ≤ T → ∀ ω i, g i (algStochAvg T x ω) ≤ 2 * C / Real.sqrt T) ∧
    (1 ≤ T → ∀ i, ∫ ω, g i (algStochAvg T x ω) ∂μ ≤ 2 * C / Real.sqrt T) ∧
    (1 ≤ T → ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochAvg T x ω)) ∂μ ≤
      2 * C / Real.sqrt T) := by
  intro T₀ C hne
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hLg_nn : 0 ≤ Lg := hg.Lg_nonneg
  have hlg_nn : 0 ≤ lg := hg.lg_nonneg
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hpt_step := monotone_feas_pointwise_step hg hDR hzero halpha heta0 heta hrun hVM hv_bd
    (T₀ := T₀) (C := C) le_rfl (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have havg_pt : 1 ≤ T → ∀ ω i, g i (algStochAvg T x ω) ≤ 2 * C / Real.sqrt T := by
    intro hT ω i
    have hT_pos : (0 : ℝ) < T := by positivity
    let w : ℕ → ℝ := fun _ ↦ 1 / (T : ℝ)
    have hw_nn : ∀ t ∈ Finset.range T, 0 ≤ w t := fun _ _ ↦ div_nonneg zero_le_one hT_pos.le
    have hw_sum : ∑ _t ∈ Finset.range T, w _t = 1 := by
      dsimp only [w]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one_div_cancel hT_pos.ne']
    have hjensen := ConvexOn.map_sum_le (hg.convex i) (t := Finset.range T) (w := w)
      (p := fun t ↦ x t ω) hw_nn hw_sum (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul] at hjensen
    have havg_eq : algStochAvg T x ω = ∑ t ∈ Finset.range T, w t • x t ω := by
      rw [algStochAvg_def, Finset.smul_sum]
    have hsum_le : ∑ t ∈ Finset.range T, w t * g i (x t ω) ≤ 2 * C / Real.sqrt T := by
      have h1 : ∑ t ∈ Finset.range T, w t * g i (x t ω) ≤
          ∑ t ∈ Finset.range T, (C / (T : ℝ)) * ((1 : ℝ) / Real.sqrt ((t : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hstep := (le_max_left _ 0).trans (hpt_step t (Finset.mem_range.mp ht).le ω i)
        have hm := mul_le_mul_of_nonneg_left hstep (hw_nn t ht)
        have heq_w : w t * (C / Real.sqrt ((t : ℝ) + 1)) =
            (C / (T : ℝ)) * ((1 : ℝ) / Real.sqrt ((t : ℝ) + 1)) := by
          dsimp only [w]; ring
        exact hm.trans_eq heq_w
      have h1' : ∑ t ∈ Finset.range T, w t * g i (x t ω) ≤
          (C / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) :=
        h1.trans_eq (Finset.mul_sum _ _ _).symm
      have h3 : (C / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤
          (C / (T : ℝ)) * (2 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (sum_range_inv_sqrt_le T) (div_nonneg hC_nn hT_pos.le)
      have h4 : (C / (T : ℝ)) * (2 * Real.sqrt T) = 2 * C / Real.sqrt T := by
        have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
        rw [div_mul_eq_mul_div, div_eq_div_iff hT_pos.ne' hsq_pos.ne']
        calc C * (2 * Real.sqrt T) * Real.sqrt T = 2 * C * (Real.sqrt T * Real.sqrt T) := by ring
          _ = 2 * C * T := by rw [Real.mul_self_sqrt hT_pos.le]
      exact h1'.trans (h3.trans_eq h4)
    rw [havg_eq]; exact hjensen.trans hsum_le
  have havg_meas_bd : 1 ≤ T →
      StronglyMeasurable (algStochAvg T x) ∧ ∀ ω, ‖algStochAvg T x ω‖ ≤ R := by
    intro hT
    have hT_pos : (0 : ℝ) < T := by positivity
    refine ⟨?_, fun ω ↦ ?_⟩
    · have hsum_m : StronglyMeasurable (∑ t ∈ Finset.range T, x t) :=
        Finset.stronglyMeasurable_sum (Finset.range T) fun t ht ↦
          (hrun.stronglyMeasurable_x hR_pos.le (Finset.mem_range.mp ht).le).mono (ℱ.le t)
      have heq : algStochAvg T x = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t := by
        ext ω; rw [algStochAvg_def, Pi.smul_apply, Finset.sum_apply]
      rw [heq]; exact hsum_m.const_smul (1 / (T : ℝ))
    · rw [algStochAvg_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / (T : ℝ)) * ‖∑ t ∈ Finset.range T, x t ω‖
          ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t ω‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, R :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
              hrun.x_norm_le hg hDR (Finset.mem_range.mp ht).le ω) (by positivity)
        _ = R := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel hT_pos.ne', one_mul]
  have hint_gi : 1 ≤ T → ∀ i, Integrable (fun ω ↦ g i (algStochAvg T x ω)) μ := by
    intro hT i
    obtain ⟨hm, hbd⟩ := havg_meas_bd hT
    refine (MemLp.of_bound ((hg.continuous i).comp_stronglyMeasurable hm).aestronglyMeasurable
      (|g i 0| + Lg * R) (ae_of_all _ fun ω ↦ ?_)).integrable one_le_two
    have hlip := hg.lipschitz i (algStochAvg T x ω) 0
    rw [sub_zero] at hlip
    have h1 := hlip.trans (mul_le_mul_of_nonneg_left (hbd ω) hLg_nn)
    rw [Real.norm_eq_abs]
    calc |g i (algStochAvg T x ω)| = |(g i (algStochAvg T x ω) - g i 0) + g i 0| := by ring_nf
      _ ≤ |g i (algStochAvg T x ω) - g i 0| + |g i 0| := abs_add_le _ _
      _ ≤ Lg * R + |g i 0| := by linarith
      _ = |g i 0| + Lg * R := by ring
  have hexp_i : 1 ≤ T → ∀ i, ∫ ω, g i (algStochAvg T x ω) ∂μ ≤ 2 * C / Real.sqrt T := by
    intro hT i
    calc ∫ ω, g i (algStochAvg T x ω) ∂μ
        ≤ ∫ _, (2 * C / Real.sqrt T : ℝ) ∂μ :=
          integral_mono (hint_gi hT i) (integrable_const _) (fun ω ↦ havg_pt hT ω i)
      _ = 2 * C / Real.sqrt T := by rw [integral_const, probReal_univ, one_smul]
  have hexp_sup : 1 ≤ T →
      ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochAvg T x ω)) ∂μ ≤
        2 * C / Real.sqrt T := by
    intro hT
    obtain ⟨hm, hbd⟩ := havg_meas_bd hT
    have hcont_sup : Continuous (fun z ↦ Finset.univ.sup' hne fun i ↦ g i z) :=
      continuous_finset_sup'_real hne _ fun i _ ↦ hg.continuous i
    let B : ℝ := (Finset.univ.sup' hne fun i ↦ |g i 0|) + Lg * R
    have hint_sup : Integrable (fun ω ↦ Finset.univ.sup' hne fun i ↦ g i (algStochAvg T x ω)) μ :=
      (MemLp.of_bound (hcont_sup.comp_stronglyMeasurable hm).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have hup : Finset.univ.sup' hne (fun i ↦ g i (algStochAvg T x ω)) ≤ B :=
            Finset.sup'_le hne _ fun i _ ↦ by
              have hlip := (abs_le.mp (hg.lipschitz i (algStochAvg T x ω) 0)).2
              rw [sub_zero] at hlip
              have h1 := hlip.trans (mul_le_mul_of_nonneg_left (hbd ω) hLg_nn)
              have h2 : g i 0 ≤ |g i 0| := le_abs_self _
              have h3 : |g i 0| ≤ Finset.univ.sup' hne fun k ↦ |g k 0| :=
                Finset.le_sup' (fun k ↦ |g k 0|) (Finset.mem_univ i)
              linarith
          have hlo : -B ≤ Finset.univ.sup' hne (fun i ↦ g i (algStochAvg T x ω)) := by
            let i0 := hne.choose
            have hlip := (abs_le.mp (hg.lipschitz i0 (algStochAvg T x ω) 0)).1
            rw [sub_zero] at hlip
            have h1 := mul_le_mul_of_nonneg_left (hbd ω) hLg_nn
            have h2 : -|g i0 0| ≤ g i0 0 := neg_abs_le _
            have h3 : |g i0 0| ≤ Finset.univ.sup' hne fun k ↦ |g k 0| :=
              Finset.le_sup' (fun k ↦ |g k 0|) (Finset.mem_univ i0)
            have h4 : g i0 (algStochAvg T x ω) ≤
                Finset.univ.sup' hne (fun i ↦ g i (algStochAvg T x ω)) :=
              Finset.le_sup' (fun i ↦ g i (algStochAvg T x ω)) (Finset.mem_univ i0)
            linarith
          exact ⟨hlo, hup⟩)).integrable one_le_two
    calc ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochAvg T x ω)) ∂μ
        ≤ ∫ _, (2 * C / Real.sqrt T : ℝ) ∂μ :=
          integral_mono hint_sup (integrable_const _) fun ω ↦
            Finset.sup'_le hne _ fun i _ ↦ havg_pt hT ω i
      _ = 2 * C / Real.sqrt T := by rw [integral_const, probReal_univ, one_smul]
  exact ⟨hpt_step, havg_pt, hexp_i, hexp_sup⟩

/-- Expected $\mathcal{O}(1/\sqrt{T})$ variational inequality optimality gap and constraint
violation bounds for monotone mini-batch Stochastic OPCGM with canonical parameters
$\alpha = M / D$, $R = 2D + 4M/\alpha$, $\eta_0 = D / (5\bar V)$, decaying QP precision
$\varepsilon_{\mathrm{QP},t} \le c_\varepsilon / (t + 1)$, and batch size
$b \ge 48\sigma^2 / \bar V^2$. -/
theorem thm_stochastic_monotone
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {LF D Lg lg M sigma c_eps : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hg : AssumpG g gradG D Lg lg)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (hF : AssumpF F (2 * D + 4 * M / (M / D)) LF)
    (hb : 1 ≤ b)
    (hb_ge : 48 * sigma ^ 2 / (48 * LF ^ 2 + 12 * (M / D) ^ 2 * (2 * D + 4 * M / (M / D)) ^ 2) ≤
      (b : ℝ))
    (htilde_bd : ∀ t < T, ∀ j : Fin b, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (2 * D + 4 * M / (M / D)), ∀ ω, ‖Ftilde t j z ω‖ ≤ M)
    (heta : ∀ t < T, eta t = (D / (5 * Real.sqrt (48 * LF ^ 2 + 12 * (M / D) ^ 2 *
      (2 * D + 4 * M / (M / D)) ^ 2))) / Real.sqrt ((t : ℝ) + 1))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t < T, epsQP t ≤ c_eps / ((t : ℝ) + 1))
    (hrun : IsAlgStochRun Ftilde g gradG ℱ (M / D) eta epsQP (2 * D + 4 * M / (M / D)) T x y v Fbar)
    (hmeas : ∀ t < T, ∀ j : Fin b,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)))
    (hL2 : ∀ t < T, ∀ j : Fin b, MemLp (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) 2 μ)
    (hmean : ∀ t < T, ∀ j : Fin b,
      μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ] 0)
    (hvar : ∀ t < T, ∀ j : Fin b,
      ∫ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2)
    (horth : ∀ t < T, ∀ j k : Fin b, j ≠ k →
      ∫ ω, ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ ∂μ = 0)
    (hT : 1 ≤ T) :
    let alpha := M / D
    let R := 2 * D + 4 * M / alpha
    let Vbar_sq := 48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2
    let Vbar := Real.sqrt Vbar_sq
    let eta0 := D / (5 * Vbar)
    let V_M := 4 * M + 2 * alpha * R
    let T₀ := max (Nat.ceil (1 / (alpha * eta0) ^ 2)) (Nat.ceil ((alpha * eta0) ^ 2))
    let C_opt := 2 * R ^ 2 / eta0 + eta0 * (2 * Vbar_sq) + 4 * R * Real.sqrt c_eps
    let C_feas := max (2 * Lg * R * Real.sqrt ((T₀ : ℝ) + 1))
      (max (2 * (Lg * V_M * eta0 + lg * V_M ^ 2 * eta0 ^ 2 / 2))
        (lg * V_M ^ 2 * eta0 / alpha))
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩
    (∀ z ∈ feasibleSet g, ∫ ω, ⟪F z, algStochAvg T x ω - z⟫_ℝ ∂μ ≤ C_opt / Real.sqrt T) ∧
    (∀ i, ∫ ω, g i (algStochAvg T x ω) ∂μ ≤ 2 * C_feas / Real.sqrt T) ∧
    (∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochAvg T x ω)) ∂μ ≤
      2 * C_feas / Real.sqrt T) := by
  intro alpha R Vbar_sq Vbar eta0 V_M T₀ C_opt C_feas hne
  have halpha : 0 < alpha := div_pos hM hg.D_pos
  have hR_eq : R = 6 * D := by dsimp only [R, alpha]; field_simp [hM.ne', hg.D_pos.ne']; ring
  have hDR : D ≤ R := by rw [hR_eq]; linarith [hg.D_pos]
  have hVbar_sq_pos : 0 < Vbar_sq := by
    have hLF_nn := hF.nonneg
    have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
    dsimp only [Vbar_sq]; positivity
  have heta0 : 0 < eta0 := by dsimp only [eta0, Vbar]; exact div_pos hg.D_pos (by positivity)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨hmd, hdelta_L2, hdelta_var⟩ :=
    isMartingaleDifference_miniBatch hb hrun hmeas hL2 hmean hvar horth
  have hdelta_L2' : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ := fun t ht ↦ by
    simpa only [ht, ↓reduceIte] using hdelta_L2 t
  have hdelta_var' : ∀ t < T, ∫ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2 / (b : ℝ) :=
    fun t ht ↦ by simpa only [ht, ↓reduceIte] using hdelta_var t ht
  have hv_mom := hrun.integral_norm_v_sq_le hF hg hDR halpha hdelta_L2' hdelta_var' hb_pos hb_ge
  have hv_bd : ∀ t < T, ∀ ω, ‖v t ω‖ ≤ V_M := fun t ht ω ↦ by
    have hFb_norm : ‖Fbar t ω‖ ≤ M := by
      rw [(hrun.2.2.2 t ht ω).1]
      exact miniBatchEst_norm_le hb fun j ↦
        htilde_bd t ht j (x t ω) (hrun.x_mem_closedBall hg hDR ht.le ω) ω
    have hv_safeguard := (hrun.2.2.2 t ht ω).2.1.2.1.2
    dsimp only [V_M, R, alpha] at hv_safeguard ⊢
    linarith
  have hVM_nn : 0 ≤ V_M := by
    have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
    dsimp only [V_M]; positivity
  have hopt := stoch_monotone_opt hF hg hDR halpha heta0 heta hc_eps heps hrun hmd
    hdelta_L2' (by positivity) (fun t ht ↦ (hv_mom t ht).1) (fun t ht ↦ (hv_mom t ht).2) hT
  have hfeas := stoch_monotone_feas (μ := μ) hg hDR hzero halpha heta0 heta hrun hVM_nn
    hv_bd
  exact ⟨hopt, hfeas.2.2.1 hT, hfeas.2.2.2 hT⟩

end MonotoneRates

/-! ### Finite Coin-Flip Filtration, Variance Witness, and Non-Degenerate `sigma > 0` Run -/

section CoinFlipWitness

/-- Prefix projection of the `T × b` Boolean coin-flip outcome table onto rounds `< t`. -/
def coinPrefix (T b t : ℕ) (ω : Fin T → Fin b → Bool) :
    {i : Fin T // i.1 < t} → Fin b → Bool :=
  fun i ↦ ω i.1

/-- Definitional unfolding of `coinPrefix`. -/
theorem coinPrefix_def (T b t : ℕ) (ω : Fin T → Fin b → Bool) :
    coinPrefix T b t ω = fun i : {i : Fin T // i.1 < t} ↦ ω i.1 := rfl

/-- Natural filtration on `Fin T → Fin b → Bool` generated by prefixes of rounds `< t`. -/
def coinFiltration (T b : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Fin b → Bool)) where
  seq t := MeasurableSpace.comap (coinPrefix T b t) inferInstance
  mono' i j hij := by
    let φ : ({k : Fin T // k.1 < j} → Fin b → Bool) →
        ({k : Fin T // k.1 < i} → Fin b → Bool) :=
      fun f k ↦ f ⟨k.1, k.2.trans_le hij⟩
    have hcomp : coinPrefix T b i = φ ∘ coinPrefix T b j := rfl
    have hφ : Measurable φ := fun s _ ↦ (φ ⁻¹' s).toFinite.measurableSet
    change MeasurableSpace.comap (coinPrefix T b i) inferInstance ≤
      MeasurableSpace.comap (coinPrefix T b j) inferInstance
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  le' t := (show Measurable (coinPrefix T b t) from
    fun s _ ↦ (coinPrefix T b t ⁻¹' s).toFinite.measurableSet).comap_le

/-- Uniform probability measure on `Fin T → Fin b → Bool`. -/
def coinProb (T b : ℕ) : Measure (Fin T → Fin b → Bool) :=
  ((Fintype.card (Fin T → Fin b → Bool) : ℝ≥0∞)⁻¹) • Measure.count

/-- `coinProb T b` is a probability measure for all `T, b : ℕ`. -/
theorem isProbabilityMeasure_coinProb (T b : ℕ) : IsProbabilityMeasure (coinProb T b) where
  measure_univ := by
    have hcard_pos : 0 < Fintype.card (Fin T → Fin b → Bool) := Fintype.card_pos
    have hcard_ne : (Fintype.card (Fin T → Fin b → Bool) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast hcard_pos.ne'
    have hcard_top : (Fintype.card (Fin T → Fin b → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [coinProb, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, ENNReal.inv_mul_cancel hcard_ne hcard_top]

/-- Rademacher ±1 coin sign read from `(t, j)` for `t < T` (and `0` otherwise). -/
def coinSign (T b t : ℕ) (j : Fin b) (ω : Fin T → Fin b → Bool) : ℝ :=
  if ht : t < T then (if ω ⟨t, ht⟩ j then 1 else -1) else 0

/-- Definitional unfolding of `coinSign`. -/
theorem coinSign_def (T b t : ℕ) (j : Fin b) (ω : Fin T → Fin b → Bool) :
    coinSign T b t j ω = if ht : t < T then (if ω ⟨t, ht⟩ j then 1 else -1) else 0 := rfl

private def toggleCoin (T b : ℕ) (t₀ : Fin T) (j₀ : Fin b) (ω : Fin T → Fin b → Bool) :
    Fin T → Fin b → Bool :=
  fun s k ↦ if s = t₀ ∧ k = j₀ then !(ω s k) else ω s k

private lemma toggleCoin_involutive (T b : ℕ) (t₀ : Fin T) (j₀ : Fin b) :
    Function.Involutive (toggleCoin T b t₀ j₀) := fun ω ↦ by
  ext s k; simp only [toggleCoin]; split_ifs <;> simp

private lemma toggleCoin_prefix (T b t : ℕ) (ht : t < T) (j₀ : Fin b)
    (ω : Fin T → Fin b → Bool) :
    coinPrefix T b t (toggleCoin T b ⟨t, ht⟩ j₀ ω) = coinPrefix T b t ω := by
  ext ⟨i, hi⟩ k
  have hne : i ≠ ⟨t, ht⟩ := fun h ↦ by
    have : i.1 = t := congrArg Fin.val h; omega
  simp [coinPrefix, toggleCoin, hne]

private lemma coinSign_toggle_self (T b t : ℕ) (ht : t < T) (j : Fin b)
    (ω : Fin T → Fin b → Bool) :
    coinSign T b t j (toggleCoin T b ⟨t, ht⟩ j ω) = -coinSign T b t j ω := by
  simp only [coinSign, ht, ↓reduceDIte, toggleCoin]
  cases ω ⟨t, ht⟩ j <;> norm_num

private lemma coinSign_toggle_ne (T b t : ℕ) (ht : t < T) {j k : Fin b} (hjk : j ≠ k)
    (ω : Fin T → Fin b → Bool) :
    coinSign T b t k (toggleCoin T b ⟨t, ht⟩ j ω) = coinSign T b t k ω := by
  simp only [coinSign, ht, ↓reduceDIte, toggleCoin]
  simp [hjk.symm]

private lemma coinSign_sq_eq_one {T b t : ℕ} (ht : t < T) (j : Fin b)
    (ω : Fin T → Fin b → Bool) : coinSign T b t j ω ^ 2 = 1 := by
  simp only [coinSign, ht, ↓reduceDIte]
  cases ω ⟨t, ht⟩ j <;> norm_num

private lemma coinPrefix_stronglyMeasurable {T b t : ℕ} {X : Type*} [TopologicalSpace X]
    (f : ({i : Fin T // i.1 < t} → Fin b → Bool) → X) :
    StronglyMeasurable[coinFiltration T b t] (fun ω ↦ f (coinPrefix T b t ω)) :=
  (StronglyMeasurable.of_discrete (f := f)).comp_measurable
    (measurable_iff_comap_le.mpr le_rfl)

private lemma coinProb_real_singleton (T b : ℕ) (ω : Fin T → Fin b → Bool) :
    (coinProb T b).real {ω} = (Fintype.card (Fin T → Fin b → Bool) : ℝ)⁻¹ := by
  rw [Measure.real_def, coinProb, smul_apply, smul_eq_mul, Measure.count_singleton,
    mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma sum_eq_neg_sum_imp_zero {Ω E : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E]
    (e : Ω ≃ Ω) (f : Ω → E) (hf : ∀ ω, f (e ω) = -f ω) : ∑ ω : Ω, f ω = 0 := by
  have h1 : ∑ ω : Ω, f ω = ∑ ω : Ω, f (e ω) :=
    (Fintype.sum_equiv e (fun ω ↦ f (e ω)) f fun ω ↦ rfl).symm
  have h2 : ∑ ω : Ω, f (e ω) = -∑ ω : Ω, f ω := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ω _ ↦ hf ω
  have hsum : ∑ ω : Ω, f ω + ∑ ω : Ω, f ω = 0 := by
    conv_lhs => rhs; rw [h1, h2]
    exact add_neg_cancel _
  rw [← two_smul ℝ] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)

/-- Additive coin-flip stochastic oracle `F z + coinSign T b t j ω • unitDir`. -/
def coinAddOracle {d : ℕ} (T b : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (unitDir : EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin b)
    (z : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin b → Bool) : EuclideanSpace ℝ (Fin d) :=
  F z + coinSign T b t j ω • unitDir

/-- Definitional unfolding of `coinAddOracle`. -/
theorem coinAddOracle_def {d : ℕ} (T b : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (unitDir : EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin b)
    (z : EuclideanSpace ℝ (Fin d)) (ω : Fin T → Fin b → Bool) :
    coinAddOracle T b F unitDir t j z ω = F z + coinSign T b t j ω • unitDir := rfl

/-- General trajectory construction and martingale/variance verification on `coinProb T b` for
`coinAddOracle T b F unitDir` with unit noise direction `‖unitDir‖ = 1` (`sigma = 1 > 0`). -/
theorem exists_isAlgStochRun_coinAdd {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg R alpha : ℝ} (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R) (halpha : 0 ≤ alpha)
    {unitDir : EuclideanSpace ℝ (Fin d)} (hunit : ‖unitDir‖ = 1)
    {x0 : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ feasibleSet g)
    (eta epsQP : ℕ → ℝ) (heps : ∀ t, 0 ≤ epsQP t) (T b : ℕ) :
    let μ := coinProb T b
    let ℱ := coinFiltration T b
    let Ftilde := coinAddOracle T b F unitDir
    ∃ x y v Fbar : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin d),
      (∀ ω, x 0 ω = x0) ∧
      IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar ∧
      (∀ t < T, ∀ j : Fin b,
        StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω))) ∧
      (∀ t < T, ∀ j : Fin b, MemLp (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) 2 μ) ∧
      (∀ t < T, ∀ j : Fin b, μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ] 0) ∧
      (∀ t < T, ∀ j : Fin b,
        ∫ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 ∂μ ≤ (1 : ℝ) ^ 2) ∧
      (∀ t < T, ∀ j k : Fin b, j ≠ k →
        ∫ ω, ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ ∂μ = 0) := by
  classical
  let μ := coinProb T b
  let ℱ := coinFiltration T b
  let Ftilde := coinAddOracle T b F unitDir
  let : IsProbabilityMeasure μ := isProbabilityMeasure_coinProb T b
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have hex : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ q : EuclideanSpace ℝ (Fin d),
        ∃ w, IsExactQP (fun _ ↦ q) g gradG alpha (4 * ‖q‖ + 2 * alpha * R) z w := fun z hz q ↦ by
    obtain ⟨zStar, hzStar⟩ := hg.nonempty
    have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hdist : ‖zStar - z‖ ≤ 2 * R := by
      linarith [norm_sub_le zStar z, (hg.norm_le_D hzStar).trans hDR]
    exact exists_isExactQP_of_nonempty ⟨alpha • (zStar - z), smul_sub_mem_augVelocityPolytope
      hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt z) halpha (by linarith [norm_nonneg q])
      hzStar hdist⟩
  let Pref (t : ℕ) := {i : Fin T // i.1 < t} → Fin b → Bool
  let rest : ∀ t, Pref (t + 1) → Pref t := fun t p i ↦ p ⟨i.1, i.2.trans (Nat.lt_succ_self t)⟩
  let FbarPref : ∀ t, (Pref t → EuclideanSpace ℝ (Fin d)) →
      Pref (t + 1) → EuclideanSpace ℝ (Fin d) := fun t xp p' ↦
    let z := xp (rest t p')
    (1 / (b : ℝ)) • ∑ j : Fin b, (F z + (if ht : t < T then
      (if p' ⟨⟨t, ht⟩, Nat.lt_succ_self t⟩ j then (1 : ℝ) else -1) else 0) • unitDir)
  let vPref : ∀ t, (Pref t → EuclideanSpace ℝ (Fin d)) →
      Pref (t + 1) → EuclideanSpace ℝ (Fin d) := fun t xp p' ↦
    let z := xp (rest t p')
    let q := FbarPref t xp p'
    if hz : z ∈ Metric.closedBall 0 R then (hex z hz q).choose else 0
  let xPref : ∀ t, Pref t → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ ↦ x0) fun t xp p' ↦
      TauCeti.projClosedBall 0 R (xp (rest t p') + eta t • vPref t xp p')
  let x : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ xPref t (coinPrefix T b t ω)
  let v : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ vPref t (xPref t) (coinPrefix T b (t + 1) ω)
  let Fbar : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ FbarPref t (xPref t) (coinPrefix T b (t + 1) ω)
  let y : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ match t with | 0 => x0 | k + 1 => x k ω + eta k • v k ω
  have hx_ball : ∀ t ω, x t ω ∈ Metric.closedBall 0 R := fun t ω ↦ by
    cases t with
    | zero => exact Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hx0)
    | succ k => exact TauCeti.mem_closedBall_projClosedBall hR_nn _
  have hFbar_eq : ∀ t ω, Fbar t ω = miniBatchEst Ftilde t (x t ω) ω := fun t ω ↦ rfl
  have hv_qp : ∀ t ω, IsApproxQP (fun _ ↦ Fbar t ω) g gradG alpha
      (4 * ‖Fbar t ω‖ + 2 * alpha * R) (epsQP t) (x t ω) (v t ω) := fun t ω ↦ by
    have hxb := hx_ball t ω
    have hv_ex : IsExactQP (fun _ ↦ Fbar t ω) g gradG alpha
        (4 * ‖Fbar t ω‖ + 2 * alpha * R) (x t ω) (v t ω) := by
      have hv_def : v t ω = (hex (x t ω) hxb (Fbar t ω)).choose := by
        change (if hz : x t ω ∈ Metric.closedBall 0 R then (hex (x t ω) hz (Fbar t ω)).choose
          else 0) = _
        simp only [hxb, ↓reduceDIte]
      rw [hv_def]; exact (hex (x t ω) hxb (Fbar t ω)).choose_spec
    exact hv_ex.isApproxQP.mono_eps (heps t)
  have hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar :=
    ⟨stronglyMeasurable_const, fun _ ↦ hx0, fun t _ ↦ coinPrefix_stronglyMeasurable _,
      fun t _ ω ↦ ⟨hFbar_eq t ω, hv_qp t ω, rfl, rfl⟩⟩
  have hxi_eq : ∀ t (j : Fin b) ω,
      Ftilde t j (x t ω) ω - F (x t ω) = coinSign T b t j ω • unitDir := fun t j ω ↦ by
    simp [Ftilde, coinAddOracle]
  have hmeas_xi : ∀ t < T, ∀ j : Fin b,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) := fun t ht j ↦ by
    let g_pref : Pref (t + 1) → EuclideanSpace ℝ (Fin d) := fun p ↦
      (if p ⟨⟨t, ht⟩, Nat.lt_succ_self t⟩ j then (1 : ℝ) else -1) • unitDir
    have heq : (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) =
        fun ω ↦ g_pref (coinPrefix T b (t + 1) ω) := by
      ext ω i
      rw [hxi_eq t j ω]
      have hcs : coinSign T b t j ω = if ω ⟨t, ht⟩ j then (1 : ℝ) else -1 := by
        simp only [coinSign, ht, ↓reduceDIte]
      rw [hcs]; rfl
    rw [heq]; exact coinPrefix_stronglyMeasurable g_pref
  have hL2_xi : ∀ t < T, ∀ j : Fin b,
      MemLp (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) 2 μ := fun t ht j ↦
    MemLp.of_bound ((hmeas_xi t ht j).mono (ℱ.le (t + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [hxi_eq, norm_smul, Real.norm_eq_abs, hunit, mul_one]
        have : coinSign T b t j ω ^ 2 = 1 := coinSign_sq_eq_one ht j ω
        nlinarith [abs_nonneg (coinSign T b t j ω), sq_abs (coinSign T b t j ω)])
  have hmean_xi : ∀ t < T, ∀ j : Fin b,
      μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ] 0 := fun t ht j ↦ by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) ((hL2_xi t ht j).integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rw [integral_zero]
    have hs_meas : MeasurableSet s := ℱ.le t s hs
    have hint : Integrable (fun ω ↦ s.indicator (fun ω' ↦ Ftilde t j (x t ω') ω' - F (x t ω')) ω)
        μ := ((hL2_xi t ht j).integrable one_le_two).indicator hs_meas
    rw [← integral_indicator hs_meas, integral_fintype hint]
    have hflip_mem : ∀ ω, ω ∈ s ↔ toggleCoin T b ⟨t, ht⟩ j ω ∈ s := fun ω ↦ by
      obtain ⟨A, -, hA⟩ := hs
      rw [← hA]; simp only [Set.mem_preimage, toggleCoin_prefix]
    let e : (Fin T → Fin b → Bool) ≃ (Fin T → Fin b → Bool) :=
      (toggleCoin_involutive T b ⟨t, ht⟩ j).toPerm
    refine (sum_eq_neg_sum_imp_zero e _ fun ω ↦ ?_).symm
    have hneg : s.indicator (fun ω' ↦ Ftilde t j (x t ω') ω' - F (x t ω')) (e ω) =
        -(s.indicator (fun ω' ↦ Ftilde t j (x t ω') ω' - F (x t ω')) ω) := by
      change s.indicator (fun ω' ↦ Ftilde t j (x t ω') ω' - F (x t ω'))
        (toggleCoin T b ⟨t, ht⟩ j ω) = _
      by_cases hω : ω ∈ s
      · have hω' : toggleCoin T b ⟨t, ht⟩ j ω ∈ s := (hflip_mem ω).mp hω
        rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω, hxi_eq, hxi_eq,
          coinSign_toggle_self, neg_smul]
      · have hω' : toggleCoin T b ⟨t, ht⟩ j ω ∉ s := fun hc ↦ hω ((hflip_mem ω).mpr hc)
        rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω, neg_zero]
    rw [coinProb_real_singleton, coinProb_real_singleton, hneg, smul_neg]
  have hvar_xi : ∀ t < T, ∀ j : Fin b,
      ∫ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 ∂μ ≤ (1 : ℝ) ^ 2 := fun t ht j ↦ by
    have hpt : ∀ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 = (1 : ℝ) ^ 2 := fun ω ↦ by
      rw [hxi_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hunit, one_pow, mul_one,
        coinSign_sq_eq_one ht j ω]
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  have horth_xi : ∀ t < T, ∀ j k : Fin b, j ≠ k →
      ∫ ω, ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ ∂μ = 0 :=
    fun t ht j k hjk ↦ by
      let f : (Fin T → Fin b → Bool) → ℝ := fun ω ↦
        ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ
      change ∫ ω, f ω ∂μ = 0
      rw [integral_fintype Integrable.of_finite]
      let e : (Fin T → Fin b → Bool) ≃ (Fin T → Fin b → Bool) :=
        (toggleCoin_involutive T b ⟨t, ht⟩ j).toPerm
      refine sum_eq_neg_sum_imp_zero e _ fun ω ↦ ?_
      have hneg : f (e ω) = -f ω := by
        dsimp only [f, e, Function.Involutive.coe_toPerm]
        rw [hxi_eq, hxi_eq, hxi_eq, hxi_eq, coinSign_toggle_self, coinSign_toggle_ne T b t ht hjk,
          neg_smul, inner_neg_left]
      rw [coinProb_real_singleton, coinProb_real_singleton, hneg, smul_neg]
  exact ⟨x, y, v, Fbar, fun _ ↦ rfl, hrun, hmeas_xi, hL2_xi, hmean_xi, hvar_xi, horth_xi⟩

private lemma monotone_smoothedBallGradG {d : ℕ} :
    GameTheory.IsMonotoneOperatorOn Set.univ (smoothedBallGradG (d := d) 0) := fun x _ y _ ↦ by
  have h1 := ((smoothedBall_assumpG (d := d)).convex 0).add_inner_le_of_hasFDerivAt
    ((smoothedBall_assumpG (d := d)).smooth 0 |>.hasFDerivAt x) y
  have h2 := ((smoothedBall_assumpG (d := d)).convex 0).add_inner_le_of_hasFDerivAt
    ((smoothedBall_assumpG (d := d)).smooth 0 |>.hasFDerivAt y) x
  rw [← neg_sub x y, inner_neg_right] at h1
  rw [inner_sub_left]; linarith

private lemma norm_smoothedBallGradG_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖smoothedBallGradG (d := d) 0 x‖ ≤ 1 := by
  rw [smoothedBallGradG_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_mul_eq_div, div_le_one (by positivity)]
  have hx_le : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    have h1 : Real.sqrt (‖x‖ ^ 2) ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
    rwa [Real.sqrt_sq (norm_nonneg x)] at h1
  exact hx_le

/-- Non-degenerate 2D monotone Stochastic OPCGM witness on `smoothedBallG (d := 2)` with genuine
stochastic noise (`sigma = 1 > 0`), unbiased Rademacher mini-batch oracle over `coinProb T b`, and
explicit joint satisfaction of all hypotheses and conclusions of `thm_stochastic_monotone`. -/
theorem stochastic_unitDisk_witness (T b : ℕ) (hT : 1 ≤ T) (hb : 1 ≤ b) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := smoothedBallGradG (d := 2) 0
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Ftilde := coinAddOracle T b F e0
    let D : ℝ := 1
    let LF : ℝ := 1
    let M : ℝ := 2
    let sigma : ℝ := 1
    let alpha : ℝ := M / D
    let R : ℝ := 2 * D + 4 * M / alpha
    let Vbar_sq : ℝ := 48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2
    let Vbar : ℝ := Real.sqrt Vbar_sq
    let eta0 : ℝ := D / (5 * Vbar)
    let eta : ℕ → ℝ := fun t ↦ eta0 / Real.sqrt ((t : ℝ) + 1)
    let epsQP : ℕ → ℝ := fun _ ↦ 0
    let μ := coinProb T b
    let ℱ := coinFiltration T b
    let V_M : ℝ := 4 * M + 2 * alpha * R
    let T₀ : ℕ := max (Nat.ceil (1 / (alpha * eta0) ^ 2)) (Nat.ceil ((alpha * eta0) ^ 2))
    let C_opt : ℝ := 2 * R ^ 2 / eta0 + eta0 * (2 * Vbar_sq) + 4 * R * Real.sqrt 0
    let C_feas : ℝ := max (2 * 1 * R * Real.sqrt ((T₀ : ℝ) + 1))
      (max (2 * (1 * V_M * eta0 + 1 * V_M ^ 2 * eta0 ^ 2 / 2))
        (1 * V_M ^ 2 * eta0 / alpha))
    let hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ _⟩
    IsProbabilityMeasure μ ∧ 0 < sigma ∧
      ∃ x y v Fbar : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin 2),
        (∀ ω, x 0 ω = 0) ∧
        IsAlgStochRun Ftilde (smoothedBallG (d := 2)) smoothedBallGradG ℱ alpha eta epsQP R T
          x y v Fbar ∧
        (∀ z ∈ feasibleSet (smoothedBallG (d := 2)),
          ∫ ω, ⟪F z, algStochAvg T x ω - z⟫_ℝ ∂μ ≤ C_opt / Real.sqrt T) ∧
        (∀ i, ∫ ω, smoothedBallG (d := 2) i (algStochAvg T x ω) ∂μ ≤ 2 * C_feas / Real.sqrt T) ∧
        (∫ ω, (Finset.univ.sup' hne fun i ↦ smoothedBallG (d := 2) i (algStochAvg T x ω)) ∂μ ≤
          2 * C_feas / Real.sqrt T) := by
  intro F e0 Ftilde D LF M sigma alpha R Vbar_sq Vbar eta0 eta epsQP μ ℱ V_M T₀ C_opt C_feas hne
  let : IsProbabilityMeasure μ := isProbabilityMeasure_coinProb T b
  have hF : AssumpF F R LF := ⟨by norm_num, monotone_smoothedBallGradG,
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      have hlip := (smoothedBall_assumpG (d := 2)).smooth 0 |>.lipschitz x y
      simpa only [dist_eq_norm, F, NNReal.coe_one] using hlip).continuous,
    fun z _ ↦ norm_smoothedBallGradG_le_one z⟩
  have hg := smoothedBall_assumpG (d := 2)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet (smoothedBallG (d := 2)) := by
    rw [feasibleSet_smoothedBallG]; exact Metric.mem_closedBall_self zero_le_one
  have hDR : D ≤ R := by dsimp only [D, R, alpha, M]; norm_num
  have he0_norm : ‖e0‖ = 1 := by
    nlinarith [norm_nonneg e0, show ‖e0‖ ^ 2 = 1 by
      dsimp only [e0]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num]
  obtain ⟨x, y, v, Fbar, hx0_eq, hrun, hmeas, hL2, hmean, hvar, horth⟩ :=
    exists_isAlgStochRun_coinAdd (F := F) (alpha := alpha) (R := R) hg hDR
      (by dsimp only [alpha, M, D]; norm_num) he0_norm hzero eta epsQP (fun _ ↦ le_rfl) T b
  have htilde_bd : ∀ t < T, ∀ j : Fin b, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ ω, ‖Ftilde t j z ω‖ ≤ M := fun t ht j z _ ω ↦ by
    dsimp only [Ftilde, coinAddOracle]
    have h1 := norm_add_le (F z) (coinSign T b t j ω • e0)
    have h2 : ‖coinSign T b t j ω • e0‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
      have : coinSign T b t j ω ^ 2 = 1 := coinSign_sq_eq_one ht j ω
      nlinarith [abs_nonneg (coinSign T b t j ω), sq_abs (coinSign T b t j ω)]
    have h3 : ‖F z‖ ≤ 1 := norm_smoothedBallGradG_le_one z
    linarith [show M = 1 + 1 by dsimp only [M]; norm_num]
  have hb_ge : 48 * sigma ^ 2 / Vbar_sq ≤ (b : ℝ) := by
    have hVbar_ge : 48 * sigma ^ 2 ≤ Vbar_sq := by
      dsimp only [Vbar_sq, sigma, LF, alpha, R, M, D]; norm_num
    exact (div_le_one (by dsimp only [Vbar_sq, LF, alpha, R, M, D]; norm_num)).mpr hVbar_ge |>.trans
      (by exact_mod_cast hb)
  have hrate := thm_stochastic_monotone (μ := μ) (ℱ := ℱ) (F := F) (Ftilde := Ftilde)
    (M := M) (LF := LF) (sigma := sigma) (c_eps := 0) (eta := eta) (epsQP := epsQP)
    (by dsimp only [M]; norm_num) hg hzero hF hb hb_ge htilde_bd (fun _ _ ↦ rfl) le_rfl
    (fun _ _ ↦ by dsimp only [epsQP]; positivity) hrun hmeas hL2 hmean hvar horth hT
  refine ⟨inferInstance, by dsimp only [sigma]; norm_num, x, y, v, Fbar, hx0_eq, hrun, hrate.1,
    hrate.2.1, ?_⟩
  have heq_hne : (⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin 1)).Nonempty) = hne := Subsingleton.elim _ _
  have h3 := hrate.2.2
  rwa [heq_hne] at h3

end CoinFlipWitness

end Papers.arxiv_2609_32981
end
