module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleNoise
public import Papers.arxiv_2602_06146.MSBEStationary

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Core Lyapunov, Inverse-Radial Lipschitz, and Finite-Lag Markov Mixing Lemmas

Foundational analytical and probabilistic estimates supporting the almost-sure ultimate
boundedness proofs in `Papers/arxiv_2602_06146/StochasticStability.lean` for `arXiv:2602.06146v1`
(Sections 2.3 and 2.5), under standard Lean axioms:

1. Bounded-increment logarithmic Lyapunov function $V(\theta) = \log(1 + \|\theta\|^2)$ and
   radial scale $r(\theta) = \sqrt{1 + \|\theta\|^2}$.
2. Normalized scalar drift $g$, conditional drift $h$, and stationary mean drift $\bar{h}$,
   with uniform bounds and inverse-radial Lipschitz estimates for both PBE and MSBE-SGD.
3. Uniform finite-lag Doeblin Markov mixing for `tamedJointMatrix` and conditional expectation
   comparison tools for `IsTamedQLearningProcess`.

## Main declarations

* `Papers.arxiv_2602_06146.logLyap`, `Papers.arxiv_2602_06146.radialScale`: logarithmic
  Lyapunov function and radial scale factor.
* `Papers.arxiv_2602_06146.abs_tamedMeanDriftScalar_le_and_lip`,
  `Papers.arxiv_2602_06146.abs_tamedAvgDriftScalar_le_and_lip`: uniform bounds and
  inverse-radial Lipschitz estimates for normalized PBE and MSBE-SGD drift scalars.
* `Papers.arxiv_2602_06146.doeblin_tamedJointMatrix_lag_bound`: uniform finite-lag Doeblin
  mixing bound for `tamedJointMatrix` independent of $\kappa$ and $\theta$.
* `Papers.arxiv_2602_06146.condExp_sum_indicator_next_pair`,
  `Papers.arxiv_2602_06146.abs_condExp_sub_le_of_ae_abs_le`: conditional expectation
  summation and $L^\infty$ stability tools for `IsTamedQLearningProcess`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

/-! ### 1. Logarithmic Lyapunov Function and Radial Scale Estimates -/

section LogLyapunov

variable {d : ℕ}

/-- Bounded-increment logarithmic Lyapunov function $V(\theta) = \log(1 + \|\theta\|^2)$. -/
noncomputable def logLyap (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + ‖θ‖ ^ 2)

/-- Definitional formula for `logLyap`. -/
lemma logLyap_def (θ : EuclideanSpace ℝ (Fin d)) :
    logLyap θ = Real.log (1 + ‖θ‖ ^ 2) := by rfl

/-- Evaluation formula for `logLyap`. -/
@[simp]
lemma logLyap_apply (θ : EuclideanSpace ℝ (Fin d)) :
    logLyap θ = Real.log (1 + ‖θ‖ ^ 2) := by rfl

/-- Radial scale factor $r(\theta) = \sqrt{1 + \|\theta\|^2}$. -/
noncomputable def radialScale (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖θ‖ ^ 2)

/-- Definitional formula for `radialScale`. -/
lemma radialScale_def (θ : EuclideanSpace ℝ (Fin d)) :
    radialScale θ = Real.sqrt (1 + ‖θ‖ ^ 2) := by rfl

/-- Evaluation formula for `radialScale`. -/
@[simp]
lemma radialScale_apply (θ : EuclideanSpace ℝ (Fin d)) :
    radialScale θ = Real.sqrt (1 + ‖θ‖ ^ 2) := by rfl

lemma one_le_radialScale (θ : EuclideanSpace ℝ (Fin d)) : 1 ≤ radialScale θ := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ radialScale θ := by
      rw [radialScale_apply]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖θ‖])

lemma radialScale_pos (θ : EuclideanSpace ℝ (Fin d)) : 0 < radialScale θ :=
  lt_of_lt_of_le zero_lt_one (one_le_radialScale θ)

lemma radialScale_sq (θ : EuclideanSpace ℝ (Fin d)) :
    radialScale θ ^ 2 = 1 + ‖θ‖ ^ 2 := by
  rw [radialScale_apply]; exact Real.sq_sqrt (by positivity)

lemma norm_le_radialScale (θ : EuclideanSpace ℝ (Fin d)) : ‖θ‖ ≤ radialScale θ := by
  calc ‖θ‖ = Real.sqrt (‖θ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg θ)).symm
    _ ≤ radialScale θ := by
      rw [radialScale_apply]; exact Real.sqrt_le_sqrt (by linarith)

lemma radialScale_le_one_add_norm (θ : EuclideanSpace ℝ (Fin d)) :
    radialScale θ ≤ 1 + ‖θ‖ := by
  rw [radialScale_apply, ← Real.sqrt_sq (by positivity : 0 ≤ 1 + ‖θ‖)]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg θ])

private lemma abs_radialScale_sub_le (u v : EuclideanSpace ℝ (Fin d)) :
    |radialScale u - radialScale v| ≤ ‖u - v‖ := by
  set a := radialScale u; set b := radialScale v
  have hab : 0 < a + b := by linarith [one_le_radialScale u, one_le_radialScale v]
  have hnorm_sum : ‖u‖ + ‖v‖ ≤ a + b :=
    add_le_add (norm_le_radialScale u) (norm_le_radialScale v)
  have hsq : |a - b| * (a + b) = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
    rw [← abs_of_pos hab, ← abs_mul,
      ← abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)), ← abs_mul]
    congr 1
    nlinarith [radialScale_sq u, radialScale_sq v]
  have hle : |a - b| * (a + b) ≤ ‖u - v‖ * (a + b) := by
    rw [hsq]
    exact mul_le_mul (abs_norm_sub_norm_le u v) hnorm_sum
      (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _)
  exact le_of_mul_le_mul_right hle hab

private lemma abs_inv_radialScale_sub_le (u v : EuclideanSpace ℝ (Fin d)) :
    |(radialScale u)⁻¹ - (radialScale v)⁻¹| ≤ ‖u - v‖ / radialScale u := by
  have hu := radialScale_pos u; have hv := one_le_radialScale v
  have hv_pos := lt_of_lt_of_le zero_lt_one hv
  rw [inv_sub_inv hu.ne' hv_pos.ne', abs_div, abs_of_pos (mul_pos hu hv_pos), abs_sub_comm]
  calc |radialScale u - radialScale v| / (radialScale u * radialScale v)
      ≤ ‖u - v‖ / (radialScale u * 1) :=
        div_le_div₀ (norm_nonneg _) (abs_radialScale_sub_le u v) (mul_pos hu zero_lt_one)
          (mul_le_mul_of_nonneg_left hv hu.le)
    _ = ‖u - v‖ / radialScale u := by ring

lemma norm_radialDir_sub_le (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(radialScale u)⁻¹ • u - (radialScale v)⁻¹ • v‖ ≤ 2 * ‖u - v‖ / radialScale u := by
  have hsplit : (radialScale u)⁻¹ • u - (radialScale v)⁻¹ • v =
      (radialScale u)⁻¹ • (u - v) + ((radialScale u)⁻¹ - (radialScale v)⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖(radialScale u)⁻¹ • (u - v)‖ = ‖u - v‖ / radialScale u := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (radialScale_pos u)),
      inv_mul_eq_div]
  have h2 : ‖((radialScale u)⁻¹ - (radialScale v)⁻¹) • v‖ ≤ ‖u - v‖ / radialScale u := by
    have hv := radialScale_pos v; have hu := radialScale_pos u
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hu.ne' hv.ne', abs_div,
      abs_of_pos (mul_pos hu hv), abs_sub_comm]
    calc |radialScale u - radialScale v| / (radialScale u * radialScale v) * ‖v‖
        = (|radialScale u - radialScale v| / radialScale u) * (‖v‖ / radialScale v) := by ring
      _ ≤ (‖u - v‖ / radialScale u) * 1 := mul_le_mul
          (div_le_div_of_nonneg_right (abs_radialScale_sub_le u v) hu.le)
          ((div_le_one hv).mpr (norm_le_radialScale v)) (by positivity) (by positivity)
      _ = ‖u - v‖ / radialScale u := mul_one _
  calc ‖(radialScale u)⁻¹ • u - (radialScale v)⁻¹ • v‖
      ≤ ‖(radialScale u)⁻¹ • (u - v)‖ + ‖((radialScale u)⁻¹ - (radialScale v)⁻¹) • v‖ :=
        hsplit ▸ norm_add_le _ _
    _ ≤ ‖u - v‖ / radialScale u + ‖u - v‖ / radialScale u := add_le_add h1.le h2
    _ = 2 * ‖u - v‖ / radialScale u := by ring

lemma logLyap_add_sub_le (u v : EuclideanSpace ℝ (Fin d)) :
    logLyap (u + v) - logLyap u ≤ (2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) / (1 + ‖u‖ ^ 2) := by
  have hu : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have huv : 0 < 1 + ‖u + v‖ ^ 2 := by positivity
  rw [logLyap_apply, logLyap_apply, ← Real.log_div huv.ne' hu.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos huv hu)).trans_eq ?_
  rw [norm_add_sq_real u v]; field_simp [hu.ne']; ring

lemma logLyap_add_sub_le_two_div (u v : EuclideanSpace ℝ (Fin d)) :
    logLyap (u + v) - logLyap u ≤ 2 * ‖v‖ / radialScale u := by
  have hu : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have huv : 0 < 1 + ‖u + v‖ ^ 2 := by positivity
  have hr := radialScale_pos u
  have h1 : (1 + ‖u + v‖ ^ 2) / (1 + ‖u‖ ^ 2) ≤ (1 + ‖v‖ / radialScale u) ^ 2 := by
    have hnum : 1 + ‖u + v‖ ^ 2 ≤ (radialScale u + ‖v‖) ^ 2 := by
      have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v])
          (norm_add_le u v)
      nlinarith [radialScale_sq u, norm_le_radialScale u, norm_nonneg v]
    have hr2 : (1 + ‖v‖ / radialScale u) ^ 2 = (radialScale u + ‖v‖) ^ 2 / (1 + ‖u‖ ^ 2) := by
      rw [← radialScale_sq u]; field_simp [hr.ne']
    rw [hr2]; exact div_le_div_of_nonneg_right hnum hu.le
  rw [logLyap_apply, logLyap_apply, ← Real.log_div huv.ne' hu.ne']
  calc Real.log ((1 + ‖u + v‖ ^ 2) / (1 + ‖u‖ ^ 2))
      ≤ Real.log ((1 + ‖v‖ / radialScale u) ^ 2) := Real.log_le_log (div_pos huv hu) h1
    _ = 2 * Real.log (1 + ‖v‖ / radialScale u) := by
        rw [Real.log_pow]; norm_num
    _ ≤ 2 * (1 + ‖v‖ / radialScale u - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) zero_le_two
    _ = 2 * ‖v‖ / radialScale u := by ring

end LogLyapunov

/-! ### 2. Normalized Drift Scalars and Inverse-Radial Lipschitz Bounds -/

section NormalizedDrift

variable {S A : Type*} {d : ℕ}

/-- Normalized sample-path scalar drift $g(\theta, x, u, x')$. -/
noncomputable def tamedDriftScalar [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) : ℝ :=
  ⟪θ, tdError c γ ψ θ x u x' • elig θ x u⟫_ℝ / (1 + ‖θ‖ ^ 2)

/-- Definitional formula for `tamedDriftScalar`. -/
lemma tamedDriftScalar_def [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    tamedDriftScalar c γ ψ elig θ x u x' =
      ⟪θ, tdError c γ ψ θ x u x' • elig θ x u⟫_ℝ / (1 + ‖θ‖ ^ 2) := by rfl

/-- Evaluation formula for `tamedDriftScalar`. -/
@[simp]
lemma tamedDriftScalar_apply [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    tamedDriftScalar c γ ψ elig θ x u x' =
      ⟪θ, tdError c γ ψ θ x u x' • elig θ x u⟫_ℝ / (1 + ‖θ‖ ^ 2) := by rfl

/-- Normalized conditional scalar drift $h(\theta, z)$. -/
noncomputable def tamedMeanDriftScalar [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) : ℝ :=
  (bellmanResidual P c γ ψ θ z.1 z.2 * ⟪θ, elig θ z.1 z.2⟫_ℝ) / (1 + ‖θ‖ ^ 2)

/-- Definitional formula for `tamedMeanDriftScalar`. -/
lemma tamedMeanDriftScalar_def [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) :
    tamedMeanDriftScalar P c γ ψ elig θ z =
      (bellmanResidual P c γ ψ θ z.1 z.2 * ⟪θ, elig θ z.1 z.2⟫_ℝ) / (1 + ‖θ‖ ^ 2) := by rfl

/-- Evaluation formula for `tamedMeanDriftScalar`. -/
@[simp]
lemma tamedMeanDriftScalar_apply [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) :
    tamedMeanDriftScalar P c γ ψ elig θ z =
      (bellmanResidual P c γ ψ θ z.1 z.2 * ⟪θ, elig θ z.1 z.2⟫_ℝ) / (1 + ‖θ‖ ^ 2) := by rfl

/-- Stationary mean normalized scalar drift $\bar{h}(\theta)$. -/
noncomputable def tamedAvgDriftScalar [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * tamedMeanDriftScalar P c γ ψ elig θ z

/-- Definitional formula for `tamedAvgDriftScalar`. -/
lemma tamedAvgDriftScalar_def [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    tamedAvgDriftScalar P c γ ψ ν ε κ elig θ =
      ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
        tamedMeanDriftScalar P c γ ψ elig θ z := by rfl

/-- Evaluation formula for `tamedAvgDriftScalar`. -/
@[simp]
lemma tamedAvgDriftScalar_apply [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    tamedAvgDriftScalar P c γ ψ ν ε κ elig θ =
      ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z *
        tamedMeanDriftScalar P c γ ψ elig θ z := by rfl

lemma sum_tamedDriftScalar_eq [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    ∑ x' : S, P x u x' * tamedDriftScalar c γ ψ elig θ x u x' =
      tamedMeanDriftScalar P c γ ψ elig θ (x, u) := by
  simp only [tamedDriftScalar_apply, real_inner_smul_right, tamedMeanDriftScalar_apply]
  calc ∑ x' : S, P x u x' * (tdError c γ ψ θ x u x' * ⟪θ, elig θ x u⟫_ℝ / (1 + ‖θ‖ ^ 2))
      = ∑ x' : S, (P x u x' * tdError c γ ψ θ x u x') *
          (⟪θ, elig θ x u⟫_ℝ / (1 + ‖θ‖ ^ 2)) :=
        Finset.sum_congr rfl fun x' _ ↦ by ring
    _ = (∑ x' : S, P x u x' * tdError c γ ψ θ x u x') *
          (⟪θ, elig θ x u⟫_ℝ / (1 + ‖θ‖ ^ 2)) := (Finset.sum_mul ..).symm
    _ = (bellmanResidual P c γ ψ θ x u * ⟪θ, elig θ x u⟫_ℝ) / (1 + ‖θ‖ ^ 2) := by
        rw [sum_tdError_eq_bellmanResidual hP]; ring

private lemma abs_linearQ_le_sup [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    |linearQ ψ θ x u| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖) * ‖θ‖ := by
  rw [linearQ_def]
  calc |⟪θ, ψ (x, u)⟫_ℝ| ≤ ‖θ‖ * ‖ψ (x, u)‖ := abs_real_inner_le_norm _ _
    _ = ‖ψ (x, u)‖ * ‖θ‖ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))) (norm_nonneg θ)

private lemma abs_minQ_le_sup [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (x : S) :
    |minQ ψ θ x| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖) * ‖θ‖ := by
  have h1 := abs_minQ_sub_minQ_le ψ θ 0 x
  rw [minQ_zero, sub_zero, sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg θ))
  exact Finset.sup'_le _ _ fun u _ ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))

private lemma abs_tdError_le [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    |tdError c γ ψ θ x u x'| ≤
      ((Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|) +
        (|γ| + 1) * (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖)) *
        radialScale θ := by
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u)))
  have hc_le : |c x u| ≤ C_max * radialScale θ :=
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u))).trans
      (le_mul_of_one_le_right hC (one_le_radialScale θ))
  have hm_le : |γ * minQ ψ θ x'| ≤ |γ| * Mψ * radialScale θ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((abs_minQ_le_sup ψ θ x').trans
      (mul_le_mul_of_nonneg_left (norm_le_radialScale θ) hMψ)) (abs_nonneg γ)).trans_eq
        (by ring)
  have hl_le : |linearQ ψ θ x u| ≤ Mψ * radialScale θ :=
    (abs_linearQ_le_sup ψ θ x u).trans (mul_le_mul_of_nonneg_left (norm_le_radialScale θ) hMψ)
  change |c x u + γ * minQ ψ θ x' - linearQ ψ θ x u| ≤ _
  calc |c x u + γ * minQ ψ θ x' - linearQ ψ θ x u|
      ≤ |c x u + γ * minQ ψ θ x'| + |linearQ ψ θ x u| := abs_sub _ _
    _ ≤ (|c x u| + |γ * minQ ψ θ x'|) + |linearQ ψ θ x u| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C_max * radialScale θ + |γ| * Mψ * radialScale θ + Mψ * radialScale θ := by linarith
    _ = (C_max + (|γ| + 1) * Mψ) * radialScale θ := by ring

lemma norm_qLearningStep_sub_le [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_e : ℝ} (hMe : ∀ θ x u, ‖elig θ x u‖ ≤ M_e) {α : ℝ} (hα : 0 ≤ α)
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    ‖qLearningStep c γ ψ elig α θ x u x' - θ‖ ≤
      (((Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|) +
        (|γ| + 1) * (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖)) * M_e) *
        α * radialScale θ := by
  rw [show qLearningStep c γ ψ elig α θ x u x' =
      θ + α • (tdError c γ ψ θ x u x' • elig θ x u) from rfl,
    add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hα]
  have hMψ : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖ :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
  have hC : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2| :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u)))
  have htd_nn : 0 ≤ (Finset.univ.sup' Finset.univ_nonempty (fun z : S × A ↦ |c z.1 z.2|) +
      (|γ| + 1) * Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖) *
      radialScale θ :=
    mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ)) (radialScale_pos θ).le
  calc α * (|tdError c γ ψ θ x u x'| * ‖elig θ x u‖)
      ≤ α * (((_ + _) * radialScale θ) * M_e) := mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_tdError_le c γ ψ θ x u x') (hMe θ x u) (norm_nonneg _) htd_nn) hα
    _ = _ := by ring

lemma abs_tamedDriftScalar_le [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_e : ℝ} (hMe : ∀ θ x u, ‖elig θ x u‖ ≤ M_e)
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    |tamedDriftScalar c γ ψ elig θ x u x'| ≤
      ((Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|) +
        (|γ| + 1) * (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖)) * M_e := by
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u)))
  have hr : 0 < radialScale θ := radialScale_pos θ
  rw [tamedDriftScalar_apply, real_inner_smul_right, abs_div,
    abs_of_pos (by positivity : 0 < 1 + ‖θ‖ ^ 2), abs_mul]
  calc (|tdError c γ ψ θ x u x'| * |⟪θ, elig θ x u⟫_ℝ|) / (1 + ‖θ‖ ^ 2)
      ≤ (((C_max + (|γ| + 1) * Mψ) * radialScale θ) * (‖θ‖ * M_e)) / (1 + ‖θ‖ ^ 2) := by
        refine div_le_div_of_nonneg_right (mul_le_mul (abs_tdError_le c γ ψ θ x u x') ?_
          (abs_nonneg _) (mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ)) hr.le))
          (by positivity)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hMe θ x u) (norm_nonneg θ))
    _ ≤ (((C_max + (|γ| + 1) * Mψ) * radialScale θ) * (radialScale θ * M_e)) /
          (1 + ‖θ‖ ^ 2) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_le_radialScale θ)
            (le_trans (norm_nonneg _) (hMe θ x u)))
          (mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ)) hr.le)) (by positivity)
    _ = (C_max + (|γ| + 1) * Mψ) * M_e := by
        have hsq : radialScale θ * radialScale θ = 1 + ‖θ‖ ^ 2 := by
          rw [← sq, radialScale_sq]
        rw [show ((C_max + (|γ| + 1) * Mψ) * radialScale θ) * (radialScale θ * M_e) =
          (C_max + (|γ| + 1) * Mψ) * M_e * (radialScale θ * radialScale θ) by ring, hsq]
        field_simp [(by positivity : 1 + ‖θ‖ ^ 2 ≠ 0)]

private lemma bellmanResidual_div_radialScale_eq [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    bellmanResidual P c γ ψ θ x u / radialScale θ =
      -linearQ ψ ((radialScale θ)⁻¹ • θ) x u + (radialScale θ)⁻¹ * c x u +
        γ * ∑ x' : S, P x u x' * minQ ψ ((radialScale θ)⁻¹ • θ) x' := by
  have hr : 0 ≤ (radialScale θ)⁻¹ := inv_nonneg.mpr (radialScale_pos θ).le
  rw [bellmanResidual_def, div_eq_mul_inv]
  calc (-linearQ ψ θ x u + c x u + γ * ∑ x' : S, P x u x' * minQ ψ θ x') * (radialScale θ)⁻¹
      = -(radialScale θ)⁻¹ * linearQ ψ θ x u + (radialScale θ)⁻¹ * c x u +
          γ * ∑ x' : S, P x u x' * ((radialScale θ)⁻¹ * minQ ψ θ x') := by
        rw [add_mul, add_mul, mul_assoc γ, Finset.sum_mul]
        congr 1; · ring
        · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ by ring
    _ = -linearQ ψ ((radialScale θ)⁻¹ • θ) x u + (radialScale θ)⁻¹ * c x u +
          γ * ∑ x' : S, P x u x' * minQ ψ ((radialScale θ)⁻¹ • θ) x' := by
        simp_rw [linearQ_smul, minQ_smul_of_nonneg ψ hr θ]; ring

private lemma abs_bellmanResidual_div_radialScale_le_and_lip [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
    let Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
    let C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
    |bellmanResidual P c γ ψ θ₁ x u / radialScale θ₁| ≤ C_max + (|γ| + 1) * Mψ ∧
    |bellmanResidual P c γ ψ θ₁ x u / radialScale θ₁ -
        bellmanResidual P c γ ψ θ₂ x u / radialScale θ₂| ≤
      (C_max + 2 * (|γ| + 1) * Mψ) * ‖θ₁ - θ₂‖ / radialScale θ₁ := by
  intro Mψ C_max
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u)))
  let dir (θ : EuclideanSpace ℝ (Fin d)) := (radialScale θ)⁻¹ • θ
  have hdir_norm (θ : EuclideanSpace ℝ (Fin d)) : ‖dir θ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (radialScale_pos θ)),
      inv_mul_eq_div, div_le_one (radialScale_pos θ)]
    exact norm_le_radialScale θ
  refine ⟨?_, ?_⟩
  · rw [bellmanResidual_div_radialScale_eq]
    have h1 : |-linearQ ψ (dir θ₁) x u| ≤ Mψ := by
      rw [abs_neg]; exact (abs_linearQ_le_sup ψ (dir θ₁) x u).trans
        (mul_le_of_le_one_right hMψ (hdir_norm θ₁))
    have h2 : |(radialScale θ₁)⁻¹ * c x u| ≤ C_max := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (radialScale_pos θ₁))]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (inv_le_one_of_one_le₀ (one_le_radialScale θ₁))).trans
        (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u)))
    have h3 : |γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x'| ≤ |γ| * Mψ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_sum_prob_mul_le (hP.nonneg x u)
        (hP.sum_eq_one x u) _ fun x' ↦ (abs_minQ_le_sup ψ (dir θ₁) x').trans
          (mul_le_of_le_one_right hMψ (hdir_norm θ₁))) (abs_nonneg γ)
    calc |-linearQ ψ (dir θ₁) x u + (radialScale θ₁)⁻¹ * c x u +
            γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x'|
        ≤ |-linearQ ψ (dir θ₁) x u + (radialScale θ₁)⁻¹ * c x u| +
            |γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x'| := abs_add_le _ _
      _ ≤ (|-linearQ ψ (dir θ₁) x u| + |(radialScale θ₁)⁻¹ * c x u|) +
            |γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x'| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ Mψ + C_max + |γ| * Mψ := by linarith
      _ = C_max + (|γ| + 1) * Mψ := by ring
  · rw [bellmanResidual_div_radialScale_eq, bellmanResidual_div_radialScale_eq]
    set q := ‖θ₁ - θ₂‖ / radialScale θ₁
    have hq : 0 ≤ q := div_nonneg (norm_nonneg _) (radialScale_pos θ₁).le
    have hdir_diff : ‖dir θ₁ - dir θ₂‖ ≤ 2 * q := by
      simpa [dir, q, mul_div_assoc] using norm_radialDir_sub_le θ₁ θ₂
    have hinv_diff : |(radialScale θ₁)⁻¹ - (radialScale θ₂)⁻¹| ≤ q :=
      abs_inv_radialScale_sub_le θ₁ θ₂
    have h1 : |-linearQ ψ (dir θ₁) x u - -linearQ ψ (dir θ₂) x u| ≤ 2 * Mψ * q := by
      rw [neg_sub_neg, abs_sub_comm, linearQ_def, linearQ_def, ← inner_sub_left]
      calc |⟪dir θ₁ - dir θ₂, ψ (x, u)⟫_ℝ| ≤ ‖dir θ₁ - dir θ₂‖ * ‖ψ (x, u)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (2 * q) * Mψ := mul_le_mul hdir_diff
            (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))) (norm_nonneg _)
            (mul_nonneg zero_le_two hq)
        _ = 2 * Mψ * q := by ring
    have h2 : |(radialScale θ₁)⁻¹ * c x u - (radialScale θ₂)⁻¹ * c x u| ≤ C_max * q := by
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul hinv_diff
        (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u))) (abs_nonneg _) hq
        ).trans_eq (mul_comm _ _)
    have h3 : |γ * (∑ x' : S, P x u x' * minQ ψ (dir θ₁) x') -
          γ * (∑ x' : S, P x u x' * minQ ψ (dir θ₂) x')| ≤ 2 * |γ| * Mψ * q := by
      rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
      have hsub (x' : S) : P x u x' * minQ ψ (dir θ₁) x' - P x u x' * minQ ψ (dir θ₂) x' =
          P x u x' * (minQ ψ (dir θ₁) x' - minQ ψ (dir θ₂) x') := by ring
      simp_rw [hsub]
      refine (mul_le_mul_of_nonneg_left (abs_sum_prob_mul_le (hP.nonneg x u)
        (hP.sum_eq_one x u) _ fun x' ↦ (abs_minQ_sub_minQ_le ψ (dir θ₁) (dir θ₂) x').trans
          (mul_le_mul (Finset.sup'_le _ _ fun u' _ ↦
            Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x', u'))) hdir_diff
              (norm_nonneg _) hMψ)) (abs_nonneg γ)).trans_eq (by ring)
    have hsplit : (-linearQ ψ (dir θ₁) x u + (radialScale θ₁)⁻¹ * c x u +
          γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x') -
        (-linearQ ψ (dir θ₂) x u + (radialScale θ₂)⁻¹ * c x u +
          γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₂) x') =
        (-linearQ ψ (dir θ₁) x u - -linearQ ψ (dir θ₂) x u) +
        ((radialScale θ₁)⁻¹ * c x u - (radialScale θ₂)⁻¹ * c x u) +
        (γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x' -
          γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₂) x') := by ring
    rw [hsplit]
    calc |(-linearQ ψ (dir θ₁) x u - -linearQ ψ (dir θ₂) x u) +
            ((radialScale θ₁)⁻¹ * c x u - (radialScale θ₂)⁻¹ * c x u) +
            (γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x' -
              γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₂) x')|
        ≤ |(-linearQ ψ (dir θ₁) x u - -linearQ ψ (dir θ₂) x u) +
              ((radialScale θ₁)⁻¹ * c x u - (radialScale θ₂)⁻¹ * c x u)| +
            |γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x' -
              γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₂) x'| := abs_add_le _ _
      _ ≤ (|-linearQ ψ (dir θ₁) x u - -linearQ ψ (dir θ₂) x u| +
              |(radialScale θ₁)⁻¹ * c x u - (radialScale θ₂)⁻¹ * c x u|) +
            |γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₁) x' -
              γ * ∑ x' : S, P x u x' * minQ ψ (dir θ₂) x'| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2 * Mψ * q + C_max * q + 2 * |γ| * Mψ * q := by linarith
      _ = (C_max + 2 * (|γ| + 1) * Mψ) * ‖θ₁ - θ₂‖ / radialScale θ₁ := by
          simp only [q]; ring

lemma abs_tamedMeanDriftScalar_le_and_lip [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_in L_in : ℝ} (hMin : 0 ≤ M_in) (hLin : 0 ≤ L_in)
    (h_bd : ∀ θ x u, |⟪θ, elig θ x u⟫_ℝ / radialScale θ| ≤ M_in)
    (h_lip : ∀ θ₁ θ₂ x u,
      |⟪θ₁, elig θ₁ x u⟫_ℝ / radialScale θ₁ - ⟪θ₂, elig θ₂ x u⟫_ℝ / radialScale θ₂| ≤
        L_in * ‖θ₁ - θ₂‖ / radialScale θ₁) :
    ∃ M_h ≥ (0 : ℝ), ∃ L_h ≥ (0 : ℝ),
      (∀ θ z, |tamedMeanDriftScalar P c γ ψ elig θ z| ≤ M_h) ∧
      (∀ θ₁ θ₂ z,
        |tamedMeanDriftScalar P c γ ψ elig θ₁ z - tamedMeanDriftScalar P c γ ψ elig θ₂ z| ≤
          L_h * ‖θ₁ - θ₂‖ / radialScale θ₁) := by
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (Classical.arbitrary (S × A))))
  set C_td := C_max + (|γ| + 1) * Mψ
  set L_b := C_max + 2 * (|γ| + 1) * Mψ
  have hCtd : 0 ≤ C_td := add_nonneg hC (mul_nonneg (by positivity) hMψ)
  have hLb : 0 ≤ L_b := add_nonneg hC (mul_nonneg (by positivity) hMψ)
  refine ⟨C_td * M_in, mul_nonneg hCtd hMin, C_td * L_in + L_b * M_in,
    add_nonneg (mul_nonneg hCtd hLin) (mul_nonneg hLb hMin), fun θ z ↦ ?_, fun θ₁ θ₂ z ↦ ?_⟩
  · have hfac : tamedMeanDriftScalar P c γ ψ elig θ z =
        (bellmanResidual P c γ ψ θ z.1 z.2 / radialScale θ) *
          (⟪θ, elig θ z.1 z.2⟫_ℝ / radialScale θ) := by
      rw [tamedMeanDriftScalar_apply, div_mul_div_comm, ← sq, radialScale_sq]
    rw [hfac, abs_mul]
    exact mul_le_mul (abs_bellmanResidual_div_radialScale_le_and_lip hP c γ ψ θ θ z.1 z.2).1
      (h_bd θ z.1 z.2) (abs_nonneg _) hCtd
  · have hfac (θ : EuclideanSpace ℝ (Fin d)) : tamedMeanDriftScalar P c γ ψ elig θ z =
        (bellmanResidual P c γ ψ θ z.1 z.2 / radialScale θ) *
          (⟪θ, elig θ z.1 z.2⟫_ℝ / radialScale θ) := by
      rw [tamedMeanDriftScalar_apply, div_mul_div_comm, ← sq, radialScale_sq]
    rw [hfac θ₁, hfac θ₂]
    set b₁ := bellmanResidual P c γ ψ θ₁ z.1 z.2 / radialScale θ₁
    set b₂ := bellmanResidual P c γ ψ θ₂ z.1 z.2 / radialScale θ₂
    set e₁ := ⟪θ₁, elig θ₁ z.1 z.2⟫_ℝ / radialScale θ₁
    set e₂ := ⟪θ₂, elig θ₂ z.1 z.2⟫_ℝ / radialScale θ₂
    have hsplit : b₁ * e₁ - b₂ * e₂ = (b₁ - b₂) * e₁ + b₂ * (e₁ - e₂) := by ring
    have hbl := abs_bellmanResidual_div_radialScale_le_and_lip hP c γ ψ θ₁ θ₂ z.1 z.2
    have hb2 := (abs_bellmanResidual_div_radialScale_le_and_lip hP c γ ψ θ₂ θ₁ z.1 z.2).1
    rw [hsplit]
    calc |(b₁ - b₂) * e₁ + b₂ * (e₁ - e₂)|
        ≤ |(b₁ - b₂) * e₁| + |b₂ * (e₁ - e₂)| := abs_add_le _ _
      _ = |b₁ - b₂| * |e₁| + |b₂| * |e₁ - e₂| := by rw [abs_mul, abs_mul]
      _ ≤ (L_b * ‖θ₁ - θ₂‖ / radialScale θ₁) * M_in +
            C_td * (L_in * ‖θ₁ - θ₂‖ / radialScale θ₁) :=
          add_le_add (mul_le_mul hbl.2 (h_bd θ₁ z.1 z.2) (abs_nonneg _)
              (div_nonneg (mul_nonneg hLb (norm_nonneg _)) (radialScale_pos θ₁).le))
            (mul_le_mul hb2 (h_lip θ₁ θ₂ z.1 z.2) (abs_nonneg _) hCtd)
      _ = (C_td * L_in + L_b * M_in) * ‖θ₁ - θ₂‖ / radialScale θ₁ := by ring

lemma pbe_inner_elig_props [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) :
    let Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
    (∀ x u, ‖ψ (x, u)‖ ≤ Mψ) ∧
    (∀ x u, Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, ψ (x, u)⟫_ℝ) ∧
    (∀ θ x u, |⟪θ, ψ (x, u)⟫_ℝ / radialScale θ| ≤ Mψ) ∧
    (∀ θ₁ θ₂ x u,
      |⟪θ₁, ψ (x, u)⟫_ℝ / radialScale θ₁ - ⟪θ₂, ψ (x, u)⟫_ℝ / radialScale θ₂| ≤
        (2 * Mψ) * ‖θ₁ - θ₂‖ / radialScale θ₁) := by
  intro Mψ
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  refine ⟨fun x u ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)),
    fun x u ↦ continuous_id.inner continuous_const, fun θ x u ↦ ?_, fun θ₁ θ₂ x u ↦ ?_⟩
  · rw [abs_div, abs_of_pos (radialScale_pos θ)]
    calc |⟪θ, ψ (x, u)⟫_ℝ| / radialScale θ
        ≤ (‖θ‖ * ‖ψ (x, u)‖) / radialScale θ :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (radialScale_pos θ).le
      _ = (‖θ‖ / radialScale θ) * ‖ψ (x, u)‖ := by ring
      _ ≤ 1 * Mψ := mul_le_mul ((div_le_one (radialScale_pos θ)).mpr (norm_le_radialScale θ))
          (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))) (norm_nonneg _) zero_le_one
      _ = Mψ := one_mul _
  · have heq (θ : EuclideanSpace ℝ (Fin d)) :
        ⟪θ, ψ (x, u)⟫_ℝ / radialScale θ = ⟪(radialScale θ)⁻¹ • θ, ψ (x, u)⟫_ℝ := by
      rw [real_inner_smul_left, inv_mul_eq_div]
    rw [heq θ₁, heq θ₂, ← inner_sub_left]
    calc |⟪(radialScale θ₁)⁻¹ • θ₁ - (radialScale θ₂)⁻¹ • θ₂, ψ (x, u)⟫_ℝ|
        ≤ ‖(radialScale θ₁)⁻¹ • θ₁ - (radialScale θ₂)⁻¹ • θ₂‖ * ‖ψ (x, u)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * ‖θ₁ - θ₂‖ / radialScale θ₁) * Mψ :=
          mul_le_mul (norm_radialDir_sub_le θ₁ θ₂)
            (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))) (norm_nonneg _)
            (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (radialScale_pos θ₁).le)
      _ = (2 * Mψ) * ‖θ₁ - θ₂‖ / radialScale θ₁ := by ring

lemma msbe_inner_elig_props [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (φRule : EuclideanSpace ℝ (Fin d) → S → A) (hφ : ∀ θ, IsGreedyPolicy ψ θ (φRule θ)) :
    let Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
    (∀ θ x u, ‖msbeElig P γ ψ (φRule θ) x u‖ ≤ (1 + |γ|) * Mψ) ∧
    (∀ x u, Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
      ⟪θ, msbeElig P γ ψ (φRule θ) x u⟫_ℝ) ∧
    (∀ θ x u, |⟪θ, msbeElig P γ ψ (φRule θ) x u⟫_ℝ / radialScale θ| ≤ (1 + |γ|) * Mψ) ∧
    (∀ θ₁ θ₂ x u,
      |⟪θ₁, msbeElig P γ ψ (φRule θ₁) x u⟫_ℝ / radialScale θ₁ -
          ⟪θ₂, msbeElig P γ ψ (φRule θ₂) x u⟫_ℝ / radialScale θ₂| ≤
        (2 * (1 + |γ|) * Mψ) * ‖θ₁ - θ₂‖ / radialScale θ₁) := by
  intro Mψ
  have hid (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) :
      ⟪θ, msbeElig P γ ψ (φRule θ) x u⟫_ℝ = -bellmanResidual P (fun _ _ ↦ 0) γ ψ θ x u := by
    rw [inner_msbeElig_of_isGreedyPolicy P γ ψ (hφ θ) x u, bellmanResidual_def]; ring
  have hzero_sup : (Finset.univ.sup' Finset.univ_nonempty fun _ : S × A ↦ |(0 : ℝ)|) = 0 := by
    simp
  refine ⟨fun θ x u ↦ ?_, fun x u ↦ ?_, fun θ x u ↦ ?_, fun θ₁ θ₂ x u ↦ ?_⟩
  · rw [msbeElig_def]
    have hsum_norm : ‖∑ x' : S, P x u x' • ψ (x', φRule θ x')‖ ≤ Mψ := by
      calc ‖∑ x' : S, P x u x' • ψ (x', φRule θ x')‖
          ≤ ∑ x' : S, ‖P x u x' • ψ (x', φRule θ x')‖ := norm_sum_le _ _
        _ = ∑ x' : S, P x u x' * ‖ψ (x', φRule θ x')‖ := Finset.sum_congr rfl fun x' _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.nonneg x u x')]
        _ ≤ ∑ x' : S, P x u x' * Mψ := Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x', φRule θ x')))
            (hP.nonneg x u x')
        _ = Mψ := by rw [← Finset.sum_mul, hP.sum_eq_one x u, one_mul]
    calc ‖ψ (x, u) - γ • ∑ x' : S, P x u x' • ψ (x', φRule θ x')‖
        ≤ ‖ψ (x, u)‖ + ‖γ • ∑ x' : S, P x u x' • ψ (x', φRule θ x')‖ := norm_sub_le _ _
      _ = ‖ψ (x, u)‖ + |γ| * ‖∑ x' : S, P x u x' • ψ (x', φRule θ x')‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Mψ + |γ| * Mψ := add_le_add
          (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
          (mul_le_mul_of_nonneg_left hsum_norm (abs_nonneg γ))
      _ = (1 + |γ|) * Mψ := by ring
  · simp_rw [fun θ ↦ inner_msbeElig_of_isGreedyPolicy P γ ψ (hφ θ) x u]
    exact (continuous_id.inner continuous_const).sub
      (continuous_const.mul (continuous_finsetSum _ fun x' _ ↦
        continuous_const.mul (continuous_minQ ψ x')))
  · rw [hid, neg_div, abs_neg]
    have hbd := (abs_bellmanResidual_div_radialScale_le_and_lip hP (fun _ _ ↦ 0) γ ψ θ θ x u).1
    simp only [hzero_sup, zero_add] at hbd
    exact hbd.trans_eq (by ring)
  · rw [hid θ₁, hid θ₂, neg_div, neg_div, neg_sub_neg, abs_sub_comm]
    have hlip := (abs_bellmanResidual_div_radialScale_le_and_lip hP (fun _ _ ↦ 0) γ ψ θ₁ θ₂ x u).2
    simp only [hzero_sup, zero_add] at hlip
    exact hlip.trans_eq (by ring)

lemma abs_tamedAvgDriftScalar_le_and_lip [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_in L_in : ℝ} (hMin : 0 ≤ M_in) (hLin : 0 ≤ L_in)
    (h_bd : ∀ θ x u, |⟪θ, elig θ x u⟫_ℝ / radialScale θ| ≤ M_in)
    (h_lip : ∀ θ₁ θ₂ x u,
      |⟪θ₁, elig θ₁ x u⟫_ℝ / radialScale θ₁ - ⟪θ₂, elig θ₂ x u⟫_ℝ / radialScale θ₂| ≤
        L_in * ‖θ₁ - θ₂‖ / radialScale θ₁) :
    ∃ M_h ≥ (0 : ℝ), ∃ L_h ≥ (0 : ℝ), ∃ L_hb ≥ (0 : ℝ),
      (∀ θ z, |tamedMeanDriftScalar P c γ ψ elig θ z| ≤ M_h) ∧
      (∀ θ₁ θ₂ z,
        |tamedMeanDriftScalar P c γ ψ elig θ₁ z - tamedMeanDriftScalar P c γ ψ elig θ₂ z| ≤
          L_h * ‖θ₁ - θ₂‖ / radialScale θ₁) ∧
      (∀ θ, |tamedAvgDriftScalar P c γ ψ ν ε κ elig θ| ≤ M_h) ∧
      (∀ θ₁ θ₂,
        |tamedAvgDriftScalar P c γ ψ ν ε κ elig θ₁ -
            tamedAvgDriftScalar P c γ ψ ν ε κ elig θ₂| ≤
          L_hb * ‖θ₁ - θ₂‖ / radialScale θ₁) := by
  classical
  have : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨M_h, hMh, L_h, hLh, h_bd_mean, h_lip_mean⟩ :=
    abs_tamedMeanDriftScalar_le_and_lip hP c γ ψ elig hMin hLin h_bd h_lip
  obtain ⟨L_pi, hLpi, hpi_lip⟩ :=
    exists_lipschitz_decay_tamedJointStationary_and_deviationMatrix hP ψ hν hApU hε₀ hε₁ κ
  refine ⟨M_h, hMh, L_h, hLh, (Fintype.card (S × A) : ℝ) * L_pi * M_h + L_h, by positivity,
    h_bd_mean, h_lip_mean, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · have hϖ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ
    rw [tamedAvgDriftScalar_apply]
    exact abs_sum_prob_mul_le hϖ.nonneg hϖ.sum_eq_one _ (h_bd_mean θ)
  · have hϖ₂ := isProbDist_tamedJointStationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ₂
    have hsplit : tamedAvgDriftScalar P c γ ψ ν ε κ elig θ₁ -
          tamedAvgDriftScalar P c γ ψ ν ε κ elig θ₂ =
        ∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ₁ z -
            tamedJointStationary P ψ ν ε κ θ₂ z) * tamedMeanDriftScalar P c γ ψ elig θ₁ z +
          ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ₂ z *
            (tamedMeanDriftScalar P c γ ψ elig θ₁ z -
              tamedMeanDriftScalar P c γ ψ elig θ₂ z) := by
      rw [tamedAvgDriftScalar_apply, tamedAvgDriftScalar_apply, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have hden : radialScale θ₁ ≤ 1 + max ‖θ₁‖ ‖θ₂‖ :=
      (radialScale_le_one_add_norm θ₁).trans (by linarith [le_max_left ‖θ₁‖ ‖θ₂‖])
    have h1 : |∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ₁ z -
          tamedJointStationary P ψ ν ε κ θ₂ z) * tamedMeanDriftScalar P c γ ψ elig θ₁ z| ≤
        (Fintype.card (S × A) : ℝ) * (L_pi * ‖θ₁ - θ₂‖ / radialScale θ₁) * M_h := by
      refine abs_sum_mul_le _ _ (div_nonneg (mul_nonneg hLpi.le (norm_nonneg _))
        (radialScale_pos θ₁).le) (fun z ↦ ?_) (fun z ↦ h_bd_mean θ₁ z)
      exact ((hpi_lip θ₁ θ₂).1 z).trans (div_le_div₀ (mul_nonneg hLpi.le (norm_nonneg _))
        le_rfl (radialScale_pos _) hden)
    have h2 : |∑ z : S × A, tamedJointStationary P ψ ν ε κ θ₂ z *
          (tamedMeanDriftScalar P c γ ψ elig θ₁ z -
            tamedMeanDriftScalar P c γ ψ elig θ₂ z)| ≤ L_h * ‖θ₁ - θ₂‖ / radialScale θ₁ :=
      abs_sum_prob_mul_le hϖ₂.nonneg hϖ₂.sum_eq_one _ (h_lip_mean θ₁ θ₂)
    rw [hsplit]
    calc |∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ₁ z -
              tamedJointStationary P ψ ν ε κ θ₂ z) * tamedMeanDriftScalar P c γ ψ elig θ₁ z +
            ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ₂ z *
              (tamedMeanDriftScalar P c γ ψ elig θ₁ z -
                tamedMeanDriftScalar P c γ ψ elig θ₂ z)|
        ≤ |∑ z : S × A, (tamedJointStationary P ψ ν ε κ θ₁ z -
              tamedJointStationary P ψ ν ε κ θ₂ z) * tamedMeanDriftScalar P c γ ψ elig θ₁ z| +
            |∑ z : S × A, tamedJointStationary P ψ ν ε κ θ₂ z *
              (tamedMeanDriftScalar P c γ ψ elig θ₁ z -
                tamedMeanDriftScalar P c γ ψ elig θ₂ z)| := abs_add_le _ _
      _ ≤ (Fintype.card (S × A) : ℝ) * (L_pi * ‖θ₁ - θ₂‖ / radialScale θ₁) * M_h +
            L_h * ‖θ₁ - θ₂‖ / radialScale θ₁ := add_le_add h1 h2
      _ = ((Fintype.card (S × A) : ℝ) * L_pi * M_h + L_h) * ‖θ₁ - θ₂‖ / radialScale θ₁ := by
          ring

end NormalizedDrift

/-! ### 3. Finite-Lag Doeblin Markov Mixing and Conditional Expectation Tools -/

section MarkovMixing

private lemma stationary_dotProduct_pow_mulVec_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {π : ι → ℝ} (hstat : IsStationaryMeasure T π) :
    ∀ (n : ℕ) (f : ι → ℝ), π ⬝ᵥ ((T ^ n) *ᵥ f) = π ⬝ᵥ f
  | 0, _ => by simp
  | n + 1, f => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstat]
    exact stationary_dotProduct_pow_mulVec_local hstat n f

private lemma tamedJointMatrix_minorization_local {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {m : ℕ} (hm : ∀ i j : S, (1 / 2 : ℝ) * hU.stationary j ≤
      ((mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)) ^ m) i j)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z z' : S × A) :
    (ε ^ (m + 1) / 2) * jointStationaryOfState hU.stationary (obliviousPolicyMatrix ν) z' ≤
      ((tamedJointMatrix P ψ ν ε κ θ) ^ (m + 1)) z z' := by
  rw [tamedJointMatrix_def, jointTransitionMatrix_pow_succ]
  have hpow := pow_ge_smul_pow_of_entrywise_le hε₀.le
    (fun i j ↦ hU.isStochasticMatrix.nonneg i j)
    (tamedStateMatrix_ge_mul_oblivious hP ψ hε₁ κ θ) m
  have hstate : (ε ^ m / 2) * hU.stationary z'.1 ≤ ∑ x₁ : S, P z.1 z.2 x₁ *
      ((mdpPolicyTransitionMatrix P (tamedGibbsPolicy ψ ν ε κ θ)) ^ m) x₁ z'.1 := by
    rw [show (ε ^ m / 2) * hU.stationary z'.1 =
      ∑ x₁ : S, P z.1 z.2 x₁ * ((ε ^ m / 2) * hU.stationary z'.1) by
        rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]]
    refine Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (le_trans ?_ (hpow x₁ z'.1))
      (hP.nonneg z.1 z.2 x₁)
    rw [show ε ^ m / 2 * hU.stationary z'.1 = ε ^ m * ((1 / 2 : ℝ) * hU.stationary z'.1) by ring]
    exact mul_le_mul_of_nonneg_left (hm x₁ z'.1) (pow_nonneg hε₀.le m)
  have hpol : ε * ν z'.2 ≤ tamedGibbsPolicy ψ ν ε κ θ z'.1 z'.2 := by
    rw [tamedGibbsPolicy_apply]; linarith [mul_nonneg (show 0 ≤ 1 - ε by linarith)
      (tamedGibbsCore_pos ψ κ θ z'.1 z'.2).le]
  rw [jointStationaryOfState_apply, obliviousPolicyMatrix_apply,
    show ε ^ (m + 1) / 2 * (hU.stationary z'.1 * ν z'.2) =
      ((ε ^ m / 2) * hU.stationary z'.1) * (ε * ν z'.2) by rw [pow_succ]; ring]
  exact mul_le_mul hstate hpol (mul_nonneg hε₀.le (hν.nonneg z'.2))
    (le_trans (mul_nonneg (by positivity) (hU.isProbDist_stationary.nonneg z'.1)) hstate)

/-- Uniform finite-lag Doeblin Markov mixing bound for `tamedJointMatrix` independent of $\kappa$
and $\theta$. -/
lemma doeblin_tamedJointMatrix_lag_bound {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {η M_f : ℝ} (hη : 0 < η) (hMf : 0 ≤ M_f) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (f : S × A → ℝ),
        (∀ z, |f z| ≤ M_f) → ∀ z : S × A,
        |((tamedJointMatrix P ψ ν ε κ θ ^ M) *ᵥ f) z -
          ∑ w : S × A, tamedJointStationary P ψ ν ε κ θ w * f w| ≤ η := by
  obtain ⟨m, _, hm⟩ := exists_doeblin_minorization_of_isAperiodicUnichain hApU
  set δ : ℝ := ε ^ (m + 1) / 2
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ < 1 := by simp only [δ]; linarith [pow_le_one₀ (n := m + 1) hε₀.le hε₁.le]
  have hlim : Tendsto (fun K : ℕ ↦ (1 - δ) ^ K * (2 * M_f)) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ)
      (by linarith) (by linarith)).mul_const (2 * M_f)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  set K : ℕ := max K₀ 1
  have hK_bd : (1 - δ) ^ K * (2 * M_f) ≤ η := (hK₀ K (le_max_left K₀ 1)).le
  refine ⟨K * (m + 1), Nat.mul_pos (le_max_right K₀ 1) (Nat.succ_pos m), fun κ θ f hf z ↦ ?_⟩
  set T := tamedJointMatrix P ψ ν ε κ θ
  have hT_stoch : IsStochasticMatrix T :=
    isStochasticMatrix_jointTransitionMatrix hP
      (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁.le κ θ)
  have hU_joint : T.IsUnichain := isUnichain_jointTransitionMatrix_of_isUnichain hP
    (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁.le κ θ)
    (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ)
  have hμ := isProbDist_jointStationaryOfState hApU.isUnichain.isProbDist_stationary
    (isStochasticMatrix_obliviousPolicyMatrix hν)
  have hosc := osc_mulVec_pow_le_of_minorization hT_stoch hμ hδ₁
    (tamedJointMatrix_minorization_local hP ψ hν hApU.isUnichain hm hε₀ hε₁.le κ θ) K f z
  have hf_norm : ‖f‖ ≤ M_f := (pi_norm_le_iff_of_nonneg hMf).mpr fun w ↦ by
    simpa [Real.norm_eq_abs] using hf w
  have hstat_eq := tamedJointStationary_eq_stationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ
  have hstat_sum : ∑ w : S × A, tamedJointStationary P ψ ν ε κ θ w * f w =
      ∑ w : S × A, hU_joint.stationary w * ((T ^ (K * (m + 1))) *ᵥ f) w := by
    rw [hstat_eq]
    exact (stationary_dotProduct_pow_mulVec_local hU_joint.isStationaryMeasure_stationary
      (K * (m + 1)) f).symm
  have hdiff : ((T ^ (K * (m + 1))) *ᵥ f) z -
      ∑ w : S × A, tamedJointStationary P ψ ν ε κ θ w * f w =
      ∑ w : S × A, hU_joint.stationary w *
        (((T ^ (K * (m + 1))) *ᵥ f) z - ((T ^ (K * (m + 1))) *ᵥ f) w) := by
    rw [hstat_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hU_joint.isProbDist_stationary.sum_eq_one, one_mul]
  rw [hdiff]
  refine abs_sum_prob_mul_le hU_joint.isProbDist_stationary.nonneg
    hU_joint.isProbDist_stationary.sum_eq_one _ fun w ↦ ?_
  calc |((T ^ (K * (m + 1))) *ᵥ f) z - ((T ^ (K * (m + 1))) *ᵥ f) w|
      ≤ (1 - δ) ^ K * (2 * ‖f‖) := hosc w
    _ ≤ (1 - δ) ^ K * (2 * M_f) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf_norm zero_le_two) (pow_nonneg (by linarith) K)
    _ ≤ η := hK_bd

lemma stronglyMeasurable_pair_comp {Ω S A : Type*} {d : ℕ} {m : MeasurableSpace Ω}
    [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : StronglyMeasurable[m] θ)
    {X : Ω → S} (hX : Measurable[m] X) {U : Ω → A} (hU : Measurable[m] U)
    {F : EuclideanSpace ℝ (Fin d) → S × A → ℝ} (hF : ∀ z, Continuous fun θ' ↦ F θ' z) :
    StronglyMeasurable[m] (fun ω ↦ F (θ ω) (X ω, U ω)) := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  have heq : (fun ω ↦ F (θ ω) (X ω, U ω)) =
      ∑ z : S × A, Set.indicator {ω | X ω = z.1 ∧ U ω = z.2} (fun ω ↦ F (θ ω) z) := by
    ext ω; simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (X ω, U ω)]
    · simp
    · intro z _ hz; split_ifs with h
      · exact (hz (Prod.ext h.1.symm h.2.symm)).elim
      · rfl
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heq]
  refine Finset.stronglyMeasurable_sum Finset.univ fun z _ ↦ ?_
  have hs : MeasurableSet[m] {ω | X ω = z.1 ∧ U ω = z.2} :=
    (hX (measurableSet_singleton z.1)).inter (hU (measurableSet_singleton z.2))
  exact ((hF z).comp_stronglyMeasurable hθ).indicator hs

lemma condExp_sum_indicator_next_pair {Ω S A : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} {c : S → A → ℝ} {γ : ℝ}
    {ψ : S × A → EuclideanSpace ℝ (Fin d)} {ν : A → ℝ} {ε κ : ℝ}
    {elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A}
    (hproc : IsTamedQLearningProcess P c γ ψ ν ε κ elig α ℱ μ θ X U)
    {n : ℕ} {f : S × A → Ω → ℝ} (hf_meas : ∀ z', StronglyMeasurable[ℱ n] (f z'))
    {B_f : ℝ} (hf_bd : ∀ z' ω, |f z' ω| ≤ B_f) :
    μ[fun ω ↦ ∑ z' : S × A,
        Set.indicator {ω' | X (n + 1) ω' = z'.1 ∧ U (n + 1) ω' = z'.2} (f z') ω | ℱ n] =ᵐ[μ]
      fun ω ↦ ∑ z' : S × A, f z' ω * (P (X n ω) (U n ω) z'.1 *
        tamedGibbsPolicy ψ ν ε κ
          (qLearningStep c γ ψ elig (α n) (θ n ω) (X n ω) (U n ω) z'.1) z'.1 z'.2) := by
  have hind_meas (z' : S × A) :
      MeasurableSet[ℱ (n + 1)] {ω | X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2} :=
    ((hproc.state_adapted (n + 1)) (measurableSet_singleton z'.1)).inter
      ((hproc.action_adapted (n + 1)) (measurableSet_singleton z'.2))
  have hind_int (z' : S × A) :
      Integrable (Set.indicator {ω | X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2} (fun _ ↦ (1 : ℝ)))
        μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (n + 1) _ (hind_meas z'))
  have hterm_int (z' : S × A) :
      Integrable (Set.indicator {ω | X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2} (f z')) μ :=
    ((MemLp.of_bound (p := 1) ((hf_meas z').mono (ℱ.le n)).aestronglyMeasurable B_f
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bd z' ω)).integrable le_rfl
      ).indicator (ℱ.le (n + 1) _ (hind_meas z'))
  have hsum_eq : (fun ω ↦ ∑ z' : S × A,
      Set.indicator {ω' | X (n + 1) ω' = z'.1 ∧ U (n + 1) ω' = z'.2} (f z') ω) =
      ∑ z' : S × A,
        Set.indicator {ω' | X (n + 1) ω' = z'.1 ∧ U (n + 1) ω' = z'.2} (f z') := by
    ext ω; simp
  rw [hsum_eq]
  have hcond_sum := condExp_finsetSum (s := Finset.univ)
    (fun z' _ ↦ hterm_int z') (ℱ n)
  have hterm_cond (z' : S × A) :
      μ[Set.indicator {ω | X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2} (f z') | ℱ n] =ᵐ[μ]
        fun ω ↦ f z' ω * (P (X n ω) (U n ω) z'.1 *
          tamedGibbsPolicy ψ ν ε κ
            (qLearningStep c γ ψ elig (α n) (θ n ω) (X n ω) (U n ω) z'.1) z'.1 z'.2) := by
    have hmul : Set.indicator {ω | X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2} (f z') =
        f z' * Set.indicator {ω | X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2}
          (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : X (n + 1) ω = z'.1 ∧ U (n + 1) ω = z'.2 <;> simp [hω]
    rw [hmul]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hf_meas z')
      (hmul ▸ hterm_int z') (hind_int z')
    filter_upwards [hpull, hproc.condExp_next_pair n z'.1 z'.2] with ω hp hce
    simp only [Pi.mul_apply] at hp ⊢; rw [hp, hce]
  filter_upwards [hcond_sum, ae_all_iff.mpr hterm_cond] with ω hcs htc
  rw [hcs, Finset.sum_apply]; exact Finset.sum_congr rfl fun z' _ ↦ htc z'

lemma abs_condExp_sub_le_of_ae_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {C : ℝ}
    (hbd : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ C) :
    ∀ᵐ ω ∂μ, |μ[f | m] ω - μ[g | m] ω| ≤ C := by
  have h1 : f - g ≤ᵐ[μ] fun _ ↦ C := hbd.mono fun ω hω ↦ (abs_le.mp hω).2
  have h2 : (fun _ ↦ -C) ≤ᵐ[μ] f - g := hbd.mono fun ω hω ↦ (abs_le.mp hω).1
  have hm1 := condExp_mono (m := m) (hf.sub hg) (integrable_const C) h1
  have hm2 := condExp_mono (m := m) (integrable_const (-C)) (hf.sub hg) h2
  rw [condExp_const hm C] at hm1; rw [condExp_const hm (-C)] at hm2
  filter_upwards [condExp_sub hf hg m, hm1, hm2] with ω hsub hle hge
  simp only [Pi.sub_apply] at hsub; rw [← hsub]; exact abs_le.mpr ⟨hge, hle⟩

end MarkovMixing

end Papers.arxiv_2602_06146
