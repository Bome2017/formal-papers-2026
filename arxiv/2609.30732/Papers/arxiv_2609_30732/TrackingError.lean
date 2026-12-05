module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30732.IntraBatchMartingale

import PaperLib.Probability.StochasticApproximation.ContractionRate
import Papers.arxiv_2609_30732.CauchyStep

/-!
# Polyak Momentum Tracking Error Bound, Contraction Rate, and Schedule Summability

Formalization of Lemma `lem:polynomial_product_rate`, Lemma `lem:tracking_error_summability`
(`eq:tracking_error_bound_general_batch`, `eq:tracking_schedule_general_batch`), and
Remark `rem:3.6` (`eq:tracking_schedule_general_batch_2`, threshold `a₃ ≥ p / (2 * (p - 1))`, and
universal fixed-batch schedule `a₁ = 1`, `a₂ ∈ (0, 1)`, `a₃ = 0`) of `arXiv:2609.30732`.

## Main declarations

* `Papers.arxiv_2609_30732.prodFactor`: damping product `∏_{j=s}^t (1 - ν_j)` (`Π_{s:t}`).
* `Papers.arxiv_2609_30732.trackingError_unroll`: exact momentum tracking-error unrolling
  (`eq:tracking_error_unroll_proof`).
* `Papers.arxiv_2609_30732.polynomial_product_rate_subharmonic`,
  `Papers.arxiv_2609_30732.polynomial_product_rate_harmonic`: subharmonic and harmonic cases of
  the polynomial contraction-product rate (`lem:polynomial_product_rate`).
* `Papers.arxiv_2609_30732.trackingError_zero_expectation_le`: explicit `E[‖e_0‖]` upper bound
  in Appendix C.3.
* `Papers.arxiv_2609_30732.trackingError_expectation_bound`: finite-`p`-th-moment expectation
  bound (`eq:tracking_error_bound_general_batch`).
* `Papers.arxiv_2609_30732.trackingError_weighted_summable`: summability
  `Summable (fun k ↦ Δ_k * ∫ ω, ‖traj.trackingError k ω‖ ∂μ)` under `IsScheduleExponents`
  (`lem:tracking_error_summability`).
* `Papers.arxiv_2609_30732.isScheduleExponents_iff_split`,
  `Papers.arxiv_2609_30732.isScheduleExponents_of_large_a3`,
  `Papers.arxiv_2609_30732.isScheduleExponents_universal_fixed_batch`: batch–momentum–radius
  trade-off equivalences (`rem:3.6`, `eq:tracking_schedule_general_batch_2`).

## Source correspondence

* Appendix C.3:
  `Papers.arxiv_2609_30732.polynomial_product_rate_subharmonic`,
  `Papers.arxiv_2609_30732.polynomial_product_rate_harmonic`.
* Section 3.2, Appendix C.3:
  `Papers.arxiv_2609_30732.prodFactor`, `Papers.arxiv_2609_30732.trackingError_unroll`,
  `Papers.arxiv_2609_30732.trackingError_zero_expectation_le`,
  `Papers.arxiv_2609_30732.trackingError_expectation_bound`,
  `Papers.arxiv_2609_30732.trackingError_weighted_summable`.
* Section 3.2:
  `Papers.arxiv_2609_30732.isScheduleExponents_iff_split`,
  `Papers.arxiv_2609_30732.isScheduleExponents_of_large_a3`,
  `Papers.arxiv_2609_30732.isScheduleExponents_universal_fixed_batch`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators Gradient NNReal Topology

namespace Papers.arxiv_2609_30732

/-! ### 1. Unrolling the Polyak Momentum Tracking Error -/

section TrackingErrorUnrolling

/-- Cumulative damping product `Π_{s:t} = ∏_{j=s}^t (1 - ν_j)` (`1` when `t < s`). -/
noncomputable def prodFactor (ν₀ a₂ : ℝ) (s t : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc s t, (1 - scheduleMomentum ν₀ a₂ j)

theorem prodFactor_def (ν₀ a₂ : ℝ) (s t : ℕ) :
    prodFactor ν₀ a₂ s t = ∏ j ∈ Finset.Icc s t, (1 - scheduleMomentum ν₀ a₂ j) := by rfl

@[simp, grind =]
theorem prodFactor_of_lt {ν₀ a₂ : ℝ} {s t : ℕ} (hst : t < s) :
    prodFactor ν₀ a₂ s t = 1 := by
  rw [prodFactor_def, Finset.Icc_eq_empty (not_le.mpr hst), Finset.prod_empty]

@[grind =]
theorem prodFactor_succ_self (ν₀ a₂ : ℝ) (k : ℕ) :
    prodFactor ν₀ a₂ (k + 1) k = 1 :=
  prodFactor_of_lt (Nat.lt_succ_self k)

theorem prodFactor_mul_succ {ν₀ a₂ : ℝ} {s k : ℕ} (hs : s ≤ k + 1) :
    (1 - scheduleMomentum ν₀ a₂ (k + 1)) * prodFactor ν₀ a₂ s k = prodFactor ν₀ a₂ s (k + 1) := by
  rw [prodFactor_def, prodFactor_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_succ_top hs, mul_comm]

theorem prodFactor_nonneg {ν₀ a₂ : ℝ} (hν₀1 : ν₀ ≤ 1) (ha₂ : 0 ≤ a₂) (s t : ℕ) :
    0 ≤ prodFactor ν₀ a₂ s t := by
  rw [prodFactor_def]
  exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (scheduleMomentum_le_one hν₀1 ha₂ j)

theorem prodFactor_le_one {ν₀ a₂ : ℝ} (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 1) (ha₂ : 0 ≤ a₂)
    (s t : ℕ) : prodFactor ν₀ a₂ s t ≤ 1 := by
  rw [prodFactor_def]
  exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (scheduleMomentum_le_one hν₀1 ha₂ j))
    (fun j _ ↦ sub_le_self _ (scheduleMomentum_pos hν₀ a₂ j).le)

/-- Exact unrolling of the Polyak momentum tracking error:
for all `k ≥ 1`, `e_k = Π_{1:k} e_0 + ∑_{s=1}^k Π_{s:k} (∇f(x_{s-1}) - ∇f(x_s)) +`
`∑_{s=1}^k ν_s Π_{s+1:k} (g_s - ∇f(x_s))`. -/
theorem trackingError_unroll {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (hk : 1 ≤ k) (ω : Ω) :
    traj.trackingError k ω =
      prodFactor sched.ν₀ sched.a₂ 1 k • traj.trackingError 0 ω +
        ∑ s ∈ Finset.Icc 1 k, prodFactor sched.ν₀ sched.a₂ s k •
          (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω)) +
        ∑ s ∈ Finset.Icc 1 k,
          (scheduleMomentum sched.ν₀ sched.a₂ s * prodFactor sched.ν₀ sched.a₂ (s + 1) k) •
            (traj.miniBatchGrad s ω - gradient prob.f (traj.x s ω)) := by
  have hrec : ∀ n : ℕ,
      traj.trackingError (n + 1) ω =
        (1 - scheduleMomentum sched.ν₀ sched.a₂ (n + 1)) • traj.trackingError n ω +
          (1 - scheduleMomentum sched.ν₀ sched.a₂ (n + 1)) •
            (gradient prob.f (traj.x n ω) - gradient prob.f (traj.x (n + 1) ω)) +
          scheduleMomentum sched.ν₀ sched.a₂ (n + 1) •
            (traj.miniBatchGrad (n + 1) ω - gradient prob.f (traj.x (n + 1) ω)) := fun n ↦ by
    rw [traj.trackingError_def, traj.trackingError_def, traj.mVec_succ,
      ← traj.miniBatchGrad_def]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  induction k, hk using Nat.le_induction with
  | base =>
    rw [hrec 0]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, prodFactor_succ_self,
      mul_one]
    have hp11 : prodFactor sched.ν₀ sched.a₂ 1 1 =
        1 - scheduleMomentum sched.ν₀ sched.a₂ 1 := by
      rw [prodFactor_def, Finset.Icc_self, Finset.prod_singleton]
    rw [hp11]
  | succ k _ ih =>
    rw [hrec k, ih]
    simp only [smul_add, Finset.smul_sum, smul_smul]
    have h_init : (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
        prodFactor sched.ν₀ sched.a₂ 1 k = prodFactor sched.ν₀ sched.a₂ 1 (k + 1) :=
      prodFactor_mul_succ (Nat.succ_le_succ (Nat.zero_le k))
    have h_drift :
        (∑ s ∈ Finset.Icc 1 k,
          ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
            prodFactor sched.ν₀ sched.a₂ s k) •
            (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω))) +
          (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) •
            (gradient prob.f (traj.x k ω) - gradient prob.f (traj.x (k + 1) ω)) =
          ∑ s ∈ Finset.Icc 1 (k + 1),
            prodFactor sched.ν₀ sched.a₂ s (k + 1) •
              (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s ≤ k + 1 :=
          (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2).trans (Nat.le_succ k)
        rw [prodFactor_mul_succ hsk]
      · have hpkk : prodFactor sched.ν₀ sched.a₂ (k + 1) (k + 1) =
            1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1) := by
          rw [prodFactor_def, Finset.Icc_self, Finset.prod_singleton]
        rw [hpkk, Nat.succ_sub_one]
    have h_noise :
        (∑ s ∈ Finset.Icc 1 k,
          ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
            (scheduleMomentum sched.ν₀ sched.a₂ s * prodFactor sched.ν₀ sched.a₂ (s + 1) k)) •
            (traj.miniBatchGrad s ω - gradient prob.f (traj.x s ω))) +
          scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
            (traj.miniBatchGrad (k + 1) ω - gradient prob.f (traj.x (k + 1) ω)) =
          ∑ s ∈ Finset.Icc 1 (k + 1),
            (scheduleMomentum sched.ν₀ sched.a₂ s *
              prodFactor sched.ν₀ sched.a₂ (s + 1) (k + 1)) •
              (traj.miniBatchGrad s ω - gradient prob.f (traj.x s ω)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs1k : s + 1 ≤ k + 1 := Finset.mem_Ico.mp hs |>.2
        rw [mul_left_comm, prodFactor_mul_succ hs1k]
      · rw [prodFactor_succ_self, mul_one]
    rw [h_init]
    calc prodFactor sched.ν₀ sched.a₂ 1 (k + 1) • traj.trackingError 0 ω +
          ∑ s ∈ Finset.Icc 1 k,
            ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
              prodFactor sched.ν₀ sched.a₂ s k) •
              (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω)) +
          ∑ s ∈ Finset.Icc 1 k,
            ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
              (scheduleMomentum sched.ν₀ sched.a₂ s * prodFactor sched.ν₀ sched.a₂ (s + 1) k)) •
              (traj.miniBatchGrad s ω - gradient prob.f (traj.x s ω)) +
          (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) •
            (gradient prob.f (traj.x k ω) - gradient prob.f (traj.x (k + 1) ω)) +
          scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
            (traj.miniBatchGrad (k + 1) ω - gradient prob.f (traj.x (k + 1) ω))
        = prodFactor sched.ν₀ sched.a₂ 1 (k + 1) • traj.trackingError 0 ω +
            ((∑ s ∈ Finset.Icc 1 k,
              ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
                prodFactor sched.ν₀ sched.a₂ s k) •
                (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω))) +
              (1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) •
                (gradient prob.f (traj.x k ω) - gradient prob.f (traj.x (k + 1) ω))) +
            ((∑ s ∈ Finset.Icc 1 k,
              ((1 - scheduleMomentum sched.ν₀ sched.a₂ (k + 1)) *
                (scheduleMomentum sched.ν₀ sched.a₂ s *
                  prodFactor sched.ν₀ sched.a₂ (s + 1) k)) •
                (traj.miniBatchGrad s ω - gradient prob.f (traj.x s ω))) +
              scheduleMomentum sched.ν₀ sched.a₂ (k + 1) •
                (traj.miniBatchGrad (k + 1) ω - gradient prob.f (traj.x (k + 1) ω))) := by
          abel
      _ = _ := by rw [h_drift, h_noise]

end TrackingErrorUnrolling

/-! ### 2. Polynomial Contraction-Product Rate (`lem:polynomial_product_rate`) -/

section PolynomialProductRate

/-- **Subharmonic polynomial contraction-product rate** (`a ∈ (0, 1)` branch):
for `ν_k = ν₀ / (k + 1) ^ a` with `ν₀ > 0`, `a ∈ (0, 1)`, `lam > 0`, `m ≥ 1`, `q ≥ 0`,
and nonnegative sequences `A, ε` (`ε` bounded above) satisfying
`A (k + 1) = (1 - lam * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)` eventually,
`limsup_{k → ∞} (A_k / ν_k ^ q) ≤ (m * lam)⁻¹ * limsup_{k → ∞} ε_k`. -/
theorem polynomial_product_rate_subharmonic {ν A ε : ℕ → ℝ} {ν₀ a lam m q : ℝ}
    (hν₀ : 0 < ν₀) (ha0 : 0 < a) (ha1 : a < 1) (hlam : 0 < lam) (hm : 1 ≤ m) (_hq : 0 ≤ q)
    (hν : ∀ k, ν k = scheduleMomentum ν₀ a k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) = (1 - lam * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q) ∧
      limsup (fun k ↦ A k / ν k ^ q) atTop ≤ (m * lam)⁻¹ * limsup ε atTop := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hν_poly : ∀ k, ν k = polyStepSize ν₀ 1 a k := fun k ↦ by
    rw [hν k, ← scheduleMomentum_eq_polyStepSize]
  exact ProbabilityTheory.limsup_div_rpow_le_of_contraction_subharmonic hν₀ one_pos ha0 ha1
    hlam hm_pos hν_poly hA hε_nn hε_bdd (hrec.mono fun _ hk ↦ hk.le)

/-- **Harmonic polynomial contraction-product rate** (`a = 1` branch):
for `ν_k = ν₀ / (k + 1)` with `ν₀ > 0`, `lam > 0`, `m ≥ 1`, `0 ≤ q < m * lam * ν₀`,
and nonnegative sequences `A, ε` (`ε` bounded above) satisfying
`A (k + 1) = (1 - lam * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)` eventually,
`limsup_{k → ∞} (A_k / ν_k ^ q) ≤ ν₀ * (m * lam * ν₀ - q)⁻¹ * limsup_{k → ∞} ε_k`. -/
theorem polynomial_product_rate_harmonic {ν A ε : ℕ → ℝ} {ν₀ lam m q : ℝ}
    (hν₀ : 0 < ν₀) (_hlam : 0 < lam) (_hm : 1 ≤ m) (_hq : 0 ≤ q) (hgap : q < m * lam * ν₀)
    (hν : ∀ k, ν k = scheduleMomentum ν₀ 1 k)
    (hA : ∀ k, 0 ≤ A k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hrec : ∀ᶠ k in atTop,
      A (k + 1) = (1 - lam * ν (k + 1)) ^ m * A k + ν (k + 1) ^ (q + 1) * ε (k + 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ A k / ν k ^ q) ∧
      limsup (fun k ↦ A k / ν k ^ q) atTop ≤ ν₀ * (m * lam * ν₀ - q)⁻¹ * limsup ε atTop := by
  have hν_poly : ∀ k, ν k = polyStepSize ν₀ 1 1 k := fun k ↦ by
    rw [hν k, ← scheduleMomentum_eq_polyStepSize]
  exact ProbabilityTheory.limsup_div_rpow_le_of_contraction_harmonic hν₀ one_pos hgap hν_poly
    hA hε_nn hε_bdd (hrec.mono fun _ hk ↦ hk.le)

end PolynomialProductRate

/-! ### 3. Tracking Error Expectation Bound and Summability -/

section TrackingErrorBoundAndSummability

/-- Explicit expectation bound on the initial tracking error `E[‖e_0‖]`:
`∫ ω, ‖traj.trackingError 0 ω‖ ∂μ ≤
(1 - ν_0) * (‖m_{-1}‖ + κ_grad_f) + 2 * √2 * ν_0 * σ_0 / N_0 ^ ((p - 1) / p)`. -/
theorem trackingError_zero_expectation_le {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀) :
    ∫ ω, ‖traj.trackingError 0 ω‖ ∂μ ≤
      (1 - scheduleMomentum sched.ν₀ sched.a₂ 0) * (‖traj.mInit‖ + κ_grad_f) +
        2 * Real.sqrt 2 * scheduleMomentum sched.ν₀ sched.a₂ 0 * σ₀ /
          (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ) ^ ((p - 1) / p) := by
  have hreg' := (isRegularity_iff _ _ _ _ _ _ _ _ _ _).mp hreg
  have hgf_le := hreg'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hν0_pos := scheduleMomentum_pos sched.hν₀_pos sched.a₂ 0
  have hν0_le1 := scheduleMomentum_le_one sched.hν₀_le sched.ha₂_pos.le 0
  have hp0 : 0 < p := zero_lt_one.trans hora.one_lt_p
  let ν0 := scheduleMomentum sched.ν₀ sched.a₂ 0
  have hpt : ∀ ω, ‖traj.trackingError 0 ω‖ ≤
      (1 - ν0) * (‖traj.mInit‖ + κ_grad_f) +
        ν0 * ‖traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω)‖ := fun ω ↦ by
    have he0 : traj.trackingError 0 ω =
        (1 - ν0) • (traj.mInit - gradient prob.f (traj.x 0 ω)) +
          ν0 • (traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω)) := by
      rw [traj.trackingError_def, traj.mVec_zero, ← traj.miniBatchGrad_def]
      dsimp only [ν0]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [he0]
    have h1 : ‖(1 - ν0) • (traj.mInit - gradient prob.f (traj.x 0 ω))‖ ≤
        (1 - ν0) * (‖traj.mInit‖ + κ_grad_f) := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hν0_le1)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl (hgf_le 0 ω)))
        (sub_nonneg.mpr hν0_le1)
    have h2 : ‖ν0 • (traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω))‖ =
        ν0 * ‖traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hν0_pos.le]
    exact (norm_add_le _ _).trans (add_le_add h1 h2.le)
  have hdiff_int : Integrable
      (fun ω ↦ ‖traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω)‖) μ :=
    ((integrable_miniBatchGrad traj hora 0).sub (integrable_gradient_comp_x traj hreg 0)).norm
  have hm := intraBatch_martingale_bound traj hreg hora 0 1 (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  simp only [Finset.range_one, Finset.sum_singleton, add_zero, one_smul, Real.one_rpow] at hm
  have hN0_pos : (0 : ℝ) < (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ) :=
    Nat.cast_pos.mpr (scheduleBatch_pos sched.hN₀_ge sched.ha₃_nonneg 0)
  have hpow_eq : (1 / (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ) ^ (p - 1)) ^ (1 / p) =
      1 / (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ) ^ ((p - 1) / p) := by
    rw [one_div, Real.inv_rpow (Real.rpow_nonneg hN0_pos.le _), ← Real.rpow_mul hN0_pos.le,
      mul_one_div, one_div]
  rw [hpow_eq] at hm
  calc ∫ ω, ‖traj.trackingError 0 ω‖ ∂μ
      ≤ ∫ ω, ((1 - ν0) * (‖traj.mInit‖ + κ_grad_f) +
          ν0 * ‖traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω)‖) ∂μ :=
        integral_mono (integrable_trackingError traj hreg hora 0).norm
          ((integrable_const _).add (hdiff_int.const_mul ν0)) hpt
    _ = (1 - ν0) * (‖traj.mInit‖ + κ_grad_f) +
          ν0 * ∫ ω, ‖traj.miniBatchGrad 0 ω - gradient prob.f (traj.x 0 ω)‖ ∂μ := by
        rw [integral_add (integrable_const _) (hdiff_int.const_mul ν0), integral_const,
          integral_const_mul]
        simp
    _ ≤ (1 - ν0) * (‖traj.mInit‖ + κ_grad_f) +
          ν0 * (2 * Real.sqrt 2 * σ₀ *
            (1 / (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ) ^ ((p - 1) / p))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hν0_pos.le)
    _ = (1 - ν0) * (‖traj.mInit‖ + κ_grad_f) +
          2 * Real.sqrt 2 * ν0 * σ₀ /
            (scheduleBatch sched.N₀ sched.a₃ 0 : ℝ) ^ ((p - 1) / p) := by ring

/-- **Tracking error expectation bound**:
under `IsRegularity` and `IsHeavyTailedOracle`, for every `k ≥ 1`,
`∫ ω, ‖traj.trackingError k ω‖ ∂μ ≤
  Π_{1:k} * ∫ ω, ‖traj.trackingError 0 ω‖ ∂μ +
    L_grad_f * ∑_{s=1}^k Π_{s:k} * Δ_{s-1} +
    2 * √2 * σ₀ * (∑_{s=1}^k (ν_s ^ p * Π_{s+1:k} ^ p) / N_s ^ (p - 1)) ^ (1 / p)`. -/
theorem trackingError_expectation_bound {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖traj.trackingError k ω‖ ∂μ ≤
      prodFactor sched.ν₀ sched.a₂ 1 k * ∫ ω, ‖traj.trackingError 0 ω‖ ∂μ +
        (L_grad_f : ℝ) * ∑ s ∈ Finset.Icc 1 k,
          prodFactor sched.ν₀ sched.a₂ s k * scheduleRadius sched.Δ₀ sched.a₁ (s - 1) +
        2 * Real.sqrt 2 * σ₀ *
          (∑ s ∈ Finset.Icc 1 k,
            scheduleMomentum sched.ν₀ sched.a₂ s ^ p *
              prodFactor sched.ν₀ sched.a₂ (s + 1) k ^ p /
              (scheduleBatch sched.N₀ sched.a₃ s : ℝ) ^ (p - 1)) ^ (1 / p) := by
  have hν0 : 0 < sched.ν₀ := sched.hν₀_pos
  have hν1 : sched.ν₀ ≤ 1 := sched.hν₀_le
  have ha2 : 0 ≤ sched.a₂ := sched.ha₂_pos.le
  let T1 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    prodFactor sched.ν₀ sched.a₂ 1 k • traj.trackingError 0 ω
  let T2 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ∑ s ∈ Finset.Icc 1 k, prodFactor sched.ν₀ sched.a₂ s k •
      (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω))
  let T3 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ∑ s ∈ Finset.Icc 1 k,
      (scheduleMomentum sched.ν₀ sched.a₂ s * prodFactor sched.ν₀ sched.a₂ (s + 1) k) •
        (traj.miniBatchGrad s ω - gradient prob.f (traj.x s ω))
  have hT1_int : Integrable (fun ω ↦ ‖T1 ω‖) μ :=
    ((prodFactor sched.ν₀ sched.a₂ 1 k •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp
        (integrable_trackingError traj hreg hora 0)).norm
  have hT2_int : Integrable (fun ω ↦ ‖T2 ω‖) μ := by
    have h : Integrable T2 μ := integrable_finsetSum (Finset.Icc 1 k) fun s _ ↦
      ((prodFactor sched.ν₀ sched.a₂ s k •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp
          ((integrable_gradient_comp_x traj hreg (s - 1)).sub
            (integrable_gradient_comp_x traj hreg s)))
    exact h.norm
  have hT3_int : Integrable (fun ω ↦ ‖T3 ω‖) μ := by
    have h : Integrable T3 μ := integrable_finsetSum (Finset.Icc 1 k) fun s _ ↦
      (((scheduleMomentum sched.ν₀ sched.a₂ s * prodFactor sched.ν₀ sched.a₂ (s + 1) k) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp
          ((integrable_miniBatchGrad traj hora s).sub
            (integrable_gradient_comp_x traj hreg s)))
    exact h.norm
  have hpt_le : ∀ ω, ‖traj.trackingError k ω‖ ≤ ‖T1 ω‖ + ‖T2 ω‖ + ‖T3 ω‖ := fun ω ↦ by
    rw [trackingError_unroll traj k hk ω]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hint_le : ∫ ω, ‖traj.trackingError k ω‖ ∂μ ≤
      ∫ ω, ‖T1 ω‖ ∂μ + ∫ ω, ‖T2 ω‖ ∂μ + ∫ ω, ‖T3 ω‖ ∂μ := by
    calc ∫ ω, ‖traj.trackingError k ω‖ ∂μ
        ≤ ∫ ω, (‖T1 ω‖ + ‖T2 ω‖ + ‖T3 ω‖) ∂μ :=
          integral_mono (integrable_trackingError traj hreg hora k).norm
            ((hT1_int.add hT2_int).add hT3_int) hpt_le
      _ = ∫ ω, (‖T1 ω‖ + ‖T2 ω‖) ∂μ + ∫ ω, ‖T3 ω‖ ∂μ :=
          integral_add (hT1_int.add hT2_int) hT3_int
      _ = ∫ ω, ‖T1 ω‖ ∂μ + ∫ ω, ‖T2 ω‖ ∂μ + ∫ ω, ‖T3 ω‖ ∂μ := by
          rw [integral_add hT1_int hT2_int]
  have hB1 : ∫ ω, ‖T1 ω‖ ∂μ =
      prodFactor sched.ν₀ sched.a₂ 1 k * ∫ ω, ‖traj.trackingError 0 ω‖ ∂μ := by
    have heq : (fun ω ↦ ‖T1 ω‖) = fun ω ↦
        prodFactor sched.ν₀ sched.a₂ 1 k * ‖traj.trackingError 0 ω‖ := by
      ext ω
      rw [norm_smul, Real.norm_of_nonneg (prodFactor_nonneg hν1 ha2 1 k)]
    rw [heq, integral_const_mul]
  have hB2 : ∫ ω, ‖T2 ω‖ ∂μ ≤
      (L_grad_f : ℝ) * ∑ s ∈ Finset.Icc 1 k,
        prodFactor sched.ν₀ sched.a₂ s k * scheduleRadius sched.Δ₀ sched.a₁ (s - 1) := by
    have hreg' := (isRegularity_iff _ _ _ _ _ _ _ _ _ _).mp hreg
    rcases hreg' with ⟨_, _, hxS, _, _, _, hf_lip, _⟩
    have hdrift : ∀ (s : ℕ) (hs : s ∈ Finset.Icc 1 k) (ω : Ω),
        ‖prodFactor sched.ν₀ sched.a₂ s k •
            (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω))‖ ≤
          (L_grad_f : ℝ) * (prodFactor sched.ν₀ sched.a₂ s k *
            scheduleRadius sched.Δ₀ sched.a₁ (s - 1)) := fun s hs ω ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsucc : s - 1 + 1 = s := Nat.sub_add_cancel hs1
      have hstep_norm : ‖traj.x (s - 1) ω - traj.x s ω‖ ≤
          scheduleRadius sched.Δ₀ sched.a₁ (s - 1) := by
        have hx := traj.x_succ (s - 1) ω
        rw [hsucc, add_assoc, ← traj.fullStep_def] at hx
        have hdiff : traj.x (s - 1) ω - traj.x s ω = -traj.fullStep (s - 1) ω := by
          rw [hx]; abel
        rw [hdiff, norm_neg]
        exact traj.norm_fullStep_le (s - 1) ω
      have hlip_s :
          ‖gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω)‖ ≤
            (L_grad_f : ℝ) * ‖traj.x (s - 1) ω - traj.x s ω‖ := by
        simpa only [dist_eq_norm] using hf_lip.dist_le_mul _ (hxS (s - 1) ω) _ (hxS s ω)
      rw [norm_smul, Real.norm_of_nonneg (prodFactor_nonneg hν1 ha2 s k)]
      calc prodFactor sched.ν₀ sched.a₂ s k *
              ‖gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω)‖
          ≤ prodFactor sched.ν₀ sched.a₂ s k *
              ((L_grad_f : ℝ) * scheduleRadius sched.Δ₀ sched.a₁ (s - 1)) :=
            mul_le_mul_of_nonneg_left (hlip_s.trans (mul_le_mul_of_nonneg_left hstep_norm
              L_grad_f.coe_nonneg)) (prodFactor_nonneg hν1 ha2 s k)
        _ = (L_grad_f : ℝ) * (prodFactor sched.ν₀ sched.a₂ s k *
              scheduleRadius sched.Δ₀ sched.a₁ (s - 1)) := by ring
    have hT2_pt : ∀ ω, ‖T2 ω‖ ≤
        (L_grad_f : ℝ) * ∑ s ∈ Finset.Icc 1 k,
          prodFactor sched.ν₀ sched.a₂ s k * scheduleRadius sched.Δ₀ sched.a₁ (s - 1) := by
      intro ω
      calc ‖T2 ω‖ ≤ ∑ s ∈ Finset.Icc 1 k, ‖prodFactor sched.ν₀ sched.a₂ s k •
              (gradient prob.f (traj.x (s - 1) ω) - gradient prob.f (traj.x s ω))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ s ∈ Finset.Icc 1 k, (L_grad_f : ℝ) * (prodFactor sched.ν₀ sched.a₂ s k *
              scheduleRadius sched.Δ₀ sched.a₁ (s - 1)) :=
            Finset.sum_le_sum fun s hs ↦ hdrift s hs ω
        _ = (L_grad_f : ℝ) * ∑ s ∈ Finset.Icc 1 k, prodFactor sched.ν₀ sched.a₂ s k *
              scheduleRadius sched.Δ₀ sched.a₁ (s - 1) := (Finset.mul_sum _ _ _).symm
    calc ∫ ω, ‖T2 ω‖ ∂μ ≤ ∫ _ω : Ω, ((L_grad_f : ℝ) * ∑ s ∈ Finset.Icc 1 k,
          prodFactor sched.ν₀ sched.a₂ s k * scheduleRadius sched.Δ₀ sched.a₁ (s - 1)) ∂μ :=
          integral_mono hT2_int (integrable_const _) hT2_pt
      _ = _ := by simp
  have hB3 : ∫ ω, ‖T3 ω‖ ∂μ ≤
      2 * Real.sqrt 2 * σ₀ *
        (∑ s ∈ Finset.Icc 1 k,
          scheduleMomentum sched.ν₀ sched.a₂ s ^ p *
            prodFactor sched.ν₀ sched.a₂ (s + 1) k ^ p /
            (scheduleBatch sched.N₀ sched.a₃ s : ℝ) ^ (p - 1)) ^ (1 / p) := by
    let w : ℕ → ℝ := fun r ↦
      scheduleMomentum sched.ν₀ sched.a₂ (1 + r) * prodFactor sched.ν₀ sched.a₂ (1 + r + 1) k
    have hw_nn : ∀ r < k, 0 ≤ w r := fun r _ ↦
      mul_nonneg (scheduleMomentum_pos hν0 sched.a₂ (1 + r)).le
        (prodFactor_nonneg hν1 ha2 (1 + r + 1) k)
    have hT3_eq : ∀ ω, T3 ω = ∑ r ∈ Finset.range k,
        w r • (traj.miniBatchGrad (1 + r) ω - gradient prob.f (traj.x (1 + r) ω)) := fun ω ↦ by
      dsimp only [T3]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hT3_int_eq : ∫ ω, ‖T3 ω‖ ∂μ = ∫ ω, ‖∑ r ∈ Finset.range k,
        w r • (traj.miniBatchGrad (1 + r) ω - gradient prob.f (traj.x (1 + r) ω))‖ ∂μ := by
      simp_rw [← hT3_eq]
    have hm := intraBatch_martingale_bound traj hreg hora 1 k w hw_nn
    have hsum_eq :
        ∑ r ∈ Finset.range k,
            w r ^ p / (scheduleBatch sched.N₀ sched.a₃ (1 + r) : ℝ) ^ (p - 1) =
          ∑ s ∈ Finset.Icc 1 k,
            scheduleMomentum sched.ν₀ sched.a₂ s ^ p *
              prodFactor sched.ν₀ sched.a₂ (s + 1) k ^ p /
              (scheduleBatch sched.N₀ sched.a₃ s : ℝ) ^ (p - 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hw1 : 0 ≤ scheduleMomentum sched.ν₀ sched.a₂ (1 + r) :=
        (scheduleMomentum_pos hν0 sched.a₂ _).le
      have hw2 : 0 ≤ prodFactor sched.ν₀ sched.a₂ (1 + r + 1) k :=
        prodFactor_nonneg hν1 ha2 _ _
      simp only [w, Real.mul_rpow hw1 hw2]
    rw [hT3_int_eq, ← hsum_eq]
    exact hm
  linarith only [hint_le, hB1, hB2, hB3]

/-- **Weighted tracking-error summability**:
under `IsRegularity`, `IsHeavyTailedOracle`, and the admissible exponent conditions
`IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p`,
`Summable (fun k ↦ scheduleRadius sched.Δ₀ sched.a₁ k * ∫ ω, ‖traj.trackingError k ω‖ ∂μ)`. -/
theorem trackingError_weighted_summable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    {probLaw : Measure Ξ} {p σ₀ : ℝ}
    (hora : IsHeavyTailedOracle traj probLaw p σ₀)
    (hsched : IsScheduleExponents sched.a₁ sched.a₂ sched.a₃ p) :
    Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * ∫ ω, ‖traj.trackingError k ω‖ ∂μ) := by
  rw [isScheduleExponents_iff] at hsched
  rcases hsched with ⟨ha1_gt, ha1_le, ha2_gt, ha2_lt, _ha3_nn, hmix_gt⟩
  have ha2_lt1 : sched.a₂ < 1 := by linarith
  have hp1 : 1 < p := hora.one_lt_p
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hσ0 : 0 ≤ σ₀ := hora.sigma_nonneg
  have hν0 : 0 < sched.ν₀ := sched.hν₀_pos
  have hν1 : sched.ν₀ ≤ 1 := sched.hν₀_le
  have hΔ0 : 0 < sched.Δ₀ := sched.hΔ₀_pos
  have hN0 : 1 ≤ sched.N₀ := sched.hN₀_ge
  let ν : ℕ → ℝ := scheduleMomentum sched.ν₀ sched.a₂
  have hν_eq : ∀ k, ν k = polyStepSize sched.ν₀ 1 sched.a₂ k := fun k ↦ by
    dsimp only [ν]
    rw [← scheduleMomentum_eq_polyStepSize]
  have hν_pos : ∀ k, 0 < ν k := scheduleMomentum_pos hν0 sched.a₂
  have hν_le1 : ∀ k, ν k ≤ 1 := scheduleMomentum_le_one hν1 sched.ha₂_pos.le
  -- 1. Initial error term: `Δ_k * Π_{1:k} * E[‖e_0‖]` is summable.
  let E0 : ℝ := ∫ ω, ‖traj.trackingError 0 ω‖ ∂μ
  have hsum_init : Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * prodFactor sched.ν₀ sched.a₂ 1 k * E0) := by
    have hbase := ProbabilityTheory.summable_poly_mul_prod_one_sub sched.Δ₀ hν0 sched.a₁
      ha2_gt ha2_lt1
    exact (hbase.mul_right E0).congr fun k ↦ by
      simp only [scheduleRadius_apply, prodFactor_def, scheduleMomentum_apply]
  -- 2. Drift term: `A_drift k = ∑_{s=1}^k Π_{s:k} Δ_{s-1}` satisfies `A_drift k ≤ C_d * ν_k ^ q_d`.
  let A_drift : ℕ → ℝ := fun k ↦ ∑ s ∈ Finset.Icc 1 k,
    prodFactor sched.ν₀ sched.a₂ s k * scheduleRadius sched.Δ₀ sched.a₁ (s - 1)
  have hA_drift_nn : ∀ k, 0 ≤ A_drift k := fun k ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (prodFactor_nonneg hν1 sched.ha₂_pos.le s k)
      (scheduleRadius_pos hΔ0 sched.a₁ (s - 1)).le
  let q_drift : ℝ := (sched.a₁ - sched.a₂) / sched.a₂
  let C_drift_eps : ℝ := sched.Δ₀ * 2 ^ sched.a₁ / sched.ν₀ ^ (q_drift + 1)
  have hC_drift_pos : 0 < C_drift_eps :=
    div_pos (mul_pos hΔ0 (Real.rpow_pos_of_pos zero_lt_two _))
      (Real.rpow_pos_of_pos hν0 _)
  have hA_drift_rec : ∀ k : ℕ,
      A_drift (k + 1) ≤ (1 - 1 * ν (k + 1)) ^ (1 : ℝ) * A_drift k +
        ν (k + 1) ^ (q_drift + 1) * C_drift_eps := fun k ↦ by
    have hsplit : A_drift (k + 1) = (1 - ν (k + 1)) * A_drift k +
        (1 - ν (k + 1)) * scheduleRadius sched.Δ₀ sched.a₁ k := by
      dsimp only [A_drift]
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s ≤ k + 1 :=
          (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2).trans (Nat.le_succ k)
        rw [← mul_assoc, prodFactor_mul_succ hsk]
      · have hpkk : prodFactor sched.ν₀ sched.a₂ (k + 1) (k + 1) = 1 - ν (k + 1) := by
          rw [prodFactor_def, Finset.Icc_self, Finset.prod_singleton]
        rw [hpkk, Nat.succ_sub_one]
    have hratio : scheduleRadius sched.Δ₀ sched.a₁ k ≤
        ν (k + 1) ^ (q_drift + 1) * C_drift_eps := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      have hpow_eq : (ν (k + 1)) ^ (q_drift + 1) / sched.ν₀ ^ (q_drift + 1) =
          (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₁) := by
        dsimp only [ν]
        rw [scheduleMomentum_apply, Real.div_rpow hν0.le (Real.rpow_nonneg hk2.le _),
          div_div, mul_comm _ (sched.ν₀ ^ (q_drift + 1)), ← div_div,
          div_self (Real.rpow_pos_of_pos hν0 _).ne', one_div, ← Real.rpow_mul hk2.le,
          ← Real.rpow_neg hk2.le]
        refine congrArg ((((k + 1 : ℕ) : ℝ) + 1) ^ ·) ?_
        dsimp only [q_drift]
        field_simp [sched.ha₂_pos.ne']
        ring
      have hrpow_ratio : ((k : ℝ) + 1) ^ (-sched.a₁) ≤
          2 ^ sched.a₁ * (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₁) := by
        have h1 : (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₁ ≤
            (2 * ((k : ℝ) + 1)) ^ sched.a₁ :=
          Real.rpow_le_rpow hk2.le (by push_cast; linarith) sched.ha₁_pos.le
        rw [Real.mul_rpow zero_le_two hk1.le] at h1
        rw [Real.rpow_neg hk1.le, Real.rpow_neg hk2.le,
          inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hk1 _)]
        calc (1 : ℝ) = (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₁ *
              ((((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₁)⁻¹ :=
                (mul_inv_cancel₀ (Real.rpow_pos_of_pos hk2 _).ne').symm
          _ ≤ (2 ^ sched.a₁ * ((k : ℝ) + 1) ^ sched.a₁) *
                ((((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₁)⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_nonneg hk2.le _))
          _ = 2 ^ sched.a₁ * ((((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₁)⁻¹ *
                ((k : ℝ) + 1) ^ sched.a₁ := by ring
      calc scheduleRadius sched.Δ₀ sched.a₁ k
          = sched.Δ₀ * ((k : ℝ) + 1) ^ (-sched.a₁) := by
            rw [scheduleRadius_apply, div_eq_mul_inv, Real.rpow_neg hk1.le]
        _ ≤ sched.Δ₀ * (2 ^ sched.a₁ * (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₁)) :=
            mul_le_mul_of_nonneg_left hrpow_ratio hΔ0.le
        _ = (ν (k + 1) ^ (q_drift + 1) / sched.ν₀ ^ (q_drift + 1)) *
              (sched.Δ₀ * 2 ^ sched.a₁) := by rw [hpow_eq]; ring
        _ = ν (k + 1) ^ (q_drift + 1) * C_drift_eps := by
            dsimp only [C_drift_eps]; ring
    have h1ν_le : (1 - ν (k + 1)) * scheduleRadius sched.Δ₀ sched.a₁ k ≤
        scheduleRadius sched.Δ₀ sched.a₁ k :=
      mul_le_of_le_one_left (scheduleRadius_pos hΔ0 sched.a₁ k).le
        (sub_le_self _ (hν_pos (k + 1)).le)
    rw [one_mul, Real.rpow_one]
    linarith only [hsplit, h1ν_le, hratio]
  obtain ⟨Cd, _hCd_nn, hA_drift_le⟩ :=
    ProbabilityTheory.exists_le_mul_rpow_of_contraction_subharmonic hν0 one_pos
      sched.ha₂_pos ha2_lt1 one_pos one_pos hν_eq hA_drift_nn (fun _ ↦ hC_drift_pos.le)
      isBoundedUnder_const (Eventually.of_forall hA_drift_rec)
  have hsum_drift : Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * ((L_grad_f : ℝ) * A_drift k)) := by
    let C_dom : ℝ := (L_grad_f : ℝ) * (sched.Δ₀ * Cd * sched.ν₀ ^ q_drift)
    have hdom_sum :
        Summable (fun k : ℕ ↦ C_dom * ((k : ℝ) + 1) ^ (-(2 * sched.a₁ - sched.a₂))) := by
      have hpoly : Summable (polyStepSize 1 1 (2 * sched.a₁ - sched.a₂)) :=
        (summable_polyStepSize_iff one_pos one_pos).mpr (by linarith)
      refine (hpoly.mul_left C_dom).congr fun k ↦ ?_
      rw [polyStepSize_apply, one_div, Real.rpow_neg (by positivity)]
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
      (scheduleRadius_pos hΔ0 sched.a₁ k).le (mul_nonneg L_grad_f.coe_nonneg (hA_drift_nn k)))
      (fun k ↦ ?_) hdom_sum
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow : scheduleRadius sched.Δ₀ sched.a₁ k * (Cd * ν k ^ q_drift) =
        (sched.Δ₀ * Cd * sched.ν₀ ^ q_drift) *
          ((k : ℝ) + 1) ^ (-(2 * sched.a₁ - sched.a₂)) := by
      rw [scheduleRadius_apply, show ν k = sched.ν₀ / ((k : ℝ) + 1) ^ sched.a₂ from
          scheduleMomentum_apply sched.ν₀ sched.a₂ k,
        Real.div_rpow hν0.le (Real.rpow_nonneg hk1.le _), ← Real.rpow_mul hk1.le]
      have hq_mul : sched.a₂ * q_drift = sched.a₁ - sched.a₂ := by
        dsimp only [q_drift]; field_simp [sched.ha₂_pos.ne']
      rw [hq_mul, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hk1.le, ← Real.rpow_neg hk1.le]
      calc sched.Δ₀ * ((k : ℝ) + 1) ^ (-sched.a₁) *
            (Cd * (sched.ν₀ ^ q_drift * ((k : ℝ) + 1) ^ (-(sched.a₁ - sched.a₂))))
          = (sched.Δ₀ * Cd * sched.ν₀ ^ q_drift) *
              (((k : ℝ) + 1) ^ (-sched.a₁) * ((k : ℝ) + 1) ^ (-(sched.a₁ - sched.a₂))) := by ring
        _ = (sched.Δ₀ * Cd * sched.ν₀ ^ q_drift) *
              ((k : ℝ) + 1) ^ (-(2 * sched.a₁ - sched.a₂)) := by
            rw [← Real.rpow_add hk1]
            exact congrArg (fun e : ℝ ↦ (sched.Δ₀ * Cd * sched.ν₀ ^ q_drift) * ((k : ℝ) + 1) ^ e)
              (by ring)
    calc scheduleRadius sched.Δ₀ sched.a₁ k * ((L_grad_f : ℝ) * A_drift k)
        ≤ scheduleRadius sched.Δ₀ sched.a₁ k * ((L_grad_f : ℝ) * (Cd * ν k ^ q_drift)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hA_drift_le k) L_grad_f.coe_nonneg)
            (scheduleRadius_pos hΔ0 sched.a₁ k).le
      _ = (L_grad_f : ℝ) * (scheduleRadius sched.Δ₀ sched.a₁ k * (Cd * ν k ^ q_drift)) := by ring
      _ = C_dom * ((k : ℝ) + 1) ^ (-(2 * sched.a₁ - sched.a₂)) := by
          rw [hpow]; dsimp only [C_dom]; ring
  -- 3. Martingale noise term: `A_noise k ≤ C_n * ν_k ^ q_noise`.
  let A_noise : ℕ → ℝ := fun k ↦ ∑ s ∈ Finset.Icc 1 k,
    ν s ^ p * prodFactor sched.ν₀ sched.a₂ (s + 1) k ^ p /
      (scheduleBatch sched.N₀ sched.a₃ s : ℝ) ^ (p - 1)
  have hA_noise_nn : ∀ k, 0 ≤ A_noise k := fun k ↦ Finset.sum_nonneg fun s _ ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hν_pos s).le p)
      (Real.rpow_nonneg (prodFactor_nonneg hν1 sched.ha₂_pos.le (s + 1) k) p))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let q_noise : ℝ := (sched.a₂ + sched.a₃) * (p - 1) / sched.a₂
  let C_noise_eps : ℝ := sched.ν₀ ^ (p - (q_noise + 1)) / sched.N₀ ^ (p - 1)
  have hC_noise_pos : 0 < C_noise_eps :=
    div_pos (Real.rpow_pos_of_pos hν0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hA_noise_rec : ∀ k : ℕ,
      A_noise (k + 1) ≤ (1 - 1 * ν (k + 1)) ^ p * A_noise k +
        ν (k + 1) ^ (q_noise + 1) * C_noise_eps := fun k ↦ by
    have hsplit : A_noise (k + 1) = (1 - ν (k + 1)) ^ p * A_noise k +
        ν (k + 1) ^ p / (scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ) ^ (p - 1) := by
      dsimp only [A_noise]
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs1k : s + 1 ≤ k + 1 := Finset.mem_Ico.mp hs |>.2
        rw [← prodFactor_mul_succ hs1k,
          Real.mul_rpow (sub_nonneg.mpr (hν_le1 (k + 1)))
            (prodFactor_nonneg hν1 sched.ha₂_pos.le (s + 1) k)]
        ring
      · rw [prodFactor_succ_self, Real.one_rpow, mul_one]
    have hterm_le :
        ν (k + 1) ^ p / (scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ) ^ (p - 1) ≤
          ν (k + 1) ^ (q_noise + 1) * C_noise_eps := by
      have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      have hN_le : sched.N₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₃ ≤
          (scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ) := le_scheduleBatch_cast (k + 1)
      have hNp_le : (sched.N₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₃) ^ (p - 1) ≤
          (scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow (by positivity) hN_le (sub_nonneg.mpr hp1.le)
      have hNp_pos : 0 < (sched.N₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₃) ^ (p - 1) := by
        positivity
      have hinv : ((scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ) ^ (p - 1))⁻¹ ≤
          ((sched.N₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₃) ^ (p - 1))⁻¹ :=
        inv_anti₀ hNp_pos hNp_le
      have hN_split : (sched.N₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₃) ^ (p - 1) =
          sched.N₀ ^ (p - 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ (sched.a₃ * (p - 1)) := by
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hk2.le _), ← Real.rpow_mul hk2.le]
      have hpow_eq : ν (k + 1) ^ p /
            (sched.N₀ ^ (p - 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ (sched.a₃ * (p - 1))) =
          ν (k + 1) ^ (q_noise + 1) * C_noise_eps := by
        have hνk1 : ν (k + 1) = sched.ν₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₂) := by
          dsimp only [ν]
          rw [scheduleMomentum_apply, div_eq_mul_inv, Real.rpow_neg hk2.le]
        rw [hνk1, Real.mul_rpow hν0.le (Real.rpow_nonneg hk2.le _),
          Real.mul_rpow hν0.le (Real.rpow_nonneg hk2.le _),
          ← Real.rpow_mul hk2.le, ← Real.rpow_mul hk2.le]
        have h1 : (-sched.a₂) * p - sched.a₃ * (p - 1) = (-sched.a₂) * (q_noise + 1) := by
          dsimp only [q_noise]; field_simp [sched.ha₂_pos.ne']; ring
        have h2 : sched.ν₀ ^ p = sched.ν₀ ^ (q_noise + 1) * sched.ν₀ ^ (p - (q_noise + 1)) := by
          rw [← Real.rpow_add hν0]
          exact congrArg (sched.ν₀ ^ ·) (by ring)
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hk2.le]
        have hcomb : (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₂ * p) *
              (((k + 1 : ℕ) : ℝ) + 1) ^ (-(sched.a₃ * (p - 1))) =
            (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₂ * (q_noise + 1)) := by
          rw [← Real.rpow_add hk2]
          exact congrArg ((((k + 1 : ℕ) : ℝ) + 1) ^ ·) (by linarith)
        dsimp only [C_noise_eps]
        calc sched.ν₀ ^ p * (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₂ * p) *
              ((sched.N₀ ^ (p - 1))⁻¹ * (((k + 1 : ℕ) : ℝ) + 1) ^ (-(sched.a₃ * (p - 1))))
            = (sched.ν₀ ^ (q_noise + 1) * sched.ν₀ ^ (p - (q_noise + 1))) *
                ((((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₂ * p) *
                  (((k + 1 : ℕ) : ℝ) + 1) ^ (-(sched.a₃ * (p - 1)))) *
                (sched.N₀ ^ (p - 1))⁻¹ := by rw [← h2]; ring
          _ = sched.ν₀ ^ (q_noise + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-sched.a₂ * (q_noise + 1)) *
                (sched.ν₀ ^ (p - (q_noise + 1)) / sched.N₀ ^ (p - 1)) := by
              rw [hcomb, div_eq_mul_inv]; ring
      calc ν (k + 1) ^ p / (scheduleBatch sched.N₀ sched.a₃ (k + 1) : ℝ) ^ (p - 1)
          ≤ ν (k + 1) ^ p /
              (sched.N₀ * (((k + 1 : ℕ) : ℝ) + 1) ^ sched.a₃) ^ (p - 1) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (hν_pos (k + 1)).le p)
        _ = ν (k + 1) ^ (q_noise + 1) * C_noise_eps := by rw [hN_split, hpow_eq]
    rw [one_mul]
    linarith only [hsplit, hterm_le]
  obtain ⟨Cn, hCn_nn, hA_noise_le⟩ :=
    ProbabilityTheory.exists_le_mul_rpow_of_contraction_subharmonic hν0 one_pos
      sched.ha₂_pos ha2_lt1 one_pos hp0 hν_eq hA_noise_nn (fun _ ↦ hC_noise_pos.le)
      isBoundedUnder_const (Eventually.of_forall hA_noise_rec)
  have hsum_noise : Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * (2 * Real.sqrt 2 * σ₀ * A_noise k ^ (1 / p))) := by
    let expo : ℝ := sched.a₁ + (sched.a₂ + sched.a₃) * (p - 1) / p
    let C_n_dom : ℝ := 2 * Real.sqrt 2 * σ₀ *
      (sched.Δ₀ * Cn ^ (1 / p) * sched.ν₀ ^ (q_noise / p))
    have hdom_sum : Summable (fun k : ℕ ↦ C_n_dom * ((k : ℝ) + 1) ^ (-expo)) := by
      have hpoly : Summable (polyStepSize 1 1 expo) :=
        (summable_polyStepSize_iff one_pos one_pos).mpr hmix_gt
      refine (hpoly.mul_left C_n_dom).congr fun k ↦ ?_
      rw [polyStepSize_apply, one_div, Real.rpow_neg (by positivity)]
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (scheduleRadius_pos hΔ0 sched.a₁ k).le
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hA_noise_nn k) (1 / p)))) (fun k ↦ ?_)
      hdom_sum
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hA_rpow : A_noise k ^ (1 / p) ≤ Cn ^ (1 / p) * ν k ^ (q_noise / p) := by
      have h1 := Real.rpow_le_rpow (hA_noise_nn k) (hA_noise_le k) (one_div_nonneg.mpr hp0.le)
      rw [Real.mul_rpow hCn_nn (Real.rpow_nonneg (hν_pos k).le _),
        ← Real.rpow_mul (hν_pos k).le] at h1
      simpa only [mul_one_div] using h1
    have hpow : scheduleRadius sched.Δ₀ sched.a₁ k * (Cn ^ (1 / p) * ν k ^ (q_noise / p)) =
        (sched.Δ₀ * Cn ^ (1 / p) * sched.ν₀ ^ (q_noise / p)) * ((k : ℝ) + 1) ^ (-expo) := by
      have hrad : scheduleRadius sched.Δ₀ sched.a₁ k =
          sched.Δ₀ * ((k : ℝ) + 1) ^ (-sched.a₁) := by
        rw [scheduleRadius_apply, div_eq_mul_inv, Real.rpow_neg hk1.le]
      have hq_mul : sched.a₂ * (q_noise / p) = (sched.a₂ + sched.a₃) * (p - 1) / p := by
        dsimp only [q_noise]; field_simp [sched.ha₂_pos.ne', hp0.ne']
      have hmom : ν k ^ (q_noise / p) =
          sched.ν₀ ^ (q_noise / p) *
            ((k : ℝ) + 1) ^ (-((sched.a₂ + sched.a₃) * (p - 1) / p)) := by
        rw [show ν k = sched.ν₀ / ((k : ℝ) + 1) ^ sched.a₂ from
            scheduleMomentum_apply sched.ν₀ sched.a₂ k,
          Real.div_rpow hν0.le (Real.rpow_nonneg hk1.le _), ← Real.rpow_mul hk1.le,
          hq_mul, div_eq_mul_inv, ← Real.rpow_neg hk1.le]
      rw [hrad, hmom]
      calc sched.Δ₀ * ((k : ℝ) + 1) ^ (-sched.a₁) *
            (Cn ^ (1 / p) * (sched.ν₀ ^ (q_noise / p) *
              ((k : ℝ) + 1) ^ (-((sched.a₂ + sched.a₃) * (p - 1) / p))))
          = (sched.Δ₀ * Cn ^ (1 / p) * sched.ν₀ ^ (q_noise / p)) *
              (((k : ℝ) + 1) ^ (-sched.a₁) *
                ((k : ℝ) + 1) ^ (-((sched.a₂ + sched.a₃) * (p - 1) / p))) := by ring
        _ = (sched.Δ₀ * Cn ^ (1 / p) * sched.ν₀ ^ (q_noise / p)) *
              ((k : ℝ) + 1) ^ (-expo) := by
            rw [← Real.rpow_add hk1]
            exact congrArg (fun e : ℝ ↦
              (sched.Δ₀ * Cn ^ (1 / p) * sched.ν₀ ^ (q_noise / p)) * ((k : ℝ) + 1) ^ e)
              (by dsimp only [expo]; ring)
    calc scheduleRadius sched.Δ₀ sched.a₁ k * (2 * Real.sqrt 2 * σ₀ * A_noise k ^ (1 / p))
        ≤ scheduleRadius sched.Δ₀ sched.a₁ k *
            (2 * Real.sqrt 2 * σ₀ * (Cn ^ (1 / p) * ν k ^ (q_noise / p))) := by
          gcongr
          exact (scheduleRadius_pos hΔ0 sched.a₁ k).le
      _ = 2 * Real.sqrt 2 * σ₀ *
            (scheduleRadius sched.Δ₀ sched.a₁ k * (Cn ^ (1 / p) * ν k ^ (q_noise / p))) := by
          ring
      _ = C_n_dom * ((k : ℝ) + 1) ^ (-expo) := by rw [hpow]; dsimp only [C_n_dom]; ring
  -- 4. Combine the three summable upper bounds for `k ≥ 1`.
  have hsum_all : Summable (fun k : ℕ ↦
      scheduleRadius sched.Δ₀ sched.a₁ k * prodFactor sched.ν₀ sched.a₂ 1 k * E0 +
        scheduleRadius sched.Δ₀ sched.a₁ k * ((L_grad_f : ℝ) * A_drift k) +
        scheduleRadius sched.Δ₀ sched.a₁ k * (2 * Real.sqrt 2 * σ₀ * A_noise k ^ (1 / p))) :=
    (hsum_init.add hsum_drift).add hsum_noise
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
    (scheduleRadius_pos hΔ0 sched.a₁ (k + 1)).le (integral_nonneg fun _ ↦ norm_nonneg _))
    (fun k ↦ ?_) ((summable_nat_add_iff 1).mpr hsum_all)
  have hb := trackingError_expectation_bound traj hreg hora (Nat.le_add_left 1 k)
  have hΔ_nn : 0 ≤ scheduleRadius sched.Δ₀ sched.a₁ (k + 1) :=
    (scheduleRadius_pos hΔ0 sched.a₁ (k + 1)).le
  have hmul := mul_le_mul_of_nonneg_left hb hΔ_nn
  refine hmul.trans_eq ?_
  dsimp only [E0, A_drift, A_noise, ν]
  ring

end TrackingErrorBoundAndSummability

/-! ### 4. Batch–Momentum–Radius Trade-Off (Remark 3.6) -/

section ScheduleInterplay

/-- **Exponent trade-off equivalence**:
for `1 < p` and `0 ≤ a₃`, `IsScheduleExponents a₁ a₂ a₃ p` holds if and only if
`max (1 / 2) ((2 * p - 1) / (3 * p - 2) - (p - 1) / (3 * p - 2) * a₃) < a₁ ∧ a₁ ≤ 1 ∧`
`max 0 (p * (1 - a₁) / (p - 1) - a₃) < a₂ ∧ a₂ < 2 * a₁ - 1`. -/
theorem isScheduleExponents_iff_split {a₁ a₂ a₃ p : ℝ} (hp : 1 < p) (ha₃ : 0 ≤ a₃) :
    IsScheduleExponents a₁ a₂ a₃ p ↔
      max (1 / 2) ((2 * p - 1) / (3 * p - 2) - (p - 1) / (3 * p - 2) * a₃) < a₁ ∧
        a₁ ≤ 1 ∧
        max 0 (p * (1 - a₁) / (p - 1) - a₃) < a₂ ∧
        a₂ < 2 * a₁ - 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h3p2 : 0 < 3 * p - 2 := by linarith
  rw [isScheduleExponents_iff]
  constructor
  · rintro ⟨ha1_gt, ha1_le, ha2_gt, ha2_lt, _, hmix⟩
    have ha2_lower : p * (1 - a₁) / (p - 1) - a₃ < a₂ := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp1]
      have h1 : p * 1 < p * (a₁ + (a₂ + a₃) * (p - 1) / p) := mul_lt_mul_of_pos_left hmix hp0
      have h2 : p * (a₁ + (a₂ + a₃) * (p - 1) / p) = p * a₁ + (a₂ + a₃) * (p - 1) := by
        field_simp [hp0.ne']
      linarith
    have ha1_lower : (2 * p - 1) / (3 * p - 2) - (p - 1) / (3 * p - 2) * a₃ < a₁ := by
      have h1 : p * (1 - a₁) / (p - 1) - a₃ < 2 * a₁ - 1 := ha2_lower.trans ha2_lt
      have h2 : p * (1 - a₁) - a₃ * (p - 1) < (2 * a₁ - 1) * (p - 1) := by
        have h3 := mul_lt_mul_of_pos_right h1 hp1
        have hl : (p * (1 - a₁) / (p - 1) - a₃) * (p - 1) = p * (1 - a₁) - a₃ * (p - 1) := by
          field_simp [hp1.ne']
        linarith
      have h3 : (2 * p - 1) - (p - 1) * a₃ < (3 * p - 2) * a₁ := by linarith
      have h4 := div_lt_div_of_pos_right h3 h3p2
      have hr : (3 * p - 2) * a₁ / (3 * p - 2) = a₁ := mul_div_cancel_left₀ a₁ h3p2.ne'
      have hl : ((2 * p - 1) - (p - 1) * a₃) / (3 * p - 2) =
          (2 * p - 1) / (3 * p - 2) - (p - 1) / (3 * p - 2) * a₃ := by ring
      linarith
    exact ⟨max_lt ha1_gt ha1_lower, ha1_le, max_lt ha2_gt ha2_lower, ha2_lt⟩
  · rintro ⟨ha1_gt, ha1_le, ha2_gt, ha2_lt⟩
    have ha1_half : 1 / 2 < a₁ := (le_max_left _ _).trans_lt ha1_gt
    have ha2_pos : 0 < a₂ := (le_max_left _ _).trans_lt ha2_gt
    have ha2_lower : p * (1 - a₁) / (p - 1) - a₃ < a₂ := (le_max_right _ _).trans_lt ha2_gt
    have hmix : 1 < a₁ + (a₂ + a₃) * (p - 1) / p := by
      have h1 : p * (1 - a₁) / (p - 1) < a₂ + a₃ := sub_lt_iff_lt_add.mp ha2_lower
      have h2 : p * (1 - a₁) < (a₂ + a₃) * (p - 1) := (div_lt_iff₀ hp1).mp h1
      have h3 : 1 - a₁ < (a₂ + a₃) * (p - 1) / p := (lt_div_iff₀' hp0).mpr h2
      linarith
    exact ⟨ha1_half, ha1_le, ha2_pos, ha2_lt, ha₃, hmix⟩

/-- **Large-batch threshold simplification**: if `1 < p` and `p / (2 * (p - 1)) ≤ a₃`, then
`IsScheduleExponents a₁ a₂ a₃ p` reduces to the `p`-independent window
`1 / 2 < a₁ ∧ a₁ ≤ 1 ∧ 0 < a₂ ∧ a₂ < 2 * a₁ - 1`. -/
theorem isScheduleExponents_of_large_a3 {a₁ a₂ a₃ p : ℝ} (hp : 1 < p)
    (ha₃ : p / (2 * (p - 1)) ≤ a₃) :
    IsScheduleExponents a₁ a₂ a₃ p ↔
      1 / 2 < a₁ ∧ a₁ ≤ 1 ∧ 0 < a₂ ∧ a₂ < 2 * a₁ - 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha3_nn : 0 ≤ a₃ := (div_nonneg hp0.le (by linarith)).trans ha₃
  rw [isScheduleExponents_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, h4, ha3_nn, ?_⟩
    have h1a : 1 - a₁ < 1 / 2 := by linarith
    have hp_prod : p * (1 - a₁) < p * (1 / 2) := mul_lt_mul_of_pos_left h1a hp0
    have ha3_prod : p * (1 / 2) ≤ a₃ * (p - 1) := by
      have h := mul_le_mul_of_nonneg_right ha₃ hp1.le
      have heq : p / (2 * (p - 1)) * (p - 1) = p * (1 / 2) := by
        field_simp [hp1.ne']
      linarith
    have hnum : p * (1 - a₁) < (a₂ + a₃) * (p - 1) := by
      nlinarith
    have hdiv : 1 - a₁ < (a₂ + a₃) * (p - 1) / p := (lt_div_iff₀' hp0).mpr hnum
    linarith

/-- **Universal online/fixed-batch schedule**: `a₁ = 1`, `a₂ ∈ (0, 1)`, `a₃ = 0` satisfies
`IsScheduleExponents 1 a₂ 0 p` for every heavy-tailed moment order `p ∈ (1, 2]`. -/
theorem isScheduleExponents_universal_fixed_batch {a₂ p : ℝ} (ha₂0 : 0 < a₂) (ha₂1 : a₂ < 1)
    (hp1 : 1 < p) :
    IsScheduleExponents 1 a₂ 0 p := by
  rw [isScheduleExponents_iff]
  refine ⟨by norm_num, le_rfl, ha₂0, by linarith, le_rfl, ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpos : 0 < (a₂ + 0) * (p - 1) / p :=
    div_pos (mul_pos (by linarith) (sub_pos.mpr hp1)) hp0
  linarith

end ScheduleInterplay

end Papers.arxiv_2609_30732
