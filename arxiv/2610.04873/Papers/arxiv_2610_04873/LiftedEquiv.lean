module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04873.CarlemanLift
public import Papers.arxiv_2610_04873.ClosedForm

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Equivalence Between the Lifted Riccati Equation and Scalar HJB (Corollary 1 & Remark 1)

This module formalizes Corollary 1 (`\ref{U.cor}`), Remark 1, and Appendix A.2 of
`arXiv:2610.04873v1` (`2026-10-04`): defining $U(x) = 2\Psi(x)^\top\mathbf{\Pi}\mathbf{e}_1 =
2\sum_{k=0}^\infty \pi_k x^{k+1}$, proving the quadratic-form identity
$U(x) = 2x^{-1}\Psi(x)^\top\mathbf{P}\Psi(x)$, establishing both directions of the equivalence
between the lifted Riccati-type equation and the scalar HJB equation (formally and locally
analytically), and proving the closed-loop Lyapunov dissipation identity and local uniqueness of
the positive-diagonal branch against `hjbValueDeriv`.

## Main declarations

* `Papers.«arxiv-2610.04873».liftedU`: the candidate value-function derivative
  `U(x) = 2 ∑_{k=0}^∞ π_k x^{k+1}`.
* `Papers.«arxiv-2610.04873».cor_U_eq_two_inv_x_quad`: `U(x) = 2 x⁻¹ Ψ(x)ᵀ P Ψ(x)` for `x ≠ 0`.
* `Papers.«arxiv-2610.04873».cor_U_powerSeries_iff`: formal power series equivalence between the
  lifted Riccati equation and the scalar HJB equation.
* `Papers.«arxiv-2610.04873».cor_U_forward_analytic`,
  `Papers.«arxiv-2610.04873».cor_U_converse_analytic`: forward and converse analytic bridges.
* `Papers.«arxiv-2610.04873».remark1_lyapunov_and_uniqueness`: closed-loop Lyapunov dissipation
  `U(x)(f(x) + g(x) u*(x)) = -q(x) - r u*(x)^2 ≤ 0` and local equality with `hjbValueDeriv`.

## Source correspondence

* `root.tex`, Section 3 (`\label{HJBCarleman.section}`) and
  Appendix A.2 (`\label{app:proofCor1}`):
  - Corollary `\ref{U.cor}` (`\eqref{U.def}`, `\eqref{U.HJB}`): `liftedU`,
    `cor_U_eq_two_inv_x_quad`, `cor_U_powerSeries_iff`, `cor_U_forward_analytic`,
    `cor_U_converse_analytic`.
  - Remark 1 (`\eqref{VxU.eqn}` and Lyapunov inequality): `remark1_lyapunov_and_uniqueness`.

## Formalization notes

None.
-/

public section

open Filter SequenceSpace Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_04873

section CorollaryAndRemark1

/-- Value gradient candidate `U(x) = 2 Ψ(x)ᵀ Π e₁ = 2 ∑_{k=0}^∞ π_k x^{k+1}`. -/
noncomputable def liftedU (π : ℕ → ℝ) (x : ℝ) : ℝ :=
  2 * ∑' k : ℕ, π k * x ^ (k + 1)

theorem liftedU_def (π : ℕ → ℝ) (x : ℝ) :
    liftedU π x = 2 * ∑' k : ℕ, π k * x ^ (k + 1) :=
  (rfl)

@[simp]
theorem liftedU_zero (π : ℕ → ℝ) : liftedU π 0 = 0 := by
  simp [liftedU_def]

/-- Pointwise quadratic-form representation `U(x) = 2 x⁻¹ Ψ(x)ᵀ P Ψ(x)` for `x ≠ 0` whenever
the lifted quadratic form converges absolutely at `x`. -/
theorem cor_U_eq_two_inv_x_quad {P : ℕ → ℕ → ℝ} {x : ℝ} (hx0 : x ≠ 0)
    (hpP : Summable fun ij : ℕ × ℕ ↦
      ‖P ij.1 ij.2 * carlemanState x ij.1 * carlemanState x ij.2‖) :
    liftedU (piCoeff P) x =
      2 * x⁻¹ *
        ∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.1 * carlemanState x ij.2 := by
  have hpi_sum :
      ∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.1 * carlemanState x ij.2 =
        ∑' k : ℕ, piCoeff P k * x ^ (k + 2) := by
    have hp_eq : Summable fun ij : ℕ × ℕ ↦ ‖P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 2)‖ := by
      refine hpP.congr fun ij ↦ ?_
      rw [mul_assoc, carlemanState_def, carlemanState_def, ← pow_add,
        show ij.1 + 1 + (ij.2 + 1) = ij.1 + ij.2 + 2 by omega]
    have hts : ∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.1 * carlemanState x ij.2 =
        ∑' ij : ℕ × ℕ, P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 2) := by
      refine tsum_congr fun ij ↦ ?_
      rw [mul_assoc, carlemanState_def, carlemanState_def, ← pow_add,
        show ij.1 + 1 + (ij.2 + 1) = ij.1 + ij.2 + 2 by omega]
    rw [hts, summable_prod_of_summable_norm hp_eq]
    refine tsum_congr fun k ↦ ?_
    have hm : ∀ i ∈ Finset.range (k + 1), P i (k - i) * x ^ (i + (k - i) + 2) =
        P i (k - i) * x ^ (k + 2) := fun i hi ↦ by
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      congr 2; omega
    rw [Finset.sum_congr rfl hm, ← Finset.sum_mul, ← piCoeff_def]
  have hterm : ∀ k : ℕ, piCoeff P k * x ^ (k + 1) = x⁻¹ * (piCoeff P k * x ^ (k + 2)) :=
      fun k ↦ by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    calc piCoeff P k * x ^ (k + 1)
        = x⁻¹ * x * (piCoeff P k * x ^ (k + 1)) := by rw [inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ * (piCoeff P k * (x ^ (k + 1) * x)) := by ring
  rw [liftedU_def, hpi_sum]
  simp_rw [hterm, tsum_mul_left]
  ring

/-- **Formal power series equivalence for `U = 2 Ψᵀ Π e₁`**: setting `U_series = 2 X
toeplitzSeries π`, the lifted Riccati equation is algebraically identical to the scalar HJB
equation, and the lifted control matches `-(2r)⁻¹ g U`. -/
theorem cor_U_powerSeries_iff (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) :
    quadSeries (liftedRiccatiMatrix f g q r (carlemanPi π)) =
        TauCeti.taylorSeries q 0 +
          (2 * vecSeries π) * TauCeti.taylorSeries f 0 -
          PowerSeries.C (4 * r)⁻¹ * ((2 * vecSeries π) * TauCeti.taylorSeries g 0) ^ 2 ∧
      -PowerSeries.C r⁻¹ * vecSeries (liftedControlVec π g) =
        -PowerSeries.C (2 * r)⁻¹ * ((2 * vecSeries π) * TauCeti.taylorSeries g 0) := by
  have hf_ts : TauCeti.taylorSeries f 0 = PowerSeries.X * PowerSeries.mk (carlemanF f) := by
    ext n
    rcases n with _ | n
    · simp [TauCeti.coeff_taylorSeries, hf0]
    · simp [TauCeti.coeff_taylorSeries, carlemanF_def, taylorCoeff_def]
  have hq_ts : TauCeti.taylorSeries q 0 =
      PowerSeries.X ^ 2 * PowerSeries.mk (fun k ↦ taylorCoeff q (k + 2)) := by
    ext n
    rcases n with _ | _ | n
    · simp [TauCeti.coeff_taylorSeries, hq0]
    · simp [TauCeti.coeff_taylorSeries, hq1, dslope_same, PowerSeries.coeff_X_pow_mul']
    · rw [show n + 1 + 1 = n + 2 by rfl, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk,
        ← taylorCoeff_def]
  have hg_ts : TauCeti.taylorSeries g 0 = PowerSeries.mk (carlemanG g) := by
    ext n; simp [carlemanG_def, taylorCoeff_def]
  have hr_eq : (PowerSeries.C (4 * r)⁻¹ : PowerSeries ℝ) * (2 : PowerSeries ℝ) ^ 2 =
      PowerSeries.C r⁻¹ := by
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from rfl, ← map_pow, ← map_mul]
    congr 1
    ring
  have hr2_eq : (PowerSeries.C (2 * r)⁻¹ : PowerSeries ℝ) * 2 = PowerSeries.C r⁻¹ := by
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from rfl, ← map_mul]
    congr 1
    ring
  rw [quadSeries_liftedRiccatiMatrix, liftedRiccatiSeries_def, liftedControlVec_def,
    vecSeries_carlemanPi_mul, hf_ts, hq_ts, hg_ts, vecSeries_def, toeplitzSeries_def]
  refine ⟨?_, ?_⟩
  · have hC2 : (2 * (PowerSeries.X * PowerSeries.mk π) * PowerSeries.mk (carlemanG g)) ^ 2 =
        2 ^ 2 * (PowerSeries.X * (PowerSeries.mk π * PowerSeries.mk (carlemanG g))) ^ 2 := by
      ring
    rw [hC2, ← mul_assoc (PowerSeries.C (4 * r)⁻¹), hr_eq]
    ring
  · calc
      -PowerSeries.C r⁻¹ * (PowerSeries.X * PowerSeries.mk π * PowerSeries.mk (carlemanG g)) =
          -(PowerSeries.C (2 * r)⁻¹ * 2) *
            (PowerSeries.X * PowerSeries.mk π * PowerSeries.mk (carlemanG g)) := by
        rw [hr2_eq]
      _ = -PowerSeries.C (2 * r)⁻¹ *
            (2 * (PowerSeries.X * PowerSeries.mk π) * PowerSeries.mk (carlemanG g)) := by
        ring

private lemma taylorSeries_hjbResidual_eq {f g q U : ℝ → ℝ} (r : ℝ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hU : AnalyticAt ℝ U 0) :
    TauCeti.taylorSeries (hjbResidual f g q r U) 0 =
      TauCeti.taylorSeries q 0 + TauCeti.taylorSeries U 0 * TauCeti.taylorSeries f 0 -
        PowerSeries.C (4 * r)⁻¹ *
          (TauCeti.taylorSeries U 0 * TauCeti.taylorSeries g 0) ^ 2 := by
  have hsub_eq : hjbResidual f g q r U =
      (q + U * f) + (fun _ ↦ -(4 * r)⁻¹) * (U * g) ^ 2 := by
    ext y; rw [hjbResidual_def]; simp; ring
  rw [hsub_eq, TauCeti.taylorSeries_add (hq.add (hU.mul hf))
      (analyticAt_const.mul ((hU.mul hg).pow 2)),
    TauCeti.taylorSeries_add hq (hU.mul hf), TauCeti.taylorSeries_mul hU hf,
    TauCeti.taylorSeries_mul analyticAt_const ((hU.mul hg).pow 2),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow (hU.mul hg) 2,
    TauCeti.taylorSeries_mul hU hg]
  ext m; rcases m with _ | m <;> simp [sub_eq_add_neg]

/-- **Forward analytic bridge from lifted Riccati to scalar HJB**: if `π` solves
`liftedRiccatiQuadEq f g q r π` and `|π k| ≤ C * ρ^{-(k+1)}` for `x ∈ (-ρ, ρ)` within the
convergence discs of `f, g, q`, then `U(x) = liftedU π x` solves the scalar HJB equation and
the lifted control matches `-(2r)⁻¹ g(x) U(x)`. -/
theorem cor_U_forward_analytic {f g q : ℝ → ℝ} {r ρ C : ℝ} {π : ℕ → ℝ}
    {pf pg pq : FormalMultilinearSeries ℝ ℝ ℝ} {Rf Rg Rq : ℝ≥0∞}
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hρ : 0 < ρ)
    (hRf : ENNReal.ofReal ρ ≤ Rf) (hRg : ENNReal.ofReal ρ ≤ Rg) (hRq : ENNReal.ofReal ρ ≤ Rq)
    (hpf : HasFPowerSeriesOnBall f pf 0 Rf) (hpg : HasFPowerSeriesOnBall g pg 0 Rg)
    (hpq : HasFPowerSeriesOnBall q pq 0 Rq)
    (hbd : ∀ k : ℕ, |π k| ≤ C * ρ ^ (-(k + 1 : ℤ)))
    (hsol : liftedRiccatiQuadEq f g q r π) :
    (AnalyticAt ℝ (liftedU π) 0 ∧ deriv (liftedU π) 0 = 2 * π 0) ∧
      ∀ x ∈ Set.Ioo (-ρ) ρ,
        HasSum (fun k : ℕ ↦ 2 * π k * x ^ (k + 1)) (liftedU π x) ∧
        hjbResidual f g q r (liftedU π) x = 0 ∧
        -(r⁻¹ * ∑' i : ℕ, liftedControlVec π g i * x ^ (i + 1)) =
          hjbFeedbackFromDeriv g r (liftedU π x) x := by
  have hpU := hasFPowerSeriesOnBall_liftedU_of_bound hρ hbd
  change HasFPowerSeriesOnBall (liftedU π) _ 0 (ENNReal.ofReal ρ) at hpU
  have hderiv0 : deriv (liftedU π) 0 = 2 * π 0 := by
    simpa [FormalMultilinearSeries.coeff_ofScalars] using
      HasFPowerSeriesAt.deriv hpU.hasFPowerSeriesAt
  refine ⟨⟨hpU.analyticAt, hderiv0⟩, fun x hx ↦ ?_⟩
  have hx_lt : ‖x‖ₑ < ENNReal.ofReal ρ := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 (abs_lt.2 hx)
  have hsum_pi : Summable fun k : ℕ ↦ ‖π k * x ^ (k + 1)‖ :=
    summable_tail_of_bound hρ hbd (abs_lt.2 hx)
  have hhas : HasSum (fun k : ℕ ↦ 2 * π k * x ^ (k + 1)) (liftedU π x) := by
    have hm := hsum_pi.of_norm.hasSum.mul_left 2
    exact hm.congr_fun (fun k ↦ by ring)
  have hg_sum := summable_norm_taylorCoeff hpg (hx_lt.trans_le hRg)
  have hg_val := (hasFPowerSeriesOnBall_hasSum_taylorCoeff hpg (hx_lt.trans_le hRg)).tsum_eq
  have hPi_g : ∑' i : ℕ, liftedControlVec π g i * x ^ (i + 1) =
      g x * ∑' k : ℕ, π k * x ^ (k + 1) := by
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_pi hg_sum
    rw [hg_val, mul_comm] at hprod
    rw [hprod]
    refine tsum_congr fun i ↦ ?_
    rw [liftedControlVec_def, matrixTransform_carlemanPi_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    simp only [carlemanG_def]
    rw [show x ^ (i + 1) = x ^ (k + 1) * x ^ (i - k) by rw [← pow_add]; congr 1; omega]
    ring
  have hU_c : ∀ k : ℕ, taylorCoeff (liftedU π) (k + 1) = 2 * π k := fun k ↦ by
    rw [taylorCoeff_eq_of_hasFPowerSeriesAt hpU.hasFPowerSeriesAt (k + 1)]
    simp [FormalMultilinearSeries.coeff_ofScalars]
  have hres_ts : TauCeti.taylorSeries (hjbResidual f g q r (liftedU π)) 0 = 0 := by
    have hts_U : TauCeti.taylorSeries (liftedU π) 0 = 2 * vecSeries π := by
      ext m
      rcases m with _ | k
      · simp
      · simp only [PowerSeries.coeff_ofNat_mul, coeff_succ_vecSeries]
        rw [← taylorCoeff_def, hU_c k]
    rw [taylorSeries_hjbResidual_eq r ⟨pf, Rf, hpf⟩ ⟨pg, Rg, hpg⟩ ⟨pq, Rq, hpq⟩ hpU.analyticAt,
      hts_U, ← (cor_U_powerSeries_iff f g q r π hf0 hq0 hq1).1,
      (quadSeries_eq_zero_iff _).2 ((liftedRiccatiQuadEq_iff f g q r π).1 hsol)]
  have hres_on_ball : hjbResidual f g q r (liftedU π) x = 0 := by
    have hUf_an : AnalyticOnNhd ℝ (liftedU π) (Metric.ball 0 ρ) := by
      intro z hz
      have hz' : z ∈ Metric.eball 0 (ENNReal.ofReal ρ) := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff hρ).2
          (by simpa [Metric.mem_ball, Real.dist_eq] using hz)
      exact (hpU.analyticAt_of_mem hz').congr (by filter_upwards; intro _; rfl)
    have hf_an_ball : AnalyticOnNhd ℝ f (Metric.ball 0 ρ) := fun z hz ↦ by
      have hz' : z ∈ Metric.eball 0 Rf := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.ofReal_lt_ofReal_iff hρ).2
          (by simpa [Metric.mem_ball, Real.dist_eq] using hz)).trans_le hRf
      exact hpf.analyticAt_of_mem hz'
    have hg_an_ball : AnalyticOnNhd ℝ g (Metric.ball 0 ρ) := fun z hz ↦ by
      have hz' : z ∈ Metric.eball 0 Rg := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.ofReal_lt_ofReal_iff hρ).2
          (by simpa [Metric.mem_ball, Real.dist_eq] using hz)).trans_le hRg
      exact hpg.analyticAt_of_mem hz'
    have hq_an_ball : AnalyticOnNhd ℝ q (Metric.ball 0 ρ) := fun z hz ↦ by
      have hz' : z ∈ Metric.eball 0 Rq := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.ofReal_lt_ofReal_iff hρ).2
          (by simpa [Metric.mem_ball, Real.dist_eq] using hz)).trans_le hRq
      exact hpq.analyticAt_of_mem hz'
    have hres_an : AnalyticOnNhd ℝ (hjbResidual f g q r (liftedU π)) (Metric.ball 0 ρ) := by
      intro z hz
      have hz' : hjbResidual f g q r (liftedU π) =
          fun y ↦ liftedU π y * f y - (4 * r)⁻¹ * (liftedU π y * g y) ^ 2 + q y := by
        ext y; exact hjbResidual_def f g q r (liftedU π) y
      rw [hz']
      exact (((hUf_an z hz).mul (hf_an_ball z hz)).sub
        (analyticAt_const.mul (((hUf_an z hz).mul (hg_an_ball z hz)).pow 2))).add
        (hq_an_ball z hz)
    have hgerms : hjbResidual f g q r (liftedU π) =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
      obtain ⟨p_res, hp_res⟩ := hres_an 0 (Metric.mem_ball_self hρ)
      have hpc0 : p_res = 0 := by
        refine FormalMultilinearSeries.ext fun k ↦ ContinuousMultilinearMap.ext fun m ↦ ?_
        have hpk : p_res.coeff k = 0 := by
          rw [← hp_res.coeff_taylorSeries k, hres_ts, map_zero]
        have hm' : p_res k m = (∏ i, m i) * p_res.coeff k := by
          conv_lhs =>
            rw [show m = fun i ↦ m i • (1 : ℝ) by ext i; simp,
              ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
          rfl
        simp [hm', hpk]
      rw [hpc0] at hp_res
      filter_upwards [hp_res.eventually_hasSum] with y hy
      simpa using hy.unique hasSum_zero
    have hx_mem : x ∈ Metric.ball (0 : ℝ) ρ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hx
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hres_an analyticOnNhd_const
      (convex_ball (0 : ℝ) ρ).isPreconnected (Metric.mem_ball_self hρ) hgerms hx_mem
  refine ⟨hhas, hres_on_ball, ?_⟩
  rw [hPi_g, hjbFeedbackFromDeriv_def, liftedU_def]
  ring

/-- **Converse analytic bridge from scalar HJB to lifted Riccati**: if `U` is analytic around `0`
with `U 0 = 0` and solves `hjbResidual f g q r U = 0` near `0`, then `π_k = U_{k+1} / 2` satisfies
`liftedRiccatiQuadEq`. -/
theorem cor_U_converse_analytic {f g q U : ℝ → ℝ} {r : ℝ}
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hU0 : U 0 = 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hU : AnalyticAt ℝ U 0) (hU_hjb : ∀ᶠ x in 𝓝 0, hjbResidual f g q r U x = 0) :
    liftedRiccatiQuadEq f g q r (fun k ↦ taylorCoeff U (k + 1) / 2) := by
  let π : ℕ → ℝ := fun k ↦ taylorCoeff U (k + 1) / 2
  have hU_ts : TauCeti.taylorSeries U 0 = 2 * vecSeries π := by
    ext m
    rcases m with _ | k
    · simp [hU0]
    · simp only [PowerSeries.coeff_ofNat_mul, coeff_succ_vecSeries]
      rw [← taylorCoeff_def]
      dsimp [π]
      ring
  have hres_ts : TauCeti.taylorSeries (hjbResidual f g q r U) 0 = 0 := by
    have h0 : hjbResidual f g q r U =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) := hU_hjb
    rw [TauCeti.taylorSeries_congr h0, TauCeti.taylorSeries_const (0 : ℝ), map_zero]
  have hcor := (cor_U_powerSeries_iff f g q r π hf0 hq0 hq1).1
  have hts_calc := taylorSeries_hjbResidual_eq r hf hg hq hU
  rw [hU_ts, hres_ts] at hts_calc
  rw [← hts_calc] at hcor
  exact (liftedRiccatiQuadEq_iff f g q r π).2 ((quadSeries_eq_zero_iff _).1 hcor)

/-- **Lyapunov inequality and uniqueness of the positive-diagonal branch**: under the standing
assumptions, any solution `π` of `liftedRiccatiQuadEq` with `π 0 > 0` and geometric coefficient
bound produces `U(x) = liftedU π x` satisfying the Lyapunov dissipation identity
`U(x)(f(x) + g(x) u*(x)) = -q(x) - r u*(x)^2 ≤ 0` and agreeing locally with `hjbValueDeriv`. -/
theorem remark1_lyapunov_and_uniqueness {f g q : ℝ → ℝ} {r ρ C : ℝ} {π : ℕ → ℝ}
    {pf pg pq : FormalMultilinearSeries ℝ ℝ ℝ} {Rf Rg Rq : ℝ≥0∞}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0) (hπ0 : 0 < π 0) (hρ : 0 < ρ)
    (hRf : ENNReal.ofReal ρ ≤ Rf) (hRg : ENNReal.ofReal ρ ≤ Rg) (hRq : ENNReal.ofReal ρ ≤ Rq)
    (hpf : HasFPowerSeriesOnBall f pf 0 Rf) (hpg : HasFPowerSeriesOnBall g pg 0 Rg)
    (hpq : HasFPowerSeriesOnBall q pq 0 Rq)
    (hq_nn_ball : ∀ x ∈ Set.Ioo (-ρ) ρ, 0 ≤ q x)
    (hbd : ∀ k : ℕ, |π k| ≤ C * ρ ^ (-(k + 1 : ℤ)))
    (hsol : liftedRiccatiQuadEq f g q r π) :
    (liftedU π =ᶠ[𝓝 0] hjbValueDeriv f g q r) ∧
      ∀ x ∈ Set.Ioo (-ρ) ρ,
        let uStar := -(r⁻¹ * ∑' i : ℕ, liftedControlVec π g i * x ^ (i + 1))
        liftedU π x * (f x + g x * uStar) = -(q x + r * uStar ^ 2) ∧
          liftedU π x * (f x + g x * uStar) ≤ 0 := by
  have hfor := cor_U_forward_analytic hf0 hq0 hq1 hρ hRf hRg hRq hpf hpg hpq hbd hsol
  have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Set.Ioo (-ρ) ρ := Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ
  have hU_hjb : ∀ᶠ x in 𝓝 0, hjbResidual f g q r (liftedU π) x = 0 :=
    hnhds.mono fun x hx ↦ (hfor.2 x hx).2.1
  have hq_nn : ∀ᶠ x in 𝓝 0, 0 ≤ q x := hnhds.mono hq_nn_ball
  have hU_dpos : 0 < deriv (liftedU π) 0 := by rw [hfor.1.2]; linarith
  have huniq := (exists_unique_hjbResidual_pos_deriv_at_zero hr hf0 hq0 hq1 hq2 hg0
    ⟨pf, Rf, hpf⟩ ⟨pg, Rg, hpg⟩ ⟨pq, Rq, hpq⟩ hq_nn).2
    (AnalyticAt.differentiableAt hfor.1.1) hU_dpos hU_hjb
  refine ⟨huniq, fun x hx ↦ ?_⟩
  have hx_prop := hfor.2 x hx
  have hres0 := hx_prop.2.1
  have hu := hx_prop.2.2
  have hr0 : r ≠ 0 := hr.ne'
  have hlyap : liftedU π x *
        (f x + g x * -(r⁻¹ * ∑' i : ℕ, liftedControlVec π g i * x ^ (i + 1))) =
      -(q x + r * (-(r⁻¹ * ∑' i : ℕ, liftedControlVec π g i * x ^ (i + 1))) ^ 2) := by
    rw [hu, hjbFeedbackFromDeriv_def]
    rw [hjbResidual_def] at hres0
    field_simp [hr0] at hres0 ⊢
    linarith
  refine ⟨hlyap, ?_⟩
  rw [hlyap]
  exact neg_nonpos.2 (add_nonneg (hq_nn_ball x hx) (mul_nonneg hr.le (sq_nonneg _)))

end CorollaryAndRemark1

end Papers.arxiv_2610_04873
