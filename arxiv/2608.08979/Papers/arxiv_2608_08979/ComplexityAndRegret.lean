module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspar Robert, Gianluca Bianchin, "Direct
   Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback",
   arXiv:2608.08979, https://arxiv.org/abs/2608.08979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08979/README.md.
-/

public import Papers.arxiv_2608_08979.DirectSearchTV

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iteration Complexity and Instantaneous Local Regret

Formalization of Sections 3.2–3.4 of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`):

* Average combined drift and oracle error `ℰ_T = (2 D_T + 2 B_T) / T`.
* Constant probing-ratio iteration complexity (Theorem 3.2,
  `\eqref{eq:constant_delta}`), achievable resolution bound (`\eqref{eq:resolution_constant}`), and
  uniform-bound example (Example 3.3,
  `\eqref{eq:d_plus_b_bound_constant_delta}`).
* Diminishing probing-ratio iteration complexity (Theorem 3.4),
  implicit resolution verification (Remark 3.5),
  uniform-bound example (Example 3.6, unlabelled, `\eqref{eq:d_plus_b_upper_bound_diminishing}`),
  and asymptotic exact stationarity (Corollary 3.7).
* Instantaneous local regret `ℛ_1^{even}(T)` and its constant- and diminishing-probing bounds
  (Proposition 3.8).

## Main declarations

* `Papers.arxiv_2608_08979.avgDriftAndOracleError`: `ℰ_T = (2 D_T + 2 B_T) / T`.
* `Papers.arxiv_2608_08979.constProbingRatio`: `4 ε / (3 √(2 π p) L_{∇Φ})`
  (`\eqref{eq:constant_delta}`).
* `Papers.arxiv_2608_08979.two_point_const_complexity`: Theorem 3.2.
* `Papers.arxiv_2608_08979.two_point_diminishing_complexity`: Theorem 3.4.
* `Papers.arxiv_2608_08979.resolution_diminishing_verification`: Remark 3.5.
* `Papers.arxiv_2608_08979.two_point_diminishing_asymptotic`: Corollary 3.7.
* `Papers.arxiv_2608_08979.instantaneousLocalRegretEven`,
  `Papers.arxiv_2608_08979.instantaneousLocalRegretEven_const_le`,
  `Papers.arxiv_2608_08979.instantaneousLocalRegretEven_diminishing_le`: Proposition 3.8.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2608_08979

/-! ### Average Combined Error and Constant Probing Ratio -/

section Helpers

/-- Average combined temporal drift and oracle inexactness `ℰ_T = (2 D_T + 2 B_T) / T`. -/
def avgDriftAndOracleError {E : Type*} (Φ Φtilde : ℕ → E → ℝ) (T : ℕ) : ℝ :=
  (2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) / (T : ℝ)

/-- Defining formula for `avgDriftAndOracleError`. -/
theorem avgDriftAndOracleError_def {E : Type*} (Φ Φtilde : ℕ → E → ℝ) (T : ℕ) :
    avgDriftAndOracleError Φ Φtilde T =
      (2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) / (T : ℝ) := rfl

/-- Nonnegativity of `avgDriftAndOracleError`. -/
theorem avgDriftAndOracleError_nonneg {E : Type*} [Nonempty E]
    (Φ Φtilde : ℕ → E → ℝ) (T : ℕ) :
    0 ≤ avgDriftAndOracleError Φ Φtilde T :=
  div_nonneg (add_nonneg (mul_nonneg (by norm_num) (cumDrift_nonneg Φ T))
    (mul_nonneg (by norm_num) (cumOracleError_nonneg Φ Φtilde T))) (Nat.cast_nonneg T)

/-- Constant probing ratio `δ = 4 ε / (3 √(2 π p) L_{∇Φ})`. -/
def constProbingRatio (p : ℕ) (LGrad ε : ℝ) : ℝ :=
  4 * ε / (3 * √(2 * Real.pi * p) * LGrad)

/-- Defining formula for `constProbingRatio`. -/
theorem constProbingRatio_def (p : ℕ) (LGrad ε : ℝ) :
    constProbingRatio p LGrad ε = 4 * ε / (3 * √(2 * Real.pi * p) * LGrad) := rfl

/-- Positivity of `constProbingRatio` for `p ≠ 0`, `0 < LGrad`, and `0 < ε`. -/
theorem constProbingRatio_pos {p : ℕ} [NeZero p] {LGrad ε : ℝ}
    (hL : 0 < LGrad) (hε : 0 < ε) : 0 < constProbingRatio p LGrad ε := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [constProbingRatio_def]
  positivity

end Helpers

/-! ### Constant Probing-Ratio Complexity (Theorem 3.2) -/

section ConstantProbing

/-- Iteration complexity of the two-point direct-search method with constant probing ratio
`δ = 4 ε / (3 √(2 π p) L_{∇Φ})`. -/
theorem two_point_const_complexity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ} (hL_pos : 0 < LGrad)
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 < ε)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hE : avgDriftAndOracleError Φ Φtilde T ≤ ε ^ 2 / (9 * Real.pi * p * LGrad))
    (hT_ge : 9 * Real.pi * p * LGrad * (Φ 0 u₀ - Φlow) / ε ^ 2 ≤ (T : ℝ)) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u)
          u₀ (fun _ ↦ constProbingRatio p LGrad ε) v t ω)‖ ∂P) ≤ ε := by
  let δc := constProbingRatio p LGrad ε
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hsq_sq : √(2 * Real.pi * p) ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
  have hδc_pos : 0 < δc := constProbingRatio_pos hL_pos hε
  have hT_pos : (0 : ℝ) < T := by positivity
  have hcard : ((evenIndices T).card : ℝ) = (T : ℝ) / 2 := by
    rw [card_evenIndices]
    have h2 : 2 * (T / 2) = T := Nat.two_mul_div_two_of_even hTeven
    have h2r : (2 : ℝ) * ((T / 2 : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast h2
    linarith
  have hsum_δ : ∑ _t ∈ evenIndices T, δc = (T : ℝ) / 2 * δc := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum_δsq : ∑ _t ∈ evenIndices T, δc ^ 2 = (T : ℝ) / 2 * δc ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum_pos : 0 < ∑ _t ∈ evenIndices T, δc := by
    rw [hsum_δ]; positivity
  have hmin := two_point_tv_inexact_min hSmooth hLow hd_bdd hΦtilde_cont hb_bdd u₀
    (fun _ ↦ hδc_pos.le) hv_meas hv_indep hv_law hTeven hT hsum_pos
  rw [hsum_δ, hsum_δsq] at hmin
  have hsplit : (√(2 * Real.pi * p) / ((T : ℝ) / 2 * δc)) *
      (Φ 0 u₀ - Φlow + (LGrad / 4) * ((T : ℝ) / 2 * δc ^ 2) + 2 * cumDrift Φ T +
        2 * cumOracleError Φ Φtilde T) =
      √(2 * Real.pi * p) * (2 * (Φ 0 u₀ - Φlow) / (δc * T)) +
        √(2 * Real.pi * p) * ((LGrad / 4) * δc) +
        √(2 * Real.pi * p) * (2 * avgDriftAndOracleError Φ Φtilde T / δc) := by
    rw [avgDriftAndOracleError_def]
    field_simp
    ring
  have hterm2 : √(2 * Real.pi * p) * ((LGrad / 4) * δc) = ε / 3 := by
    dsimp only [δc, constProbingRatio]
    field_simp
  have hterm3 : √(2 * Real.pi * p) * (2 * avgDriftAndOracleError Φ Φtilde T / δc) ≤ ε / 3 := by
    have hmul : √(2 * Real.pi * p) * (2 * avgDriftAndOracleError Φ Φtilde T / δc) =
        3 * Real.pi * p * LGrad * avgDriftAndOracleError Φ Φtilde T / ε := by
      dsimp only [δc, constProbingRatio]
      field_simp
      rw [hsq_sq]
      ring
    rw [hmul, div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 3)]
    have hE' : 3 * Real.pi * p * LGrad * avgDriftAndOracleError Φ Φtilde T ≤
        3 * Real.pi * p * LGrad * (ε ^ 2 / (9 * Real.pi * p * LGrad)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have hsimp : 3 * Real.pi * p * LGrad * (ε ^ 2 / (9 * Real.pi * p * LGrad)) = ε ^ 2 / 3 := by
      field_simp
      ring
    nlinarith [hE', hsimp]
  have hterm1 : √(2 * Real.pi * p) * (2 * (Φ 0 u₀ - Φlow) / (δc * T)) ≤ ε / 3 := by
    have hmul : √(2 * Real.pi * p) * (2 * (Φ 0 u₀ - Φlow) / (δc * T)) =
        3 * Real.pi * p * LGrad * (Φ 0 u₀ - Φlow) / ((T : ℝ) * ε) := by
      dsimp only [δc, constProbingRatio]
      field_simp
      rw [hsq_sq]
      ring
    rw [hmul, div_le_iff₀ (mul_pos hT_pos hε)]
    have hT_mul : 9 * Real.pi * p * LGrad * (Φ 0 u₀ - Φlow) ≤ (T : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hT_ge
    nlinarith
  linarith

/-- Achievable resolution bound under constant probing: if
`T ≥ 9 π p L_{∇Φ} gap / ε^2` with `0 < ε` and `0 < T`, then
`√(9 π p L_{∇Φ} gap / T) ≤ ε`. -/
theorem constant_resolution_lower_bound {p : ℕ} {LGrad gap ε : ℝ} {T : ℕ}
    (hε : 0 < ε) (hT : 0 < (T : ℝ))
    (hT_ge : 9 * Real.pi * (p : ℝ) * LGrad * gap / ε ^ 2 ≤ (T : ℝ)) :
    √(9 * Real.pi * (p : ℝ) * LGrad * gap / (T : ℝ)) ≤ ε := by
  have h1 : 9 * Real.pi * (p : ℝ) * LGrad * gap ≤ (T : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp hT_ge
  have h2 : 9 * Real.pi * (p : ℝ) * LGrad * gap / (T : ℝ) ≤ ε ^ 2 :=
    (div_le_iff₀ hT).mpr (by linarith)
  exact Real.sqrt_le_iff.mpr ⟨hε.le, h2⟩

/-- Uniform-bound estimate for `avgDriftAndOracleError`: if `d_t ≤ d` and `b_t ≤ b` for all `t`,
then `ℰ_T ≤ 2 d + 2 b`. -/
theorem avgDriftAndOracleError_le_of_uniform {E : Type*}
    {Φ Φtilde : ℕ → E → ℝ} {d b : ℝ} (hd_nonneg : 0 ≤ d) (hb_nonneg : 0 ≤ b)
    (hd : ∀ t, oneStepDrift Φ t ≤ d) (hb : ∀ t, oracleError Φ Φtilde t ≤ b) (T : ℕ) :
    avgDriftAndOracleError Φ Φtilde T ≤ 2 * d + 2 * b := by
  rw [avgDriftAndOracleError_def]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [cumDrift_def, cumOracleError_def]
    linarith
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hD : cumDrift Φ T ≤ (T : ℝ) * d := by
      rw [cumDrift_def]
      calc
        ∑ t ∈ Finset.range T, oneStepDrift Φ t ≤ ∑ _t ∈ Finset.range T, d :=
          Finset.sum_le_sum fun t _ ↦ hd t
        _ = (T : ℝ) * d := by simp
    have hB : cumOracleError Φ Φtilde T ≤ (T : ℝ) * b := by
      rw [cumOracleError_def]
      calc
        ∑ t ∈ Finset.range T, oracleError Φ Φtilde t ≤ ∑ _t ∈ Finset.range T, b :=
          Finset.sum_le_sum fun t _ ↦ hb t
        _ = (T : ℝ) * b := by simp
    rw [div_le_iff₀ hT_pos]
    nlinarith

/-- Uniform-bound sufficient condition for constant-probing complexity: `d_t ≤ d`, `b_t ≤ b`, and
`d + b ≤ ε^2 / (18 π p L_{∇Φ})` imply `ℰ_T ≤ ε^2 / (9 π p L_{∇Φ})`. -/
theorem avgDriftAndOracleError_const_of_uniform {E : Type*}
    {Φ Φtilde : ℕ → E → ℝ} {d b ε LGrad : ℝ} {p : ℕ}
    (hd_nonneg : 0 ≤ d) (hb_nonneg : 0 ≤ b)
    (hd : ∀ t, oneStepDrift Φ t ≤ d) (hb : ∀ t, oracleError Φ Φtilde t ≤ b)
    (hdb : d + b ≤ ε ^ 2 / (18 * Real.pi * p * LGrad)) (T : ℕ) :
    avgDriftAndOracleError Φ Φtilde T ≤ ε ^ 2 / (9 * Real.pi * p * LGrad) := by
  have h1 := avgDriftAndOracleError_le_of_uniform hd_nonneg hb_nonneg hd hb T
  have h2 : 2 * d + 2 * b ≤ ε ^ 2 / (9 * Real.pi * p * LGrad) := by
    have hdb2 := mul_le_mul_of_nonneg_left hdb (by norm_num : (0 : ℝ) ≤ 2)
    refine hdb2.trans_eq' (by ring) |>.trans_eq ?_
    ring
  exact h1.trans h2

end ConstantProbing

/-! ### Diminishing Probing-Ratio Complexity and Asymptotics (Theorem 3.4 & Corollary 3.7) -/

section DiminishingProbing

private lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / Real.exp 1 := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hx hexp)
  rw [Real.log_div hx.ne' hexp.ne', Real.log_exp] at h
  linarith

private lemma log_div_antitoneOn_exp_one :
    AntitoneOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici (Real.exp 1)) := by
  have hmono : MonotoneOn (fun x : ℝ ↦ -(Real.log x / x)) (Set.Ici (Real.exp 1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1))
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      exact ((Real.continuousAt_log hx_pos.ne').div
        continuousAt_id hx_pos.ne').neg.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
      exact ((Real.differentiableAt_log hx_pos.ne').div
        differentiableAt_id hx_pos.ne').neg.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
      have hd_log : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx_pos.ne'
      have hd_div : HasDerivAt (fun y : ℝ ↦ Real.log y / y)
          ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
        hd_log.div (hasDerivAt_id x) hx_pos.ne'
      have hderiv : deriv (fun y : ℝ ↦ -(Real.log y / y)) x =
          -((x⁻¹ * x - Real.log x * 1) / x ^ 2) := by
        simpa using hd_div.neg.deriv
      rw [hderiv, inv_mul_cancel₀ hx_pos.ne', mul_one]
      have hlog_ge : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hx.le
      have hnum : 0 ≤ -(1 - Real.log x) := by linarith
      rw [← neg_div]
      exact div_nonneg hnum (sq_nonneg x)
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (hmono hx hy hxy)

/-- Auxiliary analytic bound: if `M > 0`, `T > 0`, and `M^2 (log M)^2 ≤ T`, then
`log T / √T ≤ 4 / M`. -/
lemma log_div_sqrt_le_of_mul_log_le {M T : ℝ} (hM : 0 < M) (hT_pos : 0 < T)
    (hT_log : M ^ 2 * (Real.log M) ^ 2 ≤ T) :
    Real.log T / √T ≤ 4 / M := by
  by_cases hM_le : M ≤ 2 * Real.exp 1
  · have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr hT_pos
    have hlog_sqrt : Real.log (√T) ≤ √T / Real.exp 1 := log_le_div_exp_one hsqrt_pos
    have hlog_T : Real.log T = 2 * Real.log (√T) := by
      have hsq : √T ^ 2 = T := Real.sq_sqrt hT_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have hdiv1 : Real.log T / √T ≤ 2 / Real.exp 1 := by
      rw [hlog_T, div_le_iff₀ hsqrt_pos]
      have h2 : 2 * Real.log (√T) ≤ 2 * (√T / Real.exp 1) := by linarith
      linarith [show 2 / Real.exp 1 * √T = 2 * (√T / Real.exp 1) by ring]
    have hdiv2 : 2 / Real.exp 1 ≤ 4 / M := by
      rw [div_le_div_iff₀ (Real.exp_pos 1) hM]
      linarith
    exact hdiv1.trans hdiv2
  · have hM_gt : 2 * Real.exp 1 < M := lt_of_not_ge hM_le
    have hlogM_gt : 1 < Real.log M := by
      have hexp_lt : Real.exp 1 < M := by linarith [Real.exp_pos 1]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have hs0_ge : Real.exp 1 ≤ M * Real.log M := by
      nlinarith [Real.exp_pos 1]
    have hs_ge_s0 : M * Real.log M ≤ √T := by
      have hsq : (M * Real.log M) ^ 2 ≤ T := by
        simpa [mul_pow] using hT_log
      exact Real.le_sqrt_of_sq_le hsq
    have hs_ge_exp : Real.exp 1 ≤ √T := hs0_ge.trans hs_ge_s0
    have hanti := log_div_antitoneOn_exp_one hs0_ge hs_ge_exp hs_ge_s0
    have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr hT_pos
    have hlog_T : Real.log T = 2 * Real.log (√T) := by
      have hsq : √T ^ 2 = T := Real.sq_sqrt hT_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      ring
    have hdiv1 : Real.log T / √T ≤ 2 * (Real.log (M * Real.log M) / (M * Real.log M)) := by
      rw [hlog_T, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hanti (by norm_num)
    have hlog_mul : Real.log (M * Real.log M) = Real.log M + Real.log (Real.log M) :=
      Real.log_mul hM.ne' (by linarith)
    have hloglog : Real.log (Real.log M) ≤ Real.log M / Real.exp 1 :=
      log_le_div_exp_one (by linarith)
    have hbound2 : Real.log (M * Real.log M) / (M * Real.log M) ≤ 2 / M := by
      rw [hlog_mul, div_le_div_iff₀ (mul_pos hM (by linarith)) hM]
      have hexp1 : 1 ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hll : Real.log (Real.log M) ≤ Real.log M := by
        calc
          Real.log (Real.log M) ≤ Real.log M / Real.exp 1 := hloglog
          _ ≤ Real.log M / 1 := div_le_div_of_nonneg_left (by linarith) (by positivity) hexp1
          _ = Real.log M := div_one _
      nlinarith
    have hdiv2 : 2 * (Real.log (M * Real.log M) / (M * Real.log M)) ≤ 4 / M := by
      calc
        2 * (Real.log (M * Real.log M) / (M * Real.log M)) ≤ 2 * (2 / M) := by linarith
        _ = 4 / M := by ring
    exact hdiv1.trans hdiv2

/-- Iteration complexity of the two-point direct-search method with diminishing probing ratio
`δ_t = 1 / √(t + 1)`. -/
theorem two_point_diminishing_complexity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 < ε)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hE : avgDriftAndOracleError Φ Φtilde T ≤
      ε / (2 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ)))
    (hT_gap : 2 * Real.pi * p * (√2 + 1) ^ 2 *
      (4 * (Φ 0 u₀ - Φlow) + LGrad) ^ 2 / ε ^ 2 ≤ (T : ℝ))
    (hT_log : 8 * Real.pi * p * (√2 + 1) ^ 2 * LGrad ^ 2 / ε ^ 2 *
      (Real.log (2 * (√2 + 1) * √(2 * Real.pi * p) * LGrad / ε)) ^ 2 ≤ (T : ℝ)) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u)
          u₀ diminishingRatio v t ω)‖ ∂P) ≤ ε := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < √2 + 1 := by positivity
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hL_nonneg : 0 ≤ LGrad := (hSmooth 0).nonneg
  have hgap_nonneg : 0 ≤ Φ 0 u₀ - Φlow := sub_nonneg.mpr (hLow 0 u₀)
  have hsum_pos : 0 < ∑ t ∈ evenIndices T, diminishingRatio t :=
    lt_of_lt_of_le (by positivity) (sum_diminishingRatio_ge hTeven hT)
  have hmin := two_point_tv_inexact_min hSmooth hLow hd_bdd hΦtilde_cont hb_bdd u₀
    diminishingRatio_nonneg hv_meas hv_indep hv_law hTeven hT hsum_pos
  have hsum_ge := sum_diminishingRatio_ge hTeven hT
  have hsum_sq := sum_diminishingRatio_sq_le hT
  have hnum_nonneg : 0 ≤ Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
      2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T := by
    have hD := cumDrift_nonneg Φ T
    have hB := cumOracleError_nonneg Φ Φtilde T
    have hs : 0 ≤ ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hden_le : √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t ≤
      √(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ) := by
    have hinv : (∑ t ∈ evenIndices T, diminishingRatio t)⁻¹ ≤
        (√(T : ℝ) / (√2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) hsum_ge
    calc
      √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t
          = √(2 * Real.pi * p) * (∑ t ∈ evenIndices T, diminishingRatio t)⁻¹ := div_eq_mul_inv _ _
      _ ≤ √(2 * Real.pi * p) * (√(T : ℝ) / (√2 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hsq_pos.le
      _ = √(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ) := by field_simp
  have hsplit1 : (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t) *
      (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) ≤
      (√(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ)) *
        (Φ 0 u₀ - Φlow + (LGrad / 4) * (1 + (1 / 2) * Real.log T) +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) := by
    have h1 := mul_le_mul_of_nonneg_right hden_le hnum_nonneg
    have h2 : Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T ≤
        Φ 0 u₀ - Φlow + (LGrad / 4) * (1 + (1 / 2) * Real.log T) +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T := by
      nlinarith [hsum_sq, hL_nonneg]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hdecomp : (√(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ)) *
      (Φ 0 u₀ - Φlow + (LGrad / 4) * (1 + (1 / 2) * Real.log T) +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) =
      √(2 * Real.pi * p) * (√2 + 1) * (4 * (Φ 0 u₀ - Φlow) + LGrad) / (4 * √(T : ℝ)) +
      √(2 * Real.pi * p) * (√2 + 1) * (LGrad / 8) * (Real.log T / √(T : ℝ)) +
      √(2 * Real.pi * p) * (√2 + 1) * avgDriftAndOracleError Φ Φtilde T * √(T : ℝ) := by
    rw [avgDriftAndOracleError_def]
    have hsq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    field_simp
    rw [hsq]
    ring
  have hterm1 : √(2 * Real.pi * p) * (√2 + 1) * (4 * (Φ 0 u₀ - Φlow) + LGrad) / (4 * √(T : ℝ)) ≤
      ε / 4 := by
    have hsq : (√(2 * Real.pi * p) * (√2 + 1) * (4 * (Φ 0 u₀ - Φlow) + LGrad) / ε) ^ 2 ≤
        (T : ℝ) := by
      have hsq2 : √(2 * Real.pi * p) ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
      calc
        (√(2 * Real.pi * p) * (√2 + 1) * (4 * (Φ 0 u₀ - Φlow) + LGrad) / ε) ^ 2
            = 2 * Real.pi * p * (√2 + 1) ^ 2 * (4 * (Φ 0 u₀ - Φlow) + LGrad) ^ 2 / ε ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, hsq2]
        _ ≤ (T : ℝ) := hT_gap
    have hle_sqrt := Real.le_sqrt_of_sq_le hsq
    rw [div_le_iff₀ (by positivity)]
    have h1 : √(2 * Real.pi * p) * (√2 + 1) * (4 * (Φ 0 u₀ - Φlow) + LGrad) ≤ √(T : ℝ) * ε :=
      (div_le_iff₀ hε).mp hle_sqrt
    linarith
  have hterm2 : √(2 * Real.pi * p) * (√2 + 1) * (LGrad / 8) * (Real.log T / √(T : ℝ)) ≤ ε / 4 := by
    rcases eq_or_lt_of_le hL_nonneg with rfl | hL_pos
    · simp only [zero_div, mul_zero, zero_mul]
      linarith
    · let M : ℝ := 2 * (√2 + 1) * √(2 * Real.pi * p) * LGrad / ε
      have hM_pos : 0 < M := by positivity
      have hM_sq : M ^ 2 * (Real.log M) ^ 2 ≤ (T : ℝ) := by
        have hsq2 : √(2 * Real.pi * p) ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
        have heq : M ^ 2 = 8 * Real.pi * p * (√2 + 1) ^ 2 * LGrad ^ 2 / ε ^ 2 := by
          dsimp only [M]
          rw [div_pow, mul_pow, mul_pow, mul_pow, hsq2]
          ring
        rw [heq]
        exact hT_log
      have hlog_le := log_div_sqrt_le_of_mul_log_le hM_pos hT_pos hM_sq
      have hcoeff : √(2 * Real.pi * p) * (√2 + 1) * (LGrad / 8) = M * ε / 16 := by
        dsimp only [M]
        field_simp
        ring
      rw [hcoeff]
      calc
        M * ε / 16 * (Real.log T / √(T : ℝ)) ≤ M * ε / 16 * (4 / M) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ε / 4 := by field_simp; ring
  have hterm3 : √(2 * Real.pi * p) * (√2 + 1) * avgDriftAndOracleError Φ Φtilde T * √(T : ℝ) ≤
      ε / 2 := by
    have hmul : √(2 * Real.pi * p) * (√2 + 1) * avgDriftAndOracleError Φ Φtilde T * √(T : ℝ) ≤
        √(2 * Real.pi * p) * (√2 + 1) *
          (ε / (2 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ))) * √(T : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hsqrtT_pos.le
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    refine hmul.trans_eq ?_
    field_simp
  linarith

/-- Uniform-bound sufficient condition for diminishing-probing complexity: `d_t ≤ d`, `b_t ≤ b`,
and `d + b ≤ ε / (4 √(2 π p) (√2 + 1) √T)` imply `ℰ_T ≤ ε / (2 √(2 π p) (√2 + 1) √T)`. -/
theorem avgDriftAndOracleError_diminishing_of_uniform {E : Type*}
    {Φ Φtilde : ℕ → E → ℝ} {d b ε : ℝ} {p T : ℕ}
    (hd_nonneg : 0 ≤ d) (hb_nonneg : 0 ≤ b)
    (hd : ∀ t, oneStepDrift Φ t ≤ d) (hb : ∀ t, oracleError Φ Φtilde t ≤ b)
    (hdb : d + b ≤ ε / (4 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ))) :
    avgDriftAndOracleError Φ Φtilde T ≤
      ε / (2 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ)) := by
  have h1 := avgDriftAndOracleError_le_of_uniform hd_nonneg hb_nonneg hd hb T
  have h2 : 2 * d + 2 * b ≤ ε / (2 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ)) := by
    have hdb2 := mul_le_mul_of_nonneg_left hdb (by norm_num : (0 : ℝ) ≤ 2)
    have hrhs : 2 * (ε / (4 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ))) =
        ε / (2 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ)) := by
      let c : ℝ := √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ)
      have hc4 : 4 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ) = 4 * c := by
        dsimp only [c]; ring
      have hc2 : 2 * √(2 * Real.pi * p) * (√2 + 1) * √(T : ℝ) = 2 * c := by
        dsimp only [c]; ring
      rw [hc4, hc2]
      by_cases hc : c = 0
      · simp [hc]
      · field_simp
        ring
    linarith
  exact h1.trans h2

private lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / √(T : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ᶠ T : ℕ in atTop, 0 ≤ Real.log (T : ℝ) / √(T : ℝ) ∧
      Real.log (T : ℝ) / √(T : ℝ) ≤ 4 / (T : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    constructor
    · exact div_nonneg (Real.log_nonneg hT_ge1) (Real.sqrt_nonneg _)
    · have h4_pos : (0 : ℝ) < (T : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT_pos _
      have hlog4 := log_le_div_exp_one h4_pos
      have hlog_eq : Real.log (T : ℝ) = 4 * Real.log ((T : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow hT_pos]
        ring
      have hsq_eq : (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = √(T : ℝ) := by
        rw [← Real.rpow_add hT_pos, Real.sqrt_eq_rpow]
        norm_num
      have hexp1 : 1 ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h1 : Real.log (T : ℝ) ≤ 4 * (T : ℝ) ^ (1 / 4 : ℝ) := by
        have hle : Real.log ((T : ℝ) ^ (1 / 4 : ℝ)) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
          calc
            Real.log ((T : ℝ) ^ (1 / 4 : ℝ)) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / Real.exp 1 := hlog4
            _ ≤ (T : ℝ) ^ (1 / 4 : ℝ) / 1 :=
              div_le_div_of_nonneg_left h4_pos.le one_pos hexp1
            _ = (T : ℝ) ^ (1 / 4 : ℝ) := div_one _
        linarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hT_pos) h4_pos]
      calc
        Real.log (T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) ≤
            (4 * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 h4_pos.le
        _ = 4 * √(T : ℝ) := by rw [mul_assoc, hsq_eq]
  have hzero : Tendsto (fun T : ℕ ↦ 4 / (T : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
    have hrpow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hrpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun T : ℕ ↦ Real.log (Real.log (T : ℝ)) / Real.log (T : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ᶠ T : ℕ in atTop, 0 ≤ Real.log (Real.log (T : ℝ)) / Real.log (T : ℝ) ∧
      Real.log (Real.log (T : ℝ)) / Real.log (T : ℝ) ≤
        2 / (Real.log (T : ℝ)) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with T hT
    have hT_ge3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    have hexp1_le : Real.exp 1 ≤ 3 := by
      have hneg : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      have hpos10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
        rw [Real.exp_neg] at hneg
        have he : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
        have hmul : (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) ≤ 1 := by
          calc
            (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) ≤
                (Real.exp (1 / 10 : ℝ))⁻¹ * Real.exp (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right hneg he.le
            _ = 1 := inv_mul_cancel₀ he.ne'
        linarith
      have hpow : Real.exp (1 / 10 : ℝ) ^ 10 ≤ (10 / 9 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hpos10 10
      have hexp10 : Real.exp (1 / 10 : ℝ) ^ 10 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp10] at hpow
      norm_num at hpow
      linarith
    have hlog_ge1 : 1 ≤ Real.log (T : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hexp1_le.trans hT_ge3)
    have hlog_pos : 0 < Real.log (T : ℝ) := by linarith
    have hsq_pos : 0 < √(Real.log (T : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hlog_sq := log_le_div_exp_one hsq_pos
    have hexp1 : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    constructor
    · exact div_nonneg (Real.log_nonneg hlog_ge1) hlog_pos.le
    · have hll : Real.log (Real.log (T : ℝ)) = 2 * Real.log (√(Real.log (T : ℝ))) := by
        have hsq : √(Real.log (T : ℝ)) ^ 2 = Real.log (T : ℝ) := Real.sq_sqrt hlog_pos.le
        conv_lhs => rw [← hsq, Real.log_pow]
        ring
      have h1 : Real.log (Real.log (T : ℝ)) ≤ 2 * √(Real.log (T : ℝ)) := by
        have hle : Real.log (√(Real.log (T : ℝ))) ≤ √(Real.log (T : ℝ)) := by
          calc
            Real.log (√(Real.log (T : ℝ))) ≤ √(Real.log (T : ℝ)) / Real.exp 1 := hlog_sq
            _ ≤ √(Real.log (T : ℝ)) / 1 := div_le_div_of_nonneg_left hsq_pos.le one_pos hexp1
            _ = √(Real.log (T : ℝ)) := div_one _
        linarith
      rw [← Real.sqrt_eq_rpow, div_le_div_iff₀ hlog_pos hsq_pos]
      have hsq_mul : √(Real.log (T : ℝ)) * √(Real.log (T : ℝ)) = Real.log (T : ℝ) :=
        Real.mul_self_sqrt hlog_pos.le
      calc
        Real.log (Real.log (T : ℝ)) * √(Real.log (T : ℝ)) ≤
            (2 * √(Real.log (T : ℝ))) * √(Real.log (T : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hsq_pos.le
        _ = 2 * Real.log (T : ℝ) := by rw [mul_assoc, hsq_mul]
  have hzero : Tendsto (fun T : ℕ ↦ 2 / (Real.log (T : ℝ)) ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
    have hlog_T : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ)) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_T
    exact tendsto_const_nhds.div_atTop hrpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Resolution-curve verification for diminishing probing: for any `C > 0`, `LGrad > 0`, and
`p ≥ 1`, choosing `ε(T) = c √(p / T) log T` with `c` sufficiently large ensures
`√(C p / T) log (LGrad √p / ε(T)) ≤ ε(T)` for all sufficiently large `T`. -/
theorem resolution_diminishing_verification {p : ℕ} [NeZero p] {C LGrad : ℝ}
    (hC : 0 < C) (hL : 0 < LGrad) :
    ∃ c > 0, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      0 < c * √((p : ℝ) / (T : ℝ)) * Real.log (T : ℝ) ∧
        √(C * (p : ℝ) / (T : ℝ)) *
            Real.log (LGrad * √(p : ℝ) / (c * √((p : ℝ) / (T : ℝ)) * Real.log (T : ℝ))) ≤
          c * √((p : ℝ) / (T : ℝ)) * Real.log (T : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hC_pos : 0 < √C := Real.sqrt_pos.mpr hC
  let c : ℝ := max 1 (√C)
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc_ge : √C ≤ c := le_max_right _ _
  have hten : Tendsto (fun T : ℕ ↦
      Real.log (LGrad * √(T : ℝ) / (c * Real.log (T : ℝ))) / Real.log (T : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
    have hlog_T : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhalf : Tendsto (fun T : ℕ ↦
        (1 / 2 : ℝ) + (Real.log (LGrad / c) / Real.log (T : ℝ) -
          Real.log (Real.log (T : ℝ)) / Real.log (T : ℝ)))
        atTop (nhds (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun T : ℕ ↦ Real.log (LGrad / c) / Real.log (T : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_T
      have h2 := tendsto_log_log_div_log_atTop
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (h1.sub h2)
    refine hhalf.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with T hT
    have hT_gt1 : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
    have hT_pos : (0 : ℝ) < T := by linarith
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT_gt1
    have hnum_eq : LGrad * √(T : ℝ) / (c * Real.log (T : ℝ)) =
        (LGrad / c) * (√(T : ℝ) / Real.log (T : ℝ)) := by ring
    rw [hnum_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_div (Real.sqrt_pos.mpr hT_pos).ne' hlog_pos.ne',
      Real.sqrt_eq_rpow, Real.log_rpow hT_pos]
    field_simp
    ring
  have hev : ∀ᶠ T : ℕ in atTop,
      Real.log (LGrad * √(T : ℝ) / (c * Real.log (T : ℝ))) / Real.log (T : ℝ) ≤ 1 :=
    hten.eventually (ge_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨c, hc_pos, max 3 T₁, fun T hT ↦ ?_⟩
  let ε : ℝ := c * √((p : ℝ) / (T : ℝ)) * Real.log (T : ℝ)
  have hT3 : 3 ≤ T := (le_max_left 3 T₁).trans hT
  have hT_gt1 : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos hT_gt1
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨hε_pos, ?_⟩
  have hratio : LGrad * √(p : ℝ) / ε = LGrad * √(T : ℝ) / (c * Real.log (T : ℝ)) := by
    dsimp only [ε]
    rw [Real.sqrt_div hp_pos.le]
    field_simp
  have hlog_ratio := hT₁ T ((le_max_right 3 T₁).trans hT)
  have hlog_le : Real.log (LGrad * √(p : ℝ) / ε) ≤ Real.log (T : ℝ) := by
    rw [hratio]
    exact (div_le_one hlog_pos).mp hlog_ratio
  have hsq_eq : √(C * (p : ℝ) / (T : ℝ)) = √C * √((p : ℝ) / (T : ℝ)) := by
    rw [mul_div_assoc, Real.sqrt_mul hC.le]
  rw [hsq_eq]
  have h1 : √C * √((p : ℝ) / (T : ℝ)) * Real.log (LGrad * √(p : ℝ) / ε) ≤
      c * √((p : ℝ) / (T : ℝ)) * Real.log (T : ℝ) := by
    rcases le_or_gt (Real.log (LGrad * √(p : ℝ) / ε)) 0 with hneg | hpos
    · have hle0 : √C * √((p : ℝ) / (T : ℝ)) * Real.log (LGrad * √(p : ℝ) / ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      exact hle0.trans hε_pos.le
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hc_ge (by positivity)) hlog_le
        hpos.le (by positivity)
  simpa only [ε] using h1

/-- Asymptotic stationarity with diminishing probing: if `ℰ_T √T → 0` as `T → +∞` over even
horizons `T ≥ 2`, then `min_{t ∈ [T]_2} E[‖∇Φ_t(u_t)‖] → 0`. -/
theorem two_point_diminishing_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    (hE_vanish : Tendsto (fun T : ℕ ↦ avgDriftAndOracleError Φ Φtilde T * √(T : ℝ))
      atTop (nhds 0)) :
    Tendsto (fun T : ℕ ↦ if hT : 2 ≤ T then
        (evenIndices T).inf' (evenIndices_nonempty hT)
          (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u)
            u₀ diminishingRatio v t ω)‖ ∂P)
      else 0) (atTop ⊓ Filter.principal {T : ℕ | Even T}) (nhds 0) := by
  let f : ℕ → ℝ := fun T ↦ if hT : 2 ≤ T then
    (evenIndices T).inf' (evenIndices_nonempty hT)
      (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u)
        u₀ diminishingRatio v t ω)‖ ∂P)
    else 0
  let c : ℝ := √(2 * Real.pi * p) * (√2 + 1)
  let g : ℕ → ℝ := fun T ↦ c * ((Φ 0 u₀ - Φlow) / √(T : ℝ) +
    (LGrad / 4) * (1 + (1 / 2) * Real.log (T : ℝ)) / √(T : ℝ) +
    avgDriftAndOracleError Φ Φtilde T * √(T : ℝ))
  have hg_tendsto : Tendsto g atTop (nhds 0) := by
    have hsqrt_atTop : Tendsto (fun T : ℕ ↦ √(T : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun T : ℕ ↦ (Φ 0 u₀ - Φlow) / √(T : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have ht2 : Tendsto (fun T : ℕ ↦
        (LGrad / 4) * (1 + (1 / 2) * Real.log (T : ℝ)) / √(T : ℝ)) atTop (nhds 0) := by
      have hinv : Tendsto (fun T : ℕ ↦ (LGrad / 4) / √(T : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsqrt_atTop
      have hlog_div : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / √(T : ℝ)) atTop (nhds 0) :=
        tendsto_log_div_sqrt_atTop
      have hcomb : Tendsto (fun T : ℕ ↦
          (LGrad / 4) / √(T : ℝ) + (LGrad / 8) * (Real.log (T : ℝ) / √(T : ℝ)))
          atTop (nhds 0) := by
        simpa using hinv.add (tendsto_const_nhds.mul hlog_div)
      refine hcomb.congr ?_
      intro T
      ring
    have hsum : Tendsto (fun T : ℕ ↦ (Φ 0 u₀ - Φlow) / √(T : ℝ) +
        (LGrad / 4) * (1 + (1 / 2) * Real.log (T : ℝ)) / √(T : ℝ) +
        avgDriftAndOracleError Φ Φtilde T * √(T : ℝ)) atTop (nhds 0) := by
      simpa using (ht1.add ht2).add hE_vanish
    simpa [g] using tendsto_const_nhds.mul hsum
  have hf_bound : ∀ᶠ T in atTop ⊓ Filter.principal {T : ℕ | Even T}, 0 ≤ f T ∧ f T ≤ g T := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 2] with T hT hTeven
    dsimp only [f]
    simp only [hT, ↓reduceDIte]
    constructor
    · refine Finset.le_inf' _ _ fun t _ ↦ ?_
      exact integral_nonneg fun _ ↦ norm_nonneg _
    · have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
      have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
      have hT_pos : (0 : ℝ) < T := by positivity
      have hL_nonneg : 0 ≤ LGrad := (hSmooth 0).nonneg
      have hsum_pos : 0 < ∑ t ∈ evenIndices T, diminishingRatio t :=
        lt_of_lt_of_le (by positivity) (sum_diminishingRatio_ge hTeven hT)
      have hmin := two_point_tv_inexact_min hSmooth hLow hd_bdd hΦtilde_cont hb_bdd u₀
        diminishingRatio_nonneg hv_meas hv_indep hv_law hTeven hT hsum_pos
      have hsum_ge := sum_diminishingRatio_ge hTeven hT
      have hsum_sq := sum_diminishingRatio_sq_le hT
      have hnum_nonneg : 0 ≤ Φ 0 u₀ - Φlow +
          (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T := by
        have hD := cumDrift_nonneg Φ T
        have hB := cumOracleError_nonneg Φ Φtilde T
        have hs : 0 ≤ ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [hLow 0 u₀]
      have hden_le : √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t ≤
          c / √(T : ℝ) := by
        have hinv : (∑ t ∈ evenIndices T, diminishingRatio t)⁻¹ ≤
            (√(T : ℝ) / (√2 + 1))⁻¹ :=
          inv_anti₀ (by positivity) hsum_ge
        calc
          √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t
              = √(2 * Real.pi * p) * (∑ t ∈ evenIndices T, diminishingRatio t)⁻¹ :=
                div_eq_mul_inv _ _
          _ ≤ √(2 * Real.pi * p) * (√(T : ℝ) / (√2 + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hsq_pos.le
          _ = c / √(T : ℝ) := by dsimp only [c]; field_simp
      have h1 := mul_le_mul_of_nonneg_right hden_le hnum_nonneg
      have h2 : Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
            2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T ≤
          Φ 0 u₀ - Φlow + (LGrad / 4) * (1 + (1 / 2) * Real.log T) +
            2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T := by
        nlinarith [hsum_sq, hL_nonneg]
      have h3 := (hmin.trans h1).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      refine h3.trans_eq ?_
      dsimp only [g]
      rw [avgDriftAndOracleError_def]
      have hsq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      field_simp
      rw [hsq]
      ring
  have hg_inf : Tendsto g (atTop ⊓ Filter.principal {T : ℕ | Even T}) (nhds 0) :=
    hg_tendsto.mono_left inf_le_left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_inf
    (hf_bound.mono fun _ h ↦ h.1) (hf_bound.mono fun _ h ↦ h.2)

end DiminishingProbing

/-! ### Instantaneous Local Regret (Proposition 3.8) -/

section LocalRegret

/-- Instantaneous local regret over even iterates `ℛ_1^{even}(T) = ∑_{t ∈ [T]_2} E[‖∇Φ_t(u_t)‖^2]`.
-/
def instantaneousLocalRegretEven {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) (T : ℕ) : ℝ :=
  ∑ t ∈ evenIndices T,
    ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ^ 2 ∂P

/-- Defining formula for `instantaneousLocalRegretEven`. -/
theorem instantaneousLocalRegretEven_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) (T : ℕ) :
    instantaneousLocalRegretEven gradΦ Φtilde u₀ δ v P T =
      ∑ t ∈ evenIndices T,
        ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ^ 2 ∂P := rfl

private lemma instantaneousLocalRegretEven_le_sum_grad {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin p)} {δ : ℕ → ℝ}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {G : ℝ} (hG_bound : ∀ t u, ‖gradΦ t u‖ ≤ G)
    (hgrad_meas : ∀ t, Measurable fun ω ↦ ‖gradΦ t (twoPointDSIterate
      (fun s (_ : Ω) u ↦ Φtilde s u) u₀ δ v t ω)‖)
    (T : ℕ) :
    instantaneousLocalRegretEven gradΦ Φtilde u₀ δ v P T ≤
      G * ∑ t ∈ evenIndices T,
        ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P := by
  rw [instantaneousLocalRegretEven_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  let f : Ω → ℝ := fun ω ↦ ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖
  have hf_int : Integrable f P := by
    refine Integrable.of_bound (hgrad_meas t).aestronglyMeasurable G (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hG_bound t _
  have hsq_int : Integrable (fun ω ↦ f ω ^ 2) P := by
    have hG_nonneg : 0 ≤ G := (norm_nonneg (gradΦ t u₀)).trans (hG_bound t u₀)
    refine Integrable.of_bound ((hgrad_meas t).pow_const 2).aestronglyMeasurable (G ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (gradΦ t
      (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω))]) (hG_bound t _)
  have hmono : ∫ ω, f ω ^ 2 ∂P ≤ ∫ ω, G * f ω ∂P := by
    refine integral_mono hsq_int (hf_int.const_mul G) fun ω ↦ ?_
    have hle : f ω ≤ G := hG_bound t _
    have hnn : 0 ≤ f ω := norm_nonneg _
    nlinarith
  simpa only [integral_const_mul] using hmono

private lemma measurable_twoPointDSIterate_det {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hv_meas : ∀ k, Measurable (v k)) :
    ∀ t, Measurable (twoPointDSIterate (fun s (_ : Ω) u ↦ Φtilde s u) u₀ δ v t) := by
  let Φtilde' : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ := fun s _ u ↦ Φtilde s u
  have heven : ∀ k, Measurable (twoPointDSEven Φtilde' u₀ δ v k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have huplus : Measurable fun ω ↦
          twoPointDSEven Φtilde' u₀ δ v k ω + δ (2 * k) • v k ω :=
        ih.add ((hv_meas k).const_smul (δ (2 * k)))
      have hle : MeasurableSet {ω | Φtilde (2 * k + 1)
          (twoPointDSEven Φtilde' u₀ δ v k ω + δ (2 * k) • v k ω) ≤
          Φtilde (2 * k) (twoPointDSEven Φtilde' u₀ δ v k ω)} :=
        measurableSet_le ((hΦtilde_cont (2 * k + 1)).measurable.comp huplus)
          ((hΦtilde_cont (2 * k)).measurable.comp ih)
      exact Measurable.ite hle huplus ih
  intro t
  by_cases hmod : t % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have heq : twoPointDSIterate Φtilde' u₀ δ v (2 * k) = twoPointDSEven Φtilde' u₀ δ v k :=
      funext fun ω ↦ twoPointDSIterate_two_mul Φtilde' u₀ δ v k ω
    rw [heq]
    exact heven k
  · have hodd : t = 2 * (t / 2) + 1 := by omega
    have heq : twoPointDSIterate Φtilde' u₀ δ v t =
        fun ω ↦ twoPointDSEven Φtilde' u₀ δ v (t / 2) ω + δ (2 * (t / 2)) • v (t / 2) ω := by
      funext ω
      conv_lhs => rw [hodd]
      rw [twoPointDSIterate_two_mul_add_one, twoPointDSIterate_two_mul]
    rw [heq]
    exact (heven (t / 2)).add ((hv_meas (t / 2)).const_smul (δ (2 * (t / 2))))

/-- Instantaneous local regret bound with constant probing: under `‖∇Φ_t(u)‖ ≤ G` and
`δ_t ≡ δ > 0`,
`ℛ_1^{even}(T) ≤ G √(2 π p) ((Φ_0(u_0) - Φ_low + 2 D_T + 2 B_T) / δ + (L_{∇Φ} / 8) T δ)`. -/
theorem instantaneousLocalRegretEven_const_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow G : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (hG_pos : 0 < G) (hG_bound : ∀ t u, ‖gradΦ t u‖ ≤ G)
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {δc : ℝ} (hδc : 0 < δc)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) :
    instantaneousLocalRegretEven gradΦ Φtilde u₀ (fun _ ↦ δc) v P T ≤
      G * √(2 * Real.pi * p) * ((Φ 0 u₀ - Φlow + 2 * cumDrift Φ T +
        2 * cumOracleError Φ Φtilde T) / δc + (LGrad / 8) * (T : ℝ) * δc) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hgrad_meas : ∀ t, Measurable fun ω ↦ ‖gradΦ t (twoPointDSIterate
      (fun s (_ : Ω) u ↦ Φtilde s u) u₀ (fun _ ↦ δc) v t ω)‖ := fun t ↦
    ((hSmooth t).continuous_grad.measurable.comp
      (measurable_twoPointDSIterate_det hΦtilde_cont u₀ _ hv_meas t)).norm
  have hreg_le := instantaneousLocalRegretEven_le_sum_grad (P := P) hG_bound hgrad_meas T
  have hbound := two_point_tv_inexact_bound hSmooth hLow hd_bdd hΦtilde_cont hb_bdd u₀
    (fun _ ↦ hδc.le) hv_meas hv_indep hv_law hTeven
  have hcard : ((evenIndices T).card : ℝ) = (T : ℝ) / 2 := by
    rw [card_evenIndices]
    have h2 : 2 * (T / 2) = T := Nat.two_mul_div_two_of_even hTeven
    have h2r : (2 : ℝ) * ((T / 2 : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast h2
    linarith
  have hsum_δsq : ∑ _t ∈ evenIndices T, δc ^ 2 = (T : ℝ) / 2 * δc ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum_lhs : ∑ t ∈ evenIndices T, δc * ∫ ω, ‖gradΦ t
      (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ (fun _ ↦ δc) v t ω)‖ ∂P =
      δc * ∑ t ∈ evenIndices T, ∫ ω, ‖gradΦ t
        (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ (fun _ ↦ δc) v t ω)‖ ∂P := by
    rw [Finset.mul_sum]
  rw [hsum_lhs, hsum_δsq] at hbound
  have hsum_grad : ∑ t ∈ evenIndices T, ∫ ω, ‖gradΦ t
      (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ (fun _ ↦ δc) v t ω)‖ ∂P ≤
      √(2 * Real.pi * p) * ((Φ 0 u₀ - Φlow + 2 * cumDrift Φ T +
        2 * cumOracleError Φ Φtilde T) / δc + (LGrad / 8) * (T : ℝ) * δc) := by
    have hmul := mul_le_mul_of_nonneg_left hbound hsq_pos.le
    have h1 : √(2 * Real.pi * p) * ((1 / √(2 * Real.pi * p)) * (δc * ∑ t ∈ evenIndices T,
        ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀
          (fun _ ↦ δc) v t ω)‖ ∂P)) =
        δc * ∑ t ∈ evenIndices T, ∫ ω, ‖gradΦ t (twoPointDSIterate
          (fun s _ u ↦ Φtilde s u) u₀ (fun _ ↦ δc) v t ω)‖ ∂P := by
      rw [← mul_assoc, mul_one_div_cancel hsq_pos.ne', one_mul]
    rw [h1] at hmul
    rw [← mul_le_mul_iff_of_pos_left hδc]
    refine hmul.trans_eq ?_
    field_simp
    ring
  calc
    instantaneousLocalRegretEven gradΦ Φtilde u₀ (fun _ ↦ δc) v P T
        ≤ G * ∑ t ∈ evenIndices T, ∫ ω, ‖gradΦ t
          (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ (fun _ ↦ δc) v t ω)‖ ∂P := hreg_le
    _ ≤ G * (√(2 * Real.pi * p) * ((Φ 0 u₀ - Φlow + 2 * cumDrift Φ T +
          2 * cumOracleError Φ Φtilde T) / δc + (LGrad / 8) * (T : ℝ) * δc)) :=
        mul_le_mul_of_nonneg_left hsum_grad hG_pos.le
    _ = G * √(2 * Real.pi * p) * ((Φ 0 u₀ - Φlow + 2 * cumDrift Φ T +
          2 * cumOracleError Φ Φtilde T) / δc + (LGrad / 8) * (T : ℝ) * δc) := by ring

/-- Instantaneous local regret bound with constant probing choice `δ = constProbingRatio p LGrad ε`,
giving `O(T ε + p (1 + D_T + B_T) / ε)`. -/
theorem instantaneousLocalRegretEven_const_choice_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow G ε : ℝ} (hL : 0 < LGrad) (hε : 0 < ε)
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (hG_pos : 0 < G) (hG_bound : ∀ t u, ‖gradΦ t u‖ ≤ G)
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) :
    instantaneousLocalRegretEven gradΦ Φtilde u₀
        (fun _ ↦ constProbingRatio p LGrad ε) v P T ≤
      G * ((1 / 6 : ℝ) * (T : ℝ) * ε +
        (3 / 2 : ℝ) * Real.pi * (p : ℝ) * LGrad *
          (Φ 0 u₀ - Φlow + 2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) / ε) := by
  have hbase := instantaneousLocalRegretEven_const_le hSmooth hLow hd_bdd hG_pos hG_bound
    hΦtilde_cont hb_bdd u₀ (constProbingRatio_pos (p := p) hL hε) hv_meas hv_indep hv_law hTeven
  refine hbase.trans_eq ?_
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsq_sq : √(2 * Real.pi * p) ^ 2 = 2 * Real.pi * p :=
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * p)
  rw [constProbingRatio_def]
  field_simp
  rw [hsq_sq]
  ring

/-- Instantaneous local regret bound with diminishing probing: under `‖∇Φ_t(u)‖ ≤ G` and
`δ_t = 1 / √(t + 1)`,
`ℛ_1^{even}(T) ≤ G √(2 π p T) (Φ_0(u_0) - Φ_low + (L_{∇Φ} / 4) (1 + log T) + 2 D_T + 2 B_T)`
for even `T ≥ 2`. -/
theorem instantaneousLocalRegretEven_diminishing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow G : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (hG_pos : 0 < G) (hG_bound : ∀ t u, ‖gradΦ t u‖ ≤ G)
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T) :
    instantaneousLocalRegretEven gradΦ Φtilde u₀ diminishingRatio v P T ≤
      G * √(2 * Real.pi * p * (T : ℝ)) * (Φ 0 u₀ - Φlow +
        (LGrad / 4) * (1 + Real.log (T : ℝ)) +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hgrad_meas : ∀ t, Measurable fun ω ↦ ‖gradΦ t (twoPointDSIterate
      (fun s (_ : Ω) u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ := fun t ↦
    ((hSmooth t).continuous_grad.measurable.comp
      (measurable_twoPointDSIterate_det hΦtilde_cont u₀ _ hv_meas t)).norm
  have hreg_le := instantaneousLocalRegretEven_le_sum_grad (P := P) hG_bound hgrad_meas T
  have hbound := two_point_tv_inexact_bound hSmooth hLow hd_bdd hΦtilde_cont hb_bdd u₀
    diminishingRatio_nonneg hv_meas hv_indep hv_law hTeven
  have hsum_le_sqrt : ∑ t ∈ evenIndices T, ∫ ω, ‖gradΦ t
      (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P ≤
      √(T : ℝ) * ∑ t ∈ evenIndices T, diminishingRatio t * ∫ ω, ‖gradΦ t
        (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := (mem_evenIndices_iff_of_even hTeven).mp ht |>.2
    have hle_T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht_lt
    have hδ_ge : 1 / √(T : ℝ) ≤ diminishingRatio t := by
      rw [diminishingRatio_def, one_div_le_one_div hsqrtT_pos (Real.sqrt_pos.mpr (by positivity))]
      exact Real.sqrt_le_sqrt hle_T
    have hI_nonneg : 0 ≤ ∫ ω, ‖gradΦ t
        (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    calc
      ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u)
          u₀ diminishingRatio v t ω)‖ ∂P
          = √(T : ℝ) * (1 / √(T : ℝ)) * ∫ ω, ‖gradΦ t
            (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P := by
          rw [mul_one_div_cancel hsqrtT_pos.ne', one_mul]
      _ ≤ √(T : ℝ) * diminishingRatio t * ∫ ω, ‖gradΦ t
            (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P := by
          refine mul_le_mul_of_nonneg_right ?_ hI_nonneg
          exact mul_le_mul_of_nonneg_left hδ_ge hsqrtT_pos.le
      _ = √(T : ℝ) * (diminishingRatio t * ∫ ω, ‖gradΦ t
            (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P) := by
          ring
  have hsum_sq := sum_diminishingRatio_sq_le hT
  have hlog_ge : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hlog_le : 1 + (1 / 2 : ℝ) * Real.log (T : ℝ) ≤ 1 + Real.log (T : ℝ) := by linarith
  have hL_nonneg : 0 ≤ LGrad := (hSmooth 0).nonneg
  have hbound_prod : ∑ t ∈ evenIndices T, diminishingRatio t * ∫ ω, ‖gradΦ t
      (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P ≤
      √(2 * Real.pi * p) * (Φ 0 u₀ - Φlow + (LGrad / 4) * (1 + Real.log (T : ℝ)) +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) := by
    rw [one_div, inv_mul_le_iff₀ hsq_pos] at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hsq_pos.le)
    have hsq_comb : ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 ≤ 1 + Real.log (T : ℝ) :=
      hsum_sq.trans hlog_le
    nlinarith
  have hsqrt_mul : √(2 * Real.pi * p * (T : ℝ)) = √(2 * Real.pi * p) * √(T : ℝ) :=
    Real.sqrt_mul (by positivity) (T : ℝ)
  calc
    instantaneousLocalRegretEven gradΦ Φtilde u₀ diminishingRatio v P T
        ≤ G * ∑ t ∈ evenIndices T, ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u)
          u₀ diminishingRatio v t ω)‖ ∂P := hreg_le
    _ ≤ G * (√(T : ℝ) * ∑ t ∈ evenIndices T, diminishingRatio t * ∫ ω, ‖gradΦ t
          (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ diminishingRatio v t ω)‖ ∂P) :=
        mul_le_mul_of_nonneg_left hsum_le_sqrt hG_pos.le
    _ ≤ G * (√(T : ℝ) * (√(2 * Real.pi * p) * (Φ 0 u₀ - Φlow +
          (LGrad / 4) * (1 + Real.log (T : ℝ)) +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T))) := by
        refine mul_le_mul_of_nonneg_left ?_ hG_pos.le
        exact mul_le_mul_of_nonneg_left hbound_prod hsqrtT_pos.le
    _ = G * √(2 * Real.pi * p * (T : ℝ)) * (Φ 0 u₀ - Φlow +
          (LGrad / 4) * (1 + Real.log (T : ℝ)) +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) := by
        rw [hsqrt_mul]; ring

end LocalRegret

end Papers.arxiv_2608_08979

end
