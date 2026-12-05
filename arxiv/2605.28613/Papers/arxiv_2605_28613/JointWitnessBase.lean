module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.Approximation
public import Papers.arxiv_2605_28613.Stability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic and Integral Bounds for Joint Witness (`arXiv:2605.28613`)

Shared numeric, logarithmic, cube-root, and `tNPlus` / `tNId` / `t2Id` bounds supporting the
unified non-vacuity witness in `JointWitnessRegimes` and `JointWitness`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2605_28613

/-- Top-2 projection of a `3`-vector `![a, b, c]`. -/
theorem top2_eig_eq {lams : Fin 3 → ℝ} (a b c : ℝ) (h : lams = ![a, b, c]) :
    (fun j : Fin 2 ↦ lams (Fin.castLE (by omega) j)) = ![a, b] := by
  ext j; fin_cases j <;> simp [h]

/-- Top-2 nonnegative projection of a `3`-vector `![a, b, c]` with `0 ≤ a, b`. -/
theorem top2_pos_eig_eq {lams : Fin 3 → ℝ} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : lams = ![a, b, c]) :
    (fun j : Fin 2 ↦ max (lams (Fin.castLE (by omega) j)) 0) = ![a, b] := by
  ext j; fin_cases j <;> simp [h, ha, hb]

/-- Upper cube-root bound from `a ≤ b^3`. -/
theorem rpow_third_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b ^ 3) :
    a ^ ((1 : ℝ) / 3) ≤ b := by
  by_contra hlt; push Not at hlt
  have hp := pow_lt_pow_left₀ hlt hb (by decide : 3 ≠ 0)
  have h3 := rpow_one_div_pow_nat (N := 3) ha (by decide); push_cast at h3; rw [h3] at hp; linarith

/-- Lower cube-root bound from `b^3 ≤ a`. -/
theorem ge_rpow_third {a b : ℝ} (ha : 0 ≤ a) (h : b ^ 3 ≤ a) :
    b ≤ a ^ ((1 : ℝ) / 3) := by
  by_contra hlt; push Not at hlt
  have hp := pow_lt_pow_left₀ hlt (Real.rpow_nonneg ha _) (by decide : 3 ≠ 0)
  have h3 := rpow_one_div_pow_nat (N := 3) ha (by decide); push_cast at h3; rw [h3] at hp; linarith

/-- Strict upper cube-root bound from `a < b^3`. -/
theorem rpow_third_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 3) :
    a ^ ((1 : ℝ) / 3) < b := by
  by_contra hle; push Not at hle
  have hp := pow_le_pow_left₀ hb hle 3
  have h3 := rpow_one_div_pow_nat (N := 3) ha (by decide); push_cast at h3; rw [h3] at hp; linarith

/-- Strict lower cube-root bound from `b^3 < a`. -/
theorem lt_rpow_third {a b : ℝ} (ha : 0 ≤ a) (h : b ^ 3 < a) :
    b < a ^ ((1 : ℝ) / 3) := by
  by_contra hle; push Not at hle
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg ha _) hle 3
  have h3 := rpow_one_div_pow_nat (N := 3) ha (by decide); push_cast at h3; rw [h3] at hp; linarith

/-- Lower bound `6 ≤ 300^{1/3}`. -/
theorem cbrt_300_lo : (6 : ℝ) ≤ (300 : ℝ) ^ ((1 : ℝ) / 3) :=
  ge_rpow_third (by norm_num) (by norm_num)

/-- Strict upper bound `300^{1/3} < 7`. -/
theorem cbrt_300_hi : (300 : ℝ) ^ ((1 : ℝ) / 3) < 7 :=
  rpow_third_lt (by norm_num) (by norm_num) (by norm_num)

/-- Lower bound `6 ≤ 225^{1/3}`. -/
theorem cbrt_225_lo : (6 : ℝ) ≤ (225 : ℝ) ^ ((1 : ℝ) / 3) :=
  ge_rpow_third (by norm_num) (by norm_num)

/-- Upper bound `225^{1/3} ≤ 7`. -/
theorem cbrt_225_hi : (225 : ℝ) ^ ((1 : ℝ) / 3) ≤ 7 :=
  rpow_third_le (by norm_num) (by norm_num) (by norm_num)

/-- Numeric bounds on `|log (1 - √(1/3))|`. -/
private theorem abs_log_one_sub_sqrt_third_bounds :
    693 / 1000 < |Real.log (1 - Real.sqrt (1 / 3))| ∧
      |Real.log (1 - Real.sqrt (1 / 3))| < 92 / 100 := by
  have hsq_lo : 1 / 2 < Real.sqrt (1 / 3) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsq_hi : Real.sqrt (1 / 3) < 3 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1_pos : (0 : ℝ) < 1 - Real.sqrt (1 / 3) := by linarith
  rw [abs_of_neg (Real.log_neg h1_pos (by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]))]
  have hlog_lt : Real.log (1 - Real.sqrt (1 / 3)) < -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_lt_log h1_pos (by linarith)
  have hlog_gt : Real.log 2 - Real.log 5 < Real.log (1 - Real.sqrt (1 / 3)) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by linarith)
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]⟩

/-- Lower bound `1 < |log (1 - (c_3)^{1/3})|`. -/
theorem abs_log_one_sub_c3_gt_one :
    1 < |Real.log (1 - (cConst 3) ^ ((1 : ℝ) / 3))| := by
  rw [show cConst 3 = 2 / 5 by rw [cConst_def]; norm_num]
  have hu_lo : 7 / 10 < (2 / 5 : ℝ) ^ ((1 : ℝ) / 3) := lt_rpow_third (by norm_num) (by norm_num)
  have hu_hi : (2 / 5 : ℝ) ^ ((1 : ℝ) / 3) < 3 / 4 :=
    rpow_third_lt (by norm_num) (by norm_num) (by norm_num)
  have h1u : 0 < 1 - (2 / 5 : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  rw [abs_of_neg (Real.log_neg h1u (by linarith))]
  have hlog_lt : Real.log (1 - (2 / 5 : ℝ) ^ ((1 : ℝ) / 3)) < -Real.log 3 := by
    rw [← Real.log_inv]; exact Real.log_lt_log h1u (by linarith)
  linarith [Real.log_three_gt_d9]

/-- Elementary lower bound `r ≤ |log (1 - r)|` for `0 < r < 1`. -/
private theorem abs_log_one_sub_ge {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    r ≤ |Real.log (1 - r)| := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  rw [abs_of_neg (Real.log_neg h1r (by linarith))]; linarith [Real.log_le_sub_one_of_pos h1r]

/-- Explicit numeric bounds on `kEps (1 / 8)`. -/
theorem kEps_eighth_bounds : 3 < kEps (1 / 8) ∧ kEps (1 / 8) < 7 / 2 := by
  rw [kEps_def, show (8 / (1 / 8 : ℝ)) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast
  have h := abs_log_one_sub_sqrt_third_bounds
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Algebraic simplification `√μ / (√μ / 8 * ε) = 8 / ε`. -/
theorem sqrt_div_eighth_eq (μ ε : ℝ) (hμ : 0 < μ) (hε : ε ≠ 0) :
    Real.sqrt μ / (Real.sqrt μ / 8 * ε) = 8 / ε := by
  have hne := (Real.sqrt_pos.mpr hμ).ne'; field_simp [hne, hε]

/-- Algebraic simplification `√μ / (μ^{1/2} / (4 * 2) * ε) = 8 / ε`. -/
theorem sqrt_div_rpow2_eq (μ ε : ℝ) (hμ : 0 < μ) (hε : ε ≠ 0) :
    Real.sqrt μ / (μ ^ ((1 : ℝ) / (2 : ℕ)) / (4 * (2 : ℕ)) * ε) = 8 / ε := by
  have hsq : μ ^ ((1 : ℝ) / (2 : ℝ)) = Real.sqrt μ := by rw [← Real.sqrt_eq_rpow]
  have hne := (Real.sqrt_pos.mpr hμ).ne'; push_cast; rw [hsq]; field_simp [hne, hε]; norm_num

/-- Monotonicity bound `7 / (μ^{1/3} / 12 * eps) ≤ 84 / (lo * eps)`. -/
theorem cbrt_div_12_eps_le {μ lo eps : ℝ} (hlo : 0 < lo) (hμ : lo ≤ μ ^ ((1 : ℝ) / 3))
    (heps : 0 < eps) :
    7 / (μ ^ ((1 : ℝ) / (3 : ℕ)) / (4 * (3 : ℕ)) * eps) ≤ 7 * 12 / (lo * eps) := by
  push_cast
  rw [show 7 / (μ ^ ((1 : ℝ) / 3) / (4 * 3) * eps) = 7 * 12 / (μ ^ ((1 : ℝ) / 3) * eps) by ring]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right hμ heps.le)

/-- Integral `∫ a..b, x⁻¹ = log (b / a)`. -/
theorem integral_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x⁻¹ = Real.log (b / a) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume a b :=
    (continuousOn_inv₀.mono fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha hx.1).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
    rw [Set.uIcc_of_le hab] at hx; exact Real.hasDerivAt_log (lt_of_lt_of_le ha hx.1).ne') hint,
    Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']

/-- Upper bound `tNPlus 2 μ y α ≤ (1 / (μ - y^2)) * log (y / α)`. -/
theorem tNPlus_two_le {μ y α : ℝ} (hα : 0 < α) (hαy : α ≤ y) (hyμ : y ^ 2 < μ) :
    tNPlus 2 μ y α ≤ (1 / (μ - y ^ 2)) * Real.log (y / α) := by
  have hμy : 0 < μ - y ^ 2 := sub_pos.mpr hyμ
  rw [tNPlus_def]
  have hint₁ : IntervalIntegrable (fun x : ℝ ↦ 1 / (x * (μ - x ^ 2))) volume α y := by
    simpa only [Nat.reduceSubDiff, pow_one] using tNPlus_integrable (N := 2) hα hαy hyμ
  have hint₂ :
      IntervalIntegrable (fun x : ℝ ↦ (1 / (μ - y ^ 2)) * x⁻¹) volume α y :=
    ((continuousOn_inv₀.mono fun x hx ↦ by
      rw [Set.uIcc_of_le hαy] at hx
      exact (lt_of_lt_of_le hα hx.1).ne').intervalIntegrable).const_mul (1 / (μ - y ^ 2))
  have hmono := intervalIntegral.integral_mono_on hαy hint₁ hint₂ fun x hx ↦ by
    have hx₀ : 0 < x := lt_of_lt_of_le hα hx.1
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ hx₀.le hx.2 2) μ) hx₀.le
    have hle : 1 / (x * (μ - x ^ 2)) ≤ 1 / (x * (μ - y ^ 2)) :=
      one_div_le_one_div_of_le (mul_pos hx₀ hμy) hmul
    refine hle.trans_eq ?_
    rw [one_div, one_div, mul_inv, mul_comm x⁻¹]
  simp only [Nat.reduceSubDiff, pow_one]
  rwa [intervalIntegral.integral_const_mul, integral_inv_eq_log hα hαy] at hmono

/-- Integral `∫ a..b, 1 / x^2 = 1 / a - 1 / b`. -/
theorem integral_inv_sq_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (1 : ℝ) / x ^ 2 = 1 / a - 1 / b := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; exact pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne')
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx₀ : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    refine (((hasDerivAt_id x).inv hx₀).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [one_div]) |>.congr_deriv (by simp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Two-sided integral bounds on `tNPlus 3 μ y α`. -/
theorem tNPlus_three_bounds {μ y α : ℝ} (hα : 0 < α) (hαy : α ≤ y) (hyμ : y ^ 3 < μ) :
    (1 / μ) * (1 / α - 1 / y) ≤ tNPlus 3 μ y α ∧
      tNPlus 3 μ y α ≤ (1 / (μ - y ^ 3)) * (1 / α - 1 / y) := by
  have hμ₀ : 0 < μ := lt_of_le_of_lt (pow_nonneg (lt_of_lt_of_le hα hαy).le 3) hyμ
  have hμy : 0 < μ - y ^ 3 := sub_pos.mpr hyμ
  rw [tNPlus_def]; simp only [Nat.reduceSubDiff]
  have hint_mid : IntervalIntegrable (fun x : ℝ ↦ 1 / (x ^ 2 * (μ - x ^ 3))) volume α y := by
    simpa only [Nat.reduceSubDiff] using tNPlus_integrable (N := 3) hα hαy hyμ
  have hint_sq : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ c * (1 / x ^ 2)) volume α y := fun c ↦
    ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.div (by fun_prop)
      fun x hx ↦ by
        rw [Set.uIcc_of_le hαy] at hx
        exact pow_ne_zero 2 (lt_of_lt_of_le hα hx.1).ne'))
  have hlo := intervalIntegral.integral_mono_on hαy (hint_sq (1 / μ)) hint_mid fun x hx ↦ by
    have hx₀ : 0 < x := lt_of_lt_of_le hα hx.1
    have hxμ : x ^ 3 < μ := lt_of_le_of_lt (pow_le_pow_left₀ hx₀.le hx.2 3) hyμ
    calc (1 / μ) * (1 / x ^ 2) = 1 / (x ^ 2 * μ) := by
          rw [one_div, one_div, one_div, mul_inv, mul_comm μ⁻¹]
      _ ≤ 1 / (x ^ 2 * (μ - x ^ 3)) := one_div_le_one_div_of_le
          (mul_pos (sq_pos_of_pos hx₀) (sub_pos.mpr hxμ))
          (mul_le_mul_of_nonneg_left (sub_le_self μ (pow_nonneg hx₀.le 3)) (sq_nonneg x))
  have hhi := intervalIntegral.integral_mono_on hαy hint_mid (hint_sq (1 / (μ - y ^ 3)))
    fun x hx ↦ by
      have hx₀ : 0 < x := lt_of_lt_of_le hα hx.1
      calc 1 / (x ^ 2 * (μ - x ^ 3)) ≤ 1 / (x ^ 2 * (μ - y ^ 3)) := one_div_le_one_div_of_le
            (mul_pos (sq_pos_of_pos hx₀) hμy)
            (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hx₀.le hx.2 3) μ)
              (sq_nonneg x))
        _ = (1 / (μ - y ^ 3)) * (1 / x ^ 2) := by
            rw [one_div, mul_inv, one_div, one_div, mul_comm (x ^ 2)⁻¹]
  rw [intervalIntegral.integral_const_mul, integral_inv_sq_eq hα hαy] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Quotient bound `(a - c) / |log (1 - r)| ≤ p` for Phase 2 times. -/
theorem div_abs_log_le {a a_ub c c_lb r r_lb p : ℝ} (ha : a ≤ a_ub) (hc : c_lb ≤ c)
    (hr₀ : 0 < r_lb) (hr_le : r_lb ≤ r) (hr₁ : r < 1) (hp : (a_ub - c_lb) / r_lb ≤ p)
    (hp_nn : 0 ≤ p) : (a - c) / |Real.log (1 - r)| ≤ p := by
  have hden := le_trans hr_le (abs_log_one_sub_ge (lt_of_lt_of_le hr₀ hr_le) hr₁)
  have hden_pos : 0 < |Real.log (1 - r)| := lt_of_lt_of_le hr₀ hden
  by_cases hnum : 0 ≤ a_ub - c_lb
  · exact le_trans (div_le_div₀ hnum (by linarith) hr₀ hden) hp
  · push Not at hnum
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le) hp_nn

/-- Upper bound criterion for `t2Id lam eps α η`. -/
theorem t2Id_le_of {lam eps α η : ℝ} (q_ub log_term_ub p2_ub : ℝ)
    (hα : 0 < α) (hη : 0 < η) (heps : 0 < eps) (hlam : α ^ 2 < lam) (hηlam : 2 * η * lam / 3 < 1)
    (hlogA : Real.log (lam / α ^ 2 - 1) - Real.log 2 ≤ log_term_ub)
    (hB : (⌈Real.sqrt (lam / 3) * (1 / α)⌉ : ℝ) ≤ 50)
    (hq : Real.sqrt lam / eps ≤ q_ub)
    (hC : (Real.log q_ub - 693 / 1000) / (2 * η * lam / 3) ≤ p2_ub) (hp2_nn : 0 ≤ p2_ub) :
    t2Id lam eps α η ≤ 1 / (2 * η * lam) * log_term_ub + 50 + p2_ub := by
  have hlam_pos : 0 < lam := lt_trans (sq_pos_of_pos hα) hlam
  have hC_le := div_abs_log_le
    (Real.log_le_log (div_pos (Real.sqrt_pos.mpr hlam_pos) heps) hq)
    abs_log_one_sub_sqrt_third_bounds.1.le (by positivity) le_rfl hηlam hC hp2_nn
  rw [t2Id_def]
  linarith [mul_le_mul_of_nonneg_left hlogA (by positivity : 0 ≤ 1 / (2 * η * lam))]

/-- Upper bound criterion for `tNId 2 μ eps α η`. -/
theorem tNId_two_le_of {μ eps α η : ℝ} (xc_ub q_ub log_xc_α p1_ub ceil_ub p2_ub : ℝ)
    (hα : 0 < α) (hη : 0 < η) (heps : 0 < eps) (hα_lt : α ^ 2 < μ / 3) (hη_lt : 2 / 3 * η * μ < 1)
    (hxc : Real.sqrt (μ / 3) ≤ xc_ub) (hlog_xc : Real.log (xc_ub / α) ≤ log_xc_α)
    (hp1 : (1 / η) * (3 / (2 * μ)) * log_xc_α ≤ p1_ub)
    (hceil : (xc_ub - α) / (η * α * (2 / 3) * μ) + 1 ≤ ceil_ub)
    (hq : Real.sqrt μ / eps ≤ q_ub)
    (hC : (Real.log q_ub - 693 / 1000) / (2 / 3 * η * μ) ≤ p2_ub) (hp2_nn : 0 ≤ p2_ub) :
    tNId 2 μ eps α η ≤ p1_ub + ceil_ub + p2_ub := by
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hμ₀ : 0 < μ := by linarith [pow_pos hα 2]
  have hα_lt_μ : α ^ 2 < μ := by linarith
  have hα_lt_c : α ^ 2 < cConst 2 * μ := by rwa [hc2, one_div_mul_eq_div]
  have hxc_eq : (cConst 2 * μ) ^ ((1 : ℝ) / 2) = Real.sqrt (μ / 3) := by
    rw [hc2, one_div_mul_eq_div, ← Real.sqrt_eq_rpow]
  have hxc_sq : Real.sqrt (μ / 3) ^ 2 < μ := by rw [Real.sq_sqrt (by positivity)]; linarith
  have hint_le : tNPlus 2 μ (Real.sqrt (μ / 3)) α ≤ (3 / (2 * μ)) * log_xc_α := by
    have ht := tNPlus_two_le hα (Real.le_sqrt_of_sq_le hα_lt.le) hxc_sq
    rw [Real.sq_sqrt (by positivity), show μ - μ / 3 = (2 * μ) / 3 by ring, one_div_div] at ht
    have hlog_le := le_trans (Real.log_le_log (div_pos (Real.sqrt_pos.mpr (by positivity)) hα)
      (div_le_div_of_nonneg_right hxc hα.le)) hlog_xc
    exact le_trans ht (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  rw [mul_assoc] at hp1
  have hp1_le := le_trans (mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / η)) hp1
  have h1c : 1 - cConst 2 = 2 / 3 := by rw [hc2]; norm_num
  have hceil_le : (⌈(Real.sqrt (μ / 3) - α) / (η * α ^ (2 - 1) * (1 - cConst 2) * μ)⌉ : ℝ) ≤
      ceil_ub := by
    have hlt1 := Int.ceil_lt_add_one
      ((Real.sqrt (μ / 3) - α) / (η * α ^ (2 - 1) * (1 - cConst 2) * μ))
    have harg : (Real.sqrt (μ / 3) - α) / (η * α ^ (2 - 1) * (1 - cConst 2) * μ) ≤
        (xc_ub - α) / (η * α * (2 / 3) * μ) := by
      rw [h1c]; simp only [Nat.reduceSubDiff, pow_one]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hxc α) (by positivity)
    linarith
  have hden_eq : η * (2 : ℝ) * cConst 2 * μ ^ (2 - 2 / (2 : ℝ)) = 2 / 3 * η * μ := by
    rw [hc2, show (2 : ℝ) - 2 / (2 : ℝ) = 1 by norm_num, Real.rpow_one]; ring
  have hsqrt_eq : μ ^ ((1 : ℝ) / 2) = Real.sqrt μ := by rw [← Real.sqrt_eq_rpow]
  have hc_pow_eq : (cConst 2) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 3) := by
    rw [hc2, ← Real.sqrt_eq_rpow]
  have hC_le := div_abs_log_le (Real.log_le_log (div_pos (Real.sqrt_pos.mpr hμ₀) heps) hq)
    abs_log_one_sub_sqrt_third_bounds.1.le (by positivity) le_rfl hη_lt hC hp2_nn
  rw [tNId_def, ite_eq_left hα_lt_μ, ite_eq_left hα_lt_c]
  push_cast
  rw [hxc_eq, hsqrt_eq, hc_pow_eq, hden_eq]
  linarith

/-- Upper bound criterion for `tNId 3 μ eps α η`. -/
theorem tNId_three_le_of {μ eps α η : ℝ}
    (xc_ub lam_lo lam_hi q_ub p1_ub ceil_ub p2_ub : ℝ)
    (hα : 0 < α) (hη : 0 < η) (heps : 0 < eps)
    (hα_lt : α ^ 3 < 2 / 5 * μ) (hxc : (2 / 5 * μ) ^ ((1 : ℝ) / 3) ≤ xc_ub)
    (hlam_lo : 0 < lam_lo) (hlam_le : lam_lo ≤ μ ^ ((1 : ℝ) / 3))
    (hlam_hi : μ ^ ((1 : ℝ) / 3) ≤ lam_hi) (hη_lt : 6 / 5 * η * μ * lam_hi < 1)
    (hp1 : (1 / η) * (5 / (3 * μ)) * (1 / α - 1 / xc_ub) ≤ p1_ub)
    (hceil : (xc_ub - α) / (η * α ^ 2 * (3 / 5) * μ) + 1 ≤ ceil_ub) (hq : lam_hi / eps ≤ q_ub)
    (hC : (Real.log q_ub - 1) / (6 / 5 * η * μ * lam_lo) ≤ p2_ub) (hp2_nn : 0 ≤ p2_ub) :
    tNId 3 μ eps α η ≤ p1_ub + ceil_ub + p2_ub := by
  have hc3 : cConst 3 = 2 / 5 := by rw [cConst_def]; norm_num
  have hμ₀ : 0 < μ := by linarith [pow_pos hα 3]
  have hα_lt_μ : α ^ 3 < μ := by linarith
  have hα_lt_c : α ^ 3 < cConst 3 * μ := by rwa [hc3]
  set xc := (cConst 3 * μ) ^ ((1 : ℝ) / 3)
  have hxc_pos : 0 < xc := Real.rpow_pos_of_pos (by rw [hc3]; positivity) _
  have hxc3 : xc ^ 3 = 2 / 5 * μ := by
    dsimp only [xc]; rw [hc3]; exact rpow_one_div_pow_nat (N := 3) (by positivity) (by decide)
  have hα_le_xc : α ≤ xc := ge_rpow_third (by rw [hc3]; positivity)
    (by rw [hc3]; exact hα_lt.le)
  have hint_le : tNPlus 3 μ xc α ≤ (5 / (3 * μ)) * (1 / α - 1 / xc_ub) := by
    have hxc3_lt : xc ^ 3 < μ := by rw [hxc3]; linarith
    have ht := (tNPlus_three_bounds (μ := μ) (y := xc) (α := α) hα hα_le_xc hxc3_lt).2
    rw [hxc3, show μ - 2 / 5 * μ = (3 * μ) / 5 by ring, one_div_div] at ht
    have hdiff := sub_le_sub_left
      (one_div_le_one_div_of_le hxc_pos (by simpa [xc, hc3] using hxc)) (1 / α)
    exact le_trans ht (mul_le_mul_of_nonneg_left hdiff (by positivity))
  rw [mul_assoc] at hp1
  have hp1_le := le_trans (mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / η)) hp1
  have h1c : 1 - cConst 3 = 3 / 5 := by rw [hc3]; norm_num
  have hceil_le : (⌈(xc - α) / (η * α ^ (3 - 1) * (1 - cConst 3) * μ)⌉ : ℝ) ≤ ceil_ub := by
    have hlt1 := Int.ceil_lt_add_one ((xc - α) / (η * α ^ (3 - 1) * (1 - cConst 3) * μ))
    have harg : (xc - α) / (η * α ^ (3 - 1) * (1 - cConst 3) * μ) ≤
        (xc_ub - α) / (η * α ^ 2 * (3 / 5) * μ) := by
      rw [h1c]; simp only [Nat.reduceSubDiff]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (by simpa [xc, hc3] using hxc) α)
        (by positivity)
    linarith
  have hμ_rpow : μ ^ (2 - 2 / (3 : ℝ)) = μ * μ ^ ((1 : ℝ) / 3) := by
    rw [show (2 : ℝ) - 2 / (3 : ℝ) = 1 + (1 : ℝ) / 3 by norm_num,
      Real.rpow_add hμ₀, Real.rpow_one]
  have hden_eq : η * (3 : ℝ) * cConst 3 * μ ^ (2 - 2 / (3 : ℝ)) =
      6 / 5 * η * μ * μ ^ ((1 : ℝ) / 3) := by rw [hc3, hμ_rpow]; ring
  have hr_lt : 6 / 5 * η * μ * μ ^ ((1 : ℝ) / 3) < 1 := by
    have := mul_le_mul_of_nonneg_left hlam_hi (by positivity : 0 ≤ 6 / 5 * η * μ); linarith
  have hlog_le : Real.log (μ ^ ((1 : ℝ) / 3) / eps) ≤ Real.log q_ub := by
    exact Real.log_le_log (div_pos (Real.rpow_pos_of_pos hμ₀ _) heps)
      (le_trans (div_le_div_of_nonneg_right hlam_hi heps.le) hq)
  have hc3_lt : 1 ≤ |Real.log (1 - (cConst 3) ^ ((1 : ℝ) / 3))| :=
    abs_log_one_sub_c3_gt_one.le
  have hC_le := div_abs_log_le hlog_le hc3_lt (by positivity)
    (mul_le_mul_of_nonneg_left hlam_le (by positivity)) hr_lt hC hp2_nn
  rw [tNId_def, ite_eq_left hα_lt_μ, ite_eq_left hα_lt_c]
  push_cast
  change (1 / η) * tNPlus 3 μ xc α +
      (⌈(xc - α) / (η * α ^ (3 - 1) * (1 - cConst 3) * μ)⌉ : ℝ) +
      (Real.log (μ ^ ((1 : ℝ) / 3) / eps) - |Real.log (1 - (cConst 3) ^ ((1 : ℝ) / 3))|) /
        |Real.log (1 - η * (3 : ℝ) * cConst 3 * μ ^ (2 - 2 / (3 : ℝ)))| ≤
      p1_ub + ceil_ub + p2_ub
  rw [hden_eq]
  linarith

/-- Step-size condition for `N = 2` at `μ = 300`, `η = 1 / 20000`. -/
theorem step_N2_bound {α μ : ℝ} (hα : α ≤ 1) (hμ : μ = 300) :
    (1 : ℝ) / 20000 < 1 / ((3 * ((2 : ℕ) : ℝ) - 2) *
        (max α (μ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))) ^ (2 * 2 - 2)) := by
  subst hμ; rw [max_eq_right (le_trans hα (Real.one_le_rpow (by norm_num) (by positivity)))]
  have hsq : ((300 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ^ (2 * 2 - 2) = 300 := by
    simpa [Nat.reduceSubDiff] using
      rpow_one_div_pow_nat (by norm_num : (0 : ℝ) ≤ 300) (by decide : 1 ≤ 2)
  rw [hsq]; norm_num

/-- Step-size condition for `N = 3` at `μ = 300`, `η = 1 / 20000`. -/
theorem step_N3_bound {α μ : ℝ} (hα : α ≤ 1) (hμ : μ = 300) :
    (1 : ℝ) / 20000 < 1 / ((3 * ((3 : ℕ) : ℝ) - 2) *
        (max α (μ ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)))) ^ (2 * 3 - 2)) := by
  subst hμ; rw [max_eq_right (le_trans hα (Real.one_le_rpow (by norm_num) (by positivity)))]
  have h3 := rpow_one_div_pow_nat (N := 3) (by norm_num : (0 : ℝ) ≤ 300) (by decide)
  push_cast at h3
  have hp4 : ((300 : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))) ^ (2 * 3 - 2) =
      300 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by
    push_cast; calc ((300 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 * 3 - 2)
        = ((300 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ = 300 * (300 : ℝ) ^ ((1 : ℝ) / 3) := by rw [h3]
  rw [hp4]; refine (lt_div_iff₀ (by positivity)).mpr ?_; nlinarith [cbrt_300_hi]

/-- Lower bound criterion for `t1ThresholdN 3 μ ε' α (1 / 20000)`. -/
theorem t1ThresholdN_three_ge {μ ε' α : ℝ} (y_lo K : ℝ) (hα : 0 < α) (hy₀ : 0 < y_lo)
    (hε'μ_nn : 0 ≤ ε' * μ) (hy_gt : y_lo ^ 3 < ε' * μ) (hε' : ε' < 1) (hμ : 0 < μ)
    (hαy : α ≤ (ε' * μ) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)))
    (hK : K ≤ (20000 : ℝ) * (1 / μ) * (1 / α - 1 / y_lo)) :
    K ≤ t1ThresholdN 3 μ ε' α (1 / 20000) := by
  rw [t1ThresholdN_def]; push_cast
  have hy_lt : ((ε' * μ) ^ ((1 : ℝ) / 3)) ^ 3 < μ := by
    have h3 := rpow_one_div_pow_nat (N := 3) hε'μ_nn (by decide)
    push_cast at h3; rw [h3]; nlinarith
  have hy_lo_lt : y_lo < (ε' * μ) ^ ((1 : ℝ) / 3) := lt_rpow_third hε'μ_nn hy_gt
  have hinv : 1 / (ε' * μ) ^ ((1 : ℝ) / 3) < 1 / y_lo := one_div_lt_one_div_of_lt hy₀ hy_lo_lt
  push_cast at hαy
  have hle := (tNPlus_three_bounds (μ := μ) (y := (ε' * μ) ^ ((1 : ℝ) / 3)) (α := α)
    hα hαy hy_lt).1
  have h2 : (1 / μ) * (1 / α - 1 / y_lo) ≤ tNPlus 3 μ ((ε' * μ) ^ ((1 : ℝ) / 3)) α :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hinv.le _) (by positivity)) hle
  rw [one_div_one_div]
  nlinarith

end Papers.arxiv_2605_28613
