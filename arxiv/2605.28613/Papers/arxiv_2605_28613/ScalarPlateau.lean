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

public import Papers.arxiv_2605_28613.ScalarRates
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit `N = 2` Plateau Bounds and Effective-Rank Sum Estimates (`arXiv:2605.28613`)

Proves the `N = 2` mode convergence and small-eigenvalue suppression bounds (`t2Id_mode_upper`,
`t1Threshold_mode_upper`, `t2Id_mode_bounds`), general-`N` mode `N`-th power error bounds
(`chou_thm11_mode_bound`), and effective-rank sum ratio bounds (`chou_thm35_sum_bound`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2605_28613

/-! ### 5. Explicit `N = 2` Plateau Mode Bounds (`t2Id_mode_bounds`) -/

private theorem tNPlus_two_eq {μ y α : ℝ} (hα : 0 < α) (hαy : α ≤ y) (hyμ : y ^ 2 < μ) :
    tNPlus 2 μ y α = 1 / (2 * μ) * (Real.log (μ / α ^ 2 - 1) - Real.log (μ / y ^ 2 - 1)) := by
  have hμ₀ : 0 < μ := lt_of_le_of_lt (sq_nonneg y) hyμ
  rw [tNPlus_def]; simp only [Nat.reduceSubDiff, pow_one]
  set F : ℝ → ℝ := fun x ↦ -(1 / (2 * μ)) * Real.log (μ / x ^ 2 - 1)
  have hderiv : ∀ x ∈ Set.uIcc α y, HasDerivAt F (1 / (x * (μ - x ^ 2))) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hαy] at hx
    have hx₀ : 0 < x := lt_of_lt_of_le hα hx.1
    have hxμ : x ^ 2 < μ := lt_of_le_of_lt (pow_le_pow_left₀ hx₀.le hx.2 2) hyμ
    have hq_pos : 0 < μ / x ^ 2 - 1 := by rw [sub_pos, one_lt_div (sq_pos_of_pos hx₀)]; exact hxμ
    have hd1 : HasDerivAt (fun t ↦ μ / t ^ 2 - 1) (-2 * μ / x ^ 3) x := by
      simpa [pow_one] using (((hasDerivAt_const x μ).div (hasDerivAt_pow 2 x) (pow_ne_zero 2
        hx₀.ne')).sub_const 1).congr_deriv (by
        field_simp [hx₀.ne']; ring)
    refine (((Real.hasDerivAt_log hq_pos.ne').comp x hd1).const_mul (-(1 / (2 * μ)))).congr_deriv ?_
    have hsub_ne : μ - x ^ 2 ≠ 0 := (sub_pos.mpr hxμ).ne'
    have hq_eq : μ / x ^ 2 - 1 = (μ - x ^ 2) / x ^ 2 := by field_simp [hx₀.ne']
    rw [hq_eq]; field_simp [hμ₀.ne', hx₀.ne', hsub_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    simpa [Nat.reduceSubDiff, pow_one] using tNPlus_integrable (N := 2) hα hαy hyμ)]
  dsimp only [F]; ring

private theorem gFun2_monotoneOn {μ : ℝ} (hμ₀ : 0 < μ) :
    MonotoneOn (fun x : ℝ ↦ x * (μ - x ^ 2)) (Set.Icc 0 (Real.sqrt (μ / 3))) := by
  have hxc2 : (Real.sqrt (μ / 3)) ^ 2 = μ / 3 := Real.sq_sqrt (by positivity)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.sqrt (μ / 3))) (by fun_prop) (by fun_prop)
  rw [interior_Icc]; intro x hx
  have hderiv : HasDerivAt (fun t : ℝ ↦ t * (μ - t ^ 2))
      (1 * (μ - x ^ 2) + x * (0 - (2 : ℝ) * x ^ (2 - 1))) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_const x μ).sub (hasDerivAt_pow 2 x))
  rw [hderiv.deriv]
  simp only [Nat.reduceSubDiff, pow_one, one_mul, zero_sub]
  have hx2 : x ^ 2 ≤ μ / 3 := by rw [← hxc2]; exact pow_le_pow_left₀ hx.1.le hx.2.le 2
  nlinarith

private theorem geom_decay_steps {e : ℕ → ℝ} {r e₀ tol : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (htol₀ : 0 < tol) (htol : tol ≤ e₀) (he₀ : e 0 ≤ e₀)
    (hstep : ∀ j : ℕ, e (j + 1) ≤ (1 - r) * e j)
    {m : ℕ} (hm : Real.log (e₀ / tol) / |Real.log (1 - r)| ≤ (m : ℝ)) :
    e m ≤ tol := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hlog_neg : Real.log (1 - r) < 0 := Real.log_neg h1r (by linarith)
  have he_pow : ∀ n : ℕ, e n ≤ (1 - r) ^ n * e₀ := fun n ↦ by
    induction n with
    | zero => simpa using he₀
    | succ n ih =>
        calc
          e (n + 1) ≤ (1 - r) * e n := hstep n
          _ ≤ (1 - r) * ((1 - r) ^ n * e₀) := mul_le_mul_of_nonneg_left ih h1r.le
          _ = (1 - r) ^ (n + 1) * e₀ := by ring
  rw [abs_of_neg hlog_neg] at hm
  have hm_mul := (div_le_iff₀ (neg_pos.mpr hlog_neg)).mp hm
  have he₀_pos : 0 < e₀ := lt_of_lt_of_le htol₀ htol
  rw [Real.log_div he₀_pos.ne' htol₀.ne'] at hm_mul
  have hlog_pow : Real.log ((1 - r) ^ m * e₀) ≤ Real.log tol := by
    rw [Real.log_mul (pow_ne_zero m h1r.ne') he₀_pos.ne', Real.log_pow]; linarith
  exact le_trans (he_pow m)
    ((Real.log_le_log_iff (mul_pos (pow_pos h1r m) he₀_pos) htol₀).mp hlog_pow)

private theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-1 / 32) := by linarith [Real.add_one_le_exp (-1 / 32 : ℝ)]
  have h2 : Real.exp (1 / 32) ≤ 32 / 31 := by
    rw [show (1 / 32 : ℝ) = -(-1 / 32) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [show (2 : ℝ) = (64 : ℕ) * (1 / 32) by norm_num, Real.exp_nat_mul]
  exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg _) h2 64) (by norm_num)

private theorem abs_log_one_sub_sqrt_third_le_one : |Real.log (1 - Real.sqrt (1 / 3))| ≤ 1 := by
  have hsq_pos : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt1 : Real.sqrt (1 / 3) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_of_neg (Real.log_neg (sub_pos.mpr hsq_lt1) (by linarith))]
  have hexp : Real.exp (-1) ≤ 1 - Real.sqrt (1 / 3) := by
    have he1 : Real.exp (-1) ≤ 2 / 5 := by
      have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      have h2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        calc
          (5 / 2 : ℝ) ≤ (9 / 8 : ℝ) ^ 8 := by norm_num
          _ ≤ (Real.exp (1 / 8)) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg]
      calc
        (Real.exp 1)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) h2
        _ = 2 / 5 := by norm_num
    have hsq3 : Real.sqrt (1 / 3) ≤ 3 / 5 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  linarith [(Real.le_log_iff_exp_le (sub_pos.mpr hsq_lt1)).mpr hexp]

private theorem log_one_sub_bounds {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    r ≤ |Real.log (1 - r)| ∧ |Real.log (1 - r)| ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  rw [abs_of_neg (Real.log_neg h1r (by linarith))]
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1r], ?_⟩
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1r)
  rw [Real.log_div one_ne_zero h1r.ne', Real.log_one, zero_sub] at h
  have heq : 1 / (1 - r) - 1 = r / (1 - r) := by field_simp [h1r.ne']; ring
  linarith

private theorem bernoulli_log_scale {a y : ℝ} (ha : 1 ≤ a) (hy₀ : 0 < y) (hay : a * y < 1) :
    a * |Real.log (1 - y)| ≤ |Real.log (1 - a * y)| := by
  have h1y : 0 < 1 - y := by nlinarith
  have h1ay : 0 < 1 - a * y := sub_pos.mpr hay
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hw2 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one ha₀]; exact ha
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / a) hw2
    h1ay.le zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at hamgm
  have hrhs : 1 / a * (1 - a * y) + (1 - 1 / a) * 1 = 1 - y := by field_simp [ha₀.ne']; ring
  rw [hrhs] at hamgm
  have hpow : 1 - a * y ≤ (1 - y) ^ a := by
    calc
      1 - a * y = ((1 - a * y) ^ (1 / a)) ^ a := by
        rw [← Real.rpow_mul h1ay.le, one_div_mul_cancel ha₀.ne', Real.rpow_one]
      _ ≤ (1 - y) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg h1ay.le _) hamgm ha₀.le
  have hlog : Real.log (1 - a * y) ≤ a * Real.log (1 - y) :=
    le_trans (Real.log_le_log h1ay hpow) (Real.log_rpow h1y a).le
  have hay_pos : 0 < a * y := mul_pos ha₀ hy₀
  rw [abs_of_neg (Real.log_neg h1ay (by linarith)), abs_of_neg (Real.log_neg h1y (by linarith))]
  linarith

private theorem exp_le_of_inv_le {x b : ℝ} (hx1 : x < 1) (hb : (1 - x)⁻¹ ≤ b) : Real.exp x ≤ b := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h0 : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    calc
      Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, _root_.inv_inv]
      _ ≤ (1 - x)⁻¹ := inv_anti₀ h1x h0
  exact le_trans hexp hb

private theorem abs_log_one_sub_le_seven_fifths {r : ℝ} (hr₀ : 0 < r) (hrhalf : r ≤ 1 / 2) :
    |Real.log (1 - r)| ≤ (7 / 5 : ℝ) * r := by
  have h1r : 0 < 1 - r := by linarith
  by_cases hr27 : r ≤ 2 / 7
  · calc
      |Real.log (1 - r)| ≤ r / (1 - r) := (log_one_sub_bounds hr₀ (by linarith)).2
      _ ≤ r / (5 / 7) := div_le_div_of_nonneg_left hr₀.le (by norm_num) (by linarith)
      _ = (7 / 5 : ℝ) * r := by ring
  · push Not at hr27
    rw [abs_of_neg (Real.log_neg h1r (by linarith))]
    have hant : AntitoneOn (fun x : ℝ ↦ Real.log (1 - x) + (7 / 5 : ℝ) * x)
        (Set.Icc (2 / 7) (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (2 / 7) (1 / 2))
      · refine ContinuousOn.add (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ ?_)
          (by fun_prop)
        exact ne_of_gt (by linarith [hx.2])
      · intro x hx; rw [interior_Icc] at hx
        have h1x : 0 < 1 - x := by linarith only [hx.2]
        have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
          have h := ((hasDerivAt_id x).neg).const_add (1 : ℝ)
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sub_eq_add_neg 1 t)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
          (Real.hasDerivAt_log h1x.ne').comp x hd1
        have hd3 : HasDerivAt (fun t : ℝ ↦ (7 / 5 : ℝ) * t) ((7 / 5 : ℝ) * 1) x :=
          (hasDerivAt_id x).const_mul (7 / 5 : ℝ)
        have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) + (7 / 5 : ℝ) * t)
            (-1 / (1 - x) + 7 / 5) x := by
          refine (hd2.fun_add hd3).congr_deriv ?_; ring
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have h1x : 0 < 1 - x := by linarith only [hx.2]
        have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
          have h := ((hasDerivAt_id x).neg).const_add (1 : ℝ)
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sub_eq_add_neg 1 t)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
          (Real.hasDerivAt_log h1x.ne').comp x hd1
        have hd3 : HasDerivAt (fun t : ℝ ↦ (7 / 5 : ℝ) * t) ((7 / 5 : ℝ) * 1) x :=
          (hasDerivAt_id x).const_mul (7 / 5 : ℝ)
        have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) + (7 / 5 : ℝ) * t)
            (-1 / (1 - x) + 7 / 5) x := by
          refine (hd2.fun_add hd3).congr_deriv ?_; ring
        rw [hd.deriv, neg_div, neg_add_le_iff_le_add, add_zero, le_div_iff₀ h1x]
        linarith only [hx.1]
    have hle_end := hant ⟨hr27.le, hrhalf⟩ ⟨by norm_num, le_rfl⟩ hrhalf
    have hlog2 : Real.log 2 ≤ 7 / 10 := by
      have h1 : (61 / 60 : ℝ) ≤ Real.exp (1 / 60) := by
        have h0 := Real.add_one_le_exp (1 / 60 : ℝ)
        linarith only [h0]
      have h2 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
        calc
          (2 : ℝ) ≤ (61 / 60 : ℝ) ^ 42 := by norm_num
          _ ≤ (Real.exp (1 / 60)) ^ 42 := pow_le_pow_left₀ (by norm_num) h1 42
          _ = Real.exp (7 / 10) := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp two_pos).mpr h2
    have hhalf_eq : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    linarith

/-- Helper for `t2Id_mode_upper` when `μ / 3 ≤ α^2`: `t2Id` dominates the contraction time
with rate `η * α * (√μ + α)`. -/
private theorem t2Id_ge_log_of_ge_third {α η μ ε : ℝ} (hα : 0 < α) (hμ : α ^ 2 < μ)
    (hinf : μ / 3 ≤ α ^ 2) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη₀ : 0 < η) (hη₁ : η < 1 / (4 * μ))
    (htol : Real.sqrt μ / 8 * ε < Real.sqrt μ - α) :
    Real.log ((Real.sqrt μ - α) / (Real.sqrt μ / 8 * ε)) /
      |Real.log (1 - η * α * (Real.sqrt μ + α))| ≤ t2Id μ (Real.sqrt μ / 8 * ε) α η := by
  have hμ₀ : 0 < μ := lt_trans (sq_pos_of_pos hα) hμ
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ₀
  have hsq2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ₀.le
  set u := α / Real.sqrt μ
  have hu₀ : 0 < u := div_pos hα hsq_pos
  have hu₁ : u < 1 := by
    rw [div_lt_one hsq_pos]; by_contra hle; push Not at hle
    have : Real.sqrt μ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hsq_pos.le hle 2; linarith
  have hu2 : 1 / 3 ≤ u ^ 2 := by dsimp only [u]; rw [div_pow, hsq2, le_div_iff₀ hμ₀]; linarith
  have hu_half : 577 / 1000 ≤ u := by
    by_contra hlt; push Not at hlt
    have : u ^ 2 < (577 / 1000 : ℝ) ^ 2 := pow_lt_pow_left₀ hlt hu₀.le two_ne_zero; linarith
  set r0 := 2 * η * μ / 3; set r := η * α * (Real.sqrt μ + α)
  have hr0_pos : 0 < r0 := by positivity
  have hr0_lt1 : r0 < 1 := by
    dsimp only [r0]; linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁]
  have hr_u : r = η * μ * (u * (1 + u)) := by
    dsimp only [r, u]; field_simp [hsq_pos.ne']; nlinarith [hsq2]
  have hr_pos : 0 < r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    have hlt1 : η * (4 * μ) < 1 := (lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁
    rw [hr_u]; nlinarith [show u * (1 + u) ≤ 2 by nlinarith]
  have hr₁ : r < 1 := by linarith
  set tol := Real.sqrt μ / 8 * ε; have htol₀ : 0 < tol := by positivity
  have hL_ge2 : 2 ≤ Real.log (Real.sqrt μ / tol) := by
    have h8 : Real.exp 2 ≤ Real.sqrt μ / tol := by
      calc
        Real.exp 2 ≤ 8 := exp_two_le_eight
        _ ≤ 8 / ε := le_div_self (by norm_num) hε₀ hε₁.le
        _ = Real.sqrt μ / tol := by dsimp only [tol]; field_simp [hsq_pos.ne', hε₀.ne']
    exact (Real.le_log_iff_exp_le (div_pos hsq_pos htol₀)).mpr h8
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hLu_le_L : Real.log (1 / (1 - u)) ≤ Real.log (Real.sqrt μ / tol) := by
    apply Real.log_le_log (one_div_pos.mpr h1u)
    rw [div_le_div_iff₀ h1u htol₀, one_mul]
    have : Real.sqrt μ * (1 - u) = Real.sqrt μ - α := by dsimp only [u]; field_simp [hsq_pos.ne']
    linarith
  have hB_le : |Real.log (1 - Real.sqrt (1 / 3))| ≤ 87 / 100 := by
    have hsq3_pos : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_lt1 : Real.sqrt (1 / 3) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [abs_of_neg (Real.log_neg (sub_pos.mpr hsq3_lt1) (by linarith only [hsq3_pos]))]
    have hexp : Real.exp (-87 / 100) ≤ 1 - Real.sqrt (1 / 3) := by
      have he1 : Real.exp (-87 / 100) ≤ 422 / 1000 := by
        have h1 : (101 / 100 : ℝ) ≤ Real.exp (1 / 100) := by
          have h0 := Real.add_one_le_exp (1 / 100 : ℝ)
          linarith only [h0]
        have hpos : (1000 / 422 : ℝ) ≤ Real.exp (87 / 100) := by
          calc
            (1000 / 422 : ℝ) ≤ (101 / 100 : ℝ) ^ 87 := by norm_num
            _ ≤ (Real.exp (1 / 100)) ^ 87 := pow_le_pow_left₀ (by norm_num) h1 87
            _ = Real.exp (87 / 100) := by rw [← Real.exp_nat_mul]; norm_num
        rw [show (-87 / 100 : ℝ) = -(87 / 100) by ring, Real.exp_neg]
        calc
          (Real.exp (87 / 100))⁻¹ ≤ (1000 / 422 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
          _ = 422 / 1000 := by norm_num
      have hsq3 : Real.sqrt (1 / 3) ≤ 578 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
      linarith only [he1, hsq3]
    linarith only [(Real.le_log_iff_exp_le (sub_pos.mpr hsq3_lt1)).mpr hexp]
  have hB_ge : (17 / 20 : ℝ) ≤ |Real.log (1 - Real.sqrt (1 / 3))| := by
    have hsq3_pos : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_lt1 : Real.sqrt (1 / 3) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [abs_of_neg (Real.log_neg (sub_pos.mpr hsq3_lt1) (by linarith only [hsq3_pos]))]
    have hexp : 1 - Real.sqrt (1 / 3) ≤ Real.exp (-17 / 20) := by
      have h1 : Real.exp (1 / 60) ≤ 60 / 59 := by
        have h0 : (59 / 60 : ℝ) ≤ Real.exp (-1 / 60) := by
          have h := Real.add_one_le_exp (-1 / 60 : ℝ)
          linarith only [h]
        rw [show (1 / 60 : ℝ) = -(-1 / 60) by ring, Real.exp_neg]
        exact le_trans (inv_anti₀ (by norm_num) h0) (by norm_num)
      have hpos : Real.exp (17 / 20) ≤ 1000 / 423 := by
        have h1 : Real.exp (1 / 60) ≤ 60 / 59 :=
          exp_le_of_inv_le (by norm_num) (by norm_num)
        calc
          Real.exp (17 / 20) = (Real.exp (1 / 60)) ^ 51 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (60 / 59 : ℝ) ^ 51 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 51
          _ ≤ 1000 / 423 := by norm_num
      have he1 : 423 / 1000 ≤ Real.exp (-17 / 20) := by
        rw [show (-17 / 20 : ℝ) = -(17 / 20) by ring, Real.exp_neg]
        exact le_trans (by norm_num : (423 / 1000 : ℝ) ≤ (1000 / 423)⁻¹)
          (inv_anti₀ (Real.exp_pos _) hpos)
      have hsq3 : (577 / 1000 : ℝ) ≤ Real.sqrt (1 / 3) := by
        refine Real.le_sqrt_of_sq_le (by norm_num)
      linarith only [he1, hsq3]
    linarith only [(Real.log_le_iff_le_exp (sub_pos.mpr hsq3_lt1)).mpr hexp]
  have hr0_abs_ub : |Real.log (1 - r0)| ≤ (4 / 5 : ℝ) * η * μ := by
    have h1r0 : 5 / 6 ≤ 1 - r0 := by
      have : η * (4 * μ) < 1 := (lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁
      dsimp only [r0]; linarith only [this]
    calc
      |Real.log (1 - r0)| ≤ r0 / (1 - r0) := (log_one_sub_bounds hr0_pos hr0_lt1).2
      _ ≤ (2 * η * μ / 3) / (5 / 6) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1r0
      _ = (4 / 5 : ℝ) * η * μ := by ring
  have hr0_abs_pos : 0 < |Real.log (1 - r0)| :=
    abs_pos.mpr (Real.log_neg (by linarith only [hr0_lt1]) (by linarith only [hr0_pos])).ne
  have hr_abs_pos : 0 < |Real.log (1 - r)| :=
    abs_pos.mpr (Real.log_neg (sub_pos.mpr hr₁) (by linarith only [hr_pos])).ne
  have hr_abs_lb : η * μ * (u * (1 + u)) ≤ |Real.log (1 - r)| := by
    rw [← hr_u]; exact (log_one_sub_bounds hr_pos hr₁).1
  have hr_abs_ub : |Real.log (1 - r)| ≤ ((7 / 5 : ℝ) * η * μ) * (u * (1 + u)) := by
    calc
      |Real.log (1 - r)| ≤ (7 / 5 : ℝ) * r := abs_log_one_sub_le_seven_fifths hr_pos hr_half
      _ = ((7 / 5 : ℝ) * η * μ) * (u * (1 + u)) := by rw [hr_u]; ring
  set L := Real.log (Real.sqrt μ / tol)
  set Lu := Real.log (1 / (1 - u))
  set R := Real.log ((1 + u) / (2 * u ^ 2))
  have hLu_eq : Lu = -Real.log (1 - u) := by
    dsimp only [Lu]; rw [Real.log_div one_ne_zero h1u.ne', Real.log_one, zero_sub]
  have hLu_ge_B : |Real.log (1 - Real.sqrt (1 / 3))| ≤ Lu := by
    have hsq3_pos : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_lt1 : Real.sqrt (1 / 3) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq_le_u : Real.sqrt (1 / 3) ≤ u := by
      rw [show (1 / 3 : ℝ) = (μ / 3) / μ by field_simp [hμ₀.ne'], Real.sqrt_div (by positivity)]
      dsimp only [u]; rw [← Real.sqrt_sq hα.le]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hinf) hsq_pos.le
    rw [abs_of_neg (Real.log_neg (sub_pos.mpr hsq3_lt1) (by linarith only [hsq3_pos])), hLu_eq]
    linarith only
      [Real.log_le_log h1u (by linarith only [hsq_le_u] : 1 - u ≤ 1 - Real.sqrt (1 / 3))]
  have hR_nn : 0 ≤ R := by
    apply Real.log_nonneg; rw [one_le_div (by positivity)]; nlinarith only [hu₀, hu₁]
  have hA_eq : Real.log (μ / α ^ 2 - 1) - Real.log 2 = R - Lu := by
    have hpos_num : 0 < μ / α ^ 2 - 1 := by
      rw [sub_pos, one_lt_div (sq_pos_of_pos hα)]; exact hμ
    rw [← Real.log_div hpos_num.ne' two_ne_zero]
    have hrew : (μ / α ^ 2 - 1) / 2 = (1 - u) * ((1 + u) / (2 * u ^ 2)) := by
      dsimp only [u]; field_simp [hα.ne', hsq_pos.ne']; nlinarith only [hsq2]
    rw [hrew, Real.log_mul h1u.ne' (by positivity), hLu_eq]; ring
  have hnum_eq : Real.log ((Real.sqrt μ - α) / tol) = L - Lu := by
    have h1 : (Real.sqrt μ - α) / tol = (Real.sqrt μ / tol) * (1 - u) := by
      dsimp only [u]; field_simp [hsq_pos.ne', htol₀.ne']
    rw [h1, Real.log_mul (div_pos hsq_pos htol₀).ne' h1u.ne', hLu_eq]; ring
  set s := u * (1 + u)
  have hC_lb : (5 / 4 : ℝ) * s * (L - |Real.log (1 - Real.sqrt (1 / 3))|) ≤
      ((L - |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - r0)|) * |Real.log (1 - r)| := by
    have hnum_nn : 0 ≤ L - |Real.log (1 - Real.sqrt (1 / 3))| := by linarith only [hB_le, hL_ge2]
    have hratio : (5 / 4 : ℝ) * s ≤ |Real.log (1 - r)| / |Real.log (1 - r0)| := by
      rw [le_div_iff₀ hr0_abs_pos]
      calc
        (5 / 4 : ℝ) * s * |Real.log (1 - r0)| ≤ (5 / 4 : ℝ) * s * ((4 / 5 : ℝ) * η * μ) :=
          mul_le_mul_of_nonneg_left hr0_abs_ub (by positivity)
        _ = η * μ * s := by ring
        _ ≤ |Real.log (1 - r)| := hr_abs_lb
    calc
      (5 / 4 : ℝ) * s * (L - |Real.log (1 - Real.sqrt (1 / 3))|) =
          (L - |Real.log (1 - Real.sqrt (1 / 3))|) * ((5 / 4 : ℝ) * s) := by ring
      _ ≤ (L - |Real.log (1 - Real.sqrt (1 / 3))|) *
            (|Real.log (1 - r)| / |Real.log (1 - r0)|) :=
          mul_le_mul_of_nonneg_left hratio hnum_nn
      _ = ((L - |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - r0)|) *
            |Real.log (1 - r)| := by ring
  have hA_lb : s * ((7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu) ≤
      (1 / (2 * η * μ) * (Real.log (μ / α ^ 2 - 1) - Real.log 2)) * |Real.log (1 - r)| := by
    rw [hA_eq]
    have hD_le : R - Lu ≤ 0 := by
      rw [← hA_eq]
      have hpos_num : 0 < μ / α ^ 2 - 1 := by
        rw [sub_pos, one_lt_div (sq_pos_of_pos hα)]; exact hμ
      rw [← Real.log_div hpos_num.ne' two_ne_zero]
      apply Real.log_nonpos (div_nonneg hpos_num.le two_pos.le)
      rw [div_le_one two_pos, sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hα)]
      linarith only [hinf]
    have h1 := mul_le_mul_of_nonpos_left hr_abs_ub
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 / (2 * η * μ)) hD_le)
    have h2 : (1 / (2 * η * μ) * (R - Lu)) * (((7 / 5 : ℝ) * η * μ) * s) =
        s * ((7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu) := by field_simp [hη₀.ne', hμ₀.ne']; ring
    linarith only [h1, h2]
  have hB_nn : 0 ≤ (⌈Real.sqrt (μ / 3) * (1 / α)⌉ : ℝ) * |Real.log (1 - r)| := by positivity
  rw [div_le_iff₀ hr_abs_pos, hnum_eq, t2Id_def, add_mul, add_mul]
  suffices hmain : L - Lu ≤
      s * ((7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
        (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|)) by
    linarith only [hC_lb, hA_lb, hB_nn, hmain]
  have hs_lb0 : 9 / 10 ≤ s := by dsimp only [s]; nlinarith only [hu_half]
  by_cases hu1 : u ≤ 3 / 5
  · have hs_ub1 : s ≤ 24 / 25 := by dsimp only [s]; nlinarith only [hu₀, hu1]
    have hD_ge : -1 / 8 ≤ R - Lu := by
      rw [← hA_eq]
      have hpos_num : 0 < μ / α ^ 2 - 1 := by
        rw [sub_pos, one_lt_div (sq_pos_of_pos hα)]; exact hμ
      rw [← Real.log_div hpos_num.ne' two_ne_zero]
      have hquot : 8 / 9 ≤ (μ / α ^ 2 - 1) / 2 := by
        have hrew : (μ / α ^ 2 - 1) / 2 = (1 - u ^ 2) / (2 * u ^ 2) := by
          dsimp only [u]; field_simp [hα.ne', hsq_pos.ne']; nlinarith only [hsq2]
        rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hu₀, hu1]
      have hexp : Real.exp (-1 / 8) ≤ 8 / 9 := by
        have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
          have h0 := Real.add_one_le_exp (1 / 8 : ℝ)
          linarith only [h0]
        rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg]
        exact le_trans (inv_anti₀ (by norm_num) h1) (by norm_num)
      exact le_trans ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp)
        (Real.log_le_log (by norm_num) hquot)
    have hD_le : R - Lu ≤ 0 := by
      rw [← hA_eq]
      have hpos_num : 0 < μ / α ^ 2 - 1 := by
        rw [sub_pos, one_lt_div (sq_pos_of_pos hα)]; exact hμ
      rw [← Real.log_div hpos_num.ne' two_ne_zero]
      apply Real.log_nonpos (div_nonneg hpos_num.le two_pos.le)
      rw [div_le_one two_pos, sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hα)]
      linarith only [hinf]
    have hsD : -1 / 8 ≤ s * (R - Lu) := by nlinarith only [hs_lb0, hs_ub1, hD_ge, hD_le]
    have hsC : (9 / 8 : ℝ) * (L - 87 / 100) ≤
        (5 / 4 : ℝ) * s * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
      nlinarith only [hs_lb0, hB_le, hL_ge2]
    have hsplit_s : s * ((7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
        (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|)) =
        (7 / 10 : ℝ) * (s * (R - Lu)) +
          (5 / 4 : ℝ) * s * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by ring
    linarith only [hsD, hsC, hsplit_s, hL_ge2, hLu_ge_B, hB_ge]
  · push Not at hu1
    have hLu_ge910 : 9 / 10 ≤ Lu := by
      have hexp : Real.exp (9 / 10) ≤ 1 / (1 - u) := by
        have h1 : Real.exp (1 / 30) ≤ 30 / 29 :=
          exp_le_of_inv_le (by norm_num) (by norm_num)
        have he1 : Real.exp (9 / 10) ≤ 5 / 2 := by
          calc
            Real.exp (9 / 10) = (Real.exp (1 / 30)) ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (30 / 29 : ℝ) ^ 27 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 27
            _ ≤ 5 / 2 := by norm_num
        have h52 : (5 / 2 : ℝ) ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1u]; linarith only [hu1]
        linarith only [he1, h52]
      exact (Real.le_log_iff_exp_le (one_div_pos.mpr h1u)).mpr hexp
    by_cases hu2 : u ≤ 2 / 3
    · have hs_lb1 : 24 / 25 ≤ s := by dsimp only [s]; nlinarith only [hu1]
      have hR_ge : 3 / 5 ≤ R := by
        have hquot : 15 / 8 ≤ (1 + u) / (2 * u ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hu₀, hu2]
        have hexp : Real.exp (3 / 5) ≤ 15 / 8 := by
          have h2 : Real.exp (1 / 25) ≤ 25 / 24 :=
            exp_le_of_inv_le (by norm_num) (by norm_num)
          calc
            Real.exp (3 / 5) = (Real.exp (1 / 25)) ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (25 / 24 : ℝ) ^ 15 := pow_le_pow_left₀ (Real.exp_nonneg _) h2 15
            _ ≤ 15 / 8 := by norm_num
        exact le_trans ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp)
          (Real.log_le_log (by norm_num) hquot)
      have h_in : 0 ≤ (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
          (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
        linarith only [hR_ge, hLu_le_L, hB_le, hL_ge2]
      have hs_mul : (24 / 25 : ℝ) * ((7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
          (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|)) ≤
          s * ((7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
            (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|)) :=
        mul_le_mul_of_nonneg_right hs_lb1 h_in
      have h_in_lb : (7 / 10 : ℝ) * (3 / 5) - (7 / 10 : ℝ) * Lu +
          (5 / 4 : ℝ) * (L - 87 / 100) ≤
          (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
            (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
        linarith only [hR_ge, hB_le]
      linarith only [hs_mul, h_in_lb, hLu_ge910, hLu_le_L, hL_ge2]
    · push Not at hu2
      have hs_lb2 : 10 / 9 ≤ s := by dsimp only [s]; nlinarith only [hu2]
      have hLu_ge1 : 1 ≤ Lu := by
        have hexp : Real.exp 1 ≤ 1 / (1 - u) := by
          have he1 : Real.exp 1 ≤ 3 := by
            have h1 : Real.exp (1 / 6) ≤ 6 / 5 :=
              exp_le_of_inv_le (by norm_num) (by norm_num)
            calc
              Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 6
              _ ≤ 3 := by norm_num
          have h3 : (3 : ℝ) ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1u]; linarith only [hu2]
          linarith only [he1, h3]
        exact (Real.le_log_iff_exp_le (one_div_pos.mpr h1u)).mpr hexp
      by_cases hu3 : u ≤ 4 / 5
      · have hR_ge : 1 / 3 ≤ R := by
          have hquot : 45 / 32 ≤ (1 + u) / (2 * u ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hu₀, hu3]
          have hexp : Real.exp (1 / 3) ≤ 45 / 32 := by
            have h1 : Real.exp (1 / 30) ≤ 30 / 29 :=
              exp_le_of_inv_le (by norm_num) (by norm_num)
            calc
              Real.exp (1 / 3) = (Real.exp (1 / 30)) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ (30 / 29 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 10
              _ ≤ 45 / 32 := by norm_num
          exact le_trans ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp)
            (Real.log_le_log (by norm_num) hquot)
        have h_in : 0 ≤ (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
            (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
          linarith only [hR_ge, hLu_le_L, hB_le, hL_ge2]
        have hs_mul := mul_le_mul_of_nonneg_right hs_lb2 h_in
        have h_in_lb : (7 / 10 : ℝ) * (1 / 3) - (7 / 10 : ℝ) * Lu +
            (5 / 4 : ℝ) * (L - 87 / 100) ≤
            (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
              (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
          linarith only [hR_ge, hB_le]
        linarith only [hs_mul, h_in_lb, hLu_ge1, hLu_le_L, hL_ge2]
      · push Not at hu3
        have hLu_ge85 : 8 / 5 ≤ Lu := by
          have hexp : Real.exp (8 / 5) ≤ 1 / (1 - u) := by
            have h1 : Real.exp (1 / 160) ≤ 160 / 159 :=
              exp_le_of_inv_le (by norm_num) (by norm_num)
            have he1 : Real.exp (8 / 5) ≤ 5 := by
              calc
                Real.exp (8 / 5) = (Real.exp (1 / 160)) ^ 256 := by
                  rw [← Real.exp_nat_mul]; norm_num
                _ ≤ (160 / 159 : ℝ) ^ 256 := pow_le_pow_left₀ (Real.exp_nonneg _) h1 256
                _ ≤ 5 := by norm_num
            have h5 : (5 : ℝ) ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1u]; linarith only [hu3]
            linarith only [he1, h5]
          exact (Real.le_log_iff_exp_le (one_div_pos.mpr h1u)).mpr hexp
        by_cases hu4 : u ≤ 7 / 8
        · have hR_ge : 1 / 6 ≤ R := by
            have hquot : 60 / 49 ≤ (1 + u) / (2 * u ^ 2) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hu₀, hu4]
            have hexp : Real.exp (1 / 6) ≤ 60 / 49 := by
              have h1 : Real.exp (1 / 6) ≤ 6 / 5 :=
                exp_le_of_inv_le (by norm_num) (by norm_num)
              linarith only [h1, show (6 / 5 : ℝ) ≤ 60 / 49 by norm_num]
            exact le_trans ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp)
              (Real.log_le_log (by norm_num) hquot)
          have h_in : 0 ≤ (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
              (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
            linarith only [hR_ge, hLu_le_L, hB_le, hL_ge2]
          have hs_mul := mul_le_mul_of_nonneg_right hs_lb2 h_in
          have h_in_lb : (7 / 10 : ℝ) * (1 / 6) - (7 / 10 : ℝ) * Lu +
              (5 / 4 : ℝ) * (L - 87 / 100) ≤
              (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
                (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
            linarith only [hR_ge, hB_le]
          linarith only [hs_mul, h_in_lb, hLu_ge85, hLu_le_L, hL_ge2]
        · push Not at hu4
          have hLu_ge2 : 2 ≤ Lu := by
            have hexp : Real.exp 2 ≤ 1 / (1 - u) := by
              have h8 : (8 : ℝ) ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1u]; linarith only [hu4]
              linarith only [exp_two_le_eight, h8]
            exact (Real.le_log_iff_exp_le (one_div_pos.mpr h1u)).mpr hexp
          have h_in : 0 ≤ (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
              (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
            linarith only [hR_nn, hLu_le_L, hB_le, hL_ge2]
          have hs_mul := mul_le_mul_of_nonneg_right hs_lb2 h_in
          have h_in_lb : -(7 / 10 : ℝ) * Lu + (5 / 4 : ℝ) * (L - 87 / 100) ≤
              (7 / 10 : ℝ) * R - (7 / 10 : ℝ) * Lu +
                (5 / 4 : ℝ) * (L - |Real.log (1 - Real.sqrt (1 / 3))|) := by
            linarith only [hR_nn, hB_le]
          linarith only [hs_mul, h_in_lb, hLu_ge2, hLu_le_L, hL_ge2]

/-- Explicit `N = 2` upper-plateau convergence (`k ≥ T_2^{Id}(λ, (√λ / 8) ε, α, η)`):
`|d(k) - √λ| ≤ (√λ / 8) ε` and `|d(k)^2 - λ| ≤ (ε / 4) λ` (`main.tex` eq. (7), (8)). -/
theorem t2Id_mode_upper {α η μ ε : ℝ} (hα : 0 < α) (hμ : α ^ 2 < μ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη₀ : 0 < η) (hη₁ : η < 1 / (4 * μ))
    {k : ℕ} (hk : t2Id μ (Real.sqrt μ / 8 * ε) α η ≤ (k : ℝ)) :
    |scalarRec 2 α η μ k - Real.sqrt μ| ≤ Real.sqrt μ / 8 * ε ∧
      |(scalarRec 2 α η μ k) ^ 2 - μ| ≤ (ε / 4) * μ := by
  have hμ₀ : 0 < μ := lt_trans (sq_pos_of_pos hα) hμ
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ₀
  have hsq2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ₀.le
  have hη_bound : η < 1 / ((2 : ℕ) * μ ^ (2 - 2 / ((2 : ℕ) : ℝ))) := by
    have : μ ^ (2 - 2 / ((2 : ℕ) : ℝ)) = μ := by norm_num
    rw [this]; push_cast; rw [lt_div_iff₀ (by positivity)]
    nlinarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁]
  have hinv := scalarRec_mem_Icc_of_gt le_rfl hα hμ hη₀ hη_bound
  have hmono : Monotone (scalarRec 2 α η μ) := monotone_nat_of_le_succ fun j ↦ (hinv j).2.1
  have hrpow_half : μ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt μ := by
    push_cast; rw [← Real.sqrt_eq_rpow]
  have hdk_le_sq : scalarRec 2 α η μ k ≤ Real.sqrt μ := hrpow_half ▸ (hinv k).2.2
  set tol := Real.sqrt μ / 8 * ε; have htol₀ : 0 < tol := by positivity
  have htol_le_e0 : tol ≤ Real.sqrt μ * (1 - Real.sqrt (1 / 3)) := by
    have hsq3 : Real.sqrt (1 / 3) ≤ 3 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have htol_eq : tol = Real.sqrt μ / 8 * ε := rfl
    rw [htol_eq]
    nlinarith only [hsq_pos, hε₀, hε₁, hsq3]
  suffices herr : |scalarRec 2 α η μ k - Real.sqrt μ| ≤ tol by
    refine ⟨herr, ?_⟩
    have hdk_nonneg : 0 ≤ scalarRec 2 α η μ k := le_trans hα.le (hinv k).1
    have hsq_eq : (scalarRec 2 α η μ k) ^ 2 - μ =
        (scalarRec 2 α η μ k - Real.sqrt μ) * (scalarRec 2 α η μ k + Real.sqrt μ) := by
      linear_combination hsq2
    rw [hsq_eq, abs_mul, abs_of_pos (show 0 < scalarRec 2 α η μ k + Real.sqrt μ by linarith)]
    calc
      |scalarRec 2 α η μ k - Real.sqrt μ| * (scalarRec 2 α η μ k + Real.sqrt μ)
          ≤ tol * (2 * Real.sqrt μ) := mul_le_mul herr (by linarith) (by linarith) htol₀.le
      _ = (ε / 4) * μ := by dsimp only [tol]; linear_combination (ε / 4) * hsq2
  rw [abs_of_nonpos (sub_nonpos.mpr hdk_le_sq), neg_sub]
  by_cases htol_big : Real.sqrt μ - α ≤ tol
  · linarith [(hinv k).1]
  · push Not at htol_big
    set r0 := 2 * η * μ / 3
    have hr0_pos : 0 < r0 := by positivity
    have hr0_lt1 : r0 < 1 := by
      dsimp only [r0]; linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁]
    by_cases hinfl : α ^ 2 < μ / 3
    · set xc := Real.sqrt (μ / 3)
      have hxc_pos : 0 < xc := Real.sqrt_pos.mpr (by positivity)
      have hxc2 : xc ^ 2 = μ / 3 := Real.sq_sqrt (by positivity)
      have hα_xc : α < xc := by
        by_contra hle; push Not at hle
        have : xc ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hxc_pos.le hle 2; linarith
      have hxc_sq : xc < Real.sqrt μ := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hex_m : ∃ m : ℕ, xc ≤ scalarRec 2 α η μ m := by
        have ht := tendsto_scalarRec le_rfl hα ⟨hη₀, by
          rw [ite_eq_left hμ₀.le, abs_of_pos hμ₀, hrpow_half,
            max_eq_right (le_trans hα_xc.le hxc_sq.le),
            (show 2 * 2 - 2 = 2 by norm_num), hsq2]
          push_cast; linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁]⟩
        rw [max_eq_left hμ₀.le, hrpow_half] at ht
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht (Real.sqrt μ - xc) (sub_pos.mpr hxc_sq)
        have hK_dist := hK K le_rfl
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hrpow_half ▸ (hinv K).2.2)),
          neg_sub] at hK_dist
        exact ⟨K, by linarith⟩
      obtain ⟨m, hm_xc, hm_bound⟩ : ∃ m : ℕ, xc ≤ scalarRec 2 α η μ m ∧
          (m : ℝ) ≤ aFun α η μ + bFun α μ := by
        classical
        let m0 := Nat.find hex_m
        refine ⟨m0, Nat.find_spec hex_m, ?_⟩
        rcases Nat.eq_zero_or_pos m0 with hm0 | hm_pos
        · rw [hm0, Nat.cast_zero]
          have ha_nn : 0 ≤ aFun α η μ := by
            rw [aFun_def]; have hgt2 : 2 < μ / α ^ 2 - 1 := by
              rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hα)]; linarith
            exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log zero_lt_two hgt2.le))
          have hb_nn : 0 ≤ bFun α μ := by rw [bFun_def]; positivity
          linarith
        · set m1 := m0 - 1; have hm1_succ : m1 + 1 = m0 := Nat.sub_add_cancel hm_pos
          have hm1_xc : scalarRec 2 α η μ m1 < xc := by
            by_contra hge; push Not at hge; exact Nat.find_min hex_m (by omega) hge
          have hg_mono := gFun2_monotoneOn hμ₀
          set g : ℝ → ℝ := fun x ↦ x * (μ - x ^ 2)
          have hga_pos : 0 < g α := mul_pos hα (sub_pos.mpr hμ)
          have hstep_int : ∀ j < m1,
              η * (1 - (g (scalarRec 2 α η μ (j + 1)) - g (scalarRec 2 α η μ j)) / g α) ≤
                tNPlus 2 μ (scalarRec 2 α η μ (j + 1)) (scalarRec 2 α η μ j) := fun j hjm1 ↦ by
            have hj1_xc : scalarRec 2 α η μ (j + 1) ≤ xc := le_trans (hmono (by omega)) hm1_xc.le
            have hj0_pos : 0 < scalarRec 2 α η μ j := lt_of_lt_of_le hα (hinv j).1
            have hj1_pos : 0 < scalarRec 2 α η μ (j + 1) := lt_of_lt_of_le hα (hinv (j + 1)).1
            have hj1_2 : scalarRec 2 α η μ (j + 1) ^ 2 < μ := by
              have := pow_le_pow_left₀ hj1_pos.le hj1_xc 2; linarith
            have hgj1_pos : 0 < g (scalarRec 2 α η μ (j + 1)) :=
              mul_pos hj1_pos (sub_pos.mpr hj1_2)
            have hgj_mono : g (scalarRec 2 α η μ j) ≤ g (scalarRec 2 α η μ (j + 1)) :=
              hg_mono ⟨hj0_pos.le, le_trans (hinv j).2.1 hj1_xc⟩ ⟨hj1_pos.le,
                hj1_xc⟩ (hinv j).2.1
            have hga_le : g α ≤ g (scalarRec 2 α η μ (j + 1)) :=
              hg_mono ⟨hα.le, hα_xc.le⟩ ⟨hj1_pos.le, hj1_xc⟩ (hinv (j + 1)).1
            have hint_lb : (scalarRec 2 α η μ (j + 1) - scalarRec 2 α η μ j) /
                g (scalarRec 2 α η μ (j + 1)) ≤
                tNPlus 2 μ (scalarRec 2 α η μ (j + 1)) (scalarRec 2 α η μ j) := by
              rw [tNPlus_def]; simp only [Nat.reduceSubDiff, pow_one]; dsimp only [g] at hgj1_pos ⊢
              have hint_j := tNPlus_integrable (N := 2) hj0_pos (hinv j).2.1 hj1_2
              simp only [Nat.reduceSubDiff, pow_one] at hint_j
              have hm := intervalIntegral.integral_mono_on (hinv j).2.1 intervalIntegrable_const
                hint_j (fun x hx ↦ one_div_le_one_div_of_le
                  (mul_pos (lt_of_lt_of_le hj0_pos hx.1)
                    (sub_pos.mpr (lt_of_le_of_lt
                      (pow_le_pow_left₀ (lt_of_lt_of_le hj0_pos hx.1).le hx.2 2) hj1_2)))
                  (hg_mono ⟨(lt_of_lt_of_le hj0_pos hx.1).le, le_trans hx.2 hj1_xc⟩
                    ⟨hj1_pos.le, hj1_xc⟩ hx.2))
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hm; exact hm
            have hstep_eq : scalarRec 2 α η μ (j + 1) - scalarRec 2 α η μ j =
                η * g (scalarRec 2 α η μ j) := by
              rw [scalarRec_succ]; dsimp only [g]
              simp only [Nat.reduceSubDiff, pow_one]; ring
            have hdiv_le := div_le_div_of_nonneg_left (sub_nonneg.mpr hgj_mono) hga_pos hga_le
            have hrew : g (scalarRec 2 α η μ j) / g (scalarRec 2 α η μ (j + 1)) =
                1 - (g (scalarRec 2 α η μ (j + 1)) - g (scalarRec 2 α η μ j)) /
                  g (scalarRec 2 α η μ (j + 1)) := by field_simp [hgj1_pos.ne']; ring
            rw [hstep_eq, mul_div_assoc, hrew] at hint_lb; nlinarith
          have hsum_int : ∀ n ≤ m1,
              η * ((n : ℝ) - (g (scalarRec 2 α η μ n) - g α) / g α) ≤
                tNPlus 2 μ (scalarRec 2 α η μ n) α := fun n hn ↦ by
            induction n with
            | zero =>
                simp only [Nat.cast_zero, scalarRec_zero, sub_self, zero_div, mul_zero]
                rw [tNPlus_def, integral_same]
            | succ n ih =>
                have hn1_2 : scalarRec 2 α η μ (n + 1) ^ 2 < μ := by
                  have := pow_le_pow_left₀ (lt_of_lt_of_le hα (hinv (n + 1)).1).le
                    (le_trans (hmono (by omega)) hm1_xc.le) 2; linarith
                have hadj := tNPlus_add hα (hinv n).1 (hinv n).2.1 hn1_2
                have hs := hstep_int n (Nat.lt_of_succ_le hn)
                have ih' := ih (Nat.le_of_succ_le hn)
                push_cast
                have halg : η * ((n : ℝ) + 1 - (g (scalarRec 2 α η μ (n + 1)) - g α) / g α) =
                    η * ((n : ℝ) - (g (scalarRec 2 α η μ n) - g α) / g α) +
                      η * (1 - (g (scalarRec 2 α η μ (n + 1)) - g (scalarRec 2 α η μ n)) / g α) :=
                        by
                  field_simp [hga_pos.ne']; ring
                linarith
          have hs_m1 := hsum_int m1 le_rfl
          have hadj_xc := tNPlus_add hα (hinv m1).1 hm1_xc.le (by linarith [hxc2] : xc ^ 2 < μ)
          have hnneg_xc := tNPlus_nonneg (lt_of_lt_of_le hα (hinv m1).1) hm1_xc.le (by linarith
            [hxc2] : xc ^ 2 < μ)
          have hgm1_le : g (scalarRec 2 α η μ m1) ≤ xc * (2 / 3 * μ) := by
            have h1 := hg_mono ⟨(lt_of_lt_of_le hα (hinv m1).1).le, hm1_xc.le⟩ ⟨hxc_pos.le,
              le_rfl⟩ hm1_xc.le
            dsimp only [g] at h1 ⊢; rw [hxc2] at h1; linarith
          have hga_ge : α * (2 / 3 * μ) ≤ g α := by dsimp only [g]; nlinarith
          have hgratio : g (scalarRec 2 α η μ m1) / g α ≤ bFun α μ := by
            calc
              g (scalarRec 2 α η μ m1) / g α ≤ (xc * (2 / 3 * μ)) / (α * (2 / 3 * μ)) :=
                div_le_div₀ (by positivity) hgm1_le (by positivity) hga_ge
              _ = xc * (1 / α) := by field_simp [hμ₀.ne', hα.ne']
              _ ≤ bFun α μ := Int.le_ceil _
          have ha_eq : (1 / η) * tNPlus 2 μ xc α = aFun α η μ := by
            rw [tNPlus_two_eq hα hα_xc.le (by linarith [hxc2]), hxc2]
            have hdiv3 : μ / (μ / 3) - 1 = 2 := by field_simp [hμ₀.ne']; ring
            rw [hdiv3]; rw [aFun_def]; ring
          have hm1_cast : ((m1 : ℝ) + 1) = (m0 : ℝ) := by exact_mod_cast hm1_succ
          have h1 : (m1 : ℝ) - (g (scalarRec 2 α η μ m1) - g α) / g α ≤
            (1 / η) * tNPlus 2 μ xc α := by
            rw [one_div_mul_eq_div, le_div_iff₀' hη₀]; linarith
          have h2 : (m1 : ℝ) - (g (scalarRec 2 α η μ m1) - g α) / g α =
              (m0 : ℝ) - g (scalarRec 2 α η μ m1) / g α := by
                rw [← hm1_cast]; field_simp [hga_pos.ne']; ring
          linarith
      have hdeco : t2Id μ tol α η = aFun α η μ + bFun α μ + cFun ε η μ := by
        rw [t2Id_def, aFun_def, bFun_def, cFun_def, kEps_def]; dsimp only [tol]
        rw [show Real.sqrt μ / (Real.sqrt μ / 8 * ε) = 8 / ε by field_simp [hsq_pos.ne', hε₀.ne'],
          show 2 / 3 * η * μ = 2 * η * μ / 3 by ring]
      have hc_nn : 0 ≤ cFun ε η μ := by
        rw [cFun_def, kEps_def]
        have hlog8 : 2 ≤ Real.log (8 / ε) := (Real.le_log_iff_exp_le (by positivity)).mpr
          (le_trans exp_two_le_eight (le_div_self (by norm_num) hε₀ hε₁.le))
        exact div_nonneg (by linarith [abs_log_one_sub_sqrt_third_le_one]) (abs_nonneg _)
      have hk_split : aFun α η μ + bFun α μ + cFun ε η μ ≤ (k : ℝ) := by
        rw [← hdeco]; exact hk
      have hm_le_k_real : (m : ℝ) ≤ (k : ℝ) := by linarith only [hc_nn, hk_split, hm_bound]
      have hm_le_k : m ≤ k := Nat.cast_le.mp hm_le_k_real
      let e : ℕ → ℝ := fun j ↦ Real.sqrt μ - scalarRec 2 α η μ (m + j)
      have he_step : ∀ j, e (j + 1) ≤ (1 - r0) * e j := fun j ↦ by
        set x := scalarRec 2 α η μ (m + j)
        have hfac : e (j + 1) = e j * (1 - η * x * (Real.sqrt μ + x)) := by
          change Real.sqrt μ - scalarRec 2 α η μ (m + (j + 1)) =
            (Real.sqrt μ - x) * (1 - η * x * (Real.sqrt μ + x))
          rw [Nat.add_succ, scalarRec_succ]
          have : x ^ 2 - μ = (x - Real.sqrt μ) * (x + Real.sqrt μ) := by linear_combination hsq2
          simp only [Nat.reduceSubDiff, pow_one]; linear_combination η * x * this
        have hcoeff : r0 ≤ η * x * (Real.sqrt μ + x) := by
          have hx_xc : Real.sqrt (μ / 3) ≤ x := le_trans hm_xc (hmono (Nat.le_add_right m j))
          have hsq3_le : Real.sqrt (μ / 3) ≤ Real.sqrt μ :=
            Real.sqrt_le_sqrt (by linarith only [hμ₀] : μ / 3 ≤ μ)
          have h1 : Real.sqrt (μ / 3) * (Real.sqrt (μ / 3) + Real.sqrt (μ / 3)) ≤
              x * (Real.sqrt μ + x) :=
            mul_le_mul hx_xc (by linarith only [hx_xc, hsq3_le]) (by positivity)
              (le_trans hα.le (hinv (m + j)).1)
          have h2 : Real.sqrt (μ / 3) * (Real.sqrt (μ / 3) + Real.sqrt (μ / 3)) = 2 / 3 * μ := by
            linarith only [Real.mul_self_sqrt (by positivity : 0 ≤ μ / 3)]
          dsimp only [r0]; nlinarith only [h1, h2, hη₀]
        have hej_nn : 0 ≤ e j := sub_nonneg.mpr (hrpow_half ▸ (hinv (m + j)).2.2)
        have h1_le : 1 - η * x * (Real.sqrt μ + x) ≤ 1 - r0 := sub_le_sub_left hcoeff 1
        rw [hfac]; exact le_trans (mul_le_mul_of_nonneg_left h1_le hej_nn) (mul_comm _ _).le
      have he₀_le : e 0 ≤ Real.sqrt μ * (1 - Real.sqrt (1 / 3)) := by
        change Real.sqrt μ - scalarRec 2 α η μ (m + 0) ≤ _
        rw [Nat.add_zero]
        have : xc = Real.sqrt μ * Real.sqrt (1 / 3) := by
          dsimp only [xc]; rw [show μ / 3 = μ * (1 / 3) by ring, Real.sqrt_mul hμ₀.le]
        linarith only [this, hm_xc]
      have hkm : Real.log ((Real.sqrt μ * (1 - Real.sqrt (1 / 3))) / tol) / |Real.log (1 - r0)| ≤
          ((k - m : ℕ) : ℝ) := by
        have hpos : 0 < 1 - Real.sqrt (1 / 3) := by
          have h1 : Real.sqrt (1 / 3) < 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith only [h1]
        have hlt1 : 1 - Real.sqrt (1 / 3) < 1 := by
          linarith only [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]
        rw [mul_div_right_comm, Real.log_mul (div_pos hsq_pos htol₀).ne' hpos.ne',
          Nat.cast_sub hm_le_k]
        have hc_eq : (Real.log (Real.sqrt μ / tol) + Real.log (1 - Real.sqrt (1 / 3))) /
            |Real.log (1 - r0)| = cFun ε η μ := by
          rw [cFun_def, kEps_def]; dsimp only [tol, r0]
          rw [show Real.sqrt μ / (Real.sqrt μ / 8 * ε) = 8 / ε by field_simp [hsq_pos.ne', hε₀.ne'],
            abs_of_neg (Real.log_neg hpos hlt1), show 2 / 3 * η * μ = 2 * η * μ / 3 by ring,
            sub_neg_eq_add]
        have hm_sub : aFun α η μ + bFun α μ + cFun ε η μ - (aFun α η μ + bFun α μ) ≤
            (k : ℝ) - (m : ℝ) := sub_le_sub hk_split hm_bound
        rw [add_sub_cancel_left] at hm_sub
        calc
          (Real.log (Real.sqrt μ / tol) + Real.log (1 - Real.sqrt (1 / 3))) /
              |Real.log (1 - r0)| = cFun ε η μ := hc_eq
          _ ≤ (k : ℝ) - (m : ℝ) := hm_sub
      have he_km := geom_decay_steps hr0_pos hr0_lt1 htol₀ htol_le_e0 he₀_le he_step hkm
      have hk_eq : m + (k - m) = k := Nat.add_sub_of_le hm_le_k
      change Real.sqrt μ - scalarRec 2 α η μ (m + (k - m)) ≤ tol at he_km
      rw [hk_eq] at he_km
      exact he_km
    · push Not at hinfl
      set r := η * α * (Real.sqrt μ + α)
      have hr₁ : r < 1 := by
        have hlt1 : η * (4 * μ) < 1 := (lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁
        have hα_lt : α < Real.sqrt μ := by
          by_contra hle; push Not at hle; have : Real.sqrt μ ^ 2 ≤ α ^ 2 :=
            pow_le_pow_left₀ hsq_pos.le hle 2; linarith only [this, hsq2, hμ]
        have hmul : α * (Real.sqrt μ + α) < Real.sqrt μ * (Real.sqrt μ + Real.sqrt μ) :=
          mul_lt_mul' hα_lt.le (by linarith only [hα_lt]) (by positivity) hsq_pos
        dsimp only [r]; nlinarith only [hmul, hsq2, hlt1, hη₀]
      have hk_ge := le_trans (t2Id_ge_log_of_ge_third hα hμ hinfl hε₀ hε₁ hη₀ hη₁ htol_big) hk
      set e : ℕ → ℝ := fun j ↦ Real.sqrt μ - scalarRec 2 α η μ j
      have he₀ : e 0 ≤ Real.sqrt μ - α := by dsimp only [e]; rw [scalarRec_zero]
      have he_step : ∀ j : ℕ, e (j + 1) ≤ (1 - r) * e j := fun j ↦ by
        set x := scalarRec 2 α η μ j
        have hfac : e (j + 1) = e j * (1 - η * x * (Real.sqrt μ + x)) := by
          dsimp only [e]; rw [scalarRec_succ]
          have hpow1 : x ^ (2 - 1) = x := by norm_num
          have hsqd : x ^ 2 - μ = (x - Real.sqrt μ) * (x + Real.sqrt μ) := by
            linear_combination hsq2
          rw [hpow1]; linear_combination η * x * hsqd
        have hcoeff : r ≤ η * x * (Real.sqrt μ + x) := by
          have h1 : α * (Real.sqrt μ + α) ≤ x * (Real.sqrt μ + x) :=
            mul_le_mul (hinv j).1 (add_le_add_right (hinv j).1 (Real.sqrt μ))
              (add_pos hsq_pos hα).le (le_trans hα.le (hinv j).1)
          have hr_eq : r = η * α * (Real.sqrt μ + α) := rfl
          rw [hr_eq, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hη₀.le
        have hej_nn : 0 ≤ e j := sub_nonneg.mpr (hrpow_half ▸ (hinv j).2.2)
        have h1_le : 1 - η * x * (Real.sqrt μ + x) ≤ 1 - r := sub_le_sub_left hcoeff 1
        calc
          e (j + 1) = e j * (1 - η * x * (Real.sqrt μ + x)) := hfac
          _ ≤ e j * (1 - r) := mul_le_mul_of_nonneg_left h1_le hej_nn
          _ = (1 - r) * e j := mul_comm _ _
      exact geom_decay_steps (by positivity) hr₁ htol₀ htol_big.le he₀ he_step hk_ge

/-- Explicit `N = 2` small-mode bound (`k ≤ T_1(λ, ε', α, η)`): `d(k)^2 ≤ (ε' / (1 - ε')) λ`
(`main.tex` eq. (6), Theorem 3.5). -/
theorem t1Threshold_mode_upper {α η μ ε' : ℝ} (hα : 0 < α) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3)
    (hαμ : α ^ 2 < ε' * μ) (hη₀ : 0 < η) (hη₁ : η < 1 / (4 * μ))
    {k : ℕ} (hk : (k : ℝ) ≤ t1Threshold μ ε' α η) :
    (scalarRec 2 α η μ k) ^ 2 ≤ (ε' / (1 - ε')) * μ := by
  have h1ε' : 0 < 1 - ε' := by linarith
  have hμ₀ : 0 < μ := pos_of_mul_pos_right (lt_trans (sq_pos_of_pos hα) hαμ) hε'₀.le
  have hratio_lt_half : ε' / (1 - ε') < 1 / 2 := by rw [div_lt_div_iff₀ h1ε' two_pos]; linarith
  have hα_lt_μ : α ^ 2 < μ := lt_trans hαμ (mul_lt_of_lt_one_left hμ₀ (by linarith))
  have hη_bound : η < 1 / ((2 : ℕ) * μ ^ (2 - 2 / ((2 : ℕ) : ℝ))) := by
    have : μ ^ (2 - 2 / ((2 : ℕ) : ℝ)) = μ := by norm_num
    rw [this]; push_cast; rw [lt_div_iff₀ (by positivity)]
    nlinarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hη₁]
  have hinv := scalarRec_mem_Icc_of_gt le_rfl hα hα_lt_μ hη₀ hη_bound
  set ymax := Real.sqrt (ε' / (1 - ε') * μ)
  have hymax_pos : 0 < ymax := Real.sqrt_pos.mpr (by positivity)
  have hymax2 : ymax ^ 2 = ε' / (1 - ε') * μ := Real.sq_sqrt (by positivity)
  have hα_ymax : α < ymax := by
    by_contra hle; push Not at hle
    have h1 : ymax ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hymax_pos.le hle 2
    have h2 : ε' < ε' / (1 - ε') := by rw [lt_div_iff₀ h1ε']; nlinarith
    linarith [mul_lt_mul_of_pos_right h2 hμ₀]
  have hymax2_lt : ymax ^ 2 < μ := by rw [hymax2]; nlinarith
  by_contra hgt; push Not at hgt
  have hk_ymax : ymax < scalarRec 2 α η μ k := by
    by_contra hle; push Not at hle
    have : scalarRec 2 α η μ k ^ 2 ≤ ymax ^ 2 := pow_le_pow_left₀ (le_trans hα.le (hinv k).1) hle 2
    linarith
  set xc := Real.sqrt (μ / 3)
  have hxc_pos : 0 < xc := Real.sqrt_pos.mpr (by positivity)
  have hxc2 : xc ^ 2 = μ / 3 := Real.sq_sqrt (by positivity)
  have hg_mono := gFun2_monotoneOn hμ₀
  -- Split at y_split = min ymax xc: below xc cost is ≤ η; above xc cost is ≤ (4/3) η
  set ys := min ymax xc
  have hα_ys : α ≤ ys := by
    refine le_min hα_ymax.le ?_
    by_contra hlt; push Not at hlt
    have : xc ^ 2 < α ^ 2 := pow_lt_pow_left₀ hlt hxc_pos.le (by decide)
    linarith [show α ^ 2 < μ / 3 by nlinarith]
  have hys2_lt : ys ^ 2 < μ :=
    lt_of_le_of_lt (pow_le_pow_left₀ (lt_of_lt_of_le hα hα_ys).le (min_le_left _ _) 2) hymax2_lt
  have hstep_cost : ∀ j : ℕ,
      tNPlus 2 μ (min (scalarRec 2 α η μ (j + 1)) ys) (min (scalarRec 2 α η μ j) ys) +
        (3 / 4 : ℝ) * tNPlus 2 μ (max (min (scalarRec 2 α η μ (j + 1)) ymax) ys)
          (max (min (scalarRec 2 α η μ j) ymax) ys) ≤ η := fun j ↦ by
    have hdj_pos : 0 < scalarRec 2 α η μ j := lt_of_lt_of_le hα (hinv j).1
    have hdj2_lt : scalarRec 2 α η μ j ^ 2 < μ := by
      have hdj_lt_sq : scalarRec 2 α η μ j < Real.sqrt μ := by
        have h := (scalarRec_lt_of_gt le_rfl hα hα_lt_μ hη₀ hη_bound j).2.2
        have hhalf : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
        rwa [hhalf, ← Real.sqrt_eq_rpow] at h
      have h2 := pow_lt_pow_left₀ hdj_lt_sq hdj_pos.le two_ne_zero
      have hsq_mu : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ₀.le
      linarith only [h2, hsq_mu]
    have hgdj_pos : 0 < scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2) :=
      mul_pos hdj_pos (sub_pos.mpr hdj2_lt)
    -- Part 1: integral on [a1, b1] ⊆ [α, xc] is ≤ (b1 - a1) / g(d j)
    set a1 := min (scalarRec 2 α η μ j) ys; set b1 := min (scalarRec 2 α η μ (j + 1)) ys
    have ha1_pos : 0 < a1 := lt_min hdj_pos (lt_of_lt_of_le hα hα_ys)
    have ha1_b1 : a1 ≤ b1 := min_le_min_right ys (hinv j).2.1
    have hb1_ys : b1 ≤ ys := min_le_right _ _
    have hb1_xc : b1 ≤ xc := le_trans hb1_ys (min_le_right _ _)
    have hint1 : tNPlus 2 μ b1 a1 ≤
      (b1 - a1) / (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)) := by
      rcases eq_or_lt_of_le ha1_b1 with heq | hlt1
      · rw [heq]; rw [tNPlus_def]; rw [integral_same]; simp
      · have hdj_lt_ys : scalarRec 2 α η μ j < ys := by
          by_contra hle; push Not at hle
          have ha1_eq : a1 = ys := min_eq_right hle
          have hb1_eq : b1 = ys := min_eq_right (le_trans hle (hinv j).2.1)
          linarith only [hlt1, ha1_eq, hb1_eq]
        have ha1_eq_dj : a1 = scalarRec 2 α η μ j := min_eq_left hdj_lt_ys.le
        have hdj_xc : scalarRec 2 α η μ j ≤ xc := le_trans hdj_lt_ys.le (min_le_right _ _)
        rw [tNPlus_def]; simp only [Nat.reduceSubDiff, pow_one]
        have hint_ab := tNPlus_integrable (N := 2) ha1_pos ha1_b1
          (lt_of_le_of_lt (pow_le_pow_left₀ (le_trans ha1_pos.le ha1_b1) hb1_ys 2) hys2_lt)
        simp only [Nat.reduceSubDiff, pow_one] at hint_ab
        have hm := intervalIntegral.integral_mono_on ha1_b1 hint_ab
          intervalIntegrable_const fun x hx ↦ one_div_le_one_div_of_le hgdj_pos
            (hg_mono ⟨hdj_pos.le, hdj_xc⟩
              ⟨(lt_of_lt_of_le ha1_pos hx.1).le, le_trans hx.2 hb1_xc⟩
              (ha1_eq_dj ▸ hx.1))
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hm; exact hm
    -- Part 2: integral on [a2, b2] ⊆ [xc, ymax] is ≤ (b2 - a2) / ((3/4) * g(d j))
    set a2 := max (min (scalarRec 2 α η μ j) ymax) ys
    set b2 := max (min (scalarRec 2 α η μ (j + 1)) ymax) ys
    have ha2_pos : 0 < a2 := lt_of_lt_of_le (lt_of_lt_of_le hα hα_ys) (le_max_right _ _)
    have ha2_b2 : a2 ≤ b2 := max_le_max_right ys (min_le_min_right ymax (hinv j).2.1)
    have hb2_ym : b2 ≤ ymax := max_le (min_le_right _ _) (min_le_left _ _)
    have hint2 : (3 / 4 : ℝ) * tNPlus 2 μ b2 a2 ≤
        (b2 - a2) / (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)) := by
      rcases eq_or_lt_of_le ha2_b2 with heq | hlt
      · rw [heq]; rw [tNPlus_def]; rw [integral_same]; simp
      · have hxc_lt_ym : xc < ymax := by
          by_contra hle; push Not at hle
          have hys_ym : ys = ymax := min_eq_left hle
          have : a2 = b2 := by dsimp only [a2, b2]; rw [hys_ym, max_eq_right (min_le_right _ _),
            max_eq_right (min_le_right _ _)]
          linarith only [hlt, this]
        have hys_xc : ys = xc := min_eq_right hxc_lt_ym.le
        have hgdj_xc : scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2) ≤ xc * (μ - xc ^ 2) := by
          by_cases hdj_xc : scalarRec 2 α η μ j ≤ xc
          · exact hg_mono ⟨hdj_pos.le, hdj_xc⟩ ⟨hxc_pos.le, le_rfl⟩ hdj_xc
          · push Not at hdj_xc
            have hfac : (scalarRec 2 α η μ j - xc) *
                (scalarRec 2 α η μ j ^ 2 + scalarRec 2 α η μ j * xc + xc ^ 2 - μ) =
                xc * (μ - xc ^ 2) - scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2) := by ring
            have hpos2 : μ ≤ scalarRec 2 α η μ j ^ 2 + scalarRec 2 α η μ j * xc + xc ^ 2 := by
              have : xc ^ 2 ≤ scalarRec 2 α η μ j ^ 2 :=
                pow_le_pow_left₀ hxc_pos.le hdj_xc.le 2; nlinarith [hxc2]
            have hmul_nn : 0 ≤ (scalarRec 2 α η μ j - xc) *
                (scalarRec 2 α η μ j ^ 2 + scalarRec 2 α η μ j * xc + xc ^ 2 - μ) :=
              mul_nonneg (sub_nonneg.mpr hdj_xc.le) (sub_nonneg.mpr hpos2)
            linarith only [hfac, hmul_nn]
        have hym_xc : (3 / 4 : ℝ) * (xc * (μ - xc ^ 2)) ≤ ymax * (μ - ymax ^ 2) := by
          have hxc_val : xc * (μ - xc ^ 2) = (2 / 3 : ℝ) * μ * xc := by rw [hxc2]; ring
          have hym2_le : ymax ^ 2 ≤ (1 / 2 : ℝ) * μ := by
            rw [hymax2]; exact mul_le_mul_of_nonneg_right hratio_lt_half.le hμ₀.le
          have hym_val : (1 / 2 : ℝ) * μ * ymax ≤ ymax * (μ - ymax ^ 2) := by
            nlinarith [hymax_pos]
          calc
            (3 / 4 : ℝ) * (xc * (μ - xc ^ 2)) = (1 / 2 : ℝ) * μ * xc := by rw [hxc_val]; ring
            _ ≤ (1 / 2 : ℝ) * μ * ymax :=
              mul_le_mul_of_nonneg_left hxc_lt_ym.le (by positivity)
            _ ≤ ymax * (μ - ymax ^ 2) := hym_val
        rw [tNPlus_def]; simp only [Nat.reduceSubDiff, pow_one]
        have hint_ab2 := tNPlus_integrable (N := 2) ha2_pos ha2_b2
          (lt_of_le_of_lt (pow_le_pow_left₀ (le_trans ha2_pos.le ha2_b2) hb2_ym 2) hymax2_lt)
        simp only [Nat.reduceSubDiff, pow_one] at hint_ab2
        have hm := intervalIntegral.integral_mono_on ha2_b2 hint_ab2
          intervalIntegrable_const fun x hx ↦ one_div_le_one_div_of_le
            (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hgdj_pos) (by
            have hx_ym : x ≤ ymax := le_trans hx.2 hb2_ym
            have hx_ge_xc : xc ≤ x := by
              have ha2_ge_xc : xc ≤ a2 := by rw [← hys_xc]; exact le_max_right _ _
              exact le_trans ha2_ge_xc hx.1
            have hx_ge_ym : ymax * (μ - ymax ^ 2) ≤ x * (μ - x ^ 2) := by
              have hfac : (ymax - x) * (x ^ 2 + x * ymax + ymax ^ 2 - μ) =
                  x * (μ - x ^ 2) - ymax * (μ - ymax ^ 2) := by ring
              have hge2 : μ ≤ x ^ 2 + x * ymax + ymax ^ 2 := by
                have hx2 : xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc_pos.le hx_ge_xc 2
                have hym2 : xc ^ 2 ≤ ymax ^ 2 := pow_le_pow_left₀ hxc_pos.le hxc_lt_ym.le 2
                have hxy : xc ^ 2 ≤ x * ymax := by
                  rw [pow_two]
                  exact mul_le_mul hx_ge_xc hxc_lt_ym.le hxc_pos.le (le_trans hxc_pos.le hx_ge_xc)
                linarith only [hxc2, hx2, hym2, hxy]
              have hmul_nn : 0 ≤ (ymax - x) * (x ^ 2 + x * ymax + ymax ^ 2 - μ) :=
                mul_nonneg (sub_nonneg.mpr hx_ym) (sub_nonneg.mpr hge2)
              linarith only [hfac, hmul_nn]
            linarith only [hgdj_xc, hym_xc, hx_ge_ym]
          )
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hm
        have hdiv_eq : (3 / 4 : ℝ) * ((b2 - a2) / ((3 / 4 : ℝ) *
            (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)))) =
            (b2 - a2) / (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)) := by
          field_simp [hgdj_pos.ne']
        have hm34 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 3 / 4)
        linarith only [hm34, hdiv_eq]
    -- Combine `(b1 - a1) + (b2 - a2) ≤ d(j+1) - d(j) = η * g(d j)`
    have hwidth : (b1 - a1) + (b2 - a2) ≤ scalarRec 2 α η μ (j + 1) - scalarRec 2 α η μ j := by
      have hys_ym : ys ≤ ymax := min_le_left _ _
      have ha1_eq : a1 = min (min (scalarRec 2 α η μ j) ymax) ys := by
        dsimp only [a1]; rw [min_assoc, min_eq_right hys_ym]
      have hb1_eq : b1 = min (min (scalarRec 2 α η μ (j + 1)) ymax) ys := by
        dsimp only [b1]; rw [min_assoc, min_eq_right hys_ym]
      have ha_sum : a1 + a2 = min (scalarRec 2 α η μ j) ymax + ys := by
        rw [ha1_eq]; dsimp only [a2]; exact min_add_max _ _
      have hb_sum : b1 + b2 = min (scalarRec 2 α η μ (j + 1)) ymax + ys := by
        rw [hb1_eq]; dsimp only [b2]; exact min_add_max _ _
      have hmin_diff : min (scalarRec 2 α η μ (j + 1)) ymax ≤
          min (scalarRec 2 α η μ j) ymax + (scalarRec 2 α η μ (j + 1) - scalarRec 2 α η μ j) := by
        rcases le_total (scalarRec 2 α η μ j) ymax with hle | hle
        · rw [min_eq_left hle, add_sub_cancel]; exact min_le_left _ _
        · rw [min_eq_right hle]
          exact le_trans (min_le_right _ _) (le_add_of_nonneg_right (sub_nonneg.mpr (hinv j).2.1))
      calc
        (b1 - a1) + (b2 - a2) = (b1 + b2) - (a1 + a2) := by ring
        _ = min (scalarRec 2 α η μ (j + 1)) ymax - min (scalarRec 2 α η μ j) ymax := by
          rw [hb_sum, ha_sum]; ring
        _ ≤ scalarRec 2 α η μ (j + 1) - scalarRec 2 α η μ j := by linarith only [hmin_diff]
    have hstep_eq : (scalarRec 2 α η μ (j + 1) - scalarRec 2 α η μ j) /
        (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)) = η := by
      rw [scalarRec_succ]; simp only [Nat.reduceSubDiff, pow_one]
      have : (scalarRec 2 α η μ j - η * scalarRec 2 α η μ j * (scalarRec 2 α η μ j ^ 2 - μ)) -
          scalarRec 2 α η μ j = η * (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)) := by ring
      rw [this]; field_simp [hgdj_pos.ne']
    have hsum_div : ((b1 - a1) +
      (b2 - a2)) / (scalarRec 2 α η μ j * (μ - scalarRec 2 α η μ j ^ 2)) ≤ η := by
      conv_rhs => rw [← hstep_eq]
      exact div_le_div_of_nonneg_right hwidth hgdj_pos.le
    rw [add_div] at hsum_div; linarith only [hint1, hint2, hsum_div]
  have hsum_cost : ∀ n : ℕ,
      tNPlus 2 μ (min (scalarRec 2 α η μ n) ys) α +
        (3 / 4 : ℝ) * tNPlus 2 μ (max (min (scalarRec 2 α η μ n) ymax) ys) ys ≤ (n : ℝ) * η := fun
          n ↦ by
    induction n with
    | zero =>
        simp only [scalarRec_zero, min_eq_left hα_ys, min_eq_left hα_ymax.le, max_eq_right hα_ys,
          Nat.cast_zero, zero_mul]
        rw [tNPlus_def, tNPlus_def, integral_same, integral_same]; norm_num
    | succ n ih =>
        have hadj1 := tNPlus_add hα (le_min (hinv n).1 hα_ys) (min_le_min_right ys (hinv n).2.1)
          (lt_of_le_of_lt (pow_le_pow_left₀ (le_min (lt_of_lt_of_le hα (hinv (n + 1)).1).le
            (lt_of_lt_of_le hα hα_ys).le) (min_le_right _ _) 2) hys2_lt)
        have hadj2 := tNPlus_add (lt_of_lt_of_le hα hα_ys) (le_max_right _ _)
          (max_le_max_right ys (min_le_min_right ymax (hinv n).2.1))
          (lt_of_le_of_lt (pow_le_pow_left₀ (lt_of_lt_of_le (lt_of_lt_of_le hα hα_ys)
            (le_max_right _ _)).le
            (max_le (min_le_right _ _) (min_le_left _ _)) 2) hymax2_lt)
        have hs := hstep_cost n
        push_cast; linarith only [ih, hs, hadj1, hadj2]
  have hcost_k := hsum_cost k
  have hmin_k : min (scalarRec 2 α η μ k) ys = ys :=
    min_eq_right (le_trans (min_le_left _ _) hk_ymax.le)
  have hmax_k : max (min (scalarRec 2 α η μ k) ymax) ys = ymax := by
    rw [min_eq_right hk_ymax.le, max_eq_left (min_le_left _ _)]
  rw [hmin_k, hmax_k] at hcost_k
  have hk_mul : (k : ℝ) * (2 * η * μ) ≤ Real.log (μ / α ^ 2 - 1) - Real.log (1 / ε' - 1) := by
    rw [t1Threshold_def] at hk
    have hmul := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * η * μ)
    have hrew : (2 * η * μ) * (1 / (2 * η * μ) *
        (Real.log (μ / α ^ 2 - 1) - Real.log (1 / ε' - 1))) =
        Real.log (μ / α ^ 2 - 1) - Real.log (1 / ε' - 1) := by field_simp [hη₀.ne', hμ₀.ne']
    linarith only [hmul, hrew]
  rcases le_total ymax xc with hym_xc | hxc_ym
  · have hys_ym : ys = ymax := min_eq_left hym_xc
    rw [hys_ym, tNPlus_two_eq hα hα_ymax.le hymax2_lt, tNPlus_def, integral_same] at hcost_k
    have hlog_cmp : Real.log (μ / ymax ^ 2 - 1) < Real.log (1 / ε' - 1) := by
      apply Real.log_lt_log (by rw [sub_pos, one_lt_div (sq_pos_of_pos hymax_pos)]; exact hymax2_lt)
      rw [hymax2]; field_simp [hε'₀.ne', h1ε'.ne', hμ₀.ne']; linarith
    have : 0 < 2 * μ := by positivity
    have h1 : Real.log (μ / α ^ 2 - 1) - Real.log (μ / ymax ^ 2 - 1) ≤ (k : ℝ) * (2 * η * μ) := by
      have hmul := mul_le_mul_of_nonneg_left hcost_k this.le
      have hrew : (2 * μ) * (1 / (2 * μ) * (Real.log (μ / α ^ 2 - 1) - Real.log (μ / ymax ^ 2 -
        1)) + 3 / 4 * 0) =
          Real.log (μ / α ^ 2 - 1) - Real.log (μ / ymax ^ 2 - 1) := by field_simp [hμ₀.ne']; ring
      have hmul_eq : (2 * μ) * ((k : ℝ) * η) = (k : ℝ) * (2 * η * μ) := by ring
      linarith only [hmul, hrew, hmul_eq]
    linarith only [hk_mul, hlog_cmp, h1]
  · have hys_xc : ys = xc := min_eq_right hxc_ym
    rw [hys_xc, tNPlus_two_eq hα (le_trans hα_ys (by rw [hys_xc])) (by linarith [hxc2] : xc ^ 2 <
      μ),
      tNPlus_two_eq hxc_pos hxc_ym hymax2_lt, hxc2] at hcost_k
    have hdiv3 : μ / (μ / 3) - 1 = 2 := by field_simp [hμ₀.ne']; ring
    rw [hdiv3] at hcost_k
    have hym_val : μ / ymax ^ 2 - 1 = 1 / ε' - 2 := by
      rw [hymax2]; field_simp [hε'₀.ne', h1ε'.ne', hμ₀.ne']; ring
    rw [hym_val] at hcost_k
    -- `(1/4) ln 2 + (3/4) ln(1/ε' - 2) < ln(1/ε' - 1)` since `2 (s - 1)^3 < s^4` for `s > 2`
    set s := 1 / ε' - 1
    have hs_gt2 : 2 < s := by dsimp only [s]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hε'₀]; linarith
    have hs_sub1_pos : 0 < s - 1 := by linarith only [hs_gt2]
    have hpoly_s : 2 * (s - 1) ^ 3 < s ^ 4 := by
      set t := s - 2
      have ht_pos : 0 < t := by dsimp only [t]; linarith only [hs_gt2]
      have hid : s ^ 4 - 2 * (s - 1) ^ 3 =
          t ^ 4 + 6 * t ^ 3 + 18 * t ^ 2 + 26 * t + 14 := by dsimp only [t]; ring
      have hpos_t : 0 < t ^ 4 + 6 * t ^ 3 + 18 * t ^ 2 + 26 * t + 14 := by positivity
      linarith only [hid, hpos_t]
    have hlog_s : Real.log 2 + 3 * Real.log (s - 1) < 4 * Real.log s := by
      have h1 : Real.log (2 * (s - 1) ^ 3) < Real.log (s ^ 4) :=
        Real.log_lt_log (by positivity) hpoly_s
      rw [Real.log_pow, Real.log_mul two_ne_zero (pow_ne_zero 3 hs_sub1_pos.ne'),
        Real.log_pow] at h1
      push_cast at h1; linarith only [h1]
    have h1 : Real.log (μ / α ^ 2 - 1) - Real.log 2 +
      (3 / 4 : ℝ) * (Real.log 2 - Real.log (s - 1)) ≤
        (k : ℝ) * (2 * η * μ) := by
      have hs_sub : 1 / ε' - 2 = s - 1 := by dsimp only [s]; ring
      rw [hs_sub] at hcost_k
      have hmul := mul_le_mul_of_nonneg_left hcost_k (by positivity : 0 ≤ 2 * μ)
      have hrew : (2 * μ) * (1 / (2 * μ) * (Real.log (μ / α ^ 2 - 1) - Real.log 2) +
          (3 / 4 : ℝ) * (1 / (2 * μ) * (Real.log 2 - Real.log (s - 1)))) =
          Real.log (μ / α ^ 2 - 1) - Real.log 2 +
            (3 / 4 : ℝ) * (Real.log 2 - Real.log (s - 1)) := by
        field_simp [hμ₀.ne']
      have hmul_eq : (2 * μ) * ((k : ℝ) * η) = (k : ℝ) * (2 * η * μ) := by ring
      linarith only [hmul, hrew, hmul_eq]
    dsimp only [s] at hlog_s h1; linarith only [hk_mul, hlog_s, h1]

/-- Combined `N = 2` plateau mode bounds (`t2Id_mode_bounds`). -/
theorem t2Id_mode_bounds {α η μ ε ε' : ℝ} (hα : 0 < α) (hμ : α ^ 2 < μ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3)
    (hη₀ : 0 < η) (hη₁ : η < 1 / (4 * μ)) :
    (∀ k : ℕ, t2Id μ (Real.sqrt μ / 8 * ε) α η ≤ (k : ℝ) →
      |scalarRec 2 α η μ k - Real.sqrt μ| ≤ Real.sqrt μ / 8 * ε ∧
        |(scalarRec 2 α η μ k) ^ 2 - μ| ≤ (ε / 4) * μ) ∧
    (∀ k : ℕ, α ^ 2 < ε' * μ → (k : ℝ) ≤ t1Threshold μ ε' α η →
      (scalarRec 2 α η μ k) ^ 2 ≤ (ε' / (1 - ε')) * μ) :=
  ⟨fun _ hk ↦ t2Id_mode_upper hα hμ hε₀ hε₁ hη₀ hη₁ hk,
   fun _ hαμ hk ↦ t1Threshold_mode_upper hα hε'₀ hε'₁ hαμ hη₀ hη₁ hk⟩

/-! ### 6. General-`N` Mode Power Error & Effective-Rank Sum Bounds (Chou et al. 2024, Thm 1.1 &
  3.5) -/

/-- General-`N` mode `N`-th power error bound (Chou et al. 2024, Theorem 1.1; `main.tex` eq. (32)):
if `0 ≤ d ≤ μ^{1/N}` and `|d - μ^{1/N}| ≤ eps`, then `|d^N - μ| ≤ eps * N * μ^{1 - 1/N}`;
and if `μ ≤ 0` and `0 ≤ d ≤ eps`, then `|d^N - max μ 0| ≤ eps^N`. -/
theorem chou_thm11_mode_bound {N : ℕ} {μ d eps : ℝ} (hN : 2 ≤ N) (hd₀ : 0 ≤ d) :
    (0 < μ → d ≤ μ ^ ((1 : ℝ) / (N : ℝ)) → |d - μ ^ ((1 : ℝ) / (N : ℝ))| ≤ eps →
      |d ^ N - max μ 0| ≤ eps * (N : ℝ) * μ ^ (1 - 1 / (N : ℝ))) ∧
    (μ ≤ 0 → d ≤ eps → |d ^ N - max μ 0| ≤ eps ^ N) := by
  refine ⟨fun hμ₀ hdM herr ↦ ?_, fun hμ_le0 hdeps ↦ ?_⟩
  · rw [max_eq_left hμ₀.le]
    set M := μ ^ ((1 : ℝ) / (N : ℝ))
    have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
    have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
    have hsub := geom_sum_pow_sub M d (by omega : 1 ≤ N)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * d ^ j :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have habs : |d ^ N - μ| = |d - M| * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * d ^ j := by
      rw [← hMN, ← abs_neg, neg_sub, hsub, abs_mul, abs_sub_comm, abs_of_nonneg hsum_nn]
    rw [habs]
    calc
      |d - M| * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * d ^ j
          ≤ eps * ((N : ℝ) * M ^ (N - 1)) :=
        mul_le_mul herr (geom_sum_le_of_le hM₀.le hd₀ le_rfl hdM)
          hsum_nn (le_trans (abs_nonneg _) herr)
      _ = eps * (N : ℝ) * μ ^ (1 - 1 / (N : ℝ)) := by
        rw [rpow_one_div_pow_sub_one hμ₀.le (by omega)]; ring
  · rw [max_eq_right hμ_le0, sub_zero, abs_of_nonneg (pow_nonneg hd₀ N)]
    exact pow_le_pow_left₀ hd₀ hdeps N

/-- General-`N` effective-rank sum ratio bound (Chou et al. 2024, Theorem 3.5; `main.tex`
eq. (16), (48)): bounds `|∑_{i < n} d_i^N / d_0^N - ∑_{i < L} (λ_i)_+ / (λ_0)_+|`. -/
theorem chou_thm35_sum_bound {N n L L' : ℕ} {α ε ε' : ℝ} {lams d : Fin n → ℝ}
    (hN : 2 ≤ N) (hL₀ : 1 ≤ L) (hLn : L < n) (hLL' : L ≤ L') (hL'n : L' ≤ n)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε')
    (hμ0 : 0 < max (lams ⟨0, by omega⟩) 0)
    (hd_nonneg : ∀ i : Fin n, 0 ≤ d i)
    (htop : ∀ i : Fin L,
      |(d ⟨i.1, by omega⟩) ^ N - max (lams ⟨i.1, by omega⟩) 0| ≤
        (ε / 4) * max (lams ⟨i.1, by omega⟩) 0)
    (hmid : ∀ i : Fin n, L ≤ i.1 → i.1 < L' →
      (d i) ^ N ≤ (ε' / cConst N) * max (lams ⟨L, hLn⟩) 0)
    (htail : ∀ i : Fin n, L' ≤ i.1 → (d i) ^ N ≤ α ^ N / ε') :
    let μ0 := max (lams ⟨0, by omega⟩) 0
    let μL := max (lams ⟨L, hLn⟩) 0
    let rTop := (∑ i : Fin L, max (lams ⟨i.1, by omega⟩) 0) / μ0
    |(∑ i : Fin n, (d i) ^ N) / (d ⟨0, by omega⟩) ^ N - rTop| ≤
      ε * rTop + (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (μL / μ0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * μ0)) := by
  intro μ0 μL rTop
  have hc₀ : 0 < cConst N := cConst_pos hN
  set s0 := (d ⟨0, by omega⟩) ^ N
  set S_top_true := ∑ i : Fin L, max (lams ⟨i.1, by omega⟩) 0
  set S_top_gd := ∑ i : Fin L, (d ⟨i.1, by omega⟩) ^ N
  set S_tail := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ L ≤ i.1), (d i) ^ N
  have h0_err : |s0 - μ0| ≤ (ε / 4) * μ0 := htop ⟨0, by omega⟩
  have hs0_lb : (1 - ε / 4) * μ0 ≤ s0 := by linarith [(abs_le.mp h0_err).1]
  have hs0_pos : 0 < s0 := by nlinarith
  have hS_top_nonneg : 0 ≤ S_top_true := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have htop_err : |S_top_gd - S_top_true| ≤ (ε / 4) * S_top_true := by
    dsimp only [S_top_gd, S_top_true]; rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin L, ((d ⟨i.1, by omega⟩) ^ N - max (lams ⟨i.1, by omega⟩) 0)|
          ≤ ∑ i : Fin L, |(d ⟨i.1, by omega⟩) ^ N - max (lams ⟨i.1, by omega⟩) 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin L, (ε / 4) * max (lams ⟨i.1, by omega⟩) 0 := Finset.sum_le_sum fun i _ ↦ htop i
      _ = (ε / 4) * S_top_true := (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ i : Fin n, (d i) ^ N = S_top_gd + S_tail := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ L ≤ i.1)
      (fun i ↦ (d i) ^ N)).symm
    have hlt_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬L ≤ i.1), (d i) ^ N = S_top_gd :=
      Finset.sum_bij (fun (i : Fin n) hi ↦ ⟨i.1, not_le.mp (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mpr b.2⟩,
          rfl⟩)
        (fun _ _ ↦ rfl)
    linarith
  have htail_bound : S_tail ≤ (((L' : ℝ) - (L : ℝ)) / cConst N) * μL * ε' +
      ((n : ℝ) - (L' : ℝ)) * (α ^ N / ε') := by
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun i : Fin n ↦ L ≤ i.1)) (fun i : Fin n ↦ i.1 < L')
      (fun i ↦ (d i) ^ N)).symm
    have hcard_mid : ((Finset.univ.filter (fun i : Fin n ↦ L ≤
      i.1)).filter (fun i : Fin n ↦ i.1 < L')).card = L' - L := by
      have : (Finset.univ.filter (fun i : Fin n ↦ L ≤ i.1)).filter (fun i : Fin n ↦ i.1 < L') =
          (Finset.Ico L L').attachFin (fun x hx ↦ lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hL'n) :=
            by
        ext i; simp [Finset.mem_Ico]
      rw [this, Finset.card_attachFin, Nat.card_Ico]
    have hcard_tail : ((Finset.univ.filter (fun i : Fin n ↦ L ≤
      i.1)).filter (fun i : Fin n ↦ ¬i.1 < L')).card = n - L' := by
      have : (Finset.univ.filter (fun i : Fin n ↦ L ≤ i.1)).filter (fun i : Fin n ↦ ¬i.1 < L') =
          (Finset.Ico L' n).attachFin (fun x hx ↦ (Finset.mem_Ico.mp hx).2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Finset.mem_attachFin, Finset.mem_Ico, i.2, and_true]; constructor <;> intro h <;> omega
      rw [this, Finset.card_attachFin, Nat.card_Ico]
    have hb1 : ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ L ≤
      i.1)).filter (fun i : Fin n ↦ i.1 < L'),
        (d i) ^ N ≤ (((L' : ℝ) - (L : ℝ)) / cConst N) * μL * ε' := by
      calc
        _ ≤ ∑ _i ∈ (Finset.univ.filter (fun i : Fin n ↦ L ≤ i.1)).filter (fun i : Fin n ↦ i.1 < L'),
              (ε' / cConst N) * μL := Finset.sum_le_sum fun i hi ↦
            hmid i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
        _ = ((L' - L : ℕ) : ℝ) * ((ε' / cConst N) * μL) := by
          rw [Finset.sum_const, hcard_mid, nsmul_eq_mul]
        _ = (((L' : ℝ) - (L : ℝ)) / cConst N) * μL * ε' := by rw [Nat.cast_sub hLL']; ring
    have hb2 : ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ L ≤
      i.1)).filter (fun i : Fin n ↦ ¬i.1 < L'),
        (d i) ^ N ≤ ((n : ℝ) - (L' : ℝ)) * (α ^ N / ε') := by
      calc
        _ ≤ ∑ _i ∈ (Finset.univ.filter (fun i : Fin n ↦ L ≤
          i.1)).filter (fun i : Fin n ↦ ¬i.1 < L'),
              (α ^ N / ε') := Finset.sum_le_sum fun i hi ↦ htail i (not_lt.mp
                (Finset.mem_filter.mp hi).2)
        _ = ((n - L' : ℕ) : ℝ) * (α ^ N / ε') := by rw [Finset.sum_const, hcard_tail, nsmul_eq_mul]
        _ = ((n : ℝ) - (L' : ℝ)) * (α ^ N / ε') := by rw [Nat.cast_sub hL'n]
    dsimp only [S_tail]; linarith
  have hdecomp : (∑ i : Fin n, (d i) ^ N) / s0 - rTop =
      (S_top_gd - S_top_true) / s0 + S_tail / s0 + S_top_true * (1 / s0 - 1 / μ0) := by
    rw [hsplit]; dsimp only [rTop]; field_simp [hs0_pos.ne', hμ0.ne']; ring
  have h1 : |(S_top_gd - S_top_true) / s0| ≤ ((ε / 4) / (1 - ε / 4)) * rTop := by
    rw [abs_div, abs_of_pos hs0_pos]
    have h1ne : 1 - ε / 4 ≠ 0 := by linarith
    calc
      |S_top_gd - S_top_true| / s0 ≤ ((ε / 4) * S_top_true) / ((1 - ε / 4) * μ0) :=
        div_le_div₀ (by positivity) htop_err (by nlinarith) hs0_lb
      _ = ((ε / 4) / (1 - ε / 4)) * rTop := by
        dsimp only [rTop, S_top_true]; field_simp [h1ne, hμ0.ne']
  have h2 : |S_tail / s0| ≤ (1 / (1 - ε / 4)) * (S_tail / μ0) := by
    have hStail_nn : 0 ≤ S_tail := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hd_nonneg i) N
    have h1ne : 1 - ε / 4 ≠ 0 := by linarith
    rw [abs_div, abs_of_pos hs0_pos, abs_of_nonneg hStail_nn]
    calc
      S_tail / s0 ≤ S_tail / ((1 - ε / 4) * μ0) :=
        div_le_div_of_nonneg_left hStail_nn (by nlinarith) hs0_lb
      _ = (1 / (1 - ε / 4)) * (S_tail / μ0) := by
        field_simp [h1ne, hμ0.ne']
  have h3 : |S_top_true * (1 / s0 - 1 / μ0)| ≤ ((ε / 4) / (1 - ε / 4)) * rTop := by
    rw [abs_mul, abs_of_nonneg hS_top_nonneg]
    have hinv_diff : |1 / s0 - 1 / μ0| ≤ ((ε / 4) / (1 - ε / 4)) * (1 / μ0) := by
      have : 1 / s0 - 1 / μ0 = (μ0 - s0) / (s0 * μ0) := by
        rw [div_sub_div _ _ hs0_pos.ne' hμ0.ne']; dsimp only [s0, μ0]; ring
      rw [this, abs_div, abs_sub_comm, abs_of_pos (mul_pos hs0_pos hμ0)]
      calc
        |s0 - μ0| / (s0 * μ0) ≤ ((ε / 4) * μ0) / (((1 - ε / 4) * μ0) * μ0) :=
          div_le_div₀ (by positivity) h0_err (by nlinarith [mul_pos hμ0 hμ0])
            (mul_le_mul_of_nonneg_right hs0_lb hμ0.le)
        _ = ((ε / 4) / (1 - ε / 4)) * (1 / μ0) := by
          field_simp [hμ0.ne', (show 1 - ε / 4 ≠ 0 by linarith)]
    calc
      S_top_true * |1 / s0 - 1 / μ0| ≤ S_top_true * (((ε / 4) / (1 - ε / 4)) * (1 / μ0)) :=
        mul_le_mul_of_nonneg_left hinv_diff hS_top_nonneg
      _ = ((ε / 4) / (1 - ε / 4)) * rTop := by dsimp only [rTop]; ring
  have hfrac1 : (ε / 2) / (1 - ε / 4) ≤ ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hfrac2 : 1 / (1 - ε / 4) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hStail_div : S_tail / μ0 ≤
      (((L' : ℝ) - (L : ℝ)) / cConst N) * (μL / μ0) * ε' +
        ((n : ℝ) - (L' : ℝ)) * (α ^ N / (ε' * μ0)) := by
    calc
      S_tail / μ0 ≤ ((((L' : ℝ) - (L : ℝ)) / cConst N) * μL * ε' +
          ((n : ℝ) - (L' : ℝ)) * (α ^ N / ε')) / μ0 := div_le_div_of_nonneg_right htail_bound hμ0.le
      _ = (((L' : ℝ) - (L : ℝ)) / cConst N) * (μL / μ0) * ε' +
            ((n : ℝ) - (L' : ℝ)) * (α ^ N / (ε' * μ0)) := by field_simp [hμ0.ne', hε'₀.ne']
  have hStail_nn : 0 ≤ S_tail / μ0 :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hd_nonneg i) N) hμ0.le
  rw [hdecomp]
  have htri : |(S_top_gd - S_top_true) / s0 + S_tail / s0 + S_top_true * (1 / s0 - 1 / μ0)| ≤
      |(S_top_gd - S_top_true) / s0| + |S_tail / s0| + |S_top_true * (1 / s0 - 1 / μ0)| := by
    linarith [abs_add_le ((S_top_gd - S_top_true) / s0 +
      S_tail / s0) (S_top_true * (1 / s0 - 1 / μ0)),
      abs_add_le ((S_top_gd - S_top_true) / s0) (S_tail / s0)]
  calc
    |(S_top_gd - S_top_true) / s0 + S_tail / s0 + S_top_true * (1 / s0 - 1 / μ0)|
        ≤ |(S_top_gd - S_top_true) / s0| + |S_tail / s0| + |S_top_true * (1 / s0 - 1 / μ0)| := htri
    _ ≤ ((ε / 2) / (1 - ε / 4)) * rTop + (1 / (1 - ε / 4)) * (S_tail / μ0) := by
      have : ((ε / 4) / (1 - ε / 4)) * rTop + ((ε / 4) / (1 - ε / 4)) * rTop =
          ((ε / 2) / (1 - ε / 4)) * rTop := by ring
      linarith
    _ ≤ ε * rTop + 2 * (S_tail / μ0) :=
      add_le_add (mul_le_mul_of_nonneg_right hfrac1 (div_nonneg hS_top_nonneg hμ0.le))
        (mul_le_mul_of_nonneg_right hfrac2 hStail_nn)
    _ ≤ ε * rTop + (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (μL / μ0) * ε' +
          ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * μ0)) := by
      have hmul2 : 2 * ((((L' : ℝ) - (L : ℝ)) / cConst N) * (μL / μ0) * ε' +
          ((n : ℝ) - (L' : ℝ)) * (α ^ N / (ε' * μ0))) =
          (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (μL / μ0) * ε' +
            ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * μ0)) := by ring
      linarith

end Papers.arxiv_2605_28613
