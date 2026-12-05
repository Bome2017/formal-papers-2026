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

public import Papers.arxiv_2605_28613.ScalarRecurrence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-`N` Scalar Iteration Complexity Upper and Lower Bounds (`arXiv:2605.28613`)

Proves the non-asymptotic upper bound `minHitTime ≤ tNId` and continuous-flow integral lower
bound `tNPlus_lower_bound` (Chou et al. 2024, Theorem 2.4) for the scalar DMF recurrence.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2605_28613

/-! ### 4. General-`N` Iteration Complexity Upper & Lower Bounds (Chou et al. 2024, Theorem 2.4) -/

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

theorem cConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < cConst N := by
  rw [cConst_def]; have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by linarith) (by linarith)

theorem cConst_lt_half {N : ℕ} (hN : 2 ≤ N) : cConst N < 1 / 2 := by
  rw [cConst_def]; have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith

theorem cConst_lt_one {N : ℕ} (hN : 2 ≤ N) : cConst N < 1 :=
  lt_trans (cConst_lt_half hN) (by norm_num)

theorem cConst_one_div_rpow_lt_one {N : ℕ} (hN : 2 ≤ N) :
    (cConst N) ^ ((1 : ℝ) / (N : ℝ)) < 1 :=
  Real.rpow_lt_one (cConst_pos hN).le (cConst_lt_one hN) (by positivity)

theorem tNPlus_integrable {N : ℕ} {μ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbN : b ^ N < μ) :
    IntervalIntegrable (fun x ↦ 1 / (x ^ (N - 1) * (μ - x ^ N))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine continuousOn_const.div (by fun_prop) fun x hx ↦ ?_
  rw [Set.uIcc_of_le hab] at hx
  have hx₀ : 0 < x := lt_of_lt_of_le ha hx.1
  have hxN : x ^ N < μ := lt_of_le_of_lt (pow_le_pow_left₀ hx₀.le hx.2 N) hbN
  exact (mul_pos (pow_pos hx₀ _) (sub_pos.mpr hxN)).ne'

theorem tNPlus_nonneg {N : ℕ} {μ y α : ℝ} (hα : 0 < α) (hαy : α ≤ y) (hyN : y ^ N < μ) :
    0 ≤ tNPlus N μ y α := by
  rw [tNPlus_def]
  refine integral_nonneg hαy fun x hx ↦ ?_
  have hx₀ : 0 < x := lt_of_lt_of_le hα hx.1
  have : 0 < x ^ (N - 1) * (μ - x ^ N) :=
    mul_pos (pow_pos hx₀ _) (sub_pos.mpr (lt_of_le_of_lt (pow_le_pow_left₀ hx₀.le hx.2 N) hyN))
  positivity

theorem tNPlus_add {N : ℕ} {μ a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcN : c ^ N < μ) : tNPlus N μ b a + tNPlus N μ c b = tNPlus N μ c a := by
  rw [tNPlus_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (tNPlus_integrable ha hab (lt_of_le_of_lt (pow_le_pow_left₀ (lt_of_lt_of_le ha hab).le hbc N)
      hcN))
    (tNPlus_integrable (lt_of_lt_of_le ha hab) hbc hcN)

private theorem gFun_monotoneOn {N : ℕ} {μ : ℝ} (hN : 2 ≤ N) (hμ₀ : 0 < μ) :
    MonotoneOn (fun x ↦ x ^ (N - 1) * (μ - x ^ N))
      (Set.Icc 0 ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)))) := by
  have hc₀ : 0 < cConst N := cConst_pos hN
  set xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
  have hxcN : xc ^ N = cConst N * μ := rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 xc) (by fun_prop) (by fun_prop)
  rw [interior_Icc]; intro x hx
  have hderiv : HasDerivAt (fun t ↦ t ^ (N - 1) * (μ - t ^ N))
      (((N - 1 : ℕ) : ℝ) * x ^ (N - 2) * (μ - x ^ N) +
        x ^ (N - 1) * (0 - (N : ℝ) * x ^ (N - 1))) x :=
    (hasDerivAt_pow (N - 1) x).mul ((hasDerivAt_const x μ).sub (hasDerivAt_pow N x))
  rw [hderiv.deriv]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp1 : x ^ (N - 1) * x ^ (N - 1) = x ^ (N - 2) * x ^ N := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hxN : x ^ N ≤ cConst N * μ := by rw [← hxcN]; exact pow_le_pow_left₀ hx.1.le hx.2.le N
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
  have hmul : (2 * (N : ℝ) - 1) * x ^ N ≤ ((N : ℝ) - 1) * μ := by
    have hdiv' : x ^ N ≤ (((N : ℝ) - 1) * μ) / (2 * (N : ℝ) - 1) := by
      have : x ^ N ≤ ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) * μ := hxN
      linarith [show ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) * μ =
        (((N : ℝ) - 1) * μ) / (2 * (N : ℝ) - 1) by ring]
    exact (le_div_iff₀' h2N).mp hdiv'
  rw [hcast]
  have hrew : ((N : ℝ) - 1) * x ^ (N - 2) * (μ - x ^ N) +
      x ^ (N - 1) * (0 - (N : ℝ) * x ^ (N - 1)) =
      x ^ (N - 2) * (((N : ℝ) - 1) * μ - (2 * (N : ℝ) - 1) * x ^ N) := by
        linear_combination -(N : ℝ) * hp1
  rw [hrew]; exact mul_nonneg (pow_nonneg hx.1.le _) (by linarith)

private theorem phase1_reach_inflection {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hμ_infl : α ^ N < cConst N * μ) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))) :
    let xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
    let m := (⌈(xc - α) / (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉).toNat
    xc ≤ scalarRec N α η μ m := by
  intro xc m
  have hc₀ : 0 < cConst N := cConst_pos hN
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have h1c : 0 < 1 - cConst N := sub_pos.mpr hc₁
  have hμ₀ : 0 < μ := pos_of_mul_pos_right (lt_trans (pow_pos hα N) hμ_infl) hc₀.le
  have hμ_gt : α ^ N < μ := lt_trans hμ_infl (mul_lt_of_lt_one_left hμ₀ hc₁)
  have hxcN : xc ^ N = cConst N * μ := rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)
  by_contra hlt; push Not at hlt
  have hinv := scalarRec_mem_Icc_of_gt hN hα hμ_gt hη₀ hη₁
  have hmono : Monotone (scalarRec N α η μ) := monotone_nat_of_le_succ fun k ↦ (hinv k).2.1
  set δ := η * α ^ (N - 1) * (1 - cConst N) * μ
  have hδ₀ : 0 < δ := by positivity
  have hstep_lb : ∀ j : ℕ, j < m → δ ≤ scalarRec N α η μ (j + 1) - scalarRec N α η μ j := fun
    j hjm ↦ by
    have hjN : scalarRec N α η μ j ^ N < cConst N * μ := by
      rw [← hxcN]; exact pow_lt_pow_left₀ (lt_of_le_of_lt (hmono hjm.le) hlt)
        (lt_of_lt_of_le hα (hinv j).1).le (by omega)
    rw [scalarRec_succ]
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le (hinv j).1 (N - 1)) hη₀.le)
      (show (1 - cConst N) * μ ≤ μ - scalarRec N α η μ j ^ N by linarith)
      (mul_nonneg h1c.le hμ₀.le)
      (mul_nonneg hη₀.le (pow_nonneg (lt_of_lt_of_le hα (hinv j).1).le _))
    linarith [show δ = η * α ^ (N - 1) * ((1 - cConst N) * μ) by ring]
  have hsum_lb : ∀ n : ℕ, n ≤ m → (n : ℝ) * δ ≤ scalarRec N α η μ n - α := fun n hnm ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        push_cast; linarith [ih (Nat.le_of_succ_le hnm), hstep_lb n (Nat.lt_of_succ_le hnm)]
  have hm_cast : (m : ℝ) = (⌈(xc - α) / δ⌉ : ℝ) := by
    dsimp only [m, δ]; exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (by
      have : α ≤ xc := by
        by_contra h; push Not at h
        have : xc ^ N < α ^ N :=
          pow_lt_pow_left₀ h (Real.rpow_nonneg (mul_pos hc₀ hμ₀).le _) (by omega)
        rw [hxcN] at this; linarith
      positivity))
  linarith [(div_le_iff₀ hδ₀).mp (hm_cast ▸ Int.le_ceil ((xc - α) / δ)), hsum_lb m le_rfl]

private theorem cConst_pow_sub_one_ge_inv_two_pow {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) ^ N ≤ (cConst N) ^ (N - 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc_pos : 0 < cConst N := cConst_pos hN
  have hinv_c : (cConst N)⁻¹ = 2 * (1 + 1 / (2 * ((N : ℝ) - 1))) := by
    rw [cConst_def, inv_div]; field_simp [hN1.ne']; ring
  have hexp_bound : (1 + 1 / (2 * ((N : ℝ) - 1))) ^ (N - 1) ≤ 2 := by
    have hstep : 1 + 1 / (2 * ((N : ℝ) - 1)) ≤ Real.exp (1 / (2 * ((N : ℝ) - 1))) := by
      linarith [Real.add_one_le_exp (1 / (2 * ((N : ℝ) - 1)))]
    have hpow : (1 + 1 / (2 * ((N : ℝ) - 1))) ^ (N - 1) ≤
        (Real.exp (1 / (2 * ((N : ℝ) - 1)))) ^ (N - 1) :=
      pow_le_pow_left₀ (by positivity) hstep _
    have hmul : (Real.exp (1 / (2 * ((N : ℝ) - 1)))) ^ (N - 1) = Real.exp (1 / 2) := by
      rw [← Real.exp_nat_mul]; congr 1
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
      rw [hcast]; field_simp [hN1.ne']
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact hneg
    linarith
  have hinv_pow : (cConst N)⁻¹ ^ (N - 1) ≤ (2 : ℝ) ^ N := by
    rw [hinv_c, mul_pow]
    have hp : (2 : ℝ) ^ (N - 1) * (2 : ℝ) = (2 : ℝ) ^ N := by
      rw [← pow_succ, show N - 1 + 1 = N by omega]
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (N - 1)]
  have hpos1 : (0 : ℝ) < (cConst N) ^ (N - 1) := pow_pos hc_pos _
  calc
    (1 / 2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by rw [one_div, inv_pow]
    _ ≤ ((cConst N)⁻¹ ^ (N - 1))⁻¹ :=
      inv_anti₀ (pow_pos (inv_pos.mpr hc_pos) _) hinv_pow
    _ = (cConst N) ^ (N - 1) := by rw [← inv_pow, inv_inv]

private theorem rpow_cConst_ge_half_gxc {N : ℕ} (hN : 2 ≤ N) {μ r η : ℝ} (hμ₀ : 0 < μ)
    (hη₀ : 0 < η)
    (hr_ge : η * (N : ℝ) * (cConst N) ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ)) ≤ r) :
    η * ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1) * (μ - cConst N * μ) ≤
      2 * r * (μ ^ ((1 : ℝ) / (N : ℝ)) - (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) := by
  set c := cConst N
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  set xc := (c * μ) ^ ((1 : ℝ) / (N : ℝ))
  set t := c ^ ((1 : ℝ) / (N : ℝ))
  have hc₀ : 0 < c := cConst_pos hN
  have hc₁ : c < 1 := cConst_lt_one hN
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hc₀ _
  have ht₁ : t < 1 := cConst_one_div_rpow_lt_one hN
  have htN : t ^ N = c := rpow_one_div_pow_nat hc₀.le (by omega)
  have hxc_eq : xc = t * M := Real.mul_rpow hc₀.le hμ₀.le
  have ht_pow_ge : (1 / 2 : ℝ) ≤ t ^ (N - 1) := by
    by_contra hlt; push Not at hlt
    have hpow_lt := pow_lt_pow_left₀ hlt (pow_nonneg ht₀.le _) (by omega : N ≠ 0)
    rw [← pow_mul, mul_comm (N - 1) N, pow_mul, htN] at hpow_lt
    linarith [cConst_pow_sub_one_ge_inv_two_pow hN]
  have h1c_le : 1 - c ≤ (N : ℝ) * (1 - t) := by
    rw [← htN]
    have hsum := geom_sum_pow_sub 1 t (by omega : 1 ≤ N)
    simp only [one_pow, one_mul] at hsum
    have hgeom : ∑ j ∈ Finset.range N, t ^ j ≤ (N : ℝ) := by
      refine le_trans (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ ht₀.le ht₁.le) ?_
      simp
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left hgeom (sub_nonneg.mpr ht₁.le)]
  have ht_ineq : 1 - c ≤ 2 * (N : ℝ) * t ^ (N - 1) * (1 - t) := by
    have h1 : (N : ℝ) * (1 - t) ≤ 2 * (N : ℝ) * t ^ (N - 1) * (1 - t) := by
      have : 0 ≤ (N : ℝ) * (1 - t) := mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr ht₁.le)
      nlinarith
    exact le_trans h1c_le h1
  have hrew_lhs : η * xc ^ (N - 1) * (μ - c * μ) =
      η * t ^ (N - 1) * (1 - c) * M ^ (2 * N - 1) := by
    have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
    have hp : M ^ (N - 1) * M ^ N = M ^ (2 * N - 1) := by rw [← pow_add]; congr 1; omega
    rw [hxc_eq, mul_pow, show μ - c * μ = (1 - c) * μ by ring, ← hMN]
    linear_combination η * t ^ (N - 1) * (1 - c) * hp
  have hrew_rhs :
      2 * (η * (N : ℝ) * c ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ))) * (M - xc) =
        2 * η * (N : ℝ) * t ^ (2 * N - 2) * (1 - t) * M ^ (2 * N - 1) := by
    rw [← rpow_one_div_pow_two_sub hc₀.le hN, ← rpow_one_div_pow_two_sub hμ₀.le hN, hxc_eq]
    have hp : M ^ (2 * N - 2) * M = M ^ (2 * N - 1) := by rw [← pow_succ]; congr 1; omega
    have hM_mul : M ^ (2 * N - 2) * (M - t * M) = (1 - t) * M ^ (2 * N - 1) := by
      linear_combination (1 - t) * hp
    linear_combination 2 * η * (N : ℝ) * t ^ (2 * N - 2) * hM_mul
  have hp_t : t ^ (N - 1) * t ^ (N - 1) = t ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
  have hcmp : η * xc ^ (N - 1) * (μ - c * μ) ≤
      2 * (η * (N : ℝ) * c ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ))) * (M - xc) := by
    rw [hrew_lhs, hrew_rhs]
    have h1 : η * t ^ (N - 1) * (1 - c) ≤ 2 * η * (N : ℝ) * t ^ (2 * N - 2) * (1 - t) := by
      calc
        η * t ^ (N - 1) * (1 - c)
            ≤ η * t ^ (N - 1) * (2 * (N : ℝ) * t ^ (N - 1) * (1 - t)) :=
              mul_le_mul_of_nonneg_left ht_ineq (by positivity)
        _ = 2 * η * (N : ℝ) * (t ^ (N - 1) * t ^ (N - 1)) * (1 - t) := by ring
        _ = 2 * η * (N : ℝ) * t ^ (2 * N - 2) * (1 - t) := by rw [hp_t]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hM₀.le _)
  have hM_sub : 0 ≤ M - xc := by rw [hxc_eq]; nlinarith [ht₁]
  exact le_trans hcmp (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr_ge zero_le_two) hM_sub)

private theorem phase2_contract_steps {N : ℕ} {α η μ r eps : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hμ : α ^ N < μ) (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))))
    (hr₀ : 0 < r) (hr₁ : r < 1) (heps : 0 < eps)
    (hcoeff : ∀ x, (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) ≤ x → x ≤ μ ^ ((1 : ℝ) / (N : ℝ)) →
      r ≤ η * x ^ (N - 1) * ∑ i ∈ Finset.range N, (μ ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1 - i) * x ^ i)
    (hr_xc : η * ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1) * (μ - cConst N * μ) ≤
      2 * r * (μ ^ ((1 : ℝ) / (N : ℝ)) - (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))))
    {k : ℕ}
    (hk : (if α ^ N < cConst N * μ then
      (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
        (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
          (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ)
      else 0) +
        (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / eps) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) / |Real.log (1 - r)| ≤ (k : ℝ)) :
    |scalarRec N α η μ k - μ ^ ((1 : ℝ) / (N : ℝ))| ≤ eps := by
  have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hμ
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
  have hinv := scalarRec_mem_Icc_of_gt hN hα hμ hη₀ hη₁
  have hmono : Monotone (scalarRec N α η μ) := monotone_nat_of_le_succ fun j ↦ (hinv j).2.1
  rw [abs_of_nonpos (sub_nonpos.mpr (hinv k).2.2), neg_sub]
  change M - scalarRec N α η μ k ≤ eps
  set c := cConst N
  have hc₀ : 0 < c := cConst_pos hN
  have hc₁ : c < 1 := cConst_lt_one hN
  set xc := (c * μ) ^ ((1 : ℝ) / (N : ℝ))
  have hxc_eq : xc = c ^ ((1 : ℝ) / (N : ℝ)) * M := Real.mul_rpow hc₀.le hμ₀.le
  have hxcN : xc ^ N = c * μ := rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)
  have hxcN_lt_μ : xc ^ N < μ := by rw [hxcN]; exact mul_lt_of_lt_one_left hμ₀ hc₁
  have hc_pow_lt : c ^ ((1 : ℝ) / (N : ℝ)) < 1 := cConst_one_div_rpow_lt_one hN
  have h1c : 0 < 1 - c ^ ((1 : ℝ) / (N : ℝ)) := sub_pos.mpr hc_pow_lt
  have hM_sub_xc_pos : 0 < M - xc := by rw [hxc_eq]; nlinarith [hc_pow_lt]
  have he₀_eq : M * (1 - c ^ ((1 : ℝ) / (N : ℝ))) = M - xc := by rw [hxc_eq]; ring
  have hlog_c : |Real.log (1 - c ^ ((1 : ℝ) / (N : ℝ)))| =
      -Real.log (1 - c ^ ((1 : ℝ) / (N : ℝ))) :=
    abs_of_neg (Real.log_neg h1c (by linarith [Real.rpow_pos_of_pos hc₀ ((1 : ℝ) / (N : ℝ))]))
  by_cases heps_big : M - xc ≤ eps
  · by_cases heps_init : M - α ≤ eps
    · linarith [(hinv k).1]
    · push Not at heps_init
      by_contra hfail; push Not at hfail
      set y := M - eps
      have hα_y : α < y := by dsimp only [y]; linarith
      have hy_xc : y ≤ xc := by dsimp only [y]; linarith
      have hdk_lt_y : scalarRec N α η μ k < y := by dsimp only [y]; linarith
      have hinfl : α ^ N < c * μ := by
        rw [← hxcN]; exact pow_lt_pow_left₀ (lt_of_lt_of_le hα_y hy_xc) hα.le (by omega)
      rw [ite_eq_left hinfl] at hk
      set δ := η * α ^ (N - 1) * (1 - c) * μ
      have hδ₀ : 0 < δ := by have : 0 < 1 - c := sub_pos.mpr hc₁; positivity
      have hstep_lb : ∀ j : ℕ, j < k → δ ≤ scalarRec N α η μ (j + 1) - scalarRec N α η μ j :=
        fun j hjk ↦ by
        have hdj_lt_xc : scalarRec N α η μ j < xc :=
          lt_of_le_of_lt (hmono hjk.le) (lt_of_lt_of_le hdk_lt_y hy_xc)
        have hdjN : scalarRec N α η μ j ^ N < c * μ := by
          rw [← hxcN]; exact pow_lt_pow_left₀ hdj_lt_xc (lt_of_lt_of_le hα (hinv j).1).le (by omega)
        rw [scalarRec_succ]
        have hmul := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le (hinv j).1 (N - 1)) hη₀.le)
          (show (1 - c) * μ ≤ μ - scalarRec N α η μ j ^ N by linarith)
          (mul_nonneg (sub_pos.mpr hc₁).le hμ₀.le)
          (mul_nonneg hη₀.le (pow_nonneg (lt_of_lt_of_le hα (hinv j).1).le _))
        linarith [show δ = η * α ^ (N - 1) * ((1 - c) * μ) by ring]
      have hk_sum : (k : ℝ) * δ ≤ scalarRec N α η μ k - α := by
        have hrec : ∀ n : ℕ, n ≤ k → (n : ℝ) * δ ≤ scalarRec N α η μ n - α := fun n hnk ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
              push_cast; linarith [ih (Nat.le_of_succ_le hnk), hstep_lb n (Nat.lt_of_succ_le hnk)]
        exact hrec k le_rfl
      have hk_lt_div : (k : ℝ) < (y - α) / δ := by
        rw [lt_div_iff₀ hδ₀]; linarith
      have hy_pos : 0 < y := lt_trans hα hα_y
      have hxcN_lt : xc ^ N < μ := hxcN_lt_μ
      have hint_split : tNPlus N μ xc α = tNPlus N μ y α + tNPlus N μ xc y :=
        (tNPlus_add hα hα_y.le hy_xc hxcN_lt).symm
      have hint1_nn : 0 ≤ tNPlus N μ y α :=
        tNPlus_nonneg hα hα_y.le (lt_of_le_of_lt (pow_le_pow_left₀ hy_pos.le hy_xc N) hxcN_lt)
      set gxc := xc ^ (N - 1) * (μ - c * μ)
      have hgxc_pos : 0 < gxc := by
        have hxc₀ : 0 < xc := Real.rpow_pos_of_pos (mul_pos hc₀ hμ₀) _
        have h1c₀ : 0 < 1 - c := sub_pos.mpr hc₁
        dsimp only [gxc]
        exact mul_pos (pow_pos hxc₀ _) (by nlinarith)
      have hint2_lb : (xc - y) / gxc ≤ tNPlus N μ xc y := by
        rw [tNPlus_def]
        have hmono_int := intervalIntegral.integral_mono_on hy_xc
          intervalIntegrable_const (tNPlus_integrable hy_pos hy_xc hxcN_lt)
          fun x hx ↦ by
            have hx_pos : 0 < x := lt_of_lt_of_le hy_pos hx.1
            have hxN_le : x ^ N ≤ xc ^ N := pow_le_pow_left₀ hx_pos.le hx.2 N
            have hxg : x ^ (N - 1) * (μ - x ^ N) ≤ gxc := by
              rw [show gxc = xc ^ (N - 1) * (μ - xc ^ N) by dsimp only [gxc]; rw [hxcN]]
              dsimp only [xc]
              exact gFun_monotoneOn hN hμ₀ ⟨hx_pos.le, hx.2⟩
                ⟨(Real.rpow_pos_of_pos (mul_pos hc₀ hμ₀) _).le, le_rfl⟩ hx.2
            have hxg_pos : 0 < x ^ (N - 1) * (μ - x ^ N) :=
              mul_pos (pow_pos hx_pos _) (sub_pos.mpr (lt_of_le_of_lt hxN_le hxcN_lt))
            exact one_div_le_one_div_of_le hxg_pos hxg
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono_int
        linarith [show (xc - y) * (1 / gxc) = (xc - y) / gxc by ring]
      have hδ_le_gxc : δ ≤ η * gxc := by
        have hα_le_xc : α ≤ xc := le_trans hα_y.le hy_xc
        have h1c_nn : 0 ≤ (1 - c) * μ := mul_nonneg (sub_pos.mpr hc₁).le hμ₀.le
        calc
          δ = η * α ^ (N - 1) * ((1 - c) * μ) := by dsimp only [δ]; ring
          _ ≤ η * xc ^ (N - 1) * ((1 - c) * μ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hα.le hα_le_xc _) hη₀.le) h1c_nn
          _ = η * gxc := by dsimp only [gxc]; ring
      have hceil_split : (y - α) / δ + (xc - y) / (η * gxc) ≤ (⌈(xc - α) / δ⌉ : ℝ) := by
        have h1 : (xc - y) / (η * gxc) ≤ (xc - y) / δ :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hy_xc) hδ₀ hδ_le_gxc
        have h2 : (y - α) / δ + (xc - y) / δ = (xc - α) / δ := by ring
        linarith [Int.le_ceil ((xc - α) / δ)]
      have hp2_lb : -((xc - y) / (r * (M - xc))) ≤
          (Real.log (M / eps) - |Real.log (1 - c ^ ((1 : ℝ) / (N : ℝ)))|) / |Real.log (1 - r)| := by
        rw [hlog_c, sub_neg_eq_add, ← Real.log_mul (div_pos hM₀ heps).ne' h1c.ne']
        have hprod_eq : (M / eps) * (1 - c ^ ((1 : ℝ) / (N : ℝ))) = (M - xc) / eps := by
          rw [div_mul_eq_mul_div, he₀_eq]
        rw [hprod_eq, show (M - xc) / eps = (eps / (M - xc))⁻¹ by rw [inv_div],
          Real.log_inv, neg_div]
        have hlog_le : Real.log (eps / (M - xc)) ≤ (xc - y) / (M - xc) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos heps hM_sub_xc_pos)
          have h2 : eps / (M - xc) - 1 = (xc - y) / (M - xc) := by
            dsimp only [y]; field_simp [hM_sub_xc_pos.ne']; ring
          linarith
        have hlog_r_ge : r ≤ |Real.log (1 - r)| := (log_one_sub_bounds hr₀ hr₁).1
        have hlog_eps_nn : 0 ≤ Real.log (eps / (M - xc)) := by
          apply Real.log_nonneg; rw [one_le_div hM_sub_xc_pos]; exact heps_big
        have hdiv_le : Real.log (eps / (M - xc)) / |Real.log (1 - r)| ≤
            ((xc - y) / (M - xc)) / r :=
          div_le_div₀ (div_nonneg (sub_nonneg.mpr hy_xc) hM_sub_xc_pos.le)
            hlog_le hr₀ hlog_r_ge
        rw [div_div, mul_comm (M - xc) r] at hdiv_le
        linarith
      have hr_cmp : (xc - y) / (r * (M - xc)) ≤ 2 * ((xc - y) / (η * gxc)) := by
        have hnum_nn : 0 ≤ xc - y := sub_nonneg.mpr hy_xc
        have hden_pos : 0 < η * gxc := mul_pos hη₀ hgxc_pos
        rw [show 2 * ((xc - y) / (η * gxc)) = (xc - y) / ((η * gxc) / 2) by field_simp]
        exact div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith [hr_xc])
      have ht_ge_y : (y - α) / δ ≤ (k : ℝ) := by
        have ht1 : (xc - y) / (η * gxc) ≤ (1 / η) * tNPlus N μ xc α := by
          have : (xc - y) / (η * gxc) = (1 / η) * ((xc - y) / gxc) := by field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have htwo_sub : -((xc - y) / (η * gxc)) ≤
            (xc - y) / (η * gxc) - (xc - y) / (r * (M - xc)) := by linarith
        linarith
      linarith
  · push Not at heps_big
    set m := if α ^ N < c * μ then (⌈(xc - α) / (η * α ^ (N - 1) * (1 - c) * μ)⌉).toNat else 0
    have hm_xc : xc ≤ scalarRec N α η μ m := by
      dsimp only [m]; split_ifs with hinfl
      · exact phase1_reach_inflection hN hα hinfl hη₀ hη₁
      · push Not at hinfl; by_contra hlt; push Not at hlt
        have : α ^ N < xc ^ N := pow_lt_pow_left₀ hlt hα.le (by omega)
        rw [hxcN] at this; linarith [scalarRec_zero N α η μ]
    have hphase2_nonneg :
        0 ≤ (Real.log (M / eps) - |Real.log (1 - c ^ ((1 : ℝ) / (N : ℝ)))|) /
          |Real.log (1 - r)| := by
      rw [hlog_c, sub_neg_eq_add, ← Real.log_mul (div_pos hM₀ heps).ne' h1c.ne']
      apply div_nonneg (Real.log_nonneg _) (abs_nonneg _)
      rw [div_mul_eq_mul_div, one_le_div heps, he₀_eq]
      exact heps_big.le
    have hphase1 : (m : ℝ) ≤ if α ^ N < c * μ then
        (1 / η) * tNPlus N μ xc α +
          (⌈(xc - α) / (η * α ^ (N - 1) * (1 - c) * μ)⌉ : ℝ) else 0 := by
      dsimp only [m]; split_ifs with hinfl
      · have hα_le_xc : α ≤ xc := by
          by_contra hlt; push Not at hlt
          have : xc ^ N < α ^ N :=
            pow_lt_pow_left₀ hlt (Real.rpow_nonneg (mul_pos hc₀ hμ₀).le _) (by omega)
          rw [hxcN] at this; linarith
        have h1c_pos : 0 < 1 - c := sub_pos.mpr hc₁
        have hint := tNPlus_nonneg (μ := μ) hα hα_le_xc (by
          rw [hxcN]; exact mul_lt_of_lt_one_left hμ₀ hc₁)
        have hceil : ((⌈(xc - α) / (η * α ^ (N - 1) * (1 - c) * μ)⌉).toNat : ℝ) =
            (⌈(xc - α) / (η * α ^ (N - 1) * (1 - c) * μ)⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
        have : 0 ≤ (1 / η) * tNPlus N μ xc α := by positivity
        linarith
      · simp
    have hm_le_k : m ≤ k := Nat.cast_le.mp (show (m : ℝ) ≤ (k : ℝ) by linarith)
    set e : ℕ → ℝ := fun j ↦ M - scalarRec N α η μ (m + j)
    have he_step : ∀ j, e (j + 1) ≤ (1 - r) * e j := fun j ↦ by
      set x := scalarRec N α η μ (m + j)
      have hsub : μ - x ^ N = (M - x) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i := by
        rw [← hMN]; exact geom_sum_pow_sub M x (by omega : 1 ≤ N)
      have hfac : e (j + 1) =
        e j * (1 - η * x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i) := by
        dsimp only [e]; rw [Nat.add_succ, scalarRec_succ]
        change M - (x - η * x ^ (N - 1) * (x ^ N - μ)) =
          (M - x) * (1 - η * x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i)
        have hsub' : x ^ N - μ = -(μ - x ^ N) := by ring
        rw [hsub', hsub]; ring
      rw [hfac]; nlinarith [sub_nonneg.mpr (hinv (m + j)).2.2,
        hcoeff x (le_trans hm_xc (hmono (Nat.le_add_right m j))) (hinv (m + j)).2.2]
    have hkm : Real.log ((M * (1 - c ^ ((1 : ℝ) / (N : ℝ)))) / eps) / |Real.log (1 - r)| ≤
        ((k - m : ℕ) : ℝ) := by
      rw [mul_div_right_comm, Real.log_mul (div_pos hM₀ heps).ne' h1c.ne', Nat.cast_sub hm_le_k]
      rw [hlog_c, sub_neg_eq_add] at hk
      linarith
    have he_km := geom_decay_steps hr₀ hr₁ heps (by linarith)
      (by dsimp only [e]; rw [Nat.add_zero]; linarith) he_step hkm
    have hk_eq : m + (k - m) = k := Nat.add_sub_of_le hm_le_k
    simpa [e, hk_eq] using he_km

private theorem contraction_coeff_ge_of_le_three {N : ℕ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3)
    {μ x : ℝ} (hμ₀ : 0 < μ) (hx_ge : (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) ≤ x) :
    (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ)) ≤
      x ^ (N - 1) * ∑ j ∈ Finset.range N, (μ ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1 - j) * x ^ j := by
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  set t := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
  have hc₀ : 0 < cConst N := cConst_pos hN2
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hc₀ _
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  rw [Real.mul_rpow hc₀.le hμ₀.le] at hx_ge
  have hx₀ : 0 < x := lt_of_lt_of_le (mul_pos ht₀ hM₀) hx_ge
  have htN : t ^ N = cConst N := rpow_one_div_pow_nat hc₀.le (by omega)
  have hsum_ge : (∑ j ∈ Finset.range N, t ^ (N - 1 + j)) * M ^ (2 * N - 2) ≤
      x ^ (N - 1) * ∑ j ∈ Finset.range N, M ^ (N - 1 - j) * x ^ j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjN : j ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    have hpowM : M ^ (N - 1) * (M ^ (N - 1 - j) * M ^ j) = M ^ (2 * N - 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      t ^ (N - 1 + j) * M ^ (2 * N - 2)
          = (t * M) ^ (N - 1) * (M ^ (N - 1 - j) * (t * M) ^ j) := by
            rw [mul_pow, mul_pow, pow_add, ← hpowM]; ring
      _ ≤ x ^ (N - 1) * (M ^ (N - 1 - j) * x ^ j) :=
          mul_le_mul (pow_le_pow_left₀ (mul_nonneg ht₀.le hM₀.le) hx_ge _)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht₀.le hM₀.le) hx_ge _)
              (pow_nonneg hM₀.le _)) (by positivity) (pow_nonneg hx₀.le _)
  suffices hpoly : (N : ℝ) * cConst N ≤ ∑ j ∈ Finset.range N, t ^ (N - 1 + j) by
    rw [← rpow_one_div_pow_two_sub hμ₀.le hN2]
    exact le_trans (mul_le_mul_of_nonneg_right hpoly (pow_nonneg hM₀.le _)) hsum_ge
  interval_cases N
  · have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_ofNat]
    rw [hc2]; nlinarith [ht₀, show t ^ 2 = 1 / 3 by rw [htN, hc2]]
  · have hc3 : cConst 3 = 2 / 5 := by rw [cConst_def]; norm_num
    have ht3 : t ^ 3 = 2 / 5 := by rw [htN, hc3]
    have ht_ge : (7 / 10 : ℝ) ≤ t := by
      by_contra hlt; push Not at hlt
      have : t ^ 3 < (7 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt ht₀.le (by norm_num)
      linarith
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_ofNat]
    rw [hc3]; nlinarith [ht₀, ht3, sq_nonneg (t - 7 / 10), show t ^ (2 + 2) = t * t ^ 3 by ring]

/-- Exact general-`N` target time `tNIdExact` using `(cConst N) ^ (2 - 2 / N)` in the Phase-2
contraction rate (which agrees identically with `tNId` for `N = 2` and `μ ≤ α^N`). -/
def tNIdExact (N : ℕ) (μ eps α η : ℝ) : ℝ :=
  if α ^ N < μ then
    (if α ^ N < cConst N * μ then
      (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
        (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
          (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ)
    else 0) +
      (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / eps) -
        |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
        |Real.log (1 - η * (N : ℝ) * (cConst N) ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ)))|
  else
    tNId N μ eps α η

/-- Equation lemma for `tNIdExact`. -/
theorem tNIdExact_def (N : ℕ) (μ eps α η : ℝ) :
    tNIdExact N μ eps α η =
      if α ^ N < μ then
        (if α ^ N < cConst N * μ then
          (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
            (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
              (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ)
        else 0) +
          (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / eps) -
            |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
            |Real.log (1 - η * (N : ℝ) * (cConst N) ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ)))|
      else
        tNId N μ eps α η :=
  rfl

/-- Iteration complexity upper bound for `tNIdExact` across ALL `N ≥ 2` and ALL `eps > 0`. -/
theorem scalarRec_close_of_ge_tNIdExact {N : ℕ} {α η μ eps : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (heps : 0 < eps) (hη : chouStepCond N α η μ) {k : ℕ}
    (hk : tNIdExact N μ eps α η ≤ (k : ℝ)) :
    |scalarRec N α η μ k - (max μ 0) ^ ((1 : ℝ) / (N : ℝ))| ≤ eps := by
  obtain ⟨hη₀, hη_reg⟩ := chouStepCond_imp_regimeStepCond hN hα hη
  dsimp only [tNIdExact] at hk
  by_cases hgt : α ^ N < μ
  · rw [ite_eq_left hgt] at hk
    have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hgt
    rw [max_eq_left hμ₀.le]
    set M := μ ^ ((1 : ℝ) / (N : ℝ))
    have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
    have hαM : α ≤ M := by
      by_contra hlt; push Not at hlt
      have : M ^ N < α ^ N := pow_lt_pow_left₀ hlt hM₀.le (by omega)
      rw [rpow_one_div_pow_nat hμ₀.le (by omega)] at this; linarith
    rw [ite_eq_left hμ₀, max_eq_right hαM, rpow_one_div_pow_two_sub hμ₀.le hN] at hη_reg
    have hc₀ : 0 < cConst N := cConst_pos hN
    have hc2_lt1 : (cConst N) ^ (2 - 2 / (N : ℝ)) < 1 := by
      apply Real.rpow_lt_one hc₀.le (cConst_lt_one hN)
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
      rw [sub_pos, div_lt_iff₀ hN0]; linarith
    set r := η * (N : ℝ) * (cConst N) ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ))
    refine phase2_contract_steps hN hα hgt hη₀ hη_reg (by positivity) ?_ heps ?_
      (rpow_cConst_ge_half_gxc hN hμ₀ hη₀ le_rfl) hk
    · have : (cConst N) ^ (2 - 2 / (N : ℝ)) * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) <
          1 * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) := mul_lt_mul_of_pos_right hc2_lt1 (by positivity)
      have hlt1 : η * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) < 1 :=
        (lt_div_iff₀ (by positivity)).mp hη_reg
      nlinarith
    · intro x hx_xc _
      set xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
      have hxc₀ : 0 < xc := Real.rpow_pos_of_pos (mul_pos hc₀ hμ₀) _
      have hxc_lt_M : xc < M := by
        rw [show xc = (cConst N) ^ ((1 : ℝ) / (N : ℝ)) * M from Real.mul_rpow hc₀.le hμ₀.le]
        exact mul_lt_of_lt_one_left hM₀ (cConst_one_div_rpow_lt_one hN)
      have hxc2 : xc ^ (2 * N - 2) = (cConst N) ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ)) := by
        rw [rpow_one_div_pow_two_sub (mul_pos hc₀ hμ₀).le hN, Real.mul_rpow hc₀.le hμ₀.le]
      have hp : xc ^ (N - 1) * xc ^ (N - 1) = xc ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
      have hr_eq : r = η * (xc ^ (N - 1) * ((N : ℝ) * xc ^ (N - 1))) := by
        dsimp only [r]
        have hrew : xc ^ (N - 1) * ((N : ℝ) * xc ^ (N - 1)) = (N : ℝ) * xc ^ (2 * N - 2) := by
          calc
            xc ^ (N - 1) * ((N : ℝ) * xc ^ (N - 1)) = (N : ℝ) * (xc ^ (N - 1) * xc ^ (N - 1)) := by
              ring
            _ = (N : ℝ) * xc ^ (2 * N - 2) := by rw [hp]
        rw [hrew, hxc2]; ring
      have hr_le : r ≤ η * x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i := by
        rw [hr_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hxc₀.le hx_xc (N - 1))
          (geom_sum_ge_of_ge hxc₀.le hxc_lt_M.le hx_xc) (by positivity)
          (pow_nonneg (lt_of_lt_of_le hxc₀ hx_xc).le _)) hη₀.le
      exact hr_le
  · rw [ite_eq_right hgt] at hk; rw [tNId_def] at hk; rw [ite_eq_right hgt] at hk
    by_cases hμ_pos : 0 < μ
    · rw [ite_eq_left hμ_pos] at hk; rw [max_eq_left hμ_pos.le]
      set M := μ ^ ((1 : ℝ) / (N : ℝ))
      have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ_pos _
      have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ_pos.le (by omega)
      have hMα : M ≤ α := by
        by_contra hlt; push Not at hlt
        have : α ^ N < M ^ N := pow_lt_pow_left₀ hlt hα.le (by omega)
        linarith
      rw [ite_eq_left hμ_pos, max_eq_left hMα] at hη_reg
      have hinv := scalarRec_mem_Icc_of_nonneg_le hN hα hμ_pos.le (not_lt.mp hgt) hη₀ hη_reg
      rw [abs_of_nonneg (sub_nonneg.mpr (hinv k).1)]
      by_cases heps_big : α - M ≤ eps
      · linarith [(hinv k).2.2]
      · push Not at heps_big
        set r := η * (N : ℝ) * μ ^ (2 - 2 / (N : ℝ))
        have hr₁ : r < 1 := by
          have hμ_le_α : μ ^ (2 - 2 / (N : ℝ)) ≤ α ^ (2 * N - 2) := by
            rw [← rpow_one_div_pow_two_sub hμ_pos.le hN]; exact pow_le_pow_left₀ hM₀.le hMα _
          have : (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) ≤ (N : ℝ) * α ^ (2 * N - 2) :=
            mul_le_mul_of_nonneg_left hμ_le_α (by positivity)
          have hlt1 : η * ((N : ℝ) * α ^ (2 * N - 2)) < 1 := (lt_div_iff₀ (by positivity)).mp hη_reg
          nlinarith
        have hkm : Real.log ((α - M) / eps) / |Real.log (1 - r)| ≤ (k : ℝ) := by
          have hαM_pos : 0 < α - M := lt_trans heps heps_big
          have hlog_le : Real.log ((α - M) / eps) ≤ Real.log (α / eps) :=
            Real.log_le_log (div_pos hαM_pos heps)
              (div_le_div_of_nonneg_right (by linarith [hM₀]) heps.le)
          have hdiv_le : Real.log ((α - M) / eps) / |Real.log (1 - r)| ≤
              Real.log (α / eps) / |Real.log (1 - r)| :=
            div_le_div_of_nonneg_right hlog_le (abs_nonneg _)
          linarith
        refine geom_decay_steps (e := fun j ↦ scalarRec N α η μ j - M)
          (by positivity) hr₁ heps (le_of_lt heps_big)
          (by rw [scalarRec_zero]) (fun j ↦ ?_) hkm
        set x := scalarRec N α η μ j
        have hsub : x ^ N - μ = (x - M) * ∑ i ∈ Finset.range N, x ^ (N - 1 - i) * M ^ i := by
          rw [← hMN]; exact geom_sum_pow_sub x M (by omega : 1 ≤ N)
        have hfac : scalarRec N α η μ (j + 1) - M =
            (x - M) * (1 - η * x ^ (N - 1) * ∑ i ∈ Finset.range N, x ^ (N - 1 - i) * M ^ i) := by
          rw [scalarRec_succ]; linear_combination -(η * x ^ (N - 1) * hsub)
        have hp : M ^ (N - 1) * M ^ (N - 1) = M ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
        have hcoeff : r ≤ η * x ^ (N - 1) * ∑ i ∈ Finset.range N, x ^ (N - 1 - i) * M ^ i := by
          calc
            r = η * (M ^ (N - 1) * ((N : ℝ) * M ^ (N - 1))) := by
              dsimp only [r]; rw [← rpow_one_div_pow_two_sub hμ_pos.le hN, ← hp]; ring
            _ ≤ η * (x ^ (N - 1) * ∑ i ∈ Finset.range N, x ^ (N - 1 - i) * M ^ i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hM₀.le (hinv j).1 _)
                (geom_sum_ge_of_ge hM₀.le (hinv j).1 le_rfl) (by positivity)
                (pow_nonneg (lt_of_lt_of_le hM₀ (hinv j).1).le _)) hη₀.le
            _ = η * x ^ (N - 1) * ∑ i ∈ Finset.range N, x ^ (N - 1 - i) * M ^ i := by ring
        rw [hfac]; nlinarith [sub_nonneg.mpr (hinv j).1]
    · rw [ite_eq_right hμ_pos] at hk
      have hμ_le0 : μ ≤ 0 := not_lt.mp hμ_pos
      rw [max_eq_right hμ_le0, Real.zero_rpow (by positivity)]
      have hpos_all : ∀ j : ℕ, 0 < scalarRec N α η μ j := fun j ↦ by
        rcases eq_or_lt_of_le hμ_le0 with rfl | hμ_neg
        · exact (scalarRec_mem_Ioc_of_zero hN hα hη₀
            (by simpa [ite_eq_right (lt_irrefl (0 : ℝ))] using hη_reg) j).1
        · exact (scalarRec_mem_Ioc_of_neg hN hα hμ_neg hη₀
            (by simpa [ite_eq_right hμ_pos, ite_eq_right hμ_neg.ne] using hη_reg) j).1
      rw [sub_zero, abs_of_pos (hpos_all k)]
      set p := 2 * N - 2
      have hstep_inv : ∀ j : ℕ, (scalarRec N α η μ j) ^ (-(p : ℝ)) + (p : ℝ) * η ≤
            (scalarRec N α η μ (j + 1)) ^ (-(p : ℝ)) := fun j ↦ by
        set x := scalarRec N α η μ j
        have hx₀ := hpos_all j; have hx1₀ := hpos_all (j + 1)
        have hp_eq : x ^ (N - 1) * x ^ N = x * x ^ p := by
          rw [← pow_add, ← pow_succ']; congr 1; omega
        have hx1_le : scalarRec N α η μ (j + 1) ≤ x * (1 - η * x ^ p) := by
          rw [scalarRec_succ]
          have hμ_term : 0 ≤ η * x ^ (N - 1) * (-μ) :=
            mul_nonneg (mul_nonneg hη₀.le (pow_nonneg hx₀.le _)) (neg_nonneg.mpr hμ_le0)
          linear_combination -(η * hp_eq) + hμ_term
        have h1_sub_pos : 0 < 1 - η * x ^ p :=
          pos_of_mul_pos_right (lt_of_lt_of_le hx1₀ hx1_le) hx₀.le
        have hxp_nn : 0 ≤ η * x ^ p := by positivity
        have hbern : 1 + (p : ℝ) * (η * x ^ p) ≤ (1 - η * x ^ p) ^ (-(p : ℝ)) := by
          have h1p_pos : 0 < 1 + (p : ℝ) * (η * x ^ p) := by positivity
          have hpow_le : (1 - η * x ^ p) ^ p ≤ 1 / (1 + (p : ℝ) * (η * x ^ p)) := by
            rw [le_div_iff₀ h1p_pos]
            calc
              (1 - η * x ^ p) ^ p * (1 + (p : ℝ) * (η * x ^ p))
                  ≤ ((1 - η * x ^ p) * (1 + η * x ^ p)) ^ p := by
                    rw [mul_pow]; exact mul_le_mul_of_nonneg_left
                      (one_add_mul_le_pow (by linarith) p) (pow_nonneg h1_sub_pos.le _)
              _ = (1 - (η * x ^ p) ^ 2) ^ p := by ring
              _ ≤ 1 ^ p :=
                pow_le_pow_left₀ (by nlinarith [sq_nonneg (η * x ^ p)])
                  (by nlinarith [sq_nonneg (η * x ^ p)]) p
              _ = 1 := one_pow p
          have hinv := one_div_le_one_div_of_le (pow_pos h1_sub_pos p) hpow_le
          rw [one_div_div, div_one] at hinv
          rw [Real.rpow_neg h1_sub_pos.le, Real.rpow_natCast, inv_eq_one_div]
          exact hinv
        have hp_neg_nonpos : (-(p : ℝ)) ≤ 0 := by
          have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          linarith
        calc
          x ^ (-(p : ℝ)) + (p : ℝ) * η
              = x ^ (-(p : ℝ)) * (1 + (p : ℝ) * (η * x ^ p)) := by
                rw [Real.rpow_neg hx₀.le, Real.rpow_natCast]; field_simp [hx₀.ne']; ring
          _ ≤ x ^ (-(p : ℝ)) * (1 - η * x ^ p) ^ (-(p : ℝ)) :=
            mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hx₀.le _)
          _ = (x * (1 - η * x ^ p)) ^ (-(p : ℝ)) := (Real.mul_rpow hx₀.le h1_sub_pos.le).symm
          _ ≤ (scalarRec N α η μ (j + 1)) ^ (-(p : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hx1₀ hx1_le hp_neg_nonpos
      have hgrow : ∀ n : ℕ, α ^ (-(p : ℝ)) + (n : ℝ) * ((p : ℝ) * η) ≤
          (scalarRec N α η μ n) ^ (-(p : ℝ)) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => push_cast; linarith [hstep_inv n]
      have hp_cast : (p : ℝ) = 2 * (N : ℝ) - 2 := by
        dsimp only [p]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hden_pos : 0 < (2 * (N : ℝ) - 2) * η * eps ^ p := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hsub : 0 < 2 * (N : ℝ) - 2 := by linarith
        exact mul_pos (mul_pos hsub hη₀) (pow_pos heps p)
      have hk_ge : 1 / ((2 * (N : ℝ) - 2) * η * eps ^ p) ≤ (k : ℝ) := by
        linarith [Int.le_ceil (1 / ((2 * (N : ℝ) - 2) * η * eps ^ p))]
      have heps_inv : eps ^ (-(p : ℝ)) ≤ (scalarRec N α η μ k) ^ (-(p : ℝ)) := by
        have h2N : (2 * (N : ℝ) - 2) ≠ 0 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hN1 : -1 + (N : ℝ) ≠ 0 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have heps_eq : eps ^ (-(p : ℝ)) =
          (1 / ((2 * (N : ℝ) - 2) * η * eps ^ p)) * ((p : ℝ) * η) := by
          rw [Real.rpow_neg heps.le, Real.rpow_natCast, hp_cast]
          have heps_p : eps ^ p ≠ 0 := (pow_pos heps p).ne'
          field_simp [heps_p, hη₀.ne', h2N]
          linear_combination -(mul_inv_cancel₀ hN1)
        rw [heps_eq]; have : 0 ≤ (p : ℝ) * η := by positivity
        linarith [mul_le_mul_of_nonneg_right hk_ge this, hgrow k, Real.rpow_nonneg hα.le (-(p : ℝ))]
      by_contra hlt; push Not at hlt
      have hstrict : (scalarRec N α η μ k) ^ (-(p : ℝ)) < eps ^ (-(p : ℝ)) := by
        rw [Real.rpow_neg (hpos_all k).le, Real.rpow_neg heps.le, Real.rpow_natCast,
          Real.rpow_natCast]
        exact inv_strictAnti₀ (pow_pos heps p) (pow_lt_pow_left₀ hlt heps.le (by omega))
      linarith

/-- Iteration complexity upper bound for `tNId` when `N = 2` or `N = 3` (Chou et al. 2024,
Theorem 2.4), holding unconditionally for all `eps > 0`. -/
theorem scalarRec_close_of_ge_tNId_of_le_three {N : ℕ} {α η μ eps : ℝ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3)
    (hα : 0 < α) (heps : 0 < eps) (hη : chouStepCond N α η μ) {k : ℕ}
    (hk : tNId N μ eps α η ≤ (k : ℝ)) :
    |scalarRec N α η μ k - (max μ 0) ^ ((1 : ℝ) / (N : ℝ))| ≤ eps := by
  by_cases hgt : α ^ N < μ
  · obtain ⟨hη₀, hη_reg⟩ := chouStepCond_imp_regimeStepCond hN2 hα hη
    rw [tNId_def] at hk; rw [ite_eq_left hgt] at hk
    have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hgt
    rw [max_eq_left hμ₀.le]
    have hαM : α ≤ μ ^ ((1 : ℝ) / (N : ℝ)) := by
      by_contra hlt; push Not at hlt
      have : (μ ^ ((1 : ℝ) / (N : ℝ))) ^ N < α ^ N :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hμ₀.le _) (by omega)
      rw [rpow_one_div_pow_nat hμ₀.le (by omega)] at this; linarith
    rw [ite_eq_left hμ₀, max_eq_right hαM, rpow_one_div_pow_two_sub hμ₀.le hN2] at hη_reg
    have hc₀ : 0 < cConst N := cConst_pos hN2
    set r := η * (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ))
    have hr₁ : r < 1 := by
      have : cConst N * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) < 1 * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) :=
        mul_lt_mul_of_pos_right (cConst_lt_one hN2) (by positivity)
      have hlt1 : η * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) < 1 :=
        (lt_div_iff₀ (by positivity)).mp hη_reg
      nlinarith
    have hr_ge : η * (N : ℝ) * (cConst N) ^ (2 - 2 / (N : ℝ)) * μ ^ (2 - 2 / (N : ℝ)) ≤ r := by
      have hexp : 1 ≤ 2 - 2 / (N : ℝ) := by
        have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have hdiv : 2 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN2' (by positivity)
        linarith
      have hc_pow : (cConst N) ^ (2 - 2 / (N : ℝ)) ≤ cConst N := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hc₀ (cConst_lt_one hN2).le hexp
      dsimp only [r]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_pow (by positivity)) (by positivity)
    refine phase2_contract_steps hN2 hα hgt hη₀ hη_reg (by positivity) hr₁ heps (fun x hx _ ↦ ?_)
      (rpow_cConst_ge_half_gxc hN2 hμ₀ hη₀ hr_ge) hk
    calc
      r = η * ((N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ))) := by ring
      _ ≤ η * (x ^ (N - 1) * ∑ i ∈ Finset.range N, (μ ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1 - i) * x ^
        i) :=
        mul_le_mul_of_nonneg_left (contraction_coeff_ge_of_le_three hN2 hN3 hμ₀ hx) hη₀.le
      _ = η * x ^ (N - 1) * ∑ i ∈ Finset.range N, (μ ^ ((1 : ℝ) / (N : ℝ))) ^ (N - 1 - i) * x ^ i
        := by ring
  · have heq : tNIdExact N μ eps α η = tNId N μ eps α η := by
      rw [tNIdExact, ite_eq_right hgt]
    exact scalarRec_close_of_ge_tNIdExact hN2 hα heps hη (heq ▸ hk)

/-- General-`N` iteration complexity upper bound (`tNId`): holds for all `N ≥ 2` whenever
`N ≤ 3` or `μ ≤ α^N`. -/
theorem scalarRec_close_of_ge_tNId {N : ℕ} {α η μ eps : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (heps : 0 < eps) (hη : chouStepCond N α η μ)
    (hbranch : N ≤ 3 ∨ μ ≤ α ^ N) {k : ℕ}
    (hk : tNId N μ eps α η ≤ (k : ℝ)) :
    |scalarRec N α η μ k - (max μ 0) ^ ((1 : ℝ) / (N : ℝ))| ≤ eps := by
  rcases hbranch with hN3 | hle
  · exact scalarRec_close_of_ge_tNId_of_le_three hN hN3 hα heps hη hk
  · have heq : tNIdExact N μ eps α η = tNId N μ eps α η := by
      dsimp only [tNIdExact]; rw [ite_eq_right (not_lt_of_ge hle)]
    exact scalarRec_close_of_ge_tNIdExact hN hα heps hη (heq ▸ hk)

/-- Hitting-time ceiling upper bound `(minHitTime ... : ℝ) ≤ (⌈tNId N μ eps α η⌉₊ : ℝ)`
(Chou et al. 2024, Theorem 1.1 & Theorem 2.4) whenever `N ≤ 3` or `μ ≤ α^N`. -/
theorem minHitTime_le_tNId {N : ℕ} {α η μ eps : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (heps : 0 < eps) (hη : chouStepCond N α η μ)
    (hbranch : N ≤ 3 ∨ μ ≤ α ^ N) :
    (minHitTime (scalarRec N α η μ) ((max μ 0) ^ ((1 : ℝ) / (N : ℝ))) eps : ℝ) ≤
      (⌈tNId N μ eps α η⌉₊ : ℝ) :=
  Nat.cast_le.mpr (minHitTime_le_of_le
    (scalarRec_close_of_ge_tNId hN hα heps hη hbranch (Nat.le_ceil _)))

/-- Shared Riemann-sum bound on `[α, xc]`: if `d(j) ≤ xc` for `j < n`, then
`tNPlus N μ (min (d n) xc) α ≤ n * η`. -/
private theorem tNPlus_prefix_le_mul_eta {N : ℕ} {α η μ : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hμ : α ^ N < μ) (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))))
    {n : ℕ} (hn : ∀ j < n, scalarRec N α η μ j ≤ (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) :
    tNPlus N μ (min (scalarRec N α η μ n) ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)))) α ≤
      (n : ℝ) * η := by
  have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hμ
  have hc₀ : 0 < cConst N := cConst_pos hN
  set xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
  have hxcN : xc ^ N = cConst N * μ := rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)
  have hxcN_lt_μ : xc ^ N < μ := by rw [hxcN]; exact mul_lt_of_lt_one_left hμ₀ (cConst_lt_one hN)
  have hinv := scalarRec_mem_Icc_of_gt hN hα hμ hη₀ hη₁
  have hg_mono := gFun_monotoneOn hN hμ₀
  have hstep : ∀ j : ℕ, scalarRec N α η μ j ≤ xc →
      tNPlus N μ (min (scalarRec N α η μ (j + 1)) xc) (scalarRec N α η μ j) ≤ η := fun j hj_xc ↦ by
    set a := scalarRec N α η μ j; set b := min (scalarRec N α η μ (j + 1)) xc
    have ha₀ : 0 < a := lt_of_lt_of_le hα (hinv j).1
    have hab : a ≤ b := le_min (hinv j).2.1 hj_xc
    have hbN : b ^ N < μ :=
      lt_of_le_of_lt (pow_le_pow_left₀ (lt_of_lt_of_le ha₀ hab).le (min_le_right _ _) N) hxcN_lt_μ
    have hga_pos : 0 < a ^ (N - 1) * (μ - a ^ N) :=
      mul_pos (pow_pos ha₀ _) (sub_pos.mpr (lt_of_le_of_lt (pow_le_pow_left₀ ha₀.le hj_xc N)
        hxcN_lt_μ))
    rw [tNPlus_def]
    calc
      ∫ x in a..b, 1 / (x ^ (N - 1) * (μ - x ^ N))
          ≤ ∫ _x in a..b, 1 / (a ^ (N - 1) * (μ - a ^ N)) :=
            intervalIntegral.integral_mono_on hab (tNPlus_integrable ha₀ hab hbN)
              intervalIntegrable_const
              fun x hx ↦ one_div_le_one_div_of_le hga_pos
                (hg_mono ⟨ha₀.le, hj_xc⟩ ⟨(lt_of_lt_of_le ha₀ hx.1).le, le_trans hx.2
                  (min_le_right _ _)⟩ hx.1)
      _ = (b - a) * (1 / (a ^ (N - 1) * (μ - a ^ N))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (scalarRec N α η μ (j + 1) - a) * (1 / (a ^ (N - 1) * (μ - a ^ N))) :=
          mul_le_mul_of_nonneg_right
            (by linarith [min_le_left (scalarRec N α η μ (j + 1)) xc]) (by positivity)
      _ = η := by
        rw [scalarRec_succ]
        have : (a - η * a ^ (N - 1) * (a ^ N - μ)) - a = η * (a ^ (N - 1) * (μ - a ^ N)) := by ring
        rw [this, mul_one_div, mul_div_cancel_right₀ _ hga_pos.ne']
  induction n with
  | zero =>
      simp only [scalarRec_zero, Nat.cast_zero, zero_mul]
      by_cases hα_xc : α ≤ xc
      · rw [min_eq_left hα_xc, tNPlus_def, intervalIntegral.integral_same]
      · have hxc_lt : xc < α := lt_of_not_ge hα_xc
        rw [min_eq_right hxc_lt.le, tNPlus_def, intervalIntegral.integral_symm]
        have hnn : 0 ≤ ∫ x in xc..α, 1 / (x ^ (N - 1) * (μ - x ^ N)) := by
          refine integral_nonneg hxc_lt.le fun x hx ↦ ?_
          have hx₀ : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos (mul_pos hc₀ hμ₀) _) hx.1
          have hxN : x ^ N < μ := lt_of_le_of_lt (pow_le_pow_left₀ hx₀.le hx.2 N) hμ
          exact one_div_nonneg.mpr (mul_nonneg (pow_nonneg hx₀.le _) (sub_nonneg.mpr hxN.le))
        linarith
  | succ n ih =>
      have hn' : scalarRec N α η μ n ≤ xc := hn n (Nat.lt_succ_self n)
      have hbN : (min (scalarRec N α η μ (n + 1)) xc) ^ N < μ :=
        lt_of_le_of_lt (pow_le_pow_left₀ (le_min (lt_of_lt_of_le hα (hinv (n + 1)).1).le
          (Real.rpow_nonneg (mul_pos hc₀ hμ₀).le _)) (min_le_right _ _) N) hxcN_lt_μ
      have hadj := tNPlus_add hα (hinv n).1 (le_min (hinv n).2.1 hn') hbN
      have ih' := ih fun j hj ↦ hn j (Nat.lt_succ_of_lt hj)
      rw [min_eq_left hn'] at ih'
      push_cast; linarith [ih', hstep n hn']

/-- Exact lower bound on `minHitTime` in the growing regime `μ > α^N` (`0 < tol`),
matching Chou et al. (2024) eq. (25) under `tol ≤ μ^{1/N} - (c_N μ)^{1/N}` for the Phase-1
integral branch and using the exact inflection constant `|ln(1 - c_N^{1/N} - 1 / (2 N))|`. -/
theorem tNPlus_lower_bound {N : ℕ} {α η μ tol : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hμ : α ^ N < μ) (htol₀ : 0 < tol) (hη : chouStepCond N α η μ) :
    (if α ^ N < cConst N * μ ∧
        tol ≤ μ ^ ((1 : ℝ) / (N : ℝ)) - (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) then
      (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
        (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / tol) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))|
    else
      Real.log ((μ ^ ((1 : ℝ) / (N : ℝ)) - α) / tol) /
        |Real.log (1 - η * (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))|) ≤
      (minHitTime (scalarRec N α η μ) (μ ^ ((1 : ℝ) / (N : ℝ))) tol : ℝ) := by
  obtain ⟨hη₀, hη_reg⟩ := chouStepCond_imp_regimeStepCond hN hα hη
  have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hμ
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
  have hαM_lt : α < M := by
    by_contra hlt; push Not at hlt
    have : M ^ N ≤ α ^ N := pow_le_pow_left₀ hM₀.le hlt N
    linarith
  have hαM : α ≤ M := hαM_lt.le
  rw [ite_eq_left hμ₀, max_eq_right hαM, rpow_one_div_pow_two_sub hμ₀.le hN] at hη_reg
  have hinv := scalarRec_mem_Icc_of_gt hN hα hμ hη₀ hη_reg
  have hmono : Monotone (scalarRec N α η μ) := monotone_nat_of_le_succ fun j ↦ (hinv j).2.1
  have hne : ∃ k : ℕ, |scalarRec N α η μ k - M| ≤ tol := by
    have ht := tendsto_scalarRec hN hα hη; rw [max_eq_left hμ₀.le] at ht
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht tol htol₀
    exact ⟨K, (hK K le_rfl).le⟩
  apply le_minHitTime_of_forall hne; intro k hk
  rw [abs_of_nonpos (sub_nonpos.mpr (hinv k).2.2), neg_sub] at hk
  set r := η * (N : ℝ) * μ ^ (2 - 2 / (N : ℝ))
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := by
    have hden_pos : 0 < (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) := by positivity
    have h := (lt_div_iff₀ hden_pos).mp hη_reg
    dsimp only [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have herr_lb : ∀ j : ℕ, (1 - r) * (M - scalarRec N α η μ j) ≤ M - scalarRec N α η μ (j + 1) :=
    fun j ↦ by
    set x := scalarRec N α η μ j; have hx₀ : 0 < x := lt_of_lt_of_le hα (hinv j).1
    have hsub : μ - x ^ N = (M - x) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i := by
      rw [← hMN]; exact geom_sum_pow_sub M x (by omega : 1 ≤ N)
    have hfac : M - scalarRec N α η μ (j + 1) =
        (M - x) * (1 - η * x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i) := by
      rw [scalarRec_succ]
      have h2 : scalarRec N α η μ j -
          η * scalarRec N α η μ j ^ (N - 1) * (scalarRec N α η μ j ^ N - μ) =
          x - η * (x ^ (N - 1) * (x ^ N - μ)) := by dsimp only [x]; ring
      have hsub' : x ^ N - μ = -(μ - x ^ N) := by ring
      rw [h2, hsub', hsub]; ring
    have hp : M ^ (N - 1) * M ^ (N - 1) = M ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
    have hsum : x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i ≤
        (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) := by
      calc
        x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i
            ≤ M ^ (N - 1) * ((N : ℝ) * M ^ (N - 1)) :=
          mul_le_mul (pow_le_pow_left₀ hx₀.le (hinv j).2.2 _)
            (geom_sum_le_of_le hM₀.le hx₀.le le_rfl (hinv j).2.2)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (pow_nonneg hM₀.le _)
        _ = (N : ℝ) * μ ^ (2 - 2 / (N : ℝ)) := by
          rw [← rpow_one_div_pow_two_sub hμ₀.le hN, ← hp]; ring
    rw [hfac, mul_comm (M - x)]
    have : 1 - r ≤ 1 - η * x ^ (N - 1) * ∑ i ∈ Finset.range N, M ^ (N - 1 - i) * x ^ i := by
      have := mul_le_mul_of_nonneg_left hsum hη₀.le; dsimp only [r]; linarith
    exact mul_le_mul_of_nonneg_right this (sub_nonneg.mpr (hinv j).2.2)
  have herr_pow : ∀ (m d : ℕ), (1 - r) ^ d * (M - scalarRec N α η μ m) ≤
      M - scalarRec N α η μ (m + d) := fun m d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
        calc
          (1 - r) ^ (d + 1) * (M - scalarRec N α η μ m)
              = (1 - r) * ((1 - r) ^ d * (M - scalarRec N α η μ m)) := by ring
          _ ≤ (1 - r) * (M - scalarRec N α η μ (m + d)) := mul_le_mul_of_nonneg_left ih h1r.le
          _ ≤ M - scalarRec N α η μ (m + d + 1) := herr_lb (m + d)
  have hlog_steps : ∀ {e₀ : ℝ} {d : ℕ}, 0 < e₀ → (1 - r) ^ d * e₀ ≤ tol →
      Real.log (e₀ / tol) / |Real.log (1 - r)| ≤ (d : ℝ) := by
    intro e₀ d he₀ hpow
    have hlog_neg : Real.log (1 - r) < 0 := Real.log_neg h1r (by linarith)
    rw [abs_of_neg hlog_neg, div_le_iff₀ (neg_pos.mpr hlog_neg)]
    have hlog := Real.log_le_log (mul_pos (pow_pos h1r d) he₀) hpow
    rw [Real.log_mul (pow_ne_zero d h1r.ne') he₀.ne', Real.log_pow] at hlog
    rw [Real.log_div he₀.ne' htol₀.ne']
    linarith
  split_ifs with hinfl_tol
  · obtain ⟨hinfl, htol_le⟩ := hinfl_tol
    set c := cConst N; have hc₀ : 0 < c := cConst_pos hN; have hc₁ : c < 1 := cConst_lt_one hN
    set xc := (c * μ) ^ ((1 : ℝ) / (N : ℝ))
    have hxc_eq : xc = c ^ ((1 : ℝ) / (N : ℝ)) * M := Real.mul_rpow hc₀.le hμ₀.le
    have hxcN : xc ^ N = c * μ := rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)
    have hxcN_lt_μ : xc ^ N < μ := by rw [hxcN]; exact mul_lt_of_lt_one_left hμ₀ hc₁
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hb_pos : 0 < 1 - c ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)) := by
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / (N : ℝ))
        (by rw [sub_nonneg, div_le_one (by positivity)]; linarith : 0 ≤ 1 - 1 / (N : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one] at hamgm
      have hc_lt : c ^ ((1 : ℝ) / (N : ℝ)) < (1 / 2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
        Real.rpow_lt_rpow hc₀.le (cConst_lt_half hN) (by positivity)
      linarith [show 1 / (N : ℝ) * (1 / 2) + (1 - 1 / (N : ℝ)) = 1 - 1 / (2 * (N : ℝ)) by ring]
    have hb_lt1 : 1 - c ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)) < 1 := by
      have : 0 < c ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hc₀ _
      have : 0 < 1 / (2 * (N : ℝ)) := by positivity
      linarith
    have hex_m : ∃ m ≤ k, xc ≤ scalarRec N α η μ m := ⟨k, le_rfl, by linarith⟩
    classical
    set m := Nat.find hex_m
    have hm_le_k : m ≤ k := (Nat.find_spec hex_m).1
    have hm_xc : xc ≤ scalarRec N α η μ m := (Nat.find_spec hex_m).2
    have hm_pos : 1 ≤ m := by
      by_contra hm0; push Not at hm0; have hm_eq0 : m = 0 := by omega
      rw [hm_eq0, scalarRec_zero] at hm_xc
      have : xc ^ N ≤ α ^ N := pow_le_pow_left₀ (Real.rpow_nonneg (mul_pos hc₀ hμ₀).le _) hm_xc N
      have : c * μ ≤ α ^ N := by rwa [hxcN] at this
      have : cConst N * μ ≤ α ^ N := this
      linarith
    have hm_prev : ∀ j < m, scalarRec N α η μ j < xc := fun j hjm ↦ by
      by_contra hge; push Not at hge; exact Nat.find_min hex_m hjm ⟨le_trans hjm.le hm_le_k, hge⟩
    have hint := tNPlus_prefix_le_mul_eta hN hα hμ hη₀ hη_reg fun j hj ↦ (hm_prev j hj).le
    rw [min_eq_right hm_xc] at hint
    have hm_ge : (1 / η) * tNPlus N μ xc α ≤ (m : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀' hη₀]; linarith
    set m1 := m - 1; have hm1_succ : m1 + 1 = m := Nat.sub_add_cancel hm_pos
    have hm1_xc : scalarRec N α η μ m1 < xc := hm_prev m1 (by omega)
    have hdm_ub : scalarRec N α η μ m ≤ xc + M * (1 / (2 * (N : ℝ))) := by
      rw [← hm1_succ, scalarRec_succ]
      have hg_le := gFun_monotoneOn hN hμ₀ ⟨(lt_of_lt_of_le hα (hinv m1).1).le, hm1_xc.le⟩
        ⟨(Real.rpow_pos_of_pos (mul_pos hc₀ hμ₀) _).le, le_rfl⟩ hm1_xc.le
      have hxc_sub : xc ^ (N - 1) = c ^ (1 - 1 / (N : ℝ)) * M ^ (N - 1) := by
        rw [hxc_eq, mul_pow, rpow_one_div_pow_sub_one hc₀.le (by omega)]
      have hM_mul : M ^ (N - 1) * μ = M * μ ^ (2 - 2 / (N : ℝ)) := by
        have hp1 : M ^ (N - 1) * M ^ N = M * M ^ (2 * N - 2) := by
          rw [← pow_add, ← pow_succ']; congr 1; omega
        rw [← rpow_one_div_pow_two_sub hμ₀.le hN]
        change M ^ (N - 1) * μ = M * M ^ (2 * N - 2)
        rw [← hMN, hp1]
      have hdiv : η * μ ^ (2 - 2 / (N : ℝ)) ≤ 1 / (N : ℝ) := by
        have hlt : η * ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) < 1 :=
          (lt_div_iff₀ (by positivity)).mp hη_reg
        rw [le_div_iff₀ (by positivity)]; linarith
      have hc_half : c ^ (1 - 1 / (N : ℝ)) ≤ 3 / 4 := by
        have hexp : (1 / 2 : ℝ) ≤ 1 - 1 / (N : ℝ) := by
          have : 1 / (N : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos hN_ge2
          linarith
        calc
          c ^ (1 - 1 / (N : ℝ)) ≤ c ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁.le hexp
          _ ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hc₀.le (cConst_lt_half hN).le (by positivity)
          _ ≤ 3 / 4 := by
            by_contra hlt; push Not at hlt
            have hsq : ((3 / 4 : ℝ) ^ (2 : ℝ)) < ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
              Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
            rw [← Real.rpow_mul (by norm_num)] at hsq; norm_num at hsq
      have h1c_le : 1 - c ≤ 2 / 3 := by
        have hc_def : c = ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) := rfl
        have h2N : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
        rw [hc_def, one_sub_div h2N.ne', div_le_div_iff₀ h2N three_pos]; linarith
      have hxc_g : η * (xc ^ (N - 1) * (μ - xc ^ N)) ≤ M * (1 / (2 * (N : ℝ))) := by
        calc
          η * (xc ^ (N - 1) * (μ - xc ^ N))
              = (η * μ ^ (2 - 2 / (N : ℝ))) * (c ^ (1 - 1 / (N : ℝ)) * (1 - c)) * M := by
                rw [hxc_sub, hxcN]; linear_combination c ^ (1 - 1 / (N : ℝ)) * (1 - c) * η *
                  hM_mul
          _ ≤ (1 / (N : ℝ)) * ((3 / 4) * (2 / 3)) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul hdiv (mul_le_mul hc_half h1c_le (by
              linarith) (by positivity))
              (by positivity) (by positivity)) hM₀.le
          _ = M * (1 / (2 * (N : ℝ))) := by ring
      linarith [mul_le_mul_of_nonneg_left hg_le hη₀.le]
    have herr_km : (1 - r) ^ (k - m) * (M * (1 - c ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)))) ≤
      tol := by
      have h1 : M * (1 - c ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ))) ≤
        M - scalarRec N α η μ m := by
        have : M * (1 - c ^ ((1 : ℝ) / (N : ℝ))) = M - xc := by rw [hxc_eq]; ring
        linarith [show M * (1 - c ^ ((1 : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ))) =
          M * (1 - c ^ ((1 : ℝ) / (N : ℝ))) - M * (1 / (2 * (N : ℝ))) by ring]
      have h2 := herr_pow m (k - m); rw [Nat.add_sub_of_le hm_le_k] at h2
      exact le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg h1r.le _)) (le_trans h2 hk)
    have hkm_ge := hlog_steps (mul_pos hM₀ hb_pos) herr_km
    rw [mul_div_right_comm, Real.log_mul (div_pos hM₀ htol₀).ne' hb_pos.ne',
      Nat.cast_sub hm_le_k] at hkm_ge
    rw [abs_of_neg (Real.log_neg hb_pos hb_lt1), sub_neg_eq_add]
    linarith
  · have herr_k : (1 - r) ^ k * (M - α) ≤ tol := by
      have := herr_pow 0 k; rw [Nat.zero_add, scalarRec_zero] at this; exact le_trans this hk
    exact hlog_steps (sub_pos.mpr hαM_lt) herr_k

end Papers.arxiv_2605_28613
