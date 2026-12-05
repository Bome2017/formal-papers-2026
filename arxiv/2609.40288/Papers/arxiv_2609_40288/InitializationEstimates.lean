module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Person, "Another proof that the two
   color bipartite Ramsey number is $O(2^t)$", arXiv:2609.40288,
   https://arxiv.org/abs/2609.40288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40288.RecursiveEstimates
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Initialization Analytic Estimates for Bipartite Ramsey Density Bounds

This module formalizes the initialization parameters and analytic estimates used in the proof of
the density theorem in Yury Person, *Another proof that the two color bipartite Ramsey number is
$O(2^t)$* (`arXiv:2609.40288`):

1. **Small targets ($1 \le t < 64$)**: `sq_div_two_pow_pred_le` and
   `small_target_common_neighbors_gt`.
2. **Initialization parameters and step-ratio bounds**: `initW`, `initB`, their basic bounds,
   `init_gStep_le_div_three`, `init_gStep_lt_self`, `target_ge_4096_of_gStep_ge_57`, and
   `init_gStep_div_lt_one_div_hundred`.
3. **High-neighbor count and normalized supplies**: `init_delta_lt`, `init_high_count_ge`,
   `init_alpha_ge`, `init_beta_gt_63`, and `init_H_rough`.
4. **Inherited density and finishing cases**: `init_inherited_density_ge`,
   `init_small_s_common_neighbors_gt`, and `init_large_s_alpha_gt_62`.

All results are proved under standard Lean axioms.
-/

public section

open Real

namespace Papers.arxiv_2609_40288

/-! ### 1. Small Targets ($1 \le t < 64$) -/

private theorem four_mul_sq_le_nine_mul_two_pow_pred {t : ℕ} (ht : 1 ≤ t) :
    4 * t ^ 2 ≤ 9 * 2 ^ (t - 1) := by
  by_cases h3 : 3 ≤ t
  · induction t, h3 using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      have hstep : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
      have hpow : t + 1 - 1 = (t - 1) + 1 := by omega
      rw [hpow, Nat.pow_succ 2 (t - 1), mul_comm (2 ^ (t - 1)) 2]
      calc
        4 * (t + 1) ^ 2 ≤ 2 * (4 * t ^ 2) := by linarith
        _ ≤ 2 * (9 * 2 ^ (t - 1)) := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 9 * (2 * 2 ^ (t - 1)) := by ring
  · interval_cases t <;> decide

private theorem pow_mul_ge_128 {p n : ℝ} {t : ℕ} (hp₀ : 0 < p) (hn : 128 * p ^ (-(t : ℝ)) ≤ n) :
    128 ≤ n * p ^ t := by
  have hpt : 0 < p ^ t := pow_pos hp₀ t
  have hinv : p ^ (-(t : ℝ)) = (p ^ t)⁻¹ := by
    rw [Real.rpow_neg hp₀.le, Real.rpow_natCast]
  rw [hinv] at hn
  calc
    (128 : ℝ) = 128 * (p ^ t)⁻¹ * p ^ t := by field_simp [hpt.ne']
    _ ≤ n * p ^ t := mul_le_mul_of_nonneg_right hn hpt.le

private theorem mul_ge_128_mul_two_pow_pred {p n : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hn : 128 * p ^ (-(t : ℝ)) ≤ n) :
    128 * (2 : ℝ) ^ (t - 1) ≤ p * n := by
  have h128 : 128 ≤ n * p ^ t := pow_mul_ge_128 hp₀ hn
  have hpow : p ^ t = p * p ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  have hp_pred : p ^ (t - 1) ≤ (1 / 2 : ℝ) ^ (t - 1) :=
    pow_le_pow_left₀ hp₀.le hp₁ (t - 1)
  have hn_pos : 0 < n := by
    have : 0 < 128 * p ^ (-(t : ℝ)) := by positivity
    linarith
  have hpn_pos : 0 < p * n := mul_pos hp₀ hn_pos
  have hinv : (1 / 2 : ℝ) ^ (t - 1) = ((2 : ℝ) ^ (t - 1))⁻¹ := by
    rw [one_div, inv_pow]
  have hle : 128 ≤ (p * n) * ((2 : ℝ) ^ (t - 1))⁻¹ := by
    calc
      (128 : ℝ) ≤ n * (p * p ^ (t - 1)) := by rwa [← hpow]
      _ = (p * n) * p ^ (t - 1) := by ring
      _ ≤ (p * n) * ((2 : ℝ) ^ (t - 1))⁻¹ := by
        rw [← hinv]
        exact mul_le_mul_of_nonneg_left hp_pred hpn_pos.le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
  calc
    128 * (2 : ℝ) ^ (t - 1)
      ≤ (p * n) * ((2 : ℝ) ^ (t - 1))⁻¹ * (2 : ℝ) ^ (t - 1) :=
        mul_le_mul_of_nonneg_right hle h2pos.le
    _ = p * n := by field_simp [h2pos.ne']

/-- For every positive integer $t \ge 1$, $t^2 / 2^{t - 1} \le 9 / 4$. -/
theorem sq_div_two_pow_pred_le {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ 2 / (2 : ℝ) ^ (t - 1) ≤ 9 / 4 := by
  have hnat : (4 : ℝ) * (t : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ (t - 1) := by
    exact_mod_cast four_mul_sq_le_nine_mul_two_pow_pred ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Small-target common-neighbor lower bound: for $1 \le t < 64$, $0 < p \le 1/2$, and
$n_1, n_2 \ge 128 p^{-t}$, the average common-neighbor count $n_2 (p - (t - 1) / n_1)_+^t$
strictly exceeds $t$. -/
theorem small_target_common_neighbors_gt {p n₁ n₂ : ℝ} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₆₄ : t < 64) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hn₁ : 128 * p ^ (-(t : ℝ)) ≤ n₁) (hn₂ : 128 * p ^ (-(t : ℝ)) ≤ n₂) :
    (t : ℝ) < n₂ * posPart (p - ((t : ℝ) - 1) / n₁) ^ t := by
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht₁
  have ht_le63 : (t : ℝ) ≤ 63 := by exact_mod_cast Nat.le_sub_one_of_lt ht₆₄
  have hpn₁ : 128 * (2 : ℝ) ^ (t - 1) ≤ p * n₁ := mul_ge_128_mul_two_pow_pred ht₁ hp₀ hp₁ hn₁
  have hn₂_pow : 128 ≤ n₂ * p ^ t := pow_mul_ge_128 hp₀ hn₂
  have hpn₁_pos : 0 < p * n₁ := by
    have : 0 < 128 * (2 : ℝ) ^ (t - 1) := by positivity
    linarith
  have hn₁_pos : 0 < n₁ := by
    by_contra! hle
    have : p * n₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp₀.le hle
    linarith
  have hn₂_nonneg : 0 ≤ n₂ := by
    have : 0 < 128 * p ^ (-(t : ℝ)) := by positivity
    linarith
  set x : ℝ := (t : ℝ) / (p * n₁)
  have htx : (t : ℝ) * x = (t : ℝ) ^ 2 / (p * n₁) := by
    dsimp [x]
    ring
  have htx_le : (t : ℝ) ^ 2 / (p * n₁) ≤ 9 / 512 := by
    have hdiv : (t : ℝ) ^ 2 / (p * n₁) ≤ (t : ℝ) ^ 2 / (128 * (2 : ℝ) ^ (t - 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpn₁
    have hrew : (t : ℝ) ^ 2 / (128 * (2 : ℝ) ^ (t - 1)) =
        ((t : ℝ) ^ 2 / (2 : ℝ) ^ (t - 1)) / 128 := by ring
    have hsq := sq_div_two_pow_pred_le ht₁
    linarith
  have hx₁ : x ≤ 1 := by
    have hx_le_tx : x ≤ (t : ℝ) * x := by
      have hx₀ : 0 ≤ x := by positivity
      nlinarith
    linarith
  have hbase_le : p * (1 - x) ≤ posPart (p - ((t : ℝ) - 1) / n₁) := by
    have hpx : p * (1 - x) = p - (t : ℝ) / n₁ := by
      dsimp [x]
      field_simp [hp₀.ne', hn₁_pos.ne']
    have hdiv : ((t : ℝ) - 1) / n₁ ≤ (t : ℝ) / n₁ :=
      div_le_div_of_nonneg_right (by linarith) hn₁_pos.le
    exact le_trans (by linarith) (le_posPart _)
  have hbase_nonneg : 0 ≤ p * (1 - x) := mul_nonneg hp₀.le (by linarith)
  have hpow_le : (p * (1 - x)) ^ t ≤ posPart (p - ((t : ℝ) - 1) / n₁) ^ t :=
    pow_le_pow_left₀ hbase_nonneg hbase_le t
  have hbern : 1 - (t : ℝ) * x ≤ (1 - x) ^ t := one_sub_mul_le_one_sub_pow hx₁ t
  have hmain : 128 * (1 - 9 / 512) ≤ n₂ * posPart (p - ((t : ℝ) - 1) / n₁) ^ t := by
    calc
      (128 : ℝ) * (1 - 9 / 512)
        ≤ 128 * (1 - (t : ℝ) * x) := by linarith
      _ ≤ 128 * (1 - x) ^ t := mul_le_mul_of_nonneg_left hbern (by norm_num)
      _ ≤ (n₂ * p ^ t) * (1 - x) ^ t :=
        mul_le_mul_of_nonneg_right hn₂_pow (pow_nonneg (by linarith) t)
      _ = n₂ * (p * (1 - x)) ^ t := by
        rw [mul_pow]
        ring
      _ ≤ n₂ * posPart (p - ((t : ℝ) - 1) / n₁) ^ t :=
        mul_le_mul_of_nonneg_left hpow_le hn₂_nonneg
  linarith

/-! ### 2. Initialization Parameters and Logarithmic Step-Ratio Bounds -/

/-- The initialization density-reduction factor $w := 2^{-1/t}$. -/
noncomputable def initW (t : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / (t : ℝ))

theorem initW_def (t : ℕ) :
    initW t = (2 : ℝ) ^ (-(1 : ℝ) / (t : ℝ)) := by rfl

/-- Positivity $w = 2^{-1/t} > 0$. -/
theorem initW_pos (t : ℕ) : 0 < initW t := by
  rw [initW_def]
  positivity

/-- For $t \ge 1$, $w = 2^{-1/t} < 1$. -/
theorem initW_lt_one {t : ℕ} (ht : 1 ≤ t) : initW t < 1 := by
  rw [initW_def]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hneg : -(1 : ℝ) / (t : ℝ) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (one_div_pos.mpr ht_pos)
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg

/-- For $t \ge 1$, $w^t = (2^{-1/t})^t = 1/2$. -/
theorem initW_pow_self {t : ℕ} (ht : 1 ≤ t) : initW t ^ t = 1 / 2 := by
  rw [initW_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  have hexp : -(1 : ℝ) / (t : ℝ) * (t : ℝ) = -1 := by
    field_simp [ht_ne]
  rw [hexp, Real.rpow_neg_one, one_div]

/-- For $t \ge 1$, $1/2 \le w = 2^{-1/t}$. -/
theorem half_le_initW {t : ℕ} (ht : 1 ≤ t) : 1 / 2 ≤ initW t := by
  rw [initW_def]
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hdiv : (1 : ℝ) / (t : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact ht_real
  have hle : (-1 : ℝ) ≤ -(1 : ℝ) / (t : ℝ) := by
    rw [neg_div]
    linarith
  calc
    (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

/-- Exponential lower bound $w^s \ge 1 - s/t$ for $t \ge 1$. -/
theorem initW_pow_ge_one_sub {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    1 - (s : ℝ) / (t : ℝ) ≤ initW t ^ s := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hpow : initW t ^ s = Real.exp (-(s : ℝ) * Real.log 2 / (t : ℝ)) := by
    rw [initW_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  rw [hpow]
  have hexp : -(s : ℝ) * Real.log 2 / (t : ℝ) + 1 ≤ Real.exp (-(s : ℝ) * Real.log 2 / (t : ℝ)) :=
    Real.add_one_le_exp _
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hfrac : (s : ℝ) * Real.log 2 / (t : ℝ) ≤ (s : ℝ) / (t : ℝ) := by
    apply div_le_div_of_nonneg_right _ ht_pos.le
    calc
      (s : ℝ) * Real.log 2 ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = (s : ℝ) := mul_one _
  have hneg : -(s : ℝ) * Real.log 2 / (t : ℝ) = -((s : ℝ) * Real.log 2 / (t : ℝ)) := by ring
  linarith

/-- The initialization base parameter $b := (p w)^{-1}$. -/
noncomputable def initB (p : ℝ) (t : ℕ) : ℝ :=
  (p * initW t)⁻¹

theorem initB_def (p : ℝ) (t : ℕ) :
    initB p t = (p * initW t)⁻¹ := by rfl

/-- For $0 < p \le 1/2$ and $t \ge 1$, $b = (p w)^{-1} \ge 2$. -/
theorem two_le_initB {p : ℝ} {t : ℕ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (ht : 1 ≤ t) :
    2 ≤ initB p t := by
  rw [initB_def]
  have hw₀ : 0 < initW t := initW_pos t
  have hw₁ : initW t < 1 := initW_lt_one ht
  have hpw₀ : 0 < p * initW t := mul_pos hp₀ hw₀
  have hpw_le : p * initW t ≤ 1 / 2 := by nlinarith
  have hinv := inv_anti₀ hpw₀ hpw_le
  have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rwa [h2] at hinv

/-- For $0 < p$ and $t \ge 1$, $b = (p w)^{-1} \le 2 / p$. -/
theorem initB_le_two_div_p {p : ℝ} {t : ℕ} (hp₀ : 0 < p) (ht : 1 ≤ t) :
    initB p t ≤ 2 / p := by
  rw [initB_def]
  have hw : 1 / 2 ≤ initW t := half_le_initW ht
  have hmul : p / 2 ≤ p * initW t := by nlinarith
  have hinv := inv_anti₀ (by positivity : 0 < p / 2) hmul
  have hrew : (p / 2)⁻¹ = 2 / p := by field_simp [hp₀.ne']
  rwa [hrew] at hinv

private theorem antitoneOn_two_add_three_logb_two_div :
    AntitoneOn (fun x : ℝ ↦ (2 + 3 * Real.logb 2 x) / x) (Set.Ici 4) := by
  let f : ℝ → ℝ := fun x ↦ (2 + 3 * Real.logb 2 x) / x
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((3 / Real.log 2 - (2 + 3 * Real.log x / Real.log 2)) / x ^ 2) x := by
    intro x hx
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.logb 2 y) (x⁻¹ / Real.log 2) x := by
      simpa only [Real.logb] using (Real.hasDerivAt_log hx.ne').div_const (Real.log 2)
    have hnum : HasDerivAt (fun y : ℝ ↦ 2 + 3 * Real.logb 2 y) (3 * (x⁻¹ / Real.log 2)) x := by
      simpa using (hlog.const_mul 3).const_add 2
    have hq := hnum.div (hasDerivAt_id x) hx.ne'
    have hEq : (3 * (x⁻¹ / Real.log 2) * x - (2 + 3 * Real.logb 2 x) * 1) / x ^ 2 =
        (3 / Real.log 2 - (2 + 3 * Real.log x / Real.log 2)) / x ^ 2 := by
      simp only [Real.logb]
      field_simp [hx.ne']
    exact hEq ▸ hq
  apply antitoneOn_of_deriv_nonpos (convex_Ici 4)
  · intro x hx
    have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
    exact (hderiv x hx₀).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx₀ : 0 < x := lt_trans (by norm_num) hx
    exact (hderiv x hx₀).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx₄ : (4 : ℝ) < x := hx
    have hx₀ : 0 < x := lt_trans (by norm_num) hx₄
    rw [(hderiv x hx₀).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_lt : Real.exp 1 < x := lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx₄
    have h1_lt : 1 < Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have h3 : 3 / Real.log 2 < 3 * Real.log x / Real.log 2 := by
      apply div_lt_div_of_pos_right _ hlog2_pos
      linarith
    linarith

/-- For $t \ge 64$ and $b \ge 2$, the initial step target satisfies $g_b(t) \le t / 3$. -/
theorem init_gStep_le_div_three {b : ℝ} {t : ℕ} (hb : 2 ≤ b) (ht : 64 ≤ t) :
    (gStep b t : ℝ) ≤ (t : ℝ) / 3 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_ge64 : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hg : (gStep b t : ℝ) ≤ 2 + 3 * Real.logb 2 (t : ℝ) :=
    gStep_le_two_add_three_logb_two hb (by omega)
  have hanti : (2 + 3 * Real.logb 2 (t : ℝ)) / (t : ℝ) ≤
      (2 + 3 * Real.logb 2 64) / 64 :=
    antitoneOn_two_add_three_logb_two_div
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) ht_ge64
  have hlog64 : Real.logb 2 64 = 6 := by
    have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
    rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog64] at hanti
  have hdiv : (gStep b t : ℝ) / (t : ℝ) ≤ 1 / 3 := by
    have h1 : (gStep b t : ℝ) / (t : ℝ) ≤ (2 + 3 * Real.logb 2 (t : ℝ)) / (t : ℝ) :=
      div_le_div_of_nonneg_right hg ht_pos.le
    linarith
  have hmul := (div_le_iff₀ ht_pos).mp hdiv
  linarith

/-- For $t \ge 64$ and $b \ge 2$, $g_b(t) < t$. -/
theorem init_gStep_lt_self {b : ℝ} {t : ℕ} (hb : 2 ≤ b) (ht : 64 ≤ t) :
    gStep b t < t :=
  gStep_lt_self_of_ge_16 hb (by omega)

/-- When $b \ge 2$, $t \ge 1$, and $g_b(t) \ge 57$, the target size satisfies $t > 4096$. -/
theorem target_ge_4096_of_gStep_ge_57 {b : ℝ} {t : ℕ}
    (hb : 2 ≤ b) (ht : 1 ≤ t) (hs : 57 ≤ gStep b t) :
    4096 < t := by
  have hlt : b ^ (((gStep b t : ℝ) - 2) / 3) < (t : ℝ) :=
    rpow_sub_two_div_three_lt_of_gStep_eq hb ht rfl (by omega)
  have hs_real : (57 : ℝ) ≤ (gStep b t : ℝ) := by exact_mod_cast hs
  have h18_le : (18 : ℝ) ≤ ((gStep b t : ℝ) - 2) / 3 := by linarith
  have hpow1 : (2 : ℝ) ^ (18 : ℝ) ≤ (2 : ℝ) ^ (((gStep b t : ℝ) - 2) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h18_le
  have hpow2 : (2 : ℝ) ^ (((gStep b t : ℝ) - 2) / 3) ≤ b ^ (((gStep b t : ℝ) - 2) / 3) :=
    Real.rpow_le_rpow (by norm_num) hb (by linarith)
  have h4096 : (4096 : ℝ) < (2 : ℝ) ^ (18 : ℝ) := by norm_num
  have hreal : (4096 : ℝ) < (t : ℝ) := lt_of_lt_of_le h4096 (le_trans hpow1 hpow2) |>.trans hlt
  exact_mod_cast hreal

/-- For $t \ge 4096$ and $b \ge 2$, $g_b(t) / t < 1 / 100$. -/
theorem init_gStep_div_lt_one_div_hundred {b : ℝ} {t : ℕ} (hb : 2 ≤ b) (ht : 4096 ≤ t) :
    (gStep b t : ℝ) / (t : ℝ) < 1 / 100 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_ge : (4096 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hg : (gStep b t : ℝ) ≤ 2 + 3 * Real.logb 2 (t : ℝ) :=
    gStep_le_two_add_three_logb_two hb (by omega)
  have hanti : (2 + 3 * Real.logb 2 (t : ℝ)) / (t : ℝ) ≤
      (2 + 3 * Real.logb 2 4096) / 4096 :=
    antitoneOn_two_add_three_logb_two_div
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) ht_ge
  have hlog4096 : Real.logb 2 4096 = 12 := by
    have : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) := by norm_num
    rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog4096] at hanti
  have h1 : (gStep b t : ℝ) / (t : ℝ) ≤ (2 + 3 * Real.logb 2 (t : ℝ)) / (t : ℝ) :=
    div_le_div_of_nonneg_right hg ht_pos.le
  linarith

/-! ### 3. High-Neighbor Bound and Normalized Supplies -/

private theorem thousand_mul_cube_lt_two_pow_pred {t : ℕ} (ht : 64 ≤ t) :
    1000 * t ^ 3 < 2 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
      have : 3 * t ^ 2 + 3 * t + 1 ≤ t ^ 3 := by nlinarith
      linarith
    have hpow : t + 1 - 1 = (t - 1) + 1 := by omega
    rw [hpow, Nat.pow_succ 2 (t - 1), mul_comm (2 ^ (t - 1)) 2]
    have h1 : 1000 * (t + 1) ^ 3 ≤ 2 * (1000 * t ^ 3) := by linarith
    exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- Error parameter bounds for $t \ge 64$, $a \le t$, $0 < p \le 1/2$, and $n_2 \ge 128 p^{-t}$:
$a < p n_2$, $2 a \le n_2$, and $\delta = a^2 / (p n_2) < 1 / 1000$. -/
theorem init_delta_lt {p n₂ : ℝ} {t a : ℕ}
    (ht : 64 ≤ t) (ha : a ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hn₂ : 128 * p ^ (-(t : ℝ)) ≤ n₂) :
    (a : ℝ) < p * n₂ ∧ 2 * (a : ℝ) ≤ n₂ ∧ (a : ℝ) ^ 2 / (p * n₂) < 1 / 1000 := by
  have ha_le : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
  have ht_real : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpn₂ : 128 * (2 : ℝ) ^ (t - 1) ≤ p * n₂ :=
    mul_ge_128_mul_two_pow_pred (by omega) hp₀ hp₁ hn₂
  have hpn₂_pos : 0 < p * n₂ := by
    have : 0 < 128 * (2 : ℝ) ^ (t - 1) := by positivity
    linarith
  have hcube : 1000 * (t : ℝ) ^ 3 < (2 : ℝ) ^ (t - 1) := by
    exact_mod_cast thousand_mul_cube_lt_two_pow_pred ht
  have h1 : (a : ℝ) < p * n₂ := by
    have ht_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have : (t : ℝ) ≤ 1000 * (t : ℝ) ^ 3 := by nlinarith
    have : (2 : ℝ) ^ (t - 1) ≤ 128 * (2 : ℝ) ^ (t - 1) := by
      have : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
      linarith
    linarith
  have h2 : 2 * (a : ℝ) ≤ n₂ := by
    have hn₂_nonneg : 0 ≤ n₂ := by
      have : 0 < 128 * p ^ (-(t : ℝ)) := by positivity
      linarith
    have : 2 * (p * n₂) ≤ n₂ := by nlinarith
    linarith
  have h3 : (a : ℝ) ^ 2 / (p * n₂) < 1 / 1000 := by
    rw [div_lt_div_iff₀ hpn₂_pos (by norm_num)]
    have ha2 : (a : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
    have ht23 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := by nlinarith
    have h2pow : (2 : ℝ) ^ (t - 1) ≤ 128 * (2 : ℝ) ^ (t - 1) := by
      have : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
      linarith
    nlinarith
  exact ⟨h1, h2, h3⟩

/-- High-neighbor expectation lower bound for $t \ge 64$, $a \le t$, $0 < p \le 1/2$, $n_1 \ge 0$,
and $n_2 \ge 128 p^{-t}$. -/
theorem init_high_count_ge {p n₁ n₂ : ℝ} {t a : ℕ}
    (ht : 64 ≤ t) (ha : a ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hn₁ : 0 ≤ n₁) (hn₂ : 128 * p ^ (-(t : ℝ)) ≤ n₂) :
    n₁ * p ^ a * (1 - (a : ℝ) ^ 2 / (p * n₂) - initW t ^ a) ≤
      n₁ * (posPart (p - ((a : ℝ) - 1) / n₂) ^ a - (p * initW t) ^ a) := by
  have hdelta := init_delta_lt ht ha hp₀ hp₁ hn₂
  have hn₂_pos : 0 < n₂ := by
    have : 0 < 128 * p ^ (-(t : ℝ)) := by positivity
    linarith
  have hpn₂_pos : 0 < p * n₂ := mul_pos hp₀ hn₂_pos
  set x : ℝ := (a : ℝ) / (p * n₂)
  have hx₁ : x ≤ 1 := by
    dsimp [x]
    exact (div_le_one hpn₂_pos).mpr hdelta.1.le
  have hbase_le : p * (1 - x) ≤ posPart (p - ((a : ℝ) - 1) / n₂) := by
    have hpx : p * (1 - x) = p - (a : ℝ) / n₂ := by
      dsimp [x]
      field_simp [hp₀.ne', hn₂_pos.ne']
    have hdiv : ((a : ℝ) - 1) / n₂ ≤ (a : ℝ) / n₂ :=
      div_le_div_of_nonneg_right (by linarith) hn₂_pos.le
    exact le_trans (by linarith) (le_posPart _)
  have hbase_nonneg : 0 ≤ p * (1 - x) := mul_nonneg hp₀.le (by linarith)
  have hpow_le : (p * (1 - x)) ^ a ≤ posPart (p - ((a : ℝ) - 1) / n₂) ^ a :=
    pow_le_pow_left₀ hbase_nonneg hbase_le a
  have hbern : 1 - (a : ℝ) ^ 2 / (p * n₂) ≤ (1 - x) ^ a := by
    have h := one_sub_mul_le_one_sub_pow hx₁ a
    have hax : (a : ℝ) * x = (a : ℝ) ^ 2 / (p * n₂) := by
      dsimp [x]
      ring
    linarith
  have hinner :
      p ^ a * (1 - (a : ℝ) ^ 2 / (p * n₂) - initW t ^ a) ≤
        posPart (p - ((a : ℝ) - 1) / n₂) ^ a - (p * initW t) ^ a := by
    have hpa : p ^ a * (1 - (a : ℝ) ^ 2 / (p * n₂)) ≤ posPart (p - ((a : ℝ) - 1) / n₂) ^ a := by
      calc
        p ^ a * (1 - (a : ℝ) ^ 2 / (p * n₂))
          ≤ p ^ a * (1 - x) ^ a := mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = (p * (1 - x)) ^ a := by rw [mul_pow]
        _ ≤ posPart (p - ((a : ℝ) - 1) / n₂) ^ a := hpow_le
    have hpw : (p * initW t) ^ a = p ^ a * initW t ^ a := mul_pow p (initW t) a
    linarith
  calc
    n₁ * p ^ a * (1 - (a : ℝ) ^ 2 / (p * n₂) - initW t ^ a)
      = n₁ * (p ^ a * (1 - (a : ℝ) ^ 2 / (p * n₂) - initW t ^ a)) := by ring
    _ ≤ n₁ * (posPart (p - ((a : ℝ) - 1) / n₂) ^ a - (p * initW t) ^ a) :=
      mul_le_mul_of_nonneg_left hinner hn₁

/-- Normalized first-class supply lower bound $\alpha = H / b^s \ge 128 (w^s - 1/2 - \delta)$. -/
theorem init_alpha_ge {p n₁ n₂ δ H : ℝ} {t s a : ℕ}
    (ht : 64 ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hs : s ≤ t) (ha : a = t - s)
    (hn₁ : 128 * p ^ (-(t : ℝ)) ≤ n₁) (hn₂ : 0 < n₂)
    (hδ_eq : δ = (a : ℝ) ^ 2 / (p * n₂)) (hδ : δ < 1 / 1000)
    (hw_s : 2 / 3 ≤ initW t ^ s)
    (hH : n₁ * p ^ a * (1 - δ - initW t ^ a) ≤ H) :
    128 * (initW t ^ s - 1 / 2 - δ) ≤ H / (initB p t) ^ s := by
  have h128 : 128 ≤ n₁ * p ^ t := pow_mul_ge_128 hp₀ hn₁
  have hδ_nonneg : 0 ≤ δ := by
    rw [hδ_eq]
    positivity
  have hw_le1 : initW t ^ s ≤ 1 :=
    pow_le_one₀ (initW_pos t).le (initW_lt_one (by omega)).le
  have has : a + s = t := by omega
  have hwt : initW t ^ t = 1 / 2 := initW_pow_self (by omega)
  have hdiv_eq : H / (initB p t) ^ s = H * (p * initW t) ^ s := by
    rw [initB_def, inv_pow, div_inv_eq_mul]
  rw [hdiv_eq]
  have hpw_nonneg : 0 ≤ (p * initW t) ^ s := pow_nonneg (mul_nonneg hp₀.le (initW_pos t).le) s
  have hbracket_nonneg : 0 ≤ initW t ^ s - 1 / 2 - δ := by linarith
  have hbracket_le : initW t ^ s - 1 / 2 - δ ≤ initW t ^ s - initW t ^ t - δ * initW t ^ s := by
    have : δ * initW t ^ s ≤ δ := by
      calc
        δ * initW t ^ s ≤ δ * 1 := mul_le_mul_of_nonneg_left hw_le1 hδ_nonneg
        _ = δ := mul_one δ
    linarith
  have hmul_id :
      n₁ * p ^ a * (1 - δ - initW t ^ a) * (p * initW t) ^ s =
        (n₁ * p ^ t) * (initW t ^ s - initW t ^ t - δ * initW t ^ s) := by
    have hpa : p ^ a * p ^ s = p ^ t := by rw [← pow_add, has]
    have hwa : initW t ^ a * initW t ^ s = initW t ^ t := by rw [← pow_add, has]
    rw [mul_pow, ← hpa, ← hwa]
    ring
  calc
    128 * (initW t ^ s - 1 / 2 - δ)
      ≤ (n₁ * p ^ t) * (initW t ^ s - 1 / 2 - δ) :=
        mul_le_mul_of_nonneg_right h128 hbracket_nonneg
    _ ≤ (n₁ * p ^ t) * (initW t ^ s - initW t ^ t - δ * initW t ^ s) :=
        mul_le_mul_of_nonneg_left hbracket_le (by linarith)
    _ = n₁ * p ^ a * (1 - δ - initW t ^ a) * (p * initW t) ^ s := hmul_id.symm
    _ ≤ H * (p * initW t) ^ s := mul_le_mul_of_nonneg_right hH hpw_nonneg

/-- Normalized second-class supply lower bound $\beta = (n_2 - a) / b^t > 63$. -/
theorem init_beta_gt_63 {p n₂ : ℝ} {t a : ℕ}
    (ht : 64 ≤ t) (ha : a ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hn₂ : 128 * p ^ (-(t : ℝ)) ≤ n₂) :
    63 < (n₂ - (a : ℝ)) / (initB p t) ^ t := by
  have h128 : 128 ≤ n₂ * p ^ t := pow_mul_ge_128 hp₀ hn₂
  have hwt : initW t ^ t = 1 / 2 := initW_pow_self (by omega)
  have hdiv_eq : (n₂ - (a : ℝ)) / (initB p t) ^ t = (n₂ - (a : ℝ)) * (p ^ t * (1 / 2)) := by
    rw [initB_def, inv_pow, div_inv_eq_mul, mul_pow, hwt]
  rw [hdiv_eq]
  have ha_le : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
  have hp_pow : p ^ t ≤ (1 / 2 : ℝ) ^ t := pow_le_pow_left₀ hp₀.le hp₁ t
  have hcube : 1000 * (t : ℝ) ^ 3 < (2 : ℝ) ^ (t - 1) := by
    exact_mod_cast thousand_mul_cube_lt_two_pow_pred ht
  have ht_real : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_lt_2t : (t : ℝ) < (2 : ℝ) ^ t := by
    have hpow : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ t by omega), pow_succ']
    have ht_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have : (t : ℝ) ≤ 1000 * (t : ℝ) ^ 3 := by nlinarith
    linarith
  have hloss : (a : ℝ) * (p ^ t * (1 / 2)) < 1 := by
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h1 : (a : ℝ) * (p ^ t * (1 / 2)) ≤ (t : ℝ) * ((1 / 2 : ℝ) ^ t * (1 / 2)) := by
      apply mul_le_mul ha_le _ (by positivity) (by positivity)
      linarith
    have h2 : (t : ℝ) * ((1 / 2 : ℝ) ^ t * (1 / 2)) ≤ (t : ℝ) / (2 : ℝ) ^ t := by
      rw [one_div, inv_pow, div_eq_mul_inv]
      have : 0 ≤ (t : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by positivity
      linarith
    have h3 : (t : ℝ) / (2 : ℝ) ^ t < 1 := (div_lt_one h2t_pos).mpr ht_lt_2t
    linarith
  have hrew : (n₂ - (a : ℝ)) * (p ^ t * (1 / 2)) =
      (n₂ * p ^ t) * (1 / 2) - (a : ℝ) * (p ^ t * (1 / 2)) := by ring
  linarith

/-- Rough lower bounds $\alpha = H / b^s > 20$ and $H \ge 20 b t^3$. -/
theorem init_H_rough {b δ w_s H : ℝ} {t s : ℕ}
    (ht : 64 ≤ t) (hb : 2 ≤ b) (hs : s = gStep b t)
    (hδ : δ < 1 / 1000) (hw : 2 / 3 ≤ w_s)
    (hH : 128 * (w_s - 1 / 2 - δ) ≤ H / b ^ s) :
    20 < H / b ^ s ∧ 20 * b * (t : ℝ) ^ 3 ≤ H := by
  have h20 : 20 < H / b ^ s := by linarith
  have hb₀ : 0 < b := by linarith
  have hpow : b * (t : ℝ) ^ 3 ≤ b ^ s := by
    rw [hs]
    exact b_mul_cube_le_pow_gStep hb (by omega)
  have hbs_pos : 0 < b ^ s := pow_pos hb₀ s
  have h20_H : 20 * b ^ s < H := (lt_div_iff₀ hbs_pos).mp h20
  have hH_ge : 20 * b * (t : ℝ) ^ 3 ≤ H := by
    calc
      20 * b * (t : ℝ) ^ 3 = 20 * (b * (t : ℝ) ^ 3) := by ring
      _ ≤ 20 * b ^ s := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ H := h20_H.le
  exact ⟨h20, hH_ge⟩

/-! ### 4. Inherited Density and Finishing Cases -/

/-- Inherited density bound for high vertices after deleting $a \le t$ vertices from $V_2$. -/
theorem init_inherited_density_ge {p n₂ : ℝ} {t a : ℕ}
    (ht : 64 ≤ t) (ha : a ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hn₂ : 128 * p ^ (-(t : ℝ)) ≤ n₂) :
    (1 - 2 / (t : ℝ) ^ 2) / initB p t * (n₂ - (a : ℝ)) ≤ p * initW t * n₂ - (a : ℝ) := by
  have hdelta := init_delta_lt ht ha hp₀ hp₁ hn₂
  have ht_real : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ha_le : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ha
  have hw₀ : 0 < initW t := initW_pos t
  have hpw₀ : 0 < p * initW t := mul_pos hp₀ hw₀
  have hpn₂ : 128 * (2 : ℝ) ^ (t - 1) ≤ p * n₂ :=
    mul_ge_128_mul_two_pow_pred (by omega) hp₀ hp₁ hn₂
  have hpn₂_pos : 0 < p * n₂ := by
    have : 0 < 128 * (2 : ℝ) ^ (t - 1) := by positivity
    linarith
  have hn₂_pos : 0 < n₂ := by
    have : 0 < 128 * p ^ (-(t : ℝ)) := by positivity
    linarith
  have hna_ge : n₂ / 2 ≤ n₂ - (a : ℝ) := by linarith [hdelta.2.1]
  have hna_pos : 0 < n₂ - (a : ℝ) := by linarith
  have hb_le : initB p t ≤ 2 / p := initB_le_two_div_p hp₀ (by omega)
  have hcube : 1000 * (t : ℝ) ^ 3 < (2 : ℝ) ^ (t - 1) := by
    exact_mod_cast thousand_mul_cube_lt_two_pow_pred ht
  have hratio : initB p t * (a : ℝ) / (n₂ - (a : ℝ)) ≤ 2 / (t : ℝ) ^ 2 := by
    calc
      initB p t * (a : ℝ) / (n₂ - (a : ℝ))
        ≤ (2 / p) * (t : ℝ) / (n₂ / 2) := by
          apply div_le_div₀ (by positivity)
          · exact mul_le_mul hb_le ha_le (by positivity) (by positivity)
          · positivity
          · exact hna_ge
      _ = 4 * (t : ℝ) / (p * n₂) := by
          field_simp [hp₀.ne', hn₂_pos.ne']
          ring
      _ ≤ 4 * (t : ℝ) / (128 * (2 : ℝ) ^ (t - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpn₂
      _ ≤ 2 / (t : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have ha_bound : (a : ℝ) ≤ (2 / (t : ℝ) ^ 2) * (p * initW t) * (n₂ - (a : ℝ)) := by
    have hmul : initB p t * (a : ℝ) ≤ (2 / (t : ℝ) ^ 2) * (n₂ - (a : ℝ)) :=
      (div_le_iff₀ hna_pos).mp hratio
    have hmul' := mul_le_mul_of_nonneg_left hmul hpw₀.le
    have hcancel : (p * initW t) * (initB p t * (a : ℝ)) = (a : ℝ) := by
      rw [initB_def]
      field_simp [hpw₀.ne']
    linarith
  have hrew : (1 - 2 / (t : ℝ) ^ 2) / initB p t * (n₂ - (a : ℝ)) =
      p * initW t * n₂ - p * initW t * (a : ℝ) -
        (2 / (t : ℝ) ^ 2) * (p * initW t) * (n₂ - (a : ℝ)) := by
    rw [initB_def, div_inv_eq_mul]
    ring
  have hpwa_nonneg : 0 ≤ p * initW t * (a : ℝ) := by positivity
  linarith

/-- Finishing case $s = g_b(t) \le 56$: the rough lower bound $H \ge 20 b t^3$ and $\beta > 63$
yield an average common-neighbor count strictly exceeding $s - 1$. -/
theorem init_small_s_common_neighbors_gt {b β H m₂ p' : ℝ} {t : ℕ}
    (ht : 64 ≤ t) (hb : 2 ≤ b) (hs : gStep b t ≤ 56) (hβ : 63 < β)
    (hH : 20 * b * (t : ℝ) ^ 3 ≤ H) (hm₂ : β * b ^ t ≤ m₂)
    (hp' : (1 - 2 / (t : ℝ) ^ 2) / b ≤ p') :
    (gStep b t : ℝ) - 1 < m₂ * posPart (p' - ((t : ℝ) - 1) / H) ^ t := by
  have hb₀ : 0 < b := by linarith
  have ht_real : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hH_pos : 0 < H := by
    have : 0 < 20 * b * (t : ℝ) ^ 3 := by positivity
    linarith
  set x : ℝ := 2 / (t : ℝ) ^ 2 + b * (t : ℝ) / H
  have hbt2_le : b * (t : ℝ) ^ 2 / H ≤ 1 / (20 * (t : ℝ)) := by
    rw [div_le_div_iff₀ hH_pos (by positivity)]
    calc
      b * (t : ℝ) ^ 2 * (20 * (t : ℝ)) = 20 * b * (t : ℝ) ^ 3 := by ring
      _ ≤ 1 * H := by linarith
  have hbt_le : b * (t : ℝ) / H ≤ 1 / (20 * (t : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hH_pos (by positivity)]
    calc
      b * (t : ℝ) * (20 * (t : ℝ) ^ 2) = 20 * b * (t : ℝ) ^ 3 := by ring
      _ ≤ 1 * H := by linarith
  have hx₁ : x ≤ 1 := by
    have h1 : 2 / (t : ℝ) ^ 2 ≤ 2 / 64 ^ 2 := by gcongr
    have h2 : b * (t : ℝ) / H ≤ 1 / (20 * 64 ^ 2) := by
      have : 20 * (64 : ℝ) ^ 2 ≤ 20 * (t : ℝ) ^ 2 := by gcongr
      exact le_trans hbt_le (one_div_le_one_div_of_le (by positivity) this)
    dsimp [x]
    linarith
  have hbase_le : (1 - x) / b ≤ posPart (p' - ((t : ℝ) - 1) / H) := by
    have hdiv : ((t : ℝ) - 1) / H ≤ (t : ℝ) / H :=
      div_le_div_of_nonneg_right (by linarith) hH_pos.le
    have hrew : (1 - x) / b = (1 - 2 / (t : ℝ) ^ 2) / b - (t : ℝ) / H := by
      dsimp [x]
      field_simp [hb₀.ne', hH_pos.ne']
      ring
    exact le_trans (by linarith) (le_posPart _)
  have hbase_nonneg : 0 ≤ (1 - x) / b := div_nonneg (by linarith) hb₀.le
  have hpow_le : ((1 - x) / b) ^ t ≤ posPart (p' - ((t : ℝ) - 1) / H) ^ t :=
    pow_le_pow_left₀ hbase_nonneg hbase_le t
  have hbern : 1 - 3 / (t : ℝ) ≤ (1 - x) ^ t := by
    have h1 := one_sub_mul_le_one_sub_pow hx₁ t
    have htx : (t : ℝ) * x = 2 / (t : ℝ) + b * (t : ℝ) ^ 2 / H := by
      dsimp [x]
      field_simp [ht_pos.ne']
    have hbt_t : b * (t : ℝ) ^ 2 / H ≤ 1 / (t : ℝ) := by
      have : (t : ℝ) ≤ 20 * (t : ℝ) := by linarith
      exact le_trans hbt2_le (one_div_le_one_div_of_le ht_pos this)
    have h21 : 2 / (t : ℝ) + 1 / (t : ℝ) = 3 / (t : ℝ) := by ring
    linarith
  have h13_ge : 1 - 3 / 64 ≤ 1 - 3 / (t : ℝ) := by
    have : 3 / (t : ℝ) ≤ 3 / 64 := by gcongr
    linarith
  have hbt_pos : 0 < b ^ t := pow_pos hb₀ t
  have hm₂_nonneg : 0 ≤ m₂ := le_trans (by positivity) hm₂
  have hmain : β * (1 - 3 / 64) ≤ m₂ * posPart (p' - ((t : ℝ) - 1) / H) ^ t := by
    calc
      β * (1 - 3 / 64) ≤ β * (1 - 3 / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left h13_ge (by linarith)
      _ ≤ β * (1 - x) ^ t :=
        mul_le_mul_of_nonneg_left hbern (by linarith)
      _ = (β * b ^ t) * ((1 - x) / b) ^ t := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ hbt_pos.ne']
      _ ≤ m₂ * posPart (p' - ((t : ℝ) - 1) / H) ^ t :=
        mul_le_mul hm₂ hpow_le (pow_nonneg hbase_nonneg t) hm₂_nonneg
  have hs_real : (gStep b t : ℝ) ≤ 56 := by exact_mod_cast hs
  nlinarith

/-- Finishing case $s = g_b(t) \ge 57$: the target satisfies $t > 4096$, so $s / t < 1 / 100$ and
the normalized initial supply satisfies $\alpha > 62$. -/
theorem init_large_s_alpha_gt_62 {p δ α : ℝ} {t : ℕ}
    (ht : 64 ≤ t) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hs : 57 ≤ gStep (initB p t) t) (hδ : δ < 1 / 1000)
    (hα : 128 * (initW t ^ gStep (initB p t) t - 1 / 2 - δ) ≤ α) :
    62 < α := by
  have hb : 2 ≤ initB p t := two_le_initB hp₀ hp₁ (by omega)
  have ht4096 : 4096 < t := target_ge_4096_of_gStep_ge_57 hb (by omega) hs
  have hdiv : (gStep (initB p t) t : ℝ) / (t : ℝ) < 1 / 100 :=
    init_gStep_div_lt_one_div_hundred hb ht4096.le
  have hw : 1 - (gStep (initB p t) t : ℝ) / (t : ℝ) ≤ initW t ^ gStep (initB p t) t :=
    initW_pow_ge_one_sub (by omega) (gStep (initB p t) t)
  linarith

end Papers.arxiv_2609_40288
