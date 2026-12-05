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

public import Papers.arxiv_2609_40288.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic and Numerical Recursive Estimates for Bipartite Ramsey Density Bounds

This module formalizes the analytic, logarithmic, and numerical estimates from Section 4
(the proof of Lemma 4.1) of Yury Person, *Another proof that the two color bipartite Ramsey
number is $O(2^t)$* (`arXiv:2609.40288`):

1. **Elementary `gStep` bounds** (equations `\eqref{eq:basic-g}` and `\eqref{eq:n-lower}`,
   L264–274): `b_mul_cube_le_rpow_gStep`, `b_mul_cube_le_pow_gStep`, `gStep_anti_base`,
   `gStep_le_two_add_three_logb_two`, `gStep_lt_self_of_ge_16`, `gStep_le_self`, and
   `n1_ge_56_mul_b_mul_cube`.
2. **Bernoulli inequality and terminal case $s \le 56$** (equation `\eqref{eq:terminal}`,
   L278–298): `one_sub_mul_le_one_sub_pow` and `terminal_common_neighbors_gt`.
3. **Non-terminal separation bounds when $s = g_b(r) \ge 57$** (equation `\eqref{eq:separation}`,
   L302–310): `rpow_sub_two_div_three_lt_of_gStep_eq`, `two_mul_lt_two_rpow_sub_two_div_three`,
   and `separation_lt_of_gStep_ge_57`.
4. **Loss functions $L_s$, $J(s)$, $F(x)$ and summability** (equations `\eqref{eq:low-tail}`–
   `\eqref{eq:first-J}` and `\eqref{eq:total-loss}`, L320–386, L430–445): `lossLog`, `lossBoundJ`,
   `lossAuxF`, `exp_sub_one_le_two_mul`, `rpow_one_add_div_le_one_add_two_lossLog`,
   `lambda_lt_lossBoundJ`, `lossBoundJ_succ_le`, `lossBoundJ_57_lt`, `sum_lossBoundJ_lt`,
   `one_sub_sum_le_prod_one_sub`, and `sixty_two_mul_prod_gt_56`.
5. **Step-preservation algebraic estimates** (equations `\eqref{eq:spine}`,
   `\eqref{eq:inherited-degree}`, and `\eqref{eq:one-loss}`, L391–426): `spine_factor_ge`,
   `inherited_degree_ge`, `one_step_loss_ge`, and `one_step_loss_ge_of_sub`.
-/

public section

open Finset Real

namespace Papers.arxiv_2609_40288

/-! ### 1. Elementary `gStep` Bounds -/

/-- From $g_b(r) = 1 + \lceil 3 \log_b r \rceil$, we have $b \cdot r^3 \le b^{g_b(r)}$ with real
exponent (Section 4, equation `\eqref{eq:basic-g}`, L265–266). -/
theorem b_mul_cube_le_rpow_gStep {b : ℝ} (hb : 2 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    b * (r : ℝ) ^ 3 ≤ b ^ (gStep b r : ℝ) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hb_ne : b ≠ 1 := by linarith
  have hr₀ : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog : b ^ (1 + 3 * Real.logb b (r : ℝ)) = b * (r : ℝ) ^ 3 := by
    rw [Real.rpow_add hb₀, Real.rpow_one, mul_comm (3 : ℝ), Real.rpow_mul hb₀.le,
      Real.rpow_logb hb₀ hb_ne hr₀, Real.rpow_ofNat]
  rw [← hlog]
  apply Real.rpow_le_rpow_of_exponent_le hb₁
  rw [gStep_def]
  push_cast
  linarith [Nat.le_ceil (3 * Real.logb b (r : ℝ))]

/-- From $g_b(r) = 1 + \lceil 3 \log_b r \rceil$, we have $b \cdot r^3 \le b^{g_b(r)}$ with natural
exponent (Section 4, equation `\eqref{eq:basic-g}`, L265–266). -/
theorem b_mul_cube_le_pow_gStep {b : ℝ} (hb : 2 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    b * (r : ℝ) ^ 3 ≤ b ^ gStep b r := by
  rw [← Real.rpow_natCast b (gStep b r)]
  exact b_mul_cube_le_rpow_gStep hb hr

/-- Monotonicity of $g_b(r)$ in the base: for $1 < b_1 \le b_2$, $g_{b_2}(r) \le g_{b_1}(r)$. -/
theorem gStep_anti_base {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (hb : b₁ ≤ b₂) (r : ℕ) :
    gStep b₂ r ≤ gStep b₁ r := by
  rw [gStep_def, gStep_def]
  apply Nat.add_le_add_left
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Real.logb]
  · have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlog_r : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr₁
    have hlog_b₁ : 0 < Real.log b₁ := Real.log_pos hb₁
    have hlog_le : Real.log b₁ ≤ Real.log b₂ :=
      Real.log_le_log (by linarith) hb
    simp only [Real.logb]
    exact div_le_div_of_nonneg_left hlog_r hlog_b₁ hlog_le

/-- Upper bound $g_b(r) \le 2 + 3 \log_2 r$ for $b \ge 2$ and $r \ge 1$
(Section 4, equation `\eqref{eq:basic-g}`, L268). -/
theorem gStep_le_two_add_three_logb_two {b : ℝ} (hb : 2 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    (gStep b r : ℝ) ≤ 2 + 3 * Real.logb 2 (r : ℝ) := by
  have hanti : (gStep b r : ℝ) ≤ (gStep 2 r : ℝ) := by
    exact_mod_cast gStep_anti_base (by norm_num) hb r
  have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnonneg : 0 ≤ 3 * Real.logb 2 (r : ℝ) := by
    have : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) hr₁
    linarith
  have hceil : (⌈3 * Real.logb 2 (r : ℝ)⌉₊ : ℝ) ≤ 3 * Real.logb 2 (r : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hnonneg).le
  have hg2 : (gStep 2 r : ℝ) = 1 + (⌈3 * Real.logb 2 (r : ℝ)⌉₊ : ℝ) := by
    rw [gStep_def]
    push_cast
    ring
  linarith

private theorem cube_le_two_pow_sub_two {r : ℕ} (hr : 16 ≤ r) :
    r ^ 3 ≤ 2 ^ (r - 2) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hstep : (r + 1) ^ 3 ≤ 2 * r ^ 3 := by
      have : 3 * r ^ 2 + 3 * r + 1 ≤ 1 * r ^ 3 := by
        calc
          3 * r ^ 2 + 3 * r + 1 ≤ 3 * r ^ 2 + r ^ 2 + r ^ 2 := by
            have hr2 : 3 * r ≤ r ^ 2 := by nlinarith
            have hr3 : 1 ≤ r ^ 2 := by nlinarith
            linarith
          _ = 5 * r ^ 2 := by ring
          _ ≤ r * r ^ 2 := Nat.mul_le_mul_right (r ^ 2) (by omega)
          _ = 1 * r ^ 3 := by ring
      linarith
    have hpow : r + 1 - 2 = (r - 2) + 1 := by omega
    rw [hpow, Nat.pow_succ 2 (r - 2), mul_comm (2 ^ (r - 2)) 2]
    exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

/-- For $r \ge 16$, $2 + 3 \log_2 r \le r$ (Section 4, equation `\eqref{eq:basic-g}`, L268). -/
theorem two_add_three_logb_two_le_self {r : ℕ} (hr : 16 ≤ r) :
    2 + 3 * Real.logb 2 (r : ℝ) ≤ (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hcube : (r : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((r - 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast cube_le_two_pow_sub_two hr
  have hrpow : (2 : ℝ) ^ (3 * Real.logb 2 (r : ℝ)) = (r : ℝ) ^ 3 := by
    rw [mul_comm (3 : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hr_pos, Real.rpow_ofNat]
  rw [← hrpow] at hcube
  have hexp : 3 * Real.logb 2 (r : ℝ) ≤ ((r - 2 : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hcube
  have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  linarith

/-- Strict decrease $g_b(r) < r$ for $b \ge 2$ and $r \ge 16$
(Section 4, equations `\eqref{eq:basic-g}` and `\eqref{eq:separation}`, L268, L307). -/
theorem gStep_lt_self_of_ge_16 {b : ℝ} (hb : 2 ≤ b) {r : ℕ} (hr : 16 ≤ r) :
    gStep b r < r := by
  have hanti : gStep b r ≤ gStep 2 r := gStep_anti_base (by norm_num) hb r
  suffices h2 : gStep 2 r < r from lt_of_le_of_lt hanti h2
  rw [gStep_def]
  have hlog : 3 * Real.logb 2 (r : ℝ) ≤ ((r - 2 : ℕ) : ℝ) := by
    have h := two_add_three_logb_two_le_self hr
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  have hceil : ⌈3 * Real.logb 2 (r : ℝ)⌉₊ ≤ r - 2 := Nat.ceil_le.mpr hlog
  omega

/-- For $b \ge 2$ and $r \ge 16$, $g_b(r) \le r$
(Section 4, equation `\eqref{eq:basic-g}`, L268). -/
theorem gStep_le_self {b : ℝ} (hb : 2 ≤ b) {r : ℕ} (hr : 16 ≤ r) :
    gStep b r ≤ r :=
  (gStep_lt_self_of_ge_16 hb hr).le

/-- Lower bound $n_1 \ge 56 b r^3$ from $n_1 \ge \alpha b^{g_b(r)}$ and $\alpha \ge 56$
(Section 4, equation `\eqref{eq:n-lower}`, L271–273). -/
theorem n1_ge_56_mul_b_mul_cube {b α n₁ : ℝ} {r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hα : 56 ≤ α) (hn₁ : α * b ^ gStep b r ≤ n₁) :
    56 * b * (r : ℝ) ^ 3 ≤ n₁ := by
  have hpow : b * (r : ℝ) ^ 3 ≤ b ^ gStep b r := b_mul_cube_le_pow_gStep hb hr
  have hbr : 0 ≤ b * (r : ℝ) ^ 3 := by positivity
  calc
    56 * b * (r : ℝ) ^ 3 = 56 * (b * (r : ℝ) ^ 3) := by ring
    _ ≤ α * b ^ gStep b r := mul_le_mul hα hpow hbr (by linarith)
    _ ≤ n₁ := hn₁

/-! ### 2. Bernoulli Inequality and Terminal Case $s \le 56$ -/

/-- Bernoulli's inequality $(1 - x)^n \ge 1 - n x$ for $x \le 1$ (Section 4, L287). -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx₁ : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hexpand : 1 - ((n + 1 : ℕ) : ℝ) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
      push_cast
      have : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
      linarith
    exact le_trans hexpand hmul

private theorem gStep_le_25_of_lt_256 {b : ℝ} (hb : 2 ≤ b) {r : ℕ} (hr : r < 256) :
    gStep b r ≤ 25 := by
  have hanti : gStep b r ≤ gStep 2 r := gStep_anti_base (by norm_num) hb r
  suffices h2 : gStep 2 r ≤ 25 from le_trans hanti h2
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp [gStep_def, Real.logb]
  · rw [gStep_def]
    have hr_le : (r : ℝ) ≤ 256 := by exact_mod_cast hr.le
    have hr_pos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hlog : Real.logb 2 (r : ℝ) ≤ 8 := by
      have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
      rw [h256] at hr_le
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr_pos' hr_le
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hceil : ⌈3 * Real.logb 2 (r : ℝ)⌉₊ ≤ 24 := by
      rw [Nat.ceil_le]
      norm_num
      linarith
    omega

/-- Terminal-case estimate (`\eqref{eq:terminal}`, L280–298): when $r \ge 16$, $s = g_b(r) \le 56$,
$\alpha, \beta \ge 56$, $n_1 \ge \alpha b^s$, $n_2 \ge \beta b^r$, and $p \ge (1 - 2/r^2)/b$,
the average common-neighbor lower bound exceeds $s - 1$. -/
theorem terminal_common_neighbors_gt {b α β n₁ n₂ p : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hs : gStep b r ≤ 56)
    (hα : 56 ≤ α) (hβ : 56 ≤ β)
    (hn₁ : α * b ^ gStep b r ≤ n₁) (hn₂ : β * b ^ r ≤ n₂)
    (hp : (1 - 2 / (r : ℝ) ^ 2) / b ≤ p) :
    (gStep b r : ℝ) - 1 < n₂ * posPart (p - ((r : ℝ) - 1) / n₁) ^ r := by
  have hb₀ : 0 < b := by linarith
  have hr₁ : 1 ≤ r := by omega
  have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hn₁_bound : 56 * b * (r : ℝ) ^ 3 ≤ n₁ :=
    n1_ge_56_mul_b_mul_cube hb hr₁ hα hn₁
  have hn₁_pos : 0 < n₁ := by
    have : 0 < 56 * b * (r : ℝ) ^ 3 := by positivity
    linarith
  set x : ℝ := 2 / (r : ℝ) ^ 2 + b * (r : ℝ) / n₁
  have hbr_le : b * (r : ℝ) ^ 2 / n₁ ≤ 1 / (56 * (r : ℝ)) := by
    rw [div_le_div_iff₀ hn₁_pos (by positivity)]
    calc
      b * (r : ℝ) ^ 2 * (56 * (r : ℝ)) = 56 * b * (r : ℝ) ^ 3 := by ring
      _ ≤ 1 * n₁ := by linarith
  have hbr_le_inv : b * (r : ℝ) / n₁ ≤ 1 / (56 * (r : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hn₁_pos (by positivity)]
    calc
      b * (r : ℝ) * (56 * (r : ℝ) ^ 2) = 56 * b * (r : ℝ) ^ 3 := by ring
      _ ≤ 1 * n₁ := by linarith
  have hx₁ : x ≤ 1 := by
    have h1 : 2 / (r : ℝ) ^ 2 ≤ 2 / 16 ^ 2 := by
      gcongr
    have h2 : b * (r : ℝ) / n₁ ≤ 1 / (56 * 16 ^ 2) := by
      have : (56 * (16 : ℝ) ^ 2) ≤ 56 * (r : ℝ) ^ 2 := by gcongr
      exact le_trans hbr_le_inv (one_div_le_one_div_of_le (by positivity) this)
    dsimp [x]
    linarith
  have hbase_le : (1 - x) / b ≤ posPart (p - ((r : ℝ) - 1) / n₁) := by
    have hsub : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith
    have hdiv : ((r : ℝ) - 1) / n₁ ≤ (r : ℝ) / n₁ :=
      div_le_div_of_nonneg_right hsub hn₁_pos.le
    have hstep : (1 - x) / b ≤ p - ((r : ℝ) - 1) / n₁ := by
      have hrew : (1 - x) / b = (1 - 2 / (r : ℝ) ^ 2) / b - (r : ℝ) / n₁ := by
        dsimp [x]
        field_simp
        ring
      linarith
    exact le_trans hstep (le_posPart _)
  have hbase_nonneg : 0 ≤ (1 - x) / b := by
    apply div_nonneg (by linarith) hb₀.le
  have hpow_le : ((1 - x) / b) ^ r ≤ posPart (p - ((r : ℝ) - 1) / n₁) ^ r :=
    pow_le_pow_left₀ hbase_nonneg hbase_le r
  have hbernoulli : 1 - 3 / (r : ℝ) ≤ (1 - x) ^ r := by
    have hbern := one_sub_mul_le_one_sub_pow hx₁ r
    have hrx : (r : ℝ) * x = 2 / (r : ℝ) + b * (r : ℝ) ^ 2 / n₁ := by
      dsimp [x]
      field_simp
    have hbr_r : b * (r : ℝ) ^ 2 / n₁ ≤ 1 / (r : ℝ) := by
      have : (r : ℝ) ≤ 56 * (r : ℝ) := by linarith
      exact le_trans hbr_le (one_div_le_one_div_of_le hr_pos this)
    have h21 : 2 / (r : ℝ) + 1 / (r : ℝ) = 3 / (r : ℝ) := by ring
    linarith
  have h13_pos : 0 ≤ 1 - 3 / (r : ℝ) := by
    have : 3 / (r : ℝ) ≤ 3 / 16 := by gcongr
    linarith
  have hmain_ge : 56 * (1 - 3 / (r : ℝ)) ≤ n₂ * posPart (p - ((r : ℝ) - 1) / n₁) ^ r := by
    have hb_pow_pos : 0 < b ^ r := pow_pos hb₀ r
    have h56_n2 : 56 * b ^ r ≤ n₂ := by
      calc
        56 * b ^ r ≤ β * b ^ r := mul_le_mul_of_nonneg_right hβ hb_pow_pos.le
        _ ≤ n₂ := hn₂
    have hn₂_nonneg : 0 ≤ n₂ := le_trans (by positivity) h56_n2
    calc
      56 * (1 - 3 / (r : ℝ)) ≤ 56 * (1 - x) ^ r :=
        mul_le_mul_of_nonneg_left hbernoulli (by norm_num)
      _ = (56 * b ^ r) * ((1 - x) / b) ^ r := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ hb_pow_pos.ne']
      _ ≤ n₂ * posPart (p - ((r : ℝ) - 1) / n₁) ^ r :=
        mul_le_mul h56_n2 hpow_le (pow_nonneg hbase_nonneg r) hn₂_nonneg
  by_cases hr256 : 256 ≤ r
  · have hr256' : (256 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr256
    have hdiv256 : 3 / (r : ℝ) ≤ 3 / 256 := by gcongr
    have hs' : (gStep b r : ℝ) ≤ 56 := by exact_mod_cast hs
    linarith
  · push Not at hr256
    have hs25 : gStep b r ≤ 25 := gStep_le_25_of_lt_256 hb hr256
    have hs25' : (gStep b r : ℝ) ≤ 25 := by exact_mod_cast hs25
    have hdiv16 : 3 / (r : ℝ) ≤ 3 / 16 := by gcongr
    linarith

/-! ### 3. Non-Terminal Separation Bounds when $s = g_b(r) \ge 57$ -/

/-- From $g_b(r) = s \ge 2$, $\lceil 3 \log_b r \rceil = s - 1$, so $b^{(s - 2)/3} < r$
(Section 4, equation `\eqref{eq:separation}`, L304–309). -/
theorem rpow_sub_two_div_three_lt_of_gStep_eq {b : ℝ} (hb : 2 ≤ b) {r s : ℕ}
    (hr : 1 ≤ r) (hs_eq : gStep b r = s) (hs : 2 ≤ s) :
    b ^ (((s : ℝ) - 2) / 3) < (r : ℝ) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  have hr₀ : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hceil_eq : ⌈3 * Real.logb b (r : ℝ)⌉₊ = s - 1 := by
    rw [gStep_def] at hs_eq
    omega
  have hpos_ceil : 0 < ⌈3 * Real.logb b (r : ℝ)⌉₊ := by omega
  have hlt : ((⌈3 * Real.logb b (r : ℝ)⌉₊ - 1 : ℕ) : ℝ) < 3 * Real.logb b (r : ℝ) := by
    rw [← Nat.lt_ceil]
    omega
  rw [hceil_eq] at hlt
  have hcast : ((s - 1 - 1 : ℕ) : ℝ) = (s : ℝ) - 2 := by
    have : s - 1 - 1 = s - 2 := by omega
    rw [this, Nat.cast_sub hs]
    norm_num
  rw [hcast] at hlt
  have hdiv : ((s : ℝ) - 2) / 3 < Real.logb b (r : ℝ) := by linarith
  calc
    b ^ (((s : ℝ) - 2) / 3) < b ^ Real.logb b (r : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hb₁ hdiv
    _ = (r : ℝ) := Real.rpow_logb hb₀ hb₁.ne' hr₀

private theorem twenty_seven_mul_pow_six_lt_two_pow_sub_two {s : ℕ} (hs : 57 ≤ s) :
    27 * s ^ 6 < 2 ^ (s - 2) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have hstep : (s + 1) ^ 6 ≤ 2 * s ^ 6 := by
      have h1 : 1 ≤ s := by omega
      have h2 : 15 ≤ s := by omega
      have h3 : 20 ≤ s := by omega
      have h4 : 6 ≤ s := by omega
      calc
        (s + 1) ^ 6 = s ^ 6 + (6 * s ^ 5 + 15 * s ^ 4 + 20 * s ^ 3 + 15 * s ^ 2 + 6 * s + 1) := by
          ring
        _ ≤ s ^ 6 + (6 * s ^ 5 + s * s ^ 4 + s * s ^ 3 + s * s ^ 2 + s * s + s) := by
          gcongr
        _ ≤ s ^ 6 + (6 * s ^ 5 + s ^ 5 + s ^ 5 + s ^ 5 + s ^ 5 + s ^ 5) := by
          have hs4 : s * s ^ 3 ≤ s ^ 5 := by
            have := Nat.pow_le_pow_right h1 (show 4 ≤ 5 by decide)
            calc s * s ^ 3 = s ^ 4 := by ring
            _ ≤ s ^ 5 := this
          have hs3 : s * s ^ 2 ≤ s ^ 5 := by
            have := Nat.pow_le_pow_right h1 (show 3 ≤ 5 by decide)
            calc s * s ^ 2 = s ^ 3 := by ring
            _ ≤ s ^ 5 := this
          have hs2 : s * s ≤ s ^ 5 := by
            have := Nat.pow_le_pow_right h1 (show 2 ≤ 5 by decide)
            calc s * s = s ^ 2 := by ring
            _ ≤ s ^ 5 := this
          have hs1 : s ≤ s ^ 5 := by
            simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 5 by decide)
          linarith
        _ = s ^ 6 + 11 * s ^ 5 := by ring
        _ ≤ s ^ 6 + s * s ^ 5 := by
          have : 11 * s ^ 5 ≤ s * s ^ 5 := Nat.mul_le_mul_right (s ^ 5) (by omega)
          linarith
        _ = 2 * s ^ 6 := by ring
    have hpow : s + 1 - 2 = (s - 2) + 1 := by omega
    rw [hpow, Nat.pow_succ 2 (s - 2), mul_comm (2 ^ (s - 2)) 2]
    calc
      27 * (s + 1) ^ 6 ≤ 27 * (2 * s ^ 6) := Nat.mul_le_mul_left 27 hstep
      _ = 2 * (27 * s ^ 6) := by ring
      _ < 2 * 2 ^ (s - 2) := Nat.mul_lt_mul_of_pos_left ih (by decide)

private theorem three_mul_sq_lt_two_rpow_sub_two_div_three {s : ℕ} (hs : 57 ≤ s) :
    3 * (s : ℝ) ^ 2 < (2 : ℝ) ^ (((s : ℝ) - 2) / 3) := by
  have hnat : (27 * (s : ℝ) ^ 6 : ℝ) < (2 : ℝ) ^ (s - 2 : ℕ) := by
    exact_mod_cast twenty_seven_mul_pow_six_lt_two_pow_sub_two hs
  have hcast : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcube_rhs : ((2 : ℝ) ^ (((s : ℝ) - 2) / 3)) ^ 3 = (2 : ℝ) ^ (s - 2 : ℕ) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_mul (by norm_num)]
    have : ((s : ℝ) - 2) / 3 * (3 : ℝ) = ((s - 2 : ℕ) : ℝ) := by linarith
    rw [this, Real.rpow_natCast]
  have hcube_lhs : (3 * (s : ℝ) ^ 2) ^ 3 = 27 * (s : ℝ) ^ 6 := by ring
  rw [← hcube_lhs, ← hcube_rhs] at hnat
  by_contra! hle
  have : ((2 : ℝ) ^ (((s : ℝ) - 2) / 3)) ^ 3 ≤ (3 * (s : ℝ) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hle 3
  linarith

/-- For $s \ge 57$, $2 s < 2^{(s - 2)/3}$
(Section 4, equation `\eqref{eq:separation}`, L305). -/
theorem two_mul_lt_two_rpow_sub_two_div_three {s : ℕ} (hs : 57 ≤ s) :
    2 * (s : ℝ) < (2 : ℝ) ^ (((s : ℝ) - 2) / 3) := by
  have hs_real : (57 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : 2 * (s : ℝ) ≤ 3 * (s : ℝ) ^ 2 := by nlinarith
  exact lt_of_le_of_lt h1 (three_mul_sq_lt_two_rpow_sub_two_div_three hs)

/-- Separation bounds when $s = g_b(r) \ge 57$: $2s < r$, $g_b(s) < s$, and $s \ge 16$
(Section 4, equation `\eqref{eq:separation}`, L304–310). -/
theorem separation_lt_of_gStep_ge_57 {b : ℝ} (hb : 2 ≤ b) {r s : ℕ}
    (hr : 16 ≤ r) (hs_eq : gStep b r = s) (hs : 57 ≤ s) :
    2 * (s : ℝ) < (r : ℝ) ∧ gStep b s < s ∧ 16 ≤ s := by
  have hr₁ : 1 ≤ r := by omega
  have hs₂ : 2 ≤ s := by omega
  have hs16 : 16 ≤ s := by omega
  have h1 : 2 * (s : ℝ) < (2 : ℝ) ^ (((s : ℝ) - 2) / 3) :=
    two_mul_lt_two_rpow_sub_two_div_three hs
  have h2 : (2 : ℝ) ^ (((s : ℝ) - 2) / 3) ≤ b ^ (((s : ℝ) - 2) / 3) := by
    apply Real.rpow_le_rpow (by norm_num) hb
    have : (57 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have h3 : b ^ (((s : ℝ) - 2) / 3) < (r : ℝ) :=
    rpow_sub_two_div_three_lt_of_gStep_eq hb hr₁ hs_eq hs₂
  exact ⟨lt_of_lt_of_le h1 h2 |>.trans h3, gStep_lt_self_of_ge_16 hb hs16, hs16⟩

/-! ### 4. Loss Functions $L_s$, $J(s)$, $F(x)$ and Summability -/

/-- The logarithmic factor $L_s := \log(1 + (s - 1)/56)$ (Section 4, L322). -/
noncomputable def lossLog (s : ℕ) : ℝ :=
  Real.log (1 + ((s : ℝ) - 1) / 56)

theorem lossLog_def (s : ℕ) :
    lossLog s = Real.log (1 + ((s : ℝ) - 1) / 56) := by rfl

/-- The step-loss upper bound $J(s) := (2 s^2 L_s + 5) 2^{-(s - 2)/3}$ (Section 4, L345). -/
noncomputable def lossBoundJ (s : ℕ) : ℝ :=
  (2 * (s : ℝ) ^ 2 * lossLog s + 5) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3))

theorem lossBoundJ_def (s : ℕ) :
    lossBoundJ s = (2 * (s : ℝ) ^ 2 * lossLog s + 5) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3)) := by rfl

/-- The auxiliary smooth prefactor $F(x) := 2 x^2 \log((x + 55)/56) + 5$ (Section 4, L359). -/
noncomputable def lossAuxF (x : ℝ) : ℝ :=
  2 * x ^ 2 * Real.log ((x + 55) / 56) + 5

theorem lossAuxF_def (x : ℝ) :
    lossAuxF x = 2 * x ^ 2 * Real.log ((x + 55) / 56) + 5 := by rfl

theorem lossAuxF_natCast (s : ℕ) :
    lossAuxF (s : ℝ) = 2 * (s : ℝ) ^ 2 * lossLog s + 5 := by
  rw [lossAuxF_def, lossLog_def]
  have : ((s : ℝ) + 55) / 56 = 1 + ((s : ℝ) - 1) / 56 := by ring
  rw [this]

/-- For $0 \le u \le 1$, $e^u - 1 \le 2 u$ (Section 4, L324). -/
theorem exp_sub_one_le_two_mul {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have hbound := Real.exp_bound (x := u) (n := 2) (by rwa [abs_of_nonneg hu₀]) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hbound
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hbound
  have hub := (abs_le.mp hbound).2
  rw [abs_of_nonneg hu₀] at hub
  norm_num at hub
  have hu2 : u ^ 2 ≤ u := by nlinarith
  linarith

/-- For $r \ge 16$, $s \ge 57$, and $2s < r$,
$(1 + (s - 1)/56)^{1/r} \le 1 + 2 L_s / r$
(Section 4, equation `\eqref{eq:low-tail}`, L324–329). -/
theorem rpow_one_add_div_le_one_add_two_lossLog {r s : ℕ}
    (hr : 16 ≤ r) (hs : 57 ≤ s) (hsr : 2 * (s : ℝ) < (r : ℝ)) :
    (1 + ((s : ℝ) - 1) / 56) ^ ((1 : ℝ) / (r : ℝ)) ≤ 1 + 2 * lossLog s / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hs_real : (57 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hbase_pos : 0 < 1 + ((s : ℝ) - 1) / 56 := by linarith
  have hbase_ge : 1 ≤ 1 + ((s : ℝ) - 1) / 56 := by linarith
  have hlog_nonneg : 0 ≤ lossLog s := by
    rw [lossLog_def]
    exact Real.log_nonneg hbase_ge
  have hlog_le : lossLog s ≤ (r : ℝ) := by
    rw [lossLog_def]
    have h1 : Real.log (1 + ((s : ℝ) - 1) / 56) ≤ (1 + ((s : ℝ) - 1) / 56) - 1 :=
      Real.log_le_sub_one_of_pos hbase_pos
    linarith
  have hu₀ : 0 ≤ lossLog s / (r : ℝ) := div_nonneg hlog_nonneg hr_pos.le
  have hu₁ : lossLog s / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hlog_le
  rw [Real.rpow_def_of_pos hbase_pos, ← lossLog_def, mul_one_div]
  have hexp := exp_sub_one_le_two_mul hu₀ hu₁
  rw [← mul_div_assoc] at hexp
  linarith

/-- Step-loss comparison (`\eqref{eq:lambda}`, L348–355): if $\theta$ satisfies `\eqref{eq:theta}`
and $\lambda_s = \theta + 4/r$, then $r \lambda_s < 2 s^2 L_s + 5$ and $\lambda_s < J(s)$. -/
theorem lambda_lt_lossBoundJ {b n₁ θ : ℝ} {r s : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hs_eq : gStep b r = s) (hs : 57 ≤ s)
    (hn₁ : 56 * b * (r : ℝ) ^ 3 ≤ n₁)
    (hθ : θ ≤ 2 * (s : ℝ) ^ 2 * lossLog s / (r : ℝ) +
      2 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 + b * (s : ℝ) ^ 2 * (r : ℝ) / n₁) :
    (r : ℝ) * (θ + 4 / (r : ℝ)) < 2 * (s : ℝ) ^ 2 * lossLog s + 5 ∧
      θ + 4 / (r : ℝ) < lossBoundJ s := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hs_real : (57 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hb₀ : 0 < b := by linarith
  have hn₁_pos : 0 < n₁ := by
    have : 0 < 56 * b * (r : ℝ) ^ 3 := by positivity
    linarith
  have hterm3 : b * (s : ℝ) ^ 2 * (r : ℝ) / n₁ ≤ (s : ℝ) ^ 2 / (56 * (r : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hn₁_pos (by positivity)]
    have : b * (s : ℝ) ^ 2 * (r : ℝ) * (56 * (r : ℝ) ^ 2) =
        (s : ℝ) ^ 2 * (56 * b * (r : ℝ) ^ 3) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hn₁ (by positivity)
  have hrlam_le : (r : ℝ) * (θ + 4 / (r : ℝ)) ≤
      2 * (s : ℝ) ^ 2 * lossLog s + (2 + 1 / 56) * (s : ℝ) ^ 2 / (r : ℝ) + 4 := by
    have hθ' : θ + 4 / (r : ℝ) ≤
        2 * (s : ℝ) ^ 2 * lossLog s / (r : ℝ) +
          (2 + 1 / 56) * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 + 4 / (r : ℝ) := by
      have : 2 * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 + (s : ℝ) ^ 2 / (56 * (r : ℝ) ^ 2) =
          (2 + 1 / 56) * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 := by ring
      linarith
    calc
      (r : ℝ) * (θ + 4 / (r : ℝ)) ≤
          (r : ℝ) * (2 * (s : ℝ) ^ 2 * lossLog s / (r : ℝ) +
            (2 + 1 / 56) * (s : ℝ) ^ 2 / (r : ℝ) ^ 2 + 4 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hθ' hr_pos.le
      _ = 2 * (s : ℝ) ^ 2 * lossLog s + (2 + 1 / 56) * (s : ℝ) ^ 2 / (r : ℝ) + 4 := by
        field_simp
  have hr_gt_pow : (2 : ℝ) ^ (((s : ℝ) - 2) / 3) < (r : ℝ) := by
    have h1 : (2 : ℝ) ^ (((s : ℝ) - 2) / 3) ≤ b ^ (((s : ℝ) - 2) / 3) :=
      Real.rpow_le_rpow (by norm_num) hb (by linarith)
    have h2 : b ^ (((s : ℝ) - 2) / 3) < (r : ℝ) :=
      rpow_sub_two_div_three_lt_of_gStep_eq hb (by omega) hs_eq (by omega)
    exact lt_of_le_of_lt h1 h2
  have hsq_lt_r : (2 + 1 / 56) * (s : ℝ) ^ 2 < (r : ℝ) := by
    have h1 : (2 + 1 / 56) * (s : ℝ) ^ 2 ≤ 3 * (s : ℝ) ^ 2 := by nlinarith
    exact lt_of_le_of_lt h1 (lt_trans (three_mul_sq_lt_two_rpow_sub_two_div_three hs) hr_gt_pow)
  have hdiv_lt_one : (2 + 1 / 56) * (s : ℝ) ^ 2 / (r : ℝ) < 1 :=
    (div_lt_one hr_pos).mpr hsq_lt_r
  have hfirst : (r : ℝ) * (θ + 4 / (r : ℝ)) < 2 * (s : ℝ) ^ 2 * lossLog s + 5 := by
    linarith
  refine ⟨hfirst, ?_⟩
  have hF_pos : 0 < 2 * (s : ℝ) ^ 2 * lossLog s + 5 := by
    have : 0 ≤ lossLog s := by
      rw [lossLog_def]
      apply Real.log_nonneg
      linarith
    positivity
  have hdiv_r : θ + 4 / (r : ℝ) < (2 * (s : ℝ) ^ 2 * lossLog s + 5) / (r : ℝ) := by
    rw [lt_div_iff₀ hr_pos, mul_comm]
    exact hfirst
  have hpow_pos : 0 < (2 : ℝ) ^ (((s : ℝ) - 2) / 3) := by positivity
  have hdiv_pow :
      (2 * (s : ℝ) ^ 2 * lossLog s + 5) / (r : ℝ) <
        (2 * (s : ℝ) ^ 2 * lossLog s + 5) / (2 : ℝ) ^ (((s : ℝ) - 2) / 3) :=
    div_lt_div_of_pos_left hF_pos hpow_pos hr_gt_pow
  rw [lossBoundJ_def, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  exact lt_trans hdiv_r hdiv_pow

private theorem div_add_55_le_lossLog_div {s : ℕ} (hs : 57 ≤ s) :
    1 / ((s : ℝ) + 55) ≤ lossLog s / (s : ℝ) := by
  have hs_real : (57 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs55_pos : (0 : ℝ) < (s : ℝ) + 55 := by linarith
  rw [div_le_div_iff₀ hs55_pos hs_pos, one_mul]
  suffices h : (s : ℝ) / ((s : ℝ) + 55) ≤ lossLog s by
    exact (div_le_iff₀ hs55_pos).mp h
  have hlog_eq : lossLog s = Real.log (((s : ℝ) + 55) / 56) := by
    rw [lossLog_def]
    have : 1 + ((s : ℝ) - 1) / 56 = ((s : ℝ) + 55) / 56 := by ring
    rw [this]
  rw [hlog_eq]
  by_cases hs112 : s ≤ 112
  · have hs112' : (s : ℝ) ≤ 112 := by exact_mod_cast hs112
    have hfrac : (s : ℝ) / ((s : ℝ) + 55) ≤ 112 / 167 := by
      rw [div_le_div_iff₀ hs55_pos (by norm_num)]
      linarith
    have hlog2 : (112 / 167 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hmono : Real.log 2 ≤ Real.log (((s : ℝ) + 55) / 56) := by
      apply Real.log_le_log (by norm_num)
      linarith
    linarith
  · push Not at hs112
    have hs113 : (113 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs112
    have hfrac : (s : ℝ) / ((s : ℝ) + 55) ≤ 1 := by
      rw [div_le_one hs55_pos]
      linarith
    have hexp1 : Real.exp 1 ≤ ((s : ℝ) + 55) / 56 := by
      linarith [Real.exp_one_lt_d9]
    have hlog1 : (1 : ℝ) ≤ Real.log (((s : ℝ) + 55) / 56) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp1
    linarith

private theorem ratio_factor_le_17_div_20 :
    (58 / 57 : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 17 / 20 := by
  have hpow : (((58 / 57 : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3) ≤ (17 / 20 : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_ofNat ((2 : ℝ) ^ (-(1 / 3 : ℝ))) 3,
      ← Real.rpow_mul (by norm_num)]
    have : -(1 / 3 : ℝ) * (3 : ℝ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    norm_num
  by_contra! hgt
  have : (17 / 20 : ℝ) ^ 3 < (((58 / 57 : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3) :=
    pow_lt_pow_left₀ hgt (by norm_num) (by decide)
  linarith

/-- Geometric decay ratio $J(s + 1) \le \frac{17}{20} J(s)$ for $s \ge 57$
(Section 4, equations `\eqref{eq:Fx}` and `\eqref{eq:ratio}`, L358–377). -/
theorem lossBoundJ_succ_le {s : ℕ} (hs : 57 ≤ s) :
    lossBoundJ (s + 1) ≤ (17 / 20 : ℝ) * lossBoundJ s := by
  have hs_real : (57 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs55_pos : (0 : ℝ) < (s : ℝ) + 55 := by linarith
  have hlog_pos : 0 < lossLog s := by
    rw [lossLog_def]
    apply Real.log_pos
    linarith
  have hlog_succ : lossLog (s + 1) ≤ (1 + 1 / (s : ℝ)) * lossLog s := by
    have hdiff : lossLog (s + 1) - lossLog s = Real.log (1 + 1 / ((s : ℝ) + 55)) := by
      rw [lossLog_def, lossLog_def]
      push_cast
      have h1 : 0 < 1 + ((s : ℝ) + 1 - 1) / 56 := by linarith
      have h2 : 0 < 1 + ((s : ℝ) - 1) / 56 := by linarith
      rw [← Real.log_div h1.ne' h2.ne']
      congr 1
      have h2' : 1 + ((s : ℝ) - 1) / 56 = ((s : ℝ) + 55) / 56 := by ring
      have h1' : 1 + ((s : ℝ) + 1 - 1) / 56 = ((s : ℝ) + 56) / 56 := by ring
      rw [h1', h2']
      field_simp [hs55_pos.ne']
      ring
    have hlog_le : Real.log (1 + 1 / ((s : ℝ) + 55)) ≤ 1 / ((s : ℝ) + 55) := by
      have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / ((s : ℝ) + 55)) (by positivity)
      linarith
    have hbound := div_add_55_le_lossLog_div hs
    linarith [show (1 + 1 / (s : ℝ)) * lossLog s = lossLog s + lossLog s / (s : ℝ) by ring]
  have hratio_s : 1 + 1 / (s : ℝ) ≤ 58 / 57 := by
    have : 1 / (s : ℝ) ≤ 1 / 57 := one_div_le_one_div_of_le (by norm_num) hs_real
    linarith
  have hF_succ :
      2 * ((s + 1 : ℕ) : ℝ) ^ 2 * lossLog (s + 1) + 5 ≤
        (58 / 57 : ℝ) ^ 3 * (2 * (s : ℝ) ^ 2 * lossLog s + 5) := by
    push_cast
    have h1 : ((s : ℝ) + 1) ^ 2 = (s : ℝ) ^ 2 * (1 + 1 / (s : ℝ)) ^ 2 := by
      field_simp
    have h2 :
        2 * ((s : ℝ) + 1) ^ 2 * lossLog (s + 1) ≤
          (1 + 1 / (s : ℝ)) ^ 3 * (2 * (s : ℝ) ^ 2 * lossLog s) := by
      calc
        2 * ((s : ℝ) + 1) ^ 2 * lossLog (s + 1)
          ≤ 2 * ((s : ℝ) + 1) ^ 2 * ((1 + 1 / (s : ℝ)) * lossLog s) :=
            mul_le_mul_of_nonneg_left hlog_succ (by positivity)
        _ = (1 + 1 / (s : ℝ)) ^ 3 * (2 * (s : ℝ) ^ 2 * lossLog s) := by
          rw [h1]
          ring
    have h3 : (1 + 1 / (s : ℝ)) ^ 3 ≤ (58 / 57 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hratio_s 3
    have h4 :
        (1 + 1 / (s : ℝ)) ^ 3 * (2 * (s : ℝ) ^ 2 * lossLog s) ≤
          (58 / 57 : ℝ) ^ 3 * (2 * (s : ℝ) ^ 2 * lossLog s) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : (5 : ℝ) ≤ (58 / 57 : ℝ) ^ 3 * 5 := by norm_num
    linarith
  have hpow_succ :
      (2 : ℝ) ^ (-((((s + 1 : ℕ) : ℝ) - 2) / 3)) =
        (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3)) := by
    push_cast
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [lossBoundJ_def, lossBoundJ_def, hpow_succ]
  have hF_pos : 0 ≤ 2 * (s : ℝ) ^ 2 * lossLog s + 5 := by positivity
  have hpow_pos : 0 ≤ (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3)) := by positivity
  calc
    (2 * ((s + 1 : ℕ) : ℝ) ^ 2 * lossLog (s + 1) + 5) *
        ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3)))
      ≤ ((58 / 57 : ℝ) ^ 3 * (2 * (s : ℝ) ^ 2 * lossLog s + 5)) *
          ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3))) :=
        mul_le_mul_of_nonneg_right hF_succ (by positivity)
    _ = ((58 / 57 : ℝ) ^ 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ))) *
          ((2 * (s : ℝ) ^ 2 * lossLog s + 5) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3))) := by
        ring
    _ ≤ (17 / 20 : ℝ) *
          ((2 * (s : ℝ) ^ 2 * lossLog s + 5) * (2 : ℝ) ^ (-(((s : ℝ) - 2) / 3))) :=
        mul_le_mul_of_nonneg_right ratio_factor_le_17_div_20 (by positivity)

/-- Initial step-loss bound $J(57) < \frac{1423}{102400}$
(Section 4, equation `\eqref{eq:first-J}`, L378–384). -/
theorem lossBoundJ_57_lt :
    lossBoundJ 57 < 1423 / 102400 := by
  rw [lossBoundJ_def]
  have hlog57 : lossLog 57 < 7 / 10 := by
    rw [lossLog_def]
    have harg : (1 + (((57 : ℕ) : ℝ) - 1) / 56) = 2 := by norm_num
    rw [harg]
    linarith [Real.log_two_lt_d9]
  have hF57 : 2 * ((57 : ℕ) : ℝ) ^ 2 * lossLog 57 + 5 < 2 * 57 ^ 2 * (7 / 10) + 5 := by
    linarith
  have hpow_le : (2 : ℝ) ^ (-((((57 : ℕ) : ℝ) - 2) / 3)) ≤ (4 / 5 : ℝ) * (2 : ℝ)⁻¹ ^ 18 := by
    have hsplit : (-((((57 : ℕ) : ℝ) - 2) / 3)) = -(1 / 3 : ℝ) + (-18 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num)]
    have h2_18 : (2 : ℝ) ^ (-18 : ℝ) = (2 : ℝ)⁻¹ ^ 18 := by norm_num
    rw [h2_18]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcube : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := by
      rw [← Real.rpow_ofNat, ← Real.rpow_mul (by norm_num)]
      have : -(1 / 3 : ℝ) * (3 : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      norm_num
    by_contra! hgt
    have : (4 / 5 : ℝ) ^ 3 < ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    linarith
  have hpow_pos : 0 < (2 : ℝ) ^ (-((((57 : ℕ) : ℝ) - 2) / 3)) := by positivity
  calc
    (2 * ((57 : ℕ) : ℝ) ^ 2 * lossLog 57 + 5) * (2 : ℝ) ^ (-((((57 : ℕ) : ℝ) - 2) / 3))
      < (2 * 57 ^ 2 * (7 / 10) + 5) * (2 : ℝ) ^ (-((((57 : ℕ) : ℝ) - 2) / 3)) :=
        mul_lt_mul_of_pos_right hF57 hpow_pos
    _ ≤ (2 * 57 ^ 2 * (7 / 10) + 5) * ((4 / 5 : ℝ) * (2 : ℝ)⁻¹ ^ 18) :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ = 1423 / 102400 := by norm_num

/-- Nonnegativity / positivity of $J(s)$ for $s \ge 1$. -/
theorem lossBoundJ_pos {s : ℕ} (hs : 1 ≤ s) :
    0 < lossBoundJ s := by
  rw [lossBoundJ_def]
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog : 0 ≤ lossLog s := by
    rw [lossLog_def]
    apply Real.log_nonneg
    linarith
  positivity

private theorem lossBoundJ_add_le (k : ℕ) :
    lossBoundJ (57 + k) ≤ (17 / 20 : ℝ) ^ k * lossBoundJ 57 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    have hstep : lossBoundJ (57 + k + 1) ≤ (17 / 20 : ℝ) * lossBoundJ (57 + k) :=
      lossBoundJ_succ_le (by omega)
    exact le_trans hstep (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- For all $s \ge 57$, $J(s) < 1$ (Section 4, L385). -/
theorem lossBoundJ_lt_one {s : ℕ} (hs : 57 ≤ s) :
    lossBoundJ s < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h1 := lossBoundJ_add_le k
  have h2 : (17 / 20 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 := lossBoundJ_57_lt
  have h4 : 0 < lossBoundJ 57 := lossBoundJ_pos (by decide)
  nlinarith

private theorem sum_geom_17_div_20_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (17 / 20 : ℝ) ^ k ≤ (20 / 3 : ℝ) * (1 - (17 / 20 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Total loss summability bound (`\eqref{eq:total-loss}`, L432–437): for any finite set
$S \subseteq [57, \infty)$, $\sum_{s \in S} J(s) < \frac{1423}{15360} < \frac{3}{32}$. -/
theorem sum_lossBoundJ_lt (S : Finset ℕ) (hS : ∀ s ∈ S, 57 ≤ s) :
    ∑ s ∈ S, lossBoundJ s < 1423 / 15360 ∧ ∑ s ∈ S, lossBoundJ s < 3 / 32 := by
  let N : ℕ := S.sup id + 1
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ 57 + k, add_right_injective 57⟩
  have hsub : S ⊆ (Finset.range N).map emb := by
    intro s hs
    rw [Finset.mem_map]
    have hs57 : 57 ≤ s := hS s hs
    have hle : s ≤ S.sup id := Finset.le_sup (f := id) hs
    refine ⟨s - 57, Finset.mem_range.mpr (by dsimp [N]; omega), ?_⟩
    change 57 + (s - 57) = s
    omega
  have hsum_le :
      ∑ s ∈ S, lossBoundJ s ≤ ∑ k ∈ Finset.range N, lossBoundJ (57 + k) := by
    calc
      ∑ s ∈ S, lossBoundJ s
        ≤ ∑ s ∈ (Finset.range N).map emb, lossBoundJ s := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro s hs _
          rcases Finset.mem_map.mp hs with ⟨k, _, rfl⟩
          exact (lossBoundJ_pos (show 1 ≤ 57 + k by omega)).le
      _ = ∑ k ∈ Finset.range N, lossBoundJ (57 + k) := by
          rw [Finset.sum_map]
          rfl
  have hgeom :
      ∑ k ∈ Finset.range N, lossBoundJ (57 + k) ≤ (20 / 3 : ℝ) * lossBoundJ 57 := by
    calc
      ∑ k ∈ Finset.range N, lossBoundJ (57 + k)
        ≤ ∑ k ∈ Finset.range N, (17 / 20 : ℝ) ^ k * lossBoundJ 57 :=
          Finset.sum_le_sum fun k _ ↦ lossBoundJ_add_le k
      _ = (∑ k ∈ Finset.range N, (17 / 20 : ℝ) ^ k) * lossBoundJ 57 := by
          rw [← Finset.sum_mul]
      _ ≤ (20 / 3 : ℝ) * lossBoundJ 57 := by
          apply mul_le_mul_of_nonneg_right _ (lossBoundJ_pos (by decide)).le
          have h1 := sum_geom_17_div_20_le N
          have h2 : 0 ≤ (17 / 20 : ℝ) ^ N := by positivity
          linarith
  have hfirst : ∑ s ∈ S, lossBoundJ s < 1423 / 15360 := by
    calc
      ∑ s ∈ S, lossBoundJ s ≤ (20 / 3 : ℝ) * lossBoundJ 57 := le_trans hsum_le hgeom
      _ < (20 / 3 : ℝ) * (1423 / 102400) :=
          mul_lt_mul_of_pos_left lossBoundJ_57_lt (by norm_num)
      _ = 1423 / 15360 := by norm_num
  refine ⟨hfirst, lt_trans hfirst (by norm_num)⟩

/-- Elementary finite product inequality $\prod_{i \in S} (1 - x_i) \ge 1 - \sum_{i \in S} x_i$
for $x_i \in [0, 1]$ (Section 4, L438–439). -/
theorem one_sub_sum_le_prod_one_sub {α : Type*} (S : Finset α) {x : α → ℝ}
    (hx₀ : ∀ i ∈ S, 0 ≤ x i) (hx₁ : ∀ i ∈ S, x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha₀ : 0 ≤ x a := hx₀ a (Finset.mem_insert_self a S)
    have ha₁ : x a ≤ 1 := hx₁ a (Finset.mem_insert_self a S)
    have hS₀ : ∀ i ∈ S, 0 ≤ x i := fun i hi ↦ hx₀ i (Finset.mem_insert_of_mem hi)
    have hS₁ : ∀ i ∈ S, x i ≤ 1 := fun i hi ↦ hx₁ i (Finset.mem_insert_of_mem hi)
    have hih := ih hS₀ hS₁
    have h1a : 0 ≤ 1 - x a := by linarith
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, x i := Finset.sum_nonneg hS₀
    have hmul : (1 - x a) * (1 - ∑ i ∈ S, x i) ≤ (1 - x a) * ∏ i ∈ S, (1 - x i) :=
      mul_le_mul_of_nonneg_left hih h1a
    have hexpand : 1 - (x a + ∑ i ∈ S, x i) ≤ (1 - x a) * (1 - ∑ i ∈ S, x i) := by
      have : 0 ≤ x a * ∑ i ∈ S, x i := mul_nonneg ha₀ hsum_nonneg
      linarith
    exact le_trans hexpand hmul

/-- Cumulative normalized-size retention bound (`\eqref{eq:total-loss}`–L444): for any finite set
$S \subseteq [57, \infty)$ of distinct step targets and step losses $0 \le \lambda_s \le J(s)$,
$62 \prod_{s \in S} (1 - \lambda_s) > 56$. -/
theorem sixty_two_mul_prod_gt_56 (S : Finset ℕ) (hS : ∀ s ∈ S, 57 ≤ s)
    (lam : ℕ → ℝ) (hlam₀ : ∀ s ∈ S, 0 ≤ lam s) (hlamJ : ∀ s ∈ S, lam s ≤ lossBoundJ s) :
    (56 : ℝ) < 62 * ∏ s ∈ S, (1 - lam s) := by
  have hlam₁ : ∀ s ∈ S, lam s ≤ 1 := fun s hs ↦
    le_trans (hlamJ s hs) (lossBoundJ_lt_one (hS s hs)).le
  have hprod : 1 - ∑ s ∈ S, lam s ≤ ∏ s ∈ S, (1 - lam s) :=
    one_sub_sum_le_prod_one_sub S hlam₀ hlam₁
  have hsum_le : ∑ s ∈ S, lam s ≤ ∑ s ∈ S, lossBoundJ s :=
    Finset.sum_le_sum hlamJ
  have hsum_lt : ∑ s ∈ S, lossBoundJ s < 3 / 32 :=
    (sum_lossBoundJ_lt S hS).2
  linarith

/-! ### 5. Step-Preservation Algebraic Estimates -/

/-- Spine common-neighborhood factor estimate (`\eqref{eq:spine}`, L391–399): for $r \ge 16$,
$n_1 \ge 56 b r^3$, and $p \ge (1 - 2/r^2)/b$,
$(p - ((r - k) - 1)/n_1)_+^{r - k} \ge b^{-(r - k)} (1 - 3/r)$. -/
theorem spine_factor_ge {b n₁ p : ℝ} {r k : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r)
    (hn₁ : 56 * b * (r : ℝ) ^ 3 ≤ n₁)
    (hp : (1 - 2 / (r : ℝ) ^ 2) / b ≤ p) :
    b ^ (-((r - k : ℕ) : ℝ)) * (1 - 3 / (r : ℝ)) ≤
      posPart (p - (((r - k : ℕ) : ℝ) - 1) / n₁) ^ (r - k) := by
  have hb₀ : 0 < b := by linarith
  have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hn₁_pos : 0 < n₁ := by
    have : 0 < 56 * b * (r : ℝ) ^ 3 := by positivity
    linarith
  set x : ℝ := 2 / (r : ℝ) ^ 2 + b * (r : ℝ) / n₁
  have hx₀ : 0 ≤ x := by positivity
  have hbr_le : b * (r : ℝ) ^ 2 / n₁ ≤ 1 / (56 * (r : ℝ)) := by
    rw [div_le_div_iff₀ hn₁_pos (by positivity)]
    calc
      b * (r : ℝ) ^ 2 * (56 * (r : ℝ)) = 56 * b * (r : ℝ) ^ 3 := by ring
      _ ≤ 1 * n₁ := by linarith
  have hbr_le_inv : b * (r : ℝ) / n₁ ≤ 1 / (56 * (r : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hn₁_pos (by positivity)]
    calc
      b * (r : ℝ) * (56 * (r : ℝ) ^ 2) = 56 * b * (r : ℝ) ^ 3 := by ring
      _ ≤ 1 * n₁ := by linarith
  have hx₁ : x ≤ 1 := by
    have h1 : 2 / (r : ℝ) ^ 2 ≤ 2 / 16 ^ 2 := by gcongr
    have h2 : b * (r : ℝ) / n₁ ≤ 1 / (56 * 16 ^ 2) := by
      have : (56 * (16 : ℝ) ^ 2) ≤ 56 * (r : ℝ) ^ 2 := by gcongr
      exact le_trans hbr_le_inv (one_div_le_one_div_of_le (by positivity) this)
    dsimp [x]
    linarith
  have hrk_le : ((r - k : ℕ) : ℝ) ≤ (r : ℝ) := by
    have : r - k ≤ r := Nat.sub_le r k
    exact_mod_cast this
  have hbase_le : (1 - x) / b ≤ posPart (p - (((r - k : ℕ) : ℝ) - 1) / n₁) := by
    have hsub : ((r - k : ℕ) : ℝ) - 1 ≤ (r : ℝ) := by linarith
    have hdiv : (((r - k : ℕ) : ℝ) - 1) / n₁ ≤ (r : ℝ) / n₁ :=
      div_le_div_of_nonneg_right hsub hn₁_pos.le
    have hstep : (1 - x) / b ≤ p - (((r - k : ℕ) : ℝ) - 1) / n₁ := by
      have hrew : (1 - x) / b = (1 - 2 / (r : ℝ) ^ 2) / b - (r : ℝ) / n₁ := by
        dsimp [x]
        field_simp
        ring
      linarith
    exact le_trans hstep (le_posPart _)
  have hbase_nonneg : 0 ≤ (1 - x) / b := div_nonneg (by linarith) hb₀.le
  have hpow_le :
      ((1 - x) / b) ^ (r - k) ≤ posPart (p - (((r - k : ℕ) : ℝ) - 1) / n₁) ^ (r - k) :=
    pow_le_pow_left₀ hbase_nonneg hbase_le (r - k)
  have hbern : 1 - 3 / (r : ℝ) ≤ (1 - x) ^ (r - k) := by
    have h1 := one_sub_mul_le_one_sub_pow hx₁ (r - k)
    have h2 : ((r - k : ℕ) : ℝ) * x ≤ (r : ℝ) * x :=
      mul_le_mul_of_nonneg_right hrk_le hx₀
    have h3 : (r : ℝ) * x = 2 / (r : ℝ) + b * (r : ℝ) ^ 2 / n₁ := by
      dsimp [x]
      field_simp
    have h4 : b * (r : ℝ) ^ 2 / n₁ ≤ 1 / (r : ℝ) := by
      have : (r : ℝ) ≤ 56 * (r : ℝ) := by linarith
      exact le_trans hbr_le (one_div_le_one_div_of_le hr_pos this)
    have h21 : 2 / (r : ℝ) + 1 / (r : ℝ) = 3 / (r : ℝ) := by ring
    linarith
  have hb_inv : b ^ (-((r - k : ℕ) : ℝ)) = (b ^ (r - k))⁻¹ := by
    rw [Real.rpow_neg hb₀.le, Real.rpow_natCast]
  calc
    b ^ (-((r - k : ℕ) : ℝ)) * (1 - 3 / (r : ℝ))
      ≤ (b ^ (r - k))⁻¹ * (1 - x) ^ (r - k) := by
        rw [hb_inv]
        exact mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = ((1 - x) / b) ^ (r - k) := by
        rw [div_pow, inv_mul_eq_div]
    _ ≤ posPart (p - (((r - k : ℕ) : ℝ) - 1) / n₁) ^ (r - k) := hpow_le

/-- Inherited degree estimate (`\eqref{eq:inherited-degree}`, L401–412): if a vertex has degree
$d \ge (1 - 1/s^2) n_1 / b$ into $V_1$ and at most $a \le r$ vertices are deleted from $V_1$,
then its residual degree $d - a$ satisfies $d - a \ge \frac{1 - 2/s^2}{b} (n_1 - a)$. -/
theorem inherited_degree_ge {b n₁ d : ℝ} {r s a : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r) (har : a ≤ r)
    (hn₁ : 56 * b * (r : ℝ) ^ 3 ≤ n₁)
    (hd : (1 - 1 / (s : ℝ) ^ 2) * n₁ / b ≤ d) :
    (1 - 2 / (s : ℝ) ^ 2) / b * (n₁ - (a : ℝ)) ≤ d - (a : ℝ) := by
  have hb₀ : 0 < b := by linarith
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsr_real : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  have har_real : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast har
  have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hbs2_pos : 0 < b * (s : ℝ) ^ 2 := by positivity
  have hn₁_ge : 56 * b * (r : ℝ) * (s : ℝ) ^ 2 ≤ n₁ := by
    have : (s : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith
    have : 56 * b * (r : ℝ) * (s : ℝ) ^ 2 ≤ 56 * b * (r : ℝ) ^ 3 := by
      calc
        56 * b * (r : ℝ) * (s : ℝ) ^ 2 ≤ 56 * b * (r : ℝ) * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left ‹(s : ℝ) ^ 2 ≤ (r : ℝ) ^ 2› (by positivity)
        _ = 56 * b * (r : ℝ) ^ 3 := by ring
    linarith
  have hdiv_ge : 56 * (r : ℝ) ≤ n₁ / (b * (s : ℝ) ^ 2) := by
    rw [le_div_iff₀ hbs2_pos]
    linarith
  have hrem_le : (a : ℝ) - (1 - 2 / (s : ℝ) ^ 2) * (a : ℝ) / b ≤ 2 * (r : ℝ) := by
    have h1 : (a : ℝ) - (1 - 2 / (s : ℝ) ^ 2) * (a : ℝ) / b =
        (a : ℝ) * (1 - 1 / b) + 2 * (a : ℝ) / (b * (s : ℝ) ^ 2) := by
      field_simp
      ring
    have h2 : (a : ℝ) * (1 - 1 / b) ≤ (r : ℝ) := by
      have : 1 - 1 / b ≤ 1 := by
        have : 0 ≤ 1 / b := by positivity
        linarith
      nlinarith [ show (0 : ℝ) ≤ (a : ℝ) by positivity ]
    have h3 : 2 * (a : ℝ) / (b * (s : ℝ) ^ 2) ≤ (r : ℝ) := by
      rw [div_le_iff₀ hbs2_pos]
      have : (2 : ℝ) ≤ b * (s : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hdiff :
      (1 - 2 / (s : ℝ) ^ 2) / b * (n₁ - (a : ℝ)) =
        (1 - 1 / (s : ℝ) ^ 2) * n₁ / b - n₁ / (b * (s : ℝ) ^ 2) -
          (1 - 2 / (s : ℝ) ^ 2) * (a : ℝ) / b := by
    field_simp
    ring
  linarith

/-- One-step normalized size retention (`\eqref{eq:one-loss}`, L415–425): if
$\alpha' \ge \beta (1 - \theta) (1 - 3/r)$ and $\beta' \ge \alpha (1 - r/n_1)$, then
$\min\{\alpha', \beta'\} \ge \min\{\alpha, \beta\} (1 - (\theta + 4/r))$. -/
theorem one_step_loss_ge {b α β α' β' n₁ θ : ℝ} {r : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hn₁ : 56 * b * (r : ℝ) ^ 3 ≤ n₁)
    (hα' : β * (1 - θ) * (1 - 3 / (r : ℝ)) ≤ α')
    (hβ' : α * (1 - (r : ℝ) / n₁) ≤ β') :
    min α β * (1 - (θ + 4 / (r : ℝ))) ≤ min α' β' := by
  have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hn₁_pos : 0 < n₁ := by
    have : 0 < 56 * b * (r : ℝ) ^ 3 := by positivity
    linarith
  have h13_nonneg : 0 ≤ 1 - 3 / (r : ℝ) := by
    have : 3 / (r : ℝ) ≤ 3 / 16 := by gcongr
    linarith
  have h1θ_nonneg : 0 ≤ 1 - θ := by linarith
  have hα_step : min α β * (1 - (θ + 4 / (r : ℝ))) ≤ α' := by
    have hfactor : 1 - (θ + 4 / (r : ℝ)) ≤ (1 - θ) * (1 - 3 / (r : ℝ)) := by
      have hθ3 : 0 ≤ θ * (3 / (r : ℝ)) := by positivity
      have h1r : 0 ≤ 1 / (r : ℝ) := by positivity
      have hexp : (1 - θ) * (1 - 3 / (r : ℝ)) =
          1 - θ - 3 / (r : ℝ) + θ * (3 / (r : ℝ)) := by ring
      have h4r : 4 / (r : ℝ) = 3 / (r : ℝ) + 1 / (r : ℝ) := by ring
      linarith
    calc
      min α β * (1 - (θ + 4 / (r : ℝ)))
        ≤ min α β * ((1 - θ) * (1 - 3 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hfactor (le_min hα hβ)
      _ ≤ β * ((1 - θ) * (1 - 3 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (min_le_right α β) (by positivity)
      _ = β * (1 - θ) * (1 - 3 / (r : ℝ)) := by ring
      _ ≤ α' := hα'
  have hβ_step : min α β * (1 - (θ + 4 / (r : ℝ))) ≤ β' := by
    have hr_n1 : (r : ℝ) / n₁ ≤ 4 / (r : ℝ) := by
      rw [div_le_div_iff₀ hn₁_pos hr_pos]
      have : (r : ℝ) * (r : ℝ) ≤ 4 * (56 * b * (r : ℝ) ^ 3) := by
        have : 1 ≤ 4 * 56 * b * (r : ℝ) := by nlinarith
        nlinarith
      linarith
    have hfactor : 1 - (θ + 4 / (r : ℝ)) ≤ 1 - (r : ℝ) / n₁ := by linarith
    have h1rn_nonneg : 0 ≤ 1 - (r : ℝ) / n₁ := by
      have : 4 / (r : ℝ) ≤ 4 / 16 := by gcongr
      linarith
    calc
      min α β * (1 - (θ + 4 / (r : ℝ)))
        ≤ min α β * (1 - (r : ℝ) / n₁) :=
          mul_le_mul_of_nonneg_left hfactor (le_min hα hβ)
      _ ≤ α * (1 - (r : ℝ) / n₁) :=
          mul_le_mul_of_nonneg_right (min_le_left α β) h1rn_nonneg
      _ ≤ β' := hβ'
  exact le_min hα_step hβ_step

/-- Variant of `one_step_loss_ge` starting directly from $\beta' \ge \alpha (1 - (r - k)/n_1)$
(Section 4, L418–425). -/
theorem one_step_loss_ge_of_sub {b α β α' β' n₁ θ : ℝ} {r k : ℕ}
    (hb : 2 ≤ b) (hr : 16 ≤ r) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hn₁ : 56 * b * (r : ℝ) ^ 3 ≤ n₁)
    (hα' : β * (1 - θ) * (1 - 3 / (r : ℝ)) ≤ α')
    (hβ' : α * (1 - ((r - k : ℕ) : ℝ) / n₁) ≤ β') :
    min α β * (1 - (θ + 4 / (r : ℝ))) ≤ min α' β' := by
  have hn₁_pos : 0 < n₁ := by
    have : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : 0 < 56 * b * (r : ℝ) ^ 3 := by positivity
    linarith
  have hrk : ((r - k : ℕ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.sub_le r k
  have hβ'_r : α * (1 - (r : ℝ) / n₁) ≤ β' := by
    have : 1 - (r : ℝ) / n₁ ≤ 1 - ((r - k : ℕ) : ℝ) / n₁ := by
      have := div_le_div_of_nonneg_right hrk hn₁_pos.le
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left this hα) hβ'
  exact one_step_loss_ge hb hr hθ₀ hθ₁ hα hβ hn₁ hα' hβ'_r

end Papers.arxiv_2609_40288
