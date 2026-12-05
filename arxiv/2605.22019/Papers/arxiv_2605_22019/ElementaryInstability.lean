module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Stability Analysis of
   Pantograph Delay Differential Equations", arXiv:2605.22019, https://arxiv.org/abs/2605.22019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22019.PantographEquation

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Elementary Exponential-Comparison Instability Criteria for the Pantograph Equation

Formalization of the power-series exponential-comparison instability criteria for the scalar
pantograph delay differential equation $\dot{x}(t) = a x(t) + b x(qt)$ ($0 < q < 1$) and the
corresponding validation cases with diverging monotone trajectories.

## Main declarations

- **Positive-coefficients instability**: `Pantograph.pow_lt_pantographProd_of_pos_pos`,
  `Pantograph.pow_le_pantographProd_of_pos_pos`, `Pantograph.exp_lt_pantographSeries_of_pos_pos`,
  `Pantograph.exp_le_pantographSeries_of_pos_pos`,
  `Pantograph.tendsto_pantographSeries_atTop_of_pos_pos`,
  `Pantograph.pantograph_unstable_of_pos_pos`.
- **Negative-delay-dominated-by-drift instability**:
  `Pantograph.add_pow_lt_pantographProd_of_neg`, `Pantograph.add_pow_le_pantographProd_of_neg`,
  `Pantograph.exp_lt_pantographSeries_of_add_pos_of_neg`,
  `Pantograph.exp_le_pantographSeries_of_add_pos_of_neg`,
  `Pantograph.tendsto_pantographSeries_atTop_of_add_pos_of_neg`,
  `Pantograph.pantograph_unstable_of_add_pos_of_neg`.
- **Monotonicity and divergence for $a > 0$, $a + b > 0$, and numerical witnesses**:
  `Pantograph.pantographProd_pos_of_pos_of_add_pos`,
  `Pantograph.strictMonoOn_pantographSeries_of_pos_of_add_pos`,
  `Pantograph.strictMonoOn_of_isPantographSol_of_pos`,
  `Pantograph.strictAntiOn_of_isPantographSol_of_neg`,
  `Pantograph.tendsto_atTop_of_isPantographSol_of_pos`,
  `Pantograph.tendsto_atBot_of_isPantographSol_of_neg`,
  `Pantograph.unstable_fig1_witness`, `Pantograph.fig1_sol_strictMonoOn_and_tendsto`,
  `Pantograph.unstable_fig2_witness`, `Pantograph.fig2_sol_strictAntiOn_and_tendsto`.

## Source correspondence

- `main.tex` (`arXiv:2605.22019`):
  - Section 2.2, `\label{thm1}` (lines 107–123):
    `Pantograph.pow_lt_pantographProd_of_pos_pos`,
    `Pantograph.pow_le_pantographProd_of_pos_pos`,
    `Pantograph.exp_lt_pantographSeries_of_pos_pos`,
    `Pantograph.exp_le_pantographSeries_of_pos_pos`,
    `Pantograph.tendsto_pantographSeries_atTop_of_pos_pos`,
    `Pantograph.pantograph_unstable_of_pos_pos`.
  - Section 2.2, `\label{thm2}` (lines 125–138):
    `Pantograph.add_pow_lt_pantographProd_of_neg`,
    `Pantograph.add_pow_le_pantographProd_of_neg`,
    `Pantograph.exp_lt_pantographSeries_of_add_pos_of_neg`,
    `Pantograph.exp_le_pantographSeries_of_add_pos_of_neg`,
    `Pantograph.tendsto_pantographSeries_atTop_of_add_pos_of_neg`,
    `Pantograph.pantograph_unstable_of_add_pos_of_neg`.
  - Section 2.5.1, `\label{f02}` (lines 255–276):
    `Pantograph.strictMonoOn_of_isPantographSol_of_pos`,
    `Pantograph.strictAntiOn_of_isPantographSol_of_neg`,
    `Pantograph.tendsto_atTop_of_isPantographSol_of_pos`,
    `Pantograph.tendsto_atBot_of_isPantographSol_of_neg`,
    `Pantograph.unstable_fig1_witness`, `Pantograph.fig1_sol_strictMonoOn_and_tendsto`,
    `Pantograph.unstable_fig2_witness`, `Pantograph.fig2_sol_strictAntiOn_and_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Pantograph

private lemma abs_le_one_of_pos_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : |q| ≤ 1 :=
  abs_le.mpr ⟨by linarith, hq1.le⟩

private lemma exp_le_pantographSeries_of_prod_bounds {a b q r t : ℝ} (hq : |q| ≤ 1)
    (ht : 0 ≤ t) (hle : ∀ n : ℕ, r ^ n ≤ pantographProd a b q n) :
    Real.exp (r * t) ≤ pantographSeries a b q t := by
  have hexp : HasSum (fun n : ℕ ↦ (r * t) ^ n / (n.factorial : ℝ)) (Real.exp (r * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (r * t)
  have hpan :
      HasSum (fun n : ℕ ↦ pantographCoeff a b q n * t ^ n) (pantographSeries a b q t) := by
    rw [pantographSeries_apply]
    exact (summable_pantographSeries hq t).hasSum
  refine hasSum_le (fun n ↦ ?_) hexp hpan
  rw [mul_pow, pantographCoeff_def, div_mul_eq_mul_div]
  gcongr
  exact hle n

private lemma exp_lt_pantographSeries_of_prod_bounds {a b q r t : ℝ} (hq : |q| ≤ 1)
    (ht : 0 < t) (hle : ∀ n : ℕ, r ^ n ≤ pantographProd a b q n)
    {k : ℕ} (hlt : r ^ k < pantographProd a b q k) :
    Real.exp (r * t) < pantographSeries a b q t := by
  have hexp : HasSum (fun n : ℕ ↦ (r * t) ^ n / (n.factorial : ℝ)) (Real.exp (r * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (r * t)
  have hpan :
      HasSum (fun n : ℕ ↦ pantographCoeff a b q n * t ^ n) (pantographSeries a b q t) := by
    rw [pantographSeries_apply]
    exact (summable_pantographSeries hq t).hasSum
  refine hasSum_lt (i := k) (fun n ↦ ?_) ?_ hexp hpan
  · rw [mul_pow, pantographCoeff_def, div_mul_eq_mul_div]
    gcongr
    exact hle n
  · rw [mul_pow, pantographCoeff_def, div_mul_eq_mul_div]
    gcongr

private lemma tendsto_pantographSeries_atTop_of_exp_lower {a b q r : ℝ} (hr : 0 < r)
    (hbound : ∀ t ≥ 0, Real.exp (r * t) ≤ pantographSeries a b q t) :
    Tendsto (pantographSeries a b q) atTop atTop := by
  have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (r * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbound t ht

/-! ### 1. Positive Coefficients (`a > 0`, `b > 0`) -/

section PositiveCoefficients

/-- When $a > 0$, $b > 0$, and $q > 0$, the pantograph product strictly exceeds $a^n$ for every
$n \ge 1$. -/
theorem pow_lt_pantographProd_of_pos_pos {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) {n : ℕ} (hn : 1 ≤ n) : a ^ n < pantographProd a b q n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [pow_one, pantographProd_succ, pantographProd_zero, one_mul, pow_zero, mul_one]
    linarith
  | succ n _ ih =>
    rw [pow_succ, pantographProd_succ]
    have hfac : a < a + b * q ^ n := by
      have hpos : 0 < b * q ^ n := mul_pos hb (pow_pos hq0 n)
      linarith
    exact (mul_lt_mul_of_pos_right ih ha).trans_le
      (mul_le_mul_of_nonneg_left hfac.le ((pow_pos ha n).trans ih).le)

/-- When $a > 0$, $b > 0$, and $q > 0$, the pantograph product is at least $a^n$ for every
$n \in \mathbb{N}$. -/
theorem pow_le_pantographProd_of_pos_pos {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) (n : ℕ) : a ^ n ≤ pantographProd a b q n := by
  cases n with
  | zero => simp
  | succ k => exact (pow_lt_pantographProd_of_pos_pos ha hb hq0 (Nat.succ_pos k)).le

/-- When $a > 0$, $b > 0$, and $0 < q < 1$, the fundamental series strictly exceeds $e^{at}$ for
every $t > 0$. -/
theorem exp_lt_pantographSeries_of_pos_pos {a b q t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    Real.exp (a * t) < pantographSeries a b q t :=
  exp_lt_pantographSeries_of_prod_bounds (abs_le_one_of_pos_lt_one hq0 hq1) ht
    (pow_le_pantographProd_of_pos_pos ha hb hq0)
    (pow_lt_pantographProd_of_pos_pos ha hb hq0 le_rfl)

/-- When $a > 0$, $b > 0$, and $0 < q < 1$, the fundamental series is at least $e^{at}$ for every
$t \ge 0$. -/
theorem exp_le_pantographSeries_of_pos_pos {a b q t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) :
    Real.exp (a * t) ≤ pantographSeries a b q t :=
  exp_le_pantographSeries_of_prod_bounds (abs_le_one_of_pos_lt_one hq0 hq1) ht
    (pow_le_pantographProd_of_pos_pos ha hb hq0)

/-- When $a > 0$, $b > 0$, and $0 < q < 1$, the fundamental series `pantographSeries a b q`
diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_pantographSeries_atTop_of_pos_pos {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) (hq1 : q < 1) : Tendsto (pantographSeries a b q) atTop atTop :=
  tendsto_pantographSeries_atTop_of_exp_lower ha fun t ht ↦
    exp_le_pantographSeries_of_pos_pos ha hb hq0 hq1 (t := t) ht

/-- If $a > 0$ and $b > 0$, then the scalar pantograph equation is unstable for every
$q \in (0, 1)$. -/
theorem pantograph_unstable_of_pos_pos {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq0 : 0 < q) (hq1 : q < 1) : IsUnstable a b q :=
  isUnstable_of_tendsto_atTop hq0.le hq1.le
    (tendsto_pantographSeries_atTop_of_pos_pos ha hb hq0 hq1)

end PositiveCoefficients

/-! ### 2. Drift Dominating Negative Delay (`a > -b > 0`) -/

section AddPosOfNeg

/-- When $a > -b > 0$ and $0 < q < 1$, the pantograph product strictly exceeds $(a + b)^n$ for
every $n \ge 2$. -/
theorem add_pow_lt_pantographProd_of_neg {a b q : ℝ} (hb : 0 < -b) (hab : -b < a)
    (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 2 ≤ n) :
    (a + b) ^ n < pantographProd a b q n := by
  have hb_neg : b < 0 := neg_pos.mp hb
  have hab_pos : 0 < a + b := by linarith
  have hfac_le : ∀ j : ℕ, a + b ≤ a + b * q ^ j := fun j ↦ by
    have hqpow : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hbmul : b ≤ b * q ^ j := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hqpow hb_neg.le
    linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have hb_lt : b < b * q := by
      simpa only [mul_one] using mul_lt_mul_of_neg_left hq1 hb_neg
    simp only [pow_two, pantographProd_succ, pantographProd_zero, one_mul, pow_zero, mul_one,
      pow_one]
    exact mul_lt_mul_of_pos_left (by linarith) hab_pos
  | succ n _ ih =>
    rw [pow_succ, pantographProd_succ]
    exact (mul_lt_mul_of_pos_right ih hab_pos).trans_le
      (mul_le_mul_of_nonneg_left (hfac_le n) ((pow_pos hab_pos n).trans ih).le)

/-- When $a > -b > 0$ and $0 < q < 1$, the pantograph product is at least $(a + b)^n$ for every
$n \in \mathbb{N}$. -/
theorem add_pow_le_pantographProd_of_neg {a b q : ℝ} (hb : 0 < -b) (hab : -b < a)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : (a + b) ^ n ≤ pantographProd a b q n := by
  have hb_neg : b < 0 := neg_pos.mp hb
  have hab_pos : 0 < a + b := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pantographProd_succ]
    have hqpow : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hbmul : b ≤ b * q ^ n := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hqpow hb_neg.le
    exact mul_le_mul ih (by linarith) hab_pos.le ((pow_nonneg hab_pos.le n).trans ih)

/-- When $a > -b > 0$ and $0 < q < 1$, the fundamental series strictly exceeds $e^{(a+b)t}$ for
every $t > 0$. -/
theorem exp_lt_pantographSeries_of_add_pos_of_neg {a b q t : ℝ} (hb : 0 < -b) (hab : -b < a)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    Real.exp ((a + b) * t) < pantographSeries a b q t :=
  exp_lt_pantographSeries_of_prod_bounds (abs_le_one_of_pos_lt_one hq0 hq1) ht
    (add_pow_le_pantographProd_of_neg hb hab hq0 hq1)
    (add_pow_lt_pantographProd_of_neg hb hab hq0 hq1 le_rfl)

/-- When $a > -b > 0$ and $0 < q < 1$, the fundamental series is at least $e^{(a+b)t}$ for every
$t \ge 0$. -/
theorem exp_le_pantographSeries_of_add_pos_of_neg {a b q t : ℝ} (hb : 0 < -b) (hab : -b < a)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) :
    Real.exp ((a + b) * t) ≤ pantographSeries a b q t :=
  exp_le_pantographSeries_of_prod_bounds (abs_le_one_of_pos_lt_one hq0 hq1) ht
    (add_pow_le_pantographProd_of_neg hb hab hq0 hq1)

/-- When $a > -b > 0$ and $0 < q < 1$, the fundamental series `pantographSeries a b q` diverges
to $+\infty$ as $t \to \infty$. -/
theorem tendsto_pantographSeries_atTop_of_add_pos_of_neg {a b q : ℝ} (hb : 0 < -b)
    (hab : -b < a) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (pantographSeries a b q) atTop atTop :=
  tendsto_pantographSeries_atTop_of_exp_lower (by linarith) fun t ht ↦
    exp_le_pantographSeries_of_add_pos_of_neg hb hab hq0 hq1 (t := t) ht

/-- If $a > -b > 0$, then the scalar pantograph equation is unstable for every $q \in (0, 1)$. -/
theorem pantograph_unstable_of_add_pos_of_neg {a b q : ℝ} (hb : 0 < -b) (hab : -b < a)
    (hq0 : 0 < q) (hq1 : q < 1) : IsUnstable a b q :=
  isUnstable_of_tendsto_atTop hq0.le hq1.le
    (tendsto_pantographSeries_atTop_of_add_pos_of_neg hb hab hq0 hq1)

end AddPosOfNeg

/-! ### 3. Monotone Divergence for `a > 0`, `a + b > 0` and Validation Witnesses -/

section ValidationWitnesses

private lemma min_le_pantograph_factor {a b q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : ℕ) :
    min a (a + b) ≤ a + b * q ^ j := by
  rcases le_or_gt 0 b with hb | hb
  · have hmul : 0 ≤ b * q ^ j := mul_nonneg hb (pow_nonneg hq0 j)
    exact (min_le_left a (a + b)).trans (by linarith)
  · have hqpow : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
    have hbmul : b ≤ b * q ^ j := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hqpow hb.le
    exact (min_le_right a (a + b)).trans (by linarith)

private lemma min_pow_le_pantographProd {a b q : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (min a (a + b)) ^ n ≤ pantographProd a b q n := by
  have hmin : 0 < min a (a + b) := lt_min ha hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pantographProd_succ]
    exact mul_le_mul ih (min_le_pantograph_factor hq0 hq1 n) hmin.le
      ((pow_nonneg hmin.le n).trans ih)

/-- When $a > 0$, $a + b > 0$, and $0 \le q \le 1$, every pantograph product
`pantographProd a b q n` is strictly positive. -/
theorem pantographProd_pos_of_pos_of_add_pos {a b q : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) : 0 < pantographProd a b q n :=
  lt_of_lt_of_le (pow_pos (lt_min ha hab) n)
    (min_pow_le_pantographProd ha hab hq0 hq1 n)

/-- When $a > 0$, $a + b > 0$, and $0 \le q \le 1$, `pantographSeries a b q` is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_pantographSeries_of_pos_of_add_pos {a b q : ℝ} (ha : 0 < a)
    (hab : 0 < a + b) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    StrictMonoOn (pantographSeries a b q) (Set.Ici 0) := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  intro s hs t ht hst
  rw [pantographSeries_apply, pantographSeries_apply]
  have hs_sum : HasSum (fun n : ℕ ↦ pantographCoeff a b q n * s ^ n)
      (∑' n : ℕ, pantographCoeff a b q n * s ^ n) := (summable_pantographSeries hq_abs s).hasSum
  have ht_sum : HasSum (fun n : ℕ ↦ pantographCoeff a b q n * t ^ n)
      (∑' n : ℕ, pantographCoeff a b q n * t ^ n) := (summable_pantographSeries hq_abs t).hasSum
  have hc_pos : ∀ n : ℕ, 0 < pantographCoeff a b q n := fun n ↦ by
    rw [pantographCoeff_def]
    exact div_pos (pantographProd_pos_of_pos_of_add_pos ha hab hq0 hq1 n)
      (Nat.cast_pos.mpr (Nat.factorial_pos n))
  refine hasSum_lt (fun n ↦ ?_) (i := 1) ?_ hs_sum ht_sum
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst.le n) (hc_pos n).le
  · simpa only [pow_one] using mul_lt_mul_of_pos_left hst (hc_pos 1)

/-- For $a > 0$, $a + b > 0$, and $0 \le q \le 1$, any solution of the scalar pantograph
equation on $[0, \infty)$ with $x(0) > 0$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_of_isPantographSol_of_pos {a b q : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {x : ℝ → ℝ} (hx : IsPantographSol a b q x) (hx0 : 0 < x 0) :
    StrictMonoOn x (Set.Ici 0) := by
  intro s hs t ht hst
  rw [eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx s hs,
    eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx t ht]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_pantographSeries_of_pos_of_add_pos ha hab hq0 hq1 hs ht hst) hx0

/-- For $a > 0$, $a + b > 0$, and $0 \le q \le 1$, any solution of the scalar pantograph
equation on $[0, \infty)$ with $x(0) < 0$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_of_isPantographSol_of_neg {a b q : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {x : ℝ → ℝ} (hx : IsPantographSol a b q x) (hx0 : x 0 < 0) :
    StrictAntiOn x (Set.Ici 0) := by
  intro s hs t ht hst
  rw [eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx s hs,
    eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx t ht]
  exact mul_lt_mul_of_neg_left
    (strictMonoOn_pantographSeries_of_pos_of_add_pos ha hab hq0 hq1 hs ht hst) hx0

private lemma tendsto_pantographSeries_atTop_of_pos_of_add_pos {a b q : ℝ} (ha : 0 < a)
    (hab : 0 < a + b) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (pantographSeries a b q) atTop atTop := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  refine tendsto_pantographSeries_atTop_of_exp_lower (lt_min ha hab) fun t ht ↦ ?_
  exact exp_le_pantographSeries_of_prod_bounds hq_abs ht
    (min_pow_le_pantographProd ha hab hq0 hq1)

/-- For $a > 0$, $a + b > 0$, and $0 \le q \le 1$, any solution of the scalar pantograph
equation on $[0, \infty)$ with $x(0) > 0$ diverges to $+\infty$ as $t \to \infty$. -/
theorem tendsto_atTop_of_isPantographSol_of_pos {a b q : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {x : ℝ → ℝ} (hx : IsPantographSol a b q x) (hx0 : 0 < x 0) :
    Tendsto x atTop atTop := by
  have hev : (fun t ↦ x 0 * pantographSeries a b q t) =ᶠ[atTop] x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx t ht).symm
  exact ((tendsto_pantographSeries_atTop_of_pos_of_add_pos ha hab hq0 hq1).const_mul_atTop
    hx0).congr' hev

/-- For $a > 0$, $a + b > 0$, and $0 \le q \le 1$, any solution of the scalar pantograph
equation on $[0, \infty)$ with $x(0) < 0$ diverges to $-\infty$ as $t \to \infty$. -/
theorem tendsto_atBot_of_isPantographSol_of_neg {a b q : ℝ} (ha : 0 < a) (hab : 0 < a + b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {x : ℝ → ℝ} (hx : IsPantographSol a b q x) (hx0 : x 0 < 0) :
    Tendsto x atTop atBot := by
  have hev : (fun t ↦ x 0 * pantographSeries a b q t) =ᶠ[atTop] x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eqOn_pantographSeries_of_isPantographSol hq0 hq1 hx t ht).symm
  exact ((tendsto_pantographSeries_atTop_of_pos_of_add_pos ha hab hq0 hq1).const_mul_atTop_of_neg
    hx0).congr' hev

/-- Instability witness for the first numerical validation case ($a = 5/2$, $b = 1$, $q = 1/5$). -/
theorem unstable_fig1_witness : IsUnstable (5 / 2) 1 (1 / 5) :=
  pantograph_unstable_of_pos_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Trajectory monotonicity and divergence to $+\infty$ for the first numerical validation case
($a = 5/2$, $b = 1$, $q = 1/5$, $x(0) = 1$). -/
theorem fig1_sol_strictMonoOn_and_tendsto {x : ℝ → ℝ}
    (hx : IsPantographSol (5 / 2) 1 (1 / 5) x) (hx0 : x 0 = 1) :
    StrictMonoOn x (Set.Ici 0) ∧ Tendsto x atTop atTop :=
  ⟨strictMonoOn_of_isPantographSol_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx (hx0 ▸ zero_lt_one),
    tendsto_atTop_of_isPantographSol_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx (hx0 ▸ zero_lt_one)⟩

/-- Instability witness for the second numerical validation case
($a = 5/2$, $b = -2$, $q = 7/10$). -/
theorem unstable_fig2_witness : IsUnstable (5 / 2) (-2) (7 / 10) :=
  pantograph_unstable_of_add_pos_of_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Trajectory monotonicity and divergence to $-\infty$ for the second numerical validation case
($a = 5/2$, $b = -2$, $q = 7/10$, $x(0) = -1$). -/
theorem fig2_sol_strictAntiOn_and_tendsto {x : ℝ → ℝ}
    (hx : IsPantographSol (5 / 2) (-2) (7 / 10) x) (hx0 : x 0 = -1) :
    StrictAntiOn x (Set.Ici 0) ∧ Tendsto x atTop atBot :=
  ⟨strictAntiOn_of_isPantographSol_of_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx (hx0 ▸ neg_one_lt_zero),
    tendsto_atBot_of_isPantographSol_of_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx (hx0 ▸ neg_one_lt_zero)⟩

end ValidationWitnesses

end Pantograph
