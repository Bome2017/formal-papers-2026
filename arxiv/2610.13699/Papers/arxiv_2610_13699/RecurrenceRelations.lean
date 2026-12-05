module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13699.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Recurrence Relations and Logarithmic Derivative for Hypergeometric-Mean Ratios

This module establishes the Cauchy-product power-series expansions, Gauss contiguous simplification,
logarithmic derivative of the comparison ratio $f_p(x)$, and second-order / shifted first-order
recurrence relations for the coefficient sequences $u_n(p)$, $v_n$, $\xi_n(p)$, and $\eta_n(p)$
used in *The second type of power mean bounds for the hypergeometric mean* (`arXiv:2610.13699`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.prodHypergeomCoeff`,
  `Papers.arxiv_2610_13699.hasSum_one_sub_rpow_mul_ordinaryHypergeometric`,
  `Papers.arxiv_2610_13699.prodHypergeomCoeff_succ_succ`:
  the Cauchy-product coefficients of $(1 - x)^p {}_2F_1(a, b; c; x)$ on $|x| < 1$ and their
  three-term recurrence relation.
* `Papers.arxiv_2610_13699.gauss_contiguous_ordinaryHypergeometric`,
  `Papers.arxiv_2610_13699.gauss_contiguous_auxFunc`,
  `Papers.arxiv_2610_13699.auxFunc_eq_auxFuncOrig`:
  the Gauss contiguous identity reducing `auxFuncOrig` to `auxFunc`.
* `Papers.arxiv_2610_13699.hasDerivAt_ratioFunc`,
  `Papers.arxiv_2610_13699.deriv_ratioFunc_div_ratioFunc`,
  `Papers.arxiv_2610_13699.deriv_ratioFunc_pos_iff`,
  `Papers.arxiv_2610_13699.deriv_ratioFunc_neg_iff`,
  `Papers.arxiv_2610_13699.deriv_ratioFunc_eq_zero_iff`:
  uniform logarithmic derivative of $f_p(x)$ on $(0, 1)$ for all $a \in \mathbb{R}$ (including
  $a = 0$) and sign equivalence with $g_p(x)$.
* `Papers.arxiv_2610_13699.hasSum_auxFunc`,
  `Papers.arxiv_2610_13699.summable_coeffXi_mul_pow`,
  `Papers.arxiv_2610_13699.coeffU_pos`, `Papers.arxiv_2610_13699.coeffV_pos`,
  `Papers.arxiv_2610_13699.coeffAlpha_pos`, `Papers.arxiv_2610_13699.coeffBeta_pos`,
  `Papers.arxiv_2610_13699.coeffTau_pos`, `Papers.arxiv_2610_13699.coeffU_recurrence`:
  Cauchy-product series of $g_p(x)$, coefficient positivity, and the three-term recurrence for
  $u_n(p)$.
* `Papers.arxiv_2610_13699.coeffXi_recurrence`,
  `Papers.arxiv_2610_13699.coeffXi_shifted_recurrence`,
  `Papers.arxiv_2610_13699.coeffEta_recurrence`,
  `Papers.arxiv_2610_13699.coeffTheta_pos`, `Papers.arxiv_2610_13699.coeffLambda_pos`,
  `Papers.arxiv_2610_13699.not_forall_coeffLambda_pos_without_p_le_one`:
  the inhomogeneous recurrences for $\xi_n(p)$ and $\eta_n(p)$, positivity of $\theta_n$ and
  $\lambda_n(p)$ under $p \le 1$, and a counterexample when $p > 1$.

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`, lines 799–999:
  - Proposition 2 (`\label{P-PH-rr}`, eq. `\label{U}`, lines 805–820):
    `prodHypergeomCoeff`, `hasSum_one_sub_rpow_mul_ordinaryHypergeometric`,
    `prodHypergeomCoeff_zero`, `prodHypergeomCoeff_one`, `prodHypergeomCoeff_succ_succ`
    (proved without the source's unused $(a - 1)(c - a) \ne 0$ restriction).
  - Logarithmic derivative and Gauss contiguous simplification (eqs. `\label{fp}`, lines
    825–857): `gauss_contiguous_auxFunc`,
    `auxFunc_eq_auxFuncOrig`, `hasDerivAt_ratioFunc`, `deriv_ratioFunc_div_ratioFunc`,
    `deriv_ratioFunc_pos_iff`, `deriv_ratioFunc_neg_iff`, `deriv_ratioFunc_eq_zero_iff`.
  - Power series of $g_p(x)$ and positivity/recurrence remarks (eqs. `\label{un}`, lines
    858–895): `hasSum_auxFunc`, `summable_coeffXi_mul_pow`, `coeffU_pos`,
    `coeffV_pos`, `coeffU_recurrence`, `coeffAlpha_pos`, `coeffBeta_pos`.
  - Lemma 3 (`\label{L-xin-rr}`, eqs. `\label{vn-gn}`, lines 915–941):
    `coeffLambda_mul_coeffTheta_sub_coeffBeta`, `coeffXi_recurrence`.
  - Lemma 4 (`\label{L-xin-rr-a1}`, eq. `\label{xin-rr-2}`, lines 945–999):
    `coeffXi_shifted_recurrence`, `coeffEta_recurrence`, `coeffTheta_pos`, `coeffLambda_pos`.

## Formalization Notes

* In Lemma 4 (`\label{L-xin-rr-a1}`, lines 963–965 of `arXiv:2610.13699`), the positivity clause
  states that if $a < 1$, $b > 0$, and $c > \max\{-a, b\}$, then $\lambda_n(p) > 0$ for $n \ge 2$,
  without bounding $p$; the proof on lines 993–996 decomposes the numerator as
  $(n - 2)n + 2(1 - p)n + (a + c) + (n - p)(c + 1)$, which tacitly uses $p \le 1$ (fulfilled in
  the paper's applications where $p \in (0, 1]$). At $(a, b, c, p, n) = (0, 1, 2, 3, 2)$, all
  stated hypotheses on $(a, b, c, n)$ hold while $\lambda_2(3) = -3 / 5 < 0$
  (`not_forall_coeffLambda_pos_without_p_le_one`); adding $p \le 1$ restores positivity for all
  $n \ge 2$ (`coeffLambda_pos`, `coeffLambda_pos_of_max_lt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_13699

open Filter Finset Polynomial Real
open scoped Nat Topology

/-! ### 1. Cauchy-Product Coefficients of $(1 - x)^p {}_2F_1(a, b; c; x)$ -/

/-- Cauchy-product power-series coefficient
$U_n(a, b, c, p) = \sum_{k=0}^{n} \frac{(-p)_{n - k}}{(n - k)!} \frac{(a)_k (b)_k}{k! (c)_k}$
of $(1 - x)^p {}_2F_1(a, b; c; x)$. -/
def prodHypergeomCoeff (a b c p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1),
    ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
      ordinaryHypergeometricCoefficient a b c k

/-- Unapplied definitional unfolding of `prodHypergeomCoeff`. -/
theorem prodHypergeomCoeff_def :
    prodHypergeomCoeff = fun a b c p (n : ℕ) ↦
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
          ordinaryHypergeometricCoefficient a b c k := by rfl

/-- Pointwise evaluation of `prodHypergeomCoeff`. -/
@[simp, grind =]
theorem prodHypergeomCoeff_apply (a b c p : ℝ) (n : ℕ) :
    prodHypergeomCoeff a b c p n =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
          ordinaryHypergeometricCoefficient a b c k := by rfl

/-- Constant term $U_0(a, b, c, p) = 1$ of $(1 - x)^p {}_2F_1(a, b; c; x)$. -/
theorem prodHypergeomCoeff_zero (a b c p : ℝ) :
    prodHypergeomCoeff a b c p 0 = 1 := by
  simp [prodHypergeomCoeff_apply, ordinaryHypergeometricCoefficient]

/-- Linear coefficient $U_1(a, b, c, p) = \frac{a b}{c} - p$ when $c \ne 0$. -/
theorem prodHypergeomCoeff_one (a b : ℝ) {c : ℝ} (hc : c ≠ 0) (p : ℝ) :
    prodHypergeomCoeff a b c p 1 = a * b / c - p := by
  rw [prodHypergeomCoeff_apply, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, tsub_self, ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one,
    ordinaryHypergeometricCoefficient, inv_one]
  field_simp [hc]
  ring

private lemma neg_one_pow_mul_ringChoose (p : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose p n = (ascPochhammer ℝ n).eval (-p) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose p n * (n ! : ℝ) = (ascPochhammer ℝ n).eval (-p) :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose p (n + 1) =
        Ring.choose p n * (p - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose p (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (-p + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow (p : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (-p) / (n ! : ℝ)) * x ^ n) ((1 - x) ^ p) := by
  have hx_ball : -x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := p)).hasSum hx_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul x, mul_pow, ← mul_assoc, mul_comm (Ring.choose p n),
    neg_one_pow_mul_ringChoose]

private lemma summable_norm_ordinaryHypergeometricCoeff_mul_pow (a b c : ℝ) {x : ℝ}
    (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * x ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : (|x| : ℝ) ∈ Metric.eball (0 : ℝ)
      (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (abs_nonneg x)]
      exact ENNReal.ofReal_lt_one.mpr hx)
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
    Real.norm_eq_abs (|x|), abs_of_nonneg (abs_nonneg x), ← Real.norm_eq_abs x, ← norm_pow,
    ← norm_mul]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (u : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖((ascPochhammer ℝ n).eval u / (n ! : ℝ)) * x ^ n‖) := by
  refine (summable_norm_ordinaryHypergeometricCoeff_mul_pow u 1 1 hx).congr fun n ↦ ?_
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  congr 1
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp [hn_ne]

/-- Cauchy-product power-series expansion
$(1 - x)^p {}_2F_1(a, b; c; x) = \sum_{n=0}^{\infty} U_n(a, b, c, p) x^n$ on $|x| < 1$. -/
theorem hasSum_one_sub_rpow_mul_ordinaryHypergeometric (a b c p : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ prodHypergeomCoeff a b c p n * x ^ n)
      ((1 - x) ^ p * ordinaryHypergeometric a b c x) := by
  let f : ℕ → ℝ := fun k ↦ ordinaryHypergeometricCoefficient a b c k * x ^ k
  let g : ℕ → ℝ := fun j ↦ ((ascPochhammer ℝ j).eval (-p) / (j ! : ℝ)) * x ^ j
  have hf_sum : HasSum f (ordinaryHypergeometric a b c x) :=
    hasSum_ordinaryHypergeometric a b c (by simpa [Real.norm_eq_abs] using hx)
  have hg_sum : HasSum g ((1 - x) ^ p) := hasSum_one_sub_rpow p hx
  have hf_norm : Summable (fun k ↦ ‖f k‖) :=
    summable_norm_ordinaryHypergeometricCoeff_mul_pow a b c hx
  have hg_norm : Summable (fun j ↦ ‖g j‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow (-p) hx
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, mul_comm (ordinaryHypergeometric a b c x)] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [prodHypergeomCoeff_apply, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hxpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  dsimp only [f, g]
  linear_combination
    ((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
      ordinaryHypergeometricCoefficient a b c k * hxpow.symm

private lemma binomPochCoeff_succ (p : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * ((ascPochhammer ℝ (j + 1)).eval (-p) / ((j + 1)! : ℝ)) =
      ((j : ℝ) - p) * ((ascPochhammer ℝ j).eval (-p) / (j ! : ℝ)) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hj1, hjf]
  ring

private lemma gaussHypergeomCoeff_succ (a b : ℝ) {c : ℝ} {k : ℕ} (hc : c + (k : ℝ) ≠ 0) :
    ((k : ℝ) + 1) * (c + (k : ℝ)) * ordinaryHypergeometricCoefficient a b c (k + 1) =
      (a + (k : ℝ)) * (b + (k : ℝ)) * ordinaryHypergeometricCoefficient a b c k := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [mul_inv, mul_inv]
  field_simp [hk1, hkf, hc]

private lemma mul_prodHypergeomCoeff_succ (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0)
    (p : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * ((n : ℝ) + c) * prodHypergeomCoeff a b c p (n + 1) =
      ∑ k ∈ range (n + 1),
        ((a + (k : ℝ)) * (b + (k : ℝ)) + ((n : ℝ) + c + (k : ℝ)) * ((n : ℝ) - (k : ℝ) - p)) *
          (((ascPochhammer ℝ (n - k)).eval (-p) / ((n - k)! : ℝ)) *
            ordinaryHypergeometricCoefficient a b c k) := by
  let w : ℕ → ℝ := fun j ↦ (ascPochhammer ℝ j).eval (-p) / (j ! : ℝ)
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient a b c
  rw [prodHypergeomCoeff_apply, mul_sum]
  have hsplit : ∀ k ∈ range (n + 2),
      ((n : ℝ) + 1) * ((n : ℝ) + c) * (w (n + 1 - k) * d k) =
        (k : ℝ) * (c + (k : ℝ) - 1) * w (n + 1 - k) * d k +
          ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) + c + (k : ℝ)) * w (n + 1 - k) * d k :=
    fun k _ ↦ by ring
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hsumA : ∑ k ∈ range (n + 2), (k : ℝ) * (c + (k : ℝ) - 1) * w (n + 1 - k) * d k =
      ∑ k ∈ range (n + 1), (a + (k : ℝ)) * (b + (k : ℝ)) * (w (n - k) * d k) := by
    rw [show n + 2 = (n + 1) + 1 from rfl,
      sum_range_succ' (fun k ↦ (k : ℝ) * (c + (k : ℝ) - 1) * w (n + 1 - k) * d k)]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    refine sum_congr rfl fun k _ ↦ ?_
    have hstep := gaussHypergeomCoeff_succ a b (hc k)
    dsimp only [d] at hstep ⊢
    rw [Nat.cast_add, Nat.cast_one, show c + ((k : ℝ) + 1) - 1 = c + (k : ℝ) by ring]
    linear_combination w (n - k) * hstep
  have hsumB : ∑ k ∈ range (n + 2),
        ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) + c + (k : ℝ)) * w (n + 1 - k) * d k =
      ∑ k ∈ range (n + 1),
        ((n : ℝ) + c + (k : ℝ)) * ((n : ℝ) - (k : ℝ) - p) * (w (n - k) * d k) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, sum_range_succ]
    have hlast : ((n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) * ((n : ℝ) + c + ((n + 1 : ℕ) : ℝ)) *
        w (n + 1 - (n + 1)) * d (n + 1) = 0 := by push_cast; ring
    rw [hlast, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    have hstep := binomPochCoeff_succ p (n - k)
    dsimp only [w] at hstep ⊢
    rw [hsub]
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    rw [hcast] at hstep
    linear_combination ((n : ℝ) + c + (k : ℝ)) * d k * hstep
  rw [hsumA, hsumB, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by dsimp only [w, d]; ring

private lemma mul_prodHypergeomCoeff_pred (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0)
    (p : ℝ) (m : ℕ) :
    ((m : ℝ) + a - p) * ((m : ℝ) + b - p) * prodHypergeomCoeff a b c p m =
      ∑ k ∈ range (m + 2),
        ((k : ℝ) * (c + (k : ℝ) - 1) +
          ((k : ℝ) + a + b + (m : ℝ) - p) * ((m : ℝ) + 1 - (k : ℝ))) *
          (((ascPochhammer ℝ (m + 1 - k)).eval (-p) / ((m + 1 - k)! : ℝ)) *
            ordinaryHypergeometricCoefficient a b c k) := by
  let w : ℕ → ℝ := fun j ↦ (ascPochhammer ℝ j).eval (-p) / (j ! : ℝ)
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient a b c
  rw [prodHypergeomCoeff_apply, mul_sum]
  have hsplit : ∀ k ∈ range (m + 1),
      ((m : ℝ) + a - p) * ((m : ℝ) + b - p) * (w (m - k) * d k) =
        (a + (k : ℝ)) * (b + (k : ℝ)) * (w (m - k) * d k) +
          ((k : ℝ) + a + b + (m : ℝ) - p) * ((m : ℝ) - (k : ℝ) - p) * (w (m - k) * d k) :=
    fun k _ ↦ by ring
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hsumC : ∑ k ∈ range (m + 1), (a + (k : ℝ)) * (b + (k : ℝ)) * (w (m - k) * d k) =
      ∑ k ∈ range (m + 2), (k : ℝ) * (c + (k : ℝ) - 1) * (w (m + 1 - k) * d k) := by
    rw [show m + 2 = (m + 1) + 1 from rfl,
      sum_range_succ' (fun k ↦ (k : ℝ) * (c + (k : ℝ) - 1) * (w (m + 1 - k) * d k))]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    refine sum_congr rfl fun k _ ↦ ?_
    have hstep := (gaussHypergeomCoeff_succ a b (hc k)).symm
    dsimp only [d] at hstep ⊢
    rw [Nat.cast_add, Nat.cast_one, show c + ((k : ℝ) + 1) - 1 = c + (k : ℝ) by ring]
    linear_combination w (m - k) * hstep
  have hsumD : ∑ k ∈ range (m + 1),
        ((k : ℝ) + a + b + (m : ℝ) - p) * ((m : ℝ) - (k : ℝ) - p) * (w (m - k) * d k) =
      ∑ k ∈ range (m + 2),
        ((k : ℝ) + a + b + (m : ℝ) - p) * ((m : ℝ) + 1 - (k : ℝ)) * (w (m + 1 - k) * d k) := by
    conv_rhs => rw [show m + 2 = (m + 1) + 1 from rfl, sum_range_succ]
    have hlast : (((m + 1 : ℕ) : ℝ) + a + b + (m : ℝ) - p) *
        ((m : ℝ) + 1 - ((m + 1 : ℕ) : ℝ)) *
        (w (m + 1 - (m + 1)) * d (m + 1)) = 0 := by push_cast; ring
    rw [hlast, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    have hstep := (binomPochCoeff_succ p (m - k)).symm
    dsimp only [w] at hstep ⊢
    rw [hsub]
    have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
    rw [hcast] at hstep
    linear_combination ((k : ℝ) + a + b + (m : ℝ) - p) * d k * hstep
  rw [hsumC, hsumD, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by dsimp only [w, d]; ring

/-- Second-order three-term recurrence for the Cauchy-product coefficients
$U_n(a, b, c, p)$ of $(1 - x)^p {}_2F_1(a, b; c; x)$ for $n \ge 1$ whenever
$c + k \ne 0$ for all $k \in \mathbb{N}$. -/
theorem prodHypergeomCoeff_succ_succ (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    prodHypergeomCoeff a b c p (n + 1) =
      ((2 * (n : ℝ) ^ 2 + (a + b + c - 2 * p - 1) * (n : ℝ) + a * b - c * p) /
        (((n : ℝ) + 1) * ((n : ℝ) + c))) * prodHypergeomCoeff a b c p n -
      (((n : ℝ) + a - p - 1) * ((n : ℝ) + b - p - 1) /
        (((n : ℝ) + 1) * ((n : ℝ) + c))) * prodHypergeomCoeff a b c p (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hm1 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hmc : ((m + 1 : ℕ) : ℝ) + c ≠ 0 := fun h ↦ hc (m + 1) (by linarith)
  have hden : (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + c) ≠ 0 := mul_ne_zero hm1 hmc
  have h1 := mul_prodHypergeomCoeff_succ a b hc p (m + 1)
  have h2 := mul_prodHypergeomCoeff_pred a b hc p m
  have hcomb : (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + c) *
        prodHypergeomCoeff a b c p (m + 1 + 1) +
      ((m : ℝ) + a - p) * ((m : ℝ) + b - p) * prodHypergeomCoeff a b c p m =
      (2 * ((m + 1 : ℕ) : ℝ) ^ 2 + (a + b + c - 2 * p - 1) * ((m + 1 : ℕ) : ℝ) +
        a * b - c * p) * prodHypergeomCoeff a b c p (m + 1) := by
    rw [h1, h2, ← sum_add_distrib, prodHypergeomCoeff_apply, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [Nat.add_sub_cancel]
  rw [show ((m + 1 : ℕ) : ℝ) + a - p - 1 = (m : ℝ) + a - p by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + b - p - 1 = (m : ℝ) + b - p by push_cast; ring]
  rw [← mul_div_right_comm, ← mul_div_right_comm, ← sub_div, eq_div_iff hden,
    mul_comm (prodHypergeomCoeff a b c p (m + 1 + 1))]
  linarith

/-! ### 2. Gauss Contiguous Relation and Logarithmic Derivative of $f_p(x)$ -/

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (u : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval u = u * (ascPochhammer ℝ n).eval (u + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0)
    (n : ℕ) : (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

/-- Gauss contiguous relation
$c \, {}_2F_1(-a, b; c; x) - (c - b) \, {}_2F_1(1 - a, b; c + 1; x) -
b (1 - x) \, {}_2F_1(1 - a, b + 1; c + 1; x) = 0$ on $|x| < 1$ when
$c + n \ne 0$ for all $n \in \mathbb{N}$. -/
theorem gauss_contiguous_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0) (hx : |x| < 1) :
    c * ordinaryHypergeometric (-a) b c x -
      (c - b) * ordinaryHypergeometric (1 - a) b (c + 1) x -
      b * (1 - x) * ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x = 0 := by
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hF0 := (hasSum_ordinaryHypergeometric (-a) b c hx_norm).mul_left c
  have hF1 := (hasSum_ordinaryHypergeometric (1 - a) b (c + 1) hx_norm).mul_left (c - b)
  let C : ℕ → ℝ := ordinaryHypergeometricCoefficient (1 - a) (b + 1) (c + 1)
  have hF2 := hasSum_ordinaryHypergeometric (1 - a) (b + 1) (c + 1) hx_norm
  have hxF2 : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else C (n - 1)) * x ^ n)
      (x * ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, zero_mul, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact (hF2.mul_left x).congr_fun fun m ↦ by dsimp only [C]; rw [pow_succ]; ring
  have h1mxF2 : HasSum (fun n : ℕ ↦ b * (C n - if n = 0 then 0 else C (n - 1)) * x ^ n)
      (b * (1 - x) * ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x) := by
    rw [show b * (1 - x) * ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x =
        b * (ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x -
          x * ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x) by ring]
    exact ((hF2.sub hxF2).mul_left b).congr_fun fun n ↦ by dsimp only [C]; ring
  have hcomb := (hF0.sub hF1).sub h1mxF2
  refine hcomb.unique ((hasSum_zero (α := ℝ)).congr_fun fun n ↦ ?_)
  cases n with
  | zero =>
    simp [C, ordinaryHypergeometricCoefficient]
  | succ m =>
    have hc0 : c ≠ 0 := by simpa using hc 0
    have hcm1 : c + 1 + (m : ℝ) ≠ 0 := by
      simpa [add_assoc, add_comm (1 : ℝ)] using hc (m + 1)
    have hc1_ne : (ascPochhammer ℝ m).eval (c + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall
        (fun k ↦ by simpa [add_assoc, add_comm (1 : ℝ)] using hc (k + 1)) m
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [C, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [eval_ascPochhammer_succ_left_real m (-a), show -a + 1 = 1 - a by ring,
      eval_ascPochhammer_succ_left_real m b, eval_ascPochhammer_succ_left_real m c,
      ascPochhammer_succ_eval m (1 - a), ascPochhammer_succ_eval m (b + 1),
      ascPochhammer_succ_eval m (c + 1)]
    field_simp [hc0, hcm1, hc1_ne, hm1, hmf]
    ring

/-- Simplification of the logarithmic-derivative numerator via Gauss's contiguous relation on
$|x| < 1$ when $b \ne c$ and $c + n \ne 0$ for all $n \in \mathbb{N}$. -/
theorem gauss_contiguous_auxFunc (a : ℝ) {b c : ℝ} (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0)
    (hbc : b ≠ c) (p : ℝ) {x : ℝ} (hx : |x| < 1) :
    (c / (c - b)) * (1 - x) ^ (p - 1) * ordinaryHypergeometric (-a) b c x -
      (1 + (b / (c - b)) * (1 - x) ^ p) *
        ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x =
      auxFunc a b c p x := by
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h1x : 0 < 1 - x := by linarith [le_abs_self x]
  have hrpow : (1 - x) ^ p = (1 - x) ^ (p - 1) * (1 - x) := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    exact rpow_add_one h1x.ne' (p - 1)
  have hgauss := gauss_contiguous_ordinaryHypergeometric a b hc hx
  rw [auxFunc_apply, hrpow]
  field_simp [hcb]
  linear_combination (1 - x) ^ (p - 1) * hgauss

/-- Agreement `auxFunc a b c p x = auxFuncOrig a b c p x` on $|x| < 1$ when $b \ne c$ and
$c + n \ne 0$ for all $n \in \mathbb{N}$. -/
theorem auxFunc_eq_auxFuncOrig (a : ℝ) {b c : ℝ} (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0)
    (hbc : b ≠ c) (p : ℝ) {x : ℝ} (hx : |x| < 1) :
    auxFunc a b c p x = auxFuncOrig a b c p x := by
  rw [auxFuncOrig_apply, gauss_contiguous_auxFunc a hc hbc p hx]

/-- Strict positivity of the comparison ratio $f_p(x)$ on $(0, 1)$ for all $a, p \in \mathbb{R}$
and $0 < b < c$. -/
theorem ratioFunc_pos (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) : 0 < ratioFunc a b c p x := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hc_pos : 0 < c := hb.trans hbc
  have hw0 : 0 ≤ b / c := div_nonneg hb.le hc_pos.le
  have hw1 : b / c ≤ 1 := (div_le_one hc_pos).mpr hbc.le
  rw [ratioFunc_apply]
  exact div_pos (hypergeomMean_pos a hb hbc hx_abs)
    (binPowerMean_pos p (sub_pos.mpr hx.2) hw0 hw1)

/-- Uniform derivative of `ratioFunc a b c p` on $(0, 1)$ for all $a \in \mathbb{R}$ (including
$a = 0$), $0 < b < c$, and $p \ne 0$. -/
theorem hasDerivAt_ratioFunc (a : ℝ) {b c p x : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (ratioFunc a b c p)
      ((b * (c - b) / c) *
        (auxFunc a b c p x /
          ((c - b + b * (1 - x) ^ p) * ordinaryHypergeometric (-a) b c x)) *
        ratioFunc a b c p x) x := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hc_pos : 0 < c := hb.trans hbc
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hw : b / c ∈ Set.Ioo 0 1 := ⟨div_pos hb hc_pos, (div_lt_one hc_pos).mpr hbc⟩
  have hM_pos : 0 < binPowerMean p (1 - x) (b / c) :=
    binPowerMean_pos p h1x_pos hw.1.le hw.2.le
  have hF_pos : 0 < ordinaryHypergeometric (-a) b c x :=
    ordinaryHypergeometric_pos_of_pos_lt a hb hbc hx_abs
  have hD_pos : 0 < c - b + b * (1 - x) ^ p :=
    add_pos hcb_pos (mul_pos hb (rpow_pos_of_pos h1x_pos p))
  have hEq : b / c * (1 - x) ^ p + 1 - b / c = (c - b + b * (1 - x) ^ p) / c := by
    field_simp [hc_pos.ne']; ring
  have hc_ne : ∀ n : ℕ, c + (n : ℝ) ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_H := hasDerivAt_hypergeomMean a hb hbc hx_abs
  have hd_M := hasDerivAt_binPowerMean_one_sub hp hx hw
  rw [ratioFunc_def]
  refine (hd_H.div hd_M hM_pos.ne').congr_deriv ?_
  dsimp only
  rw [hEq, ← gauss_contiguous_auxFunc a hc_ne hbc.ne p hx_abs]
  field_simp [hc_pos.ne', hcb_pos.ne', hM_pos.ne', hF_pos.ne', hD_pos.ne']
  ring

/-- Pointwise derivative formula for `ratioFunc a b c p` on $(0, 1)$ for all $a \in \mathbb{R}$,
$0 < b < c$, and $p \ne 0$. -/
theorem deriv_ratioFunc (a : ℝ) {b c p x : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (ratioFunc a b c p) x =
      (b * (c - b) / c) *
        (auxFunc a b c p x /
          ((c - b + b * (1 - x) ^ p) * ordinaryHypergeometric (-a) b c x)) *
        ratioFunc a b c p x :=
  (hasDerivAt_ratioFunc a hb hbc hp hx).deriv

/-- Logarithmic derivative identity
$\frac{f_p'(x)}{f_p(x)} =
\frac{b(c - b)}{c} \frac{g_p(x)}{(c - b + b(1 - x)^p) {}_2F_1(-a, b; c; x)}$
on $(0, 1)$ for all $a \in \mathbb{R}$ (including $a = 0$), $0 < b < c$, and $p \ne 0$. -/
theorem deriv_ratioFunc_div_ratioFunc (a : ℝ) {b c p x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hx : x ∈ Set.Ioo 0 1) :
    deriv (ratioFunc a b c p) x / ratioFunc a b c p x =
      (b * (c - b) / c) *
        (auxFunc a b c p x /
          ((c - b + b * (1 - x) ^ p) * ordinaryHypergeometric (-a) b c x)) := by
  rw [deriv_ratioFunc a hb hbc hp hx, mul_div_cancel_right₀ _ (ratioFunc_pos a hb hbc p hx).ne']

private lemma deriv_ratioFunc_factor_pos (a : ℝ) {b c p x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : x ∈ Set.Ioo 0 1) :
    0 < (b * (c - b) / c) /
      ((c - b + b * (1 - x) ^ p) * ordinaryHypergeometric (-a) b c x) *
      ratioFunc a b c p x := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hc_pos : 0 < c := hb.trans hbc
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hD_pos : 0 < c - b + b * (1 - x) ^ p :=
    add_pos hcb_pos (mul_pos hb (rpow_pos_of_pos (sub_pos.mpr hx.2) p))
  have hF_pos := ordinaryHypergeometric_pos_of_pos_lt a hb hbc hx_abs
  have hR_pos := ratioFunc_pos a hb hbc p hx
  positivity

private lemma deriv_ratioFunc_eq_factor_mul {a b c p x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hp : p ≠ 0) (hx : x ∈ Set.Ioo 0 1) :
    deriv (ratioFunc a b c p) x =
      ((b * (c - b) / c) /
        ((c - b + b * (1 - x) ^ p) * ordinaryHypergeometric (-a) b c x) *
        ratioFunc a b c p x) * auxFunc a b c p x := by
  rw [deriv_ratioFunc a hb hbc hp hx]
  ring

/-- On $(0, 1)$ with $0 < b < c$ and $p \ne 0$, $f_p'(x) > 0$ if and only if $g_p(x) > 0$. -/
theorem deriv_ratioFunc_pos_iff {a b c p x : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hx : x ∈ Set.Ioo 0 1) :
    0 < deriv (ratioFunc a b c p) x ↔ 0 < auxFunc a b c p x := by
  rw [deriv_ratioFunc_eq_factor_mul hb hbc hp hx]
  exact mul_pos_iff_of_pos_left (deriv_ratioFunc_factor_pos a hb hbc hx)

/-- On $(0, 1)$ with $0 < b < c$ and $p \ne 0$, $f_p'(x) < 0$ if and only if $g_p(x) < 0$. -/
theorem deriv_ratioFunc_neg_iff {a b c p x : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (ratioFunc a b c p) x < 0 ↔ auxFunc a b c p x < 0 := by
  rw [deriv_ratioFunc_eq_factor_mul hb hbc hp hx]
  have hfac := deriv_ratioFunc_factor_pos a hb hbc (p := p) hx
  exact ⟨fun h ↦ by by_contra hge; linarith [mul_nonneg hfac.le (not_lt.mp hge)],
    fun h ↦ mul_neg_of_pos_of_neg hfac h⟩

/-- On $(0, 1)$ with $0 < b < c$ and $p \ne 0$, $f_p'(x) = 0$ if and only if $g_p(x) = 0$. -/
theorem deriv_ratioFunc_eq_zero_iff {a b c p x : ℝ} (hb : 0 < b) (hbc : b < c) (hp : p ≠ 0)
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (ratioFunc a b c p) x = 0 ↔ auxFunc a b c p x = 0 := by
  rw [deriv_ratioFunc_eq_factor_mul hb hbc hp hx,
    mul_eq_zero_iff_left (deriv_ratioFunc_factor_pos a hb hbc hx).ne']

/-! ### 3. Cauchy-Product Power Series of $g_p(x)$, Coefficient Positivity, and $u_n$ Recurrence -/

/-- Identification of $u_n(p)$ as the general Cauchy-product coefficient
`prodHypergeomCoeff (1 - a) b (c + 1) (p - 1) n`. -/
theorem coeffU_eq_prodHypergeomCoeff (a b c p : ℝ) (n : ℕ) :
    coeffU a b c p n = prodHypergeomCoeff (1 - a) b (c + 1) (p - 1) n := by
  rw [coeffU_apply, prodHypergeomCoeff_apply, show -(p - 1) = 1 - p by ring]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
  ring

/-- Identification of $v_n$ as `ordinaryHypergeometricCoefficient (1 - a) (b + 1) (c + 1) n`. -/
theorem coeffV_eq_ordinaryHypergeometricCoefficient (a b c : ℝ) (n : ℕ) :
    coeffV a b c n = ordinaryHypergeometricCoefficient (1 - a) (b + 1) (c + 1) n := by
  rw [coeffV_apply, ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
  ring

/-- Power-series expansion
$(1 - x)^{p - 1} {}_2F_1(1 - a, b; c + 1; x) = \sum_{n=0}^{\infty} u_n(p) x^n$ on $|x| < 1$. -/
theorem hasSum_coeffU_mul_pow (a b c p : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ coeffU a b c p n * x ^ n)
      ((1 - x) ^ (p - 1) * ordinaryHypergeometric (1 - a) b (c + 1) x) := by
  simpa only [← coeffU_eq_prodHypergeomCoeff] using
    hasSum_one_sub_rpow_mul_ordinaryHypergeometric (1 - a) b (c + 1) (p - 1) hx

/-- Power-series expansion
${}_2F_1(1 - a, b + 1; c + 1; x) = \sum_{n=0}^{\infty} v_n x^n$ on $|x| < 1$. -/
theorem hasSum_coeffV_mul_pow (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ coeffV a b c n * x ^ n)
      (ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x) := by
  simpa only [← coeffV_eq_ordinaryHypergeometricCoefficient] using
    hasSum_ordinaryHypergeometric (1 - a) (b + 1) (c + 1) (by simpa [Real.norm_eq_abs] using hx)

/-- Power-series expansion $g_p(x) = \sum_{n=0}^{\infty} \xi_n(p) x^n$ on $|x| < 1$. -/
theorem hasSum_auxFunc (a b c p : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ coeffXi a b c p n * x ^ n) (auxFunc a b c p x) := by
  rw [auxFunc_apply]
  refine ((hasSum_coeffU_mul_pow a b c p hx).sub (hasSum_coeffV_mul_pow a b c hx)).congr_fun
    fun n ↦ ?_
  rw [coeffXi_apply, sub_mul]

/-- Summability of $\sum_{n=0}^{\infty} \xi_n(p) x^n$ on $|x| < 1$. -/
theorem summable_coeffXi_mul_pow (a b c p : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ coeffXi a b c p n * x ^ n) :=
  (hasSum_auxFunc a b c p hx).summable

/-- Identity $\sum_{n=0}^{\infty} \xi_n(p) x^n = g_p(x)$ on $|x| < 1$. -/
theorem tsum_coeffXi_mul_pow (a b c p : ℝ) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, coeffXi a b c p n * x ^ n) = auxFunc a b c p x :=
  (hasSum_auxFunc a b c p hx).tsum_eq

private lemma ascPochhammer_eval_pos {u : ℝ} (hu : 0 < u) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Strict positivity $u_n(p) > 0$ for all $n \in \mathbb{N}$ whenever $a < 1$, $b > 0$,
$c > -1$, and $p < 1$. -/
theorem coeffU_pos_of_lt_one {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hc : -1 < c)
    (hp : p < 1) (n : ℕ) : 0 < coeffU a b c p n := by
  rw [coeffU_apply]
  refine sum_pos (fun k _ ↦ ?_) nonempty_range_add_one
  have h1p : 0 < (ascPochhammer ℝ (n - k)).eval (1 - p) :=
    ascPochhammer_eval_pos (sub_pos.mpr hp) (n - k)
  have h1a : 0 < (ascPochhammer ℝ k).eval (1 - a) :=
    ascPochhammer_eval_pos (sub_pos.mpr ha) k
  have hb_k : 0 < (ascPochhammer ℝ k).eval b := ascPochhammer_eval_pos hb k
  have hc_k : 0 < (ascPochhammer ℝ k).eval (c + 1) :=
    ascPochhammer_eval_pos (by linarith) k
  have hnk_f : (0 : ℝ) < (n - k)! := Nat.cast_pos.mpr (n - k).factorial_pos
  have hk_f : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
  positivity

/-- Strict positivity $u_n(p) > 0$ for all $n \in \mathbb{N}$ when $a < 1$, $0 < b < c$, and
$p \in (0, 1)$. -/
theorem coeffU_pos {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hbc : b < c)
    (hp : p ∈ Set.Ioo 0 1) (n : ℕ) : 0 < coeffU a b c p n :=
  coeffU_pos_of_lt_one ha hb (by linarith) hp.2 n

/-- Strict positivity $v_n > 0$ for all $n \in \mathbb{N}$ whenever $a < 1$, $b > -1$, and
$c > -1$. -/
theorem coeffV_pos_of_gt_neg_one {a b c : ℝ} (ha : a < 1) (hb : -1 < b) (hc : -1 < c)
    (n : ℕ) : 0 < coeffV a b c n := by
  rw [coeffV_apply]
  have h1a : 0 < (ascPochhammer ℝ n).eval (1 - a) := ascPochhammer_eval_pos (sub_pos.mpr ha) n
  have hb_n : 0 < (ascPochhammer ℝ n).eval (b + 1) := ascPochhammer_eval_pos (by linarith) n
  have hc_n : 0 < (ascPochhammer ℝ n).eval (c + 1) := ascPochhammer_eval_pos (by linarith) n
  have hn_f : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  positivity

/-- Strict positivity $v_n > 0$ for all $n \in \mathbb{N}$ when $a < 1$ and $0 < b < c$. -/
theorem coeffV_pos {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hbc : b < c) (n : ℕ) :
    0 < coeffV a b c n :=
  coeffV_pos_of_gt_neg_one ha (by linarith) (by linarith) n

/-- Three-term recurrence $u_{n + 1}(p) = \alpha_n u_n(p) - \beta_n u_{n - 1}(p)$ for $n \ge 1$
whenever $c + 1 + k \ne 0$ for all $k \in \mathbb{N}$. -/
theorem coeffU_recurrence (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffU a b c p (n + 1) =
      coeffAlpha a b c p n * coeffU a b c p n -
        coeffBeta a b c p n * coeffU a b c p (n - 1) := by
  simp only [coeffU_eq_prodHypergeomCoeff]
  rw [prodHypergeomCoeff_succ_succ (1 - a) b hc (p - 1) hn, coeffAlpha_apply, coeffBeta_apply]
  congr 2 <;> congr 1 <;> ring

/-- Strict positivity $\alpha_n > 0$ for all $n \in \mathbb{N}$ when $a < 1$, $0 < b < c$, and
$p \in (0, 1)$. -/
theorem coeffAlpha_pos {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hbc : b < c)
    (hp : p ∈ Set.Ioo 0 1) (n : ℕ) : 0 < coeffAlpha a b c p n := by
  rw [coeffAlpha_apply]
  have hc_pos : 0 < c := hb.trans hbc
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlin : 0 < c - a + b - 2 * p + 3 := by linarith
  have hnum : 0 < 2 * (n : ℝ) ^ 2 + (c - a + b - 2 * p + 3) * (n : ℝ) +
      (1 - a) * b + (c + 1) * (1 - p) := by
    have hconst : 0 < (1 - a) * b + (c + 1) * (1 - p) := by positivity
    nlinarith
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + c + 1) := by positivity
  exact div_pos hnum hden

/-- Strict positivity $\beta_n > 0$ for $n \ge 1$ when $a < 1$, $0 < b < c$, and
$p \in (0, 1)$. -/
theorem coeffBeta_pos {a b c p : ℝ} (ha : a < 1) (hb : 0 < b) (hbc : b < c)
    (hp : p ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) : 0 < coeffBeta a b c p n := by
  rw [coeffBeta_apply]
  have hc_pos : 0 < c := hb.trans hbc
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hf1 : 0 < (n : ℝ) + 1 - a - p := by linarith [hp.2]
  have hf2 : 0 < (n : ℝ) + b - p := by linarith [hp.2]
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + c + 1) := by positivity
  exact div_pos (mul_pos hf1 hf2) hden

/-- Strict positivity $\tau_n > 0$ for $n \ge 1$ whenever $c > -1$. -/
theorem coeffTau_pos_of_gt_neg_one {c : ℝ} (hc : -1 < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffTau c n := by
  rw [coeffTau_apply]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnc : 0 < (n : ℝ) + c := by linarith
  have hnc1 : 0 < (n : ℝ) + c + 1 := by linarith
  positivity

/-- Strict positivity $\tau_n > 0$ for $n \ge 1$ when $0 < b < c$. -/
theorem coeffTau_pos {b c : ℝ} (hb : 0 < b) (hbc : b < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffTau c n :=
  coeffTau_pos_of_gt_neg_one (by linarith) hn

/-! ### 4. Inhomogeneous Recurrences for $\xi_n(p)$ and $\eta_n(p)$, and $\lambda_n(p)$ Sign -/

/-- Algebraic factorization $\lambda_n(p) \theta_{n - 1} - \beta_n = \tau_n \gamma_n(p)$ for
$n \ge 1$ when $n + c \ne 0$ and $n + c + 1 \ne 0$. -/
theorem coeffLambda_mul_coeffTheta_sub_coeffBeta (a b : ℝ) {c : ℝ} (p : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hcn : (n : ℝ) + c ≠ 0) (hcn1 : (n : ℝ) + c + 1 ≠ 0) :
    coeffLambda a c p n * coeffTheta a b c (n - 1) - coeffBeta a b c p n =
      coeffTau c n * coeffGamma a b c p n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [coeffLambda_apply, coeffTheta_apply, coeffBeta_apply, coeffTau_apply,
    coeffGamma_apply, Nat.add_sub_cancel]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hmc : (m : ℝ) + c + 1 ≠ 0 := fun h ↦ hcn (by push_cast; linarith)
  field_simp [hm1, hm2, hcn, hcn1, hmc]
  push_cast
  ring

/-- Second-order inhomogeneous recurrence
$\xi_{n + 1}(p) - \alpha_n \xi_n(p) + \beta_n \xi_{n - 1}(p) = \tau_n \gamma_n(p) v_{n - 1}$
for $n \ge 1$ whenever $c + 1 + k \ne 0$ for all $k \in \mathbb{N}$. -/
theorem coeffXi_recurrence (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffXi a b c p (n + 1) - coeffAlpha a b c p n * coeffXi a b c p n +
        coeffBeta a b c p n * coeffXi a b c p (n - 1) =
      coeffTau c n * coeffGamma a b c p n * coeffV a b c (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hcn : ((m + 1 : ℕ) : ℝ) + c ≠ 0 := fun h ↦ hc m (by push_cast at h; linarith)
  have hcn1 : ((m + 1 : ℕ) : ℝ) + c + 1 ≠ 0 := fun h ↦ hc (m + 1) (by linarith)
  have hu := coeffU_recurrence a b hc p hn
  have hv1 := coeffV_succ a b (hc m)
  have hv2 := coeffV_succ a b (hc (m + 1))
  have hlg := coeffLambda_mul_coeffTheta_sub_coeffBeta a b p hn hcn hcn1
  have hlt := coeffAlpha_sub_coeffTheta a b c p (m + 1)
  simp only [coeffXi_apply, Nat.add_sub_cancel] at hu hlg ⊢
  rw [hv1] at hv2 ⊢
  rw [hv2]
  rw [← hlt] at hlg
  linear_combination hu + coeffV a b c m * hlg

/-- Specialization of `coeffXi_recurrence` when $0 < b < c$ and $n \ge 1$. -/
theorem coeffXi_recurrence_of_pos (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffXi a b c p (n + 1) - coeffAlpha a b c p n * coeffXi a b c p n +
        coeffBeta a b c p n * coeffXi a b c p (n - 1) =
      coeffTau c n * coeffGamma a b c p n * coeffV a b c (n - 1) :=
  coeffXi_recurrence a b (fun k ↦ by linarith [hb.trans hbc, Nat.cast_nonneg (α := ℝ) k]) p hn

/-- Shifted recurrence
$(\xi_{n + 1}(p) - \theta_n \xi_n(p)) - \lambda_n(p) (\xi_n(p) - \theta_{n - 1} \xi_{n - 1}(p)) =
\tau_n \gamma_n(p) u_{n - 1}(p)$ for $n \ge 1$ whenever $c + 1 + k \ne 0$ for all
$k \in \mathbb{N}$. -/
theorem coeffXi_shifted_recurrence (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0)
    (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (coeffXi a b c p (n + 1) - coeffTheta a b c n * coeffXi a b c p n) -
        coeffLambda a c p n *
          (coeffXi a b c p n - coeffTheta a b c (n - 1) * coeffXi a b c p (n - 1)) =
      coeffTau c n * coeffGamma a b c p n * coeffU a b c p (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hcn : ((m + 1 : ℕ) : ℝ) + c ≠ 0 := fun h ↦ hc m (by push_cast at h; linarith)
  have hcn1 : ((m + 1 : ℕ) : ℝ) + c + 1 ≠ 0 := fun h ↦ hc (m + 1) (by linarith)
  have hxi := coeffXi_recurrence a b hc p hn
  have hlg := coeffLambda_mul_coeffTheta_sub_coeffBeta a b p hn hcn hcn1
  have hlt := coeffAlpha_sub_coeffTheta a b c p (m + 1)
  have hdef := coeffXi_apply a b c p m
  simp only [Nat.add_sub_cancel] at hxi hlg ⊢
  rw [← hlt] at hlg ⊢
  linear_combination hxi + coeffXi a b c p m * hlg +
    coeffTau c (m + 1) * coeffGamma a b c p (m + 1) * hdef

/-- First-order inhomogeneous recurrence
$\eta_{n + 1}(p) - \lambda_n(p) \eta_n(p) = \tau_n \gamma_n(p) u_{n - 1}(p)$ for $n \ge 1$
whenever $c + 1 + k \ne 0$ for all $k \in \mathbb{N}$. -/
theorem coeffEta_recurrence (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + 1 + (k : ℝ) ≠ 0) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffEta a b c p (n + 1) - coeffLambda a c p n * coeffEta a b c p n =
      coeffTau c n * coeffGamma a b c p n * coeffU a b c p (n - 1) := by
  have hshift := coeffXi_shifted_recurrence a b hc p hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simpa only [coeffEta_succ, Nat.add_sub_cancel] using hshift

/-- Specialization of `coeffEta_recurrence` when $0 < b < c$ and $n \ge 1$. -/
theorem coeffEta_recurrence_of_pos (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffEta a b c p (n + 1) - coeffLambda a c p n * coeffEta a b c p n =
      coeffTau c n * coeffGamma a b c p n * coeffU a b c p (n - 1) :=
  coeffEta_recurrence a b (fun k ↦ by linarith [hb.trans hbc, Nat.cast_nonneg (α := ℝ) k]) p hn

/-- Strict positivity $\theta_n > 0$ for all $n \in \mathbb{N}$ when $a < 1$, $b > 0$, and
$c > \max\{-a, b\}$. -/
theorem coeffTheta_pos {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max (-a) b < c) (n : ℕ) :
    0 < coeffTheta a b c n := by
  rw [coeffTheta_apply]
  have hc_pos : 0 < c := hb.trans (max_lt_iff.mp hc).2
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf1 : 0 < (n : ℝ) + 1 - a := by linarith
  have hf2 : 0 < (n : ℝ) + b + 1 := by linarith
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + c + 1) := by positivity
  exact div_pos (mul_pos hf1 hf2) hden

/-- Repaired strict positivity $\lambda_n(p) > 0$ for $n \ge 2$ whenever $a + c > 0$ (`-a < c`),
$c > -1$, and $p \le 1$. -/
theorem coeffLambda_pos {a c p : ℝ} (hac : -a < c) (hc : -1 < c) (hp : p ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) : 0 < coeffLambda a c p n := by
  rw [coeffLambda_apply]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdecomp : (n : ℝ) ^ 2 + (c - 2 * p + 1) * (n : ℝ) + (a + c - p - c * p) =
      ((n : ℝ) - 2) * (n : ℝ) + 2 * (1 - p) * (n : ℝ) + (a + c) +
        ((n : ℝ) - p) * (c + 1) := by ring
  have ht1 : 0 ≤ ((n : ℝ) - 2) * (n : ℝ) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ 2 * (1 - p) * (n : ℝ) := mul_nonneg (by linarith) (by linarith)
  have ht3 : 0 < a + c := by linarith
  have ht4 : 0 < ((n : ℝ) - p) * (c + 1) := mul_pos (by linarith) (by linarith)
  have hnum : 0 < (n : ℝ) ^ 2 + (c - 2 * p + 1) * (n : ℝ) + (a + c - p - c * p) := by
    rw [hdecomp]; linarith
  have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + c + 1) := mul_pos (by linarith) (by linarith)
  exact div_pos hnum hden

/-- Strict positivity $\lambda_n(p) > 0$ for $n \ge 2$ when $b > 0$, $c > \max\{-a, b\}$, and
$p \le 1$. -/
theorem coeffLambda_pos_of_max_lt {a b c p : ℝ} (hb : 0 < b) (hc : max (-a) b < c)
    (hp : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) : 0 < coeffLambda a c p n := by
  obtain ⟨hac, hbc⟩ := max_lt_iff.mp hc
  exact coeffLambda_pos hac (by linarith) hp hn

/-- Strict positivity $\lambda_n(p) > 0$ for $n \ge 2$ when $b > 0$, $c > \max\{-a, b\}$, and
$p \in (0, 1)$. -/
theorem coeffLambda_pos_of_mem_Ioo {a b c p : ℝ} (hb : 0 < b) (hc : max (-a) b < c)
    (hp : p ∈ Set.Ioo 0 1) {n : ℕ} (hn : 2 ≤ n) : 0 < coeffLambda a c p n :=
  coeffLambda_pos_of_max_lt hb hc hp.2.le hn

/-- Counterexample evaluation $\lambda_2(3) = -3 / 5$ at $(a, c, p, n) = (0, 2, 3, 2)$. -/
theorem coeffLambda_counterexample_eval :
    coeffLambda 0 2 3 2 = -3 / 5 := by
  norm_num [coeffLambda_apply]

/-- Without an upper bound such as $p \le 1$, the positivity claim $\lambda_n(p) > 0$ for $n \ge 2$
under $a < 1$, $b > 0$, and $c > \max\{-a, b\}$ fails at $(a, b, c, p, n) = (0, 1, 2, 3, 2)$,
where $\lambda_2(3) = -3 / 5 < 0$. -/
theorem not_forall_coeffLambda_pos_without_p_le_one :
    ¬ ∀ (a b c p : ℝ) (n : ℕ),
      a < 1 → 0 < b → max (-a) b < c → 2 ≤ n → 0 < coeffLambda a c p n := by
  intro h
  have hpos := h 0 1 2 3 2 (by norm_num) (by norm_num) (by norm_num) (by omega)
  rw [coeffLambda_counterexample_eval] at hpos
  norm_num at hpos

end Papers.arxiv_2610_13699

end
