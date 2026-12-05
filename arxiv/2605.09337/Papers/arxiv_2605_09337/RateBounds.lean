module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Polynomial Contraction Sums, Tracking Exponents, and Ergodic Rate Bounds

This module formalizes the deterministic analytical rate machinery underlying the convergence-rate
analysis of adversary-robust asynchronous learning in Lean with standard axioms:

1. **Weighted contraction convolution sums and super-polynomial tail splitting**:
   the discrete linear recursion unfolding for contraction sequences $1 - \beta_k$, the
   super-polynomial decay of the homogeneous product $\prod_{k=0}^n (1 - C_b (k+1)^{-b})$ for
   $b \in (0, 1)$, and the explicit leading-plus-super-polynomial bound for
   $S_n = \sum_{i=0}^n (\prod_{k=i+1}^n (1 - \beta_k)) P_i$ with $\beta_n = C_b (n+1)^{-b}$ and
   $P_n = C_p (1+n)^{-p}$.
2. **Five-term finite-horizon tracking-error constants and mean-square tracking rates**:
   the five tracking-error constants $C_1, \dots, C_5$ and exponents $q_1, \dots, q_5$, the
   five-term finite-horizon decomposition, and the resulting polynomial tracking decay
   $\mathcal{O}((1+n)^{-\gamma})$ with $\gamma = \min_{i \in \mathcal{I}} (q_i - b)$.
3. **Discrete $p$-series partial-sum bounds, ergodic ratio bounds, and optimal rate exponents**:
   lower bounds on the polynomial step-size partial sums $S_n = \sum_{k=1}^n \alpha (k+1)^{-a}$
   for $0 < a < 1$, upper bounds on convergent ($p > 1$) and divergent ($0 < p < 1$) discrete
   $p$-series partial sums, the resulting ergodic ratio bounds with exponents
   $s_1 = \min(\gamma / 2, 1 - a)$ and $s_2 = \min(a, 1 - a)$, and the exact exponent evaluations
   for the first-order feedback model and the zeroth-order decoupled- and coupled-noise models.

## Main declarations

* `Papers.arxiv_2605_09337.contractionConvSum`: weighted contraction convolution sum
  $\sum_{i=0}^n (\prod_{k=i+1}^n (1 - \beta_k)) P_i$.
* `Papers.arxiv_2605_09337.iterate_contraction_le`: exact discrete unfolding of the linear
  contraction inequality $u_{n+1} \le (1 - \beta_n) u_n + R_n$.
* `Papers.arxiv_2605_09337.tendsto_rpow_mul_prod_one_sub_zero`: super-polynomial decay of
  $(n+1)^r \prod_{k=0}^n (1 - C_b (k+1)^{-b})$ for $C_b > 0$ and $b \in (0, 1)$.
* `Papers.arxiv_2605_09337.snLeadingBound`: explicit leading polynomial term
  $\frac{3 C_p 2^p (n+1)^b}{C_b (n+2)^p}$.
* `Papers.arxiv_2605_09337.proposition_Sn_bound`: decomposition of `contractionConvSum` into
  `snLeadingBound` plus a remainder that is $o((n+1)^{-r})$ for every $r > 0$.
* `Papers.arxiv_2605_09337.exists_const_contractionConvSum_le`: uniform polynomial
  $\mathcal{O}((1+n)^{-(p-b)})$ bound on `contractionConvSum`.
* `Papers.arxiv_2605_09337.trackingExponent`, `Papers.arxiv_2605_09337.trackingConstant`,
  `Papers.arxiv_2605_09337.trackingDriver_eq_sum_five`: the five exponents $q_1, \dots, q_5$,
  constants $C_1, \dots, C_5$, and algebraic decomposition of the finite-horizon tracking driver.
* `Papers.arxiv_2605_09337.finite_horizon_five_term_bound`: five-term finite-horizon tracking
  error bound with super-polynomial remainder.
* `Papers.arxiv_2605_09337.exists_mean_square_tracking_rate`: polynomial decay bound
  $u_n, u_{n+1} \le \widetilde{C}_1 (1+n)^{-\gamma}$ for the tracking recursion.
* `Papers.arxiv_2605_09337.stepPartialSum`: step-size partial sum $\sum_{k=1}^n \alpha_k$.
* `Papers.arxiv_2605_09337.exists_stepPartialSum_lower_bound`,
  `Papers.arxiv_2605_09337.exists_pSeries_partialSum_le_of_one_lt`,
  `Papers.arxiv_2605_09337.exists_pSeries_partialSum_le_of_lt_one`: discrete $p$-series partial
  sum lower and upper bounds.
* `Papers.arxiv_2605_09337.exists_ergodic_tracking_ratio_bound`,
  `Papers.arxiv_2605_09337.exists_ergodic_sq_step_ratio_bound`: ergodic ratio bounds with rates
  $(1+n)^{-\min(\gamma/2, 1-a)}$ and $\alpha (1+n)^{-\min(a, 1-a)}$.
* `Papers.arxiv_2605_09337.firstOrder_rate_exponents`,
  `Papers.arxiv_2605_09337.zerothOrder_decoupled_rate_exponents`,
  `Papers.arxiv_2605_09337.zerothOrder_coupled_rate_exponents`: exact exponent specializations
  for the three main convergence-rate regimes.

## Source correspondence

* `arXiv:2605.09337v1`, Appendix A, Proposition A.2 (`\label{prop:Sn_bound}`, Remark A.1, lines
  2927–3088):
  `contractionConvSum`, `snLeadingBound`, `proposition_Sn_bound`,
  `exists_const_contractionConvSum_le`.
* `arXiv:2605.09337v1`, Appendix C.1, Table 4 (`\label{tab:constants_tracking_error}`,
  lines 5447–5473), Proposition C.2 (`\label{thm:finite_horizon_alpha_beta_lambda}`, lines
  5418–5613), and Corollary C.1
  (`\label{mean square tracking raye}`, lines 5616–5637):
  `trackingExponent`, `trackingConstant`, `trackingDriver_eq_sum_five`,
  `iterate_contraction_le`, `finite_horizon_five_term_bound`,
  `exists_mean_square_tracking_rate`.
* `arXiv:2605.09337v1`, Appendix C.2–C.3, Corollary C.2 (`\label{cor:ergodic_constants}`,
  lines 5805–5968) and Proofs of Theorems 2.2 and 2.3 (lines 5971–6039):
  `stepPartialSum`, `exists_stepPartialSum_lower_bound`,
  `exists_pSeries_partialSum_le_of_one_lt`, `exists_pSeries_partialSum_le_of_lt_one`,
  `exists_ergodic_tracking_ratio_bound`, `exists_ergodic_sq_step_ratio_bound`,
  `firstOrder_rate_exponents`, `zerothOrder_decoupled_rate_exponents`,
  `zerothOrder_coupled_rate_exponents`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2605_09337

/-! ### Part 1: Weighted Contraction Convolution Sums and Super-Polynomial Tail Splitting -/

/-- The weighted contraction convolution sum
$S_n = \sum_{i=0}^n \left(\prod_{k=i+1}^n (1 - \beta_k)\right) P_i$. -/
def contractionConvSum (β P : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i

theorem contractionConvSum_def (β P : ℕ → ℝ) (n : ℕ) :
    contractionConvSum β P n =
      ∑ i ∈ Finset.range (n + 1), (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i :=
  rfl

@[simp, grind =]
theorem contractionConvSum_zero (β P : ℕ → ℝ) :
    contractionConvSum β P 0 = P 0 := by
  simp [contractionConvSum]

/-- One-step linear recurrence satisfied by `contractionConvSum`. -/
theorem contractionConvSum_succ (β P : ℕ → ℝ) (n : ℕ) :
    contractionConvSum β P (n + 1) =
      (1 - β (n + 1)) * contractionConvSum β P n + P (n + 1) := by
  rw [contractionConvSum, Finset.sum_range_succ]
  simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
  congr 1
  rw [contractionConvSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rw [Finset.prod_Ico_succ_top hi']
  ring

/-- Additivity of `contractionConvSum` in the forcing sequence `P`. -/
theorem contractionConvSum_add (β P Q : ℕ → ℝ) (n : ℕ) :
    contractionConvSum β (fun i ↦ P i + Q i) n =
      contractionConvSum β P n + contractionConvSum β Q n := by
  simp only [contractionConvSum, mul_add, Finset.sum_add_distrib]

/-- Finite-sum linearity of `contractionConvSum` in the forcing sequence. -/
theorem contractionConvSum_sum {ι : Type*} (s : Finset ι) (β : ℕ → ℝ) (P : ι → ℕ → ℝ) (n : ℕ) :
    contractionConvSum β (fun i ↦ ∑ j ∈ s, P j i) n =
      ∑ j ∈ s, contractionConvSum β (P j) n := by
  simp only [contractionConvSum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `contractionConvSum` in the forcing sequence when $\beta_k \le 1$. -/
theorem contractionConvSum_mono {β P Q : ℕ → ℝ} (hβ : ∀ k, β k ≤ 1) (hPQ : ∀ i, P i ≤ Q i)
    (n : ℕ) :
    contractionConvSum β P n ≤ contractionConvSum β Q n := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (hPQ i) ?_
  exact Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hβ k)

/-- Nonnegativity of `contractionConvSum` when $\beta_k \le 1$ and $P_i \ge 0$. -/
theorem contractionConvSum_nonneg {β P : ℕ → ℝ} (hβ : ∀ k, β k ≤ 1) (hP : ∀ i, 0 ≤ P i)
    (n : ℕ) :
    0 ≤ contractionConvSum β P n := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hP i)
  exact Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hβ k)

/-- Exact discrete unfolding of a one-step linear contraction inequality
$u_{k+1} \le (1 - \beta_k) u_k + R_k$ with $\beta_k \le 1$. -/
theorem iterate_contraction_le {u β R : ℕ → ℝ} (hβ : ∀ k, β k ≤ 1)
    (hrec : ∀ k, u (k + 1) ≤ (1 - β k) * u k + R k) (n : ℕ) :
    u (n + 1) ≤
      (∏ k ∈ Finset.range (n + 1), (1 - β k)) * u 0 + contractionConvSum β R n := by
  induction n with
  | zero =>
    simpa [contractionConvSum_zero] using hrec 0
  | succ n ih =>
    have h1 : 0 ≤ 1 - β (n + 1) := sub_nonneg.mpr (hβ (n + 1))
    calc
      u (n + 2) ≤ (1 - β (n + 1)) * u (n + 1) + R (n + 1) := hrec (n + 1)
      _ ≤ (1 - β (n + 1)) *
            ((∏ k ∈ Finset.range (n + 1), (1 - β k)) * u 0 + contractionConvSum β R n) +
            R (n + 1) := by
          gcongr
      _ = ((∏ k ∈ Finset.range (n + 1), (1 - β k)) * (1 - β (n + 1))) * u 0 +
            ((1 - β (n + 1)) * contractionConvSum β R n + R (n + 1)) := by
          ring
      _ = (∏ k ∈ Finset.range (n + 2), (1 - β k)) * u 0 +
            contractionConvSum β R (n + 1) := by
          rw [Finset.prod_range_succ (fun k ↦ 1 - β k) (n + 1), contractionConvSum_succ]

/-- The leading polynomial upper-bound term
$\frac{3 C_p 2^p (n+1)^b}{C_b (n+2)^p}$ for the contraction convolution sum. -/
noncomputable def snLeadingBound (C_b b C_p p : ℝ) (n : ℕ) : ℝ :=
  (3 * C_p * (2 : ℝ) ^ p * ((n : ℝ) + 1) ^ b) / (C_b * ((n : ℝ) + 2) ^ p)

theorem snLeadingBound_def (C_b b C_p p : ℝ) (n : ℕ) :
    snLeadingBound C_b b C_p p n =
      (3 * C_p * (2 : ℝ) ^ p * ((n : ℝ) + 1) ^ b) / (C_b * ((n : ℝ) + 2) ^ p) :=
  rfl

theorem snLeadingBound_nonneg {C_b b C_p p : ℝ} (hCb : 0 < C_b) (hCp : 0 ≤ C_p) (n : ℕ) :
    0 ≤ snLeadingBound C_b b C_p p n := by
  unfold snLeadingBound
  exact div_nonneg (by positivity) (by positivity)

/-- Pointwise polynomial comparison $(n+2)^{-p} \le (1+n)^{-p}$ for `snLeadingBound`. -/
theorem snLeadingBound_le_rpow {C_b b C_p p : ℝ} (hCb : 0 < C_b) (hCp : 0 ≤ C_p) (hp : 0 < p)
    (n : ℕ) :
    snLeadingBound C_b b C_p p n ≤
      (3 * C_p * (2 : ℝ) ^ p / C_b) * (1 + (n : ℝ)) ^ (-(p - b)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
  have hpow : ((n : ℝ) + 1) ^ p ≤ ((n : ℝ) + 2) ^ p :=
    Real.rpow_le_rpow hn1.le hn2 hp.le
  have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ p := Real.rpow_pos_of_pos hn1 p
  have hdiv :
      snLeadingBound C_b b C_p p n ≤
        (3 * C_p * (2 : ℝ) ^ p * ((n : ℝ) + 1) ^ b) / (C_b * ((n : ℝ) + 1) ^ p) := by
    unfold snLeadingBound
    refine div_le_div_of_nonneg_left (by positivity) (mul_pos hCb hpow_pos) ?_
    exact mul_le_mul_of_nonneg_left hpow hCb.le
  refine hdiv.trans_eq ?_
  have hrpow : ((n : ℝ) + 1) ^ b / ((n : ℝ) + 1) ^ p = (1 + (n : ℝ)) ^ (-(p - b)) := by
    rw [← Real.rpow_sub hn1, add_comm (1 : ℝ) (n : ℝ)]
    congr 1
    ring
  calc
    (3 * C_p * (2 : ℝ) ^ p * ((n : ℝ) + 1) ^ b) / (C_b * ((n : ℝ) + 1) ^ p)
        = (3 * C_p * (2 : ℝ) ^ p / C_b) * (((n : ℝ) + 1) ^ b / ((n : ℝ) + 1) ^ p) := by
          ring
    _ = (3 * C_p * (2 : ℝ) ^ p / C_b) * (1 + (n : ℝ)) ^ (-(p - b)) := by
          rw [hrpow]

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma div_three_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x / 3 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h1pos : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ h1pos h1
  have hsub : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have hEq : 1 - 1 / (1 + x) = x / (1 + x) := by
      field_simp [h1pos.ne']
      ring
    linarith
  have h3 : x / 3 ≤ x / (1 + x) :=
    div_le_div_of_nonneg_left hx0 h1pos (by linarith)
  exact h3.trans hsub

private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ s * Real.exp (-c * ((n : ℝ) + 1) ^ δ))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (s / δ) * Real.exp (-c * x)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / δ) c hc
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine (h1.comp h2).congr fun n ↦ ?_
  dsimp
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [← Real.rpow_mul hn, mul_div_cancel₀ s hδ.ne']

private lemma exists_threshold_beta_le_one {C_b b : ℝ} (hb0 : 0 < b) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀, C_b * ((k : ℝ) + 1) ^ (-b) ≤ 1 := by
  have hlim0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-b)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hb0).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k : ℕ ↦ C_b * ((k : ℝ) + 1) ^ (-b)) atTop (nhds 0) := by
    simpa only [mul_zero] using hlim0.const_mul C_b
  have hev : ∀ᶠ k : ℕ in atTop, C_b * ((k : ℝ) + 1) ^ (-b) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp hev with ⟨K, hK⟩
  refine ⟨max K 1, le_max_right K 1, fun k hk ↦ (hK k ((le_max_left K 1).trans hk)).le⟩

private lemma abs_prod_one_sub_beta_le {C_b b : ℝ} (hCb : 0 < C_b) (hb0 : 0 < b)
    {K₀ : ℕ} (hK₀ : ∀ k ≥ K₀, C_b * ((k : ℝ) + 1) ^ (-b) ≤ 1)
    {n i : ℕ} (hn : 2 * K₀ ≤ n) (hi : i < n - n / 2) :
    |∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b))| ≤
      (1 + C_b) ^ K₀ *
        Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)) := by
  rw [Finset.abs_prod]
  have hmid : K₀ ≤ n - n / 2 := by omega
  have hsplit :
      Finset.Ico (i + 1) (n + 1) =
        Finset.Ico (i + 1) (max (i + 1) K₀) ∪ Finset.Ico (max (i + 1) K₀) (n + 1) := by
    rw [Finset.Ico_union_Ico_eq_Ico (le_max_left _ _) (max_le (by omega) (by omega))]
  rw [hsplit, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hleft :
      ∏ k ∈ Finset.Ico (i + 1) (max (i + 1) K₀), |1 - C_b * ((k : ℝ) + 1) ^ (-b)| ≤
        (1 + C_b) ^ K₀ := by
    have hfactor :
        ∀ k ∈ Finset.Ico (i + 1) (max (i + 1) K₀),
          |1 - C_b * ((k : ℝ) + 1) ^ (-b)| ≤ 1 + C_b := by
      intro k _
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hpow : ((k : ℝ) + 1) ^ (-b) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
      have hβ_pos : 0 ≤ C_b * ((k : ℝ) + 1) ^ (-b) := by positivity
      have hβ_le : C_b * ((k : ℝ) + 1) ^ (-b) ≤ C_b := by nlinarith
      rw [abs_le]
      constructor <;> linarith
    calc
      ∏ k ∈ Finset.Ico (i + 1) (max (i + 1) K₀), |1 - C_b * ((k : ℝ) + 1) ^ (-b)|
          ≤ ∏ _k ∈ Finset.Ico (i + 1) (max (i + 1) K₀), (1 + C_b) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hfactor
      _ = (1 + C_b) ^ (max (i + 1) K₀ - (i + 1)) := by simp
      _ ≤ (1 + C_b) ^ K₀ := pow_le_pow_right₀ (by linarith) (by omega)
  have hright :
      ∏ k ∈ Finset.Ico (max (i + 1) K₀) (n + 1), |1 - C_b * ((k : ℝ) + 1) ^ (-b)| ≤
        Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)) := by
    have hfactor :
        ∀ k ∈ Finset.Ico (max (i + 1) K₀) (n + 1),
          |1 - C_b * ((k : ℝ) + 1) ^ (-b)| ≤
            Real.exp (-(C_b * ((n : ℝ) + 1) ^ (-b))) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
      have hkK : K₀ ≤ k := (le_max_right (i + 1) K₀).trans hk_lo
      have hnonneg : 0 ≤ 1 - C_b * ((k : ℝ) + 1) ^ (-b) := sub_nonneg.mpr (hK₀ k hkK)
      rw [abs_of_nonneg hnonneg]
      have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_of_lt hk_hi
      have hpow : ((n : ℝ) + 1) ^ (-b) ≤ ((k : ℝ) + 1) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hkn (by linarith)
      have hβ : C_b * ((n : ℝ) + 1) ^ (-b) ≤ C_b * ((k : ℝ) + 1) ^ (-b) :=
        mul_le_mul_of_nonneg_left hpow hCb.le
      calc
        1 - C_b * ((k : ℝ) + 1) ^ (-b) ≤ 1 - C_b * ((n : ℝ) + 1) ^ (-b) := by linarith
        _ ≤ Real.exp (-(C_b * ((n : ℝ) + 1) ^ (-b))) := one_sub_le_exp_neg _
    calc
      ∏ k ∈ Finset.Ico (max (i + 1) K₀) (n + 1), |1 - C_b * ((k : ℝ) + 1) ^ (-b)|
          ≤ ∏ _k ∈ Finset.Ico (max (i + 1) K₀) (n + 1),
              Real.exp (-(C_b * ((n : ℝ) + 1) ^ (-b))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hfactor
      _ = Real.exp
            (-(((n + 1 - max (i + 1) K₀ : ℕ) : ℝ) * (C_b * ((n : ℝ) + 1) ^ (-b)))) := by
            rw [Finset.prod_const, Nat.card_Ico, ← Real.exp_nat_mul]
            congr 1
            ring
      _ ≤ Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)) := by
            refine Real.exp_le_exp.mpr ?_
            have hcount_nat : (n + 1) ≤ 4 * (n + 1 - max (i + 1) K₀) := by omega
            have hcount : ((n : ℝ) + 1) / 4 ≤ ((n + 1 - max (i + 1) K₀ : ℕ) : ℝ) := by
              have hcast : ((n : ℝ) + 1) ≤ 4 * ((n + 1 - max (i + 1) K₀ : ℕ) : ℝ) := by
                exact_mod_cast hcount_nat
              linarith
            have hpos : 0 ≤ C_b * ((n : ℝ) + 1) ^ (-b) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcount hpos
            have hrpow :
                (((n : ℝ) + 1) / 4) * (C_b * ((n : ℝ) + 1) ^ (-b)) =
                  (C_b / 4) * ((n : ℝ) + 1) ^ (1 - b) := by
              have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              rw [Real.rpow_sub hn1, Real.rpow_one]
              have hne : ((n : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos hn1 b).ne'
              have hneg : ((n : ℝ) + 1) ^ (-b) = (((n : ℝ) + 1) ^ b)⁻¹ := Real.rpow_neg hn1.le b
              rw [hneg]
              field_simp [hne]
            linarith
  exact mul_le_mul hleft hright (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)

/-- Super-polynomial decay of the homogeneous contraction product
$(n+1)^r \prod_{k=0}^n (1 - C_b (k+1)^{-b}) \to 0$ as $n \to \infty$ for $C_b > 0$,
$b \in (0, 1)$, and every $r \in \mathbb{R}$. -/
theorem tendsto_rpow_mul_prod_one_sub_zero {C_b b : ℝ} (hCb : 0 < C_b) (hb0 : 0 < b)
    (hb1 : b < 1) (r : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) + 1) ^ r *
          ∏ k ∈ Finset.range (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b)))
      atTop (nhds 0) := by
  rcases exists_threshold_beta_le_one (C_b := C_b) hb0 with ⟨K₀, hK₀1, hK₀⟩
  have hdecay :
      Tendsto
        (fun n : ℕ ↦
          |1 - C_b| * (1 + C_b) ^ K₀ *
            (((n : ℝ) + 1) ^ r * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))))
        atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_rpow_atTop (by linarith) (by linarith) r).const_mul
        (|1 - C_b| * (1 + C_b) ^ K₀)
  refine squeeze_zero_norm' ?_ hdecay
  rw [eventually_atTop]
  refine ⟨2 * K₀, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) r)]
  have hrange :
      ∏ k ∈ Finset.range (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b)) =
        (1 - C_b) * ∏ k ∈ Finset.Ico 1 (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b)) := by
    rw [← Nat.Ico_zero_eq_range, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < n + 1)]
    simp
  rw [hrange, abs_mul]
  have hi0 : 0 < n - n / 2 := by omega
  have hprod := abs_prod_one_sub_beta_le hCb hb0 hK₀ hn hi0
  calc
    ((n : ℝ) + 1) ^ r *
        (|1 - C_b| * |∏ k ∈ Finset.Ico 1 (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b))|)
        ≤ ((n : ℝ) + 1) ^ r *
            (|1 - C_b| *
              ((1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)))) := by
          gcongr
    _ = |1 - C_b| * (1 + C_b) ^ K₀ *
          (((n : ℝ) + 1) ^ r * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
          ring

private lemma sum_Ico_high_le_snLeadingBound {C_b b C_p p : ℝ} (hCb : 0 < C_b) (hCp : 0 ≤ C_p)
    (hb0 : 0 < b) (hp : 0 < p) {K₀ : ℕ}
    (hK₀ : ∀ k ≥ K₀, C_b * ((k : ℝ) + 1) ^ (-b) ≤ 1)
    {n : ℕ} (hnK : 2 * K₀ ≤ n) (hx2 : C_b * ((n : ℝ) + 1) ^ (-b) ≤ 2) :
    ∑ i ∈ Finset.Ico (n - n / 2) (n + 1),
        (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b))) *
          (C_p * (1 + (i : ℝ)) ^ (-p)) ≤
      snLeadingBound C_b b C_p p n := by
  let x := C_b * ((n : ℝ) + 1) ^ (-b)
  have hx_pos : 0 < x := by positivity
  let q := Real.exp (-x)
  have hq_pos : 0 < q := Real.exp_pos (-x)
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm :
      ∀ i ∈ Finset.Ico (n - n / 2) (n + 1),
        (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b))) *
            (C_p * (1 + (i : ℝ)) ^ (-p)) ≤
          (C_p * (2 : ℝ) ^ p / ((n : ℝ) + 2) ^ p) * q ^ (n - i) := by
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hi_lo, hi_hi⟩
    have hprod_le :
        ∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b)) ≤ q ^ (n - i) := by
      have hfactor :
          ∀ k ∈ Finset.Ico (i + 1) (n + 1), 1 - C_b * ((k : ℝ) + 1) ^ (-b) ≤ q := by
        intro k hk
        have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2
        have hpow : ((n : ℝ) + 1) ^ (-b) ≤ ((k : ℝ) + 1) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hkn (by linarith)
        have hβ : x ≤ C_b * ((k : ℝ) + 1) ^ (-b) :=
          mul_le_mul_of_nonneg_left hpow hCb.le
        exact (sub_le_sub_left hβ 1).trans (one_sub_le_exp_neg x)
      calc
        ∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b))
            ≤ ∏ _k ∈ Finset.Ico (i + 1) (n + 1), q := by
              refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) hfactor
              have hkK : K₀ ≤ k := by
                have := (Finset.mem_Ico.mp hk).1
                omega
              exact sub_nonneg.mpr (hK₀ k hkK)
        _ = q ^ (n - i) := by
              rw [Finset.prod_const, Nat.card_Ico]
              congr 1
              omega
    have hi_half : ((n : ℝ) + 2) / 2 ≤ 1 + (i : ℝ) := by
      have hnat : n + 2 ≤ 2 * (1 + i) := by omega
      have hcast : (n : ℝ) + 2 ≤ 2 * (1 + (i : ℝ)) := by exact_mod_cast hnat
      linarith
    have hP_le : C_p * (1 + (i : ℝ)) ^ (-p) ≤ C_p * (2 : ℝ) ^ p / ((n : ℝ) + 2) ^ p := by
      have hhalf_pos : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
      have hrpow_le : (1 + (i : ℝ)) ^ (-p) ≤ (((n : ℝ) + 2) / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hhalf_pos hi_half (by linarith)
      have hrewrite :
          C_p * (((n : ℝ) + 2) / 2) ^ (-p) = C_p * (2 : ℝ) ^ p / ((n : ℝ) + 2) ^ p := by
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul,
          ← Real.rpow_neg (by positivity), neg_neg, Real.rpow_neg (by positivity)]
        ring
      exact (mul_le_mul_of_nonneg_left hrpow_le hCp).trans_eq hrewrite
    exact (mul_le_mul hprod_le hP_le (by positivity) (pow_nonneg hq_pos.le _)).trans_eq
      (mul_comm _ _)
  have hsum_q :
      ∑ i ∈ Finset.Ico (n - n / 2) (n + 1), q ^ (n - i) ≤ 1 / (1 - q) := by
    have hbij :
        ∑ i ∈ Finset.Ico (n - n / 2) (n + 1), q ^ (n - i) =
          ∑ m ∈ Finset.range (n / 2 + 1), q ^ m := by
      refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨_, _⟩
        rw [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ hEq
        have := (Finset.mem_Ico.mp hi₁).2
        have := (Finset.mem_Ico.mp hi₂).2
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨n - m, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro _ _
        rfl
    rw [hbij, geom_sum_eq hq_lt_one.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
    have hEq : (q ^ (n / 2 + 1) - 1) / (q - 1) = (1 - q ^ (n / 2 + 1)) / (1 - q) := by
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne
      field_simp [hne, h1q.ne']
      ring
    rw [hEq]
    refine div_le_div_of_nonneg_right ?_ h1q.le
    linarith [pow_nonneg hq_pos.le (n / 2 + 1)]
  have h1q_inv : 1 / (1 - q) ≤ 3 * ((n : ℝ) + 1) ^ b / C_b := by
    have hx3 : x / 3 ≤ 1 - q := div_three_le_one_sub_exp_neg hx_pos.le hx2
    have hinv : 1 / (1 - q) ≤ 1 / (x / 3) :=
      one_div_le_one_div_of_le (by linarith) hx3
    refine hinv.trans_eq ?_
    dsimp [x]
    rw [Real.rpow_neg (by positivity)]
    have hn_ne : ((n : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) b).ne'
    field_simp [hCb.ne', hn_ne]
  calc
    ∑ i ∈ Finset.Ico (n - n / 2) (n + 1),
        (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - C_b * ((k : ℝ) + 1) ^ (-b))) *
          (C_p * (1 + (i : ℝ)) ^ (-p))
        ≤ ∑ i ∈ Finset.Ico (n - n / 2) (n + 1),
            (C_p * (2 : ℝ) ^ p / ((n : ℝ) + 2) ^ p) * q ^ (n - i) :=
          Finset.sum_le_sum hterm
    _ = (C_p * (2 : ℝ) ^ p / ((n : ℝ) + 2) ^ p) *
          ∑ i ∈ Finset.Ico (n - n / 2) (n + 1), q ^ (n - i) := by
          rw [← Finset.mul_sum]
    _ ≤ (C_p * (2 : ℝ) ^ p / ((n : ℝ) + 2) ^ p) * (3 * ((n : ℝ) + 1) ^ b / C_b) := by
          refine mul_le_mul_of_nonneg_left (hsum_q.trans h1q_inv) (by positivity)
    _ = snLeadingBound C_b b C_p p n := by
          unfold snLeadingBound
          ring

/-- Decomposition of the weighted contraction convolution sum
$S_n = \sum_{i=0}^n (\prod_{k=i+1}^n (1 - \beta_k)) P_i$ for $\beta_k = C_b (k+1)^{-b}$ and
$P_i = C_p (1+i)^{-p}$ ($C_b > 0$, $C_p \ge 0$, $b \in (0, 1)$, $p > 0$) into the explicit
leading polynomial bound $\frac{3 C_p 2^p (n+1)^b}{C_b (n+2)^p}$ plus a nonnegative remainder
sequence that is $o((n+1)^{-r})$ for every $r > 0$. -/
theorem proposition_Sn_bound {C_b b C_p p : ℝ} (hCb : 0 < C_b) (hCp : 0 ≤ C_p)
    (hb0 : 0 < b) (hb1 : b < 1) (hp : 0 < p) :
    ∃ rem : ℕ → ℝ,
      (∀ n, 0 ≤ rem n) ∧
      (∀ n,
        contractionConvSum
          (fun k ↦ C_b * ((k : ℝ) + 1) ^ (-b))
          (fun k ↦ C_p * (1 + (k : ℝ)) ^ (-p)) n ≤
            snLeadingBound C_b b C_p p n + rem n) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * rem n) atTop (nhds 0)) := by
  let β : ℕ → ℝ := fun k ↦ C_b * ((k : ℝ) + 1) ^ (-b)
  let P : ℕ → ℝ := fun k ↦ C_p * (1 + (k : ℝ)) ^ (-p)
  let rem : ℕ → ℝ := fun n ↦ max 0 (contractionConvSum β P n - snLeadingBound C_b b C_p p n)
  refine ⟨rem, fun n ↦ le_max_left 0 _, fun n ↦ ?_, fun r _hr ↦ ?_⟩
  · have hsub : contractionConvSum β P n - snLeadingBound C_b b C_p p n ≤ rem n :=
      le_max_right 0 _
    linarith
  · rcases exists_threshold_beta_le_one (C_b := C_b) hb0 with ⟨K₀, _hK₀1, hK₀⟩
    have hdecay0 :
        Tendsto
          (fun n : ℕ ↦
            ((n : ℝ) + 1) ^ (r + 1) * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)))
          atTop (nhds 0) :=
      tendsto_rpow_mul_exp_neg_rpow_atTop (by linarith) (by linarith) (r + 1)
    have hdecay :
        Tendsto
          (fun n : ℕ ↦
            C_p * (1 + C_b) ^ K₀ *
              (((n : ℝ) + 1) ^ (r + 1) * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))))
          atTop (nhds 0) := by
      simpa only [mul_zero] using hdecay0.const_mul (C_p * (1 + C_b) ^ K₀)
    refine squeeze_zero_norm' ?_ hdecay
    rw [eventually_atTop]
    refine ⟨2 * K₀, fun n hn ↦ ?_⟩
    have hrem_nonneg : 0 ≤ rem n := le_max_left 0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hrem_nonneg)]
    have hsplit :
        contractionConvSum β P n =
          (∑ i ∈ Finset.Ico 0 (n - n / 2),
              (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i) +
            ∑ i ∈ Finset.Ico (n - n / 2) (n + 1),
              (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i := by
      rw [contractionConvSum, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
    have hx1 : C_b * ((n : ℝ) + 1) ^ (-b) ≤ 2 := by
      have hK : K₀ ≤ n := by omega
      linarith [hK₀ n hK]
    have hhigh := sum_Ico_high_le_snLeadingBound hCb hCp hb0 hp hK₀ hn hx1
    have hlow :
        ∑ i ∈ Finset.Ico 0 (n - n / 2),
            (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i ≤
          ((n : ℝ) + 1) *
            (C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
      have hterm :
          ∀ i ∈ Finset.Ico 0 (n - n / 2),
            (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i ≤
              C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)) := by
        intro i hi
        have hi_lt : i < n - n / 2 := (Finset.mem_Ico.mp hi).2
        have hPi_nonneg : 0 ≤ P i := by
          dsimp [P]
          positivity
        have hPi_le : P i ≤ C_p := by
          dsimp [P]
          have h1i : (1 : ℝ) ≤ 1 + (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hrpow : (1 + (i : ℝ)) ^ (-p) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos h1i (by linarith)
          nlinarith
        have hprod := abs_prod_one_sub_beta_le hCb hb0 hK₀ hn hi_lt
        calc
          (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i
              ≤ |∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)| * C_p :=
                mul_le_mul (le_abs_self _) hPi_le hPi_nonneg (abs_nonneg _)
          _ ≤ ((1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) * C_p :=
                mul_le_mul_of_nonneg_right hprod hCp
          _ = C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)) := by
                ring
      calc
        ∑ i ∈ Finset.Ico 0 (n - n / 2),
            (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β k)) * P i
            ≤ ∑ _i ∈ Finset.Ico 0 (n - n / 2),
                (C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) :=
              Finset.sum_le_sum hterm
        _ = ((n - n / 2 : ℕ) : ℝ) *
              (C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
              simp
        _ ≤ ((n : ℝ) + 1) *
              (C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : n - n / 2 ≤ n + 1 := by omega
              exact_mod_cast hle
    have hrem_le :
        rem n ≤
          ((n : ℝ) + 1) *
            (C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
      refine max_le (by positivity) ?_
      linarith
    have hpow1 : ((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (r + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc
      ((n : ℝ) + 1) ^ r * rem n
          ≤ ((n : ℝ) + 1) ^ r *
              (((n : ℝ) + 1) *
                (C_p * (1 + C_b) ^ K₀ * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b)))) :=
            mul_le_mul_of_nonneg_left hrem_le (by positivity)
      _ = C_p * (1 + C_b) ^ K₀ *
            ((((n : ℝ) + 1) ^ r * ((n : ℝ) + 1)) *
              Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
            ring
      _ = C_p * (1 + C_b) ^ K₀ *
            (((n : ℝ) + 1) ^ (r + 1) * Real.exp (-(C_b / 4) * ((n : ℝ) + 1) ^ (1 - b))) := by
            rw [hpow1]

private lemma exists_pos_const_le_rpow_of_tendsto_zero {a : ℕ → ℝ} {s : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (max s 1) * a n) atTop (nhds 0)) :
    ∃ M > 0, ∀ n : ℕ, a n ≤ M * (1 + (n : ℝ)) ^ (-s) := by
  let r := max s 1
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ r * a n
  have hev : ∀ᶠ n : ℕ in atTop, g n < 1 := ha.eventually (gt_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  let M : ℝ := 1 + ∑ k ∈ Finset.range N₀, |g k|
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N₀, |g k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M, by linarith, fun n ↦ ?_⟩
  have hgn : g n ≤ M := by
    by_cases hn : n < N₀
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
      have h1 : g n ≤ |g n| := le_abs_self _
      have h2 : |g n| ≤ ∑ k ∈ Finset.range N₀, |g k| :=
        Finset.single_le_sum (f := fun k ↦ |g k|) (fun _ _ ↦ abs_nonneg _) hmem
      linarith
    · have h1 : g n ≤ 1 := (hN₀ n (not_lt.mp hn)).le
      linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have han : a n ≤ M * ((n : ℝ) + 1) ^ (-r) := by
    have hmul := mul_le_mul_of_nonneg_right hgn (Real.rpow_pos_of_pos hn_pos (-r)).le
    have hcancel : g n * ((n : ℝ) + 1) ^ (-r) = a n := by
      dsimp [g]
      rw [mul_right_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hrpow : ((n : ℝ) + 1) ^ (-r) ≤ (1 + (n : ℝ)) ^ (-s) := by
    rw [add_comm (1 : ℝ) (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left s 1))
  exact han.trans (mul_le_mul_of_nonneg_left hrpow (by linarith))

/-- Uniform polynomial decay bound $S_n \le C (1+n)^{-(p-b)}$ for the weighted contraction
convolution sum with $\beta_k = C_b (k+1)^{-b}$ and $P_k = C_p (1+k)^{-p}$. -/
theorem exists_const_contractionConvSum_le {C_b b C_p p : ℝ} (hCb : 0 < C_b) (hCp : 0 ≤ C_p)
    (hb0 : 0 < b) (hb1 : b < 1) (hp : 0 < p) :
    ∃ C > 0, ∀ n : ℕ,
      contractionConvSum
        (fun k ↦ C_b * ((k : ℝ) + 1) ^ (-b))
        (fun k ↦ C_p * (1 + (k : ℝ)) ^ (-p)) n ≤
          C * (1 + (n : ℝ)) ^ (-(p - b)) := by
  rcases proposition_Sn_bound hCb hCp hb0 hb1 hp with ⟨rem, _hrem_nonneg, hSn, hrem_tendsto⟩
  have hmax : (0 : ℝ) < max (p - b) (1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases exists_pos_const_le_rpow_of_tendsto_zero (s := p - b)
      (hrem_tendsto (max (p - b) (1 : ℝ)) hmax) with ⟨M, hM, hrem_le⟩
  refine ⟨3 * C_p * (2 : ℝ) ^ p / C_b + M, by positivity, fun n ↦ ?_⟩
  have hlead := snLeadingBound_le_rpow (b := b) hCb hCp hp n
  have hrem := hrem_le n
  calc
    contractionConvSum
        (fun k ↦ C_b * ((k : ℝ) + 1) ^ (-b))
        (fun k ↦ C_p * (1 + (k : ℝ)) ^ (-p)) n
        ≤ snLeadingBound C_b b C_p p n + rem n := hSn n
    _ ≤ (3 * C_p * (2 : ℝ) ^ p / C_b) * (1 + (n : ℝ)) ^ (-(p - b)) +
          M * (1 + (n : ℝ)) ^ (-(p - b)) := add_le_add hlead hrem
    _ = (3 * C_p * (2 : ℝ) ^ p / C_b + M) * (1 + (n : ℝ)) ^ (-(p - b)) := by ring

/-! ### Part 2: Five-Term Finite-Horizon Tracking Decomposition and Mean-Square Tracking Rate -/

/-- The five exponents $q_1, \dots, q_5$ appearing in the finite-horizon tracking-error bound,
indexed by `Fin 5`:
* `0`: $q_1 = 2b - 2p$
* `1`: $q_2 = b + 2p$
* `2`: $q_3 = 2a$
* `3`: $q_4 = 2b$
* `4`: $q_5 = 2a - b$. -/
def trackingExponent (a b p : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 2 * b - 2 * p
  | ⟨1, _⟩ => b + 2 * p
  | ⟨2, _⟩ => 2 * a
  | ⟨3, _⟩ => 2 * b
  | ⟨4, _⟩ => 2 * a - b

@[simp, grind =]
theorem trackingExponent_zero (a b p : ℝ) : trackingExponent a b p 0 = 2 * b - 2 * p := rfl

@[simp, grind =]
theorem trackingExponent_one (a b p : ℝ) : trackingExponent a b p 1 = b + 2 * p := rfl

@[simp, grind =]
theorem trackingExponent_two (a b p : ℝ) : trackingExponent a b p 2 = 2 * a := rfl

@[simp, grind =]
theorem trackingExponent_three (a b p : ℝ) : trackingExponent a b p 3 = 2 * b := rfl

@[simp, grind =]
theorem trackingExponent_four (a b p : ℝ) : trackingExponent a b p 4 = 2 * a - b := rfl

/-- The five constants $C_1, \dots, C_5$ appearing in the finite-horizon tracking-error bound,
indexed by `Fin 5`:
* `0`: $C_1 = 2 K_3 \beta^2 / \lambda^2$
* `1`: $C_2 = \beta K_1^2 \lambda^2 / c_2$
* `2`: $C_3 = (2 L^2 \bar{A}^2 K_5^2 + C_D \mathbb{E}[\tau^2]) \alpha^2$
* `3`: $C_4 = 2 K_4 \beta^2$
* `4`: $C_5 = 4 \bar{A}^2 L^2 K_5^2 \alpha^2 / \beta$. -/
noncomputable def trackingConstant (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ) :
    Fin 5 → ℝ
  | ⟨0, _⟩ => 2 * K3 * β ^ 2 / lam ^ 2
  | ⟨1, _⟩ => β * K1 ^ 2 * lam ^ 2 / c2
  | ⟨2, _⟩ => (2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + CD * E_tau_sq) * α ^ 2
  | ⟨3, _⟩ => 2 * K4 * β ^ 2
  | ⟨4, _⟩ => 4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α ^ 2 / β

@[simp, grind =]
theorem trackingConstant_zero (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ) :
    trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam 0 =
      2 * K3 * β ^ 2 / lam ^ 2 :=
  rfl

@[simp, grind =]
theorem trackingConstant_one (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ) :
    trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam 1 =
      β * K1 ^ 2 * lam ^ 2 / c2 :=
  rfl

@[simp, grind =]
theorem trackingConstant_two (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ) :
    trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam 2 =
      (2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + CD * E_tau_sq) * α ^ 2 :=
  rfl

@[simp, grind =]
theorem trackingConstant_three (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ) :
    trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam 3 =
      2 * K4 * β ^ 2 :=
  rfl

@[simp, grind =]
theorem trackingConstant_four (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ) :
    trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam 4 =
      4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α ^ 2 / β :=
  rfl

/-- Nonnegativity of the five tracking constants under nonnegative model parameters. -/
theorem trackingConstant_nonneg {K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam : ℝ}
    (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hc2 : 0 < c2) (hCD : 0 ≤ CD) (hEtau : 0 ≤ E_tau_sq)
    (hβ : 0 < β) (j : Fin 5) :
    0 ≤ trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam j := by
  fin_cases j <;> simp only [trackingConstant] <;> positivity

/-- Algebraic identity decomposing the per-step tracking driver $\widetilde{R}_n$ under polynomial
step-size schedules $\beta_n = \beta (1+n)^{-b}$, $\alpha_n = \alpha (1+n)^{-a}$,
$\lambda_n = \lambda (1+n)^{-p}$ into the five power-law terms
$\sum_{j=1}^5 C_j (1+n)^{-q_j}$. -/
theorem trackingDriver_eq_sum_five
    (K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam a b p : ℝ) (n : ℕ) :
    let β_n := β * (1 + (n : ℝ)) ^ (-b)
    let α_n := α * (1 + (n : ℝ)) ^ (-a)
    let lam_n := lam * (1 + (n : ℝ)) ^ (-p)
    2 * K3 * β_n ^ 2 / lam_n ^ 2 +
      β_n * K1 ^ 2 * lam_n ^ 2 / c2 +
      2 * α_n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 +
      2 * K4 * β_n ^ 2 +
      4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α_n ^ 2 / β_n +
      CD * E_tau_sq * α_n ^ 2 =
      ∑ j : Fin 5,
        trackingConstant K1 K3 K4 K5 L A_bar c2 CD E_tau_sq α β lam j *
          (1 + (n : ℝ)) ^ (-trackingExponent a b p j) := by
  dsimp only
  rw [Fin.sum_univ_five]
  simp only [trackingConstant_zero, trackingConstant_one, trackingConstant_two,
    trackingConstant_three, trackingConstant_four, trackingExponent_zero, trackingExponent_one,
    trackingExponent_two, trackingExponent_three, trackingExponent_four]
  have hn : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hpow2 (x : ℝ) : ((1 + (n : ℝ)) ^ x) ^ 2 = (1 + (n : ℝ)) ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    ring_nf
  have h1 :
      2 * K3 * (β * (1 + (n : ℝ)) ^ (-b)) ^ 2 / (lam * (1 + (n : ℝ)) ^ (-p)) ^ 2 =
        (2 * K3 * β ^ 2 / lam ^ 2) * (1 + (n : ℝ)) ^ (-(2 * b - 2 * p)) := by
    rw [mul_pow, mul_pow, hpow2 (-b), hpow2 (-p)]
    have hdiv :
        (1 + (n : ℝ)) ^ (2 * -b) / (1 + (n : ℝ)) ^ (2 * -p) =
          (1 + (n : ℝ)) ^ (-(2 * b - 2 * p)) := by
      rw [← Real.rpow_sub hn]
      congr 1
      ring
    calc
      2 * K3 * (β ^ 2 * (1 + (n : ℝ)) ^ (2 * -b)) / (lam ^ 2 * (1 + (n : ℝ)) ^ (2 * -p))
          = (2 * K3 * β ^ 2 / lam ^ 2) *
              ((1 + (n : ℝ)) ^ (2 * -b) / (1 + (n : ℝ)) ^ (2 * -p)) := by
            ring
      _ = (2 * K3 * β ^ 2 / lam ^ 2) * (1 + (n : ℝ)) ^ (-(2 * b - 2 * p)) := by
            rw [hdiv]
  have h2 :
      (β * (1 + (n : ℝ)) ^ (-b)) * K1 ^ 2 * (lam * (1 + (n : ℝ)) ^ (-p)) ^ 2 / c2 =
        (β * K1 ^ 2 * lam ^ 2 / c2) * (1 + (n : ℝ)) ^ (-(b + 2 * p)) := by
    rw [mul_pow, hpow2 (-p)]
    have hmul :
        (1 + (n : ℝ)) ^ (-b) * (1 + (n : ℝ)) ^ (2 * -p) = (1 + (n : ℝ)) ^ (-(b + 2 * p)) := by
      rw [← Real.rpow_add hn]
      congr 1
      ring
    calc
      (β * (1 + (n : ℝ)) ^ (-b)) * K1 ^ 2 * (lam ^ 2 * (1 + (n : ℝ)) ^ (2 * -p)) / c2
          = (β * K1 ^ 2 * lam ^ 2 / c2) *
              ((1 + (n : ℝ)) ^ (-b) * (1 + (n : ℝ)) ^ (2 * -p)) := by
            ring
      _ = (β * K1 ^ 2 * lam ^ 2 / c2) * (1 + (n : ℝ)) ^ (-(b + 2 * p)) := by
            rw [hmul]
  have h3a :
      (α * (1 + (n : ℝ)) ^ (-a)) ^ 2 = α ^ 2 * (1 + (n : ℝ)) ^ (-(2 * a)) := by
    rw [mul_pow, hpow2 (-a)]
    congr 2
    ring
  have h4 :
      2 * K4 * (β * (1 + (n : ℝ)) ^ (-b)) ^ 2 =
        (2 * K4 * β ^ 2) * (1 + (n : ℝ)) ^ (-(2 * b)) := by
    rw [mul_pow, hpow2 (-b)]
    have : 2 * -b = -(2 * b) := by ring
    rw [this]
    ring
  have h5 :
      4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (α * (1 + (n : ℝ)) ^ (-a)) ^ 2 /
          (β * (1 + (n : ℝ)) ^ (-b)) =
        (4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α ^ 2 / β) * (1 + (n : ℝ)) ^ (-(2 * a - b)) := by
    rw [h3a]
    have hdiv :
        (1 + (n : ℝ)) ^ (-(2 * a)) / (1 + (n : ℝ)) ^ (-b) =
          (1 + (n : ℝ)) ^ (-(2 * a - b)) := by
      rw [← Real.rpow_sub hn]
      congr 1
      ring
    calc
      4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (α ^ 2 * (1 + (n : ℝ)) ^ (-(2 * a))) /
          (β * (1 + (n : ℝ)) ^ (-b))
          = (4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α ^ 2 / β) *
              ((1 + (n : ℝ)) ^ (-(2 * a)) / (1 + (n : ℝ)) ^ (-b)) := by
            ring
      _ = (4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α ^ 2 / β) * (1 + (n : ℝ)) ^ (-(2 * a - b)) := by
            rw [hdiv]
  rw [h1, h2, h4, h5, h3a]
  ring

/-- Five-term finite-horizon tracking-error bound: if $u_{n+1} \le (1 - \beta (1+n)^{-b}) u_n +
\sum_{j=1}^5 C_j (1+n)^{-q_j}$ with $u_0 \le \mathcal{E}$, $\beta > 0$, $b \in (0, 1)$,
$C_j \ge 0$, and $q_j > 0$, then
$u_{n+1} \le (\prod_{k=0}^n (1 - \beta_k)) \mathcal{E} +
\sum_{j=1}^5 \frac{3 C_j 2^{q_j} (n+1)^b}{\beta (n+2)^{q_j}} + o((n+1)^{-r})$ for all $r > 0$. -/
theorem finite_horizon_five_term_bound {u : ℕ → ℝ} {E0 β b : ℝ} {C q : Fin 5 → ℝ}
    (hu0 : u 0 ≤ E0) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1)
    (hC : ∀ j : Fin 5, 0 ≤ C j) (hq : ∀ j : Fin 5, 0 < q j)
    (hβ_le : ∀ k : ℕ, β * (1 + (k : ℝ)) ^ (-b) ≤ 1)
    (hrec : ∀ n : ℕ,
      u (n + 1) ≤
        (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
          ∑ j : Fin 5, C j * (1 + (n : ℝ)) ^ (-q j)) :
    ∃ rem : ℕ → ℝ,
      (∀ n, 0 ≤ rem n) ∧
      (∀ n,
        u (n + 1) ≤
          (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0 +
            ∑ j : Fin 5,
              (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
                (β * ((n : ℝ) + 2) ^ (q j)) +
            rem n) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * rem n) atTop (nhds 0)) := by
  have hcomp :
      ∀ j : Fin 5,
        ∃ rem_j : ℕ → ℝ,
          (∀ n, 0 ≤ rem_j n) ∧
          (∀ n,
            contractionConvSum
              (fun k ↦ β * ((k : ℝ) + 1) ^ (-b))
              (fun k ↦ C j * (1 + (k : ℝ)) ^ (-q j)) n ≤
                snLeadingBound β b (C j) (q j) n + rem_j n) ∧
          (∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * rem_j n) atTop (nhds 0)) :=
    fun j ↦ proposition_Sn_bound hβ (hC j) hb0 hb1 (hq j)
  choose rem_j hrem_nonneg hrem_bound hrem_tendsto using hcomp
  refine ⟨fun n ↦ ∑ j : Fin 5, rem_j j n,
    fun n ↦ Finset.sum_nonneg fun j _ ↦ hrem_nonneg j n, fun n ↦ ?_, fun r hr ↦ ?_⟩
  · have hiter := iterate_contraction_le hβ_le hrec n
    have hprod_nonneg :
        0 ≤ ∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b)) :=
      Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hβ_le k)
    have h0 :
        (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * u 0 ≤
          (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0 :=
      mul_le_mul_of_nonneg_left hu0 hprod_nonneg
    have hconv_eq :
        contractionConvSum
            (fun k ↦ β * (1 + (k : ℝ)) ^ (-b))
            (fun i ↦ ∑ j : Fin 5, C j * (1 + (i : ℝ)) ^ (-q j)) n =
          ∑ j : Fin 5,
            contractionConvSum
              (fun k ↦ β * ((k : ℝ) + 1) ^ (-b))
              (fun i ↦ C j * (1 + (i : ℝ)) ^ (-q j)) n := by
      rw [contractionConvSum_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext k
      rw [add_comm (1 : ℝ) (k : ℝ)]
    have hsum_le :
        (∑ j : Fin 5,
            contractionConvSum
              (fun k ↦ β * ((k : ℝ) + 1) ^ (-b))
              (fun i ↦ C j * (1 + (i : ℝ)) ^ (-q j)) n) ≤
          (∑ j : Fin 5,
              (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
                (β * ((n : ℝ) + 2) ^ (q j))) +
            ∑ j : Fin 5, rem_j j n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hrem_bound j n
    linarith
  · have hsum :
        (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * ∑ j : Fin 5, rem_j j n) =
          fun n : ℕ ↦ ∑ j : Fin 5, ((n : ℝ) + 1) ^ r * rem_j j n := by
      ext n
      rw [Finset.mul_sum]
    rw [hsum]
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hrem_tendsto j r hr

/-- Polynomial mean-square tracking rate: if $q_j - b \ge \gamma > 0$ for every active term with
$C_j > 0$, then there exists $\widetilde{C}_1 > 0$ such that
$u_n \le \widetilde{C}_1 (1+n)^{-\gamma}$ and $u_{n+1} \le \widetilde{C}_1 (1+n)^{-\gamma}$ for
all $n \ge 0$. -/
theorem exists_mean_square_tracking_rate {u : ℕ → ℝ} {E0 β b γ : ℝ} {C q : Fin 5 → ℝ}
    (hu0 : u 0 ≤ E0) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1)
    (hC : ∀ j : Fin 5, 0 ≤ C j) (hq : ∀ j : Fin 5, 0 < q j)
    (hβ_le : ∀ k : ℕ, β * (1 + (k : ℝ)) ^ (-b) ≤ 1)
    (hrec : ∀ n : ℕ,
      u (n + 1) ≤
        (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
          ∑ j : Fin 5, C j * (1 + (n : ℝ)) ^ (-q j))
    (hγ : 0 < γ) (hγ_le : ∀ j : Fin 5, 0 < C j → γ ≤ q j - b) :
    ∃ C_tilde > 0, ∀ n : ℕ,
      u n ≤ C_tilde * (1 + (n : ℝ)) ^ (-γ) ∧
        u (n + 1) ≤ C_tilde * (1 + (n : ℝ)) ^ (-γ) := by
  rcases finite_horizon_five_term_bound hu0 hβ hb0 hb1 hC hq hβ_le hrec with
    ⟨rem, _hrem_nonneg, hu_bound, hrem_tendsto⟩
  have hmax : (0 : ℝ) < max γ (1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hhom_tendsto :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) + 1) ^ (max γ (1 : ℝ)) *
            ((∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0))
        atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_prod_one_sub_zero hβ hb0 hb1 (max γ (1 : ℝ))
    have h2 :
        Tendsto
          (fun n : ℕ ↦
            (((n : ℝ) + 1) ^ (max γ (1 : ℝ)) *
              ∏ k ∈ Finset.range (n + 1), (1 - β * ((k : ℝ) + 1) ^ (-b))) * E0)
          atTop (nhds 0) := by
      simpa only [zero_mul] using h1.mul_const E0
    refine h2.congr fun n ↦ ?_
    have hprod_eq :
        (∏ k ∈ Finset.range (n + 1), (1 - β * ((k : ℝ) + 1) ^ (-b))) =
          ∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [add_comm (k : ℝ) (1 : ℝ)]
    rw [hprod_eq, mul_assoc]
  rcases exists_pos_const_le_rpow_of_tendsto_zero (s := γ) hhom_tendsto with ⟨M₀, hM₀, hhom_le⟩
  rcases exists_pos_const_le_rpow_of_tendsto_zero (s := γ)
      (hrem_tendsto (max γ (1 : ℝ)) hmax) with ⟨M_rem, hM_rem, hrem_le⟩
  let C_lead : ℝ := ∑ j : Fin 5, 3 * C j * (2 : ℝ) ^ (q j) / β
  have hC_lead_nonneg : 0 ≤ C_lead := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have := hC j
    positivity
  let C₁ : ℝ := M₀ + C_lead + M_rem
  have hC₁_pos : 0 < C₁ := by linarith
  have hu_succ : ∀ n : ℕ, u (n + 1) ≤ C₁ * (1 + (n : ℝ)) ^ (-γ) := by
    intro n
    have hsum_lead :
        (∑ j : Fin 5,
            (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
              (β * ((n : ℝ) + 2) ^ (q j))) ≤
          C_lead * (1 + (n : ℝ)) ^ (-γ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hC j) with hCj0 | hCj_pos
      · simp [← hCj0]
      · have h1 := snLeadingBound_le_rpow (b := b) hβ (hC j) (hq j) n
        have hn1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hrpow : (1 + (n : ℝ)) ^ (-(q j - b)) ≤ (1 + (n : ℝ)) ^ (-γ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (hγ_le j hCj_pos))
        exact h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
    calc
      u (n + 1)
          ≤ (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0 +
              (∑ j : Fin 5,
                (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
                  (β * ((n : ℝ) + 2) ^ (q j))) +
              rem n := hu_bound n
      _ ≤ M₀ * (1 + (n : ℝ)) ^ (-γ) +
            C_lead * (1 + (n : ℝ)) ^ (-γ) +
            M_rem * (1 + (n : ℝ)) ^ (-γ) :=
          add_le_add (add_le_add (hhom_le n) hsum_lead) (hrem_le n)
      _ = C₁ * (1 + (n : ℝ)) ^ (-γ) := by
          dsimp [C₁]
          ring
  let C_tilde : ℝ := max E0 1 + (2 : ℝ) ^ γ * C₁
  have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ.le
  have hC₁_le : C₁ ≤ C_tilde := by
    have : 0 ≤ max E0 1 := le_trans zero_le_one (le_max_right E0 1)
    nlinarith
  refine ⟨C_tilde, by linarith, fun n ↦ ⟨?_, ?_⟩⟩
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
      have hE0 : E0 ≤ max E0 1 := le_max_left E0 1
      have : 0 ≤ (2 : ℝ) ^ γ * C₁ := by positivity
      linarith
    | succ m =>
      have hm := hu_succ m
      have hratio : (1 + (m : ℝ)) ^ (-γ) ≤ (2 : ℝ) ^ γ * (1 + ((m + 1 : ℕ) : ℝ)) ^ (-γ) := by
        have hle : (1 + ((m + 1 : ℕ) : ℝ)) / 2 ≤ 1 + (m : ℝ) := by
          push_cast
          linarith
        have hrpow :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith : -γ ≤ 0)
        refine hrpow.trans_eq ?_
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul,
          ← Real.rpow_neg (by positivity), neg_neg]
      calc
        u (m + 1) ≤ C₁ * (1 + (m : ℝ)) ^ (-γ) := hm
        _ ≤ C₁ * ((2 : ℝ) ^ γ * (1 + ((m + 1 : ℕ) : ℝ)) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left hratio hC₁_pos.le
        _ ≤ C_tilde * (1 + ((m + 1 : ℕ) : ℝ)) ^ (-γ) := by
              have hmax_nonneg : 0 ≤ max E0 1 := le_trans zero_le_one (le_max_right E0 1)
              have hrpow_nonneg : 0 ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ (-γ) := by positivity
              dsimp [C_tilde]
              nlinarith
  · exact (hu_succ n).trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity))

/-! ### Part 3: Discrete $p$-Series Partial-Sum Bounds, Ergodic Ratios, and Rate Exponents -/

/-- The step-size partial sum $S_n = \sum_{k=1}^n \alpha_k$. -/
def stepPartialSum (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, α k

theorem stepPartialSum_def (α : ℕ → ℝ) (n : ℕ) :
    stepPartialSum α n = ∑ k ∈ Finset.Icc 1 n, α k :=
  rfl

/-- Strict positivity of `stepPartialSum` for $n \ge 1$ when $\alpha_k > 0$ for $k \ge 1$. -/
theorem stepPartialSum_pos {α : ℕ → ℝ} (hα : ∀ k ≥ 1, 0 < α k) {n : ℕ} (hn : 1 ≤ n) :
    0 < stepPartialSum α n := by
  refine Finset.sum_pos (fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1) ?_
  exact Finset.nonempty_Icc.mpr hn

private lemma exists_rpow_one_sub_diff_eq {p : ℝ} (k : ℕ) (hk : 1 ≤ k) :
    ∃ c ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
      ((k : ℝ) + 1) ^ (1 - p) - (k : ℝ) ^ (1 - p) = (1 - p) * c ^ (-p) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hab : (k : ℝ) < (k : ℝ) + 1 := lt_add_one (k : ℝ)
  have hderiv :
      ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := (lt_of_lt_of_le hk_pos hx.1).ne'
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 1 - p) (Or.inl hx_ne)
    have hexp : 1 - p - 1 = -p := by ring
    rwa [hexp] at h1
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - p)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - p))
      (fun t : ℝ ↦ (1 - p) * t ^ (-p)) hab hcont
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc_mem, hc_eq⟩
  refine ⟨c, hc_mem, ?_⟩
  have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hsub, div_one] at hc_eq
  exact hc_eq.symm

private lemma rpow_neg_bounds_on_unit_interval {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : c ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    ((k : ℝ) + 1) ^ (-p) ≤ c ^ (-p) ∧
      c ^ (-p) ≤ (2 : ℝ) ^ p * ((k : ℝ) + 1) ^ (-p) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < c := lt_trans hk_pos hc.1
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  · have hhalf : ((k : ℝ) + 1) / 2 ≤ c := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [hc.1]
    have h1 :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith : -p ≤ 0)
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul,
      ← Real.rpow_neg (by positivity), neg_neg]

private lemma sum_Icc_rpow_one_sub_diff (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (((k : ℝ) + 1) ^ (1 - p) - (k : ℝ) ^ (1 - p)) =
      ((n : ℝ) + 1) ^ (1 - p) - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Lower bound on the polynomial step-size partial sum
$S_n = \sum_{k=1}^n \alpha (k+1)^{-a} \ge c_a \alpha (n+1)^{1-a}$ for $0 < a < 1$ and $n \ge 1$,
with $c_a > 0$ depending only on $a$. -/
theorem exists_stepPartialSum_lower_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ c_a > 0, ∀ (α : ℝ), 0 < α → ∀ {n : ℕ}, 1 ≤ n →
      c_a * α * ((n : ℝ) + 1) ^ (1 - a) ≤
        stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h2pow : (2 : ℝ) ^ (a - 1) < 1 := by
    have : (2 : ℝ) ^ (a - 1) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa using this
  let c_a : ℝ := (1 - (2 : ℝ) ^ (a - 1)) / ((1 - a) * (2 : ℝ) ^ a)
  have hc_a_pos : 0 < c_a := by
    dsimp [c_a]
    exact div_pos (by linarith) (by positivity)
  refine ⟨c_a, hc_a_pos, fun α hα {n} hn ↦ ?_⟩
  have hterm :
      ∀ k ∈ Finset.Icc 1 n,
        ((k : ℝ) + 1) ^ (1 - a) - (k : ℝ) ^ (1 - a) ≤
          (1 - a) * (2 : ℝ) ^ a * ((k : ℝ) + 1) ^ (-a) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases exists_rpow_one_sub_diff_eq (p := a) k hk1 with ⟨c, hc_mem, hc_eq⟩
    have hupper := (rpow_neg_bounds_on_unit_interval ha0 hk1 hc_mem).2
    rw [hc_eq]
    calc
      (1 - a) * c ^ (-a) ≤ (1 - a) * ((2 : ℝ) ^ a * ((k : ℝ) + 1) ^ (-a)) :=
        mul_le_mul_of_nonneg_left hupper h1a.le
      _ = (1 - a) * (2 : ℝ) ^ a * ((k : ℝ) + 1) ^ (-a) := by ring
  have hsum_le :
      ((n : ℝ) + 1) ^ (1 - a) - 1 ≤
        ((1 - a) * (2 : ℝ) ^ a) * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-a) := by
    rw [← sum_Icc_rpow_one_sub_diff a hn, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub_ge :
      (1 - (2 : ℝ) ^ (a - 1)) * ((n : ℝ) + 1) ^ (1 - a) ≤ ((n : ℝ) + 1) ^ (1 - a) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : 2 ≤ n + 1 := Nat.succ_le_succ hn
      exact_mod_cast this
    have hrpow : (2 : ℝ) ^ (1 - a) ≤ ((n : ℝ) + 1) ^ (1 - a) :=
      Real.rpow_le_rpow (by norm_num) hn2 h1a.le
    have h2pos : 0 ≤ (2 : ℝ) ^ (a - 1) := Real.rpow_nonneg (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hrpow h2pos
    have hcancel : (2 : ℝ) ^ (a - 1) * (2 : ℝ) ^ (1 - a) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      have h0 : a - 1 + (1 - a) = 0 := by ring
      rw [h0, Real.rpow_zero]
    rw [hcancel] at hmul
    linarith
  have hbase :
      c_a * ((n : ℝ) + 1) ^ (1 - a) ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-a) := by
    have hdenom : 0 < (1 - a) * (2 : ℝ) ^ a := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
    linarith
  unfold stepPartialSum
  rw [← Finset.mul_sum]
  calc
    c_a * α * ((n : ℝ) + 1) ^ (1 - a) = α * (c_a * ((n : ℝ) + 1) ^ (1 - a)) := by ring
    _ ≤ α * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-a) :=
      mul_le_mul_of_nonneg_left hbase hα.le

/-- Upper bound on the partial sums of a convergent discrete $p$-series ($p > 1$):
$\sum_{k=1}^n (k+1)^{-p} \le M_p$ for all $n \ge 1$. -/
theorem exists_pSeries_partialSum_le_of_one_lt {p : ℝ} (hp : 1 < p) :
    ∃ M_p > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-p) ≤ M_p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨1 / (p - 1), div_pos one_pos hp1, fun {n} hn ↦ ?_⟩
  have hterm :
      ∀ k ∈ Finset.Icc 1 n,
        (p - 1) * ((k : ℝ) + 1) ^ (-p) ≤
          (k : ℝ) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases exists_rpow_one_sub_diff_eq (p := p) k hk1 with ⟨c, hc_mem, hc_eq⟩
    have hlower := (rpow_neg_bounds_on_unit_interval (zero_lt_one.trans hp) hk1 hc_mem).1
    have hneg : (k : ℝ) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p) = (p - 1) * c ^ (-p) := by
      linarith
    rw [hneg]
    exact mul_le_mul_of_nonneg_left hlower hp1.le
  have hsum :
      (p - 1) * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-p) ≤ 1 := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum hterm
    have htel :
        ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p)) =
          1 - ((n : ℝ) + 1) ^ (1 - p) := by
      have hdiff := sum_Icc_rpow_one_sub_diff p hn
      have hneg :
          (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p))) =
            -∑ k ∈ Finset.Icc 1 n, (((k : ℝ) + 1) ^ (1 - p) - (k : ℝ) ^ (1 - p)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hneg, hdiff]
      ring
    have hnonneg : 0 ≤ ((n : ℝ) + 1) ^ (1 - p) := by positivity
    linarith
  rw [le_div_iff₀ hp1, mul_comm]
  exact hsum

/-- Upper bound on the partial sums of a divergent discrete $p$-series ($0 < p < 1$):
$\sum_{k=1}^n (k+1)^{-p} \le M_p (n+1)^{1-p}$ for all $n \ge 1$. -/
theorem exists_pSeries_partialSum_le_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ M_p > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-p) ≤ M_p * ((n : ℝ) + 1) ^ (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine ⟨1 / (1 - p), div_pos one_pos h1p, fun {n} hn ↦ ?_⟩
  have hterm :
      ∀ k ∈ Finset.Icc 1 n,
        (1 - p) * ((k : ℝ) + 1) ^ (-p) ≤
          ((k : ℝ) + 1) ^ (1 - p) - (k : ℝ) ^ (1 - p) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases exists_rpow_one_sub_diff_eq (p := p) k hk1 with ⟨c, hc_mem, hc_eq⟩
    have hlower := (rpow_neg_bounds_on_unit_interval hp0 hk1 hc_mem).1
    rw [hc_eq]
    exact mul_le_mul_of_nonneg_left hlower h1p.le
  have hsum :
      (1 - p) * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-p) ≤ ((n : ℝ) + 1) ^ (1 - p) := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum hterm
    have htel := sum_Icc_rpow_one_sub_diff p hn
    linarith
  rw [one_div_mul_eq_div, le_div_iff₀ h1p, mul_comm]
  exact hsum

/-- First ergodic ratio bound ($\mathbf{M}_1$ term): for $\alpha_k = \alpha (k+1)^{-a}$ with
$\alpha > 0$, $0 < a < 1$, $\gamma > 0$, and $a + \gamma / 2 \ne 1$, there exists $K_{M1} > 0$
(depending only on $a$ and $\gamma$) such that for all $n \ge 1$,
$\frac{\sum_{k=1}^n \alpha_k (1+k)^{-\gamma/2}}{\sum_{k=1}^n \alpha_k} \le K_{M1} (1+n)^{-s_1}$
where $s_1 = \min(\gamma / 2, 1 - a)$. -/
theorem exists_ergodic_tracking_ratio_bound {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hγ : 0 < γ) (hne : a + γ / 2 ≠ 1) :
    ∃ K_M1 > 0, ∀ (α : ℝ), 0 < α → ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2)) /
          stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n ≤
        K_M1 * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) := by
  rcases exists_stepPartialSum_lower_bound ha0 ha1 with ⟨c_a, hc_a, hstep_lower⟩
  have hnum_eq :
      ∀ (α : ℝ) (n : ℕ),
        ∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2) =
          α * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ (-(a + γ / 2)) := by
    intro α n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [add_comm (1 : ℝ) (k : ℝ), mul_assoc, ← Real.rpow_add hk]
    congr 2
    ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp0 : 0 < a + γ / 2 := by linarith
    rcases exists_pSeries_partialSum_le_of_lt_one hp0 hlt with ⟨M_p, hM_p, hp_upper⟩
    refine ⟨M_p / c_a, div_pos hM_p hc_a, fun α hα {n} hn ↦ ?_⟩
    have hlow := hstep_lower α hα hn
    have hup := hp_upper hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlow_pos : 0 < c_a * α * ((n : ℝ) + 1) ^ (1 - a) := by positivity
    have hmin : min (γ / 2) (1 - a) = γ / 2 := min_eq_left (by linarith)
    calc
      (∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2)) /
          stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n
          ≤ (α * (M_p * ((n : ℝ) + 1) ^ (1 - (a + γ / 2)))) /
              (c_a * α * ((n : ℝ) + 1) ^ (1 - a)) := by
            refine div_le_div₀ (by positivity) ?_ hlow_pos hlow
            rw [hnum_eq]
            exact mul_le_mul_of_nonneg_left hup hα.le
      _ = (M_p / c_a) * (((n : ℝ) + 1) ^ (1 - (a + γ / 2)) / ((n : ℝ) + 1) ^ (1 - a)) := by
            field_simp [hα.ne', hc_a.ne']
      _ = (M_p / c_a) * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) := by
            rw [← Real.rpow_sub hn_pos, hmin, add_comm (1 : ℝ) (n : ℝ)]
            congr 2
            ring
  · rcases exists_pSeries_partialSum_le_of_one_lt hgt with ⟨M_p, hM_p, hp_upper⟩
    refine ⟨M_p / c_a, div_pos hM_p hc_a, fun α hα {n} hn ↦ ?_⟩
    have hlow := hstep_lower α hα hn
    have hup := hp_upper hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlow_pos : 0 < c_a * α * ((n : ℝ) + 1) ^ (1 - a) := by positivity
    have hmin : min (γ / 2) (1 - a) = 1 - a := min_eq_right (by linarith)
    calc
      (∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2)) /
          stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n
          ≤ (α * M_p) / (c_a * α * ((n : ℝ) + 1) ^ (1 - a)) := by
            refine div_le_div₀ (by positivity) ?_ hlow_pos hlow
            rw [hnum_eq]
            exact mul_le_mul_of_nonneg_left hup hα.le
      _ = (M_p / c_a) * (((n : ℝ) + 1) ^ (1 - a))⁻¹ := by
            field_simp [hα.ne', hc_a.ne']
      _ = (M_p / c_a) * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) := by
            rw [← Real.rpow_neg hn_pos.le, hmin, add_comm (1 : ℝ) (n : ℝ)]

/-- Second ergodic ratio bound ($\mathbf{M}_2$ term): for $\alpha_k = \alpha (k+1)^{-a}$ with
$\alpha > 0$, $0 < a < 1$, and $2a \ne 1$, there exists $K_{M2} > 0$ (depending only on $a$) such
that for all $n \ge 1$,
$\frac{\sum_{k=1}^n \alpha_k^2}{\sum_{k=1}^n \alpha_k} \le K_{M2} \alpha (1+n)^{-s_2}$
where $s_2 = \min(a, 1 - a)$. -/
theorem exists_ergodic_sq_step_ratio_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hne : 2 * a ≠ 1) :
    ∃ K_M2 > 0, ∀ (α : ℝ), 0 < α → ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) ^ 2) /
          stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n ≤
        K_M2 * α * (1 + (n : ℝ)) ^ (-min a (1 - a)) := by
  have h2a_pos : 0 < 2 * a := by linarith
  have h2a_ne : a + (2 * a) / 2 ≠ 1 := by
    convert hne using 1
    ring
  rcases exists_ergodic_tracking_ratio_bound ha0 ha1 h2a_pos h2a_ne with
    ⟨K_M2, hK_M2, hratio⟩
  refine ⟨K_M2, hK_M2, fun α hα {n} hn ↦ ?_⟩
  have h1 := hratio α hα hn
  have hhalf : -(2 * a) / 2 = -a := by ring
  have hhalf' : 2 * a / 2 = a := by ring
  rw [hhalf, hhalf'] at h1
  have hnum :
      (∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) ^ 2) =
        α * ∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) * (1 + (k : ℝ)) ^ (-a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (1 : ℝ) (k : ℝ)]
    ring
  rw [hnum, mul_div_assoc]
  have hmul := mul_le_mul_of_nonneg_left h1 hα.le
  linarith

/-! ### Part 4: Exact Exponent Evaluations for the Three Convergence-Rate Regimes -/

/-- Exact exponent identities and inequalities for the **First-Order Feedback Model**:
for $0 < \epsilon < 1 / 4$, $a = 3 / 4 + \epsilon$, and $b = 1 / 2$:
* $0 < b < a < 1$ and $2a > 1$,
* the active tracking exponent is $\gamma = \min(q_3 - b, q_4 - b, q_5 - b) =
  \min(2a - b, \min(b, 2a - 2b)) = 1 / 2$,
* $a + \gamma / 2 = 1 + \epsilon > 1$,
* the ergodic bottleneck rate is $1 - a = 1 / 4 - \epsilon = -(-1 / 4 + \epsilon)$. -/
theorem firstOrder_rate_exponents {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let a := (3 : ℝ) / 4 + ε
    let b := (1 : ℝ) / 2
    let γ := min (2 * a - b) (min b (2 * a - 2 * b))
    0 < b ∧ b < a ∧ a < 1 ∧
      1 < 2 * a ∧
      γ = 1 / 2 ∧
      a + γ / 2 = 1 + ε ∧ 1 < a + γ / 2 ∧
      1 - a = 1 / 4 - ε ∧ 1 - a = -(-1 / 4 + ε) ∧
      min (γ / 2) (1 - a) = 1 / 4 - ε ∧
      min a (1 - a) = 1 / 4 - ε := by
  dsimp only
  have hmin1 : min ((1 : ℝ) / 2) (2 * ((3 : ℝ) / 4 + ε) - 2 * ((1 : ℝ) / 2)) = 1 / 2 :=
    min_eq_left (by linarith)
  have hγ :
      min (2 * ((3 : ℝ) / 4 + ε) - (1 : ℝ) / 2)
          (min ((1 : ℝ) / 2) (2 * ((3 : ℝ) / 4 + ε) - 2 * ((1 : ℝ) / 2))) =
        1 / 2 := by
    rw [hmin1]
    exact min_eq_right (by linarith)
  refine ⟨by norm_num, by linarith, by linarith, by linarith, hγ, ?_, ?_, by ring, by ring,
    ?_, ?_⟩
  · rw [hγ]
    ring
  · rw [hγ]
    linarith
  · rw [hγ]
    exact (min_eq_right (by linarith)).trans (by ring)
  · exact (min_eq_right (by linarith)).trans (by ring)

/-- Exact exponent identities and inequalities for the **Zeroth-Order Decoupled-Noise Model**
(different noise per evaluation, $K_4 = 0$):
for $0 < \epsilon < 1 / 6$, $a = 5 / 6 + \epsilon$, $b = 2 / 3$, and $p = 1 / 6$:
* $0 < p < b / 2 < b < a < 1$ and $2a > 1$,
* the active tracking exponent is $\gamma = \min(b - 2p, 2p, 2a - b, 2a - 2b) = 1 / 3$,
* $a + \gamma / 2 = 1 + \epsilon > 1$,
* the ergodic bottleneck rate is $1 - a = 1 / 6 - \epsilon = -(-1 / 6 + \epsilon)$. -/
theorem zerothOrder_decoupled_rate_exponents {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 6) :
    let a := (5 : ℝ) / 6 + ε
    let b := (2 : ℝ) / 3
    let p := (1 : ℝ) / 6
    let γ := min (b - 2 * p) (min (2 * p) (min (2 * a - b) (2 * a - 2 * b)))
    0 < p ∧ p < b / 2 ∧ b < a ∧ a < 1 ∧
      1 < 2 * a ∧
      γ = 1 / 3 ∧
      a + γ / 2 = 1 + ε ∧ 1 < a + γ / 2 ∧
      1 - a = 1 / 6 - ε ∧ 1 - a = -(-1 / 6 + ε) ∧
      min (γ / 2) (1 - a) = 1 / 6 - ε ∧
      min a (1 - a) = 1 / 6 - ε := by
  dsimp only
  have hmin3 :
      min (2 * ((5 : ℝ) / 6 + ε) - (2 : ℝ) / 3)
          (2 * ((5 : ℝ) / 6 + ε) - 2 * ((2 : ℝ) / 3)) =
        2 * ((5 : ℝ) / 6 + ε) - 2 * ((2 : ℝ) / 3) :=
    min_eq_right (by linarith)
  have hmin2 :
      min (2 * ((1 : ℝ) / 6))
          (min (2 * ((5 : ℝ) / 6 + ε) - (2 : ℝ) / 3)
            (2 * ((5 : ℝ) / 6 + ε) - 2 * ((2 : ℝ) / 3))) =
        1 / 3 := by
    rw [hmin3]
    exact (min_eq_left (by linarith)).trans (by norm_num)
  have hγ :
      min ((2 : ℝ) / 3 - 2 * ((1 : ℝ) / 6))
          (min (2 * ((1 : ℝ) / 6))
            (min (2 * ((5 : ℝ) / 6 + ε) - (2 : ℝ) / 3)
              (2 * ((5 : ℝ) / 6 + ε) - 2 * ((2 : ℝ) / 3)))) =
        1 / 3 := by
    rw [hmin2]
    exact (min_eq_right (by norm_num)).trans rfl
  refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, hγ, ?_, ?_,
    by ring, by ring, ?_, ?_⟩
  · rw [hγ]
    ring
  · rw [hγ]
    linarith
  · rw [hγ]
    exact (min_eq_right (by linarith)).trans (by ring)
  · exact (min_eq_right (by linarith)).trans (by ring)

/-- Exact exponent identities and inequalities for the **Zeroth-Order Coupled-Noise Model**
(common seed per two-point evaluation, $K_3 = K_4 = 0$):
for $0 < \epsilon_2 < \epsilon_1 < 1 / 2$, $a = 1 / 2 + \epsilon_1$, $b = \epsilon_2$, and
$p = 1 / 2$:
* $0 < b < a < 1$ and $2a > 1$,
* the active tracking exponent is $\gamma = \min(2p, 2a - b, 2a - 2b) = 1$,
* $a + \gamma / 2 = 1 + \epsilon_1 > 1$,
* the ergodic bottleneck rate is $1 - a = 1 / 2 - \epsilon_1 = -(-1 / 2 + \epsilon_1)$. -/
theorem zerothOrder_coupled_rate_exponents {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂₁ : ε₂ < ε₁)
    (hε₁ : ε₁ < 1 / 2) :
    let a := (1 : ℝ) / 2 + ε₁
    let b := ε₂
    let p := (1 : ℝ) / 2
    let γ := min (2 * p) (min (2 * a - b) (2 * a - 2 * b))
    0 < b ∧ b < a ∧ a < 1 ∧
      1 < 2 * a ∧
      γ = 1 ∧
      a + γ / 2 = 1 + ε₁ ∧ 1 < a + γ / 2 ∧
      1 - a = 1 / 2 - ε₁ ∧ 1 - a = -(-1 / 2 + ε₁) ∧
      min (γ / 2) (1 - a) = 1 / 2 - ε₁ ∧
      min a (1 - a) = 1 / 2 - ε₁ := by
  dsimp only
  have hmin2 :
      min (2 * ((1 : ℝ) / 2 + ε₁) - ε₂) (2 * ((1 : ℝ) / 2 + ε₁) - 2 * ε₂) =
        2 * ((1 : ℝ) / 2 + ε₁) - 2 * ε₂ :=
    min_eq_right (by linarith)
  have hγ :
      min (2 * ((1 : ℝ) / 2))
          (min (2 * ((1 : ℝ) / 2 + ε₁) - ε₂) (2 * ((1 : ℝ) / 2 + ε₁) - 2 * ε₂)) = 1 := by
    rw [hmin2]
    exact (min_eq_left (by linarith)).trans (by norm_num)
  refine ⟨hε₂, by linarith, by linarith, by linarith, hγ, ?_, ?_, by ring, by ring, ?_, ?_⟩
  · rw [hγ]
    ring
  · rw [hγ]
    linarith
  · rw [hγ]
    exact (min_eq_right (by linarith)).trans (by ring)
  · exact (min_eq_right (by linarith)).trans (by ring)

end Papers.arxiv_2605_09337
