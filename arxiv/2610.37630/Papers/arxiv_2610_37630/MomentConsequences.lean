module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.Threshold
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disorder Tail Asymptotics and Higher-Moment Consequences

Formalization under standard Lean axioms of the higher-moment disorder tail estimates, relative
counting probability conversion, polynomial-confidence decay, and Gaussian moment witnesses of
Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster
Expansion"* (`arXiv:2610.37630v1`):

- **Markov tail-integral domination and vanishing**: for a finite measure $\mu$ on $\mathbb R$ with
  finite $m$-th absolute moment ($m > 0$), $t^m \mu(\{|x| > t\}) \le \int_{\{|x| > t\}} |x|^m \,
  d\mu$ (`rpow_mul_tail_prob_le_setIntegral`), $\int_{\{|x| > t\}} |x|^m \, d\mu \to 0$ as
  $t \to \infty$ (`tendsto_tail_setIntegral_abs_rpow`), and $t^m \mu(\{|x| > t\}) \to 0$
  (`tendsto_rpow_mul_tail_prob_zero`).
- **Fourth-moment $o(1)$ disorder tail and relative counting**: under $\int |x|^4 \, d\mu < \infty$
  and $c > 0$, each order-$p$ summand of $\tau_N$ is $o(N^{2 - p})$
  (`tendsto_rpow_sub_two_mul_orderTail_zero`), the full union-bound tail satisfies $\tau_N \to 0$
  as $N \to \infty$ (`tendsto_disorderTailProb_zero`, `tendsto_disorderTailProb_zero_of_pow_four`),
  $1 - \tau_N - 1 / (2N) \to 1$ (`tendsto_one_sub_disorderTailProb_sub_inv_two_mul`), and
  logarithmic accuracy $\log(1 + \eta)$ yields relative accuracy in $[1 - \eta, 1 + \eta]$ with
  probability at least $1 - \tau_N - \delta$ (`prob_partitionFn_rel_approx_ge`).
- **Higher-moment $o(N^{-b})$ disorder tail and polynomial confidence**: for $b > 0$ and
  $m \ge 2(p_m + b) / (p_m - 1)$, $m > 2$ and $p - m(p - 1) / 2 \le -b$ for all $p \in \mathcal P$
  (`two_lt_and_exponent_le_neg_of_minOrder_bound`), hence $N^b \tau_N \to 0$
  (`tendsto_rpow_mul_disorderTailProb_zero`) and eventually $N^{-b} / 2 + \tau_N \le N^{-b}$
  (`eventually_half_rpow_add_disorderTailProb_le`).
- **Standard Gaussian higher-moment witnesses**: `gaussianReal 0 1` has finite moments of every
  nonnegative order (`integrable_abs_rpow_gaussianReal`, `integrable_pow_four_gaussianReal`),
  discharging the moment hypotheses of both consequences for arbitrary `MixedSpinOrders`.

## Main declarations

- `Papers.arxiv_2610_37630.rpow_mul_tail_prob_le_setIntegral`,
  `Papers.arxiv_2610_37630.tendsto_tail_setIntegral_abs_rpow`,
  `Papers.arxiv_2610_37630.tendsto_rpow_mul_tail_prob_zero`,
  `Papers.arxiv_2610_37630.tendsto_rpow_mul_orderTail_zero`,
  `Papers.arxiv_2610_37630.tendsto_rpow_sub_two_mul_orderTail_zero`,
  `Papers.arxiv_2610_37630.tendsto_disorderTailProb_zero`,
  `Papers.arxiv_2610_37630.tendsto_disorderTailProb_zero_of_pow_four`,
  `Papers.arxiv_2610_37630.tendsto_one_sub_disorderTailProb_sub_inv_two_mul`,
  `Papers.arxiv_2610_37630.prob_partitionFn_rel_approx_ge`,
  `Papers.arxiv_2610_37630.two_lt_and_exponent_le_neg_of_minOrder_bound`,
  `Papers.arxiv_2610_37630.tendsto_rpow_mul_disorderTailProb_zero`,
  `Papers.arxiv_2610_37630.eventually_half_rpow_add_disorderTailProb_le`,
  `Papers.arxiv_2610_37630.integrable_abs_rpow_gaussianReal`,
  `Papers.arxiv_2610_37630.integrable_pow_four_gaussianReal`,
  `Papers.arxiv_2610_37630.tendsto_disorderTailProb_gaussianReal_zero`,
  `Papers.arxiv_2610_37630.tendsto_rpow_mul_disorderTailProb_gaussianReal_zero`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 1.3 (`\label{rem:moment-consequences}`, `\eqref{eq:disorder-tail}`,
    `\eqref{eq:relative-counting-result}`, L154–170):
    - Tail Markov bound and dominated-convergence vanishing (L157, L164–167):
      `rpow_mul_tail_prob_le_setIntegral`, `tendsto_tail_setIntegral_abs_rpow`,
      `tendsto_rpow_mul_tail_prob_zero`.
    - Remark 1.2 (i) fourth-moment $o(1)$ bound and relative counting (L157–162):
      `tendsto_rpow_sub_two_mul_orderTail_zero`, `tendsto_disorderTailProb_zero`,
      `tendsto_disorderTailProb_zero_of_pow_four`,
      `tendsto_one_sub_disorderTailProb_sub_inv_two_mul`, `prob_partitionFn_rel_approx_ge`.
    - Remark 1.2 (ii) higher-moment $o(N^{-b})$ bound and polynomial confidence (L163–169):
      `two_lt_and_exponent_le_neg_of_minOrder_bound`, `tendsto_rpow_mul_orderTail_zero`,
      `tendsto_rpow_mul_disorderTailProb_zero`, `eventually_half_rpow_add_disorderTailProb_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section MarkovTailAndSetIntegral

private lemma measurableSet_abs_gt (t : ℝ) : MeasurableSet { x : ℝ | t < |x| } :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

/-- Markov tail-integral inequality: for any finite measure $\mu$ on $\mathbb R$, exponent
$m > 0$, threshold $t > 0$, and integrable moment $\int |x|^m \, d\mu < \infty$,
$$t^m \mu(\{x \in \mathbb R : |x| > t\}) \le \int_{\{|x| > t\}} |x|^m \, d\mu.$$ -/
theorem rpow_mul_tail_prob_le_setIntegral {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (hm : 0 < m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) {t : ℝ} (ht : 0 < t) :
    t ^ m * (μ { x : ℝ | t < |x| }).toReal ≤
      ∫ x in { x : ℝ | t < |x| }, |x| ^ m ∂μ := by
  set S : Set ℝ := { x : ℝ | t < |x| }
  have hS : MeasurableSet S := measurableSet_abs_gt t
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ t ^ m) S μ :=
    integrableOn_const (measure_ne_top μ S)
  have hmono : ∫ _ in S, t ^ m ∂μ ≤ ∫ x in S, |x| ^ m ∂μ :=
    setIntegral_mono_on hconst_int hint.integrableOn hS fun x hx ↦
      Real.rpow_le_rpow ht.le (le_of_lt hx) hm.le
  rwa [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at hmono

/-- Tail set-integral vanishing under a finite $m$-th absolute moment: for any measure $\mu$ on
$\mathbb R$ and $m > 0$ with $\int |x|^m \, d\mu < \infty$,
$$\lim_{t \to \infty} \int_{\{|x| > t\}} |x|^m \, d\mu = 0.$$ -/
theorem tendsto_tail_setIntegral_abs_rpow {μ : Measure ℝ} {m : ℝ}
    (hm : 0 < m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ x in { x : ℝ | t < |x| }, |x| ^ m ∂μ)
      Filter.atTop (nhds 0) := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ { y : ℝ | t < |y| }.indicator (fun y ↦ |y| ^ m) x
  have hcont : Continuous (fun y : ℝ ↦ |y| ^ m) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hm.le
  have hF_meas : ∀ᶠ t : ℝ in Filter.atTop, AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t ↦
      (hcont.stronglyMeasurable.indicator (measurableSet_abs_gt t)).aestronglyMeasurable
  have hF_bound : ∀ᶠ t : ℝ in Filter.atTop, ∀ᵐ x ∂μ, ‖F t x‖ ≤ |x| ^ m := by
    refine Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [F]
    by_cases hx : x ∈ { y : ℝ | t < |y| }
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) m)]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact Real.rpow_nonneg (abs_nonneg x) m
  have hF_lim : ∀ᵐ x ∂μ, Filter.Tendsto (fun t : ℝ ↦ F t x) Filter.atTop (nhds 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop |x|] with t ht
    have hnot : x ∉ { y : ℝ | t < |y| } := by
      simp only [Set.mem_ofPred_eq, not_lt]
      exact ht
    exact (Set.indicator_of_notMem hnot _).symm
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |x| ^ m)
      hF_meas hF_bound hint hF_lim
  rw [integral_zero] at hdct
  refine hdct.congr fun t ↦ ?_
  exact integral_indicator (measurableSet_abs_gt t)

/-- Polynomial tail decay under a finite $m$-th absolute moment: for any finite measure $\mu$ on
$\mathbb R$ and $m > 0$ with $\int |x|^m \, d\mu < \infty$,
$$\lim_{t \to \infty} t^m \mu(\{x \in \mathbb R : |x| > t\}) = 0.$$ -/
theorem tendsto_rpow_mul_tail_prob_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (hm : 0 < m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ m * (μ { x : ℝ | t < |x| }).toReal)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tail_setIntegral_abs_rpow hm hint) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le m) ENNReal.toReal_nonneg
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact rpow_mul_tail_prob_le_setIntegral hm hint ht

private lemma abs_rpow_four_eq_pow_four (x : ℝ) : |x| ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

/-- Equivalence between integrability of $|x|^4$ (as a real power) and integrability of $x^4$
(as a natural-number power) under any measure $\mu$ on $\mathbb R$. -/
lemma integrable_abs_rpow_four_iff {μ : Measure ℝ} :
    Integrable (fun x : ℝ ↦ |x| ^ (4 : ℝ)) μ ↔ Integrable (fun x : ℝ ↦ x ^ 4) μ := by
  simp_rw [abs_rpow_four_eq_pow_four]

end MarkovTailAndSetIntegral

section DisorderTailAsymptotics

private lemma tail_set_coeff_mul_eq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    { x : ℝ | t < |a * x| } = { x : ℝ | t / a < |x| } := by
  ext x
  simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos ha]
  rw [div_lt_iff₀ ha, mul_comm]

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
      have hadd := (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rw [add_zero] at hadd
      exact hadd.congr fun _ ↦ (Finset.sum_insert ha).symm

private lemma tendsto_scaled_order_tail_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℕ} (hp2 : 2 ≤ p) {a c m : ℝ} (ha : 0 < a) (hc : 0 < c) (hm : 0 < m)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) {b : ℝ}
    (hb_exp : b + (p : ℝ) ≤ m * (((p : ℝ) - 1) / 2)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ b * ((Nat.choose N p : ℝ) *
        (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |a * x| }).toReal))
      Filter.atTop (nhds 0) := by
  let t : ℕ → ℝ := fun N ↦ (c / a) * (N : ℝ) ^ (((p : ℝ) - 1) / 2)
  have hexp_pos : 0 < ((p : ℝ) - 1) / 2 := by
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
    linarith
  have ht_atTop : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hc ha)
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  have htail_zero : Filter.Tendsto
      (fun N : ℕ ↦ (a / c) ^ m * ((t N) ^ m * (μ { x : ℝ | t N < |x| }).toReal))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_mul_tail_prob_zero hm hint).comp ht_atTop).const_mul ((a / c) ^ m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_zero ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact mul_nonneg (Real.rpow_nonneg hN0 b)
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    have hchoose : (Nat.choose N p : ℝ) ≤ (N : ℝ) ^ (p : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.choose_le_pow N p
    have hset : { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |a * x| } =
        { x : ℝ | t N < |x| } := by
      rw [tail_set_coeff_mul_eq ha]
      congr 1
      ext x
      simp only [t]
      rw [mul_div_right_comm]
    have ht_nonneg : 0 ≤ t N :=
      mul_nonneg (div_pos hc ha).le (Real.rpow_nonneg hN0.le _)
    have ht_rpow : (a / c) ^ m * (t N) ^ m = (N : ℝ) ^ (m * (((p : ℝ) - 1) / 2)) := by
      rw [← Real.mul_rpow (div_pos ha hc).le ht_nonneg]
      have hcancel : (a / c) * t N = (N : ℝ) ^ (((p : ℝ) - 1) / 2) := by
        dsimp only [t]
        field_simp [ha.ne', hc.ne']
      rw [hcancel, ← Real.rpow_mul hN0.le, mul_comm]
    have hpow_le : (N : ℝ) ^ b * (Nat.choose N p : ℝ) ≤ (a / c) ^ m * (t N) ^ m := by
      calc (N : ℝ) ^ b * (Nat.choose N p : ℝ)
          ≤ (N : ℝ) ^ b * (N : ℝ) ^ (p : ℝ) :=
            mul_le_mul_of_nonneg_left hchoose (Real.rpow_nonneg hN0.le b)
        _ = (N : ℝ) ^ (b + (p : ℝ)) := (Real.rpow_add hN0 b (p : ℝ)).symm
        _ ≤ (N : ℝ) ^ (m * (((p : ℝ) - 1) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hN1 hb_exp
        _ = (a / c) ^ m * (t N) ^ m := ht_rpow.symm
    rw [hset, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow_le ENNReal.toReal_nonneg

/-- Per-order $o(N^{p - m(p - 1)/2})$ disorder tail estimate: for every $p \in \mathcal P$,
$m > 0$ with $\int |x|^m \, d\mu < \infty$, and cutoff $c > 0$,
$$\lim_{N \to \infty} N^{m(p - 1)/2 - p} \binom{N}{p}
  \mu\bigl(\{|a_p x| > c N^{(p - 1)/2}\}\bigr) = 0.$$ -/
theorem tendsto_rpow_mul_orderTail_zero (M : MixedSpinOrders) {p : ℕ} (hp : p ∈ M.orders)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ} (hm : 0 < m)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (m * (((p : ℝ) - 1) / 2) - (p : ℝ)) *
        ((Nat.choose N p : ℝ) *
          (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }).toReal))
      Filter.atTop (nhds 0) :=
  tendsto_scaled_order_tail_zero (M.two_le_order p hp) (M.coeff_pos p hp) hc hm hint
    (by linarith)

/-- Per-order $o(N^{2 - p})$ fourth-moment disorder tail estimate: for every $p \in \mathcal P$,
finite measure $\mu$ with $\int |x|^4 \, d\mu < \infty$, and cutoff $c > 0$,
$$\lim_{N \to \infty} N^{p - 2} \binom{N}{p}
  \mu\bigl(\{|a_p x| > c N^{(p - 1)/2}\}\bigr) = 0.$$ -/
theorem tendsto_rpow_sub_two_mul_orderTail_zero (M : MixedSpinOrders) {p : ℕ}
    (hp : p ∈ M.orders) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℝ)) μ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ ((p : ℝ) - 2) *
        ((Nat.choose N p : ℝ) *
          (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }).toReal))
      Filter.atTop (nhds 0) := by
  have hexp : (4 : ℝ) * (((p : ℝ) - 1) / 2) - (p : ℝ) = (p : ℝ) - 2 := by ring
  simpa [hexp] using tendsto_rpow_mul_orderTail_zero M hp (by norm_num : (0 : ℝ) < 4) hint hc

/-- Fourth-moment $o(1)$ bound on the disorder union-bound tail $\tau_N$: for any mixed $p$-spin
model $M$ (including $\mathcal P = \{2\}$), finite measure $\mu$ with
$\int |x|^4 \, d\mu < \infty$, and cutoff $c > 0$,
$$\lim_{N \to \infty} \tau_N = 0.$$ -/
theorem tendsto_disorderTailProb_zero (M : MixedSpinOrders)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℝ)) μ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ ↦ disorderTailProb M μ N c) Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ p ∈ M.orders, (Nat.choose N p : ℝ) *
        (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }).toReal)
      Filter.atTop (nhds 0) := by
    refine tendsto_finset_sum_zero M.orders fun p hp ↦ ?_
    have hp2 : 2 ≤ p := M.two_le_order p hp
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
    have hterm := tendsto_scaled_order_tail_zero hp2 (M.coeff_pos p hp) hc
      (by norm_num : (0 : ℝ) < 4) hint (b := 0) (by linarith)
    simpa only [Real.rpow_zero, one_mul] using hterm
  simpa only [disorderTailProb_def] using hsum

/-- Convenience form of `tendsto_disorderTailProb_zero` assuming integrability of the fourth
natural-number power $x \mapsto x^4$. -/
theorem tendsto_disorderTailProb_zero_of_pow_four (M : MixedSpinOrders)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ 4) μ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ ↦ disorderTailProb M μ N c) Filter.atTop (nhds 0) :=
  tendsto_disorderTailProb_zero M (integrable_abs_rpow_four_iff.mpr hint) hc

/-- Under a finite fourth moment and $c > 0$, the success-probability lower bound
$1 - \tau_N - \frac{1}{2N}$ converges to $1$ as $N \to \infty$. -/
theorem tendsto_one_sub_disorderTailProb_sub_inv_two_mul (M : MixedSpinOrders)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℝ)) μ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun N : ℕ ↦ 1 - disorderTailProb M μ N c - 1 / (2 * (N : ℝ)))
      Filter.atTop (nhds 1) := by
  have htau := tendsto_disorderTailProb_zero M hint hc
  have hinv : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
    have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h2N).congr fun _ ↦ (one_div _).symm
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub htau).sub hinv

/-- Relative-counting probability bound from logarithmic accuracy: for any probability space
$(\Omega, P)$, disorder array $J$, estimator $\widehat L_N : \Omega \to \mathbb R$, relative
tolerance $\eta > 0$, and failure budget $\delta \in \mathbb R$, if
$$P\bigl(\{|\widehat L_N - \log Z_N(\beta, h; J)| > \log(1 + \eta)\}\bigr) \le \delta + \tau_N,$$
then the exponential estimate $\widetilde Z_N = \exp(\widehat L_N)$ satisfies
$$P\left(\left\{\frac{\exp(\widehat L_N)}{Z_N(\beta, h; J)} \in [1 - \eta, 1 + \eta]\right\}\right)
  \ge 1 - \tau_N - \delta.$$ -/
theorem prob_partitionFn_rel_approx_ge (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (J : Ω → Interaction M N → ℝ) (L : Ω → ℝ) {μ : Measure ℝ} {η δ c : ℝ} (hη : 0 < η)
    (herr : (P { ω | Real.log (1 + η) <
        |L ω - Real.log (partitionFn M N β h (J ω))| }).toReal ≤
      δ + disorderTailProb M μ N c) :
    1 - disorderTailProb M μ N c - δ ≤
      (P { ω | Real.exp (L ω) / partitionFn M N β h (J ω) ∈
        Set.Icc (1 - η) (1 + η) }).toReal := by
  set G : Set Ω :=
    { ω | Real.exp (L ω) / partitionFn M N β h (J ω) ∈ Set.Icc (1 - η) (1 + η) }
  set B : Set Ω :=
    { ω | Real.log (1 + η) < |L ω - Real.log (partitionFn M N β h (J ω))| }
  have hcov : (Set.univ : Set Ω) ⊆ G ∪ B := by
    intro ω _
    by_cases hlt : Real.log (1 + η) < |L ω - Real.log (partitionFn M N β h (J ω))|
    · exact Or.inr hlt
    · push Not at hlt
      have hZ_pos : 0 < partitionFn M N β h (J ω) := partitionFn_pos M N β h (J ω)
      have hrel := (abs_exp_div_sub_one_le_of_abs_sub_log_le hZ_pos hη hlt).2.2
      obtain ⟨hlo, hhi⟩ := abs_le.mp hrel
      exact Or.inl ⟨by linarith, by linarith⟩
  have henn : P Set.univ ≤ P G + P B :=
    (measure_mono hcov).trans (measure_union_le G B)
  have hfin : P G + P B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P G, measure_ne_top P B⟩
  have hone : (1 : ℝ) ≤ (P G).toReal + (P B).toReal := by
    have hle := (ENNReal.toReal_mono hfin henn).trans_eq
      (ENNReal.toReal_add (measure_ne_top P G) (measure_ne_top P B))
    rwa [measure_univ, ENNReal.toReal_one] at hle
  linarith

/-- Exponent bounds under the minimum-order moment condition: if $b > 0$ and
$m \ge 2(p_m + b) / (p_m - 1)$ where $p_m = \min \mathcal P$, then $m > 2$ and every
$p \in \mathcal P$ satisfies $p - m(p - 1) / 2 \le -b$. -/
lemma two_lt_and_exponent_le_neg_of_minOrder_bound (M : MixedSpinOrders) {b m : ℝ}
    (hb : 0 < b) (hm : 2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1) ≤ m) :
    2 < m ∧ ∀ p ∈ M.orders, (p : ℝ) - m * (((p : ℝ) - 1) / 2) ≤ -b := by
  have hpm2 : (2 : ℝ) ≤ (M.minOrder : ℝ) := Nat.ofNat_le_cast.mpr M.two_le_minOrder
  have hpm1_pos : 0 < (M.minOrder : ℝ) - 1 := by linarith
  have hdecomp_min : 2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1) =
      2 + 2 * (1 + b) / ((M.minOrder : ℝ) - 1) := by field_simp [hpm1_pos.ne']; ring
  have hpos : 0 < 2 * (1 + b) / ((M.minOrder : ℝ) - 1) := div_pos (by linarith) hpm1_pos
  refine ⟨by linarith, fun p hp ↦ ?_⟩
  have hp_ge_min : (M.minOrder : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (M.minOrder_le hp)
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hdecomp_p : 2 * ((p : ℝ) + b) / ((p : ℝ) - 1) =
      2 + 2 * (1 + b) / ((p : ℝ) - 1) := by field_simp [hp1_pos.ne']; ring
  have hdiv_le : 2 * (1 + b) / ((p : ℝ) - 1) ≤ 2 * (1 + b) / ((M.minOrder : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by linarith) hpm1_pos (by linarith)
  have hmul : 2 * ((p : ℝ) + b) ≤ m * ((p : ℝ) - 1) := (div_le_iff₀ hp1_pos).mp (by linarith)
  linarith

/-- Higher-moment $o(N^{-b})$ bound on the disorder union-bound tail $\tau_N$: for $b > 0$,
$m \ge 2(p_m + b) / (p_m - 1)$ with $p_m = \min \mathcal P$, finite measure $\mu$ satisfying
$\int |x|^m \, d\mu < \infty$, and cutoff $c > 0$,
$$\lim_{N \to \infty} N^b \tau_N = 0.$$ -/
theorem tendsto_rpow_mul_disorderTailProb_zero (M : MixedSpinOrders)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b m : ℝ} (hb : 0 < b)
    (hm : 2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1) ≤ m)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ b * disorderTailProb M μ N c)
      Filter.atTop (nhds 0) := by
  obtain ⟨h2_lt_m, hexp⟩ := two_lt_and_exponent_le_neg_of_minOrder_bound M hb hm
  have hm_pos : 0 < m := by linarith
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ p ∈ M.orders, (N : ℝ) ^ b * ((Nat.choose N p : ℝ) *
        (μ { x : ℝ | c * (N : ℝ) ^ (((p : ℝ) - 1) / 2) < |M.coeff p * x| }).toReal))
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero M.orders fun p hp ↦
      tendsto_scaled_order_tail_zero (M.two_le_order p hp) (M.coeff_pos p hp)
        hc hm_pos hint (by linarith [hexp p hp])
  simpa only [disorderTailProb_def, Finset.mul_sum] using hsum

/-- Polynomial-confidence failure-budget bound: under $b > 0$,
$m \ge 2(p_m + b) / (p_m - 1)$, $\int |x|^m \, d\mu < \infty$, and $c > 0$, choosing
$\delta = N^{-b} / 2$ yields $\delta + \tau_N \le N^{-b}$ for all sufficiently large $N$. -/
theorem eventually_half_rpow_add_disorderTailProb_le (M : MixedSpinOrders)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b m : ℝ} (hb : 0 < b)
    (hm : 2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1) ≤ m)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (-b) / 2 + disorderTailProb M μ N c ≤ (N : ℝ) ^ (-b) := by
  have hlim := tendsto_rpow_mul_disorderTailProb_zero M hb hm hint hc
  have hlt : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ b * disorderTailProb M μ N c < 1 / 2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [Filter.eventually_ge_atTop 1, hlt] with N hN hNb
  have hN_pos : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  have hmul := mul_le_mul_of_nonneg_left hNb.le (Real.rpow_nonneg hN_pos.le (-b))
  have hcancel : (N : ℝ) ^ (-b) * ((N : ℝ) ^ b * disorderTailProb M μ N c) =
      disorderTailProb M μ N c := by
    rw [← mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hcancel] at hmul
  linarith

end DisorderTailAsymptotics

section GaussianHigherMomentsAndWitnesses

/-- Every nonnegative real absolute moment $x \mapsto |x|^m$ ($m \ge 0$) is integrable under the
standard Gaussian measure `gaussianReal 0 1`. -/
theorem integrable_abs_rpow_gaussianReal {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun x : ℝ ↦ |x| ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
  have hmem : MemLp id (ENNReal.ofReal m) (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1)
      (ENNReal.ofReal m) ENNReal.ofReal_ne_top
  simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofReal hm] using hmem.integrable_norm_rpow'

/-- Fourth-moment integrability $\int x^4 \, d\gamma < \infty$ for the standard Gaussian measure
`gaussianReal 0 1`. -/
theorem integrable_pow_four_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 4) (ProbabilityTheory.gaussianReal 0 1) :=
  integrable_abs_rpow_four_iff.mp
    (integrable_abs_rpow_gaussianReal (by norm_num : (0 : ℝ) ≤ 4))

/-- For standard Gaussian disorder `gaussianReal 0 1`, any mixed $p$-spin model $M$, and any
cutoff $c > 0$, the union-bound tail $\tau_N$ converges to $0$ as $N \to \infty$. -/
theorem tendsto_disorderTailProb_gaussianReal_zero (M : MixedSpinOrders)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun N : ℕ ↦ disorderTailProb M (ProbabilityTheory.gaussianReal 0 1) N c)
      Filter.atTop (nhds 0) :=
  tendsto_disorderTailProb_zero M
    (integrable_abs_rpow_gaussianReal (by norm_num : (0 : ℝ) ≤ 4)) hc

/-- For standard Gaussian disorder `gaussianReal 0 1`, any mixed $p$-spin model $M$, any power
$b > 0$, and any cutoff $c > 0$, $N^b \tau_N \to 0$ as $N \to \infty$. -/
theorem tendsto_rpow_mul_disorderTailProb_gaussianReal_zero (M : MixedSpinOrders)
    {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (N : ℝ) ^ b * disorderTailProb M (ProbabilityTheory.gaussianReal 0 1) N c)
      Filter.atTop (nhds 0) := by
  set m : ℝ := 2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1)
  have hpm2 : (2 : ℝ) ≤ (M.minOrder : ℝ) := Nat.ofNat_le_cast.mpr M.two_le_minOrder
  exact tendsto_rpow_mul_disorderTailProb_zero M hb le_rfl
    (integrable_abs_rpow_gaussianReal (div_nonneg (by linarith) (by linarith))) hc

/-- Concrete subcritical witness: for any mixed $p$-spin model $M$, subcritical inverse
temperature $0 < \beta_0$ with $\beta_0^2 < \beta_{\mathrm f}^2$, standard Gaussian disorder
`gaussianReal 0 1`, and any $b > 0$, the cutoff `lowerTailCutoff M β₀` satisfies
$N^{-b} / 2 + \tau_N \le N^{-b}$ for all sufficiently large $N$. -/
theorem eventually_half_rpow_add_disorderTailProb_lowerTailCutoff_gaussianReal_le
    (M : MixedSpinOrders) {β₀ b : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hb : 0 < b) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (-b) / 2 +
        disorderTailProb M (ProbabilityTheory.gaussianReal 0 1) N (lowerTailCutoff M β₀) ≤
        (N : ℝ) ^ (-b) := by
  set m : ℝ := 2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1)
  have hpm2 : (2 : ℝ) ≤ (M.minOrder : ℝ) := Nat.ofNat_le_cast.mpr M.two_le_minOrder
  exact eventually_half_rpow_add_disorderTailProb_le M hb le_rfl
    (integrable_abs_rpow_gaussianReal (div_nonneg (by linarith) (by linarith)))
    (lowerTailCutoff_pos hβ₀ hsq)

end GaussianHigherMomentsAndWitnesses

end Papers.arxiv_2610_37630
