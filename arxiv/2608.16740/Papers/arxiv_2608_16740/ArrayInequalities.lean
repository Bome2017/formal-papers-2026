module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Roots, Binomial Estimates, and Stochastic Array Inequalities

This module develops under standard Lean axioms the analytic, probabilistic, binomial, and
stochastic array inequalities used to establish general and equal-part codegree thresholds for
$\lambda$-choosability of graphs:

- **Characteristic root $\rho_q$**: existence and uniqueness of the root $\rho_q \in (0, 1)$ of
  $x = (1 - x)^q$ for every integer $q \ge 1$, evaluation $\rho_1 = 1/2$, strict upper bound
  $\rho_q < 1/2$ for $q \ge 2$, and sign properties of $\ln \rho_q$ and $\ln(1 / \rho_q)$.
- **Binomial Chernoff bounds**: multiplicative lower-tail bound
  $\mathbb{P}(X < np/2) \le \exp(-np/8)$ and upper-tail bound
  $\mathbb{P}(X > 2np) \le \exp(-np/3)$ for $X \sim \mathrm{Bin}(n, p)$.
- **Binomial ratio and partial-sum bounds**: parity identities for $\lceil k^2 / 2 \rceil$,
  the half-set binomial ratio lower bound $\binom{s}{k} / \binom{k^2}{k} \ge 2^{-(k + 1)}$ for
  $s \ge \lceil k^2 / 2 \rceil$, the binomial partial-sum bound
  $\sum_{z < x} \binom{M}{z} \le (\mathrm{e} M / x)^x$ for $0 < x \le M$, and the falling-product
  binomial ratio bound $\binom{m}{\ell} / \binom{t}{\ell} \ge \max(m/t - (\ell - 1)/t, 0)^\ell$.
- **Product and stochastic array inequalities**: the truncated-difference product estimate
  $\prod_{i \in s} \max(x_i - y_i, 0) \ge \prod_{i \in s} x_i - \sum_{i \in s} y_i$, the sharp
  column-stochastic $(q + 1) \times q$ array row-product lower bound $\rho_q$ together with its
  explicit extremizing array, and the perturbed array row-product lower bound
  $\rho_q - \sum_{j = 1}^q \xi_j$.

## Main declarations

- `Papers.arxiv_2608_16740.existsUnique_rho`, `Papers.arxiv_2608_16740.rho`,
  `Papers.arxiv_2608_16740.rho_def`, `Papers.arxiv_2608_16740.rho_zero`,
  `Papers.arxiv_2608_16740.rho_mem_Ioo`, `Papers.arxiv_2608_16740.rho_pos`,
  `Papers.arxiv_2608_16740.rho_lt_one`, `Papers.arxiv_2608_16740.one_sub_rho_pos`,
  `Papers.arxiv_2608_16740.rho_eq_one_sub_pow`, `Papers.arxiv_2608_16740.eq_rho_of_mem_Ioo`,
  `Papers.arxiv_2608_16740.rho_one`, `Papers.arxiv_2608_16740.rho_lt_half`,
  `Papers.arxiv_2608_16740.log_rho_neg`, `Papers.arxiv_2608_16740.log_one_div_rho_pos`:
  characteristic root $\rho_q$ and its properties.
- `Papers.arxiv_2608_16740.measureReal_lt_half_mul_le_exp`,
  `Papers.arxiv_2608_16740.measureReal_gt_two_mul_le_exp`,
  `Papers.arxiv_2608_16740.binomial_real_lt_half_mul_le_exp`,
  `Papers.arxiv_2608_16740.binomial_real_gt_two_mul_le_exp`: binomial Chernoff tail estimates.
- `Papers.arxiv_2608_16740.ceil_sq_div_two_eq`,
  `Papers.arxiv_2608_16740.floor_sq_div_two_add_one_ge_ceil`,
  `Papers.arxiv_2608_16740.half_binomial_ratio_ge`,
  `Papers.arxiv_2608_16740.half_pow_le_binomial_ratio`,
  `Papers.arxiv_2608_16740.sum_choose_lt_le_exp_mul_div_rpow`,
  `Papers.arxiv_2608_16740.binomial_ratio_ge_max_sub_pow`: binomial ratio and sum estimates.
- `Papers.arxiv_2608_16740.prod_max_sub_ge_prod_sub_sum`,
  `Papers.arxiv_2608_16740.exists_row_prod_one_sub_ge_rho`,
  `Papers.arxiv_2608_16740.exactArrayExtremizer`,
  `Papers.arxiv_2608_16740.exactArrayExtremizer_def`,
  `Papers.arxiv_2608_16740.exactArrayExtremizer_zero_left`,
  `Papers.arxiv_2608_16740.exactArrayExtremizer_nonneg`,
  `Papers.arxiv_2608_16740.sum_exactArrayExtremizer_eq_one`,
  `Papers.arxiv_2608_16740.prod_one_sub_exactArrayExtremizer_eq_rho`,
  `Papers.arxiv_2608_16740.exists_row_prod_one_sub_ge_rho_sub_sum`: product and stochastic array
  inequalities.

## Source correspondence

- `20260818.tex`:
  - Section 1 (lines 204–206, 304) and Section 4.4 (lines 2036–2050), characteristic root
    $\rho_q$: `existsUnique_rho`, `rho`, `rho_one`, `rho_lt_half`, `log_rho_neg`,
    `log_one_div_rho_pos`.
  - Lemma `\label{lem:chernoff}` (lines 634–642): `measureReal_lt_half_mul_le_exp`,
    `measureReal_gt_two_mul_le_exp`, `binomial_real_lt_half_mul_le_exp`,
    `binomial_real_gt_two_mul_le_exp`.
  - Lemma `\label{lem:half-binomial-ratio}` (lines 1020–1032): `ceil_sq_div_two_eq`,
    `floor_sq_div_two_add_one_ge_ceil`, `half_binomial_ratio_ge`, `half_pow_le_binomial_ratio`.
  - Inequality `\label{eq:tuple-count}` (lines 1785–1790): `sum_choose_lt_le_exp_mul_div_rpow`.
  - Inequality `\label{eq:binomial-ratio-bound}` (lines 1821–1837):
    `binomial_ratio_ge_max_sub_pow`.
  - Lemma `\label{lem:product-estimate}` (lines 1852–1873): `prod_max_sub_ge_prod_sub_sum`.
  - Lemma `\label{lem:exact-array}` (lines 2018–2179): `exists_row_prod_one_sub_ge_rho`,
    `exactArrayExtremizer`, `exactArrayExtremizer_nonneg`, `sum_exactArrayExtremizer_eq_one`,
    `prod_one_sub_exactArrayExtremizer_eq_rho`.
  - Lemma `\label{lem:robust-array}` (lines 1696–1705, 2181–2229):
    `exists_row_prod_one_sub_ge_rho_sub_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval

/-! ### Characteristic root $\rho_q$ -/

section CharacteristicRoot

/-- For every integer $q \ge 1$, there exists a unique $x \in (0, 1)$ satisfying
$x = (1 - x)^q$. -/
theorem existsUnique_rho {q : ℕ} (hq : 1 ≤ q) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ x = (1 - x) ^ q := by
  let F : ℝ → ℝ := fun x ↦ (1 - x) ^ q - x
  have hanti : StrictAntiOn F (Set.Icc 0 1) := by
    intro x hx y hy hxy
    dsimp only [F]
    have hpow : (1 - y) ^ q ≤ (1 - x) ^ q :=
      pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) q
    linarith
  have hcont : ContinuousOn F (Set.Icc 0 1) :=
    (((continuous_const.sub continuous_id).pow q).sub continuous_id).continuousOn
  have hF0 : F 0 = 1 := by simp [F]
  have hF1 : F 1 = -1 := by
    have hq0 : q ≠ 0 := by omega
    simp [F, zero_pow hq0]
  have hmem : (0 : ℝ) ∈ Set.Ioo (F 1) (F 0) := by
    rw [hF1, hF0]
    exact ⟨by norm_num, by norm_num⟩
  rcases intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨x, hx, hx0⟩
  refine ⟨x, ⟨hx, ?_⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
  · dsimp only [F] at hx0
    linarith
  · have hy0 : F y = 0 := by
      dsimp only [F]
      linarith
    exact hanti.injOn (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hx) (hy0.trans hx0.symm)

/-- For $q \ge 1$, `rho q` is the unique root in $(0, 1)$ of $x = (1 - x)^q$ (totalized to $0$ at
$q = 0$). -/
@[expose] noncomputable def rho (q : ℕ) : ℝ :=
  if hq : 1 ≤ q then (existsUnique_rho hq).choose else 0

/-- Definitional unfolding of `rho`. -/
theorem rho_def (q : ℕ) :
    rho q = if hq : 1 ≤ q then (existsUnique_rho hq).choose else 0 := rfl

/-- At $q = 0$, `rho 0` takes the totalized default value $0$. -/
@[simp, grind =]
theorem rho_zero : rho 0 = 0 := by
  simp [rho_def]

/-- For $q \ge 1$, `rho q` lies in the open unit interval $(0, 1)$. -/
theorem rho_mem_Ioo {q : ℕ} (hq : 1 ≤ q) : rho q ∈ Set.Ioo 0 1 := by
  simp only [rho_def, hq, ↓reduceDIte]
  exact (existsUnique_rho hq).choose_spec.1.1

/-- For $q \ge 1$, `rho q` is strictly positive. -/
theorem rho_pos {q : ℕ} (hq : 1 ≤ q) : 0 < rho q :=
  (rho_mem_Ioo hq).1

/-- For $q \ge 1$, `rho q` is strictly less than $1$. -/
theorem rho_lt_one {q : ℕ} (hq : 1 ≤ q) : rho q < 1 :=
  (rho_mem_Ioo hq).2

/-- For $q \ge 1$, $1 - \rho_q$ is strictly positive. -/
theorem one_sub_rho_pos {q : ℕ} (hq : 1 ≤ q) : 0 < 1 - rho q :=
  sub_pos.mpr (rho_lt_one hq)

/-- For $q \ge 1$, `rho q` satisfies the fixed-point equation $\rho_q = (1 - \rho_q)^q$. -/
theorem rho_eq_one_sub_pow {q : ℕ} (hq : 1 ≤ q) : rho q = (1 - rho q) ^ q := by
  simp only [rho_def, hq, ↓reduceDIte]
  exact (existsUnique_rho hq).choose_spec.1.2

/-- Any $x \in (0, 1)$ satisfying $x = (1 - x)^q$ for $q \ge 1$ equals `rho q`. -/
theorem eq_rho_of_mem_Ioo {q : ℕ} {x : ℝ} (hq : 1 ≤ q) (hx : x ∈ Set.Ioo 0 1)
    (heq : x = (1 - x) ^ q) : x = rho q := by
  simp only [rho_def, hq, ↓reduceDIte]
  exact (existsUnique_rho hq).choose_spec.2 x ⟨hx, heq⟩

/-- For $q = 1$, the unique solution to $x = 1 - x$ in $(0, 1)$ is $\rho_1 = 1 / 2$. -/
@[simp, grind =]
theorem rho_one : rho 1 = 1 / 2 :=
  (eq_rho_of_mem_Ioo le_rfl ⟨by norm_num, by norm_num⟩ (by norm_num)).symm

/-- For every integer $q \ge 2$, the characteristic root satisfies $\rho_q < 1 / 2$. -/
theorem rho_lt_half {q : ℕ} (hq : 2 ≤ q) : rho q < 1 / 2 := by
  have hq1 : 1 ≤ q := by omega
  by_contra hge
  push Not at hge
  have hsub_nn : 0 ≤ 1 - rho q := (one_sub_rho_pos hq1).le
  have hsub_le : 1 - rho q ≤ 1 / 2 := by linarith
  have hpow1 : (1 - rho q) ^ q ≤ (1 / 2 : ℝ) ^ q := pow_le_pow_left₀ hsub_nn hsub_le q
  have hpow2 : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have heq := rho_eq_one_sub_pow hq1
  linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-- For $q \ge 1$, $\ln \rho_q < 0$. -/
theorem log_rho_neg {q : ℕ} (hq : 1 ≤ q) : Real.log (rho q) < 0 :=
  Real.log_neg (rho_pos hq) (rho_lt_one hq)

/-- For $q \ge 1$, $\ln(1 / \rho_q) > 0$. -/
theorem log_one_div_rho_pos {q : ℕ} (hq : 1 ≤ q) : 0 < Real.log (1 / rho q) := by
  rw [one_div, Real.log_inv]
  exact neg_pos.mpr (log_rho_neg hq)

end CharacteristicRoot

/-! ### Binomial Chernoff bounds -/

section BinomialChernoff

/-- Direct lower-tail multiplicative Chernoff bound on `Bin(n, p)`:
$\mathrm{Bin}(n, p)\{k \mid k < np/2\} \le \exp(-np/8)$. -/
theorem binomial_real_lt_half_mul_le_exp (n : ℕ) (p : unitInterval) :
    Bin(n, p).real {k : ℕ | (k : ℝ) < (n : ℝ) * (p : ℝ) / 2} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) / 8) := by
  calc
    Bin(n, p).real {k : ℕ | (k : ℝ) < (n : ℝ) * (p : ℝ) / 2}
      ≤ Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * n)} := by
        refine MeasureTheory.measureReal_mono fun k hk ↦ ?_
        simp only [Set.mem_ofPred_eq] at hk ⊢
        linarith
    _ ≤ Real.exp (-((p : ℝ) * n) * (1 / 2 : ℝ) ^ 2 / 2) :=
        ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp n p (by norm_num)
    _ = Real.exp (-((n : ℝ) * (p : ℝ)) / 8) := by
        congr 1
        ring

/-- Direct upper-tail multiplicative Chernoff bound on `Bin(n, p)`:
$\mathrm{Bin}(n, p)\{k \mid 2np < k\} \le \exp(-np/3)$. -/
theorem binomial_real_gt_two_mul_le_exp (n : ℕ) (p : unitInterval) :
    Bin(n, p).real {k : ℕ | 2 * ((n : ℝ) * (p : ℝ)) < (k : ℝ)} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) / 3) := by
  calc
    Bin(n, p).real {k : ℕ | 2 * ((n : ℝ) * (p : ℝ)) < (k : ℝ)}
      ≤ Bin(n, p).real {k : ℕ | (1 + (1 : ℝ)) * ((p : ℝ) * n) ≤ (k : ℝ)} := by
        refine MeasureTheory.measureReal_mono fun k hk ↦ ?_
        simp only [Set.mem_ofPred_eq] at hk ⊢
        linarith
    _ ≤ Real.exp (-((p : ℝ) * n) * (1 : ℝ) ^ 2 / 3) :=
        ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp_div_three n p (by norm_num) le_rfl
    _ = Real.exp (-((n : ℝ) * (p : ℝ)) / 3) := by
        congr 1
        ring

/-- Multiplicative lower-tail Chernoff bound for a binomial random variable
$X \sim \mathrm{Bin}(n, p)$: $P(X < np/2) \le \exp(-np/8)$. -/
theorem measureReal_lt_half_mul_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : ProbabilityTheory.HasLaw X Bin(n, p) P) :
    P.real {ω | (X ω : ℝ) < (n : ℝ) * (p : ℝ) / 2} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) / 8) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) < (n : ℝ) * (p : ℝ) / 2)
    MeasurableSet.of_discrete]
  exact binomial_real_lt_half_mul_le_exp n p

/-- Multiplicative upper-tail Chernoff bound for a binomial random variable
$X \sim \mathrm{Bin}(n, p)$: $P(X > 2np) \le \exp(-np/3)$. -/
theorem measureReal_gt_two_mul_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : ProbabilityTheory.HasLaw X Bin(n, p) P) :
    P.real {ω | 2 * ((n : ℝ) * (p : ℝ)) < (X ω : ℝ)} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) / 3) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ 2 * ((n : ℝ) * (p : ℝ)) < (k : ℝ))
    MeasurableSet.of_discrete]
  exact binomial_real_gt_two_mul_le_exp n p

end BinomialChernoff

/-! ### Product inequality and binomial ratio / partial-sum estimates -/

section ProductAndBinomialEstimates

/-- Truncated-difference product inequality: for $0 \le x_i \le 1$ and $y_i \ge 0$ ($i \in s$),
$\prod_{i \in s} x_i - \sum_{i \in s} y_i \le \prod_{i \in s} \max(x_i - y_i, 0)$. -/
theorem prod_max_sub_ge_prod_sub_sum {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∏ i ∈ s, x i) - (∑ i ∈ s, y i) ≤ ∏ i ∈ s, max (x i - y i) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hx0_a : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have hx1_a : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
    have hy_a : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hx0_s : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hx1_s : ∀ i ∈ s, x i ≤ 1 := fun i hi ↦ hx1 i (Finset.mem_insert_of_mem hi)
    have hy_s : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    have hih : (∏ i ∈ s, x i) - (∑ i ∈ s, y i) ≤ ∏ i ∈ s, max (x i - y i) 0 :=
      ih hx0_s hx1_s hy_s
    set P : ℝ := ∏ i ∈ s, x i
    set Q : ℝ := ∏ i ∈ s, max (x i - y i) 0
    set S : ℝ := ∑ i ∈ s, y i
    set z : ℝ := max (x a - y a) 0
    have hP1 : P ≤ 1 := Finset.prod_le_one₀ hx0_s hx1_s
    have hS0 : 0 ≤ S := Finset.sum_nonneg hy_s
    have hz0 : 0 ≤ z := le_max_right _ _
    have hzx : z ≤ x a := max_le (by linarith) hx0_a
    have hz1 : z ≤ 1 := hzx.trans hx1_a
    have hpart1 : x a * P - z * P ≤ y a := by
      calc
        x a * P - z * P = (x a - z) * P := by ring
        _ ≤ (x a - z) * 1 := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr hzx)
        _ ≤ y a := by linarith [le_max_left (x a - y a) 0]
    have hpart2 : z * P - z * S ≤ z * Q := by
      calc
        z * P - z * S = z * (P - S) := by ring
        _ ≤ z * Q := mul_le_mul_of_nonneg_left hih hz0
    have hpart3 : z * S ≤ S := by
      have : 0 ≤ (1 - z) * S := mul_nonneg (sub_nonneg.mpr hz1) hS0
      linarith
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    change x a * P - (y a + S) ≤ z * Q
    linarith

/-- Integer expression for $\lceil k^2 / 2 \rceil$: for every $k \in \mathbb{N}$,
$\lceil k^2 / 2 \rceil = (k^2 + 1) / 2$. -/
theorem ceil_sq_div_two_eq (k : ℕ) : Nat.ceil ((k : ℝ) ^ 2 / 2) = (k ^ 2 + 1) / 2 := by
  have hm : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
  rw [← hm]
  set m : ℕ := k ^ 2
  set q : ℕ := m / 2
  have hmod : m = 2 * q ∨ m = 2 * q + 1 := by omega
  rcases hmod with h_even | h_odd
  · have hdiv : (m + 1) / 2 = q := by omega
    have hreal : (m : ℝ) / 2 = (q : ℝ) := by
      rw [h_even]
      push_cast
      ring
    rw [hreal, Nat.ceil_natCast, hdiv]
  · have hdiv : (m + 1) / 2 = q + 1 := by omega
    rw [hdiv]
    refine le_antisymm ?_ ?_
    · refine Nat.ceil_le.mpr ?_
      rw [h_odd]
      push_cast
      linarith
    · by_contra hlt
      push Not at hlt
      have hle : Nat.ceil ((m : ℝ) / 2) ≤ q := by omega
      have hval : (m : ℝ) / 2 ≤ (q : ℝ) := Nat.ceil_le.mp hle
      rw [h_odd] at hval
      push_cast at hval
      linarith

/-- For every $k \in \mathbb{N}$, $\lceil k^2 / 2 \rceil \le \lfloor k^2 / 2 \rfloor + 1$. -/
theorem floor_sq_div_two_add_one_ge_ceil (k : ℕ) :
    Nat.ceil ((k : ℝ) ^ 2 / 2) ≤ k ^ 2 / 2 + 1 := by
  rw [ceil_sq_div_two_eq]
  omega

private lemma descFactorial_cast_eq_prod (m k : ℕ) (hk : k ≤ m) :
    (Nat.descFactorial m k : ℝ) = ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Finset.prod_range_succ, mul_comm]
    congr 1
    exact Nat.cast_sub (by omega)

private lemma choose_div_choose_eq_prod {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose n k : ℝ) =
      ∏ i ∈ Finset.range k, (((m : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) := by
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (Nat.factorial k : ℝ) * (Nat.choose m k : ℝ) =
      ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ)) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      descFactorial_cast_eq_prod m k hkm]
  have h2 : (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) =
      ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      descFactorial_cast_eq_prod n k hkn]
  rw [Finset.prod_div_distrib, ← h1, ← h2, mul_div_mul_left _ _ hfac_ne]

/-- Half-set binomial ratio bound in $(1/2)^{k + 1}$ form: for every $k \ge 1$ and every
$s \ge \lceil k^2 / 2 \rceil$, $(1 / 2)^{k + 1} \le \binom{s}{k} / \binom{k^2}{k}$. -/
theorem half_pow_le_binomial_ratio {k s : ℕ} (hk : 1 ≤ k)
    (hs : Nat.ceil ((k : ℝ) ^ 2 / 2) ≤ s) :
    (1 / 2 : ℝ) ^ (k + 1) ≤ (Nat.choose s k : ℝ) / (Nat.choose (k ^ 2) k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hs1 : 1 ≤ s := by
      have hc := ceil_sq_div_two_eq 1
      rw [hc] at hs
      omega
    simp only [one_pow, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, div_one]
    have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith [show (1 / 2 : ℝ) ^ (1 + 1) = 1 / 4 by norm_num]
  · have hk_ge2 : 2 ≤ k := hk2
    have hks : k ≤ s := by
      have h2k : 2 * k ≤ k ^ 2 := by nlinarith
      have hc : (k ^ 2 + 1) / 2 ≤ s := by rwa [← ceil_sq_div_two_eq]
      omega
    have hkk2 : k ≤ k ^ 2 := by nlinarith
    have hs_real : (k : ℝ) ^ 2 / 2 ≤ (s : ℝ) :=
      (Nat.le_ceil ((k : ℝ) ^ 2 / 2)).trans (by exact_mod_cast hs)
    rw [choose_div_choose_eq_prod hks hkk2]
    have hk2_cast : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    simp_rw [hk2_cast]
    have hfactor : ∀ i ∈ Finset.range k,
        (1 / 2 : ℝ) * max (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) 0 ≤
          ((s : ℝ) - (i : ℝ)) / ((k : ℝ) ^ 2 - (i : ℝ)) := by
      intro i hi
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hi_real : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi_lt
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      have hden_pos : 0 < (k : ℝ) ^ 2 - (i : ℝ) := by nlinarith
      have hsub_nn : 0 ≤ 1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ)) := by
        rw [sub_nonneg, div_le_one hden_pos]
        nlinarith
      rw [max_eq_left hsub_nn]
      have halg : (1 / 2 : ℝ) * (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) =
          ((k : ℝ) ^ 2 / 2 - (i : ℝ)) / ((k : ℝ) ^ 2 - (i : ℝ)) := by
        field_simp [hden_pos.ne']
        ring
      rw [halg]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hprod1 :
        (1 / 2 : ℝ) ^ k *
          (∏ i ∈ Finset.range k, max (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) 0) ≤
          ∏ i ∈ Finset.range k, (((s : ℝ) - (i : ℝ)) / ((k : ℝ) ^ 2 - (i : ℝ))) := by
      calc
        (1 / 2 : ℝ) ^ k *
            (∏ i ∈ Finset.range k, max (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) 0)
          = ∏ i ∈ Finset.range k,
              ((1 / 2 : ℝ) * max (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) 0) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, (((s : ℝ) - (i : ℝ)) / ((k : ℝ) ^ 2 - (i : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfactor
    have hbern := prod_max_sub_ge_prod_sub_sum (Finset.range k)
      (x := fun _ ↦ (1 : ℝ)) (y := fun i ↦ (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ)))
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
      (fun i hi ↦ by
        have hi_lt : (i : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        exact div_nonneg (Nat.cast_nonneg i) (by nlinarith))
    simp only [Finset.prod_const_one] at hbern
    have hsum_le : (∑ i ∈ Finset.range k, (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) ≤ 1 / 2 := by
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      have hden_k : 0 < (k : ℝ) ^ 2 - (k : ℝ) := by nlinarith
      have hterm : ∀ i ∈ Finset.range k,
          (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ)) ≤ (i : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ)) := by
        intro i hi
        have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) hden_k (by linarith)
      have hsum_id : (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have hnat := Finset.sum_range_id_mul_two k
        have hcast : ((∑ i ∈ Finset.range k, i) * 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] at hcast
        linarith
      calc
        (∑ i ∈ Finset.range k, (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ)))
          ≤ ∑ i ∈ Finset.range k, (i : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ)) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range k, (i : ℝ)) / ((k : ℝ) ^ 2 - (k : ℝ)) :=
            (Finset.sum_div _ _ _).symm
        _ = ((k : ℝ) * ((k : ℝ) - 1) / 2) / ((k : ℝ) ^ 2 - (k : ℝ)) := by rw [hsum_id]
        _ = 1 / 2 := by
            rw [div_eq_iff hden_k.ne']
            ring
    have hhalf_le_prod :
        (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range k, max (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) 0 := by
      linarith
    calc
      (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ (1 / 2 : ℝ) k
      _ ≤ (1 / 2 : ℝ) ^ k *
            (∏ i ∈ Finset.range k, max (1 - (i : ℝ) / ((k : ℝ) ^ 2 - (i : ℝ))) 0) :=
          mul_le_mul_of_nonneg_left hhalf_le_prod (by positivity)
      _ ≤ ∏ i ∈ Finset.range k, (((s : ℝ) - (i : ℝ)) / ((k : ℝ) ^ 2 - (i : ℝ))) := hprod1

/-- Half-set binomial ratio bound: for every integer $k \ge 1$ and every
$s \ge \lceil k^2 / 2 \rceil$, $2^{-(k + 1)} \le \binom{s}{k} / \binom{k^2}{k}$. -/
theorem half_binomial_ratio_ge {k s : ℕ} (hk : 1 ≤ k)
    (hs : Nat.ceil ((k : ℝ) ^ 2 / 2) ≤ s) :
    (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ (Nat.choose s k : ℝ) / (Nat.choose (k ^ 2) k : ℝ) := by
  have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (1 / 2 : ℝ) ^ (k + 1) := by
    have hexp : -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hpow]
  exact half_pow_le_binomial_ratio hk hs

/-- Standard binomial partial-sum upper bound: for every integer $M$ and real $0 < x \le M$,
$\sum_{z < x} \binom{M}{z} \le (\mathrm{e} M / x)^x$. -/
theorem sum_choose_lt_le_exp_mul_div_rpow {M : ℕ} {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ M) :
    (∑ z ∈ (Finset.range (M + 1)).filter (fun z : ℕ ↦ (z : ℝ) < x), (Nat.choose M z : ℝ)) ≤
      (Real.exp 1 * (M : ℝ) / x) ^ x := by
  have hM_pos : 0 < (M : ℝ) := hx0.trans_le hxM
  set t : ℝ := x / (M : ℝ)
  have ht_pos : 0 < t := div_pos hx0 hM_pos
  have ht_le_one : t ≤ 1 := (div_le_one hM_pos).mpr hxM
  have ht_rpow_pos : 0 < t ^ x := Real.rpow_pos_of_pos ht_pos x
  have hterm : ∀ z ∈ (Finset.range (M + 1)).filter (fun z : ℕ ↦ (z : ℝ) < x),
      t ^ x * (Nat.choose M z : ℝ) ≤ (Nat.choose M z : ℝ) * t ^ z := by
    intro z hz
    have hz_lt : (z : ℝ) < x := (Finset.mem_filter.mp hz).2
    have hrpow : t ^ x ≤ t ^ z := by
      rw [← Real.rpow_natCast t z, Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos ht_pos]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hz_lt.le (Real.log_nonpos ht_pos.le ht_le_one))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)
  have hsum1 :
      t ^ x *
        (∑ z ∈ (Finset.range (M + 1)).filter (fun z : ℕ ↦ (z : ℝ) < x), (Nat.choose M z : ℝ)) ≤
        ∑ z ∈ Finset.range (M + 1), (Nat.choose M z : ℝ) * t ^ z := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z _ _ ↦ by positivity)
  have hbinom : (∑ z ∈ Finset.range (M + 1), (Nat.choose M z : ℝ) * t ^ z) = (t + 1) ^ M := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  have hexp_bound : (t + 1) ^ M ≤ Real.exp x := by
    have hbase : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    calc
      (t + 1) ^ M ≤ (Real.exp t) ^ M := pow_le_pow_left₀ (by positivity) hbase M
      _ = Real.exp ((M : ℝ) * t) := (Real.exp_nat_mul t M).symm
      _ = Real.exp x := by
          congr 1
          dsimp only [t]
          exact mul_div_cancel₀ x hM_pos.ne'
  have hmul_le :
      t ^ x *
        (∑ z ∈ (Finset.range (M + 1)).filter (fun z : ℕ ↦ (z : ℝ) < x), (Nat.choose M z : ℝ)) ≤
        Real.exp x :=
    hsum1.trans (hbinom.symm ▸ hexp_bound)
  have hdiv_le :
      (∑ z ∈ (Finset.range (M + 1)).filter (fun z : ℕ ↦ (z : ℝ) < x), (Nat.choose M z : ℝ)) ≤
        Real.exp x / t ^ x := by
    rw [le_div_iff₀ ht_rpow_pos, mul_comm]
    exact hmul_le
  refine hdiv_le.trans_eq ?_
  have hrhs_eq : Real.exp 1 * (M : ℝ) / x = Real.exp 1 / t := by
    dsimp only [t]
    rw [div_div_eq_mul_div]
  rw [hrhs_eq, Real.div_rpow (Real.exp_pos 1).le ht_pos.le x]
  congr 1
  rw [Real.rpow_def_of_pos (Real.exp_pos 1) x, Real.log_exp, one_mul]

/-- Falling-product binomial ratio lower bound: for integers $m \le t$, $\ell \le t$, and
$t \ge 1$, $\max(m/t - (\ell - 1)/t, 0)^\ell \le \binom{m}{\ell} / \binom{t}{\ell}$. -/
theorem binomial_ratio_ge_max_sub_pow {t m ℓ : ℕ} (hm : m ≤ t) (hℓ : ℓ ≤ t) (ht : 1 ≤ t) :
    max ((m : ℝ) / (t : ℝ) - ((ℓ : ℝ) - 1) / (t : ℝ)) 0 ^ ℓ ≤
      (Nat.choose m ℓ : ℝ) / (Nat.choose t ℓ : ℝ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp
  · have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
    rcases lt_or_ge m ℓ with hm_lt | hℓm
    · have hm_le : (m : ℝ) ≤ (ℓ : ℝ) - 1 := by
        have : m + 1 ≤ ℓ := hm_lt
        have hcast : (m : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast this
        linarith
      have hsub_nonpos : (m : ℝ) / (t : ℝ) - ((ℓ : ℝ) - 1) / (t : ℝ) ≤ 0 := by
        rw [← sub_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le
      rw [max_eq_right hsub_nonpos, zero_pow hℓ_pos.ne']
      positivity
    · rw [choose_div_choose_eq_prod hℓm hℓ]
      have hℓ_pos_real : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      have hnum_pos : 0 < (m : ℝ) - ((ℓ : ℝ) - 1) := by
        have hcast : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓm
        linarith
      have hdiff_eq :
          (m : ℝ) / (t : ℝ) - ((ℓ : ℝ) - 1) / (t : ℝ) =
            ((m : ℝ) - ((ℓ : ℝ) - 1)) / (t : ℝ) := (sub_div _ _ _).symm
      have hdiff_nn : 0 ≤ (m : ℝ) / (t : ℝ) - ((ℓ : ℝ) - 1) / (t : ℝ) := by
        rw [hdiff_eq]
        exact div_nonneg hnum_pos.le ht_pos.le
      rw [max_eq_left hdiff_nn, hdiff_eq]
      have hfactor : ∀ i ∈ Finset.range ℓ,
          ((m : ℝ) - ((ℓ : ℝ) - 1)) / (t : ℝ) ≤
            ((m : ℝ) - (i : ℝ)) / ((t : ℝ) - (i : ℝ)) := by
        intro i hi
        have hi_lt : i < ℓ := Finset.mem_range.mp hi
        have hi_le : (i : ℝ) ≤ (ℓ : ℝ) - 1 := by
          have h1 : (i : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hi_lt
          linarith
        have hℓ_le_t : (ℓ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hℓ
        have hm_le_t : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hm
        have hden_ℓ : 0 < (t : ℝ) - ((ℓ : ℝ) - 1) := by linarith
        have hden_i : 0 < (t : ℝ) - (i : ℝ) := by linarith
        have hstep1 :
            ((m : ℝ) - ((ℓ : ℝ) - 1)) / (t : ℝ) ≤
              ((m : ℝ) - ((ℓ : ℝ) - 1)) / ((t : ℝ) - ((ℓ : ℝ) - 1)) :=
          div_le_div_of_nonneg_left hnum_pos.le hden_ℓ (by linarith)
        have hstep2 :
            ((m : ℝ) - ((ℓ : ℝ) - 1)) / ((t : ℝ) - ((ℓ : ℝ) - 1)) ≤
              ((m : ℝ) - (i : ℝ)) / ((t : ℝ) - (i : ℝ)) := by
          have hid1 :
              ((m : ℝ) - ((ℓ : ℝ) - 1)) / ((t : ℝ) - ((ℓ : ℝ) - 1)) =
                1 - ((t : ℝ) - (m : ℝ)) / ((t : ℝ) - ((ℓ : ℝ) - 1)) := by
            field_simp [hden_ℓ.ne']
            ring
          have hid2 :
              ((m : ℝ) - (i : ℝ)) / ((t : ℝ) - (i : ℝ)) =
                1 - ((t : ℝ) - (m : ℝ)) / ((t : ℝ) - (i : ℝ)) := by
            field_simp [hden_i.ne']
            ring
          rw [hid1, hid2]
          have hdiv_mono :
              ((t : ℝ) - (m : ℝ)) / ((t : ℝ) - (i : ℝ)) ≤
                ((t : ℝ) - (m : ℝ)) / ((t : ℝ) - ((ℓ : ℝ) - 1)) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hm_le_t) hden_ℓ (by linarith)
          linarith
        exact hstep1.trans hstep2
      calc
        (((m : ℝ) - ((ℓ : ℝ) - 1)) / (t : ℝ)) ^ ℓ
          = ∏ _i ∈ Finset.range ℓ, (((m : ℝ) - ((ℓ : ℝ) - 1)) / (t : ℝ)) := by
              rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range ℓ, (((m : ℝ) - (i : ℝ)) / ((t : ℝ) - (i : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hdiff_eq ▸ hdiff_nn) hfactor

end ProductAndBinomialEstimates

/-! ### Stochastic $(q + 1) \times q$ array inequalities -/

section StochasticArray

private noncomputable def exactArrayAuxG (q : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 - min x (1 - rho q)) / Real.log (rho q)

private lemma exactArrayAuxG_of_le {q : ℕ} {x : ℝ} (hx : x ≤ 1 - rho q) :
    exactArrayAuxG q x = Real.log (1 - x) / Real.log (rho q) := by
  simp [exactArrayAuxG, min_eq_left hx]

private lemma exactArrayAuxG_of_ge {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 1 - rho q ≤ x) :
    exactArrayAuxG q x = 1 := by
  have hlog_ne : Real.log (rho q) ≠ 0 := (log_rho_neg hq).ne
  simp [exactArrayAuxG, min_eq_right hx, hlog_ne]

private lemma exactArrayAuxG_zero {q : ℕ} (hq : 1 ≤ q) : exactArrayAuxG q 0 = 0 := by
  rw [exactArrayAuxG_of_le (one_sub_rho_pos hq).le]
  simp

private lemma exactArrayAuxG_rho {q : ℕ} (hq : 2 ≤ q) :
    exactArrayAuxG q (rho q) = 1 / (q : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hlt : rho q < 1 / 2 := rho_lt_half hq
  have hle : rho q ≤ 1 - rho q := by linarith
  rw [exactArrayAuxG_of_le hle]
  have hpow : rho q = (1 - rho q) ^ q := rho_eq_one_sub_pow hq1
  have ha_pos : 0 < 1 - rho q := one_sub_rho_pos hq1
  have ha_lt_one : 1 - rho q < 1 := by linarith [rho_pos hq1]
  have hlog_a_ne : Real.log (1 - rho q) ≠ 0 := (Real.log_neg ha_pos ha_lt_one).ne
  have hlog_rho : Real.log (rho q) = (q : ℝ) * Real.log (1 - rho q) := by
    conv_lhs => rw [hpow]
    exact Real.log_pow (1 - rho q) q
  rw [hlog_rho]
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  field_simp [hlog_a_ne, hq_ne]

private lemma continuous_exactArrayAuxG {q : ℕ} (hq : 1 ≤ q) :
    Continuous (exactArrayAuxG q) := by
  have hpos : ∀ x : ℝ, 1 - min x (1 - rho q) ≠ 0 := fun x ↦ by
    have hle : min x (1 - rho q) ≤ 1 - rho q := min_le_right x (1 - rho q)
    have hgt : 0 < 1 - min x (1 - rho q) := by linarith [rho_pos hq]
    exact hgt.ne'
  exact ((continuous_const.sub (continuous_id.min continuous_const)).log hpos).div_const _

private lemma monotone_exactArrayAuxG {q : ℕ} (hq : 1 ≤ q) :
    Monotone (exactArrayAuxG q) := by
  intro x y hxy
  dsimp only [exactArrayAuxG]
  have hmin : min x (1 - rho q) ≤ min y (1 - rho q) := min_le_min_right (1 - rho q) hxy
  have hy_pos : 0 < 1 - min y (1 - rho q) := by
    have : min y (1 - rho q) ≤ 1 - rho q := min_le_right y (1 - rho q)
    linarith [rho_pos hq]
  have hlog : Real.log (1 - min y (1 - rho q)) ≤ Real.log (1 - min x (1 - rho q)) :=
    Real.log_le_log hy_pos (by linarith)
  exact div_le_div_of_nonpos_of_le (log_rho_neg hq).le hlog

private lemma exactArrayAuxG_nonneg {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ exactArrayAuxG q x := by
  rw [← exactArrayAuxG_zero hq]
  exact monotone_exactArrayAuxG hq hx

private lemma exactArrayAuxG_convex_segment {q : ℕ} (hq : 1 ≤ q) {x y u v : ℝ}
    (hx : x ≤ 1 - rho q) (hy : y ≤ 1 - rho q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    exactArrayAuxG q (u * x + v * y) ≤
      u * exactArrayAuxG q x + v * exactArrayAuxG q y := by
  have hcomb_le : u * x + v * y ≤ 1 - rho q := by
    calc
      u * x + v * y ≤ u * (1 - rho q) + v * (1 - rho q) :=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
      _ = 1 - rho q := by linear_combination (1 - rho q) * huv
  rw [exactArrayAuxG_of_le hcomb_le, exactArrayAuxG_of_le hx, exactArrayAuxG_of_le hy]
  set X : ℝ := 1 - x
  set Y : ℝ := 1 - y
  set Z : ℝ := u * X + v * Y
  have hX : 0 < X := by dsimp only [X]; linarith [rho_pos hq]
  have hY : 0 < Y := by dsimp only [Y]; linarith [rho_pos hq]
  have hZ_eq : 1 - (u * x + v * y) = Z := by
    dsimp only [Z, X, Y]
    linear_combination -huv
  have hZ : 0 < Z := by
    rw [← hZ_eq]
    linarith [rho_pos hq]
  have hlogX : Real.log X - Real.log Z ≤ X / Z - 1 := by
    rw [← Real.log_div hX.ne' hZ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hX hZ)
  have hlogY : Real.log Y - Real.log Z ≤ Y / Z - 1 := by
    rw [← Real.log_div hY.ne' hZ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hY hZ)
  have hconc : u * Real.log X + v * Real.log Y ≤ Real.log Z := by
    have hmulX : u * (Real.log X - Real.log Z) ≤ u * (X / Z - 1) :=
      mul_le_mul_of_nonneg_left hlogX hu
    have hmulY : v * (Real.log Y - Real.log Z) ≤ v * (Y / Z - 1) :=
      mul_le_mul_of_nonneg_left hlogY hv
    have hrhs : u * (X / Z - 1) + v * (Y / Z - 1) = 0 := by
      have hdiv : (u * X + v * Y) / Z = 1 := div_self hZ.ne'
      calc
        u * (X / Z - 1) + v * (Y / Z - 1) = (u * X + v * Y) / Z - (u + v) := by ring
        _ = 1 - 1 := by rw [hdiv, huv]
        _ = 0 := sub_self 1
    have hlhs :
        u * (Real.log X - Real.log Z) + v * (Real.log Y - Real.log Z) =
          u * Real.log X + v * Real.log Y - Real.log Z := by
      calc
        u * (Real.log X - Real.log Z) + v * (Real.log Y - Real.log Z)
          = u * Real.log X + v * Real.log Y - (u + v) * Real.log Z := by ring
        _ = u * Real.log X + v * Real.log Y - Real.log Z := by rw [huv, one_mul]
    linarith
  rw [hZ_eq]
  have hdiv :
      Real.log Z / Real.log (rho q) ≤
        (u * Real.log X + v * Real.log Y) / Real.log (rho q) :=
    div_le_div_of_nonpos_of_le (log_rho_neg hq).le hconc
  refine hdiv.trans_eq ?_
  ring

private lemma sum_exactArrayAuxG_le_of_exists_ge {q : ℕ} (hq : 2 ≤ q)
    {z : Fin (q + 1) → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hsum : (∑ i : Fin (q + 1), z i) = 1)
    {i₀ : Fin (q + 1)} (hi₀ : 1 - rho q ≤ z i₀) :
    (∑ i : Fin (q + 1), exactArrayAuxG q (z i)) ≤ 1 + 1 / (q : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hg_i₀ : exactArrayAuxG q (z i₀) = 1 := exactArrayAuxG_of_ge hq1 hi₀
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ exactArrayAuxG q (z i)) (Finset.mem_univ i₀),
    hg_i₀]
  set m : ℝ := ∑ i ∈ Finset.univ.erase i₀, z i
  have hm_eq : z i₀ + m = 1 := by
    dsimp only [m]
    rwa [Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀)]
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i _ ↦ hz0 i
  have hm_le_rho : m ≤ rho q := by linarith
  have hrho_lt_a : rho q < 1 - rho q := by linarith [rho_lt_half hq]
  rcases hm_nn.eq_or_lt with hm_zero | hm_pos
  · have hall0 : ∀ i ∈ Finset.univ.erase i₀, z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hz0 i).mp hm_zero.symm
    have hsum0 : (∑ i ∈ Finset.univ.erase i₀, exactArrayAuxG q (z i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, exactArrayAuxG_zero hq1]
    rw [hsum0]
    have h1q : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  · have hterm : ∀ i ∈ Finset.univ.erase i₀,
        exactArrayAuxG q (z i) ≤ (z i / m) * exactArrayAuxG q m := by
      intro i hi
      have hzi_le_m : z i ≤ m := Finset.single_le_sum (fun k _ ↦ hz0 k) hi
      have hu : 0 ≤ z i / m := div_nonneg (hz0 i) hm_pos.le
      have hv : 0 ≤ 1 - z i / m := sub_nonneg.mpr ((div_le_one hm_pos).mpr hzi_le_m)
      have hconv := exactArrayAuxG_convex_segment hq1
        (hm_le_rho.trans hrho_lt_a.le) (one_sub_rho_pos hq1).le hu hv (add_sub_cancel _ _)
      have hcomb : z i / m * m + (1 - z i / m) * 0 = z i := by
        rw [mul_zero, add_zero, div_mul_cancel₀ _ hm_pos.ne']
      rw [hcomb, exactArrayAuxG_zero hq1, mul_zero, add_zero] at hconv
      exact hconv
    have hsum_erase :
        (∑ i ∈ Finset.univ.erase i₀, exactArrayAuxG q (z i)) ≤ exactArrayAuxG q m := by
      calc
        (∑ i ∈ Finset.univ.erase i₀, exactArrayAuxG q (z i))
          ≤ ∑ i ∈ Finset.univ.erase i₀, (z i / m) * exactArrayAuxG q m :=
              Finset.sum_le_sum hterm
        _ = ((∑ i ∈ Finset.univ.erase i₀, z i) / m) * exactArrayAuxG q m := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
        _ = exactArrayAuxG q m := by
              change (m / m) * exactArrayAuxG q m = exactArrayAuxG q m
              rw [div_self hm_pos.ne', one_mul]
    have hg_mono : exactArrayAuxG q m ≤ 1 / (q : ℝ) := by
      rw [← exactArrayAuxG_rho hq]
      exact monotone_exactArrayAuxG hq1 hm_le_rho
    linarith

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    have hfj : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    have hfs : Continuous (fun a ↦ ∑ i ∈ s, f i a) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd : Continuous (fun a ↦ f j a + ∑ i ∈ s, f i a) := hfj.add hfs
    exact hadd.congr fun a ↦ (Finset.sum_insert (f := fun i ↦ f i a) hj).symm

private lemma sum_exactArrayAuxG_le {q : ℕ} (hq : 2 ≤ q) {x : Fin (q + 1) → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hsum : (∑ i : Fin (q + 1), x i) = 1) :
    (∑ i : Fin (q + 1), exactArrayAuxG q (x i)) ≤ 1 + 1 / (q : ℝ) := by
  classical
  have hq1 : 1 ≤ q := by omega
  set a : ℝ := 1 - rho q
  have ha_gt_half : 1 / 2 < a := by
    dsimp only [a]
    linarith [rho_lt_half hq]
  have ha_lt_one : a < 1 := by
    dsimp only [a]
    linarith [rho_pos hq1]
  by_cases hex : ∃ i₀ : Fin (q + 1), a ≤ x i₀
  · rcases hex with ⟨i₀, hi₀⟩
    exact sum_exactArrayAuxG_le_of_exists_ge hq hx0 hsum hi₀
  · push Not at hex
    let K : Set (Fin (q + 1) → ℝ) :=
      (Set.pi Set.univ fun _ : Fin (q + 1) ↦ Set.Icc (0 : ℝ) a) ∩
        {z : Fin (q + 1) → ℝ | (∑ i : Fin (q + 1), z i) = 1}
    have hxK : x ∈ K := ⟨fun i _ ↦ ⟨hx0 i, (hex i).le⟩, hsum⟩
    have hK_compact : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
        (isClosed_eq (continuous_sum_finset Finset.univ fun i _ ↦ continuous_apply i)
          continuous_const)
    let h : (Fin (q + 1) → ℝ) → ℝ := fun z ↦ ∑ i : Fin (q + 1), exactArrayAuxG q (z i)
    have hh_cont : Continuous h :=
      continuous_sum_finset Finset.univ fun i _ ↦
        (continuous_exactArrayAuxG hq1).comp (continuous_apply i)
    rcases hK_compact.exists_isMaxOn ⟨x, hxK⟩ hh_cont.continuousOn with ⟨z₀, hz₀K, hz₀max⟩
    let Mset : Set (Fin (q + 1) → ℝ) := {z ∈ K | ∀ y ∈ K, h y ≤ h z}
    have hz₀M : z₀ ∈ Mset := ⟨hz₀K, fun y hy ↦ isMaxOn_iff.mp hz₀max y hy⟩
    let bset : (Fin (q + 1) → ℝ) → Finset (Fin (q + 1)) :=
      fun z ↦ Finset.univ.filter fun i : Fin (q + 1) ↦ z i = 0 ∨ z i = a
    let counts : Finset ℕ :=
      (Finset.range (q + 2)).filter fun k ↦ ∃ z ∈ Mset, (bset z).card = k
    have hcounts_ne : counts.Nonempty := by
      refine ⟨(bset z₀).card, Finset.mem_filter.mpr ⟨?_, z₀, hz₀M, rfl⟩⟩
      have hcard : (bset z₀).card ≤ Fintype.card (Fin (q + 1)) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hcard
      exact Finset.mem_range.mpr (by omega)
    have hmax_mem : counts.max' hcounts_ne ∈ counts := Finset.max'_mem counts hcounts_ne
    rcases (Finset.mem_filter.mp hmax_mem).2 with ⟨w, hwM, hw_card⟩
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hwM.1.1 i trivial).1
    have hwa : ∀ i, w i ≤ a := fun i ↦ (hwM.1.1 i trivial).2
    have hw_sum : (∑ i : Fin (q + 1), w i) = 1 := hwM.1.2
    have hno_two_interior : ∀ i₁ i₂ : Fin (q + 1), i₁ ≠ i₂ →
        i₁ ∉ bset w → i₂ ∉ bset w → False := by
      intro i₁ i₂ hne hi₁ hi₂
      simp only [bset, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi₁ hi₂
      have hw1_pos : 0 < w i₁ := lt_of_le_of_ne (hw0 i₁) (Ne.symm hi₁.1)
      have hw1_lt : w i₁ < a := lt_of_le_of_ne (hwa i₁) hi₁.2
      have hw2_pos : 0 < w i₂ := lt_of_le_of_ne (hw0 i₂) (Ne.symm hi₂.1)
      have hw2_lt : w i₂ < a := lt_of_le_of_ne (hwa i₂) hi₂.2
      set t₁ : ℝ := min (w i₁) (a - w i₂)
      set t₂ : ℝ := min (a - w i₁) (w i₂)
      have ht₁_pos : 0 < t₁ := lt_min hw1_pos (sub_pos.mpr hw2_lt)
      have ht₂_pos : 0 < t₂ := lt_min (sub_pos.mpr hw1_lt) hw2_pos
      have ht_sum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
      let w₁ : Fin (q + 1) → ℝ :=
        Function.update (Function.update w i₁ (w i₁ - t₁)) i₂ (w i₂ + t₁)
      let w₂ : Fin (q + 1) → ℝ :=
        Function.update (Function.update w i₁ (w i₁ + t₂)) i₂ (w i₂ - t₂)
      have hw₁_i₁ : w₁ i₁ = w i₁ - t₁ := by
        simp [w₁, Function.update_of_ne hne]
      have hw₁_i₂ : w₁ i₂ = w i₂ + t₁ := by
        simp [w₁]
      have hw₁_other : ∀ k, k ≠ i₁ → k ≠ i₂ → w₁ k = w k := fun k hk1 hk2 ↦ by
        simp [w₁, hk1, hk2]
      have hw₂_i₁ : w₂ i₁ = w i₁ + t₂ := by
        simp [w₂, Function.update_of_ne hne]
      have hw₂_i₂ : w₂ i₂ = w i₂ - t₂ := by
        simp [w₂]
      have hw₂_other : ∀ k, k ≠ i₁ → k ≠ i₂ → w₂ k = w k := fun k hk1 hk2 ↦ by
        simp [w₂, hk1, hk2]
      have hsum_pair : ∀ (u : Fin (q + 1) → ℝ) (d : ℝ),
          u i₁ = w i₁ - d → u i₂ = w i₂ + d →
          (∀ k, k ≠ i₁ → k ≠ i₂ → u k = w k) →
          (∑ k : Fin (q + 1), u k) = 1 := by
        intro u d hu1 hu2 hu_other
        have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        have hsplit_u :
            (∑ k : Fin (q + 1), u k) =
              u i₁ + (u i₂ + ∑ k ∈ (Finset.univ.erase i₁).erase i₂, u k) := by
          rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₁),
            ← Finset.add_sum_erase (Finset.univ.erase i₁) u hi₂_mem]
        have hsplit_w :
            (∑ k : Fin (q + 1), w k) =
              w i₁ + (w i₂ + ∑ k ∈ (Finset.univ.erase i₁).erase i₂, w k) := by
          rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁),
            ← Finset.add_sum_erase (Finset.univ.erase i₁) w hi₂_mem]
        have hrest :
            (∑ k ∈ (Finset.univ.erase i₁).erase i₂, u k) =
              ∑ k ∈ (Finset.univ.erase i₁).erase i₂, w k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          exact hu_other k hk1 hk2
        rw [hsplit_u, hu1, hu2, hrest]
        linarith [hw_sum, hsplit_w]
      have hw₁K : w₁ ∈ K := by
        refine ⟨fun k _ ↦ ?_, hsum_pair w₁ t₁ hw₁_i₁ hw₁_i₂ hw₁_other⟩
        by_cases hk1 : k = i₁
        · rw [hk1, hw₁_i₁]
          exact ⟨sub_nonneg.mpr (min_le_left _ _), by linarith [hwa i₁]⟩
        · by_cases hk2 : k = i₂
          · rw [hk2, hw₁_i₂]
            exact ⟨by linarith [hw0 i₂], by linarith [min_le_right (w i₁) (a - w i₂)]⟩
          · rw [hw₁_other k hk1 hk2]
            exact ⟨hw0 k, hwa k⟩
      have hw₂K : w₂ ∈ K := by
        refine ⟨fun k _ ↦ ?_,
          hsum_pair w₂ (-t₂) (by rw [hw₂_i₁]; ring) (by rw [hw₂_i₂]; ring) hw₂_other⟩
        by_cases hk1 : k = i₁
        · rw [hk1, hw₂_i₁]
          exact ⟨by linarith [hw0 i₁], by linarith [min_le_left (a - w i₁) (w i₂)]⟩
        · by_cases hk2 : k = i₂
          · rw [hk2, hw₂_i₂]
            exact ⟨sub_nonneg.mpr (min_le_right _ _), by linarith [hwa i₂]⟩
          · rw [hw₂_other k hk1 hk2]
            exact ⟨hw0 k, hwa k⟩
      set u : ℝ := t₂ / (t₁ + t₂)
      set v : ℝ := t₁ / (t₁ + t₂)
      have hu_pos : 0 < u := div_pos ht₂_pos ht_sum_pos
      have hv_pos : 0 < v := div_pos ht₁_pos ht_sum_pos
      have huv : u + v = 1 := by
        dsimp only [u, v]
        rw [← add_div, add_comm t₂ t₁, div_self ht_sum_pos.ne']
      have hw_comb : ∀ k : Fin (q + 1), u * w₁ k + v * w₂ k = w k := by
        intro k
        by_cases hk1 : k = i₁
        · rw [hk1, hw₁_i₁, hw₂_i₁]
          dsimp only [u, v]
          field_simp [ht_sum_pos.ne']
          ring
        · by_cases hk2 : k = i₂
          · rw [hk2, hw₁_i₂, hw₂_i₂]
            dsimp only [u, v]
            field_simp [ht_sum_pos.ne']
            ring
          · rw [hw₁_other k hk1 hk2, hw₂_other k hk1 hk2]
            linear_combination w k * huv
      have hh_conv : h w ≤ u * h w₁ + v * h w₂ := by
        dsimp only [h]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← hw_comb k]
        exact exactArrayAuxG_convex_segment hq1 (hw₁K.1 k trivial).2 (hw₂K.1 k trivial).2
          hu_pos.le hv_pos.le huv
      have hhw₁_le : h w₁ ≤ h w := hwM.2 w₁ hw₁K
      have hhw₂_le : h w₂ ≤ h w := hwM.2 w₂ hw₂K
      have hhw₁_ge : h w ≤ h w₁ := by
        by_contra hlt
        push Not at hlt
        have h1 : u * h w₁ < u * h w := mul_lt_mul_of_pos_left hlt hu_pos
        have h2 : v * h w₂ ≤ v * h w := mul_le_mul_of_nonneg_left hhw₂_le hv_pos.le
        have h3 : u * h w + v * h w = h w := by linear_combination h w * huv
        linarith
      have hw₁M : w₁ ∈ Mset := ⟨hw₁K, fun y hy ↦ (hwM.2 y hy).trans hhw₁_ge⟩
      have hb_sub : bset w ⊆ bset w₁ := by
        intro k hk
        have hk1 : k ≠ i₁ := fun h ↦ by subst h; simp [bset, hi₁] at hk
        have hk2 : k ≠ i₂ := fun h ↦ by subst h; simp [bset, hi₂] at hk
        simp only [bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rwa [hw₁_other k hk1 hk2]
      have hb_strict : bset w ⊂ bset w₁ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hb_sub, fun heq ↦ ?_⟩
        rcases min_cases (w i₁) (a - w i₂) with ⟨ht₁_eq, _⟩ | ⟨ht₁_eq, _⟩
        · have hw₁_zero : w₁ i₁ = 0 := by
            rw [hw₁_i₁]
            dsimp only [t₁]
            rw [ht₁_eq, sub_self]
          have hi₁_in : i₁ ∈ bset w₁ := by
            simp [bset, hw₁_zero]
          rw [← heq] at hi₁_in
          simp [bset, hi₁] at hi₁_in
        · have hw₁_a : w₁ i₂ = a := by
            rw [hw₁_i₂]
            dsimp only [t₁]
            rw [ht₁_eq, add_sub_cancel]
          have hi₂_in : i₂ ∈ bset w₁ := by
            simp [bset, hw₁_a]
          rw [← heq] at hi₂_in
          simp [bset, hi₂] at hi₂_in
      have hcard_lt : (bset w).card < (bset w₁).card := Finset.card_lt_card hb_strict
      have hw₁_in_counts : (bset w₁).card ∈ counts := by
        refine Finset.mem_filter.mpr ⟨?_, w₁, hw₁M, rfl⟩
        have hc : (bset w₁).card ≤ Fintype.card (Fin (q + 1)) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hc
        exact Finset.mem_range.mpr (by omega)
      have hle_max : (bset w₁).card ≤ counts.max' hcounts_ne :=
        Finset.le_max' counts (bset w₁).card hw₁_in_counts
      omega
    have hex_w_ge_a : ∃ i₀ : Fin (q + 1), a ≤ w i₀ := by
      by_contra hno_a
      push Not at hno_a
      have hpos_exists : ∃ i₁ : Fin (q + 1), 0 < w i₁ := by
        by_contra hall0
        push Not at hall0
        have hall_eq0 : ∀ i : Fin (q + 1), w i = 0 := fun i ↦ le_antisymm (hall0 i) (hw0 i)
        have : (∑ i : Fin (q + 1), w i) = 0 := by simp [hall_eq0]
        linarith [hw_sum]
      rcases hpos_exists with ⟨i₁, hi₁_pos⟩
      have hi₁_not_b : i₁ ∉ bset w := by
        simp [bset, hi₁_pos.ne', (hno_a i₁).ne]
      have hall_other_zero : ∀ k : Fin (q + 1), k ≠ i₁ → w k = 0 := by
        intro k hk
        by_contra hk_ne0
        have hk_not_b : k ∉ bset w := by
          simp [bset, hk_ne0, (hno_a k).ne]
        exact hno_two_interior k i₁ hk hk_not_b hi₁_not_b
      have hsum_i₁ : (∑ k : Fin (q + 1), w k) = w i₁ := by
        rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁)]
        have hzero : (∑ k ∈ Finset.univ.erase i₁, w k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hall_other_zero k (Finset.mem_erase.mp hk).1
        rw [hzero, add_zero]
      have hw_i₁_eq1 : w i₁ = 1 := hsum_i₁.symm.trans hw_sum
      linarith [hno_a i₁, ha_lt_one]
    rcases hex_w_ge_a with ⟨i₀, hi₀⟩
    exact (hwM.2 x hxK).trans (sum_exactArrayAuxG_le_of_exists_ge hq hw0 hw_sum hi₀)

/-- Exact column-stochastic $(q + 1) \times q$ array inequality: if every entry of $P$ is
nonnegative and each of the $q$ columns sums to $1$, then some row $i$ satisfies
$\rho_q \le \prod_{j = 1}^q (1 - P_{i, j})$. -/
theorem exists_row_prod_one_sub_ge_rho {q : ℕ} (hq : 1 ≤ q) {P : Fin (q + 1) → Fin q → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hsum : ∀ j, (∑ i : Fin (q + 1), P i j) = 1) :
    ∃ i : Fin (q + 1), rho q ≤ ∏ j : Fin q, (1 - P i j) := by
  rcases eq_or_lt_of_le hq with hq_eq1 | hq2
  · subst hq_eq1
    have hcol : P 0 0 + P 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using hsum 0
    by_cases h0 : P 0 0 ≤ 1 / 2
    · refine ⟨0, ?_⟩
      rw [rho_one, Fin.prod_univ_one]
      linarith
    · refine ⟨1, ?_⟩
      rw [rho_one, Fin.prod_univ_one]
      linarith
  · have hq_ge2 : 2 ≤ q := hq2
    by_contra hall_lt
    push Not at hall_lt
    set a : ℝ := 1 - rho q
    have ha_gt_half : 1 / 2 < a := by
      dsimp only [a]
      linarith [rho_lt_half hq_ge2]
    let S : Fin (q + 1) → ℝ := fun i ↦ ∑ j : Fin q, exactArrayAuxG q (P i j)
    have hS_ge_one : ∀ i : Fin (q + 1), 1 ≤ S i := by
      intro i
      by_cases hex : ∃ j₀ : Fin q, a ≤ P i j₀
      · rcases hex with ⟨j₀, hj₀⟩
        have hgj₀ : exactArrayAuxG q (P i j₀) = 1 := exactArrayAuxG_of_ge hq hj₀
        calc
          (1 : ℝ) = exactArrayAuxG q (P i j₀) := hgj₀.symm
          _ ≤ S i := Finset.single_le_sum (fun j _ ↦ exactArrayAuxG_nonneg hq (hP0 i j))
                (Finset.mem_univ j₀)
      · push Not at hex
        have hpos_factor : ∀ j : Fin q, 0 < 1 - P i j := fun j ↦ by
          have : P i j < 1 - rho q := hex j
          linarith [rho_pos hq]
        have hprod_pos : 0 < ∏ j : Fin q, (1 - P i j) :=
          Finset.prod_pos fun j _ ↦ hpos_factor j
        have hSi_eq :
            S i = Real.log (∏ j : Fin q, (1 - P i j)) / Real.log (rho q) := by
          dsimp only [S]
          have hcongr :
              (∑ j : Fin q, exactArrayAuxG q (P i j)) =
                ∑ j : Fin q, Real.log (1 - P i j) / Real.log (rho q) :=
            Finset.sum_congr rfl fun j _ ↦ exactArrayAuxG_of_le (hex j).le
          rw [hcongr, ← Finset.sum_div,
            Real.log_prod (fun j _ ↦ (hpos_factor j).ne')]
        have hlog_lt : Real.log (∏ j : Fin q, (1 - P i j)) < Real.log (rho q) :=
          Real.log_lt_log hprod_pos (hall_lt i)
        have hgt_one : 1 < Real.log (∏ j : Fin q, (1 - P i j)) / Real.log (rho q) := by
          rw [lt_div_iff_of_neg (log_rho_neg hq), one_mul]
          exact hlog_lt
        linarith [hSi_eq]
    have hex_no_big : ∃ i₀ : Fin (q + 1), ∀ j : Fin q, P i₀ j < a := by
      by_contra hno_row
      push Not at hno_row
      choose f hf using hno_row
      have hcard_lt : Fintype.card (Fin q) < Fintype.card (Fin (q + 1)) := by simp
      rcases Fintype.exists_ne_map_eq_of_card_lt f hcard_lt with ⟨i₁, i₂, hne, hfeq⟩
      set j : Fin q := f i₁
      have hj1 : a ≤ P i₁ j := hf i₁
      have hj2 : a ≤ P i₂ j := hfeq ▸ hf i₂
      have hpair_le : P i₁ j + P i₂ j ≤ ∑ i : Fin (q + 1), P i j := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ P i j) (Finset.mem_univ i₁)]
        have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        have hi₂_le : P i₂ j ≤ ∑ i ∈ Finset.univ.erase i₁, P i j :=
          Finset.single_le_sum (fun i _ ↦ hP0 i j) hi₂_mem
        linarith
      linarith [hsum j]
    rcases hex_no_big with ⟨i₀, hi₀⟩
    have hSi_star_gt : 1 < S i₀ := by
      have hpos_factor : ∀ j : Fin q, 0 < 1 - P i₀ j := fun j ↦ by
        have : P i₀ j < 1 - rho q := hi₀ j
        linarith [rho_pos hq]
      have hprod_pos : 0 < ∏ j : Fin q, (1 - P i₀ j) :=
        Finset.prod_pos fun j _ ↦ hpos_factor j
      have hSi_eq :
          S i₀ = Real.log (∏ j : Fin q, (1 - P i₀ j)) / Real.log (rho q) := by
        dsimp only [S]
        have hcongr :
            (∑ j : Fin q, exactArrayAuxG q (P i₀ j)) =
              ∑ j : Fin q, Real.log (1 - P i₀ j) / Real.log (rho q) :=
          Finset.sum_congr rfl fun j _ ↦ exactArrayAuxG_of_le (hi₀ j).le
        rw [hcongr, ← Finset.sum_div,
          Real.log_prod (fun j _ ↦ (hpos_factor j).ne')]
      rw [hSi_eq, lt_div_iff_of_neg (log_rho_neg hq), one_mul]
      exact Real.log_lt_log hprod_pos (hall_lt i₀)
    have htotal_gt : (q : ℝ) + 1 < ∑ i : Fin (q + 1), S i := by
      have hlt :
          (∑ _i : Fin (q + 1), (1 : ℝ)) < ∑ i : Fin (q + 1), S i :=
        Finset.sum_lt_sum (fun i _ ↦ hS_ge_one i) ⟨i₀, Finset.mem_univ i₀, hSi_star_gt⟩
      have hconst : (∑ _i : Fin (q + 1), (1 : ℝ)) = (q : ℝ) + 1 := by
        simp [Nat.cast_add]
      linarith
    have htotal_le : (∑ i : Fin (q + 1), S i) ≤ (q : ℝ) + 1 := by
      dsimp only [S]
      rw [Finset.sum_comm]
      calc
        (∑ j : Fin q, ∑ i : Fin (q + 1), exactArrayAuxG q (P i j))
          ≤ ∑ _j : Fin q, (1 + 1 / (q : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦
                sum_exactArrayAuxG_le hq_ge2 (fun i ↦ hP0 i j) (hsum j)
        _ = (q : ℝ) * (1 + 1 / (q : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (q : ℝ) + 1 := by
              have hq_ne : (q : ℝ) ≠ 0 := by positivity
              field_simp [hq_ne]
    linarith

/-- Extremizing column-stochastic $(q + 1) \times q$ array attaining $\prod_{j = 1}^q (1 - P_{i, j})
= \rho_q$ in every row: row $0$ has constant entry $\rho_q$, row $j + 1$ has entry $1 - \rho_q$ in
column $j$, and all remaining entries are $0$. -/
@[expose] noncomputable def exactArrayExtremizer (q : ℕ) : Fin (q + 1) → Fin q → ℝ :=
  fun i j ↦ if i = 0 then rho q else if i = j.succ then 1 - rho q else 0

/-- Definitional unfolding of `exactArrayExtremizer`. -/
theorem exactArrayExtremizer_def (q : ℕ) (i : Fin (q + 1)) (j : Fin q) :
    exactArrayExtremizer q i j =
      if i = 0 then rho q else if i = j.succ then 1 - rho q else 0 := rfl

/-- In row $0$, `exactArrayExtremizer q` equals `rho q` in every column. -/
@[simp, grind =]
theorem exactArrayExtremizer_zero_left (q : ℕ) (j : Fin q) :
    exactArrayExtremizer q 0 j = rho q := by
  simp [exactArrayExtremizer_def]

/-- Every entry of `exactArrayExtremizer q` is nonnegative. -/
theorem exactArrayExtremizer_nonneg (q : ℕ) (i : Fin (q + 1)) (j : Fin q) :
    0 ≤ exactArrayExtremizer q i j := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt j.pos
  rw [exactArrayExtremizer_def]
  split_ifs
  · exact (rho_pos hq).le
  · exact (one_sub_rho_pos hq).le
  · exact le_rfl

/-- Every column of `exactArrayExtremizer q` sums to $1$. -/
theorem sum_exactArrayExtremizer_eq_one (q : ℕ) (j : Fin q) :
    (∑ i : Fin (q + 1), exactArrayExtremizer q i j) = 1 := by
  rw [Fin.sum_univ_succ, exactArrayExtremizer_zero_left]
  have htail :
      (∑ k : Fin q, exactArrayExtremizer q k.succ j) =
        ∑ k : Fin q, if k = j then 1 - rho q else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [exactArrayExtremizer_def, Fin.succ_ne_zero k, Fin.succ_inj]
  rw [htail, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ 1 - rho q)]
  simp

/-- For $q \ge 1$, every row of `exactArrayExtremizer q` has complementary product equal to
`rho q`. -/
theorem prod_one_sub_exactArrayExtremizer_eq_rho {q : ℕ} (hq : 1 ≤ q) (i : Fin (q + 1)) :
    (∏ j : Fin q, (1 - exactArrayExtremizer q i j)) = rho q := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [exactArrayExtremizer_zero_left, (rho_eq_one_sub_pow hq).symm]
  · have hprod :
        (∏ j : Fin q, (1 - exactArrayExtremizer q k.succ j)) =
          ∏ j : Fin q, if j = k then rho q else 1 := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [exactArrayExtremizer_def, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      by_cases hjk : k = j
      · subst hjk
        simp
      · have hkj : j ≠ k := Ne.symm hjk
        simp [hjk, hkj]
    rw [hprod, Finset.prod_ite_eq' Finset.univ k (fun _ ↦ rho q)]
    simp

/-- Perturbed $(q + 1) \times q$ array inequality: if $X_{i, j} \in [0, 1]$, $\xi_j \ge 0$, and
each column sum satisfies $\sum_{i = 0}^q X_{i, j} \le 1 + \xi_j$, then there exists a row $i$
such that $\rho_q - \sum_{j = 1}^q \xi_j \le \prod_{j = 1}^q (1 - X_{i, j})$. -/
theorem exists_row_prod_one_sub_ge_rho_sub_sum {q : ℕ} (hq : 1 ≤ q)
    {X : Fin (q + 1) → Fin q → ℝ} {ξ : Fin q → ℝ}
    (hX0 : ∀ i j, 0 ≤ X i j) (hX1 : ∀ i j, X i j ≤ 1) (hξ : ∀ j, 0 ≤ ξ j)
    (hsum : ∀ j, (∑ i : Fin (q + 1), X i j) ≤ 1 + ξ j) :
    ∃ i : Fin (q + 1), rho q - (∑ j : Fin q, ξ j) ≤ ∏ j : Fin q, (1 - X i j) := by
  let p : Fin (q + 1) → Fin q → ℝ := fun i j ↦ X i j / (1 + ξ j)
  have h1ξ_pos : ∀ j, 0 < 1 + ξ j := fun j ↦ by linarith [hξ j]
  have hp0 : ∀ i j, 0 ≤ p i j := fun i j ↦ div_nonneg (hX0 i j) (h1ξ_pos j).le
  let s : Fin q → ℝ := fun j ↦ ∑ i : Fin (q + 1), p i j
  have hs_le_one : ∀ j, s j ≤ 1 := fun j ↦ by
    dsimp only [s, p]
    rw [← Finset.sum_div, div_le_one (h1ξ_pos j)]
    exact hsum j
  have hp_le_one : ∀ i j, p i j ≤ 1 := fun i j ↦
    (Finset.single_le_sum (fun i' _ ↦ hp0 i' j) (Finset.mem_univ i)).trans (hs_le_one j)
  let Phat : Fin (q + 1) → Fin q → ℝ :=
    fun i j ↦ p i j + if i = 0 then 1 - s j else 0
  have hPhat0 : ∀ i j, 0 ≤ Phat i j := fun i j ↦ by
    dsimp only [Phat]
    split_ifs
    · linarith [hp0 i j, hs_le_one j]
    · linarith [hp0 i j]
  have hp_le_Phat : ∀ i j, p i j ≤ Phat i j := fun i j ↦ by
    dsimp only [Phat]
    split_ifs
    · linarith [hs_le_one j]
    · linarith
  have hPhat_sum : ∀ j, (∑ i : Fin (q + 1), Phat i j) = 1 := fun j ↦ by
    dsimp only [Phat]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (q + 1)) (fun _ ↦ 1 - s j)]
    simp only [Finset.mem_univ, ↓reduceIte]
    change s j + (1 - s j) = 1
    ring
  have hPhat_le_one : ∀ i j, Phat i j ≤ 1 := fun i j ↦
    (Finset.single_le_sum (fun i' _ ↦ hPhat0 i' j) (Finset.mem_univ i)).trans_eq (hPhat_sum j)
  rcases exists_row_prod_one_sub_ge_rho hq hPhat0 hPhat_sum with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hprod_p : rho q ≤ ∏ j : Fin q, (1 - p i j) :=
    hi.trans (Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hPhat_le_one i j))
      fun j _ ↦ sub_le_sub_left (hp_le_Phat i j) 1)
  have hmax_le : ∀ j : Fin q, max (1 - p i j - ξ j) 0 ≤ 1 - X i j := fun j ↦ by
    refine max_le ?_ (sub_nonneg.mpr (hX1 i j))
    have hX_eq : X i j = (1 + ξ j) * p i j := by
      dsimp only [p]
      exact (mul_div_cancel₀ (X i j) (h1ξ_pos j).ne').symm
    have hξp : ξ j * p i j ≤ ξ j := by
      calc
        ξ j * p i j ≤ ξ j * 1 := mul_le_mul_of_nonneg_left (hp_le_one i j) (hξ j)
        _ = ξ j := mul_one _
    linarith
  have hprod_est := prod_max_sub_ge_prod_sub_sum Finset.univ
    (x := fun j : Fin q ↦ 1 - p i j) (y := ξ)
    (fun j _ ↦ sub_nonneg.mpr (hp_le_one i j))
    (fun j _ ↦ by linarith [hp0 i j])
    (fun j _ ↦ hξ j)
  calc
    rho q - (∑ j : Fin q, ξ j)
      ≤ (∏ j : Fin q, (1 - p i j)) - (∑ j : Fin q, ξ j) := sub_le_sub_right hprod_p _
    _ ≤ ∏ j : Fin q, max (1 - p i j - ξ j) 0 := hprod_est
    _ ≤ ∏ j : Fin q, (1 - X i j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _) (fun j _ ↦ hmax_le j)

end StochasticArray

end Papers.arxiv_2608_16740
