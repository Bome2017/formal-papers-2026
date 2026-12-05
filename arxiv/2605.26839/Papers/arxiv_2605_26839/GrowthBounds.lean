module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maiken Gravgaard, Simon Kristensen,
   Jaroslav Hančl, "Lower bounds for the Hausdorff dimension of expressible sets",
   arXiv:2605.26839, https://arxiv.org/abs/2605.26839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2605_26839.Defs

import Papers.arxiv_2605_26839.CantorSet

/-!
# Hausdorff Dimension Lower Bounds Under Geometric and Doubly Exponential Growth

Lower bounds for the Hausdorff dimension of $1$-indexed digit-restricted expressible sets
$\mathcal{K}(A, (\mathbb{D}_n)_{n = 1}^\infty)$ across three growth regimes:

1. **Geometric growth** ($a_n = b^n$, $\mathbb{D}_n = \{1, \dots, K\}$ with $1 \le K$ and
   $K^2 < b$):
   $$
     \frac{\log K}{\log b} \le
       \dim_{\mathrm{H}}\bigl(\mathcal{K}((b^n)_{n = 1}^\infty,
         (\{1, \dots, K\})_{n = 1}^\infty)\bigr),
   $$
   valid for all $b > K^2$ (for $1 < b \le 4$, $K^2 < b$ forces $K = 1$ and $\log K / \log b = 0$).
2. **Fast doubly exponential growth** ($a_n = 2^{N^n} f(n)$ with $N \ge 2$ and
   $0 < s \le r < \frac{N - 1}{2}$):
   $$
     \frac{s}{(N - 1)(N - s)} \le
       \dim_{\mathrm{H}}\bigl(\mathcal{K}((2^{N^n} f(n))_{n = 1}^\infty,
         (\mathbb{D}_n)_{n = 1}^\infty)\bigr).
   $$
3. **Slower doubly exponential growth** ($a_n = N^{2^n} f(n)$ with $N \ge 2$,
   $0 < s \le r < \frac{1}{2}$, and $0 < \eta < 1$):
   $$
     \frac{s}{2 - s} \le
       \dim_{\mathrm{H}}\bigl(\mathcal{K}((N^{2^n} f(n))_{n = 1}^\infty,
         (\mathbb{D}_n)_{n = 1}^\infty)\bigr).
   $$

## Main declarations

- `ExpressibleSet.expressibleSet_congr_one_le`: $1$-indexed congruence for
  `ExpressibleSet.expressibleSet`.
- `ExpressibleSet.dimH_expressibleSet_pow_ge`,
  `ExpressibleSet.eq_one_and_log_div_eq_zero_of_sq_lt_of_le_four`,
  `ExpressibleSet.dimH_expressibleSet_five_pow_Icc_one_two`: geometric-growth Hausdorff dimension
  lower bound, triviality for $b \le 4$, and concrete $b = 5, K = 2$ witness.
- `ExpressibleSet.dimH_expressibleSet_two_pow_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_Icc_two_pow_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_two_pow_four_pow_witness`: fast doubly exponential
  ($a_n = 2^{N^n} f(n)$) Hausdorff dimension lower bound, canonical interval-digit specialization,
  and concrete $N = 4$ witness.
- `ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_Icc_pow_two_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_three_pow_two_pow_witness`: slower doubly exponential
  ($a_n = N^{2^n} f(n)$) Hausdorff dimension lower bound, canonical interval-digit specialization,
  and concrete $N = 3$ witness.
- `ExpressibleSet.two_pow_pow_bound_at_two`,
  `ExpressibleSet.tendsto_two_pow_pow_bound_atTop`: coincidence of the two doubly exponential bounds
  at $N = 2$ and asymptotic decay of $\frac{s}{(N - 1)(N - s)}$ as $N \to \infty$.

## Source correspondence

- Section 3 (Theorem 2, `thm:exp`): `ExpressibleSet.dimH_expressibleSet_pow_ge`,
  `ExpressibleSet.eq_one_and_log_div_eq_zero_of_sq_lt_of_le_four`,
  `ExpressibleSet.dimH_expressibleSet_five_pow_Icc_one_two`.
- Section 3 (Theorem 3, `thm:double-exp2Nn`):
  `ExpressibleSet.dimH_expressibleSet_two_pow_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_Icc_two_pow_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_two_pow_four_pow_witness`.
- Section 3 (Theorem 4, `thm:double-expN2n`):
  `ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_Icc_pow_two_pow_ge`,
  `ExpressibleSet.dimH_expressibleSet_three_pow_two_pow_witness`,
  `ExpressibleSet.two_pow_pow_bound_at_two`,
  `ExpressibleSet.tendsto_two_pow_pow_bound_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26839

namespace ExpressibleSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section BasicHelpers

/-- Congruence for `ExpressibleSet.expressibleSet` on indices $n \ge 1$: values at index $0$ do not
affect the $1$-indexed series or digit constraints. -/
theorem expressibleSet_congr_one_le {a a' : ℕ → ℝ} {D D' : ℕ → Set ℕ}
    (ha : ∀ n, 1 ≤ n → a n = a' n) (hD : ∀ n, 1 ≤ n → D n = D' n) :
    expressibleSet a D = expressibleSet a' D' := by
  ext x
  simp only [mem_expressibleSet_iff]
  refine ⟨fun ⟨d, hd, hsum⟩ ↦ ⟨d, fun n hn ↦ by rw [← hD n hn]; exact hd n hn, ?_⟩,
    fun ⟨d, hd, hsum⟩ ↦ ⟨d, fun n hn ↦ by rw [hD n hn]; exact hd n hn, ?_⟩⟩
  · exact hsum.congr_fun fun k ↦ by rw [ha (k + 1) (Nat.le_add_left 1 k)]
  · exact hsum.congr_fun fun k ↦ by rw [← ha (k + 1) (Nat.le_add_left 1 k)]

private lemma ncard_Icc_one (M : ℕ) : (Set.Icc 1 M).ncard = M := by
  have heq : (Set.Icc 1 M : Set ℕ) = ↑(Finset.Icc 1 M) := (Finset.coe_Icc 1 M).symm
  rw [heq, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private lemma sInf_Icc_one {M : ℕ} (hM : 1 ≤ M) : sInf (Set.Icc 1 M) = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, hM⟩)
    (Nat.sInf_mem (Set.nonempty_Icc.mpr hM)).1

private lemma sSup_Icc_one {M : ℕ} (hM : 1 ≤ M) : sSup (Set.Icc 1 M) = M :=
  le_antisymm (Nat.sSup_mem (Set.nonempty_Icc.mpr hM) (Set.finite_Icc 1 M).bddAbove).2
    (le_csSup (Set.finite_Icc 1 M).bddAbove ⟨hM, le_rfl⟩)

end BasicHelpers

section GeometricGrowth

private lemma summable_one_div_pow_succ {b : ℝ} (hb1 : 1 < b) :
    Summable (fun k : ℕ ↦ 1 / b ^ (k + 1)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have heq : (fun k : ℕ ↦ 1 / b ^ (k + 1)) = fun k : ℕ ↦ b⁻¹ * (b⁻¹) ^ k := by
    ext k
    rw [one_div, pow_succ', mul_inv, inv_pow]
  rw [heq]
  exact (summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le)
    (inv_lt_one_of_one_lt₀ hb1)).mul_left _

private lemma tsum_one_div_pow_shift {b : ℝ} (hb1 : 1 < b) (n : ℕ) :
    (∑' i : ℕ, 1 / b ^ (n + 1 + i)) = 1 / (b ^ n * (b - 1)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hsub : 0 < b - 1 := sub_pos.mpr hb1
  have heq : (fun i : ℕ ↦ 1 / b ^ (n + 1 + i)) =
      fun i : ℕ ↦ (1 / b ^ (n + 1)) * (b⁻¹) ^ i := by
    ext i
    rw [pow_add, one_div, mul_inv, inv_pow, ← one_div]
  rw [heq, tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb1)]
  have h1 : 1 - b⁻¹ = (b - 1) / b := by
    field_simp [hb0.ne']
  rw [h1, inv_div, pow_succ]
  field_simp [hb0.ne', hsub.ne', (pow_pos hb0 n).ne']

private lemma dimH_expressibleSet_pow_ge_of_two_le {b : ℝ} {K : ℕ}
    (hK : 2 ≤ K) (hKb : (K : ℝ) ^ 2 < b) :
    ENNReal.ofReal (Real.log (K : ℝ) / Real.log b) ≤
      dimH (expressibleSet (fun n ↦ b ^ n) (fun _ ↦ Set.Icc 1 K)) := by
  have hK1 : 1 ≤ K := by omega
  have hK_real_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hb4 : 4 < b := by nlinarith
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hsub_pos : 0 < b - 1 := sub_pos.mpr hb1
  let c : ℝ := (b - (K : ℝ) ^ 2) / (((K : ℝ) + 1) * (b - 1))
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hKb) (by positivity)
  let ε : ℕ → ℝ := fun n ↦ c / ((K : ℝ) * b ^ n)
  have hε_pos : ∀ n : ℕ, 1 ≤ n → 0 < ε n := fun n _ ↦
    div_pos hc_pos (mul_pos hK_pos (pow_pos hb0 n))
  refine le_dimH_expressibleSet_of_tendsto
    (a := fun n ↦ b ^ n) (D := fun _ ↦ Set.Icc 1 K) (m := fun _ ↦ K)
    (ε := ε) (n₀ := 1) (L := Real.log (K : ℝ) / Real.log b)
    (fun n _ ↦ pow_pos hb0 n) (fun _ _ ↦ Set.finite_Icc 1 K)
    (fun _ _ ↦ Set.nonempty_Icc.mpr hK1) (fun _ _ _ hd ↦ hd.1)
    (fun _ _ ↦ ncard_Icc_one K) (summable_one_div_pow_succ hb1)
    le_rfl (fun _ _ ↦ hK) hε_pos (fun n _ u hu v _ huv ↦ ?_) ?_
  · have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
    have huv1 : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
    have huK : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast hu.2
    have hbn_pos : 0 < b ^ n := pow_pos hb0 n
    have huv_diff : 1 / ((K : ℝ) * ((K : ℝ) + 1) * b ^ n) ≤
        1 / ((u : ℝ) * b ^ n) - 1 / ((v : ℝ) * b ^ n) := by
      have h1 : 1 / ((v : ℝ) * b ^ n) ≤ 1 / (((u : ℝ) + 1) * b ^ n) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right huv1 hbn_pos.le)
      have h2 : 1 / ((u : ℝ) * b ^ n) - 1 / (((u : ℝ) + 1) * b ^ n) =
          1 / ((u : ℝ) * ((u : ℝ) + 1) * b ^ n) := by
        field_simp [(by positivity : (0 : ℝ) < u).ne',
          (by positivity : (0 : ℝ) < (u : ℝ) + 1).ne', hbn_pos.ne']
        ring
      have h3 : 1 / ((K : ℝ) * ((K : ℝ) + 1) * b ^ n) ≤
          1 / ((u : ℝ) * ((u : ℝ) + 1) * b ^ n) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul huK (by linarith) (by positivity) (by positivity)) hbn_pos.le)
      linarith
    have htail : (∑' i : ℕ, (1 / (↑(sInf (Set.Icc 1 K)) * b ^ (n + 1 + i)) -
          1 / (↑(sSup (Set.Icc 1 K)) * b ^ (n + 1 + i)))) =
        ((K : ℝ) - 1) / ((K : ℝ) * b ^ n * (b - 1)) := by
      simp only [sInf_Icc_one hK1, sSup_Icc_one hK1, Nat.cast_one, one_mul]
      have hcongr : (fun i : ℕ ↦ 1 / b ^ (n + 1 + i) - 1 / ((K : ℝ) * b ^ (n + 1 + i))) =
          fun i : ℕ ↦ (1 - 1 / (K : ℝ)) * (1 / b ^ (n + 1 + i)) := by ext i; ring
      rw [hcongr, tsum_mul_left, tsum_one_div_pow_shift hb1 n]
      field_simp [hK_pos.ne', hbn_pos.ne', hsub_pos.ne']
    rw [htail]
    have halg : ε n = 1 / ((K : ℝ) * ((K : ℝ) + 1) * b ^ n) -
        ((K : ℝ) - 1) / ((K : ℝ) * b ^ n * (b - 1)) := by
      dsimp only [ε, c]
      field_simp [hK_pos.ne', hbn_pos.ne', hsub_pos.ne',
        (by positivity : (0 : ℝ) < (K : ℝ) + 1).ne']
      ring
    linarith
  · have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
    have hev : (fun n : ℕ ↦
          Real.log (∏ _j ∈ Finset.Icc 1 n, (K : ℝ)) /
            (-Real.log ((K : ℝ) * ε (n + 1)))) =ᶠ[atTop]
        fun n : ℕ ↦ Real.log (K : ℝ) /
          (Real.log b + (Real.log b - Real.log c) * (1 / (n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hprod : (∏ _j ∈ Finset.Icc 1 n, (K : ℝ)) = (K : ℝ) ^ n := by
        rw [Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega]
      have hme : (K : ℝ) * ε (n + 1) = c / b ^ (n + 1) := by
        dsimp only [ε]
        field_simp [hK_pos.ne', (pow_pos hb0 (n + 1)).ne']
      rw [hprod, Real.log_pow, hme, Real.log_div hc_pos.ne' (pow_pos hb0 (n + 1)).ne',
        Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hneg : -(Real.log c - ((n : ℝ) + 1) * Real.log b) =
          (n : ℝ) * (Real.log b + (Real.log b - Real.log c) * (1 / (n : ℝ))) := by
        field_simp [hn_pos.ne']
        ring
      rw [hneg, mul_div_mul_left _ _ hn_pos.ne']
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hden : Tendsto
        (fun n : ℕ ↦ Real.log b + (Real.log b - Real.log c) * (1 / (n : ℝ)))
        atTop (𝓝 (Real.log b)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (hinv.const_mul (Real.log b - Real.log c))
    exact tendsto_const_nhds.div hden hlogb_pos.ne'

/-- **Geometric-growth Hausdorff dimension lower bound**: for any positive integer $K \ge 1$ and
real base $b > K^2$, the expressible set with $a_n = b^n$ and constant digit set
$\mathbb{D}_n = \{1, \dots, K\}$ satisfies
$$
  \mathrm{ofReal}\!\left(\frac{\log K}{\log b}\right)
    \le \dim_{\mathrm{H}}\bigl(\mathcal{K}((b^n)_{n = 1}^\infty,
      (\{1, \dots, K\})_{n = 1}^\infty)\bigr).
$$ -/
theorem dimH_expressibleSet_pow_ge {b : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hKb : (K : ℝ) ^ 2 < b) :
    ENNReal.ofReal (Real.log (K : ℝ) / Real.log b) ≤
      dimH (expressibleSet (fun n ↦ b ^ n) (fun _ ↦ Set.Icc 1 K)) := by
  rcases lt_or_eq_of_le hK with hK2 | rfl
  · exact dimH_expressibleSet_pow_ge_of_two_le hK2 hKb
  · simp only [Nat.cast_one, Real.log_one, zero_div, ENNReal.ofReal_zero]
    exact zero_le

/-- When $1 \le K$, $K^2 < b$, and $b \le 4$, the condition $K^2 < b$ forces $K = 1$ and the
geometric-growth dimension lower bound $\frac{\log K}{\log b}$ equals $0$. -/
theorem eq_one_and_log_div_eq_zero_of_sq_lt_of_le_four {b : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hKb : (K : ℝ) ^ 2 < b) (hb4 : b ≤ 4) :
    K = 1 ∧ Real.log (K : ℝ) / Real.log b = 0 := by
  have hK_lt2 : K < 2 := by
    by_contra! hge2
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hge2
    nlinarith
  have hK_eq1 : K = 1 := by omega
  refine ⟨hK_eq1, ?_⟩
  rw [hK_eq1, Nat.cast_one, Real.log_one, zero_div]

/-- Concrete intended-domain witness for `ExpressibleSet.dimH_expressibleSet_pow_ge` ($b = 5$,
$K = 2$): $\frac{\log 2}{\log 5} \le \dim_{\mathrm{H}}(\mathcal{K}((5^n)_{n = 1}^\infty,
(\{1, 2\})_{n = 1}^\infty))$ and the Hausdorff dimension is strictly positive. -/
theorem dimH_expressibleSet_five_pow_Icc_one_two :
    ENNReal.ofReal (Real.log 2 / Real.log 5) ≤
      dimH (expressibleSet (fun n ↦ (5 : ℝ) ^ n) (fun _ ↦ Set.Icc 1 2)) ∧
    0 < dimH (expressibleSet (fun n ↦ (5 : ℝ) ^ n) (fun _ ↦ Set.Icc 1 2)) := by
  have hbound : ENNReal.ofReal (Real.log 2 / Real.log 5) ≤
      dimH (expressibleSet (fun n ↦ (5 : ℝ) ^ n) (fun _ ↦ Set.Icc 1 2)) := by
    simpa using dimH_expressibleSet_pow_ge (b := 5) (K := 2) (by norm_num) (by norm_num)
  have hpos : 0 < ENNReal.ofReal (Real.log 2 / Real.log 5) :=
    ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
  exact ⟨hbound, hpos.trans_le hbound⟩

end GeometricGrowth

section DoublyExponentialMaster

private lemma one_le_of_one_le_rpow_one_div {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (h : 1 ≤ x ^ (1 / p)) : 1 ≤ x := by
  by_contra! hlt
  have hlt_pow : x ^ (1 / p) < (1 : ℝ) ^ (1 / p) :=
    Real.rpow_lt_rpow hx hlt (one_div_pos.mpr hp)
  rw [Real.one_rpow] at hlt_pow
  linarith

private lemma le_rpow_of_rpow_one_div_le {x U p : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (h : x ^ (1 / p) ≤ U) : x ≤ U ^ p := by
  have heq : x = (x ^ (1 / p)) ^ p := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [heq]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hp.le

private lemma half_mul_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hk1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hk1_real : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hk1
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

private lemma tendsto_const_rpow_atTop {B : ℝ} (hB1 : 1 < B) :
    Tendsto (fun x : ℝ ↦ B ^ x) atTop atTop := by
  have hB0 : 0 < B := zero_lt_one.trans hB1
  have heq : (fun x : ℝ ↦ B ^ x) = fun x : ℝ ↦ Real.exp (Real.log B * x) := by
    ext x
    rw [Real.rpow_def_of_pos hB0]
  rw [heq]
  exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Real.log_pos hB1) tendsto_id)

private lemma pow_add_ge_add {M : ℕ} (hM : 2 ≤ M) (n i : ℕ) :
    M ^ n + i ≤ M ^ (n + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hMn_ge1 : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
    calc
      M ^ n + (i + 1) ≤ 2 * (M ^ n + i) := by omega
      _ ≤ M * M ^ (n + i) := Nat.mul_le_mul hM ih
      _ = M ^ (n + (i + 1)) := by rw [← Nat.add_assoc, pow_succ']

private lemma sum_Icc_one_pow {x : ℝ} (hx : x ≠ 1) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, x ^ j) = (x ^ (n + 1) - x) / (x - 1) := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  induction n with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    rw [hempty, Finset.sum_empty, pow_one, sub_self, zero_div]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    field_simp [hsub]
    ring

private lemma tendsto_natCast_mul_pow_zero_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1

private lemma doubly_exp_term_le_geom {B : ℝ} {M : ℕ} {f : ℕ → ℕ}
    (hB : 2 ≤ B) (hM : 2 ≤ M) (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (n i : ℕ) :
    1 / (B ^ (M ^ (n + 1 + i)) * (f (n + 1 + i) : ℝ)) ≤ (1 / B ^ (M ^ (n + 1))) * (B⁻¹) ^ i := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 < B := by linarith
  have hf1 : (1 : ℝ) ≤ (f (n + 1 + i) : ℝ) := by exact_mod_cast hf_lo (n + 1 + i) (by omega)
  have hpow : M ^ (n + 1) + i ≤ M ^ (n + 1 + i) := pow_add_ge_add hM (n + 1) i
  refine (one_div_le_one_div_of_le (pow_pos hB0 _)
    (le_mul_of_one_le_right (pow_nonneg hB0.le _) hf1)).trans ?_
  refine (one_div_le_one_div_of_le (pow_pos hB0 _) (pow_le_pow_right₀ hB1.le hpow)).trans_eq ?_
  rw [pow_add, one_div, mul_inv, inv_pow, ← one_div]

private lemma summable_doubly_exp_inv {B : ℝ} {M : ℕ} {f : ℕ → ℕ}
    (hB : 2 ≤ B) (hM : 2 ≤ M) (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) :
    Summable (fun k : ℕ ↦ 1 / (B ^ (M ^ (k + 1)) * (f (k + 1) : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 < B := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by simpa only [Nat.zero_add, Nat.add_comm 1 k] using
      doubly_exp_term_le_geom hB hM hf_lo 0 k)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hB0.le)
      (inv_lt_one_of_one_lt₀ hB1)).mul_left (1 / B ^ (M ^ 1)))

private lemma tsum_doubly_exp_tail_le {B : ℝ} {M : ℕ} {f : ℕ → ℕ}
    (hB : 2 ≤ B) (hM : 2 ≤ M) (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (n : ℕ) :
    (∑' i : ℕ, 1 / (B ^ (M ^ (n + 1 + i)) * (f (n + 1 + i) : ℝ))) ≤ 2 / B ^ (M ^ (n + 1)) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 < B := by linarith
  have hsumm_lhs : Summable (fun i : ℕ ↦ 1 / (B ^ (M ^ (n + 1 + i)) * (f (n + 1 + i) : ℝ))) :=
    ((summable_nat_add_iff n).mpr (summable_doubly_exp_inv hB hM hf_lo)).congr
      fun i ↦ by rw [show i + n + 1 = n + 1 + i by omega]
  have hsumm_geom : Summable (fun i : ℕ ↦ (1 / B ^ (M ^ (n + 1))) * (B⁻¹) ^ i) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hB0.le)
      (inv_lt_one_of_one_lt₀ hB1)).mul_left _
  have htsum := Summable.tsum_le_tsum (doubly_exp_term_le_geom hB hM hf_lo n) hsumm_lhs hsumm_geom
  rw [tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hB0.le) (inv_lt_one_of_one_lt₀ hB1)] at htsum
  have hinv_le : B⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hB
  have h2 : (1 - B⁻¹)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - B⁻¹)).trans_eq (by norm_num)
  exact htsum.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

private lemma doubly_exp_m_bounds {B E s : ℝ} {M : ℕ} {g : ℕ → ℕ}
    (hB1 : 1 < B) (hM : 2 ≤ M) (hs : 0 < s)
    (hg1 : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ))
    (hg_up : ∀ n, 1 ≤ n → (g n : ℝ) ≤ B ^ (s * E ^ n))
    {j : ℕ} (hj : 1 ≤ j) :
    let m := ⌊B ^ (s * (M : ℝ) ^ j) * (g j : ℝ)⌋₊
    (1 : ℝ) ≤ (m : ℝ) ∧
      s * (M : ℝ) ^ j * Real.log B - Real.log 2 ≤ Real.log (m : ℝ) ∧
      Real.log (m : ℝ) ≤ s * (M : ℝ) ^ j * Real.log B + s * E ^ j * Real.log B := by
  intro m
  have hB0 : 0 < B := zero_lt_one.trans hB1
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let X : ℝ := B ^ (s * (M : ℝ) ^ j) * (g j : ℝ)
  have hBs_gt1 : 1 < B ^ (s * (M : ℝ) ^ j) := Real.one_lt_rpow hB1 (mul_pos hs (pow_pos hM_pos j))
  have hX_ge1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hBs_gt1.le (hg1 j hj)
  have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hX_ge1)
  have hlo_X : B ^ (s * (M : ℝ) ^ j) / 2 ≤ (m : ℝ) :=
    (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Real.rpow_nonneg hB0.le _) (hg1 j hj)) (by norm_num)).trans
      (half_mul_le_floor hX_ge1)
  have hhi_X : (m : ℝ) ≤ B ^ (s * (M : ℝ) ^ j + s * E ^ j) :=
    (Nat.floor_le (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (hg_up j hj) (Real.rpow_nonneg hB0.le _)).trans_eq
        (Real.rpow_add hB0 _ _).symm)
  refine ⟨hm1_real, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity) hlo_X
    rwa [Real.log_div (Real.rpow_pos_of_pos hB0 _).ne' two_ne_zero, Real.log_rpow hB0] at hlog
  · have hlog := Real.log_le_log (by positivity) hhi_X
    rwa [Real.log_rpow hB0, add_mul] at hlog

private lemma tendsto_doubly_exp_num {B E s : ℝ} {M : ℕ} {g : ℕ → ℕ}
    (hB1 : 1 < B) (hM : 2 ≤ M) (hE_pos : 0 < E) (hEM : E < (M : ℝ)) (hs : 0 < s)
    (hg1 : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ))
    (hg_up : ∀ n, 1 ≤ n → (g n : ℝ) ≤ B ^ (s * E ^ n)) :
    let m : ℕ → ℕ := fun n ↦ ⌊B ^ (s * (M : ℝ) ^ n) * (g n : ℝ)⌋₊
    Tendsto (fun n : ℕ ↦
      Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) / ((M : ℝ) ^ (n + 1) * Real.log B))
      atTop (𝓝 (s / ((M : ℝ) - 1))) := by
  intro m
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  have hM1 : 1 < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : 0 < (M : ℝ) := zero_lt_one.trans hM1
  let scale : ℕ → ℝ := fun n ↦ (M : ℝ) ^ (n + 1) * Real.log B
  have hscale_pos : ∀ n : ℕ, 0 < scale n := fun n ↦ mul_pos (pow_pos hM_pos _) hlogB
  let E₁ : ℝ := max E 1
  have hE₁_ge1 : 1 ≤ E₁ := le_max_right E 1
  have h1_lt : 1 / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr hM1
  have hMpow_inv : Tendsto (fun n : ℕ ↦ ((1 / (M : ℝ)) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1_lt
  have hn_Mpow : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / (M : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_natCast_mul_pow_zero_of_lt_one (by positivity) h1_lt
  have hn_Epow : Tendsto (fun n : ℕ ↦ (n : ℝ) * (E₁ / (M : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_natCast_mul_pow_zero_of_lt_one (div_nonneg (by positivity) hM_pos.le)
      ((div_lt_one hM_pos).mpr (max_lt hEM hM1))
  let lo_fn : ℕ → ℝ := fun n ↦
    (s / ((M : ℝ) - 1)) * (1 - (1 / (M : ℝ)) ^ n) -
      (Real.log 2 / ((M : ℝ) * Real.log B)) * ((n : ℝ) * (1 / (M : ℝ)) ^ n)
  let hi_fn : ℕ → ℝ := fun n ↦
    (s / ((M : ℝ) - 1)) * (1 - (1 / (M : ℝ)) ^ n) +
      (s / (M : ℝ)) * ((n : ℝ) * (E₁ / (M : ℝ)) ^ n)
  have hmain_tend : Tendsto (fun n : ℕ ↦ (s / ((M : ℝ) - 1)) * (1 - (1 / (M : ℝ)) ^ n))
      atTop (𝓝 (s / ((M : ℝ) - 1))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hMpow_inv).const_mul (s / ((M : ℝ) - 1))
    simpa only [sub_zero, mul_one] using h1
  have hlo_tend : Tendsto lo_fn atTop (𝓝 (s / ((M : ℝ) - 1))) := by
    simpa only [mul_zero, sub_zero] using
      hmain_tend.sub (hn_Mpow.const_mul (Real.log 2 / ((M : ℝ) * Real.log B)))
  have hhi_tend : Tendsto hi_fn atTop (𝓝 (s / ((M : ℝ) - 1))) := by
    simpa only [mul_zero, add_zero] using hmain_tend.add (hn_Epow.const_mul (s / (M : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hlog_prod : Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n, Real.log (m j : ℝ) :=
      Real.log_prod fun j hj ↦ (lt_of_lt_of_le zero_lt_one
        (doubly_exp_m_bounds hB1 hM hs hg1 hg_up (Finset.mem_Icc.mp hj).1).1).ne'
    have hsum_lo : (∑ j ∈ Finset.Icc 1 n, (s * (M : ℝ) ^ j * Real.log B - Real.log 2)) ≤
        ∑ j ∈ Finset.Icc 1 n, Real.log (m j : ℝ) :=
      Finset.sum_le_sum fun j hj ↦
        (doubly_exp_m_bounds hB1 hM hs hg1 hg_up (Finset.mem_Icc.mp hj).1).2.1
    have hcard_le : ((Finset.Icc 1 n).card : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 1 ≤ n)
    have hsum_eval : s * Real.log B * (((M : ℝ) ^ (n + 1) - (M : ℝ)) / ((M : ℝ) - 1)) -
          (n : ℝ) * Real.log 2 ≤
        ∑ j ∈ Finset.Icc 1 n, (s * (M : ℝ) ^ j * Real.log B - Real.log 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hf : (∑ j ∈ Finset.Icc 1 n, s * (M : ℝ) ^ j * Real.log B) =
          s * Real.log B * ∑ j ∈ Finset.Icc 1 n, (M : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hf, sum_Icc_one_pow hM1.ne' n]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hlo_eq : lo_fn n =
        (s * Real.log B * (((M : ℝ) ^ (n + 1) - (M : ℝ)) / ((M : ℝ) - 1)) -
          (n : ℝ) * Real.log 2) / scale n := by
      dsimp only [lo_fn, scale]
      rw [one_div, inv_pow, pow_succ]
      field_simp [hM_pos.ne', (pow_pos hM_pos n).ne', hlogB.ne', (sub_pos.mpr hM1).ne']
    rw [hlog_prod, hlo_eq]
    exact div_le_div_of_nonneg_right (hsum_eval.trans hsum_lo) (hscale_pos n).le
  · have hlog_prod : Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n, Real.log (m j : ℝ) :=
      Real.log_prod fun j hj ↦ (lt_of_lt_of_le zero_lt_one
        (doubly_exp_m_bounds hB1 hM hs hg1 hg_up (Finset.mem_Icc.mp hj).1).1).ne'
    have hsum_hi : (∑ j ∈ Finset.Icc 1 n, Real.log (m j : ℝ)) ≤
        ∑ j ∈ Finset.Icc 1 n, (s * (M : ℝ) ^ j * Real.log B + s * E ^ j * Real.log B) :=
      Finset.sum_le_sum fun j hj ↦
        (doubly_exp_m_bounds hB1 hM hs hg1 hg_up (Finset.mem_Icc.mp hj).1).2.2
    have hE_sum : (∑ j ∈ Finset.Icc 1 n, E ^ j) ≤ (n : ℝ) * E₁ ^ n := by
      have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.Icc 1 n) ↦
        (pow_le_pow_left₀ hE_pos.le (le_max_left E 1) j).trans
          (pow_le_pow_right₀ hE₁_ge1 (Finset.mem_Icc.mp hj).2)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : n + 1 - 1 ≤ n)) (by positivity))
    have hsum_eval : (∑ j ∈ Finset.Icc 1 n,
          (s * (M : ℝ) ^ j * Real.log B + s * E ^ j * Real.log B)) ≤
        s * Real.log B * (((M : ℝ) ^ (n + 1) - (M : ℝ)) / ((M : ℝ) - 1)) +
          s * Real.log B * ((n : ℝ) * E₁ ^ n) := by
      rw [Finset.sum_add_distrib]
      have hf1 : (∑ j ∈ Finset.Icc 1 n, s * (M : ℝ) ^ j * Real.log B) =
          s * Real.log B * ∑ j ∈ Finset.Icc 1 n, (M : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hf2 : (∑ j ∈ Finset.Icc 1 n, s * E ^ j * Real.log B) =
          s * Real.log B * ∑ j ∈ Finset.Icc 1 n, E ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hf1, hf2, sum_Icc_one_pow hM1.ne' n]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hE_sum (by positivity)) _
    have hhi_eq : hi_fn n =
        (s * Real.log B * (((M : ℝ) ^ (n + 1) - (M : ℝ)) / ((M : ℝ) - 1)) +
          s * Real.log B * ((n : ℝ) * E₁ ^ n)) / scale n := by
      dsimp only [hi_fn, scale]
      rw [one_div, inv_pow, div_pow, pow_succ]
      field_simp [hM_pos.ne', (pow_pos hM_pos n).ne', hlogB.ne', (sub_pos.mpr hM1).ne']
    rw [hlog_prod, hhi_eq]
    exact div_le_div_of_nonneg_right (hsum_hi.trans hsum_eval) (hscale_pos n).le

private lemma tendsto_doubly_exp_den {B E s : ℝ} {M : ℕ} {f g : ℕ → ℕ}
    (hB1 : 1 < B) (hM : 2 ≤ M) (hE_pos : 0 < E) (hEM : E < (M : ℝ)) (hs : 0 < s)
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n)
    (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ B ^ (E ^ n))
    (hg1 : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ))
    (hg_up : ∀ n, 1 ≤ n → (g n : ℝ) ≤ B ^ (s * E ^ n)) :
    let m : ℕ → ℕ := fun n ↦ ⌊B ^ (s * (M : ℝ) ^ n) * (g n : ℝ)⌋₊
    let ε : ℕ → ℝ := fun n ↦ 1 / (B ^ (M ^ (n + 1)) * (f (n + 1) : ℝ))
    Tendsto (fun n : ℕ ↦
      (-Real.log ((m (n + 1) : ℝ) * ε (n + 1))) / ((M : ℝ) ^ (n + 1) * Real.log B))
      atTop (𝓝 ((M : ℝ) - s)) := by
  intro m ε
  have hB0 : 0 < B := zero_lt_one.trans hB1
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  have hM1 : 1 < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : 0 < (M : ℝ) := zero_lt_one.trans hM1
  let scale : ℕ → ℝ := fun n ↦ (M : ℝ) ^ (n + 1) * Real.log B
  have hscale_pos : ∀ n : ℕ, 0 < scale n := fun n ↦ mul_pos (pow_pos hM_pos _) hlogB
  have hEM_tend : Tendsto (fun n : ℕ ↦ (E / (M : ℝ)) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hE_pos.le hM_pos.le)
      ((div_lt_one hM_pos).mpr hEM)).comp (tendsto_add_atTop_nat 1)
  have hMinv_tend : Tendsto (fun n : ℕ ↦ (1 / (M : ℝ)) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hM_pos).mpr hM1)).comp (tendsto_add_atTop_nat 1)
  let dlo : ℕ → ℝ := fun n ↦ ((M : ℝ) - s) - s * (E / (M : ℝ)) ^ (n + 1)
  let dhi : ℕ → ℝ := fun n ↦ ((M : ℝ) - s) + E * (E / (M : ℝ)) ^ (n + 1) +
    (Real.log 2 / Real.log B) * (1 / (M : ℝ)) ^ (n + 1)
  have hdlo_tend : Tendsto dlo atTop (𝓝 ((M : ℝ) - s)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hEM_tend.const_mul s)
  have hdhi_tend : Tendsto dhi atTop (𝓝 ((M : ℝ) - s)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((M : ℝ) - s) + E * (E / (M : ℝ)) ^ (n + 1))
        atTop (𝓝 ((M : ℝ) - s)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hEM_tend.const_mul E)
    simpa only [mul_zero, add_zero] using
      h1.add (hMinv_tend.const_mul (Real.log 2 / Real.log B))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdlo_tend hdhi_tend
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hm1 := doubly_exp_m_bounds hB1 hM hs hg1 hg_up (Nat.le_add_left 1 n)
    have hf1 : (1 : ℝ) ≤ (f (n + 2) : ℝ) := by
      exact_mod_cast hf_lo (n + 2) (Nat.le_add_left 1 (n + 1))
    have hε_pos : 0 < ε (n + 1) :=
      one_div_pos.mpr (mul_pos (pow_pos hB0 _) (lt_of_lt_of_le zero_lt_one hf1))
    have hε_le : Real.log (ε (n + 1)) ≤ -(M : ℝ) ^ (n + 2) * Real.log B := by
      have hlog := Real.log_le_log hε_pos (one_div_le_one_div_of_le (pow_pos hB0 _)
        (le_mul_of_one_le_right (pow_nonneg hB0.le _) hf1))
      rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_pow] at hlog
      linarith
    have hlog_me : (((M : ℝ) - s) * (M : ℝ) ^ (n + 1) - s * E ^ (n + 1)) * Real.log B ≤
        -Real.log ((m (n + 1) : ℝ) * ε (n + 1)) := by
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hm1.1).ne' hε_pos.ne']
      nlinarith [hm1.2.2, hε_le, show (M : ℝ) ^ (n + 2) = (M : ℝ) * (M : ℝ) ^ (n + 1) by ring]
    have hdlo_eq : dlo n =
        ((((M : ℝ) - s) * (M : ℝ) ^ (n + 1) - s * E ^ (n + 1)) * Real.log B) / scale n := by
      dsimp only [dlo, scale]; rw [div_pow]
      field_simp [(pow_pos hM_pos (n + 1)).ne', hlogB.ne']
    rw [hdlo_eq]
    exact div_le_div_of_nonneg_right hlog_me (hscale_pos n).le
  · have hm1 := doubly_exp_m_bounds hB1 hM hs hg1 hg_up (Nat.le_add_left 1 n)
    have hf1 : (1 : ℝ) ≤ (f (n + 2) : ℝ) := by
      exact_mod_cast hf_lo (n + 2) (Nat.le_add_left 1 (n + 1))
    have hf_up := hf_hi (n + 2) (Nat.le_add_left 1 (n + 1))
    have hε_pos : 0 < ε (n + 1) :=
      one_div_pos.mpr (mul_pos (pow_pos hB0 _) (lt_of_lt_of_le zero_lt_one hf1))
    have hε_ge : -((M : ℝ) ^ (n + 2) + E ^ (n + 2)) * Real.log B ≤ Real.log (ε (n + 1)) := by
      have hge : 1 / (B ^ (M ^ (n + 2)) * B ^ (E ^ (n + 2))) ≤ ε (n + 1) :=
        one_div_le_one_div_of_le (mul_pos (pow_pos hB0 _) (lt_of_lt_of_le zero_lt_one hf1))
          (mul_le_mul_of_nonneg_left hf_up (pow_nonneg hB0.le _))
      have hlog := Real.log_le_log (by positivity) hge
      rw [one_div, Real.log_inv,
        Real.log_mul (pow_pos hB0 _).ne' (Real.rpow_pos_of_pos hB0 _).ne',
        Real.log_pow, Real.log_rpow hB0, Nat.cast_pow] at hlog
      linarith
    have hlog_me : -Real.log ((m (n + 1) : ℝ) * ε (n + 1)) ≤
        (((M : ℝ) - s) * (M : ℝ) ^ (n + 1) + E ^ (n + 2)) * Real.log B + Real.log 2 := by
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hm1.1).ne' hε_pos.ne']
      nlinarith [hm1.2.1, hε_ge, show (M : ℝ) ^ (n + 2) = (M : ℝ) * (M : ℝ) ^ (n + 1) by ring]
    have hdhi_eq : dhi n =
        ((((M : ℝ) - s) * (M : ℝ) ^ (n + 1) + E ^ (n + 2)) * Real.log B + Real.log 2) /
          scale n := by
      dsimp only [dhi, scale]
      rw [div_pow, one_div, inv_pow, show E ^ (n + 2) = E * E ^ (n + 1) by ring]
      field_simp [(pow_pos hM_pos (n + 1)).ne', hlogB.ne']
    rw [hdhi_eq]
    exact div_le_div_of_nonneg_right hlog_me (hscale_pos n).le

private lemma tendsto_doubly_exp_ratio {B E s : ℝ} {M : ℕ} {f g : ℕ → ℕ}
    (hB : 2 ≤ B) (hM : 2 ≤ M) (hE_pos : 0 < E) (hEM : E < (M : ℝ))
    (hs : 0 < s) (hsM : s < (M : ℝ))
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n)
    (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ B ^ (E ^ n))
    (hg1 : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ))
    (hg_up : ∀ n, 1 ≤ n → (g n : ℝ) ≤ B ^ (s * E ^ n)) :
    let m : ℕ → ℕ := fun n ↦ ⌊B ^ (s * (M : ℝ) ^ n) * (g n : ℝ)⌋₊
    let ε : ℕ → ℝ := fun n ↦ 1 / (B ^ (M ^ (n + 1)) * (f (n + 1) : ℝ))
    Tendsto (fun n : ℕ ↦
      Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) /
        (-Real.log ((m (n + 1) : ℝ) * ε (n + 1))))
      atTop (𝓝 (s / (((M : ℝ) - 1) * ((M : ℝ) - s)))) := by
  have hB1 : 1 < B := by linarith
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hnum := tendsto_doubly_exp_num hB1 hM hE_pos hEM hs hg1 hg_up
  have hden := tendsto_doubly_exp_den hB1 hM hE_pos hEM hs hf_lo hf_hi hg1 hg_up
  have hquot := hnum.div hden (sub_pos.mpr hsM).ne'
  rw [div_div] at hquot
  exact hquot.congr' (Eventually.of_forall fun n ↦
    div_div_div_cancel_right₀ (mul_pos (pow_pos hM_pos _) (Real.log_pos hB1)).ne' _ _)

private lemma doubly_exp_sibling_gap_le {B E r : ℝ} {M : ℕ} {f h : ℕ → ℕ} {D : ℕ → Set ℕ}
    (hB : 2 ≤ B) (hM : 2 ≤ M) (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n)
    (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ B ^ (E ^ n))
    (hh_up : ∀ n, 1 ≤ n → (h n : ℝ) ≤ B ^ (r * E ^ n))
    (hD_sub : ∀ n, 1 ≤ n →
      D n ⊆ {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ B ^ (r * (M : ℝ) ^ n) * (h n : ℝ)})
    (hfin : ∀ n, 1 ≤ n → (D n).Finite) (hne : ∀ n, 1 ≤ n → (D n).Nonempty) {n : ℕ} (hn1 : 1 ≤ n)
    (h4 : 4 ≤ B ^ ((M : ℝ) ^ n * (((M : ℝ) - (1 + 2 * r)) - (1 + 2 * r) * (E / (M : ℝ)) ^ n)))
    {u v : ℕ} (hu : u ∈ D n) (hv : v ∈ D n) (huv : u < v) :
    let a : ℕ → ℝ := fun k ↦ B ^ (M ^ k) * (f k : ℝ)
    1 / a (n + 1) ≤ (1 / ((u : ℝ) * a n) - 1 / ((v : ℝ) * a n)) -
      ∑' i : ℕ, (1 / (↑(sInf (D (n + 1 + i))) * a (n + 1 + i)) -
        1 / (↑(sSup (D (n + 1 + i))) * a (n + 1 + i))) := by
  intro a
  have hB0 : 0 < B := by linarith
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have ha_pos : ∀ k, 1 ≤ k → 0 < a k := fun k hk ↦ by
    have hf1 : (1 : ℝ) ≤ (f k : ℝ) := by exact_mod_cast hf_lo k hk
    exact mul_pos (pow_pos hB0 _) (lt_of_lt_of_le zero_lt_one hf1)
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hD_sub n hn1 hu).1
  have huv1 : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hv_up : (v : ℝ) ≤ B ^ (r * ((M : ℝ) ^ n + E ^ n)) := by
    refine (hD_sub n hn1 hv).2.trans ?_
    exact (mul_le_mul_of_nonneg_left (hh_up n hn1) (Real.rpow_nonneg hB0.le _)).trans_eq
      (by rw [← Real.rpow_add hB0, mul_add])
  have ha_up : a n ≤ B ^ ((M : ℝ) ^ n + E ^ n) := by
    dsimp only [a]
    rw [← Real.rpow_natCast B (M ^ n), Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (hf_hi n hn1) (Real.rpow_nonneg hB0.le _)).trans_eq
      (Real.rpow_add hB0 _ _).symm
  have hprod_up : (u : ℝ) * (v : ℝ) * a n ≤ B ^ ((1 + 2 * r) * ((M : ℝ) ^ n + E ^ n)) := by
    have hv_sq : (v : ℝ) ^ 2 ≤ B ^ (2 * r * ((M : ℝ) ^ n + E ^ n)) := by
      have hsq := pow_le_pow_left₀ hv_pos.le hv_up 2
      rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB0.le] at hsq
      exact hsq.trans_eq (congrArg (B ^ ·) (by push_cast; ring))
    calc
      (u : ℝ) * (v : ℝ) * a n ≤ (v : ℝ) ^ 2 * a n :=
        mul_le_mul_of_nonneg_right (by nlinarith) (ha_pos n hn1).le
      _ ≤ B ^ (2 * r * ((M : ℝ) ^ n + E ^ n)) * B ^ ((M : ℝ) ^ n + E ^ n) :=
        mul_le_mul hv_sq ha_up (ha_pos n hn1).le (Real.rpow_nonneg hB0.le _)
      _ = B ^ ((1 + 2 * r) * ((M : ℝ) ^ n + E ^ n)) := by rw [← Real.rpow_add hB0]; congr 1; ring
  have huva_pos : 0 < (u : ℝ) * (v : ℝ) * a n := mul_pos (mul_pos hu_pos hv_pos) (ha_pos n hn1)
  have hdiff_ge : 1 / B ^ ((1 + 2 * r) * ((M : ℝ) ^ n + E ^ n)) ≤
      1 / ((u : ℝ) * a n) - 1 / ((v : ℝ) * a n) := by
    have heq : 1 / ((u : ℝ) * a n) - 1 / ((v : ℝ) * a n) =
        ((v : ℝ) - (u : ℝ)) / ((u : ℝ) * (v : ℝ) * a n) := by
      field_simp [hu_pos.ne', hv_pos.ne', (ha_pos n hn1).ne']
    rw [heq]
    exact (one_div_le_one_div_of_le huva_pos hprod_up).trans
      (div_le_div_of_nonneg_right (by linarith) huva_pos.le)
  have hdom : 4 / B ^ (M ^ (n + 1)) ≤ 1 / B ^ ((1 + 2 * r) * ((M : ℝ) ^ n + E ^ n)) := by
    have hexp_eq : (M : ℝ) ^ n * (((M : ℝ) - (1 + 2 * r)) - (1 + 2 * r) * (E / (M : ℝ)) ^ n) =
        (M : ℝ) ^ (n + 1) - (1 + 2 * r) * ((M : ℝ) ^ n + E ^ n) := by
      rw [div_pow, pow_succ]; field_simp [(pow_pos hM_pos n).ne']; ring
    have h4' := h4
    rw [hexp_eq, Real.rpow_sub hB0, ← Nat.cast_pow, Real.rpow_natCast] at h4'
    rw [div_le_div_iff₀ (pow_pos hB0 _) (Real.rpow_pos_of_pos hB0 _), one_mul]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 _)).mp h4'
  have hsumm_tail : Summable (fun i : ℕ ↦ 1 / a (n + 1 + i)) := by
    have hs' := (summable_nat_add_iff n).mpr (summable_doubly_exp_inv hB hM hf_lo)
    exact hs'.congr fun i ↦ by rw [show i + n + 1 = n + 1 + i by omega]
  have hterm_le : ∀ i : ℕ, 1 / (↑(sInf (D (n + 1 + i))) * a (n + 1 + i)) -
      1 / (↑(sSup (D (n + 1 + i))) * a (n + 1 + i)) ≤ 1 / a (n + 1 + i) := fun i ↦ by
    have hk : 1 ≤ n + 1 + i := by omega
    have hinf1 : (1 : ℝ) ≤ ↑(sInf (D (n + 1 + i))) := by
      exact_mod_cast (hD_sub _ hk (Nat.sInf_mem (hne _ hk))).1
    have h1 := one_div_le_one_div_of_le (ha_pos _ hk)
      (le_mul_of_one_le_left (ha_pos _ hk).le hinf1)
    have h2 : 0 ≤ 1 / (↑(sSup (D (n + 1 + i))) * a (n + 1 + i)) := by positivity
    linarith
  have hsumm_diff : Summable (fun i : ℕ ↦
      1 / (↑(sInf (D (n + 1 + i))) * a (n + 1 + i)) -
        1 / (↑(sSup (D (n + 1 + i))) * a (n + 1 + i))) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) hterm_le hsumm_tail
    have hk : 1 ≤ n + 1 + i := by omega
    have hinf_mem := Nat.sInf_mem (hne _ hk)
    have hinf1 : (1 : ℝ) ≤ ↑(sInf (D (n + 1 + i))) := by exact_mod_cast (hD_sub _ hk hinf_mem).1
    have hle_sup : (↑(sInf (D (n + 1 + i))) : ℝ) ≤ ↑(sSup (D (n + 1 + i))) := by
      exact_mod_cast le_csSup (hfin _ hk).bddAbove hinf_mem
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos (by positivity) (ha_pos _ hk))
      (mul_le_mul_of_nonneg_right hle_sup (ha_pos _ hk).le))
  have hdiff_tsum_le := Summable.tsum_le_tsum hterm_le hsumm_diff hsumm_tail
  have htail_val : (∑' i : ℕ, 1 / a (n + 1 + i)) ≤ 2 / B ^ (M ^ (n + 1)) :=
    tsum_doubly_exp_tail_le hB hM hf_lo n
  have hfirst_le_tail : 1 / a (n + 1) ≤ ∑' i : ℕ, 1 / a (n + 1 + i) := by
    simpa only [Nat.add_zero] using Summable.le_tsum hsumm_tail 0 fun i _ ↦
      (one_div_pos.mpr (ha_pos (n + 1 + i) (by omega))).le
  have h42 : (4 : ℝ) / B ^ (M ^ (n + 1)) = 2 * (2 / B ^ (M ^ (n + 1))) := by ring
  dsimp only [a] at hdiff_ge htail_val hdiff_tsum_le hfirst_le_tail ⊢
  linarith

private lemma dimH_expressibleSet_doubly_exp_ge {B E s r : ℝ} {M : ℕ} {f g h : ℕ → ℕ}
    {D : ℕ → Set ℕ} (hB : 2 ≤ B) (hM : 2 ≤ M) (hE_pos : 0 < E) (hEM : E < (M : ℝ))
    (hs : 0 < s) (hsr : s ≤ r) (hrM : 1 + 2 * r < (M : ℝ))
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ B ^ (E ^ n))
    (hg_lo : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ) ^ (1 / s))
    (hg_hi : ∀ n, 1 ≤ n → (g n : ℝ) ^ (1 / s) ≤ B ^ (E ^ n))
    (hh_hi : ∀ n, 1 ≤ n → (h n : ℝ) ^ (1 / r) ≤ B ^ (E ^ n))
    (hD_sub : ∀ n, 1 ≤ n →
      D n ⊆ {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ B ^ (r * (M : ℝ) ^ n) * (h n : ℝ)})
    (hD_card : ∀ n, 1 ≤ n → (D n).ncard = ⌊B ^ (s * (M : ℝ) ^ n) * (g n : ℝ)⌋₊) :
    ENNReal.ofReal (s / (((M : ℝ) - 1) * ((M : ℝ) - s))) ≤
      dimH (expressibleSet (fun n ↦ B ^ (M ^ n) * (f n : ℝ)) D) := by
  have hB1 : 1 < B := by linarith
  have hB0 : 0 < B := by linarith
  have hM1 : 1 < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : 0 < (M : ℝ) := zero_lt_one.trans hM1
  have hr_pos : 0 < r := lt_of_lt_of_le hs hsr
  have hsM : s < (M : ℝ) := by linarith
  have hg1 : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ) := fun n hn ↦
    one_le_of_one_le_rpow_one_div (Nat.cast_nonneg _) hs (hg_lo n hn)
  have hg_up : ∀ n, 1 ≤ n → (g n : ℝ) ≤ B ^ (s * E ^ n) := fun n hn ↦ by
    have h1 := le_rpow_of_rpow_one_div_le (Nat.cast_nonneg _) hs (hg_hi n hn)
    rwa [← Real.rpow_mul hB0.le, mul_comm] at h1
  have hh_up : ∀ n, 1 ≤ n → (h n : ℝ) ≤ B ^ (r * E ^ n) := fun n hn ↦ by
    have h1 := le_rpow_of_rpow_one_div_le (Nat.cast_nonneg _) hr_pos (hh_hi n hn)
    rwa [← Real.rpow_mul hB0.le, mul_comm] at h1
  let a : ℕ → ℝ := fun n ↦ B ^ (M ^ n) * (f n : ℝ)
  let m : ℕ → ℕ := fun n ↦ ⌊B ^ (s * (M : ℝ) ^ n) * (g n : ℝ)⌋₊
  have ha_pos : ∀ n, 1 ≤ n → 0 < a n := fun n hn ↦ by
    have hf1 : (1 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hf_lo n hn
    exact mul_pos (pow_pos hB0 _) (lt_of_lt_of_le zero_lt_one hf1)
  have hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d} := fun n hn d hd ↦ (hD_sub n hn hd).1
  have hfin : ∀ n, 1 ≤ n → (D n).Finite := fun n hn ↦
    (Set.finite_Icc 1 ⌊B ^ (r * (M : ℝ) ^ n) * (h n : ℝ)⌋₊).subset fun d hd ↦
      ⟨(hD_sub n hn hd).1, Nat.le_floor (hD_sub n hn hd).2⟩
  have hne : ∀ n, 1 ≤ n → (D n).Nonempty := fun n hn ↦ by
    have hX1 : 1 ≤ B ^ (s * (M : ℝ) ^ n) * (g n : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_lt_rpow hB1 (mul_pos hs (pow_pos hM_pos n))).le (hg1 n hn)
    have hm1 : 1 ≤ m n := Nat.le_floor (by simpa using hX1)
    exact Set.nonempty_of_ncard_ne_zero
      (by rw [hD_card n hn]; exact Nat.one_le_iff_ne_zero.mp hm1)
  have hm_atTop : Tendsto (fun n : ℕ ↦ B ^ (s * (M : ℝ) ^ n)) atTop atTop :=
    (tendsto_const_rpow_atTop hB1).comp
      (Tendsto.const_mul_atTop hs (tendsto_pow_atTop_atTop_of_one_lt hM1))
  have hB_exp_atTop : Tendsto (fun n : ℕ ↦
      B ^ ((M : ℝ) ^ n * (((M : ℝ) - (1 + 2 * r)) - (1 + 2 * r) * (E / (M : ℝ)) ^ n)))
      atTop atTop := by
    have hEM_tend : Tendsto (fun n : ℕ ↦ (E / (M : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hE_pos.le hM_pos.le)
        ((div_lt_one hM_pos).mpr hEM)
    have hfac : Tendsto
        (fun n : ℕ ↦ ((M : ℝ) - (1 + 2 * r)) - (1 + 2 * r) * (E / (M : ℝ)) ^ n)
        atTop (𝓝 ((M : ℝ) - (1 + 2 * r))) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hEM_tend.const_mul (1 + 2 * r))
    exact (tendsto_const_rpow_atTop hB1).comp (Filter.Tendsto.atTop_mul_pos (sub_pos.mpr hrM)
      (tendsto_pow_atTop_atTop_of_one_lt hM1) hfac)
  obtain ⟨n₀, hn₀_all⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and <|
    (hm_atTop.eventually_ge_atTop 2).and (hB_exp_atTop.eventually_ge_atTop 4))
  have hn₀1 : 1 ≤ n₀ := (hn₀_all n₀ le_rfl).1
  have hm_ge2 : ∀ n, n₀ ≤ n → 2 ≤ m n := fun n hn ↦ by
    have hX : (2 : ℝ) ≤ B ^ (s * (M : ℝ) ^ n) * (g n : ℝ) :=
      (hn₀_all n hn).2.1.trans
        (le_mul_of_one_le_right (Real.rpow_nonneg hB0.le _) (hg1 n (hn₀1.trans hn)))
    exact Nat.le_floor (by exact_mod_cast hX)
  exact le_dimH_expressibleSet_of_tendsto ha_pos hfin hne hD_pos hD_card
    (summable_doubly_exp_inv hB hM hf_lo) hn₀1 hm_ge2
    (fun n _ ↦ one_div_pos.mpr (ha_pos (n + 1) (Nat.le_add_left 1 n)))
    (fun n hn u hu v hv huv ↦ doubly_exp_sibling_gap_le hB hM hf_lo hf_hi hh_up hD_sub hfin hne
      (hn₀1.trans hn) (hn₀_all n hn).2.2 hu hv huv)
    (tendsto_doubly_exp_ratio hB hM hE_pos hEM hs hsM hf_lo hf_hi hg1 hg_up)

end DoublyExponentialMaster

section FastDoublyExponential

/-- **Fast doubly exponential Hausdorff dimension lower bound**: for $N \ge 2$,
$0 < s \le r < \frac{N - 1}{2}$, sequences $f, g, h : \mathbb{N} \to \mathbb{N}$ satisfying
$1 \le f(n)$, $f(n) \le 2^{(N - 1)^n}$, $1 \le g(n)^{1 / s} \le 2^{(N - 1)^n}$, and
$h(n)^{1 / r} \le 2^{(N - 1)^n}$ for all $n \ge 1$, and positive-integer digit sets
$D_n \subseteq [1, 2^{r N^n} h(n)]$ of cardinality $\lfloor 2^{s N^n} g(n) \rfloor$,
$$
  \mathrm{ofReal}\!\left(\frac{s}{(N - 1)(N - s)}\right)
    \le \dim_{\mathrm{H}}\bigl(\mathcal{K}((2^{N^n} f(n))_{n = 1}^\infty,
      (D_n)_{n = 1}^\infty)\bigr).
$$ -/
theorem dimH_expressibleSet_two_pow_pow_ge {N : ℕ} {s r : ℝ} {f g h : ℕ → ℕ} {D : ℕ → Set ℕ}
    (hN : 2 ≤ N) (hs : 0 < s) (hsr : s ≤ r) (hr : r < ((N : ℝ) - 1) / 2)
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ (2 : ℝ) ^ ((N - 1) ^ n))
    (hg_lo : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ) ^ (1 / s))
    (hg_hi : ∀ n, 1 ≤ n → (g n : ℝ) ^ (1 / s) ≤ (2 : ℝ) ^ ((N - 1) ^ n))
    (hh_hi : ∀ n, 1 ≤ n → (h n : ℝ) ^ (1 / r) ≤ (2 : ℝ) ^ ((N - 1) ^ n))
    (hD_sub : ∀ n, 1 ≤ n →
      D n ⊆ {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ (2 : ℝ) ^ (r * (N : ℝ) ^ n) * (h n : ℝ)})
    (hD_card : ∀ n, 1 ≤ n → (D n).ncard = ⌊(2 : ℝ) ^ (s * (N : ℝ) ^ n) * (g n : ℝ)⌋₊) :
    ENNReal.ofReal (s / (((N : ℝ) - 1) * ((N : ℝ) - s))) ≤
      dimH (expressibleSet (fun n ↦ (2 : ℝ) ^ (N ^ n) * (f n : ℝ)) D) := by
  have hpow_eq : ∀ n : ℕ, (2 : ℝ) ^ ((N - 1) ^ n) = (2 : ℝ) ^ (((N : ℝ) - 1) ^ n) := fun n ↦ by
    rw [← Real.rpow_natCast (2 : ℝ), Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hE_pos : 0 < (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact dimH_expressibleSet_doubly_exp_ge (B := 2) (E := (N : ℝ) - 1) (M := N)
    le_rfl hN hE_pos (by linarith) hs hsr (by linarith) hf_lo
    (fun n hn ↦ hpow_eq n ▸ hf_hi n hn) hg_lo (fun n hn ↦ hpow_eq n ▸ hg_hi n hn)
    (fun n hn ↦ hpow_eq n ▸ hh_hi n hn) hD_sub hD_card

/-- Canonical interval-digit specialization of
`ExpressibleSet.dimH_expressibleSet_two_pow_pow_ge` with
$D_n = \{1, \dots, \lfloor 2^{s N^n} g(n) \rfloor\}$ under $2^{s N^n} g(n) \le 2^{r N^n} h(n)$. -/
theorem dimH_expressibleSet_Icc_two_pow_pow_ge {N : ℕ} {s r : ℝ} {f g h : ℕ → ℕ}
    (hN : 2 ≤ N) (hs : 0 < s) (hsr : s ≤ r) (hr : r < ((N : ℝ) - 1) / 2)
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ (2 : ℝ) ^ ((N - 1) ^ n))
    (hg_lo : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ) ^ (1 / s))
    (hg_hi : ∀ n, 1 ≤ n → (g n : ℝ) ^ (1 / s) ≤ (2 : ℝ) ^ ((N - 1) ^ n))
    (hh_hi : ∀ n, 1 ≤ n → (h n : ℝ) ^ (1 / r) ≤ (2 : ℝ) ^ ((N - 1) ^ n))
    (hgh : ∀ n, 1 ≤ n →
      (2 : ℝ) ^ (s * (N : ℝ) ^ n) * (g n : ℝ) ≤ (2 : ℝ) ^ (r * (N : ℝ) ^ n) * (h n : ℝ)) :
    (∀ n, 1 ≤ n → 1 ∈ Set.Icc 1 ⌊(2 : ℝ) ^ (s * (N : ℝ) ^ n) * (g n : ℝ)⌋₊) ∧
    ENNReal.ofReal (s / (((N : ℝ) - 1) * ((N : ℝ) - s))) ≤
      dimH (expressibleSet (fun n ↦ (2 : ℝ) ^ (N ^ n) * (f n : ℝ))
        (fun n ↦ Set.Icc 1 ⌊(2 : ℝ) ^ (s * (N : ℝ) ^ n) * (g n : ℝ)⌋₊)) := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hg1 := one_le_of_one_le_rpow_one_div (Nat.cast_nonneg _) hs (hg_lo n hn)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hX1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s * (N : ℝ) ^ n) * (g n : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_lt_rpow (by norm_num) (mul_pos hs (pow_pos hN_pos n))).le hg1
    exact ⟨le_rfl, Nat.le_floor (by simpa using hX1)⟩
  · refine dimH_expressibleSet_two_pow_pow_ge (D := fun n ↦
        Set.Icc 1 ⌊(2 : ℝ) ^ (s * (N : ℝ) ^ n) * (g n : ℝ)⌋₊)
      hN hs hsr hr hf_lo hf_hi hg_lo hg_hi hh_hi
      (fun n hn d hd ↦ ⟨hd.1, (Nat.cast_le.mpr hd.2).trans
        ((Nat.floor_le (by positivity)).trans (hgh n hn))⟩)
      (fun _ _ ↦ ncard_Icc_one _)

/-- Concrete intended-domain witness for `ExpressibleSet.dimH_expressibleSet_two_pow_pow_ge`
($N = 4$, $s = 1 / 2$, $r = 1$, $f = g = h = 1$), yielding Hausdorff dimension at least
$1 / 21 > 0$. -/
theorem dimH_expressibleSet_two_pow_four_pow_witness :
    ENNReal.ofReal (1 / 21) ≤
      dimH (expressibleSet (fun n ↦ (2 : ℝ) ^ (4 ^ n))
        (fun n ↦ Set.Icc 1 ⌊(2 : ℝ) ^ ((1 / 2 : ℝ) * (4 : ℝ) ^ n)⌋₊)) ∧
    0 < dimH (expressibleSet (fun n ↦ (2 : ℝ) ^ (4 ^ n))
        (fun n ↦ Set.Icc 1 ⌊(2 : ℝ) ^ ((1 / 2 : ℝ) * (4 : ℝ) ^ n)⌋₊)) := by
  have h1pow : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((4 - 1) ^ n) := fun _ ↦ one_le_pow₀ (by norm_num)
  have hmain := (dimH_expressibleSet_Icc_two_pow_pow_ge (N := 4) (s := 1 / 2) (r := 1)
    (f := fun _ ↦ 1) (g := fun _ ↦ 1) (h := fun _ ↦ 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ le_rfl)
    (fun n _ ↦ by simpa using h1pow n) (fun _ _ ↦ by simp) (fun n _ ↦ by simpa using h1pow n)
    (fun n _ ↦ by simpa using h1pow n) (fun n _ ↦ by
      simp only [Nat.cast_one, mul_one, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity]))).2
  rw [show (1 / 2 : ℝ) / (((4 : ℕ) - 1 : ℝ) * (((4 : ℕ) : ℝ) - 1 / 2)) = 1 / 21 by norm_num,
    expressibleSet_congr_one_le (a' := fun n ↦ (2 : ℝ) ^ (4 ^ n))
      (D' := fun n ↦ Set.Icc 1 ⌊(2 : ℝ) ^ ((1 / 2 : ℝ) * (4 : ℝ) ^ n)⌋₊)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by norm_num)] at hmain
  exact ⟨hmain, (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hmain⟩

end FastDoublyExponential

section SlowerDoublyExponential

/-- **Slower doubly exponential Hausdorff dimension lower bound**: for $N \ge 2$,
$0 < s \le r < \frac{1}{2}$, $0 < \eta < 1$, sequences $f, g, h : \mathbb{N} \to \mathbb{N}$
satisfying $1 \le f(n)$, $f(n) \le N^{(2 - \eta)^n}$, $1 \le g(n)^{1 / s} \le N^{(2 - \eta)^n}$,
and $h(n)^{1 / r} \le N^{(2 - \eta)^n}$ for all $n \ge 1$, and positive-integer digit sets
$D_n \subseteq [1, N^{r \cdot 2^n} h(n)]$ of cardinality $\lfloor N^{s \cdot 2^n} g(n) \rfloor$,
$$
  \mathrm{ofReal}\!\left(\frac{s}{2 - s}\right)
    \le \dim_{\mathrm{H}}\bigl(\mathcal{K}((N^{2^n} f(n))_{n = 1}^\infty,
      (D_n)_{n = 1}^\infty)\bigr).
$$ -/
theorem dimH_expressibleSet_pow_two_pow_ge {N : ℕ} {s r η : ℝ} {f g h : ℕ → ℕ} {D : ℕ → Set ℕ}
    (hN : 2 ≤ N) (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ (N : ℝ) ^ ((2 - η) ^ n))
    (hg_lo : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ) ^ (1 / s))
    (hg_hi : ∀ n, 1 ≤ n → (g n : ℝ) ^ (1 / s) ≤ (N : ℝ) ^ ((2 - η) ^ n))
    (hh_hi : ∀ n, 1 ≤ n → (h n : ℝ) ^ (1 / r) ≤ (N : ℝ) ^ ((2 - η) ^ n))
    (hD_sub : ∀ n, 1 ≤ n →
      D n ⊆ {d : ℕ | 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (r * (2 : ℝ) ^ n) * (h n : ℝ)})
    (hD_card : ∀ n, 1 ≤ n → (D n).ncard = ⌊(N : ℝ) ^ (s * (2 : ℝ) ^ n) * (g n : ℝ)⌋₊) :
    ENNReal.ofReal (s / (2 - s)) ≤
      dimH (expressibleSet (fun n ↦ (N : ℝ) ^ (2 ^ n) * (f n : ℝ)) D) := by
  have hB : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmain := dimH_expressibleSet_doubly_exp_ge (B := (N : ℝ)) (E := 2 - η) (M := 2)
    hB le_rfl (by linarith [hη1]) (by norm_num; exact hη0) hs hsr (by norm_num; linarith)
    hf_lo hf_hi hg_lo hg_hi hh_hi
    (by simpa only [Nat.cast_ofNat] using hD_sub) (by simpa only [Nat.cast_ofNat] using hD_card)
  rwa [show s / ((((2 : ℕ) : ℝ) - 1) * (((2 : ℕ) : ℝ) - s)) = s / (2 - s) by norm_num] at hmain

/-- Canonical interval-digit specialization of
`ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge` with
$D_n = \{1, \dots, \lfloor N^{s \cdot 2^n} g(n) \rfloor\}$ under
$N^{s \cdot 2^n} g(n) \le N^{r \cdot 2^n} h(n)$. -/
theorem dimH_expressibleSet_Icc_pow_two_pow_ge {N : ℕ} {s r η : ℝ} {f g h : ℕ → ℕ}
    (hN : 2 ≤ N) (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1)
    (hf_lo : ∀ n, 1 ≤ n → 1 ≤ f n) (hf_hi : ∀ n, 1 ≤ n → (f n : ℝ) ≤ (N : ℝ) ^ ((2 - η) ^ n))
    (hg_lo : ∀ n, 1 ≤ n → (1 : ℝ) ≤ (g n : ℝ) ^ (1 / s))
    (hg_hi : ∀ n, 1 ≤ n → (g n : ℝ) ^ (1 / s) ≤ (N : ℝ) ^ ((2 - η) ^ n))
    (hh_hi : ∀ n, 1 ≤ n → (h n : ℝ) ^ (1 / r) ≤ (N : ℝ) ^ ((2 - η) ^ n))
    (hgh : ∀ n, 1 ≤ n →
      (N : ℝ) ^ (s * (2 : ℝ) ^ n) * (g n : ℝ) ≤ (N : ℝ) ^ (r * (2 : ℝ) ^ n) * (h n : ℝ)) :
    (∀ n, 1 ≤ n → 1 ∈ Set.Icc 1 ⌊(N : ℝ) ^ (s * (2 : ℝ) ^ n) * (g n : ℝ)⌋₊) ∧
    ENNReal.ofReal (s / (2 - s)) ≤
      dimH (expressibleSet (fun n ↦ (N : ℝ) ^ (2 ^ n) * (f n : ℝ))
        (fun n ↦ Set.Icc 1 ⌊(N : ℝ) ^ (s * (2 : ℝ) ^ n) * (g n : ℝ)⌋₊)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le one_lt_two (by exact_mod_cast hN)
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hg1 := one_le_of_one_le_rpow_one_div (Nat.cast_nonneg _) hs (hg_lo n hn)
    have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ (s * (2 : ℝ) ^ n) * (g n : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_lt_rpow hN1 (mul_pos hs (by positivity))).le hg1
    exact ⟨le_rfl, Nat.le_floor (by simpa using hX1)⟩
  · refine dimH_expressibleSet_pow_two_pow_ge (D := fun n ↦
        Set.Icc 1 ⌊(N : ℝ) ^ (s * (2 : ℝ) ^ n) * (g n : ℝ)⌋₊)
      hN hs hsr hr hη0 hη1 hf_lo hf_hi hg_lo hg_hi hh_hi
      (fun n hn d hd ↦ ⟨hd.1, (Nat.cast_le.mpr hd.2).trans
        ((Nat.floor_le (by positivity)).trans (hgh n hn))⟩)
      (fun _ _ ↦ ncard_Icc_one _)

/-- Concrete intended-domain witness for `ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge`
($N = 3$, $s = 1 / 4$, $r = 1 / 3$, $\eta = 1 / 2$, $f = g = h = 1$), yielding Hausdorff dimension
at least $1 / 7 > 0$. -/
theorem dimH_expressibleSet_three_pow_two_pow_witness :
    ENNReal.ofReal (1 / 7) ≤
      dimH (expressibleSet (fun n ↦ (3 : ℝ) ^ (2 ^ n))
        (fun n ↦ Set.Icc 1 ⌊(3 : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℝ) ^ n)⌋₊)) ∧
    0 < dimH (expressibleSet (fun n ↦ (3 : ℝ) ^ (2 ^ n))
        (fun n ↦ Set.Icc 1 ⌊(3 : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℝ) ^ n)⌋₊)) := by
  have h1pow : ∀ n : ℕ, (1 : ℝ) ≤ (3 : ℝ) ^ (((2 : ℝ) - 1 / 2) ^ n) := fun _ ↦
    Real.one_le_rpow (by norm_num) (by positivity)
  have hmain := (dimH_expressibleSet_Icc_pow_two_pow_ge (N := 3) (s := 1 / 4) (r := 1 / 3)
    (η := 1 / 2) (f := fun _ ↦ 1) (g := fun _ ↦ 1) (h := fun _ ↦ 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ le_rfl) (fun n _ ↦ by simpa using h1pow n) (fun _ _ ↦ by simp)
    (fun n _ ↦ by simpa using h1pow n) (fun n _ ↦ by simpa using h1pow n)
    (fun n _ ↦ by
      simp only [Nat.cast_one, mul_one, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]))).2
  rw [show (1 / 4 : ℝ) / (2 - 1 / 4) = 1 / 7 by norm_num,
    expressibleSet_congr_one_le (a' := fun n ↦ (3 : ℝ) ^ (2 ^ n))
      (D' := fun n ↦ Set.Icc 1 ⌊(3 : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℝ) ^ n)⌋₊)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)] at hmain
  exact ⟨hmain, (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hmain⟩

/-- At $N = 2$, the dimension lower bound $\frac{s}{(N - 1)(N - s)}$ from
`ExpressibleSet.dimH_expressibleSet_two_pow_pow_ge` coincides with $\frac{s}{2 - s}$ from
`ExpressibleSet.dimH_expressibleSet_pow_two_pow_ge`. -/
theorem two_pow_pow_bound_at_two (s : ℝ) :
    s / ((((2 : ℕ) : ℝ) - 1) * (((2 : ℕ) : ℝ) - s)) = s / (2 - s) := by norm_num

/-- For fixed $s \in \mathbb{R}$, the fast doubly exponential dimension bound
$\frac{s}{(N - 1)(N - s)}$ tends to $0$ as $N \to \infty$. -/
theorem tendsto_two_pow_pow_bound_atTop (s : ℝ) :
    Tendsto (fun N : ℕ ↦ s / (((N : ℝ) - 1) * ((N : ℝ) - s))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end SlowerDoublyExponential

end ExpressibleSet

end Papers.arxiv_2605_26839
