module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "The Bombieri--van der
   Poorten Formula for Partial Quotients of Higher Degree Algebraic Irrationals",
   arXiv:2603.00571 (v1), https://arxiv.org/abs/2603.00571. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00571/README.md.
-/

public import «Papers».arxiv_2603_00571.CubicStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bombieri--van der Poorten Formula: Higher Degrees and Conditional Floor Formula

This module formalizes Sections 3 and 4 of Karsten Müller, *The Bombieri--van der Poorten Formula
for Partial Quotients of Higher Degree Algebraic Irrationals* (`arXiv:2603.00571v1`).

## Main declarations

- `Papers.arxiv_2603_00571.abs_algCorrTerm_eq`: exact closed form for $\lvert V_n^{(m)} \rvert$
  after cancelling $\lvert x_n - \alpha \rvert$ for any degree $m \ge 2$.
- `Papers.arxiv_2603_00571.abs_algCorrTerm_le`: explicit quadratic decay bound
  $\lvert V_n^{(m)} \rvert \le K(m, \alpha) / q_n^2$ valid for all convergents $n \ge 0$.
- `Papers.arxiv_2603_00571.eventually_remainderTerm_mem_Ioo`,
  `Papers.arxiv_2603_00571.eventually_abs_remainderTerm_lt_one`, and
  `Papers.arxiv_2603_00571.eventually_partialQuot_bounds`: Theorem 3.1 establishing eventual
  sharp remainder bounds $-1 < R_n < 0$ (hence $\lvert R_n \rvert < 1$) and the unconditional
  partial-quotient bounds $b_{n+1} \le H_n$ and $b_{n+1} + 2 > H_n$ for all convergents.
- `Papers.arxiv_2603_00571.partialQuot_eq_floor_of_abs_remainderTerm_lt_one`: Equation (13),
  $b_{n+1} = \lfloor H_n + R_n \rfloor$ and $H_n - 2 < b_{n+1} < H_n + 1$ whenever
  $\lvert R_n \rvert < 1$.
- `Papers.arxiv_2603_00571.partialQuot_floor_of_abs_algCorrTerm_lt_one`,
  `Papers.arxiv_2603_00571.partialQuot_floor_of_algCorrTerm_nonneg_lt_one`,
  `Papers.arxiv_2603_00571.partialQuot_floor_of_algCorrTerm_nonpos_gt_neg_one`: Theorem 4.1
  (conditional Bombieri--van der Poorten floor formula for $\lvert V_n^{(m)} \rvert < 1$).

## Source correspondence

- Theorem 3.1 in Section 3 and Equation (13) / Theorem 4.1 in Section 4 of
  `Bombieri_Van_der_Poorren_formula.tex` (`arXiv:2603.00571v1`).

## Formalization notes

- In Theorem 4.1 (Section 4, lines 440--451), $\theta_n = (H_n - q_{n-1}/q_n) + V_n^{(m)}$ with
  $\lvert V_n^{(m)} \rvert < 1$ yields $b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$
  with $\varepsilon_n \in \{0, 1\}$ when $0 \le V_n^{(m)} < 1$ (e.g., $x_n < \alpha$),
  $\varepsilon_n \in \{-1, 0\}$ when $-1 < V_n^{(m)} \le 0$ (e.g., $x_n > \alpha$), and
  $\varepsilon_n \in \{-1, 0, 1\}$ in general.
-/

@[expose] public section

namespace Papers.arxiv_2603_00571

/-! ### Exact algebraic representation and $O(q_n^{-2})$ bound for $V_n^{(m)}$ -/

/-- Algebraic factorization of the linearization difference
$\sum_{j=0}^{m-1} x^j \alpha^{m-1-j} - m x^{m-1}
= (\alpha - x) \sum_{j=0}^{m-1} \sum_{r=0}^{m-1-j} x^{m-2-r} \alpha^r$. -/
theorem geomSum_sub_nsmul_pow_eq (x α : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, x ^ j * α ^ (m - 1 - j)) - (m : ℝ) * x ^ (m - 1) =
      (α - x) * ∑ j ∈ Finset.range m,
        ∑ r ∈ Finset.range (m - 1 - j), x ^ (m - 2 - r) * α ^ r := by
  have hm_sum : (m : ℝ) * x ^ (m - 1) = ∑ _j ∈ Finset.range m, x ^ (m - 1) := by
    simp
  rw [hm_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hpow_j : x ^ (m - 1) = x ^ j * x ^ (m - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow_j, ← mul_sub, ← geom_sum₂_mul]
  calc x ^ j * ((∑ r ∈ Finset.range (m - 1 - j), α ^ r * x ^ (m - 1 - j - 1 - r)) * (α - x))
      = (α - x) * (x ^ j * ∑ r ∈ Finset.range (m - 1 - j), α ^ r * x ^ (m - 1 - j - 1 - r)) := by
          ring
    _ = (α - x) * ∑ r ∈ Finset.range (m - 1 - j), x ^ (m - 2 - r) * α ^ r := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < m - 1 - j := Finset.mem_range.mp hr
          have hexp : j + (m - 1 - j - 1 - r) = m - 2 - r := by omega
          calc x ^ j * (α ^ r * x ^ (m - 1 - j - 1 - r))
              = (x ^ j * x ^ (m - 1 - j - 1 - r)) * α ^ r := by ring
            _ = x ^ (m - 2 - r) * α ^ r := by rw [← pow_add, hexp]

/-- Exact closed form for $\lvert V_n^{(m)} \rvert$ for any $m \ge 2$ and irrational
$\alpha = \sqrt[m]{k}$ ($k > 0$):
$\lvert V_n^{(m)} \rvert = \frac{\sum_{j=0}^{m-1} \sum_{r=0}^{m-1-j} x_n^{m-2-r} \alpha^r}
{q_n^2 \sum_{j=0}^{m-1} x_n^j \alpha^{m-1-j}}$. -/
theorem abs_algCorrTerm_eq {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    let α := realNthRoot m k
    let x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
    |algCorrTerm m k α n| =
      (∑ j ∈ Finset.range m, ∑ r ∈ Finset.range (m - 1 - j), x_n ^ (m - 2 - r) * α ^ r) /
        ((cfDen α n : ℝ) ^ 2 * ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) := by
  intro α x_n
  have hm0 : m ≠ 0 := by omega
  have hα_pos : 0 < α := realNthRoot_pos hk
  have hx_ge_one : 1 ≤ x_n := one_le_convergent_of_irrational_realNthRoot (by omega) hk hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hd_pos : 0 < algDist m k α n := algDist_pos hm0 hirr n
  have hd_eq : algDist m k α n =
      (cfDen α n : ℝ) ^ m * |x_n - α| * (∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j)) :=
    algDist_eq_mul_geomSum hm0 hk n
  have hnum_nonneg : 0 ≤ ∑ j ∈ Finset.range m,
      ∑ r ∈ Finset.range (m - 1 - j), x_n ^ (m - 2 - r) * α ^ r := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun r _ => ?_
    positivity
  have hden_pos : 0 < ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j) := by
    have hsplit := Finset.sum_range_succ' (fun j => x_n ^ j * α ^ (m - 1 - j)) (m - 1)
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc] at hsplit
    rw [hsplit]
    have h0 : 0 < x_n ^ 0 * α ^ (m - 1 - 0) := by
      simp only [pow_zero, one_mul, Nat.sub_zero]
      exact pow_pos hα_pos _
    have hrest : 0 ≤ ∑ k_1 ∈ Finset.range (m - 1), x_n ^ (k_1 + 1) * α ^ (m - 1 - (k_1 + 1)) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hx_ne : |x_n - α| ≠ 0 := by
    rw [abs_ne_zero, sub_ne_zero]
    intro hxeq
    dsimp only [x_n, α] at hxeq
    exact hirr ⟨(realNthRoot m k).convergent n, hxeq⟩
  have habs_sub : |α - x_n| = |x_n - α| := abs_sub_comm α x_n
  set q : ℝ := (cfDen α n : ℝ)
  have hq_pow : q ^ (m - 2) * q ^ 2 = q ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [algCorrTerm, geomSum_sub_nsmul_pow_eq]
  rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hq_pos.le _), abs_of_pos hd_pos,
    abs_mul, habs_sub, abs_of_nonneg hnum_nonneg, hd_eq, ← hq_pow]
  field_simp [hq_pos.ne', hx_ne, hden_pos.ne']

/-- Every convergent $x_n = p_n / q_n$ of an irrational $\alpha$ satisfies $x_n < \alpha + 1$. -/
theorem convergent_lt_add_one {α : ℝ} (hirr : Irrational α) (n : ℕ) :
    ((α.convergent n : ℚ) : ℝ) < α + 1 := by
  have h2 := (completeQuot_add_prevCfDen_div_cfDen hirr n).2
  have hθ_gt : 1 < completeQuot α n := one_lt_completeQuot hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_ge_one : (1 : ℝ) ≤ cfDen α n := by exact_mod_cast one_le_cfDen α n
  have hpq_nonneg : (0 : ℝ) ≤ prevCfDen α n := by exact_mod_cast prevCfDen_nonneg α n
  have hLHS_gt : 1 < completeQuot α n + (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := by
    have hdiv : 0 ≤ (prevCfDen α n : ℝ) / (cfDen α n : ℝ) := div_nonneg hpq_nonneg hq_pos.le
    linarith
  have hsub_ne : ((α.convergent n : ℚ) : ℝ) - α ≠ 0 := by
    intro hxeq
    exact hirr ⟨α.convergent n, sub_eq_zero.mp hxeq⟩
  have hden_pos : 0 < (cfDen α n : ℝ) ^ 2 * |((α.convergent n : ℚ) : ℝ) - α| :=
    mul_pos (sq_pos_of_pos hq_pos) (abs_pos.mpr hsub_ne)
  have hprod_lt : (cfDen α n : ℝ) ^ 2 * |((α.convergent n : ℚ) : ℝ) - α| < 1 := by
    rw [h2, one_lt_div hden_pos] at hLHS_gt
    exact hLHS_gt
  have hq_sq_ge : (1 : ℝ) ≤ (cfDen α n : ℝ) ^ 2 := by nlinarith
  have habs_lt : |((α.convergent n : ℚ) : ℝ) - α| < 1 := by
    nlinarith [abs_nonneg (((α.convergent n : ℚ) : ℝ) - α)]
  linarith [(abs_lt.mp habs_lt).2]

/-- Explicit quadratic decay bound $\lvert V_n^{(m)} \rvert \le K(m, \alpha) / q_n^2$ for all
$m \ge 2$, irrational $\alpha = \sqrt[m]{k}$ ($k > 0$), and $n \ge 0$, with
$K(m, \alpha) = \frac{m^2 (\alpha + 1)^{m-2}}{\alpha^{m-1}} > 0$. -/
theorem abs_algCorrTerm_le {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    let α := realNthRoot m k
    let K : ℝ := (m : ℝ) ^ 2 * (α + 1) ^ (m - 2) / α ^ (m - 1)
    0 < K ∧ |algCorrTerm m k α n| ≤ K / (cfDen α n : ℝ) ^ 2 := by
  intro α K
  have hα_pos : 0 < α := realNthRoot_pos hk
  have hx_ge_one : 1 ≤ ((α.convergent n : ℚ) : ℝ) :=
    one_le_convergent_of_irrational_realNthRoot (by omega) hk hirr n
  have hx_lt : ((α.convergent n : ℚ) : ℝ) < α + 1 := convergent_lt_add_one hirr n
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_sq_pos : (0 : ℝ) < (cfDen α n : ℝ) ^ 2 := sq_pos_of_pos hq_pos
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  refine ⟨hK_pos, ?_⟩
  rw [abs_algCorrTerm_eq hm hk hirr n]
  set x_n : ℝ := ((α.convergent n : ℚ) : ℝ)
  have hnum_le : (∑ j ∈ Finset.range m,
      ∑ r ∈ Finset.range (m - 1 - j), x_n ^ (m - 2 - r) * α ^ r) ≤
      (m : ℝ) ^ 2 * (α + 1) ^ (m - 2) := by
    have h1 : (∑ j ∈ Finset.range m,
        ∑ r ∈ Finset.range (m - 1 - j), x_n ^ (m - 2 - r) * α ^ r) ≤
        ∑ _j ∈ Finset.range m, ∑ _r ∈ Finset.range m, (α + 1) ^ (m - 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc (∑ r ∈ Finset.range (m - 1 - j), x_n ^ (m - 2 - r) * α ^ r)
          ≤ ∑ _r ∈ Finset.range (m - 1 - j), (α + 1) ^ (m - 2) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_lt : r < m - 1 - j := Finset.mem_range.mp hr
            have hexp : (m - 2 - r) + r = m - 2 := by omega
            calc x_n ^ (m - 2 - r) * α ^ r
                ≤ (α + 1) ^ (m - 2 - r) * (α + 1) ^ r := by
                  gcongr
                  linarith
              _ = (α + 1) ^ ((m - 2 - r) + r) := (pow_add _ _ _).symm
              _ = (α + 1) ^ (m - 2) := by rw [hexp]
        _ ≤ ∑ _r ∈ Finset.range m, (α + 1) ^ (m - 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
            intro _ _ _
            positivity
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, mul_assoc] using h1
  have hden_ge : α ^ (m - 1) ≤ ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j) := by
    have hsplit := Finset.sum_range_succ' (fun j => x_n ^ j * α ^ (m - 1 - j)) (m - 1)
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc] at hsplit
    rw [hsplit]
    have h0 : x_n ^ 0 * α ^ (m - 1 - 0) = α ^ (m - 1) := by
      simp only [pow_zero, one_mul, Nat.sub_zero]
    have hrest : 0 ≤ ∑ i ∈ Finset.range (m - 1), x_n ^ (i + 1) * α ^ (m - 1 - (i + 1)) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hden_pos : 0 < ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j) :=
    (pow_pos hα_pos _).trans_le hden_ge
  calc (∑ j ∈ Finset.range m, ∑ r ∈ Finset.range (m - 1 - j), x_n ^ (m - 2 - r) * α ^ r) /
        ((cfDen α n : ℝ) ^ 2 * ∑ j ∈ Finset.range m, x_n ^ j * α ^ (m - 1 - j))
      ≤ ((m : ℝ) ^ 2 * (α + 1) ^ (m - 2)) / ((cfDen α n : ℝ) ^ 2 * α ^ (m - 1)) := by
        refine div_le_div₀ (by positivity) hnum_le (mul_pos hq_sq_pos (pow_pos hα_pos _)) ?_
        exact mul_le_mul_of_nonneg_left hden_ge hq_sq_pos.le
    _ = K / (cfDen α n : ℝ) ^ 2 := by
        dsimp only [K]
        ring

/-! ### Theorem 3.1: Eventual stability and partial-quotient window bounds -/

/-- Eventual sharp remainder bounds (Theorem 3.1, first part): for any $m \ge 2$ and irrational
$\alpha = \sqrt[m]{k}$ ($k > 0$), there exists $N \in \mathbb{N}$ such that
$-1 < R_n < 0$ for all $n \ge N$ (both for $x_n > \alpha$ and for $x_n < \alpha$). -/
theorem eventually_remainderTerm_mem_Ioo {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) :
    ∃ N : ℕ, ∀ n ≥ N,
      -1 < remainderTerm m k (realNthRoot m k) n ∧ remainderTerm m k (realNthRoot m k) n < 0 := by
  set α := realNthRoot m k
  set K : ℝ := (m : ℝ) ^ 2 * (α + 1) ^ (m - 2) / α ^ (m - 1)
  refine ⟨max 2 (Nat.ceil K + 1), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnK : Nat.ceil K + 1 ≤ n := (le_max_right _ _).trans hn
  have hqn_int : (n : ℤ) ≤ cfDen α n := natCast_le_cfDen hirr n
  have hq2 : 2 ≤ cfDen α n := by omega
  have hq_pos : (0 : ℝ) < cfDen α n := Int.cast_pos.mpr (cfDen_pos α n)
  have hq_sq_pos : (0 : ℝ) < (cfDen α n : ℝ) ^ 2 := sq_pos_of_pos hq_pos
  have hK_lt_q : K < (cfDen α n : ℝ) := by
    have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    have h2 : ((Nat.ceil K + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnK
    have h3 : (n : ℝ) ≤ (cfDen α n : ℝ) := by exact_mod_cast hqn_int
    push_cast at h2
    linarith
  have ⟨_, hv_le⟩ := abs_algCorrTerm_le hm hk hirr n
  have hv_lt_inv : |algCorrTerm m k α n| < 1 / (cfDen α n : ℝ) := by
    refine hv_le.trans_lt ?_
    rw [div_lt_div_iff₀ hq_sq_pos hq_pos, one_mul]
    nlinarith
  have ⟨hv_gt, hv_lt⟩ := abs_lt.mp hv_lt_inv
  have ⟨hpq_pos_int, hpq_lt_int⟩ := prevCfDen_pos_and_lt_of_two_le hirr hq2
  have hpq_ge_one : (1 : ℝ) ≤ prevCfDen α n := by exact_mod_cast hpq_pos_int
  have hpq_le : (prevCfDen α n : ℝ) ≤ (cfDen α n : ℝ) - 1 := by
    exact_mod_cast (by omega : prevCfDen α n ≤ cfDen α n - 1)
  have hdiv_ge : 1 / (cfDen α n : ℝ) ≤ (prevCfDen α n : ℝ) / (cfDen α n : ℝ) :=
    div_le_div_of_nonneg_right hpq_ge_one hq_pos.le
  have hdiv_le : (prevCfDen α n : ℝ) / (cfDen α n : ℝ) ≤ 1 - 1 / (cfDen α n : ℝ) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hq_pos]
    linarith
  rw [remainderTerm_def]
  exact ⟨by linarith, by linarith⟩

/-- Eventual stability (Theorem 3.1, first part): for any $m \ge 2$ and irrational
$\alpha = \sqrt[m]{k}$ ($k > 0$), there exists $N \in \mathbb{N}$ such that $\lvert R_n \rvert < 1$
for all $n \ge N$. -/
theorem eventually_abs_remainderTerm_lt_one {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) :
    ∃ N : ℕ, ∀ n ≥ N, |remainderTerm m k (realNthRoot m k) n| < 1 := by
  obtain ⟨N, hN⟩ := eventually_remainderTerm_mem_Ioo hm hk hirr
  exact ⟨N, fun n hn => abs_lt.mpr ⟨(hN n hn).1, by linarith [(hN n hn).2]⟩⟩

/-- Theorem 3.1: for any $m \ge 2$ and irrational $\alpha = \sqrt[m]{k}$ ($k > 0$), for all
sufficiently large $n$, $b_{n+1} \le H_n$ and $b_{n+1} + 2 > H_n$ (holding for all convergents,
both from above and from below). -/
theorem eventually_partialQuot_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) :
    ∃ N : ℕ, ∀ n ≥ N,
      (partialQuot (realNthRoot m k) (n + 1) : ℝ) ≤ leadingTerm m k (realNthRoot m k) n ∧
      leadingTerm m k (realNthRoot m k) n < (partialQuot (realNthRoot m k) (n + 1) : ℝ) + 2 := by
  obtain ⟨N, hN⟩ := eventually_remainderTerm_mem_Ioo hm hk hirr
  set α := realNthRoot m k
  refine ⟨N, fun n hn => ?_⟩
  have ⟨hR_gt, hR_lt⟩ := hN n hn
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm hm hk hirr n
  dsimp only at hθ
  rw [partialQuot_succ, hθ]
  refine ⟨?_, ?_⟩
  · exact (Int.floor_le _).trans (by linarith)
  · have h1 : leadingTerm m k α n + remainderTerm m k α n - 1 <
        (⌊leadingTerm m k α n + remainderTerm m k α n⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith

/-! ### Section 4: Exact and conditional Bombieri--van der Poorten floor formulas -/

/-- Equation (13): for any $m \ge 2$, irrational $\alpha = \sqrt[m]{k}$ ($k > 0$), and any
convergent $p_n / q_n$ satisfying $\lvert R_n \rvert < 1$,
$b_{n+1} = \lfloor H_n + R_n \rfloor$ and $H_n - 2 < b_{n+1} < H_n + 1$. -/
theorem partialQuot_eq_floor_of_abs_remainderTerm_lt_one {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) {n : ℕ}
    (hR : |remainderTerm m k (realNthRoot m k) n| < 1) :
    partialQuot (realNthRoot m k) (n + 1) =
      ⌊leadingTerm m k (realNthRoot m k) n + remainderTerm m k (realNthRoot m k) n⌋ ∧
    leadingTerm m k (realNthRoot m k) n - 2 < (partialQuot (realNthRoot m k) (n + 1) : ℝ) ∧
    (partialQuot (realNthRoot m k) (n + 1) : ℝ) < leadingTerm m k (realNthRoot m k) n + 1 := by
  set α := realNthRoot m k
  have ⟨hR_gt, hR_lt⟩ := abs_lt.mp hR
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm hm hk hirr n
  dsimp only at hθ
  refine ⟨?_, ?_, ?_⟩
  · rw [partialQuot_succ, hθ]
  · rw [partialQuot_succ, hθ]
    have h1 : leadingTerm m k α n + remainderTerm m k α n - 1 <
        (⌊leadingTerm m k α n + remainderTerm m k α n⌋ : ℝ) := Int.sub_one_lt_floor _
    linarith
  · rw [partialQuot_succ, hθ]
    exact (Int.floor_le _).trans_lt (by linarith)

private lemma completeQuot_eq_sub_add {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) (n : ℕ) :
    let α := realNthRoot m k
    completeQuot α n =
      (leadingTerm m k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)) +
        algCorrTerm m k α n := by
  intro α
  have hθ := completeQuot_eq_leadingTerm_add_remainderTerm hm hk hirr n
  dsimp only at hθ
  rw [hθ, remainderTerm_def]
  ring

/-- Theorem 4.1 (conditional floor formula, general case): for any $m \ge 2$, irrational
$\alpha = \sqrt[m]{k}$ ($k > 0$), and any convergent $p_n / q_n$ with $\lvert V_n^{(m)} \rvert < 1$,
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$ with
$\varepsilon_n \in \{-1, 0, 1\}$. -/
theorem partialQuot_floor_of_abs_algCorrTerm_lt_one {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) {n : ℕ}
    (hV : |algCorrTerm m k (realNthRoot m k) n| < 1) :
    ∃ ε : ℤ, ε ∈ ({-1, 0, 1} : Set ℤ) ∧
      partialQuot (realNthRoot m k) (n + 1) =
        ⌊leadingTerm m k (realNthRoot m k) n -
          (prevCfDen (realNthRoot m k) n : ℝ) / (cfDen (realNthRoot m k) n : ℝ)⌋ + ε := by
  set α := realNthRoot m k
  set A_n : ℝ := leadingTerm m k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have ⟨hV_gt, hV_lt⟩ := abs_lt.mp hV
  have hθ_eq : completeQuot α n = A_n + algCorrTerm m k α n := completeQuot_eq_sub_add hm hk hirr n
  have hle_floor : ⌊A_n⌋ - 1 ≤ ⌊completeQuot α n⌋ := by
    rw [Int.le_floor, Int.cast_sub, Int.cast_one]
    have h1 : (⌊A_n⌋ : ℝ) ≤ A_n := Int.floor_le A_n
    linarith
  have hfloor_le : ⌊completeQuot α n⌋ ≤ ⌊A_n⌋ + 1 := by
    have hlt_cast : (⌊completeQuot α n⌋ : ℝ) < (⌊A_n⌋ : ℝ) + 2 := by
      have h1 : (⌊completeQuot α n⌋ : ℝ) ≤ completeQuot α n := Int.floor_le _
      have h2 : A_n - 1 < (⌊A_n⌋ : ℝ) := Int.sub_one_lt_floor A_n
      linarith
    have hlt_int : ⌊completeQuot α n⌋ < ⌊A_n⌋ + 2 := by exact_mod_cast hlt_cast
    omega
  refine ⟨partialQuot α (n + 1) - ⌊A_n⌋, ?_, by ring⟩
  rw [partialQuot_succ, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Theorem 4.1 (nonnegative $V_n^{(m)}$ case, e.g. $x_n < \alpha$): when
$0 \le V_n^{(m)} < 1$, we have
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$ with $\varepsilon_n \in \{0, 1\}$. -/
theorem partialQuot_floor_of_algCorrTerm_nonneg_lt_one {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) {n : ℕ}
    (hV0 : 0 ≤ algCorrTerm m k (realNthRoot m k) n)
    (hV1 : algCorrTerm m k (realNthRoot m k) n < 1) :
    ∃ ε : ℤ, ε ∈ ({0, 1} : Set ℤ) ∧
      partialQuot (realNthRoot m k) (n + 1) =
        ⌊leadingTerm m k (realNthRoot m k) n -
          (prevCfDen (realNthRoot m k) n : ℝ) / (cfDen (realNthRoot m k) n : ℝ)⌋ + ε := by
  set α := realNthRoot m k
  set A_n : ℝ := leadingTerm m k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have hθ_eq : completeQuot α n = A_n + algCorrTerm m k α n := completeQuot_eq_sub_add hm hk hirr n
  have hle_floor : ⌊A_n⌋ ≤ ⌊completeQuot α n⌋ := Int.floor_mono (by linarith)
  have hfloor_le : ⌊completeQuot α n⌋ ≤ ⌊A_n⌋ + 1 := by
    have hlt_cast : (⌊completeQuot α n⌋ : ℝ) < (⌊A_n⌋ : ℝ) + 2 := by
      have h1 : (⌊completeQuot α n⌋ : ℝ) ≤ completeQuot α n := Int.floor_le _
      have h2 : A_n - 1 < (⌊A_n⌋ : ℝ) := Int.sub_one_lt_floor A_n
      linarith
    have hlt_int : ⌊completeQuot α n⌋ < ⌊A_n⌋ + 2 := by exact_mod_cast hlt_cast
    omega
  refine ⟨partialQuot α (n + 1) - ⌊A_n⌋, ?_, by ring⟩
  rw [partialQuot_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Theorem 4.1 (nonpositive $V_n^{(m)}$ case, e.g. $x_n > \alpha$): when
$-1 < V_n^{(m)} \le 0$, we have
$b_{n+1} = \lfloor H_n - q_{n-1}/q_n \rfloor + \varepsilon_n$ with $\varepsilon_n \in \{-1, 0\}$. -/
theorem partialQuot_floor_of_algCorrTerm_nonpos_gt_neg_one {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (hirr : Irrational (realNthRoot m k)) {n : ℕ}
    (hV0 : -1 < algCorrTerm m k (realNthRoot m k) n)
    (hV1 : algCorrTerm m k (realNthRoot m k) n ≤ 0) :
    ∃ ε : ℤ, ε ∈ ({-1, 0} : Set ℤ) ∧
      partialQuot (realNthRoot m k) (n + 1) =
        ⌊leadingTerm m k (realNthRoot m k) n -
          (prevCfDen (realNthRoot m k) n : ℝ) / (cfDen (realNthRoot m k) n : ℝ)⌋ + ε := by
  set α := realNthRoot m k
  set A_n : ℝ := leadingTerm m k α n - (prevCfDen α n : ℝ) / (cfDen α n : ℝ)
  have hθ_eq : completeQuot α n = A_n + algCorrTerm m k α n := completeQuot_eq_sub_add hm hk hirr n
  have hfloor_le : ⌊completeQuot α n⌋ ≤ ⌊A_n⌋ := Int.floor_mono (by linarith)
  have hle_floor : ⌊A_n⌋ - 1 ≤ ⌊completeQuot α n⌋ := by
    rw [Int.le_floor, Int.cast_sub, Int.cast_one]
    have h1 : (⌊A_n⌋ : ℝ) ≤ A_n := Int.floor_le A_n
    linarith
  refine ⟨partialQuot α (n + 1) - ⌊A_n⌋, ?_, by ring⟩
  rw [partialQuot_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end Papers.arxiv_2603_00571
