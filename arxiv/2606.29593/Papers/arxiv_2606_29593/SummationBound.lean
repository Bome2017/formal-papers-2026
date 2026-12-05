module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dereziński, Xiaoyu Dong, "How AI
   settled the complexity of the oldest SGD algorithm", arXiv:2606.29593 (v1),
   https://arxiv.org/abs/2606.29593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

/-!
# Discrete Summation Inequality and Scalar Leave-One-Out Bounds

This module formalizes the scalar motivating inequalities from Section 3 of
arXiv:2606.29593v1, the discrete summation inequality (1) from Section 2, the
sharp exponent upper bound $\alpha \le 1$ implied by the summation inequality,
and the AI-assisted Proposition 2.4 showing that $\alpha = 3/4$ and $K = 300$
satisfy the summation inequality.

## Main declarations

* `Papers.arxiv_2606_29593.scalar_telescoping_sum`: the scalar telescoping identity
  $\sum_{t=0}^T (1 - y) y^t = 1 - y^{T+1}$.
* `Papers.arxiv_2606_29593.scalar_averaging_le`: the monotonicity averaging bound
  $(1 - y) y^T \le \frac{1}{T+1} \sum_{t=0}^T (1 - y) y^t$ for $y \in [0, 1]$.
* `Papers.arxiv_2606_29593.scalar_pow_sub_pow_succ_le`: the scalar rate bound
  $|y^T - y^{T+1}| \le \frac{1}{T+1}$ for $y \in [0, 1]$.
* `Papers.arxiv_2606_29593.scalarLeaveOneOutDiff`: the scalar leave-one-out term
  $\prod_{j > t} y_j \cdot (1 - y_t) \cdot \prod_{j < t} y_j$.
* `Papers.arxiv_2606_29593.sum_scalarLeaveOneOutDiff_le`: the scalar first-order bound
  $\sum_t a_t \le 1 - \prod_j y_j \le 1$.
* `Papers.arxiv_2606_29593.one_sub_sq_le_one_sub_sq`: the quadratic inequality
  $(1 - y)^2 \le 1 - y^2$ for $y \in [0, 1]$.
* `Papers.arxiv_2606_29593.sum_scalarLeaveOneOutDiff_sq_le`: the scalar second-order
  telescoping bound $\sum_t a_t^2 \le 1 - \prod_j y_j^2 \le 1$.
* `Papers.arxiv_2606_29593.SatisfiesSummationBound`: the discrete summation bound predicate
  for parameters $(\alpha, K)$.
* `Papers.arxiv_2606_29593.alpha_le_one_of_satisfiesSummationBound`: any $\alpha, K > 0$
  satisfying the summation bound obeys $\alpha \le 1$.
* `Papers.arxiv_2606_29593.satisfiesSummationBound_three_quarters_300`: setting $\alpha = 3/4$
  and $K = 300$ satisfies the discrete summation bound.

## Source correspondence

* Scalar motivating inequalities: Section 3 (`ai-paper.tex:81-90, 140-142, 232-243, 255-264`).
* Summation bound \eqref{eq:summation-bound} and Proposition 2.4:
  Section 2 (`ai-case-study.tex:47-62`).
-/

public section

namespace Papers.arxiv_2606_29593

/-! ### Section 3: Scalar motivating inequalities -/

/-- The scalar telescoping sum $\sum_{t=0}^T (1 - y) y^t = 1 - y^{T+1}$. -/
theorem scalar_telescoping_sum (y : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 - y) * y ^ t = 1 - y ^ (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Monotonicity averaging step: for $y \in [0, 1]$, $(1 - y) y^T$ is bounded above by the
average of $(1 - y) y^t$ over $t \in \{0, \dots, T\}$. -/
theorem scalar_averaging_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (T : ℕ) :
    (1 - y) * y ^ T ≤ (1 / (T + 1 : ℝ)) * ∑ t ∈ Finset.range (T + 1), (1 - y) * y ^ t := by
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hsum :
      ∑ _t ∈ Finset.range (T + 1), (1 - y) * y ^ T ≤
        ∑ t ∈ Finset.range (T + 1), (1 - y) * y ^ t := by
    apply Finset.sum_le_sum
    intro t ht
    have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 ht_le) h1y
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [one_div, le_inv_mul_iff₀ hT1]
  linarith

/-- Scalar motivating bound: for $y \in [0, 1]$ and $T \in \mathbb{N}$,
$|y^T - y^{T+1}| \le \frac{1}{T+1}$. -/
theorem scalar_pow_sub_pow_succ_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (T : ℕ) :
    |y ^ T - y ^ (T + 1)| ≤ 1 / (T + 1 : ℝ) := by
  have h_eq : y ^ T - y ^ (T + 1) = (1 - y) * y ^ T := by ring
  have h_nonneg : 0 ≤ (1 - y) * y ^ T :=
    mul_nonneg (sub_nonneg.mpr hy1) (pow_nonneg hy0 T)
  rw [h_eq, abs_of_nonneg h_nonneg]
  calc
    (1 - y) * y ^ T
      ≤ (1 / (T + 1 : ℝ)) * ∑ t ∈ Finset.range (T + 1), (1 - y) * y ^ t :=
        scalar_averaging_le hy0 hy1 T
    _ = (1 / (T + 1 : ℝ)) * (1 - y ^ (T + 1)) := by
        rw [scalar_telescoping_sum]
    _ ≤ (1 / (T + 1 : ℝ)) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [pow_nonneg hy0 (T + 1)]
    _ = 1 / (T + 1 : ℝ) := mul_one _

/-- Scalar leave-one-out identity for constant factors $y_1 = \dots = y_{T+1} = y$:
$y^T - y^{T+1} = \frac{1}{T+1} \sum_{t=0}^T y^T (1 - y)$. -/
theorem scalar_leave_one_out_identity (y : ℝ) (T : ℕ) :
    y ^ T - y ^ (T + 1) =
      (1 / (T + 1 : ℝ)) * ∑ _t ∈ Finset.range (T + 1), y ^ T * (1 - y) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hT1 : ((T : ℝ) + 1) ≠ 0 := by positivity
  calc
    y ^ T - y ^ (T + 1) = y ^ T * (1 - y) := by ring
    _ = (1 / ((T : ℝ) + 1)) * (((T : ℝ) + 1) * (y ^ T * (1 - y))) := by
        field_simp

/-- The $t$-th scalar leave-one-out first-order difference term
$a_t = \left(\prod_{j > t} y_j\right) (1 - y_t) \left(\prod_{j < t} y_j\right)$. -/
def scalarLeaveOneOutDiff {m : ℕ} (y : Fin m → ℝ) (t : Fin m) : ℝ :=
  (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) *
    (∏ j ∈ Finset.univ.filter (· < t), y j)

theorem scalarLeaveOneOutDiff_def {m : ℕ} (y : Fin m → ℝ) (t : Fin m) :
    scalarLeaveOneOutDiff y t =
      (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) *
        (∏ j ∈ Finset.univ.filter (· < t), y j) := by
  rfl

@[simp, grind =]
theorem scalarLeaveOneOutDiff_apply {m : ℕ} (y : Fin m → ℝ) (t : Fin m) :
    scalarLeaveOneOutDiff y t =
      (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) *
        (∏ j ∈ Finset.univ.filter (· < t), y j) := by
  rfl

private lemma prod_filter_zero_lt_succ {m : ℕ} (y : Fin (m + 1) → ℝ) :
    ∏ j ∈ Finset.univ.filter ((0 : Fin (m + 1)) < ·), y j = ∏ i : Fin m, y i.succ := by
  have h_map : (Finset.univ.filter ((0 : Fin (m + 1)) < ·)) =
      Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj => ⟨j.pred (ne_of_gt hj), Fin.succ_pred j (ne_of_gt hj)⟩,
      by rintro ⟨i, rfl⟩; exact Fin.succ_pos i⟩
  rw [h_map, Finset.prod_map]; rfl

private lemma prod_filter_succ_lt_succ {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin m) :
    ∏ j ∈ Finset.univ.filter (i.succ < ·), y j =
      ∏ k ∈ Finset.univ.filter (i < ·), y k.succ := by
  have h_map : (Finset.univ.filter (i.succ < ·)) =
      (Finset.univ.filter (i < ·)).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
      refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
      rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]; exact hj
    · rintro ⟨k, hk, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hk
  rw [h_map, Finset.prod_map]; rfl

/-- Exact telescoping identity for the prefix products
$\sum_{t=1}^m \left(\prod_{j > t} y_j\right) (1 - y_t) = 1 - \prod_{j=1}^m y_j$. -/
theorem scalar_prefix_telescoping_sum {m : ℕ} (y : Fin m → ℝ) :
    ∑ t : Fin m, (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) =
      1 - ∏ j : Fin m, y j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, prod_filter_zero_lt_succ]
    have h_tail :
        ∑ i : Fin m, (∏ j ∈ Finset.univ.filter (i.succ < ·), y j) * (1 - y i.succ) =
          1 - ∏ i : Fin m, y i.succ := by
      simp_rw [prod_filter_succ_lt_succ]; exact ih (fun i => y i.succ)
    rw [h_tail]; ring

/-- Each scalar leave-one-out term is nonnegative when $y_t \in [0, 1]$ for all $t$. -/
theorem scalarLeaveOneOutDiff_nonneg {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (t : Fin m) :
    0 ≤ scalarLeaveOneOutDiff y t := by
  rw [scalarLeaveOneOutDiff_def]
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun j _ => (hy j).1))
    (sub_nonneg.mpr (hy t).2)) (Finset.prod_nonneg (fun j _ => (hy j).1))

private lemma prod_le_one_of_unit_interval {α : Type*}
    (s : Finset α) (f : α → ℝ) (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ 1) :
    ∏ j ∈ s, f j ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs1 : ∏ j ∈ s, f j ≤ 1 :=
      ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    calc
      f a * ∏ j ∈ s, f j ≤ f a * 1 := mul_le_mul_of_nonneg_left hs1 ha0
      _ = f a := mul_one _
      _ ≤ 1 := ha1

/-- Each scalar leave-one-out term is bounded above by $\left(\prod_{j > t} y_j\right) (1 - y_t)$
when $y_t \in [0, 1]$ for all $t$. -/
theorem scalarLeaveOneOutDiff_le_prefix {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (t : Fin m) :
    scalarLeaveOneOutDiff y t ≤ (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) := by
  rw [scalarLeaveOneOutDiff_def]
  have h_pref : 0 ≤ (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) :=
    mul_nonneg (Finset.prod_nonneg (fun j _ => (hy j).1)) (sub_nonneg.mpr (hy t).2)
  have h_suff : ∏ j ∈ Finset.univ.filter (· < t), y j ≤ 1 :=
    prod_le_one_of_unit_interval _ y (fun j _ => (hy j).1) (fun j _ => (hy j).2)
  calc
    (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) *
        (∏ j ∈ Finset.univ.filter (· < t), y j)
      ≤ (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) * 1 :=
        mul_le_mul_of_nonneg_left h_suff h_pref
    _ = (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) := mul_one _

/-- Scalar first-order telescoping bound: for $y_t \in [0, 1]$,
$\sum_t a_t \le 1 - \prod_j y_j$. -/
theorem sum_scalarLeaveOneOutDiff_le {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) :
    ∑ t : Fin m, scalarLeaveOneOutDiff y t ≤ 1 - ∏ j : Fin m, y j := by
  calc
    ∑ t : Fin m, scalarLeaveOneOutDiff y t
      ≤ ∑ t : Fin m, (∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t) :=
        Finset.sum_le_sum (fun t _ => scalarLeaveOneOutDiff_le_prefix hy t)
    _ = 1 - ∏ j : Fin m, y j := scalar_prefix_telescoping_sum y

/-- Scalar first-order norm bound: for $y_t \in [0, 1]$,
$\left|\sum_t a_t\right| \le 1$. -/
theorem abs_sum_scalarLeaveOneOutDiff_le_one {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) :
    |∑ t : Fin m, scalarLeaveOneOutDiff y t| ≤ 1 := by
  have h_nonneg : 0 ≤ ∑ t : Fin m, scalarLeaveOneOutDiff y t :=
    Finset.sum_nonneg (fun t _ => scalarLeaveOneOutDiff_nonneg hy t)
  rw [abs_of_nonneg h_nonneg]
  have h_prod_nonneg : 0 ≤ ∏ j : Fin m, y j := Finset.prod_nonneg (fun j _ => (hy j).1)
  linarith [sum_scalarLeaveOneOutDiff_le hy]

/-- Elementary quadratic inequality $(1 - y)^2 \le 1 - y^2$ for $y \in [0, 1]$. -/
theorem one_sub_sq_le_one_sub_sq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - y) ^ 2 ≤ 1 - y ^ 2 := by nlinarith

/-- Pointwise second-order bound:
$a_t^2 \le \left(\prod_{j > t} y_j^2\right) (1 - y_t^2)$ for $y_t \in [0, 1]$. -/
theorem scalarLeaveOneOutDiff_sq_le {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (t : Fin m) :
    (scalarLeaveOneOutDiff y t) ^ 2 ≤
      (∏ j ∈ Finset.univ.filter (t < ·), (y j) ^ 2) * (1 - (y t) ^ 2) := by
  have h_sq := pow_le_pow_left₀ (scalarLeaveOneOutDiff_nonneg hy t)
    (scalarLeaveOneOutDiff_le_prefix hy t) 2
  calc
    (scalarLeaveOneOutDiff y t) ^ 2
      ≤ ((∏ j ∈ Finset.univ.filter (t < ·), y j) * (1 - y t)) ^ 2 := h_sq
    _ = (∏ j ∈ Finset.univ.filter (t < ·), (y j) ^ 2) * (1 - y t) ^ 2 := by
        rw [mul_pow, Finset.prod_pow]
    _ ≤ (∏ j ∈ Finset.univ.filter (t < ·), (y j) ^ 2) * (1 - (y t) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_sub_sq_le_one_sub_sq (hy t).1 (hy t).2)
          (Finset.prod_nonneg (fun j _ => sq_nonneg (y j)))

/-- Scalar second-order telescoping sum bound:
$\sum_t a_t^2 \le 1 - \prod_j y_j^2$. -/
theorem sum_scalarLeaveOneOutDiff_sq_le {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) :
    ∑ t : Fin m, (scalarLeaveOneOutDiff y t) ^ 2 ≤ 1 - ∏ j : Fin m, (y j) ^ 2 := by
  calc
    ∑ t : Fin m, (scalarLeaveOneOutDiff y t) ^ 2
      ≤ ∑ t : Fin m, (∏ j ∈ Finset.univ.filter (t < ·), (y j) ^ 2) * (1 - (y t) ^ 2) :=
        Finset.sum_le_sum (fun t _ => scalarLeaveOneOutDiff_sq_le hy t)
    _ = 1 - ∏ j : Fin m, (y j) ^ 2 := scalar_prefix_telescoping_sum (fun j => (y j) ^ 2)

/-- Scalar second-order bound: for $y_t \in [0, 1]$, $\sum_t a_t^2 \le 1$. -/
theorem sum_scalarLeaveOneOutDiff_sq_le_one {m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) :
    ∑ t : Fin m, (scalarLeaveOneOutDiff y t) ^ 2 ≤ 1 := by
  have h_prod : 0 ≤ ∏ j : Fin m, (y j) ^ 2 := Finset.prod_nonneg (fun j _ => sq_nonneg (y j))
  linarith [sum_scalarLeaveOneOutDiff_sq_le hy]

/-! ### Section 2: Discrete summation inequality -/

/-- The discrete summation inequality predicate for parameters $\alpha, K \in \mathbb{R}$:
for all integers $t \ge K$ and all $\rho \in (0, 1/2]$,
$\rho (1 - 2\rho)^t + K \rho \sum_{i=1}^t \frac{(1 - 2\rho)^{t-i}}{i^\alpha}
\le \frac{K}{(t+2)^\alpha}$. -/
def SatisfiesSummationBound (α K : ℝ) : Prop :=
  ∀ t : ℕ, K ≤ (t : ℝ) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
    ρ * (1 - 2 * ρ) ^ t + K * ρ * ∑ i ∈ Finset.Icc 1 t,
      (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ α ≤ K / (t + 2 : ℝ) ^ α

theorem satisfiesSummationBound_def (α K : ℝ) :
    SatisfiesSummationBound α K =
      (∀ t : ℕ, K ≤ (t : ℝ) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        ρ * (1 - 2 * ρ) ^ t + K * ρ * ∑ i ∈ Finset.Icc 1 t,
          (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ α ≤ K / (t + 2 : ℝ) ^ α) := by rfl

@[simp, grind =]
theorem satisfiesSummationBound_iff (α K : ℝ) :
    SatisfiesSummationBound α K ↔
      ∀ t : ℕ, K ≤ (t : ℝ) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        ρ * (1 - 2 * ρ) ^ t + K * ρ * ∑ i ∈ Finset.Icc 1 t,
          (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ α ≤ K / (t + 2 : ℝ) ^ α := by rfl

/-- Any parameters $\alpha, K > 0$ satisfying the discrete summation bound must obey
$\alpha \le 1$. -/
theorem alpha_le_one_of_satisfiesSummationBound {α K : ℝ}
    (_hα : 0 < α) (hK : 0 < K) (h : SatisfiesSummationBound α K) : α ≤ 1 := by
  by_contra! hα1
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα1
  obtain ⟨t, ht_gt⟩ := exists_nat_gt (max K (max 2 ((9 : ℝ) ^ (1 / (α - 1)))))
  have htK : K ≤ (t : ℝ) := le_trans (le_max_left _ _) (le_of_lt ht_gt)
  have ht2_real : (2 : ℝ) ≤ (t : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt ht_gt)
  have ht9 : (9 : ℝ) ^ (1 / (α - 1)) ≤ (t : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt ht_gt)
  have ht2 : 2 ≤ t := by exact_mod_cast ht2_real
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  let ρ : ℝ := 1 / (4 * ((t : ℝ) - 1))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le : ρ ≤ 1 / 2 := by dsimp [ρ]; rw [div_le_iff₀ (by linarith)]; linarith
  have h12ρ_nonneg : 0 ≤ 1 - 2 * ρ := by linarith
  have h_bound := h t htK ρ hρ_pos hρ_le
  have h_mem1 : 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h_sum_ge :
      (1 - 2 * ρ) ^ (t - 1) ≤
        ∑ i ∈ Finset.Icc 1 t, (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ α := by
    have h_single := Finset.single_le_sum
      (f := fun i : ℕ => (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ α)
      (fun i _ => div_nonneg (pow_nonneg h12ρ_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg i) α))
      h_mem1
    simpa using h_single
  have h_bern : 1 / 2 ≤ (1 - 2 * ρ) ^ (t - 1) := by
    have hb := one_add_mul_sub_le_pow (a := 1 - 2 * ρ) (by linarith) (t - 1)
    have h_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h_mul : ((t - 1 : ℕ) : ℝ) * (1 - 2 * ρ - 1) = -(1 / 2 : ℝ) := by
      rw [h_cast]; dsimp [ρ]
      have h_ne : (t : ℝ) - 1 ≠ 0 := ne_of_gt ht1_pos
      field_simp; ring
    linarith
  have h_first_nonneg : 0 ≤ ρ * (1 - 2 * ρ) ^ t :=
    mul_nonneg (le_of_lt hρ_pos) (pow_nonneg h12ρ_nonneg t)
  have h_lhs_ge : K * ρ * (1 / 2) ≤ K / (t + 2 : ℝ) ^ α := by
    have hKρ : 0 ≤ K * ρ := mul_nonneg (le_of_lt hK) (le_of_lt hρ_pos)
    have h1 := mul_le_mul_of_nonneg_left (le_trans h_bern h_sum_ge) hKρ
    linarith
  have ht_add2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have h_rpow_pos : (0 : ℝ) < ((t : ℝ) + 2) ^ α := Real.rpow_pos_of_pos ht_add2_pos α
  have h_K_cancel : ρ * (1 / 2) ≤ 1 / (t + 2 : ℝ) ^ α := by
    have h2 : K * (ρ * (1 / 2)) ≤ K * (1 / (t + 2 : ℝ) ^ α) := by
      calc
        K * (ρ * (1 / 2)) = K * ρ * (1 / 2) := by ring
        _ ≤ K / (t + 2 : ℝ) ^ α := h_lhs_ge
        _ = K * (1 / (t + 2 : ℝ) ^ α) := by ring
    exact le_of_mul_le_mul_left h2 hK
  have h_rpow_le : ((t : ℝ) + 2) ^ α ≤ 8 * ((t : ℝ) - 1) := by
    have h_ρ_val : ρ * (1 / 2) = 1 / (8 * ((t : ℝ) - 1)) := by
      dsimp [ρ]; have h_ne : (t : ℝ) - 1 ≠ 0 := ne_of_gt ht1_pos; field_simp; ring
    rw [h_ρ_val, one_div_le_one_div (by linarith) h_rpow_pos] at h_K_cancel
    exact h_K_cancel
  have h_rpow_split : ((t : ℝ) + 2) ^ α = ((t : ℝ) + 2) ^ (α - 1) * ((t : ℝ) + 2) := by
    have h_eq : α = (α - 1) + 1 := by ring
    conv_lhs => rw [h_eq, Real.rpow_add ht_add2_pos, Real.rpow_one]
  have h_sub_le_8 : ((t : ℝ) + 2) ^ (α - 1) ≤ 8 :=
    le_of_mul_le_mul_right (by linarith) ht_add2_pos
  have h_ge_9 : (9 : ℝ) ≤ ((t : ℝ) + 2) ^ (α - 1) := by
    have ht_lt : (9 : ℝ) ^ (1 / (α - 1)) ≤ (t : ℝ) + 2 := by linarith
    have h_pow := Real.rpow_le_rpow (by positivity) ht_lt (le_of_lt hα_sub)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hα_sub),
      Real.rpow_one] at h_pow
    exact h_pow
  linarith

/-! ### Proposition 2.4: $\alpha = 3/4$ and $K = 300$ satisfy the summation bound -/

private noncomputable def summationLHS (t : ℕ) (ρ : ℝ) : ℝ :=
  ρ * (1 - 2 * ρ) ^ t + 300 * ρ * ∑ i ∈ Finset.Icc 1 t,
    (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ (3 / 4 : ℝ)

private lemma summationLHS_succ (t : ℕ) (ρ : ℝ) :
    summationLHS (t + 1) ρ =
      (1 - 2 * ρ) * summationLHS t ρ + 300 * ρ / (t + 1 : ℝ) ^ (3 / 4 : ℝ) := by
  dsimp [summationLHS]
  have h_icc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h_not_mem : t + 1 ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
  rw [h_icc, Finset.sum_insert h_not_mem, Nat.sub_self, pow_zero]
  have h_sum_eq :
      ∑ i ∈ Finset.Icc 1 t, (1 - 2 * ρ) ^ (t + 1 - i) / (i : ℝ) ^ (3 / 4 : ℝ) =
        (1 - 2 * ρ) *
          ∑ i ∈ Finset.Icc 1 t, (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hi_le : i ≤ t := (Finset.mem_Icc.mp hi).2
    have h_sub : t + 1 - i = (t - i) + 1 := by omega
    rw [h_sub, pow_succ]; ring
  rw [h_sum_eq, Nat.cast_add, Nat.cast_one]; ring

private lemma rpow_one_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_three_quarters_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = x ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma inv_rpow_three_quarters_le_of_pow {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : 1 ≤ c ^ (4 : ℕ) * x ^ (3 : ℕ)) :
    1 / x ^ (3 / 4 : ℝ) ≤ c := by
  have hx_rpow : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [div_le_iff₀ hx_rpow]
  have h_pow : (1 : ℝ) ^ (4 : ℕ) ≤ (c * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [one_pow, mul_pow, rpow_three_quarters_pow_four (le_of_lt hx)]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hc (le_of_lt hx_rpow)) h_pow

private lemma le_inv_rpow_three_quarters_of_pow {x d : ℝ} (hx : 0 < x) (_hd : 0 ≤ d)
    (h : d ^ (4 : ℕ) * x ^ (3 : ℕ) ≤ 1) :
    d ≤ 1 / x ^ (3 / 4 : ℝ) := by
  have hx_rpow : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [le_div_iff₀ hx_rpow]
  have h_pow : (d * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 : ℝ) ^ (4 : ℕ) := by
    rw [one_pow, mul_pow, rpow_three_quarters_pow_four (le_of_lt hx)]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one h_pow

private lemma le_rpow_one_quarter_of_pow {x d : ℝ} (hx : 0 ≤ x)
    (h : d ^ (4 : ℕ) ≤ x) :
    d ≤ x ^ (1 / 4 : ℝ) := by
  have h_pow : d ^ (4 : ℕ) ≤ (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [rpow_one_quarter_pow_four hx]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hx _) h_pow

private lemma rpow_three_quarters_le {v : ℝ} (hv : 0 ≤ v) :
    v ^ (3 / 4 : ℝ) ≤ (3 * v + 1) / 4 := by
  have h_rhs_nonneg : 0 ≤ (3 * v + 1) / 4 := by linarith
  have h_pow : (v ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((3 * v + 1) / 4) ^ (4 : ℕ) := by
    rw [rpow_three_quarters_pow_four hv]
    have h_diff : ((3 * v + 1) / 4) ^ (4 : ℕ) - v ^ (3 : ℕ) =
        (v - 1) ^ 2 * (81 * v ^ 2 + 14 * v + 1) / 256 := by ring
    have h_nonneg : 0 ≤ (v - 1) ^ 2 * (81 * v ^ 2 + 14 * v + 1) / 256 := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) h_rhs_nonneg h_pow

private lemma sub_one_rpow_one_quarter_mul_le {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) ≤ x - 1 / 4 := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 0 ≤ x - 1 := by linarith
  have h_rhs : 0 ≤ x - 1 / 4 := by linarith
  have h_pow :
      ((x - 1) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (x - 1 / 4) ^ (4 : ℕ) := by
    rw [mul_pow, rpow_one_quarter_pow_four hx1, rpow_three_quarters_pow_four hx0]
    have h_diff : (x - 1 / 4) ^ (4 : ℕ) - (x - 1) * x ^ (3 : ℕ) =
        (32 * x ^ 2 + (8 * x - 1) ^ 2) / 256 := by ring
    have h_nonneg : 0 ≤ (32 * x ^ 2 + (8 * x - 1) ^ 2) / 256 := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) h_rhs h_pow

private lemma inv_rpow_three_quarters_le_sub {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ (3 / 4 : ℝ) ≤ 4 * (x ^ (1 / 4 : ℝ) - (x - 1) ^ (1 / 4 : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hx34 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  rw [div_le_iff₀ hx34]
  have h_mul : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by rw [← Real.rpow_add hx_pos]; norm_num
  linarith [sub_one_rpow_one_quarter_mul_le hx]

private lemma div_rpow_three_quarters_le {x : ℝ} (hx : 1 ≤ x) :
    x / (x + 1) ^ (3 / 4 : ℝ) ≤ (x - 1 / 4) / x ^ (3 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hx34 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hx1_34 : 0 < (x + 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx1_pos _
  rw [div_le_div_iff₀ hx1_34 hx34]
  have h_rhs_nonneg : 0 ≤ (x - 1 / 4) * (x + 1) ^ (3 / 4 : ℝ) :=
    mul_nonneg (by linarith) (le_of_lt hx1_34)
  have h_pow :
      (x * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((x - 1 / 4) * (x + 1) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [mul_pow, mul_pow, rpow_three_quarters_pow_four (le_of_lt hx_pos),
      rpow_three_quarters_pow_four (le_of_lt hx1_pos)]
    let y : ℝ := x - 1
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have h_diff : (x - 1 / 4) ^ (4 : ℕ) * (x + 1) ^ (3 : ℕ) - x ^ (4 : ℕ) * x ^ (3 : ℕ) =
        (512 * y ^ 6 + 3168 * y ^ 5 + 7920 * y ^ 4 + 10225 * y ^ 3 +
          7206 * y ^ 2 + 2636 * y + 392) / 256 := by dsimp [y]; ring
    have h_nonneg : 0 ≤ (512 * y ^ 6 + 3168 * y ^ 5 + 7920 * y ^ 4 + 10225 * y ^ 3 +
        7206 * y ^ 2 + 2636 * y + 392) / 256 := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) h_rhs_nonneg h_pow

private lemma rpow_one_quarter_le_add_div {m : ℝ} (hm : 0 ≤ m) :
    m ^ (1 / 4 : ℝ) ≤ (m + 24) / 19 := by
  have h_rhs : 0 ≤ (m + 24) / 19 := by positivity
  have h_pow : (m ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((m + 24) / 19) ^ (4 : ℕ) := by
    rw [rpow_one_quarter_pow_four hm]
    have h_diff : ((m + 24) / 19) ^ (4 : ℕ) - m =
        ((m - 8) ^ 2 * (m ^ 2 + 112 * m + 5184) + 751 * m) / 19 ^ (4 : ℕ) := by ring
    have h_nonneg :
        0 ≤ ((m - 8) ^ 2 * (m ^ 2 + 112 * m + 5184) + 751 * m) / 19 ^ (4 : ℕ) := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) h_rhs h_pow

private lemma summationLHS_le_of_large_rho {t : ℕ} (ht : 2 ≤ t) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hρt : 3 / 2 ≤ 2 * ρ * (t : ℝ))
    (ih : summationLHS (t - 1) ρ ≤ 300 / (t + 1 : ℝ) ^ (3 / 4 : ℝ)) :
    summationLHS t ρ ≤ 300 / (t + 2 : ℝ) ^ (3 / 4 : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have h12ρ : 0 ≤ 1 - 2 * ρ := by linarith
  have h_rec : summationLHS t ρ =
      (1 - 2 * ρ) * summationLHS (t - 1) ρ + 300 * ρ / (t : ℝ) ^ (3 / 4 : ℝ) := by
    have h_succ := summationLHS_succ (t - 1) ρ
    have h_sub : t - 1 + 1 = t := by omega
    have h_cast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast h_sub
    rw [h_sub, h_cast] at h_succ; exact h_succ
  have h_v1 : 1 / (t : ℝ) ^ (3 / 4 : ℝ) ≤
      ((4 * (t : ℝ) + 3) / (4 * (t : ℝ))) / ((t : ℝ) + 1) ^ (3 / 4 : ℝ) := by
    have hv1 := rpow_three_quarters_le (v := ((t : ℝ) + 1) / (t : ℝ)) (by positivity)
    rw [Real.div_rpow (by positivity) (by positivity)] at hv1
    have h_eq : (3 * (((t : ℝ) + 1) / (t : ℝ)) + 1) / 4 = (4 * (t : ℝ) + 3) / (4 * (t : ℝ)) := by
      have : (t : ℝ) ≠ 0 := ne_of_gt ht_pos; field_simp; ring
    rw [h_eq] at hv1
    have ht_34 : 0 < (t : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
    have ht1_34 : 0 < ((t : ℝ) + 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht1_pos _
    rw [div_le_iff₀ ht_34] at hv1
    rw [div_le_iff₀ ht_34, div_mul_eq_mul_div, le_div_iff₀ ht1_34, one_mul]; exact hv1
  have h_v2 : ((4 * (t : ℝ) + 4) / (4 * (t : ℝ) + 7)) / ((t : ℝ) + 1) ^ (3 / 4 : ℝ) ≤
      1 / ((t : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    have hv2 := rpow_three_quarters_le (v := ((t : ℝ) + 2) / ((t : ℝ) + 1)) (by positivity)
    rw [Real.div_rpow (by positivity) (by positivity)] at hv2
    have h_eq : (3 * (((t : ℝ) + 2) / ((t : ℝ) + 1)) + 1) / 4 =
        (4 * (t : ℝ) + 7) / (4 * (t : ℝ) + 4) := by
      have : (t : ℝ) + 1 ≠ 0 := ne_of_gt ht1_pos; field_simp; ring
    rw [h_eq] at hv2
    have ht1_34 : 0 < ((t : ℝ) + 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht1_pos _
    have ht2_34 : 0 < ((t : ℝ) + 2) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht2_pos _
    rw [div_le_div_iff₀ ht1_34 (by positivity)] at hv2
    rw [div_le_div_iff₀ ht1_34 ht2_34, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h_alg : (1 - 2 * ρ) + ρ * ((4 * (t : ℝ) + 3) / (4 * (t : ℝ))) ≤
      (4 * (t : ℝ) + 4) / (4 * (t : ℝ) + 7) := by
    rw [le_div_iff₀ (by positivity)]
    have h_4t : 0 < 4 * (t : ℝ) := by positivity
    rw [← mul_le_mul_iff_left₀ h_4t]
    have h_lhs_eq : ((1 - 2 * ρ) + ρ * ((4 * (t : ℝ) + 3) / (4 * (t : ℝ)))) *
        (4 * (t : ℝ) + 7) * (4 * (t : ℝ)) =
        ((1 - 2 * ρ) * (4 * (t : ℝ)) + ρ * (4 * (t : ℝ) + 3)) * (4 * (t : ℝ) + 7) := by
      have : (t : ℝ) ≠ 0 := ne_of_gt ht_pos; field_simp
    rw [h_lhs_eq]
    have h_diff : (4 * (t : ℝ) + 4) * (4 * (t : ℝ)) -
        ((1 - 2 * ρ) * (4 * (t : ℝ)) + ρ * (4 * (t : ℝ) + 3)) * (4 * (t : ℝ) + 7) =
        (2 * ρ * (t : ℝ) - 3 / 2) * (8 * (t : ℝ) + 8) + 21 * (1 / 2 - ρ) + 3 / 2 := by ring
    have h1 : 0 ≤ 2 * ρ * (t : ℝ) - 3 / 2 := by linarith
    have h3 : 0 ≤ 1 / 2 - ρ := by linarith
    have h4 : 0 ≤ (2 * ρ * (t : ℝ) - 3 / 2) * (8 * (t : ℝ) + 8) := by positivity
    linarith
  have ht1_34 : 0 < ((t : ℝ) + 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht1_pos _
  calc
    summationLHS t ρ
      = (1 - 2 * ρ) * summationLHS (t - 1) ρ + 300 * ρ * (1 / (t : ℝ) ^ (3 / 4 : ℝ)) := by
        rw [h_rec]; ring
    _ ≤ (1 - 2 * ρ) * (300 / ((t : ℝ) + 1) ^ (3 / 4 : ℝ)) +
          300 * ρ * (((4 * (t : ℝ) + 3) / (4 * (t : ℝ))) / ((t : ℝ) + 1) ^ (3 / 4 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih h12ρ)
          (mul_le_mul_of_nonneg_left h_v1 (by positivity))
    _ = 300 * (((1 - 2 * ρ) + ρ * ((4 * (t : ℝ) + 3) / (4 * (t : ℝ)))) /
          ((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := by ring
    _ ≤ 300 * (((4 * (t : ℝ) + 4) / (4 * (t : ℝ) + 7)) / ((t : ℝ) + 1) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_alg (le_of_lt ht1_34))
          (by norm_num)
    _ ≤ 300 * (1 / ((t : ℝ) + 2) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h_v2 (by norm_num)
    _ = 300 / (t + 2 : ℝ) ^ (3 / 4 : ℝ) := by ring

private lemma one_sub_pow_le_quadratic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    (1 - u) ^ k ≤ 1 - (k : ℝ) * u + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    calc
      (1 - u) ^ k * (1 - u)
        ≤ (1 - (k : ℝ) * u + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 2) * (1 - u) :=
          mul_le_mul_of_nonneg_right ih h1u
      _ = 1 - ((k : ℝ) + 1) * u + (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2) * u ^ 2 -
            ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3 := by ring
      _ ≤ 1 - ((k : ℝ) + 1) * u + (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2) * u ^ 2 := by
          have hk_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
            rcases k with _ | k
            · simp
            · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
          have hu3 : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3 := by positivity
          linarith

private lemma summationLHS_two_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    summationLHS 2 ρ ≤ 300 / (2 + 2 : ℝ) ^ (3 / 4 : ℝ) := by
  dsimp [summationLHS]
  have h_icc : Finset.Icc 1 2 = {1, 2} := by rfl
  rw [h_icc, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h2 : 1 / (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 / 5 :=
    inv_rpow_three_quarters_le_of_pow (by norm_num) (by norm_num) (by norm_num)
  have h4 : (7 / 20 : ℝ) ≤ 1 / (4 : ℝ) ^ (3 / 4 : ℝ) :=
    le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
  have h_eq4 : ((2 : ℝ) + 2) ^ (3 / 4 : ℝ) = (4 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
  rw [h_eq4, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, div_one]
  have h12ρ : 0 ≤ 1 - 2 * ρ := by linarith
  have h12ρ_le : (1 - 2 * ρ) ^ 2 ≤ 1 := by nlinarith
  have h_quad : 300 * ρ * (1 - 2 * ρ + 3 / 5) ≤ 96 := by
    have : 96 - 300 * ρ * (1 - 2 * ρ + 3 / 5) = 600 * (ρ - 2 / 5) ^ 2 := by ring
    nlinarith [sq_nonneg (ρ - 2 / 5)]
  have h_rhs : (105 : ℝ) ≤ 300 * (1 / (4 : ℝ) ^ (3 / 4 : ℝ)) := by linarith
  rw [← mul_one_div (300 : ℝ)]; nlinarith

private lemma cubic_le_of_bernstein (S0 S1 S2 rhs : ℝ) {u umax gap Q0 Qmid Qmax : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ umax) (humax : 0 < umax)
    (hgap : 0 ≤ gap) (hQ0 : 0 ≤ Q0) (hQmid : 0 ≤ Qmid) (hQmax : 0 ≤ Qmax)
    (h_id : rhs - (u / 2 + 150 * u * (S0 - S1 * u + S2 * u ^ 2)) =
      gap + (umax - u) / umax ^ 2 *
        (Q0 * (umax - u) ^ 2 + Qmid * u * (umax - u) + Qmax * u ^ 2)) :
    u / 2 + 150 * u * (S0 - S1 * u + S2 * u ^ 2) ≤ rhs := by
  have hz : 0 ≤ umax - u := sub_nonneg.mpr hu1
  have h_rhs_nonneg : 0 ≤ gap + (umax - u) / umax ^ 2 *
      (Q0 * (umax - u) ^ 2 + Qmid * u * (umax - u) + Qmax * u ^ 2) := by positivity
  linarith

private noncomputable def smallInvBound : ℕ → ℝ
  | 1 => 1 | 2 => 3 / 5 | 3 => 9 / 20 | 4 => 9 / 25
  | 5 => 3 / 10 | 6 => 4 / 15 | 7 => 6 / 25 | 8 => 9 / 40 | _ => 1

private lemma inv_rpow_le_smallInvBound {i : ℕ} (hi1 : 1 ≤ i) (hi8 : i ≤ 8) :
    1 / (i : ℝ) ^ (3 / 4 : ℝ) ≤ smallInvBound i := by
  interval_cases i <;>
    exact inv_rpow_three_quarters_le_of_pow (by norm_num) (by norm_num [smallInvBound])
      (by norm_num [smallInvBound])

private lemma summationLHS_le_cubic_of_le_eight {t : ℕ} (ht8 : t ≤ 8) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    summationLHS t ρ ≤
      (2 * ρ) / 2 + 150 * (2 * ρ) *
        ∑ i ∈ Finset.Icc 1 t,
          (1 - ((t - i : ℕ) : ℝ) * (2 * ρ) +
            (((t - i : ℕ) : ℝ) * (((t - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) *
            smallInvBound i := by
  dsimp [summationLHS]
  have hu0 : 0 ≤ 2 * ρ := by linarith
  have hu1 : 2 * ρ ≤ 1 := by linarith
  have h1u : 0 ≤ 1 - 2 * ρ := by linarith
  have h_first : ρ * (1 - 2 * ρ) ^ t ≤ (2 * ρ) / 2 := by
    have h_pow : (1 - 2 * ρ) ^ t ≤ 1 := pow_le_one₀ h1u (by linarith)
    nlinarith
  have h_sum :
      ∑ i ∈ Finset.Icc 1 t, (1 - 2 * ρ) ^ (t - i) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 t,
          (1 - ((t - i : ℕ) : ℝ) * (2 * ρ) +
            (((t - i : ℕ) : ℝ) * (((t - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) *
            smallInvBound i := by
    apply Finset.sum_le_sum; intro i hi
    have h_q := one_sub_pow_le_quadratic hu0 hu1 (t - i)
    have h_c := inv_rpow_le_smallInvBound (Finset.mem_Icc.mp hi).1
      (le_trans (Finset.mem_Icc.mp hi).2 ht8)
    rw [div_eq_mul_one_div]
    exact mul_le_mul h_q h_c (by positivity) (le_trans (pow_nonneg h1u _) h_q)
  have h_mul := mul_le_mul_of_nonneg_left h_sum (by positivity : (0 : ℝ) ≤ 300 * ρ)
  linarith

private lemma summationLHS_small_le {t : ℕ} (ht2 : 2 ≤ t) (ht8 : t ≤ 8) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hρt : 2 * ρ * (t : ℝ) ≤ 3 / 2) :
    summationLHS t ρ ≤ 300 / (t + 2 : ℝ) ^ (3 / 4 : ℝ) := by
  have hu0 : 0 ≤ 2 * ρ := by linarith
  have h_cub := summationLHS_le_cubic_of_le_eight ht8 hρ0 hρ1
  interval_cases t
  · exact summationLHS_two_le hρ0 hρ1
  · have hu_max : 2 * ρ ≤ 1 / 2 := by norm_num at hρt; linarith
    have h5 : (29 / 100 : ℝ) ≤ 1 / (5 : ℝ) ^ (3 / 4 : ℝ) :=
      le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_eq : (((3 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) = (5 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_sum_val : ∑ i ∈ Finset.Icc 1 3, (1 - ((3 - i : ℕ) : ℝ) * (2 * ρ) +
        (((3 - i : ℕ) : ℝ) * (((3 - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) * smallInvBound i =
        (41 / 20 : ℝ) - (13 / 5 : ℝ) * (2 * ρ) + 1 * (2 * ρ) ^ 2 := by
      norm_num [Finset.sum_Icc_succ_top, smallInvBound]; ring
    rw [h_sum_val] at h_cub; rw [h_eq, ← mul_one_div (300 : ℝ)]
    have h_bern := cubic_le_of_bernstein (41 / 20) (13 / 5) 1 87 hu0 hu_max (by norm_num)
      (gap := 47 / 4) (Q0 := 301 / 2) (Qmid := 287 / 2) (Qmax := 61 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    linarith
  · have hu_max : 2 * ρ ≤ 3 / 8 := by norm_num at hρt; linarith
    have h6 : (13 / 50 : ℝ) ≤ 1 / (6 : ℝ) ^ (3 / 4 : ℝ) :=
      le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_eq : (((4 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) = (6 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_sum_val : ∑ i ∈ Finset.Icc 1 4, (1 - ((4 - i : ℕ) : ℝ) * (2 * ρ) +
        (((4 - i : ℕ) : ℝ) * (((4 - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) * smallInvBound i =
        (241 / 100 : ℝ) - (93 / 20 : ℝ) * (2 * ρ) + (18 / 5 : ℝ) * (2 * ρ) ^ 2 := by
      norm_num [Finset.sum_Icc_succ_top, smallInvBound]; ring
    rw [h_sum_val] at h_cub; rw [h_eq, ← mul_one_div (300 : ℝ)]
    have h_bern := cubic_le_of_bernstein (241 / 100) (93 / 20) (18 / 5) 78 hu0 hu_max (by norm_num)
      (gap := 759 / 64) (Q0 := 1411 / 8) (Qmid := 1337 / 8) (Qmax := 1067 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    linarith
  · have hu_max : 2 * ρ ≤ 3 / 10 := by norm_num at hρt; linarith
    have h7 : (23 / 100 : ℝ) ≤ 1 / (7 : ℝ) ^ (3 / 4 : ℝ) :=
      le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_eq : (((5 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) = (7 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_sum_val : ∑ i ∈ Finset.Icc 1 5, (1 - ((5 - i : ℕ) : ℝ) * (2 * ρ) +
        (((5 - i : ℕ) : ℝ) * (((5 - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) * smallInvBound i =
        (271 / 100 : ℝ) - (353 / 50 : ℝ) * (2 * ρ) + (33 / 4 : ℝ) * (2 * ρ) ^ 2 := by
      norm_num [Finset.sum_Icc_succ_top, smallInvBound]; ring
    rw [h_sum_val] at h_cub; rw [h_eq, ← mul_one_div (300 : ℝ)]
    have h_bern := cubic_le_of_bernstein (271 / 100) (353 / 50) (33 / 4) 69 hu0 hu_max (by norm_num)
      (gap := 3519 / 400) (Q0 := 8027 / 40) (Qmid := 7801 / 40) (Qmax := 4229 / 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    linarith
  · have hu_max : 2 * ρ ≤ 1 / 4 := by norm_num at hρt; linarith
    have h8 : (21 / 100 : ℝ) ≤ 1 / (8 : ℝ) ^ (3 / 4 : ℝ) :=
      le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_eq : (((6 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) = (8 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_sum_val : ∑ i ∈ Finset.Icc 1 6, (1 - ((6 - i : ℕ) : ℝ) * (2 * ρ) +
        (((6 - i : ℕ) : ℝ) * (((6 - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) * smallInvBound i =
        (893 / 300 : ℝ) - (977 / 100 : ℝ) * (2 * ρ) + (1531 / 100 : ℝ) * (2 * ρ) ^ 2 := by
      norm_num [Finset.sum_Icc_succ_top, smallInvBound]; ring
    rw [h_sum_val] at h_cub; rw [h_eq, ← mul_one_div (300 : ℝ)]
    have h_bern :=
      cubic_le_of_bernstein (893 / 300) (977 / 100) (1531 / 100) 63 hu0 hu_max (by norm_num)
        (gap := 891 / 128) (Q0 := 7173 / 32) (Qmid := 7215 / 32) (Qmax := 4635 / 32)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    linarith
  · have hu_max : 2 * ρ ≤ 3 / 14 := by norm_num at hρt; linarith
    have h9 : (19 / 100 : ℝ) ≤ 1 / (9 : ℝ) ^ (3 / 4 : ℝ) :=
      le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_eq : (((7 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) = (9 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_sum_val : ∑ i ∈ Finset.Icc 1 7, (1 - ((7 - i : ℕ) : ℝ) * (2 * ρ) +
        (((7 - i : ℕ) : ℝ) * (((7 - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) * smallInvBound i =
        (965 / 300 : ℝ) - (1912 / 150 : ℝ) * (2 * ρ) + (627 / 25 : ℝ) * (2 * ρ) ^ 2 := by
      norm_num [Finset.sum_Icc_succ_top, smallInvBound]; ring
    rw [h_sum_val] at h_cub; rw [h_eq, ← mul_one_div (300 : ℝ)]
    have h_bern :=
      cubic_le_of_bernstein (965 / 300) (1912 / 150) (627 / 25) 57 hu0 hu_max (by norm_num)
        (gap := 5871 / 1372) (Q0 := 24111 / 98) (Qmid := 24999 / 98) (Qmax := 17817 / 98)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    linarith
  · have hu_max : 2 * ρ ≤ 3 / 16 := by norm_num at hρt; linarith
    have h10 : (7 / 40 : ℝ) ≤ 1 / (10 : ℝ) ^ (3 / 4 : ℝ) :=
      le_inv_rpow_three_quarters_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_eq : (((8 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h_sum_val : ∑ i ∈ Finset.Icc 1 8, (1 - ((8 - i : ℕ) : ℝ) * (2 * ρ) +
        (((8 - i : ℕ) : ℝ) * (((8 - i : ℕ) : ℝ) - 1) / 2) * (2 * ρ) ^ 2) * smallInvBound i =
        (413 / 120 : ℝ) - (4789 / 300 : ℝ) * (2 * ρ) + (2837 / 75 : ℝ) * (2 * ρ) ^ 2 := by
      norm_num [Finset.sum_Icc_succ_top, smallInvBound]; ring
    rw [h_sum_val] at h_cub; rw [h_eq, ← mul_one_div (300 : ℝ)]
    have h_bern :=
      cubic_le_of_bernstein (413 / 120) (4789 / 300) (2837 / 75) (105 / 2) hu0 hu_max
        (by norm_num) (gap := 4893 / 2048) (Q0 := 34209 / 128) (Qmid := 36483 / 128)
        (Qmax := 27807 / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    linarith

private lemma sum_inv_rpow_from_five_le (m : ℕ) (hm : 4 ≤ m) :
    ∑ i ∈ Finset.Icc 5 m, 1 / (i : ℝ) ^ (3 / 4 : ℝ) ≤
      4 * ((m : ℝ) ^ (1 / 4 : ℝ) - (4 : ℝ) ^ (1 / 4 : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : Finset.Icc 5 4 = ∅ := by rfl
    rw [this, Finset.sum_empty]; norm_num
  | succ m hm ih =>
    have h_icc : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_not_mem : m + 1 ∉ Finset.Icc 5 m := by simp only [Finset.mem_Icc]; omega
    rw [h_icc, Finset.sum_insert h_not_mem]
    have h_term := inv_rpow_three_quarters_le_sub (x := ((m + 1 : ℕ) : ℝ))
      (by exact_mod_cast (by omega : 1 ≤ m + 1))
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h_term
    rw [Nat.cast_add, Nat.cast_one]; linarith

private lemma sum_inv_rpow_three_quarters_le (m : ℕ) (hm : 8 ≤ m) :
    1 / 2 + 150 * ∑ i ∈ Finset.Icc 1 (m + 1), 1 / (i : ℝ) ^ (3 / 4 : ℝ) ≤
      150 * (m : ℝ) ^ (1 / 4 : ℝ) * ((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) := by
  have h_split1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h_not1 : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  have h_split2 : Finset.Icc 1 m = Finset.Icc (1 : ℕ) 4 ∪ Finset.Icc 5 m := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have h_disj : Disjoint (Finset.Icc (1 : ℕ) 4) (Finset.Icc 5 m) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
  rw [h_split1, Finset.sum_insert h_not1, h_split2, Finset.sum_union h_disj]
  have h_first4 : ∑ x ∈ Finset.Icc (1 : ℕ) 4, 1 / (x : ℝ) ^ (3 / 4 : ℝ) ≤ 241 / 100 := by
    have h2 : 1 / (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 / 5 :=
      inv_rpow_three_quarters_le_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h3 : 1 / (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 9 / 20 :=
      inv_rpow_three_quarters_le_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h4 : 1 / (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 9 / 25 :=
      inv_rpow_three_quarters_le_of_pow (by norm_num) (by norm_num) (by norm_num)
    have h_exp : ∑ x ∈ Finset.Icc (1 : ℕ) 4, 1 / (x : ℝ) ^ (3 / 4 : ℝ) =
        1 + 1 / (2 : ℝ) ^ (3 / 4 : ℝ) + 1 / (3 : ℝ) ^ (3 / 4 : ℝ) +
          1 / (4 : ℝ) ^ (3 / 4 : ℝ) := by
      norm_num [Finset.sum_Icc_succ_top]
    linarith
  have h_tail := sum_inv_rpow_from_five_le m (by omega)
  have h4_14 : (113 / 80 : ℝ) ≤ (4 : ℝ) ^ (1 / 4 : ℝ) :=
    le_rpow_one_quarter_of_pow (by norm_num) (by norm_num)
  have h_last : 1 / ((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 9 / 40 := by
    have h8_le : (8 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ m + 1)
    have h_rpow_le : (8 : ℝ) ^ (3 / 4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h8_le (by norm_num)
    have h_div : 1 / ((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / (8 : ℝ) ^ (3 / 4 : ℝ) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) h_rpow_le
    have h8_ub : 1 / (8 : ℝ) ^ (3 / 4 : ℝ) ≤ 9 / 40 :=
      inv_rpow_three_quarters_le_of_pow (by norm_num) (by norm_num) (by norm_num)
    exact le_trans h_div h8_ub
  have h_sum_le :
      1 / 2 + 150 * (1 / ((m + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) +
        (∑ x ∈ Finset.Icc (1 : ℕ) 4, 1 / (x : ℝ) ^ (3 / 4 : ℝ) +
          ∑ x ∈ Finset.Icc 5 m, 1 / (x : ℝ) ^ (3 / 4 : ℝ))) ≤
        150 * (4 * (m : ℝ) ^ (1 / 4 : ℝ) - 3) := by linarith
  have hm_14 := rpow_one_quarter_le_add_div (m := (m : ℝ)) (Nat.cast_nonneg m)
  have hm24_pos : (0 : ℝ) < (m : ℝ) + 24 := by positivity
  have h_3_ge : (m : ℝ) ^ (1 / 4 : ℝ) * (57 / ((m : ℝ) + 24)) ≤ 3 := by
    rw [mul_div_assoc', div_le_iff₀ hm24_pos]; linarith
  have h_alg :
      4 * (m : ℝ) ^ (1 / 4 : ℝ) - 3 ≤
        (m : ℝ) ^ (1 / 4 : ℝ) * ((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) := by
    have h_id :
        (m : ℝ) ^ (1 / 4 : ℝ) * ((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) =
          4 * (m : ℝ) ^ (1 / 4 : ℝ) - (m : ℝ) ^ (1 / 4 : ℝ) * (57 / ((m : ℝ) + 24)) := by
      have : (m : ℝ) + 24 ≠ 0 := ne_of_gt hm24_pos
      field_simp; ring
    linarith
  linarith

private lemma cast_mul_choose_pred (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (k : ℝ) * ((k - 1).choose r : ℝ) = ((k : ℝ) - (r : ℝ)) * (k.choose r : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  have h_pascal_r :
      ((m + 1).choose (s + 1) : ℝ) = (m.choose s : ℝ) + (m.choose (s + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ m s
  have h_absorb_r :
      ((m + 1 : ℕ) : ℝ) * (m.choose s : ℝ) =
        ((m + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m s
  push_cast at h_absorb_r ⊢
  nlinarith

private lemma choose_div_rpow_le (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    (k.choose r : ℝ) / (k + 1 : ℝ) ^ (3 / 4 : ℝ) ≤
      (4 / (4 * (r : ℝ) + 1)) *
        ((k.choose r : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) -
          ((k - 1).choose r : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  by_cases hkr : k < r
  · have h1 : k.choose r = 0 := Nat.choose_eq_zero_of_lt hkr
    have h2 : (k - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  · push Not at hkr
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hkr_real : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk34_pos : (0 : ℝ) < (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have h_cast_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    rw [h_cast_sub]
    have h_mul14_34 : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h_pred := cast_mul_choose_pred r k hr hk
    have h_sub14 := sub_one_rpow_one_quarter_mul_le hk_real
    have h_div34 := div_rpow_three_quarters_le hk_real
    have h_step1 :
        (k.choose r : ℝ) * (((4 * (r : ℝ) + 1) / 4) * ((k : ℝ) - 1 / 4)) ≤
          (k : ℝ) *
            ((k.choose r : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) -
              ((k - 1).choose r : ℝ) * ((k : ℝ) - 1) ^ (1 / 4 : ℝ)) *
            (k : ℝ) ^ (3 / 4 : ℝ) := by
      have h_id :
          (k : ℝ) * ((k.choose r : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) -
              ((k - 1).choose r : ℝ) * ((k : ℝ) - 1) ^ (1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) =
            (k.choose r : ℝ) * ((k : ℝ) * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ))) -
              ((k : ℝ) * ((k - 1).choose r : ℝ)) *
                (((k : ℝ) - 1) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ)) := by ring
      rw [h_id, h_mul14_34, h_pred]
      have h_choose_nonneg : (0 : ℝ) ≤ (k.choose r : ℝ) := Nat.cast_nonneg _
      have h_kr_nonneg : (0 : ℝ) ≤ (k : ℝ) - (r : ℝ) := sub_nonneg.mpr hkr_real
      have h_prod_le :
          ((k : ℝ) - (r : ℝ)) * (k.choose r : ℝ) *
              (((k : ℝ) - 1) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ)) ≤
            ((k : ℝ) - (r : ℝ)) * (k.choose r : ℝ) * ((k : ℝ) - 1 / 4) :=
        mul_le_mul_of_nonneg_left h_sub14 (mul_nonneg h_kr_nonneg h_choose_nonneg)
      have h_rem :
          (k.choose r : ℝ) * ((k : ℝ) * (k : ℝ)) -
              ((k : ℝ) - (r : ℝ)) * (k.choose r : ℝ) * ((k : ℝ) - 1 / 4) =
            (k.choose r : ℝ) * (((4 * (r : ℝ) + 1) / 4) * ((k : ℝ) - 1 / 4)) +
              (k.choose r : ℝ) / 16 := by ring
      have h_rem_nonneg : 0 ≤ (k.choose r : ℝ) / 16 := by positivity
      linarith
    have h_step2 :
        (k : ℝ) * ((4 * (r : ℝ) + 1) / 4) *
            ((k.choose r : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) ≤
          (k.choose r : ℝ) * (((4 * (r : ℝ) + 1) / 4) * ((k : ℝ) - 1 / 4)) := by
      have hk1_34 : 0 < ((k : ℝ) + 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      rw [div_le_div_iff₀ hk1_34 hk34_pos] at h_div34
      have h_c : (0 : ℝ) ≤ (k.choose r : ℝ) * ((4 * (r : ℝ) + 1) / 4) := by positivity
      have h_div := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_div34 h_c)
        (le_of_lt hk1_34)
      have h_eq1 :
          (k.choose r : ℝ) * ((4 * (r : ℝ) + 1) / 4) *
              ((k : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ)) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) =
            (k : ℝ) * ((4 * (r : ℝ) + 1) / 4) *
              ((k.choose r : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) := by ring
      have h_eq2 :
          (k.choose r : ℝ) * ((4 * (r : ℝ) + 1) / 4) *
              (((k : ℝ) - 1 / 4) * ((k : ℝ) + 1) ^ (3 / 4 : ℝ)) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) =
            (k.choose r : ℝ) * (((4 * (r : ℝ) + 1) / 4) * ((k : ℝ) - 1 / 4)) := by
        have : ((k : ℝ) + 1) ^ (3 / 4 : ℝ) ≠ 0 := ne_of_gt hk1_34
        field_simp
      rw [h_eq1, h_eq2] at h_div
      exact h_div
    have h_comb' := le_of_mul_le_mul_right (le_trans h_step2 h_step1) hk34_pos
    have h_comb'' :
        (k : ℝ) * ((k.choose r : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤
          (k : ℝ) * ((4 / (4 * (r : ℝ) + 1)) *
            ((k.choose r : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) -
              ((k - 1).choose r : ℝ) * ((k : ℝ) - 1) ^ (1 / 4 : ℝ))) := by
      have h_4r1 : 0 < (4 * (r : ℝ) + 1) / 4 := by positivity
      have h_4r1_ne : 4 * (r : ℝ) + 1 ≠ 0 := by positivity
      rw [← mul_le_mul_iff_left₀ h_4r1]
      calc
        (k : ℝ) * ((k.choose r : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ)) * ((4 * (r : ℝ) + 1) / 4)
          = (k : ℝ) * ((4 * (r : ℝ) + 1) / 4) *
              ((k.choose r : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ)) := by ring
        _ ≤ (k : ℝ) * ((k.choose r : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) -
              ((k - 1).choose r : ℝ) * ((k : ℝ) - 1) ^ (1 / 4 : ℝ)) := h_comb'
        _ = (k : ℝ) * ((4 / (4 * (r : ℝ) + 1)) *
              ((k.choose r : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) -
                ((k - 1).choose r : ℝ) * ((k : ℝ) - 1) ^ (1 / 4 : ℝ))) *
              ((4 * (r : ℝ) + 1) / 4) := by field_simp
    exact le_of_mul_le_mul_left h_comb'' hk_pos

private lemma sum_choose_div_rpow_le (r : ℕ) (hr : 1 ≤ r) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose r : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
      (4 / (4 * (r : ℝ) + 1)) * (m.choose r : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
  induction m with
  | zero =>
    have h_icc : Finset.Icc 1 (0 + 1) = {1} := by rfl
    rw [h_icc, Finset.sum_singleton, Nat.sub_self]
    have h0 : (0 : ℕ).choose r = 0 := Nat.choose_eq_zero_of_lt hr
    simp [h0]
  | succ m ih =>
    have h_icc : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_not_mem : m + 1 + 1 ∉ Finset.Icc 1 (m + 1) := by simp only [Finset.mem_Icc]; omega
    rw [h_icc, Finset.sum_insert h_not_mem, Nat.add_sub_cancel]
    have h_step := choose_div_rpow_le r hr (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h_step
    push_cast at h_step ⊢
    linarith

private lemma choose_four_mul_choose_le {k m j : ℕ} (hkm : k ≤ m) (hj : 4 ≤ j) :
    m.choose 4 * k.choose j ≤ k.choose 4 * m.choose j := by
  induction j, hj using Nat.le_induction with
  | base => rw [Nat.mul_comm]
  | succ j _ ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      m.choose 4 * k.choose (j + 1) * (j + 1)
        = m.choose 4 * (k.choose (j + 1) * (j + 1)) := by ring
      _ = m.choose 4 * (k.choose j * (k - j)) := by rw [Nat.choose_succ_right_eq]
      _ = (m.choose 4 * k.choose j) * (k - j) := by ring
      _ ≤ (k.choose 4 * m.choose j) * (m - j) :=
          Nat.mul_le_mul ih (Nat.sub_le_sub_right hkm j)
      _ = k.choose 4 * (m.choose j * (m - j)) := by ring
      _ = k.choose 4 * (m.choose (j + 1) * (j + 1)) := by rw [← Nat.choose_succ_right_eq]
      _ = k.choose 4 * m.choose (j + 1) * (j + 1) := by ring

private lemma one_add_pow_sub_degree_three (u : ℝ) (n : ℕ) :
    (1 + u) ^ n -
      (1 + (n.choose 1 : ℝ) * u + (n.choose 2 : ℝ) * u ^ 2 + (n.choose 3 : ℝ) * u ^ 3) =
      ∑ j ∈ Finset.Ico 4 (n + 1), (n.choose j : ℝ) * u ^ j := by
  have h_binom : (1 + u) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * u ^ j := by
    rw [add_comm 1 u, add_pow]
    apply Finset.sum_congr rfl; intro j _; rw [one_pow, mul_one, mul_comm (u ^ j)]
  rw [h_binom]
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose]
  · push Not at hn
    have h_split := (Finset.sum_range_add_sum_Ico (fun j => (n.choose j : ℝ) * u ^ j)
      (by omega : 4 ≤ n + 1)).symm
    rw [h_split]
    have h_r4 : ∑ j ∈ Finset.range 4, (n.choose j : ℝ) * u ^ j =
        1 + (n.choose 1 : ℝ) * u + (n.choose 2 : ℝ) * u ^ 2 + (n.choose 3 : ℝ) * u ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, zero_add, pow_one]
    rw [h_r4]; ring

private lemma one_add_pow_le_degree_four {u : ℝ} (hu : 0 ≤ u) {k m : ℕ}
    (hkm : k ≤ m) (hm : 4 ≤ m) :
    (1 + u) ^ k ≤
      1 + (k.choose 1 : ℝ) * u + (k.choose 2 : ℝ) * u ^ 2 + (k.choose 3 : ℝ) * u ^ 3 +
        ((k.choose 4 : ℝ) / (m.choose 4 : ℝ)) *
          ((1 + u) ^ m -
            (1 + (m.choose 1 : ℝ) * u + (m.choose 2 : ℝ) * u ^ 2 +
              (m.choose 3 : ℝ) * u ^ 3)) := by
  have hm4_pos : (0 : ℝ) < (m.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have h_chain :
      (m.choose 4 : ℝ) *
          ((1 + u) ^ k -
            (1 + (k.choose 1 : ℝ) * u + (k.choose 2 : ℝ) * u ^ 2 + (k.choose 3 : ℝ) * u ^ 3)) ≤
        (k.choose 4 : ℝ) *
          ((1 + u) ^ m -
            (1 + (m.choose 1 : ℝ) * u + (m.choose 2 : ℝ) * u ^ 2 + (m.choose 3 : ℝ) * u ^ 3)) := by
    rw [one_add_pow_sub_degree_three u k, one_add_pow_sub_degree_three u m,
      Finset.mul_sum, Finset.mul_sum]
    calc
      ∑ j ∈ Finset.Ico 4 (k + 1), (m.choose 4 : ℝ) * ((k.choose j : ℝ) * u ^ j)
        ≤ ∑ j ∈ Finset.Ico 4 (k + 1), (k.choose 4 : ℝ) * ((m.choose j : ℝ) * u ^ j) := by
          apply Finset.sum_le_sum; intro j hj
          have hj4 : 4 ≤ j := (Finset.mem_Ico.mp hj).1
          have h_ch :
              (m.choose 4 : ℝ) * (k.choose j : ℝ) ≤
                (k.choose 4 : ℝ) * (m.choose j : ℝ) := by
            exact_mod_cast choose_four_mul_choose_le hkm hj4
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h_ch (pow_nonneg hu j)
      _ ≤ ∑ j ∈ Finset.Ico 4 (m + 1), (k.choose 4 : ℝ) * ((m.choose j : ℝ) * u ^ j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.Ico_subset_Ico_right (by omega)
          · intro j _ _; positivity
  have h_div := (le_div_iff₀' hm4_pos).mpr h_chain
  rw [mul_div_right_comm] at h_div; linarith

private lemma degree_five_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) {m : ℕ} (hm : 5 ≤ m) :
    1 + (m.choose 1 : ℝ) * u + (m.choose 2 : ℝ) * u ^ 2 + (m.choose 3 : ℝ) * u ^ 3 +
      (m.choose 4 : ℝ) * u ^ 4 + (m.choose 5 : ℝ) * u ^ 5 ≤ (1 + u) ^ m := by
  have h_eq := one_add_pow_sub_degree_three u m
  have h_sub : ({4, 5} : Finset ℕ) ⊆ Finset.Ico 4 (m + 1) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_Ico]; omega
  have h_le := Finset.sum_le_sum_of_subset_of_nonneg h_sub
    (f := fun j => (m.choose j : ℝ) * u ^ j) (fun j _ _ => by positivity)
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h_le
  linarith

private lemma cast_choose_succ_right {m k : ℕ} (hkm : k ≤ m) :
    (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (m.choose k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
  have h := Nat.choose_succ_right_eq m k
  have hr : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkm] at hr
  exact hr

private lemma choose_mul_pow_bounds {m : ℕ} (hm : 8 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    (m.choose 1 : ℝ) * u = (m : ℝ) * u ∧
      (m.choose 2 : ℝ) * u ^ 2 = (((m : ℝ) - 1) / (2 * (m : ℝ))) * ((m : ℝ) * u) ^ 2 ∧
      (((m : ℝ) - 3) / (6 * (m : ℝ))) * ((m : ℝ) * u) ^ 3 ≤ (m.choose 3 : ℝ) * u ^ 3 ∧
      (((m : ℝ) - 6) / (24 * (m : ℝ))) * ((m : ℝ) * u) ^ 4 ≤ (m.choose 4 : ℝ) * u ^ 4 ∧
      (((m : ℝ) - 10) / (120 * (m : ℝ))) * ((m : ℝ) * u) ^ 5 ≤ (m.choose 5 : ℝ) * u ^ 5 := by
  have hm_real : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h1 : (m.choose 1 : ℝ) = (m : ℝ) := by simp
  have h2 : (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
    have := cast_choose_succ_right (m := m) (k := 1) (by omega)
    rw [h1] at this; norm_num at this; linarith
  have h3 : (m.choose 3 : ℝ) * 6 = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    have := cast_choose_succ_right (m := m) (k := 2) (by omega)
    norm_num at this; nlinarith
  have h4 : (m.choose 4 : ℝ) * 24 =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
    have := cast_choose_succ_right (m := m) (k := 3) (by omega)
    norm_num at this; nlinarith
  have h5 : (m.choose 5 : ℝ) * 120 =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4) := by
    have := cast_choose_succ_right (m := m) (k := 4) (by omega)
    norm_num at this; nlinarith
  refine ⟨by rw [h1], ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    calc
      (m.choose 2 : ℝ) * u ^ 2 * (2 * (m : ℝ)) = ((m.choose 2 : ℝ) * 2) * (m : ℝ) * u ^ 2 := by ring
      _ = ((m : ℝ) * ((m : ℝ) - 1)) * (m : ℝ) * u ^ 2 := by rw [h2]
      _ = ((m : ℝ) - 1) * ((m : ℝ) * u) ^ 2 := by ring
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h_diff :
        (m.choose 3 : ℝ) * u ^ 3 * (6 * (m : ℝ)) - ((m : ℝ) - 3) * ((m : ℝ) * u) ^ 3 =
          2 * (m : ℝ) ^ 2 * u ^ 3 := by
      calc
        (m.choose 3 : ℝ) * u ^ 3 * (6 * (m : ℝ)) - ((m : ℝ) - 3) * ((m : ℝ) * u) ^ 3
          = ((m.choose 3 : ℝ) * 6) * (m : ℝ) * u ^ 3 -
              ((m : ℝ) - 3) * ((m : ℝ) * u) ^ 3 := by ring
        _ = ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) * (m : ℝ) * u ^ 3 -
              ((m : ℝ) - 3) * ((m : ℝ) * u) ^ 3 := by rw [h3]
        _ = 2 * (m : ℝ) ^ 2 * u ^ 3 := by ring
    have : 0 ≤ 2 * (m : ℝ) ^ 2 * u ^ 3 := by positivity
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h_diff :
        (m.choose 4 : ℝ) * u ^ 4 * (24 * (m : ℝ)) - ((m : ℝ) - 6) * ((m : ℝ) * u) ^ 4 =
          (11 * (m : ℝ) - 6) * (m : ℝ) ^ 2 * u ^ 4 := by
      calc
        (m.choose 4 : ℝ) * u ^ 4 * (24 * (m : ℝ)) - ((m : ℝ) - 6) * ((m : ℝ) * u) ^ 4
          = ((m.choose 4 : ℝ) * 24) * (m : ℝ) * u ^ 4 -
              ((m : ℝ) - 6) * ((m : ℝ) * u) ^ 4 := by ring
        _ = ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) * (m : ℝ) * u ^ 4 -
              ((m : ℝ) - 6) * ((m : ℝ) * u) ^ 4 := by rw [h4]
        _ = (11 * (m : ℝ) - 6) * (m : ℝ) ^ 2 * u ^ 4 := by ring
    have h11 : 0 ≤ 11 * (m : ℝ) - 6 := by linarith
    have : 0 ≤ (11 * (m : ℝ) - 6) * (m : ℝ) ^ 2 * u ^ 4 := by positivity
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h_diff :
        (m.choose 5 : ℝ) * u ^ 5 * (120 * (m : ℝ)) - ((m : ℝ) - 10) * ((m : ℝ) * u) ^ 5 =
          (35 * ((m : ℝ) - 1) ^ 2 + 20 * ((m : ℝ) - 1) + 9) * (m : ℝ) ^ 2 * u ^ 5 := by
      calc
        (m.choose 5 : ℝ) * u ^ 5 * (120 * (m : ℝ)) - ((m : ℝ) - 10) * ((m : ℝ) * u) ^ 5
          = ((m.choose 5 : ℝ) * 120) * (m : ℝ) * u ^ 5 -
              ((m : ℝ) - 10) * ((m : ℝ) * u) ^ 5 := by ring
        _ = ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4)) *
              (m : ℝ) * u ^ 5 - ((m : ℝ) - 10) * ((m : ℝ) * u) ^ 5 := by rw [h5]
        _ = (35 * ((m : ℝ) - 1) ^ 2 + 20 * ((m : ℝ) - 1) + 9) * (m : ℝ) ^ 2 * u ^ 5 := by ring
    have h_m1 : 0 ≤ (m : ℝ) - 1 := by linarith
    have : 0 ≤ (35 * ((m : ℝ) - 1) ^ 2 + 20 * ((m : ℝ) - 1) + 9) * (m : ℝ) ^ 2 * u ^ 5 := by
      positivity
    linarith

private lemma case_two_polynomial_ineq {m c : ℝ} (hm : 8 ≤ m) (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2) :
    0 ≤ (1 - ((4 * m + 9) / (8 * m)) * c * ((4 * m + 39) / (m + 24))) +
      (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 5)) * c +
      (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 9)) * (((m - 1) / (2 * m)) * c ^ 2) +
      (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 13)) * (((m - 3) / (6 * m)) * c ^ 3) +
      (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 17)) *
        ((((m - 6) / (24 * m)) * c ^ 4) + (((m - 10) / (120 * m)) * c ^ 5)) := by
  have hm_pos : 0 < m := by linarith
  have hm24_pos : 0 < m + 24 := by linarith
  have h_denom_pos : 0 < m ^ 2 * (m + 24) := by positivity
  rw [← mul_nonneg_iff_of_pos_left h_denom_pos]
  let d : ℝ := m - 8
  let z : ℝ := 3 / 2 - c
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  let D0 : ℝ :=
    (7957556 / 805545) * c ^ 6 + (88247048 / 268515) * c ^ 5 * z +
      (7013536 / 5265) * c ^ 4 * z ^ 2 + (8477312 / 3645) * c ^ 3 * z ^ 3 +
      (2549536 / 1215) * c ^ 2 * z ^ 4 + (78176 / 81) * c * z ^ 5 +
      (131072 / 729) * z ^ 6
  let D1 : ℝ :=
    (9139691 / 429624) * c ^ 6 + (55527887 / 358020) * c ^ 5 * z +
      (799973 / 1755) * c ^ 4 * z ^ 2 + (855346 / 1215) * c ^ 3 * z ^ 3 +
      (81476 / 135) * c ^ 2 * z ^ 4 + (22060 / 81) * c * z ^ 5 +
      (4096 / 81) * z ^ 6
  let D2 : ℝ :=
    (1237453 / 477360) * c ^ 6 + (3464561 / 238680) * c ^ 5 * z +
      (66122 / 1755) * c ^ 4 * z ^ 2 + (67994 / 1215) * c ^ 3 * z ^ 3 +
      (19472 / 405) * c ^ 2 * z ^ 4 + (1792 / 81) * c * z ^ 5 +
      (1024 / 243) * z ^ 6
  let D3 : ℝ :=
    (241 / 322218) * c ^ 6 + (14221 / 1074060) * c ^ 5 * z +
      (1843 / 10530) * c ^ 4 * z ^ 2 + (1948 / 3645) * c ^ 3 * z ^ 3 +
      (824 / 1215) * c ^ 2 * z ^ 4 + (32 / 81) * c * z ^ 5 +
      (64 / 729) * z ^ 6
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hD1 : 0 ≤ D1 := by dsimp [D1]; positivity
  have hD2 : 0 ≤ D2 := by dsimp [D2]; positivity
  have hD3 : 0 ≤ D3 := by dsimp [D3]; positivity
  have h_id :
      m ^ 2 * (m + 24) *
        ((1 - ((4 * m + 9) / (8 * m)) * c * ((4 * m + 39) / (m + 24))) +
          (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 5)) * c +
          (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 9)) * (((m - 1) / (2 * m)) * c ^ 2) +
          (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 13)) * (((m - 3) / (6 * m)) * c ^ 3) +
          (1 - ((4 * m + 9) / (8 * m)) * c * (4 / 17)) *
            ((((m - 6) / (24 * m)) * c ^ 4) + (((m - 10) / (120 * m)) * c ^ 5))) =
        D0 + D1 * d + D2 * d ^ 2 + D3 * d ^ 3 := by
    have : m ≠ 0 := ne_of_gt hm_pos
    have : m + 24 ≠ 0 := ne_of_gt hm24_pos
    dsimp [D0, D1, D2, D3, d, z]; field_simp; ring
  rw [h_id]; positivity

private lemma one_sub_pow_mul_one_add_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {k m : ℕ} (hkm : k ≤ m) :
    (1 - u) ^ (m - k) * (1 + u) ^ m ≤ (1 + u) ^ k := by
  have h_eq : (1 - u) ^ (m - k) * (1 + u) ^ m = ((1 - u) * (1 + u)) ^ (m - k) * (1 + u) ^ k := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hkm]
  rw [h_eq]
  have h_prod : (1 - u) * (1 + u) ≤ 1 := by nlinarith
  have h_prod_nonneg : 0 ≤ (1 - u) * (1 + u) := mul_nonneg (by linarith) (by linarith)
  have h_pow : ((1 - u) * (1 + u)) ^ (m - k) ≤ 1 := pow_le_one₀ h_prod_nonneg h_prod
  calc
    ((1 - u) * (1 + u)) ^ (m - k) * (1 + u) ^ k ≤ 1 * (1 + u) ^ k :=
      mul_le_mul_of_nonneg_right h_pow (by positivity)
    _ = (1 + u) ^ k := one_mul _

private lemma summationLHS_le_of_small_rho {t : ℕ} (ht : 9 ≤ t) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρt : 2 * ρ * (t : ℝ) ≤ 3 / 2) :
    summationLHS t ρ ≤ 300 / (t + 2 : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm : 8 ≤ m := by omega
  have hm_real : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let u : ℝ := 2 * ρ
  let c : ℝ := (m : ℝ) * u
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have ht_real : (9 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast ht
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 3 / 2 := by
    dsimp [c, u]
    have h_m_le_t : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
    nlinarith
  have h1u_pos : 0 < (1 + u) ^ m := by positivity
  have h_stepA :
      summationLHS (m + 1) ρ * (1 + u) ^ m ≤
        u * (1 / 2 + 150 * ∑ i ∈ Finset.Icc 1 (m + 1),
          (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ)) := by
    dsimp [summationLHS]
    have h_first : ρ * (1 - 2 * ρ) ^ (m + 1) * (1 + u) ^ m ≤ u * (1 / 2) := by
      have h_m0 := one_sub_pow_mul_one_add_pow_le hu0 hu1 (Nat.zero_le m)
      rw [Nat.sub_zero, pow_zero] at h_m0
      have h1u_le : 1 - u ≤ 1 := by linarith
      have h_pow_succ : (1 - u) ^ (m + 1) * (1 + u) ^ m ≤ 1 := by
        calc
          (1 - u) ^ (m + 1) * (1 + u) ^ m
            = (1 - u) * ((1 - u) ^ m * (1 + u) ^ m) := by rw [pow_succ']; ring
          _ ≤ 1 * 1 := mul_le_mul h1u_le h_m0 (by positivity) zero_le_one
          _ = 1 := one_mul _
      change ρ * (1 - u) ^ (m + 1) * (1 + u) ^ m ≤ (2 * ρ) * (1 / 2); nlinarith
    have h_sum :
        (∑ i ∈ Finset.Icc 1 (m + 1), (1 - 2 * ρ) ^ (m + 1 - i) / (i : ℝ) ^ (3 / 4 : ℝ)) *
            (1 + u) ^ m ≤
          ∑ i ∈ Finset.Icc 1 (m + 1), (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have him : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
      have h_sub_eq : m + 1 - i = m - (i - 1) := by omega
      have h_pow_i := one_sub_pow_mul_one_add_pow_le hu0 hu1 (by omega : i - 1 ≤ m)
      rw [← h_sub_eq] at h_pow_i; rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h_pow_i (Real.rpow_nonneg (Nat.cast_nonneg i) _)
    have h_sum_mul :
        300 * ρ * (∑ i ∈ Finset.Icc 1 (m + 1),
            (1 - 2 * ρ) ^ (m + 1 - i) / (i : ℝ) ^ (3 / 4 : ℝ)) * (1 + u) ^ m ≤
          u * (150 * ∑ i ∈ Finset.Icc 1 (m + 1),
            (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ)) := by
      have h_300ρ : 300 * ρ = 150 * u := by dsimp [u]; ring
      calc
        300 * ρ * (∑ i ∈ Finset.Icc 1 (m + 1),
            (1 - 2 * ρ) ^ (m + 1 - i) / (i : ℝ) ^ (3 / 4 : ℝ)) * (1 + u) ^ m
          = 150 * u * ((∑ i ∈ Finset.Icc 1 (m + 1),
              (1 - 2 * ρ) ^ (m + 1 - i) / (i : ℝ) ^ (3 / 4 : ℝ)) * (1 + u) ^ m) := by
            rw [h_300ρ]; ring
        _ ≤ 150 * u * ∑ i ∈ Finset.Icc 1 (m + 1),
              (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left h_sum (by positivity)
        _ = u * (150 * ∑ i ∈ Finset.Icc 1 (m + 1),
              (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ)) := by ring
    linarith
  let b1 : ℝ := (m.choose 1 : ℝ) * u
  let b2 : ℝ := (m.choose 2 : ℝ) * u ^ 2
  let b3 : ℝ := (m.choose 3 : ℝ) * u ^ 3
  let b4 : ℝ := (m.choose 4 : ℝ) * u ^ 4
  let b5 : ℝ := (m.choose 5 : ℝ) * u ^ 5
  have h_stepB :
      1 / 2 + 150 * ∑ i ∈ Finset.Icc 1 (m + 1), (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
        150 * (m : ℝ) ^ (1 / 4 : ℝ) *
          (((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
            (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
            (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3))) := by
    have h_termwise :
        ∑ i ∈ Finset.Icc 1 (m + 1), (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
          (∑ i ∈ Finset.Icc 1 (m + 1), 1 / (i : ℝ) ^ (3 / 4 : ℝ)) +
            u * (∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 1 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) +
            u ^ 2 * (∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 2 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) +
            u ^ 3 * (∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 3 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) +
            (((1 + u) ^ m - (1 + b1 + b2 + b3)) / (m.choose 4 : ℝ)) *
              (∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 4 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i hi
      have him : i - 1 ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
      have h_div := div_le_div_of_nonneg_right (one_add_pow_le_degree_four hu0 him (by omega))
        (Real.rpow_nonneg (Nat.cast_nonneg i) (3 / 4 : ℝ))
      dsimp [b1, b2, b3]
      calc
        (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ)
          ≤ (1 + ((i - 1).choose 1 : ℝ) * u + ((i - 1).choose 2 : ℝ) * u ^ 2 +
              ((i - 1).choose 3 : ℝ) * u ^ 3 +
              ((i - 1).choose 4 : ℝ) / (m.choose 4 : ℝ) *
                ((1 + u) ^ m - (1 + (m.choose 1 : ℝ) * u + (m.choose 2 : ℝ) * u ^ 2 +
                  (m.choose 3 : ℝ) * u ^ 3))) / (i : ℝ) ^ (3 / 4 : ℝ) := h_div
        _ = 1 / (i : ℝ) ^ (3 / 4 : ℝ) +
              u * (((i - 1).choose 1 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) +
              u ^ 2 * (((i - 1).choose 2 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) +
              u ^ 3 * (((i - 1).choose 3 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) +
              ((1 + u) ^ m - (1 + (m.choose 1 : ℝ) * u + (m.choose 2 : ℝ) * u ^ 2 +
                (m.choose 3 : ℝ) * u ^ 3)) / (m.choose 4 : ℝ) *
                (((i - 1).choose 4 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) := by ring
    have hS0 := sum_inv_rpow_three_quarters_le m hm
    have hS1 := sum_choose_div_rpow_le 1 (by omega) m
    have hS2 := sum_choose_div_rpow_le 2 (by omega) m
    have hS3 := sum_choose_div_rpow_le 3 (by omega) m
    have hS4 := sum_choose_div_rpow_le 4 (by omega) m
    have h_R3_nonneg : 0 ≤ (1 + u) ^ m - (1 + b1 + b2 + b3) := by
      have h_deg5 := degree_five_le_one_add_pow hu0 (m := m) (by omega)
      have hb4 : 0 ≤ b4 := by dsimp [b4]; positivity
      have hb5 : 0 ≤ b5 := by dsimp [b5]; positivity
      dsimp [b1, b2, b3, b4, b5] at h_deg5 ⊢; linarith
    have hm4_pos : (0 : ℝ) < (m.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ m)
    have h_S4_term :
        (((1 + u) ^ m - (1 + b1 + b2 + b3)) / (m.choose 4 : ℝ)) *
            (∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 4 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ)) ≤
          (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h_mul4 := mul_le_mul_of_nonneg_left hS4 (div_nonneg h_R3_nonneg (le_of_lt hm4_pos))
      have h_cancel :
          (((1 + u) ^ m - (1 + b1 + b2 + b3)) / (m.choose 4 : ℝ)) *
              ((4 / (4 * ((4 : ℕ) : ℝ) + 1)) * (m.choose 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) =
            (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
        have : (m.choose 4 : ℝ) ≠ 0 := ne_of_gt hm4_pos
        norm_num; field_simp
      linarith
    have h1 :
        u * ∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 1 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
          (4 / 5) * b1 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h_m1 := mul_le_mul_of_nonneg_left hS1 hu0
      have h_eq1 :
          u * ((4 / (4 * ((1 : ℕ) : ℝ) + 1)) * (m.choose 1 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) =
            (4 / 5) * b1 * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp [b1]; norm_num; ring
      linarith
    have h2 :
        u ^ 2 * ∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 2 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
          (4 / 9) * b2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h_m2 := mul_le_mul_of_nonneg_left hS2 (sq_nonneg u)
      have h_eq2 :
          u ^ 2 * ((4 / (4 * ((2 : ℕ) : ℝ) + 1)) * (m.choose 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) =
            (4 / 9) * b2 * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp [b2]; norm_num; ring
      linarith
    have h3 :
        u ^ 3 * ∑ i ∈ Finset.Icc 1 (m + 1), ((i - 1).choose 3 : ℝ) / (i : ℝ) ^ (3 / 4 : ℝ) ≤
          (4 / 13) * b3 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h_m3 := mul_le_mul_of_nonneg_left hS3 (pow_nonneg hu0 3)
      have h_eq3 :
          u ^ 3 * ((4 / (4 * ((3 : ℕ) : ℝ) + 1)) * (m.choose 3 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) =
            (4 / 13) * b3 * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp [b3]; norm_num; ring
      linarith
    linarith
  have h_stepC :
      150 * (m : ℝ) ^ (1 / 4 : ℝ) * u ≤
        (300 / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) * (((4 * (m : ℝ) + 9) / (8 * (m : ℝ))) * c) := by
    have hv := rpow_three_quarters_le (v := ((m : ℝ) + 3) / (m : ℝ)) (by positivity)
    rw [Real.div_rpow (by positivity) (by positivity)] at hv
    have hm34_pos : 0 < (m : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    have hm3_34_pos : 0 < ((m : ℝ) + 3) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [div_le_iff₀ hm34_pos] at hv
    have h_m14_34 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have h_m14_le :
        (m : ℝ) ^ (1 / 4 : ℝ) ≤ ((4 * (m : ℝ) + 9) / 4) / ((m : ℝ) + 3) ^ (3 / 4 : ℝ) := by
      rw [le_div_iff₀ hm3_34_pos]
      have h_mul := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg (le_of_lt hm_pos) (1 / 4 : ℝ))
      have h_rhs_eq :
          (m : ℝ) ^ (1 / 4 : ℝ) *
              ((3 * (((m : ℝ) + 3) / (m : ℝ)) + 1) / 4 * (m : ℝ) ^ (3 / 4 : ℝ)) =
            (4 * (m : ℝ) + 9) / 4 := by
        have : (m : ℝ) ^ (1 / 4 : ℝ) *
            ((3 * (((m : ℝ) + 3) / (m : ℝ)) + 1) / 4 * (m : ℝ) ^ (3 / 4 : ℝ)) =
            ((3 * (((m : ℝ) + 3) / (m : ℝ)) + 1) / 4) *
              ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)) := by ring
        rw [this, h_m14_34]
        have : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp; ring
      linarith
    have h_mul_u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_m14_le (by norm_num : (0 : ℝ) ≤ 150)) hu0
    have h_eq_c :
        150 * (((4 * (m : ℝ) + 9) / 4) / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) * u =
          (300 / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) * (((4 * (m : ℝ) + 9) / (8 * (m : ℝ))) * c) := by
      dsimp [c]; have : (m : ℝ) ≠ 0 := ne_of_gt hm_pos; field_simp; ring
    linarith
  let fac : ℝ := ((4 * (m : ℝ) + 9) / (8 * (m : ℝ))) * c
  have h_fac_le : fac ≤ 123 / 128 := by
    dsimp [fac]
    have h_m8 : (4 * (m : ℝ) + 9) / (8 * (m : ℝ)) ≤ 41 / 64 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h_m8_nonneg : 0 ≤ (4 * (m : ℝ) + 9) / (8 * (m : ℝ)) := by positivity
    nlinarith
  have h_stepD :
      fac * (((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
        (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
        (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3))) ≤ (1 + u) ^ m := by
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := choose_mul_pow_bounds hm hu0
    have h_deg5 : 1 + b1 + b2 + b3 + b4 + b5 ≤ (1 + u) ^ m :=
      degree_five_le_one_add_pow hu0 (by omega)
    have h_poly := case_two_polynomial_ineq hm_real hc0 hc1
    have h1_4_13 : 0 ≤ 1 - fac * (4 / 13) := by linarith
    have h1_4_17 : 0 ≤ 1 - fac * (4 / 17) := by linarith
    have h_b3_ineq :
        (1 - fac * (4 / 13)) * ((((m : ℝ) - 3) / (6 * (m : ℝ))) * c ^ 3) ≤
          (1 - fac * (4 / 13)) * b3 := mul_le_mul_of_nonneg_left hb3 h1_4_13
    have h_b45_ineq :
        (1 - fac * (4 / 17)) *
          (((((m : ℝ) - 6) / (24 * (m : ℝ))) * c ^ 4) +
            ((((m : ℝ) - 10) / (120 * (m : ℝ))) * c ^ 5)) ≤
          (1 - fac * (4 / 17)) * (b4 + b5) :=
      mul_le_mul_of_nonneg_left (add_le_add hb4 hb5) h1_4_17
    have h_deg5_ineq := mul_le_mul_of_nonneg_left h_deg5 h1_4_17
    change 0 ≤ (1 - fac * ((4 * (m : ℝ) + 39) / ((m : ℝ) + 24))) +
      (1 - fac * (4 / 5)) * c +
      (1 - fac * (4 / 9)) * ((((m : ℝ) - 1) / (2 * (m : ℝ))) * c ^ 2) +
      (1 - fac * (4 / 13)) * ((((m : ℝ) - 3) / (6 * (m : ℝ))) * c ^ 3) +
      (1 - fac * (4 / 17)) *
        (((((m : ℝ) - 6) / (24 * (m : ℝ))) * c ^ 4) +
          ((((m : ℝ) - 10) / (120 * (m : ℝ))) * c ^ 5)) at h_poly
    have hb1' : (1 - fac * (4 / 5)) * c = (1 - fac * (4 / 5)) * b1 := by
      have : b1 = c := hb1; rw [this]
    have hb2' : (1 - fac * (4 / 9)) * ((((m : ℝ) - 1) / (2 * (m : ℝ))) * c ^ 2) =
        (1 - fac * (4 / 9)) * b2 := by
      have : b2 = (((m : ℝ) - 1) / (2 * (m : ℝ))) * c ^ 2 := hb2; rw [this]
    linarith
  have h_bracket_nonneg :
      0 ≤ ((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
        (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
        (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3)) := by
    have h_R3_nonneg : 0 ≤ (1 + u) ^ m - (1 + b1 + b2 + b3) := by
      have h_deg5 := degree_five_le_one_add_pow hu0 (m := m) (by omega)
      have hb4 : 0 ≤ b4 := by dsimp [b4]; positivity
      have hb5 : 0 ≤ b5 := by dsimp [b5]; positivity
      dsimp [b1, b2, b3, b4, b5] at h_deg5 ⊢; linarith
    have hb1 : 0 ≤ b1 := by dsimp [b1]; positivity
    have hb2 : 0 ≤ b2 := by dsimp [b2]; positivity
    have hb3 : 0 ≤ b3 := by dsimp [b3]; positivity
    positivity
  have h_comb :
      summationLHS (m + 1) ρ * (1 + u) ^ m ≤
        (300 / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) * (1 + u) ^ m := by
    calc
      summationLHS (m + 1) ρ * (1 + u) ^ m
        ≤ u * (1 / 2 + 150 * ∑ i ∈ Finset.Icc 1 (m + 1),
            (1 + u) ^ (i - 1) / (i : ℝ) ^ (3 / 4 : ℝ)) := h_stepA
      _ ≤ u * (150 * (m : ℝ) ^ (1 / 4 : ℝ) *
            (((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
              (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
              (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3)))) :=
          mul_le_mul_of_nonneg_left h_stepB hu0
      _ = (150 * (m : ℝ) ^ (1 / 4 : ℝ) * u) *
            (((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
              (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
              (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3))) := by ring
      _ ≤ ((300 / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) * fac) *
            (((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
              (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
              (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3))) :=
          mul_le_mul_of_nonneg_right h_stepC h_bracket_nonneg
      _ = (300 / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) *
            (fac * (((4 * (m : ℝ) + 39) / ((m : ℝ) + 24)) +
              (4 / 5) * b1 + (4 / 9) * b2 + (4 / 13) * b3 +
              (4 / 17) * ((1 + u) ^ m - (1 + b1 + b2 + b3)))) := by ring
      _ ≤ (300 / ((m : ℝ) + 3) ^ (3 / 4 : ℝ)) * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left h_stepD (by positivity)
  have h_le := le_of_mul_le_mul_right h_comb h1u_pos
  have h_cast : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
  rw [h_cast]; exact h_le

private lemma summationLHS_le_of_two_le (t : ℕ) (ht : 2 ≤ t) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    summationLHS t ρ ≤ 300 / (t + 2 : ℝ) ^ (3 / 4 : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base => exact summationLHS_two_le hρ0 hρ1
  | succ t ht ih =>
    by_cases hρt : 3 / 2 ≤ 2 * ρ * ((t + 1 : ℕ) : ℝ)
    · have h_step := summationLHS_le_of_large_rho (t := t + 1) (by omega) hρ0 hρ1 hρt
      have h_c : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
      rw [Nat.add_sub_cancel, h_c] at h_step; exact h_step ih
    · push Not at hρt
      by_cases ht8 : t + 1 ≤ 8
      · exact summationLHS_small_le (by omega) ht8 hρ0 hρ1 (le_of_lt hρt)
      · push Not at ht8
        exact summationLHS_le_of_small_rho (by omega) hρ0 (le_of_lt hρt)

/-- Setting $\alpha = 3/4$ and $K = 300$ satisfies the discrete summation bound. -/
theorem satisfiesSummationBound_three_quarters_300 :
    SatisfiesSummationBound (3 / 4 : ℝ) 300 := by
  intro t ht ρ hρ0 hρ1
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  exact summationLHS_le_of_two_le t ht2 hρ0 hρ1

end Papers.arxiv_2606_29593
