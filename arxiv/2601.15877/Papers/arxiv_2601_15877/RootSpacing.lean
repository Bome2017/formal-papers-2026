module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15877.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial Root Bounds and Affine-Shift Non-Degeneracy

Provides the non-monomial polynomial predicate `IsNonMonomialZeroConst`, leading-term tail
bounds, polynomial root-count bounds for affine shifts `P((p/q) x + m₀/q)`, and spacing bounds
in dyadic intervals used in the asymptotic density-1 proof for Corollary 3.10
(`main.tex`, `arXiv:2601.15877v1`, lines 592–596).

## Main declarations

- `Papers.arxiv_2601_15877.IsNonMonomialZeroConst`,
  `Papers.arxiv_2601_15877.isNonMonomialZeroConst_def`,
  `Papers.arxiv_2601_15877.isNonMonomialZeroConst_iff`,
  `Papers.arxiv_2601_15877.isNonMonomialZeroConst_quadraticPoly`:
  predicate characterizing polynomials `P ∈ ℕ[X]` with `P(0) = 0` and at least two distinct
  positive-degree nonzero coefficients.
- `Papers.arxiv_2601_15877.eval_sub_leading_bound`,
  `Papers.arxiv_2601_15877.eval_sub_two_leading_bound`:
  one-term and two-term leading approximations for `P.eval x` on `ℕ[X]`.
- `Papers.arxiv_2601_15877.real_pow_sub_pow_abs_le`:
  mean-value bound `|x^k - y^k| ≤ k (max x y)^(k - 1) |x - y|` on `ℝ≥0`.
- `Papers.arxiv_2601_15877.affine_shift_poly_ne_zero`,
  `Papers.arxiv_2601_15877.linear_solution_card_le`,
  `Papers.arxiv_2601_15877.card_separated_Ico_le`:
  non-vanishing of rational affine shifts of non-monomial polynomials and finite root/spacing
  cardinality bounds.

## Source correspondence

- `main.tex:592–596`: auxiliary algebraic and spacing bounds supporting Corollary 3.10.
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Polynomial

/-- A polynomial `P ∈ ℕ[X]` has zero constant term and is not a single-term monomial (`P(0) = 0`
and at least two distinct positive-degree coefficients of `P` are nonzero). -/
def IsNonMonomialZeroConst (P : ℕ[X]) : Prop :=
  P.coeff 0 = 0 ∧ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ P.coeff i ≠ 0 ∧ P.coeff j ≠ 0

theorem isNonMonomialZeroConst_def (P : ℕ[X]) :
    IsNonMonomialZeroConst P =
      (P.coeff 0 = 0 ∧ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ P.coeff i ≠ 0 ∧ P.coeff j ≠ 0) := rfl

@[simp]
theorem isNonMonomialZeroConst_iff {P : ℕ[X]} :
    IsNonMonomialZeroConst P ↔
      P.coeff 0 = 0 ∧ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ P.coeff i ≠ 0 ∧ P.coeff j ≠ 0 := Iff.rfl

/-- Every quadratic polynomial `p x^2 + q x` with `0 < p` and `0 < q` is non-monomial with zero
constant term. -/
theorem isNonMonomialZeroConst_quadraticPoly {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    IsNonMonomialZeroConst (quadraticPoly p q) := by
  refine ⟨quadraticPoly_coeff_zero p q, 1, 2, le_rfl, Nat.one_lt_two, ?_, ?_⟩
  · rw [quadraticPoly_def]; simp [hq.ne']
  · rw [quadraticPoly_def]; simp [hp.ne', coeff_X_pow]

/-- One-term leading approximation for `P.eval x` on `ℕ[X]` for `1 ≤ x`. -/
theorem eval_sub_leading_bound (P : ℕ[X]) {x : ℕ} (hx : 1 ≤ x) :
    P.coeff P.natDegree * x ^ P.natDegree ≤ P.eval x ∧
      P.eval x - P.coeff P.natDegree * x ^ P.natDegree ≤ P.eval 1 * x ^ (P.natDegree - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
  rw [← hk, eval_eq_sum_range, ← hk, Finset.sum_range_succ]
  refine ⟨Nat.le_add_left _ _, ?_⟩
  rw [Nat.add_sub_cancel_right]
  calc ∑ i ∈ Finset.range k, P.coeff i * x ^ i
      ≤ ∑ i ∈ Finset.range k, P.coeff i * x ^ (k - 1) :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hx (by have := Finset.mem_range.mp hi; omega))
    _ = (∑ i ∈ Finset.range k, P.coeff i) * x ^ (k - 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i ∈ Finset.range (k + 1), P.coeff i) * x ^ (k - 1) :=
        Nat.mul_le_mul_right _ (by rw [Finset.sum_range_succ]; exact Nat.le_add_right _ _)
    _ = P.eval 1 * x ^ (k - 1) := by rw [eval_eq_sum_range, ← hk]; simp

/-- Two-term leading approximation for `P.eval x` on `ℕ[X]` when `1 ≤ x` and `2 ≤ P.natDegree`. -/
theorem eval_sub_two_leading_bound (P : ℕ[X]) {x : ℕ} (hx : 1 ≤ x) (hk : 2 ≤ P.natDegree) :
    P.coeff P.natDegree * x ^ P.natDegree +
        P.coeff (P.natDegree - 1) * x ^ (P.natDegree - 1) ≤ P.eval x ∧
      P.eval x - (P.coeff P.natDegree * x ^ P.natDegree +
        P.coeff (P.natDegree - 1) * x ^ (P.natDegree - 1)) ≤
        P.eval 1 * x ^ (P.natDegree - 2) := by
  obtain ⟨k, hk_def⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
  rw [← hk_def] at hk ⊢
  have hk_eq : k = (k - 1) + 1 := by omega
  have hdecomp : P.eval x = (P.coeff k * x ^ k + P.coeff (k - 1) * x ^ (k - 1)) +
      ∑ i ∈ Finset.range (k - 1), P.coeff i * x ^ i := by
    rw [eval_eq_sum_range, ← hk_def]
    conv_lhs => rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [← hk_eq]; ring
  rw [hdecomp]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_sub_cancel_left]
  calc ∑ i ∈ Finset.range (k - 1), P.coeff i * x ^ i
      ≤ ∑ i ∈ Finset.range (k - 1), P.coeff i * x ^ (k - 2) :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hx (by have := Finset.mem_range.mp hi; omega))
    _ = (∑ i ∈ Finset.range (k - 1), P.coeff i) * x ^ (k - 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i ∈ Finset.range (k + 1), P.coeff i) * x ^ (k - 2) :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    _ = P.eval 1 * x ^ (k - 2) := by rw [eval_eq_sum_range, ← hk_def]; simp

/-- Elementary power-difference bound `|x^k - y^k| ≤ k (max x y)^(k - 1) |x - y|` for `x, y ≥ 0`. -/
theorem real_pow_sub_pow_abs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * (max x y) ^ (k - 1) * |x - y| := by
  obtain ⟨M, hM⟩ : ∃ M, M = max x y := ⟨_, rfl⟩
  rw [← hM]
  have hM_nonneg : 0 ≤ M := le_trans hx (hM ▸ le_max_left x y)
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    have h1 : |(x - y) * x ^ k| ≤ M ^ k * |x - y| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx k), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx (hM ▸ le_max_left x y) k) (abs_nonneg _)
    have h2 : |y * (x ^ k - y ^ k)| ≤ (k : ℝ) * M ^ k * |x - y| := by
      rw [abs_mul, abs_of_nonneg hy]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        calc y * |x ^ k - y ^ k|
            ≤ M * ((k : ℝ) * M ^ (k - 1) * |x - y|) :=
              mul_le_mul (hM ▸ le_max_right x y) ih (abs_nonneg _) hM_nonneg
          _ = (k : ℝ) * M ^ ((k - 1) + 1) * |x - y| := by rw [pow_succ']; ring
          _ = (k : ℝ) * M ^ k * |x - y| := by rw [hk1]
    simp only [Nat.add_sub_cancel]
    calc |x ^ (k + 1) - y ^ (k + 1)|
        ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := by rw [hsplit]; exact abs_add_le _ _
      _ ≤ M ^ k * |x - y| + (k : ℝ) * M ^ k * |x - y| := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k * |x - y| := by push_cast; ring

/-- A non-monomial polynomial `P ∈ ℕ[X]` with `P(0) = 0` cannot satisfy a nontrivial affine
self-similarity `L' P((p x + m₀)/q) = L P(x)` with `q < p` and `m₀ ≠ 0`. -/
theorem affine_shift_poly_ne_zero {P : ℕ[X]} (hP : IsNonMonomialZeroConst P)
    {L' L p q : ℕ} (hL' : 1 ≤ L') (hq : 1 ≤ q) (hqp : q < p)
    (heq : L' * p ^ P.natDegree = L * q ^ P.natDegree) {m₀ : ℤ} (hm₀ : m₀ ≠ 0) :
    C ((L' : ℚ) * (q : ℚ) ^ P.natDegree) *
        (toRatPoly P).comp (C ((p : ℚ) / (q : ℚ)) * X + C ((m₀ : ℚ) / (q : ℚ))) -
      C ((L : ℚ) * (q : ℚ) ^ P.natDegree) * toRatPoly P ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
  rw [← hk] at heq hzero
  rcases hP with ⟨hc0, i₀, j₀, hi₀1, hij₀, _hci₀, hcj₀⟩
  have hP_ne : P ≠ 0 := by intro h0; simp [h0] at hcj₀
  have hck_ne : (P.coeff k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hk ▸ leadingCoeff_ne_zero.mpr hP_ne)
  have hL'_ne : (L' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqp_ne : (q : ℚ) - (p : ℚ) ≠ 0 := by
    have : (q : ℚ) < (p : ℚ) := Nat.cast_lt.mpr hqp; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (p : ℚ) / (q : ℚ) := ⟨_, rfl⟩
  have hr_gt_one : 1 < r :=
    hr ▸ (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hqp)
  have heq_rat : (L : ℚ) / (L' : ℚ) = r ^ k := by
    have hcast : (L' : ℚ) * (p : ℚ) ^ k = (L : ℚ) * (q : ℚ) ^ k := by exact_mod_cast heq
    rw [hr, div_eq_iff hL'_ne, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k hq_ne)]
    linarith
  have hcomp_eq : (toRatPoly P).comp (C r * X + C ((m₀ : ℚ) / (q : ℚ))) =
      C (r ^ k) * toRatPoly P := by
    have hsub0 : C ((L' : ℚ) * (q : ℚ) ^ k) *
        ((toRatPoly P).comp (C r * X + C ((m₀ : ℚ) / (q : ℚ))) - C (r ^ k) * toRatPoly P) = 0 := by
      have hscale : C ((L' : ℚ) * (q : ℚ) ^ k) * C (r ^ k) = C ((L : ℚ) * (q : ℚ) ^ k) := by
        rw [← map_mul, ← heq_rat, mul_assoc, mul_comm ((q : ℚ) ^ k), ← mul_assoc,
          mul_div_cancel₀ _ hL'_ne]
      rw [mul_sub, ← mul_assoc, hscale, hr]; exact hzero
    rcases mul_eq_zero.mp hsub0 with hC | hdiff
    · have h0 := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hC
      simp only [coeff_C_zero, coeff_zero] at h0
      exact absurd h0 (mul_ne_zero hL'_ne (pow_ne_zero k hq_ne))
    · exact sub_eq_zero.mp hdiff
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℚ, x₀ = (m₀ : ℚ) / ((q : ℚ) - (p : ℚ)) := ⟨_, rfl⟩
  have hx₀_ne : x₀ ≠ 0 := hx₀ ▸ div_ne_zero (Int.cast_ne_zero.mpr hm₀) hqp_ne
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ[X], Q = (toRatPoly P).comp (X + C x₀) := ⟨_, rfl⟩
  have hQ_scale : Q.comp (C r * X) = C (r ^ k) * Q := by
    have hlin : (C r * X + C ((m₀ : ℚ) / (q : ℚ))).comp (X + C x₀) =
        (X + C x₀).comp (C r * X) := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      have hconst : r * x₀ + (m₀ : ℚ) / (q : ℚ) = x₀ := by
        rw [hr, hx₀]; field_simp [hq_ne, hqp_ne]; ring
      rw [mul_add, ← C_mul, add_assoc, ← map_add, hconst]
    rw [hQ, comp_assoc, ← hlin, ← comp_assoc, hcomp_eq, mul_comp, C_comp]
  have hQ_coeff_zero : ∀ j : ℕ, j < k → Q.coeff j = 0 := by
    intro j hj
    have hcj := congrArg (fun f : ℚ[X] ↦ f.coeff j) hQ_scale
    have hlhs : (Q.comp (C r * X)).coeff j = Q.coeff j * r ^ j := by
      rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
      have hterm : ∀ i ∈ Q.support,
          (C (Q.coeff i) * (C r * X) ^ i).coeff j = if j = i then Q.coeff i * r ^ i else 0 := by
        intro i _
        rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, mul_ite,
          mul_one, mul_zero]
      rw [Finset.sum_congr rfl fun i hi ↦ hterm i hi, Finset.sum_ite_eq]
      split_ifs with hjmem
      · rfl
      · have hq0 : Q.coeff j = 0 := by
          by_contra hne; exact hjmem (Polynomial.mem_support_iff.mpr hne)
        rw [hq0, zero_mul]
    rw [hlhs, coeff_C_mul] at hcj
    have hr_ne : r ^ j ≠ r ^ k := (pow_lt_pow_right₀ hr_gt_one hj).ne
    exact (mul_eq_zero.mp (by linarith : Q.coeff j * (r ^ j - r ^ k) = 0)).resolve_right
      (sub_ne_zero.mpr hr_ne)
  have hQ_deg : Q.natDegree ≤ k := by
    rw [hQ]
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (hk ▸ natDegree_map_le) (by simp)).trans
      (mul_one k).le)
  have hQ_mono : Q = monomial k (Q.coeff k) := by
    ext j; simp only [coeff_monomial, Finsupp.single_apply]; split_ifs with hjk
    · subst hjk; rfl
    · rcases Nat.lt_or_gt_of_ne (Ne.symm hjk) with hlt | hgt
      · exact hQ_coeff_zero j hlt
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hgt)
  have hP_recover : toRatPoly P = Q.comp (X - C x₀) := by
    rw [hQ, comp_assoc]
    have hid : (X + C x₀).comp (X - C x₀) = (X : ℚ[X]) := by
      ext n; simp [sub_eq_add_neg, add_assoc]
    rw [hid, comp_X]
  have hQk_ne : Q.coeff k ≠ 0 := by
    intro h0
    have hP0 : toRatPoly P = 0 := by rw [hP_recover, hQ_mono, h0, monomial_zero_right, zero_comp]
    have := congrArg (fun f : ℚ[X] ↦ f.coeff k) hP0
    simp only [toRatPoly_def, coeff_map, coeff_zero] at this
    exact hck_ne this
  have heval0 : Q.eval (-x₀) = 0 := by
    rw [hQ, eval_comp]; simp [toRatPoly_def, eval_map, eval₂_at_zero, hc0]
  rw [hQ_mono, eval_monomial] at heval0
  exact mul_ne_zero hQk_ne (pow_ne_zero k (neg_ne_zero.mpr hx₀_ne)) heval0

/-- At most `P.natDegree + 1` integers `t` satisfy both `L' * P(a) = L * P(t)` and the linear
relation `q * a - p * t = m₀`. -/
theorem linear_solution_card_le {P : ℕ[X]} (hP : IsNonMonomialZeroConst P)
    {L' L p q : ℕ} (hL' : 1 ≤ L') (hq : 1 ≤ q) (hqp : q < p)
    (heq : L' * p ^ P.natDegree = L * q ^ P.natDegree) (m₀ : ℤ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, ∃ a : ℕ, 1 ≤ t ∧ t < a ∧ L' * P.eval a = L * P.eval t ∧
      (q : ℤ) * (a : ℤ) - (p : ℤ) * (t : ℤ) = m₀) :
    T.card ≤ P.natDegree + 1 := by
  rcases eq_or_ne m₀ 0 with rfl | hm₀
  · suffices h_empty : T = ∅ by simp [h_empty]
    ext t; simp only [Finset.notMem_empty, iff_false]; intro ht
    obtain ⟨a, ht1, _hta, heqP, hlin⟩ := hT t ht
    have hqa : q * a = p * t := by exact_mod_cast (sub_eq_zero.mp hlin)
    rcases hP with ⟨_hc0, i₀, j₀, hi₀1, hij₀, hci₀, hcj₀⟩
    obtain ⟨k, hk⟩ : ∃ k, k = P.natDegree := ⟨_, rfl⟩
    rw [← hk] at heq
    have hi₀_lt_k : i₀ < k := lt_of_lt_of_le hij₀ (hk ▸ le_natDegree_of_ne_zero hcj₀)
    have hlhs : q ^ k * (L' * P.eval a) =
        ∑ i ∈ Finset.range (k + 1), L' * P.coeff i * q ^ (k - i) * p ^ i * t ^ i := by
      rw [eval_eq_sum_range, ← hk, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hqk : q ^ k = q ^ (k - i) * q ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_le]
      calc q ^ k * (L' * (P.coeff i * a ^ i))
          = L' * P.coeff i * q ^ (k - i) * (q * a) ^ i := by rw [hqk, mul_pow]; ring
        _ = L' * P.coeff i * q ^ (k - i) * p ^ i * t ^ i := by rw [hqa, mul_pow]; ring
    have hrhs : q ^ k * (L * P.eval t) =
        ∑ i ∈ Finset.range (k + 1), L * q ^ k * P.coeff i * t ^ i := by
      rw [eval_eq_sum_range, ← hk, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_lt : ∑ i ∈ Finset.range (k + 1),
        L' * P.coeff i * q ^ (k - i) * p ^ i * t ^ i <
        ∑ i ∈ Finset.range (k + 1), L * q ^ k * P.coeff i * t ^ i := by
      refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, Finset.mem_range.mpr (by omega), ?_⟩
      · have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hqp_pow : q ^ (k - i) * p ^ i ≤ p ^ k :=
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqp.le _)).trans
            (by rw [← pow_add, Nat.sub_add_cancel hi_le])
        calc L' * P.coeff i * q ^ (k - i) * p ^ i * t ^ i
            = P.coeff i * (L' * (q ^ (k - i) * p ^ i)) * t ^ i := by ring
          _ ≤ P.coeff i * (L' * p ^ k) * t ^ i := by gcongr
          _ = L * q ^ k * P.coeff i * t ^ i := by rw [heq]; ring
      · have hqp_pow : q ^ (k - i₀) * p ^ i₀ < p ^ k :=
          (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqp (by omega))
            (Nat.pow_pos (by omega))).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hi₀_lt_k.le])
        have hstrict : P.coeff i₀ * (L' * (q ^ (k - i₀) * p ^ i₀)) < P.coeff i₀ * (L' * p ^ k) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hqp_pow (by omega))
            (Nat.pos_of_ne_zero hci₀)
        calc L' * P.coeff i₀ * q ^ (k - i₀) * p ^ i₀ * t ^ i₀
            = P.coeff i₀ * (L' * (q ^ (k - i₀) * p ^ i₀)) * t ^ i₀ := by ring
          _ < P.coeff i₀ * (L' * p ^ k) * t ^ i₀ :=
              Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (by omega))
          _ = L * q ^ k * P.coeff i₀ * t ^ i₀ := by rw [heq]; ring
    have hq_eq_eval : q ^ k * (L' * P.eval a) = q ^ k * (L * P.eval t) := by rw [heqP]
    omega
  · obtain ⟨F, hF_def⟩ : ∃ F : ℚ[X], F =
        C ((L' : ℚ) * (q : ℚ) ^ P.natDegree) *
          (toRatPoly P).comp (C ((p : ℚ) / (q : ℚ)) * X + C ((m₀ : ℚ) / (q : ℚ))) -
        C ((L : ℚ) * (q : ℚ) ^ P.natDegree) * toRatPoly P := ⟨_, rfl⟩
    have hF : F ≠ 0 := hF_def ▸ affine_shift_poly_ne_zero hP hL' hq hqp heq hm₀
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : T.image (Nat.cast : ℕ → ℚ) ⊆ F.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      obtain ⟨a, _ht1, _hta, heqP, hlin⟩ := hT t ht
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr ?_)
      have ha_rat : (a : ℚ) = ((p : ℚ) / (q : ℚ)) * (t : ℚ) + ((m₀ : ℚ) / (q : ℚ)) := by
        have hcast : (q : ℚ) * (a : ℚ) - (p : ℚ) * (t : ℚ) = (m₀ : ℚ) := by exact_mod_cast hlin
        field_simp [hq_ne]; linarith
      have heval_eq : (L' : ℚ) * ((P.eval a : ℕ) : ℚ) = (L : ℚ) * ((P.eval t : ℕ) : ℚ) := by
        exact_mod_cast heqP
      rw [hF_def]
      simp only [Polynomial.IsRoot, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X,
        ← ha_rat, toRatPoly_eval]
      linear_combination (q : ℚ) ^ P.natDegree * heval_eq
    have hdeg_le : F.natDegree ≤ P.natDegree + 1 := by
      rw [hF_def]
      have h1 : (C ((L' : ℚ) * (q : ℚ) ^ P.natDegree) *
          (toRatPoly P).comp (C ((p : ℚ) / (q : ℚ)) * X + C ((m₀ : ℚ) / (q : ℚ)))).natDegree ≤
          P.natDegree :=
        natDegree_mul_le.trans (by
          rw [natDegree_C, zero_add]
          exact natDegree_comp_le.trans ((Nat.mul_le_mul natDegree_map_le
            ((natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp))
              (by simp)))).trans (mul_one _).le))
      have h2 : (C ((L : ℚ) * (q : ℚ) ^ P.natDegree) * toRatPoly P).natDegree ≤ P.natDegree :=
        natDegree_mul_le.trans (by
          rw [natDegree_C, zero_add]; exact natDegree_map_le)
      exact (natDegree_sub_le _ _).trans ((max_le h1 h2).trans (Nat.le_succ _))
    calc T.card = (T.image (Nat.cast : ℕ → ℚ)).card :=
          (Finset.card_image_of_injective T Nat.cast_injective).symm
      _ ≤ F.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ F.roots.card := Multiset.toFinset_card_le _
      _ ≤ F.natDegree := Polynomial.card_roots' F
      _ ≤ P.natDegree + 1 := hdeg_le

/-- A subset `T ⊆ [A, B)` whose elements are pairwise separated by at least `δ ≥ 1` has
cardinality at most `(B - A) / δ + 1`. -/
theorem card_separated_Ico_le {A B δ : ℕ} (hδ : 1 ≤ δ) (T : Finset ℕ)
    (hsub : T ⊆ Finset.Ico A B) (hsep : ∀ x ∈ T, ∀ y ∈ T, x < y → δ ≤ y - x) :
    T.card ≤ (B - A) / δ + 1 := by
  have hmaps : Set.MapsTo (fun x ↦ (x - A) / δ) (T : Set ℕ)
      (Finset.range ((B - A) / δ + 1) : Set ℕ) := by
    intro x hx
    rcases Finset.mem_Ico.mp (hsub hx) with ⟨hxA, hxB⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  have hinj : Set.InjOn (fun x ↦ (x - A) / δ) (T : Set ℕ) := by
    intro x hx y hy hxy
    rcases Finset.mem_Ico.mp (hsub hx) with ⟨hxA, _⟩
    rcases Finset.mem_Ico.mp (hsub hy) with ⟨hyA, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := hsep x hx y hy hlt
      have h1 : (x - A) / δ + 1 = (x - A + δ) / δ := (Nat.add_div_right _ (by omega)).symm
      have h2 : (x - A + δ) / δ ≤ (y - A) / δ := Nat.div_le_div_right (by omega)
      linarith
    · have hgap := hsep y hy x hx hgt
      have h1 : (y - A) / δ + 1 = (y - A + δ) / δ := (Nat.add_div_right _ (by omega)).symm
      have h2 : (y - A + δ) / δ ≤ (x - A) / δ := Nat.div_le_div_right (by omega)
      linarith
  simpa using Finset.card_le_card_of_injOn (fun x ↦ (x - A) / δ) hmaps hinj

end Papers.arxiv_2601_15877
