module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import Papers.arxiv_2602_14314.Foundations

/-!
# Section 5 Finite Rational `q`-Series Identity and Cauchy-Weight Algebra

This module formalizes under standard Lean axioms the finite rational algebraic machinery behind
the infinite-`q`-Pochhammer identity in Section 5 of John M. Campbell's paper *"The construction
of $q$-analogues via $_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`):

1. **Cauchy-weight sum (`cauchyWeight`, `sum_cauchyWeight`)**:
   expresses `∑ j ∈ range (2 * n + 1), cauchyWeight q x n j` via the terminating `q`-binomial
   theorem (`QCalculus.sum_qBinomial_finite`) and partial-fraction `q`-Chu--Vandermonde sums.
2. **Finite telescoping identity (`lhs1Fin`, `lhs2Fin`, `rhsFin`, `finite_q_series_identity`)**:
   proves the exact rational identity relating the two finite partial sums `lhs1Fin`, `lhs2Fin` to
   the finite `rhsFin` sum over any field `K` satisfying the non-vanishing denominator conditions.

## Main declarations

* `Papers.arxiv_2602_14314.cauchyWeight`, `Papers.arxiv_2602_14314.cauchyWeight_def`,
  `Papers.arxiv_2602_14314.sum_cauchyWeight`,
  `Papers.arxiv_2602_14314.qPochhammer_odd_succ`.
* `Papers.arxiv_2602_14314.pfTerm`, `Papers.arxiv_2602_14314.pfTerm_def`,
  `Papers.arxiv_2602_14314.lhs1Fin`, `Papers.arxiv_2602_14314.lhs1Fin_def`,
  `Papers.arxiv_2602_14314.lhs2Fin`, `Papers.arxiv_2602_14314.lhs2Fin_def`,
  `Papers.arxiv_2602_14314.rhsFin`, `Papers.arxiv_2602_14314.rhsFin_def`,
  `Papers.arxiv_2602_14314.finite_q_series_identity`.

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 5 (lines 1604--1615): finite Berkovich-style partial-fraction decomposition and
    rational identity underlying the infinite-`q`-Pochhammer identity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

section ConclusionQSeriesAlgebra

private lemma qPochhammer_ne_zero_of_le_loc {K : Type*} [Field K] {a q : K} {k M : ℕ}
    (hkM : k ≤ M) (h : TauCeti.qPochhammer a q M ≠ 0) : TauCeti.qPochhammer a q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff] at h ⊢
  exact fun j hj ↦ h j (lt_of_lt_of_le hj hkM)

private def pfSum {K : Type*} [Field K] (M r : ℕ) (u Q : K) : K :=
  ∑ k ∈ range (M + 1),
    (-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ r /
      (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k) * (1 - u * Q ^ k))

private lemma pfSum_zero {K : Type*} [Field K] {u Q : K} (M : ℕ)
    (hQM : TauCeti.qPochhammer Q Q M ≠ 0) (huQ : TauCeti.qPochhammer u Q (M + 1) ≠ 0) :
    pfSum M 0 u Q = 1 / TauCeti.qPochhammer u Q (M + 1) := by
  have h := QCalculus.sum_qChuVandermonde_inv_one_sub hQM huQ
  refine (sum_congr rfl fun k _ ↦ ?_).trans h
  simp only [pow_zero, mul_one]
  ring

private lemma pfSum_step {K : Type*} [Field K] {u Q : K} {M r : ℕ} (hQ0 : Q ≠ 0) (hr : r < M)
    (hQM : TauCeti.qPochhammer Q Q M ≠ 0) (huQ : TauCeti.qPochhammer u Q (M + 1) ≠ 0) :
    pfSum M (r + 1) u Q = u * pfSum M r u Q := by
  have hbin := QCalculus.sum_qBinomial_finite ((Q ^ r)⁻¹) hQM
  have hzero : TauCeti.qPochhammer ((Q ^ r)⁻¹) Q M = 0 := by
    rw [TauCeti.qPochhammer_eq_zero_iff]
    exact ⟨r, hr, inv_mul_cancel₀ (pow_ne_zero r hQ0)⟩
  rw [hzero, zero_div] at hbin
  have hdiff : u * pfSum M r u Q - pfSum M (r + 1) u Q =
      -∑ k ∈ range (M + 1),
        (-1 : K) ^ k * Q ^ (k.choose 2) * ((Q ^ r)⁻¹) ^ k /
          (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k)) := by
    rw [pfSum, pfSum, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.le_of_lt_succ (mem_range.mp hk)
    have h1uk : 1 - u * Q ^ k ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp huQ k (Nat.lt_succ_of_le hkM)))
    have hpow0 : Q ^ k ≠ 0 := pow_ne_zero k hQ0
    have hpow_id : (Q ^ k)⁻¹ ^ (r + 1) * Q ^ k = (Q ^ k)⁻¹ ^ r := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hpow0, mul_one]
    have hinv_comm : ((Q ^ r)⁻¹) ^ k = (Q ^ k)⁻¹ ^ r := by
      rw [← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [hinv_comm]
    have hnum : u * ((-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ r) -
        (-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ (r + 1) =
        -((-1 : K) ^ k * Q ^ (k.choose 2) * (Q ^ k)⁻¹ ^ r) * (1 - u * Q ^ k) := by
      calc
        u * ((-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ r) -
            (-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ (r + 1)
            = (-1 : K) ^ k * Q ^ (k.choose 2) *
                (u * Q ^ k * (Q ^ k)⁻¹ ^ r - Q ^ k * (Q ^ k)⁻¹ ^ (r + 1)) := by
              rw [pow_add Q]; ring
        _ = (-1 : K) ^ k * Q ^ (k.choose 2) * (u * Q ^ k * (Q ^ k)⁻¹ ^ r - (Q ^ k)⁻¹ ^ r) := by
              rw [mul_comm (Q ^ k) ((Q ^ k)⁻¹ ^ (r + 1)), hpow_id]
        _ = -((-1 : K) ^ k * Q ^ (k.choose 2) * (Q ^ k)⁻¹ ^ r) * (1 - u * Q ^ k) := by ring
    calc
      u * ((-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ r /
            (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k) * (1 - u * Q ^ k))) -
          (-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ (r + 1) /
            (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k) * (1 - u * Q ^ k))
          = (u * ((-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ r) -
              (-1 : K) ^ k * Q ^ (k.choose 2 + k) * (Q ^ k)⁻¹ ^ (r + 1)) /
              (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k) * (1 - u * Q ^ k)) := by
            ring
      _ = (-((-1 : K) ^ k * Q ^ (k.choose 2) * (Q ^ k)⁻¹ ^ r) * (1 - u * Q ^ k)) /
            (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k) * (1 - u * Q ^ k)) := by
            rw [hnum]
      _ = -((-1 : K) ^ k * Q ^ (k.choose 2) * (Q ^ k)⁻¹ ^ r /
            (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k))) := by
            rw [mul_comm (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer Q Q (M - k)),
              ← div_div, mul_div_cancel_right₀ _ h1uk, neg_div]
  rw [hbin, neg_zero] at hdiff
  linear_combination -hdiff

private lemma pfSum_eq {K : Type*} [Field K] {u Q : K} {M r : ℕ} (hQ0 : Q ≠ 0) (hr : r ≤ M)
    (hQM : TauCeti.qPochhammer Q Q M ≠ 0) (huQ : TauCeti.qPochhammer u Q (M + 1) ≠ 0) :
    pfSum M r u Q = u ^ r / TauCeti.qPochhammer u Q (M + 1) := by
  induction r with
  | zero => simpa using pfSum_zero M hQM huQ
  | succ r ih =>
    rw [pfSum_step hQ0 (Nat.lt_of_succ_le hr) hQM huQ, ih (Nat.le_of_succ_le hr), pow_succ']
    ring

private lemma natAbs_sub_sq_add_two_mul (n k : ℕ) :
    ((n : ℤ) - k).natAbs ^ 2 + 2 * n * k = n ^ 2 + k ^ 2 := by
  zify
  rw [sq_abs]
  ring

private lemma two_mul_choose_two_add (k : ℕ) : 2 * (k.choose 2 + k) = k ^ 2 + k := by
  have h2 := Nat.choose_two_right k
  cases k with
  | zero => simp
  | succ m =>
    have hmul : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [h2]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
    linarith

private lemma pfSum_qSq_eq {K : Type*} [Field K] {q u : K} (hq0 : q ≠ 0) (n : ℕ)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) ≠ 0)
    (hu : TauCeti.qPochhammer u (q ^ 2) (2 * n + 1) ≠ 0) :
    (∑ k ∈ range (2 * n + 1),
        (-1 : K) ^ k * q ^ (((n : ℤ) - k).natAbs ^ 2 + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) * (1 - u * q ^ (2 * k)))) =
      q ^ (n ^ 2) * u ^ n / TauCeti.qPochhammer u (q ^ 2) (2 * n + 1) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hpf := pfSum_eq (K := K) (u := u) (Q := q ^ 2) (M := 2 * n) (r := n) hQ0
    (by omega) hQ hu
  have hmul := congrArg (q ^ (n ^ 2) * ·) hpf
  rw [pfSum, mul_sum] at hmul
  have hlhs : (∑ k ∈ range (2 * n + 1), q ^ (n ^ 2) *
        ((-1 : K) ^ k * (q ^ 2) ^ (k.choose 2 + k) * ((q ^ 2) ^ k)⁻¹ ^ n /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) * (1 - u * (q ^ 2) ^ k)))) =
      ∑ k ∈ range (2 * n + 1),
        (-1 : K) ^ k * q ^ (((n : ℤ) - k).natAbs ^ 2 + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) * (1 - u * q ^ (2 * k))) := by
    refine sum_congr rfl fun k _ ↦ ?_
    have hch : 2 * (k.choose 2 + k) = k ^ 2 + k := two_mul_choose_two_add k
    have h2n : q ^ (2 * n * k) ≠ 0 := pow_ne_zero _ hq0
    have hpow_eq : q ^ (n ^ 2) * q ^ (k ^ 2 + k) =
        q ^ (((n : ℤ) - k).natAbs ^ 2 + k) * q ^ (2 * n * k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have hsub := natAbs_sub_sq_add_two_mul n k
      linarith
    have hexp : q ^ (n ^ 2) * (q ^ 2) ^ (k.choose 2 + k) * ((q ^ 2) ^ k)⁻¹ ^ n =
        q ^ (((n : ℤ) - k).natAbs ^ 2 + k) := by
      rw [← pow_mul, hch, ← pow_mul q 2 k, ← inv_pow, ← pow_mul, inv_pow,
        show 2 * k * n = 2 * n * k by ring, hpow_eq, mul_assoc, mul_inv_cancel₀ h2n, mul_one]
    have hrearr : q ^ (n ^ 2) * ((-1 : K) ^ k * (q ^ 2) ^ (k.choose 2 + k) *
        ((q ^ 2) ^ k)⁻¹ ^ n) = (-1 : K) ^ k *
        (q ^ (n ^ 2) * (q ^ 2) ^ (k.choose 2 + k) * ((q ^ 2) ^ k)⁻¹ ^ n) := by ring
    rw [mul_div_assoc', hrearr, hexp, ← pow_mul q 2 k]
  rw [← hlhs, hmul, mul_div_assoc']

private lemma sum_part1_eq {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (n : ℕ)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) ≠ 0)
    (hq : TauCeti.qPochhammer q (q ^ 2) (2 * n + 1) ≠ 0) :
    (∑ k ∈ range (2 * n + 1),
        (-1 : K) ^ k * q ^ (((n : ℤ) - k).natAbs ^ 2 + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) * (1 - q ^ (2 * k + 1)))) =
      q ^ (n ^ 2 + n) / TauCeti.qPochhammer q (q ^ 2) (2 * n + 1) := by
  have h := pfSum_qSq_eq (K := K) (u := q) hq0 n hQ hq
  rw [← pow_add] at h
  refine (sum_congr rfl fun k _ ↦ ?_).trans h
  rw [show 1 - q ^ (2 * k + 1) = 1 - q * q ^ (2 * k) by rw [pow_succ']]

private lemma sum_part2_eq {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (n : ℕ)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) ≠ 0)
    (hq : TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) ≠ 0) :
    (∑ k ∈ range (2 * n + 1),
        (-1 : K) ^ k * q ^ (((n : ℤ) - k).natAbs ^ 2 + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) * (1 - q ^ (2 * k + 3)))) =
      q ^ (n ^ 2 + 3 * n) * (1 - q) / TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) := by
  have hshift : TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) =
      (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) (2 * n + 1) := by
    rw [TauCeti.qPochhammer_succ_left]
    congr 2
    ring
  have hq3_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 2) (2 * n + 1) ≠ 0 :=
    right_ne_zero_of_mul (hshift ▸ hq)
  have h := pfSum_qSq_eq (K := K) (u := q ^ 3) hq0 n hQ hq3_ne
  have h1q : 1 - q ≠ 0 := left_ne_zero_of_mul (hshift ▸ hq)
  have hlhs : (∑ k ∈ range (2 * n + 1),
        (-1 : K) ^ k * q ^ (((n : ℤ) - k).natAbs ^ 2 + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) * (1 - q ^ (2 * k + 3)))) =
      ∑ k ∈ range (2 * n + 1),
        (-1 : K) ^ k * q ^ (((n : ℤ) - k).natAbs ^ 2 + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - k) *
            (1 - q ^ 3 * q ^ (2 * k))) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show 1 - q ^ (2 * k + 3) = 1 - q ^ 3 * q ^ (2 * k) by
      rw [show 2 * k + 3 = 3 + 2 * k by omega, pow_add]]
  have hnum : q ^ (n ^ 2) * (q ^ 3) ^ n = q ^ (n ^ 2 + 3 * n) := by
    rw [← pow_mul, ← pow_add]
  rw [hlhs, h, hshift, hnum]
  field_simp [h1q, hq3_ne]

/-- Normalized Cauchy-weight term `q^{(n - j)^2} x^{j - n} / ((q^2; q^2)_j (q^2; q^2)_{2n - j})`
used in the Section 5 finite `q`-series decomposition. -/
noncomputable def cauchyWeight {K : Type*} [Field K] (q x : K) (n j : ℕ) : K :=
  q ^ (((n : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - n) /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j))

/-- Unfolding lemma for `cauchyWeight`. -/
theorem cauchyWeight_def {K : Type*} [Field K] (q x : K) (n j : ℕ) :
    cauchyWeight q x n j =
      q ^ (((n : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - n) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j)) := by
  rfl

private lemma qPochhammer_rev_cauchy {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (n : ℕ) :
    TauCeti.qPochhammer (-x * q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n =
      x ^ (n : ℤ) * q ^ (-(n ^ 2 : ℤ)) * TauCeti.qPochhammer (-q / x) (q ^ 2) n := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    ← prod_range_reflect (fun j ↦ 1 - -q / x * (q ^ 2) ^ j) n]
  have hsum2 : (∑ j ∈ range n, (2 * (j : ℤ) + 1)) = (n : ℤ) ^ 2 := by
    clear hq0 hx0
    induction n with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hsum : (∑ j ∈ range n, (1 - 2 * (n : ℤ) + 2 * (j : ℤ))) = -(n ^ 2 : ℤ) := by
    calc
      (∑ j ∈ range n, (1 - 2 * (n : ℤ) + 2 * (j : ℤ)))
          = ∑ j ∈ range n, ((2 * (j : ℤ) + 1) - 2 * (n : ℤ)) :=
            sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j ∈ range n, (2 * (j : ℤ) + 1)) - ∑ _ ∈ range n, (2 * (n : ℤ)) :=
            sum_sub_distrib _ _
      _ = -(n ^ 2 : ℤ) := by rw [hsum2, sum_const, card_range, nsmul_eq_mul]; ring
  have hprod_z : ∀ (k : ℕ) (f : ℕ → ℤ), (∏ j ∈ range k, q ^ (f j)) = q ^ (∑ j ∈ range k, f j) := by
    intro k f
    induction k with
    | zero => simp
    | succ m ih => rw [prod_range_succ, sum_range_succ, ih, zpow_add₀ hq0]
  have hcard : x ^ (n : ℤ) * q ^ (-(n ^ 2 : ℤ)) =
      ∏ j ∈ range n, (x * q ^ (1 - 2 * (n : ℤ) + 2 * (j : ℤ))) := by
    rw [prod_mul_distrib, prod_const, card_range, ← zpow_natCast x n,
      hprod_z n (fun j ↦ 1 - 2 * (n : ℤ) + 2 * (j : ℤ)), hsum]
  rw [hcard, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  have hjn : j < n := mem_range.mp hj
  have hLHS : q ^ (1 - 2 * (n : ℤ)) * (q ^ 2) ^ j = q ^ (1 - 2 * (n : ℤ) + 2 * (j : ℤ)) := by
    rw [← pow_mul q 2 j, ← zpow_natCast q (2 * j), ← zpow_add₀ hq0]
    simp [Nat.cast_mul]
  have hRHS : q * q ^ (1 - 2 * (n : ℤ) + 2 * (j : ℤ)) * (q ^ 2) ^ (n - 1 - j) = 1 := by
    rw [← pow_mul q 2 (n - 1 - j), ← zpow_natCast q (2 * (n - 1 - j)), ← zpow_one_add₀ hq0,
      ← zpow_add₀ hq0]
    have hexp : 1 + (1 - 2 * (n : ℤ) + 2 * (j : ℤ)) + ((2 * (n - 1 - j) : ℕ) : ℤ) = 0 := by
      have : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j := by omega
      rw [Nat.cast_mul, this]; push_cast; ring
    rw [hexp, zpow_zero]
  have hterm : x * q ^ (1 - 2 * (n : ℤ) + 2 * (j : ℤ)) *
      (-q / x * (q ^ 2) ^ (n - 1 - j)) = -1 := by
    calc
      x * q ^ (1 - 2 * (n : ℤ) + 2 * (j : ℤ)) * (-q / x * (q ^ 2) ^ (n - 1 - j))
          = -(x / x * (q * q ^ (1 - 2 * (n : ℤ) + 2 * (j : ℤ)) * (q ^ 2) ^ (n - 1 - j))) := by
            ring
      _ = -1 := by rw [div_self hx0, hRHS, one_mul]
  rw [mul_assoc (-x), hLHS, neg_mul, sub_neg_eq_add, mul_sub, mul_one, hterm, sub_neg_eq_add,
    add_comm]

private lemma sum_cauchyWeight_hlhs {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (n j : ℕ) :
    x ^ (-(n : ℤ)) * q ^ (n ^ 2) *
        ((-1 : K) ^ j * (q ^ 2) ^ (j.choose 2) * (-x * q ^ (1 - 2 * (n : ℤ))) ^ j /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j))) =
      cauchyWeight q x n j := by
  have hch : 2 * j.choose 2 + j = j ^ 2 := by
    have h := two_mul_choose_two_add j
    linarith
  have hq_exp : q ^ ((n ^ 2 : ℕ) : ℤ) * (q ^ 2) ^ (j.choose 2) * q ^ ((1 - 2 * (n : ℤ)) * j) =
      q ^ (((n : ℤ) - j).natAbs ^ 2) := by
    have h1 : (q ^ 2 : K) ^ (j.choose 2) = q ^ ((2 * j.choose 2 : ℕ) : ℤ) := by
      rw [zpow_natCast, ← pow_mul]
    rw [h1, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_natCast q (((n : ℤ) - j).natAbs ^ 2)]
    congr 1
    have hch' : 2 * (j.choose 2 : ℤ) + (j : ℤ) = (j : ℤ) ^ 2 := by exact_mod_cast hch
    have habs : ((((n : ℤ) - j).natAbs ^ 2 : ℕ) : ℤ) = ((n : ℤ) - j) ^ 2 := by
      push_cast; rw [sq_abs]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, habs]
    linarith
  have hx_exp : x ^ (-(n : ℤ)) * x ^ j = x ^ ((j : ℤ) - n) := by
    rw [← zpow_natCast x j, ← zpow_add₀ hx0]
    congr 1; ring
  have hpow_j : (-x * q ^ (1 - 2 * (n : ℤ))) ^ j =
      (-1 : K) ^ j * x ^ j * q ^ ((1 - 2 * (n : ℤ)) * (j : ℤ)) := by
    rw [mul_pow, neg_eq_neg_one_mul x, mul_pow, ← zpow_natCast (q ^ (1 - 2 * (n : ℤ))) j,
      ← zpow_mul]
  have hneg1 : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hpow_j, mul_div_assoc']
  congr 1
  rw [← zpow_natCast q (n ^ 2)]
  calc
    x ^ (-(n : ℤ)) * q ^ ((n ^ 2 : ℕ) : ℤ) *
        ((-1 : K) ^ j * (q ^ 2) ^ (j.choose 2) *
          ((-1 : K) ^ j * x ^ j * q ^ ((1 - 2 * (n : ℤ)) * (j : ℤ))))
        = ((-1 : K) ^ j * (-1 : K) ^ j) * (x ^ (-(n : ℤ)) * x ^ j) *
            (q ^ ((n ^ 2 : ℕ) : ℤ) * (q ^ 2) ^ (j.choose 2) *
              q ^ ((1 - 2 * (n : ℤ)) * (j : ℤ))) := by ring
    _ = q ^ (((n : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - n) := by
          rw [hneg1, one_mul, hx_exp, hq_exp, mul_comm]

/-- Finite Cauchy-weight normalization sum:
`∑ j ∈ range (2 * n + 1), cauchyWeight q x n j = (-x * q; q^2)_n (-q / x; q^2)_n / (q^2; q^2)_{2n}`.
-/
theorem sum_cauchyWeight {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (n : ℕ) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) ≠ 0) :
    (∑ j ∈ range (2 * n + 1), cauchyWeight q x n j) =
      TauCeti.qPochhammer (-x * q) (q ^ 2) n * TauCeti.qPochhammer (-q / x) (q ^ 2) n /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) := by
  have hbin := QCalculus.sum_qBinomial_finite (K := K) (-x * q ^ (1 - 2 * (n : ℤ))) hQ
  have hscale := congrArg (x ^ (-(n : ℤ)) * q ^ (n ^ 2) * ·) hbin
  rw [mul_sum] at hscale
  have hlhs : (∑ j ∈ range (2 * n + 1), x ^ (-(n : ℤ)) * q ^ (n ^ 2) *
        ((-1 : K) ^ j * (q ^ 2) ^ (j.choose 2) * (-x * q ^ (1 - 2 * (n : ℤ))) ^ j /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j)))) =
      ∑ j ∈ range (2 * n + 1), cauchyWeight q x n j :=
    sum_congr rfl fun j _ ↦ sum_cauchyWeight_hlhs hq0 hx0 n j
  have hsplit : TauCeti.qPochhammer (-x * q ^ (1 - 2 * (n : ℤ))) (q ^ 2) (2 * n) =
      TauCeti.qPochhammer (-x * q ^ (1 - 2 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (-x * q) (q ^ 2) n := by
    rw [show 2 * n = n + n by omega, TauCeti.qPochhammer_add]
    congr 2
    rw [← pow_mul, ← zpow_natCast q (2 * n), mul_assoc, ← zpow_add₀ hq0]
    simp only [Nat.cast_mul, Nat.cast_ofNat, sub_add_cancel, zpow_one]
  have hq_cancel : q ^ ((n ^ 2 : ℕ) : ℤ) * q ^ (-(n ^ 2 : ℤ)) = 1 := by
    rw [Nat.cast_pow, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hx_cancel : x ^ (-(n : ℤ)) * x ^ (n : ℤ) = 1 := by
    rw [← zpow_add₀ hx0, neg_add_cancel, zpow_zero]
  have hrhs : x ^ (-(n : ℤ)) * q ^ (n ^ 2) *
        (TauCeti.qPochhammer (-x * q ^ (1 - 2 * (n : ℤ))) (q ^ 2) (2 * n) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n)) =
      TauCeti.qPochhammer (-x * q) (q ^ 2) n * TauCeti.qPochhammer (-q / x) (q ^ 2) n /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) := by
    rw [hsplit, qPochhammer_rev_cauchy hq0 hx0 n, ← zpow_natCast q (n ^ 2)]
    set P1 := TauCeti.qPochhammer (-q / x) (q ^ 2) n
    set P2 := TauCeti.qPochhammer (-x * q) (q ^ 2) n
    set P3 := TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n)
    calc
      x ^ (-(n : ℤ)) * q ^ ((n ^ 2 : ℕ) : ℤ) * (x ^ (n : ℤ) * q ^ (-(n ^ 2 : ℤ)) * P1 * P2 / P3)
          = (x ^ (-(n : ℤ)) * x ^ (n : ℤ)) * (q ^ ((n ^ 2 : ℕ) : ℤ) * q ^ (-(n ^ 2 : ℤ))) *
              (P2 * P1) / P3 := by ring
      _ = P2 * P1 / P3 := by rw [hx_cancel, hq_cancel, one_mul, one_mul]
  rw [← hlhs, hscale, hrhs]

private lemma qPochhammer_sq_succ {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * m + 2)) := by
  rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add]
  congr 3; omega

/-- Step identity `(q; q^2)_{m + 1} = (q; q^2)_m * (1 - q^{2m + 1})`. -/
theorem qPochhammer_odd_succ {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    TauCeti.qPochhammer q (q ^ 2) (m + 1) =
      TauCeti.qPochhammer q (q ^ 2) m * (1 - q ^ (2 * m + 1)) := by
  rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_succ']

private lemma cauchyWeight_rec {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (n j : ℕ) (hj : j ≤ 2 * n + 2)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 2) ≠ 0) :
    (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) * cauchyWeight q x (n + 1) j =
      (if 1 ≤ j ∧ j ≤ 2 * n + 1 then (1 + q ^ (4 * n + 2)) * cauchyWeight q x n (j - 1) else 0) +
        (if 2 ≤ j then x * q ^ (2 * n + 1) * cauchyWeight q x n (j - 2) else 0) +
        (if j ≤ 2 * n then q ^ (2 * n + 1) / x * cauchyWeight q x n j else 0) := by
  have hQj := qPochhammer_ne_zero_of_le_loc hj hQ
  have hQ2j := qPochhammer_ne_zero_of_le_loc (by omega : 2 * n + 2 - j ≤ 2 * n + 2) hQ
  have hden_j1 : ∀ hj1 : 1 ≤ j,
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) j =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j - 1) * (1 - q ^ (2 * j)) := fun hj1 ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [Nat.add_sub_cancel, qPochhammer_sq_succ, show 2 * (m + 1) = 2 * m + 2 by omega]
  have hden_j2 : ∀ hj2 : 2 ≤ j,
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) j =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j - 2) *
          (1 - q ^ (2 * j - 2)) * (1 - q ^ (2 * j)) := fun hj2 ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    rw [Nat.add_sub_cancel, qPochhammer_sq_succ, qPochhammer_sq_succ,
      show 2 * (m + 1) + 2 = 2 * (m + 2) by omega,
      show 2 * m + 2 = 2 * (m + 2) - 2 by omega]
  have hden_r1 : ∀ hjr1 : j ≤ 2 * n + 1,
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 2 - j) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1 - j) *
          (1 - q ^ (4 * n + 4 - 2 * j)) := fun hjr1 ↦ by
    rw [show 2 * n + 2 - j = (2 * n + 1 - j) + 1 by omega, qPochhammer_sq_succ]
    congr 3; omega
  have hden_r2 : ∀ hjr2 : j ≤ 2 * n,
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 2 - j) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j) *
          (1 - q ^ (4 * n + 2 - 2 * j)) * (1 - q ^ (4 * n + 4 - 2 * j)) := fun hjr2 ↦ by
    rw [show 2 * n + 2 - j = (2 * n - j + 1) + 1 by omega, qPochhammer_sq_succ,
      qPochhammer_sq_succ]
    congr 4 <;> omega
  set B : K := q ^ (((n + 1 : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - (n + 1 : ℤ)) /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 2 - j))
  have hterm1 : 1 ≤ j → j ≤ 2 * n + 1 →
      (1 + q ^ (4 * n + 2)) * cauchyWeight q x n (j - 1) =
        B * ((1 + q ^ (4 * n + 2)) * (1 - q ^ (2 * j)) * (1 - q ^ (4 * n + 4 - 2 * j))) := by
    intro hj1 hjr1
    have hdj := hden_j1 hj1; have hdr := hden_r1 hjr1
    have h1j := left_ne_zero_of_mul (hdj ▸ hQj)
    have h0j := right_ne_zero_of_mul (hdj ▸ hQj)
    have h1r := left_ne_zero_of_mul (hdr ▸ hQ2j)
    have h0r := right_ne_zero_of_mul (hdr ▸ hQ2j)
    have hq_exp : ((n : ℤ) - ((j - 1 : ℕ) : ℤ)).natAbs = ((n + 1 : ℤ) - j).natAbs := by
      congr 1; omega
    have hx_exp : (((j - 1 : ℕ) : ℤ) - n) = (j : ℤ) - (n + 1 : ℤ) := by omega
    dsimp only [B]
    rw [cauchyWeight, show 2 * n - (j - 1) = 2 * n + 1 - j by omega, hq_exp, hx_exp, hdj, hdr]
    field_simp [h1j, h0j, h1r, h0r]
  have hterm2 : 2 ≤ j →
      x * q ^ (2 * n + 1) * cauchyWeight q x n (j - 2) =
        B * (q ^ (4 * n + 4 - 2 * j) * (1 - q ^ (2 * j - 2)) * (1 - q ^ (2 * j))) := by
    intro hj2
    have hdj := hden_j2 hj2
    have h2j := left_ne_zero_of_mul (left_ne_zero_of_mul (hdj ▸ hQj))
    have h1j := right_ne_zero_of_mul (left_ne_zero_of_mul (hdj ▸ hQj))
    have h0j := right_ne_zero_of_mul (hdj ▸ hQj)
    have hq_exp : q ^ (2 * n + 1) * q ^ (((n : ℤ) - ((j - 2 : ℕ) : ℤ)).natAbs ^ 2) =
        q ^ (((n + 1 : ℤ) - j).natAbs ^ 2) * q ^ (4 * n + 4 - 2 * j) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : 2 * j ≤ 4 * n + 4 := by omega
      zify [hj2, this]; rw [sq_abs, sq_abs]; ring
    have hx_exp : x * x ^ (((j - 2 : ℕ) : ℤ) - n) = x ^ ((j : ℤ) - (n + 1 : ℤ)) := by
      rw [← zpow_one_add₀ hx0]; congr 1; omega
    dsimp only [B]
    rw [cauchyWeight, show 2 * n - (j - 2) = 2 * n + 2 - j by omega, hdj]
    have hmul_num : x * q ^ (2 * n + 1) *
          (q ^ (((n : ℤ) - ((j - 2 : ℕ) : ℤ)).natAbs ^ 2) * x ^ (((j - 2 : ℕ) : ℤ) - n)) =
        q ^ (((n + 1 : ℤ) - j).natAbs ^ 2) * q ^ (4 * n + 4 - 2 * j) *
          x ^ ((j : ℤ) - (n + 1 : ℤ)) := by
      calc
        x * q ^ (2 * n + 1) *
            (q ^ (((n : ℤ) - ((j - 2 : ℕ) : ℤ)).natAbs ^ 2) * x ^ (((j - 2 : ℕ) : ℤ) - n))
            = (q ^ (2 * n + 1) * q ^ (((n : ℤ) - ((j - 2 : ℕ) : ℤ)).natAbs ^ 2)) *
                (x * x ^ (((j - 2 : ℕ) : ℤ) - n)) := by ring
        _ = _ := by rw [hq_exp, hx_exp]
    rw [mul_div_assoc', hmul_num]; field_simp [h2j, hQ2j, h1j, h0j]
  have hterm3 : j ≤ 2 * n →
      q ^ (2 * n + 1) / x * cauchyWeight q x n j =
        B * (q ^ (2 * j) * (1 - q ^ (4 * n + 2 - 2 * j)) * (1 - q ^ (4 * n + 4 - 2 * j))) := by
    intro hjr2
    have hdr := hden_r2 hjr2
    have h2r := left_ne_zero_of_mul (left_ne_zero_of_mul (hdr ▸ hQ2j))
    have h1r := right_ne_zero_of_mul (left_ne_zero_of_mul (hdr ▸ hQ2j))
    have h0r := right_ne_zero_of_mul (hdr ▸ hQ2j)
    have hq_exp : q ^ (2 * n + 1) * q ^ (((n : ℤ) - j).natAbs ^ 2) =
        q ^ (((n + 1 : ℤ) - j).natAbs ^ 2) * q ^ (2 * j) := by
      rw [← pow_add, ← pow_add]; congr 1; zify; rw [sq_abs, sq_abs]; ring
    have hx_exp : x⁻¹ * x ^ ((j : ℤ) - n) = x ^ ((j : ℤ) - (n + 1 : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hx0]; congr 1; omega
    dsimp only [B]
    rw [cauchyWeight, hdr]
    have hmul_num : q ^ (2 * n + 1) * (q ^ (((n : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - n)) =
        q ^ (((n + 1 : ℤ) - j).natAbs ^ 2) * q ^ (2 * j) * x ^ ((j : ℤ) - (n + 1 : ℤ)) * x := by
      have hx' : x ^ ((j : ℤ) - n) = x ^ ((j : ℤ) - (n + 1 : ℤ)) * x := by
        rw [← zpow_add_one₀ hx0]; congr 1; omega
      rw [← mul_assoc, hq_exp, mul_assoc, hx']; ring
    field_simp [hx0, hQj, h2r, h1r, h0r]
    rw [show q ^ (2 * n + 1) * q ^ (((n : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - n) =
        q ^ (2 * n + 1) * (q ^ (((n : ℤ) - j).natAbs ^ 2) * x ^ ((j : ℤ) - n)) by ring, hmul_num]
    ring
  have hC : (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) * cauchyWeight q x (n + 1) j =
      B * ((1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4))) := by
    dsimp only [B]; rw [cauchyWeight, show 2 * (n + 1) - j = 2 * n + 2 - j by omega]
    push_cast; ring
  rw [hC]
  set N : K := q ^ (2 * n); set J : K := q ^ (2 * j)
  have hq02 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hJ0 : J ≠ 0 := pow_ne_zero _ hq0
  have h4n2 : q ^ (4 * n + 2) = q ^ 2 * N ^ 2 := by
    dsimp only [N]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have h4n4 : q ^ (4 * n + 4) = q ^ 4 * N ^ 2 := by
    dsimp only [N]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have h2jm2 : 1 ≤ j → q ^ (2 * j - 2) = J / q ^ 2 := fun hj1 ↦ by
    dsimp only [J]; rw [eq_div_iff hq02, ← pow_add]; congr 1; omega
  have h4n2j : j ≤ 2 * n + 1 → q ^ (4 * n + 2 - 2 * j) = q ^ 2 * N ^ 2 / J := fun hjr1 ↦ by
    dsimp only [N, J]; rw [eq_div_iff hJ0, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have h4n4j : j ≤ 2 * n + 2 → q ^ (4 * n + 4 - 2 * j) = q ^ 4 * N ^ 2 / J := fun hjr2 ↦ by
    dsimp only [N, J]; rw [eq_div_iff hJ0, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rcases Nat.eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
  · simp only [false_and, ↓reduceIte, Nat.reduceLeDiff, Nat.zero_le, zero_add,
      hterm3 (Nat.zero_le (2 * n)), Nat.mul_zero, Nat.sub_zero]
    rw [h4n2, h4n4]; ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj1) with rfl | hj2
  · have hn1 : 1 ≤ 2 * n + 1 := by omega
    have hJ1 : J = q ^ 2 := by dsimp only [J]
    rcases (by omega : 1 ≤ 2 * n ∨ n = 0) with hn0 | rfl
    · simp only [Nat.succ_le_of_lt hj1, hn1, and_self, ↓reduceIte, show ¬ (2 ≤ 1) by omega,
        add_zero, hn0, hterm1 le_rfl hn1, hterm3 hn0, ← mul_add]
      congr 1; rw [h4n2, h4n4, h4n2j (by omega), h4n4j (by omega), hJ1]; field_simp [hq02]; ring
    · simp only [Nat.mul_zero, zero_add, Nat.succ_le_of_lt hj1, and_self, ↓reduceIte,
        show ¬ (2 ≤ 1) by omega, show ¬ (1 ≤ 0) by omega, add_zero, hterm1 le_rfl le_rfl]
      congr 1; rw [hJ1, show (4 * 0 + 4 - 2 * 1 : ℕ) = 2 by omega]; ring
  · rcases lt_trichotomy j (2 * n + 1) with hj_lt | rfl | hj_gt
    · have hjr1 : j ≤ 2 * n + 1 := hj_lt.le; have hjr2 : j ≤ 2 * n := by omega
      simp only [Nat.succ_le_of_lt hj1, Nat.succ_le_of_lt hj2, hjr1, and_self, ↓reduceIte, hjr2,
        hterm1 hj1 hjr1, hterm2 hj2, hterm3 hjr2]
      rw [← mul_add, ← mul_add]; congr 1
      rw [h4n2, h4n4, h2jm2 hj1, h4n2j hjr1, h4n4j hj]; field_simp [hq02, hJ0]; ring
    · have hjr1 : 2 * n + 1 ≤ 2 * n + 1 := le_rfl; have hjr2 : ¬ 2 * n + 1 ≤ 2 * n := by omega
      have hN0 : N ≠ 0 := pow_ne_zero _ hq0
      have hJeq : J = q ^ 2 * N ^ 2 := by
        dsimp only [J, N]; rw [← pow_mul, ← pow_add]; congr 1; omega
      simp only [Nat.succ_le_of_lt hj1, Nat.succ_le_of_lt hj2, hjr1, and_self, ↓reduceIte, hjr2,
        add_zero, hterm1 hj1 hjr1, hterm2 hj2]
      rw [← mul_add]; congr 1; rw [h4n2, h4n4, h2jm2 hj1, h4n4j hj, hJeq]
      field_simp [hq02, hN0]; ring
    · have hj_eq : j = 2 * n + 2 := by omega
      subst hj_eq
      simp only [show ¬(2 * n + 2 ≤ 2 * n + 1) by omega, and_false, ↓reduceIte,
        Nat.succ_le_of_lt hj2, show ¬(2 * n + 2 ≤ 2 * n) by omega, zero_add, add_zero, hterm2 hj2]
      congr 1; rw [show 4 * n + 4 - 2 * (2 * n + 2) = 0 by omega, pow_zero, one_mul,
        show 2 * (2 * n + 2) - 2 = 4 * n + 2 by omega,
        show J = q ^ (4 * n + 4) by dsimp only [J]; congr 1; omega]

/-- Partial-fraction summand `(-q / x)^r / (1 - q^{2r + 1})` in the Section 5 decomposition. -/
noncomputable def pfTerm {K : Type*} [Field K] (q x : K) (r : ℕ) : K :=
  (-q / x) ^ r / (1 - q ^ (2 * r + 1))

/-- Unfolding lemma for `pfTerm`. -/
theorem pfTerm_def {K : Type*} [Field K] (q x : K) (r : ℕ) :
    pfTerm q x r = (-q / x) ^ r / (1 - q ^ (2 * r + 1)) := by
  rfl

/-- First finite LHS partial sum in the Section 5 finite `q`-series identity. -/
noncomputable def lhs1Fin {K : Type*} [Field K] (q x : K) (n : ℕ) : K :=
  ∑ k ∈ range n, q ^ (k * (k + 1)) * x⁻¹ ^ k /
    (TauCeti.qPochhammer q (q ^ 2) (n - k) * TauCeti.qPochhammer q (q ^ 2) (n + k + 1))

/-- Unfolding lemma for `lhs1Fin`. -/
theorem lhs1Fin_def {K : Type*} [Field K] (q x : K) (n : ℕ) :
    lhs1Fin q x n =
      ∑ k ∈ range n, q ^ (k * (k + 1)) * x⁻¹ ^ k /
        (TauCeti.qPochhammer q (q ^ 2) (n - k) * TauCeti.qPochhammer q (q ^ 2) (n + k + 1)) := by
  rfl

/-- Second finite LHS partial sum (Cauchy-weighted `pfTerm` prefix sum) in Section 5. -/
noncomputable def lhs2Fin {K : Type*} [Field K] (q x : K) (n : ℕ) : K :=
  ∑ j ∈ range (2 * n + 1), cauchyWeight q x n j * ∑ r ∈ range j, pfTerm q x r

/-- Unfolding lemma for `lhs2Fin`. -/
theorem lhs2Fin_def {K : Type*} [Field K] (q x : K) (n : ℕ) :
    lhs2Fin q x n =
      ∑ j ∈ range (2 * n + 1), cauchyWeight q x n j * ∑ r ∈ range j, pfTerm q x r := by
  rfl

/-- Finite RHS partial sum in the Section 5 finite `q`-series identity. -/
noncomputable def rhsFin {K : Type*} [Field K] (q x : K) (n : ℕ) : K :=
  ∑ i ∈ range n,
    -q * (x - 1) * q ^ (2 * i) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * i) /
      (TauCeti.qPochhammer q (q ^ 2) i * TauCeti.qPochhammer q (q ^ 2) (i + 1) *
        TauCeti.qPochhammer (-x * q) (q ^ 2) (i + 1) *
        TauCeti.qPochhammer (-q / x) (q ^ 2) (i + 1))

/-- Unfolding lemma for `rhsFin`. -/
theorem rhsFin_def {K : Type*} [Field K] (q x : K) (n : ℕ) :
    rhsFin q x n =
      ∑ i ∈ range n,
        -q * (x - 1) * q ^ (2 * i) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * i) /
          (TauCeti.qPochhammer q (q ^ 2) i * TauCeti.qPochhammer q (q ^ 2) (i + 1) *
            TauCeti.qPochhammer (-x * q) (q ^ 2) (i + 1) *
            TauCeti.qPochhammer (-q / x) (q ^ 2) (i + 1)) := by
  rfl

private lemma lhs2Fin_rec {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (n : ℕ)
    (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 2) ≠ 0)
    (hq : TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) ≠ 0) :
    (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) * lhs2Fin q x (n + 1) -
        (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) * lhs2Fin q x n =
      q ^ (n * (n + 1)) * x⁻¹ ^ n / TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) *
        ((1 - q ^ (8 * n + 5)) + x * q ^ (2 * n + 1) * (1 - q ^ (4 * n + 3))) := by
  have hQ2n := qPochhammer_ne_zero_of_le_loc (by omega : 2 * n ≤ 2 * n + 2) hQ
  have hq2n1 := qPochhammer_ne_zero_of_le_loc (by omega : 2 * n + 1 ≤ 2 * n + 2) hq
  let S : ℕ → K := fun j ↦ ∑ r ∈ range j, pfTerm q x r
  have hS_step : ∀ j : ℕ, S (j + 1) = S j + pfTerm q x j := fun j ↦ sum_range_succ _ j
  have hS_step2 : ∀ j : ℕ, S (j + 2) = S j + pfTerm q x j + pfTerm q x (j + 1) := fun j ↦ by
    rw [hS_step (j + 1), hS_step j, add_assoc]
  have hA : (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) * lhs2Fin q x (n + 1) =
      (∑ j ∈ range (2 * n + 3),
          (if 1 ≤ j ∧ j ≤ 2 * n + 1 then (1 + q ^ (4 * n + 2)) * cauchyWeight q x n (j - 1) else 0)
            * S j) +
        (∑ j ∈ range (2 * n + 3),
          (if 2 ≤ j then x * q ^ (2 * n + 1) * cauchyWeight q x n (j - 2) else 0) * S j) +
        (∑ j ∈ range (2 * n + 3),
          (if j ≤ 2 * n then q ^ (2 * n + 1) / x * cauchyWeight q x n j else 0) * S j) := by
    rw [lhs2Fin, show 2 * (n + 1) + 1 = 2 * n + 3 by omega, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← mul_assoc, cauchyWeight_rec hq0 hx0 n j (Nat.le_of_lt_succ (mem_range.mp hj)) hQ,
      add_mul, add_mul]
  have hsum1 :
      (∑ j ∈ range (2 * n + 3),
          (if 1 ≤ j ∧ j ≤ 2 * n + 1 then (1 + q ^ (4 * n + 2)) * cauchyWeight q x n (j - 1) else 0)
            * S j) =
        ∑ r ∈ range (2 * n + 1), (1 + q ^ (4 * n + 2)) * cauchyWeight q x n r * S (r + 1) := by
    rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, sum_range_succ,
      show 2 * n + 2 = (2 * n + 1) + 1 by omega, sum_range_succ']
    have h0 : ¬(1 ≤ 0 ∧ 0 ≤ 2 * n + 1) := by omega
    simp only [h0, show ¬(2 * n + 2 ≤ 2 * n + 1) by omega, and_false, ↓reduceIte, zero_mul,
      add_zero]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ 2 * n := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel]
  have hsum2 :
      (∑ j ∈ range (2 * n + 3),
          (if 2 ≤ j then x * q ^ (2 * n + 1) * cauchyWeight q x n (j - 2) else 0) * S j) =
        ∑ r ∈ range (2 * n + 1), x * q ^ (2 * n + 1) * cauchyWeight q x n r * S (r + 2) := by
    rw [sum_range_succ' _ (2 * n + 2), sum_range_succ' _ (2 * n + 1)]
    simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_mul, add_zero]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [show 2 ≤ r + 1 + 1 by omega, ↓reduceIte, show r + 1 + 1 - 2 = r by omega]
  have hsum3 :
      (∑ j ∈ range (2 * n + 3),
          (if j ≤ 2 * n then q ^ (2 * n + 1) / x * cauchyWeight q x n j else 0) * S j) =
        ∑ r ∈ range (2 * n + 1), q ^ (2 * n + 1) / x * cauchyWeight q x n r * S r := by
    rw [sum_range_succ _ (2 * n + 2), sum_range_succ _ (2 * n + 1)]
    simp only [show ¬(2 * n + 2 ≤ 2 * n) by omega, show ¬(2 * n + 1 ≤ 2 * n) by omega,
      ↓reduceIte, zero_mul, add_zero]
    refine sum_congr rfl fun r hr ↦ ?_
    simp only [Nat.le_of_lt_succ (mem_range.mp hr), ↓reduceIte]
  rw [hA, hsum1, hsum2, hsum3]
  have hB : (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) * lhs2Fin q x n =
      ∑ r ∈ range (2 * n + 1),
        (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) * cauchyWeight q x n r * S r := by
    rw [lhs2Fin, mul_sum]; refine sum_congr rfl fun r _ ↦ by ring
  rw [hB, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  have hrew_sum :
      (∑ r ∈ range (2 * n + 1),
          ((1 + q ^ (4 * n + 2)) * cauchyWeight q x n r * S (r + 1) +
            x * q ^ (2 * n + 1) * cauchyWeight q x n r * S (r + 2) +
            q ^ (2 * n + 1) / x * cauchyWeight q x n r * S r -
            (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) * cauchyWeight q x n r * S r)) =
        (1 + q ^ (4 * n + 2) + x * q ^ (2 * n + 1)) *
            (∑ r ∈ range (2 * n + 1), cauchyWeight q x n r * pfTerm q x r) +
          x * q ^ (2 * n + 1) *
            (∑ r ∈ range (2 * n + 1), cauchyWeight q x n r * pfTerm q x (r + 1)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    have hcoeff : 1 + q ^ (4 * n + 2) + x * q ^ (2 * n + 1) + q ^ (2 * n + 1) / x =
        (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) := by
      field_simp [hx0]; ring
    rw [hS_step r, hS_step2 r]
    linear_combination cauchyWeight q x n r * S r * hcoeff
  have hterm_mul : ∀ r : ℕ, cauchyWeight q x n r * (-q / x) ^ r =
      x⁻¹ ^ n * ((-1 : K) ^ r * q ^ (((n : ℤ) - r).natAbs ^ 2 + r) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - r))) := fun r ↦ by
    rw [cauchyWeight]
    have hneg_pow : (-q / x) ^ r = (-1 : K) ^ r * q ^ r * x ^ (-(r : ℤ)) := by
      rw [neg_div, neg_eq_neg_one_mul (q / x), mul_pow, div_pow, ← zpow_natCast x r, div_eq_mul_inv,
        ← zpow_neg]; ring
    have hpow_q : q ^ (((n : ℤ) - r).natAbs ^ 2) * q ^ r =
        q ^ (((n : ℤ) - r).natAbs ^ 2 + r) := by rw [← pow_add]
    have hxn : x ^ ((r : ℤ) - n) * x ^ (-(r : ℤ)) = x⁻¹ ^ n := by
      rw [← zpow_add₀ hx0, show (r : ℤ) - n + -(r : ℤ) = -(n : ℤ) by ring, zpow_neg, zpow_natCast,
        inv_pow]
    calc
      q ^ (((n : ℤ) - r).natAbs ^ 2) * x ^ ((r : ℤ) - n) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - r)) * (-q / x) ^ r
          = (q ^ (((n : ℤ) - r).natAbs ^ 2) * q ^ r) * (x ^ ((r : ℤ) - n) * x ^ (-(r : ℤ))) *
              (-1 : K) ^ r /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - r)) := by rw [hneg_pow]; ring
      _ = _ := by rw [hpow_q, hxn]; ring
  have hp1 : (∑ r ∈ range (2 * n + 1), cauchyWeight q x n r * pfTerm q x r) =
      x⁻¹ ^ n * (q ^ (n ^ 2 + n) / TauCeti.qPochhammer q (q ^ 2) (2 * n + 1)) := by
    rw [← sum_part1_eq hq0 n hQ2n hq2n1, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [pfTerm, ← mul_div_assoc, hterm_mul r, mul_div_assoc', div_div, mul_div_assoc]
  have hp2 : x * q ^ (2 * n + 1) *
        (∑ r ∈ range (2 * n + 1), cauchyWeight q x n r * pfTerm q x (r + 1)) =
      -(x⁻¹ ^ n * q ^ (2 * n + 2) *
        (q ^ (n ^ 2 + 3 * n) * (1 - q) / TauCeti.qPochhammer q (q ^ 2) (2 * n + 2))) := by
    rw [← sum_part2_eq hq0 n hQ2n hq, mul_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    have hxq : x * (-q / x) = -q := by field_simp [hx0]
    have hp_step : cauchyWeight q x n r * pfTerm q x (r + 1) =
        (-q / x) * (cauchyWeight q x n r * (-q / x) ^ r) / (1 - q ^ (2 * r + 3)) := by
      rw [pfTerm, pow_succ', show 2 * (r + 1) + 1 = 2 * r + 3 by omega]; ring
    rw [hp_step, hterm_mul r]
    set P : K := TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - r)
    set Qp : K := (-1 : K) ^ r * q ^ (((n : ℤ) - r).natAbs ^ 2 + r)
    rw [← div_div Qp P (1 - q ^ (2 * r + 3)), ← mul_div_assoc (x⁻¹ ^ n * q ^ (2 * n + 2))]
    calc
      x * q ^ (2 * n + 1) * (-q / x * (x⁻¹ ^ n * (Qp / P)) / (1 - q ^ (2 * r + 3)))
          = q ^ (2 * n + 1) * (x * (-q / x)) * x⁻¹ ^ n * (Qp / P) / (1 - q ^ (2 * r + 3)) := by
            ring
      _ = -(x⁻¹ ^ n * q ^ (2 * n + 2) * (Qp / P) / (1 - q ^ (2 * r + 3))) := by
            rw [hxq, pow_succ q (2 * n + 1)]; ring
  rw [hrew_sum, hp1, hp2]
  have hshift := qPochhammer_odd_succ q (2 * n + 1)
  rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega] at hshift
  have h4n3 : 1 - q ^ (4 * n + 3) ≠ 0 := right_ne_zero_of_mul (hshift ▸ hq)
  have hpow1 : q ^ (n ^ 2 + n) = q ^ (n * (n + 1)) := by congr 1; ring
  have hpow2 : q ^ (2 * n + 2) * q ^ (n ^ 2 + 3 * n) = q ^ (n * (n + 1)) * q ^ (4 * n + 2) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hpow3 : q ^ (4 * n + 2) * q ^ (4 * n + 3) = q ^ (8 * n + 5) := by
    rw [← pow_add]; congr 1; omega
  rw [hshift, hpow1]; field_simp [hq2n1, h4n3]
  have hnum : (1 + q ^ (4 * n + 2) + x * q ^ (2 * n + 1)) * (1 - q ^ (4 * n + 3)) -
      q ^ (4 * n + 2) * (1 - q) =
      (1 - q ^ (8 * n + 5)) + x * q ^ (2 * n + 1) * (1 - q ^ (4 * n + 3)) := by
    linear_combination -hpow3
  calc
    (1 + q ^ (4 * n + 2) + x * q ^ (2 * n + 1)) * q ^ (n * (n + 1)) * (1 - q ^ (4 * n + 3)) +
        -(q ^ (2 * n + 2) * q ^ (n ^ 2 + 3 * n) * (1 - q))
        = q ^ (n * (n + 1)) *
            ((1 + q ^ (4 * n + 2) + x * q ^ (2 * n + 1)) * (1 - q ^ (4 * n + 3)) -
              q ^ (4 * n + 2) * (1 - q)) := by rw [hpow2]; ring
    _ = _ := by rw [hnum]

private lemma lhs1Fin_rec {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (n : ℕ)
    (hq : TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) ≠ 0) :
    (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) * lhs1Fin q x (n + 1) -
        (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) * lhs1Fin q x n =
      q ^ (n * (n + 1)) * x⁻¹ ^ n / TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) *
          ((1 - q ^ (8 * n + 5)) + x * q ^ (2 * n + 1) * (1 - q ^ (4 * n + 3))) -
        q ^ (2 * n + 1) * (x - 1) /
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) (n + 1)) := by
  let A : K := (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4))
  let B : K := (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x)
  let T : ℕ → ℕ → K := fun m k ↦
    q ^ (k * (k + 1)) * x⁻¹ ^ k /
      (TauCeti.qPochhammer q (q ^ 2) (m - k) * TauCeti.qPochhammer q (q ^ 2) (m + k + 1))
  let U : ℕ → K := fun k ↦
    q ^ (k * (k + 1)) * x⁻¹ ^ k /
      (TauCeti.qPochhammer q (q ^ 2) (n - k + 1) * TauCeti.qPochhammer q (q ^ 2) (n + k + 1)) *
      (-x * q ^ (2 * n + 1) * (1 - q ^ (2 * (n - k) + 1)) +
        q ^ (2 * (n - k) + 1) * (1 - q ^ (2 * (n + k) + 1)))
  have htel : ∀ k : ℕ, k < n → A * T (n + 1) k - B * T n k = U k - U (k + 1) := by
    intro k hk
    have hP1 := qPochhammer_ne_zero_of_le_loc (by omega : n - k ≤ 2 * n + 2) hq
    have hP2 := qPochhammer_ne_zero_of_le_loc (by omega : n + k + 1 ≤ 2 * n + 2) hq
    have hP1' := qPochhammer_ne_zero_of_le_loc (by omega : n - k + 1 ≤ 2 * n + 2) hq
    have hP2' := qPochhammer_ne_zero_of_le_loc (by omega : n + k + 2 ≤ 2 * n + 2) hq
    have hS1 := qPochhammer_odd_succ q (n - k)
    have hS2 : TauCeti.qPochhammer q (q ^ 2) (n + k + 2) =
        TauCeti.qPochhammer q (q ^ 2) (n + k + 1) * (1 - q ^ (2 * (n + k) + 3)) := by
      rw [qPochhammer_odd_succ, show 2 * (n + k + 1) + 1 = 2 * (n + k) + 3 by omega]
    have h1a : 1 - q ^ (2 * (n - k) + 1) ≠ 0 := right_ne_zero_of_mul (hS1 ▸ hP1')
    have h1b : 1 - q ^ (2 * (n + k) + 3) ≠ 0 := right_ne_zero_of_mul (hS2 ▸ hP2')
    have e1 : q ^ (2 * (n - (k + 1)) + 1) * q ^ 2 = q ^ (2 * (n - k) + 1) := by
      rw [← pow_add]; congr 1; omega
    have e2 : q ^ (2 * (n + k) + 1) * q ^ 2 = q ^ (2 * (n + k) + 3) := by rw [← pow_add]
    set N : K := q ^ (2 * n + 1); set Kq : K := q ^ (2 * k + 2)
    have hpow_k : q ^ ((k + 1) * (k + 1 + 1)) = q ^ (k * (k + 1)) * Kq := by
      dsimp only [Kq]; rw [← pow_add]; congr 1; ring
    dsimp only [A, B, T, U]
    rw [show n + 1 - k = n - k + 1 by omega, show n + 1 + k + 1 = n + k + 2 by omega,
      show n - (k + 1) + 1 = n - k by omega, show n + (k + 1) + 1 = n + k + 2 by omega,
      show 2 * (n + (k + 1)) + 1 = 2 * (n + k) + 3 by omega,
      pow_succ' x⁻¹ k, hpow_k, hS1, hS2]
    have hKq0 : Kq ≠ 0 := pow_ne_zero _ hq0
    have hq02 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hQ1 : q ^ (2 * (n - (k + 1)) + 1) = N / Kq := by
      dsimp only [N, Kq]; rw [eq_div_iff hKq0, ← pow_add]; congr 1; omega
    have hQ2 : q ^ (2 * (n - k) + 1) = N * q ^ 2 / Kq := by rw [← e1, hQ1]; ring
    have hQ3 : q ^ (2 * (n + k) + 1) = N * Kq / q ^ 2 := by
      dsimp only [N, Kq]; rw [eq_div_iff hq02, ← pow_add, ← pow_add]; congr 1; omega
    have hQ4 : q ^ (2 * (n + k) + 3) = N * Kq := by rw [← e2, hQ3, div_mul_cancel₀ _ hq02]
    have h4n2 : q ^ (4 * n + 2) = N ^ 2 := by
      dsimp only [N]; rw [← pow_mul]; congr 1; omega
    have h4n4 : q ^ (4 * n + 4) = N ^ 2 * q ^ 2 := by
      dsimp only [N]; rw [← pow_mul, ← pow_add]; congr 1; omega
    have h1a' : 1 - N * q ^ 2 / Kq ≠ 0 := by rwa [← hQ2]
    have h1b' : 1 - N * Kq ≠ 0 := by rwa [← hQ4]
    rw [hQ1, hQ2, hQ3, hQ4, h4n2, h4n4]
    set P1 := TauCeti.qPochhammer q (q ^ 2) (n - k)
    set P2 := TauCeti.qPochhammer q (q ^ 2) (n + k + 1)
    set D1 := 1 - N * q ^ 2 / Kq; set D2 := 1 - N * Kq
    set C : K := q ^ (k * (k + 1)) * x⁻¹ ^ k / (P1 * P2)
    have hlhs : ((1 - N ^ 2) * (1 - N ^ 2 * q ^ 2) *
          (q ^ (k * (k + 1)) * x⁻¹ ^ k / (P1 * D1 * (P2 * D2))) -
          (1 + x * N) * (1 + N / x) * (q ^ (k * (k + 1)) * x⁻¹ ^ k / (P1 * P2))) =
        C * ((1 - N ^ 2) * (1 - N ^ 2 * q ^ 2) / (D1 * D2) - (1 + x * N) * (1 + N / x)) := by
      dsimp only [C]; field_simp [hP1, hP2, h1a', h1b']
    have hrhs : (q ^ (k * (k + 1)) * x⁻¹ ^ k / (P1 * D1 * P2) *
            (-x * N * D1 + N * q ^ 2 / Kq * (1 - N * Kq / q ^ 2)) -
          q ^ (k * (k + 1)) * Kq * (x⁻¹ * x⁻¹ ^ k) / (P1 * (P2 * D2)) *
            (-x * N * (1 - N / Kq) + N / Kq * D2)) =
        C * ((-x * N * D1 + N * q ^ 2 / Kq * (1 - N * Kq / q ^ 2)) / D1 -
          (Kq / x) * (-x * N * (1 - N / Kq) + N / Kq * D2) / D2) := by
      dsimp only [C]; field_simp [hx0, hP1, hP2, h1a', h1b']
    rw [hlhs, hrhs]; congr 1; field_simp [hx0, h1a', h1b']
    dsimp only [D1, D2]; field_simp [hKq0, hq02]; ring
  have hLHS_eq : A * lhs1Fin q x (n + 1) - B * lhs1Fin q x n = (U 0 - U n) + A * T (n + 1) n := by
    rw [lhs1Fin, lhs1Fin, sum_range_succ (T (n + 1)) n, mul_add, mul_sum, mul_sum,
      add_sub_right_comm, ← sum_sub_distrib]
    rw [show (∑ k ∈ range n, (A * T (n + 1) k - B * T n k)) = U 0 - U n by
      rw [sum_congr rfl fun k hk ↦ htel k (mem_range.mp hk), sum_range_sub' U n]]
  have hU0 : U 0 = -(q ^ (2 * n + 1) * (x - 1) /
      (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) := by
    dsimp only [U]
    simp only [Nat.zero_mul, pow_zero, mul_one, Nat.sub_zero, Nat.add_zero]
    have hP0 := qPochhammer_ne_zero_of_le_loc (by omega : n + 1 ≤ 2 * n + 2) hq
    have hPn := qPochhammer_ne_zero_of_le_loc (by omega : n ≤ 2 * n + 2) hq
    have h1 := right_ne_zero_of_mul (qPochhammer_odd_succ q n ▸ hP0)
    rw [qPochhammer_odd_succ]; field_simp [hPn, h1]; ring
  have hrem : A * T (n + 1) n - U n =
      q ^ (n * (n + 1)) * x⁻¹ ^ n / TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) *
        ((1 - q ^ (8 * n + 5)) + x * q ^ (2 * n + 1) * (1 - q ^ (4 * n + 3))) := by
    dsimp only [A, T, U]
    simp only [Nat.sub_self, zero_add, TauCeti.qPochhammer_one]
    have h2n1 := qPochhammer_ne_zero_of_le_loc (by omega : 2 * n + 1 ≤ 2 * n + 2) hq
    have hS : TauCeti.qPochhammer q (q ^ 2) (2 * n + 2) =
        TauCeti.qPochhammer q (q ^ 2) (2 * n + 1) * (1 - q ^ (4 * n + 3)) := by
      rw [qPochhammer_odd_succ]; congr 3; omega
    have h1q : 1 - q ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammer_succ_left q (q ^ 2) (2 * n + 1) ▸ hq)
    set N : K := q ^ (2 * n + 1)
    have h4n1 : q ^ (4 * n + 1) = N ^ 2 / q := by
      dsimp only [N]; rw [eq_div_iff hq0, ← pow_mul, ← pow_succ]; congr 1; omega
    have h4n2 : q ^ (4 * n + 2) = N ^ 2 := by dsimp only [N]; rw [← pow_mul]; congr 1; omega
    have h4n3' : q ^ (4 * n + 3) = N ^ 2 * q := by
      dsimp only [N]; rw [← pow_mul, ← pow_succ]; congr 1; omega
    have h4n4 : q ^ (4 * n + 4) = N ^ 2 * q ^ 2 := by
      dsimp only [N]; rw [← pow_mul, ← pow_add]; congr 1; omega
    have h8n5 : q ^ (8 * n + 5) = N ^ 4 * q := by
      dsimp only [N]; rw [← pow_mul, ← pow_succ]; congr 1; omega
    rw [show n + 1 - n = 1 by omega, TauCeti.qPochhammer_one,
      show n + 1 + n + 1 = 2 * n + 2 by omega, show n + n + 1 = 2 * n + 1 by omega,
      show 2 * (n + n) + 1 = 4 * n + 1 by omega, show 2 * 0 + 1 = 1 by omega, pow_one, hS,
      h4n1, h4n2, h4n3', h4n4, h8n5]
    have h4n3'' : 1 - N ^ 2 * q ≠ 0 := by rw [← h4n3']; exact right_ne_zero_of_mul (hS ▸ hq)
    field_simp [hq0, h2n1, h1q, h4n3'']; ring
  rw [hLHS_eq, show U 0 - U n + A * T (n + 1) n = U 0 + (A * T (n + 1) n - U n) by ring, hU0,
    hrem]
  ring

/-- Finite rational `q`-series identity underlying Section 5 of `arXiv:2602.14314v1`:
`(q^2; q^2)_{2n} / ((-x q; q^2)_n (-q / x; q^2)_n) * (lhs1Fin q x n - lhs2Fin q x n) =`
`rhsFin q x n`. -/
theorem finite_q_series_identity {K : Type*} [Field K] {q x : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (n : ℕ) (hQ : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) ≠ 0)
    (hq : TauCeti.qPochhammer q (q ^ 2) (2 * n) ≠ 0)
    (hxq : TauCeti.qPochhammer (-x * q) (q ^ 2) n ≠ 0)
    (hqx : TauCeti.qPochhammer (-q / x) (q ^ 2) n ≠ 0) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
        (TauCeti.qPochhammer (-x * q) (q ^ 2) n * TauCeti.qPochhammer (-q / x) (q ^ 2) n) *
        (lhs1Fin q x n - lhs2Fin q x n) =
      rhsFin q x n := by
  induction n with
  | zero => simp [lhs1Fin, lhs2Fin, rhsFin]
  | succ n ih =>
    have hQn := qPochhammer_ne_zero_of_le_loc (by omega : 2 * n ≤ 2 * (n + 1)) hQ
    have hqn := qPochhammer_ne_zero_of_le_loc (by omega : 2 * n ≤ 2 * (n + 1)) hq
    have hxq_n := qPochhammer_ne_zero_of_le_loc (Nat.le_succ n) hxq
    have hqx_n := qPochhammer_ne_zero_of_le_loc (Nat.le_succ n) hqx
    have ih' := ih hQn hqn hxq_n hqx_n
    have hdiff :
        (1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) *
            (lhs1Fin q x (n + 1) - lhs2Fin q x (n + 1)) -
          (1 + x * q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1) / x) *
            (lhs1Fin q x n - lhs2Fin q x n) =
          -(q ^ (2 * n + 1) * (x - 1) /
            (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) := by
      linear_combination lhs1Fin_rec hq0 hx0 n hq - lhs2Fin_rec hq0 hx0 n hQ hq
    have hQ_step : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * (n + 1)) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
          ((1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4))) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_sq_succ, qPochhammer_sq_succ,
        mul_assoc, show 2 * (2 * n) + 2 = 4 * n + 2 by omega,
        show 2 * (2 * n + 1) + 2 = 4 * n + 4 by omega]
    have hxq_step : TauCeti.qPochhammer (-x * q) (q ^ 2) (n + 1) =
        TauCeti.qPochhammer (-x * q) (q ^ 2) n * (1 + x * q ^ (2 * n + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_mul, neg_mul, neg_mul, sub_neg_eq_add, mul_assoc x,
        ← pow_succ']
    have hqx_step : TauCeti.qPochhammer (-q / x) (q ^ 2) (n + 1) =
        TauCeti.qPochhammer (-q / x) (q ^ 2) n * (1 + q ^ (2 * n + 1) / x) := by
      rw [TauCeti.qPochhammer_succ, ← pow_mul, neg_div, neg_mul, sub_neg_eq_add, div_mul_eq_mul_div,
        ← pow_succ']
    have hxqn1 : 1 + x * q ^ (2 * n + 1) ≠ 0 := right_ne_zero_of_mul (hxq_step ▸ hxq)
    have hqxn1 : 1 + q ^ (2 * n + 1) / x ≠ 0 := right_ne_zero_of_mul (hqx_step ▸ hqx)
    have hqn0 := qPochhammer_ne_zero_of_le_loc (by omega : n ≤ 2 * (n + 1)) hq
    have hqn1 := qPochhammer_ne_zero_of_le_loc (by omega : n + 1 ≤ 2 * (n + 1)) hq
    rw [rhsFin, sum_range_succ, ← rhsFin, ← ih', hQ_step, hxq_step, hqx_step]
    set P1 := TauCeti.qPochhammer (-x * q) (q ^ 2) n
    set P2 := TauCeti.qPochhammer (-q / x) (q ^ 2) n
    set D1 := 1 + x * q ^ (2 * n + 1); set D2 := 1 + q ^ (2 * n + 1) / x
    have hlin := congrArg (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) / (P1 * D1 * (P2 * D2)) * ·)
      hdiff
    have hlhs_eq :
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
            ((1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4))) /
            (P1 * D1 * (P2 * D2)) * (lhs1Fin q x (n + 1) - lhs2Fin q x (n + 1)) -
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) / (P1 * P2) *
            (lhs1Fin q x n - lhs2Fin q x n) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) / (P1 * D1 * (P2 * D2)) *
          ((1 - q ^ (4 * n + 2)) * (1 - q ^ (4 * n + 4)) *
              (lhs1Fin q x (n + 1) - lhs2Fin q x (n + 1)) -
            D1 * D2 * (lhs1Fin q x n - lhs2Fin q x n)) := by
      field_simp [hxq_n, hqx_n, hxqn1, hqxn1]
    have hrhs_eq :
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) / (P1 * D1 * (P2 * D2)) *
            -(q ^ (2 * n + 1) * (x - 1) /
              (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) (n + 1))) =
          -q * (x - 1) * q ^ (2 * n) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
            (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) (n + 1) *
              (P1 * D1) * (P2 * D2)) := by
      rw [show q ^ (2 * n + 1) = q * q ^ (2 * n) by rw [pow_succ']]
      field_simp [hqn0, hqn1, hxq_n, hqx_n, hxqn1, hqxn1]
    exact eq_add_of_sub_eq' (hlhs_eq.trans (hlin.trans hrhs_eq))

end ConclusionQSeriesAlgebra

end Papers.arxiv_2602_14314
