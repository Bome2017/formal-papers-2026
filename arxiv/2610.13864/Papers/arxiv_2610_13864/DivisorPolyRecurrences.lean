module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.DivisorPolynomials

/-!
# Proper-Divisor Recurrences and Combinatorial Specializations

This module formalizes Theorem 3.5 (`\label{thm112}`, `\eqref{115}`–`\eqref{117}`) and the
combinatorial specializations and parenthesis-level recurrence of Remark 3.6 (`\label{corcom}`)
from Section 3 (`\label{sec:dfp}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael
Schmidt, *On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under
standard Lean axioms.

## Main declarations

* `smul_divisorPolyP_add_one_mul_zeta_sub_one`, `divisorPolyP_apply_eq_sum_properDivisors`,
  `divisorPolyP_apply_eq_mul_sum_properDivisors`: proper-divisor sum recurrences for $P(\cdot, x)$.
* `smul_divisorPolyQ_add_one_mul_zeta_sub_one`, `divisorPolyQ_apply_eq_sum_properDivisors`,
  `divisorPolyQ_apply_eq_mul_sum_properDivisors`: proper-divisor sum recurrences for $Q(\cdot, x)$.
* `divisorPolyP_add_one_mul_divisorPolyQ`,
  `divisorPolyP_apply_eq_sum_properDivisors_mul_divisorPolyQ`: convolution identity
  $(P(\cdot, x) + e) * Q(\cdot, x) = P(\cdot, x)$.
* `divisorPolyP_neg_two_apply`, `norm_divisorPolyP_neg_two_apply`, `divisorPolyP_neg_one`,
  `divisorPolyQ_zero`, `divisorPolyP_zero`, `divisorPolyQ_one_apply_of_two_le`,
  `sum_balancedDivisor_eq_one_of_two_le`, `divisorPolyP_one_apply`, `parenthesisLevelSeq`,
  `parenthesisLevelSeq_recurrence`: specializations at $x \in \{-2, -1, 0, 1\}$ and the
  parenthesis-level-$r$ recurrence.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 3
  (`\label{sec:dfp}`):
  * Theorem 3.5 (`\label{thm112}`, `\eqref{115}`, `\eqref{116}`, `\eqref{117}`):
    `smul_divisorPolyP_add_one_mul_zeta_sub_one`, `divisorPolyP_apply_eq_sum_properDivisors`,
    `divisorPolyP_apply_eq_mul_sum_properDivisors`, `smul_divisorPolyQ_add_one_mul_zeta_sub_one`,
    `divisorPolyQ_apply_eq_sum_properDivisors`, `divisorPolyQ_apply_eq_mul_sum_properDivisors`,
    `divisorPolyP_add_one_mul_divisorPolyQ`,
    `divisorPolyP_apply_eq_sum_properDivisors_mul_divisorPolyQ`.
  * Remark 3.6 (`\label{corcom}`): `divisorPolyP_neg_two_apply`, `norm_divisorPolyP_neg_two_apply`,
    `divisorPolyQ_zero`, `divisorPolyP_neg_one`, `divisorPolyP_neg_one_apply_of_two_le`,
    `divisorPolyQ_zero_apply_of_two_le`, `divisorPolyP_zero`, `divisorPolyQ_one`,
    `divisorPolyQ_one_apply_of_two_le`, `sum_balancedDivisor_eq_one_of_two_le`,
    `divisorPolyP_one_apply`, `parenthesisLevelSeq`, `parenthesisLevelSeq_one`,
    `parenthesisLevelSeq_apply_of_two_le`, `parenthesisLevelSeq_recurrence`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Nat
open scoped zeta Moebius Omega

private lemma sum_apply_finset {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → ArithmeticFunction R) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finset.sum_insert hnot, add_apply, ih]

/-! ### Sum-over-divisors and convolution relations -/

section SumOverDivisors

private lemma mul_zeta_sub_one_apply {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    (n : ℕ) : (f * ((ζ : ArithmeticFunction R) - 1)) n = ∑ d ∈ n.properDivisors, f d := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [mul_sub, mul_one, sub_apply, coe_mul_zeta_apply, ← Nat.cons_self_properDivisors hn0,
      Finset.sum_cons, add_sub_cancel_left]

private lemma complexCast_nonTrivialDivisor (j : ℕ) :
    (nonTrivialDivisor j : ArithmeticFunction ℂ) = ((ζ : ArithmeticFunction ℂ) - 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (nonTrivialInd : ArithmeticFunction ℂ) = (ζ : ArithmeticFunction ℂ) - 1 := by
      ext n; rcases n with _ | _ | n <;> simp
    rw [nonTrivialDivisor_def, _root_.pow_succ, natCoe_mul, ← nonTrivialDivisor_def, ih, h1,
      _root_.pow_succ]

/-- Convolution recurrence $(x \cdot P(\cdot, x) + e) * (\zeta - e) = P(\cdot, x)$ in
`ArithmeticFunction ℂ`. -/
theorem smul_divisorPolyP_add_one_mul_zeta_sub_one (x : ℂ) :
    (x • divisorPolyP x + 1) * ((ζ : ArithmeticFunction ℂ) - 1) = divisorPolyP x := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  set N := cardFactors n
  set u : ArithmeticFunction ℂ := (ζ : ArithmeticFunction ℂ) - 1
  set P_N : ArithmeticFunction ℂ := ∑ j ∈ Finset.Icc 1 N, x ^ (j - 1) • u ^ j
  have hPN : ∀ {d : ℕ}, d ≠ 0 → cardFactors d ≤ N → divisorPolyP x d = P_N d := by
    intro d _ hdN
    rw [divisorPolyP_apply, aeval_nonTrivialDivisorPoly, Finset.sum_subset
      (Finset.Icc_subset_Icc_right hdN), sum_apply_finset]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul, ← complexCast_nonTrivialDivisor, natCoe_apply, mul_comm]
    · intro j hj hnot
      rw [Finset.mem_Icc] at hj hnot
      simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt (by omega : cardFactors d < j)]
  have hconv : ((x • divisorPolyP x + 1) * u) n = ((x • P_N + 1) * u) n := by
    rw [mul_zeta_sub_one_apply, mul_zeta_sub_one_apply]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdvd, _⟩ := Nat.mem_properDivisors.mp hd
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)).ne'
    have hq0 : n / d ≠ 0 := right_ne_zero_of_mul (Nat.mul_div_cancel' hdvd ▸ hn0)
    have hmul := cardFactors_mul hd0 hq0
    rw [Nat.mul_div_cancel' hdvd] at hmul
    simp [hPN hd0 (by omega)]
  have halg : (x • P_N + 1) * u = P_N + x ^ N • u ^ (N + 1) := by
    rw [add_mul, one_mul]
    have hshift : (x • P_N) * u = ∑ k ∈ Finset.Icc 2 (N + 1), x ^ (k - 1) • u ^ k := by
      rw [smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_nbij' (· + 1) (· - 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ ↦ rfl) (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; omega) (fun j hj ↦ ?_)
      rw [smul_mul_assoc, ← _root_.pow_succ, smul_smul, ← _root_.pow_succ',
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1, add_tsub_cancel_right]
    have hsplit1 : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum1 : ∑ k ∈ Finset.Icc 1 (N + 1), x ^ (k - 1) • u ^ k =
        u + ∑ k ∈ Finset.Icc 2 (N + 1), x ^ (k - 1) • u ^ k := by
      rw [hsplit1, Finset.sum_insert (by simp), tsub_self, pow_zero, one_smul, pow_one]
    have hsum2 : ∑ k ∈ Finset.Icc 1 (N + 1), x ^ (k - 1) • u ^ k =
        x ^ N • u ^ (N + 1) + P_N := by
      rw [hsplit2, Finset.sum_insert (by simp), add_tsub_cancel_right]
    rw [hshift, add_comm, ← hsum1, hsum2, add_comm]
  have huN : (u ^ (N + 1)) n = 0 := by
    rw [← complexCast_nonTrivialDivisor, natCoe_apply,
      nonTrivialDivisor_eq_zero_of_cardFactors_lt (Nat.lt_succ_self N), Nat.cast_zero]
  rw [hconv, halg, add_apply, smul_apply, huN, smul_zero, add_zero, hPN hn0 le_rfl]

/-- Proper-divisor sum identity $P(n, x) = \sum_{d \mid n,\, d < n} (x\, P(d, x) + e(d))$. -/
theorem divisorPolyP_apply_eq_sum_properDivisors (x : ℂ) (n : ℕ) :
    divisorPolyP x n =
      ∑ d ∈ n.properDivisors, (x * divisorPolyP x d + (1 : ArithmeticFunction ℂ) d) := by
  have h := DFunLike.congr_fun (smul_divisorPolyP_add_one_mul_zeta_sub_one x) n
  rw [mul_zeta_sub_one_apply] at h
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Factored proper-divisor sum identity
$P(n, x) = x \sum_{d \mid n,\, d < n} (P(d, x) + e(d) / x)$ for $x \neq 0$. -/
theorem divisorPolyP_apply_eq_mul_sum_properDivisors {x : ℂ} (hx : x ≠ 0) (n : ℕ) :
    divisorPolyP x n =
      x * ∑ d ∈ n.properDivisors, (divisorPolyP x d + (1 : ArithmeticFunction ℂ) d / x) := by
  rw [divisorPolyP_apply_eq_sum_properDivisors, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_add, mul_div_cancel₀ _ hx]

/-- Convolution recurrence $((x - 1) \cdot Q(\cdot, x) + e) * (\zeta - e) = Q(\cdot, x)$ in
`ArithmeticFunction ℂ`. -/
theorem smul_divisorPolyQ_add_one_mul_zeta_sub_one (x : ℂ) :
    ((x - 1) • divisorPolyQ x + 1) * ((ζ : ArithmeticFunction ℂ) - 1) = divisorPolyQ x := by
  rw [← divisorPolyP_sub_one]
  exact smul_divisorPolyP_add_one_mul_zeta_sub_one (x - 1)

/-- Proper-divisor sum identity $Q(n, x) = \sum_{d \mid n,\, d < n} ((x - 1)\, Q(d, x) + e(d))$. -/
theorem divisorPolyQ_apply_eq_sum_properDivisors (x : ℂ) (n : ℕ) :
    divisorPolyQ x n =
      ∑ d ∈ n.properDivisors, ((x - 1) * divisorPolyQ x d + (1 : ArithmeticFunction ℂ) d) := by
  rw [← divisorPolyP_sub_one_apply]
  simpa only [divisorPolyP_sub_one_apply] using divisorPolyP_apply_eq_sum_properDivisors (x - 1) n

/-- Factored proper-divisor sum identity
$Q(n, x) = (x - 1) \sum_{d \mid n,\, d < n} (Q(d, x) + e(d) / (x - 1))$ for $x \neq 1$. -/
theorem divisorPolyQ_apply_eq_mul_sum_properDivisors {x : ℂ} (hx : x ≠ 1) (n : ℕ) :
    divisorPolyQ x n =
      (x - 1) *
        ∑ d ∈ n.properDivisors, (divisorPolyQ x d + (1 : ArithmeticFunction ℂ) d / (x - 1)) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [divisorPolyQ_apply_eq_sum_properDivisors, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_add, mul_div_cancel₀ _ hx1]

private lemma one_sub_smul_zeta_sub_one_mul_divisorPolyP (y : ℂ) :
    (1 - y • ((ζ : ArithmeticFunction ℂ) - 1)) * divisorPolyP y =
      (ζ : ArithmeticFunction ℂ) - 1 := by
  set u : ArithmeticFunction ℂ := (ζ : ArithmeticFunction ℂ) - 1
  calc
    (1 - y • u) * divisorPolyP y = divisorPolyP y - (y • divisorPolyP y) * u := by
      rw [sub_mul, one_mul, smul_mul_assoc, mul_comm u (divisorPolyP y), smul_mul_assoc]
    _ = ((y • divisorPolyP y + 1) * u) - (y • divisorPolyP y) * u := by
      rw [smul_divisorPolyP_add_one_mul_zeta_sub_one]
    _ = u := by ring

/-- Dirichlet convolution factorization $(P(\cdot, x) + e) * Q(\cdot, x) = P(\cdot, x)$ in
`ArithmeticFunction ℂ`. -/
theorem divisorPolyP_add_one_mul_divisorPolyQ (x : ℂ) :
    (divisorPolyP x + 1) * divisorPolyQ x = divisorPolyP x := by
  set u : ArithmeticFunction ℂ := (ζ : ArithmeticFunction ℂ) - 1
  have hunit : IsUnit (1 - x • u) := by
    rw [isUnit_iff_isUnit_apply_one, isUnit_iff_ne_zero]; simp [u]
  refine hunit.mul_left_cancel ?_
  have hP := one_sub_smul_zeta_sub_one_mul_divisorPolyP x
  have hQ : (1 - (x - 1) • u) * divisorPolyQ x = u := by
    rw [← divisorPolyP_sub_one]; exact one_sub_smul_zeta_sub_one_mul_divisorPolyP (x - 1)
  have hshift : (1 - x • u) * (divisorPolyP x + 1) = 1 - (x - 1) • u := by
    rw [mul_add, mul_one, hP, sub_smul, one_smul]; simp only [u]; abel
  rw [← mul_assoc, hshift, hQ, hP]

/-- Proper-divisor convolution identity
$P(n, x) = \sum_{d \mid n,\, d < n} (P(d, x) + e(d))\, Q(n / d, x)$. -/
theorem divisorPolyP_apply_eq_sum_properDivisors_mul_divisorPolyQ (x : ℂ) (n : ℕ) :
    divisorPolyP x n =
      ∑ d ∈ n.properDivisors,
        (divisorPolyP x d + (1 : ArithmeticFunction ℂ) d) * divisorPolyQ x (n / d) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · conv_lhs => rw [← divisorPolyP_add_one_mul_divisorPolyQ x]
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d q ↦ (divisorPolyP x + 1) d * divisorPolyQ x q),
      ← Nat.cons_self_properDivisors hn0, Finset.sum_cons,
      Nat.div_self (Nat.pos_of_ne_zero hn0)]
    simp

end SumOverDivisors

/-! ### Combinatorial specializations and parenthesis-level recurrence -/

section CombinatorialSpecializations

/-- At $x = -2$ and $n \ge 1$,
$P(n, -2) = (-1)^{\Omega(n) + 1} \sum_{j=1}^{\Omega(n)} b_j(n)$. -/
theorem divisorPolyP_neg_two_apply {n : ℕ} (hn : 1 ≤ n) :
    divisorPolyP (-2) n =
      (-1 : ℂ) ^ (cardFactors n + 1) *
        ∑ j ∈ Finset.Icc 1 (cardFactors n), (sqfreeNonTrivialDivisor j n : ℂ) := by
  rw [show (-2 : ℂ) = -1 - 1 by norm_num, divisorPolyP_sub_one_apply, divisorPolyQ_apply,
    aeval_balancedDivisorPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  rw [balancedDivisor_apply_eq_sign_mul_card hn j, ← sqfreeNonTrivialDivisor_apply_eq_card]
  push_cast
  have hpow : (-1 : ℂ) ^ (j + cardFactors n) * (-1 : ℂ) ^ (j - 1) =
      (-1 : ℂ) ^ (cardFactors n + 1) := by
    rw [← pow_add, show (j + cardFactors n) + (j - 1) = 2 * (j - 1) + (cardFactors n + 1) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  linear_combination (sqfreeNonTrivialDivisor j n : ℂ) * hpow

/-- At $x = -2$ and $n \ge 1$, $\lVert P(n, -2) \rVert = \sum_{j=1}^{\Omega(n)} b_j(n)$ counts all
ordered factorizations of $n$ into squarefree integers $\ge 2$. -/
theorem norm_divisorPolyP_neg_two_apply {n : ℕ} (hn : 1 ≤ n) :
    ‖divisorPolyP (-2) n‖ =
      ∑ j ∈ Finset.Icc 1 (cardFactors n), (sqfreeNonTrivialDivisor j n : ℝ) := by
  rw [divisorPolyP_neg_two_apply hn, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 (cardFactors n), sqfreeNonTrivialDivisor j n :=
    Finset.sum_nonneg fun j _ ↦ by rw [sqfreeNonTrivialDivisor_apply]; exact abs_nonneg _
  rw [← Int.cast_sum, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hsum_nonneg),
    Int.cast_sum]

/-- At $x = 0$, $Q(\cdot, 0) = e - \mu$ in `ArithmeticFunction ℂ`. -/
theorem divisorPolyQ_zero : divisorPolyQ 0 = 1 - (μ : ArithmeticFunction ℂ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · have haeval : Polynomial.aeval (0 : ℂ) (balancedDivisorPoly n) =
        ((balancedDivisorPoly n).coeff 0 : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rw [divisorPolyQ_apply, haeval, coeff_balancedDivisorPoly, zero_add,
      balancedDivisor_eq_one_sub_moebius_pow, pow_one, sub_apply, sub_apply, Int.cast_sub,
      intCoe_apply]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1]

/-- At $x = -1$, $P(\cdot, -1) = e - \mu$ in `ArithmeticFunction ℂ`. -/
theorem divisorPolyP_neg_one : divisorPolyP (-1) = 1 - (μ : ArithmeticFunction ℂ) := by
  rw [show (-1 : ℂ) = 0 - 1 by ring, divisorPolyP_sub_one, divisorPolyQ_zero]

/-- For $n \ge 2$, $P(n, -1) = -\mu(n)$. -/
theorem divisorPolyP_neg_one_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    divisorPolyP (-1) n = -(μ n : ℂ) := by
  rw [divisorPolyP_neg_one, sub_apply, one_apply_ne (by omega), zero_sub, intCoe_apply]

/-- For $n \ge 2$, $Q(n, 0) = -\mu(n)$. -/
theorem divisorPolyQ_zero_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    divisorPolyQ 0 n = -(μ n : ℂ) := by
  rw [divisorPolyQ_zero, sub_apply, one_apply_ne (by omega), zero_sub, intCoe_apply]

/-- At $x = 0$, $P(\cdot, 0) = \zeta - e$ in `ArithmeticFunction ℂ`. -/
theorem divisorPolyP_zero : divisorPolyP 0 = (ζ : ArithmeticFunction ℂ) - 1 := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp
  · have haeval : Polynomial.aeval (0 : ℂ) (nonTrivialDivisorPoly (m + 2)) =
        ((nonTrivialDivisorPoly (m + 2)).coeff 0 : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    rw [divisorPolyP_apply, haeval, coeff_nonTrivialDivisorPoly, zero_add, nonTrivialDivisor_one,
      nonTrivialInd_apply, ite_eq_left (by omega), sub_apply, natCoe_apply,
      zeta_apply_ne (by omega), one_apply_ne (by omega)]
    simp

/-- At $x = 1$, $Q(\cdot, 1) = \zeta - e$ in `ArithmeticFunction ℂ`. -/
theorem divisorPolyQ_one : divisorPolyQ 1 = (ζ : ArithmeticFunction ℂ) - 1 := by
  rw [← divisorPolyP_sub_one, sub_self, divisorPolyP_zero]

/-- For $n \ge 2$, $Q(n, 1) = 1$. -/
theorem divisorPolyQ_one_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) : divisorPolyQ 1 n = 1 := by
  rw [divisorPolyQ_one, sub_apply, natCoe_apply, zeta_apply_ne (by omega),
    one_apply_ne (by omega)]
  simp

/-- For $n \ge 2$, $\sum_{j=1}^{\Omega(n)} c_j^{(-j)}(n) = 1$. -/
theorem sum_balancedDivisor_eq_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (cardFactors n), balancedDivisor j n = 1 := by
  have h := divisorPolyQ_one_apply_of_two_le hn
  rw [divisorPolyQ_apply, aeval_balancedDivisorPoly] at h
  simp only [one_pow, mul_one, ← Int.cast_sum] at h
  exact_mod_cast h

/-- At $x = 1$, $P(n, 1) = \sum_{j=1}^{\Omega(n)} c_j(n)$ counts all ordered factorizations of $n$
into integers $\ge 2$. -/
theorem divisorPolyP_one_apply (n : ℕ) :
    divisorPolyP 1 n = ∑ j ∈ Finset.Icc 1 (cardFactors n), (nonTrivialDivisor j n : ℂ) := by
  rw [divisorPolyP_apply, aeval_nonTrivialDivisorPoly]; simp

/-- The parenthesis-level-$r$ sequence $a_r(n) = P(n, r) + e(n) / r$ for $r \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
noncomputable def parenthesisLevelSeq (r : ℂ) (n : ℕ) : ℂ :=
  divisorPolyP r n + (1 : ArithmeticFunction ℂ) n / r

/-- Definitional unfolding of `parenthesisLevelSeq`. -/
theorem parenthesisLevelSeq_def :
    parenthesisLevelSeq = fun r n ↦ divisorPolyP r n + (1 : ArithmeticFunction ℂ) n / r := by rfl

@[simp, grind =] theorem parenthesisLevelSeq_apply (r : ℂ) (n : ℕ) :
    parenthesisLevelSeq r n = divisorPolyP r n + (1 : ArithmeticFunction ℂ) n / r := by rfl

/-- Initial value $a_r(1) = 1 / r$ of `parenthesisLevelSeq`. -/
theorem parenthesisLevelSeq_one (r : ℂ) : parenthesisLevelSeq r 1 = 1 / r := by simp

/-- Proper-divisor recurrence $a_r(n) = r \sum_{d \mid n,\, d < n} a_r(d)$ for $r \neq 0$ and
$n \ge 2$. -/
theorem parenthesisLevelSeq_apply_of_two_le {r : ℂ} (hr : r ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    parenthesisLevelSeq r n = r * ∑ d ∈ n.properDivisors, parenthesisLevelSeq r d := by
  rw [parenthesisLevelSeq_apply, one_apply_ne (by omega), zero_div, add_zero,
    divisorPolyP_apply_eq_mul_sum_properDivisors hr n]
  rfl

/-- Combined initial condition and proper-divisor recurrence for `parenthesisLevelSeq r` when
$r \neq 0$. -/
theorem parenthesisLevelSeq_recurrence {r : ℂ} (hr : r ≠ 0) :
    parenthesisLevelSeq r 1 = 1 / r ∧
      ∀ n, 2 ≤ n → parenthesisLevelSeq r n = r * ∑ d ∈ n.properDivisors, parenthesisLevelSeq r d :=
  ⟨parenthesisLevelSeq_one r, fun _ hn ↦ parenthesisLevelSeq_apply_of_two_le hr hn⟩

end CombinatorialSpecializations


end Papers.arxiv_2610_13864
