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
public import Papers.arxiv_2610_13864.OrderedBellPolynomials
public import Papers.arxiv_2610_13864.SumSystemCounting

/-!
# Squarefree Divisor Polynomials, Ordered Bell Specialization, and Root Symmetry

This module formalizes Theorem 4.2 (`\label{thm115}`), Remark 4.3, and Corollary 4.4 from
Section 4 (`\label{sec:Bell}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael
Schmidt, *On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under
standard Lean axioms.

## Main declarations

* `nonTrivialDivisorPoly_of_squarefree`, `balancedDivisorPoly_of_squarefree`,
  `X_mul_nonTrivialDivisorPoly_of_squarefree`, `X_mul_balancedDivisorPoly_of_squarefree`,
  `divisorPolyP_apply_of_squarefree`, `divisorPolyQ_apply_of_squarefree`,
  `mul_divisorPolyP_apply_of_squarefree`, `mul_divisorPolyQ_apply_of_squarefree`: identification of
  $P(n, x)$ and $Q(n, x)$ with ordered Bell polynomials for squarefree $n$.
* `sumSystemCount_apply_of_squarefree`: double-Stirling formula for $\mathcal{N}_m(n)$ at
  squarefree $n$.
* `divisorPolyP_sub_half_of_squarefree`, `divisorPolyQ_add_half_of_squarefree`,
  `divisorPolyP_neg_half_add_eq_zero_iff_of_squarefree`,
  `divisorPolyQ_half_add_eq_zero_iff_of_squarefree`,
  `not_divisorPolyP_six_pointSymmetric_pos_half`,
  `not_divisorPolyQ_six_pointSymmetric_neg_half`: Tanny–Kellner functional equations, repaired
  root point-symmetry around $-1/2$ and $1/2$, and squarefree counterexample at $n = 6$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 4
  (`\label{sec:Bell}`):
  * Theorem 4.2 (`\label{thm115}`): `nonTrivialDivisorPoly_of_squarefree`,
    `balancedDivisorPoly_of_squarefree`, `X_mul_nonTrivialDivisorPoly_of_squarefree`,
    `X_mul_balancedDivisorPoly_of_squarefree`, `divisorPolyP_apply_of_squarefree`,
    `divisorPolyQ_apply_of_squarefree`, `mul_divisorPolyP_apply_of_squarefree`,
    `mul_divisorPolyQ_apply_of_squarefree`.
  * Remark 4.3: `sumSystemCount_apply_of_squarefree`.
  * Corollary 4.4: `divisorPolyP_eq_zpow_mul_neg_one_sub_of_squarefree`,
    `divisorPolyQ_eq_zpow_mul_divisorPolyP_neg_of_squarefree`,
    `divisorPolyQ_eq_zpow_mul_one_sub_of_squarefree`, `divisorPolyP_sub_half_of_squarefree`,
    `divisorPolyQ_add_half_of_squarefree`, `divisorPolyP_eq_pow_mul_neg_one_sub_of_squarefree`,
    `divisorPolyQ_eq_pow_mul_divisorPolyP_neg_of_squarefree`,
    `divisorPolyQ_eq_pow_mul_one_sub_of_squarefree`,
    `divisorPolyP_sub_half_of_squarefree_of_two_le`,
    `divisorPolyQ_add_half_of_squarefree_of_two_le`,
    `divisorPolyP_eq_zero_iff_neg_one_sub_of_squarefree`,
    `divisorPolyP_neg_half_add_eq_zero_iff_of_squarefree`,
    `divisorPolyQ_eq_zero_iff_one_sub_of_squarefree`,
    `divisorPolyQ_half_add_eq_zero_iff_of_squarefree`,
    `not_divisorPolyP_six_pointSymmetric_pos_half`,
    `not_divisorPolyQ_six_pointSymmetric_neg_half`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset

/-! ### 1. Identification with ordered Bell (Fubini) polynomials -/

section OrderedBellIdentification

/-- For every squarefree integer $n$, the integer generating polynomial `nonTrivialDivisorPoly n`
coincides with the reduced ordered Bell polynomial `reducedFubiniPoly (ω n)`. -/
theorem nonTrivialDivisorPoly_of_squarefree {n : ℕ} (hn : Squarefree n) :
    nonTrivialDivisorPoly n = reducedFubiniPoly (cardDistinctFactors n) := by
  ext k
  rw [coeff_nonTrivialDivisorPoly, nonTrivialDivisor_apply_of_squarefree hn,
    coeff_reducedFubiniPoly, Nat.cast_mul]

/-- For every squarefree integer $n$, `balancedDivisorPoly n` equals the unitary shift
`(reducedFubiniPoly (ω n)).comp (X - 1)` in $\mathbb{Z}[X]$. -/
theorem balancedDivisorPoly_of_squarefree {n : ℕ} (hn : Squarefree n) :
    balancedDivisorPoly n =
      (reducedFubiniPoly (cardDistinctFactors n)).comp (Polynomial.X - 1) := by
  rw [← comp_X_sub_one_nonTrivialDivisorPoly, nonTrivialDivisorPoly_of_squarefree hn]

/-- For every squarefree integer $n$, `X * nonTrivialDivisorPoly n` equals the ordered Bell
polynomial `fubiniPoly (ω n)` in $\mathbb{Z}[X]$. -/
theorem X_mul_nonTrivialDivisorPoly_of_squarefree {n : ℕ} (hn : Squarefree n) :
    Polynomial.X * nonTrivialDivisorPoly n = fubiniPoly (cardDistinctFactors n) := by
  rw [nonTrivialDivisorPoly_of_squarefree hn, X_mul_reducedFubiniPoly]

/-- For every squarefree integer $n$, `X * balancedDivisorPoly n` equals the signed ordered Bell
polynomial `signedFubiniPoly (ω n)` in $\mathbb{Z}[X]$. -/
theorem X_mul_balancedDivisorPoly_of_squarefree {n : ℕ} (hn : Squarefree n) :
    Polynomial.X * balancedDivisorPoly n =
      signedFubiniPoly (cardDistinctFactors n) := by
  ext k
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, coeff_signedFubiniPoly]; simp
  | succ j =>
    rw [Polynomial.coeff_X_mul, coeff_balancedDivisorPoly,
      balancedDivisor_apply_of_squarefree hn, coeff_signedFubiniPoly]
    by_cases hj : j + 1 ≤ cardDistinctFactors n
    · rw [ite_eq_left ⟨by omega, hj⟩]
      have hexp : j + 1 + cardDistinctFactors n =
          (cardDistinctFactors n - (j + 1)) + 2 * (j + 1) := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    · rw [ite_eq_right (fun h ↦ hj h.2), Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$, $P(n, x)$ evaluates the reduced
ordered Bell polynomial $f_{\omega(n)}(x)$. -/
theorem divisorPolyP_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    divisorPolyP x n =
      Polynomial.aeval x (reducedFubiniPoly (cardDistinctFactors n)) := by
  rw [divisorPolyP_apply, nonTrivialDivisorPoly_of_squarefree hn]

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$, $Q(n, x)$ evaluates the shifted
reduced ordered Bell polynomial $f_{\omega(n)}(x - 1)$. -/
theorem divisorPolyQ_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    divisorPolyQ x n =
      Polynomial.aeval (x - 1) (reducedFubiniPoly (cardDistinctFactors n)) := by
  rw [← divisorPolyP_sub_one_apply, divisorPolyP_apply_of_squarefree hn]

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$, $x\,P(n, x) = F_{\omega(n)}(x)$. -/
theorem mul_divisorPolyP_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    x * divisorPolyP x n = Polynomial.aeval x (fubiniPoly (cardDistinctFactors n)) := by
  rw [divisorPolyP_apply, ← X_mul_nonTrivialDivisorPoly_of_squarefree hn, map_mul,
    Polynomial.aeval_X]

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$, $x\,Q(n, x) = F_{\omega(n)}^-(x)$. -/
theorem mul_divisorPolyQ_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    x * divisorPolyQ x n =
      Polynomial.aeval x (signedFubiniPoly (cardDistinctFactors n)) := by
  rw [divisorPolyQ_apply, ← X_mul_balancedDivisorPoly_of_squarefree hn, map_mul,
    Polynomial.aeval_X]

end OrderedBellIdentification

/-! ### 2. Sum-system enumeration at squarefree integers -/

section SquarefreeSumSystems

private lemma sum_nonTrivialDivisor_eq_sum_balancedDivisor {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ L ∈ Finset.Icc 1 (cardFactors n),
        ((m.factorial * (L - 1).stirlingSecond (m - 1) * nonTrivialDivisor L n : ℕ) : ℤ)) =
      ∑ L ∈ Finset.Icc 1 (cardFactors n),
        (m.factorial : ℤ) * (L.stirlingSecond m : ℤ) * balancedDivisor L n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, Nat.cast_mul]
  have hlhs :
      (∑ L ∈ Finset.Icc 1 (cardFactors n),
          ((m' + 1).factorial : ℤ) * ((L - 1).stirlingSecond m' : ℤ) *
            (nonTrivialDivisor L n : ℤ)) =
        (m' + 1 : ℤ) * ∑ k ∈ Finset.range (m' + 1),
          (-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ) *
            Polynomial.aeval (k : ℤ) (nonTrivialDivisorPoly n) := by
    have hterm : ∀ L ∈ Finset.Icc 1 (cardFactors n),
        ((m' + 1).factorial : ℤ) * ((L - 1).stirlingSecond m' : ℤ) *
            (nonTrivialDivisor L n : ℤ) =
          (m' + 1 : ℤ) * ∑ k ∈ Finset.range (m' + 1),
            (-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ) *
              ((nonTrivialDivisor L n : ℤ) * (k : ℤ) ^ (L - 1)) := fun L _ ↦ by
      have hfac : ((m' + 1).factorial : ℤ) * ((L - 1).stirlingSecond m' : ℤ) =
          (m' + 1 : ℤ) * ((m'.factorial : ℤ) * ((L - 1).stirlingSecond m' : ℤ)) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, factorial_mul_stirlingSecond_eq_sum (L - 1) m', mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [aeval_nonTrivialDivisorPoly, Finset.mul_sum]
  have hshift : ∀ k : ℕ, Polynomial.aeval (k : ℤ) (nonTrivialDivisorPoly n) =
      Polynomial.aeval ((k + 1 : ℕ) : ℤ) (balancedDivisorPoly n) := fun k ↦ by
    rw [← comp_X_sub_one_nonTrivialDivisorPoly, Polynomial.aeval_comp]; simp
  rw [hlhs]
  simp_rw [hshift, aeval_balancedDivisorPoly, Int.cast_id, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
  have hinner :
      (∑ k ∈ Finset.range (m' + 1), (m' + 1 : ℤ) * ((-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ) *
          (balancedDivisor L n * ((k + 1 : ℕ) : ℤ) ^ (L - 1)))) =
        (∑ j ∈ Finset.range (m' + 1 + 1),
          (-1 : ℤ) ^ (m' + 1 - j) * ((m' + 1).choose j : ℤ) * (j : ℤ) ^ L) *
          balancedDivisor L n := by
    rw [Finset.sum_range_succ' _ (m' + 1), Nat.cast_zero, zero_pow (by omega : L ≠ 0), mul_zero,
      add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have habsorb : (m' + 1 : ℤ) * (m'.choose k : ℤ) =
        ((m' + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m' k
    have hpowL : ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) ^ (L - 1) = ((k + 1 : ℕ) : ℤ) ^ L := by
      rw [← _root_.pow_succ', Nat.sub_add_cancel hL1]
    rw [Nat.succ_sub_succ_eq_sub]
    linear_combination (-1 : ℤ) ^ (m' - k) * balancedDivisor L n *
      (((k + 1 : ℕ) : ℤ) ^ (L - 1) * habsorb + ((m' + 1).choose (k + 1) : ℤ) * hpowL)
  rw [hinner, ← factorial_mul_stirlingSecond_eq_sum L (m' + 1)]

/-- For every squarefree integer $n$ and every $m \in \mathbb{N}$, the number $\mathcal{N}_m(n)$ of
non-trivial $m$-part sum systems for $n$ is given by
$$\mathcal{N}_m(n) =
m! \sum_{L=0}^{\omega(n)} (-1)^{\omega(n) + L}\, L!\, S(L, m)\, S(\omega(n), L).$$ -/
theorem sumSystemCount_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (m : ℕ) :
    (sumSystemCount m n : ℤ) =
      (m.factorial : ℤ) *
        ∑ L ∈ Finset.range (cardDistinctFactors n + 1),
          (-1 : ℤ) ^ (cardDistinctFactors n + L) *
            (L.factorial * L.stirlingSecond m *
              (cardDistinctFactors n).stirlingSecond L : ℤ) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne_zero
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [sumSystemCount_apply_one, ite_eq_left rfl, cardDistinctFactors_one]; simp
    · have hemp : sumSystems 0 n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        rw [mem_sumSystems_iff, isSumSystem_iff] at hA
        have hprod := hA.2.2
        simp only [Finset.univ_eq_empty, Finset.prod_empty] at hprod
        omega
      have hω1 : 1 ≤ cardDistinctFactors n := by
        rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]
        exact cardFactors_pos_iff_one_lt.mpr hn2
      rw [sumSystemCount_apply, hemp, Finset.card_empty, Nat.cast_zero]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun L _ ↦ ?_
      rcases eq_or_ne L 0 with rfl | hL0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hω1
        rw [hk, Nat.stirlingSecond_succ_zero]; simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL0
        rw [Nat.stirlingSecond_succ_zero]; simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have homega : cardDistinctFactors n = cardFactors n :=
      (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn
    rw [sumSystemCount_apply_eq_sum_nonTrivialDivisor hm1, Nat.cast_sum,
      sum_nonTrivialDivisor_eq_sum_balancedDivisor hm1, ← homega]
    have hsplit : Finset.range (cardDistinctFactors n + 1) =
        insert 0 (Finset.Icc 1 (cardDistinctFactors n)) := by
      ext L; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      Nat.stirlingSecond_eq_zero_of_lt (Nat.pos_of_ne_zero hm0)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [balancedDivisor_apply_of_squarefree hn, add_comm L (cardDistinctFactors n)]; ring

end SquarefreeSumSystems

/-! ### 3. Tanny–Kellner symmetry and root point-symmetry -/

section TannyKellnerSymmetry

private lemma one_le_cardDistinctFactors_of_squarefree_of_two_le {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) : 1 ≤ cardDistinctFactors n := by
  rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]
  exact cardFactors_pos_iff_one_lt.mpr hn2

private lemma zpow_cardDistinctFactors_sub_one {n : ℕ} (hω : 1 ≤ cardDistinctFactors n) :
    (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) = (-1 : ℂ) ^ (cardDistinctFactors n - 1) := by
  have hexp : ((cardDistinctFactors n : ℤ) - 1) = ((cardDistinctFactors n - 1 : ℕ) : ℤ) := by
    omega
  rw [hexp, zpow_natCast]

/-- For every squarefree integer $n \ge 2$ and $x \in \mathbb{C}$,
$P(n, x) = (-1)^{\omega(n) - 1} P(n, -1 - x)$. -/
theorem divisorPolyP_eq_pow_mul_neg_one_sub_of_squarefree {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) (x : ℂ) :
    divisorPolyP x n =
      (-1 : ℂ) ^ (cardDistinctFactors n - 1) * divisorPolyP (-1 - x) n := by
  have hω := one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2
  rw [divisorPolyP_apply_of_squarefree hn, divisorPolyP_apply_of_squarefree hn,
    aeval_neg_one_sub_reducedFubiniPoly hω, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$,
$P(n, x) = (-1)^{\omega(n) - 1} P(n, -1 - x)$ with integer exponent $(\omega(n) : \mathbb{Z}) - 1$
(valid including $n = 1$). -/
theorem divisorPolyP_eq_zpow_mul_neg_one_sub_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    divisorPolyP x n =
      (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) * divisorPolyP (-1 - x) n := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne_zero) with rfl | hn2
  · simp [divisorPolyP_apply]
  · rw [divisorPolyP_eq_pow_mul_neg_one_sub_of_squarefree hn hn2 x,
      zpow_cardDistinctFactors_sub_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$,
$Q(n, x) = (-1)^{\omega(n) - 1} P(n, -x)$ with integer exponent $(\omega(n) : \mathbb{Z}) - 1$. -/
theorem divisorPolyQ_eq_zpow_mul_divisorPolyP_neg_of_squarefree {n : ℕ} (hn : Squarefree n)
    (x : ℂ) :
    divisorPolyQ x n =
      (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) * divisorPolyP (-x) n := by
  rw [← divisorPolyP_sub_one_apply,
    divisorPolyP_eq_zpow_mul_neg_one_sub_of_squarefree hn (x - 1),
    show (-1 - (x - 1) : ℂ) = -x by ring]

/-- For every squarefree integer $n \ge 2$ and $x \in \mathbb{C}$,
$Q(n, x) = (-1)^{\omega(n) - 1} P(n, -x)$. -/
theorem divisorPolyQ_eq_pow_mul_divisorPolyP_neg_of_squarefree {n : ℕ} (hn : Squarefree n)
    (hn2 : 2 ≤ n) (x : ℂ) :
    divisorPolyQ x n = (-1 : ℂ) ^ (cardDistinctFactors n - 1) * divisorPolyP (-x) n := by
  rw [divisorPolyQ_eq_zpow_mul_divisorPolyP_neg_of_squarefree hn,
    zpow_cardDistinctFactors_sub_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- For every squarefree integer $n$ and $x \in \mathbb{C}$,
$Q(n, x) = (-1)^{\omega(n) - 1} Q(n, 1 - x)$ with integer exponent
$(\omega(n) : \mathbb{Z}) - 1$. -/
theorem divisorPolyQ_eq_zpow_mul_one_sub_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    divisorPolyQ x n =
      (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) * divisorPolyQ (1 - x) n := by
  rw [divisorPolyQ_eq_zpow_mul_divisorPolyP_neg_of_squarefree hn,
    show (-x : ℂ) = 1 - x - 1 by ring, divisorPolyP_sub_one_apply]

/-- For every squarefree integer $n \ge 2$ and $x \in \mathbb{C}$,
$Q(n, x) = (-1)^{\omega(n) - 1} Q(n, 1 - x)$. -/
theorem divisorPolyQ_eq_pow_mul_one_sub_of_squarefree {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n)
    (x : ℂ) :
    divisorPolyQ x n = (-1 : ℂ) ^ (cardDistinctFactors n - 1) * divisorPolyQ (1 - x) n := by
  rw [divisorPolyQ_eq_zpow_mul_one_sub_of_squarefree hn,
    zpow_cardDistinctFactors_sub_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- Centered functional equation
$P(n, x - \frac{1}{2}) = (-1)^{\omega(n) - 1} P(n, -x - \frac{1}{2})$ for every squarefree integer
$n$ and $x \in \mathbb{C}$, with integer exponent $(\omega(n) : \mathbb{Z}) - 1$. -/
theorem divisorPolyP_sub_half_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    divisorPolyP (x - 1 / 2) n =
      (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) * divisorPolyP (-x - 1 / 2) n := by
  rw [divisorPolyP_eq_zpow_mul_neg_one_sub_of_squarefree hn (x - 1 / 2),
    show (-1 - (x - 1 / 2) : ℂ) = -x - 1 / 2 by ring]

/-- Centered functional equation
$P(n, x - \frac{1}{2}) = (-1)^{\omega(n) - 1} P(n, -x - \frac{1}{2})$ for every squarefree integer
$n \ge 2$ and $x \in \mathbb{C}$. -/
theorem divisorPolyP_sub_half_of_squarefree_of_two_le {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n)
    (x : ℂ) :
    divisorPolyP (x - 1 / 2) n =
      (-1 : ℂ) ^ (cardDistinctFactors n - 1) * divisorPolyP (-x - 1 / 2) n := by
  rw [divisorPolyP_sub_half_of_squarefree hn,
    zpow_cardDistinctFactors_sub_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- Centered functional equation
$Q(n, x + \frac{1}{2}) = (-1)^{\omega(n) - 1} Q(n, -x + \frac{1}{2})$ for every squarefree integer
$n$ and $x \in \mathbb{C}$, with integer exponent $(\omega(n) : \mathbb{Z}) - 1$. -/
theorem divisorPolyQ_add_half_of_squarefree {n : ℕ} (hn : Squarefree n) (x : ℂ) :
    divisorPolyQ (x + 1 / 2) n =
      (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) * divisorPolyQ (-x + 1 / 2) n := by
  rw [divisorPolyQ_eq_zpow_mul_one_sub_of_squarefree hn (x + 1 / 2),
    show (1 - (x + 1 / 2) : ℂ) = -x + 1 / 2 by ring]

/-- Centered functional equation
$Q(n, x + \frac{1}{2}) = (-1)^{\omega(n) - 1} Q(n, -x + \frac{1}{2})$ for every squarefree integer
$n \ge 2$ and $x \in \mathbb{C}$. -/
theorem divisorPolyQ_add_half_of_squarefree_of_two_le {n : ℕ} (hn : Squarefree n) (hn2 : 2 ≤ n)
    (x : ℂ) :
    divisorPolyQ (x + 1 / 2) n =
      (-1 : ℂ) ^ (cardDistinctFactors n - 1) * divisorPolyQ (-x + 1 / 2) n := by
  rw [divisorPolyQ_add_half_of_squarefree hn,
    zpow_cardDistinctFactors_sub_one (one_le_cardDistinctFactors_of_squarefree_of_two_le hn hn2)]

/-- For every squarefree integer $n$, the complex zeros of $P(n, \cdot)$ are invariant under the
reflection $z \mapsto -1 - z$ across $-\frac{1}{2}$:
$P(n, z) = 0 \iff P(n, -1 - z) = 0$. -/
theorem divisorPolyP_eq_zero_iff_neg_one_sub_of_squarefree {n : ℕ} (hn : Squarefree n) (z : ℂ) :
    divisorPolyP z n = 0 ↔ divisorPolyP (-1 - z) n = 0 := by
  have hunit : (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) ≠ 0 :=
    zpow_ne_zero _ (by norm_num)
  rw [divisorPolyP_eq_zpow_mul_neg_one_sub_of_squarefree hn z, mul_eq_zero]
  simp [hunit]

/-- Centered form of the point-symmetry of the zeros of $P(n, \cdot)$ around $-\frac{1}{2}$ for
squarefree $n$: $P(n, -\frac{1}{2} + z) = 0 \iff P(n, -\frac{1}{2} - z) = 0$. -/
theorem divisorPolyP_neg_half_add_eq_zero_iff_of_squarefree {n : ℕ} (hn : Squarefree n) (z : ℂ) :
    divisorPolyP (-1 / 2 + z) n = 0 ↔ divisorPolyP (-1 / 2 - z) n = 0 := by
  rw [divisorPolyP_eq_zero_iff_neg_one_sub_of_squarefree hn (-1 / 2 + z),
    show (-1 - (-1 / 2 + z) : ℂ) = -1 / 2 - z by ring]

/-- For every squarefree integer $n$, the complex zeros of $Q(n, \cdot)$ are invariant under the
reflection $z \mapsto 1 - z$ across $\frac{1}{2}$:
$Q(n, z) = 0 \iff Q(n, 1 - z) = 0$. -/
theorem divisorPolyQ_eq_zero_iff_one_sub_of_squarefree {n : ℕ} (hn : Squarefree n) (z : ℂ) :
    divisorPolyQ z n = 0 ↔ divisorPolyQ (1 - z) n = 0 := by
  have hunit : (-1 : ℂ) ^ ((cardDistinctFactors n : ℤ) - 1) ≠ 0 :=
    zpow_ne_zero _ (by norm_num)
  rw [divisorPolyQ_eq_zpow_mul_one_sub_of_squarefree hn z, mul_eq_zero]
  simp [hunit]

/-- Centered form of the point-symmetry of the zeros of $Q(n, \cdot)$ around $\frac{1}{2}$ for
squarefree $n$: $Q(n, \frac{1}{2} + z) = 0 \iff Q(n, \frac{1}{2} - z) = 0$. -/
theorem divisorPolyQ_half_add_eq_zero_iff_of_squarefree {n : ℕ} (hn : Squarefree n) (z : ℂ) :
    divisorPolyQ (1 / 2 + z) n = 0 ↔ divisorPolyQ (1 / 2 - z) n = 0 := by
  rw [divisorPolyQ_eq_zero_iff_one_sub_of_squarefree hn (1 / 2 + z),
    show (1 - (1 / 2 + z) : ℂ) = 1 / 2 - z by ring]

/-- The natural number $6 = 2 \cdot 3$ is squarefree. -/
theorem squarefree_6 : Squarefree (6 : ℕ) :=
  (Nat.squarefree_mul (by decide : (2 : ℕ).Coprime 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

/-- The squarefree natural number $6 = 2 \cdot 3$ has exactly $2$ distinct prime factors. -/
theorem cardDistinctFactors_6 : cardDistinctFactors 6 = 2 := by
  rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree (by norm_num)).mpr squarefree_6,
    show (6 : ℕ) = 2 * 3 from rfl, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

private lemma reducedFubiniPoly_two_aeval (z : ℂ) :
    Polynomial.aeval z (reducedFubiniPoly 2) = 1 + 2 * z := by
  rw [aeval_reducedFubiniPoly]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hs1 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 2 2 = 1 := by decide
  rw [hIcc, Finset.sum_pair (by decide), hs1, hs2]
  norm_num

/-- At $n = 6$, $P(6, -\frac{1}{2}) = 0$. -/
theorem divisorPolyP_neg_half_six : divisorPolyP (-1 / 2) 6 = 0 := by
  rw [divisorPolyP_apply_of_squarefree squarefree_6, cardDistinctFactors_6,
    reducedFubiniPoly_two_aeval]; norm_num

/-- At $n = 6$, reflecting the root $z = -\frac{1}{2}$ of $P(6, \cdot)$ across $\frac{1}{2}$ gives
$P(6, 2 \cdot \frac{1}{2} - (-\frac{1}{2})) = P(6, \frac{3}{2}) = 4 \neq 0$. -/
theorem divisorPolyP_reflect_pos_half_six :
    divisorPolyP (2 * (1 / 2) - (-1 / 2)) 6 = 4 := by
  rw [divisorPolyP_apply_of_squarefree squarefree_6, cardDistinctFactors_6,
    reducedFubiniPoly_two_aeval]; norm_num

/-- Counterexample showing that the zeros of $P(6, \cdot)$ are not point-symmetric around
$\frac{1}{2}$. -/
theorem not_divisorPolyP_six_pointSymmetric_pos_half :
    ¬ ∀ z : ℂ, divisorPolyP z 6 = 0 ↔ divisorPolyP (2 * (1 / 2) - z) 6 = 0 := fun h ↦ by
  have h4 := (h (-1 / 2)).mp divisorPolyP_neg_half_six
  rw [divisorPolyP_reflect_pos_half_six] at h4; norm_num at h4

/-- At $n = 6$, $Q(6, \frac{1}{2}) = 0$. -/
theorem divisorPolyQ_pos_half_six : divisorPolyQ (1 / 2) 6 = 0 := by
  rw [divisorPolyQ_apply_of_squarefree squarefree_6, cardDistinctFactors_6,
    reducedFubiniPoly_two_aeval]; norm_num

/-- At $n = 6$, reflecting the root $z = \frac{1}{2}$ of $Q(6, \cdot)$ across $-\frac{1}{2}$ gives
$Q(6, 2 \cdot (-\frac{1}{2}) - \frac{1}{2}) = Q(6, -\frac{3}{2}) = -4 \neq 0$. -/
theorem divisorPolyQ_reflect_neg_half_six :
    divisorPolyQ (2 * (-1 / 2) - (1 / 2)) 6 = -4 := by
  rw [divisorPolyQ_apply_of_squarefree squarefree_6, cardDistinctFactors_6,
    reducedFubiniPoly_two_aeval]; norm_num

/-- Counterexample showing that the zeros of $Q(6, \cdot)$ are not point-symmetric around
$-\frac{1}{2}$. -/
theorem not_divisorPolyQ_six_pointSymmetric_neg_half :
    ¬ ∀ z : ℂ, divisorPolyQ z 6 = 0 ↔ divisorPolyQ (2 * (-1 / 2) - z) 6 = 0 := fun h ↦ by
  have h4 := (h (1 / 2)).mp divisorPolyQ_pos_half_six
  rw [divisorPolyQ_reflect_neg_half_six] at h4; norm_num at h4

end TannyKellnerSymmetry


end Papers.arxiv_2610_13864
