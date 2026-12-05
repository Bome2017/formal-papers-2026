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

public import Papers.arxiv_2610_13864.DivisorFunctions

/-!
# Divisor Function Polynomials and the Unitary Shift Identity

This module formalizes Definition 3.1 (`\label{defn:1}`), Remark 3.2, and Theorem 3.3
(`\label{thm11}`, `\eqref{PQlem}`) from Section 3 (`\label{sec:dfp}`) of Martin N. Huxley,
Matthew C. Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials and Dirichlet
Series* (`arXiv:2610.13864v1`), under standard Lean axioms.

## Main declarations

* `nonTrivialDivisorPoly`, `balancedDivisorPoly`, `divisorPolyP`, `divisorPolyQ`: integer divisor
  generating polynomials and complex arithmetic functions $P(\cdot, x)$ and $Q(\cdot, x)$, with
  infinite-series and prime-power formulas.
* `iteratedDeriv_divisorPolyP_zero`, `iteratedDeriv_divisorPolyQ_zero`: Taylor coefficient
  extraction at $x = 0$.
* `balancedDivisor_eq_sum_choose_nonTrivialDivisor`, `comp_X_sub_one_nonTrivialDivisorPoly`,
  `divisorPolyP_sub_one`, `divisorPolyP_sub_one_apply`: negative-binomial convolution expansion of
  $c_L^{(-L)}$ and the unitary shift $P(n, x - 1) = Q(n, x)$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 3
  (`\label{sec:dfp}`):
  * Definition 3.1 (`\label{defn:1}`): `nonTrivialDivisorPoly`, `balancedDivisorPoly`,
    `divisorPolyP`, `divisorPolyQ`, `hasSum_divisorPolyP`, `tsum_divisorPolyP`,
    `hasSum_divisorPolyQ`, `tsum_divisorPolyQ`, `divisorPolyP_prime_pow`.
  * Remark 3.2: `iteratedDeriv_divisorPolyP_zero`, `iteratedDeriv_divisorPolyQ_zero`.
  * Theorem 3.3 (`\label{thm11}`, `\eqref{PQlem}`):
    `balancedDivisor_eq_sum_choose_nonTrivialDivisor`,
    `hasSum_balancedDivisor_choose_nonTrivialDivisor`, `comp_X_sub_one_nonTrivialDivisorPoly`,
    `divisorPolyP_sub_one`, `divisorPolyP_sub_one_apply`, `divisorPolyQ_prime_pow`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Nat
open scoped zeta Moebius Omega

/-! ### Divisor function polynomials and infinite-series representations -/

section GeneratingPolynomials

private lemma coeff_sum_Icc_sub_one (N : ℕ) (c : ℕ → ℤ) (k : ℕ) (h0 : N < k + 1 → c (k + 1) = 0) :
    (∑ j ∈ Finset.Icc 1 N, c j • Polynomial.X ^ (j - 1)).coeff k = c (k + 1) := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k + 1 ≤ N
  · rw [Finset.sum_eq_single (k + 1)]
    · simp
    · exact fun j hj hjk ↦ ite_eq_right (by have := (Finset.mem_Icc.mp hj).1; omega)
    · exact fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) hmem
  · rw [h0 (by omega)]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_Icc.mp hj; omega)

/-- Formal generating polynomial $\sum_{j=1}^{\Omega(n)} c_j(n)\, X^{j - 1} \in \mathbb{Z}[X]$
of the non-trivial divisor functions at $n \in \mathbb{N}$. -/
noncomputable def nonTrivialDivisorPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.Icc 1 (cardFactors n), (nonTrivialDivisor j n : ℤ) • Polynomial.X ^ (j - 1)

/-- Definitional unfolding of `nonTrivialDivisorPoly`. -/
theorem nonTrivialDivisorPoly_def (n : ℕ) :
    nonTrivialDivisorPoly n =
      ∑ j ∈ Finset.Icc 1 (cardFactors n),
        (nonTrivialDivisor j n : ℤ) • Polynomial.X ^ (j - 1) := by rfl

@[simp] theorem nonTrivialDivisorPoly_zero : nonTrivialDivisorPoly 0 = 0 := by
  simp [nonTrivialDivisorPoly_def]

@[simp] theorem nonTrivialDivisorPoly_one : nonTrivialDivisorPoly 1 = 0 := by
  simp [nonTrivialDivisorPoly_def]

/-- The $k$-th coefficient of `nonTrivialDivisorPoly n` is $(c_{k + 1}(n) : \mathbb{Z})$. -/
@[simp, grind =]
theorem coeff_nonTrivialDivisorPoly (n k : ℕ) :
    (nonTrivialDivisorPoly n).coeff k = (nonTrivialDivisor (k + 1) n : ℤ) :=
  coeff_sum_Icc_sub_one (cardFactors n) (fun j ↦ (nonTrivialDivisor j n : ℤ)) k fun hlt ↦ by
    rcases eq_or_ne n 0 with rfl | _
    · simp
    · simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt hlt]

/-- Evaluation of `nonTrivialDivisorPoly n` in any commutative ring $R$. -/
theorem aeval_nonTrivialDivisorPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Polynomial.aeval x (nonTrivialDivisorPoly n) =
      ∑ j ∈ Finset.Icc 1 (cardFactors n), (nonTrivialDivisor j n : R) * x ^ (j - 1) := by
  rw [nonTrivialDivisorPoly_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [zsmul_eq_mul]

/-- Formal generating polynomial
$\sum_{j=1}^{\Omega(n)} c_j^{(-j)}(n)\, X^{j - 1} \in \mathbb{Z}[X]$ of the balanced divisor
functions at $n \in \mathbb{N}$. -/
noncomputable def balancedDivisorPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.Icc 1 (cardFactors n), balancedDivisor j n • Polynomial.X ^ (j - 1)

/-- Definitional unfolding of `balancedDivisorPoly`. -/
theorem balancedDivisorPoly_def (n : ℕ) :
    balancedDivisorPoly n =
      ∑ j ∈ Finset.Icc 1 (cardFactors n), balancedDivisor j n • Polynomial.X ^ (j - 1) := by rfl

@[simp] theorem balancedDivisorPoly_zero : balancedDivisorPoly 0 = 0 := by
  simp [balancedDivisorPoly_def]

@[simp] theorem balancedDivisorPoly_one : balancedDivisorPoly 1 = 0 := by
  simp [balancedDivisorPoly_def]

/-- The $k$-th coefficient of `balancedDivisorPoly n` is $c_{k + 1}^{(-(k + 1))}(n)$. -/
@[simp, grind =]
theorem coeff_balancedDivisorPoly (n k : ℕ) :
    (balancedDivisorPoly n).coeff k = balancedDivisor (k + 1) n :=
  coeff_sum_Icc_sub_one (cardFactors n) (fun j ↦ balancedDivisor j n) k fun hlt ↦ by
    rcases eq_or_ne n 0 with rfl | _
    · simp
    · exact balancedDivisor_eq_zero_of_cardFactors_lt hlt

/-- Evaluation of `balancedDivisorPoly n` in any commutative ring $R$. -/
theorem aeval_balancedDivisorPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Polynomial.aeval x (balancedDivisorPoly n) =
      ∑ j ∈ Finset.Icc 1 (cardFactors n), (balancedDivisor j n : R) * x ^ (j - 1) := by
  rw [balancedDivisorPoly_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [zsmul_eq_mul]

/-- The non-trivial divisor function polynomial $n \mapsto P(n, x)$ as a complex arithmetic
function for $x \in \mathbb{C}$. -/
noncomputable def divisorPolyP (x : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ Polynomial.aeval x (nonTrivialDivisorPoly n), by simp⟩

/-- Definitional unfolding of `divisorPolyP`. -/
theorem divisorPolyP_def (x : ℂ) :
    divisorPolyP x = ⟨fun n ↦ Polynomial.aeval x (nonTrivialDivisorPoly n), by simp⟩ := by rfl

@[simp, grind =] theorem divisorPolyP_apply (x : ℂ) (n : ℕ) :
    divisorPolyP x n = Polynomial.aeval x (nonTrivialDivisorPoly n) := by rfl

/-- The balanced divisor function polynomial $n \mapsto Q(n, x)$ as a complex arithmetic function
for $x \in \mathbb{C}$. -/
noncomputable def divisorPolyQ (x : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ Polynomial.aeval x (balancedDivisorPoly n), by simp⟩

/-- Definitional unfolding of `divisorPolyQ`. -/
theorem divisorPolyQ_def (x : ℂ) :
    divisorPolyQ x = ⟨fun n ↦ Polynomial.aeval x (balancedDivisorPoly n), by simp⟩ := by rfl

@[simp, grind =] theorem divisorPolyQ_apply (x : ℂ) (n : ℕ) :
    divisorPolyQ x n = Polynomial.aeval x (balancedDivisorPoly n) := by rfl

private def equivSubtypeOneLe : ℕ ≃ {j : ℕ // 1 ≤ j} where
  toFun k := ⟨k + 1, Nat.le_add_left 1 k⟩
  invFun j := j.1 - 1
  left_inv k := Nat.add_sub_cancel k 1
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.2)

private lemma sum_Icc_one_sub_one {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega)
    (fun _ _ ↦ rfl)
    (fun j hj ↦ congrArg f (Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1).symm)

private lemma sum_apply_finset {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → ArithmeticFunction R) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finset.sum_insert hnot, add_apply, ih]

private lemma hasSum_nat_of_sum_Icc (N : ℕ) (c : ℕ → ℂ) (x : ℂ) (h0 : ∀ k, N ≤ k → c (k + 1) = 0) :
    HasSum (fun k : ℕ ↦ x ^ k * c (k + 1)) (∑ j ∈ Finset.Icc 1 N, c j * x ^ (j - 1)) := by
  rw [sum_Icc_one_sub_one, show (∑ k ∈ Finset.range N, c (k + 1) * x ^ (k + 1 - 1)) =
      ∑ k ∈ Finset.range N, x ^ k * c (k + 1) from
    Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; simp [h0 k hk]

/-- Reindexed infinite-series representation
$\sum_{k=0}^\infty x^k c_{k + 1}(n) = P(n, x)$ over $k \in \mathbb{N}$. -/
theorem hasSum_nat_divisorPolyP (n : ℕ) (x : ℂ) :
    HasSum (fun k : ℕ ↦ x ^ k * (nonTrivialDivisor (k + 1) n : ℂ)) (divisorPolyP x n) := by
  rw [divisorPolyP_apply, aeval_nonTrivialDivisorPoly]
  refine hasSum_nat_of_sum_Icc (cardFactors n) (fun j ↦ (nonTrivialDivisor j n : ℂ)) x fun k hk ↦ ?_
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt (Nat.lt_succ_of_le hk)]

/-- Generating-series representation $\sum_{j=1}^\infty x^{j - 1} c_j(n) = P(n, x)$. -/
theorem hasSum_divisorPolyP (n : ℕ) (x : ℂ) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ x ^ (j.1 - 1) * (nonTrivialDivisor j.1 n : ℂ))
      (divisorPolyP x n) :=
  equivSubtypeOneLe.hasSum_iff.mp (hasSum_nat_divisorPolyP n x)

/-- Infinite-sum evaluation $\sum_{j=1}^\infty x^{j - 1} c_j(n) = P(n, x)$. -/
theorem tsum_divisorPolyP (n : ℕ) (x : ℂ) :
    (∑' j : {j : ℕ // 1 ≤ j}, x ^ (j.1 - 1) * (nonTrivialDivisor j.1 n : ℂ)) = divisorPolyP x n :=
  (hasSum_divisorPolyP n x).tsum_eq

/-- Reindexed `tsum` evaluation $\sum_{k=0}^\infty x^k c_{k + 1}(n) = P(n, x)$. -/
theorem tsum_nat_divisorPolyP (n : ℕ) (x : ℂ) :
    (∑' k : ℕ, x ^ k * (nonTrivialDivisor (k + 1) n : ℂ)) = divisorPolyP x n :=
  (hasSum_nat_divisorPolyP n x).tsum_eq

/-- Reindexed infinite-series representation
$\sum_{k=0}^\infty x^k c_{k + 1}^{(-(k + 1))}(n) = Q(n, x)$ over $k \in \mathbb{N}$. -/
theorem hasSum_nat_divisorPolyQ (n : ℕ) (x : ℂ) :
    HasSum (fun k : ℕ ↦ x ^ k * (balancedDivisor (k + 1) n : ℂ)) (divisorPolyQ x n) := by
  rw [divisorPolyQ_apply, aeval_balancedDivisorPoly]
  refine hasSum_nat_of_sum_Icc (cardFactors n) (fun j ↦ (balancedDivisor j n : ℂ)) x fun k hk ↦ ?_
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · simp [balancedDivisor_eq_zero_of_cardFactors_lt (Nat.lt_succ_of_le hk)]

/-- Generating-series representation $\sum_{j=1}^\infty x^{j - 1} c_j^{(-j)}(n) = Q(n, x)$. -/
theorem hasSum_divisorPolyQ (n : ℕ) (x : ℂ) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ x ^ (j.1 - 1) * (balancedDivisor j.1 n : ℂ))
      (divisorPolyQ x n) :=
  equivSubtypeOneLe.hasSum_iff.mp (hasSum_nat_divisorPolyQ n x)

/-- Infinite-sum evaluation $\sum_{j=1}^\infty x^{j - 1} c_j^{(-j)}(n) = Q(n, x)$. -/
theorem tsum_divisorPolyQ (n : ℕ) (x : ℂ) :
    (∑' j : {j : ℕ // 1 ≤ j}, x ^ (j.1 - 1) * (balancedDivisor j.1 n : ℂ)) = divisorPolyQ x n :=
  (hasSum_divisorPolyQ n x).tsum_eq

/-- Reindexed `tsum` evaluation $\sum_{k=0}^\infty x^k c_{k + 1}^{(-(k + 1))}(n) = Q(n, x)$. -/
theorem tsum_nat_divisorPolyQ (n : ℕ) (x : ℂ) :
    (∑' k : ℕ, x ^ k * (balancedDivisor (k + 1) n : ℂ)) = divisorPolyQ x n :=
  (hasSum_nat_divisorPolyQ n x).tsum_eq

private lemma sum_range_choose_hockey (k m : ℕ) :
    ∑ r ∈ Finset.range k, r.choose m = k.choose (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

private lemma nonTrivialDivisor_prime_pow_succ {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    nonTrivialDivisor (m + 1) (p ^ (k + 1)) = k.choose m := by
  induction m generalizing k with
  | zero =>
    rw [zero_add, nonTrivialDivisor_one, nonTrivialInd_apply, Nat.choose_zero_right]
    exact ite_eq_left (hp.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p))
  | succ m ih =>
    rw [nonTrivialDivisor_succ_apply, Nat.properDivisors_prime_pow hp, Finset.sum_map]
    dsimp
    rw [Finset.sum_range_succ', pow_zero, nonTrivialDivisor_succ_apply_one, add_zero]
    exact (Finset.sum_congr rfl fun x _ ↦ ih x).trans (sum_range_choose_hockey k m)

/-- Prime-power evaluation $c_j(p^t) = \binom{t - 1}{j - 1}$ for prime $p$ and $t, j \ge 1$. -/
theorem nonTrivialDivisor_prime_pow {p t j : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hj : 1 ≤ j) :
    nonTrivialDivisor j (p ^ t) = (t - 1).choose (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa using nonTrivialDivisor_prime_pow_succ hp k m

/-- Prime-power evaluation $P(p^t, x) = (1 + x)^{t - 1}$ for prime $p$, $t \ge 1$, and
$x \in \mathbb{C}$. -/
theorem divisorPolyP_prime_pow {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (x : ℂ) :
    divisorPolyP x (p ^ t) = (1 + x) ^ (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [divisorPolyP_apply, aeval_nonTrivialDivisorPoly, cardFactors_apply_prime_pow hp,
    sum_Icc_one_sub_one, add_tsub_cancel_right, add_comm (1 : ℂ) x, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nonTrivialDivisor_prime_pow hp (by omega) (by omega), add_tsub_cancel_right,
    add_tsub_cancel_right, one_pow, mul_one, mul_comm]

end GeneratingPolynomials

/-! ### Taylor derivative extraction at zero -/

section TaylorExtraction

private lemma iteratedDeriv_aeval_int_poly_zero (p : Polynomial ℤ) (m : ℕ) :
    iteratedDeriv m (fun x : ℂ ↦ Polynomial.aeval x p) 0 = (m.factorial : ℂ) * (p.coeff m : ℂ) := by
  have hfun : (fun x : ℂ ↦ Polynomial.aeval x p) =
      fun x : ℂ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * x ^ i := by
    ext x; rw [Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [zsmul_eq_mul]
  rw [hfun, iteratedDeriv_fun_sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      iteratedDeriv m (fun z : ℂ ↦ (p.coeff i : ℂ) * z ^ i) 0 =
        if m = i then (p.coeff i : ℂ) * (m.factorial : ℂ) else 0 := fun i _ ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with hmi
    · subst hmi; rfl
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ≤ p.natDegree
  · rw [Finset.sum_eq_single m]
    · simp [mul_comm]
    · exact fun _ _ him ↦ ite_eq_right him.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)

/-- Normalized $(k - 1)$-th complex derivative of $x \mapsto P(n, x)$ at $x = 0$ extracts
$c_k(n)$ for $k \ge 1$. -/
theorem iteratedDeriv_divisorPolyP_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (1 / ((k - 1).factorial : ℂ)) * iteratedDeriv (k - 1) (fun x : ℂ ↦ divisorPolyP x n) 0 =
      (nonTrivialDivisor k n : ℂ) := by
  have hfact : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [divisorPolyP_apply]
  rw [iteratedDeriv_aeval_int_poly_zero, coeff_nonTrivialDivisorPoly, Nat.sub_add_cancel hk,
    Int.cast_natCast, one_div, inv_mul_cancel_left₀ hfact]

/-- Normalized $(k - 1)$-th complex derivative of $x \mapsto Q(n, x)$ at $x = 0$ extracts
$c_k^{(-k)}(n)$ for $k \ge 1$. -/
theorem iteratedDeriv_divisorPolyQ_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (1 / ((k - 1).factorial : ℂ)) * iteratedDeriv (k - 1) (fun x : ℂ ↦ divisorPolyQ x n) 0 =
      (balancedDivisor k n : ℂ) := by
  have hfact : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [divisorPolyQ_apply]
  rw [iteratedDeriv_aeval_int_poly_zero, coeff_balancedDivisorPoly, Nat.sub_add_cancel hk,
    one_div, inv_mul_cancel_left₀ hfact]

end TaylorExtraction

/-! ### Negative-binomial convolution and unitary shift identity -/

section UnitaryShift

private lemma one_add_mul_sum_neg_pow {R : Type*} [CommRing R] (u : R) (M : ℕ) :
    (1 + u) * (∑ l ∈ Finset.range M, (-u) ^ l) = 1 - (-u) ^ M := by
  induction M with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, _root_.pow_succ]; ring

private lemma one_add_mul_negBinomSum {R : Type*} [CommRing R] (u : R) (m K : ℕ) :
    (1 + u) * (∑ l ∈ Finset.range (K + 1), ((l + m + 1).choose l : R) * (-u) ^ l) =
      (∑ l ∈ Finset.range (K + 1), ((l + m).choose l : R) * (-u) ^ l) -
        ((K + m + 1).choose K : R) * (-u) ^ (K + 1) := by
  have h1 : (1 + u) * (∑ l ∈ Finset.range (K + 1), ((l + m + 1).choose l : R) * (-u) ^ l) =
      (∑ l ∈ Finset.range (K + 1), ((l + m + 1).choose l : R) * (-u) ^ l) -
        ∑ l ∈ Finset.range (K + 1), ((l + m + 1).choose l : R) * (-u) ^ (l + 1) := by
    rw [show (1 + u : R) = 1 - (-u) by ring, sub_mul, one_mul, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by rw [_root_.pow_succ]; ring)
  rw [h1, Finset.sum_range_succ' (fun l ↦ ((l + m + 1).choose l : R) * (-u) ^ l),
    Finset.sum_range_succ (fun l ↦ ((l + m + 1).choose l : R) * (-u) ^ (l + 1)),
    Finset.sum_range_succ' (fun l ↦ ((l + m).choose l : R) * (-u) ^ l)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  have hdiff :
      (∑ k ∈ Finset.range K, ((k + 1 + m + 1).choose (k + 1) : R) * (-u) ^ (k + 1)) -
          (∑ k ∈ Finset.range K, ((k + m + 1).choose k : R) * (-u) ^ (k + 1)) =
        ∑ k ∈ Finset.range K, ((k + 1 + m).choose (k + 1) : R) * (-u) ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hchoose : (k + 1 + m + 1).choose (k + 1) =
        (k + m + 1).choose k + (k + 1 + m).choose (k + 1) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.choose_succ_succ (k + m + 1) k
    rw [← sub_mul, hchoose, Nat.cast_add, add_sub_cancel_left]
  linear_combination hdiff

private lemma one_add_pow_mul_negBinomSum {R : Type*} [CommRing R] (u : R) (m M : ℕ) :
    ∃ r : R,
      (1 + u) ^ (m + 1) * (∑ l ∈ Finset.range M, ((l + m).choose l : R) * (-u) ^ l) =
        1 + u ^ M * r := by
  induction m with
  | zero =>
    refine ⟨-((-1 : R) ^ M), ?_⟩
    rw [zero_add, pow_one]
    simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul]
    rw [one_add_mul_sum_neg_pow, neg_pow]; ring
  | succ m ih =>
    rcases M with _ | K
    · exact ⟨-1, by simp⟩
    · obtain ⟨r, hr⟩ := ih
      refine ⟨r - (1 + u) ^ (m + 1) * (((K + m + 1).choose K : R) * (-1 : R) ^ (K + 1)), ?_⟩
      simp only [← Nat.add_assoc]
      have hmul :
          (1 + u) ^ (m + 2) * (∑ l ∈ Finset.range (K + 1), ((l + m + 1).choose l : R) * (-u) ^ l) =
            (1 + u) ^ (m + 1) *
              ((1 + u) * (∑ l ∈ Finset.range (K + 1), ((l + m + 1).choose l : R) * (-u) ^ l)) := by
        rw [_root_.pow_succ]; ring
      rw [hmul, one_add_mul_negBinomSum, mul_sub, hr, neg_pow]; ring

private lemma mul_zeta_sub_one_pow_apply_eq_zero (g : ArithmeticFunction ℤ) {K n : ℕ}
    (hn : n ≠ 0) (hK : cardFactors n < K) :
    (g * ((ζ : ArithmeticFunction ℤ) - 1) ^ K) n = 0 := by
  rw [← intCast_nonTrivialDivisor, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  have hp2_ne : p.2 ≠ 0 := right_ne_zero_of_mul (hp.1.symm ▸ hn)
  have hle : cardFactors p.2 ≤ cardFactors n := by
    rw [← hp.1, cardFactors_mul (left_ne_zero_of_mul (hp.1.symm ▸ hn)) hp2_ne]; omega
  simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt (lt_of_le_of_lt hle hK)]

/-- Negative-binomial expansion of the balanced divisor function:
for $L \ge 1$ and $n \in \mathbb{N}$,
$c_L^{(-L)}(n) = \sum_{l=0}^{\Omega(n) - L} \binom{l + L - 1}{l} (-1)^l c_{l + L}(n)$. -/
theorem balancedDivisor_eq_sum_choose_nonTrivialDivisor {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    balancedDivisor L n =
      ∑ l ∈ Finset.range (cardFactors n + 1 - L),
        ((l + L - 1).choose l : ℤ) * (-1 : ℤ) ^ l * (nonTrivialDivisor (l + L) n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  by_cases hLn : cardFactors n < L
  · rw [balancedDivisor_eq_zero_of_cardFactors_lt hLn,
      show cardFactors n + 1 - L = 0 by omega, Finset.range_zero, Finset.sum_empty]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    set M := cardFactors n + 1 - (m + 1)
    set u : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℤ) - 1
    obtain ⟨r, hr⟩ := one_add_pow_mul_negBinomSum u m M
    have hmu_pow : (μ : ArithmeticFunction ℤ) ^ (m + 1) * (1 + u) ^ (m + 1) = 1 := by
      rw [← mul_pow, show 1 + u = (ζ : ArithmeticFunction ℤ) by simp [u],
        moebius_mul_coe_zeta, one_pow]
    have hbal : balancedDivisor (m + 1) = u ^ (m + 1) * (μ : ArithmeticFunction ℤ) ^ (m + 1) := by
      rw [balancedDivisor_def, assocDivisor_neg_natCast]
    set S : ArithmeticFunction ℤ :=
      ∑ l ∈ Finset.range M, ((l + m).choose l : ArithmeticFunction ℤ) * (-u) ^ l
    have hrel : u ^ (m + 1) * S =
        balancedDivisor (m + 1) + ((μ : ArithmeticFunction ℤ) ^ (m + 1) * r) * u ^ (m + 1 + M) := by
      calc
        u ^ (m + 1) * S
            = u ^ (m + 1) * (μ : ArithmeticFunction ℤ) ^ (m + 1) * ((1 + u) ^ (m + 1) * S) := by
              linear_combination -(u ^ (m + 1) * S * hmu_pow)
        _ = u ^ (m + 1) * (μ : ArithmeticFunction ℤ) ^ (m + 1) * (1 + u ^ M * r) := by rw [hr]
        _ = _ := by rw [hbal, pow_add]; ring
    have heval := DFunLike.congr_fun hrel n
    rw [add_apply, mul_zeta_sub_one_pow_apply_eq_zero _ hn0 (by omega), add_zero] at heval
    rw [← heval]
    have hS : u ^ (m + 1) * S = ∑ l ∈ Finset.range M,
        (((l + m).choose l : ℤ) * (-1 : ℤ) ^ l) •
          (nonTrivialDivisor (l + (m + 1)) : ArithmeticFunction ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
        intCast_nonTrivialDivisor, neg_pow, pow_add]; ring
    rw [hS, sum_apply_finset]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Infinite-series negative-binomial expansion
$\sum_{l=0}^\infty \binom{l + L - 1}{l} (-1)^l c_{l + L}(n) = c_L^{(-L)}(n)$ for $L \ge 1$. -/
theorem hasSum_balancedDivisor_choose_nonTrivialDivisor {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    HasSum (fun l : ℕ ↦
      ((l + L - 1).choose l : ℤ) * (-1 : ℤ) ^ l * (nonTrivialDivisor (l + L) n : ℤ))
      (balancedDivisor L n) := by
  rw [balancedDivisor_eq_sum_choose_nonTrivialDivisor hL n]
  refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · rw [Finset.mem_range, not_lt] at hl
    simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt (by omega : cardFactors n < l + L)]

private lemma coeff_X_sub_one_pow (m k : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ m).coeff k =
      if k ≤ m then (m.choose k : ℤ) * (-1 : ℤ) ^ (m - k) else 0 := by
  have hexp : (Polynomial.X - 1 : Polynomial ℤ) ^ m =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((m.choose i : ℤ) * (-1 : ℤ) ^ (m - i)) * Polynomial.X ^ i := by
    rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) by
      rw [map_neg, map_one, sub_eq_add_neg], add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul,
      mul_comm (Polynomial.X ^ i), mul_comm ((-1 : ℤ) ^ (m - i))]
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm, Finset.sum_eq_single k]
    · simp
    · exact fun _ _ hik ↦ ite_eq_right hik.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hkm]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)

/-- Polynomial unitary shift: composing `nonTrivialDivisorPoly n` with $X - 1$ yields
`balancedDivisorPoly n`. -/
@[simp, grind =]
theorem comp_X_sub_one_nonTrivialDivisorPoly (n : ℕ) :
    (nonTrivialDivisorPoly n).comp (Polynomial.X - 1) = balancedDivisorPoly n := by
  ext k
  rw [coeff_balancedDivisorPoly, nonTrivialDivisorPoly_def, Polynomial.sum_comp,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.Icc 1 (cardFactors n),
      (((nonTrivialDivisor j n : ℤ) • Polynomial.X ^ (j - 1)).comp (Polynomial.X - 1)).coeff k =
        if k ≤ j - 1 then
          ((j - 1).choose k : ℤ) * (-1 : ℤ) ^ (j - 1 - k) * (nonTrivialDivisor j n : ℤ)
        else 0 := fun j _ ↦ by
    rw [Polynomial.smul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, coeff_X_sub_one_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, balancedDivisor_eq_sum_choose_nonTrivialDivisor (by omega) n]
  by_cases hk : k + 1 ≤ cardFactors n
  · have hsplit :
        ∑ j ∈ Finset.Icc 1 (cardFactors n),
            (if k ≤ j - 1 then
              ((j - 1).choose k : ℤ) * (-1 : ℤ) ^ (j - 1 - k) * (nonTrivialDivisor j n : ℤ)
            else 0) =
          ∑ j ∈ Finset.Icc (k + 1) (cardFactors n),
            ((j - 1).choose k : ℤ) * (-1 : ℤ) ^ (j - 1 - k) * (nonTrivialDivisor j n : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsplit]
    refine Finset.sum_nbij' (· - (k + 1)) (· + (k + 1))
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
      (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega)
      (fun _ _ ↦ by omega) (fun j hj ↦ ?_)
    have hj1 := (Finset.mem_Icc.mp hj).1
    rw [show j - 1 - k = j - (k + 1) by omega, show j - 1 = j - (k + 1) + k by omega,
      show j - (k + 1) + (k + 1) - 1 = j - (k + 1) + k by omega,
      show j - (k + 1) + (k + 1) = j by omega, Nat.choose_symm_add]
  · rw [show cardFactors n + 1 - (k + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_Icc.mp hj; omega)

/-- Unitary shift of the divisor function polynomials as complex arithmetic functions:
$P(\cdot, x - 1) = Q(\cdot, x)$ for all $x \in \mathbb{C}$. -/
theorem divisorPolyP_sub_one (x : ℂ) : divisorPolyP (x - 1) = divisorPolyQ x := by
  ext n
  rw [divisorPolyP_apply, divisorPolyQ_apply, ← comp_X_sub_one_nonTrivialDivisorPoly,
    Polynomial.aeval_comp]
  simp

/-- Pointwise unitary shift identity $P(n, x - 1) = Q(n, x)$ for all $x \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
@[grind =]
theorem divisorPolyP_sub_one_apply (x : ℂ) (n : ℕ) : divisorPolyP (x - 1) n = divisorPolyQ x n :=
  DFunLike.congr_fun (divisorPolyP_sub_one x) n

/-- Prime-power evaluation $Q(p^t, x) = x^{t - 1}$ for prime $p$, $t \ge 1$, and
$x \in \mathbb{C}$. -/
theorem divisorPolyQ_prime_pow {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (x : ℂ) :
    divisorPolyQ x (p ^ t) = x ^ (t - 1) := by
  rw [← divisorPolyP_sub_one_apply, divisorPolyP_prime_pow hp ht, add_sub_cancel]

end UnitaryShift


end Papers.arxiv_2610_13864
