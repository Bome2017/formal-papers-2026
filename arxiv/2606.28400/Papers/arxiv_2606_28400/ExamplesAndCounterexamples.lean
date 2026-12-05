module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray, "On
   Apostol-Type Mersenne-Bernoulli and Mersenne-Euler Polynomials", arXiv:2606.28400 (v1),
   https://arxiv.org/abs/2606.28400, DOI: https://doi.org/10.1051/ita/2026017. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28400.ConvolutionsAndIntegrals

/-!
# Explicit Evaluations, Monicity, and Counterexamples

Concrete low-degree evaluations of Apostol-Mersenne-Bernoulli and Apostol-Mersenne-Euler numbers
and polynomials, monicity and degree checks on the intended domain, and formal counterexamples
documenting the four statement discrepancies in `arXiv:2606.28400v1`.

## Main declarations

- `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber_zero_of_eq_one`:
  $\mathbb{B}_{0,M}^{(\alpha)}(1) = 1$ for all $\alpha \in \mathbb{Z}$.
- `Papers.arxiv_2606_28400.apostolMersenneBernoulliNumber_zero_of_ne_one`:
  $\mathbb{B}_{0,M}^{(\alpha)}(\lambda) = 0$ for $\lambda \ne 1$ and $\alpha \ge 1$.
- `Papers.arxiv_2606_28400.apostolMersenneEulerNumber_zero`:
  $\mathbb{E}_{0,M}^{(\alpha)}(\lambda) = (2/(\lambda + 1))^\alpha$ for $\lambda \ne -1$.
- `Papers.arxiv_2606_28400.monic_apostolMersenneBernoulliPoly_of_eq_one`:
  $\mathbb{B}_{n,M}^{(\alpha)}(x;1)$ is monic of degree $n$.
- `Papers.arxiv_2606_28400.monic_apostolMersenneEulerPoly_of_eq_one`:
  $\mathbb{E}_{n,M}^{(\alpha)}(x;1)$ is monic of degree $n$.
- `Papers.arxiv_2606_28400.erratum_thm_3_6_counterexample`: counterexample to the un-repaired
  number recurrence in Theorem 3.6 (`eq:apostol-bm-number-recurrence`, `main.tex:262`).
- `Papers.arxiv_2606_28400.erratum_thm_3_8_counterexample`: counterexample to the un-repaired
  mixed Euler addition formula in Theorem 3.8 (`main.tex:328-331`).
- `Papers.arxiv_2606_28400.erratum_thm_3_8_alpha_zero_convention_counterexample`: counterexample
  to the $\alpha = 0$ convention $\mathbb{E}_{k+1,M}^{(-1)}(y;1) = 0$ (`main.tex:333`).
- `Papers.arxiv_2606_28400.erratum_thm_3_11_counterexample`: counterexample to the un-repaired
  Euler convolution formula in Theorem 3.11 (`main.tex:436`).

## Source correspondence

- `main.tex` (`arXiv:2606.28400v1`), Section 3 (lines 195, 262,
  328–333, 390–394, 436); provides compiling counterexamples over `ℚ` for Theorem 3.6
  (`main.tex:262`), Theorem 3.8 (`main.tex:328-333`), and Theorem 3.11 (`main.tex:436`).
-/

@[expose] public section

namespace Papers.arxiv_2606_28400

open Finset Polynomial PowerSeries QAnalogue

section ConstantTermsAndMonicity

variable {K : Type*} [Field K]

/-- For $\lambda = 1$ and every $\alpha \in \mathbb{Z}$, $\mathbb{B}_{0,M}^{(\alpha)}(1) = 1$. -/
@[simp]
theorem apostolMersenneBernoulliNumber_zero_of_eq_one (alpha : ℤ) :
    apostolMersenneBernoulliNumber 0 alpha (1 : K) = 1 := by
  rw [apostolMersenneBernoulliNumber_def, apostolMersenneBernoulli_def,
    apostolMersenneBernoulliSeries_zero_x, apostolMersenneBernoulliBaseSeries_def]
  simp only [↓reduceIte, qFactorial_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_zpowPS, PowerSeries.constantCoeff_inv, constantCoeff_mersenneShiftExp, inv_one,
    one_zpow]

/-- For $\lambda \ne 1$ and $\alpha \ge 1$, $\mathbb{B}_{0,M}^{(\alpha)}(\lambda) = 0$. -/
theorem apostolMersenneBernoulliNumber_zero_of_ne_one {alpha : ℤ} (ha : 1 ≤ alpha)
    {lam : K} (hlam : lam ≠ 1) :
    apostolMersenneBernoulliNumber 0 alpha lam = 0 := by
  rw [apostolMersenneBernoulliNumber_def, apostolMersenneBernoulli_def,
    apostolMersenneBernoulliSeries_zero_x, apostolMersenneBernoulliBaseSeries_def]
  have ha0 : alpha.toNat ≠ 0 := by omega
  simp [hlam, zero_pow ha0]

/-- For $\lambda \ne -1$ and every $\alpha \in \mathbb{Z}$,
$\mathbb{E}_{0,M}^{(\alpha)}(\lambda) = \bigl(\frac{2}{\lambda + 1}\bigr)^\alpha$. -/
@[simp]
theorem apostolMersenneEulerNumber_zero (alpha : ℤ) {lam : K} (hlam : lam ≠ -1) :
    apostolMersenneEulerNumber 0 alpha lam = (2 / (lam + 1)) ^ alpha := by
  have _ := hlam
  rw [apostolMersenneEulerNumber_def, apostolMersenneEuler_def,
    apostolMersenneEulerSeries_zero_x, apostolMersenneEulerBaseSeries_def]
  simp [div_eq_mul_inv]

/-- At $\lambda = 1$, $\mathbb{B}_{n,M}^{(\alpha)}(x;1)$ is a monic polynomial of degree $n$. -/
theorem monic_apostolMersenneBernoulliPoly_of_eq_one (n : ℕ) (alpha : ℤ) :
    (apostolMersenneBernoulliPoly n alpha (1 : K)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hdeg : (apostolMersenneBernoulliPoly n alpha (1 : K)).natDegree = n := by
    refine le_antisymm (natDegree_apostolMersenneBernoulliPoly_le n alpha 1) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [apostolMersenneBernoulliPoly_def, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k ≠ n := by omega
      simp [Polynomial.coeff_monomial, hsub]
    · simp
  rw [hdeg, apostolMersenneBernoulliPoly_def, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n - k ≠ n := by omega
    simp [Polynomial.coeff_monomial, hsub]
  · simp

/-- At $\lambda = 1$ in characteristic zero, $\mathbb{E}_{n,M}^{(\alpha)}(x;1)$ is a monic
polynomial of degree $n$. -/
theorem monic_apostolMersenneEulerPoly_of_eq_one [CharZero K] (n : ℕ) (alpha : ℤ) :
    (apostolMersenneEulerPoly n alpha (1 : K)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have h1 : (1 : K) ≠ -1 := by norm_num
  have h2 : (2 : K) / ((1 : K) + 1) = 1 := by norm_num
  have hdeg : (apostolMersenneEulerPoly n alpha (1 : K)).natDegree = n := by
    refine le_antisymm (natDegree_apostolMersenneEulerPoly_le n alpha 1) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [apostolMersenneEulerPoly_def, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single 0]
    · simp [apostolMersenneEulerNumber_zero alpha h1, h2]
    · intro k hk hk0
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k ≠ n := by omega
      simp [Polynomial.coeff_monomial, hsub]
    · simp
  rw [hdeg, apostolMersenneEulerPoly_def, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single 0]
  · simp [apostolMersenneEulerNumber_zero alpha h1, h2]
  · intro k hk hk0
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n - k ≠ n := by omega
    simp [Polynomial.coeff_monomial, hsub]
  · simp

end ConstantTermsAndMonicity

section RationalValuesAndCounterexamples

private theorem qInt_two_two_rat : qInt (2 : ℚ) 2 = 3 := by
  rw [qInt_two_eq_mersenne]
  rfl

private theorem qInt_two_three_rat : qInt (2 : ℚ) 3 = 7 := by
  rw [qInt_two_eq_mersenne]
  rfl

private theorem qBinom_two_two_one_rat : qBinom (2 : ℚ) 2 1 = 3 := by
  rw [qBinom_one_right, qInt_two_two_rat]

private theorem apostolMersenneBernoulliNumber_order_zero (n : ℕ) (lam : ℚ) :
    apostolMersenneBernoulliNumber n 0 lam = if n = 0 then 1 else 0 := by
  rw [apostolMersenneBernoulliNumber_def, apostolMersenneBernoulli_order_zero, zero_pow_eq]

/-- First Mersenne-Bernoulli number $\mathbb{B}_{1,M}^{(1)}(1) = -1/3$. -/
theorem bernoulliNumber_one_one :
    apostolMersenneBernoulliNumber 1 1 (1 : ℚ) = -1 / 3 := by
  have hrec := apostolMersenneBernoulliNumber_recurrence (K := ℚ) (alpha := 1) (lam := 1) 1
    (Or.inl rfl)
  rw [Finset.sum_range_succ, Finset.sum_range_one, qBinom_zero_right, qBinom_two_two_one_rat,
    qInt_two_two_rat, apostolMersenneBernoulliNumber_zero_of_eq_one] at hrec
  norm_num at hrec
  rw [apostolMersenneBernoulliNumber_order_zero] at hrec
  norm_num at hrec
  linarith

/-- Second Mersenne-Bernoulli number $\mathbb{B}_{2,M}^{(1)}(1) = 4/21$. -/
theorem bernoulliNumber_two_one :
    apostolMersenneBernoulliNumber 2 1 (1 : ℚ) = 4 / 21 := by
  have hrec := apostolMersenneBernoulliNumber_recurrence (K := ℚ) (alpha := 1) (lam := 1) 2
    (Or.inl rfl)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  have hq31 : qBinom (2 : ℚ) 3 1 = 7 := by
    rw [qBinom_one_right, qInt_two_three_rat]
  have hq32 : qBinom (2 : ℚ) 3 2 = 7 := by
    rw [← qBinom_sub_self (2 : ℚ) (by decide : 2 ≤ 3), hq31]
  rw [qBinom_zero_right, hq31, hq32, qInt_two_three_rat,
    apostolMersenneBernoulliNumber_zero_of_eq_one, bernoulliNumber_one_one] at hrec
  norm_num at hrec
  rw [apostolMersenneBernoulliNumber_order_zero] at hrec
  norm_num at hrec
  linarith

/-- First Apostol-Mersenne-Bernoulli number at $\lambda = 2$:
$\mathbb{B}_{1,M}^{(1)}(2) = 1$. -/
theorem bernoulliNumber_one_two :
    apostolMersenneBernoulliNumber 1 1 (2 : ℚ) = 1 := by
  have hrec := apostolMersenneBernoulliNumber_recurrence (K := ℚ) (alpha := 1) (lam := 2) 0
    (Or.inr le_rfl)
  rw [Finset.sum_range_one] at hrec
  have h0 : apostolMersenneBernoulliNumber 0 1 (2 : ℚ) = 0 :=
    apostolMersenneBernoulliNumber_zero_of_ne_one le_rfl (by norm_num)
  rw [qBinom_zero_right, h0, qInt_one_right] at hrec
  norm_num at hrec
  rw [apostolMersenneBernoulliNumber_order_zero] at hrec
  norm_num at hrec
  linarith

/-- Second Apostol-Mersenne-Bernoulli number at $\lambda = 2$:
$\mathbb{B}_{2,M}^{(1)}(2) = -6$. -/
theorem bernoulliNumber_two_two :
    apostolMersenneBernoulliNumber 2 1 (2 : ℚ) = -6 := by
  have hrec := apostolMersenneBernoulliNumber_recurrence (K := ℚ) (alpha := 1) (lam := 2) 1
    (Or.inr le_rfl)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hrec
  have h0 : apostolMersenneBernoulliNumber 0 1 (2 : ℚ) = 0 :=
    apostolMersenneBernoulliNumber_zero_of_ne_one le_rfl (by norm_num)
  rw [qBinom_zero_right, qBinom_two_two_one_rat, qInt_two_two_rat, h0,
    bernoulliNumber_one_two] at hrec
  norm_num at hrec
  rw [apostolMersenneBernoulliNumber_order_zero] at hrec
  norm_num at hrec
  linarith

/-- Counterexample to the un-repaired eq. (3.11) of Theorem 3.6 (`main.tex:262`):
at $n = 1, \alpha = 1, \lambda = 2$, the left-hand side equals $6$ while the source right-hand
side $M_2 \mathbb{B}_{1,M}^{(0)}(2) + \mathbb{B}_{2,M}^{(1)}(2)$ equals $-6$. -/
theorem erratum_thm_3_6_counterexample :
    (2 : ℚ) * ∑ k ∈ range 2, qBinom (2 : ℚ) 2 k * apostolMersenneBernoulliNumber k 1 2 ≠
      qInt (2 : ℚ) 2 * apostolMersenneBernoulliNumber 1 0 2 +
        apostolMersenneBernoulliNumber 2 1 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : apostolMersenneBernoulliNumber 0 1 (2 : ℚ) = 0 :=
    apostolMersenneBernoulliNumber_zero_of_ne_one le_rfl (by norm_num)
  rw [qBinom_zero_right, qBinom_two_two_one_rat, qInt_two_two_rat, h0, bernoulliNumber_one_two,
    bernoulliNumber_two_two, apostolMersenneBernoulliNumber_order_zero]
  norm_num

/-- Counterexample to the un-repaired Theorem 3.8 (`main.tex:328-331`):
at $n = 0, \alpha = 1, \lambda = 0, x = 0, y = 0$, the left-hand side
$\mathbb{E}_{0,M}^{(1)}(0 +_M 0; 0)$ equals $2$, whereas the un-repaired sum vanishes because
$\mathbb{B}_{0,M}^{(1)}(0; 0) = 0$. -/
theorem erratum_thm_3_8_counterexample :
    mersenneAddEval (apostolMersenneEulerPoly 0 1 (0 : ℚ)) 0 0 ≠
      ∑ k ∈ range 1,
        (2 / qInt (2 : ℚ) (k + 1)) * qBinom (2 : ℚ) 0 k *
          (apostolMersenneEuler (k + 1) 0 0 0 - apostolMersenneEuler (k + 1) 1 0 0) *
          apostolMersenneBernoulli (0 - k) 1 0 0 := by
  rw [mersenneAddEval_zero_left, eval_apostolMersenneEulerPoly, apostolMersenneEuler_zero_x,
    apostolMersenneEulerNumber_zero 1 (by norm_num), Finset.sum_range_one, Nat.sub_zero,
    apostolMersenneBernoulli_zero_x,
    apostolMersenneBernoulliNumber_zero_of_ne_one le_rfl (by norm_num)]
  norm_num

/-- Counterexample to the $\alpha = 0$ convention $\mathbb{E}_{k+1,M}^{(-1)}(y;\lambda) = 0$
stated at `main.tex:333`: at $n = 0, \alpha = 0, \lambda = 1, x = 0, y = 1$, replacing
$\mathbb{E}_{1,M}^{(-1)}(1; 1)$ with $0$ yields $0 \ne 1 = \mathbb{E}_{0,M}^{(0)}(0 +_M 1; 1)$. -/
theorem erratum_thm_3_8_alpha_zero_convention_counterexample :
    mersenneAddEval (apostolMersenneEulerPoly 0 0 (1 : ℚ)) 0 1 ≠
      ∑ k ∈ range 1,
        (2 / qInt (2 : ℚ) (k + 1)) * qBinom (2 : ℚ) 0 k *
          ((0 : ℚ) - apostolMersenneEuler (k + 1) 0 1 1) *
          apostolMersenneBernoulli (0 - k) 1 1 0 := by
  rw [mersenneAddEval_zero_left, eval_apostolMersenneEulerPoly, apostolMersenneEuler_order_zero,
    Finset.sum_range_one, Nat.sub_zero, apostolMersenneEuler_order_zero,
    apostolMersenneBernoulli_zero_x, apostolMersenneBernoulliNumber_zero_of_eq_one,
    qBinom_zero_right, qInt_one_right]
  norm_num

/-- Counterexample to the un-repaired Theorem 3.11 (`main.tex:436`):
at $n = 0, \lambda = 1$, the left-hand side $\binom{0}{0}_M 2^0 (\mathbb{E}_{0,M}^{(1)}(1))^2$
equals $1$, whereas the un-repaired right-hand side
$2\bigl(2^0 \mathbb{E}_{0,M}^{(1)}(1) + M_1 \cdot 0\bigr)$ equals $2$. -/
theorem erratum_thm_3_11_counterexample :
    ∑ k ∈ range 1,
      qBinom (2 : ℚ) 0 k * (2 : ℚ) ^ k *
        apostolMersenneEulerNumber k 1 1 *
        apostolMersenneEulerNumber (0 - k) 1 1 ≠
      2 * ((2 : ℚ) ^ 0 * apostolMersenneEulerNumber 0 1 1 + qInt (2 : ℚ) 1 * 0) := by
  rw [Finset.sum_range_one, Nat.sub_zero, qBinom_zero_right,
    apostolMersenneEulerNumber_zero 1 (by norm_num)]
  norm_num

end RationalValuesAndCounterexamples

end Papers.arxiv_2606_28400
