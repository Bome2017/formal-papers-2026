module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhichen Liu, "Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients"
(arXiv title: "Prime-Detecting Identities from Dirichlet Inversion"), arXiv:2609.33278
(2026-09-29 source), https://arxiv.org/abs/2609.33278. Original paper copyright (c) 2026
Zhichen Liu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorInverse

/-!
# Lambert-Series Generating Identities, Local Values, and Factorization Cases (`arXiv:2609.33278`)

Formalizes Sections 3 and 4 of Zhichen Liu, *Prime-Detecting Identities from Dirichlet Inversion
and Jordan Totients* (`prime_detecting_identities.tex`),
developing the formal Lambert-series generating identities, Dirichlet-convolution recurrences,
prime-power local evaluations, and canonical prime-exponent trichotomy for $\mu$, $J_k$, and
$\sigma_k^{(-1)}$.

## Main declarations

- **Dirichlet convolution and general Lambert series**:
  - `ArithmeticFunction.dirichlet_convolution_eq_sum_divisors`:
    `(f * g) n = ∑ d ∈ n.divisors, f d * g (n / d)` over any semiring.
  - `ArithmeticFunction.general_lambert_hasSum`,
    `ArithmeticFunction.general_lambert_series_hasSum`,
    `ArithmeticFunction.general_lambert_coeff`: coefficientwise geometric expansion of Lambert
    terms and divisor-sum coefficient formula for `PowerSeries.lambertSeries`.
- **Generating identities and recurrences for $\mu$, $J_k$, and $\sigma_k^{(-1)}$**:
  - `ArithmeticFunction.mobius_lambert_eq`, `ArithmeticFunction.sum_divisors_moebius_eq_one`,
    `ArithmeticFunction.moebius_recurrence_one`, `ArithmeticFunction.moebius_recurrence_of_one_lt`.
  - `ArithmeticFunction.jordan_lambert_eq`, `ArithmeticFunction.sum_divisors_jordan_eq_pow`,
    `ArithmeticFunction.sum_divisors_jordan_eq_npow`,
    `ArithmeticFunction.zeta_mul_jordan_eq_pow`, `ArithmeticFunction.jordan_eq_moebius_mul_pow`,
    `ArithmeticFunction.jordan_one_eq_totient`.
  - `ArithmeticFunction.inverse_lambert_eq`, `ArithmeticFunction.sum_divisors_inverse_eq`,
    `ArithmeticFunction.zeta_mul_inverse_eq`,
    `ArithmeticFunction.inverse_eq_moebius_mul_moebius_pow`,
    `ArithmeticFunction.pow_mul_moebius_pmul_pow_eq_one`,
    `ArithmeticFunction.sigma_mul_moebius_mul_moebius_pmul_pow_eq_one`,
    `ArithmeticFunction.sigmaInverse_recurrence_one`,
    `ArithmeticFunction.sigmaInverse_recurrence_of_one_lt`.
- **Local divisor-sum and prime-power formulas**:
  - `ArithmeticFunction.sigmaInverse_divisor_sum_eq`,
    `ArithmeticFunction.sigmaInverse_divisor_sum_eq'`,
    `ArithmeticFunction.sigmaInverse_prime_power_partial_sum`,
    `ArithmeticFunction.sigmaInverse_prime_power_subtraction`,
    `ArithmeticFunction.sigmaInverse_prime_power_cases`.
  - `ArithmeticFunction.jordanTotient_divisor_sum_eq`,
    `ArithmeticFunction.jordanTotient_euler_product`,
    `ArithmeticFunction.jordanTotient_prime_power_eq`.
- **Factorization trichotomy and casewise evaluations**:
  - `ArithmeticFunction.factorizationCases_trichotomy`,
    `ArithmeticFunction.factorizationCase_squarefree`,
    `ArithmeticFunction.factorizationCase_squarefree_indexed`,
    `ArithmeticFunction.factorizationCase_cube`,
    `ArithmeticFunction.factorizationCase_ab2_existsUnique`,
    `ArithmeticFunction.factorizationCase_ab2_prime_exponents`,
    `ArithmeticFunction.factorizationCase_ab2_values`.

## Source correspondence

- Section 3 (, `prime_detecting_identities.tex`, lines 187–296):
  - :
    `ArithmeticFunction.dirichlet_convolution_eq_sum_divisors`.
  - : `ArithmeticFunction.general_lambert_hasSum`,
    `ArithmeticFunction.general_lambert_series_hasSum`, `ArithmeticFunction.general_lambert_coeff`.
  - : `ArithmeticFunction.mobius_lambert_eq`.
  - : `ArithmeticFunction.sum_divisors_moebius_eq_one`.
  - : `ArithmeticFunction.moebius_recurrence_one`,
    `ArithmeticFunction.moebius_recurrence_of_one_lt`.
  - : `ArithmeticFunction.jordan_lambert_eq`.
  - : `ArithmeticFunction.sum_divisors_jordan_eq_pow`,
    `ArithmeticFunction.sum_divisors_jordan_eq_npow`, `ArithmeticFunction.zeta_mul_jordan_eq_pow`.
  - : `ArithmeticFunction.jordan_eq_moebius_mul_pow`,
    `ArithmeticFunction.jordan_one_eq_totient`.
  - : `ArithmeticFunction.inverse_lambert_eq`.
  - : `ArithmeticFunction.sum_divisors_inverse_eq`,
    `ArithmeticFunction.zeta_mul_inverse_eq`.
  - :
    `ArithmeticFunction.inverse_eq_moebius_mul_moebius_pow`.
  - :
    `ArithmeticFunction.pow_mul_moebius_pmul_pow_eq_one`.
  - :
    `ArithmeticFunction.sigma_mul_moebius_mul_moebius_pmul_pow_eq_one`.
  - : `ArithmeticFunction.sigmaInverse_recurrence_one`,
    `ArithmeticFunction.sigmaInverse_recurrence_of_one_lt`.
- Section 4 (`prime_detecting_identities.tex`, lines 298–432):
  - : `ArithmeticFunction.sigmaInverse_divisor_sum_eq`,
    `ArithmeticFunction.sigmaInverse_divisor_sum_eq'`.
  - :
    `ArithmeticFunction.sigmaInverse_prime_power_partial_sum`.
  - :
    `ArithmeticFunction.sigmaInverse_prime_power_subtraction`.
  - : `ArithmeticFunction.sigmaInverse_prime_power_cases`.
  - : `ArithmeticFunction.jordanTotient_divisor_sum_eq`,
    `ArithmeticFunction.jordanTotient_euler_product`.
  - : `ArithmeticFunction.jordanTotient_prime_power_eq`.
  - : `ArithmeticFunction.factorizationCases_trichotomy`.
  - : `ArithmeticFunction.factorizationCase_squarefree`,
    `ArithmeticFunction.factorizationCase_squarefree_indexed`.
  - : `ArithmeticFunction.factorizationCase_cube`.
  - : `ArithmeticFunction.factorizationCase_ab2_existsUnique`,
    `ArithmeticFunction.factorizationCase_ab2_prime_exponents`.
  - : `ArithmeticFunction.factorizationCase_ab2_values`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PowerSeries
export PaperLib.PowerSeries (lambertTerm lambertSeries)
end PowerSeries

namespace ArithmeticFunction

open scoped zeta Moebius sigma omega

/-! ### Section 3: Lambert-series generating identities and Dirichlet recurrences -/

section Generating

/-- Dirichlet convolution of two arithmetic functions `f` and `g` over any semiring `R` equals
the divisor sum `(f * g) n = ∑ d ∈ n.divisors, f d * g (n / d)`. -/
theorem dirichlet_convolution_eq_sum_divisors {R : Type*} [Semiring R]
    (f g : ArithmeticFunction R) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y ↦ f x * g y]

section WithPiTopology

open scoped PowerSeries.WithPiTopology

/-- Coefficientwise geometric series expansion in `PowerSeries.WithPiTopology`: for every
arithmetic function `a : ArithmeticFunction R` and `r ≥ 1`, the formal series
`∑' m : ℕ, C (a r) * X ^ (r * (m + 1))` converges to `PowerSeries.lambertTerm (a r) r r`. -/
theorem general_lambert_hasSum {R : Type*} [Semiring R] [TopologicalSpace R]
    (a : ArithmeticFunction R) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun m : ℕ ↦ PowerSeries.C (a r) * PowerSeries.X ^ (r * (m + 1)))
      (PowerSeries.lambertTerm (a r) r r) :=
  PowerSeries.hasSum_lambertTerm_pow (a r) hr

/-- Coefficientwise convergence in `PowerSeries.WithPiTopology` of the shifted Lambert terms
`PowerSeries.lambertTerm (a (r + 1)) (r + 1) (r + 1)` to `PowerSeries.lambertSeries a`. -/
theorem general_lambert_series_hasSum {R : Type*} [Semiring R] [TopologicalSpace R]
    (a : ArithmeticFunction R) :
    HasSum (fun r : ℕ ↦ PowerSeries.lambertTerm (a (r + 1)) (r + 1) (r + 1))
      (PowerSeries.lambertSeries a) :=
  PaperLib.PowerSeries.hasSum_lambertSeries a

end WithPiTopology

/-- For every arithmetic function `a : ArithmeticFunction R` and `n : ℕ`, the `n`-th coefficient
of `PowerSeries.lambertSeries a` is the divisor sum `∑ d ∈ n.divisors, a d`. -/
theorem general_lambert_coeff {R : Type*} [Semiring R] (a : ArithmeticFunction R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.lambertSeries a) = ∑ d ∈ n.divisors, a d :=
  PaperLib.PowerSeries.coeff_lambertSeries a n

/-- Formal Lambert-series identity for the Möbius function:
`PowerSeries.lambertSeries (fun r ↦ (μ r : R)) = PowerSeries.X` over any ring `R`. -/
theorem mobius_lambert_eq (R : Type*) [Ring R] :
    PowerSeries.lambertSeries (fun r ↦ (μ r : R)) = PowerSeries.X :=
  PowerSeries.lambertSeries_moebius R

/-- Divisor-sum identity for the Möbius function:
`∑ d ∈ n.divisors, μ d = (1 : ArithmeticFunction ℤ) n`, where `(1 : ArithmeticFunction ℤ) n`
equals `1` if `n = 1` and `0` otherwise. -/
theorem sum_divisors_moebius_eq_one (n : ℕ) :
    ∑ d ∈ n.divisors, μ d = (1 : ArithmeticFunction ℤ) n := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]

/-- Base case of the Möbius divisor recurrence: `μ 1 = 1`. -/
theorem moebius_recurrence_one : μ 1 = 1 :=
  moebius_apply_one

/-- Recursive proper-divisor identity for the Möbius function: for `1 < n`,
`μ n = - ∑ d ∈ n.properDivisors, μ d`. -/
theorem moebius_recurrence_of_one_lt {n : ℕ} (hn : 1 < n) :
    μ n = - ∑ d ∈ n.properDivisors, μ d := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)
  have hn1 : n ≠ 1 := Nat.ne_of_gt hn
  have hsum := sum_divisors_moebius_eq_one n
  rw [← Nat.cons_self_properDivisors hn0, Finset.sum_cons, one_apply_ne hn1] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Formal Lambert-series identity for Jordan's totient `J_k`:
`PowerSeries.lambertSeries (fun r ↦ (jordanTotient k r : R))` equals
`PowerSeries.mk fun n ↦ (ArithmeticFunction.pow k n : R)` over any semiring `R`. -/
theorem jordan_lambert_eq (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.lambertSeries (fun r ↦ (jordanTotient k r : R)) =
      PowerSeries.mk fun n ↦ (ArithmeticFunction.pow k n : R) :=
  PowerSeries.lambertSeries_jordanTotient R k

/-- Divisor-sum identity for Jordan's totient:
`∑ d ∈ n.divisors, jordanTotient k d = ArithmeticFunction.pow k n` for all `k, n : ℕ`. -/
theorem sum_divisors_jordan_eq_pow (k n : ℕ) :
    ∑ d ∈ n.divisors, jordanTotient k d = ArithmeticFunction.pow k n :=
  sum_divisors_jordanTotient k n

/-- For every nonzero `n : ℕ` and `k : ℕ`, `∑ d ∈ n.divisors, jordanTotient k d = n ^ k`. -/
theorem sum_divisors_jordan_eq_npow {k n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, jordanTotient k d = n ^ k := by
  rw [sum_divisors_jordan_eq_pow, pow_apply, ite_eq_right fun h ↦ hn h.2]

/-- Dirichlet convolution form of the Jordan totient divisor identity:
`ζ * jordanTotient k = ArithmeticFunction.pow k` in `ArithmeticFunction ℕ`. -/
theorem zeta_mul_jordan_eq_pow (k : ℕ) :
    ζ * jordanTotient k = ArithmeticFunction.pow k := by
  rw [zeta_mul_comm, jordanTotient_mul_zeta]

/-- Möbius convolution formula for Jordan's totient in `ArithmeticFunction ℤ`:
`(jordanTotient k : ArithmeticFunction ℤ) = μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ)`.
-/
theorem jordan_eq_moebius_mul_pow (k : ℕ) :
    (jordanTotient k : ArithmeticFunction ℤ) =
      μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
  calc
    (jordanTotient k : ArithmeticFunction ℤ)
      = (1 : ArithmeticFunction ℤ) * (jordanTotient k : ArithmeticFunction ℤ) := (one_mul _).symm
    _ = (μ * (ζ : ArithmeticFunction ℤ)) * (jordanTotient k : ArithmeticFunction ℤ) := by
        rw [moebius_mul_coe_zeta]
    _ = μ * ((ζ : ArithmeticFunction ℤ) * (jordanTotient k : ArithmeticFunction ℤ)) :=
        mul_assoc _ _ _
    _ = μ * (↑(ζ * jordanTotient k) : ArithmeticFunction ℤ) := by rw [natCoe_mul]
    _ = μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
        rw [zeta_mul_jordan_eq_pow]

/-- At `k = 1`, Jordan's totient equals Euler's totient: `jordanTotient 1 = totient`. -/
theorem jordan_one_eq_totient : jordanTotient 1 = totient :=
  jordanTotient_one_left

/-- Formal Lambert-series identity for the Dirichlet inverse `sigmaInverse k`:
`PowerSeries.lambertSeries (fun r ↦ (sigmaInverse k r : R))` equals
`PowerSeries.mk fun n ↦ (μ n : R) * (n : R) ^ k` over any ring `R`. -/
theorem inverse_lambert_eq (R : Type*) [Ring R] (k : ℕ) :
    PowerSeries.lambertSeries (fun r ↦ (sigmaInverse k r : R)) =
      PowerSeries.mk fun n ↦ (μ n : R) * (n : R) ^ k :=
  PowerSeries.lambertSeries_sigmaInverse R k

/-- Divisor-sum identity for `sigmaInverse k`:
`∑ d ∈ n.divisors, sigmaInverse k d = (n : ℤ) ^ k * μ n` for all `k, n : ℕ`. -/
theorem sum_divisors_inverse_eq (k n : ℕ) :
    ∑ d ∈ n.divisors, sigmaInverse k d = (n : ℤ) ^ k * μ n := by
  rw [sum_divisors_sigmaInverse, mul_comm]

/-- Dirichlet convolution form of the `sigmaInverse k` divisor-sum identity:
`(ζ : ArithmeticFunction ℤ) * sigmaInverse k = (μ).pmul (ArithmeticFunction.pow k)`. -/
theorem zeta_mul_inverse_eq (k : ℕ) :
    (ζ : ArithmeticFunction ℤ) * sigmaInverse k =
      (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) :=
  zeta_mul_sigmaInverse k

/-- Convolution factorization `sigmaInverse k = μ * (μ).pmul (ArithmeticFunction.pow k)` in
`ArithmeticFunction ℤ`. -/
theorem inverse_eq_moebius_mul_moebius_pow (k : ℕ) :
    sigmaInverse k = μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) :=
  sigmaInverse_eq_moebius_mul_moebius_pmul_pow k

/-- Dirichlet inverse verification for the completely multiplicative power function `pow k`:
`(pow k : ArithmeticFunction ℤ) * (μ).pmul (pow k : ArithmeticFunction ℤ) = 1`. -/
theorem pow_mul_moebius_pmul_pow_eq_one (k : ℕ) :
    (ArithmeticFunction.pow k : ArithmeticFunction ℤ) *
        (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ) =
      1 := by
  have hpow : (ArithmeticFunction.pow k : ArithmeticFunction ℤ).IsCompletelyMultiplicative :=
    (isCompletelyMultiplicative_pow k).natCast
  have hinv := hpow.mul_moebius_pmul
  rwa [intCoe_int] at hinv

/-- Direct Dirichlet-inverse verification for `σ k`:
`(σ k : ArithmeticFunction ℤ) * (μ * (μ).pmul (pow k : ArithmeticFunction ℤ)) = 1`. -/
theorem sigma_mul_moebius_mul_moebius_pmul_pow_eq_one (k : ℕ) :
    (σ k : ArithmeticFunction ℤ) *
        (μ * (μ).pmul (ArithmeticFunction.pow k : ArithmeticFunction ℤ)) =
      1 := by
  have hσ : (σ k : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
    rw [← natCoe_mul, zeta_mul_pow_eq_sigma]
  rw [hσ, mul_mul_mul_comm, coe_zeta_mul_moebius, pow_mul_moebius_pmul_pow_eq_one, mul_one]

/-- Base case of the `sigmaInverse k` recurrence: `sigmaInverse k 1 = 1`. -/
theorem sigmaInverse_recurrence_one (k : ℕ) : sigmaInverse k 1 = 1 :=
  sigmaInverse_one k

/-- Proper-divisor recurrence for `sigmaInverse k`: for every `1 < n` and `k : ℕ`,
`sigmaInverse k n = (n : ℤ) ^ k * μ n - ∑ d ∈ n.properDivisors, sigmaInverse k d`. -/
theorem sigmaInverse_recurrence_of_one_lt {k n : ℕ} (hn : 1 < n) :
    sigmaInverse k n = (n : ℤ) ^ k * μ n - ∑ d ∈ n.properDivisors, sigmaInverse k d := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)
  have hsum := sum_divisors_inverse_eq k n
  rw [← Nat.cons_self_properDivisors hn0, Finset.sum_cons] at hsum
  exact eq_sub_of_add_eq hsum

end Generating

/-! ### Section 4: Local values and factorization cases -/

section LocalValuesAndCases

/-- Divisor-sum expansion of `sigmaInverse k n`:
`sigmaInverse k n = ∑ d ∈ n.divisors, μ d * μ (n / d) * ((n / d : ℕ) : ℤ) ^ k`. -/
theorem sigmaInverse_divisor_sum_eq (k n : ℕ) :
    sigmaInverse k n = ∑ d ∈ n.divisors, μ d * μ (n / d) * ((n / d : ℕ) : ℤ) ^ k :=
  sigmaInverse_apply_eq_sum_divisors' k n

/-- Complementary divisor-sum expansion of `sigmaInverse k n`:
`sigmaInverse k n = ∑ d ∈ n.divisors, (d : ℤ) ^ k * μ d * μ (n / d)`. -/
theorem sigmaInverse_divisor_sum_eq' (k n : ℕ) :
    sigmaInverse k n = ∑ d ∈ n.divisors, (d : ℤ) ^ k * μ d * μ (n / d) := by
  rw [sigmaInverse_divisor_sum_eq, ← Nat.sum_div_divisors]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  rw [Nat.div_div_self hd_dvd hn0]
  ring

/-- Partial sum of `sigmaInverse k` over prime powers `p ^ j` (`0 ≤ j ≤ a`):
`∑ j ∈ Finset.range (a + 1), sigmaInverse k (p ^ j) = ((p : ℤ) ^ k) ^ a * μ (p ^ a)`. -/
theorem sigmaInverse_prime_power_partial_sum {k p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), sigmaInverse k (p ^ j) = ((p : ℤ) ^ k) ^ a * μ (p ^ a) := by
  rw [sum_range_sigmaInverse_prime_pow hp a, mul_comm, ← _root_.pow_mul, mul_comm a k,
    _root_.pow_mul]

/-- Successor subtraction formula for `sigmaInverse k` at prime powers: for any prime `p` and
`1 ≤ a`, `sigmaInverse k (p ^ a)` equals
`((p : ℤ) ^ k) ^ a * μ (p ^ a) - ((p : ℤ) ^ k) ^ (a - 1) * μ (p ^ (a - 1))`. -/
theorem sigmaInverse_prime_power_subtraction {k p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    sigmaInverse k (p ^ a) =
      ((p : ℤ) ^ k) ^ a * μ (p ^ a) - ((p : ℤ) ^ k) ^ (a - 1) * μ (p ^ (a - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel]
  have h1 := sigmaInverse_prime_power_partial_sum (k := k) hp (r + 1)
  have h0 := sigmaInverse_prime_power_partial_sum (k := k) hp r
  rw [Finset.sum_range_succ, h0] at h1
  exact eq_sub_of_add_eq' h1

/-- Piecewise evaluation of `sigmaInverse k` at all prime powers `p ^ a` (`a : ℕ`). -/
theorem sigmaInverse_prime_power_cases {k p a : ℕ} (hp : p.Prime) :
    sigmaInverse k (p ^ a) =
      if a = 0 then 1
      else if a = 1 then -((p : ℤ) ^ k + 1)
      else if a = 2 then (p : ℤ) ^ k
      else 0 :=
  sigmaInverse_apply_prime_pow hp

/-- Divisor-sum formula for Jordan's totient:
`(jordanTotient k n : ℤ) = ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) ^ k`. -/
theorem jordanTotient_divisor_sum_eq (k n : ℕ) :
    (jordanTotient k n : ℤ) = ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) ^ k := by
  have h := DFunLike.congr_fun (coe_jordanTotient_int_eq_pow_mul_moebius k) n
  rw [natCoe_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦
      (ArithmeticFunction.pow k : ArithmeticFunction ℤ) x * μ y] at h
  rw [h]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [natCoe_apply, pow_apply, ite_eq_right fun hc ↦ hd0 hc.2, Nat.cast_pow, mul_comm]

/-- Euler-product formula for Jordan's totient over any characteristic-zero field `R`:
for `n ≠ 0`, `(jordanTotient k n : R) = (n : R) ^ k * ∏ p ∈ n.primeFactors, (1 - ((p : R) ^ k)⁻¹)`.
-/
theorem jordanTotient_euler_product {R : Type*} [Field R] [CharZero R] (k : ℕ)
    {n : ℕ} (hn : n ≠ 0) :
    (jordanTotient k n : R) =
      (n : R) ^ k * ∏ p ∈ n.primeFactors, (1 - ((p : R) ^ k)⁻¹) :=
  jordanTotient_cast_eq_mul_prod k hn

/-- Prime-power evaluation of Jordan's totient: for any prime `p` and `1 ≤ a`,
`jordanTotient k (p ^ a) = (p ^ k) ^ (a - 1) * (p ^ k - 1)`. -/
theorem jordanTotient_prime_power_eq {k p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    jordanTotient k (p ^ a) = (p ^ k) ^ (a - 1) * (p ^ k - 1) := by
  rw [jordanTotient_apply_prime_pow hp (by omega), _root_.pow_mul]

/-- Prime-exponent trichotomy for `1 < n`: every `n > 1` satisfies exactly one of `Squarefree n`,
`∃ p, p.Prime ∧ p ^ 3 ∣ n`, or `n.Cubefree ∧ ¬ Squarefree n`. -/
theorem factorizationCases_trichotomy {n : ℕ} (hn : 1 < n) :
    (Squarefree n ∨ (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) ∨ (n.Cubefree ∧ ¬ Squarefree n)) ∧
      ¬ (Squarefree n ∧ (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n)) ∧
      ¬ (Squarefree n ∧ (n.Cubefree ∧ ¬ Squarefree n)) ∧
      ¬ ((∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) ∧ (n.Cubefree ∧ ¬ Squarefree n)) :=
  Nat.primeExponent_trichotomy hn

/-- Evaluation of `sigmaInverse k`, `μ`, and `jordanTotient k` on a squarefree natural number `n`
in terms of its distinct prime factors `n.primeFactors` and count `ω n`. -/
theorem factorizationCase_squarefree {k n : ℕ} (hn : Squarefree n) :
    sigmaInverse k n = (-1 : ℤ) ^ ω n * ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k + 1) ∧
      μ n = (-1 : ℤ) ^ ω n ∧
      jordanTotient k n = ∏ p ∈ n.primeFactors, (p ^ k - 1) := by
  have hμ : μ n = (-1 : ℤ) ^ ω n := by
    rw [moebius_apply_of_squarefree hn,
      ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn]
  refine ⟨?_, hμ, jordanTotient_apply_of_squarefree hn⟩
  rw [sigmaInverse_apply_of_squarefree hn, sigma_apply_of_squarefree hn, hμ, Nat.cast_prod]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun p _ ↦ by push_cast; rfl)

/-- Indexed squarefree evaluation: if `p : Fin r → ℕ` is an injective family of primes with
product `n = ∏ j, p j`, then `sigmaInverse k n = (-1) ^ r * ∏ j, ((p j : ℤ) ^ k + 1)`,
`μ n = (-1) ^ r`, and `jordanTotient k n = ∏ j, (p j ^ k - 1)`. -/
theorem factorizationCase_squarefree_indexed {k r n : ℕ} (p : Fin r → ℕ)
    (hinj : Function.Injective p) (hprime : ∀ j : Fin r, (p j).Prime)
    (hn : n = ∏ j : Fin r, p j) :
    sigmaInverse k n = (-1 : ℤ) ^ r * ∏ j : Fin r, ((p j : ℤ) ^ k + 1) ∧
      μ n = (-1 : ℤ) ^ r ∧
      jordanTotient k n = ∏ j : Fin r, (p j ^ k - 1) := by
  let s : Finset ℕ := Finset.univ.image p
  have hs_prime : ∀ q ∈ s, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    exact hprime j
  have hprod : n = ∏ q ∈ s, q := by
    rw [hn, Finset.prod_image fun i _ j _ h ↦ hinj h]
  have hpf : n.primeFactors = s := by
    rw [hprod, Nat.primeFactors_prod hs_prime]
  have hsf : Squarefree n := by
    have h := Nat.squarefree_prod_primeFactors n
    rwa [hpf, ← hprod] at h
  have hω : ω n = r := by
    rw [cardDistinctFactors_eq_card_primeFactors, hpf,
      Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  obtain ⟨hσ, hμ, hJ⟩ := factorizationCase_squarefree (k := k) hsf
  rw [hω, hpf] at hσ
  rw [hω] at hμ
  rw [hpf] at hJ
  refine ⟨?_, hμ, ?_⟩
  · rwa [Finset.prod_image fun i _ j _ h ↦ hinj h] at hσ
  · rwa [Finset.prod_image fun i _ j _ h ↦ hinj h] at hJ

/-- Case II evaluation for `k ≥ 1`, `n ≠ 0`, and a prime `p` with `p ^ 3 ∣ n`:
`sigmaInverse k n = 0`, `μ n = 0`, and `0 < jordanTotient k n`. -/
theorem factorizationCase_cube {k n p : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) (hp : p.Prime)
    (hp3 : p ^ 3 ∣ n) :
    sigmaInverse k n = 0 ∧ μ n = 0 ∧ 0 < jordanTotient k n := by
  have hnsf : ¬ Squarefree n := by
    intro hsf
    have hp2 : p * p ∣ n := dvd_trans ⟨p, by ring⟩ hp3
    exact hp.not_isUnit (hsf p hp2)
  exact ⟨sigmaInverse_eq_zero_of_prime_cube_dvd hp hp3, moebius_eq_zero_of_not_squarefree hnsf,
    jordanTotient_pos (by omega) hn⟩

/-- Unique canonical factorization `n = a * b ^ 2` for a cube-free non-squarefree integer `n`,
with `Squarefree a`, `Squarefree b`, `a.Coprime b`, and `1 < b`. -/
theorem factorizationCase_ab2_existsUnique {n : ℕ} (hn : n.Cubefree ∧ ¬ Squarefree n) :
    ∃! x : ℕ × ℕ,
      Squarefree x.1 ∧ Squarefree x.2 ∧ x.1.Coprime x.2 ∧ 1 < x.2 ∧ n = x.1 * x.2 ^ 2 :=
  Nat.existsUnique_squarefree_mul_sq_of_cubefree_not_squarefree hn.1 hn.2

/-- Prime-exponent characterization of `a * b ^ 2` for coprime squarefree `a, b`: primes dividing
`a` have multiplicity `1` in `a * b ^ 2`, and primes dividing `b` have multiplicity `2`. -/
theorem factorizationCase_ab2_prime_exponents {a b p : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) (hp : p.Prime) :
    (p ∣ a → (a * b ^ 2).factorization p = 1) ∧
      (p ∣ b → (a * b ^ 2).factorization p = 2) := by
  have hmul : (a * b ^ 2).factorization p = a.factorization p + 2 * b.factorization p := by
    rw [Nat.factorization_mul ha.ne_zero (pow_ne_zero 2 hb.ne_zero), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have ha_le := ha.natFactorization_le_one p
  have hb_le := hb.natFactorization_le_one p
  refine ⟨fun hpa ↦ ?_, fun hpb ↦ ?_⟩
  · have ha_pos : 1 ≤ a.factorization p := (hp.pow_dvd_iff_le_factorization ha.ne_zero).mp (by
      rwa [_root_.pow_one])
    have hnpb : ¬ p ∣ b := fun hpb ↦ hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpb
    omega
  · have hb_pos : 1 ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb.ne_zero).mp (by
      rwa [_root_.pow_one])
    have hnpa : ¬ p ∣ a := fun hpa ↦ hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have ha0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpa
    omega

/-- Case III evaluation on `a * b ^ 2` for `Squarefree a`, `Squarefree b`, `a.Coprime b`, and
`1 < b`: `sigmaInverse k (a * b ^ 2) = μ a * (b : ℤ) ^ k * (σ k a : ℤ)`, `μ (a * b ^ 2) = 0`, and
`jordanTotient k (a * b ^ 2) = b ^ k * jordanTotient k a * jordanTotient k b`. -/
theorem factorizationCase_ab2_values {k a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) (hb1 : 1 < b) :
    sigmaInverse k (a * b ^ 2) = μ a * (b : ℤ) ^ k * (σ k a : ℤ) ∧
      μ (a * b ^ 2) = 0 ∧
      jordanTotient k (a * b ^ 2) = b ^ k * jordanTotient k a * jordanTotient k b := by
  have hσ : sigmaInverse k (a * b ^ 2) = μ a * (b : ℤ) ^ k * (σ k a : ℤ) := by
    rw [sigmaInverse_apply_of_squarefree_mul_sq ha hb hab, mul_right_comm]
  have hnsf : ¬ Squarefree (a * b ^ 2) := by
    intro hsf
    have hunit : IsUnit b := hsf b ⟨a, by ring⟩
    rw [Nat.isUnit_iff] at hunit
    omega
  have hμ : μ (a * b ^ 2) = 0 := moebius_eq_zero_of_not_squarefree hnsf
  have hJ : jordanTotient k (a * b ^ 2) = b ^ k * jordanTotient k a * jordanTotient k b := by
    rw [jordanTotient_apply_of_squarefree_mul_sq ha hb hab, hab.primeFactors_mul,
      Finset.prod_union hab.disjoint_primeFactors, ← jordanTotient_apply_of_squarefree ha,
      ← jordanTotient_apply_of_squarefree hb, mul_assoc]
  exact ⟨hσ, hμ, hJ⟩

end LocalValuesAndCases

end ArithmeticFunction
