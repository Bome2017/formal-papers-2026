module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Zhong Zhuang, "Coprime pairs
   with equal sum of divisors, assuming smooth shifted primes", arXiv:2610.15674,
   https://arxiv.org/abs/2610.15674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Rankin

/-!
# Prime-Product Families, Divisor-Sum Fibers, and Shared-Prime Bounds

This module formalizes under standard Lean axioms the combinatorial and analytic family bounds of
Section 3.1–3.3 of Shisheng Li and Zhong Zhuang, *Coprime pairs with equal sum of divisors,
assuming smooth shifted primes* (`arXiv:2610.15674v1`):
* the family `primeProductFamily P k` of products of $k$-element subsets of a finite prime
  set $\mathcal{P}$, its squarefreeness, prime-factor recovery, exact cardinality $\binom{M}{k}$,
  elementary binomial lower bound $\binom{M}{k} \ge (M / k)^k$, size bounds, and multiplicative
  divisor-sum formula $\sigma_1(a) = \prod_{p \mid a} (p + 1) \in \mathcal{S}(x, z)$;
* the elementary prime-power exponent upper bound
  $|\mathcal{S}(x, z)| \le (1 + \log x / \log 2)^z$ on $z$-smooth integers in $[1, x]$ and the
  sublinear logarithmic growth $\log |\mathcal{S}(x, (\log x)^{1/2})| / \log x \to 0$ as
  $x \to \infty$;
* the Cauchy–Schwarz lower bound $|\{(a, b) \in \mathcal{A}^2 : \sigma_1(a) = \sigma_1(b)\}| \ge
  |\mathcal{A}|^2 / |S|$ via fiber counts `Papers.arxiv_2610_15674.sigmaFiberCount`;
* upper bounds on ordered pairs sharing at least $t$ prime factors
  (`manySharedPrimePairs`) via $\binom{M}{k - t} \le \binom{M}{k} (2 k / M)^t$, and lower
  bounds and off-diagonal distinctness for `goodOrderedPairs`, witnessed on the concrete
  benchmark pair $(154, 165)$ for $\mathcal{P} = \{2, 3, 5, 7, 11\}$, $k = 3$, $t = 2$.

## Main declarations

- `primeProductFamily`, `squarefree_of_mem_primeProductFamily`,
  `card_primeProductFamily_of_primes`, `div_pow_le_choose`,
  `Papers.arxiv_2610_15674.sigma_one_of_mem_primeProductFamily`,
  `sigma_one_mem_smoothUpToReal_of_mem_primeProductFamily`: prime-product family
  $\mathcal{A}$, cardinality and binomial bounds, and smoothness of $\sigma_1(a)$
- `Papers.arxiv_2610_15674.card_smoothUpToReal_le_one_add_log_div_log_two_rpow`,
  `tendsto_log_card_smoothUpToReal_sqrt_log_div_log`: smooth-count upper bound and
  $\log U = o(\log x)$ asymptotic
- `Papers.arxiv_2610_15674.sigmaFiberCount`, `Papers.arxiv_2610_15674.equalSigmaOrderedPairs`,
  `Papers.arxiv_2610_15674.card_equalSigmaOrderedPairs_eq_sum_sq`,
  `div_le_card_equalSigmaOrderedPairs`: $\sigma_1$-fiber counts and Cauchy–Schwarz lower
  bound on equal-$\sigma_1$ pairs
- `Papers.arxiv_2610_15674.manySharedPrimePairs`, `Papers.arxiv_2610_15674.goodOrderedPairs`,
  `card_manySharedPrimePairs_le`, `choose_sub_le_choose_mul_two_mul_div_pow`,
  `Papers.arxiv_2610_15674.card_manySharedPrimePairs_le_sq_mul`,
  `Papers.arxiv_2610_15674.card_equalSigmaOrderedPairs_sub_le_card_goodOrderedPairs`,
  `ne_of_mem_goodOrderedPairs`, `mem_goodOrderedPairs_benchmark`: shared-prime
  pair estimates, good ordered pairs, and intended-domain benchmark witness

## Source correspondence

Corresponds to `erdos824.tex` (`arXiv:2610.15674v1`), Section 3
(`\label{sec:reduction}`):
- Subsection 3.1 (`erdos824.tex`, lines 93–97, `\label{eq:N}`): `primeProductFamily`,
  `pos_of_mem_primeProductFamily`, `one_le_of_mem_primeProductFamily`,
  `one_lt_of_mem_primeProductFamily`, `squarefree_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.primeFactors_prod_of_subset_primes`,
  `Papers.arxiv_2610_15674.primeFactors_mem_powersetCard_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.prod_primeFactors_of_mem_primeProductFamily`,
  `injOn_prod_powersetCard_of_primes`, `card_primeProductFamily_of_primes`,
  `Papers.arxiv_2610_15674.pow_le_pow_mul_choose`, `Papers.arxiv_2610_15674.div_pow_le_choose`,
  `Papers.arxiv_2610_15674.cast_le_pow_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.cast_lt_add_one_pow_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.cast_le_add_one_pow_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.sigma_one_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.cast_sigma_one_le_add_one_pow_of_mem_primeProductFamily`,
  `Papers.arxiv_2610_15674.sigma_one_mem_smoothUpToReal_of_mem_primeProductFamily`
- Subsection 3.1 (`erdos824.tex`, lines 98–101, `\label{eq:U}`):
  `Papers.arxiv_2610_15674.card_smoothUpToReal_le_one_add_log_div_log_two_rpow`,
  `Papers.arxiv_2610_15674.tendsto_log_card_smoothUpToReal_sqrt_log_div_log`
- Subsection 3.2 (`erdos824.tex`, lines 103–106): `Papers.arxiv_2610_15674.sigmaFiberCount`,
  `equalSigmaOrderedPairs`, `sum_sigmaFiberCount_eq_card`,
  `card_equalSigmaOrderedPairs_eq_sum_sq`, `div_le_card_equalSigmaOrderedPairs`
- Subsection 3.3 (`erdos824.tex`, lines 108–118): `Papers.arxiv_2610_15674.manySharedPrimePairs`,
  `goodOrderedPairs`, `card_manySharedPrimePairs_le`,
  `Papers.arxiv_2610_15674.choose_sub_le_choose_mul_two_mul_div_pow`,
  `Papers.arxiv_2610_15674.card_manySharedPrimePairs_le_sq_mul`,
  `Papers.arxiv_2610_15674.card_equalSigmaOrderedPairs_sub_le_card_goodOrderedPairs`,
  `ne_of_mem_goodOrderedPairs`, `mem_goodOrderedPairs_benchmark`
-/

@[expose] public section

namespace Papers.arxiv_2610_15674

/-! ### Subsection 3.1: The Prime-Product Family -/

section PrimeProductFamily

/-- The finite set of products of `k`-element subsets of a finite set `P` of natural numbers.
When `P` consists of primes, this is the family $\mathcal{A}$ of products of `k` distinct primes
from `P`. -/
def primeProductFamily (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image fun S ↦ ∏ p ∈ S, p

/-- Explicit definition of `Papers.arxiv_2610_15674.primeProductFamily`. -/
theorem primeProductFamily_def (P : Finset ℕ) (k : ℕ) :
    primeProductFamily P k = (P.powersetCard k).image fun S ↦ ∏ p ∈ S, p :=
  rfl

/-- A natural number `a` belongs to `primeProductFamily P k` if and only if `a` is the product of a
subset `S ⊆ P` of cardinality `k`. -/
@[simp, grind =]
theorem mem_primeProductFamily {P : Finset ℕ} {k a : ℕ} :
    a ∈ primeProductFamily P k ↔ ∃ S, S ⊆ P ∧ S.card = k ∧ ∏ p ∈ S, p = a := by
  simp [primeProductFamily, Finset.mem_powersetCard, and_assoc]

/-- Every element of `primeProductFamily P k` for a finite set `P` of primes is strictly
positive. -/
theorem pos_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k a : ℕ}
    (ha : a ∈ primeProductFamily P k) : 0 < a := by
  obtain ⟨S, hSP, _, rfl⟩ := mem_primeProductFamily.mp ha
  exact Finset.prod_pos fun p hp ↦ (hP p (hSP hp)).pos

/-- Every element of `primeProductFamily P k` for a finite set `P` of primes is at least `1`. -/
theorem one_le_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k a : ℕ}
    (ha : a ∈ primeProductFamily P k) : 1 ≤ a :=
  pos_of_mem_primeProductFamily hP ha

/-- When `1 ≤ k`, every element of `primeProductFamily P k` for a finite set `P` of primes is
strictly greater than `1`. -/
theorem one_lt_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k a : ℕ}
    (hk : 1 ≤ k) (ha : a ∈ primeProductFamily P k) : 1 < a := by
  obtain ⟨S, hSP, hScard, rfl⟩ := mem_primeProductFamily.mp ha
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [← Finset.mul_prod_erase S (fun p ↦ p) hq]
  have hq_gt : 1 < q := (hP q (hSP hq)).one_lt
  have hrest : 1 ≤ ∏ p ∈ S.erase q, p :=
    Finset.prod_pos fun p hp ↦ (hP p (hSP (Finset.mem_of_mem_erase hp))).pos
  nlinarith

private theorem squarefree_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact squarefree_one
  | insert q T hq ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun r hr ↦ ?_, hq_prime.squarefree, ih hT_prime⟩
    exact (Nat.coprime_primes hq_prime (hT_prime r hr)).mpr fun hqr ↦ hq (hqr ▸ hr)

/-- Every element of `primeProductFamily P k` for a finite set `P` of primes is squarefree. -/
theorem squarefree_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k a : ℕ}
    (ha : a ∈ primeProductFamily P k) : Squarefree a := by
  obtain ⟨S, hSP, _, rfl⟩ := mem_primeProductFamily.mp ha
  exact squarefree_prod_of_primes fun p hp ↦ hP p (hSP hp)

/-- The set of prime factors of the product of any subset `S` of a finite prime set `P` equals `S`
itself. -/
theorem primeFactors_prod_of_subset_primes {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hSP : S ⊆ P) : (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hq_prime : q.Prime := hP q (hSP (Finset.mem_insert_self q T))
    have hTP : T ⊆ P := fun p hp ↦ hSP (Finset.mem_insert_of_mem hp)
    have hT_ne : (∏ p ∈ T, p) ≠ 0 :=
      (Finset.prod_pos fun p hp ↦ (hP p (hTP hp)).pos).ne'
    rw [Finset.prod_insert hq, Nat.primeFactors_mul hq_prime.ne_zero hT_ne,
      hq_prime.primeFactors, ih hTP, Finset.singleton_union]

/-- For every `a ∈ primeProductFamily P k` (with `P` consisting of primes), `a.primeFactors` is a
`k`-element subset of `P` whose product recovers `a`. -/
theorem primeFactors_mem_powersetCard_of_mem_primeProductFamily {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k a : ℕ} (ha : a ∈ primeProductFamily P k) :
    a.primeFactors ∈ P.powersetCard k ∧ ∏ p ∈ a.primeFactors, p = a := by
  obtain ⟨S, hSP, hScard, rfl⟩ := mem_primeProductFamily.mp ha
  rw [primeFactors_prod_of_subset_primes hP hSP]
  exact ⟨Finset.mem_powersetCard.mpr ⟨hSP, hScard⟩, rfl⟩

/-- For `a ∈ primeProductFamily P k` with `P` consisting of primes, `a.primeFactors ⊆ P`. -/
theorem primeFactors_subset_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k a : ℕ} (ha : a ∈ primeProductFamily P k) : a.primeFactors ⊆ P :=
  (Finset.mem_powersetCard.mp (primeFactors_mem_powersetCard_of_mem_primeProductFamily hP ha).1).1

/-- For `a ∈ primeProductFamily P k` with `P` consisting of primes, `a.primeFactors.card = k`. -/
theorem card_primeFactors_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k a : ℕ} (ha : a ∈ primeProductFamily P k) : a.primeFactors.card = k :=
  (Finset.mem_powersetCard.mp (primeFactors_mem_powersetCard_of_mem_primeProductFamily hP ha).1).2

/-- For `a ∈ primeProductFamily P k` with `P` consisting of primes,
`∏ p ∈ a.primeFactors, p = a`. -/
theorem prod_primeFactors_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k a : ℕ} (ha : a ∈ primeProductFamily P k) : ∏ p ∈ a.primeFactors, p = a :=
  (primeFactors_mem_powersetCard_of_mem_primeProductFamily hP ha).2

/-- Distinct `k`-element subsets of a finite prime set `P` have distinct products. -/
theorem injOn_prod_powersetCard_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (P.powersetCard k : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hprod
  dsimp only at hprod
  have hS₁P : S₁ ⊆ P := (Finset.mem_powersetCard.mp hS₁).1
  have hS₂P : S₂ ⊆ P := (Finset.mem_powersetCard.mp hS₂).1
  calc
    S₁ = (∏ p ∈ S₁, p).primeFactors := (primeFactors_prod_of_subset_primes hP hS₁P).symm
    _ = (∏ p ∈ S₂, p).primeFactors := by rw [hprod]
    _ = S₂ := primeFactors_prod_of_subset_primes hP hS₂P

/-- When `P` consists of primes, `primeProductFamily P k` has cardinality `P.card.choose k`. -/
@[simp]
theorem card_primeProductFamily_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    (primeProductFamily P k).card = P.card.choose k := by
  rw [primeProductFamily_def, Finset.card_image_of_injOn (injOn_prod_powersetCard_of_primes hP k),
    Finset.card_powersetCard]

/-- Elementary integer binomial lower bound: for `k ≤ M`, `M ^ k ≤ k ^ k * M.choose k`. -/
theorem pow_le_pow_mul_choose {M k : ℕ} (hk : k ≤ M) : M ^ k ≤ k ^ k * M.choose k := by
  have hprod :
      (∏ i ∈ Finset.range k, (M * (k - i))) ≤ ∏ i ∈ Finset.range k, ((M - i) * k) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [Nat.mul_sub, Nat.sub_mul]
    exact Nat.sub_le_sub_left (by nlinarith) (M * k)
  have hlhs : (∏ i ∈ Finset.range k, (M * (k - i))) = M ^ k * Nat.factorial k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hrhs : (∏ i ∈ Finset.range k, ((M - i) * k)) = k ^ k * M.choose k * Nat.factorial k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hlhs, hrhs] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos k)

/-- Real binomial lower bound: for `1 ≤ k ≤ M`, `(M / k) ^ k ≤ M.choose k`. -/
theorem div_pow_le_choose {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    ((M : ℝ) / k) ^ k ≤ (M.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k), mul_comm]
  exact_mod_cast pow_le_pow_mul_choose hkM

/-- If every element `p ∈ P` satisfies `(p : ℝ) ≤ 5 * y`, then every `a ∈ primeProductFamily P k`
satisfies `(a : ℝ) ≤ (5 * y) ^ k`. -/
theorem cast_le_pow_of_mem_primeProductFamily {P : Finset ℕ} {k a : ℕ} {y : ℝ}
    (hPy : ∀ p ∈ P, (p : ℝ) ≤ 5 * y) (ha : a ∈ primeProductFamily P k) :
    (a : ℝ) ≤ (5 * y) ^ k := by
  obtain ⟨S, hSP, hScard, rfl⟩ := mem_primeProductFamily.mp ha
  push_cast
  calc
    (∏ p ∈ S, (p : ℝ)) ≤ ∏ _p ∈ S, (5 * y) := by
      gcongr with p hp
      exact hPy p (hSP hp)
    _ = (5 * y) ^ k := by rw [Finset.prod_const, hScard]

/-- If `1 ≤ k` and every `p ∈ P` satisfies `(p : ℝ) ≤ 5 * y`, then every
`a ∈ primeProductFamily P k` satisfies `(a : ℝ) < (5 * y + 1) ^ k`. -/
theorem cast_lt_add_one_pow_of_mem_primeProductFamily {P : Finset ℕ} {k a : ℕ} {y : ℝ}
    (hk : 1 ≤ k) (hPy : ∀ p ∈ P, (p : ℝ) ≤ 5 * y) (ha : a ∈ primeProductFamily P k) :
    (a : ℝ) < (5 * y + 1) ^ k := by
  obtain ⟨S, hSP, hScard, hprod⟩ := mem_primeProductFamily.mp ha
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have h5y_nonneg : 0 ≤ 5 * y := le_trans (Nat.cast_nonneg p₀) (hPy p₀ (hSP hp₀))
  exact (cast_le_pow_of_mem_primeProductFamily hPy ha).trans_lt
    (pow_lt_pow_left₀ (by linarith) h5y_nonneg (by omega))

/-- If `0 ≤ y` and every `p ∈ P` satisfies `(p : ℝ) ≤ 5 * y`, then every
`a ∈ primeProductFamily P k` satisfies `(a : ℝ) ≤ (5 * y + 1) ^ k`. -/
theorem cast_le_add_one_pow_of_mem_primeProductFamily {P : Finset ℕ} {k a : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hPy : ∀ p ∈ P, (p : ℝ) ≤ 5 * y) (ha : a ∈ primeProductFamily P k) :
    (a : ℝ) ≤ (5 * y + 1) ^ k :=
  (cast_le_pow_of_mem_primeProductFamily hPy ha).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) k)

private theorem sigma_one_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.sigma 1 (∏ p ∈ S, p) = ∏ p ∈ S, (p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun r hr ↦
        (Nat.coprime_primes hq_prime (hT_prime r hr)).mpr fun hqr ↦ hq (hqr ▸ hr)
    have hσq : ArithmeticFunction.sigma 1 q = q + 1 := by
      have h1 := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq_prime
      simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        pow_zero] at h1
      omega
    rw [Finset.prod_insert hq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      hσq, ih hT_prime, Finset.prod_insert hq]

/-- For `a ∈ primeProductFamily P k` with `P` consisting of primes,
`σ₁(a) = ∏ p ∈ a.primeFactors, (p + 1)`. -/
theorem sigma_one_of_mem_primeProductFamily {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k a : ℕ}
    (ha : a ∈ primeProductFamily P k) :
    ArithmeticFunction.sigma 1 a = ∏ p ∈ a.primeFactors, (p + 1) := by
  have hsub : a.primeFactors ⊆ P := primeFactors_subset_of_mem_primeProductFamily hP ha
  conv_lhs => rw [← prod_primeFactors_of_mem_primeProductFamily hP ha]
  exact sigma_one_prod_of_primes fun p hp ↦ hP p (hsub hp)

/-- If `P` consists of primes bounded above by `5 * y`, then every `a ∈ primeProductFamily P k`
satisfies `(σ₁(a) : ℝ) ≤ (5 * y + 1) ^ k`. -/
theorem cast_sigma_one_le_add_one_pow_of_mem_primeProductFamily {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k a : ℕ} {y : ℝ} (hPy : ∀ p ∈ P, (p : ℝ) ≤ 5 * y)
    (ha : a ∈ primeProductFamily P k) :
    (ArithmeticFunction.sigma 1 a : ℝ) ≤ (5 * y + 1) ^ k := by
  have hsub : a.primeFactors ⊆ P := primeFactors_subset_of_mem_primeProductFamily hP ha
  have hcard : a.primeFactors.card = k := card_primeFactors_of_mem_primeProductFamily hP ha
  rw [sigma_one_of_mem_primeProductFamily hP ha]
  push_cast
  calc
    (∏ p ∈ a.primeFactors, ((p : ℝ) + 1)) ≤ ∏ _p ∈ a.primeFactors, (5 * y + 1) := by
      gcongr with p hp
      exact hPy p (hsub hp)
    _ = (5 * y + 1) ^ k := by rw [Finset.prod_const, hcard]

private theorem exists_dvd_of_prime_dvd_prod {α : Type*} (S : Finset α) (f : α → ℕ) {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ x ∈ S, f x) : ∃ x ∈ S, q ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hq.not_dvd_one hdvd).elim
  | insert x T hx ih =>
    rw [Finset.prod_insert hx] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqx | hqT
    · exact ⟨x, Finset.mem_insert_self x T, hqx⟩
    · obtain ⟨y, hyT, hqy⟩ := ih hqT
      exact ⟨y, Finset.mem_insert_of_mem hyT, hqy⟩

/-- If `P` consists of primes `p ≤ 5 * y` whose shifted values `p + 1` have all prime factors at
most `z`, and `(5 * y + 1) ^ k ≤ x`, then `σ₁(a) ∈ Nat.smoothUpToReal x z` for every
`a ∈ primeProductFamily P k`. -/
theorem sigma_one_mem_smoothUpToReal_of_mem_primeProductFamily {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {k : ℕ} {x y z : ℝ} (hkx : (5 * y + 1) ^ k ≤ x)
    (hPy : ∀ p ∈ P, (p : ℝ) ≤ 5 * y)
    (hPz : ∀ p ∈ P, ∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ z) {a : ℕ}
    (ha : a ∈ primeProductFamily P k) :
    ArithmeticFunction.sigma 1 a ∈ Nat.smoothUpToReal x z := by
  rw [Nat.mem_smoothUpToReal_iff_prime_dvd]
  have ha_pos : 0 < a := pos_of_mem_primeProductFamily hP ha
  have hσ_pos : 0 < ArithmeticFunction.sigma 1 a := ArithmeticFunction.sigma_pos 1 a ha_pos.ne'
  have hσ_le : (ArithmeticFunction.sigma 1 a : ℝ) ≤ x :=
    (cast_sigma_one_le_add_one_pow_of_mem_primeProductFamily hP hPy ha).trans hkx
  refine ⟨hσ_pos, hσ_le, fun q hq_prime hq_dvd ↦ ?_⟩
  rw [sigma_one_of_mem_primeProductFamily hP ha] at hq_dvd
  obtain ⟨p, hp_mem, hqp⟩ := exists_dvd_of_prime_dvd_prod a.primeFactors (fun p ↦ p + 1)
    hq_prime hq_dvd
  have hpP : p ∈ P := primeFactors_subset_of_mem_primeProductFamily hP ha hp_mem
  exact hPz p hpP q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqp, by omega⟩)

end PrimeProductFamily

/-! ### Subsection 3.1: Smooth Integer Count Upper Bound -/

section SmoothCountBound

/-- For `1 ≤ x` and `0 ≤ z`, the number of `z`-smooth positive integers at most `x` satisfies
`#(Nat.smoothUpToReal x z) ≤ (1 + log x / log 2) ^ z`. -/
theorem card_smoothUpToReal_le_one_add_log_div_log_two_rpow {x z : ℝ} (hx : 1 ≤ x)
    (hz : 0 ≤ z) :
    ((Nat.smoothUpToReal x z).card : ℝ) ≤ (1 + Real.log x / Real.log 2) ^ z := by
  let E : ℕ := ⌊Real.log x / Real.log 2⌋₊
  let Q : Finset ℕ := Nat.primesLE ⌊z⌋₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv_nonneg : 0 ≤ Real.log x / Real.log 2 :=
    div_nonneg (Real.log_nonneg hx) hlog2_pos.le
  have hexp_lt : ∀ m ∈ Nat.smoothUpToReal x z, ∀ q ∈ Q, m.factorization q < E + 1 := by
    intro m hm q hq
    obtain ⟨hm1, hmx, _⟩ := Nat.mem_smoothUpToReal_iff_prime_dvd.mp hm
    have hq_prime : q.Prime := (Nat.mem_primesLE.mp hq).2
    have h2e_le_m : 2 ^ m.factorization q ≤ m :=
      (Nat.pow_le_pow_left hq_prime.two_le _).trans (Nat.le_of_dvd hm1 (Nat.ordProj_dvd m q))
    have h2e_le_x : ((2 : ℝ) ^ m.factorization q) ≤ x :=
      (by exact_mod_cast h2e_le_m : ((2 : ℝ) ^ m.factorization q) ≤ m).trans hmx
    have hlog_le : (m.factorization q : ℝ) * Real.log 2 ≤ Real.log x := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h2e_le_x
    have he_le : m.factorization q ≤ E :=
      (Nat.le_floor_iff hdiv_nonneg).mpr ((le_div_iff₀ hlog2_pos).mpr hlog_le)
    exact Nat.lt_succ_of_le he_le
  let f : Nat.smoothUpToReal x z → (Q → Fin (E + 1)) :=
    fun m q ↦ ⟨m.1.factorization q.1, hexp_lt m.1 m.2 q.1 q.2⟩
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hfeq
    obtain ⟨hm₁1, _, hm₁z⟩ := Nat.mem_smoothUpToReal_iff_prime_dvd.mp m₁.2
    obtain ⟨hm₂1, _, hm₂z⟩ := Nat.mem_smoothUpToReal_iff_prime_dvd.mp m₂.2
    apply Subtype.ext
    refine Nat.factorization_inj (by omega : m₁.1 ≠ 0) (by omega : m₂.1 ≠ 0) ?_
    ext p
    by_cases hpQ : p ∈ Q
    · exact congr_arg Fin.val (congr_fun hfeq ⟨p, hpQ⟩)
    · have hz1 : m₁.1.factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ m₁.1.primeFactors := Nat.support_factorization m₁.1 ▸
          Finsupp.mem_support_iff.mpr hne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_le : p ≤ ⌊z⌋₊ :=
          (Nat.le_floor_iff hz).mpr (hm₁z p hp_prime (Nat.dvd_of_mem_primeFactors hp_mem))
        exact hpQ (Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩)
      have hz2 : m₂.1.factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ m₂.1.primeFactors := Nat.support_factorization m₂.1 ▸
          Finsupp.mem_support_iff.mpr hne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_le : p ≤ ⌊z⌋₊ :=
          (Nat.le_floor_iff hz).mpr (hm₂z p hp_prime (Nat.dvd_of_mem_primeFactors hp_mem))
        exact hpQ (Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩)
      rw [hz1, hz2]
  have hcard_nat : (Nat.smoothUpToReal x z).card ≤ (E + 1) ^ Q.card := by
    have hle := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hle
  have hQ_le_floor : Q.card ≤ ⌊z⌋₊ := by
    have hsub : Q ⊆ Finset.Icc 1 ⌊z⌋₊ := fun p hp ↦ by
      obtain ⟨hpz, hp_prime⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hpz⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have hQ_le_z : (Q.card : ℝ) ≤ z :=
    (by exact_mod_cast hQ_le_floor : (Q.card : ℝ) ≤ ⌊z⌋₊).trans (Nat.floor_le hz)
  have hE_le : (E : ℝ) + 1 ≤ 1 + Real.log x / Real.log 2 := by
    linarith [Nat.floor_le hdiv_nonneg]
  calc
    ((Nat.smoothUpToReal x z).card : ℝ) ≤ (((E + 1) ^ Q.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    _ = ((E : ℝ) + 1) ^ Q.card := by push_cast; rfl
    _ ≤ (1 + Real.log x / Real.log 2) ^ Q.card :=
      pow_le_pow_left₀ (by positivity) hE_le Q.card
    _ = (1 + Real.log x / Real.log 2) ^ (Q.card : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (1 + Real.log x / Real.log 2) ^ z :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hQ_le_z

/-- The count $U(x) = |\mathcal{S}(x, (\log x)^{1/2})|$ of $(\log x)^{1/2}$-smooth integers in
$[1, x]$ satisfies $\log U(x) / \log x \to 0$ as $x \to \infty$. -/
theorem tendsto_log_card_smoothUpToReal_sqrt_log_div_log :
    Filter.Tendsto
      (fun x : ℝ ↦
        Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ (1 / 2 : ℝ))).card : ℝ) / Real.log x)
      Filter.atTop (nhds 0) := by
  let C : ℝ := 1 + 1 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := by positivity
  have hupper_tendsto :
      Filter.Tendsto (fun x : ℝ ↦ 4 * C ^ (1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 4 : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        Real.tendsto_log_atTop).const_mul (4 * C ^ (1 / 4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hL1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have h1_mem : 1 ∈ Nat.smoothUpToReal x ((Real.log x) ^ (1 / 2 : ℝ)) :=
      Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
        ⟨le_rfl, by exact_mod_cast hx1, fun p hp hpd ↦ (hp.not_dvd_one hpd).elim⟩
    have hcard_ge : (1 : ℝ) ≤ (Nat.smoothUpToReal x ((Real.log x) ^ (1 / 2 : ℝ))).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
    exact div_nonneg (Real.log_nonneg hcard_ge) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    set L : ℝ := Real.log x
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hL1 : 1 ≤ L := by
      simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hz_nonneg : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL_pos.le _
    have h1_mem : 1 ∈ Nat.smoothUpToReal x (L ^ (1 / 2 : ℝ)) :=
      Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
        ⟨le_rfl, by exact_mod_cast hx1, fun p hp hpd ↦ (hp.not_dvd_one hpd).elim⟩
    have hcard_pos : (0 : ℝ) < (Nat.smoothUpToReal x (L ^ (1 / 2 : ℝ))).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
    have hu_pos : 0 < 1 + L / Real.log 2 := by positivity
    have hu_le : 1 + L / Real.log 2 ≤ C * L := by
      calc
        1 + L / Real.log 2 ≤ L + L / Real.log 2 := by linarith
        _ = C * L := by dsimp [C]; ring
    have hlog_u : Real.log (1 + L / Real.log 2) ≤ 4 * C ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
      have hrpow_log := Real.log_rpow hu_pos (1 / 4 : ℝ)
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ))
      have hu_rpow : (1 + L / Real.log 2) ^ (1 / 4 : ℝ) ≤ C ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow hC_pos.le hL_pos.le]
        exact Real.rpow_le_rpow hu_pos.le hu_le (by positivity)
      linarith
    have hlog_card :
        Real.log ((Nat.smoothUpToReal x (L ^ (1 / 2 : ℝ))).card : ℝ) ≤
          L ^ (1 / 2 : ℝ) * (4 * C ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)) := by
      calc
        Real.log ((Nat.smoothUpToReal x (L ^ (1 / 2 : ℝ))).card : ℝ)
          ≤ Real.log ((1 + L / Real.log 2) ^ (L ^ (1 / 2 : ℝ))) :=
            Real.log_le_log hcard_pos
              (card_smoothUpToReal_le_one_add_log_div_log_two_rpow hx1 hz_nonneg)
        _ = L ^ (1 / 2 : ℝ) * Real.log (1 + L / Real.log 2) := Real.log_rpow hu_pos _
        _ ≤ L ^ (1 / 2 : ℝ) * (4 * C ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_u hz_nonneg
    have hL_eq : L ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ) = L * L ^ (-(1 / 4 : ℝ)) := by
      calc
        L ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) :=
          (Real.rpow_add hL_pos _ _).symm
        _ = L ^ ((1 : ℝ) + (-(1 / 4 : ℝ))) := by norm_num
        _ = L * L ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_add hL_pos, Real.rpow_one]
    rw [div_le_iff₀ hL_pos]
    calc
      Real.log ((Nat.smoothUpToReal x (L ^ (1 / 2 : ℝ))).card : ℝ)
        ≤ 4 * C ^ (1 / 4 : ℝ) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ)) := by linarith
      _ = 4 * C ^ (1 / 4 : ℝ) * L ^ (-(1 / 4 : ℝ)) * L := by rw [hL_eq]; ring

end SmoothCountBound

/-! ### Subsection 3.2: Many Equal Values via Cauchy–Schwarz -/

section EqualSigmaPairs

/-- The fiber count $r(s) = |\{a \in A : \sigma_1(a) = s\}|$ of elements in `A` whose divisor sum
equals `s`. -/
def sigmaFiberCount (A : Finset ℕ) (s : ℕ) : ℕ :=
  (A.filter fun a ↦ ArithmeticFunction.sigma 1 a = s).card

/-- Explicit definition of `Papers.arxiv_2610_15674.sigmaFiberCount`. -/
theorem sigmaFiberCount_def (A : Finset ℕ) (s : ℕ) :
    sigmaFiberCount A s = (A.filter fun a ↦ ArithmeticFunction.sigma 1 a = s).card :=
  rfl

/-- The finite set of ordered pairs `(a, b) ∈ A ×ˢ A` with equal divisor sum
`σ₁(a) = σ₁(b)`. -/
def equalSigmaOrderedPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p ↦ ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2

/-- Explicit definition of `Papers.arxiv_2610_15674.equalSigmaOrderedPairs`. -/
theorem equalSigmaOrderedPairs_def (A : Finset ℕ) :
    equalSigmaOrderedPairs A =
      (A ×ˢ A).filter fun p ↦ ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2 :=
  rfl

/-- An ordered pair `p` belongs to `equalSigmaOrderedPairs A` if and only if `p.1 ∈ A`, `p.2 ∈ A`,
and `σ₁(p.1) = σ₁(p.2)`. -/
@[simp, grind =]
theorem mem_equalSigmaOrderedPairs {A : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ equalSigmaOrderedPairs A ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2 := by
  simp [equalSigmaOrderedPairs, and_assoc]

/-- If `σ₁` maps `A` into `S`, the sum of `sigmaFiberCount A s` over `s ∈ S` equals `A.card`. -/
theorem sum_sigmaFiberCount_eq_card {A S : Finset ℕ}
    (hS : ∀ a ∈ A, ArithmeticFunction.sigma 1 a ∈ S) :
    ∑ s ∈ S, sigmaFiberCount A s = A.card :=
  (Finset.card_eq_sum_card_fiberwise hS).symm

/-- If `σ₁` maps `A` into `S`, the number of ordered pairs in `A ×ˢ A` with equal `σ₁` value equals
`∑ s ∈ S, sigmaFiberCount A s ^ 2`. -/
theorem card_equalSigmaOrderedPairs_eq_sum_sq {A S : Finset ℕ}
    (hS : ∀ a ∈ A, ArithmeticFunction.sigma 1 a ∈ S) :
    (equalSigmaOrderedPairs A).card = ∑ s ∈ S, sigmaFiberCount A s ^ 2 := by
  have hpS : ∀ p ∈ equalSigmaOrderedPairs A, ArithmeticFunction.sigma 1 p.1 ∈ S :=
    fun p hp ↦ hS p.1 (mem_equalSigmaOrderedPairs.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hpS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfib :
      ((equalSigmaOrderedPairs A).filter fun p ↦ ArithmeticFunction.sigma 1 p.1 = s) =
        (A.filter fun a ↦ ArithmeticFunction.sigma 1 a = s) ×ˢ
          (A.filter fun b ↦ ArithmeticFunction.sigma 1 b = s) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_equalSigmaOrderedPairs, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb, hab⟩, has⟩
      exact ⟨⟨ha, has⟩, ⟨hb, hab.symm.trans has⟩⟩
    · rintro ⟨⟨ha, has⟩, ⟨hb, hbs⟩⟩
      exact ⟨⟨ha, hb, has.trans hbs.symm⟩, has⟩
  rw [hfib, Finset.card_product, sigmaFiberCount_def, sq]

/-- Cauchy–Schwarz lower bound on equal-`σ₁` ordered pairs: if `S` is nonempty and contains
`σ₁(a)` for every `a ∈ A`, then `(A.card : ℝ) ^ 2 / S.card ≤ (equalSigmaOrderedPairs A).card`. -/
theorem div_le_card_equalSigmaOrderedPairs {A S : Finset ℕ} (hS_ne : S.Nonempty)
    (hS : ∀ a ∈ A, ArithmeticFunction.sigma 1 a ∈ S) :
    (A.card : ℝ) ^ 2 / S.card ≤ ((equalSigmaOrderedPairs A).card : ℝ) := by
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS_ne
  rw [div_le_iff₀ hS_pos]
  have hsum_card : (A.card : ℝ) = ∑ s ∈ S, (sigmaFiberCount A s : ℝ) * 1 := by
    rw [← sum_sigmaFiberCount_eq_card hS]
    simp
  have hsum_sq :
      ((equalSigmaOrderedPairs A).card : ℝ) = ∑ s ∈ S, (sigmaFiberCount A s : ℝ) ^ 2 := by
    rw [card_equalSigmaOrderedPairs_eq_sum_sq hS]
    push_cast
    rfl
  have hS_one : (S.card : ℝ) = ∑ _s ∈ S, (1 : ℝ) ^ 2 := by simp
  rw [hsum_card, hsum_sq, hS_one]
  exact Finset.sum_mul_sq_le_sq_mul_sq S (fun s ↦ (sigmaFiberCount A s : ℝ)) fun _ ↦ (1 : ℝ)

end EqualSigmaPairs

/-! ### Subsection 3.3: Pairs Sharing Many Primes and Good Ordered Pairs -/

section SharedPrimes

/-- Ordered pairs `(a, b)` in `primeProductFamily P k ×ˢ primeProductFamily P k` sharing at least
`t` prime factors (`t ≤ (a.primeFactors ∩ b.primeFactors).card`). -/
def manySharedPrimePairs (P : Finset ℕ) (k t : ℕ) : Finset (ℕ × ℕ) :=
  (primeProductFamily P k ×ˢ primeProductFamily P k).filter
    fun p ↦ t ≤ (p.1.primeFactors ∩ p.2.primeFactors).card

/-- Explicit definition of `Papers.arxiv_2610_15674.manySharedPrimePairs`. -/
theorem manySharedPrimePairs_def (P : Finset ℕ) (k t : ℕ) :
    manySharedPrimePairs P k t =
      (primeProductFamily P k ×ˢ primeProductFamily P k).filter
        fun p ↦ t ≤ (p.1.primeFactors ∩ p.2.primeFactors).card :=
  rfl

/-- An ordered pair `p` belongs to `manySharedPrimePairs P k t` if and only if both coordinates lie
in `primeProductFamily P k` and share at least `t` prime factors. -/
@[simp, grind =]
theorem mem_manySharedPrimePairs {P : Finset ℕ} {k t : ℕ} {p : ℕ × ℕ} :
    p ∈ manySharedPrimePairs P k t ↔
      p.1 ∈ primeProductFamily P k ∧ p.2 ∈ primeProductFamily P k ∧
        t ≤ (p.1.primeFactors ∩ p.2.primeFactors).card := by
  simp [manySharedPrimePairs, and_assoc]

/-- Ordered pairs `(a, b)` in `equalSigmaOrderedPairs (primeProductFamily P k)` sharing strictly
fewer than `t` prime factors (`(a.primeFactors ∩ b.primeFactors).card < t`). -/
def goodOrderedPairs (P : Finset ℕ) (k t : ℕ) : Finset (ℕ × ℕ) :=
  (equalSigmaOrderedPairs (primeProductFamily P k)).filter
    fun p ↦ (p.1.primeFactors ∩ p.2.primeFactors).card < t

/-- Explicit definition of `Papers.arxiv_2610_15674.goodOrderedPairs`. -/
theorem goodOrderedPairs_def (P : Finset ℕ) (k t : ℕ) :
    goodOrderedPairs P k t =
      (equalSigmaOrderedPairs (primeProductFamily P k)).filter
        fun p ↦ (p.1.primeFactors ∩ p.2.primeFactors).card < t :=
  rfl

/-- An ordered pair `p` belongs to `goodOrderedPairs P k t` if and only if
`p ∈ equalSigmaOrderedPairs (primeProductFamily P k)` and `p.1` and `p.2` share fewer than `t`
prime factors. -/
@[simp, grind =]
theorem mem_goodOrderedPairs {P : Finset ℕ} {k t : ℕ} {p : ℕ × ℕ} :
    p ∈ goodOrderedPairs P k t ↔
      p ∈ equalSigmaOrderedPairs (primeProductFamily P k) ∧
        (p.1.primeFactors ∩ p.2.primeFactors).card < t := by
  simp [goodOrderedPairs]

/-- Combinatorial upper bound on ordered pairs in `primeProductFamily P k` sharing at least `t`
primes: choosing `a`, `t` of its prime factors, and the remaining `k - t` prime factors of `b`
yields at most `P.card.choose k * k.choose t * P.card.choose (k - t)` pairs. -/
theorem card_manySharedPrimePairs_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k t : ℕ) :
    (manySharedPrimePairs P k t).card ≤ P.card.choose k * k.choose t * P.card.choose (k - t) := by
  classical
  let cover : Finset (ℕ × ℕ) :=
    (primeProductFamily P k).biUnion fun a ↦
      (a.primeFactors.powersetCard t).biUnion fun T ↦
        (P.powersetCard (k - t)).image fun U ↦ (a, ∏ q ∈ T ∪ U, q)
  have hsub : manySharedPrimePairs P k t ⊆ cover := by
    rintro ⟨a, b⟩ hp
    rw [mem_manySharedPrimePairs] at hp
    rcases hp with ⟨ha, hb, ht_le⟩
    obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq ht_le
    have hTa : T ⊆ a.primeFactors := hTI.trans Finset.inter_subset_left
    have hTb : T ⊆ b.primeFactors := hTI.trans Finset.inter_subset_right
    have hbP : b.primeFactors ⊆ P := primeFactors_subset_of_mem_primeProductFamily hP hb
    have hbcard : b.primeFactors.card = k := card_primeFactors_of_mem_primeProductFamily hP hb
    let U : Finset ℕ := b.primeFactors \ T
    have hUP : U ⊆ P := Finset.sdiff_subset.trans hbP
    have hUcard : U.card = k - t := by
      rw [Finset.card_sdiff_of_subset hTb, hbcard, hTcard]
    have hTU : T ∪ U = b.primeFactors := Finset.union_sdiff_of_subset hTb
    refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨hTa, hTcard⟩
    · refine Finset.mem_image.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨hUP, hUcard⟩, ?_⟩
      rw [hTU, prod_primeFactors_of_mem_primeProductFamily hP hb]
  calc
    (manySharedPrimePairs P k t).card ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ primeProductFamily P k,
          ((a.primeFactors.powersetCard t).biUnion fun T ↦
            (P.powersetCard (k - t)).image fun U ↦ (a, ∏ q ∈ T ∪ U, q)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ a ∈ primeProductFamily P k,
          ∑ _T ∈ a.primeFactors.powersetCard t, P.card.choose (k - t) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.card_biUnion_le.trans ?_
        refine Finset.sum_le_sum fun T _ ↦ ?_
        exact Finset.card_image_le.trans_eq (Finset.card_powersetCard _ _)
    _ = ∑ a ∈ primeProductFamily P k, k.choose t * P.card.choose (k - t) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_const, Finset.card_powersetCard,
          card_primeFactors_of_mem_primeProductFamily hP ha, smul_eq_mul]
    _ = P.card.choose k * k.choose t * P.card.choose (k - t) := by
        rw [Finset.sum_const, card_primeProductFamily_of_primes hP k, smul_eq_mul, mul_assoc]

private theorem choose_sub_mul_pow_le {M k t : ℕ} (ht : t ≤ k) (hM : 2 * k ≤ M) :
    M.choose (k - t) * M ^ t ≤ M.choose k * (2 * k) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_le : t ≤ k := Nat.le_of_succ_le ht
    let r : ℕ := k - (t + 1)
    have hr1 : k - t = r + 1 := by omega
    have hr_lt : r + 1 ≤ k := by omega
    have h2r_le : M ≤ 2 * (M - r) := by omega
    have hstep_mul : (r + 1) * M ≤ (M - r) * (2 * k) := calc
      (r + 1) * M ≤ k * (2 * (M - r)) := Nat.mul_le_mul hr_lt h2r_le
      _ = (M - r) * (2 * k) := by ring
    have hstep : M.choose r * M ≤ M.choose (r + 1) * (2 * k) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
      calc
        M.choose r * M * (r + 1) = M.choose r * ((r + 1) * M) := by ring
        _ ≤ M.choose r * ((M - r) * (2 * k)) := Nat.mul_le_mul_left _ hstep_mul
        _ = M.choose r * (M - r) * (2 * k) := by ring
        _ = M.choose (r + 1) * (r + 1) * (2 * k) := by rw [Nat.choose_succ_right_eq]
        _ = M.choose (r + 1) * (2 * k) * (r + 1) := by ring
    calc
      M.choose (k - (t + 1)) * M ^ (t + 1) = M.choose r * M * M ^ t := by
        change M.choose r * M ^ (t + 1) = _
        ring
      _ ≤ M.choose (r + 1) * (2 * k) * M ^ t := Nat.mul_le_mul_right (M ^ t) hstep
      _ = M.choose (k - t) * M ^ t * (2 * k) := by rw [← hr1]; ring
      _ ≤ M.choose k * (2 * k) ^ t * (2 * k) := Nat.mul_le_mul_right (2 * k) (ih ht_le)
      _ = M.choose k * (2 * k) ^ (t + 1) := by ring

/-- Binomial ratio inequality: for `t ≤ k` and `2 * k ≤ M`,
`(M.choose (k - t) : ℝ) ≤ M.choose k * (2 * k / M) ^ t`. -/
theorem choose_sub_le_choose_mul_two_mul_div_pow {M k t : ℕ} (ht : t ≤ k) (hM : 2 * k ≤ M) :
    (M.choose (k - t) : ℝ) ≤ (M.choose k : ℝ) * (2 * (k : ℝ) / M) ^ t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have hM_pos_nat : 0 < M := by omega
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos_nat
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hM_pos t)]
    exact_mod_cast choose_sub_mul_pow_le ht hM

/-- Real upper bound on `manySharedPrimePairs P k t` for `t ≤ k` and `2 * k ≤ P.card`:
`#(manySharedPrimePairs P k t) ≤ (P.card.choose k) ^ 2 * 2 ^ k * (2 * k / P.card) ^ t`. -/
theorem card_manySharedPrimePairs_le_sq_mul {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k t : ℕ}
    (ht : t ≤ k) (hM : 2 * k ≤ P.card) :
    ((manySharedPrimePairs P k t).card : ℝ) ≤
      (P.card.choose k : ℝ) ^ 2 * (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t := by
  have h1 :
      ((manySharedPrimePairs P k t).card : ℝ) ≤
        (P.card.choose k : ℝ) * (k.choose t : ℝ) * (P.card.choose (k - t) : ℝ) := by
    exact_mod_cast card_manySharedPrimePairs_le hP k t
  have h2 : (k.choose t : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_two_pow k t
  have h3 :
      (P.card.choose (k - t) : ℝ) ≤ (P.card.choose k : ℝ) * (2 * (k : ℝ) / P.card) ^ t :=
    choose_sub_le_choose_mul_two_mul_div_pow ht hM
  calc
    ((manySharedPrimePairs P k t).card : ℝ)
      ≤ (P.card.choose k : ℝ) * (k.choose t : ℝ) * (P.card.choose (k - t) : ℝ) := h1
    _ ≤ (P.card.choose k : ℝ) * (2 : ℝ) ^ k *
          ((P.card.choose k : ℝ) * (2 * (k : ℝ) / P.card) ^ t) := by
        gcongr
    _ = (P.card.choose k : ℝ) ^ 2 * (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t := by ring

/-- Subtracting the pairs sharing at least `t` primes from all equal-`σ₁` ordered pairs bounds the
number of good ordered pairs from below. -/
theorem card_equalSigmaOrderedPairs_sub_le_card_goodOrderedPairs (P : Finset ℕ) (k t : ℕ) :
    ((equalSigmaOrderedPairs (primeProductFamily P k)).card : ℝ) -
        ((manySharedPrimePairs P k t).card : ℝ) ≤
      ((goodOrderedPairs P k t).card : ℝ) := by
  have hsub :
      equalSigmaOrderedPairs (primeProductFamily P k) ⊆
        goodOrderedPairs P k t ∪ manySharedPrimePairs P k t := by
    intro p hp
    rcases lt_or_ge (p.1.primeFactors ∩ p.2.primeFactors).card t with hlt | hge
    · exact Finset.mem_union_left _ (mem_goodOrderedPairs.mpr ⟨hp, hlt⟩)
    · rcases mem_equalSigmaOrderedPairs.mp hp with ⟨hp1, hp2, _⟩
      exact Finset.mem_union_right _ (mem_manySharedPrimePairs.mpr ⟨hp1, hp2, hge⟩)
  have hcard :
      (equalSigmaOrderedPairs (primeProductFamily P k)).card ≤
        (goodOrderedPairs P k t).card + (manySharedPrimePairs P k t).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard_real :
      ((equalSigmaOrderedPairs (primeProductFamily P k)).card : ℝ) ≤
        ((goodOrderedPairs P k t).card : ℝ) + ((manySharedPrimePairs P k t).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- For `t ≤ k` and a finite set `P` of primes, every pair `(a, b) ∈ goodOrderedPairs P k t`
satisfies `a ≠ b`. -/
theorem ne_of_mem_goodOrderedPairs {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k t : ℕ} (ht : t ≤ k)
    {p : ℕ × ℕ} (hp : p ∈ goodOrderedPairs P k t) : p.1 ≠ p.2 := by
  intro heq
  rcases mem_goodOrderedPairs.mp hp with ⟨hpeq, hlt⟩
  have hp1 : p.1 ∈ primeProductFamily P k := (mem_equalSigmaOrderedPairs.mp hpeq).1
  rw [← heq, Finset.inter_self, card_primeFactors_of_mem_primeProductFamily hP hp1] at hlt
  omega

/-- Concrete intended-domain benchmark witness: for `P = {2, 3, 5, 7, 11}`, `k = 3`, and `t = 2`,
the pair `(154, 165) = (2 * 7 * 11, 3 * 5 * 11)` belongs to `goodOrderedPairs P 3 2` (both have
`σ₁ = 288` and share only the single prime `11`). -/
theorem mem_goodOrderedPairs_benchmark :
    (154, 165) ∈ goodOrderedPairs ({2, 3, 5, 7, 11} : Finset ℕ) 3 2 := by
  have hP : ∀ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p.Prime := by decide
  have h154_mem : 154 ∈ primeProductFamily ({2, 3, 5, 7, 11} : Finset ℕ) 3 :=
    mem_primeProductFamily.mpr ⟨{2, 7, 11}, by decide, by decide, by decide⟩
  have h165_mem : 165 ∈ primeProductFamily ({2, 3, 5, 7, 11} : Finset ℕ) 3 :=
    mem_primeProductFamily.mpr ⟨{3, 5, 11}, by decide, by decide, by decide⟩
  have hpf154 : (154 : ℕ).primeFactors = {2, 7, 11} := by
    simpa using primeFactors_prod_of_subset_primes hP
      (by decide : ({2, 7, 11} : Finset ℕ) ⊆ {2, 3, 5, 7, 11})
  have hpf165 : (165 : ℕ).primeFactors = {3, 5, 11} := by
    simpa using primeFactors_prod_of_subset_primes hP
      (by decide : ({3, 5, 11} : Finset ℕ) ⊆ {2, 3, 5, 7, 11})
  rw [mem_goodOrderedPairs, mem_equalSigmaOrderedPairs]
  refine ⟨⟨h154_mem, h165_mem, ?_⟩, ?_⟩
  · rw [sigma_one_of_mem_primeProductFamily hP h154_mem,
      sigma_one_of_mem_primeProductFamily hP h165_mem, hpf154, hpf165]
    decide
  · rw [hpf154, hpf165]
    decide

end SharedPrimes

end Papers.arxiv_2610_15674
